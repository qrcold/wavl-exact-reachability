import WAVLTree.BallotLengthLower
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr

namespace WAVLTree
noncomputable section
open Filter Topology

theorem geometric_dominates_shifted_fifth {r C : ℝ} (hr : 1<r) (hC : 0<C) :
    ∀ᶠ k : Nat in atTop, C*(k+1:ℝ)^5<r^k := by
  have base := (tendsto_pow_const_div_const_pow_of_one_lt 5 hr).const_mul (32*C)
  have limit : Tendsto (fun k : Nat => 32*C*(k:ℝ)^5/r^k) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using base
  have small := (tendsto_order.mp limit).2 1 (by norm_num)
  filter_upwards [small,eventually_ge_atTop (1:Nat)] with k hk hk1
  have kr : (1:ℝ)≤k := by exact_mod_cast hk1
  have kp : (k+1:ℝ)^5≤32*(k:ℝ)^5 := by
    calc
      _ ≤ (2*(k:ℝ))^5 := by gcongr; linarith
      _ = _ := by ring
  have hh : 32*C*(k:ℝ)^5<r^k := by
    exact (div_lt_one (by positivity : 0<r^k)).mp hk
  have mul := mul_le_mul_of_nonneg_left kp hC.le
  nlinarith

def ballotPolyConstant : ℝ := 28^2*25*58^2

theorem ballot_polynomial_budget (k : Nat) :
    (27*k+1:ℝ)^2*(24*k+1:ℝ)*(54*k+4:ℝ)^2≤ballotPolyConstant*(k+1:ℝ)^5 := by
  calc
    _ ≤ (28*(k+1:ℝ))^2*(25*(k+1:ℝ))*(58*(k+1:ℝ))^2 := by
      gcongr <;> nlinarith [show (0:ℝ)≤k by positivity]
    _ = _ := by unfold ballotPolyConstant; ring

/-- The quadratic operation bound fails for the unchanged construction.
This says nothing about the shortest sequence among all possible algorithms. -/
theorem ballotStress_exceeds_every_quadratic (C : ℝ) (hC : 0<C) :
    ∃ k : Nat, 0<k ∧ C*(size (ballotStress k)+1:ℝ)^2<recipeLength (ballotStress k) := by
  have ap : 0<ballotSizeBase := by unfold ballotSizeBase; positivity
  let r := ballotLabelBase/ballotSizeBase^2
  have rp : 1<r := by
    dsimp [r]
    exact (one_lt_div (by positivity)).mpr ballot_bases_separated
  have hp : 0<ballotPolyConstant := by norm_num [ballotPolyConstant]
  have ev := geometric_dominates_shifted_fifth rp (mul_pos hC hp)
  obtain ⟨k,hk⟩ := (ev.and (eventually_ge_atTop (1:Nat))).exists
  have hkpos : 0<k := by omega
  refine ⟨k,hkpos,?_⟩
  have low := ballotStress_real_length k hkpos
  have sizeB := ballotStress_size_bound k
  have sq : (size (ballotStress k)+1:ℝ)^2≤(54*k+4:ℝ)^2*(ballotSizeBase^k)^2 := by
    calc
      _ ≤ ((54*k+4:ℝ)*ballotSizeBase^k)^2 := pow_le_pow_left₀ (by positivity) sizeB 2
      _ = _ := by ring
  have ex : r^k*(ballotSizeBase^k)^2=ballotLabelBase^k := by
    have powers : (ballotSizeBase^k)^2=(ballotSizeBase^2)^k := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [powers]
    dsimp [r]
    rw [div_pow,div_mul_cancel₀ _ (by positivity)]
  have strict := mul_lt_mul_of_pos_right hk.1 (by positivity : 0<(ballotSizeBase^k)^2)
  rw [ex] at strict
  by_contra hn
  have upper : (recipeLength (ballotStress k):ℝ)≤C*(size (ballotStress k)+1:ℝ)^2 := le_of_not_gt hn
  have multiply := mul_le_mul_of_nonneg_left upper (sq_nonneg (27*k+1:ℝ))
  have cap := mul_le_mul_of_nonneg_left sq (by positivity : 0≤C*(27*k+1:ℝ)^2)
  have poly := mul_le_mul_of_nonneg_left (ballot_polynomial_budget k)
    (by positivity : 0≤C*(ballotSizeBase^k)^2)
  have pos24 : 0≤(24*k+1:ℝ) := by positivity
  have allcap := mul_le_mul_of_nonneg_right cap pos24
  nlinarith

theorem no_quadratic_recipe_bound :
    ¬∃ C : ℝ, 0<C ∧ ∀ t : Tree, WAVL t → (recipeLength t:ℝ)≤C*(size t+1:ℝ)^2 := by
  rintro ⟨C,hC,bound⟩
  obtain ⟨k,hk,bad⟩ := ballotStress_exceeds_every_quadratic C hC
  have good := bound (ballotStress k) (ballotStress_wavl k hk)
  linarith

end
end WAVLTree
