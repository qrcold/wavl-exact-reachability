import WAVLTree.WalkLengthUpper

namespace WAVLTree
noncomputable section
open Filter Topology
set_option maxRecDepth 2048

theorem geometric_dominates_shifted_power (d : Nat) {r C : ℝ} (hr : 1<r) (hC : 0<C) :
    ∀ᶠ k : Nat in atTop, C*(k+1:ℝ)^d<r^k := by
  have base := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul ((2:ℝ)^d*C)
  have limit : Tendsto (fun k : Nat => (2:ℝ)^d*C*(k:ℝ)^d/r^k) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using base
  have small := (tendsto_order.mp limit).2 1 (by norm_num)
  filter_upwards [small,eventually_ge_atTop (1:Nat)] with k hk hk1
  have kr : (1:ℝ)≤k := by exact_mod_cast hk1
  have kp : (k+1:ℝ)^d≤(2:ℝ)^d*(k:ℝ)^d := by
    calc
      _ ≤ (2*(k:ℝ))^d := by gcongr; linarith
      _ = _ := by rw [mul_pow]
  have hh : (2:ℝ)^d*C*(k:ℝ)^d<r^k :=
    (div_lt_one (by positivity : 0<r^k)).mp hk
  have mul := mul_le_mul_of_nonneg_left kp hC.le
  nlinarith

def ballotPowerConstant : ℝ := 28^2*25*58^3

theorem ballot_power_polynomial_budget (k : Nat) :
    (27*k+1:ℝ)^2*(24*k+1:ℝ)*(54*k+4:ℝ)^3≤ballotPowerConstant*(k+1:ℝ)^6 := by
  calc
    _ ≤ (28*(k+1:ℝ))^2*(25*(k+1:ℝ))*(58*(k+1:ℝ))^3 := by
      gcongr <;> nlinarith [show (0:ℝ)≤k by positivity]
    _ = _ := by unfold ballotPowerConstant; ring

/-- Every exponent below the fixed ballot family's exponential ratio is
realized uniformly along that infinite family, with no varying hidden constant. -/
theorem ballotStress_power_lower {g : ℝ} (g0 : 0≤g) (g3 : g≤3)
    (growth : ballotSizeBase^g<ballotLabelBase) (C : ℝ) (hC : 0<C) :
    ∀ᶠ k : Nat in atTop, C*(size (ballotStress k)+1:ℝ)^g<recipeLength (ballotStress k) := by
  have ap : 0<ballotSizeBase := by unfold ballotSizeBase; positivity
  have ag : 0<ballotSizeBase^g := Real.rpow_pos_of_pos ap _
  let r := ballotLabelBase/ballotSizeBase^g
  have rp : 1<r := (one_lt_div ag).mpr growth
  have pc : 0<ballotPowerConstant := by norm_num [ballotPowerConstant]
  have ev := geometric_dominates_shifted_power 6 rp (mul_pos hC pc)
  filter_upwards [ev,eventually_ge_atTop (1:Nat)] with k hk hk1
  have posk : 0<k := by omega
  have sizeBound := ballotStress_size_bound k
  have low := ballotStress_real_length k posk
  have factor : (ballotSizeBase^k)^g=(ballotSizeBase^g)^k := by
    rw [←Real.rpow_natCast_mul ap.le, mul_comm (k:ℝ) g,Real.rpow_mul_natCast ap.le]
  have powerSize : (size (ballotStress k)+1:ℝ)^g≤
      (54*k+4:ℝ)^3*(ballotSizeBase^g)^k := by
    have first := Real.rpow_le_rpow (by positivity : 0≤(size (ballotStress k)+1:ℝ)) sizeBound g0
    rw [Real.mul_rpow (by positivity) (pow_nonneg ap.le _),factor] at first
    have rone : (1:ℝ)≤54*k+4 := by
      have nn : (0:ℝ)≤k := by positivity
      linarith
    have bound : (54*k+4:ℝ)^g≤(54*k+4:ℝ)^3 := by
      rw [←Real.rpow_natCast (54*k+4:ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le rone g3
    exact first.trans (mul_le_mul_of_nonneg_right bound (by positivity))
  have ex : r^k*(ballotSizeBase^g)^k=ballotLabelBase^k := by
    dsimp [r]
    rw [div_pow,div_mul_cancel₀ _ (by positivity)]
  have strict := mul_lt_mul_of_pos_right hk (pow_pos ag k)
  rw [ex] at strict
  by_contra hn
  have upper : (recipeLength (ballotStress k):ℝ)≤C*(size (ballotStress k)+1:ℝ)^g := le_of_not_gt hn
  have s := mul_le_mul_of_nonneg_left powerSize hC.le
  have v := mul_le_mul_of_nonneg_left (upper.trans s)
    (by positivity : 0≤(27*k+1:ℝ)^2*(24*k+1:ℝ))
  have poly := mul_le_mul_of_nonneg_left (ballot_power_polynomial_budget k)
    (by positivity : 0≤C*(ballotSizeBase^g)^k)
  nlinarith

end
end WAVLTree
