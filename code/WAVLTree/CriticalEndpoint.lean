import WAVLTree.SmallFactorLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace WAVLTree
noncomputable section
open Filter Topology

/-- The endpoint upper bound is uniformly little-o over all legal targets.
The unbounded replay count cannot keep a positive binomial point mass. -/
theorem recipeLength_critical_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ N : Nat, ∀ t : Tree, RankWAVL t → N≤size t →
      (recipeLength t:ℝ)≤ε*(size t+1:ℝ)^criticalPolynomialExponent := by
  let K : ℝ := criticalWalkConstant*criticalDyadicBase
  have cp := criticalWalkConstant_properties.1
  have rp := criticalReplayRoot_pos
  have Kpos : 0<K := by dsimp [K,criticalDyadicBase]; positivity
  let δ : ℝ := ε/(2*K)
  have δpos : 0<δ := by dsimp [δ]; positivity
  have cancel : δ*K=ε/2 := by dsimp [δ]; field_simp
  obtain ⟨B,source⟩ := choose_small_factor criticalTilt criticalTilt_pos δ δpos
  have natSlots : Tendsto (fun n : Nat => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n : Nat => show (n:ℝ)≤n+1 by linarith) tendsto_natCast_atTop_atTop
  have decay := (tendsto_rpow_neg_atTop (show 0<criticalPolynomialExponent-2 by linarith [criticalPolynomialExponent_gt_two])).comp natSlots
  have scaled := decay.const_mul ((2:ℝ)^B+2)
  simp only [mul_zero,neg_sub] at scaled
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.mp scaled).2 (ε/2) (by positivity))
  refine ⟨N,?_⟩
  intro t ht hn
  have small := hN (size t) hn
  simp only [Function.comp_apply] at small
  have global := recipeLength_small_factor_real (by positivity : 0≤(2:ℝ)^B) δpos.le source ht
  change (recipeLength t:ℝ)≤((2:ℝ)^B+2)*(size t+1:ℝ)^2+δ*K*(size t+1:ℝ)^criticalPolynomialExponent at global
  rw [cancel] at global
  have np : 0<(size t+1:ℝ) := by positivity
  have pp : 0<(size t+1:ℝ)^criticalPolynomialExponent := Real.rpow_pos_of_pos np _
  have product : (size t+1:ℝ)^(2-criticalPolynomialExponent)*(size t+1:ℝ)^criticalPolynomialExponent=(size t+1:ℝ)^2 := by
    rw [←Real.rpow_add np,sub_add_cancel]
    exact Real.rpow_natCast _ 2
  have weighted := mul_lt_mul_of_pos_right small pp
  rw [mul_assoc,product] at weighted
  nlinarith

theorem LeftLiftConstruction.critical_little_o (ε : ℝ) (hε : 0<ε) :
    ∃ N : Nat, ∀ target ops ev base costs,
      LeftLiftConstruction target ops ev base costs → RankWAVL target → N≤size target →
      (ops.length:ℝ)≤ε*(size target+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨N,hN⟩ := recipeLength_critical_little_o ε hε
  refine ⟨N,?_⟩
  intro target ops ev base costs hc ht hn
  rw [hc.exact_length]
  exact hN target ht hn

/-- There is no pure-power Theta law, even though the optimal polynomial
index is exactly criticalPolynomialExponent. Both sides use exact size. -/
theorem no_pure_power_worst_case :
    ¬∃ g c C : ℝ, 0≤g ∧ 0<c ∧ 0<C ∧ ∃ N : Nat,
      (∀ t : Tree, WAVL t → N≤size t → (recipeLength t:ℝ)≤C*(size t+1:ℝ)^g) ∧
      (∀ n : Nat, N≤n → ∃ t, WAVL t ∧ size t=n ∧ c*(n+1:ℝ)^g≤recipeLength t) := by
  rintro ⟨g,c,C,hg,hc,hC,N,upper,lower⟩
  by_cases below : g<criticalPolynomialExponent
  · obtain ⟨M,hM⟩ := critical_exact_size_power_lower hg below C hC
    let n := max N M
    obtain ⟨t,valid,sz,large⟩ := hM n (Nat.le_max_right N M)
    have small := upper t valid (by rw [sz]; exact Nat.le_max_left N M)
    rw [sz] at small
    linarith
  · obtain ⟨M,hM⟩ := recipeLength_critical_little_o (c/2) (by positivity)
    let n := max N M
    obtain ⟨t,valid,sz,large⟩ := lower n (Nat.le_max_left N M)
    have small := hM t valid.1 (by rw [sz]; exact Nat.le_max_right N M)
    rw [sz] at small
    have baseOne : (1:ℝ)≤n+1 := by
      have nonnegative : (0:ℝ)≤n := by positivity
      linarith
    have powers := Real.rpow_le_rpow_of_exponent_le baseOne (le_of_not_gt below)
    have positive : 0<(n+1:ℝ)^criticalPolynomialExponent := Real.rpow_pos_of_pos (by positivity) _
    nlinarith [mul_le_mul_of_nonneg_left powers hc.le]

end
end WAVLTree
