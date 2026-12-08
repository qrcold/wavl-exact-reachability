import WAVLTree.BinomialStirlingLower

namespace WAVLTree
noncomputable section
open Filter Topology

/-- The proved constant-density padding preserves any fixed logarithmic
loss. This is the same old legal parent and rank interpolation. -/
theorem critical_log_power_transfer (p : Nat) (c0 : ℝ) (hc0 : 0<c0)
    (eventualLower : ∀ᶠ d : Nat in atTop,
      c0*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (size (criticalBallotStress d)+1:ℝ))^p*(recipeLength (criticalBallotStress d):ℝ)) :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^p*(recipeLength t:ℝ) := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 eventualLower
  let start := max D (criticalPaddingMultiplier+2)
  let M : ℝ := 4*(criticalPaddingMultiplier:ℝ)
  have Kpos : 0<criticalPaddingMultiplier := by have h := criticalPaddingMultiplier_properties.1; omega
  have Mp : 0<M := by dsimp [M]; positivity
  have powerPos : 0<M^criticalPolynomialExponent := Real.rpow_pos_of_pos Mp _
  refine ⟨c0/M^criticalPolynomialExponent,div_pos hc0 powerPos,criticalDenseBudget start,?_⟩
  intro n hn
  obtain ⟨k,ks,lo,hi⟩ := increasing_budget_band criticalDenseBudget criticalDenseBudget_pos
    (fun k => (criticalDenseBudget_growth k).1) start (n+1) (by omega)
  have kpadding : criticalPaddingMultiplier+2≤k := (Nat.le_max_right _ _).trans ks
  have kD : D≤k := (Nat.le_max_left _ _).trans ks
  have kp : 0<k := by omega
  obtain ⟨t,valid,sizeEq,retained⟩ := critical_dense_exact_padding k (n+1) kpadding lo hi
  have localLower := hD (2*k) (by omega)
  have core := criticalDenseBudget_core k
  have growth := (criticalDenseBudget_growth k).2
  have budget := criticalDenseBudget_size k kp
  have coreFits : size (criticalBallotStress (2*k))+1≤n+1 := by omega
  have coreFitsR : (size (criticalBallotStress (2*k))+1:ℝ)≤n+1 := by exact_mod_cast coreFits
  have originalBand : (n+1:ℝ)≤M*(size (criticalBallotStress (2*k))+1:ℝ) := by
    have bnat : n+1≤4*criticalDenseBudget k := by omega
    have br : (n+1:ℝ)≤4*(criticalDenseBudget k:ℝ) := by exact_mod_cast bnat
    dsimp [M]
    nlinarith
  have gammaPos : 0≤criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have raised := Real.rpow_le_rpow (by positivity : (0:ℝ)≤n+1) originalBand gammaPos
  rw [Real.mul_rpow Mp.le (by positivity)] at raised
  have divided := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left raised hc0.le) powerPos.le
  have cancellation : c0*(M^criticalPolynomialExponent*
      (size (criticalBallotStress (2*k))+1:ℝ)^criticalPolynomialExponent)/M^criticalPolynomialExponent=
      c0*(size (criticalBallotStress (2*k))+1:ℝ)^criticalPolynomialExponent := by field_simp
  rw [cancellation] at divided
  have logCore : 0≤Real.log (size (criticalBallotStress (2*k))+1:ℝ) :=
    Real.log_nonneg (by norm_cast; omega)
  have logBand := Real.log_le_log (by positivity : (0:ℝ)<size (criticalBallotStress (2*k))+1) coreFitsR
  have logTarget : 0≤Real.log (n+1:ℝ) := logCore.trans logBand
  have raisedLog := pow_le_pow_left₀ (by linarith : (0:ℝ)≤1+Real.log (size (criticalBallotStress (2*k))+1:ℝ))
    (show 1+Real.log (size (criticalBallotStress (2*k))+1:ℝ)≤1+Real.log (n+1:ℝ) by linarith) p
  have retainedR : (recipeLength (criticalBallotStress (2*k)):ℝ)≤recipeLength t := by exact_mod_cast retained
  have transferred := mul_le_mul raisedLog retainedR (by positivity : (0:ℝ)≤recipeLength (criticalBallotStress (2*k)))
    (by positivity : (0:ℝ)≤(1+Real.log (n+1:ℝ))^p)
  refine ⟨t,valid,by omega,?_⟩
  rw [div_mul_eq_mul_div]
  exact divided.trans (localLower.trans transferred)

end
end WAVLTree
