import WAVLTree.CriticalConstantPadding

namespace WAVLTree
noncomputable section
open Filter Topology

/-- A uniform positive constant at the critical power, with an explicit
cubic logarithmic loss, for every sufficiently large exact size. -/
theorem critical_exact_size_log_cubic_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤
          (1+Real.log (n+1:ℝ))^3*(recipeLength t:ℝ) := by
  obtain ⟨c0,hc0,eventualLower⟩ := criticalBallotStress_log_cubic_lower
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
  have numerator := mul_le_mul_of_nonneg_left raised hc0.le
  have divided := div_le_div_of_nonneg_right numerator powerPos.le
  have cancellation : c0*(M^criticalPolynomialExponent*
      (size (criticalBallotStress (2*k))+1:ℝ)^criticalPolynomialExponent)/M^criticalPolynomialExponent=
      c0*(size (criticalBallotStress (2*k))+1:ℝ)^criticalPolynomialExponent := by field_simp
  rw [cancellation] at divided
  have logCore : 0≤Real.log (size (criticalBallotStress (2*k))+1:ℝ) :=
    Real.log_nonneg (by norm_cast; omega)
  have logBand := Real.log_le_log (by positivity : (0:ℝ)<size (criticalBallotStress (2*k))+1) coreFitsR
  have logTarget : 0≤Real.log (n+1:ℝ) := logCore.trans logBand
  have cube := pow_le_pow_left₀ (by linarith : (0:ℝ)≤1+Real.log (size (criticalBallotStress (2*k))+1:ℝ))
    (show 1+Real.log (size (criticalBallotStress (2*k))+1:ℝ)≤1+Real.log (n+1:ℝ) by linarith) 3
  have retainedR : (recipeLength (criticalBallotStress (2*k)):ℝ)≤recipeLength t := by exact_mod_cast retained
  have transferred := mul_le_mul cube retainedR (by positivity : (0:ℝ)≤recipeLength (criticalBallotStress (2*k)))
    (by positivity : (0:ℝ)≤(1+Real.log (n+1:ℝ))^3)
  refine ⟨t,valid,by omega,?_⟩
  rw [div_mul_eq_mul_div]
  exact divided.trans (localLower.trans transferred)

theorem critical_exact_size_actual_log_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
        LeftLiftConstruction t ops ev base costs ∧
        OriginalSpaceWitness t ops ev base costs states ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^3*(ops.length:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_cubic_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,sizeEq,large⟩ := hN n hn
  obtain ⟨ops,ev,base,costs,states,hcon,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨t,ops,ev,base,costs,states,valid,sizeEq,hcon,hw,by rwa [he]⟩

theorem worstRecipeLength_log_cubic_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : Nat in atTop,
      c*(n+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (n+1:ℝ))^3*(worstRecipeLength n:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_cubic_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,large⟩ := hN n hn
  have maximal := recipeLength_le_worst valid
  rw [sz] at maximal
  have mr : (recipeLength t:ℝ)≤worstRecipeLength n := by exact_mod_cast maximal
  have logn : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  exact large.trans (mul_le_mul_of_nonneg_left mr (by positivity))

end
end WAVLTree
