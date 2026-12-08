import WAVLTree.CriticalSqrtDyadicUpper

namespace WAVLTree
noncomputable section
open Filter Topology

/-- A uniform square-root logarithmic improvement at the exact critical
power, proved for every sufficiently large legal target of the old recipe. -/
theorem recipeLength_critical_sqrt_log_upper :
    ∃ C : ℝ, 0<C ∧ ∃ N : Nat, ∀ t : Tree, RankWAVL t → N≤size t →
      (recipeLength t:ℝ)*Real.sqrt (1+Real.log (size t+1:ℝ))≤
        C*(size t+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨D,hD⟩ := recipeLength_critical_sqrt_dyadic
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cp := criticalWalkConstant_properties.1
  have rp := criticalReplayRoot_pos
  have Kp : 0<criticalWalkConstant*criticalDyadicBase := by unfold criticalDyadicBase; positivity
  have Ap : 0<criticalSqrtDyadicConstant := by unfold criticalSqrtDyadicConstant; positivity
  refine ⟨criticalSqrtDyadicConstant*Real.sqrt (1+Real.log 2),by positivity,2^D,?_⟩
  intro t ht hn
  let d := (size t+1).log2
  let W : ℝ := d.sqrt+1
  let S : ℝ := size t+1
  have sp : 0<S := by dsimp [S]; positivity
  have dn : D≤d := by
    by_contra h
    have le : d+1≤D := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) le
    have bad : size t+1<2^(d+1) := Nat.lt_log2_self
    omega
  have powLo : 2^d≤size t+1 := Nat.log2_self_le (by omega)
  have core := hD t ht d dn powLo
  change (recipeLength t:ℝ)*W≤criticalSqrtDyadicConstant*S^criticalPolynomialExponent at core
  have powHi : S≤(2:ℝ)^(d+1) := by
    dsimp [S]
    exact_mod_cast (show size t+1≤2^(d+1) from Nat.le_of_lt Nat.lt_log2_self)
  have logs := Real.log_le_log sp powHi
  rw [Real.log_pow] at logs
  push_cast at logs
  have integerSquare : d+1≤(d.sqrt+1)^2 := by
    have strict : d<(d.sqrt+1)^2 := by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' d
    omega
  have square : (d+1:ℝ)≤W^2 := by dsimp [W]; exact_mod_cast integerSquare
  have coarse : 1+Real.log S≤(1+Real.log 2)*(d+1:ℝ) := by
    have nonnegative : (0:ℝ)≤d := by positivity
    nlinarith
  have factor := mul_le_mul_of_nonneg_left square (show 0≤1+Real.log 2 by linarith)
  have logarithmic : 1+Real.log S≤(1+Real.log 2)*W^2 := coarse.trans factor
  have logS : 0≤Real.log S := Real.log_nonneg (by dsimp [S]; norm_cast; omega)
  have sqrtS := Real.sq_sqrt (show 0≤1+Real.log S by linarith)
  have sqrtTwo := Real.sq_sqrt (show 0≤1+Real.log 2 by linarith)
  have squared := pow_le_pow_left₀ (show 0≤(recipeLength t:ℝ)*W by dsimp [W]; positivity) core 2
  have scaled1 := mul_le_mul_of_nonneg_right logarithmic (sq_nonneg (recipeLength t:ℝ))
  have scaled2 := mul_le_mul_of_nonneg_left squared (show 0≤1+Real.log 2 by linarith)
  have fullSquare : ((recipeLength t:ℝ)*Real.sqrt (1+Real.log S))^2≤
      (criticalSqrtDyadicConstant*Real.sqrt (1+Real.log 2)*S^criticalPolynomialExponent)^2 := by
    rw [mul_pow,mul_pow,mul_pow,sqrtS,sqrtTwo]
    calc
      _ ≤ (1+Real.log 2)*((recipeLength t:ℝ)*W)^2 := by nlinarith only [scaled1]
      _ ≤ (1+Real.log 2)*(criticalSqrtDyadicConstant*S^criticalPolynomialExponent)^2 := scaled2
      _ = _ := by ring
  have rhs : 0≤criticalSqrtDyadicConstant*Real.sqrt (1+Real.log 2)*S^criticalPolynomialExponent := by positivity
  change _≤(criticalSqrtDyadicConstant*Real.sqrt (1+Real.log 2))*S^criticalPolynomialExponent
  nlinarith only [fullSquare,rhs,Real.sqrt_nonneg (1+Real.log S),show (0:ℝ)≤recipeLength t by positivity]

theorem LeftLiftConstruction.critical_sqrt_log_upper :
    ∃ C : ℝ, 0<C ∧ ∃ N : Nat, ∀ target ops ev base costs,
      LeftLiftConstruction target ops ev base costs → RankWAVL target → N≤size target →
        (ops.length:ℝ)*Real.sqrt (1+Real.log (size target+1:ℝ))≤
          C*(size target+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_critical_sqrt_log_upper
  refine ⟨C,hC,N,?_⟩
  intro target ops ev base costs hc ht hn
  rw [hc.exact_length]
  exact hN target ht hn

theorem worstRecipeLength_critical_sqrt_log_upper :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : Nat in atTop,
      (worstRecipeLength n:ℝ)*Real.sqrt (1+Real.log (n+1:ℝ))≤
        C*(n+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_critical_sqrt_log_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [worstRecipeLength_eventually_attained,eventually_ge_atTop N] with n attained hn
  obtain ⟨t,valid,sz,len⟩ := attained
  have upper := hN t valid.1 (by omega)
  simpa only [sz,len] using upper

end
end WAVLTree
