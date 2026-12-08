import WAVLTree.CriticalForkBound

namespace WAVLTree
noncomputable section

theorem originalRestoreLabels_critical_capacity {t : Tree} (ht : RankWAVL t) :
    (originalRestoreLabels t:ℝ)≤criticalWalkConstant*(restoreForkCapacity t:ℝ)*
      criticalReplayRoot^level t := by
  have rp := criticalReplayRoot_pos
  have cp := criticalWalkConstant_properties.1
  induction ht with
  | nil => simp [originalRestoreLabels,restoreForkCapacity]
  | @node key rank l r hl hr el er guard il ir =>
      have ll : level l≤rank+1 := by unfold edge at el; omega
      have rr : level r≤rank+1 := by unfold edge at er; omega
      have lp := pow_le_pow_right₀ criticalReplayRoot_gt_one.le ll
      have rp' := pow_le_pow_right₀ criticalReplayRoot_gt_one.le rr
      have lc := mul_le_mul_of_nonneg_left lp (by positivity : 0≤criticalWalkConstant*(restoreForkCapacity l:ℝ))
      have rc := mul_le_mul_of_nonneg_left rp' (by positivity : 0≤criticalWalkConstant*(restoreForkCapacity r:ℝ))
      by_cases h22 : is22 (.node key rank l r)
      · have eq : level l=level r := by have a := h22.1; have b := h22.2; omega
        have charge := restore_original_critical_fork hl hr eq
        have lift := mul_le_mul_of_nonneg_left lp
          (by positivity : 0≤criticalWalkConstant*(size l+1:ℝ)*(size r+1:ℝ))
        simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_left h22,
          Nat.cast_add,Nat.cast_mul,Nat.cast_one,level]
        nlinarith
      · simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_right h22,
          Nat.cast_add,add_zero,level]
        nlinarith

theorem recipeLength_critical_structural_upper {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤(criticalWalkConstant+2)*(size t+1:ℝ)^2*criticalReplayRoot^level t := by
  have cp := criticalWalkConstant_properties.1
  have rp := criticalReplayRoot_pos
  have exactL : (recipeLength t:ℝ)=(size t:ℝ)+2*(originalRestoreLabels t:ℝ)+
      2*(nilRestoreLabels t:ℝ) := by exact_mod_cast (recipeLength_original_remainder ht).1
  have orig := originalRestoreLabels_critical_capacity ht
  have cap : 2*(restoreForkCapacity t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast restoreForkCapacity_bound t
  have aux : 2*(nilRestoreLabels t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast nilRestoreLabels_quadratic ht
  have ocap := mul_le_mul_of_nonneg_right cap
    (by positivity : 0≤criticalWalkConstant*criticalReplayRoot^level t)
  have weight : 1≤criticalReplayRoot^level t := one_le_pow₀ criticalReplayRoot_gt_one.le
  have wp : 0≤criticalReplayRoot^level t := by positivity
  have base := mul_le_mul_of_nonneg_left weight (sq_nonneg (size t+1:ℝ))
  have small : (size t:ℝ)*(size t+1:ℝ)≤(size t+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤size t by positivity]
  have scaled := mul_le_mul_of_nonneg_right small
    (by positivity : 0≤criticalWalkConstant*criticalReplayRoot^level t)
  nlinarith

def criticalDyadicBase : ℝ := 4*criticalReplayRoot^2

theorem two_rpow_criticalExponent : (2:ℝ)^criticalPolynomialExponent=criticalDyadicBase := by
  have sp := criticalTilt_pos
  have eq : criticalPolynomialExponent=Real.logb 2 criticalTilt*(-2) := by
    unfold criticalPolynomialExponent
    ring
  rw [eq,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_logb (by norm_num) (by norm_num) sp]
  have dyadic : criticalDyadicBase=(criticalTilt⁻¹)^2 := by
    unfold criticalDyadicBase
    rw [show 4*criticalReplayRoot^2=(2*criticalReplayRoot)^2 by ring,criticalReplayRoot_identity]
  rw [dyadic,Real.rpow_neg sp.le,show (2:ℝ)=((2:Nat):ℝ) by norm_num,Real.rpow_natCast,inv_pow]

theorem recipeLength_critical_dyadic {t : Tree} (ht : RankWAVL t) (d : Nat)
    (hn : size t+1≤2^d) : (recipeLength t:ℝ)≤(criticalWalkConstant+2)*criticalDyadicBase^d := by
  have rp := criticalReplayRoot_pos
  have cp := criticalWalkConstant_properties.1
  have bound := recipeLength_critical_structural_upper ht
  have hlevel := target_level_dyadic_sharp ht d hn
  have hsize : (size t+1:ℝ)≤(2:ℝ)^d := by exact_mod_cast hn
  have sizeP := pow_le_pow_left₀ (by positivity : 0≤(size t+1:ℝ)) hsize 2
  have levelP := pow_le_pow_right₀ criticalReplayRoot_gt_one.le hlevel
  have all := mul_le_mul sizeP levelP (by positivity) (by positivity : 0≤((2:ℝ)^d)^2)
  have factor : ((2:ℝ)^d)^2*criticalReplayRoot^(2*d)=criticalDyadicBase^d := by
    have first : ((2:ℝ)^d)^2=((2:ℝ)^2)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [first,pow_mul,←mul_pow]
    unfold criticalDyadicBase
    norm_num
  rw [factor] at all
  have scaled := mul_le_mul_of_nonneg_left all (by positivity : 0≤criticalWalkConstant+2)
  nlinarith

/-- The exponent is the uniquely defined critical entropy/tilt value.
All constants are uniform in the ORIGINAL target and its construction witness. -/
theorem recipeLength_critical_real_upper {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤((criticalWalkConstant+2)*criticalDyadicBase)*
      (size t+1:ℝ)^criticalPolynomialExponent := by
  let n := size t+1
  let d := n.log2+1
  have npos : n≠0 := by dsimp [n]; omega
  have hn : size t+1≤2^d := Nat.le_of_lt Nat.lt_log2_self
  have band : 2^d≤2*n := by
    have h := Nat.log2_self_le npos
    dsimp [d]
    rw [Nat.pow_succ]
    omega
  have base := recipeLength_critical_dyadic ht d hn
  have power : ((2:ℝ)^d)^criticalPolynomialExponent=criticalDyadicBase^d := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (d:ℝ) criticalPolynomialExponent,
      Real.rpow_mul_natCast (by norm_num),two_rpow_criticalExponent]
  have br : (2:ℝ)^d≤2*(size t+1:ℝ) := by exact_mod_cast band
  have bound := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^d) br
    (by linarith [criticalPolynomialExponent_gt_two] : 0≤criticalPolynomialExponent)
  rw [power,Real.mul_rpow (by norm_num) (by positivity),two_rpow_criticalExponent] at bound
  have scaled := mul_le_mul_of_nonneg_left bound
    (by linarith [criticalWalkConstant_properties.1] : 0≤criticalWalkConstant+2)
  nlinarith

theorem LeftLiftConstruction.critical_real_upper {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target) :
    (ops.length:ℝ)≤((criticalWalkConstant+2)*criticalDyadicBase)*
      (size target+1:ℝ)^criticalPolynomialExponent := by
  rw [hc.exact_length]
  exact recipeLength_critical_real_upper ht

end
end WAVLTree
