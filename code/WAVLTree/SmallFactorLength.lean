import WAVLTree.SmallFactorOriginalLabels

namespace WAVLTree
noncomputable section

theorem critical_walk_fork {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) :
    (criticalTilt⁻¹)^level l*originalWalkAt criticalTilt l≤
      criticalWalkConstant*(size l+1:ℝ)*(size r+1:ℝ)*criticalReplayRoot^level l := by
  have sp := criticalTilt_pos
  have cp := criticalWalkConstant_properties.1
  have dp := criticalSourceShift_pos
  have rp := criticalReplayRoot_pos
  have den : 0<(Real.sqrt 2)^level l := by positivity
  have walk := originalWalkAt_critical_density hl
  have mass := criticalTargetMass_le_density hl
  have energy : originalWalkAt criticalTilt l≤
      criticalWalkConstant*((size l+1:ℝ)/(Real.sqrt 2)^level l) := by
    nlinarith [mul_le_mul_of_nonneg_left mass cp.le]
  have scaled := mul_le_mul_of_nonneg_left energy (by positivity : 0≤(criticalTilt⁻¹)^level l)
  have square : ((Real.sqrt 2)^level l)^2=(2:ℝ)^level l := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have combine : (criticalTilt⁻¹)^level l=((Real.sqrt 2)^level l)^2*criticalReplayRoot^level l := by
    rw [square,←mul_pow,criticalReplayRoot_identity]
  have eq : (criticalTilt⁻¹)^level l*
      (criticalWalkConstant*((size l+1:ℝ)/(Real.sqrt 2)^level l))=
      criticalWalkConstant*(size l+1:ℝ)*(Real.sqrt 2)^level l*criticalReplayRoot^level l := by
    rw [combine]
    field_simp
  rw [eq] at scaled
  have sibling : (Real.sqrt 2)^level l≤(size r+1:ℝ) := by
    simpa only [he] using rankWAVL_sqrt_slots hr
  have charge := mul_le_mul_of_nonneg_right sibling
    (by positivity : 0≤criticalWalkConstant*(size l+1:ℝ)*criticalReplayRoot^level l)
  nlinarith

theorem originalRestoreLabels_small_factor {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (sourceBound : ∀ m k : Nat, (m.choose k:ℝ)≤A+ε*(criticalTilt⁻¹)^k*(1+criticalTilt)^m)
    {t : Tree} (ht : RankWAVL t) :
    (originalRestoreLabels t:ℝ)≤A*(restoreForkCapacity t:ℝ)+
      ε*criticalWalkConstant*(restoreForkCapacity t:ℝ)*criticalReplayRoot^level t := by
  have rp := criticalReplayRoot_pos
  have cp := criticalWalkConstant_properties.1
  induction ht with
  | nil => simp [originalRestoreLabels,restoreForkCapacity]
  | @node key rank l r hl hr el er guard il ir =>
      have ll : level l≤rank+1 := by unfold edge at el; omega
      have rr : level r≤rank+1 := by unfold edge at er; omega
      have lp := pow_le_pow_right₀ criticalReplayRoot_gt_one.le ll
      have rp' := pow_le_pow_right₀ criticalReplayRoot_gt_one.le rr
      have lc := mul_le_mul_of_nonneg_left lp (by positivity : 0≤ε*criticalWalkConstant*(restoreForkCapacity l:ℝ))
      have rc := mul_le_mul_of_nonneg_left rp' (by positivity : 0≤ε*criticalWalkConstant*(restoreForkCapacity r:ℝ))
      by_cases h22 : is22 (.node key rank l r)
      · have eq : level l=level r := by have a := h22.1; have b := h22.2; omega
        have labels := restore_original_small_factor criticalTilt_pos sourceBound hl
        have walk := critical_walk_fork hl hr eq
        have weighted := mul_le_mul_of_nonneg_left walk hε
        have lift := mul_le_mul_of_nonneg_left lp
          (by positivity : 0≤ε*criticalWalkConstant*(size l+1:ℝ)*(size r+1:ℝ))
        have small : A*(size l:ℝ)≤A*(size l+1:ℝ)*(size r+1:ℝ) := by
          have sr : (0:ℝ)≤size r := by positivity
          have sl : (0:ℝ)≤size l := by positivity
          have raw : (size l:ℝ)≤(size l+1:ℝ)*(size r+1:ℝ) := by nlinarith
          have scaled := mul_le_mul_of_nonneg_left raw hA
          nlinarith
        simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_left h22,
          Nat.cast_add,Nat.cast_mul,Nat.cast_one,level]
        nlinarith
      · simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_right h22,
          Nat.cast_add,add_zero,level]
        nlinarith

theorem recipeLength_small_factor_structural {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (sourceBound : ∀ m k : Nat, (m.choose k:ℝ)≤A+ε*(criticalTilt⁻¹)^k*(1+criticalTilt)^m)
    {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤(A+2)*(size t+1:ℝ)^2+
      ε*criticalWalkConstant*(size t+1:ℝ)^2*criticalReplayRoot^level t := by
  have exactL : (recipeLength t:ℝ)=(size t:ℝ)+2*(originalRestoreLabels t:ℝ)+
      2*(nilRestoreLabels t:ℝ) := by exact_mod_cast (recipeLength_original_remainder ht).1
  have orig := originalRestoreLabels_small_factor hA hε sourceBound ht
  have cap : 2*(restoreForkCapacity t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast restoreForkCapacity_bound t
  have aux : 2*(nilRestoreLabels t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast nilRestoreLabels_quadratic ht
  have smaller : (size t:ℝ)*(size t+1:ℝ)≤(size t+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤size t by positivity]
  have acap := mul_le_mul_of_nonneg_left (cap.trans smaller) hA
  have ocap := mul_le_mul_of_nonneg_left (cap.trans smaller)
    (by have := criticalWalkConstant_properties.1; have := criticalReplayRoot_pos; positivity : 0≤ε*criticalWalkConstant*criticalReplayRoot^level t)
  nlinarith

theorem critical_rank_mass_real {t : Tree} (ht : RankWAVL t) :
    (size t+1:ℝ)^2*criticalReplayRoot^level t≤
      criticalDyadicBase*(size t+1:ℝ)^criticalPolynomialExponent := by
  let n := size t+1
  let d := n.log2+1
  have npos : n≠0 := by dsimp [n]; omega
  have hn : size t+1≤2^d := Nat.le_of_lt Nat.lt_log2_self
  have band : 2^d≤2*n := by
    have h := Nat.log2_self_le npos
    dsimp [d]
    rw [Nat.pow_succ]
    omega
  have hlevel := target_level_dyadic_sharp ht d hn
  have hsize : (size t+1:ℝ)≤(2:ℝ)^d := by exact_mod_cast hn
  have sizeP := pow_le_pow_left₀ (by positivity : 0≤(size t+1:ℝ)) hsize 2
  have levelP := pow_le_pow_right₀ criticalReplayRoot_gt_one.le hlevel
  have all := mul_le_mul sizeP levelP (by have := criticalReplayRoot_pos; positivity) (by positivity : 0≤((2:ℝ)^d)^2)
  have factor : ((2:ℝ)^d)^2*criticalReplayRoot^(2*d)=criticalDyadicBase^d := by
    have first : ((2:ℝ)^d)^2=((2:ℝ)^2)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [first,pow_mul,←mul_pow]
    unfold criticalDyadicBase
    norm_num
  rw [factor] at all
  have power : ((2:ℝ)^d)^criticalPolynomialExponent=criticalDyadicBase^d := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (d:ℝ) criticalPolynomialExponent,
      Real.rpow_mul_natCast (by norm_num),two_rpow_criticalExponent]
  have br : (2:ℝ)^d≤2*(size t+1:ℝ) := by exact_mod_cast band
  have bound := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^d) br
    (by linarith [criticalPolynomialExponent_gt_two] : 0≤criticalPolynomialExponent)
  rw [power,Real.mul_rpow (by norm_num) (by positivity),two_rpow_criticalExponent] at bound
  exact all.trans bound

theorem recipeLength_small_factor_real {A ε : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (sourceBound : ∀ m k : Nat, (m.choose k:ℝ)≤A+ε*(criticalTilt⁻¹)^k*(1+criticalTilt)^m)
    {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤(A+2)*(size t+1:ℝ)^2+
      ε*(criticalWalkConstant*criticalDyadicBase)*(size t+1:ℝ)^criticalPolynomialExponent := by
  have original := recipeLength_small_factor_structural hA hε sourceBound ht
  have raise := mul_le_mul_of_nonneg_left (critical_rank_mass_real ht)
    (by have := criticalWalkConstant_properties.1; positivity : 0≤ε*criticalWalkConstant)
  nlinarith

end
end WAVLTree
