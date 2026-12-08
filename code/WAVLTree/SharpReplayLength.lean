import WAVLTree.BalancedReplayBudget

namespace WAVLTree
noncomputable section

def sharpReplayCoefficient (B : Nat) : ℝ := sharpReplayConstant/(B:ℝ)^lateWindowLogExponent

theorem sharpReplayCoefficient_positive (B : Nat) (Bp : 0<B) : 0<sharpReplayCoefficient B :=
  div_pos sharpReplayConstant_positive (Real.rpow_pos_of_pos (by exact_mod_cast Bp) _)

theorem restore_original_sharp {t : Tree} (ht : RankWAVL t) (B : Nat) (large : 2≤B)
    (small : replayBalancingBarrier B≤Real.sqrt (B/2:Nat)) :
    ((targetLabelParts t 1 0).1:ℝ)≤(2:ℝ)^B*(size t:ℝ)+
      sharpReplayCoefficient B*(criticalTilt⁻¹)^level t*rankSlotDensity t := by
  have sp := criticalTilt_pos
  have Bp : 0<(B:ℝ) := by exact_mod_cast (show 0<B by omega)
  have positive := Real.rpow_pos_of_pos Bp lateWindowLogExponent
  have exactLabels := restore_original_large_normalized ht B
  have bound := originalEligibleKernelFold_balanced ht B large small (level t)
  have source : originalEligibleKernelFold t B 0 (level t)≤sharpReplayCoefficient B*rankSlotDensity t := by
    unfold sharpReplayCoefficient
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ positive).mpr
    exact bound
  have scaled := mul_le_mul_of_nonneg_left source (show 0≤(criticalTilt⁻¹)^level t by positivity)
  nlinarith only [exactLabels,scaled]

theorem restore_original_sharp_fork {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) (B : Nat) (large : 2≤B)
    (small : replayBalancingBarrier B≤Real.sqrt (B/2:Nat)) :
    ((targetLabelParts l 1 0).1:ℝ)≤(2:ℝ)^B*(size l+1:ℝ)*(size r+1:ℝ)+
      sharpReplayCoefficient B*(size l+1:ℝ)*(size r+1:ℝ)*criticalReplayRoot^level l := by
  have labels := restore_original_sharp hl B large small
  have cp := (sharpReplayCoefficient_positive B (by omega)).le
  have square : ((Real.sqrt 2)^level l)^2=(2:ℝ)^level l := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have combine : (criticalTilt⁻¹)^level l=((Real.sqrt 2)^level l)^2*criticalReplayRoot^level l := by
    rw [square,←mul_pow,criticalReplayRoot_identity]
  have weighted : sharpReplayCoefficient B*(criticalTilt⁻¹)^level l*rankSlotDensity l=
      sharpReplayCoefficient B*(size l+1:ℝ)*(Real.sqrt 2)^level l*criticalReplayRoot^level l := by
    rw [combine]
    unfold rankSlotDensity
    have den : (Real.sqrt 2)^level l≠0 := by positivity
    field_simp
    <;> ring
  rw [weighted] at labels
  have sibling : (Real.sqrt 2)^level l≤(size r+1:ℝ) := by simpa only [he] using rankWAVL_sqrt_slots hr
  have raise := mul_le_mul_of_nonneg_right sibling
    (show 0≤sharpReplayCoefficient B*(size l+1:ℝ)*criticalReplayRoot^level l by
      have rp := criticalReplayRoot_pos
      positivity)
  have little : (size l:ℝ)≤(size l+1:ℝ)*(size r+1:ℝ) := by
    have sl : 0≤(size l:ℝ) := by positivity
    have sr : 0≤(size r:ℝ) := by positivity
    nlinarith only [sl,sr]
  have source := mul_le_mul_of_nonneg_left little (show (0:ℝ)≤2^B by positivity)
  nlinarith only [labels,raise,source]

theorem originalRestoreLabels_sharp_factor {t : Tree} (ht : RankWAVL t) (B : Nat) (large : 2≤B)
    (small : replayBalancingBarrier B≤Real.sqrt (B/2:Nat)) :
    (originalRestoreLabels t:ℝ)≤(2:ℝ)^B*(restoreForkCapacity t:ℝ)+
      sharpReplayCoefficient B*(restoreForkCapacity t:ℝ)*criticalReplayRoot^level t := by
  have cp := sharpReplayCoefficient_positive B (by omega)
  have rp := criticalReplayRoot_pos
  induction ht with
  | nil => simp [originalRestoreLabels,restoreForkCapacity]
  | @node key rank l r hl hr el er guard il ir =>
    have ll : level l≤rank+1 := by unfold edge at el; omega
    have rr : level r≤rank+1 := by unfold edge at er; omega
    have lp := pow_le_pow_right₀ criticalReplayRoot_gt_one.le ll
    have rp' := pow_le_pow_right₀ criticalReplayRoot_gt_one.le rr
    have lc := mul_le_mul_of_nonneg_left lp
      (by positivity : 0≤sharpReplayCoefficient B*(restoreForkCapacity l:ℝ))
    have rc := mul_le_mul_of_nonneg_left rp'
      (by positivity : 0≤sharpReplayCoefficient B*(restoreForkCapacity r:ℝ))
    by_cases cover : is22 (.node key rank l r)
    · have eq : level l=level r := by have a:=cover.1; have b:=cover.2; omega
      have labels := restore_original_sharp_fork hl hr eq B large small
      have lift := mul_le_mul_of_nonneg_left lp
        (by positivity : 0≤sharpReplayCoefficient B*(size l+1:ℝ)*(size r+1:ℝ))
      simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_left cover,Nat.cast_add,Nat.cast_mul,Nat.cast_one,level]
      nlinarith only [il,ir,lc,rc,labels,lift]
    · simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_right cover,Nat.cast_add,add_zero,level]
      nlinarith only [il,ir,lc,rc]

/-- A sharper cutoff theorem for the SAME complete original recipe. The
rank/slot fork capacity and the NIL remainder are the protected old ones. -/
theorem recipeLength_sharp_cutoff {t : Tree} (ht : RankWAVL t) (B : Nat) (large : 2≤B)
    (small : replayBalancingBarrier B≤Real.sqrt (B/2:Nat)) :
    (recipeLength t:ℝ)≤((2:ℝ)^B+2)*(size t+1:ℝ)^2+
      sharpReplayCoefficient B*criticalDyadicBase*(size t+1:ℝ)^criticalPolynomialExponent := by
  have exactL : (recipeLength t:ℝ)=(size t:ℝ)+2*(originalRestoreLabels t:ℝ)+2*(nilRestoreLabels t:ℝ) := by
    exact_mod_cast (recipeLength_original_remainder ht).1
  have orig := originalRestoreLabels_sharp_factor ht B large small
  have cap : 2*(restoreForkCapacity t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by exact_mod_cast restoreForkCapacity_bound t
  have aux : 2*(nilRestoreLabels t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by exact_mod_cast nilRestoreLabels_quadratic ht
  have sizeBound : (size t:ℝ)*(size t+1:ℝ)≤(size t+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤size t by positivity]
  have source := mul_le_mul_of_nonneg_left (cap.trans sizeBound) (show (0:ℝ)≤2^B by positivity)
  have cp := sharpReplayCoefficient_positive B (by omega)
  have rp := criticalReplayRoot_pos
  have bound := mul_le_mul_of_nonneg_left (cap.trans sizeBound)
    (show 0≤sharpReplayCoefficient B*criticalReplayRoot^level t by positivity)
  have mass := mul_le_mul_of_nonneg_left (critical_rank_mass_real ht) cp.le
  nlinarith only [exactL,orig,cap,aux,source,bound,mass]

end
end WAVLTree
