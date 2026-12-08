import WAVLTree.GlobalReplayLabels

namespace WAVLTree
noncomputable section

def replayTailConstant : ℝ := criticalWalkConstant*replaySurvivalBudget^(1-criticalDensityPower)
def replayTailCoefficient (B : Nat) : ℝ :=
  (16/(B.sqrt+1:ℝ))/(Real.sqrt (B:ℝ))^(1-criticalDensityPower)

theorem replayTailConstant_positive : 0<replayTailConstant := by
  unfold replayTailConstant
  exact mul_pos criticalWalkConstant_properties.1 (Real.rpow_pos_of_pos replaySurvivalBudget_positive _)

theorem replayTailCoefficient_positive (B : Nat) (Bp : 0<B) : 0<replayTailCoefficient B := by
  unfold replayTailCoefficient
  have root : 0<Real.sqrt (B:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Bp)
  exact div_pos (by positivity) (Real.rpow_pos_of_pos root _)

theorem restore_original_tail {t : Tree} (ht : RankWAVL t) (B : Nat) :
    ((targetLabelParts t 1 0).1:ℝ)≤(2:ℝ)^B*(size t:ℝ)+
      (16/(B.sqrt+1:ℝ))*(criticalTilt⁻¹)^level t*globalReplaySourceTail t B := by
  simpa only [Nat.add_sub_cancel,Nat.sub_zero,pow_zero,mul_one] using target_original_parts_tail ht B 1 0 (by omega)

theorem restore_original_tail_fork {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) (B : Nat) (Bp : 0<B) :
    ((targetLabelParts l 1 0).1:ℝ)≤(2:ℝ)^B*(size l+1:ℝ)*(size r+1:ℝ)+
      replayTailCoefficient B*replayTailConstant*(size l+1:ℝ)*(size r+1:ℝ)*criticalReplayRoot^level l := by
  have sp := criticalTilt_pos
  let W : ℝ := (Real.sqrt (B:ℝ))^(1-criticalDensityPower)
  have wp : 0<W := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast Bp)) _
  have decay := globalReplaySourceTail_decay hl B Bp
  change globalReplaySourceTail l B*W≤replayTailConstant*rankSlotDensity l at decay
  have tail : globalReplaySourceTail l B≤(replayTailConstant/W)*rankSlotDensity l := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ wp).mpr
    convert decay using 1 <;> ring
  have scaled := mul_le_mul_of_nonneg_left tail (show 0≤(criticalTilt⁻¹)^level l by positivity)
  have den : 0<(Real.sqrt 2)^level l := by positivity
  have square : ((Real.sqrt 2)^level l)^2=(2:ℝ)^level l := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have combine : (criticalTilt⁻¹)^level l=((Real.sqrt 2)^level l)^2*criticalReplayRoot^level l := by
    rw [square,←mul_pow,criticalReplayRoot_identity]
  have weighted : (criticalTilt⁻¹)^level l*globalReplaySourceTail l B≤
      (replayTailConstant/W)*(size l+1:ℝ)*(Real.sqrt 2)^level l*criticalReplayRoot^level l := by
    convert scaled using 1
    rw [combine]
    unfold rankSlotDensity
    field_simp
    <;> ring
  have sibling : (Real.sqrt 2)^level l≤(size r+1:ℝ) := by
    simpa only [he] using rankWAVL_sqrt_slots hr
  have raise := mul_le_mul_of_nonneg_right sibling
    (show 0≤(replayTailConstant/W)*(size l+1:ℝ)*criticalReplayRoot^level l by
      have h := replayTailConstant_positive
      have h := criticalReplayRoot_pos
      positivity)
  have eps : 0≤16/(B.sqrt+1:ℝ) := by positivity
  have paid := mul_le_mul_of_nonneg_left (weighted.trans (by convert raise using 1 <;> ring)) eps
  have labels := restore_original_tail hl B
  have small : (size l:ℝ)≤(size l+1:ℝ)*(size r+1:ℝ) := by
    have sl : (0:ℝ)≤size l := by positivity
    have sr : (0:ℝ)≤size r := by positivity
    nlinarith
  have source := mul_le_mul_of_nonneg_left small (show (0:ℝ)≤2^B by positivity)
  have ratio : (16/(B.sqrt+1:ℝ))*(replayTailConstant/W)=replayTailCoefficient B*replayTailConstant := by
    unfold replayTailCoefficient
    dsimp [W]
    ring
  have ratioScaled := congrArg (fun z : ℝ => z*(size l+1:ℝ)*(size r+1:ℝ)*criticalReplayRoot^level l) ratio
  nlinarith only [labels,paid,source,ratioScaled]

theorem originalRestoreLabels_tail_factor {t : Tree} (ht : RankWAVL t) (B : Nat) (Bp : 0<B) :
    (originalRestoreLabels t:ℝ)≤(2:ℝ)^B*(restoreForkCapacity t:ℝ)+
      replayTailCoefficient B*replayTailConstant*(restoreForkCapacity t:ℝ)*criticalReplayRoot^level t := by
  have rp := criticalReplayRoot_pos
  have cp := replayTailConstant_positive
  have ep := replayTailCoefficient_positive B Bp
  induction ht with
  | nil => simp [originalRestoreLabels,restoreForkCapacity]
  | @node key rank l r hl hr el er guard il ir =>
    have ll : level l≤rank+1 := by unfold edge at el; omega
    have rr : level r≤rank+1 := by unfold edge at er; omega
    have lp := pow_le_pow_right₀ criticalReplayRoot_gt_one.le ll
    have rp' := pow_le_pow_right₀ criticalReplayRoot_gt_one.le rr
    have lc := mul_le_mul_of_nonneg_left lp
      (by positivity : 0≤replayTailCoefficient B*replayTailConstant*(restoreForkCapacity l:ℝ))
    have rc := mul_le_mul_of_nonneg_left rp'
      (by positivity : 0≤replayTailCoefficient B*replayTailConstant*(restoreForkCapacity r:ℝ))
    by_cases h22 : is22 (.node key rank l r)
    · have eq : level l=level r := by have a:=h22.1; have b:=h22.2; omega
      have labels := restore_original_tail_fork hl hr eq B Bp
      have lift := mul_le_mul_of_nonneg_left lp
        (by positivity : 0≤replayTailCoefficient B*replayTailConstant*(size l+1:ℝ)*(size r+1:ℝ))
      simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_left h22,Nat.cast_add,Nat.cast_mul,Nat.cast_one,level]
      nlinarith only [il,ir,lc,rc,labels,lift]
    · simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_right h22,Nat.cast_add,add_zero,level]
      nlinarith only [il,ir,lc,rc]

/-- Quantitative global cutoff for the SAME complete original recipe. -/
theorem recipeLength_global_tail_cutoff {t : Tree} (ht : RankWAVL t) (B : Nat) (Bp : 0<B) :
    (recipeLength t:ℝ)≤((2:ℝ)^B+2)*(size t+1:ℝ)^2+
      replayTailCoefficient B*(replayTailConstant*criticalDyadicBase)*(size t+1:ℝ)^criticalPolynomialExponent := by
  have exactL : (recipeLength t:ℝ)=(size t:ℝ)+2*(originalRestoreLabels t:ℝ)+2*(nilRestoreLabels t:ℝ) := by
    exact_mod_cast (recipeLength_original_remainder ht).1
  have orig := originalRestoreLabels_tail_factor ht B Bp
  have cap : 2*(restoreForkCapacity t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by exact_mod_cast restoreForkCapacity_bound t
  have aux : 2*(nilRestoreLabels t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by exact_mod_cast nilRestoreLabels_quadratic ht
  have small : (size t:ℝ)*(size t+1:ℝ)≤(size t+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤size t by positivity]
  have source := mul_le_mul_of_nonneg_left (cap.trans small) (show (0:ℝ)≤2^B by positivity)
  have ep := replayTailCoefficient_positive B Bp
  have cp := replayTailConstant_positive
  have rp := criticalReplayRoot_pos
  have bound := mul_le_mul_of_nonneg_left (cap.trans small)
    (show 0≤replayTailCoefficient B*replayTailConstant*criticalReplayRoot^level t by positivity)
  have mass := mul_le_mul_of_nonneg_left (critical_rank_mass_real ht)
    (show 0≤replayTailCoefficient B*replayTailConstant by positivity)
  nlinarith only [exactL,orig,cap,aux,source,bound,mass]

end
end WAVLTree
