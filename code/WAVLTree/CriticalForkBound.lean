import WAVLTree.CriticalPotential

namespace WAVLTree
noncomputable section

def criticalReplayRoot : ℝ := (2*criticalTilt)⁻¹

theorem criticalReplayRoot_gt_one : 1<criticalReplayRoot := by
  have sp := criticalTilt_pos
  have high := criticalTilt_bounds.2
  unfold criticalReplayRoot
  exact (one_lt_inv₀ (by positivity : 0<2*criticalTilt)).mpr (by linarith)

theorem criticalReplayRoot_pos : 0<criticalReplayRoot := lt_trans (by norm_num) criticalReplayRoot_gt_one

theorem criticalReplayRoot_identity : 2*criticalReplayRoot=criticalTilt⁻¹ := by
  have sp := criticalTilt_pos
  unfold criticalReplayRoot
  field_simp

theorem rankWAVL_sqrt_slots {t : Tree} (ht : RankWAVL t) :
    (Real.sqrt 2)^level t≤(size t+1:ℝ) := by
  have h : (2:ℝ)^level t≤(size t+1:ℝ)^2 := by exact_mod_cast rankWAVL_level_slots_square ht
  have square : ((Real.sqrt 2)^level t)^2=(2:ℝ)^level t := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have pos : 0≤(Real.sqrt 2)^level t := by positivity
  have nn : 0≤(size t+1:ℝ) := by positivity
  nlinarith

theorem criticalTargetMass_density (t : Tree) :
    criticalTargetMass t=((size t+1:ℝ)/(Real.sqrt 2)^level t)^criticalDensityPower := by
  have sqrtp : 0<Real.sqrt 2 := by positivity
  have swap : ((Real.sqrt 2)^level t)^criticalDensityPower=
      ((Real.sqrt 2)^criticalDensityPower)^level t := by
    rw [←Real.rpow_natCast_mul sqrtp.le,mul_comm (level t:ℝ) criticalDensityPower,
      Real.rpow_mul_natCast sqrtp.le]
  have rank : criticalRankRatio=((Real.sqrt 2)^criticalDensityPower)⁻¹ := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [criticalRankRatio,←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  rw [Real.div_rpow (by positivity) (by positivity),swap]
  unfold criticalTargetMass
  rw [rank,inv_pow,div_eq_mul_inv]

theorem criticalTargetMass_le_density {t : Tree} (ht : RankWAVL t) :
    criticalTargetMass t≤(size t+1:ℝ)/(Real.sqrt 2)^level t := by
  have den : 0<(Real.sqrt 2)^level t := by positivity
  have density : 1≤(size t+1:ℝ)/(Real.sqrt 2)^level t :=
    (one_le_div den).mpr (rankWAVL_sqrt_slots ht)
  rw [criticalTargetMass_density]
  have h := Real.rpow_le_rpow_of_exponent_le density
    (show criticalDensityPower≤1 by linarith [criticalDensityPower_bounds.2])
  simpa only [Real.rpow_one] using h

/-- Critical replay cost is assigned to an actual pair of sibling NIL
budgets; the factor per rank is 1/(2s), directly from binomial evaluation. -/
theorem restore_original_critical_fork {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) :
    ((targetLabelParts l 1 0).1:ℝ)≤criticalWalkConstant*(size l+1:ℝ)*(size r+1:ℝ)*
      criticalReplayRoot^level l := by
  have sp := criticalTilt_pos
  have cp := criticalWalkConstant_properties.1
  have dp := criticalSourceShift_pos
  have rhop := criticalReplayRoot_pos
  have den : 0<(Real.sqrt 2)^level l := by positivity
  have part := restore_original_positive_bound sp hl
  have walk := originalWalkAt_critical_density hl
  have mass := criticalTargetMass_le_density hl
  have massScaled := mul_le_mul_of_nonneg_left mass cp.le
  have energy : originalWalkAt criticalTilt l≤
      criticalWalkConstant*((size l+1:ℝ)/(Real.sqrt 2)^level l) := by nlinarith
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

end
end WAVLTree
