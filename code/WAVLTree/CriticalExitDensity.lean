import WAVLTree.CriticalPrefixMeasure

namespace WAVLTree
noncomputable section
open Finset

theorem criticalPathProbability_credit (w : List Bool) :
    criticalPathProbability w*(Real.sqrt 2)^w.length=criticalCreditWeight (criticalBalance w) := by
  have total := bool_count_total w
  have count : w.count true+w.count false=w.length := by omega
  have identity := criticalCreditWeight_counts (w.count true) (w.count false)
  rw [show (w.count true:ℝ)+(w.count false:ℝ)=w.length by exact_mod_cast count,count] at identity
  rw [criticalBalance_count]
  unfold criticalPathProbability
  nlinarith only [identity]

theorem criticalCreditWeight_monotone {b c : ℝ} (bc : b≤c) :
    criticalCreditWeight b≤criticalCreditWeight c := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right bc criticalCreditLog_pos.le

theorem criticalCreditWeight_one : criticalCreditWeight 1=criticalCreditRatio := by
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  change Real.exp (1*Real.log criticalCreditRatio)=criticalCreditRatio
  rw [one_mul,Real.exp_log rp]

def criticalExitDensityConstant : ℝ := criticalTheta*criticalCreditRatio*criticalFrontierDensityConstant

theorem criticalExitDensityConstant_pos : 0<criticalExitDensityConstant := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  have cp := criticalFrontierDensityConstant_pos
  unfold criticalExitDensityConstant
  positivity

/-- Next-step first-stop probability, including ALL blocked frontier
positions, has the same three-halves decay as the actual frontier. -/
theorem criticalNextExit_density (n : Nat) :
    criticalNextExit n 0*(n:ℝ)*Real.sqrt n≤criticalExitDensityConstant := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  have cp := criticalFrontierDensityConstant_pos
  have each (w : List Bool) (hw : w∈criticalPrefixes n 0) :
      (criticalPathProbability w*(if 0+criticalBalance w<1-criticalTheta then criticalTheta else 0))*
        (Real.sqrt 2)^n≤criticalTheta*criticalCreditRatio := by
    have hl := ((criticalPrefixes_mem n 0 (by norm_num) w).mp hw).1
    by_cases blocked : criticalBalance w<1-criticalTheta
    · rw [zero_add,ite_eq_left blocked]
      have weight := criticalPathProbability_credit w
      rw [hl] at weight
      have bounded := criticalCreditWeight_monotone (show criticalBalance w≤1 by linarith)
      rw [criticalCreditWeight_one] at bounded
      have scaled := mul_le_mul_of_nonneg_left bounded tp.le
      rw [show criticalPathProbability w*criticalTheta*(Real.sqrt 2)^n=
        criticalTheta*(criticalPathProbability w*(Real.sqrt 2)^n) by ring,weight]
      exact scaled
    · rw [zero_add,ite_eq_right blocked,mul_zero,zero_mul]
      positivity
  have sum := sum_le_sum each
  rw [←sum_mul] at sum
  simp only [sum_const,nsmul_eq_mul] at sum
  change criticalNextExit n 0*(Real.sqrt 2)^n≤((criticalPrefixes n 0).card:ℝ)*(criticalTheta*criticalCreditRatio) at sum
  have density := criticalPrefixes_density_upper n
  have scaled := mul_le_mul_of_nonneg_right sum (show (0:ℝ)≤n*Real.sqrt n by positivity)
  have billed := mul_le_mul_of_nonneg_left density (show 0≤criticalTheta*criticalCreditRatio by positivity)
  have powPos : 0<(Real.sqrt 2)^n := by positivity
  apply (mul_le_mul_iff_left₀ powPos).mp
  unfold criticalExitDensityConstant
  nlinarith only [scaled,billed]

end
end WAVLTree
