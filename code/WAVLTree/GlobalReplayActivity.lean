import WAVLTree.GlobalReplayVariance

namespace WAVLTree
noncomputable section

theorem ReplayEdgeKind.credit_le_theta (e : ReplayEdgeKind) : e.credit≤criticalTheta := by
  have theta := criticalTheta_bounds
  have cover := criticalCoverCredit_negative
  cases e <;> simp only [ReplayEdgeKind.credit] <;> linarith

private theorem positive_square_bound {x R : ℝ} (Rp : 0≤R) (h : x≤R) :
    (max x 0)^2≤R*max x 0 := by
  have mx : max x 0≤R := max_le h Rp
  simpa only [pow_two] using mul_le_mul_of_nonneg_right mx (le_max_right x 0)

theorem globalReplay_positive_square (t : Tree) (b R : ℝ) (Rp : 0≤R)
    (bp : b≤R+criticalTheta) :
    globalReplayExpectation t b R (fun x => (max x 0)^2)≤
      (R+criticalTheta)*globalReplayExpectation t b R (fun x => max x 0) := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have top : 0≤R+criticalTheta := add_nonneg Rp tp
  induction t generalizing b with
  | nil => exact positive_square_bound top bp
  | node key rank l r il ir =>
    by_cases hit : R≤b
    · simpa only [globalReplayExpectation,ite_eq_left hit] using positive_square_bound top bp
    · let e := actualReplayEdges key rank l r
      have inside : b<R := lt_of_not_ge hit
      have bl : b+e.1.credit≤R+criticalTheta := by linarith [e.1.credit_le_theta]
      have br : b+e.2.credit≤R+criticalTheta := by linarith [e.2.credit_le_theta]
      have left := mul_le_mul_of_nonneg_left (il _ bl) e.1.probability_positive.le
      have right := mul_le_mul_of_nonneg_left (ir _ br) e.2.probability_positive.le
      have gap : 0≤1-e.1.probability-e.2.probability := by
        have sum : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
        linarith
      have kill : max b 0≤R+criticalTheta := max_le (by linarith) top
      have killed := mul_le_mul_of_nonneg_left (positive_square_bound top kill) gap
      rw [globalReplayExpectation,globalReplayExpectation,ite_eq_right hit,ite_eq_right hit]
      nlinarith only [left,right,killed]

theorem globalReplay_negative_square {t : Tree} (ht : RankWAVL t) (R : ℝ) :
    globalReplayExpectation t 0 R (fun x => (max (-x) 0)^2)≤
      2*replayNegativeConstant*rankSlotDensity t := by
  have pointwise (x : ℝ) : (max (-x) 0)^2≤replayNegativeConstant*Real.exp (-(criticalCreditLog*x)) := by
    have h := replayNegativePenalty_exp x
    unfold replayNegativePenalty at h
    linarith [le_max_right (-x) 0]
  have bound := globalReplayExpectation_monotone t 0 R _ _ pointwise
  rw [globalReplayExpectation_smul] at bound
  have budget := mul_le_mul_of_nonneg_left (globalReplay_exponential_root ht R) replayNegativeConstant_positive.le
  have density := mul_le_mul_of_nonneg_left (rankSlotDensity_ge_one ht) replayNegativeConstant_positive.le
  nlinarith only [bound,budget,density]

theorem globalReplay_square_upper {t : Tree} (ht : RankWAVL t) (R : ℝ) (Rp : 0≤R) :
    globalReplayExpectation t 0 R (fun x => x^2)≤
      ((R+1)*replayPositiveBudget+2*replayNegativeConstant)*rankSlotDensity t := by
  have functions : (fun x : ℝ => x^2)=(fun x => (max x 0)^2+(max (-x) 0)^2) := by
    funext x
    by_cases pos : 0≤x
    · simp only [max_eq_left pos,max_eq_right (neg_nonpos.mpr pos),zero_pow (by omega : 2≠0),add_zero]
    · have neg : x≤0 := (lt_of_not_ge pos).le
      simp only [max_eq_right neg,max_eq_left (neg_nonneg.mpr neg),zero_pow (by omega : 2≠0),zero_add,neg_sq]
  rw [functions,globalReplayExpectation_add]
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have square := globalReplay_positive_square t 0 R Rp (by linarith)
  have positive := mul_le_mul_of_nonneg_left (globalReplay_positive_terminal ht R) (add_nonneg Rp tp)
  have negative := globalReplay_negative_square ht R
  have theta : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  have enlarge := mul_le_mul_of_nonneg_right theta
    (mul_nonneg replayPositiveBudget_positive.le (rankSlotDensity_positive t).le)
  nlinarith only [square,positive,negative,enlarge]

def replayActivityNumerator : ℝ := replayPositiveBudget+2*replayNegativeConstant+
  8*criticalStrictCreditBound*replayPositiveBudget+replayPenaltyBudget

def replayActivityBudget : ℝ := replayActivityNumerator/(criticalTheta*(1-criticalTheta))

theorem replayActivityNumerator_positive : 0<replayActivityNumerator := by
  unfold replayActivityNumerator
  have a := replayPositiveBudget_positive
  have b := replayNegativeConstant_positive
  have c := critical_strict_credits_bounded.1
  have d := replayPenaltyBudget_positive
  positivity

theorem replayActivityBudget_positive : 0<replayActivityBudget := by
  unfold replayActivityBudget
  have t := criticalTheta_bounds
  exact div_pos replayActivityNumerator_positive (mul_pos (by linarith) (by linarith))

/-- All (1,1) steps before any credit cutoff have a joint target-size budget. -/
theorem globalReplayBalancedCount_root {t : Tree} (ht : RankWAVL t) (R : ℝ) (Rp : 0≤R) :
    globalReplayBalancedCount t 0 R≤replayActivityBudget*rankSlotDensity t*(R+1) := by
  have square := globalReplay_square_lower t 0 R
  have upper := globalReplay_square_upper ht R Rp
  have killed := globalReplayKilledPositive_terminal t 0 R
  have positive := globalReplay_positive_terminal ht R
  have scaled := mul_le_mul_of_nonneg_left (killed.trans positive)
    (show 0≤8*criticalStrictCreditBound by linarith [critical_strict_credits_bounded.1])
  have negative := globalReplayNegative_root ht R
  have extra : 0≤2*replayNegativeConstant+8*criticalStrictCreditBound*replayPositiveBudget+replayPenaltyBudget := by
    have a := replayNegativeConstant_positive
    have b := critical_strict_credits_bounded.1
    have c := replayPositiveBudget_positive
    have d := replayPenaltyBudget_positive
    positivity
  have absorb := mul_nonneg (mul_nonneg extra (rankSlotDensity_positive t).le) Rp
  have mu : 0<criticalTheta*(1-criticalTheta) := by
    have bounds := criticalTheta_bounds
    exact mul_pos (by linarith) (by linarith)
  have scaledGoal : criticalTheta*(1-criticalTheta)*globalReplayBalancedCount t 0 R≤
      replayActivityNumerator*rankSlotDensity t*(R+1) := by
    unfold replayActivityNumerator
    nlinarith only [square,upper,scaled,negative,absorb]
  have identity : criticalTheta*(1-criticalTheta)*replayActivityBudget=replayActivityNumerator := by
    unfold replayActivityBudget
    exact mul_div_cancel₀ replayActivityNumerator (ne_of_gt mu)
  apply (mul_le_mul_iff_right₀ mu).mp
  calc
    _ ≤ replayActivityNumerator*rankSlotDensity t*(R+1) := scaledGoal
    _ = _ := by rw [←identity]; ring

end
end WAVLTree
