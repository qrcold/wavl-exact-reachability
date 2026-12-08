import WAVLTree.MarkedReplayVariance

namespace WAVLTree
noncomputable section

private theorem marked_positive_square_point {x R : ℝ} (Rp : 0≤R) (bound : x≤R) :
    (max x 0)^2≤R*max x 0 := by
  have cap : max x 0≤R := max_le bound Rp
  simpa only [pow_two] using mul_le_mul_of_nonneg_right cap (le_max_right x 0)

theorem markedReplay_positive_square (t : Tree) (n : Nat) (b R : ℝ) (Rp : 0≤R)
    (bp : b≤R+criticalTheta) :
    markedReplayExpectation t n b R (fun x => (max x 0)^2)≤
      (R+criticalTheta)*markedReplayExpectation t n b R (fun x => max x 0) := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have cap : 0≤R+criticalTheta := add_nonneg Rp tp
  induction t generalizing n b with
  | nil => cases n <;> exact marked_positive_square_point cap bp
  | node key rank l r il ir =>
    cases n with
    | zero => exact marked_positive_square_point cap bp
    | succ d =>
      by_cases hit : R≤b
      · simpa only [markedReplayExpectation,ite_eq_left hit] using marked_positive_square_point cap bp
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have inside : b<R := lt_of_not_ge hit
        have bl : b+e.1.credit≤R+criticalTheta := by linarith [e.1.credit_le_theta]
        have br : b+e.2.credit≤R+criticalTheta := by linarith [e.2.credit_le_theta]
        have left := mul_le_mul_of_nonneg_left (il next _ bl) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next _ br) positive.2.le
        have gap : 0≤1-q.1-q.2 := by
          have sum := markedReplayWeights_sum key rank l r
          change q.1+q.2≤1 at sum
          linarith only [sum]
        have kill : max b 0≤R+criticalTheta := max_le (by linarith only [bp]) cap
        have killed := mul_le_mul_of_nonneg_left (marked_positive_square_point cap kill) gap
        rw [markedReplayExpectation,markedReplayExpectation,ite_eq_right hit,ite_eq_right hit]
        nlinarith only [left,right,killed]

theorem markedReplay_negative_square {t : Tree} (ht : RankWAVL t) (n : Nat) (b R : ℝ) :
    markedReplayExpectation t n b R (fun x => (max (-x) 0)^2)≤
      replayNegativeConstant*Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity t) := by
  apply markedReplay_terminal_half_bound ht n b R replayNegativeConstant replayNegativeConstant_positive.le
  · intro x xp
    rw [max_eq_right (show -x≤0 by linarith only [xp])]
    norm_num
  · intro x
    have bound := replayNegativePenalty_half_exp x
    unfold replayNegativePenalty at bound
    linarith only [bound,le_max_right (-x) 0]

theorem markedReplay_square_upper {t : Tree} (ht : RankWAVL t) (n : Nat) (R : ℝ) (Rp : 0≤R) :
    markedReplayExpectation t n 0 R (fun x => x^2)≤
      ((R+1)*markedReplayPositiveBudget+replayNegativeConstant)*Real.sqrt (rankSlotDensity t) := by
  have functions : (fun x : ℝ => x^2)=(fun x => (max x 0)^2+(max (-x) 0)^2) := by
    funext x
    by_cases positive : 0≤x
    · simp only [max_eq_left positive,max_eq_right (neg_nonpos.mpr positive),zero_pow (by omega : 2≠0),add_zero]
    · have negative := (lt_of_not_ge positive).le
      simp only [max_eq_right negative,max_eq_left (neg_nonneg.mpr negative),zero_pow (by omega : 2≠0),zero_add,neg_sq]
  rw [functions,markedReplayExpectation_add]
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have square := markedReplay_positive_square t n 0 R Rp (by linarith only [Rp,tp])
  have positive := mul_le_mul_of_nonneg_left (markedReplay_positive_root ht n R) (add_nonneg Rp tp)
  have negative := markedReplay_negative_square ht n 0 R
  simp only [mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at negative
  have enlarge := mul_le_mul_of_nonneg_right (show criticalTheta≤1 by linarith [criticalTheta_bounds.2])
    (mul_nonneg markedReplayPositiveBudget_positive.le (Real.sqrt_nonneg (rankSlotDensity t)))
  nlinarith only [square,positive,negative,enlarge]

def markedReplayActivityNumerator : ℝ := markedReplayPositiveBudget+replayNegativeConstant+
  12*criticalStrictCreditBound*markedReplayPositiveBudget+markedReplayPenaltyBudget
def markedReplayActivityBudget : ℝ := markedReplayActivityNumerator/(criticalTheta*(1-criticalTheta))

theorem markedReplayActivityNumerator_positive : 0<markedReplayActivityNumerator := by
  unfold markedReplayActivityNumerator
  have pos := markedReplayPositiveBudget_positive
  have neg := replayNegativeConstant_positive
  have strict := critical_strict_credits_bounded.1
  have penalty := markedReplayPenaltyBudget_positive
  positivity

theorem markedReplayActivityBudget_positive : 0<markedReplayActivityBudget := by
  unfold markedReplayActivityBudget
  have bounds := criticalTheta_bounds
  exact div_pos markedReplayActivityNumerator_positive (mul_pos (by linarith) (by linarith))

/-- All genuine 11 activity before the fixed clock or upper barrier is
charged jointly to the original rank/NIL density. -/
theorem markedReplayBalancedCount_root {t : Tree} (ht : RankWAVL t) (n : Nat) (R : ℝ) (Rp : 0≤R) :
    markedReplayBalancedCount t n 0 R≤
      markedReplayActivityBudget*Real.sqrt (rankSlotDensity t)*(R+1) := by
  have square := markedReplay_second_moment_lower t n 0 R
  have upper := markedReplay_square_upper ht n R Rp
  have killed := markedReplayKilledPositive_terminal t n 0 R
  have positive := markedReplay_positive_root ht n R
  have scaled := mul_le_mul_of_nonneg_left (killed.trans positive)
    (show 0≤12*criticalStrictCreditBound by linarith [critical_strict_credits_bounded.1])
  have negative := markedReplayNegative_bound ht n 0 R
  simp only [mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at negative
  have extra : 0≤replayNegativeConstant+12*criticalStrictCreditBound*markedReplayPositiveBudget+markedReplayPenaltyBudget := by
    have p := markedReplayPositiveBudget_positive
    have n := replayNegativeConstant_positive
    have d := critical_strict_credits_bounded.1
    have a := markedReplayPenaltyBudget_positive
    positivity
  have absorb := mul_nonneg (mul_nonneg extra (Real.sqrt_nonneg (rankSlotDensity t))) Rp
  have mu : 0<criticalTheta*(1-criticalTheta) := by
    have bounds := criticalTheta_bounds
    exact mul_pos (by linarith) (by linarith)
  have paid : criticalTheta*(1-criticalTheta)*markedReplayBalancedCount t n 0 R≤
      markedReplayActivityNumerator*Real.sqrt (rankSlotDensity t)*(R+1) := by
    unfold markedReplayActivityNumerator
    nlinarith only [square,upper,scaled,negative,absorb]
  have identity : criticalTheta*(1-criticalTheta)*markedReplayActivityBudget=markedReplayActivityNumerator := by
    unfold markedReplayActivityBudget
    exact mul_div_cancel₀ _ mu.ne'
  apply (mul_le_mul_iff_right₀ mu).mp
  calc
    _ ≤ _ := paid
    _ = _ := by rw [←identity]; ring

end
end WAVLTree
