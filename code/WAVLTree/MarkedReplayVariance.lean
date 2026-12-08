import WAVLTree.MarkedReplayMean

namespace WAVLTree
noncomputable section

def markedReplayKilledPositive : Tree→Nat→ℝ→ℝ→ℝ
  | _,0,_,_ => 0
  | .nil,_+1,_,_ => 0
  | .node key rank l r,d+1,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      q.1*markedReplayKilledPositive l next (b+e.1.credit) R+
      q.2*markedReplayKilledPositive r next (b+e.2.credit) R+(1-q.1-q.2)*max b 0

def markedReplayBalancedCount : Tree→Nat→ℝ→ℝ→ℝ
  | _,0,_,_ => 0
  | .nil,_+1,_,_ => 0
  | .node key rank l r,d+1,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      q.1*markedReplayBalancedCount l next (b+e.1.credit) R+
      q.2*markedReplayBalancedCount r next (b+e.2.credit) R+
      if replayBalanced rank l r then 1 else 0

theorem markedReplayKilledPositive_nonnegative (t : Tree) (n : Nat) (b R : ℝ) :
    0≤markedReplayKilledPositive t n b R := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      rw [markedReplayKilledPositive]
      split
      · rfl
      · dsimp only
        have positive := markedReplayWeights_positive key rank l r
        have gap : 0≤1-(markedReplayWeights key rank l r).1-(markedReplayWeights key rank l r).2 := by
          linarith only [markedReplayWeights_sum key rank l r]
        exact add_nonneg (add_nonneg (mul_nonneg positive.1.le (il _ _))
          (mul_nonneg positive.2.le (ir _ _))) (mul_nonneg gap (le_max_right _ _))

theorem markedReplayBalancedCount_nonnegative (t : Tree) (n : Nat) (b R : ℝ) :
    0≤markedReplayBalancedCount t n b R := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      rw [markedReplayBalancedCount]
      split
      · rfl
      · dsimp only
        have positive := markedReplayWeights_positive key rank l r
        apply add_nonneg
        · exact add_nonneg (mul_nonneg positive.1.le (il _ _)) (mul_nonneg positive.2.le (ir _ _))
        · split <;> norm_num

theorem markedReplayKilledPositive_terminal (t : Tree) (n : Nat) (b R : ℝ) :
    markedReplayKilledPositive t n b R≤markedReplayExpectation t n b R (fun x => max x 0) := by
  induction t generalizing n b with
  | nil => cases n <;> exact le_max_right _ _
  | node key rank l r il ir =>
    cases n with
    | zero => exact le_max_right _ _
    | succ d =>
      rw [markedReplayKilledPositive,markedReplayExpectation]
      split
      · exact le_max_right _ _
      · dsimp only
        have positive := markedReplayWeights_positive key rank l r
        apply add_le_add
        · exact add_le_add (mul_le_mul_of_nonneg_left (il _ _) positive.1.le)
            (mul_le_mul_of_nonneg_left (ir _ _) positive.2.le)
        · rw [max_eq_left (le_max_right b 0)]

/-- The only positive quadratic source is a genuine balanced repair.
Strict negative drift is charged to its own missing weight or negative credit. -/
theorem markedReplay_square_drift (key : Rat) (rank : Nat) (l r : Tree) (b : ℝ) :
    let e := actualReplayEdges key rank l r
    let q := markedReplayWeights key rank l r
    q.1*(b+e.1.credit)^2+q.2*(b+e.2.credit)^2+(1-q.1-q.2)*(max b 0)^2≥
      b^2+(if replayBalanced rank l r then criticalTheta*(1-criticalTheta) else 0)-
        12*criticalStrictCreditBound*(1-q.1-q.2)*max b 0-
        (if replayBalanced rank l r then 0 else replayNegativePenalty b) := by
  let e := actualReplayEdges key rank l r
  let q := markedReplayWeights key rank l r
  have positive := markedReplayWeights_positive key rank l r
  by_cases balanced : replayBalanced rank l r
  · have weights := markedReplayWeights_balanced (key:=key) balanced
    have edges := actualReplayEdges_balanced (key:=key) balanced
    simp only [ite_eq_left balanced]
    try dsimp only
    rw [weights,edges]
    simp only [ReplayEdgeKind.credit]
    ring_nf
    exact le_rfl
  · have bounds := actualReplayEdges_strict (key:=key) balanced
    have leftLo : -criticalStrictCreditBound≤e.1.credit := bounds.2.1.1
    have rightLo : -criticalStrictCreditBound≤e.2.credit := bounds.2.2.1
    have Dp := critical_strict_credits_bounded.1
    have total : q.1+q.2≤27/32 := markedReplayWeights_strict (key:=key) balanced
    have relative : q.1+q.2≤6*(1-q.1-q.2) := by linarith only [total]
    change q.1*(b+e.1.credit)^2+q.2*(b+e.2.credit)^2+(1-q.1-q.2)*(max b 0)^2≥_
    simp only [ite_eq_right balanced]
    by_cases bp : 0≤b
    · rw [max_eq_left bp]
      have first := mul_le_mul_of_nonneg_left leftLo positive.1.le
      have second := mul_le_mul_of_nonneg_left rightLo positive.2.le
      have firstPaid := mul_le_mul_of_nonneg_left first (show 0≤2*b by linarith only [bp])
      have secondPaid := mul_le_mul_of_nonneg_left second (show 0≤2*b by linarith only [bp])
      have drift := mul_le_mul_of_nonneg_left relative (show 0≤2*criticalStrictCreditBound*b by positivity)
      have sqL := mul_nonneg positive.1.le (sq_nonneg e.1.credit)
      have sqR := mul_nonneg positive.2.le (sq_nonneg e.2.credit)
      have penalty := replayNegativePenalty_nonnegative b
      nlinarith only [firstPaid,secondPaid,drift,sqL,sqR,penalty]
    · have bn : b≤0 := (lt_of_not_ge bp).le
      rw [max_eq_right bn]
      have sqL := mul_nonneg positive.1.le (sq_nonneg (b+e.1.credit))
      have sqR := mul_nonneg positive.2.le (sq_nonneg (b+e.2.credit))
      unfold replayNegativePenalty
      rw [max_eq_left (show 0≤-b by linarith only [bn])]
      nlinarith only [sqL,sqR,bn]

theorem markedReplay_second_moment_lower (t : Tree) (n : Nat) (b R : ℝ) :
    b^2+criticalTheta*(1-criticalTheta)*markedReplayBalancedCount t n b R-
      12*criticalStrictCreditBound*markedReplayKilledPositive t n b R-markedReplayNegative t n b R≤
        markedReplayExpectation t n b R (fun x => x^2) := by
  induction t generalizing n b with
  | nil => cases n <;> simp only [markedReplayExpectation,markedReplayNegative,markedReplayKilledPositive,
      markedReplayBalancedCount,mul_zero,sub_zero,add_zero,le_refl]
  | node key rank l r il ir =>
    cases n with
    | zero => simp only [markedReplayExpectation,markedReplayNegative,markedReplayKilledPositive,
        markedReplayBalancedCount,mul_zero,sub_zero,add_zero,le_refl]
    | succ d =>
      by_cases hit : R≤b
      · simp only [markedReplayExpectation,markedReplayNegative,markedReplayKilledPositive,
          markedReplayBalancedCount,ite_eq_left hit,mul_zero,sub_zero,add_zero,le_refl]
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit)) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit)) positive.2.le
        have drift := markedReplay_square_drift key rank l r b
        rw [markedReplayExpectation,markedReplayNegative,markedReplayKilledPositive,markedReplayBalancedCount,
          ite_eq_right hit,ite_eq_right hit,ite_eq_right hit,ite_eq_right hit]
        try dsimp only
        by_cases balanced : replayBalanced rank l r
        · simp only [ite_eq_left balanced] at drift ⊢
          nlinarith only [left,right,drift]
        · simp only [ite_eq_right balanced] at drift ⊢
          nlinarith only [left,right,drift]

end
end WAVLTree
