import WAVLTree.GlobalReplayMean

namespace WAVLTree
noncomputable section

def globalReplayKilledPositive : Tree→ℝ→ℝ→ℝ
  | .nil,_,_ => 0
  | .node key rank l r,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayKilledPositive l (b+e.1.credit) R+
      e.2.probability*globalReplayKilledPositive r (b+e.2.credit) R+
      (1-e.1.probability-e.2.probability)*max b 0

def globalReplayBalancedCount : Tree→ℝ→ℝ→ℝ
  | .nil,_,_ => 0
  | .node key rank l r,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayBalancedCount l (b+e.1.credit) R+
      e.2.probability*globalReplayBalancedCount r (b+e.2.credit) R+
      if replayBalanced rank l r then 1 else 0

theorem globalReplayKilledPositive_nonnegative (t : Tree) (b R : ℝ) :
    0≤globalReplayKilledPositive t b R := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayKilledPositive]
    split
    · rfl
    · let e := actualReplayEdges key rank l r
      have gap : 0≤1-e.1.probability-e.2.probability := by
        have h : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
        linarith
      exact add_nonneg (add_nonneg
        (mul_nonneg e.1.probability_positive.le (il _))
        (mul_nonneg e.2.probability_positive.le (ir _))) (mul_nonneg gap (le_max_right _ _))

theorem globalReplayBalancedCount_nonnegative (t : Tree) (b R : ℝ) :
    0≤globalReplayBalancedCount t b R := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayBalancedCount]
    split
    · rfl
    · dsimp only
      apply add_nonneg
      · exact add_nonneg (mul_nonneg (ReplayEdgeKind.probability_positive _).le (il _))
          (mul_nonneg (ReplayEdgeKind.probability_positive _).le (ir _))
      · split <;> norm_num

theorem globalReplayKilledPositive_terminal (t : Tree) (b R : ℝ) :
    globalReplayKilledPositive t b R≤globalReplayExpectation t b R (fun x => max x 0) := by
  induction t generalizing b with
  | nil => exact le_max_right _ _
  | node key rank l r il ir =>
    rw [globalReplayKilledPositive,globalReplayExpectation]
    split
    · exact le_max_right _ _
    · dsimp only
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left (il _) (ReplayEdgeKind.probability_positive _).le)
          (mul_le_mul_of_nonneg_left (ir _) (ReplayEdgeKind.probability_positive _).le)
      · rw [max_eq_left (le_max_right b 0)]

/-- The second-moment increment of each real target branch. -/
theorem replay_square_drift (key : Rat) (rank : Nat) (l r : Tree) (b : ℝ) :
    (actualReplayEdges key rank l r).1.probability*(b+(actualReplayEdges key rank l r).1.credit)^2+
      (actualReplayEdges key rank l r).2.probability*(b+(actualReplayEdges key rank l r).2.credit)^2+
      (1-(actualReplayEdges key rank l r).1.probability-(actualReplayEdges key rank l r).2.probability)*(max b 0)^2≥
    b^2+(if replayBalanced rank l r then criticalTheta*(1-criticalTheta) else 0)-
      8*criticalStrictCreditBound*(1-(actualReplayEdges key rank l r).1.probability-
        (actualReplayEdges key rank l r).2.probability)*max b 0-
      (if replayBalanced rank l r then 0 else replayNegativePenalty b) := by
  by_cases balanced : replayBalanced rank l r
  · rw [actualReplayEdges_balanced (key:=key) balanced]
    simp only [ReplayEdgeKind.probability,ReplayEdgeKind.credit,ite_eq_left balanced]
    ring_nf
    exact le_rfl
  · simp only [ite_eq_right balanced]
    let e := actualReplayEdges key rank l r
    have strict := actualReplayEdges_strict (key:=key) balanced
    have lp := e.1.probability_positive
    have rp := e.2.probability_positive
    have dpos := critical_strict_credits_bounded.1
    have total : e.1.probability+e.2.probability≤(3:ℝ)/4 := strict.1
    have dl : -criticalStrictCreditBound≤e.1.credit ∧ e.1.credit≤0 := strict.2.1
    have dr : -criticalStrictCreditBound≤e.2.credit ∧ e.2.credit≤0 := strict.2.2
    change e.1.probability*(b+e.1.credit)^2+e.2.probability*(b+e.2.credit)^2+
      (1-e.1.probability-e.2.probability)*(max b 0)^2≥
      b^2+0-8*criticalStrictCreditBound*(1-e.1.probability-e.2.probability)*max b 0-replayNegativePenalty b
    unfold replayNegativePenalty
    by_cases pos : 0≤b
    · rw [max_eq_left pos,max_eq_right (neg_nonpos.mpr pos)]
      have left : b^2-2*criticalStrictCreditBound*b≤(b+e.1.credit)^2 := by
        nlinarith only [mul_nonneg pos (show 0≤e.1.credit+criticalStrictCreditBound by linarith [dl.1]),sq_nonneg e.1.credit]
      have right : b^2-2*criticalStrictCreditBound*b≤(b+e.2.credit)^2 := by
        nlinarith only [mul_nonneg pos (show 0≤e.2.credit+criticalStrictCreditBound by linarith [dr.1]),sq_nonneg e.2.credit]
      have ll := mul_le_mul_of_nonneg_left left lp.le
      have rr := mul_le_mul_of_nonneg_left right rp.le
      have gap : (1:ℝ)/4≤1-e.1.probability-e.2.probability := by linarith
      have bound := mul_le_mul_of_nonneg_right gap (mul_nonneg dpos.le pos)
      have dropped : 0≤2*criticalStrictCreditBound*b*(e.1.probability+e.2.probability) := by positivity
      have totalBound := mul_le_mul_of_nonneg_left (show e.1.probability+e.2.probability≤1 by linarith) (show 0≤2*criticalStrictCreditBound*b by positivity)
      nlinarith only [ll,rr,bound,totalBound]
    · have neg : b≤0 := (lt_of_not_ge pos).le
      rw [max_eq_right neg,max_eq_left (neg_nonneg.mpr neg)]
      have left : b^2≤(b+e.1.credit)^2 := by
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos neg dl.2,sq_nonneg e.1.credit]
      have right : b^2≤(b+e.2.credit)^2 := by
        nlinarith only [mul_nonneg_of_nonpos_of_nonpos neg dr.2,sq_nonneg e.2.credit]
      have ll := mul_le_mul_of_nonneg_left left lp.le
      have rr := mul_le_mul_of_nonneg_left right rp.le
      have retained : 0≤(e.1.probability+e.2.probability)*b^2 := by positivity
      nlinarith only [ll,rr,retained,neg]

theorem globalReplay_square_lower (t : Tree) (b R : ℝ) :
    b^2+criticalTheta*(1-criticalTheta)*globalReplayBalancedCount t b R≤
      globalReplayExpectation t b R (fun x => x^2)+
      8*criticalStrictCreditBound*globalReplayKilledPositive t b R+globalReplayNegative t b R := by
  induction t generalizing b with
  | nil => simp [globalReplayBalancedCount,globalReplayExpectation,globalReplayKilledPositive,globalReplayNegative]
  | node key rank l r il ir =>
    by_cases hit : R≤b
    · simp only [globalReplayBalancedCount,globalReplayExpectation,globalReplayKilledPositive,globalReplayNegative,
        ite_eq_left hit,mul_zero,add_zero,le_refl]
    · let e := actualReplayEdges key rank l r
      have left := mul_le_mul_of_nonneg_left (il (b+e.1.credit)) e.1.probability_positive.le
      have right := mul_le_mul_of_nonneg_left (ir (b+e.2.credit)) e.2.probability_positive.le
      have drift := replay_square_drift key rank l r b
      rw [globalReplayBalancedCount,globalReplayExpectation,globalReplayKilledPositive,globalReplayNegative,
        ite_eq_right hit,ite_eq_right hit,ite_eq_right hit,ite_eq_right hit]
      by_cases balanced : replayBalanced rank l r
      · simp only [ite_eq_left balanced] at drift ⊢
        nlinarith only [left,right,drift]
      · simp only [ite_eq_right balanced] at drift ⊢
        nlinarith only [left,right,drift]

end
end WAVLTree
