import WAVLTree.MarkedReplayHalfBudget

namespace WAVLTree
noncomputable section

theorem markedReplay_mean_penalty (key : Rat) (rank : Nat) (l r : Tree) (b : ℝ) :
    let e := actualReplayEdges key rank l r
    let q := markedReplayWeights key rank l r
    q.1*(b+e.1.credit)+q.2*(b+e.2.credit)+(1-q.1-q.2)*max b 0≤
      b+(if replayBalanced rank l r then 0 else replayNegativePenalty b) := by
  let e := actualReplayEdges key rank l r
  let q := markedReplayWeights key rank l r
  have positive := markedReplayWeights_positive key rank l r
  by_cases balanced : replayBalanced rank l r
  · have weights := markedReplayWeights_balanced (key:=key) balanced
    have edges := actualReplayEdges_balanced (key:=key) balanced
    simp only [ite_eq_left balanced]
    try dsimp only
    rw [weights,edges]
    simp only [ReplayEdgeKind.credit,ReplayEdgeKind.probability]
    ring_nf
    exact le_rfl
  · have bounds := actualReplayEdges_strict (key:=key) balanced
    have leftCredit : e.1.credit≤0 := bounds.2.1.2
    have rightCredit : e.2.credit≤0 := bounds.2.2.2
    change q.1*(b+e.1.credit)+q.2*(b+e.2.credit)+(1-q.1-q.2)*max b 0≤_
    rw [ite_eq_right balanced]
    by_cases bp : 0≤b
    · rw [max_eq_left bp]
      have left := mul_nonpos_of_nonneg_of_nonpos positive.1.le leftCredit
      have right := mul_nonpos_of_nonneg_of_nonpos positive.2.le rightCredit
      have penalty := replayNegativePenalty_nonnegative b
      nlinarith only [left,right,penalty]
    · have bn : b≤0 := (lt_of_not_ge bp).le
      rw [max_eq_right bn]
      have left := mul_nonpos_of_nonneg_of_nonpos positive.1.le (show b+e.1.credit≤0 by linarith only [bn,leftCredit])
      have right := mul_nonpos_of_nonneg_of_nonpos positive.2.le (show b+e.2.credit≤0 by linarith only [bn,rightCredit])
      unfold replayNegativePenalty
      rw [max_eq_left (show 0≤-b by linarith only [bn])]
      nlinarith only [left,right,sq_nonneg b]

theorem markedReplay_mean_upper (t : Tree) (n : Nat) (b R : ℝ) :
    markedReplayExpectation t n b R id≤b+markedReplayNegative t n b R := by
  induction t generalizing n b with
  | nil => cases n <;> simp only [markedReplayExpectation,markedReplayNegative,id_eq,add_zero,le_refl]
  | node key rank l r il ir =>
    cases n with
    | zero => simp only [markedReplayExpectation,markedReplayNegative,id_eq,add_zero,le_refl]
    | succ d =>
      by_cases hit : R≤b
      · simp only [markedReplayExpectation,markedReplayNegative,ite_eq_left hit,id_eq,add_zero,le_refl]
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit)) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit)) positive.2.le
        have localBound := markedReplay_mean_penalty key rank l r b
        rw [markedReplayExpectation,markedReplayNegative,ite_eq_right hit,ite_eq_right hit]
        try dsimp only [id_eq]
        change q.1*markedReplayExpectation l next (b+e.1.credit) R id+
          q.2*markedReplayExpectation r next (b+e.2.credit) R id+(1-q.1-q.2)*max b 0≤_
        nlinarith only [left,right,localBound]

def markedReplayPositiveBudget : ℝ := markedReplayPenaltyBudget+replayNegativeConstant

theorem markedReplayPositiveBudget_positive : 0<markedReplayPositiveBudget := by
  unfold markedReplayPositiveBudget
  linarith [markedReplayPenaltyBudget_positive,replayNegativeConstant_positive]

/-- Uniform positive terminal credit at the same original fixed-clock
cut. The stronger square-root density budget is retained. -/
theorem markedReplay_positive_root {t : Tree} (ht : RankWAVL t) (n : Nat) (R : ℝ) :
    markedReplayExpectation t n 0 R (fun x => max x 0)≤
      markedReplayPositiveBudget*Real.sqrt (rankSlotDensity t) := by
  have functions : (fun x : ℝ => max x 0)=(fun x => id x+max (-x) 0) := by
    funext x
    by_cases positive : 0≤x
    · simp only [id_eq,max_eq_left positive,max_eq_right (neg_nonpos.mpr positive),add_zero]
    · have negative := (lt_of_not_ge positive).le
      simp only [id_eq,max_eq_right negative,max_eq_left (neg_nonneg.mpr negative)]
      ring
  rw [functions,markedReplayExpectation_add]
  have mean := markedReplay_mean_upper t n 0 R
  have negative := markedReplay_negative_terminal ht n 0 R
  have penalty := markedReplayNegative_bound ht n 0 R
  simp only [mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at negative penalty
  unfold markedReplayPositiveBudget
  nlinarith only [mean,negative,penalty]

end
end WAVLTree
