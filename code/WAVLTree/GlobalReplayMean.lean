import WAVLTree.GlobalReplayNegative

namespace WAVLTree
noncomputable section

theorem globalReplayExpectation_add (t : Tree) (b R : ℝ) (f g : ℝ→ℝ) :
    globalReplayExpectation t b R (fun x => f x+g x)=
      globalReplayExpectation t b R f+globalReplayExpectation t b R g := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayExpectation,globalReplayExpectation,globalReplayExpectation]
    split
    · rfl
    · dsimp only
      rw [il,ir]
      ring

theorem globalReplayExpectation_smul (t : Tree) (b R c : ℝ) (f : ℝ→ℝ) :
    globalReplayExpectation t b R (fun x => c*f x)=c*globalReplayExpectation t b R f := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayExpectation,globalReplayExpectation]
    split
    · rfl
    · dsimp only
      rw [il,ir]
      ring

theorem globalReplayExpectation_nonnegative (t : Tree) (b R : ℝ) (f : ℝ→ℝ) (hf : ∀ x,0≤f x) :
    0≤globalReplayExpectation t b R f := by
  have h := globalReplayExpectation_monotone t b R (fun _ => 0) f hf
  simpa only [globalReplayExpectation_constant] using h

theorem actualReplayEdges_credit_mean (key : Rat) (rank : Nat) (l r : Tree) :
    (actualReplayEdges key rank l r).1.probability*(actualReplayEdges key rank l r).1.credit+
      (actualReplayEdges key rank l r).2.probability*(actualReplayEdges key rank l r).2.credit≤0 := by
  by_cases balanced : replayBalanced rank l r
  · rw [actualReplayEdges_balanced (key:=key) balanced]
    exact critical_balanced_branch_statistics.2.1.le
  · have h := actualReplayEdges_strict (key:=key) balanced
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (ReplayEdgeKind.probability_positive _).le h.2.1.2)
      (mul_nonpos_of_nonneg_of_nonpos (ReplayEdgeKind.probability_positive _).le h.2.2.2)

theorem replay_mean_penalty (key : Rat) (rank : Nat) (l r : Tree) (b : ℝ) :
    (actualReplayEdges key rank l r).1.probability*(b+(actualReplayEdges key rank l r).1.credit)+
      (actualReplayEdges key rank l r).2.probability*(b+(actualReplayEdges key rank l r).2.credit)+
      (1-(actualReplayEdges key rank l r).1.probability-(actualReplayEdges key rank l r).2.probability)*max b 0≤
    b+(if replayBalanced rank l r then 0 else replayNegativePenalty b) := by
  let e := actualReplayEdges key rank l r
  have mean := actualReplayEdges_credit_mean key rank l r
  change e.1.probability*e.1.credit+e.2.probability*e.2.credit≤0 at mean
  have lp := e.1.probability_positive
  have rp := e.2.probability_positive
  have total : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
  change e.1.probability*(b+e.1.credit)+e.2.probability*(b+e.2.credit)+
    (1-e.1.probability-e.2.probability)*max b 0≤_
  by_cases balanced : replayBalanced rank l r
  · rw [ite_eq_left balanced]
    have edges := actualReplayEdges_balanced (key:=key) balanced
    have sum : e.1.probability+e.2.probability=1 := by
      dsimp [e]
      rw [edges]
      exact critical_balanced_branch_statistics.1
    have gap : 1-e.1.probability-e.2.probability=0 := by linarith
    have bb := congrArg (fun z : ℝ => z*b) sum
    rw [gap,zero_mul]
    nlinarith only [mean,bb]
  · rw [ite_eq_right balanced]
    unfold replayNegativePenalty
    by_cases pos : 0≤b
    · rw [max_eq_left pos,max_eq_right (by linarith : -b≤0)]
      nlinarith only [mean]
    · have neg : b<0 := lt_of_not_ge pos
      rw [max_eq_right neg.le,max_eq_left (by linarith : 0≤-b)]
      have pb := mul_nonpos_of_nonneg_of_nonpos lp.le neg.le
      have qb := mul_nonpos_of_nonneg_of_nonpos rp.le neg.le
      nlinarith only [mean,pb,qb,sq_nonneg (-b)]

theorem globalReplay_mean_upper (t : Tree) (b R : ℝ) :
    globalReplayExpectation t b R id≤b+globalReplayNegative t b R := by
  induction t generalizing b with
  | nil => simp [globalReplayExpectation,globalReplayNegative]
  | node key rank l r il ir =>
    by_cases hit : R≤b
    · simp only [globalReplayExpectation,globalReplayNegative,ite_eq_left hit,id_eq,add_zero,le_refl]
    · let e := actualReplayEdges key rank l r
      have left := mul_le_mul_of_nonneg_left (il (b+e.1.credit)) e.1.probability_positive.le
      have right := mul_le_mul_of_nonneg_left (ir (b+e.2.credit)) e.2.probability_positive.le
      have localBound := replay_mean_penalty key rank l r b
      rw [globalReplayExpectation,globalReplayNegative,ite_eq_right hit,ite_eq_right hit]
      dsimp only [id_eq]
      change e.1.probability*globalReplayExpectation l (b+e.1.credit) R id+
        e.2.probability*globalReplayExpectation r (b+e.2.credit) R id+
        (1-e.1.probability-e.2.probability)*max b 0≤_
      nlinarith only [left,right,localBound]

theorem globalReplay_negative_terminal {t : Tree} (ht : RankWAVL t) (R : ℝ) :
    globalReplayExpectation t 0 R (fun x => max (-x) 0)≤
      2*replayNegativeConstant*rankSlotDensity t := by
  have pointwise (x : ℝ) : max (-x) 0≤replayNegativeConstant*Real.exp (-(criticalCreditLog*x)) := by
    have h := replayNegativePenalty_exp x
    unfold replayNegativePenalty at h
    nlinarith only [h,sq_nonneg (max (-x) 0)]
  have bound := globalReplayExpectation_monotone t 0 R _ _ pointwise
  rw [globalReplayExpectation_smul] at bound
  have budget := mul_le_mul_of_nonneg_left (globalReplay_exponential_root ht R) replayNegativeConstant_positive.le
  have density := mul_le_mul_of_nonneg_left (rankSlotDensity_ge_one ht) replayNegativeConstant_positive.le
  nlinarith only [bound,budget,density]

def replayPositiveBudget : ℝ := replayPenaltyBudget+2*replayNegativeConstant

theorem replayPositiveBudget_positive : 0<replayPositiveBudget := by
  unfold replayPositiveBudget
  linarith [replayPenaltyBudget_positive,replayNegativeConstant_positive]

theorem globalReplay_positive_terminal {t : Tree} (ht : RankWAVL t) (R : ℝ) :
    globalReplayExpectation t 0 R (fun x => max x 0)≤replayPositiveBudget*rankSlotDensity t := by
  have functions : (fun x : ℝ => max x 0)=(fun x => id x+max (-x) 0) := by
    funext x
    by_cases h : 0≤x
    · simp only [id_eq,max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
    · have hx : x≤0 := (lt_of_not_ge h).le
      simp only [id_eq,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
      ring
  rw [functions,globalReplayExpectation_add]
  have mean := globalReplay_mean_upper t 0 R
  have negative := globalReplay_negative_terminal ht R
  have strict := globalReplayNegative_root ht R
  unfold replayPositiveBudget
  nlinarith only [mean,negative,strict]

end
end WAVLTree
