import WAVLTree.GlobalReplayExpectation

namespace WAVLTree
noncomputable section

def replayBalanced (rank : Nat) (l r : Tree) : Prop := level l=rank ∧ level r=rank
instance (rank : Nat) (l r : Tree) : Decidable (replayBalanced rank l r) := inferInstanceAs (Decidable (_ ∧ _))

theorem actualReplayEdges_balanced {key : Rat} {rank : Nat} {l r : Tree}
    (h : replayBalanced rank l r) :
    actualReplayEdges key rank l r=(.eligibleLeft,.plainOne) := by
  have no22 : ¬is22 (.node key rank l r) := by
    intro bad
    have b := bad.1
    rcases h with ⟨hl,hr⟩
    omega
  change level l=rank ∧ level r=rank at h
  simp only [actualReplayEdges,if_neg no22,if_pos h]

theorem actualReplayEdges_strict {key : Rat} {rank : Nat} {l r : Tree}
    (h : ¬replayBalanced rank l r) :
    (actualReplayEdges key rank l r).1.probability+(actualReplayEdges key rank l r).2.probability≤(3:ℝ)/4 ∧
    (-criticalStrictCreditBound≤(actualReplayEdges key rank l r).1.credit ∧
      (actualReplayEdges key rank l r).1.credit≤0) ∧
    (-criticalStrictCreditBound≤(actualReplayEdges key rank l r).2.credit ∧
      (actualReplayEdges key rank l r).2.credit≤0) := by
  have bounds := critical_strict_credits_bounded.2
  have one := bounds ReplayEdgeKind.plainOne (by simp)
  have two := bounds ReplayEdgeKind.plainTwo (by simp)
  have cover := bounds ReplayEdgeKind.coveredLeft (by simp)
  change ¬(level l=rank ∧ level r=rank) at h
  unfold actualReplayEdges
  split
  · exact ⟨critical_strict_branch_probability.1,cover,two⟩
  · split_ifs
    · exact ⟨critical_strict_branch_probability.2,one,two⟩
    · exact ⟨by simpa only [add_comm] using critical_strict_branch_probability.2,two,one⟩

theorem two_sqrt_products_le {q r u v : ℝ} (hq : 0≤q) (hr : 0≤r) (hu : 0≤u) (hv : 0≤v) :
    Real.sqrt q*Real.sqrt u+Real.sqrt r*Real.sqrt v≤Real.sqrt (q+r)*Real.sqrt (u+v) := by
  have sqQ := Real.sq_sqrt hq
  have sqR := Real.sq_sqrt hr
  have sqU := Real.sq_sqrt hu
  have sqV := Real.sq_sqrt hv
  have sqS := Real.sq_sqrt (add_nonneg hq hr)
  have sqT := Real.sq_sqrt (add_nonneg hu hv)
  have cross := sq_nonneg (Real.sqrt q*Real.sqrt v-Real.sqrt r*Real.sqrt u)
  have squared : (Real.sqrt q*Real.sqrt u+Real.sqrt r*Real.sqrt v)^2≤
      (Real.sqrt (q+r)*Real.sqrt (u+v))^2 := by
    nlinarith only [cross,sqQ,sqR,sqU,sqV,sqS,sqT]
  nlinarith [Real.sqrt_nonneg (q+r),Real.sqrt_nonneg (u+v),
    mul_nonneg (Real.sqrt_nonneg (q+r)) (Real.sqrt_nonneg (u+v))]

theorem ReplayEdgeKind.half_credit_cost (e : ReplayEdgeKind) :
    e.probability*Real.exp (-(criticalCreditLog*e.credit)/2)=
      Real.sqrt e.probability*Real.sqrt e.rankCost := by
  have identity := e.probability_credit_cost
  have exponential : (Real.exp (-(criticalCreditLog*e.credit)/2))^2=
      Real.exp (-(criticalCreditLog*e.credit)) := by
    rw [←Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have qp := e.probability_positive
  have cp := e.rankCost_positive
  have qs := Real.sq_sqrt qp.le
  have cs := Real.sq_sqrt cp.le
  have squared : (e.probability*Real.exp (-(criticalCreditLog*e.credit)/2))^2=
      (Real.sqrt e.probability*Real.sqrt e.rankCost)^2 := by
    rw [mul_pow,exponential,mul_pow,qs,cs]
    calc
      _ = e.probability*(e.probability*Real.exp (-(criticalCreditLog*e.credit))) := by ring
      _ = _ := by rw [identity]
  have lhs : 0≤e.probability*Real.exp (-(criticalCreditLog*e.credit)/2) := by positivity
  have rhs : 0≤Real.sqrt e.probability*Real.sqrt e.rankCost := by positivity
  nlinarith only [squared,lhs,rhs]

theorem actualReplay_half_density {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) (b : ℝ) :
    (actualReplayEdges key rank l r).1.probability*
        Real.exp (-(criticalCreditLog*(b+(actualReplayEdges key rank l r).1.credit))/2)*Real.sqrt (rankSlotDensity l)+
      (actualReplayEdges key rank l r).2.probability*
        Real.exp (-(criticalCreditLog*(b+(actualReplayEdges key rank l r).2.credit))/2)*Real.sqrt (rankSlotDensity r)≤
    Real.exp (-(criticalCreditLog*b)/2)*
      Real.sqrt ((actualReplayEdges key rank l r).1.probability+(actualReplayEdges key rank l r).2.probability)*
      Real.sqrt (rankSlotDensity (.node key rank l r)) := by
  let e := actualReplayEdges key rank l r
  have combine := two_sqrt_products_le e.1.probability_positive.le e.2.probability_positive.le
    (mul_nonneg e.1.rankCost_positive.le (rankSlotDensity_positive l).le)
    (mul_nonneg e.2.rankCost_positive.le (rankSlotDensity_positive r).le)
  rw [Real.sqrt_mul e.1.rankCost_positive.le,Real.sqrt_mul e.2.rankCost_positive.le] at combine
  have density := rankSlotDensity_join key rank l r ht
  change rankSlotDensity (.node key rank l r)=e.1.rankCost*rankSlotDensity l+e.2.rankCost*rankSlotDensity r at density
  rw [←density] at combine
  have expand (edge : ReplayEdgeKind) :
      Real.exp (-(criticalCreditLog*(b+edge.credit))/2)=
        Real.exp (-(criticalCreditLog*b)/2)*Real.exp (-(criticalCreditLog*edge.credit)/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  change e.1.probability*Real.exp (-(criticalCreditLog*(b+e.1.credit))/2)*Real.sqrt (rankSlotDensity l)+
    e.2.probability*Real.exp (-(criticalCreditLog*(b+e.2.credit))/2)*Real.sqrt (rankSlotDensity r)≤_
  rw [expand,expand]
  calc
    _ = Real.exp (-(criticalCreditLog*b)/2)*
        (e.1.probability*Real.exp (-(criticalCreditLog*e.1.credit)/2)*Real.sqrt (rankSlotDensity l)+
        e.2.probability*Real.exp (-(criticalCreditLog*e.2.credit)/2)*Real.sqrt (rankSlotDensity r)) := by ring
    _ ≤ _ := by
      rw [e.1.half_credit_cost,e.2.half_credit_cost]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left combine (Real.exp_pos _).le

end
end WAVLTree
