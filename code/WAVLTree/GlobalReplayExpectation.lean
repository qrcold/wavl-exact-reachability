import WAVLTree.GlobalRankCost

namespace WAVLTree
noncomputable section

theorem actualReplayEdges_probability_sum (key : Rat) (rank : Nat) (l r : Tree) :
    (actualReplayEdges key rank l r).1.probability+(actualReplayEdges key rank l r).2.probability≤1 := by
  unfold actualReplayEdges
  split
  · have h := critical_strict_branch_probability.1
    simpa only using h.trans (by norm_num : (3:ℝ)/4≤1)
  · split
    · simp only [ReplayEdgeKind.probability]
      linarith
    · split
      · exact critical_strict_branch_probability.2.trans (by norm_num)
      · simpa only [add_comm] using critical_strict_branch_probability.2.trans (by norm_num : (3:ℝ)/4≤1)

theorem ReplayEdgeKind.probability_cost_shift (e : ReplayEdgeKind) (b : ℝ) :
    e.probability*Real.exp (-(criticalCreditLog*(b+e.credit)))=
      Real.exp (-(criticalCreditLog*b))*e.rankCost := by
  rw [show -(criticalCreditLog*(b+e.credit))=-(criticalCreditLog*b)+-(criticalCreditLog*e.credit) by ring,
    Real.exp_add]
  calc
    _ = Real.exp (-(criticalCreditLog*b))*(e.probability*Real.exp (-(criticalCreditLog*e.credit))) := by ring
    _ = _ := by rw [e.probability_credit_cost]

/-- Finite sampling of the REAL original target's edges. The missing
nonbalanced weight stops at max(b,0); reaching R also stops the analysis. -/
def globalReplayExpectation : Tree→ℝ→ℝ→(ℝ→ℝ)→ℝ
  | .nil,b,_,f => f b
  | .node key rank l r,b,R,f =>
    if R≤b then f b else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayExpectation l (b+e.1.credit) R f+
      e.2.probability*globalReplayExpectation r (b+e.2.credit) R f+
      (1-e.1.probability-e.2.probability)*f (max b 0)

def globalReplayKill : Tree→ℝ→ℝ→ℝ
  | .nil,_,_ => 0
  | .node key rank l r,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayKill l (b+e.1.credit) R+
      e.2.probability*globalReplayKill r (b+e.2.credit) R+
      (1-e.1.probability-e.2.probability)

theorem globalReplayExpectation_constant (t : Tree) (b R c : ℝ) :
    globalReplayExpectation t b R (fun _ => c)=c := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayExpectation]
    split
    · rfl
    · dsimp only
      rw [il,ir]
      ring

theorem globalReplayExpectation_monotone (t : Tree) (b R : ℝ) (f g : ℝ→ℝ) (bound : ∀ x,f x≤g x) :
    globalReplayExpectation t b R f≤globalReplayExpectation t b R g := by
  induction t generalizing b with
  | nil => exact bound b
  | node key rank l r il ir =>
    rw [globalReplayExpectation,globalReplayExpectation]
    split
    · exact bound b
    · let e := actualReplayEdges key rank l r
      have lp := e.1.probability_positive
      have rp := e.2.probability_positive
      have gap : 0≤1-e.1.probability-e.2.probability := by
        have h := actualReplayEdges_probability_sum key rank l r
        change e.1.probability+e.2.probability≤1 at h
        linarith
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (il _) lp.le)
        (mul_le_mul_of_nonneg_left (ir _) rp.le)) (mul_le_mul_of_nonneg_left (bound _) gap)

theorem globalReplayKill_bounds (t : Tree) (b R : ℝ) :
    0≤globalReplayKill t b R ∧ globalReplayKill t b R≤1 := by
  induction t generalizing b with
  | nil => simp [globalReplayKill]
  | node key rank l r il ir =>
    rw [globalReplayKill]
    split
    · norm_num
    · let e := actualReplayEdges key rank l r
      have lp := e.1.probability_positive
      have rp := e.2.probability_positive
      have total : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
      have gap : 0≤1-e.1.probability-e.2.probability := by linarith
      have left := il (b+e.1.credit)
      have right := ir (b+e.2.credit)
      have l0 := mul_nonneg lp.le left.1
      have r0 := mul_nonneg rp.le right.1
      have l1 := mul_le_mul_of_nonneg_left left.2 lp.le
      have r1 := mul_le_mul_of_nonneg_left right.2 rp.le
      constructor <;> nlinarith only [gap,l0,r0,l1,r1]

/-- The real rank/NIL budget pays the complete exponential terminal cost;
all nonbalanced stops together add at most one unit, not one per level. -/
theorem globalReplay_exponential_cost {t : Tree} (ht : RankWAVL t) (b R : ℝ) :
    globalReplayExpectation t b R (fun x => Real.exp (-(criticalCreditLog*x)))≤
      rankSlotDensity t*Real.exp (-(criticalCreditLog*b))+globalReplayKill t b R := by
  induction ht generalizing b with
  | nil => simp [globalReplayExpectation,globalReplayKill,rankSlotDensity_nil]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    by_cases hit : R≤b
    · rw [globalReplayExpectation,globalReplayKill,ite_eq_left hit,ite_eq_left hit,add_zero]
      have density := rankSlotDensity_ge_one valid
      have scaled := mul_le_mul_of_nonneg_right density (show 0≤Real.exp (-(criticalCreditLog*b)) by positivity)
      simpa only [one_mul] using scaled
    · let e := actualReplayEdges key rank l r
      let gap := 1-e.1.probability-e.2.probability
      have lp := e.1.probability_positive
      have rp := e.2.probability_positive
      have gap0 : 0≤gap := by
        have total : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
        dsimp [gap]
        linarith
      have left := mul_le_mul_of_nonneg_left (il (b+e.1.credit)) lp.le
      have right := mul_le_mul_of_nonneg_left (ir (b+e.2.credit)) rp.le
      have expSmall : Real.exp (-(criticalCreditLog*max b 0))≤1 :=
        Real.exp_le_one_iff.mpr (by have h:=le_max_right b 0; nlinarith [criticalCreditLog_pos])
      have killed := mul_le_mul_of_nonneg_left expSmall gap0
      have lc := e.1.probability_cost_shift b
      have rc := e.2.probability_cost_shift b
      have lpaid := congrArg (fun z : ℝ => z*rankSlotDensity l) lc
      have rpaid := congrArg (fun z : ℝ => z*rankSlotDensity r) rc
      have density := rankSlotDensity_join key rank l r valid
      have combined := congrArg (fun z : ℝ => z*Real.exp (-(criticalCreditLog*b))) density
      rw [globalReplayExpectation,globalReplayKill,ite_eq_right hit,ite_eq_right hit]
      change e.1.probability*globalReplayExpectation l (b+e.1.credit) R _+
        e.2.probability*globalReplayExpectation r (b+e.2.credit) R _+
        gap*Real.exp (-(criticalCreditLog*max b 0))≤
        rankSlotDensity (.node key rank l r)*Real.exp (-(criticalCreditLog*b))+
          (e.1.probability*globalReplayKill l (b+e.1.credit) R+
           e.2.probability*globalReplayKill r (b+e.2.credit) R+gap)
      change rankSlotDensity (.node key rank l r)*Real.exp (-(criticalCreditLog*b))=
        (e.1.rankCost*rankSlotDensity l+e.2.rankCost*rankSlotDensity r)*Real.exp (-(criticalCreditLog*b)) at combined
      nlinarith only [left,right,killed,lpaid,rpaid,combined]

theorem globalReplay_exponential_root {t : Tree} (ht : RankWAVL t) (R : ℝ) :
    globalReplayExpectation t 0 R (fun x => Real.exp (-(criticalCreditLog*x)))≤rankSlotDensity t+1 := by
  have cost := globalReplay_exponential_cost ht 0 R
  have kill := (globalReplayKill_bounds t 0 R).2
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one] at cost
  linarith

end
end WAVLTree
