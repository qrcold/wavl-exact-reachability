import WAVLTree.GlobalReplayActivity

namespace WAVLTree
noncomputable section

def globalReplayHit : Tree→ℝ→ℝ→ℝ
  | .nil,b,R => if R≤b then 1 else 0
  | .node key rank l r,b,R =>
    if R≤b then 1 else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayHit l (b+e.1.credit) R+
      e.2.probability*globalReplayHit r (b+e.2.credit) R

/-- Probability of reaching d actual (1,1) transitions before a NIL or a
nonbalanced stop. No artificial credit barrier is imposed here. -/
def globalReplaySurvival : Tree→Nat→ℝ
  | _,0 => 1
  | .nil,_+1 => 0
  | .node key rank l r,d+1 =>
    let e := actualReplayEdges key rank l r
    if replayBalanced rank l r then
      e.1.probability*globalReplaySurvival l d+e.2.probability*globalReplaySurvival r d
    else e.1.probability*globalReplaySurvival l (d+1)+e.2.probability*globalReplaySurvival r (d+1)

theorem globalReplayHit_bounds (t : Tree) (b R : ℝ) :
    0≤globalReplayHit t b R ∧ globalReplayHit t b R≤1 := by
  induction t generalizing b with
  | nil => simp only [globalReplayHit]; split <;> norm_num
  | node key rank l r il ir =>
    rw [globalReplayHit]
    split
    · norm_num
    · let e := actualReplayEdges key rank l r
      have left := il (b+e.1.credit)
      have right := ir (b+e.2.credit)
      have lp := e.1.probability_positive.le
      have rp := e.2.probability_positive.le
      constructor
      · exact add_nonneg (mul_nonneg lp left.1) (mul_nonneg rp right.1)
      · have ll := mul_le_mul_of_nonneg_left left.2 lp
        have rr := mul_le_mul_of_nonneg_left right.2 rp
        have sum : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
        nlinarith only [ll,rr,sum]

theorem globalReplayHit_paid (t : Tree) (b R : ℝ) (Rp : 0≤R) :
    R*globalReplayHit t b R≤globalReplayExpectation t b R (fun x => max x 0) := by
  induction t generalizing b with
  | nil =>
    rw [globalReplayHit,globalReplayExpectation]
    split
    · simpa only [mul_one] using (show R≤max b 0 from le_trans ‹R≤b› (le_max_left b 0))
    · simpa only [mul_zero] using le_max_right b 0
  | node key rank l r il ir =>
    by_cases hit : R≤b
    · simp only [globalReplayHit,globalReplayExpectation,ite_eq_left hit,mul_one]
      exact hit.trans (le_max_left b 0)
    · let e := actualReplayEdges key rank l r
      have left := mul_le_mul_of_nonneg_left (il (b+e.1.credit)) e.1.probability_positive.le
      have right := mul_le_mul_of_nonneg_left (ir (b+e.2.credit)) e.2.probability_positive.le
      have gap : 0≤1-e.1.probability-e.2.probability := by
        have sum : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
        linarith
      have kill := mul_nonneg gap (le_max_right (max b 0) 0)
      rw [globalReplayHit,globalReplayExpectation,ite_eq_right hit,ite_eq_right hit]
      nlinarith only [left,right,kill]

theorem globalReplaySurvival_bounds (t : Tree) (d : Nat) :
    0≤globalReplaySurvival t d ∧ globalReplaySurvival t d≤1 := by
  induction t generalizing d with
  | nil => cases d <;> simp [globalReplaySurvival]
  | node key rank l r il ir =>
    cases d with
    | zero => simp [globalReplaySurvival]
    | succ d =>
      let e := actualReplayEdges key rank l r
      have lp := e.1.probability_positive.le
      have rp := e.2.probability_positive.le
      have sum : e.1.probability+e.2.probability≤1 := actualReplayEdges_probability_sum key rank l r
      have combine (k : Nat) :
          0≤e.1.probability*globalReplaySurvival l k+e.2.probability*globalReplaySurvival r k ∧
            e.1.probability*globalReplaySurvival l k+e.2.probability*globalReplaySurvival r k≤1 := by
        have left := il k
        have right := ir k
        constructor
        · exact add_nonneg (mul_nonneg lp left.1) (mul_nonneg rp right.1)
        · have ll := mul_le_mul_of_nonneg_left left.2 lp
          have rr := mul_le_mul_of_nonneg_left right.2 rp
          nlinarith only [ll,rr,sum]
      rw [globalReplaySurvival]
      split
      · exact combine d
      · exact combine (d+1)

theorem globalReplaySurvival_cut (t : Tree) (d : Nat) (b R : ℝ) :
    (d:ℝ)*globalReplaySurvival t d≤
      (d:ℝ)*globalReplayHit t b R+globalReplayBalancedCount t b R := by
  induction t generalizing d b with
  | nil =>
    cases d with
    | zero => simp [globalReplaySurvival,globalReplayBalancedCount]
    | succ d =>
      simp only [globalReplaySurvival,globalReplayBalancedCount,mul_zero,add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (globalReplayHit_bounds _ _ _).1
  | node key rank l r il ir =>
    cases d with
    | zero => simpa only [Nat.cast_zero,zero_mul,zero_add] using globalReplayBalancedCount_nonnegative (.node key rank l r) b R
    | succ d =>
      by_cases hit : R≤b
      · rw [globalReplayHit,globalReplayBalancedCount,ite_eq_left hit,ite_eq_left hit,mul_one,add_zero]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (globalReplaySurvival_bounds _ _).2
      · let e := actualReplayEdges key rank l r
        have lh := (globalReplayHit_bounds l (b+e.1.credit) R).1
        have rh := (globalReplayHit_bounds r (b+e.2.credit) R).1
        rw [globalReplayHit,globalReplayBalancedCount,ite_eq_right hit,ite_eq_right hit,globalReplaySurvival]
        by_cases balanced : replayBalanced rank l r
        · simp only [ite_eq_left balanced]
          have left := mul_le_mul_of_nonneg_left (il d (b+e.1.credit)) e.1.probability_positive.le
          have right := mul_le_mul_of_nonneg_left (ir d (b+e.2.credit)) e.2.probability_positive.le
          have bound := (globalReplaySurvival_bounds (.node key rank l r) (d+1)).2
          rw [globalReplaySurvival,ite_eq_left balanced] at bound
          push_cast
          have nonneg := add_nonneg (mul_nonneg e.1.probability_positive.le lh) (mul_nonneg e.2.probability_positive.le rh)
          nlinarith only [left,right,bound,nonneg]
        · simp only [ite_eq_right balanced]
          have left := mul_le_mul_of_nonneg_left (il (d+1) (b+e.1.credit)) e.1.probability_positive.le
          have right := mul_le_mul_of_nonneg_left (ir (d+1) (b+e.2.credit)) e.2.probability_positive.le
          nlinarith only [left,right]

def replaySurvivalBudget : ℝ := replayPositiveBudget+2*replayActivityBudget

theorem replaySurvivalBudget_positive : 0<replaySurvivalBudget := by
  unfold replaySurvivalBudget
  linarith [replayPositiveBudget_positive,replayActivityBudget_positive]

/-- A global, simultaneous survival bound for ANY legal original target. -/
theorem globalReplaySurvival_sqrt {t : Tree} (ht : RankWAVL t) (d : Nat) (dp : 0<d) :
    globalReplaySurvival t d*Real.sqrt (d:ℝ)≤replaySurvivalBudget*rankSlotDensity t := by
  have dn : 0<(d:ℝ) := by exact_mod_cast dp
  have root : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr dn
  have rootSq := Real.sq_sqrt dn.le
  have rootOne : 1≤Real.sqrt (d:ℝ) := by
    have one : (1:ℝ)≤d := by exact_mod_cast dp
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt one
  have cut := globalReplaySurvival_cut t d 0 (Real.sqrt (d:ℝ))
  rw [←rootSq] at cut
  simp only [Real.sqrt_sq root.le] at cut
  have hit := (globalReplayHit_paid t 0 (Real.sqrt (d:ℝ)) root.le).trans
    (globalReplay_positive_terminal ht (Real.sqrt (d:ℝ)))
  have paid := mul_le_mul_of_nonneg_left hit root.le
  have activity := globalReplayBalancedCount_root ht (Real.sqrt (d:ℝ)) root.le
  have absorb := mul_le_mul_of_nonneg_left rootOne
    (mul_nonneg replayActivityBudget_positive.le (rankSlotDensity_positive t).le)
  have squared : Real.sqrt (d:ℝ)*(globalReplaySurvival t d*Real.sqrt (d:ℝ))≤
      Real.sqrt (d:ℝ)*(replaySurvivalBudget*rankSlotDensity t) := by
    unfold replaySurvivalBudget
    nlinarith only [cut,paid,activity,absorb,rootSq]
  exact (mul_le_mul_iff_right₀ root).mp squared

end
end WAVLTree
