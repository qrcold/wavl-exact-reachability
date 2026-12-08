import WAVLTree.MarkedReplayActivity

namespace WAVLTree
noncomputable section

def markedReplayHit : Tree→Nat→ℝ→ℝ→ℝ
  | _,0,b,R => if R≤b then 1 else 0
  | .nil,_+1,b,R => if R≤b then 1 else 0
  | .node key rank l r,d+1,b,R =>
    if R≤b then 1 else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      q.1*markedReplayHit l next (b+e.1.credit) R+q.2*markedReplayHit r next (b+e.2.credit) R

def markedReplaySurvival : Tree→Nat→ℝ
  | _,0 => 1
  | .nil,_+1 => 0
  | .node key rank l r,d+1 =>
    let q := markedReplayWeights key rank l r
    let next := markedReplayNext rank l r d
    q.1*markedReplaySurvival l next+q.2*markedReplaySurvival r next

theorem markedReplayHit_bounds (t : Tree) (n : Nat) (b R : ℝ) :
    0≤markedReplayHit t n b R ∧ markedReplayHit t n b R≤1 := by
  induction t generalizing n b with
  | nil => cases n <;> simp only [markedReplayHit] <;> split <;> norm_num
  | node key rank l r il ir =>
    cases n with
    | zero => simp only [markedReplayHit]; split <;> norm_num
    | succ d =>
      rw [markedReplayHit]
      split
      · norm_num
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := il next (b+e.1.credit)
        have right := ir next (b+e.2.credit)
        have total : q.1+q.2≤1 := markedReplayWeights_sum key rank l r
        have ll := mul_le_mul_of_nonneg_left left.2 positive.1.le
        have rr := mul_le_mul_of_nonneg_left right.2 positive.2.le
        constructor
        · exact add_nonneg (mul_nonneg positive.1.le left.1) (mul_nonneg positive.2.le right.1)
        · nlinarith only [ll,rr,total]

theorem markedReplaySurvival_bounds (t : Tree) (n : Nat) :
    0≤markedReplaySurvival t n ∧ markedReplaySurvival t n≤1 := by
  induction t generalizing n with
  | nil => cases n <;> simp [markedReplaySurvival]
  | node key rank l r il ir =>
    cases n with
    | zero => simp [markedReplaySurvival]
    | succ d =>
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      have positive := markedReplayWeights_positive key rank l r
      have left := il next
      have right := ir next
      have total : q.1+q.2≤1 := markedReplayWeights_sum key rank l r
      have ll := mul_le_mul_of_nonneg_left left.2 positive.1.le
      have rr := mul_le_mul_of_nonneg_left right.2 positive.2.le
      rw [markedReplaySurvival]
      constructor
      · exact add_nonneg (mul_nonneg positive.1.le left.1) (mul_nonneg positive.2.le right.1)
      · nlinarith only [ll,rr,total]

theorem markedReplayHit_paid (t : Tree) (n : Nat) (b R : ℝ) (Rp : 0≤R) :
    R*markedReplayHit t n b R≤markedReplayExpectation t n b R (fun x => max x 0) := by
  have boundary (a : ℝ) : R*(if R≤a then (1:ℝ) else 0)≤max a 0 := by
    split
    · simpa only [mul_one] using (show R≤max a 0 from le_trans ‹R≤a› (le_max_left a 0))
    · simpa only [mul_zero] using le_max_right a 0
  induction t generalizing n b with
  | nil => cases n <;> exact boundary b
  | node key rank l r il ir =>
    cases n with
    | zero => exact boundary b
    | succ d =>
      by_cases hit : R≤b
      · simp only [markedReplayHit,markedReplayExpectation,ite_eq_left hit,mul_one]
        exact hit.trans (le_max_left b 0)
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit)) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit)) positive.2.le
        have gap : 0≤1-q.1-q.2 := by
          have sum := markedReplayWeights_sum key rank l r
          change q.1+q.2≤1 at sum
          linarith only [sum]
        have killed := mul_nonneg gap (le_max_right (max b 0) 0)
        rw [markedReplayHit,markedReplayExpectation,ite_eq_right hit,ite_eq_right hit]
        nlinarith only [left,right,killed]

/-- Reaching the clock without an earlier upper hit has used all n
actual balanced transitions. This is a finite activity inequality. -/
theorem markedReplaySurvival_cut (t : Tree) (n : Nat) (b R : ℝ) :
    (n:ℝ)*markedReplaySurvival t n≤(n:ℝ)*markedReplayHit t n b R+markedReplayBalancedCount t n b R := by
  induction t generalizing n b with
  | nil =>
    cases n with
    | zero => simp [markedReplayBalancedCount]
    | succ n =>
      simp only [markedReplaySurvival,markedReplayBalancedCount,mul_zero,add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (markedReplayHit_bounds _ _ _ _).1
  | node key rank l r il ir =>
    cases n with
    | zero => simp [markedReplayBalancedCount]
    | succ d =>
      by_cases hit : R≤b
      · rw [markedReplayHit,markedReplayBalancedCount,ite_eq_left hit,ite_eq_left hit,mul_one,add_zero]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (markedReplaySurvival_bounds _ _).2
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        have positive := markedReplayWeights_positive key rank l r
        rw [markedReplaySurvival,markedReplayHit,markedReplayBalancedCount,ite_eq_right hit,ite_eq_right hit]
        by_cases balanced : replayBalanced rank l r
        · simp only [markedReplayNext,ite_eq_left balanced]
          have left := mul_le_mul_of_nonneg_left (il d (b+e.1.credit)) positive.1.le
          have right := mul_le_mul_of_nonneg_left (ir d (b+e.2.credit)) positive.2.le
          have bound := (markedReplaySurvival_bounds (.node key rank l r) (d+1)).2
          simp only [markedReplaySurvival,markedReplayNext,ite_eq_left balanced] at bound
          have hitMass := add_nonneg
            (mul_nonneg positive.1.le (markedReplayHit_bounds l d (b+e.1.credit) R).1)
            (mul_nonneg positive.2.le (markedReplayHit_bounds r d (b+e.2.credit) R).1)
          push_cast
          nlinarith only [left,right,bound,hitMass]
        · simp only [markedReplayNext,ite_eq_right balanced]
          have left := mul_le_mul_of_nonneg_left (il (d+1) (b+e.1.credit)) positive.1.le
          have right := mul_le_mul_of_nonneg_left (ir (d+1) (b+e.2.credit)) positive.2.le
          nlinarith only [left,right]

def markedReplaySurvivalBudget : ℝ := markedReplayPositiveBudget+2*markedReplayActivityBudget

theorem markedReplaySurvivalBudget_positive : 0<markedReplaySurvivalBudget := by
  unfold markedReplaySurvivalBudget
  linarith [markedReplayPositiveBudget_positive,markedReplayActivityBudget_positive]

/-- Uniform survival at a fixed number of real 11 transitions, retaining
the strict-count mark and the simultaneous original rank budget. -/
theorem markedReplaySurvival_sqrt {t : Tree} (ht : RankWAVL t) (d : Nat) (dp : 0<d) :
    markedReplaySurvival t d*Real.sqrt (d:ℝ)≤markedReplaySurvivalBudget*Real.sqrt (rankSlotDensity t) := by
  have dn : 0<(d:ℝ) := by exact_mod_cast dp
  have root := Real.sqrt_pos.mpr dn
  have rootSquare := Real.sq_sqrt dn.le
  have rootOne : 1≤Real.sqrt (d:ℝ) := by
    have one : (1:ℝ)≤d := by exact_mod_cast dp
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt one
  have cut := markedReplaySurvival_cut t d 0 (Real.sqrt (d:ℝ))
  rw [←rootSquare] at cut
  simp only [Real.sqrt_sq root.le] at cut
  have hit := (markedReplayHit_paid t d 0 (Real.sqrt (d:ℝ)) root.le).trans
    (markedReplay_positive_root ht d (Real.sqrt (d:ℝ)))
  have paid := mul_le_mul_of_nonneg_left hit root.le
  have activity := markedReplayBalancedCount_root ht d (Real.sqrt (d:ℝ)) root.le
  have absorb := mul_le_mul_of_nonneg_left rootOne
    (mul_nonneg markedReplayActivityBudget_positive.le (Real.sqrt_nonneg (rankSlotDensity t)))
  have combined : Real.sqrt (d:ℝ)*(markedReplaySurvival t d*Real.sqrt (d:ℝ))≤
      Real.sqrt (d:ℝ)*(markedReplaySurvivalBudget*Real.sqrt (rankSlotDensity t)) := by
    unfold markedReplaySurvivalBudget
    nlinarith only [cut,paid,activity,absorb,rootSquare]
  exact (mul_le_mul_iff_right₀ root).mp combined

end
end WAVLTree
