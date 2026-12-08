import WAVLTree.MarkedReplayBranches

namespace WAVLTree
noncomputable section

def markedReplayNext (rank : Nat) (l r : Tree) (d : Nat) : Nat :=
  if replayBalanced rank l r then d else d+1

/-- The same finite original tree, stopped after a fixed number of actual
11 transitions. Strict-step marks are analysis weights only. -/
def markedReplayExpectation : Tree→Nat→ℝ→ℝ→(ℝ→ℝ)→ℝ
  | _,0,b,_,f => f b
  | .nil,_+1,b,_,f => f b
  | .node key rank l r,d+1,b,R,f =>
    if R≤b then f b else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      q.1*markedReplayExpectation l next (b+e.1.credit) R f+
      q.2*markedReplayExpectation r next (b+e.2.credit) R f+
      (1-q.1-q.2)*f (max b 0)

def markedReplayNegative : Tree→Nat→ℝ→ℝ→ℝ
  | _,0,_,_ => 0
  | .nil,_+1,_,_ => 0
  | .node key rank l r,d+1,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      q.1*markedReplayNegative l next (b+e.1.credit) R+
      q.2*markedReplayNegative r next (b+e.2.credit) R+
      if replayBalanced rank l r then 0 else replayNegativePenalty b

theorem markedReplayExpectation_zero (t : Tree) (b R : ℝ) (f : ℝ→ℝ) :
    markedReplayExpectation t 0 b R f=f b := by cases t <;> rfl

theorem markedReplayNegative_zero (t : Tree) (b R : ℝ) : markedReplayNegative t 0 b R=0 := by
  cases t <;> rfl

theorem markedReplayExpectation_constant (t : Tree) (n : Nat) (b R c : ℝ) :
    markedReplayExpectation t n b R (fun _ => c)=c := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      rw [markedReplayExpectation]
      split
      · rfl
      · try dsimp only
        rw [il,ir]
        ring

theorem markedReplayExpectation_add (t : Tree) (n : Nat) (b R : ℝ) (f g : ℝ→ℝ) :
    markedReplayExpectation t n b R (fun x => f x+g x)=
      markedReplayExpectation t n b R f+markedReplayExpectation t n b R g := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      simp only [markedReplayExpectation]
      split
      · rfl
      · try dsimp only
        rw [il,ir]
        ring

theorem markedReplayExpectation_smul (t : Tree) (n : Nat) (b R c : ℝ) (f : ℝ→ℝ) :
    markedReplayExpectation t n b R (fun x => c*f x)=c*markedReplayExpectation t n b R f := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      simp only [markedReplayExpectation]
      split
      · rfl
      · try dsimp only
        rw [il,ir]
        ring

theorem markedReplayExpectation_monotone (t : Tree) (n : Nat) (b R : ℝ)
    (f g : ℝ→ℝ) (bound : ∀ x,f x≤g x) :
    markedReplayExpectation t n b R f≤markedReplayExpectation t n b R g := by
  induction t generalizing n b with
  | nil => cases n <;> exact bound b
  | node key rank l r il ir =>
    cases n with
    | zero => exact bound b
    | succ d =>
      simp only [markedReplayExpectation]
      split
      · exact bound b
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        have positive := markedReplayWeights_positive key rank l r
        have gap : 0≤1-q.1-q.2 := by
          have h:=markedReplayWeights_sum key rank l r
          change q.1+q.2≤1 at h
          linarith only [h]
        try dsimp only
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (il _ _) positive.1.le)
          (mul_le_mul_of_nonneg_left (ir _ _) positive.2.le)) (mul_le_mul_of_nonneg_left (bound _) gap)

theorem markedReplayExpectation_nonnegative (t : Tree) (n : Nat) (b R : ℝ)
    (f : ℝ→ℝ) (positive : ∀ x,0≤f x) : 0≤markedReplayExpectation t n b R f := by
  have compare := markedReplayExpectation_monotone t n b R (fun _ => 0) f positive
  simpa only [markedReplayExpectation_constant] using compare

theorem markedReplayNegative_nonnegative (t : Tree) (n : Nat) (b R : ℝ) :
    0≤markedReplayNegative t n b R := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      rw [markedReplayNegative]
      split
      · rfl
      · try dsimp only
        have positive := markedReplayWeights_positive key rank l r
        apply add_nonneg
        · exact add_nonneg (mul_nonneg positive.1.le (il _ _)) (mul_nonneg positive.2.le (ir _ _))
        · split
          · rfl
          · exact replayNegativePenalty_nonnegative b

end
end WAVLTree
