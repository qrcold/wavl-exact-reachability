import WAVLTree.OriginalReplayKernelFold
import WAVLTree.CenteredWordUniverse

namespace WAVLTree
noncomputable section

structure StrictReplayCounts where
  one : Nat
  two : Nat
  cover : Nat
  deriving DecidableEq

def StrictReplayCounts.zero : StrictReplayCounts := ⟨0,0,0⟩
def StrictReplayCounts.total (C : StrictReplayCounts) : Nat := C.one+C.two+C.cover

def StrictReplayCounts.consume (C : StrictReplayCounts) : ReplayEdgeKind→Option StrictReplayCounts
  | .plainOne => if C.one=0 then none else some {C with one:=C.one-1}
  | .plainTwo => if C.two=0 then none else some {C with two:=C.two-1}
  | .coveredLeft => if C.cover=0 then none else some {C with cover:=C.cover-1}
  | .eligibleLeft => none

theorem StrictReplayCounts.consume_zero (edge : ReplayEdgeKind) :
    StrictReplayCounts.zero.consume edge=none := by
  cases edge <;> simp [consume,zero]

theorem StrictReplayCounts.consume_total {C D : StrictReplayCounts} {edge : ReplayEdgeKind}
    (consumed : C.consume edge=some D) : D.total+1=C.total := by
  cases edge <;> simp only [consume] at consumed
  · contradiction
  · split at consumed
    · contradiction
    · cases consumed
      simp only [total]
      omega
  · split at consumed
    · contradiction
    · cases consumed
      simp only [total]
      omega
  · split at consumed
    · contradiction
    · cases consumed
      simp only [total]
      omega

/-- Marked mass of real original source positions with the fixed neutral
word and the THREE exact strict-edge counts. The barrier is checked along
the actual original path; no strict-step ordering is enumerated. -/
def strictReplayWordMass : Tree→List Bool→StrictReplayCounts→ℝ→ℝ→ℝ
  | .nil,_,_,_,_ => 0
  | .node key rank l r,w,C,b,A =>
    if b+A<0 then 0 else
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      if replayBalanced rank l r then
        match w with
        | [] => if C=StrictReplayCounts.zero then 1 else 0
        | false::v => q.1*strictReplayWordMass l v C (b+e.1.credit) A
        | true::v => q.2*strictReplayWordMass r v C (b+e.2.credit) A
      else
        (if w=[] ∧ C=StrictReplayCounts.zero then 1 else 0)+
        q.1*(C.consume e.1).elim 0 (fun D => strictReplayWordMass l w D (b+e.1.credit) A)+
        q.2*(C.consume e.2).elim 0 (fun D => strictReplayWordMass r w D (b+e.2.credit) A)

theorem strictReplayWordMass_negative (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ)
    (negative : b+A<0) : strictReplayWordMass t w C b A=0 := by
  cases t <;> simp only [strictReplayWordMass,ite_eq_left negative]

theorem strictReplayWordMass_nonnegative (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    0≤strictReplayWordMass t w C b A := by
  induction t generalizing w C b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [strictReplayWordMass]
    split
    · rfl
    · dsimp only
      have positive := markedReplayWeights_positive key rank l r
      split
      · cases w with
        | nil =>
          change (0:ℝ)≤ if C=StrictReplayCounts.zero then 1 else 0
          split <;> norm_num
        | cons bit w =>
          cases bit with
          | false =>
            change 0≤(markedReplayWeights key rank l r).1*strictReplayWordMass l w C
                (b+(actualReplayEdges key rank l r).1.credit) A
            exact mul_nonneg positive.1.le (il _ _ _)
          | true =>
            change 0≤(markedReplayWeights key rank l r).2*strictReplayWordMass r w C
                (b+(actualReplayEdges key rank l r).2.credit) A
            exact mul_nonneg positive.2.le (ir _ _ _)
      · have left : 0≤(C.consume (actualReplayEdges key rank l r).1).elim 0
            (fun D => strictReplayWordMass l w D (b+(actualReplayEdges key rank l r).1.credit) A) := by
          cases consume : C.consume (actualReplayEdges key rank l r).1 with
          | none => rfl
          | some D => exact il _ _ _
        have right : 0≤(C.consume (actualReplayEdges key rank l r).2).elim 0
            (fun D => strictReplayWordMass r w D (b+(actualReplayEdges key rank l r).2.credit) A) := by
          cases consume : C.consume (actualReplayEdges key rank l r).2 with
          | none => rfl
          | some D => exact ir _ _ _
        have root : (0:ℝ)≤ if w=[] ∧ C=StrictReplayCounts.zero then 1 else 0 := by split <;> norm_num
        exact add_nonneg (add_nonneg root (mul_nonneg positive.1.le left)) (mul_nonneg positive.2.le right)

/-- At fixed neutral word and exact strict counts, all compatible real
source positions share a single ordinary word budget. Arbitrary strict
placements do not create a binomial number of extra independent choices. -/
theorem strictReplayWordMass_word_bound (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    strictReplayWordMass t w C b A≤centeredWordProbability criticalTheta w := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  induction t generalizing w C b with
  | nil => exact centeredWordProbability_nonnegative criticalTheta tp t1 w
  | node key rank l r il ir =>
    by_cases negative : b+A<0
    · rw [strictReplayWordMass_negative _ _ _ _ _ negative]
      exact centeredWordProbability_nonnegative criticalTheta tp t1 w
    · rw [strictReplayWordMass,ite_eq_right negative]
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      have positive := markedReplayWeights_positive key rank l r
      by_cases balanced : replayBalanced rank l r
      · rw [ite_eq_left balanced]
        cases w with
        | nil =>
          change (if C=StrictReplayCounts.zero then (1:ℝ) else 0)≤1
          split <;> norm_num
        | cons bit w =>
          have weights := markedReplayWeights_balanced (key:=key) balanced
          cases bit
          · have bound := mul_le_mul_of_nonneg_left (il w C (b+e.1.credit)) positive.1.le
            change q.1*strictReplayWordMass l w C (b+e.1.credit) A≤_
            have probability : centeredWordProbability criticalTheta (false::w)=
                (1-criticalTheta)*centeredWordProbability criticalTheta w := rfl
            rw [probability]
            change (markedReplayWeights key rank l r).1*_≤_
            rw [weights] at bound ⊢
            exact bound
          · have bound := mul_le_mul_of_nonneg_left (ir w C (b+e.2.credit)) positive.2.le
            change q.2*strictReplayWordMass r w C (b+e.2.credit) A≤_
            have probability : centeredWordProbability criticalTheta (true::w)=
                criticalTheta*centeredWordProbability criticalTheta w := rfl
            rw [probability]
            change (markedReplayWeights key rank l r).2*_≤_
            rw [weights] at bound ⊢
            exact bound
      · rw [ite_eq_right balanced]
        by_cases zero : C=StrictReplayCounts.zero
        · subst C
          simp only [StrictReplayCounts.consume_zero,Option.elim_none,mul_zero,add_zero,and_true]
          by_cases empty : w=[]
          · subst w
            norm_num [centeredWordProbability]
          · rw [ite_eq_right empty]
            exact centeredWordProbability_nonnegative criticalTheta tp t1 w
        · have root : ¬(w=[] ∧ C=StrictReplayCounts.zero) := fun h => zero h.2
          rw [ite_eq_right root,zero_add]
          have wp := centeredWordProbability_nonnegative criticalTheta tp t1 w
          have left : (C.consume e.1).elim 0 (fun D => strictReplayWordMass l w D (b+e.1.credit) A)≤
              centeredWordProbability criticalTheta w := by
            cases consume : C.consume e.1 with
            | none => exact wp
            | some D => exact il w D (b+e.1.credit)
          have right : (C.consume e.2).elim 0 (fun D => strictReplayWordMass r w D (b+e.2.credit) A)≤
              centeredWordProbability criticalTheta w := by
            cases consume : C.consume e.2 with
            | none => exact wp
            | some D => exact ir w D (b+e.2.credit)
          have ll := mul_le_mul_of_nonneg_left left positive.1.le
          have rr := mul_le_mul_of_nonneg_left right positive.2.le
          have total := mul_le_mul_of_nonneg_right (markedReplayWeights_sum key rank l r) wp
          nlinarith only [ll,rr,total]

end
end WAVLTree
