import WAVLTree.DeletionPathCounting

namespace WAVLTree

/-- A rank-shape view of the OLD base with inherited lifts. This is not
an operation program or a different choice of predecessor. -/
private def coveredView : Tree → Nat → Tree
  | .nil, c => perfectAVL c none none
  | .node key rank l r, c => .node key (rank+c)
      (coveredView l (c + if is22 (.node key rank l r) then 1 else 0))
      (coveredView r c)

private theorem coveredView_level (t : Tree) (c : Nat) :
    level (coveredView t c) = level t + c := by
  cases t with
  | nil => simpa only [coveredView, level, Nat.zero_add] using perfectAVL_level c none none
  | node key rank l r => simp only [coveredView, level]; omega

private theorem coveredView_lift (t : Tree) (c : Nat)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    RankShape (lift aux lo hi (coveredView t c)) (coveredView t (c+1)) := by
  induction t generalizing c lo hi with
  | nil => exact perfectAVL_lift_shape c aux lo hi none none none none
  | node key rank l r il ir =>
      simp only [coveredView, lift]
      have a := il (c + if is22 (.node key rank l r) then 1 else 0) lo (some key)
      have b := ir c (some key) hi
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] at a b ⊢
      exact .node a b

private theorem coveredView_base (t : Tree) :
    RankShape (structuralBase t) (coveredView t 0) := by
  induction t with
  | nil => exact .nil
  | node key rank l r il ir =>
      simp only [structuralBase, coveredView, Nat.add_zero, Nat.zero_add]
      split
      · exact .node ((il.lift_shape freshAux freshAux none none none none).trans
          (coveredView_lift l 0 freshAux none none)) ir
      · exact .node il ir

theorem RankShape.deletionPathCount_eq {t u : Tree} (h : RankShape t u) (m : Nat) :
    deletionPathCount t m = deletionPathCount u m := by
  induction h generalizing m with
  | nil => rfl
  | @node k k' rank l r l' r' hl hr il ir =>
      simp only [deletionPathCount, hl.level_eq, hr.level_eq, il, ir]

/-- (original-position labels, original-NIL-block labels). The two inherited
counts are actual left-(2,2) covers and left-(1,1) eligible edges. -/
def targetLabelParts : Tree → Nat → Nat → Nat × Nat
  | .nil, c, m => (0, deletionPathCount (perfectAVL c none none) m)
  | .node key rank l r, c, m =>
      let a := targetLabelParts l (c + if is22 (.node key rank l r) then 1 else 0)
        (m + if level l = rank ∧ level r = rank then 1 else 0)
      let b := targetLabelParts r c m
      (m.choose (rank+c) + a.1 + b.1, a.2+b.2)

private theorem coveredView_guard (key : Rat) (rank c : Nat) (l r : Tree) :
    (level (coveredView l (c + if is22 (.node key rank l r) then 1 else 0)) = rank+c ∧
      level (coveredView r c) = rank+c) ↔
      (level l = rank ∧ level r = rank) := by
  rw [coveredView_level, coveredView_level]
  by_cases h : is22 (.node key rank l r)
  · simp only [ite_eq_left h]
    have a := h.1
    have b := h.2
    omega
  · simp only [ite_eq_right h, Nat.add_zero]
    omega

private theorem coveredView_count (t : Tree) (c m : Nat) :
    deletionPathCount (coveredView t c) m =
      (targetLabelParts t c m).1 + (targetLabelParts t c m).2 := by
  induction t generalizing c m with
  | nil => simp only [coveredView, targetLabelParts, Nat.zero_add]
  | node key rank l r il ir =>
      simp only [coveredView, deletionPathCount, coveredView_guard, targetLabelParts]
      rw [il, ir]
      omega

/-- Exact partition of the SAME base count, with no independent maximization. -/
theorem target_label_parts_base (t : Tree) (m : Nat) :
    deletionPathCount (structuralBase t) m =
      (targetLabelParts t 0 m).1 + (targetLabelParts t 0 m).2 := by
  rw [(coveredView_base t).deletionPathCount_eq m, coveredView_count]

/-- Exact partition for the real Restore input's rank shape. -/
theorem target_label_parts_restore (t : Tree) (m : Nat) :
    deletionPathCount (lift freshAux none none (structuralBase t)) m =
      (targetLabelParts t 1 m).1 + (targetLabelParts t 1 m).2 := by
  have h := ((coveredView_base t).lift_shape freshAux freshAux none none none none).trans
    (coveredView_lift t 0 freshAux none none)
  rw [h.deletionPathCount_eq m, coveredView_count]

theorem restore_labels_target_partition (key : Rat) (rank : Nat) (l r : Tree) :
    restoreDeletionLabels (.node key rank l r) =
      restoreDeletionLabels l + restoreDeletionLabels r +
        if is22 (.node key rank l r) then
          (targetLabelParts l 1 0).1 + (targetLabelParts l 1 0).2 else 0 := by
  simp only [restoreDeletionLabels, target_label_parts_restore]

/-- A provenance gap has precisely the old perfect-AVL label count,
independently of its fresh keys. -/
theorem NestedLiftGap.deletion_labels {c : Nat} {gap : Tree}
    (h : NestedLiftGap c gap) (m : Nat) :
    deletionPathCount gap m = deletionPathCount (perfectAVL c none none) m := by
  have hs : RankShape gap (perfectAVL c none none) := by
    induction h with
    | zero => exact .nil
    | @succ c t hg aux lo hi ih =>
        exact (ih.lift_shape aux freshAux lo hi none none).trans
          (perfectAVL_lift_shape c freshAux none none none none none none)
  exact hs.deletionPathCount_eq m

theorem perfect_gap_deletion_zero (c : Nat) :
    2 * deletionPathCount (perfectAVL c none none) 0 = shiftBudget c := by
  rw [← down_up_deletionPathCount c _ (perfectAVL_rank ..) (by rw [perfectAVL_level])]
  exact perfectAVL_energy c none none

theorem perfect_gap_deletion_pascal (c m : Nat) :
    deletionPathCount (perfectAVL (c+1) none none) (m+1) =
      deletionPathCount (perfectAVL (c+1) none none) m +
      deletionPathCount (perfectAVL c none none) m := by
  rw [deletionPathCount_pascal (perfectAVL_rank ..), perfectAVL_truncate]

/-- Unordered pairs of ORIGINAL NILs whose lowest common ancestor is (2,2).
The two coordinates are allowed to vary; neither is fixed to a deletion's
terminal gap. This is only a capacity count, not an assumed label injection. -/
def restoreForkCapacity : Tree → Nat
  | .nil => 0
  | .node key rank l r => restoreForkCapacity l + restoreForkCapacity r +
      if is22 (.node key rank l r) then (size l+1)*(size r+1) else 0

theorem restoreForkCapacity_bound (t : Tree) :
    2*restoreForkCapacity t ≤ size t*(size t+1) := by
  induction t with
  | nil => decide
  | node key rank l r il ir =>
      have identity : (size l+size r+1)*(size l+size r+1+1) =
          size l*(size l+1)+size r*(size r+1)+2*((size l+1)*(size r+1)) := by
        grind
      simp only [restoreForkCapacity, size]
      rw [identity]
      split <;> omega

end WAVLTree
