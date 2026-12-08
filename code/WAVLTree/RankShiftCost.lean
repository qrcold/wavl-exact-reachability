import WAVLTree.OperationAccounting

namespace WAVLTree

theorem size_truncate_le (t : Tree) : size (truncate t) ≤ size t := by
  induction t with
  | nil => exact Nat.le_refl _
  | node k r l u ihl ihr =>
      cases r <;> simp only [truncate, size] <;> omega

def upLength (t : Tree) : Nat := size t - size (truncate t)

/-! This is exactly the old Down branching: mixed roots use the two child
programs, and (1,1) roots additionally lower and restore truncate(left).
At rank one the additional subtree is NIL, so the same formula applies. -/
def downLength : Tree → Nat
  | .nil => 0
  | .node _ 0 _ _ => 1
  | .node _ (r + 1) l u =>
      downLength l + downLength u +
        if level l = r + 1 ∧ level u = r + 1 then
          downLength (truncate l) + upLength (truncate l)
        else 0
termination_by t => size t
decreasing_by
  all_goals simp only [size]
  all_goals have ht := size_truncate_le l
  all_goals omega

@[simp] theorem upLength_nil : upLength .nil = 0 := rfl
@[simp] theorem upLength_leaf (k : Rat) : upLength (.node k 0 .nil .nil) = 1 := rfl

theorem upLength_node_pos {k : Rat} {rank : Nat} {l u : Tree}
    (hpos : 0 < rank) :
    upLength (.node k rank l u) = upLength l + upLength u := by
  have hl := size_truncate_le l
  have hu := size_truncate_le u
  rw [upLength, truncate_node_pos hpos]
  simp only [size]
  unfold upLength
  omega

theorem downLength_node_pos {k : Rat} {rank : Nat} {l u : Tree}
    (hpos : 0 < rank) :
    downLength (.node k rank l u) =
      downLength l + downLength u +
      if level l = rank ∧ level u = rank then
        downLength (truncate l) + upLength (truncate l) else 0 := by
  cases rank with
  | zero => omega
  | succ r => rw [downLength]

namespace Counted

def DownSpec (t : Tree) : Prop :=
  ∃ ops ev, ValidNoRotationRun t ops (truncate t) ev ∧
    OpsFrom t ops ∧
    ((t = .nil ∧ ops = []) ∨ Nonempty (DownBoundary t (truncate t) ops)) ∧
    ops.length = downLength t

def UpSpec (t : Tree) : Prop :=
  ∃ ops ev, ValidNoRotationRun (truncate t) ops t ev ∧
    OpsFrom t ops ∧
    ((t = .nil ∧ ops = []) ∨ Nonempty (UpBoundary (truncate t) t ops)) ∧
    ops.length = upLength t

theorem DownSpec.toSpec {t : Tree} (h : DownSpec t) : WAVLTree.DownSpec t := by
  obtain ⟨ops, ev, hrun, hops, hb, _⟩ := h
  exact ⟨ops, ev, hrun, hops, hb⟩

theorem UpSpec.toSpec {t : Tree} (h : UpSpec t) : WAVLTree.UpSpec t := by
  obtain ⟨ops, ev, hrun, hops, hb, _⟩ := h
  exact ⟨ops, ev, hrun, hops, hb⟩

end Counted
end WAVLTree
