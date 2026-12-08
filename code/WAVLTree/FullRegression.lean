import WAVLTree.FullComplexity

namespace WAVLTree.Full

local macro "checkTree" : tactic => `(tactic| (
  constructor
  · repeat' first | exact RankWAVL.nil | apply RankWAVL.node
    all_goals decide
  · dsimp +zetaDelta [Ordered,keyWithin] <;> decide))

abbrev leaf (k : Rat) : Tree := .node k 0 .nil .nil
abbrev unaryExample : Tree := .node 2 1 (leaf 1) .nil
abbrev singleInsertResult : Tree := .node 1 1 (leaf 0) (leaf 2)
abbrev doubleInsertInput : Tree := .node 4 1 (leaf 2) .nil
abbrev doubleInsertResult : Tree := .node 3 1 (leaf 2) (leaf 4)

theorem unaryExample_valid : WAVL unaryExample := by checkTree

theorem insertion_single_regression : Insert unaryExample 0 singleInsertResult := by
  exact .left (by decide) (.left (by decide) (.raw 0) (.promote (by decide)))
    (.single rfl rfl rfl)

theorem insertion_double_regression : Insert doubleInsertInput 3 doubleInsertResult := by
  exact .left (by decide) (.right (by decide) (.raw 3) (.promote (by decide)))
    (.double rfl rfl)

theorem unary_internal_deletion_regression : Delete unaryExample 2 (leaf 1) :=
  .spliceRight 2 1 (leaf 1)

theorem unary_internal_deletion_not_restricted :
    ¬∃ ev,NoRotationDelete unaryExample 2 (leaf 1) ev := by
  rintro ⟨ev,run⟩
  cases run

abbrev singleDeleteInput : Tree := .node 2 2 (leaf 1) (.node 4 1 .nil (leaf 5))
abbrev singleDeleteResult : Tree := .node 4 2 (leaf 2) (leaf 5)

theorem deletion_single_extra_demote_regression :
    WAVL singleDeleteInput ∧ Delete singleDeleteInput 1 singleDeleteResult ∧
      WAVL singleDeleteResult ∧
      avlCompletionPotential singleDeleteInput=4 ∧ avlCompletionPotential singleDeleteResult=4 := by
  refine ⟨by checkTree,?_,by checkTree,by decide,by decide⟩
  exact .left (by decide) (.spliceLeft 1 0 .nil) (.single rfl rfl)

abbrev doubleDeleteInput : Tree := .node 6 3 (.node 2 1 .nil (leaf 4))
  (.node 12 2 (.node 8 1 (leaf 7) (leaf 10)) (leaf 14))
abbrev doubleDeleteResult : Tree := .node 8 3
  (.node 6 1 (leaf 2) (leaf 7)) (.node 12 1 (leaf 10) (leaf 14))

theorem deletion_double_regression :
    WAVL doubleDeleteInput ∧ Delete doubleDeleteInput 4 doubleDeleteResult ∧
      WAVL doubleDeleteResult ∧
      avlCompletionPotential doubleDeleteInput=8 ∧ avlCompletionPotential doubleDeleteResult=7 := by
  refine ⟨by checkTree,?_,by checkTree,by decide,by decide⟩
  exact .left (by decide) (.right (by decide) (.spliceLeft 4 0 .nil) .special)
    (.double rfl rfl)

abbrev binaryDeleteInput : Tree := .node 2 1 (leaf 1) (leaf 3)
abbrev successorResult : Tree := .node 3 1 (leaf 1) .nil
abbrev predecessorResult : Tree := .node 1 1 .nil (leaf 3)

theorem binary_both_replacements_regression :
    Delete binaryDeleteInput 2 successorResult ∧ Delete binaryDeleteInput 2 predecessorResult := by
  constructor
  · exact .successor (by decide) (by decide) (.here 3 0 .nil) (.stop (by decide))
  · exact .predecessor (by decide) (by decide)
      (show ExtractMax (leaf 1) 1 .nil from ExtractMin.here (-1) 0 .nil)
      (.stop (by decide))

/-- The intermediate 3-child state is not WAVL. Its repair can increase
the static capacity; the COMPLETE deletion remains nonincreasing. -/
abbrev capacityDeleteInput : Tree := .node 4 3 (.node 2 1 .nil (leaf 3))
  (.node 6 2 (leaf 5) (.node 8 1 (leaf 7) (leaf 9)))
abbrev capacityRepairInput : Tree := .node 4 3 (leaf 2)
  (.node 6 2 (leaf 5) (.node 8 1 (leaf 7) (leaf 9)))
abbrev capacityDeleteResult : Tree := .node 6 3 (.node 4 2 (leaf 2) (leaf 5))
  (.node 8 1 (leaf 7) (leaf 9))

theorem internal_repair_capacity_increases :
    DeleteRepair 4 3 (leaf 2) (.node 6 2 (leaf 5) (.node 8 1 (leaf 7) (leaf 9))) capacityDeleteResult ∧
      avlCompletionPotential capacityRepairInput=7 ∧ avlCompletionPotential capacityDeleteResult=8 := by
  exact ⟨.single rfl rfl,by decide,by decide⟩

theorem complete_deletion_pays_repair :
    WAVL capacityDeleteInput ∧ Delete capacityDeleteInput 3 capacityDeleteResult ∧
      WAVL capacityDeleteResult ∧ avlCompletionPotential capacityDeleteInput=8 ∧
      avlCompletionPotential capacityDeleteResult=8 := by
  refine ⟨by checkTree,?_,by checkTree,by decide,by decide⟩
  exact .left (by decide) (.right (by decide) (.spliceLeft 3 0 .nil) .special)
    (.single rfl rfl)

end WAVLTree.Full
