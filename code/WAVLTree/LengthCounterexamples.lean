import WAVLTree.LengthResults

namespace WAVLTree

def repeatCostCounter : Tree :=
  .node 0 3
    (.node (-6) 2
      (.node (-8) 1 (.node (-9) 0 .nil .nil) .nil)
      (.node (-4) 1 (.node (-5) 0 .nil .nil) .nil))
    (.node 6 2
      (.node 4 1 (.node 3 0 .nil .nil) .nil)
      (.node 8 1 (.node 7 0 .nil .nil) .nil))

private theorem rank_leaf (key : Rat) : RankAVL (.node key 0 .nil .nil) :=
  .node .nil .nil (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

private theorem rank_unary (key child : Rat) :
    RankAVL (.node key 1 (.node child 0 .nil .nil) .nil) :=
  .node (rank_leaf child) .nil (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)

theorem repeatCostCounter_avl : AVL repeatCostCounter := by
  have hl : RankAVL (.node (-6) 2
      (.node (-8) 1 (.node (-9) 0 .nil .nil) .nil)
      (.node (-4) 1 (.node (-5) 0 .nil .nil) .nil)) :=
    .node (rank_unary _ _) (rank_unary _ _) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have hr : RankAVL (.node 6 2
      (.node 4 1 (.node 3 0 .nil .nil) .nil)
      (.node 8 1 (.node 7 0 .nil .nil) .nil)) :=
    .node (rank_unary _ _) (rank_unary _ _) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨.node hl hr (Or.inl rfl) (Or.inl rfl) (Or.inl rfl), ?_⟩
  simp [repeatCostCounter, Ordered, keyWithin] <;> decide

theorem restore_twice_down_counterexample :
    size repeatCostCounter = 11 ∧ downLength repeatCostCounter = 12 ∧
      restoreLength repeatCostCounter = 22 ∧
      restoreLength repeatCostCounter < 2 * downLength repeatCostCounter := by
  simp [repeatCostCounter, downLength, restoreLength, lift, level, truncate, upLength, size]

end WAVLTree
