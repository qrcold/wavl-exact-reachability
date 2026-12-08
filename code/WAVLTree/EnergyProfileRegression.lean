import WAVLTree.EnergyExtremalResults

namespace WAVLTree

def profileCollisionA : Tree :=
  .node 0 2
    (.node (-2) 1 .nil (.node (-1) 0 .nil .nil))
    (.node 2 1 .nil (.node 3 0 .nil .nil))

def profileCollisionB : Tree :=
  .node 0 2
    (.node (-2) 1 (.node (-3) 0 .nil .nil) (.node (-1) 0 .nil .nil))
    (.node 2 0 .nil .nil)

private theorem profile_leaf (key : Rat) : RankAVL (.node key 0 .nil .nil) :=
  .node .nil .nil (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

theorem profileCollisionA_avl : AVL profileCollisionA := by
  have unary : ∀ key child, RankAVL (.node key 1 .nil (.node child 0 .nil .nil)) :=
    fun key child => .node .nil (profile_leaf _) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  refine ⟨.node (unary _ _) (unary _ _) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl), ?_⟩
  simp [profileCollisionA, Ordered, keyWithin] <;> decide

theorem profileCollisionB_avl : AVL profileCollisionB := by
  have full : RankAVL (.node (-2) 1
      (.node (-3) 0 .nil .nil) (.node (-1) 0 .nil .nil)) :=
    .node (profile_leaf _) (profile_leaf _) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨.node full (profile_leaf _) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl), ?_⟩
  simp [profileCollisionB, Ordered, keyWithin] <;> decide

theorem energy_scalar_state_insufficient :
    size profileCollisionA = 5 ∧ size profileCollisionB = 5 ∧
    level profileCollisionA = 3 ∧ level profileCollisionB = 3 ∧
    shiftEnergy profileCollisionA = 6 ∧ shiftEnergy profileCollisionB = 6 ∧
    cutEnergyProfile profileCollisionA 1 = 4 ∧ cutEnergyProfile profileCollisionB 1 = 2 ∧
    shiftEnergy (.node 0 3 profileCollisionA profileCollisionA) = 16 ∧
    shiftEnergy (.node 0 3 profileCollisionB profileCollisionA) = 14 := by
  simp [profileCollisionA, profileCollisionB, cutEnergyProfile, cut, shiftEnergy,
    downLength, upLength, level, size, truncate]

theorem profile_collision_ordered_parents :
    ∃ a b, AVL a ∧ AVL b ∧ size a = 11 ∧ size b = 11 ∧
      shiftEnergy a = 16 ∧ shiftEnergy b = 14 := by
  let rawA := Tree.node 0 3 profileCollisionA profileCollisionA
  let rawB := Tree.node 0 3 profileCollisionB profileCollisionA
  have va : RankAVL rawA := .node profileCollisionA_avl.1 profileCollisionA_avl.1
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  have vb : RankAVL rawB := .node profileCollisionB_avl.1 profileCollisionA_avl.1
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  let a := orderedCopy rawA none none
  let b := orderedCopy rawB none none
  have sa : RankShape rawA a := orderedCopy_shape ..
  have sb : RankShape rawB b := orderedCopy_shape ..
  refine ⟨a, b, ⟨sa.rankAVL va, orderedCopy_ordered _ (by intro a b ha; cases ha)⟩,
    ⟨sb.rankAVL vb, orderedCopy_ordered _ (by intro a b ha; cases ha)⟩, ?_, ?_, ?_, ?_⟩
  · rw [← sa.size_eq]; rfl
  · rw [← sb.size_eq]; rfl
  · rw [← sa.shiftEnergy_eq]; exact energy_scalar_state_insufficient.2.2.2.2.2.2.2.2.1
  · rw [← sb.shiftEnergy_eq]; exact energy_scalar_state_insufficient.2.2.2.2.2.2.2.2.2

theorem profile_collision_real_bases :
    ∃ opsA evA costsA statesA opsB evB costsB statesB,
      LeftLiftConstruction profileCollisionA opsA evA profileCollisionA costsA ∧
      OriginalSpaceWitness profileCollisionA opsA evA profileCollisionA costsA statesA ∧
      LeftLiftConstruction profileCollisionB opsB evB profileCollisionB costsB ∧
      OriginalSpaceWitness profileCollisionB opsB evB profileCollisionB costsB statesB := by
  obtain ⟨oa, ea, ca, sa, ha, wa, _⟩ := every_avl_is_actual_base profileCollisionA_avl
  obtain ⟨ob, eb, cb, sb, hb, wb, _⟩ := every_avl_is_actual_base profileCollisionB_avl
  exact ⟨oa, ea, ca, sa, ob, eb, cb, sb, ha, wa, hb, wb⟩

end WAVLTree
