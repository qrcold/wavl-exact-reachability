import WAVLTree.CrossScaleResults
import WAVLTree.LengthProfilePruning

namespace WAVLTree

/-- Two real rank trees, re-keyed into ordered targets by
rank_tree_exact_program, with a seven-node target and eleven-node base. -/
theorem clone_collision_seven :
    size (collisionAS 0) = 7 ∧ size (collisionSA 0) = 7 ∧
    size (structuralBase (collisionAS 0)) = 11 ∧
    size (structuralBase (collisionSA 0)) = 11 ∧
    targetDownProfile (collisionAS 0) 0 0 = 8 ∧
    targetDownProfile (collisionSA 0) 0 0 = 8 ∧
    targetUpProfile (collisionAS 0) 0 0 = 6 ∧
    targetUpProfile (collisionSA 0) 0 0 = 6 ∧
    (List.range 5).map (targetEnergyProfile (collisionAS 0) 0) = [14,6,4,2,0] ∧
    (List.range 5).map (targetEnergyProfile (collisionSA 0) 0) = [14,6,2,2,0] ∧
    recipeLength (collisionAS 0) = 15 ∧ recipeLength (collisionSA 0) = 17 := by
  rw [show List.range 5 = [0,1,2,3,4] from rfl]
  simp [collisionAS, collisionSA, collisionSeed, cloneAS, cloneSA, balancedClone,
    shiftedClone, perfectAVL, structuralBase, is22, lift, recipeLength,
    structuralRestores, restoreLength, shiftEnergy, targetDownProfile,
    targetUpProfile, targetEnergyProfile, cutEnergyProfile, raisedView, cut,
    level, size, downLength, upLength, truncate]

theorem clone_collision_context_thirty_one :
    size (balancedClones 2 (collisionAS 0)) = 31 ∧
    size (balancedClones 2 (collisionSA 0)) = 31 ∧
    size (structuralBase (balancedClones 2 (collisionAS 0))) = 47 ∧
    size (structuralBase (balancedClones 2 (collisionSA 0))) = 47 ∧
    baseEnergy (balancedClones 2 (collisionAS 0)) = 84 ∧
    baseEnergy (balancedClones 2 (collisionSA 0)) = 82 ∧
    recipeLength (balancedClones 2 (collisionAS 0)) = 63 ∧
    recipeLength (balancedClones 2 (collisionSA 0)) = 71 := by
  simp [collisionAS, collisionSA, collisionSeed, cloneAS, cloneSA, balancedClone,
    shiftedClone, balancedClones, perfectAVL, structuralBase, is22, lift,
    recipeLength, structuralRestores, restoreLength, shiftEnergy, baseEnergy,
    level, size, downLength, upLength, truncate]

def cutPlateau : Tree := .node 0 1 (.node (-1) 0 .nil .nil) .nil

/-- Uniform Pell-rate decay under every cut is false, already for an
actual AVL target. This does not refute a size/rank-dependent potential. -/
theorem uniform_cut_decay_counterexample :
    AVL cutPlateau ∧ size cutPlateau = 2 ∧ baseEnergy cutPlateau = 2 ∧
    targetEnergyProfile cutPlateau 0 1 = 2 ∧
    baseEnergy cutPlateau < 2*targetEnergyProfile cutPlateau 0 1 := by
  have leaf : RankAVL (.node (-1) 0 .nil .nil) :=
    .node .nil .nil (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  refine ⟨⟨.node leaf .nil (Or.inl rfl) (Or.inr rfl) (Or.inl rfl), ?_⟩, ?_⟩
  · simp [cutPlateau, Ordered, keyWithin] <;> decide
  · simp [cutPlateau, baseEnergy, targetEnergyProfile, cutEnergyProfile,
      raisedView, perfectAVL, structuralBase, is22, cut,
      shiftEnergy, downLength, upLength, size, level, truncate]

/-- The old 5/2 envelope factor is attained at a leaf. Its improvement
must account for whether this local boundary case can recur, rather
than simply replace the factor by the Pell eigenvalue. -/
theorem envelope_lift_sharp_leaf :
    let t := Tree.node 0 0 .nil .nil
    energyEnvelope t = 4 ∧
    energyEnvelope (lift freshAux none none t) = 10 ∧
    2*energyEnvelope (lift freshAux none none t) = 5*energyEnvelope t := by
  simp [energyEnvelope, shiftEnergy, downLength, upLength, lift, truncate, size, level]

end WAVLTree
