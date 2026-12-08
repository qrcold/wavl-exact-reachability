import WAVLTree.LengthShiftEnvelope

namespace WAVLTree

def baseEnergy (t : Tree) : Nat := shiftEnergy (structuralBase t)

def repairWork : Tree → Nat
  | .nil => 0
  | .node key rank l r => repairWork l + repairWork r +
      if is22 (.node key rank l r) then
        shiftEnergy (lift freshAux none none (structuralBase l)) else 0

theorem recipeLength_repairWork (t : Tree) : recipeLength t = size t + repairWork t := by
  induction t with
  | nil => simp [recipeLength, structuralBase, structuralRestores, size, repairWork]
  | node k rank l r il ir =>
      rw [recipeLength_node, il, ir]
      have he := restore_growth_energy (structuralBase l)
      simp only [size, repairWork]
      split <;> omega

theorem structuralBase_rankAVL {t : Tree} (ht : RankWAVL t) : RankAVL (structuralBase t) := by
  induction ht with
  | nil => exact .nil
  | @node key rank l r hl hr el er guard il ir =>
      by_cases hc : is22 (.node key rank l r)
      · simp only [structuralBase, ite_eq_left hc]
        apply RankAVL.node (rankAVL_lift_valid freshAux none none il) ir
        · unfold edge; rw [lift_level, structuralBase_level]; exact .inl (by have hh := hc.1; omega)
        · unfold edge at er ⊢; rw [structuralBase_level]; exact er
        · left; rw [lift_level, structuralBase_level]; have hh := hc.1; omega
      · simp only [structuralBase, ite_eq_right hc]
        apply RankAVL.node il ir
        · unfold edge at el ⊢; rw [structuralBase_level]; exact el
        · unfold edge at er ⊢; rw [structuralBase_level]; exact er
        · rw [structuralBase_level, structuralBase_level]
          unfold is22 at hc
          unfold edge at el er
          omega

theorem shiftEnergy_lift_growth {t : Tree} (ht : RankAVL t) :
    4 * shiftEnergy t ≤ 3 * shiftEnergy (lift freshAux none none t) := by
  have hl := (shiftEnergy_lift_bounds ht freshAux none none).1
  have hf := shiftEnergy_truncate_lower (rankAVL_truncate_valid ht)
  by_cases hh : 2 ≤ level t
  · have hu := shiftEnergy_truncate_upper ht hh
    omega
  · have small := shiftEnergy_small ht
    have hn : level t = 0 ∨ level t = 1 := by omega
    rcases hn with hn | hn
    · have ee := small.1 hn; omega
    · have hh : t ≠ .nil := by intro he; subst t; simp [level] at hn
      cases ht with
      | nil => contradiction
      | @node key rank l r hl hr el er one =>
          have hz : rank = 0 := by simp only [level] at hn; omega
          subst rank
          have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
          have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
          subst l; subst r
          simp [lift, shiftEnergy_leaf, shiftEnergy_node_pos, level, truncate, shiftEnergy_nil]

theorem repairWork_baseEnergy {t : Tree} (ht : RankWAVL t) :
    repairWork t ≤ 4 * baseEnergy t := by
  induction ht with
  | nil => simp [repairWork, baseEnergy, structuralBase, shiftEnergy_nil]
  | @node key rank l r hl hr el er guard il ir =>
      by_cases hc : is22 (.node key rank l r)
      · have hh := hc.1
        have he : 0 < rank := by
          by_cases hz : rank = 0
          · subst rank; simp [is22, level] at hc
          · omega
        have hn : ¬ (level (lift freshAux none none (structuralBase l)) = rank ∧
            level (structuralBase r) = rank) := by
          rw [lift_level, structuralBase_level, structuralBase_level]
          have ee := hc.2; omega
        have hg := shiftEnergy_lift_growth (structuralBase_rankAVL hl)
        simp only [repairWork, baseEnergy, structuralBase, ite_eq_left hc] at il ir ⊢
        rw [shiftEnergy_node_pos he, ite_eq_right hn]
        omega
      · simp only [repairWork, baseEnergy, structuralBase, ite_eq_right hc, Nat.add_zero] at il ir ⊢
        cases rank with
        | zero =>
            have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
            have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
            subst l; subst r
            simp [structuralBase, repairWork, shiftEnergy_leaf]
        | succ rank => rw [shiftEnergy_node_pos (by omega)]; split <;> omega

theorem recipeLength_baseEnergy_bound {t : Tree} (ht : RankWAVL t) :
    recipeLength t ≤ size t + 4 * baseEnergy t := by
  rw [recipeLength_repairWork]
  have hh := repairWork_baseEnergy ht
  omega

theorem LeftLiftConstruction.baseEnergy_bound {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (hc : LeftLiftConstruction target ops ev base costs)
    (ht : RankWAVL target) : ops.length ≤ size target + 4 * shiftEnergy base := by
  have hs := hc.base_shape
  have he : baseEnergy target = shiftEnergy base := by
    unfold baseEnergy shiftEnergy; rw [hs.down_eq _ (Nat.le_refl _), hs.up_eq]
  rw [hc.exact_length]
  rw [← he]
  exact recipeLength_baseEnergy_bound ht

end WAVLTree
