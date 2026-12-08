import WAVLTree.LengthFamily

namespace WAVLTree

theorem perfectAVL_shape (h : Nat) (lo hi low high : Option Rat) :
    RankShape (perfectAVL h lo hi) (perfectAVL h low high) := by
  induction h generalizing lo hi low high with
  | zero => exact .nil
  | succ h ih => exact .node (ih ..) (ih ..)

def raisedThresholdBase : Nat → Nat → Nat → Tree
  | k, 0, c => perfectAVL (2 * k + c + 1) none none
  | 0, _ + 1, c => perfectAVL (c + 1) none none
  | k + 1, j + 1, c => .node 0 (2 * (k + 1) + c)
      (raisedThresholdBase k j (c + 1)) (raisedThresholdBase k (j + 1) c)

theorem raisedThresholdBase_level (k j c : Nat) :
    level (raisedThresholdBase k j c) = 2 * k + c + 1 := by
  cases j with
  | zero => rw [raisedThresholdBase, perfectAVL_level]
  | succ j =>
      cases k with
      | zero => rw [raisedThresholdBase, perfectAVL_level]; omega
      | succ k => rfl

theorem raisedThresholdBase_lift_shape (k j c : Nat)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    RankShape (lift aux lo hi (raisedThresholdBase k j c)) (raisedThresholdBase k j (c + 1)) := by
  induction k generalizing j c lo hi with
  | zero =>
      cases j <;> simp only [raisedThresholdBase]
      all_goals simpa only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_assoc] using
        perfectAVL_lift_shape (c + 1) aux lo hi none none none none
  | succ k ih =>
      cases j with
      | zero =>
          simp only [raisedThresholdBase]
          simpa only [Nat.add_assoc] using
            perfectAVL_lift_shape (2 * (k + 1) + c + 1) aux lo hi none none none none
      | succ j =>
          simp only [raisedThresholdBase, lift, Nat.add_assoc]
          exact .node (ih ..) (ih ..)

theorem thresholdTree_root22 (k j : Nat) (lo hi : Option Rat) :
    is22 (thresholdTree (k + 1) (j + 1) lo hi) := by
  change level (thresholdTree k j lo _) + 2 = _ ∧ level (thresholdTree k (j + 1) _ hi) + 2 = _
  rw [thresholdTree_level, thresholdTree_level]
  constructor <;> omega

theorem threshold_structural_base_shape (k j : Nat) (lo hi : Option Rat) :
    RankShape (structuralBase (thresholdTree k j lo hi)) (raisedThresholdBase k j 0) := by
  induction k generalizing j lo hi with
  | zero =>
      cases j with
      | zero =>
          simp only [thresholdTree, raisedThresholdBase,
            structuralBase_no22 (rankAVL_no22 (perfectAVL_rank ..)), Nat.mul_zero, Nat.zero_add]
          exact perfectAVL_shape ..
      | succ j => exact .node .nil .nil
  | succ k ih =>
      cases j with
      | zero =>
          simp only [thresholdTree, raisedThresholdBase,
            structuralBase_no22 (rankAVL_no22 (perfectAVL_rank ..)), Nat.add_zero]
          exact perfectAVL_shape ..
      | succ j =>
          have hc := thresholdTree_root22 k j lo hi
          change RankShape (.node _ _ (if is22 (thresholdTree (k + 1) (j + 1) lo hi) then _ else _) _)
            (raisedThresholdBase (k + 1) (j + 1) 0)
          rw [ite_eq_left hc]
          have hl := (ih j lo (some (freshAux lo hi))).lift_shape
            freshAux freshAux none none none none
          have hl' := hl.trans (raisedThresholdBase_lift_shape k j 0 freshAux none none)
          simpa only [raisedThresholdBase, Nat.add_zero] using
            RankShape.node (k := freshAux lo hi) (k' := 0) hl'
              (ih (j + 1) (some (freshAux lo hi)) hi)

def thresholdEnergy : Nat → Nat → Nat → Nat
  | k, 0, c => shiftBudget (2 * k + c + 1)
  | 0, _ + 1, c => shiftBudget (c + 1)
  | k + 1, j + 1, c => thresholdEnergy k j (c + 1) + thresholdEnergy k (j + 1) c

theorem raisedThresholdBase_energy (k j c : Nat) :
    shiftEnergy (raisedThresholdBase k j c) = thresholdEnergy k j c := by
  induction k generalizing j c with
  | zero =>
      cases j <;> simp only [raisedThresholdBase, thresholdEnergy,
        perfectAVL_energy, Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
      cases j with
      | zero => exact perfectAVL_energy _ _ _
      | succ j =>
          change shiftEnergy (.node _ _ _ _) = _
          rw [shiftEnergy_node_pos (by omega)]
          have hn : ¬ (level (raisedThresholdBase k j (c + 1)) = 2 * (k + 1) + c ∧
            level (raisedThresholdBase k (j + 1) c) = 2 * (k + 1) + c) := by
            rw [raisedThresholdBase_level, raisedThresholdBase_level]
            omega
          rw [ite_eq_right hn, ih, ih]
          rfl

theorem restore_growth_energy (t : Tree) :
    restoreLength t + (size t + 1) = shiftEnergy (lift freshAux none none t) := by
  have hs := size_lift freshAux none none t
  have ht := truncate_lift_any freshAux none none t
  unfold shiftEnergy upLength restoreLength
  rw [hs, ht]
  omega

theorem threshold_restore_energy (k j : Nat) (lo hi : Option Rat) :
    restoreLength (structuralBase (thresholdTree k j lo hi)) +
      (size (structuralBase (thresholdTree k j lo hi)) + 1) = thresholdEnergy k j 1 := by
  have h := (threshold_structural_base_shape k j lo hi).lift_shape
    freshAux freshAux none none none none
  have hs := h.trans (raisedThresholdBase_lift_shape k j 0 freshAux none none)
  have hd := hs.down_eq _ (Nat.le_refl _)
  have hu := hs.up_eq
  simp only [Nat.zero_add] at hd hu
  rw [restore_growth_energy]
  unfold shiftEnergy
  rw [hd, hu]
  exact raisedThresholdBase_energy k j 1

def thresholdLength : Nat → Nat → Nat
  | k, 0 => 2 * 4 ^ k - 1
  | 0, _ + 1 => 1
  | k + 1, j + 1 => thresholdLength k j + thresholdLength k (j + 1) + 1 + thresholdEnergy k j 1

theorem threshold_recipe_length (k j : Nat) (lo hi : Option Rat) :
    recipeLength (thresholdTree k j lo hi) = thresholdLength k j := by
  induction k generalizing j lo hi with
  | zero =>
      cases j <;> simp [thresholdTree, thresholdLength, recipeLength, structuralBase,
        structuralRestores, perfectAVL, is22, level, size]
  | succ k ih =>
      cases j with
      | zero =>
          rw [thresholdTree, recipeLength_avl (perfectAVL_rank ..), thresholdLength]
          have hs := thresholdTree_size (k + 1) 0 lo hi
          simp only [thresholdTree, thresholdSlots] at hs
          omega
      | succ j =>
          have hc := thresholdTree_root22 k j lo hi
          change is22 (.node _ _ _ _) at hc
          have he := threshold_restore_energy k j lo (some (freshAux lo hi))
          change recipeLength (.node _ _ _ _) = _
          rw [recipeLength_node, ite_eq_left hc, ih, ih, thresholdLength]
          omega

theorem thresholdEnergy_credit (k j c : Nat) :
    shiftBudget (2 * k + c + 1) ≤ 2 ^ j * thresholdEnergy k j c := by
  induction k generalizing j c with
  | zero =>
      cases j with
      | zero => simp [thresholdEnergy]
      | succ j =>
          have hp : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
          have hb := Nat.mul_le_mul_right (shiftBudget (c + 1)) hp
          simpa only [thresholdEnergy, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using hb
  | succ k ih =>
      cases j with
      | zero => simp [thresholdEnergy]
      | succ j =>
          have hb := Nat.add_le_add (Nat.mul_le_mul_left 2 (ih j (c + 1))) (ih (j + 1) c)
          simp only [thresholdEnergy, Nat.pow_succ]
          have he : 2 * (k + 1) + c + 1 = (2 * k + c + 1) + 2 := by omega
          rw [he, shiftBudget]
          simp only [Nat.add_assoc, Nat.reduceAdd, Nat.pow_succ] at hb
          grind

theorem thresholdLength_lower (k j : Nat) :
    shiftBudget (2 * (k + 1)) ≤ 2 ^ j * thresholdLength (k + 1) (j + 1) := by
  have he := thresholdEnergy_credit k j 1
  have hl : thresholdEnergy k j 1 ≤ thresholdLength (k + 1) (j + 1) := by
    rw [thresholdLength]
    omega
  have hm := Nat.mul_le_mul_left (2 ^ j) hl
  have hn : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [hn] at he
  exact Nat.le_trans he hm

theorem threshold_target_length_lower (j : Nat) :
    shiftBudget (2 * balancedDepth (j + 1)) ≤
      2 ^ j * recipeLength (thresholdTarget (j + 1)) := by
  let k := balancedDepth (j + 1) - 1
  have hk : k + 1 = balancedDepth (j + 1) := by dsimp [k, balancedDepth]
  have hh := thresholdLength_lower k j
  rw [hk] at hh
  simpa only [thresholdTarget, threshold_recipe_length] using hh

theorem threshold_length_witness (j : Nat) :
    ∃ ops ev base costs states,
      LeftLiftConstruction (thresholdTarget (j + 1)) ops ev base costs ∧
      OriginalSpaceWitness (thresholdTarget (j + 1)) ops ev base costs states ∧
      ops.length = thresholdLength (balancedDepth (j + 1)) (j + 1) ∧
      shiftBudget (2 * balancedDepth (j + 1)) ≤ 2 ^ j * ops.length := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ :=
    wavl_exact_recipe_length (thresholdTarget_wavl (j + 1))
  have hb := threshold_target_length_lower j
  rw [← he] at hb
  exact ⟨ops, ev, base, costs, states, hc, hw,
    by simpa only [thresholdTarget, threshold_recipe_length] using he, hb⟩

end WAVLTree
