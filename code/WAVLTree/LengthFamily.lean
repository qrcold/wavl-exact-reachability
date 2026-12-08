import WAVLTree.LengthAmortized

namespace WAVLTree

def shiftEnergy (t : Tree) : Nat := downLength t + upLength t

theorem shiftEnergy_node_pos {key : Rat} {rank : Nat} {l r : Tree} (hp : 0 < rank) :
    shiftEnergy (.node key rank l r) = shiftEnergy l + shiftEnergy r +
      if level l = rank ∧ level r = rank then shiftEnergy (truncate l) else 0 := by
  unfold shiftEnergy
  rw [downLength_node_pos hp, upLength_node_pos hp]
  split <;> omega

theorem perfectAVL_truncate (h : Nat) (lo hi : Option Rat) :
    truncate (perfectAVL (h + 1) lo hi) = perfectAVL h lo hi := by
  induction h generalizing lo hi with
  | zero => rfl
  | succ h ih =>
      change Tree.node _ h (truncate (perfectAVL (h + 1) lo _))
        (truncate (perfectAVL (h + 1) _ hi)) = Tree.node _ h _ _
      rw [ih, ih]

theorem perfectAVL_up (h : Nat) (lo hi : Option Rat) :
    upLength (perfectAVL (h + 1) lo hi) = 2 ^ h := by
  have hs := perfectAVL_size (h + 1) lo hi
  have ht := perfectAVL_size h lo hi
  unfold upLength
  rw [perfectAVL_truncate]
  rw [Nat.pow_succ] at hs
  omega

theorem perfectAVL_energy (h : Nat) (lo hi : Option Rat) :
    shiftEnergy (perfectAVL h lo hi) = shiftBudget h := by
  induction h using Nat.strongRecOn generalizing lo hi with
  | ind h ih =>
      cases h with
      | zero => simp [perfectAVL, shiftEnergy, downLength, upLength, size, truncate, shiftBudget]
      | succ h =>
          cases h with
          | zero => simp [perfectAVL, shiftEnergy, downLength, upLength_leaf, shiftBudget]
          | succ h =>
              have hl := ih (h + 1) (by omega) lo (some (freshAux lo hi))
              have hr := ih (h + 1) (by omega) (some (freshAux lo hi)) hi
              have ht := ih h (by omega) lo (some (freshAux lo hi))
              change shiftEnergy (.node _ (h + 1) _ _) = _
              rw [shiftEnergy_node_pos (by omega)]
              rw [ite_eq_left ⟨perfectAVL_level .., perfectAVL_level ..⟩]
              rw [perfectAVL_truncate, hl, hr, ht, shiftBudget]
              omega

theorem perfectAVL_lift_shape (h : Nat) (aux : Option Rat → Option Rat → Rat)
    (lo hi low high outLo outHi : Option Rat) :
    RankShape (lift aux lo hi (perfectAVL h low high)) (perfectAVL (h + 1) outLo outHi) := by
  induction h generalizing lo hi low high outLo outHi with
  | zero => exact .node .nil .nil
  | succ h ih =>
      exact .node (ih ..) (ih ..)

/-! Rank-shape view of the real all-(2,2) AVL base with c inherited lifts.
It is not used as an operation-state witness; actual ordered witnesses come
from wavl_exact_recipe_length. -/
def raisedFamilyBase : Nat → Nat → Tree
  | 0, c => perfectAVL (c + 1) none none
  | k + 1, c => .node 0 (2 * (k + 1) + c)
      (raisedFamilyBase k (c + 1)) (raisedFamilyBase k c)

theorem raisedFamilyBase_level (k c : Nat) :
    level (raisedFamilyBase k c) = 2 * k + c + 1 := by
  cases k with
  | zero => rw [raisedFamilyBase, perfectAVL_level]; omega
  | succ k => rfl

theorem raisedFamilyBase_lift_shape (k c : Nat)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    RankShape (lift aux lo hi (raisedFamilyBase k c)) (raisedFamilyBase k (c + 1)) := by
  induction k generalizing c lo hi with
  | zero => exact perfectAVL_lift_shape _ _ _ _ _ _ _ _
  | succ k ih =>
      simp only [raisedFamilyBase, lift, Nat.add_assoc]
      exact .node (ih ..) (ih ..)

theorem all22_structural_base_shape (k : Nat) (lo hi : Option Rat) :
    RankShape (structuralBase (all22Family k lo hi)) (raisedFamilyBase k 0) := by
  induction k generalizing lo hi with
  | zero => exact .node .nil .nil
  | succ k ih =>
      have hc := all22Family_root22 k lo hi
      change RankShape (.node _ _ (if is22 (all22Family (k + 1) lo hi) then _ else _) _)
        (raisedFamilyBase (k + 1) 0)
      rw [ite_eq_left hc]
      have hl := (ih lo (some (freshAux lo hi))).lift_shape
        freshAux freshAux none none none none
      have hl' := hl.trans (raisedFamilyBase_lift_shape k 0 freshAux none none)
      simpa only [raisedFamilyBase, Nat.add_zero] using
        RankShape.node (k := freshAux lo hi) (k' := 0) hl'
          (ih (some (freshAux lo hi)) hi)

def familyEnergy : Nat → Nat → Nat
  | 0, c => shiftBudget (c + 1)
  | k + 1, c => familyEnergy k (c + 1) + familyEnergy k c

theorem raisedFamilyBase_energy (k c : Nat) :
    shiftEnergy (raisedFamilyBase k c) = familyEnergy k c := by
  induction k generalizing c with
  | zero => exact perfectAVL_energy _ _ _
  | succ k ih =>
      change shiftEnergy (.node _ _ _ _) = _
      rw [shiftEnergy_node_pos (by omega)]
      have hn : ¬ (level (raisedFamilyBase k (c + 1)) = 2 * (k + 1) + c ∧
        level (raisedFamilyBase k c) = 2 * (k + 1) + c) := by
        rw [raisedFamilyBase_level, raisedFamilyBase_level]
        omega
      rw [ite_eq_right hn, ih, ih]
      rfl

theorem raisedFamilyBase_up (k c : Nat) :
    upLength (raisedFamilyBase k c) = 2 ^ c * 3 ^ k := by
  induction k generalizing c with
  | zero => simpa [raisedFamilyBase] using perfectAVL_up c none none
  | succ k ih =>
      change upLength (.node _ _ _ _) = _
      rw [upLength_node_pos (by omega), ih, ih, Nat.pow_succ, Nat.pow_succ]
      grind

theorem all22_restore_energy (k : Nat) (lo hi : Option Rat) :
    restoreLength (structuralBase (all22Family k lo hi)) + 2 * 3 ^ k = familyEnergy k 1 := by
  have h := (all22_structural_base_shape k lo hi).lift_shape
    freshAux freshAux none none none none
  have hs := h.trans (raisedFamilyBase_lift_shape k 0 freshAux none none)
  have hd := hs.down_eq _ (Nat.le_refl _)
  have he := raisedFamilyBase_energy k 1
  have hu := raisedFamilyBase_up k 1
  simp only [Nat.zero_add] at hd
  unfold restoreLength
  unfold shiftEnergy at he
  simp only [Nat.pow_one] at hu
  omega

def familyLength : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * familyLength k + 1 + familyEnergy k 1

theorem all22_recipe_length (k : Nat) (lo hi : Option Rat) :
    recipeLength (all22Family k lo hi) = familyLength k := by
  induction k generalizing lo hi with
  | zero => simp [all22Family, recipeLength, structuralBase, structuralRestores,
      is22, level, size, familyLength]
  | succ k ih =>
      have hc := all22Family_root22 k lo hi
      change is22 (.node _ _ _ _) at hc
      have hs := structuralBase_slots (all22Family k lo (some (freshAux lo hi)))
      rw [all22Family_weight] at hs
      have he := all22_restore_energy k lo (some (freshAux lo hi))
      change recipeLength (.node _ _ _ _) = _
      rw [recipeLength_node, ite_eq_left hc, ih, ih]
      rw [familyLength]
      omega

theorem familyEnergy_shift (k c : Nat) :
    familyEnergy k (c + 2) = 2 * familyEnergy k (c + 1) + familyEnergy k c := by
  induction k generalizing c with
  | zero => simp only [familyEnergy, shiftBudget]
  | succ k ih =>
      simp only [familyEnergy]
      have hl := ih (c + 1)
      have hr := ih c
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

theorem familyEnergy_index (k c : Nat) :
    familyEnergy (k + 2) c + 2 * familyEnergy k c = 4 * familyEnergy (k + 1) c := by
  have he := familyEnergy_shift k c
  simp only [familyEnergy]
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

theorem familyEnergy_lift_growth (k c : Nat) :
    2 * familyEnergy k c ≤ familyEnergy k (c + 1) := by
  induction k generalizing c with
  | zero => simp only [familyEnergy, shiftBudget]; omega
  | succ k ih =>
      have hl := ih (c + 1)
      have hr := ih c
      simp only [familyEnergy]
      omega

theorem familyLength_energy_bounds (k : Nat) :
    familyEnergy k 0 ≤ 2 * familyLength k ∧ familyLength k + 1 ≤ 2 * familyEnergy k 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hg := familyEnergy_lift_growth k 0
      rw [familyLength, familyEnergy]
      simp only [Nat.zero_add] at *
      omega

theorem all22_length_witness (k : Nat) :
    ∃ ops ev base costs states,
      LeftLiftConstruction (all22Family k none none) ops ev base costs ∧
      OriginalSpaceWitness (all22Family k none none) ops ev base costs states ∧
      ops.length = familyLength k ∧
      familyEnergy k 0 ≤ 2 * ops.length ∧ ops.length + 1 ≤ 2 * familyEnergy k 0 := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ :=
    wavl_exact_recipe_length (all22Family_wavl k)
  rw [all22_recipe_length] at he
  exact ⟨ops, ev, base, costs, states, hc, hw, he, by rw [he]; exact (familyLength_energy_bounds k).1,
    by rw [he]; exact (familyLength_energy_bounds k).2⟩

end WAVLTree
