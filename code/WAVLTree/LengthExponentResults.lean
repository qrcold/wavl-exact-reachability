import WAVLTree.LengthFibonacciUpper

namespace WAVLTree

theorem recipeLength_fibonacci_dyadic {t : Tree} (ht : WAVL t)
    (j : Nat) (hn : size t + 1 ≤ 2 ^ j) :
    recipeLength t ≤ (size t + 1) * (1 + 4 * fibRank (2 * j + 1)) := by
  have hr := pow_level_quadratic ht.1
  have hm := Nat.mul_le_mul hn hn
  have he : 2 * (2 ^ j * 2 ^ j) = 2 ^ (2 * j + 1) := by
    rw [Nat.mul_comm 2 j, Nat.pow_add, Nat.pow_mul, Nat.pow_two]
    simp [Nat.mul_comm]
  have hp : 2 ^ level t ≤ 2 ^ (2 * j + 1) := by
    rw [Nat.pow_two] at hr
    rw [← he]
    exact Nat.le_trans hr (Nat.mul_le_mul_left 2 hm)
  have hl : level t ≤ 2 * j + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have hb := recipeLength_fibRank_bound ht.1
  have hf := Nat.mul_le_mul_left (4 * (size t + 1)) (fibRank_mono hl)
  grind

theorem wavl_reachable_length_fibonacci {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      ops.length = size target + repairWork target ∧
      ops.length ≤ size target + 4 * shiftEnergy base ∧
      shiftEnergy base ≤ (size target + 1) * fibRank (level target) ∧
      ∀ j, size target + 1 ≤ 2 ^ j →
        ops.length ≤ (size target + 1) * (1 + 4 * fibRank (2 * j + 1)) := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  have hs := hc.base_shape
  have en : baseEnergy target = shiftEnergy base := by
    unfold baseEnergy shiftEnergy
    rw [hs.down_eq _ (Nat.le_refl _), hs.up_eq]
  refine ⟨ops, ev, base, costs, states, hc, hw, ?_, hc.baseEnergy_bound ht.1, ?_, ?_⟩
  · rw [he, recipeLength_repairWork]
  · rw [← en]; exact baseEnergy_fibRank_bound ht.1
  · intro j hj; rw [he]; exact recipeLength_fibonacci_dyadic ht j hj

theorem maxRecipeLength_fibonacci_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      MaxRecipeLength n m ∧
      shiftBudget (2 * balancedDepth j) ≤ 2 ^ (j - 1) * m ∧
      ∀ d, n + 1 ≤ 2 ^ d → m ≤ (n + 1) * (1 + 4 * fibRank (2 * d + 1)) := by
  obtain ⟨j, m, hj, hl, hu, hm, hlow, _⟩ := maxRecipeLength_bounds n hn
  refine ⟨j, m, hj, hl, hu, hm, hlow, ?_⟩
  intro d hd
  obtain ⟨t, ht, hs, he⟩ := hm.1
  have hb := recipeLength_fibonacci_dyadic ht d (by simpa [hs] using hd)
  simpa [hs, he] using hb

theorem perfectAVL_length_baseEnergy (h : Nat) (lo hi : Option Rat) :
    recipeLength (perfectAVL h lo hi) = 2 ^ h - 1 ∧
    baseEnergy (perfectAVL h lo hi) = shiftBudget h := by
  have ha := perfectAVL_rank h lo hi
  have hs := perfectAVL_size h lo hi
  constructor
  · rw [recipeLength_avl ha]; omega
  · unfold baseEnergy
    rw [structuralBase_no22 (rankAVL_no22 ha), perfectAVL_energy]

/-! A small genuine ordered AVL counterexample to energy doubling under
lift. Four (1,1) canopy layers above a unary rank-one base suffice. -/
def unaryCanopy : Nat → Option Rat → Option Rat → Tree
  | 0, lo, hi => .node (freshAux lo hi) 1
      (.node (freshAux lo (some (freshAux lo hi))) 0 .nil .nil) .nil
  | d + 1, lo, hi => .node (freshAux lo hi) (d + 2)
      (unaryCanopy d lo (some (freshAux lo hi)))
      (unaryCanopy d (some (freshAux lo hi)) hi)

theorem unaryCanopy_level (d : Nat) (lo hi : Option Rat) :
    level (unaryCanopy d lo hi) = d + 2 := by
  cases d <;> rfl

theorem unaryCanopy_rankAVL (d : Nat) (lo hi : Option Rat) : RankAVL (unaryCanopy d lo hi) := by
  induction d generalizing lo hi with
  | zero =>
      exact .node (.node .nil .nil (Or.inl rfl) (Or.inl rfl) (Or.inl rfl))
        .nil (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
  | succ d ih =>
      apply RankAVL.node (ih ..) (ih ..)
      · left; rw [unaryCanopy_level]
      · left; rw [unaryCanopy_level]
      · left; rw [unaryCanopy_level]

theorem unaryCanopy_ordered (d : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (unaryCanopy d lo hi) := by
  induction d generalizing lo hi with
  | zero =>
      have hk := freshAux_within hv
      refine ⟨hk, ?_, trivial⟩
      refine ⟨freshAux_within ?_, trivial, trivial⟩
      intro a b ha hb; cases hb; exact hk.1 a ha
  | succ d ih =>
      have hk := freshAux_within hv
      refine ⟨hk, ih ?_, ih ?_⟩
      · intro a b ha hb; cases hb; exact hk.1 a ha
      · intro a b ha hb; cases ha; exact hk.2 b hb

theorem unaryCanopy_avl (d : Nat) : AVL (unaryCanopy d none none) :=
  ⟨unaryCanopy_rankAVL d _ _, unaryCanopy_ordered d (by intro a b ha; cases ha)⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem lift_energy_doubling_counterexample :
    size (unaryCanopy 4 none none) = 47 ∧
    shiftEnergy (unaryCanopy 4 none none) = 108 ∧
    shiftEnergy (lift freshAux none none (unaryCanopy 4 none none)) = 210 ∧
    shiftEnergy (lift freshAux none none (unaryCanopy 4 none none)) <
      2 * shiftEnergy (unaryCanopy 4 none none) := by
  simp [unaryCanopy, shiftEnergy, downLength, upLength, size, truncate, lift, level]

end WAVLTree
