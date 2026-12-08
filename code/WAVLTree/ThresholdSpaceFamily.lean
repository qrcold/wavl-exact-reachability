import WAVLTree.OptimalSpaceUpper

namespace WAVLTree

def perfectAVL : Nat → Option Rat → Option Rat → Tree
  | 0, _, _ => .nil
  | h + 1, lo, hi =>
      let key := freshAux lo hi
      .node key h (perfectAVL h lo (some key)) (perfectAVL h (some key) hi)

theorem perfectAVL_level (h : Nat) (lo hi : Option Rat) :
    level (perfectAVL h lo hi) = h := by cases h <;> rfl

theorem perfectAVL_rank (h : Nat) (lo hi : Option Rat) :
    RankAVL (perfectAVL h lo hi) := by
  induction h generalizing lo hi with
  | zero => exact .nil
  | succ h ih =>
      exact .node (ih _ _) (ih _ _) (Or.inl (by rw [perfectAVL_level]))
        (Or.inl (by rw [perfectAVL_level])) (Or.inl (by rw [perfectAVL_level]))

theorem perfectAVL_ordered (h : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (perfectAVL h lo hi) := by
  induction h generalizing lo hi with
  | zero => trivial
  | succ h ih =>
      have hk := freshAux_within hv
      refine ⟨hk, ih ?_, ih ?_⟩
      · intro a b ha hb; cases hb; exact hk.1 a ha
      · intro a b ha hb; cases ha; exact hk.2 b hb

theorem perfectAVL_size (h : Nat) (lo hi : Option Rat) :
    size (perfectAVL h lo hi) + 1 = 2 ^ h := by
  induction h generalizing lo hi with
  | zero => rfl
  | succ h ih =>
      have hl := ih lo (some (freshAux lo hi))
      have hr := ih (some (freshAux lo hi)) hi
      simp only [perfectAVL, size, Nat.pow_succ]
      omega

theorem perfectAVL_weight (h : Nat) (lo hi : Option Rat) :
    baseWeight (perfectAVL h lo hi) = 2 ^ h := by
  induction h generalizing lo hi with
  | zero => rfl
  | succ h ih =>
      have hn := (rankAVL_no22 (perfectAVL_rank (h + 1) lo hi)).1
      change ¬ is22 (perfectAVL (h + 1) lo hi) at hn
      change (if is22 (perfectAVL (h + 1) lo hi) then 2 else 1) *
        baseWeight (perfectAVL h lo (some (freshAux lo hi))) +
        baseWeight (perfectAVL h (some (freshAux lo hi)) hi) = _
      rw [ite_eq_right hn, Nat.one_mul, ih, ih, Nat.pow_succ]
      omega

/-! A TARGET tree, not an alternative reachability program.
After j left (2,2) edges, fill the remaining rank with a perfect AVL tree. -/
def thresholdTree : Nat → Nat → Option Rat → Option Rat → Tree
  | k, 0, lo, hi => perfectAVL (2 * k + 1) lo hi
  | 0, _j + 1, lo, hi => .node (freshAux lo hi) 0 .nil .nil
  | k + 1, j + 1, lo, hi =>
      let key := freshAux lo hi
      .node key (2 * (k + 1))
        (thresholdTree k j lo (some key)) (thresholdTree k (j + 1) (some key) hi)

theorem thresholdTree_level (k j : Nat) (lo hi : Option Rat) :
    level (thresholdTree k j lo hi) = 2 * k + 1 := by
  cases j with
  | zero =>
      rw [thresholdTree, perfectAVL_level]
  | succ j => cases k <;> rfl

theorem thresholdTree_rank (k j : Nat) (lo hi : Option Rat) :
    RankWAVL (thresholdTree k j lo hi) := by
  induction k generalizing j lo hi with
  | zero =>
      cases j with
      | zero => exact rankAVL_wavl (perfectAVL_rank _ _ _)
      | succ j => exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by intros; rfl)
  | succ k ih =>
      cases j with
      | zero => exact rankAVL_wavl (perfectAVL_rank _ _ _)
      | succ j =>
          apply RankWAVL.node (ih j _ _) (ih (j + 1) _ _)
          · exact Or.inr (by rw [thresholdTree_level]; omega)
          · exact Or.inr (by rw [thresholdTree_level]; omega)
          · intro hnil
            have hh := thresholdTree_level k j lo (some (freshAux lo hi))
            rw [hnil] at hh
            simp only [level] at hh
            omega

theorem thresholdTree_ordered (k j : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (thresholdTree k j lo hi) := by
  induction k generalizing j lo hi with
  | zero =>
      cases j with
      | zero => exact perfectAVL_ordered _ hv
      | succ j => exact ⟨freshAux_within hv, trivial, trivial⟩
  | succ k ih =>
      cases j with
      | zero => exact perfectAVL_ordered _ hv
      | succ j =>
          have hk := freshAux_within hv
          refine ⟨hk, ih _ ?_, ih _ ?_⟩
          · intro a b ha hb; cases hb; exact hk.1 a ha
          · intro a b ha hb; cases ha; exact hk.2 b hb

def thresholdSlots : Nat → Nat → Nat
  | k, 0 => 2 * 4 ^ k
  | 0, _ + 1 => 2
  | k + 1, j + 1 => thresholdSlots k j + thresholdSlots k (j + 1)

def thresholdWeight : Nat → Nat → Nat
  | k, 0 => 2 * 4 ^ k
  | 0, _ + 1 => 2
  | k + 1, j + 1 => 2 * thresholdWeight k j + thresholdWeight k (j + 1)

theorem thresholdTree_size (k j : Nat) (lo hi : Option Rat) :
    size (thresholdTree k j lo hi) + 1 = thresholdSlots k j := by
  induction k generalizing j lo hi with
  | zero =>
      cases j with
      | zero => simp [thresholdTree, perfectAVL_size, thresholdSlots]
      | succ j => rfl
  | succ k ih =>
      cases j with
      | zero =>
          rw [thresholdTree, perfectAVL_size, thresholdSlots]
          rw [show 2 * (k + 1) + 1 = (k + 1) * 2 + 1 by omega,
            Nat.pow_add, Nat.pow_mul]
          simp only [Nat.pow_one]
          rw [Nat.pow_two, ← Nat.mul_pow]
          simp [Nat.mul_comm]
      | succ j =>
          have hl := ih j lo (some (freshAux lo hi))
          have hr := ih (j + 1) (some (freshAux lo hi)) hi
          simp only [thresholdTree, size, thresholdSlots]
          omega

theorem thresholdTree_weight (k j : Nat) (lo hi : Option Rat) :
    baseWeight (thresholdTree k j lo hi) = thresholdWeight k j := by
  induction k generalizing j lo hi with
  | zero =>
      cases j with
      | zero => simp [thresholdTree, perfectAVL_weight, thresholdWeight]
      | succ j => simp [thresholdTree, thresholdWeight, baseWeight, is22, level]
  | succ k ih =>
      cases j with
      | zero =>
          rw [thresholdTree, perfectAVL_weight, thresholdWeight]
          rw [show 2 * (k + 1) + 1 = (k + 1) * 2 + 1 by omega,
            Nat.pow_add, Nat.pow_mul]
          simp only [Nat.pow_one]
          rw [Nat.pow_two, ← Nat.mul_pow]
          simp [Nat.mul_comm]
      | succ j =>
          have h22 : is22 (thresholdTree (k + 1) (j + 1) lo hi) := by
            change level (thresholdTree k j lo (some (freshAux lo hi))) + 2 = _ ∧
              level (thresholdTree k (j + 1) (some (freshAux lo hi)) hi) + 2 = _
            rw [thresholdTree_level, thresholdTree_level]
            constructor <;> omega
          change (if is22 (thresholdTree (k + 1) (j + 1) lo hi) then 2 else 1) *
              baseWeight (thresholdTree k j lo (some (freshAux lo hi))) +
              baseWeight (thresholdTree k (j + 1) (some (freshAux lo hi)) hi) = _
          rw [ite_eq_left h22, ih, ih]
          rfl

theorem thresholdSlots_lower (k j : Nat) :
    2 * 4 ^ k ≤ 3 ^ j * thresholdSlots k j := by
  induction k generalizing j with
  | zero =>
      cases j with
      | zero => decide
      | succ j =>
          have hp : 0 < 3 ^ (j + 1) := Nat.pow_pos (by decide)
          simp only [thresholdSlots, Nat.pow_zero]
          omega
  | succ k ih =>
      cases j with
      | zero => simp [thresholdSlots]
      | succ j =>
          have hb := Nat.add_le_add (Nat.mul_le_mul_left 3 (ih j)) (ih (j + 1))
          simp only [thresholdSlots, Nat.pow_succ]
          simp only [Nat.pow_succ] at hb
          grind

theorem thresholdSlots_upper (k j : Nat) :
    3 ^ j * thresholdSlots k j ≤ 3 ^ j * 2 ^ (k + 1) + 2 * 4 ^ k := by
  induction k generalizing j with
  | zero =>
      cases j <;> simp only [thresholdSlots, Nat.pow_zero, Nat.one_mul]
      all_goals omega
  | succ k ih =>
      cases j with
      | zero => simp [thresholdSlots]
      | succ j =>
          have hb := Nat.add_le_add (Nat.mul_le_mul_left 3 (ih j)) (ih (j + 1))
          simp only [thresholdSlots, Nat.pow_succ]
          simp only [Nat.pow_succ] at hb
          grind

theorem thresholdWeight_credit (k j : Nat) :
    2 ^ j * thresholdSlots k j ≤ thresholdWeight k j + 2 ^ (k + j + 1) := by
  induction k generalizing j with
  | zero =>
      cases j <;> simp only [thresholdSlots, thresholdWeight, Nat.pow_zero,
        Nat.zero_add, Nat.pow_succ]
      all_goals omega
  | succ k ih =>
      cases j with
      | zero => simp [thresholdSlots, thresholdWeight]
      | succ j =>
          have hb := Nat.add_le_add (Nat.mul_le_mul_left 2 (ih j)) (ih (j + 1))
          simp only [thresholdSlots, thresholdWeight, Nat.pow_succ]
          have hh : k + (j + 1) + 1 = (k + j + 1) + 1 := by omega
          rw [hh, Nat.pow_succ] at hb
          have he : k + 1 + (j + 1) = (k + j + 1) + 1 := by omega
          rw [he, Nat.pow_succ]
          grind

def balancedDepth (j : Nat) : Nat := (3 ^ j).log2 + 2

theorem balancedDepth_bounds (j : Nat) :
    2 * 3 ^ j ≤ 2 ^ balancedDepth j ∧ 2 ^ balancedDepth j ≤ 4 * 3 ^ j := by
  have hp : 0 < 3 ^ j := Nat.pow_pos (by decide)
  have hl := Nat.log2_self_le (by omega : 3 ^ j ≠ 0)
  have hr : 3 ^ j < 2 ^ ((3 ^ j).log2 + 1) := Nat.lt_log2_self
  have bl := Nat.mul_le_mul_left 4 hl
  have br := Nat.mul_le_mul_left 2 (Nat.le_of_lt hr)
  simp only [balancedDepth, Nat.pow_succ] at *
  constructor <;> omega

private theorem four_pow_eq (k : Nat) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [← Nat.mul_pow]

theorem threshold_balanced_slot_window (j : Nat) :
    4 * 2 ^ balancedDepth j ≤ thresholdSlots (balancedDepth j) j ∧
      thresholdSlots (balancedDepth j) j ≤ 10 * 2 ^ balancedDepth j := by
  let k := balancedDepth j
  have hP : 0 < 3 ^ j := Nat.pow_pos (by decide)
  obtain ⟨hl, hr⟩ := balancedDepth_bounds j
  have hlow : 3 ^ j * (4 * 2 ^ k) ≤ 3 ^ j * thresholdSlots k j := by
    calc
      _ = (2 * 3 ^ j) * (2 * 2 ^ k) := by grind
      _ ≤ 2 ^ k * (2 * 2 ^ k) := Nat.mul_le_mul_right _ hl
      _ = 2 * 4 ^ k := by rw [four_pow_eq]; grind
      _ ≤ _ := thresholdSlots_lower k j
  have hup : 3 ^ j * thresholdSlots k j ≤ 3 ^ j * (10 * 2 ^ k) := by
    calc
      _ ≤ 3 ^ j * 2 ^ (k + 1) + 2 * 4 ^ k := thresholdSlots_upper k j
      _ = 2 * 3 ^ j * 2 ^ k + 2 * (2 ^ k * 2 ^ k) := by
        rw [four_pow_eq, Nat.pow_succ]; grind
      _ ≤ 2 * 3 ^ j * 2 ^ k + 2 * ((4 * 3 ^ j) * 2 ^ k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2 ^ k) hr)) _
      _ = _ := by grind
  exact ⟨Nat.le_of_mul_le_mul_left hlow hP, Nat.le_of_mul_le_mul_left hup hP⟩

theorem threshold_balanced_bounds (j : Nat) :
    8 * 3 ^ j ≤ thresholdSlots (balancedDepth j) j ∧
      thresholdSlots (balancedDepth j) j ≤ 40 * 3 ^ j ∧
      4 * 6 ^ j ≤ thresholdWeight (balancedDepth j) j := by
  let k := balancedDepth j
  obtain ⟨hl, hr⟩ := balancedDepth_bounds j
  obtain ⟨nl, nr⟩ := threshold_balanced_slot_window j
  change 2 * 3 ^ j ≤ 2 ^ k at hl
  change 2 ^ k ≤ 4 * 3 ^ j at hr
  change 4 * 2 ^ k ≤ thresholdSlots k j at nl
  change thresholdSlots k j ≤ 10 * 2 ^ k at nr
  have bnl := Nat.mul_le_mul_left 4 hl
  have bnr := Nat.mul_le_mul_left 10 hr
  have hweight : 2 * (2 ^ j * 2 ^ k) ≤ thresholdWeight k j := by
    have hc := thresholdWeight_credit k j
    have hm := Nat.mul_le_mul_left (2 ^ j) nl
    have he : 2 ^ (k + j + 1) = 2 * (2 ^ j * 2 ^ k) := by
      simp [Nat.pow_add, Nat.mul_comm]
    rw [he] at hc
    have heq : 2 ^ j * (4 * 2 ^ k) = 4 * (2 ^ j * 2 ^ k) := by ac_rfl
    rw [heq] at hm
    omega
  have hb : 4 * 6 ^ j ≤ 2 * (2 ^ j * 2 ^ k) := by
    have hm := Nat.mul_le_mul_left (2 * 2 ^ j) hl
    have he : 6 ^ j = 2 ^ j * 3 ^ j := by rw [← Nat.mul_pow]
    have he1 : (2 * 2 ^ j) * (2 * 3 ^ j) = 4 * 6 ^ j := by rw [he]; grind
    have he2 : (2 * 2 ^ j) * 2 ^ k = 2 * (2 ^ j * 2 ^ k) := by ac_rfl
    rw [he1, he2] at hm
    exact hm
  refine ⟨?_, ?_, Nat.le_trans hb hweight⟩
  · have he : 4 * (2 * 3 ^ j) = 8 * 3 ^ j := by omega
    rw [he] at bnl
    exact Nat.le_trans bnl nl
  · have he : 10 * (4 * 3 ^ j) = 40 * 3 ^ j := by omega
    rw [he] at bnr
    exact Nat.le_trans nr bnr

def thresholdTarget (j : Nat) : Tree :=
  thresholdTree (balancedDepth j) j none none

theorem thresholdTarget_wavl (j : Nat) : WAVL (thresholdTarget j) :=
  ⟨thresholdTree_rank _ _ _ _, thresholdTree_ordered _ _ (by
    intro a b ha; cases ha)⟩

theorem thresholdTarget_bounds (j : Nat) :
    8 * 3 ^ j ≤ size (thresholdTarget j) + 1 ∧
      size (thresholdTarget j) + 1 ≤ 40 * 3 ^ j ∧
      4 * 6 ^ j ≤ baseWeight (thresholdTarget j) := by
  simpa [thresholdTarget, thresholdTree_size, thresholdTree_weight] using
    threshold_balanced_bounds j

theorem thresholdTarget_unbounded (bound : Nat) :
    ∃ j, bound ≤ size (thresholdTarget j) := by
  have hl := (thresholdTarget_bounds bound).1
  have hp : bound < 2 ^ bound := Nat.lt_two_pow_self
  have hm : 2 ^ bound ≤ 3 ^ bound := Nat.pow_le_pow_left (by decide) bound
  exact ⟨bound, by omega⟩

theorem threshold_constructed_peak (j : Nat) :
    ∃ ops ev base costs states,
      CountedConstruction (thresholdTarget j) ops ev base costs ∧
      OriginalProvenance 0 (thresholdTarget j) base ∧
      AuxLifecycleWitness (thresholdTarget j) .nil ops (thresholdTarget j) ev states ∧
      size base + 1 = thresholdWeight (balancedDepth j) j ∧
      peakSize .nil states = size base ∧
      4 * 6 ^ j ≤ peakSize .nil states + 1 := by
  obtain ⟨ops, ev, base, costs, states, hc, hp, hw, he, hpeak, _, _, _, _⟩ :=
    wavl_reachable_subquadratic_space (thresholdTarget_wavl j)
  have hb := (thresholdTarget_bounds j).2.2
  have hexact : size base + 1 = thresholdWeight (balancedDepth j) j := by
    simpa [thresholdTarget, thresholdTree_weight] using he
  exact ⟨ops, ev, base, costs, states, hc, hp, hw, hexact, hpeak, by omega⟩

end WAVLTree
