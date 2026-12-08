import WAVLTree.BasePredecessorSize

namespace WAVLTree

/-! A legal family with every non-leaf node (2,2).
Fresh rational midpoint keys satisfy the SAME Ordered predicate as the target. -/
def all22Family : Nat → Option Rat → Option Rat → Tree
  | 0, lo, hi => .node (freshAux lo hi) 0 .nil .nil
  | k + 1, lo, hi =>
      let key := freshAux lo hi
      .node key (2 * (k + 1))
        (all22Family k lo (some key)) (all22Family k (some key) hi)

theorem all22Family_level (k : Nat) (lo hi : Option Rat) :
    level (all22Family k lo hi) = 2 * k + 1 := by
  cases k <;> simp [all22Family, level]

theorem all22Family_root22 (k : Nat) (lo hi : Option Rat) :
    is22 (all22Family (k + 1) lo hi) := by
  simp only [all22Family, is22, all22Family_level]
  constructor <;> omega

theorem all22Family_rankWAVL (k : Nat) (lo hi : Option Rat) :
    RankWAVL (all22Family k lo hi) := by
  induction k generalizing lo hi with
  | zero =>
      exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by intros; rfl)
  | succ k ih =>
      apply RankWAVL.node (ih _ _) (ih _ _)
      · exact Or.inr (by simp only [all22Family_level]; omega)
      · exact Or.inr (by simp only [all22Family_level]; omega)
      · intro hnil
        have hlevel := all22Family_level k lo (some (freshAux lo hi))
        rw [hnil] at hlevel
        simp only [level] at hlevel
        omega

theorem all22Family_ordered (k : Nat) {lo hi : Option Rat}
    (hinterval : ValidInterval lo hi) : Ordered lo hi (all22Family k lo hi) := by
  induction k generalizing lo hi with
  | zero => exact ⟨freshAux_within hinterval, trivial, trivial⟩
  | succ k ih =>
      have hk := freshAux_within hinterval
      refine ⟨hk, ih ?_, ih ?_⟩
      · intro a b ha hb
        cases hb
        exact hk.1 a ha
      · intro a b ha hb
        cases ha
        exact hk.2 b hb

theorem all22Family_wavl (k : Nat) : WAVL (all22Family k none none) :=
  ⟨all22Family_rankWAVL k _ _, all22Family_ordered k (by
    intro a b ha; cases ha)⟩

theorem all22Family_size (k : Nat) (lo hi : Option Rat) :
    size (all22Family k lo hi) + 1 = 2 ^ (k + 1) := by
  induction k generalizing lo hi with
  | zero => simp [all22Family, size]
  | succ k ih =>
      have hl := ih lo (some (freshAux lo hi))
      have hr := ih (some (freshAux lo hi)) hi
      simp only [all22Family, size, Nat.pow_succ] at *
      omega

theorem all22Family_weight (k : Nat) (lo hi : Option Rat) :
    baseWeight (all22Family k lo hi) = 2 * 3 ^ k := by
  induction k generalizing lo hi with
  | zero => simp [all22Family, baseWeight, is22, level]
  | succ k ih =>
      have h22 := all22Family_root22 k lo hi
      change (if is22 (all22Family (k + 1) lo hi) then 2 else 1) *
          baseWeight (all22Family k lo (some (freshAux lo hi))) +
          baseWeight (all22Family k (some (freshAux lo hi)) hi) = _
      rw [ite_eq_left h22, ih, ih, Nat.pow_succ]
      omega

theorem all22Family_size_unbounded (bound : Nat) :
    ∃ k, bound ≤ size (all22Family k none none) := by
  have hs := all22Family_size bound none none
  have hp : bound < 2 ^ bound := Nat.lt_two_pow_self
  have hm : 2 ^ bound ≤ 2 ^ (bound + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  exact ⟨bound, by omega⟩

theorem all22Family_geometric_growth (k : Nat) :
    (k + 2) * 2 ^ k ≤ 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hm := Nat.mul_le_mul_right 3 ih
      have hcoef : (k + 3) * 2 ≤ (k + 2) * 3 := by omega
      have hb := Nat.mul_le_mul_right (2 ^ k) hcoef
      simp only [Nat.pow_succ]
      have he : (k + 1 + 2) * (2 ^ k * 2) = ((k + 3) * 2) * 2 ^ k := by grind
      rw [he]
      apply Nat.le_trans hb
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

theorem all22Family_every_provenance_base (k : Nat) {base : Tree}
    (hp : OriginalProvenance 0 (all22Family k none none) base)
    (ha : RankAVL base) :
    size base + 1 = 2 * 3 ^ k := by
  simpa [all22Family_weight] using hp.avl_base_size (rankAVL_no22 ha)

theorem all22Family_base_exceeds_linear (factor : Nat) {base : Tree}
    (hp : OriginalProvenance 0 (all22Family (2 * factor) none none) base)
    (ha : RankAVL base) :
    factor * size (all22Family (2 * factor) none none) ≤ size base := by
  have hb := all22Family_every_provenance_base (2 * factor) hp ha
  have hn := all22Family_size (2 * factor) none none
  have hg := all22Family_geometric_growth (2 * factor)
  have hne : (factor + 1) * (size (all22Family (2 * factor) none none) + 1) ≤
      size base + 1 := by
    rw [hn, hb, Nat.pow_succ]
    have he : (factor + 1) * (2 ^ (2 * factor) * 2) =
        (2 * factor + 2) * 2 ^ (2 * factor) := by grind
    rw [he]
    exact hg
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hne
  omega

theorem all22Family_constructed_peak (k : Nat) :
    ∃ ops ev base costs states,
      CountedConstruction (all22Family k none none) ops ev base costs ∧
      OriginalProvenance 0 (all22Family k none none) base ∧
      AuxLifecycleWitness (all22Family k none none) .nil ops
        (all22Family k none none) ev states ∧
      size base + 1 = 2 * 3 ^ k ∧
      peakSize .nil states + 1 = 2 * 3 ^ k ∧
      auxPeak ops (all22Family k none none) + 2 ^ (k + 1) = 2 * 3 ^ k := by
  obtain ⟨ops, ev, base, costs, states, hc, hp, hw, he, hpeak, haux, _, _, _⟩ :=
    wavl_reachable_subquadratic_space (all22Family_wavl k)
  have hs := all22Family_size k none none
  rw [all22Family_weight] at he
  exact ⟨ops, ev, base, costs, states, hc, hp, hw, he, by omega, by omega⟩

end WAVLTree
