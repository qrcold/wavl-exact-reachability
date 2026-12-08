import WAVLTree.LengthExponentResults

namespace WAVLTree

/-! Order-preserving copies are target trees for the extremal reduction.
They do not replace any operation in an existing construction. -/
def orderedCopy : Tree → Option Rat → Option Rat → Tree
  | .nil, _, _ => .nil
  | .node _ rank l r, lo, hi => .node (freshAux lo hi) rank
      (orderedCopy l lo (some (freshAux lo hi)))
      (orderedCopy r (some (freshAux lo hi)) hi)

theorem orderedCopy_shape (t : Tree) (lo hi : Option Rat) :
    RankShape t (orderedCopy t lo hi) := by
  induction t generalizing lo hi with
  | nil => exact .nil
  | node key rank l r il ir => exact .node (il ..) (ir ..)

theorem RankShape.rankWAVL {t u : Tree} (hs : RankShape t u) (ht : RankWAVL t) : RankWAVL u := by
  induction hs with
  | nil => exact .nil
  | @node key key' rank l r l' r' sl sr il ir =>
      cases ht with
      | node hl hr el er guard =>
          apply RankWAVL.node (il hl) (ir hr)
          · unfold edge at el ⊢; rw [← sl.level_eq]; exact el
          · unfold edge at er ⊢; rw [← sr.level_eq]; exact er
          · intro ll rr
            have le : l = .nil := level_zero_nil (by rw [sl.level_eq, ll]; rfl)
            have re : r = .nil := level_zero_nil (by rw [sr.level_eq, rr]; rfl)
            exact guard le re

theorem orderedCopy_ordered (t : Tree) {lo hi : Option Rat} (hv : ValidInterval lo hi) :
    Ordered lo hi (orderedCopy t lo hi) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node key rank l r il ir =>
      have hk := freshAux_within hv
      refine ⟨hk, il ?_, ir ?_⟩
      · intro a b ha hb; cases hb; exact hk.1 a ha
      · intro a b ha hb; cases ha; exact hk.2 b hb

theorem RankShape.structuralBase_shape {t u : Tree} (hs : RankShape t u) :
    RankShape (structuralBase t) (structuralBase u) := by
  induction hs with
  | nil => exact .nil
  | @node key key' rank l r l' r' sl sr il ir =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key' rank l' r') := by
        simp only [is22, sl.level_eq, sr.level_eq]
      simp only [structuralBase]
      by_cases hh : is22 (.node key rank l r)
      · rw [ite_eq_left hh, ite_eq_left (he.mp hh)]
        exact .node (il.lift_shape ..) ir
      · rw [ite_eq_right hh, ite_eq_right (fun h => hh (he.mpr h))]
        exact .node il ir

theorem RankShape.baseEnergy_eq {t u : Tree} (hs : RankShape t u) : baseEnergy t = baseEnergy u := by
  have hb := hs.structuralBase_shape
  unfold baseEnergy shiftEnergy
  rw [hb.down_eq _ (Nat.le_refl _), hb.up_eq]

/-! Every static base energy is exposed as actual Restore work by adding
one (2,2) root above two ordered copies of the target. -/
theorem baseEnergy_exposed_by_length {target : Tree} (ht : WAVL target) (hn : target ≠ .nil) :
    ∃ t, WAVL t ∧ size t = 2 * size target + 1 ∧ baseEnergy target ≤ recipeLength t := by
  let l := orderedCopy target none (some 0)
  let r := orderedCopy target (some 0) none
  have sl : RankShape target l := orderedCopy_shape ..
  have sr : RankShape target r := orderedCopy_shape ..
  have lp : 0 < level target := by
    by_cases hz : level target = 0
    · exact False.elim (hn (level_zero_nil hz))
    · omega
  have valid : WAVL (.node 0 (level target + 1) l r) := by
    constructor
    · apply RankWAVL.node (sl.rankWAVL ht.1) (sr.rankWAVL ht.1)
      · right; rw [← sl.level_eq]
      · right; rw [← sr.level_eq]
      · intro hh
        have he := sl.level_eq; rw [hh] at he; change level target = 0 at he; omega
    · refine ⟨?_, orderedCopy_ordered target (by intro a b ha; cases ha),
        orderedCopy_ordered target (by intro a b ha hb; cases hb)⟩
      constructor <;> intro a ha <;> cases ha
  refine ⟨.node 0 (level target + 1) l r, valid, ?_, ?_⟩
  · simp only [size]; rw [← sl.size_eq, ← sr.size_eq]; omega
  · have hc : is22 (.node 0 (level target + 1) l r) := by
      change level l + 2 = level target + 1 + 1 ∧ level r + 2 = level target + 1 + 1
      rw [← sl.level_eq, ← sr.level_eq]; constructor <;> rfl
    rw [recipeLength_node, ite_eq_left hc]
    have he := restore_growth_energy (structuralBase l)
    have hg := (shiftEnergy_lift_bounds (structuralBase_rankAVL (sl.rankWAVL ht.1))
      freshAux none none).1
    have hs := sl.baseEnergy_eq
    unfold baseEnergy at hs ⊢
    omega

def UniformEnergyBound (n cap : Nat) : Prop :=
  ∀ t, WAVL t → size t ≤ n → baseEnergy t ≤ cap

def UniformLengthBound (n cap : Nat) : Prop :=
  ∀ t, WAVL t → size t ≤ n → recipeLength t ≤ cap

theorem energy_bound_implies_length_bound {n cap : Nat} (hb : UniformEnergyBound n cap) :
    UniformLengthBound n (n + 4 * cap) := by
  intro t ht hn
  have he := hb t ht hn
  have hl := recipeLength_baseEnergy_bound ht.1
  omega

theorem length_bound_implies_energy_bound {n cap : Nat} (hb : UniformLengthBound (2 * n + 1) cap) :
    UniformEnergyBound n cap := by
  intro t ht hs
  by_cases hn : t = .nil
  · subst t; simp [baseEnergy, structuralBase, shiftEnergy_nil]
  · obtain ⟨u, hu, hz, he⟩ := baseEnergy_exposed_by_length ht hn
    have hl := hb u hu (by omega)
    omega

theorem baseEnergy_exposed_by_original_program {target : Tree} (ht : WAVL target) (hn : target ≠ .nil) :
    ∃ t ops ev base costs states,
      WAVL t ∧ size t = 2 * size target + 1 ∧
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧ baseEnergy target ≤ ops.length := by
  obtain ⟨t, htt, hs, hb⟩ := baseEnergy_exposed_by_length ht hn
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length htt
  exact ⟨t, ops, ev, base, costs, states, htt, hs, hc, hw, by rw [he]; exact hb⟩

end WAVLTree
