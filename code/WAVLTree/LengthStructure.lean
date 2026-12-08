import WAVLTree.LengthRankBudget

namespace WAVLTree

/-! Structural views of actual trees, used only to compute the existing cost.
All program certificates below retain the real ordered trees and operations. -/
inductive RankShape : Tree → Tree → Prop where
  | nil : RankShape .nil .nil
  | node {k k' : Rat} {r : Nat} {l u l' u' : Tree}
      (hl : RankShape l l') (hu : RankShape u u') :
      RankShape (.node k r l u) (.node k' r l' u')

theorem RankShape.refl (t : Tree) : RankShape t t := by
  induction t with
  | nil => exact .nil
  | node k r l u ihl ihu => exact .node ihl ihu

theorem RankShape.trans {t u v : Tree} (h : RankShape t u) (g : RankShape u v) :
    RankShape t v := by
  induction h generalizing v with
  | nil => cases g; exact .nil
  | node hl hr ihl ihr => cases g with | node gl gr => exact .node (ihl gl) (ihr gr)

theorem RankShape.level_eq {t u : Tree} (h : RankShape t u) : level t = level u := by
  cases h <;> rfl

theorem RankShape.size_eq {t u : Tree} (h : RankShape t u) : size t = size u := by
  induction h with
  | nil => rfl
  | node hl hr ihl ihr => change size _ + size _ + 1 = size _ + size _ + 1; rw [ihl, ihr]

theorem RankShape.truncate_shape {t u : Tree} (h : RankShape t u) :
    RankShape (truncate t) (truncate u) := by
  induction h with
  | nil => exact .nil
  | @node k k' r l u l' u' hl hu ihl ihu =>
      cases r with
      | zero => exact .nil
      | succ r => exact .node ihl ihu

theorem RankShape.lift_shape {t u : Tree} (h : RankShape t u)
    (aux aux' : Option Rat → Option Rat → Rat) (lo hi lo' hi' : Option Rat) :
    RankShape (lift aux lo hi t) (lift aux' lo' hi' u) := by
  induction h generalizing lo hi lo' hi' with
  | nil => exact .node .nil .nil
  | node hl hu ihl ihu => exact .node (ihl ..) (ihu ..)

theorem RankShape.up_eq {t u : Tree} (h : RankShape t u) :
    upLength t = upLength u := by
  unfold upLength
  rw [h.size_eq, h.truncate_shape.size_eq]

theorem RankShape.down_eq (n : Nat) :
    ∀ {t u : Tree}, size t ≤ n → RankShape t u → downLength t = downLength u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro t u hn hs
      cases hs with
      | nil => rfl
      | @node k k' rank l r l' r' hl hr =>
          cases rank with
          | zero => simp only [downLength]
          | succ rank =>
              have hsl : size l < n := by simp only [size] at hn; omega
              have hsr : size r < n := by simp only [size] at hn; omega
              have hst : size (truncate l) < n :=
                Nat.lt_of_le_of_lt (size_truncate_le l) hsl
              have dl := ih (size l) hsl (Nat.le_refl _) hl
              have dr := ih (size r) hsr (Nat.le_refl _) hr
              have dt := ih (size (truncate l)) hst (Nat.le_refl _) hl.truncate_shape
              simp only [downLength, dl, dr, dt, hl.level_eq, hr.level_eq, hl.truncate_shape.up_eq]

theorem RankShape.restore_eq {t u : Tree} (h : RankShape t u) :
    restoreLength t = restoreLength u :=
  (h.lift_shape freshAux freshAux none none none none).down_eq _ (Nat.le_refl _)

def structuralBase : Tree → Tree
  | .nil => .nil
  | .node key rank l r =>
      .node key rank
        (if is22 (.node key rank l r) then
          lift freshAux none none (structuralBase l) else structuralBase l)
        (structuralBase r)

def structuralRestores : Tree → Nat
  | .nil => 0
  | .node key rank l r =>
      structuralRestores l + structuralRestores r +
        if is22 (.node key rank l r) then restoreLength (structuralBase l) else 0

def recipeLength (t : Tree) : Nat := size (structuralBase t) + structuralRestores t

theorem structuralBase_level (t : Tree) : level (structuralBase t) = level t := by
  cases t <;> rfl

theorem structuralBase_slots (t : Tree) : size (structuralBase t) + 1 = baseWeight t := by
  induction t with
  | nil => rfl
  | node key rank l r ihl ihr =>
      by_cases hc : is22 (.node key rank l r)
      · simp only [structuralBase, baseWeight, ite_eq_left hc, size, size_lift]
        omega
      · simp only [structuralBase, baseWeight, ite_eq_right hc, size, Nat.one_mul]
        omega

theorem structuralBase_no22 {t : Tree} (ht : No22 t) : structuralBase t = t := by
  induction t with
  | nil => rfl
  | node k r l u ihl ihu =>
      simp only [structuralBase, ite_eq_right ht.1, ihl ht.2.1, ihu ht.2.2]

theorem structuralRestores_no22 {t : Tree} (ht : No22 t) : structuralRestores t = 0 := by
  induction t with
  | nil => rfl
  | node k r l u ihl ihu =>
      simp only [structuralRestores, ite_eq_right ht.1, ihl ht.2.1, ihu ht.2.2,
        Nat.add_zero]

theorem recipeLength_avl {t : Tree} (ht : RankAVL t) : recipeLength t = size t := by
  simp only [recipeLength, structuralBase_no22 (rankAVL_no22 ht),
    structuralRestores_no22 (rankAVL_no22 ht), Nat.add_zero]

/-! Exactly the old single left-lift replacement, in its ancestor context.
Auxiliary choices affect keys only; both focus children are already AVL. -/
inductive LeftLiftReplacement (a : Tree) : Tree → Tree → Prop where
  | here {key : Rat} {rank : Nat} {b : Tree}
      (h22 : is22 (.node key rank a b)) (ha : RankAVL a) (hb : RankAVL b)
      (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
      LeftLiftReplacement a (.node key rank a b) (.node key rank (lift aux lo hi a) b)
  | left {key rank l r p}
      (h : LeftLiftReplacement a l p) :
      LeftLiftReplacement a (.node key rank l r) (.node key rank p r)
  | right {key rank l r p}
      (h : LeftLiftReplacement a r p) :
      LeftLiftReplacement a (.node key rank l r) (.node key rank l p)

theorem LeftLiftReplacement.level_eq {a t p : Tree} (h : LeftLiftReplacement a t p) :
    level t = level p := by cases h <;> rfl

theorem LeftLiftReplacement.base_shape {a t p : Tree} (h : LeftLiftReplacement a t p) :
    RankShape (structuralBase t) (structuralBase p) := by
  induction h with
  | @here key rank b h22 ha hb aux lo hi =>
      have hn : ¬ is22 (.node key rank (lift aux lo hi a) b) := by
        intro hh
        have hleft := hh.1
        rw [lift_level] at hleft
        have he := h22.1
        omega
      simp only [structuralBase, ite_eq_left h22, ite_eq_right hn,
        structuralBase_no22 (rankAVL_no22 ha), structuralBase_no22 (rankAVL_no22 hb),
        structuralBase_no22 (rankAVL_no22 (rankAVL_lift_valid aux lo hi ha))]
      exact .node ((RankShape.refl a).lift_shape ..) (RankShape.refl b)
  | @left key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank p r) := by
        simp only [is22, h.level_eq]
      simp only [structuralBase]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
        exact .node (ih.lift_shape ..) (RankShape.refl _)
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        exact .node ih (RankShape.refl _)
  | @right key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank l p) := by
        simp only [is22, h.level_eq]
      simp only [structuralBase]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
        exact .node (RankShape.refl _) ih
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        exact .node (RankShape.refl _) ih

theorem LeftLiftReplacement.restore_drop {a t p : Tree} (h : LeftLiftReplacement a t p) :
    structuralRestores p + restoreLength a = structuralRestores t := by
  induction h with
  | @here key rank b h22 ha hb aux lo hi =>
      have hn : ¬ is22 (.node key rank (lift aux lo hi a) b) := by
        intro hh
        have hleft := hh.1
        rw [lift_level] at hleft
        have he := h22.1
        omega
      simp only [structuralRestores, ite_eq_left h22, ite_eq_right hn,
        structuralRestores_no22 (rankAVL_no22 ha), structuralRestores_no22 (rankAVL_no22 hb),
        structuralRestores_no22 (rankAVL_no22 (rankAVL_lift_valid aux lo hi ha)),
        structuralBase_no22 (rankAVL_no22 ha), Nat.add_zero]
  | @left key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank p r) := by
        simp only [is22, h.level_eq]
      have hb := h.base_shape.restore_eq
      simp only [structuralRestores]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
        omega
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        omega
  | @right key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank l p) := by
        simp only [is22, h.level_eq]
      simp only [structuralRestores]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
        omega
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        omega

theorem LeftLiftReplacement.length_recurrence {a t p : Tree} (h : LeftLiftReplacement a t p) :
    recipeLength t = recipeLength p + restoreLength a := by
  have hs := h.base_shape.size_eq
  have hd := h.restore_drop
  unfold recipeLength
  omega

theorem recipeLength_node {key : Rat} {rank : Nat} {l r : Tree} :
    recipeLength (.node key rank l r) =
      recipeLength l + recipeLength r + 1 +
        if is22 (.node key rank l r) then
          size (structuralBase l) + 1 + restoreLength (structuralBase l) else 0 := by
  unfold recipeLength
  by_cases hc : is22 (.node key rank l r)
  · simp only [structuralBase, structuralRestores, ite_eq_left hc, size, size_lift]
    omega
  · simp only [structuralBase, structuralRestores, ite_eq_right hc, size]
    omega

end WAVLTree
