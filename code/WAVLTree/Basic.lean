import Lean

/-!
The rank convention is shifted by one: `level nil = 0`, and a node
carrying paper rank `r` has `level = r + 1`. Thus level differences
are exactly the paper's rank differences, including edges to NIL.
-/

namespace WAVLTree

inductive Tree where
  | nil : Tree
  | node (key : Rat) (rank : Nat) (left right : Tree) : Tree
  deriving Repr, DecidableEq

open Tree

def keys : Tree → List Rat
  | .nil => []
  | .node k _ l r => k :: (keys l ++ keys r)

def level : Tree → Nat
  | nil => 0
  | node _ r _ _ => r + 1

def edge (parentLevel : Nat) (child : Tree) : Prop :=
  level child + 1 = parentLevel ∨ level child + 2 = parentLevel

instance (parentLevel : Nat) (child : Tree) : Decidable (edge parentLevel child) := by
  unfold edge
  infer_instance

inductive RankWAVL : Tree → Prop where
  | nil : RankWAVL nil
  | node {k r l t} (hl : RankWAVL l) (hr : RankWAVL t)
      (el : edge (r + 1) l) (er : edge (r + 1) t)
      (leaf : l = nil → t = nil → r = 0) :
      RankWAVL (node k r l t)

inductive RankAVL : Tree → Prop where
  | nil : RankAVL nil
  | node {k r l t} (hl : RankAVL l) (hr : RankAVL t)
      (el : edge (r + 1) l) (er : edge (r + 1) t)
      (one : level l + 1 = r + 1 ∨ level t + 1 = r + 1) :
      RankAVL (node k r l t)

def keyWithin (lo hi : Option Rat) (k : Rat) : Prop :=
  (∀ a, lo = some a → a < k) ∧ (∀ b, hi = some b → k < b)

def Ordered (lo hi : Option Rat) : Tree → Prop
  | nil => True
  | node k _ l r =>
      keyWithin lo hi k ∧ Ordered lo (some k) l ∧ Ordered (some k) hi r

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) :
    a < c := by
  apply (Rat.lt_iff_le_and_not_ge).2
  constructor
  · exact Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  · intro hca
    exact (Rat.lt_iff_le_and_not_ge.mp hab).2
      (Rat.le_trans (Rat.le_of_lt hbc) hca)

theorem ordered_keys_below {lo : Option Rat} {bound : Rat} {t : Tree}
    (h : Ordered lo (some bound) t) :
    ∀ k, k ∈ keys t → k < bound := by
  induction t generalizing lo bound with
  | nil =>
      intro k hmem
      cases hmem
  | node root rank l r ihl ihr =>
      rcases h with ⟨hroot, hl, hr⟩
      intro k hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with heq | hleft | hright
      · subst k
        exact hroot.2 bound rfl
      · exact rat_lt_trans (ihl hl k hleft) (hroot.2 bound rfl)
      · exact ihr hr k hright

theorem ordered_keys_above {hi : Option Rat} {bound : Rat} {t : Tree}
    (h : Ordered (some bound) hi t) :
    ∀ k, k ∈ keys t → bound < k := by
  induction t generalizing hi bound with
  | nil =>
      intro k hmem
      cases hmem
  | node root rank l r ihl ihr =>
      rcases h with ⟨hroot, hl, hr⟩
      intro k hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with heq | hleft | hright
      · subst k
        exact hroot.1 bound rfl
      · exact ihl hl k hleft
      · exact rat_lt_trans (hroot.1 bound rfl) (ihr hr k hright)

theorem ordered_remove_lower {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) : Ordered none hi t := by
  induction t generalizing lo hi with
  | nil => trivial
  | node root rank l r ihl ihr =>
      rcases h with ⟨hk, hl, hr⟩
      refine ⟨?_, ihl hl, hr⟩
      constructor
      · intro a ha
        cases ha
      · exact hk.2

theorem ordered_remove_upper {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) : Ordered lo none t := by
  induction t generalizing lo hi with
  | nil => trivial
  | node root rank l r ihl ihr =>
      rcases h with ⟨hk, hl, hr⟩
      refine ⟨?_, hl, ihr hr⟩
      constructor
      · exact hk.1
      · intro b hb
        cases hb

theorem ordered_global_of_bounded {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) : Ordered none none t :=
  ordered_remove_upper (ordered_remove_lower h)

def WAVL (t : Tree) : Prop := RankWAVL t ∧ Ordered none none t
def AVL (t : Tree) : Prop := RankAVL t ∧ Ordered none none t

theorem avl_left_valid {k : Rat} {r : Nat} {l t : Tree}
    (h : AVL (.node k r l t)) : AVL l := by
  rcases h with ⟨hrank, hordered⟩
  cases hrank with
  | node hl hr el er one =>
      exact ⟨hl, ordered_remove_upper hordered.2.1⟩

theorem avl_right_valid {k : Rat} {r : Nat} {l t : Tree}
    (h : AVL (.node k r l t)) : AVL t := by
  rcases h with ⟨hrank, hordered⟩
  cases hrank with
  | node hl hr el er one =>
      exact ⟨hr, ordered_remove_lower hordered.2.2⟩

theorem wavl_nil : WAVL .nil := ⟨RankWAVL.nil, trivial⟩

theorem wavl_leaf (key : Rat) : WAVL (.node key 0 .nil .nil) := by
  constructor
  · apply RankWAVL.node RankWAVL.nil RankWAVL.nil
    · exact Or.inl rfl
    · exact Or.inl rfl
    · intro _ _
      rfl
  · simp [Ordered, keyWithin]

def is22 : Tree → Prop
  | nil => False
  | node _ r l t => level l + 2 = r + 1 ∧ level t + 2 = r + 1

instance (t : Tree) : Decidable (is22 t) := by
  cases t <;> unfold is22 <;> infer_instance

def No22 : Tree → Prop
  | nil => True
  | node k r l t => ¬ is22 (node k r l t) ∧ No22 l ∧ No22 t

def count22 : Tree → Nat
  | nil => 0
  | node _ r l t =>
      (if level l + 2 = r + 1 ∧ level t + 2 = r + 1 then 1 else 0) +
        count22 l + count22 t

def truncate : Tree → Tree
  | nil => nil
  | node _ 0 _ _ => nil
  | node k (r + 1) l t => node k r (truncate l) (truncate t)

theorem truncate_node_pos {k : Rat} {r : Nat} {l t : Tree}
    (hr : 0 < r) :
    truncate (.node k r l t) =
      .node k (r - 1) (truncate l) (truncate t) := by
  cases r with
  | zero => omega
  | succ r => rfl

def lift (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) : Tree → Tree
  | nil => node (aux lo hi) 0 nil nil
  | node k r l t =>
      node k (r + 1) (lift aux lo (some k) l) (lift aux (some k) hi t)

def AuxGood (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) : Tree → Prop
  | nil => keyWithin lo hi (aux lo hi)
  | node k _ l t => AuxGood aux lo (some k) l ∧ AuxGood aux (some k) hi t

def ValidInterval (lo hi : Option Rat) : Prop :=
  ∀ a b, lo = some a → hi = some b → a < b

def freshAux : Option Rat → Option Rat → Rat
  | none, none => 0
  | some a, none => a + 1
  | none, some b => b - 1
  | some a, some b => (a + b) / 2

private theorem rat_midpoint_left {a b : Rat} (h : a < b) :
    a < (a + b) / 2 := by
  apply (Rat.lt_div_iff (by decide : (0 : Rat) < 2)).2
  have hh : a + a < a + b := (Rat.add_lt_add_left (c := a)).2 h
  have htwo : (2 : Rat) = 1 + 1 := by
    simpa using (Rat.natCast_add 1 1)
  simpa [htwo, Rat.mul_add] using hh

private theorem rat_midpoint_right {a b : Rat} (h : a < b) :
    (a + b) / 2 < b := by
  apply (Rat.div_lt_iff (by decide : (0 : Rat) < 2)).2
  have hh : a + b < b + b := (Rat.add_lt_add_right (c := b)).2 h
  have htwo : (2 : Rat) = 1 + 1 := by
    simpa using (Rat.natCast_add 1 1)
  simpa [htwo, Rat.mul_add] using hh

theorem freshAux_within {lo hi : Option Rat}
    (hinterval : ValidInterval lo hi) : keyWithin lo hi (freshAux lo hi) := by
  cases lo with
  | none =>
      cases hi with
      | none => simp [keyWithin, freshAux]
      | some b =>
          constructor
          · intro c hc
            cases hc
          · intro c hc
            cases hc
            change b - 1 < b
            apply (Rat.sub_lt_iff).2
            have hh : b + 0 < b + 1 :=
              (Rat.add_lt_add_left (c := b)).2 (by decide : (0 : Rat) < 1)
            simpa only [Rat.add_zero] using hh
  | some a =>
      cases hi with
      | none =>
          constructor
          · intro c hc
            cases hc
            change a < a + 1
            have hh : a + 0 < a + 1 :=
              (Rat.add_lt_add_left (c := a)).2 (by decide : (0 : Rat) < 1)
            simpa only [Rat.add_zero] using hh
          · intro c hc
            cases hc
      | some b =>
          constructor
          · intro c hc
            cases hc
            exact rat_midpoint_left (hinterval a b rfl rfl)
          · intro c hc
            cases hc
            exact rat_midpoint_right (hinterval a b rfl rfl)

theorem auxGood_freshAux {lo hi : Option Rat} {t : Tree}
    (hordered : Ordered lo hi t) (hinterval : ValidInterval lo hi) :
    AuxGood freshAux lo hi t := by
  induction t generalizing lo hi with
  | nil => exact freshAux_within hinterval
  | node k r l t ihl ihr =>
      rcases hordered with ⟨hk, hl, hr⟩
      constructor
      · apply ihl hl
        intro a b ha hb
        cases hb
        exact hk.1 a ha
      · apply ihr hr
        intro a b ha hb
        cases ha
        exact hk.2 b hb

theorem truncate_level (t : Tree) : level (truncate t) = level t - 1 := by
  cases t with
  | nil => rfl
  | node k r l t =>
      cases r <;> simp [truncate, level]

theorem keys_truncate_subset (t : Tree) :
    ∀ k, k ∈ keys (truncate t) → k ∈ keys t := by
  induction t with
  | nil => simp [truncate, keys]
  | node root r l u ihl ihu =>
      cases r with
      | zero => simp [truncate, keys]
      | succ r =>
          intro k hmem
          simp only [truncate, keys, List.mem_cons, List.mem_append] at hmem ⊢
          rcases hmem with hroot | hleft | hright
          · exact Or.inl hroot
          · exact Or.inr (Or.inl (ihl k hleft))
          · exact Or.inr (Or.inr (ihu k hright))

theorem rankAVL_wavl {t : Tree} (h : RankAVL t) : RankWAVL t := by
  induction h with
  | nil => exact RankWAVL.nil
  | @node k r l t hl hr el er one ihl ihr =>
      apply RankWAVL.node ihl ihr el er
      intro hln hrn
      subst l
      subst t
      simp [level] at one
      omega

theorem rankAVL_no22 {t : Tree} (h : RankAVL t) : No22 t := by
  induction h with
  | nil => trivial
  | @node k r l t hl hr el er one ihl ihr =>
      refine ⟨?_, ihl, ihr⟩
      simp only [is22, not_and]
      intro hleft hright
      rcases one with hone | hone <;> omega

theorem rankWAVL_no22_avl {t : Tree}
    (h : RankWAVL t) (hn : No22 t) : RankAVL t := by
  induction h with
  | nil => exact RankAVL.nil
  | @node k r l t hl hr el er leaf ihl ihr =>
      rcases hn with ⟨hnot, hnl, hnr⟩
      apply RankAVL.node (ihl hnl) (ihr hnr) el er
      simp only [is22] at hnot
      unfold edge at el er
      rcases el with el | el <;> rcases er with er | er
      all_goals first | exact Or.inl el | exact Or.inr er | exact False.elim (hnot ⟨el, er⟩)

theorem avl_iff_wavl_no22 {t : Tree} :
    AVL t ↔ WAVL t ∧ No22 t := by
  constructor
  · intro h
    exact ⟨⟨rankAVL_wavl h.1, h.2⟩, rankAVL_no22 h.1⟩
  · intro h
    exact ⟨rankWAVL_no22_avl h.1.1 h.2, h.1.2⟩

theorem count22_eq_zero_iff_no22 (t : Tree) :
    count22 t = 0 ↔ No22 t := by
  induction t with
  | nil => simp [count22, No22]
  | node k r l t ihl ihr =>
      by_cases h22 : level l + 2 = r + 1 ∧ level t + 2 = r + 1
      · simp [count22, No22, is22, h22]
      · constructor
        · intro hzero
          have hsum : count22 l + count22 t = 0 := by
            simp only [count22, ite_eq_right h22, Nat.zero_add] at hzero
            exact hzero
          have hl : count22 l = 0 := by omega
          have hr : count22 t = 0 := by omega
          exact ⟨h22, ihl.mp hl, ihr.mp hr⟩
        · intro hno
          rcases hno with ⟨_, hl, hr⟩
          simp only [count22, ite_eq_right h22, Nat.zero_add,
            ihl.mpr hl, ihr.mpr hr, Nat.zero_add]

theorem lift_level (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) (t : Tree) :
    level (lift aux lo hi t) = level t + 1 := by
  cases t <;> simp [lift, level]

private theorem edge_truncate {p : Nat} {c : Tree}
    (hp : 2 ≤ p) (he : edge p c) : edge (p - 1) (truncate c) := by
  have hlevel := truncate_level c
  unfold edge at he ⊢
  rcases he with he | he <;> omega

private theorem one_truncate {p : Nat} {c : Tree}
    (hp : 2 ≤ p) (he : level c + 1 = p) :
    level (truncate c) + 1 = p - 1 := by
  have hlevel := truncate_level c
  omega

theorem rankAVL_truncate_valid {t : Tree} (h : RankAVL t) :
    RankAVL (truncate t) := by
  induction h with
  | nil => exact RankAVL.nil
  | @node k r l t hl hr el er one ihl ihr =>
      cases r with
      | zero => exact RankAVL.nil
      | succ r =>
          change RankAVL (node k r (truncate l) (truncate t))
          apply RankAVL.node ihl ihr
            (edge_truncate (p := r + 2) (by omega) el)
            (edge_truncate (p := r + 2) (by omega) er)
          rcases one with hone | hone
          · exact Or.inl (one_truncate (p := r + 2) (by omega) hone)
          · exact Or.inr (one_truncate (p := r + 2) (by omega) hone)

theorem ordered_truncate_valid {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) : Ordered lo hi (truncate t) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node k r l t ihl ihr =>
      cases r with
      | zero => trivial
      | succ r =>
          rcases h with ⟨hk, hl, hr⟩
          exact ⟨hk, ihl hl, ihr hr⟩

theorem truncate_valid {t : Tree} (hT : AVL t) : AVL (truncate t) :=
  ⟨rankAVL_truncate_valid hT.1, ordered_truncate_valid hT.2⟩

theorem rankAVL_lift_valid (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) {t : Tree} (h : RankAVL t) :
    RankAVL (lift aux lo hi t) := by
  induction h generalizing lo hi with
  | nil =>
      apply RankAVL.node RankAVL.nil RankAVL.nil
      all_goals simp [edge, level]
  | @node k r l t hl hr el er one ihl ihr =>
      change RankAVL
        (node k (r + 1) (lift aux lo (some k) l) (lift aux (some k) hi t))
      apply RankAVL.node (ihl lo (some k)) (ihr (some k) hi)
      · unfold edge at el ⊢
        rw [lift_level]
        rcases el with hel | hel <;> omega
      · unfold edge at er ⊢
        rw [lift_level]
        rcases er with her | her <;> omega
      · rw [lift_level, lift_level]
        rcases one with hone | hone <;> omega

theorem ordered_lift_valid (aux : Option Rat → Option Rat → Rat)
    {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) (ha : AuxGood aux lo hi t) :
    Ordered lo hi (lift aux lo hi t) := by
  induction t generalizing lo hi with
  | nil => exact ⟨ha, trivial, trivial⟩
  | node k r l t ihl ihr =>
      rcases h with ⟨hk, hl, hr⟩
      rcases ha with ⟨hal, har⟩
      exact ⟨hk, ihl hl hal, ihr hr har⟩

theorem lift_valid (aux : Option Rat → Option Rat → Rat) {t : Tree}
    (hT : AVL t) (ha : AuxGood aux none none t) :
    AVL (lift aux none none t) :=
  ⟨rankAVL_lift_valid aux none none hT.1,
    ordered_lift_valid aux hT.2 ha⟩

theorem lift_valid_fresh {t : Tree} (hT : AVL t) :
    AVL (lift freshAux none none t) := by
  apply lift_valid freshAux hT
  apply auxGood_freshAux hT.2
  intro a b ha
  cases ha

theorem truncate_lift_any (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) (t : Tree) :
    truncate (lift aux lo hi t) = t := by
  induction t generalizing lo hi with
  | nil => rfl
  | node k r l t ihl ihr =>
      simp only [lift, truncate, ihl, ihr]

theorem truncate_lift (aux : Option Rat → Option Rat → Rat)
    {t : Tree} (_hT : AVL t) :
    truncate (lift aux none none t) = t :=
  truncate_lift_any aux none none t

theorem truncate_lift_fresh {t : Tree} (hT : AVL t) :
    truncate (lift freshAux none none t) = t :=
  truncate_lift freshAux hT

end WAVLTree
