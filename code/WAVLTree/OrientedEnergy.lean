import WAVLTree.LengthShiftEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ByContra

namespace WAVLTree.Oriented

/-- A fixed choice at each real node. `true` selects the right child. -/
inductive Plan where
  | nil
  | node (right : Bool) (key : Rat) (rank : Nat) (left rightChild : Plan)
  deriving Repr, DecidableEq

def erase : Plan → Tree
  | .nil => .nil
  | .node _ k r l u => .node k r (erase l) (erase u)

/-- An unordered rank tree which puts each selected child on the left. -/
def view : Plan → Tree
  | .nil => .nil
  | .node false k r l u => .node k r (view l) (view u)
  | .node true k r l u => .node k r (view u) (view l)

def trunc : Plan → Plan
  | .nil => .nil
  | .node _ _ 0 _ _ => .nil
  | .node d k (r+1) l u => .node d k r (trunc l) (trunc u)

def lift (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) : Plan → Plan
  | .nil => .node false (aux lo hi) 0 .nil .nil
  | .node d k r l u => .node d k (r+1) (lift aux lo (some k) l) (lift aux (some k) hi u)

def downCost (p : Plan) : Nat := downLength (view p)
def upCost (p : Plan) : Nat := upLength (erase p)
def energy (p : Plan) : Nat := shiftEnergy (view p)

@[simp] theorem erase_level (p : Plan) : level (view p) = level (erase p) := by
  cases p with
  | nil => rfl
  | node d k r l u => cases d <;> rfl

@[simp] theorem view_size (p : Plan) : size (view p) = size (erase p) := by
  induction p with
  | nil => rfl
  | node d k r l u il iu => cases d <;> simp [view, erase, size, il, iu, Nat.add_comm]

@[simp] theorem erase_trunc (p : Plan) : erase (trunc p) = truncate (erase p) := by
  induction p with
  | nil => rfl
  | node d k r l u il iu => cases r <;> simp [erase, trunc, truncate, il, iu]

@[simp] theorem view_trunc (p : Plan) : view (trunc p) = truncate (view p) := by
  induction p with
  | nil => rfl
  | node d k r l u il iu => cases r <;> cases d <;> simp [view, trunc, truncate, il, iu]

@[simp] theorem erase_lift (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) (p : Plan) :
    erase (lift aux lo hi p) = WAVLTree.lift aux lo hi (erase p) := by
  induction p generalizing lo hi with
  | nil => rfl
  | node d k r l u il iu => simp [erase, lift, WAVLTree.lift, il, iu]

theorem view_rankAVL {p : Plan} (hp : RankAVL (erase p)) : RankAVL (view p) := by
  induction p with
  | nil => exact .nil
  | node d k r l u il iu =>
    cases hp with
    | node hl hu el eu one =>
      have vl := il hl
      have vu := iu hu
      cases d
      · exact .node vl vu (by simpa only [edge, erase_level] using el)
          (by simpa only [edge, erase_level] using eu) (by simpa only [erase_level] using one)
      · exact .node vu vl (by simpa only [edge, erase_level] using eu)
          (by simpa only [edge, erase_level] using el) (by simpa only [erase_level] using one.symm)

theorem view_lift_shape (p : Plan) (aux aux' : Option Rat → Option Rat → Rat)
    (lo hi lo' hi' : Option Rat) :
    RankShape (view (lift aux lo hi p)) (WAVLTree.lift aux' lo' hi' (view p)) := by
  induction p generalizing lo hi lo' hi' with
  | nil => exact .node .nil .nil
  | node d k r l u il iu =>
    cases d
    · exact .node (il _ _ _ _) (iu _ _ _ _)
    · exact .node (iu _ _ _ _) (il _ _ _ _)

theorem upCost_view (p : Plan) : upCost p = upLength (view p) := by
  unfold upCost upLength
  rw [view_size, ←view_trunc, view_size, erase_trunc]

theorem energy_costs (p : Plan) : energy p = downCost p + upCost p := by
  rw [upCost_view]
  rfl

@[simp] theorem energy_nil : energy .nil = 0 := shiftEnergy_nil
@[simp] theorem energy_leaf (d : Bool) (k : Rat) : energy (.node d k 0 .nil .nil) = 2 := by
  cases d <;> exact shiftEnergy_leaf k

theorem energy_trunc_le {p : Plan} (hp : RankAVL (erase p)) : energy (trunc p) ≤ energy p := by
  have bound := shiftEnergy_truncate_lower (view_rankAVL hp)
  unfold energy
  rw [view_trunc]
  omega

theorem energy_lift_le {p : Plan} (hp : RankAVL (erase p)) (hn : erase p ≠ .nil)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    energy (lift aux lo hi p) ≤ 3 * energy p := by
  have shape := view_lift_shape p aux freshAux lo hi none none
  have same : shiftEnergy (view (lift aux lo hi p)) = shiftEnergy (WAVLTree.lift freshAux none none (view p)) := by
    unfold shiftEnergy
    rw [shape.down_eq _ (Nat.le_refl _), shape.up_eq]
  have nonnil : view p ≠ .nil := by cases p with
    | nil => exact False.elim (hn rfl)
    | node d k r l u => cases d <;> simp [view]
  have upper := (shiftEnergy_lift_bounds (view_rankAVL hp) freshAux none none).2 nonnil
  have lower := energy_trunc_le hp
  unfold energy at lower ⊢
  rw [view_trunc] at lower
  rw [same]
  omega

theorem energy_node_pos (d : Bool) (k : Rat) (r : Nat) (l u : Plan) (rp : 0 < r) :
    energy (.node d k r l u) = energy l + energy u +
      if level (erase l) = r ∧ level (erase u) = r then
        energy (trunc (if d then u else l)) else 0 := by
  cases d
  · simpa [energy, view, view_trunc, erase_level] using
      (shiftEnergy_node_pos (key:=k) (rank:=r) (l:=view l) (r:=view u) rp)
  · have eq : (level (erase u) = r ∧ level (erase l) = r) ↔
        (level (erase l) = r ∧ level (erase u) = r) := and_comm
    simpa [energy, view, view_trunc, erase_level, eq, Nat.add_comm] using
      (shiftEnergy_node_pos (key:=k) (rank:=r) (l:=view u) (r:=view l) rp)

def Plan.mirror : Plan → Plan
  | .nil => .nil
  | .node d k r l u => .node (!d) (-k) r (u.mirror) (l.mirror)

theorem view_mirror_shape (p : Plan) : RankShape (view p.mirror) (view p) := by
  induction p with
  | nil => exact .nil
  | node d k r l u il iu =>
    cases d
    · exact .node il iu
    · exact .node iu il

@[simp] theorem downCost_mirror (p : Plan) : downCost p.mirror = downCost p :=
  (view_mirror_shape p).down_eq _ (Nat.le_refl _)

@[simp] theorem energy_mirror (p : Plan) : energy p.mirror = energy p := by
  unfold energy shiftEnergy
  rw [(view_mirror_shape p).down_eq _ (Nat.le_refl _), (view_mirror_shape p).up_eq]

def chooseRight (l u : Plan) : Bool := decide (energy u < energy l)

def orientedBase (lo hi : Option Rat) : Tree → Plan
  | .nil => .nil
  | .node k r l u =>
    let a := orientedBase lo (some k) l
    let b := orientedBase (some k) hi u
    let d := chooseRight a b
    if is22 (.node k r l u) then
      if d then .node d k r a (lift freshAux (some k) hi b)
      else .node d k r (lift freshAux lo (some k) a) b
    else .node d k r a b

def repairWork (lo hi : Option Rat) : Tree → Nat
  | .nil => 0
  | .node k r l u => repairWork lo (some k) l + repairWork (some k) hi u +
    if is22 (.node k r l u) then
      if chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) then
        energy (lift freshAux (some k) hi (orientedBase (some k) hi u))
      else energy (lift freshAux lo (some k) (orientedBase lo (some k) l))
    else 0

def length (lo hi : Option Rat) (t : Tree) : Nat := size t + repairWork lo hi t

@[simp] theorem erase_base_level (lo hi : Option Rat) (t : Tree) :
    level (erase (orientedBase lo hi t)) = level t := by
  cases t with
  | nil => rfl
  | node k r l u => simp only [orientedBase]; split_ifs <;> rfl

theorem erase_base_rankAVL {t : Tree} (ht : RankWAVL t) (lo hi : Option Rat) :
    RankAVL (erase (orientedBase lo hi t)) := by
  induction ht generalizing lo hi with
  | nil => exact .nil
  | @node k r l u hl hu el eu guard il iu =>
    have a := il lo (some k)
    have b := iu (some k) hi
    by_cases cover : is22 (.node k r l u)
    · cases choice : chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) with
      | false =>
        simp only [orientedBase, ite_eq_left cover, choice, Bool.false_eq_true, ite_false, erase, erase_lift]
        apply RankAVL.node (rankAVL_lift_valid freshAux lo (some k) a) b
        · unfold edge; rw [lift_level, erase_base_level]; left; have e:=cover.1; omega
        · unfold edge at eu ⊢; rw [erase_base_level]; exact eu
        · left; rw [lift_level, erase_base_level]; have e:=cover.1; omega
      | true =>
        simp only [orientedBase, ite_eq_left cover, choice, ite_true, erase, erase_lift]
        apply RankAVL.node a (rankAVL_lift_valid freshAux (some k) hi b)
        · unfold edge at el ⊢; rw [erase_base_level]; exact el
        · unfold edge; rw [lift_level, erase_base_level]; left; have e:=cover.2; omega
        · right; rw [lift_level, erase_base_level]; have e:=cover.2; omega
    · simp only [orientedBase, ite_eq_right cover, erase]
      apply RankAVL.node a b
      · unfold edge at el ⊢; rw [erase_base_level]; exact el
      · unfold edge at eu ⊢; rw [erase_base_level]; exact eu
      · rw [erase_base_level, erase_base_level]
        unfold is22 at cover
        unfold edge at el eu
        omega

theorem erase_base_ordered {t : Tree} {lo hi : Option Rat}
    (ht : Ordered lo hi t) (interval : ValidInterval lo hi) :
    Ordered lo hi (erase (orientedBase lo hi t)) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node k r l u il iu =>
    obtain ⟨key, left, right⟩ := ht
    have li : ValidInterval lo (some k) := by
      intro a b ha hb; cases hb; exact key.1 a ha
    have ri : ValidInterval (some k) hi := by
      intro a b ha hb; cases ha; exact key.2 b hb
    have a := il left li
    have b := iu right ri
    have la := ordered_lift_valid freshAux a (auxGood_freshAux a li)
    have lb := ordered_lift_valid freshAux b (auxGood_freshAux b ri)
    simp only [orientedBase]
    split_ifs <;> simpa only [erase, erase_lift] using
      (show Ordered lo hi (.node k r _ _) from ⟨key, by assumption, by assumption⟩)

theorem rankWAVL_22_rank_ge_two {k : Rat} {r : Nat} {l u : Tree}
    (ht : RankWAVL (.node k r l u)) (cover : is22 (.node k r l u)) : 2 ≤ r := by
  cases ht with
  | node hl hu el eu guard =>
    by_contra small
    have lz : level l = 0 := by have e:=cover.1; omega
    have uz : level u = 0 := by have e:=cover.2; omega
    have eq := guard (level_zero_nil lz) (level_zero_nil uz)
    have e := cover.1
    omega

theorem base_22_children_nonempty {k : Rat} {r : Nat} {l u : Tree}
    (ht : RankWAVL (.node k r l u)) (cover : is22 (.node k r l u)) (lo hi : Option Rat) :
    erase (orientedBase lo (some k) l) ≠ .nil ∧ erase (orientedBase (some k) hi u) ≠ .nil := by
  have rank := rankWAVL_22_rank_ge_two ht cover
  constructor
  · intro empty
    have lev := erase_base_level lo (some k) l
    rw [empty] at lev
    have e : level l + 2 = r + 1 := cover.1
    change 0 = level l at lev
    omega
  · intro empty
    have lev := erase_base_level (some k) hi u
    rw [empty] at lev
    have e : level u + 2 = r + 1 := cover.2
    change 0 = level u at lev
    omega

theorem energy_chosen_le (l u : Plan) :
    energy (if chooseRight l u then u else l) = min (energy l) (energy u) := by
  unfold chooseRight
  by_cases smaller : energy u < energy l
  · simp only [smaller, decide_true, ite_true, min_eq_right (Nat.le_of_lt smaller)]
  · simp only [smaller, decide_false, Bool.false_eq_true, ite_false, min_eq_left (Nat.le_of_not_gt smaller)]

theorem energy_base_node_le {k : Rat} {r : Nat} {l u : Tree}
    (ht : RankWAVL (.node k r l u)) (rp : 0 < r) (lo hi : Option Rat) :
    energy (orientedBase lo hi (.node k r l u)) ≤
      energy (orientedBase lo (some k) l) + energy (orientedBase (some k) hi u) +
        2 * min (energy (orientedBase lo (some k) l)) (energy (orientedBase (some k) hi u)) := by
  cases ht with
  | node hl hu el eu guard =>
    have valid : RankWAVL (.node k r l u) := .node hl hu el eu guard
    have a := erase_base_rankAVL hl lo (some k)
    have b := erase_base_rankAVL hu (some k) hi
    have ea := energy_trunc_le a
    have eb := energy_trunc_le b
    by_cases cover : is22 (.node k r l u)
    · obtain ⟨an,bn⟩ := base_22_children_nonempty valid cover lo hi
      have al := energy_lift_le a an freshAux lo (some k)
      have bl := energy_lift_le b bn freshAux (some k) hi
      have alv : level (erase (lift freshAux lo (some k) (orientedBase lo (some k) l))) ≠ r ∨
          level (erase (orientedBase (some k) hi u)) ≠ r := by
        right; rw [erase_base_level]; have e:=cover.2; omega
      have blv : level (erase (orientedBase lo (some k) l)) ≠ r ∨
          level (erase (lift freshAux (some k) hi (orientedBase (some k) hi u))) ≠ r := by
        left; rw [erase_base_level]; have e:=cover.1; omega
      cases choice : chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) with
      | false =>
        have order : energy (orientedBase lo (some k) l) ≤ energy (orientedBase (some k) hi u) := by
          have no : ¬energy (orientedBase (some k) hi u) < energy (orientedBase lo (some k) l) := by
            simpa [chooseRight] using choice
          omega
        simp only [orientedBase, ite_eq_left cover, choice, Bool.false_eq_true, ite_false]
        rw [energy_node_pos _ _ _ _ _ rp, if_neg (not_and_or.mpr alv), min_eq_left order]
        omega
      | true =>
        have order : energy (orientedBase (some k) hi u) ≤ energy (orientedBase lo (some k) l) := by
          have strict : energy (orientedBase (some k) hi u) < energy (orientedBase lo (some k) l) := by
            simpa only [chooseRight, decide_eq_true_eq] using choice
          omega
        simp only [orientedBase, ite_eq_left cover, choice, ite_true]
        rw [energy_node_pos _ _ _ _ _ rp, if_neg (not_and_or.mpr blv), min_eq_right order]
        omega
    · simp only [orientedBase, ite_eq_right cover]
      rw [energy_node_pos _ _ _ _ _ rp]
      by_cases balanced : level (erase (orientedBase lo (some k) l)) = r ∧
          level (erase (orientedBase (some k) hi u)) = r
      · rw [ite_eq_left balanced]
        have chosen := energy_chosen_le (orientedBase lo (some k) l) (orientedBase (some k) hi u)
        have upper : energy (trunc (if chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u)
            then orientedBase (some k) hi u else orientedBase lo (some k) l)) ≤
            min (energy (orientedBase lo (some k) l)) (energy (orientedBase (some k) hi u)) := by
          rw [←chosen]
          apply energy_trunc_le
          split <;> assumption
        omega
      · rw [ite_eq_right balanced]
        omega

theorem two_min_le_product {x y a b : Nat} (hx : 2*x ≤ a^2) (hy : 2*y ≤ b^2) :
    2 * min x y ≤ a*b := by
  by_cases order : a ≤ b
  · have low := Nat.min_le_left x y
    nlinarith [Nat.mul_le_mul_left a order]
  · have low := Nat.min_le_right x y
    have order : b ≤ a := by omega
    nlinarith [Nat.mul_le_mul_left b order]

theorem energy_base_quadratic {t : Tree} (ht : RankWAVL t) (lo hi : Option Rat) :
    2 * energy (orientedBase lo hi t) ≤ (size t + 1)^2 := by
  induction ht generalizing lo hi with
  | nil => simp [orientedBase, energy_nil, size]
  | @node k r l u hl hu el eu guard il iu =>
    have valid : RankWAVL (.node k r l u) := .node hl hu el eu guard
    cases r with
    | zero =>
      have le : l = .nil := level_zero_nil (by unfold edge at el; omega)
      have ue : u = .nil := level_zero_nil (by unfold edge at eu; omega)
      subst l; subst u
      norm_num [orientedBase, is22, level, chooseRight, energy_leaf, energy_nil, size]
    | succ r =>
      have a := il lo (some k)
      have b := iu (some k) hi
      have middle := two_min_le_product a b
      have upper := energy_base_node_le valid (by omega) lo hi
      simp only [size]
      nlinarith

theorem local_repair_le {k : Rat} {r : Nat} {l u : Tree}
    (ht : RankWAVL (.node k r l u)) (cover : is22 (.node k r l u)) (lo hi : Option Rat) :
    (if chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) then
      energy (lift freshAux (some k) hi (orientedBase (some k) hi u))
    else energy (lift freshAux lo (some k) (orientedBase lo (some k) l))) + 2 ≤
      2 * (size l + 1) * (size u + 1) := by
  cases ht with
  | node hl hu el eu guard =>
    have valid : RankWAVL (.node k r l u) := .node hl hu el eu guard
    obtain ⟨an,bn⟩ := base_22_children_nonempty valid cover lo hi
    have a := energy_lift_le (erase_base_rankAVL hl lo (some k)) an freshAux lo (some k)
    have b := energy_lift_le (erase_base_rankAVL hu (some k) hi) bn freshAux (some k) hi
    have qa := energy_base_quadratic hl lo (some k)
    have qb := energy_base_quadratic hu (some k) hi
    have minimum := two_min_le_product qa qb
    have nonempty : 1 ≤ size l ∧ 1 ≤ size u := by
      have rank := rankWAVL_22_rank_ge_two valid cover
      constructor
      · cases l with
        | nil => have e:=cover.1; simp only [level] at e; omega
        | node => simp [size]
      · cases u with
        | nil => have e:=cover.2; simp only [level] at e; omega
        | node => simp [size]
    have product : 4 ≤ (size l + 1) * (size u + 1) := by nlinarith [nonempty.1,nonempty.2]
    have chosen : (if chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) then
        energy (lift freshAux (some k) hi (orientedBase (some k) hi u))
      else energy (lift freshAux lo (some k) (orientedBase lo (some k) l))) ≤
        3 * min (energy (orientedBase lo (some k) l)) (energy (orientedBase (some k) hi u)) := by
      have selected := energy_chosen_le (orientedBase lo (some k) l) (orientedBase (some k) hi u)
      cases choice : chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) <;>
        simp only [choice, Bool.false_eq_true, ite_false, ite_true] at selected ⊢ <;> omega
    nlinarith

theorem repairWork_quadratic {t : Tree} (ht : RankWAVL t) (lo hi : Option Rat) :
    repairWork lo hi t + size t ≤ (size t)^2 := by
  induction ht generalizing lo hi with
  | nil => simp [repairWork, size]
  | @node k r l u hl hu el eu guard il iu =>
    have valid : RankWAVL (.node k r l u) := .node hl hu el eu guard
    have a := il lo (some k)
    have b := iu (some k) hi
    by_cases cover : is22 (.node k r l u)
    · have charge := local_repair_le valid cover lo hi
      simp only [repairWork, ite_eq_left cover, size]
      nlinarith
    · simp only [repairWork, ite_eq_right cover, size]
      nlinarith

theorem length_quadratic {t : Tree} (ht : RankWAVL t) (lo hi : Option Rat) :
    length lo hi t ≤ (size t)^2 := by
  unfold length
  have bound := repairWork_quadratic ht lo hi
  omega

end WAVLTree.Oriented
