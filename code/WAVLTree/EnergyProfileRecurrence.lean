import WAVLTree.EnergyBaseScale

namespace WAVLTree

/-! Profiles use real truncations of the original static base. They are not
new operation states or a substitute construction. -/
def cutEnergyProfile (b : Tree) (k : Nat) : Nat := shiftEnergy (cut k b)

def joinCutEnergyProfile (h : Nat) (balanced : Bool) (l r : Nat → Nat) (k : Nat) : Nat :=
  if h ≤ k then 0 else if h = k + 1 then 2 else
    l k + r k + if balanced then l (k + 1) else 0

theorem cutEnergyProfile_zero {b : Tree} (hb : RankAVL b) {k : Nat}
    (hk : level b ≤ k) : cutEnergyProfile b k = 0 := by
  have h := (shiftEnergy_small (cut_rankAVL k hb)).1
    (by rw [cut_level]; omega)
  exact h

theorem cutEnergyProfile_one {b : Tree} (hb : RankAVL b) {k : Nat}
    (hk : level b = k + 1) : cutEnergyProfile b k = 2 :=
  (shiftEnergy_small (cut_rankAVL k hb)).2.1 (by rw [cut_level]; omega)

theorem cutEnergyProfile_node {key : Rat} {rank : Nat} {l r : Tree}
    (hb : RankAVL (.node key rank l r)) :
    cutEnergyProfile (.node key rank l r) =
      joinCutEnergyProfile (rank + 1) (decide (level l = rank ∧ level r = rank))
        (cutEnergyProfile l) (cutEnergyProfile r) := by
  funext k
  unfold joinCutEnergyProfile
  by_cases gone : rank + 1 ≤ k
  · rw [ite_eq_left gone]
    exact cutEnergyProfile_zero hb gone
  · rw [ite_eq_right gone]
    by_cases leaf : rank + 1 = k + 1
    · rw [ite_eq_left leaf]
      exact cutEnergyProfile_one hb leaf
    · rw [ite_eq_right leaf]
      cases hb with
      | node hl hr el er one =>
          have kp : k ≤ rank := by omega
          have pos : 0 < rank - k := by omega
          unfold cutEnergyProfile
          rw [cut_node k rank key l r kp, shiftEnergy_node_pos pos]
          have iff : (level (cut k l) = rank - k ∧ level (cut k r) = rank - k) ↔
              (level l = rank ∧ level r = rank) := by
            rw [cut_level, cut_level]; unfold edge at el er; omega
          simp only [iff, decide_eq_true_eq]
          rfl

/-! The state is a joint profile, not independent maxima of its coordinates.
It is finite data: all entries at or above h are zero. -/
def AVLEnergyProfileState (n h : Nat) (q : Nat → Nat) : Prop :=
  ∃ b, RankAVL b ∧ size b = n ∧ level b = h ∧ cutEnergyProfile b = q

theorem avl_profile_state_tail {n h : Nat} {q : Nat → Nat}
    (hs : AVLEnergyProfileState n h q) (k : Nat) (hk : h ≤ k) : q k = 0 := by
  obtain ⟨b, hb, hn, hh, eq⟩ := hs
  rw [← eq]
  exact cutEnergyProfile_zero hb (by omega)

theorem avl_profile_state_nil {q : Nat → Nat} :
    AVLEnergyProfileState 0 0 q ↔ q = fun _ => 0 := by
  constructor
  · rintro ⟨b, hb, hn, hh, eq⟩
    have be : b = .nil := level_zero_nil hh
    subst b; rw [← eq]
    funext k; exact cutEnergyProfile_zero hb (by simp [level])
  · intro eq; subst q
    refine ⟨.nil, .nil, rfl, rfl, ?_⟩
    funext k; exact cutEnergyProfile_zero .nil (by simp [level])

theorem avl_profile_state_node (n rank : Nat) (q : Nat → Nat) :
    AVLEnergyProfileState (n + 1) (rank + 1) q ↔
      ∃ nl nr hl hr ql qr,
        nl + nr = n ∧
        (hl + 1 = rank + 1 ∨ hl + 2 = rank + 1) ∧
        (hr + 1 = rank + 1 ∨ hr + 2 = rank + 1) ∧
        (hl = rank ∨ hr = rank) ∧
        AVLEnergyProfileState nl hl ql ∧ AVLEnergyProfileState nr hr qr ∧
        q = joinCutEnergyProfile (rank + 1) (decide (hl = rank ∧ hr = rank)) ql qr := by
  constructor
  · rintro ⟨b, hb, hn, hh, eq⟩
    cases hb with
    | nil => simp [size] at hn
    | @node key r l u hl hu el eu one =>
        have rr : r = rank := by simp only [level] at hh; omega
        subst r
        refine ⟨size l, size u, level l, level u, cutEnergyProfile l, cutEnergyProfile u,
          ?_, el, eu, ?_, ⟨l, hl, rfl, rfl, rfl⟩, ⟨u, hu, rfl, rfl, rfl⟩, ?_⟩
        · simp only [size] at hn; omega
        · omega
        · rw [← eq]; exact cutEnergyProfile_node (.node hl hu el eu one)
  · rintro ⟨nl, nr, hl, hr, ql, qr, hn, el, er, one,
        ⟨l, hvl, hnl, hhl, eql⟩, ⟨r, hvr, hnr, hhr, eqr⟩, eq⟩
    have valid : RankAVL (.node 0 rank l r) := .node hvl hvr
      (by unfold edge; rw [hhl]; exact el)
      (by unfold edge; rw [hhr]; exact er)
      (by rw [hhl, hhr]; omega)
    refine ⟨.node 0 rank l r, valid, ?_, rfl, ?_⟩
    · simp only [size]; omega
    · rw [cutEnergyProfile_node valid, eql, eqr, hhl, hhr, eq]

theorem avl_profile_state_actual_base {n h : Nat} {q : Nat → Nat}
    (hs : AVLEnergyProfileState n h q) :
    ∃ b ops ev costs states,
      AVL b ∧ size b = n ∧ level b = h ∧
      cutEnergyProfile b = q ∧
      LeftLiftConstruction b ops ev b costs ∧
      OriginalSpaceWitness b ops ev b costs states := by
  obtain ⟨t, ht, hn, hh, eq⟩ := hs
  let b := orderedCopy t none none
  have shape : RankShape t b := orderedCopy_shape ..
  have valid : AVL b := ⟨shape.rankAVL ht,
    orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
  obtain ⟨ops, ev, costs, states, hc, hw, _⟩ := every_avl_is_actual_base valid
  refine ⟨b, ops, ev, costs, states, valid, by rw [← shape.size_eq]; exact hn,
    by rw [← shape.level_eq]; exact hh, ?_, hc, hw⟩
  rw [← eq]; funext k
  have sk : RankShape (cut k t) (cut k b) := by
    induction k with
    | zero => exact shape
    | succ k ih => exact ih.truncate_shape
  exact sk.shiftEnergy_eq.symm

end WAVLTree
