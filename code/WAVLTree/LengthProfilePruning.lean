import WAVLTree.CrossScaleClones

namespace WAVLTree

def joinRecipeLength (rank hl hr : Nat) (ql : EnergyProfile) (ll lr : Nat) : Nat :=
  ll+lr+1+if hl+2 = rank+1 ∧ hr+2 = rank+1 then ql 1 0 else 0

theorem recipeLength_profile_node (key : Rat) (rank : Nat) (l r : Tree) :
    recipeLength (.node key rank l r) =
      joinRecipeLength rank (level l) (level r) (targetEnergyProfile l)
        (recipeLength l) (recipeLength r) := by
  have sh := raisedView_lift_shape (structuralBase l) 0 freshAux none none
  simp only [raisedView_zero] at sh
  have eq : targetEnergyProfile l 1 0 =
      shiftEnergy (lift freshAux none none (structuralBase l)) := sh.shiftEnergy_eq.symm
  have en := restore_growth_energy (structuralBase l)
  rw [recipeLength_node]
  unfold joinRecipeLength
  have yes : is22 (.node key rank l r) ↔
      level l+2 = rank+1 ∧ level r+2 = rank+1 := Iff.rfl
  by_cases hh : is22 (.node key rank l r)
  · rw [ite_eq_left hh, ite_eq_left (yes.mp hh)]
    omega
  · rw [ite_eq_right hh, ite_eq_right (fun h => hh (yes.mpr h))]

/-- Fixed n,h cells must retain both the full energy profile and the
accumulated recipe length when optimizing length directly. -/
def TargetLengthProfileState (n h : Nat) (q : EnergyProfile) (ell : Nat) : Prop :=
  ∃ t, RankWAVL t ∧ size t = n ∧ level t = h ∧
    targetEnergyProfile t = q ∧ recipeLength t = ell

def LengthProfileLe (q p : EnergyProfile) (ell len : Nat) : Prop :=
  ProfileLe q p ∧ ell ≤ len

theorem length_profile_join_mono {ql pl qr pr : EnergyProfile} {ll ml lr mr : Nat}
    (left : LengthProfileLe ql pl ll ml) (right : LengthProfileLe qr pr lr mr)
    (rank hl hr : Nat) :
    LengthProfileLe
      (joinTargetEnergyProfile rank hl hr ql qr)
      (joinTargetEnergyProfile rank hl hr pl pr)
      (joinRecipeLength rank hl hr ql ll lr)
      (joinRecipeLength rank hl hr pl ml mr) := by
  refine ⟨joinTargetEnergyProfile_mono rank hl hr left.1 right.1, ?_⟩
  have point := left.1 1 0
  have llbound := left.2
  have lrbound := right.2
  unfold joinRecipeLength
  split <;> omega

theorem target_length_profile_state_join {nl nr hl hr rank ll lr : Nat}
    {ql qr : EnergyProfile}
    (sl : TargetLengthProfileState nl hl ql ll)
    (sr : TargetLengthProfileState nr hr qr lr)
    (el : hl+1 = rank+1 ∨ hl+2 = rank+1)
    (er : hr+1 = rank+1 ∨ hr+2 = rank+1)
    (guard : hl = 0 → hr = 0 → rank = 0) :
    TargetLengthProfileState (nl+nr+1) (rank+1)
      (joinTargetEnergyProfile rank hl hr ql qr) (joinRecipeLength rank hl hr ql ll lr) := by
  obtain ⟨l, lv, ln, lh, lq, le⟩ := sl
  obtain ⟨r, rv, rn, rh, rq, re⟩ := sr
  have valid : RankWAVL (.node 0 rank l r) := .node lv rv
    (by unfold edge; rw [lh]; exact el)
    (by unfold edge; rw [rh]; exact er)
    (by
      intro ll rr
      apply guard
      · rw [← lh, ll]; rfl
      · rw [← rh, rr]; rfl)
  refine ⟨.node 0 rank l r, valid, ?_, rfl, ?_, ?_⟩
  · simp only [size]; rw [ln, rn]
  · rw [targetEnergyProfile_node valid, lh, rh, lq, rq]
  · rw [recipeLength_profile_node, lh, rh, lq, le, re]

theorem TargetLengthProfileState.actual_program {n h ell : Nat} {q : EnergyProfile}
    (hs : TargetLengthProfileState n h q ell) :
    ∃ t ops ev b costs states,
      WAVL t ∧ size t = n ∧ level t = h ∧
      LeftLiftConstruction t ops ev b costs ∧
      OriginalSpaceWitness t ops ev b costs states ∧
      shiftEnergy b = q 0 0 ∧ ops.length = ell := by
  obtain ⟨u, hu, un, uh, uq, ue⟩ := hs
  obtain ⟨t, ops, ev, b, costs, states, sh, ht, hc, hw, en, ep, _⟩ :=
    rank_tree_exact_program hu
  refine ⟨t, ops, ev, b, costs, states, ht, ?_, ?_, hc, hw, ?_, ?_⟩
  · rw [← sh.size_eq]; exact un
  · rw [← sh.level_eq]; exact uh
  · rw [ep, ← targetEnergyProfile_base, uq]
  · omega

end WAVLTree
