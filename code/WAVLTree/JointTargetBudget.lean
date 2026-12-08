import WAVLTree.TargetLengthBounds

namespace WAVLTree

def targetUpProfile (t : Tree) (c k : Nat) : Nat :=
  upLength (cut k (raisedView c (structuralBase t)))

def targetDownProfile (t : Tree) (c k : Nat) : Nat :=
  downLength (cut k (raisedView c (structuralBase t)))

theorem target_profile_components (t : Tree) (c k : Nat) :
    targetEnergyProfile t c k = targetDownProfile t c k + targetUpProfile t c k := rfl

theorem raisedView_slots (t : Tree) (c : Nat) :
    size (raisedView c t)+1 = 2^c*(size t+1) := by
  induction t with
  | nil => simpa only [raisedView, size, Nat.zero_add, Nat.mul_one] using perfectAVL_size c none none
  | node key rank l r il ir =>
      simp only [raisedView, size]
      grind only

theorem targetUpProfile_positive (t : Tree) (c : Nat) :
    targetUpProfile t (c+1) 0 = 2^c*(size (structuralBase t)+1) := by
  have shape := truncate_raisedView_shape (structuralBase t) c
  have eq := shape.size_eq
  have a := raisedView_slots (structuralBase t) (c+1)
  have b := raisedView_slots (structuralBase t) c
  unfold targetUpProfile upLength
  simp only [cut]
  rw [Nat.pow_succ] at a
  have aa : size (raisedView (c+1) (structuralBase t))+1 =
      2*(2^c*(size (structuralBase t)+1)) := by grind only
  omega

theorem targetUpProfile_cut_positive (t : Tree) (c k : Nat) (hk : k ≤ c) :
    targetUpProfile t c k = targetUpProfile t (c-k) 0 := by
  have s := cut_raisedView_shape (structuralBase t) (c-k) k
  have e : c-k+k = c := by omega
  rw [e] at s
  simpa only [targetUpProfile, cut] using s.up_eq

theorem targetUpProfile_cut_negative (t : Tree) (c k : Nat) (hk : c ≤ k) :
    targetUpProfile t c k = targetUpProfile t 0 (k-c) := by
  have s := (cut_raisedView_shape (structuralBase t) 0 c).cut_shape (k-c)
  simp only [Nat.zero_add, raisedView_zero] at s
  have e : k-c+c = k := by omega
  rw [← cut_add, e] at s
  simpa only [targetUpProfile, raisedView_zero] using s.up_eq

theorem target_joint_finite_determination {t u : Tree}
    (ht : RankWAVL t) (hu : RankWAVL u) (h : Nat)
    (lt : level t ≤ h) (lu : level u ≤ h)
    (slots : size (structuralBase t) = size (structuralBase u))
    (positive : ∀ c, c ≤ h+1 → targetEnergyProfile t c 0 = targetEnergyProfile u c 0)
    (negative : ∀ k, k ≤ h → targetEnergyProfile t 0 k = targetEnergyProfile u 0 k)
    (upward : ∀ k, k ≤ h → targetUpProfile t 0 k = targetUpProfile u 0 k) :
    targetDownProfile t = targetDownProfile u ∧ targetUpProfile t = targetUpProfile u := by
  have eq := targetEnergyProfile_finite_determination ht hu h lt lu positive negative
  have uneg : ∀ k, targetUpProfile t 0 k = targetUpProfile u 0 k := by
    intro k
    by_cases small : k ≤ h
    · exact upward k small
    · have a : cut k (structuralBase t) = .nil :=
        level_zero_nil (by rw [cut_level, structuralBase_level]; omega)
      have b : cut k (structuralBase u) = .nil :=
        level_zero_nil (by rw [cut_level, structuralBase_level]; omega)
      simp only [targetUpProfile, raisedView_zero, a, b]
  have upos : ∀ c, targetUpProfile t c 0 = targetUpProfile u c 0 := by
    intro c
    cases c with
    | zero => exact uneg 0
    | succ c => rw [targetUpProfile_positive, targetUpProfile_positive, slots]
  have ueq : targetUpProfile t = targetUpProfile u := by
    funext c k
    by_cases hk : k ≤ c
    · rw [targetUpProfile_cut_positive t c k hk, targetUpProfile_cut_positive u c k hk]
      exact upos _
    · have hk' : c ≤ k := by omega
      rw [targetUpProfile_cut_negative t c k hk', targetUpProfile_cut_negative u c k hk']
      exact uneg _
  refine ⟨?_, ueq⟩
  funext c k
  have ee := congrFun (congrFun eq c) k
  have uu := congrFun (congrFun ueq c) k
  rw [target_profile_components, target_profile_components] at ee
  omega

def joinTargetUpProfile (rank hl hr : Nat) (l r : Nat → Nat → Nat)
    (c k : Nat) : Nat :=
  if rank+c+1 ≤ k then 0 else if rank+c+1 = k+1 then 1 else
    if hl+2 = rank+1 ∧ hr+2 = rank+1 then l (c+1) k + r c k else l c k + r c k

def joinTargetDownProfile (rank hl hr : Nat)
    (dl dr ul ur : Nat → Nat → Nat) (c k : Nat) : Nat :=
  joinTargetEnergyProfile rank hl hr (fun a b => dl a b + ul a b)
    (fun a b => dr a b + ur a b) c k -
      joinTargetUpProfile rank hl hr ul ur c k

private theorem up_level_one {t : Tree} (hv : RankAVL t) (hh : level t = 1) :
    upLength t = 1 := by
  cases hv with
  | nil => simp [level] at hh
  | @node key rank l r hl hr el er one =>
      have rr : rank = 0 := by simp only [level] at hh; omega
      subst rank
      have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
      have ss : r = .nil := level_zero_nil (by unfold edge at er; omega)
      subst l; subst r; rfl

private theorem cut_up_node {key : Rat} {rank : Nat} {l r : Tree}
    (hv : RankAVL (.node key rank l r)) (k : Nat) :
    upLength (cut k (.node key rank l r)) =
      if rank+1 ≤ k then 0 else if rank+1 = k+1 then 1 else
        upLength (cut k l) + upLength (cut k r) := by
  have valid := cut_rankAVL k hv
  have lev := cut_level k (.node key rank l r)
  change level (cut k (.node key rank l r)) = rank+1-k at lev
  by_cases zero : rank+1 ≤ k
  · rw [ite_eq_left zero]
    have hh := level_zero_nil (show level (cut k (.node key rank l r)) = 0 by omega)
    rw [hh]; rfl
  · rw [ite_eq_right zero]
    by_cases one : rank+1 = k+1
    · rw [ite_eq_left one]
      exact up_level_one valid (by omega)
    · rw [ite_eq_right one, cut_node k rank key l r (by omega)]
      exact upLength_node_pos (by omega)

theorem targetUpProfile_node {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) :
    targetUpProfile (.node key rank l r) =
      joinTargetUpProfile rank (level l) (level r) (targetUpProfile l) (targetUpProfile r) := by
  funext c k
  have hv := raisedView_rankAVL (structuralBase_rankAVL ht) c
  by_cases hc : is22 (.node key rank l r)
  · have vb : RankAVL (.node key (rank+c)
        (raisedView c (lift freshAux none none (structuralBase l)))
        (raisedView c (structuralBase r))) := by
      simpa only [structuralBase, ite_eq_left hc, raisedView] using hv
    have eq := cut_up_node vb k
    have shape := (raisedView_lift_shape (structuralBase l) c freshAux none none).cut_shape k
    have up := shape.up_eq
    change upLength (cut k (raisedView c (lift freshAux none none (structuralBase l)))) =
      targetUpProfile l (c+1) k at up
    have coords : level l+2 = rank+1 ∧ level r+2 = rank+1 := hc
    simp only [targetUpProfile, structuralBase, ite_eq_left hc, raisedView]
    rw [eq]
    simp only [joinTargetUpProfile, ite_eq_left coords, up]
    rfl
  · have vb : RankAVL (.node key (rank+c)
        (raisedView c (structuralBase l)) (raisedView c (structuralBase r))) := by
      simpa only [structuralBase, ite_eq_right hc, raisedView] using hv
    have eq := cut_up_node vb k
    have coords : ¬ (level l+2 = rank+1 ∧ level r+2 = rank+1) := hc
    simp only [targetUpProfile, structuralBase, ite_eq_right hc, raisedView]
    rw [eq]
    simp only [joinTargetUpProfile, ite_eq_right coords]
    rfl

theorem targetDownProfile_node {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) :
    targetDownProfile (.node key rank l r) =
      joinTargetDownProfile rank (level l) (level r)
        (targetDownProfile l) (targetDownProfile r) (targetUpProfile l) (targetUpProfile r) := by
  funext c k
  have he := congrFun (congrFun (targetEnergyProfile_node ht) c) k
  have hu := congrFun (congrFun (targetUpProfile_node ht) c) k
  have el : targetEnergyProfile l = fun a b => targetDownProfile l a b + targetUpProfile l a b := rfl
  have er : targetEnergyProfile r = fun a b => targetDownProfile r a b + targetUpProfile r a b := rfl
  rw [el, er, target_profile_components] at he
  unfold joinTargetDownProfile
  omega

def joinBaseSize (rank hl hr bl br : Nat) : Nat :=
  if hl+2 = rank+1 ∧ hr+2 = rank+1 then 2*bl+br+2 else bl+br+1

theorem structuralBase_size_node (key : Rat) (rank : Nat) (l r : Tree) :
    size (structuralBase (.node key rank l r)) =
      joinBaseSize rank (level l) (level r) (size (structuralBase l)) (size (structuralBase r)) := by
  by_cases hc : is22 (.node key rank l r)
  · simp only [structuralBase, ite_eq_left hc, size, size_lift]
    have coords : level l+2 = rank+1 ∧ level r+2 = rank+1 := hc
    simp only [joinBaseSize, ite_eq_left coords]
    omega
  · simp only [structuralBase, ite_eq_right hc, size]
    have coords : ¬ (level l+2 = rank+1 ∧ level r+2 = rank+1) := hc
    simp only [joinBaseSize, ite_eq_right coords]

def TargetJointState (n h b : Nat) (d u : Nat → Nat → Nat) : Prop :=
  ∃ t, RankWAVL t ∧ size t = n ∧ level t = h ∧ size (structuralBase t) = b ∧
    targetDownProfile t = d ∧ targetUpProfile t = u

theorem target_joint_energy_projection {n h : Nat} {q : Nat → Nat → Nat} :
    TargetEnergyProfileState n h q ↔
      ∃ b d u, TargetJointState n h b d u ∧ q = fun c k => d c k + u c k := by
  constructor
  · rintro ⟨t, ht, hn, hh, eq⟩
    exact ⟨size (structuralBase t), targetDownProfile t, targetUpProfile t,
      ⟨t, ht, hn, hh, rfl, rfl, rfl⟩, eq.symm⟩
  · rintro ⟨b, d, u, ⟨t, ht, hn, hh, hb, hd, hu⟩, eq⟩
    refine ⟨t, ht, hn, hh, ?_⟩
    rw [eq, ← hd, ← hu]; rfl

theorem target_joint_state_join {nl nr hl hr bl br rank : Nat}
    {dl dr ul ur : Nat → Nat → Nat}
    (sl : TargetJointState nl hl bl dl ul) (sr : TargetJointState nr hr br dr ur)
    (el : hl+1 = rank+1 ∨ hl+2 = rank+1)
    (er : hr+1 = rank+1 ∨ hr+2 = rank+1)
    (guard : hl = 0 → hr = 0 → rank = 0) :
    TargetJointState (nl+nr+1) (rank+1) (joinBaseSize rank hl hr bl br)
      (joinTargetDownProfile rank hl hr dl dr ul ur)
      (joinTargetUpProfile rank hl hr ul ur) := by
  obtain ⟨l, hvl, hnl, hhl, hbl, hdl, hul⟩ := sl
  obtain ⟨r, hvr, hnr, hhr, hbr, hdr, hur⟩ := sr
  have valid : RankWAVL (.node 0 rank l r) := .node hvl hvr
    (by unfold edge; rwa [hhl]) (by unfold edge; rwa [hhr])
    (by intro ll rr; apply guard <;> simp_all only [level])
  refine ⟨.node 0 rank l r, valid, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [size]; omega
  · rw [structuralBase_size_node, hhl, hhr, hbl, hbr]
  · rw [targetDownProfile_node valid, hhl, hhr, hdl, hdr, hul, hur]
  · rw [targetUpProfile_node valid, hhl, hhr, hul, hur]

theorem target_joint_state_decompose {n rank b : Nat} {d u : Nat → Nat → Nat}
    (hs : TargetJointState (n+1) (rank+1) b d u) :
    ∃ nl nr hl hr bl br dl dr ul ur,
      nl+nr = n ∧
      (hl+1 = rank+1 ∨ hl+2 = rank+1) ∧
      (hr+1 = rank+1 ∨ hr+2 = rank+1) ∧
      (hl = 0 → hr = 0 → rank = 0) ∧
      TargetJointState nl hl bl dl ul ∧ TargetJointState nr hr br dr ur ∧
      b = joinBaseSize rank hl hr bl br ∧
      d = joinTargetDownProfile rank hl hr dl dr ul ur ∧
      u = joinTargetUpProfile rank hl hr ul ur := by
  obtain ⟨t, ht, hn, hh, hb, hd, hu⟩ := hs
  cases ht with
  | nil => simp [size] at hn
  | @node key r l s hl hs el er guard =>
      have rr : r = rank := by simp only [level] at hh; omega
      subst r
      refine ⟨size l, size s, level l, level s, size (structuralBase l), size (structuralBase s),
        targetDownProfile l, targetDownProfile s, targetUpProfile l, targetUpProfile s,
        ?_, el, er, ?_, ⟨l, hl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨s, hs, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
      · simp only [size] at hn; omega
      · intro a b; exact guard (level_zero_nil a) (level_zero_nil b)
      · rw [← hb]; exact structuralBase_size_node ..
      · rw [← hd]; exact targetDownProfile_node (.node hl hs el er guard)
      · rw [← hu]; exact targetUpProfile_node (.node hl hs el er guard)

theorem LeftLiftConstruction.joint_profile_eq {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (c k : Nat) :
    size (structuralBase target) = size base ∧
      targetDownProfile target c k = downLength (cut k (raisedView c base)) ∧
      targetUpProfile target c k = upLength (cut k (raisedView c base)) :=
  ⟨hc.base_shape.size_eq,
    ((hc.base_shape.raised_shape c).cut_shape k).down_eq _ (Nat.le_refl _),
    ((hc.base_shape.raised_shape c).cut_shape k).up_eq⟩

theorem TargetJointState.actual_program {n h b : Nat} {d u : Nat → Nat → Nat}
    (hs : TargetJointState n h b d u) :
    ∃ t ops ev base costs states,
      WAVL t ∧ size t = n ∧ level t = h ∧ size base = b ∧
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      downLength base = d 0 0 ∧ upLength base = u 0 0 := by
  obtain ⟨v, hv, hn, hh, hb, hd, hu⟩ := hs
  let t := orderedCopy v none none
  have shape : RankShape v t := orderedCopy_shape ..
  have valid : WAVL t := ⟨shape.rankWAVL hv,
    orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length valid
  have baseshape := (shape.structuralBase_shape).trans hc.base_shape
  refine ⟨t, ops, ev, base, costs, states, valid, ?_, ?_, ?_, hc, hw, ?_, ?_⟩
  · rw [← shape.size_eq]; exact hn
  · rw [← shape.level_eq]; exact hh
  · rw [← baseshape.size_eq]; exact hb
  · have eq : downLength (structuralBase v) = d 0 0 := by
      simpa only [targetDownProfile, cut, raisedView_zero] using congrFun (congrFun hd 0) 0
    exact (baseshape.down_eq _ (Nat.le_refl _)).symm.trans eq
  · have eq : upLength (structuralBase v) = u 0 0 := by
      simpa only [targetUpProfile, cut, raisedView_zero] using congrFun (congrFun hu 0) 0
    exact baseshape.up_eq.symm.trans eq

end WAVLTree
