import WAVLTree.EnergyProfileRecurrence

namespace WAVLTree

theorem RankShape.cut_shape {t u : Tree} (hs : RankShape t u) (k : Nat) :
    RankShape (cut k t) (cut k u) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact ih.truncate_shape

/-! Key-insensitive view of c inherited lifts. Actual ordered program trees
are retained in the existing LeftLiftConstruction certificate. -/
def raisedView (c : Nat) : Tree → Tree
  | .nil => perfectAVL c none none
  | .node key rank l r => .node key (rank + c) (raisedView c l) (raisedView c r)

theorem raisedView_zero (t : Tree) : raisedView 0 t = t := by
  induction t with
  | nil => rfl
  | node key rank l r il ir => simp only [raisedView, Nat.add_zero, il, ir]

theorem raisedView_level (c : Nat) (t : Tree) : level (raisedView c t) = level t + c := by
  cases t with
  | nil => simpa only [raisedView, level, Nat.zero_add] using perfectAVL_level c none none
  | node => simp only [raisedView, level]; omega

theorem RankShape.raised_shape {t u : Tree} (hs : RankShape t u) (c : Nat) :
    RankShape (raisedView c t) (raisedView c u) := by
  induction hs with
  | nil => exact .refl _
  | node sl sr il ir => exact .node il ir

theorem raisedView_lift_shape (t : Tree) (c : Nat)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    RankShape (raisedView c (lift aux lo hi t)) (raisedView (c + 1) t) := by
  induction t generalizing lo hi with
  | nil =>
      simp only [lift, raisedView, Nat.zero_add, perfectAVL]
      exact .node (perfectAVL_shape ..) (perfectAVL_shape ..)
  | node key rank l r il ir =>
      simp only [lift, raisedView, Nat.add_assoc]
      rw [Nat.add_comm 1 c]
      exact .node (il ..) (ir ..)

theorem raisedView_rankAVL {t : Tree} (ht : RankAVL t) (c : Nat) :
    RankAVL (raisedView c t) := by
  induction c generalizing t with
  | zero => rw [raisedView_zero]; exact ht
  | succ c ih =>
      have h := ih (rankAVL_lift_valid freshAux none none ht)
      exact (raisedView_lift_shape t c freshAux none none).rankAVL h

theorem cut_perfectAVL (h k : Nat) (lo hi : Option Rat) :
    cut k (perfectAVL h lo hi) = perfectAVL (h - k) lo hi := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cut, ih]
      cases e : h - k with
      | zero =>
          have z : h - (k + 1) = 0 := by omega
          rw [z]; rfl
      | succ a =>
          rw [perfectAVL_truncate]
          have z : h - (k + 1) = a := by omega
          rw [z]

def targetEnergyProfile (t : Tree) (c k : Nat) : Nat :=
  cutEnergyProfile (raisedView c (structuralBase t)) k

def joinTargetEnergyProfile (rank hl hr : Nat) (l r : Nat → Nat → Nat)
    (c k : Nat) : Nat :=
  if rank + c + 1 ≤ k then 0 else if rank + c + 1 = k + 1 then 2 else
    if hl + 2 = rank + 1 ∧ hr + 2 = rank + 1 then l (c + 1) k + r c k
    else l c k + r c k + if hl = rank ∧ hr = rank then l c (k + 1) else 0

theorem targetEnergyProfile_nil (c k : Nat) :
    targetEnergyProfile .nil c k = shiftBudget (c - k) := by
  simp only [targetEnergyProfile, structuralBase, raisedView, cutEnergyProfile,
    cut_perfectAVL, perfectAVL_energy]

theorem targetEnergyProfile_base (t : Tree) : targetEnergyProfile t 0 0 = baseEnergy t := by
  simp only [targetEnergyProfile, raisedView_zero, cutEnergyProfile, cut, baseEnergy]

theorem targetEnergyProfile_rank_bound {t : Tree} (ht : RankWAVL t) (c k : Nat) :
    targetEnergyProfile t c k ≤ shiftBudget (level t + c - k) := by
  have valid := cut_rankAVL k (raisedView_rankAVL (structuralBase_rankAVL ht) c)
  have lev : level (cut k (raisedView c (structuralBase t))) = level t + c - k := by
    rw [cut_level, raisedView_level, structuralBase_level]
  exact down_up_rank_budget _ _ valid (Nat.le_of_eq lev)

theorem targetEnergyProfile_signature_bound {t : Tree} (ht : RankWAVL t)
    (h : Nat) (hh : level t ≤ h) :
    (∀ c, c ≤ h + 1 → targetEnergyProfile t c 0 ≤ shiftBudget (2 * h + 1)) ∧
    (∀ k, k ≤ h → targetEnergyProfile t 0 k ≤ shiftBudget (2 * h + 1)) := by
  constructor
  · intro c hc
    exact Nat.le_trans (targetEnergyProfile_rank_bound ht c 0)
      (shiftBudget_mono (by omega))
  · intro k hk
    exact Nat.le_trans (targetEnergyProfile_rank_bound ht 0 k)
      (shiftBudget_mono (by omega))

theorem truncate_raisedView_shape (t : Tree) (c : Nat) :
    RankShape (truncate (raisedView (c + 1) t)) (raisedView c t) := by
  induction t with
  | nil =>
      simp only [raisedView, perfectAVL_truncate]
      exact .refl _
  | node key rank l r il ir =>
      simp only [raisedView]
      rw [truncate_node_pos (by omega)]
      have e : rank + (c + 1) - 1 = rank + c := by omega
      rw [e]; exact .node il ir

theorem cut_raisedView_shape (t : Tree) (c k : Nat) :
    RankShape (cut k (raisedView (c + k) t)) (raisedView c t) := by
  induction k generalizing c with
  | zero => simp only [Nat.add_zero, cut]; exact .refl _
  | succ k ih =>
      have a := (ih (c + 1)).truncate_shape
      have e : c + 1 + k = c + (k + 1) := by omega
      rw [e] at a
      exact a.trans (truncate_raisedView_shape t c)

theorem targetEnergyProfile_cut_positive (t : Tree) (c k : Nat) (hk : k ≤ c) :
    targetEnergyProfile t c k = targetEnergyProfile t (c - k) 0 := by
  have e : c - k + k = c := by omega
  have s := cut_raisedView_shape (structuralBase t) (c - k) k
  rw [e] at s
  simpa only [targetEnergyProfile, cutEnergyProfile, cut] using s.shiftEnergy_eq

theorem cut_add (a b : Nat) (t : Tree) : cut (a + b) t = cut a (cut b t) := by
  induction a with
  | zero => simp only [Nat.zero_add, cut]
  | succ a ih =>
      have e : a + 1 + b = a + b + 1 := by omega
      rw [e, cut, ih]; rfl

theorem targetEnergyProfile_cut_negative (t : Tree) (c k : Nat) (hk : c ≤ k) :
    targetEnergyProfile t c k = targetEnergyProfile t 0 (k - c) := by
  have s := (cut_raisedView_shape (structuralBase t) 0 c).cut_shape (k - c)
  simp only [Nat.zero_add, raisedView_zero] at s
  have e : k - c + c = k := by omega
  rw [← cut_add, e] at s
  simpa only [targetEnergyProfile, cutEnergyProfile, raisedView_zero] using s.shiftEnergy_eq

theorem targetEnergyProfile_node {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) :
    targetEnergyProfile (.node key rank l r) =
      joinTargetEnergyProfile rank (level l) (level r) (targetEnergyProfile l)
        (targetEnergyProfile r) := by
  funext c k
  cases ht with
  | node hl hr el er guard =>
      have hv := raisedView_rankAVL (structuralBase_rankAVL
        (RankWAVL.node (k := key) hl hr el er guard)) c
      by_cases hc : is22 (.node key rank l r)
      · have vb : RankAVL (.node key (rank + c)
            (raisedView c (lift freshAux none none (structuralBase l)))
            (raisedView c (structuralBase r))) := by
          simpa only [structuralBase, ite_eq_left hc, raisedView] using hv
        have eq := congrFun (cutEnergyProfile_node vb) k
        have nc : ¬ (level (raisedView c (lift freshAux none none (structuralBase l))) =
            rank + c ∧ level (raisedView c (structuralBase r)) = rank + c) := by
          rw [raisedView_level, raisedView_level, lift_level,
            structuralBase_level, structuralBase_level]
          have a := hc.2; omega
        have shape := (raisedView_lift_shape (structuralBase l) c freshAux none none).cut_shape k
        have energy := shape.shiftEnergy_eq
        change cutEnergyProfile (raisedView c (lift freshAux none none (structuralBase l))) k =
          targetEnergyProfile l (c + 1) k at energy
        have coords : level l + 2 = rank + 1 ∧ level r + 2 = rank + 1 := hc
        simp only [targetEnergyProfile, structuralBase, raisedView, ite_eq_left hc]
        rw [eq]
        simp only [joinCutEnergyProfile, decide_eq_false nc, Bool.false_eq_true, ite_false,
          Nat.add_zero, energy, joinTargetEnergyProfile, ite_eq_left coords]
        rfl
      · have vb : RankAVL (.node key (rank + c)
            (raisedView c (structuralBase l)) (raisedView c (structuralBase r))) := by
          simpa only [structuralBase, ite_eq_right hc, raisedView] using hv
        have eq := congrFun (cutEnergyProfile_node vb) k
        have iff : (level (raisedView c (structuralBase l)) = rank + c ∧
            level (raisedView c (structuralBase r)) = rank + c) ↔
            (level l = rank ∧ level r = rank) := by
          rw [raisedView_level, raisedView_level, structuralBase_level, structuralBase_level]
          omega
        have coords : ¬ (level l + 2 = rank + 1 ∧ level r + 2 = rank + 1) := hc
        simp only [targetEnergyProfile, structuralBase, raisedView, ite_eq_right hc]
        rw [eq]
        simp only [joinCutEnergyProfile, iff, decide_eq_true_eq,
          joinTargetEnergyProfile, ite_eq_right coords]
        rfl

/-! Positive inherited-lift layers have an exact Pell tail after the target
level. No asymptotic or constant-factor envelope is used in this identity. -/
theorem targetEnergyProfile_pell_tail {t : Tree} (ht : RankWAVL t) (c : Nat)
    (hc : level t ≤ c) :
    targetEnergyProfile t (c + 2) 0 =
      2 * targetEnergyProfile t (c + 1) 0 + targetEnergyProfile t c 0 := by
  induction ht generalizing c with
  | nil => simp only [targetEnergyProfile_nil, Nat.sub_zero, shiftBudget]
  | @node key rank l r hl hr el er guard il ir =>
      have ll : level l ≤ rank := by unfold edge at el; omega
      have rr : level r ≤ rank := by unfold edge at er; omega
      have cp : 1 ≤ c := by change rank + 1 ≤ c at hc; omega
      have lc : level l ≤ c := by change rank + 1 ≤ c at hc; omega
      have rc : level r ≤ c := by change rank + 1 ≤ c at hc; omega
      have lc' : level l ≤ c - 1 := by change rank + 1 ≤ c at hc; omega
      have a := il c lc
      have b := ir c rc
      have a' := il (c + 1) (by omega)
      have a'' := il (c - 1) lc'
      have hvalid : RankWAVL (.node key rank l r) := .node hl hr el er guard
      have ht0 := congrFun (congrFun (targetEnergyProfile_node hvalid) c) 0
      have ht1 := congrFun (congrFun (targetEnergyProfile_node hvalid) (c + 1)) 0
      have ht2 := congrFun (congrFun (targetEnergyProfile_node hvalid) (c + 2)) 0
      have g0 : ¬ rank + c + 1 ≤ 0 := by omega
      have g1 : ¬ rank + (c + 1) + 1 ≤ 0 := by omega
      have g2 : ¬ rank + (c + 2) + 1 ≤ 0 := by omega
      have f0 : ¬ rank + c + 1 = 0 + 1 := by omega
      have f1 : ¬ rank + (c + 1) + 1 = 0 + 1 := by omega
      have f2 : ¬ rank + (c + 2) + 1 = 0 + 1 := by omega
      simp only [joinTargetEnergyProfile, ite_eq_right g0, ite_eq_right g1,
        ite_eq_right g2, ite_eq_right f0, ite_eq_right f1, ite_eq_right f2] at ht0 ht1 ht2
      rw [ht0, ht1, ht2]
      by_cases two : level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
      · simp only [ite_eq_left two]
        simp only [Nat.add_assoc, Nat.reduceAdd] at a' ⊢
        omega
      · simp only [ite_eq_right two]
        by_cases one : level l = rank ∧ level r = rank
        · simp only [ite_eq_left one, Nat.zero_add]
          rw [targetEnergyProfile_cut_positive l (c + 2) 1 (by omega),
            targetEnergyProfile_cut_positive l (c + 1) 1 (by omega),
            targetEnergyProfile_cut_positive l c 1 cp]
          have d0 : c - 1 + 1 = c := by omega
          have d1 : c - 1 + 2 = c + 1 := by omega
          have d2 : c + 2 - 1 = c + 1 := by omega
          have d3 : c + 1 - 1 = c := by omega
          rw [d0, d1] at a''
          rw [d2, d3]; omega
        · simp only [ite_eq_right one, Nat.add_zero]; omega

theorem targetEnergyProfile_finite_determination {t u : Tree}
    (ht : RankWAVL t) (hu : RankWAVL u) (h : Nat)
    (lt : level t ≤ h) (lu : level u ≤ h)
    (positive : ∀ c, c ≤ h + 1 → targetEnergyProfile t c 0 = targetEnergyProfile u c 0)
    (negative : ∀ k, k ≤ h → targetEnergyProfile t 0 k = targetEnergyProfile u 0 k) :
    targetEnergyProfile t = targetEnergyProfile u := by
  have pos : ∀ c, targetEnergyProfile t c 0 = targetEnergyProfile u c 0 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        by_cases small : c ≤ h + 1
        · exact positive c small
        · cases c with
          | zero => omega
          | succ c =>
              cases c with
              | zero => omega
              | succ c =>
                  have a := ih c (by omega)
                  have b := ih (c + 1) (by omega)
                  rw [targetEnergyProfile_pell_tail ht c (by omega),
                    targetEnergyProfile_pell_tail hu c (by omega), a, b]
  have neg : ∀ k, targetEnergyProfile t 0 k = targetEnergyProfile u 0 k := by
    intro k
    by_cases small : k ≤ h
    · exact negative k small
    · have a := cutEnergyProfile_zero (structuralBase_rankAVL ht)
        (show level (structuralBase t) ≤ k by rw [structuralBase_level]; omega)
      have b := cutEnergyProfile_zero (structuralBase_rankAVL hu)
        (show level (structuralBase u) ≤ k by rw [structuralBase_level]; omega)
      simp only [targetEnergyProfile, raisedView_zero]
      rw [a, b]
  funext c k
  by_cases le : k ≤ c
  · rw [targetEnergyProfile_cut_positive t c k le,
      targetEnergyProfile_cut_positive u c k le]
    exact pos _
  · have le' : c ≤ k := by omega
    rw [targetEnergyProfile_cut_negative t c k le',
      targetEnergyProfile_cut_negative u c k le']
    exact neg _

theorem targetEnergyProfile_finite_dominance {t u : Tree}
    (ht : RankWAVL t) (hu : RankWAVL u) (h : Nat)
    (lt : level t ≤ h) (lu : level u ≤ h)
    (positive : ∀ c, c ≤ h + 1 → targetEnergyProfile t c 0 ≤ targetEnergyProfile u c 0)
    (negative : ∀ k, k ≤ h → targetEnergyProfile t 0 k ≤ targetEnergyProfile u 0 k) :
    ∀ c k, targetEnergyProfile t c k ≤ targetEnergyProfile u c k := by
  have pos : ∀ c, targetEnergyProfile t c 0 ≤ targetEnergyProfile u c 0 := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
        by_cases small : c ≤ h + 1
        · exact positive c small
        · cases c with
          | zero => omega
          | succ c =>
              cases c with
              | zero => omega
              | succ c =>
                  have a := ih c (by omega)
                  have b := ih (c + 1) (by omega)
                  rw [targetEnergyProfile_pell_tail ht c (by omega),
                    targetEnergyProfile_pell_tail hu c (by omega)]
                  omega
  have neg : ∀ k, targetEnergyProfile t 0 k ≤ targetEnergyProfile u 0 k := by
    intro k
    by_cases small : k ≤ h
    · exact negative k small
    · have a := cutEnergyProfile_zero (structuralBase_rankAVL ht)
        (show level (structuralBase t) ≤ k by rw [structuralBase_level]; omega)
      have b := cutEnergyProfile_zero (structuralBase_rankAVL hu)
        (show level (structuralBase u) ≤ k by rw [structuralBase_level]; omega)
      simp only [targetEnergyProfile, raisedView_zero]
      rw [a, b]
      exact Nat.le_refl _
  intro c k
  by_cases le : k ≤ c
  · rw [targetEnergyProfile_cut_positive t c k le,
      targetEnergyProfile_cut_positive u c k le]
    exact pos _
  · have le' : c ≤ k := by omega
    rw [targetEnergyProfile_cut_negative t c k le',
      targetEnergyProfile_cut_negative u c k le']
    exact neg _

theorem joinTargetEnergyProfile_mono (rank hl hr : Nat)
    {l r l' r' : Nat → Nat → Nat}
    (ll : ∀ c k, l c k ≤ l' c k) (rr : ∀ c k, r c k ≤ r' c k) (c k : Nat) :
    joinTargetEnergyProfile rank hl hr l r c k ≤
      joinTargetEnergyProfile rank hl hr l' r' c k := by
  unfold joinTargetEnergyProfile
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.add_le_add (ll _ _) (rr _ _)
      · split
        · exact Nat.add_le_add (Nat.add_le_add (ll _ _) (rr _ _)) (ll _ _)
        · exact Nat.add_le_add (Nat.add_le_add (ll _ _) (rr _ _)) (Nat.le_refl _)

def TargetEnergyProfileState (n h : Nat) (q : Nat → Nat → Nat) : Prop :=
  ∃ t, RankWAVL t ∧ size t = n ∧ level t = h ∧ targetEnergyProfile t = q

theorem target_profile_state_nil {q : Nat → Nat → Nat} :
    TargetEnergyProfileState 0 0 q ↔ q = fun c k => shiftBudget (c - k) := by
  constructor
  · rintro ⟨t, ht, hn, hh, eq⟩
    have nil : t = .nil := level_zero_nil hh
    subst t; rw [← eq]
    funext c k; exact targetEnergyProfile_nil c k
  · intro eq; subst q
    refine ⟨.nil, .nil, rfl, rfl, ?_⟩
    funext c k; exact targetEnergyProfile_nil c k

theorem target_profile_state_node (n rank : Nat) (q : Nat → Nat → Nat) :
    TargetEnergyProfileState (n + 1) (rank + 1) q ↔
      ∃ nl nr hl hr ql qr,
        nl + nr = n ∧
        (hl + 1 = rank + 1 ∨ hl + 2 = rank + 1) ∧
        (hr + 1 = rank + 1 ∨ hr + 2 = rank + 1) ∧
        (hl = 0 → hr = 0 → rank = 0) ∧
        TargetEnergyProfileState nl hl ql ∧ TargetEnergyProfileState nr hr qr ∧
        q = joinTargetEnergyProfile rank hl hr ql qr := by
  constructor
  · rintro ⟨t, ht, hn, hh, eq⟩
    cases ht with
    | nil => simp [size] at hn
    | @node key r l u hl hu el eu guard =>
        have rr : r = rank := by simp only [level] at hh; omega
        subst r
        refine ⟨size l, size u, level l, level u, targetEnergyProfile l, targetEnergyProfile u,
          ?_, el, eu, ?_, ⟨l, hl, rfl, rfl, rfl⟩, ⟨u, hu, rfl, rfl, rfl⟩, ?_⟩
        · simp only [size] at hn; omega
        · intro ll rr; exact guard (level_zero_nil ll) (level_zero_nil rr)
        · rw [← eq]; exact targetEnergyProfile_node (.node hl hu el eu guard)
  · rintro ⟨nl, nr, hl, hr, ql, qr, hn, el, er, guard,
        ⟨l, hvl, hnl, hhl, eql⟩, ⟨r, hvr, hnr, hhr, eqr⟩, eq⟩
    have valid : RankWAVL (.node 0 rank l r) := .node hvl hvr
      (by unfold edge; rw [hhl]; exact el)
      (by unfold edge; rw [hhr]; exact er)
      (by
        intro ll rr
        apply guard
        · rw [← hhl, ll]; rfl
        · rw [← hhr, rr]; rfl)
    refine ⟨.node 0 rank l r, valid, ?_, rfl, ?_⟩
    · simp only [size]; omega
    · rw [targetEnergyProfile_node valid, eql, eqr, hhl, hhr, eq]

theorem TargetEnergyProfileState.actual_program {n h : Nat} {q : Nat → Nat → Nat}
    (hs : TargetEnergyProfileState n h q) :
    ∃ t ops ev base costs states,
      WAVL t ∧ size t = n ∧ level t = h ∧
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      shiftEnergy base = q 0 0 ∧ ops.length ≤ n + 4 * q 0 0 := by
  obtain ⟨u, hu, hn, hh, eq⟩ := hs
  let t := orderedCopy u none none
  have shape : RankShape u t := orderedCopy_shape ..
  have valid : WAVL t := ⟨shape.rankWAVL hu,
    orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length valid
  have ben : shiftEnergy base = q 0 0 := by
    have es := hc.base_shape.shiftEnergy_eq
    have en := shape.baseEnergy_eq
    have qq : baseEnergy u = q 0 0 := by rw [← eq, targetEnergyProfile_base]
    unfold baseEnergy at en qq
    omega
  refine ⟨t, ops, ev, base, costs, states, valid, by rw [← shape.size_eq]; exact hn,
    by rw [← shape.level_eq]; exact hh, hc, hw, ben, ?_⟩
  have bound := hc.baseEnergy_bound valid.1
  rw [ben, ← shape.size_eq, hn] at bound
  exact bound

theorem LeftLiftConstruction.targetEnergyProfile_eq {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (c k : Nat) :
    targetEnergyProfile target c k = cutEnergyProfile (raisedView c base) k :=
  ((hc.base_shape.raised_shape c).cut_shape k).shiftEnergy_eq

end WAVLTree
