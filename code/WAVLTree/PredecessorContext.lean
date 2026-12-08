import WAVLTree.PredecessorLocal

namespace WAVLTree

private theorem nonnil_of_level_pos {t : Tree} (h : 0 < level t) :
    t ≠ .nil := by
  intro heq
  subst t
  simp [level] at h

private theorem insert_stop_edges {rank : Nat} {l r : Tree}
    (hl : edge (rank + 1) l) (hr : edge (rank + 1) r) :
    insertBranch rank l r = .stop := by
  simp [insertBranch, hl, hr]

private theorem delete_stop_edges {rank : Nat} {l r : Tree}
    (hl : edge (rank + 1) l) (hr : edge (rank + 1) r)
    (hnonleaf : l ≠ .nil ∨ r ≠ .nil) :
    deleteBranch rank l r = .stop := by
  have hspecial : ¬(rank = 1 ∧ l = .nil ∧ r = .nil) := by
    intro h
    rcases h with ⟨_, heql, heqr⟩
    rcases hnonleaf with hnonleaf | hnonleaf <;> contradiction
  simp [deleteBranch, hspecial, hl, hr]

private theorem parent_valid {root : Rat} {rank : Nat} {l r : Tree}
    (hl : RankWAVL l) (hr : RankWAVL r)
    (hlo : Ordered none (some root) l)
    (hro : Ordered (some root) none r)
    (el : edge (rank + 1) l) (er : edge (rank + 1) r)
    (hnonleaf : l ≠ .nil ∨ r ≠ .nil) :
    WAVL (.node root rank l r) := by
  constructor
  · apply RankWAVL.node hl hr el er
    intro hleft hright
    rcases hnonleaf with h | h <;> contradiction
  · exact ⟨by simp [keyWithin], hlo, hro⟩

private theorem below_within {root key : Rat} (h : key < root) :
    keyWithin none (some root) key := by
  constructor
  · intro a ha; cases ha
  · intro b hb; cases hb; exact h

private theorem above_within {root key : Rat} (h : root < key) :
    keyWithin (some root) none key := by
  constructor
  · intro a ha; cases ha; exact h
  · intro b hb; cases hb

theorem context_left_stable {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {events : List Event}
    (hrun : StableValidRun n start ops finish events)
    (hbelow : ∀ op, op ∈ ops → opKey op < root)
    (hordered : Ordered none (some root) start)
    (hsibling : RankWAVL sibling)
    (hsiblingOrdered : Ordered (some root) none sibling)
    (hn : 0 < n)
    (hedge : ∀ c, level c = n → edge (rank + 1) c)
    (hsiblingEdge : edge (rank + 1) sibling) :
    ∃ parentEvents,
      StableValidRun (rank + 1) (.node root rank start sibling) ops
        (.node root rank finish sibling) parentEvents := by
  induction hrun with
  | @nil t hvalid hlevel =>
      refine ⟨[], StableValidRun.nil ?_ rfl⟩
      have hstartNonNil : t ≠ .nil :=
        nonnil_of_level_pos (by rw [hlevel]; exact hn)
      exact parent_valid hvalid.1 hsibling hordered hsiblingOrdered
        (hedge _ hlevel) hsiblingEdge (Or.inl hstartNonNil)
  | @cons start middle finish op ops ev more hstep hbeforeLevel hrest ih =>
      have hafterLevel := hrest.start
      have hbeforeNonNil : start ≠ .nil :=
        nonnil_of_level_pos (by rw [hbeforeLevel]; exact hn)
      have hafterNonNil : middle ≠ .nil :=
        nonnil_of_level_pos (by rw [hafterLevel]; exact hn)
      have hkey : opKey op < root := hbelow op (by simp)
      have hwithin : keyWithin none (some root) (opKey op) := by
        constructor
        · intro a ha
          cases ha
        · intro b hb
          cases hb
          exact hkey
      have hmiddleOrdered := hstep.step.ordered hordered hwithin
      have hbeforeValid : WAVL (.node root rank start sibling) :=
        parent_valid hstep.beforeValid.1 hsibling hordered hsiblingOrdered
          (hedge _ hbeforeLevel) hsiblingEdge (Or.inl hbeforeNonNil)
      have hmiddleValid : WAVL (.node root rank middle sibling) :=
        parent_valid hstep.afterValid.1 hsibling hmiddleOrdered hsiblingOrdered
          (hedge _ hafterLevel) hsiblingEdge (Or.inl hafterNonNil)
      have htailBelow : ∀ op', op' ∈ ops → opKey op' < root := by
        intro op' hmem
        exact hbelow op' (by simp [hmem])
      rcases ih htailBelow hmiddleOrdered with
        ⟨tailEvents, htailRun⟩
      cases hstep.step with
      | insert hchild =>
          have hbranch := insert_stop_edges
            (hedge _ hafterLevel) hsiblingEdge
          refine ⟨(ev ++ [.insertStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.insert
              (NoRotationInsert.leftStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun
      | delete hchild =>
          have hbranch := delete_stop_edges
            (hedge _ hafterLevel) hsiblingEdge (Or.inl hafterNonNil)
          refine ⟨(ev ++ [.deleteStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.delete
              (NoRotationDelete.leftStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun

theorem context_right_stable {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {events : List Event}
    (hrun : StableValidRun n start ops finish events)
    (habove : ∀ op, op ∈ ops → root < opKey op)
    (hordered : Ordered (some root) none start)
    (hsibling : RankWAVL sibling)
    (hsiblingOrdered : Ordered none (some root) sibling)
    (hn : 0 < n)
    (hedge : ∀ c, level c = n → edge (rank + 1) c)
    (hsiblingEdge : edge (rank + 1) sibling) :
    ∃ parentEvents,
      StableValidRun (rank + 1) (.node root rank sibling start) ops
        (.node root rank sibling finish) parentEvents := by
  induction hrun with
  | @nil t hvalid hlevel =>
      refine ⟨[], StableValidRun.nil ?_ rfl⟩
      have hstartNonNil : t ≠ .nil :=
        nonnil_of_level_pos (by rw [hlevel]; exact hn)
      exact parent_valid hsibling hvalid.1 hsiblingOrdered hordered
        hsiblingEdge (hedge _ hlevel) (Or.inr hstartNonNil)
  | @cons start middle finish op ops ev more hstep hbeforeLevel hrest ih =>
      have hafterLevel := hrest.start
      have hbeforeNonNil : start ≠ .nil :=
        nonnil_of_level_pos (by rw [hbeforeLevel]; exact hn)
      have hafterNonNil : middle ≠ .nil :=
        nonnil_of_level_pos (by rw [hafterLevel]; exact hn)
      have hkey : root < opKey op := habove op (by simp)
      have hwithin : keyWithin (some root) none (opKey op) := by
        constructor
        · intro a ha
          cases ha
          exact hkey
        · intro b hb
          cases hb
      have hmiddleOrdered := hstep.step.ordered hordered hwithin
      have hbeforeValid : WAVL (.node root rank sibling start) :=
        parent_valid hsibling hstep.beforeValid.1 hsiblingOrdered hordered
          hsiblingEdge (hedge _ hbeforeLevel) (Or.inr hbeforeNonNil)
      have hmiddleValid : WAVL (.node root rank sibling middle) :=
        parent_valid hsibling hstep.afterValid.1 hsiblingOrdered hmiddleOrdered
          hsiblingEdge (hedge _ hafterLevel) (Or.inr hafterNonNil)
      have htailAbove : ∀ op', op' ∈ ops → root < opKey op' := by
        intro op' hmem
        exact habove op' (by simp [hmem])
      rcases ih htailAbove hmiddleOrdered with
        ⟨tailEvents, htailRun⟩
      cases hstep.step with
      | insert hchild =>
          have hbranch := insert_stop_edges
            hsiblingEdge (hedge _ hafterLevel)
          refine ⟨(ev ++ [.insertStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.insert
              (NoRotationInsert.rightStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun
      | delete hchild =>
          have hbranch := delete_stop_edges
            hsiblingEdge (hedge _ hafterLevel) (Or.inr hafterNonNil)
          refine ⟨(ev ++ [.deleteStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.delete
              (NoRotationDelete.rightStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun

theorem At.root_non_nil {focus t : Tree} {path : List Side}
    (hat : At focus t path) (hfocus : focus ≠ .nil) : t ≠ .nil := by
  cases hat with
  | here => exact hfocus
  | left h => simp
  | right h => simp

theorem At.root_level_pos {focus t : Tree} {path : List Side}
    (hat : At focus t path) (hfocus : focus ≠ .nil) :
    0 < level t := by
  have hnonNil := hat.root_non_nil hfocus
  cases t with
  | nil => contradiction
  | node key rank l r => simp [level]

private theorem interval_left {lo hi : Option Rat} {root : Rat}
    (hroot : keyWithin lo hi root) : ValidInterval lo (some root) := by
  intro a b ha hb
  cases hb
  exact hroot.1 a ha

private theorem interval_right {lo hi : Option Rat} {root : Rat}
    (hroot : keyWithin lo hi root) : ValidInterval (some root) hi := by
  intro a b ha hb
  cases ha
  exact hroot.2 b hb

def PredecessorSpec (lo hi : Option Rat) (target : Tree) : Prop :=
  ∃ pred ops ev,
    WAVL pred ∧
    Ordered lo hi pred ∧
    level pred = level target ∧
    count22 pred + 1 = count22 target ∧
    StableValidRun (level target) pred ops target ev ∧
    OpsFrom pred ops

theorem ancestor22_left_unchanged {root : Rat} {rank : Nat}
    {l replacement r : Tree}
    (hlevel : level replacement = level l) :
    is22 (.node root rank replacement r) ↔
      is22 (.node root rank l r) := by
  simp [is22, hlevel]

theorem ancestor22_right_unchanged {root : Rat} {rank : Nat}
    {l r replacement : Tree}
    (hlevel : level replacement = level r) :
    is22 (.node root rank l replacement) ↔
      is22 (.node root rank l r) := by
  simp [is22, hlevel]

theorem local_predecessor_spec {key : Rat} {rank : Nat}
    {a b : Tree} {lo hi : Option Rat}
    (hQ : WAVL (.node key rank a b))
    (hordered : Ordered lo hi (.node key rank a b))
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) :
    PredecessorSpec lo hi (.node key rank a b) := by
  have haOrdered : Ordered lo (some key) a := hordered.2.1
  have haux : AuxGood freshAux lo (some key) a :=
    auxGood_freshAux haOrdered (interval_left hordered.1)
  rcases local_predecessor_trace hQ h22 ha haOrdered
      (interval_left hordered.1) with
    ⟨ops, ev, hrun, hops⟩
  refine ⟨.node key rank (lift freshAux lo (some key) a) b,
    ops, ev, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact local_predecessor_wavl hQ h22 ha haOrdered haux
  · exact ⟨hordered.1,
      ordered_lift_valid freshAux haOrdered haux,
      hordered.2.2⟩
  · exact local_predecessor_count22 ha h22
  · exact hrun
  · exact opsFrom_left_parent hops

theorem predecessor_left_context {root : Rat} {rank : Nat}
    {l r : Tree} {lo hi : Option Rat}
    (hparent : WAVL (.node root rank l r))
    (hordered : Ordered lo hi (.node root rank l r))
    (hpos : 0 < level l)
    (hchild : PredecessorSpec lo (some root) l) :
    PredecessorSpec lo hi (.node root rank l r) := by
  rcases hchild with
    ⟨childPred, ops, ev, hvalid, hchildOrdered, hlevel, hcount,
      hrun, hops⟩
  have hedges : edge (rank + 1) l ∧ edge (rank + 1) r := by
    cases hparent.1 with
    | node hl hr el er leaf => exact ⟨el, er⟩
  have hpredEdge : edge (rank + 1) childPred := by
    unfold edge at hedges ⊢
    rw [hlevel]
    exact hedges.1
  have hpredPos : 0 < level childPred := by omega
  have hpredNonNil := nonnil_of_level_pos hpredPos
  have hleftGlobal : Ordered none (some root) childPred :=
    ordered_remove_lower hchildOrdered
  have hrightGlobal : Ordered (some root) none r :=
    ordered_remove_upper hordered.2.2
  have hparentPred : WAVL (.node root rank childPred r) :=
    parent_valid hvalid.1 (wavl_right_valid hparent).1
      hleftGlobal hrightGlobal hpredEdge hedges.2
      (Or.inl hpredNonNil)
  have hbelow := opsFrom_below hops hleftGlobal
  have hchildEdge : ∀ c, level c = level l → edge (rank + 1) c := by
    intro c hc
    unfold edge at hedges ⊢
    rw [hc]
    exact hedges.1
  rcases context_left_stable hrun hbelow hleftGlobal
      (wavl_right_valid hparent).1 hrightGlobal hpos
      hchildEdge hedges.2 with ⟨parentEv, hparentRun⟩
  refine ⟨.node root rank childPred r, ops, parentEv,
    hparentPred, ?_, rfl, ?_, hparentRun, opsFrom_left_parent hops⟩
  · exact ⟨hordered.1, hchildOrdered, hordered.2.2⟩
  · change (if level childPred + 2 = rank + 1 ∧
      level r + 2 = rank + 1 then 1 else 0) +
      count22 childPred + count22 r + 1 =
      (if level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
        then 1 else 0) + count22 l + count22 r
    rw [hlevel]
    omega

theorem predecessor_right_context {root : Rat} {rank : Nat}
    {l r : Tree} {lo hi : Option Rat}
    (hparent : WAVL (.node root rank l r))
    (hordered : Ordered lo hi (.node root rank l r))
    (hpos : 0 < level r)
    (hchild : PredecessorSpec (some root) hi r) :
    PredecessorSpec lo hi (.node root rank l r) := by
  rcases hchild with
    ⟨childPred, ops, ev, hvalid, hchildOrdered, hlevel, hcount,
      hrun, hops⟩
  have hedges : edge (rank + 1) l ∧ edge (rank + 1) r := by
    cases hparent.1 with
    | node hl hr el er leaf => exact ⟨el, er⟩
  have hpredEdge : edge (rank + 1) childPred := by
    unfold edge at hedges ⊢
    rw [hlevel]
    exact hedges.2
  have hpredPos : 0 < level childPred := by omega
  have hpredNonNil := nonnil_of_level_pos hpredPos
  have hleftGlobal : Ordered none (some root) l :=
    ordered_remove_lower hordered.2.1
  have hrightGlobal : Ordered (some root) none childPred :=
    ordered_remove_upper hchildOrdered
  have hparentPred : WAVL (.node root rank l childPred) :=
    parent_valid (wavl_left_valid hparent).1 hvalid.1
      hleftGlobal hrightGlobal hedges.1 hpredEdge
      (Or.inr hpredNonNil)
  have habove := opsFrom_above hops hrightGlobal
  have hchildEdge : ∀ c, level c = level r → edge (rank + 1) c := by
    intro c hc
    unfold edge at hedges ⊢
    rw [hc]
    exact hedges.2
  rcases context_right_stable hrun habove hrightGlobal
      (wavl_left_valid hparent).1 hleftGlobal hpos
      hchildEdge hedges.1 with ⟨parentEv, hparentRun⟩
  refine ⟨.node root rank l childPred, ops, parentEv,
    hparentPred, ?_, rfl, ?_, hparentRun, opsFrom_right_parent hops⟩
  · exact ⟨hordered.1, hordered.2.1, hchildOrdered⟩
  · change (if level l + 2 = rank + 1 ∧
      level childPred + 2 = rank + 1 then 1 else 0) +
      count22 l + count22 childPred + 1 =
      (if level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
        then 1 else 0) + count22 l + count22 r
    rw [hlevel]
    omega

theorem predecessor_at {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {a b : Tree}
    (hat : At (.node key rank a b) t path)
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) :
    ∀ (lo hi : Option Rat), WAVL t → Ordered lo hi t →
      PredecessorSpec lo hi t := by
  induction hat with
  | here =>
      intro lo hi hQ hordered
      exact local_predecessor_spec hQ hordered h22 ha
  | @left root parentRank l r subpath hsub ih =>
      intro lo hi hparent hordered
      have hchild : PredecessorSpec lo (some root) l :=
        ih lo (some root) (wavl_left_valid hparent) hordered.2.1
      exact predecessor_left_context hparent hordered
        (hsub.root_level_pos (by simp)) hchild
  | @right root parentRank l r subpath hsub ih =>
      intro lo hi hparent hordered
      have hchild : PredecessorSpec (some root) hi r :=
        ih (some root) hi (wavl_right_valid hparent) hordered.2.2
      exact predecessor_right_context hparent hordered
        (hsub.root_level_pos (by simp)) hchild

end WAVLTree
