import WAVLTree.CountedRankShift

namespace WAVLTree.Flexible

set_option maxHeartbeats 0

def DownProgram (t : Tree) (cost : Nat) : Prop :=
  ∃ ops ev, ValidNoRotationRun t ops (truncate t) ev ∧
    OpsFrom t ops ∧
    ((t = .nil ∧ ops = []) ∨ Nonempty (DownBoundary t (truncate t) ops)) ∧
    ops.length = cost

theorem DownProgram.toSpec {t : Tree} {cost : Nat} (h : DownProgram t cost) :
    WAVLTree.DownSpec t := by
  obtain ⟨ops,ev,run,scope,boundary,len⟩ := h
  exact ⟨ops,ev,run,scope,boundary⟩

theorem old_down {t : Tree} (h : Counted.DownSpec t) : DownProgram t (downLength t) := h

theorem wavl_level_one_leaf {t : Tree}
    (ht : RankWAVL t) (hlevel : level t = 1) :
    ∃ key, t = .node key 0 .nil .nil := by
  cases t with
  | nil => simp [level] at hlevel
  | node key r l u =>
      have hr : r = 0 := by simpa [level] using hlevel
      subst r
      cases ht with
      | node hl hu el eu leaf =>
          have hll : level l = 0 := by
            unfold edge at el
            omega
          have hul : level u = 0 := by
            unfold edge at eu
            omega
          have heql := level_zero_nil hll
          have hequ := level_zero_nil hul
          subst l
          subst u
          exact ⟨key, rfl⟩

theorem insert_stop_of_edges {r : Nat} {l t : Tree}
    (hl : edge (r + 1) l) (ht : edge (r + 1) t) :
    insertBranch r l t = .stop := by
  simp [insertBranch, hl, ht]

theorem delete_stop_of_edges_nonleaf {r : Nat} {l t : Tree}
    (hl : edge (r + 1) l) (ht : edge (r + 1) t)
    (hnonleaf : l ≠ .nil ∨ t ≠ .nil) :
    deleteBranch r l t = .stop := by
  have hspecial : ¬ (r = 1 ∧ l = .nil ∧ t = .nil) := by
    intro h
    rcases h with ⟨_, hleft, hright⟩
    rcases hnonleaf with hnonleaf | hnonleaf <;> contradiction
  simp [deleteBranch, hspecial, hl, ht]

theorem wavl_parent {root : Rat} {rank : Nat} {l t : Tree}
    (hl : RankWAVL l) (ht : RankWAVL t)
    (hlo : Ordered none (some root) l)
    (hto : Ordered (some root) none t)
    (el : edge (rank + 1) l) (et : edge (rank + 1) t)
    (hnonleaf : l ≠ .nil ∨ t ≠ .nil) :
    WAVL (.node root rank l t) := by
  constructor
  · apply RankWAVL.node hl ht el et
    intro hleft hright
    rcases hnonleaf with h | h <;> contradiction
  · exact ⟨by simp [keyWithin], hlo, hto⟩

theorem keyWithin_below {root key : Rat} (h : key < root) :
    keyWithin none (some root) key := by
  constructor
  · intro a ha
    cases ha
  · intro b hb
    cases hb
    exact h

theorem keyWithin_above {root key : Rat} (h : root < key) :
    keyWithin (some root) none key := by
  constructor
  · intro a ha
    cases ha
    exact h
  · intro b hb
    cases hb

theorem lift_left_stop_stable {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {events : List Event}
    (hrun : StableValidRun n start ops finish events)
    (hbelow : ∀ op, op ∈ ops → opKey op < root)
    (hordered : Ordered none (some root) start)
    (hsibling : RankWAVL sibling)
    (hsiblingOrdered : Ordered (some root) none sibling)
    (hsiblingNonNil : sibling ≠ .nil)
    (hedge : ∀ c, level c = n → edge (rank + 1) c)
    (hsiblingEdge : edge (rank + 1) sibling) :
    ∃ parentEvents,
      StableValidRun (rank + 1) (.node root rank start sibling) ops
        (.node root rank finish sibling) parentEvents := by
  induction hrun with
  | nil hvalid hlevel =>
      refine ⟨[], StableValidRun.nil ?_ rfl⟩
      exact wavl_parent hvalid.1 hsibling hordered hsiblingOrdered
        (hedge _ hlevel) hsiblingEdge (Or.inr hsiblingNonNil)
  | @cons start middle finish op ops ev more hstep hbeforeLevel hrest ih =>
      have hafterLevel := hrest.start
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
        wavl_parent hstep.beforeValid.1 hsibling hordered hsiblingOrdered
          (hedge _ hbeforeLevel) hsiblingEdge (Or.inr hsiblingNonNil)
      have hmiddleValid : WAVL (.node root rank middle sibling) :=
        wavl_parent hstep.afterValid.1 hsibling hmiddleOrdered hsiblingOrdered
          (hedge _ hafterLevel) hsiblingEdge (Or.inr hsiblingNonNil)
      have htailBelow : ∀ op', op' ∈ ops → opKey op' < root := by
        intro op' hmem
        exact hbelow op' (by simp [hmem])
      rcases ih htailBelow hmiddleOrdered with
        ⟨tailEvents, htailRun⟩
      cases hstep.step with
      | insert hchild =>
          have hbranch := insert_stop_of_edges
            (hedge _ hafterLevel) hsiblingEdge
          refine ⟨(ev ++ [.insertStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.insert
              (NoRotationInsert.leftStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun
      | delete hchild =>
          have hbranch := delete_stop_of_edges_nonleaf
            (hedge _ hafterLevel) hsiblingEdge (Or.inr hsiblingNonNil)
          refine ⟨(ev ++ [.deleteStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.delete
              (NoRotationDelete.leftStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun

theorem lift_right_stop_stable {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {events : List Event}
    (hrun : StableValidRun n start ops finish events)
    (habove : ∀ op, op ∈ ops → root < opKey op)
    (hordered : Ordered (some root) none start)
    (hsibling : RankWAVL sibling)
    (hsiblingOrdered : Ordered none (some root) sibling)
    (hsiblingNonNil : sibling ≠ .nil)
    (hedge : ∀ c, level c = n → edge (rank + 1) c)
    (hsiblingEdge : edge (rank + 1) sibling) :
    ∃ parentEvents,
      StableValidRun (rank + 1) (.node root rank sibling start) ops
        (.node root rank sibling finish) parentEvents := by
  induction hrun with
  | nil hvalid hlevel =>
      refine ⟨[], StableValidRun.nil ?_ rfl⟩
      exact wavl_parent hsibling hvalid.1 hsiblingOrdered hordered
        hsiblingEdge (hedge _ hlevel) (Or.inl hsiblingNonNil)
  | @cons start middle finish op ops ev more hstep hbeforeLevel hrest ih =>
      have hafterLevel := hrest.start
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
        wavl_parent hsibling hstep.beforeValid.1 hsiblingOrdered hordered
          hsiblingEdge (hedge _ hbeforeLevel) (Or.inl hsiblingNonNil)
      have hmiddleValid : WAVL (.node root rank sibling middle) :=
        wavl_parent hsibling hstep.afterValid.1 hsiblingOrdered hmiddleOrdered
          hsiblingEdge (hedge _ hafterLevel) (Or.inl hsiblingNonNil)
      have htailAbove : ∀ op', op' ∈ ops → root < opKey op' := by
        intro op' hmem
        exact habove op' (by simp [hmem])
      rcases ih htailAbove hmiddleOrdered with
        ⟨tailEvents, htailRun⟩
      cases hstep.step with
      | insert hchild =>
          have hbranch := insert_stop_of_edges
            hsiblingEdge (hedge _ hafterLevel)
          refine ⟨(ev ++ [.insertStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.insert
              (NoRotationInsert.rightStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun
      | delete hchild =>
          have hbranch := delete_stop_of_edges_nonleaf
            hsiblingEdge (hedge _ hafterLevel) (Or.inl hsiblingNonNil)
          refine ⟨(ev ++ [.deleteStop root]) ++ tailEvents, ?_⟩
          exact StableValidRun.cons
            ⟨NoRotationStep.delete
              (NoRotationDelete.rightStop hkey hchild hbranch),
              hbeforeValid, hmiddleValid⟩ rfl htailRun

theorem mixed12_down_first_child_high {cost : Nat} {root : Rat} {r : Nat}
    {l shortR : Tree}
    (hr : 2 ≤ r)
    (hl : level l = r)
    (hs : level shortR + 2 = r + 1)
    (hlo : Ordered none (some root) l)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hdown : DownProgram l cost) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r l shortR) ops
        (.node root r (truncate l) shortR) ev ∧ OpsFrom l ops ∧ ops.length = cost := by
  rcases hdown with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hlnil, _⟩
    subst l
    simp [level] at hl
    omega
  rcases hnonempty with ⟨hb⟩
  rcases opsFrom_split hops hb.split with ⟨hpreFrom, hboundaryFrom, hpostFrom⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.boundaryStep with ⟨boundaryEvents, hstep⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hsNonNil : shortR ≠ .nil := by
    intro heq
    subst shortR
    simp [level] at hs
    omega
  have hsEdge : edge (r + 1) shortR := Or.inr hs
  have hpreBelow := opsFrom_below hpreFrom hlo
  have hpostBelow := opsFrom_below hpostFrom hlo
  have hboundaryBelow : opKey hb.boundaryOp < root :=
    ordered_keys_below hlo (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered none (some root) hb.before := by
    apply hpre.toValid.ordered_of_within hlo
    intro op hmem
    exact keyWithin_below (hpreBelow op hmem)
  have hbeforeLevel : level hb.before = r := by
    rw [hpre.end]
    exact hl
  have hafterLevel : level hb.after + 1 = r := by
    rw [hb.dropOnce]
    exact hl
  have hafterOrdered : Ordered none (some root) hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_below hboundaryBelow)
  have hpreEdge : ∀ c, level c = level l → edge (r + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_left_stop_stable hpre hpreBelow hlo hsRank hso
      hsNonNil hpreEdge hsEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (r + 1) hb.before := by
    unfold edge
    left
    omega
  have hafterEdge : edge (r + 1) hb.after := by
    unfold edge
    right
    omega
  have hparentBefore : WAVL (.node root r hb.before shortR) :=
    wavl_parent hstep.beforeValid.1 hsRank hpreOrdered hso
      hbeforeEdge hsEdge (Or.inr hsNonNil)
  have hparentAfter : WAVL (.node root r hb.after shortR) :=
    wavl_parent hstep.afterValid.1 hsRank hafterOrdered hso
      hafterEdge hsEdge (Or.inr hsNonNil)
  have hdropStep : level hb.after + 1 = level hb.before := by omega
  rcases boundary_drop_is_delete hstep hdropStep with
    ⟨key, hoperation, hchildDelete⟩
  have hboundaryKey : key < root := by
    simpa [hoperation, opKey] using hboundaryBelow
  have hbranch : deleteBranch r hb.after shortR = .stop :=
    mixed12_down_first_stop_high hr (by omega) hs
  have hparentStep : ValidNoRotationStep
      (.node root r hb.before shortR) hb.boundaryOp
      (.node root r hb.after shortR)
      (boundaryEvents ++ [.deleteStop root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftStop hboundaryKey hchildDelete hbranch),
      hparentBefore, hparentAfter⟩
  have hsingle : StableValidRun (r + 1)
      (.node root r hb.before shortR) [hb.boundaryOp]
      (.node root r hb.after shortR)
      (boundaryEvents ++ [.deleteStop root]) := by
    simpa using StableValidRun.cons hparentStep (by rfl)
      (StableValidRun.nil (n := r + 1) hparentAfter rfl)
  have hpostEdge : ∀ c, level c = level hb.after → edge (r + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_left_stop_stable hpost hpostBelow hafterOrdered hsRank hso
      hsNonNil hpostEdge hsEdge with ⟨postParentEvents, hpostParent⟩
  have hcombined := hpreParent.append (hsingle.append hpostParent)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.deleteStop root] ++ postParentEvents),
    ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · rw [← hb.split]
    exact hlen

theorem mixed12_down_second_child_high {cost : Nat} {root : Rat} {p : Nat}
    {longL shortR : Tree}
    (hp : 1 ≤ p)
    (hl : level longL + 2 = (p + 1) + 1)
    (hs : level shortR + 2 = (p + 1) + 1)
    (hlo : Ordered none (some root) longL)
    (hso : Ordered (some root) none shortR)
    (hlRank : RankWAVL longL)
    (hdown : DownProgram shortR cost) :
    ∃ ops ev,
      ValidNoRotationRun (.node root (p + 1) longL shortR) ops
        (.node root p longL (truncate shortR)) ev ∧
      OpsFrom shortR ops ∧
      Nonempty (DownBoundary
        (.node root (p + 1) longL shortR)
        (.node root p longL (truncate shortR)) ops) ∧ ops.length = cost := by
  rcases hdown with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hsnil, _⟩
    subst shortR
    simp [level] at hs
    omega
  rcases hnonempty with ⟨hb⟩
  rcases opsFrom_split hops hb.split with ⟨hpreFrom, hboundaryFrom, hpostFrom⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.boundaryStep with ⟨boundaryEvents, hstep⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hlNonNil : longL ≠ .nil := by
    intro heq
    subst longL
    simp [level] at hl
    omega
  have hlOldEdge : edge ((p + 1) + 1) longL := Or.inr hl
  have hlNewEdge : edge (p + 1) longL := by
    unfold edge
    left
    omega
  have hpreAbove := opsFrom_above hpreFrom hso
  have hpostAbove := opsFrom_above hpostFrom hso
  have hboundaryAbove : root < opKey hb.boundaryOp :=
    ordered_keys_above hso (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered (some root) none hb.before := by
    apply hpre.toValid.ordered_of_within hso
    intro op hmem
    exact keyWithin_above (hpreAbove op hmem)
  have hbeforeLevel : level hb.before + 2 = (p + 1) + 1 := by
    rw [hpre.end]
    exact hs
  have hafterLevel : level hb.after + 3 = (p + 1) + 1 := by
    have hrootDrop := hb.dropOnce
    omega
  have hafterOrdered : Ordered (some root) none hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_above hboundaryAbove)
  have hpreEdge : ∀ c, level c = level shortR →
      edge ((p + 1) + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_right_stop_stable hpre hpreAbove hso hlRank hlo
      hlNonNil hpreEdge hlOldEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge ((p + 1) + 1) hb.before := by
    unfold edge
    right
    omega
  have hafterEdge : edge (p + 1) hb.after := by
    unfold edge
    right
    omega
  have hparentBefore : WAVL (.node root (p + 1) longL hb.before) :=
    wavl_parent hlRank hstep.beforeValid.1 hlo hpreOrdered
      hlOldEdge hbeforeEdge (Or.inl hlNonNil)
  have hparentAfter : WAVL (.node root p longL hb.after) :=
    wavl_parent hlRank hstep.afterValid.1 hlo hafterOrdered
      hlNewEdge hafterEdge (Or.inl hlNonNil)
  have hdropStep : level hb.after + 1 = level hb.before := by
    have hrootDrop := hb.dropOnce
    have hpreEnd := hpre.end
    omega
  rcases boundary_drop_is_delete hstep hdropStep with
    ⟨key, hoperation, hchildDelete⟩
  have hboundaryKey : root < key := by
    simpa [hoperation, opKey] using hboundaryAbove
  have hbranch : deleteBranch (p + 1) longL hb.after = .demote :=
    mixed12_down_second_demote_high hl hafterLevel
  have hparentStep : ValidNoRotationStep
      (.node root (p + 1) longL hb.before) hb.boundaryOp
      (.node root p longL hb.after)
      (boundaryEvents ++ [.demote root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.rightDemote hboundaryKey hchildDelete hbranch),
      hparentBefore, hparentAfter⟩
  have hpostEdge : ∀ c, level c = level hb.after → edge (p + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_right_stop_stable hpost hpostAbove hafterOrdered hlRank hlo
      hlNonNil hpostEdge hlNewEdge with ⟨postParentEvents, hpostParent⟩
  have hsingle : ValidNoRotationRun
      (.node root (p + 1) longL hb.before) [hb.boundaryOp]
      (.node root p longL hb.after)
      (boundaryEvents ++ [.demote root]) := by
    simpa using ValidNoRotationRun.cons hparentStep
      (ValidNoRotationRun.nil hparentAfter)
  have hcombined := hpreParent.toValid.append
    (hsingle.append hpostParent.toValid)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.demote root] ++ postParentEvents),
    ?_, ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · refine ⟨{
      preOps := hb.preOps, boundaryOp := hb.boundaryOp,
      postOps := hb.postOps,
      before := .node root (p + 1) longL hb.before,
      after := .node root p longL hb.after,
      split := rfl, prefixRun := ⟨preParentEvents, hpreParent⟩,
      boundaryStep := ⟨boundaryEvents ++ [.demote root], hparentStep⟩,
      suffixRun := ⟨postParentEvents, hpostParent⟩,
      dropOnce := by rfl }⟩
  · rw [← hb.split]
    exact hlen

theorem mixed21_down_first_child_high {cost : Nat} {root : Rat} {r : Nat}
    {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hlo : Ordered none (some root) shortL)
    (hso : Ordered (some root) none longR)
    (hlRank : RankWAVL shortL)
    (hdown : DownProgram longR cost) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r shortL longR) ops
        (.node root r shortL (truncate longR)) ev ∧ OpsFrom longR ops ∧ ops.length = cost := by
  rcases hdown with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hrnil, _⟩
    subst longR
    simp [level] at hs
    omega
  rcases hnonempty with ⟨hb⟩
  rcases opsFrom_split hops hb.split with ⟨hpreFrom, hboundaryFrom, hpostFrom⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.boundaryStep with ⟨boundaryEvents, hstep⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hlNonNil : shortL ≠ .nil := by
    intro heq
    subst shortL
    simp [level] at hl
    omega
  have hlEdge : edge (r + 1) shortL := Or.inr hl
  have hpreAbove := opsFrom_above hpreFrom hso
  have hpostAbove := opsFrom_above hpostFrom hso
  have hboundaryAbove : root < opKey hb.boundaryOp :=
    ordered_keys_above hso (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered (some root) none hb.before := by
    apply hpre.toValid.ordered_of_within hso
    intro op hmem
    exact keyWithin_above (hpreAbove op hmem)
  have hbeforeLevel : level hb.before = r := by
    rw [hpre.end]
    exact hs
  have hafterLevel : level hb.after + 1 = r := by
    rw [hb.dropOnce]
    exact hs
  have hafterOrdered : Ordered (some root) none hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_above hboundaryAbove)
  have hpreEdge : ∀ c, level c = level longR → edge (r + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_right_stop_stable hpre hpreAbove hso hlRank hlo
      hlNonNil hpreEdge hlEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (r + 1) hb.before := by
    unfold edge
    left
    omega
  have hafterEdge : edge (r + 1) hb.after := by
    unfold edge
    right
    omega
  have hparentBefore : WAVL (.node root r shortL hb.before) :=
    wavl_parent hlRank hstep.beforeValid.1 hlo hpreOrdered
      hlEdge hbeforeEdge (Or.inl hlNonNil)
  have hparentAfter : WAVL (.node root r shortL hb.after) :=
    wavl_parent hlRank hstep.afterValid.1 hlo hafterOrdered
      hlEdge hafterEdge (Or.inl hlNonNil)
  have hdropStep : level hb.after + 1 = level hb.before := by omega
  rcases boundary_drop_is_delete hstep hdropStep with
    ⟨key, hoperation, hchildDelete⟩
  have hboundaryKey : root < key := by
    simpa [hoperation, opKey] using hboundaryAbove
  have hbranch : deleteBranch r shortL hb.after = .stop :=
    mixed21_down_first_stop_high hr hl (by omega)
  have hparentStep : ValidNoRotationStep
      (.node root r shortL hb.before) hb.boundaryOp
      (.node root r shortL hb.after)
      (boundaryEvents ++ [.deleteStop root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.rightStop hboundaryKey hchildDelete hbranch),
      hparentBefore, hparentAfter⟩
  have hsingle : StableValidRun (r + 1)
      (.node root r shortL hb.before) [hb.boundaryOp]
      (.node root r shortL hb.after)
      (boundaryEvents ++ [.deleteStop root]) := by
    simpa using StableValidRun.cons hparentStep (by rfl)
      (StableValidRun.nil (n := r + 1) hparentAfter rfl)
  have hpostEdge : ∀ c, level c = level hb.after → edge (r + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_right_stop_stable hpost hpostAbove hafterOrdered hlRank hlo
      hlNonNil hpostEdge hlEdge with ⟨postParentEvents, hpostParent⟩
  have hcombined := hpreParent.append (hsingle.append hpostParent)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.deleteStop root] ++ postParentEvents),
    ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · rw [← hb.split]
    exact hlen

theorem mixed21_down_second_child_high {cost : Nat} {root : Rat} {p : Nat}
    {shortL longR : Tree}
    (hp : 1 ≤ p)
    (hr : level longR + 2 = (p + 1) + 1)
    (hl : level shortL + 2 = (p + 1) + 1)
    (hlo : Ordered none (some root) shortL)
    (hro : Ordered (some root) none longR)
    (hrRank : RankWAVL longR)
    (hdown : DownProgram shortL cost) :
    ∃ ops ev,
      ValidNoRotationRun (.node root (p + 1) shortL longR) ops
        (.node root p (truncate shortL) longR) ev ∧
      OpsFrom shortL ops ∧
      Nonempty (DownBoundary
        (.node root (p + 1) shortL longR)
        (.node root p (truncate shortL) longR) ops) ∧ ops.length = cost := by
  rcases hdown with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hsnil, _⟩
    subst shortL
    simp [level] at hl
    omega
  rcases hnonempty with ⟨hb⟩
  rcases opsFrom_split hops hb.split with ⟨hpreFrom, hboundaryFrom, hpostFrom⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.boundaryStep with ⟨boundaryEvents, hstep⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hrNonNil : longR ≠ .nil := by
    intro heq
    subst longR
    simp [level] at hr
    omega
  have hrOldEdge : edge ((p + 1) + 1) longR := Or.inr hr
  have hrNewEdge : edge (p + 1) longR := by
    unfold edge
    left
    omega
  have hpreBelow := opsFrom_below hpreFrom hlo
  have hpostBelow := opsFrom_below hpostFrom hlo
  have hboundaryBelow : opKey hb.boundaryOp < root :=
    ordered_keys_below hlo (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered none (some root) hb.before := by
    apply hpre.toValid.ordered_of_within hlo
    intro op hmem
    exact keyWithin_below (hpreBelow op hmem)
  have hbeforeLevel : level hb.before + 2 = (p + 1) + 1 := by
    rw [hpre.end]
    exact hl
  have hafterLevel : level hb.after + 3 = (p + 1) + 1 := by
    have hrootDrop := hb.dropOnce
    omega
  have hafterOrdered : Ordered none (some root) hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_below hboundaryBelow)
  have hpreEdge : ∀ c, level c = level shortL →
      edge ((p + 1) + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_left_stop_stable hpre hpreBelow hlo hrRank hro
      hrNonNil hpreEdge hrOldEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge ((p + 1) + 1) hb.before := by
    unfold edge
    right
    omega
  have hafterEdge : edge (p + 1) hb.after := by
    unfold edge
    right
    omega
  have hparentBefore : WAVL (.node root (p + 1) hb.before longR) :=
    wavl_parent hstep.beforeValid.1 hrRank hpreOrdered hro
      hbeforeEdge hrOldEdge (Or.inr hrNonNil)
  have hparentAfter : WAVL (.node root p hb.after longR) :=
    wavl_parent hstep.afterValid.1 hrRank hafterOrdered hro
      hafterEdge hrNewEdge (Or.inr hrNonNil)
  have hdropStep : level hb.after + 1 = level hb.before := by
    have hrootDrop := hb.dropOnce
    have hpreEnd := hpre.end
    omega
  rcases boundary_drop_is_delete hstep hdropStep with
    ⟨key, hoperation, hchildDelete⟩
  have hboundaryKey : key < root := by
    simpa [hoperation, opKey] using hboundaryBelow
  have hbranch : deleteBranch (p + 1) hb.after longR = .demote :=
    mixed21_down_second_demote_high hafterLevel hr
  have hparentStep : ValidNoRotationStep
      (.node root (p + 1) hb.before longR) hb.boundaryOp
      (.node root p hb.after longR)
      (boundaryEvents ++ [.demote root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftDemote hboundaryKey hchildDelete hbranch),
      hparentBefore, hparentAfter⟩
  have hpostEdge : ∀ c, level c = level hb.after → edge (p + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_left_stop_stable hpost hpostBelow hafterOrdered hrRank hro
      hrNonNil hpostEdge hrNewEdge with ⟨postParentEvents, hpostParent⟩
  have hsingle : ValidNoRotationRun
      (.node root (p + 1) hb.before longR) [hb.boundaryOp]
      (.node root p hb.after longR)
      (boundaryEvents ++ [.demote root]) := by
    simpa using ValidNoRotationRun.cons hparentStep
      (ValidNoRotationRun.nil hparentAfter)
  have hcombined := hpreParent.toValid.append
    (hsingle.append hpostParent.toValid)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.demote root] ++ postParentEvents),
    ?_, ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · refine ⟨{
      preOps := hb.preOps, boundaryOp := hb.boundaryOp,
      postOps := hb.postOps,
      before := .node root (p + 1) hb.before longR,
      after := .node root p hb.after longR,
      split := rfl, prefixRun := ⟨preParentEvents, hpreParent⟩,
      boundaryStep := ⟨boundaryEvents ++ [.demote root], hparentStep⟩,
      suffixRun := ⟨postParentEvents, hpostParent⟩,
      dropOnce := by rfl }⟩
  · rw [← hb.split]
    exact hlen

theorem both11_down_left_first {cost : Nat} {root : Rat} {r : Nat}
    {l shortR : Tree}
    (hr : 1 ≤ r)
    (hl : level l = r)
    (hs : level shortR = r)
    (hlo : Ordered none (some root) l)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hdown : DownProgram l cost) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r l shortR) ops
        (.node root r (truncate l) shortR) ev ∧ OpsFrom l ops ∧ ops.length = cost := by
  rcases hdown with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hlnil, _⟩
    subst l
    simp [level] at hl
    omega
  rcases hnonempty with ⟨hb⟩
  rcases opsFrom_split hops hb.split with ⟨hpreFrom, hboundaryFrom, hpostFrom⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.boundaryStep with ⟨boundaryEvents, hstep⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hsNonNil : shortR ≠ .nil := by
    intro heq
    subst shortR
    simp [level] at hs
    omega
  have hsEdge : edge (r + 1) shortR := by
    unfold edge
    left
    omega
  have hpreBelow := opsFrom_below hpreFrom hlo
  have hpostBelow := opsFrom_below hpostFrom hlo
  have hboundaryBelow : opKey hb.boundaryOp < root :=
    ordered_keys_below hlo (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered none (some root) hb.before := by
    apply hpre.toValid.ordered_of_within hlo
    intro op hmem
    exact keyWithin_below (hpreBelow op hmem)
  have hbeforeLevel : level hb.before = r := by
    rw [hpre.end]
    exact hl
  have hafterLevel : level hb.after + 1 = r := by
    rw [hb.dropOnce]
    exact hl
  have hafterOrdered : Ordered none (some root) hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_below hboundaryBelow)
  have hpreEdge : ∀ c, level c = level l → edge (r + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_left_stop_stable hpre hpreBelow hlo hsRank hso
      hsNonNil hpreEdge hsEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (r + 1) hb.before := by
    unfold edge
    left
    omega
  have hafterEdge : edge (r + 1) hb.after := by
    unfold edge
    right
    omega
  have hparentBefore : WAVL (.node root r hb.before shortR) :=
    wavl_parent hstep.beforeValid.1 hsRank hpreOrdered hso
      hbeforeEdge hsEdge (Or.inr hsNonNil)
  have hparentAfter : WAVL (.node root r hb.after shortR) :=
    wavl_parent hstep.afterValid.1 hsRank hafterOrdered hso
      hafterEdge hsEdge (Or.inr hsNonNil)
  have hdropStep : level hb.after + 1 = level hb.before := by omega
  rcases boundary_drop_is_delete hstep hdropStep with
    ⟨key, hoperation, hchildDelete⟩
  have hboundaryKey : key < root := by
    simpa [hoperation, opKey] using hboundaryBelow
  have hbranch : deleteBranch r hb.after shortR = .stop :=
    delete_stop_of_edges_nonleaf hafterEdge hsEdge (Or.inr hsNonNil)
  have hparentStep : ValidNoRotationStep
      (.node root r hb.before shortR) hb.boundaryOp
      (.node root r hb.after shortR)
      (boundaryEvents ++ [.deleteStop root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftStop hboundaryKey hchildDelete hbranch),
      hparentBefore, hparentAfter⟩
  have hsingle : StableValidRun (r + 1)
      (.node root r hb.before shortR) [hb.boundaryOp]
      (.node root r hb.after shortR)
      (boundaryEvents ++ [.deleteStop root]) := by
    simpa using StableValidRun.cons hparentStep (by rfl)
      (StableValidRun.nil (n := r + 1) hparentAfter rfl)
  have hpostEdge : ∀ c, level c = level hb.after → edge (r + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_left_stop_stable hpost hpostBelow hafterOrdered hsRank hso
      hsNonNil hpostEdge hsEdge with ⟨postParentEvents, hpostParent⟩
  have hcombined := hpreParent.append (hsingle.append hpostParent)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.deleteStop root] ++ postParentEvents),
    ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · rw [← hb.split]
    exact hlen

theorem mixed12_downSpec_high {dl dr : Nat} {root : Rat} {r : Nat} {l shortR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r l shortR))
    (hl : level l = r)
    (hs : level shortR + 2 = r + 1)
    (hdownL : DownProgram l dl) (hdownR : DownProgram shortR dr) :
    DownProgram (.node root r l shortR) (dl + dr) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) l := hT.2.2.1
  have hso : Ordered (some root) none shortR := hT.2.2.2
  have hsRank : RankWAVL shortR :=
    rankAVL_wavl (avl_right_valid hT).1
  rcases mixed12_down_first_child_high hr hl hs hlo hso hsRank hdownL with
    ⟨opsL, evL, hfirst, hopsL, hlenL⟩
  have htruncLevel : level (truncate l) + 2 = (p + 1) + 1 := by
    have ht := truncate_level l
    dsimp [p]
    omega
  have hsLevel : level shortR + 2 = (p + 1) + 1 := by
    omega
  have htruncOrdered : Ordered none (some root) (truncate l) :=
    ordered_truncate_valid hlo
  have htruncRank : RankWAVL (truncate l) :=
    rankAVL_wavl (truncate_valid (avl_left_valid hT)).1
  rcases mixed12_down_second_child_high hp htruncLevel hsLevel
      htruncOrdered hso htruncRank hdownR with
    ⟨opsR, evR, hsecond, hopsR, hboundaryR, hlenR⟩
  rw [hrEq] at hsecond hboundaryR
  have hcombined := hfirst.toValid.append hsecond
  have htarget : truncate (.node root r l shortR) =
      .node root p (truncate l) (truncate shortR) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (.node root r l shortR)
      (opsL ++ opsR) (truncate (.node root r l shortR)) (evL ++ evR) := by
    rw [htarget]
    exact hcombined
  have hscope : OpsFrom (.node root r l shortR) (opsL ++ opsR) :=
    opsFrom_append (opsFrom_left_parent hopsL)
      (opsFrom_right_parent hopsR)
  rcases hboundaryR with ⟨hb⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  have hprefix := hfirst.append hpre
  refine ⟨opsL ++ opsR, evL ++ evR, hfull, hscope, Or.inr ?_, ?_⟩
  refine ⟨{
    preOps := opsL ++ hb.preOps,
    boundaryOp := hb.boundaryOp,
    postOps := hb.postOps,
    before := hb.before, after := hb.after,
    split := ?_,
    prefixRun := ⟨evL ++ preEvents, hprefix⟩,
    boundaryStep := hb.boundaryStep,
    suffixRun := ?_,
    dropOnce := ?_ }⟩
  · calc
      opsL ++ opsR =
          opsL ++ (hb.preOps ++ hb.boundaryOp :: hb.postOps) :=
        congrArg (opsL ++ ·) hb.split
      _ = (opsL ++ hb.preOps) ++ hb.boundaryOp :: hb.postOps := by
        rw [List.append_assoc]
  · rw [htarget]
    exact hb.suffixRun
  · exact hb.dropOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR] <;> omega


theorem mixed21_downSpec_high {dl dr : Nat} {root : Rat} {r : Nat} {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r shortL longR))
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hdownL : DownProgram shortL dl) (hdownR : DownProgram longR dr) :
    DownProgram (.node root r shortL longR) (dl + dr) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) shortL := hT.2.2.1
  have hro : Ordered (some root) none longR := hT.2.2.2
  have hlRank : RankWAVL shortL :=
    rankAVL_wavl (avl_left_valid hT).1
  rcases mixed21_down_first_child_high hr hl hs hlo hro hlRank hdownR with
    ⟨opsR, evR, hfirst, hopsR, hlenR⟩
  have htruncLevel : level (truncate longR) + 2 = (p + 1) + 1 := by
    have ht := truncate_level longR
    dsimp [p]
    omega
  have hlLevel : level shortL + 2 = (p + 1) + 1 := by omega
  have htruncOrdered : Ordered (some root) none (truncate longR) :=
    ordered_truncate_valid hro
  have htruncRank : RankWAVL (truncate longR) :=
    rankAVL_wavl (truncate_valid (avl_right_valid hT)).1
  rcases mixed21_down_second_child_high hp htruncLevel hlLevel
      hlo htruncOrdered htruncRank hdownL with
    ⟨opsL, evL, hsecond, hopsL, hboundaryL, hlenL⟩
  rw [hrEq] at hsecond hboundaryL
  have hcombined := hfirst.toValid.append hsecond
  have htarget : truncate (.node root r shortL longR) =
      .node root p (truncate shortL) (truncate longR) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (.node root r shortL longR)
      (opsR ++ opsL) (truncate (.node root r shortL longR)) (evR ++ evL) := by
    rw [htarget]
    exact hcombined
  have hscope : OpsFrom (.node root r shortL longR) (opsR ++ opsL) :=
    opsFrom_append (opsFrom_right_parent hopsR)
      (opsFrom_left_parent hopsL)
  rcases hboundaryL with ⟨hb⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  have hprefix := hfirst.append hpre
  refine ⟨opsR ++ opsL, evR ++ evL, hfull, hscope, Or.inr ?_, ?_⟩
  refine ⟨{
    preOps := opsR ++ hb.preOps,
    boundaryOp := hb.boundaryOp,
    postOps := hb.postOps,
    before := hb.before, after := hb.after,
    split := ?_,
    prefixRun := ⟨evR ++ preEvents, hprefix⟩,
    boundaryStep := hb.boundaryStep,
    suffixRun := ?_,
    dropOnce := ?_ }⟩
  · calc
      opsR ++ opsL =
          opsR ++ (hb.preOps ++ hb.boundaryOp :: hb.postOps) :=
        congrArg (opsR ++ ·) hb.split
      _ = (opsR ++ hb.preOps) ++ hb.boundaryOp :: hb.postOps := by
        rw [List.append_assoc]
  · rw [htarget]
    exact hb.suffixRun
  · exact hb.dropOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR] <;> omega


theorem both11_downSpec_high {dl dr dt : Nat} {root : Rat} {r : Nat} {l u : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (hdownL : DownProgram l dl) (hdownR : DownProgram u dr)
    (hdownTruncL : DownProgram (truncate l) dt)
    (hupTruncL : Counted.UpSpec (truncate l)) :
    DownProgram (.node root r l u) (dl + dr + dt + upLength (truncate l)) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) l := hT.2.2.1
  have huo : Ordered (some root) none u := hT.2.2.2
  have hlTruncO : Ordered none (some root) (truncate l) :=
    ordered_truncate_valid hlo
  have huTruncO : Ordered (some root) none (truncate u) :=
    ordered_truncate_valid huo
  have hlTruncRank : RankWAVL (truncate l) :=
    rankAVL_wavl (truncate_valid (avl_left_valid hT)).1
  have huTruncRank : RankWAVL (truncate u) :=
    rankAVL_wavl (truncate_valid (avl_right_valid hT)).1
  have hlTruncLevel : level (truncate l) = p := by
    have ht := truncate_level l
    dsimp [p]
    omega
  have huTruncLevel : level (truncate u) = p := by
    have ht := truncate_level u
    dsimp [p]
    omega
  have huRank : RankWAVL u := rankAVL_wavl (avl_right_valid hT).1
  rcases both11_down_left_first (by omega : 1 ≤ r) hl hu
      hlo huo huRank hdownL with ⟨opsL, evL, hfirst, hopsL, hlenL⟩
  have hshortLevel : level (truncate l) + 2 = r + 1 := by omega
  rcases mixed21_down_first_child_high hr hshortLevel hu
      hlTruncO huo hlTruncRank hdownR with
    ⟨opsR, evR, hsecond, hopsR, hlenR⟩
  have htruncLEdge : level (truncate l) + 2 = (p + 1) + 1 := by omega
  have htruncREdge : level (truncate u) + 2 = (p + 1) + 1 := by omega
  rcases mixed21_down_second_child_high hp htruncREdge htruncLEdge
      hlTruncO huTruncO huTruncRank hdownTruncL with
    ⟨opsDown, evDown, hthird, hopsDown, hboundary, hlenDown⟩
  rw [hrEq] at hthird hboundary
  rcases Counted.mixed21_up_short_child_high hp huTruncLevel hlTruncLevel
      huTruncO hlTruncO huTruncRank hupTruncL with
    ⟨opsUp, evUp, hfourth, hopsUp, hlenUp⟩
  have hpath := ((hfirst.append hsecond).toValid.append hthird).append
    hfourth.toValid
  have htarget : truncate (.node root r l u) =
      .node root p (truncate l) (truncate u) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (.node root r l u)
      ((opsL ++ opsR ++ opsDown) ++ opsUp)
      (truncate (.node root r l u))
      ((evL ++ evR ++ evDown) ++ evUp) := by
    rw [htarget]
    exact hpath
  have hscope : OpsFrom (.node root r l u)
      ((opsL ++ opsR ++ opsDown) ++ opsUp) :=
    opsFrom_append
      (opsFrom_append
        (opsFrom_append
          (opsFrom_left_parent hopsL)
          (opsFrom_right_parent hopsR))
        (opsFrom_left_parent (opsFrom_truncate hopsDown)))
      (opsFrom_left_parent (opsFrom_truncate hopsUp))
  rcases hboundary with ⟨hb⟩
  rcases hb.prefixRun with ⟨preEvents, hpre⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hprefix := (hfirst.append hsecond).append hpre
  have hafterRoot : level hb.after = p + 1 := by
    have hd := hb.dropOnce
    change level hb.after + 1 = r + 1 at hd
    omega
  rw [hafterRoot] at hpost
  have hsuffix := hpost.append hfourth
  refine ⟨((opsL ++ opsR ++ opsDown) ++ opsUp),
    ((evL ++ evR ++ evDown) ++ evUp), hfull, hscope, Or.inr ?_, ?_⟩
  refine ⟨{
    preOps := (opsL ++ opsR) ++ hb.preOps,
    boundaryOp := hb.boundaryOp,
    postOps := hb.postOps ++ opsUp,
    before := hb.before, after := hb.after,
    split := ?_,
    prefixRun := ⟨(evL ++ evR) ++ preEvents, hprefix⟩,
    boundaryStep := hb.boundaryStep,
    suffixRun := ?_,
    dropOnce := ?_ }⟩
  · calc
      (opsL ++ opsR ++ opsDown) ++ opsUp =
          (opsL ++ opsR) ++
            (hb.preOps ++ hb.boundaryOp :: hb.postOps) ++ opsUp := by
          rw [← hb.split]
      _ = ((opsL ++ opsR) ++ hb.preOps) ++
            hb.boundaryOp :: (hb.postOps ++ opsUp) := by
          simp [List.append_assoc]
  · rw [htarget]
    rw [hafterRoot]
    exact ⟨postEvents ++ evUp, hsuffix⟩
  · exact hb.dropOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR, hlenDown, hlenUp] <;> omega


end WAVLTree.Flexible
