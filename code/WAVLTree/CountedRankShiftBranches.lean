import WAVLTree.RankShiftCost

/-! Length-certified versions of the existing guarded branch proofs.
The update lists and their order are unchanged.  Context lifting preserves
the input list using DownBoundary/UpBoundary.split; only event lists grow.
No unrestricted DownSpec witness is assumed to have this cost. -/

namespace WAVLTree.Counted

theorem down_spec_nil : DownSpec .nil := by
  refine ⟨[], [], ?_, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
  · exact ValidNoRotationRun.nil wavl_nil
  · simp [OpsFrom]
  · simp [downLength]

theorem up_spec_nil : UpSpec .nil := by
  refine ⟨[], [], ?_, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
  · exact ValidNoRotationRun.nil wavl_nil
  · simp [OpsFrom]
  · simp

theorem down_spec_leaf (key : Rat) :
    DownSpec (.node key 0 .nil .nil) := by
  refine ⟨[.delete key], [.rawDeleteLeaf key], ?_, ?_, Or.inr ?_, ?_⟩
  · exact ValidNoRotationRun.cons
      ⟨NoRotationStep.delete (NoRotationDelete.raw key),
        wavl_leaf key, wavl_nil⟩
      (ValidNoRotationRun.nil wavl_nil)
  · simp [OpsFrom, opKey, keys]
  · refine ⟨{
      preOps := [], boundaryOp := .delete key, postOps := [],
      before := .node key 0 .nil .nil, after := .nil,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, dropOnce := ?_ }⟩
    · exact ⟨[], StableValidRun.nil (wavl_leaf key) rfl⟩
    · exact ⟨[.rawDeleteLeaf key],
        ⟨NoRotationStep.delete (NoRotationDelete.raw key),
          wavl_leaf key, wavl_nil⟩⟩
    · exact ⟨[], StableValidRun.nil wavl_nil rfl⟩
    · rfl
  · simp [downLength]

theorem up_spec_leaf (key : Rat) :
    UpSpec (.node key 0 .nil .nil) := by
  refine ⟨[.insert key], [.rawInsert key], ?_, ?_, Or.inr ?_, ?_⟩
  · exact ValidNoRotationRun.cons
      ⟨NoRotationStep.insert (NoRotationInsert.raw key),
        wavl_nil, wavl_leaf key⟩
      (ValidNoRotationRun.nil (wavl_leaf key))
  · simp [OpsFrom, opKey, keys]
  · refine ⟨{
      preOps := [], boundaryOp := .insert key, postOps := [],
      before := .nil, after := .node key 0 .nil .nil,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, riseOnce := ?_ }⟩
    · exact ⟨[], StableValidRun.nil wavl_nil rfl⟩
    · exact ⟨[.rawInsert key],
        ⟨NoRotationStep.insert (NoRotationInsert.raw key),
          wavl_nil, wavl_leaf key⟩⟩
    · exact ⟨[], StableValidRun.nil (wavl_leaf key) rfl⟩
    · rfl
  · simp

theorem downSpec_of_single_step {t : Tree} {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep t op (truncate t) ev)
    (hkey : opKey op ∈ keys t)
    (hdrop : level (truncate t) + 1 = level t) (hcost : downLength t = 1) : DownSpec t := by
  refine ⟨[op], ev, ?_, ?_, Or.inr ?_, ?_⟩
  · simpa using ValidNoRotationRun.cons hstep
      (ValidNoRotationRun.nil hstep.afterValid)
  · intro op' hmem
    simp only [List.mem_singleton] at hmem
    subst op'
    exact hkey
  · refine ⟨{
      preOps := [], boundaryOp := op, postOps := [],
      before := t, after := truncate t,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, dropOnce := hdrop }⟩
    · exact ⟨[], StableValidRun.nil hstep.beforeValid rfl⟩
    · exact ⟨ev, hstep⟩
    · exact ⟨[], StableValidRun.nil hstep.afterValid rfl⟩
  · simpa using hcost.symm

theorem upSpec_of_single_step {t : Tree} {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep (truncate t) op t ev)
    (hkey : opKey op ∈ keys t)
    (hrise : level t = level (truncate t) + 1) (hcost : upLength t = 1) : UpSpec t := by
  refine ⟨[op], ev, ?_, ?_, Or.inr ?_, ?_⟩
  · simpa using ValidNoRotationRun.cons hstep
      (ValidNoRotationRun.nil hstep.afterValid)
  · intro op' hmem
    simp only [List.mem_singleton] at hmem
    subst op'
    exact hkey
  · refine ⟨{
      preOps := [], boundaryOp := op, postOps := [],
      before := truncate t, after := t,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, riseOnce := hrise }⟩
    · exact ⟨[], StableValidRun.nil hstep.beforeValid rfl⟩
    · exact ⟨ev, hstep⟩
    · exact ⟨[], StableValidRun.nil hstep.afterValid rfl⟩
  · simpa using hcost.symm

theorem mixed_rank_one_downSpec_left (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    DownSpec (.node rootKey 1 (.node childKey 0 .nil .nil) .nil) := by
  apply downSpec_of_single_step
  · exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftSpecial hkey (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1,
      wavl_leaf rootKey⟩
  · simp [opKey, keys]
  · rfl
  · simp [downLength, level]

theorem mixed_rank_one_downSpec_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    DownSpec (.node rootKey 1 .nil (.node childKey 0 .nil .nil)) := by
  apply downSpec_of_single_step
  · exact ⟨NoRotationStep.delete
      (NoRotationDelete.rightSpecial hkey (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1,
      wavl_leaf rootKey⟩
  · simp [opKey, keys]
  · rfl
  · simp [downLength, level]

theorem mixed_rank_one_upSpec_left (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    UpSpec (.node rootKey 1 (.node childKey 0 .nil .nil) .nil) := by
  have hbranch :
      insertBranch 0 (.node childKey 0 .nil .nil) .nil = .promote := rfl
  apply upSpec_of_single_step
  · exact ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote hkey (NoRotationInsert.raw childKey)
        hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1⟩
  · simp [opKey, keys]
  · rfl
  · simp [upLength, size, truncate]

theorem mixed_rank_one_upSpec_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    UpSpec (.node rootKey 1 .nil (.node childKey 0 .nil .nil)) := by
  have hbranch :
      insertBranch 0 .nil (.node childKey 0 .nil .nil) = .promote := rfl
  apply upSpec_of_single_step
  · exact ⟨NoRotationStep.insert
      (NoRotationInsert.rightPromote hkey (NoRotationInsert.raw childKey)
        hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1⟩
  · simp [opKey, keys]
  · rfl
  · simp [upLength, size, truncate]

private theorem wavl_level_one_leaf {t : Tree}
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

private theorem insert_stop_of_edges {r : Nat} {l t : Tree}
    (hl : edge (r + 1) l) (ht : edge (r + 1) t) :
    insertBranch r l t = .stop := by
  simp [insertBranch, hl, ht]

private theorem delete_stop_of_edges_nonleaf {r : Nat} {l t : Tree}
    (hl : edge (r + 1) l) (ht : edge (r + 1) t)
    (hnonleaf : l ≠ .nil ∨ t ≠ .nil) :
    deleteBranch r l t = .stop := by
  have hspecial : ¬ (r = 1 ∧ l = .nil ∧ t = .nil) := by
    intro h
    rcases h with ⟨_, hleft, hright⟩
    rcases hnonleaf with hnonleaf | hnonleaf <;> contradiction
  simp [deleteBranch, hspecial, hl, ht]

private theorem wavl_parent {root : Rat} {rank : Nat} {l t : Tree}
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

private theorem keyWithin_below {root key : Rat} (h : key < root) :
    keyWithin none (some root) key := by
  constructor
  · intro a ha
    cases ha
  · intro b hb
    cases hb
    exact h

private theorem keyWithin_above {root key : Rat} (h : root < key) :
    keyWithin (some root) none key := by
  constructor
  · intro a ha
    cases ha
    exact h
  · intro b hb
    cases hb

private theorem lift_left_stop_stable {root : Rat} {rank n : Nat}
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

private theorem lift_right_stop_stable {root : Rat} {rank n : Nat}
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

theorem mixed12_down_first_child_high {root : Rat} {r : Nat}
    {l shortR : Tree}
    (hr : 2 ≤ r)
    (hl : level l = r)
    (hs : level shortR + 2 = r + 1)
    (hlo : Ordered none (some root) l)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hdown : DownSpec l) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r l shortR) ops
        (.node root r (truncate l) shortR) ev ∧ OpsFrom l ops ∧ ops.length = downLength l := by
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

theorem mixed12_down_second_child_high {root : Rat} {p : Nat}
    {longL shortR : Tree}
    (hp : 1 ≤ p)
    (hl : level longL + 2 = (p + 1) + 1)
    (hs : level shortR + 2 = (p + 1) + 1)
    (hlo : Ordered none (some root) longL)
    (hso : Ordered (some root) none shortR)
    (hlRank : RankWAVL longL)
    (hdown : DownSpec shortR) :
    ∃ ops ev,
      ValidNoRotationRun (.node root (p + 1) longL shortR) ops
        (.node root p longL (truncate shortR)) ev ∧
      OpsFrom shortR ops ∧
      Nonempty (DownBoundary
        (.node root (p + 1) longL shortR)
        (.node root p longL (truncate shortR)) ops) ∧ ops.length = downLength shortR := by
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

theorem mixed12_downSpec_high {root : Rat} {r : Nat} {l shortR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r l shortR))
    (hl : level l = r)
    (hs : level shortR + 2 = r + 1)
    (hdownL : DownSpec l) (hdownR : DownSpec shortR) :
    DownSpec (.node root r l shortR) := by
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
    rw [hlenL, hlenR]
    rw [downLength_node_pos (k := root) (rank := r) (l := l) (u := shortR) (by omega)]
    have hc : ¬ (level l = r ∧ level shortR = r) := by
      intro h
      omega
    rw [ite_eq_right hc] <;> omega

theorem mixed21_down_first_child_high {root : Rat} {r : Nat}
    {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hlo : Ordered none (some root) shortL)
    (hso : Ordered (some root) none longR)
    (hlRank : RankWAVL shortL)
    (hdown : DownSpec longR) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r shortL longR) ops
        (.node root r shortL (truncate longR)) ev ∧ OpsFrom longR ops ∧ ops.length = downLength longR := by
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

theorem mixed21_down_second_child_high {root : Rat} {p : Nat}
    {shortL longR : Tree}
    (hp : 1 ≤ p)
    (hr : level longR + 2 = (p + 1) + 1)
    (hl : level shortL + 2 = (p + 1) + 1)
    (hlo : Ordered none (some root) shortL)
    (hro : Ordered (some root) none longR)
    (hrRank : RankWAVL longR)
    (hdown : DownSpec shortL) :
    ∃ ops ev,
      ValidNoRotationRun (.node root (p + 1) shortL longR) ops
        (.node root p (truncate shortL) longR) ev ∧
      OpsFrom shortL ops ∧
      Nonempty (DownBoundary
        (.node root (p + 1) shortL longR)
        (.node root p (truncate shortL) longR) ops) ∧ ops.length = downLength shortL := by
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

theorem mixed21_downSpec_high {root : Rat} {r : Nat} {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r shortL longR))
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hdownL : DownSpec shortL) (hdownR : DownSpec longR) :
    DownSpec (.node root r shortL longR) := by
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
    rw [hlenL, hlenR]
    rw [downLength_node_pos (k := root) (rank := r) (l := shortL) (u := longR) (by omega)]
    have hc : ¬ (level shortL = r ∧ level longR = r) := by
      intro h
      omega
    rw [ite_eq_right hc] <;> omega

theorem mixed12_up_short_child_high {root : Rat} {p : Nat}
    {longL shortR : Tree}
    (hp : 1 ≤ p)
    (hl : level longL = p)
    (hs : level shortR = p)
    (hlo : Ordered none (some root) longL)
    (hso : Ordered (some root) none shortR)
    (hlRank : RankWAVL longL)
    (hup : UpSpec shortR) :
    ∃ ops ev,
      StableValidRun (p + 1)
        (.node root p longL (truncate shortR)) ops
        (.node root p longL shortR) ev ∧ OpsFrom shortR ops ∧ ops.length = upLength shortR := by
  rcases hup with ⟨ops, events, hrun, hops, hboundary, hlen⟩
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
  have hlEdge : edge (p + 1) longL := by
    unfold edge
    left
    omega
  have hstartOrdered : Ordered (some root) none (truncate shortR) :=
    ordered_truncate_valid hso
  have hstartLevel : level (truncate shortR) + 1 = p := by
    have ht := truncate_level shortR
    omega
  have hpreAbove := opsFrom_above hpreFrom hso
  have hpostAbove := opsFrom_above hpostFrom hso
  have hboundaryAbove : root < opKey hb.boundaryOp :=
    ordered_keys_above hso (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered (some root) none hb.before := by
    apply hpre.toValid.ordered_of_within hstartOrdered
    intro op hmem
    exact keyWithin_above (hpreAbove op hmem)
  have hbeforeLevel : level hb.before + 1 = p := by
    rw [hpre.end]
    exact hstartLevel
  have hafterLevel : level hb.after = p := by
    have h := hb.riseOnce
    omega
  have hafterOrdered : Ordered (some root) none hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_above hboundaryAbove)
  have hpreEdge : ∀ c, level c = level (truncate shortR) →
      edge (p + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_right_stop_stable hpre hpreAbove hstartOrdered hlRank hlo
      hlNonNil hpreEdge hlEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (p + 1) hb.before := by
    unfold edge
    right
    omega
  have hafterEdge : edge (p + 1) hb.after := by
    unfold edge
    left
    omega
  have hparentBefore : WAVL (.node root p longL hb.before) :=
    wavl_parent hlRank hstep.beforeValid.1 hlo hpreOrdered
      hlEdge hbeforeEdge (Or.inl hlNonNil)
  have hparentAfter : WAVL (.node root p longL hb.after) :=
    wavl_parent hlRank hstep.afterValid.1 hlo hafterOrdered
      hlEdge hafterEdge (Or.inl hlNonNil)
  have hriseStep : level hb.after = level hb.before + 1 := by omega
  rcases boundary_rise_is_insert hstep hriseStep with
    ⟨key, hoperation, hchildInsert⟩
  have hboundaryKey : root < key := by
    simpa [hoperation, opKey] using hboundaryAbove
  have hbranch : insertBranch p longL hb.after = .stop :=
    insert_stop_of_edges hlEdge hafterEdge
  have hparentStep : ValidNoRotationStep
      (.node root p longL hb.before) hb.boundaryOp
      (.node root p longL hb.after)
      (boundaryEvents ++ [.insertStop root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.rightStop hboundaryKey hchildInsert hbranch),
      hparentBefore, hparentAfter⟩
  have hsingle : StableValidRun (p + 1)
      (.node root p longL hb.before) [hb.boundaryOp]
      (.node root p longL hb.after)
      (boundaryEvents ++ [.insertStop root]) := by
    simpa using StableValidRun.cons hparentStep (by rfl)
      (StableValidRun.nil (n := p + 1) hparentAfter rfl)
  have hpostEdge : ∀ c, level c = level hb.after → edge (p + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_right_stop_stable hpost hpostAbove hafterOrdered hlRank hlo
      hlNonNil hpostEdge hlEdge with ⟨postParentEvents, hpostParent⟩
  have hcombined := hpreParent.append (hsingle.append hpostParent)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.insertStop root] ++ postParentEvents),
    ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · rw [← hb.split]
    exact hlen

theorem mixed12_up_long_child_high {root : Rat} {p : Nat}
    {longL shortR : Tree}
    (hp : 1 ≤ p)
    (hl : level longL = p + 1)
    (hs : level shortR = p)
    (hlo : Ordered none (some root) longL)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hup : UpSpec longL) :
    ∃ ops ev,
      ValidNoRotationRun (.node root p (truncate longL) shortR) ops
        (.node root (p + 1) longL shortR) ev ∧
      OpsFrom longL ops ∧
      Nonempty (UpBoundary
        (.node root p (truncate longL) shortR)
        (.node root (p + 1) longL shortR) ops) ∧ ops.length = upLength longL := by
  rcases hup with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hlnil, _⟩
    subst longL
    simp [level] at hl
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
  have hsOldEdge : edge (p + 1) shortR := by
    unfold edge
    left
    omega
  have hsNewEdge : edge ((p + 1) + 1) shortR := by
    unfold edge
    right
    omega
  have hstartOrdered : Ordered none (some root) (truncate longL) :=
    ordered_truncate_valid hlo
  have hstartLevel : level (truncate longL) = p := by
    have ht := truncate_level longL
    omega
  have hpreBelow := opsFrom_below hpreFrom hlo
  have hpostBelow := opsFrom_below hpostFrom hlo
  have hboundaryBelow : opKey hb.boundaryOp < root :=
    ordered_keys_below hlo (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered none (some root) hb.before := by
    apply hpre.toValid.ordered_of_within hstartOrdered
    intro op hmem
    exact keyWithin_below (hpreBelow op hmem)
  have hbeforeLevel : level hb.before = p := by
    rw [hpre.end]
    exact hstartLevel
  have hafterLevel : level hb.after = p + 1 := by
    have h := hb.riseOnce
    omega
  have hafterOrdered : Ordered none (some root) hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_below hboundaryBelow)
  have hpreEdge : ∀ c, level c = level (truncate longL) →
      edge (p + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_left_stop_stable hpre hpreBelow hstartOrdered hsRank hso
      hsNonNil hpreEdge hsOldEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (p + 1) hb.before := by
    unfold edge
    left
    omega
  have hafterEdge : edge ((p + 1) + 1) hb.after := by
    unfold edge
    left
    omega
  have hparentBefore : WAVL (.node root p hb.before shortR) :=
    wavl_parent hstep.beforeValid.1 hsRank hpreOrdered hso
      hbeforeEdge hsOldEdge (Or.inr hsNonNil)
  have hparentAfter : WAVL (.node root (p + 1) hb.after shortR) :=
    wavl_parent hstep.afterValid.1 hsRank hafterOrdered hso
      hafterEdge hsNewEdge (Or.inr hsNonNil)
  have hriseStep : level hb.after = level hb.before + 1 := by omega
  rcases boundary_rise_is_insert hstep hriseStep with
    ⟨key, hoperation, hchildInsert⟩
  have hboundaryKey : key < root := by
    simpa [hoperation, opKey] using hboundaryBelow
  have hbranch : insertBranch p hb.after shortR = .promote :=
    insertBranch_promote_left hafterLevel (by omega)
  have hparentStep : ValidNoRotationStep
      (.node root p hb.before shortR) hb.boundaryOp
      (.node root (p + 1) hb.after shortR)
      (boundaryEvents ++ [.promote root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote hboundaryKey hchildInsert hbranch),
      hparentBefore, hparentAfter⟩
  have hpostEdge : ∀ c, level c = level hb.after →
      edge ((p + 1) + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_left_stop_stable hpost hpostBelow hafterOrdered hsRank hso
      hsNonNil hpostEdge hsNewEdge with ⟨postParentEvents, hpostParent⟩
  have hsingle : ValidNoRotationRun
      (.node root p hb.before shortR) [hb.boundaryOp]
      (.node root (p + 1) hb.after shortR)
      (boundaryEvents ++ [.promote root]) := by
    simpa using ValidNoRotationRun.cons hparentStep
      (ValidNoRotationRun.nil hparentAfter)
  have hcombined := hpreParent.toValid.append
    (hsingle.append hpostParent.toValid)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.promote root] ++ postParentEvents),
    ?_, ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · refine ⟨{
      preOps := hb.preOps, boundaryOp := hb.boundaryOp,
      postOps := hb.postOps,
      before := .node root p hb.before shortR,
      after := .node root (p + 1) hb.after shortR,
      split := rfl, prefixRun := ⟨preParentEvents, hpreParent⟩,
      boundaryStep := ⟨boundaryEvents ++ [.promote root], hparentStep⟩,
      suffixRun := ⟨postParentEvents, hpostParent⟩,
      riseOnce := by rfl }⟩
  · rw [← hb.split]
    exact hlen

theorem mixed12_upSpec_high {root : Rat} {r : Nat} {longL shortR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r longL shortR))
    (hl : level longL = r)
    (hs : level shortR + 2 = r + 1)
    (hupL : UpSpec longL) (hupR : UpSpec shortR) :
    UpSpec (.node root r longL shortR) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) longL := hT.2.2.1
  have hso : Ordered (some root) none shortR := hT.2.2.2
  have htruncOrdered : Ordered none (some root) (truncate longL) :=
    ordered_truncate_valid hlo
  have htruncRank : RankWAVL (truncate longL) :=
    rankAVL_wavl (truncate_valid (avl_left_valid hT)).1
  have htruncLevel : level (truncate longL) = p := by
    have ht := truncate_level longL
    dsimp [p]
    omega
  have hsLevel : level shortR = p := by dsimp [p]; omega
  rcases mixed12_up_short_child_high hp htruncLevel hsLevel
      htruncOrdered hso htruncRank hupR with
    ⟨opsR, evR, hfirst, hopsR, hlenR⟩
  have hsRank : RankWAVL shortR :=
    rankAVL_wavl (avl_right_valid hT).1
  have hlLevel : level longL = p + 1 := by omega
  rcases mixed12_up_long_child_high hp hlLevel hsLevel
      hlo hso hsRank hupL with
    ⟨opsL, evL, hsecond, hopsL, hboundaryL, hlenL⟩
  rw [hrEq] at hsecond hboundaryL
  have hcombined := hfirst.toValid.append hsecond
  have htarget : truncate (.node root r longL shortR) =
      .node root p (truncate longL) (truncate shortR) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (truncate (.node root r longL shortR))
      (opsR ++ opsL) (.node root r longL shortR) (evR ++ evL) := by
    rw [htarget]
    exact hcombined
  have hscope : OpsFrom (.node root r longL shortR) (opsR ++ opsL) :=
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
    prefixRun := ?_,
    boundaryStep := hb.boundaryStep,
    suffixRun := hb.suffixRun,
    riseOnce := ?_ }⟩
  · calc
      opsR ++ opsL =
          opsR ++ (hb.preOps ++ hb.boundaryOp :: hb.postOps) :=
        congrArg (opsR ++ ·) hb.split
      _ = (opsR ++ hb.preOps) ++ hb.boundaryOp :: hb.postOps := by
        rw [List.append_assoc]
  · rw [htarget]
    exact ⟨evR ++ preEvents, hprefix⟩
  · rw [htarget]
    exact hb.riseOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR]
    rw [upLength_node_pos (k := root) (rank := r) (l := longL) (u := shortR) (by omega)] <;> omega

theorem mixed21_up_short_child_high {root : Rat} {p : Nat}
    {shortL longR : Tree}
    (hp : 1 ≤ p)
    (hr : level longR = p)
    (hl : level shortL = p)
    (hro : Ordered (some root) none longR)
    (hlo : Ordered none (some root) shortL)
    (hrRank : RankWAVL longR)
    (hup : UpSpec shortL) :
    ∃ ops ev,
      StableValidRun (p + 1)
        (.node root p (truncate shortL) longR) ops
        (.node root p shortL longR) ev ∧ OpsFrom shortL ops ∧ ops.length = upLength shortL := by
  rcases hup with ⟨ops, events, hrun, hops, hboundary, hlen⟩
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
  have hrEdge : edge (p + 1) longR := by
    unfold edge
    left
    omega
  have hstartOrdered : Ordered none (some root) (truncate shortL) :=
    ordered_truncate_valid hlo
  have hstartLevel : level (truncate shortL) + 1 = p := by
    have ht := truncate_level shortL
    omega
  have hpreBelow := opsFrom_below hpreFrom hlo
  have hpostBelow := opsFrom_below hpostFrom hlo
  have hboundaryBelow : opKey hb.boundaryOp < root :=
    ordered_keys_below hlo (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered none (some root) hb.before := by
    apply hpre.toValid.ordered_of_within hstartOrdered
    intro op hmem
    exact keyWithin_below (hpreBelow op hmem)
  have hbeforeLevel : level hb.before + 1 = p := by
    rw [hpre.end]
    exact hstartLevel
  have hafterLevel : level hb.after = p := by
    have h := hb.riseOnce
    omega
  have hafterOrdered : Ordered none (some root) hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_below hboundaryBelow)
  have hpreEdge : ∀ c, level c = level (truncate shortL) →
      edge (p + 1) c := by
    intro c hc
    unfold edge
    right
    omega
  rcases lift_left_stop_stable hpre hpreBelow hstartOrdered hrRank hro
      hrNonNil hpreEdge hrEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (p + 1) hb.before := by
    unfold edge
    right
    omega
  have hafterEdge : edge (p + 1) hb.after := by
    unfold edge
    left
    omega
  have hparentBefore : WAVL (.node root p hb.before longR) :=
    wavl_parent hstep.beforeValid.1 hrRank hpreOrdered hro
      hbeforeEdge hrEdge (Or.inr hrNonNil)
  have hparentAfter : WAVL (.node root p hb.after longR) :=
    wavl_parent hstep.afterValid.1 hrRank hafterOrdered hro
      hafterEdge hrEdge (Or.inr hrNonNil)
  have hriseStep : level hb.after = level hb.before + 1 := by omega
  rcases boundary_rise_is_insert hstep hriseStep with
    ⟨key, hoperation, hchildInsert⟩
  have hboundaryKey : key < root := by
    simpa [hoperation, opKey] using hboundaryBelow
  have hbranch : insertBranch p hb.after longR = .stop :=
    insert_stop_of_edges hafterEdge hrEdge
  have hparentStep : ValidNoRotationStep
      (.node root p hb.before longR) hb.boundaryOp
      (.node root p hb.after longR)
      (boundaryEvents ++ [.insertStop root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.leftStop hboundaryKey hchildInsert hbranch),
      hparentBefore, hparentAfter⟩
  have hsingle : StableValidRun (p + 1)
      (.node root p hb.before longR) [hb.boundaryOp]
      (.node root p hb.after longR)
      (boundaryEvents ++ [.insertStop root]) := by
    simpa using StableValidRun.cons hparentStep (by rfl)
      (StableValidRun.nil (n := p + 1) hparentAfter rfl)
  have hpostEdge : ∀ c, level c = level hb.after → edge (p + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_left_stop_stable hpost hpostBelow hafterOrdered hrRank hro
      hrNonNil hpostEdge hrEdge with ⟨postParentEvents, hpostParent⟩
  have hcombined := hpreParent.append (hsingle.append hpostParent)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.insertStop root] ++ postParentEvents),
    ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · rw [← hb.split]
    exact hlen

theorem mixed21_up_long_child_high {root : Rat} {p : Nat}
    {shortL longR : Tree}
    (hp : 1 ≤ p)
    (hr : level longR = p + 1)
    (hl : level shortL = p)
    (hro : Ordered (some root) none longR)
    (hlo : Ordered none (some root) shortL)
    (hlRank : RankWAVL shortL)
    (hup : UpSpec longR) :
    ∃ ops ev,
      ValidNoRotationRun (.node root p shortL (truncate longR)) ops
        (.node root (p + 1) shortL longR) ev ∧
      OpsFrom longR ops ∧
      Nonempty (UpBoundary
        (.node root p shortL (truncate longR))
        (.node root (p + 1) shortL longR) ops) ∧ ops.length = upLength longR := by
  rcases hup with ⟨ops, events, hrun, hops, hboundary, hlen⟩
  rcases hboundary with hnil | hnonempty
  · rcases hnil with ⟨hlnil, _⟩
    subst longR
    simp [level] at hr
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
  have hlOldEdge : edge (p + 1) shortL := by
    unfold edge
    left
    omega
  have hlNewEdge : edge ((p + 1) + 1) shortL := by
    unfold edge
    right
    omega
  have hstartOrdered : Ordered (some root) none (truncate longR) :=
    ordered_truncate_valid hro
  have hstartLevel : level (truncate longR) = p := by
    have ht := truncate_level longR
    omega
  have hpreAbove := opsFrom_above hpreFrom hro
  have hpostAbove := opsFrom_above hpostFrom hro
  have hboundaryAbove : root < opKey hb.boundaryOp :=
    ordered_keys_above hro (opKey hb.boundaryOp) hboundaryFrom
  have hpreOrdered : Ordered (some root) none hb.before := by
    apply hpre.toValid.ordered_of_within hstartOrdered
    intro op hmem
    exact keyWithin_above (hpreAbove op hmem)
  have hbeforeLevel : level hb.before = p := by
    rw [hpre.end]
    exact hstartLevel
  have hafterLevel : level hb.after = p + 1 := by
    have h := hb.riseOnce
    omega
  have hafterOrdered : Ordered (some root) none hb.after :=
    hstep.step.ordered hpreOrdered (keyWithin_above hboundaryAbove)
  have hpreEdge : ∀ c, level c = level (truncate longR) →
      edge (p + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_right_stop_stable hpre hpreAbove hstartOrdered hlRank hlo
      hlNonNil hpreEdge hlOldEdge with ⟨preParentEvents, hpreParent⟩
  have hbeforeEdge : edge (p + 1) hb.before := by
    unfold edge
    left
    omega
  have hafterEdge : edge ((p + 1) + 1) hb.after := by
    unfold edge
    left
    omega
  have hparentBefore : WAVL (.node root p shortL hb.before) :=
    wavl_parent hlRank hstep.beforeValid.1 hlo hpreOrdered
      hlOldEdge hbeforeEdge (Or.inl hlNonNil)
  have hparentAfter : WAVL (.node root (p + 1) shortL hb.after) :=
    wavl_parent hlRank hstep.afterValid.1 hlo hafterOrdered
      hlNewEdge hafterEdge (Or.inl hlNonNil)
  have hriseStep : level hb.after = level hb.before + 1 := by omega
  rcases boundary_rise_is_insert hstep hriseStep with
    ⟨key, hoperation, hchildInsert⟩
  have hboundaryKey : root < key := by
    simpa [hoperation, opKey] using hboundaryAbove
  have hbranch : insertBranch p shortL hb.after = .promote :=
    insertBranch_promote_right hafterLevel (by omega)
  have hparentStep : ValidNoRotationStep
      (.node root p shortL hb.before) hb.boundaryOp
      (.node root (p + 1) shortL hb.after)
      (boundaryEvents ++ [.promote root]) := by
    rw [hoperation]
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.rightPromote hboundaryKey hchildInsert hbranch),
      hparentBefore, hparentAfter⟩
  have hpostEdge : ∀ c, level c = level hb.after →
      edge ((p + 1) + 1) c := by
    intro c hc
    unfold edge
    left
    omega
  rcases lift_right_stop_stable hpost hpostAbove hafterOrdered hlRank hlo
      hlNonNil hpostEdge hlNewEdge with ⟨postParentEvents, hpostParent⟩
  have hsingle : ValidNoRotationRun
      (.node root p shortL hb.before) [hb.boundaryOp]
      (.node root (p + 1) shortL hb.after)
      (boundaryEvents ++ [.promote root]) := by
    simpa using ValidNoRotationRun.cons hparentStep
      (ValidNoRotationRun.nil hparentAfter)
  have hcombined := hpreParent.toValid.append
    (hsingle.append hpostParent.toValid)
  refine ⟨hb.preOps ++ hb.boundaryOp :: hb.postOps,
    preParentEvents ++ (boundaryEvents ++ [.promote root] ++ postParentEvents),
    ?_, ?_, ?_, ?_⟩
  · simpa using hcombined
  · rw [← hb.split]
    exact hops
  · refine ⟨{
      preOps := hb.preOps, boundaryOp := hb.boundaryOp,
      postOps := hb.postOps,
      before := .node root p shortL hb.before,
      after := .node root (p + 1) shortL hb.after,
      split := rfl, prefixRun := ⟨preParentEvents, hpreParent⟩,
      boundaryStep := ⟨boundaryEvents ++ [.promote root], hparentStep⟩,
      suffixRun := ⟨postParentEvents, hpostParent⟩,
      riseOnce := by rfl }⟩
  · rw [← hb.split]
    exact hlen

theorem mixed21_upSpec_high {root : Rat} {r : Nat} {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r shortL longR))
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hupL : UpSpec shortL) (hupR : UpSpec longR) :
    UpSpec (.node root r shortL longR) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) shortL := hT.2.2.1
  have hro : Ordered (some root) none longR := hT.2.2.2
  have htruncOrdered : Ordered (some root) none (truncate longR) :=
    ordered_truncate_valid hro
  have htruncRank : RankWAVL (truncate longR) :=
    rankAVL_wavl (truncate_valid (avl_right_valid hT)).1
  have htruncLevel : level (truncate longR) = p := by
    have ht := truncate_level longR
    dsimp [p]
    omega
  have hlLevel : level shortL = p := by dsimp [p]; omega
  rcases mixed21_up_short_child_high hp htruncLevel hlLevel
      htruncOrdered hlo htruncRank hupL with
    ⟨opsL, evL, hfirst, hopsL, hlenL⟩
  have hlRank : RankWAVL shortL :=
    rankAVL_wavl (avl_left_valid hT).1
  have hsLevel : level longR = p + 1 := by omega
  rcases mixed21_up_long_child_high hp hsLevel hlLevel
      hro hlo hlRank hupR with
    ⟨opsR, evR, hsecond, hopsR, hboundaryR, hlenR⟩
  rw [hrEq] at hsecond hboundaryR
  have hcombined := hfirst.toValid.append hsecond
  have htarget : truncate (.node root r shortL longR) =
      .node root p (truncate shortL) (truncate longR) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (truncate (.node root r shortL longR))
      (opsL ++ opsR) (.node root r shortL longR) (evL ++ evR) := by
    rw [htarget]
    exact hcombined
  have hscope : OpsFrom (.node root r shortL longR) (opsL ++ opsR) :=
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
    prefixRun := ?_,
    boundaryStep := hb.boundaryStep,
    suffixRun := hb.suffixRun,
    riseOnce := ?_ }⟩
  · calc
      opsL ++ opsR =
          opsL ++ (hb.preOps ++ hb.boundaryOp :: hb.postOps) :=
        congrArg (opsL ++ ·) hb.split
      _ = (opsL ++ hb.preOps) ++ hb.boundaryOp :: hb.postOps := by
        rw [List.append_assoc]
  · rw [htarget]
    exact ⟨evL ++ preEvents, hprefix⟩
  · rw [htarget]
    exact hb.riseOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR]
    rw [upLength_node_pos (k := root) (rank := r) (l := shortL) (u := longR) (by omega)] <;> omega

theorem both11_down_left_first {root : Rat} {r : Nat}
    {l shortR : Tree}
    (hr : 1 ≤ r)
    (hl : level l = r)
    (hs : level shortR = r)
    (hlo : Ordered none (some root) l)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hdown : DownSpec l) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r l shortR) ops
        (.node root r (truncate l) shortR) ev ∧ OpsFrom l ops ∧ ops.length = downLength l := by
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

theorem both11_downSpec_high {root : Rat} {r : Nat} {l u : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (hdownL : DownSpec l) (hdownR : DownSpec u)
    (hdownTruncL : DownSpec (truncate l))
    (hupTruncL : UpSpec (truncate l)) :
    DownSpec (.node root r l u) := by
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
  rcases mixed21_up_short_child_high hp huTruncLevel hlTruncLevel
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
    rw [hlenL, hlenR, hlenDown, hlenUp]
    rw [downLength_node_pos (k := root) (rank := r) (l := l) (u := u) (by omega)]
    rw [ite_eq_left ⟨hl, hu⟩] <;> omega

theorem both11_upSpec_high {root : Rat} {r : Nat} {l u : Tree}
    (hr : 2 ≤ r)
    (hT : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (hupL : UpSpec l) (hupR : UpSpec u) :
    UpSpec (.node root r l u) := by
  let p := r - 1
  have hp : 1 ≤ p := by dsimp [p]; omega
  have hrEq : p + 1 = r := by dsimp [p]; omega
  have hlo : Ordered none (some root) l := hT.2.2.1
  have huo : Ordered (some root) none u := hT.2.2.2
  have huTruncO : Ordered (some root) none (truncate u) :=
    ordered_truncate_valid huo
  have huTruncRank : RankWAVL (truncate u) :=
    rankAVL_wavl (truncate_valid (avl_right_valid hT)).1
  have huTruncLevel : level (truncate u) = p := by
    have ht := truncate_level u
    dsimp [p]
    omega
  have hlLevel : level l = p + 1 := by omega
  rcases mixed12_up_long_child_high hp hlLevel huTruncLevel
      hlo huTruncO huTruncRank hupL with
    ⟨opsL, evL, hfirst, hopsL, hboundary, hlenL⟩
  rw [hrEq] at hfirst hboundary
  have hlRank : RankWAVL l := rankAVL_wavl (avl_left_valid hT).1
  rcases mixed12_up_short_child_high (by omega : 1 ≤ r) hl hu
      hlo huo hlRank hupR with
    ⟨opsR, evR, hsecond, hopsR, hlenR⟩
  have hpath := hfirst.append hsecond.toValid
  have htarget : truncate (.node root r l u) =
      .node root p (truncate l) (truncate u) := by
    rw [truncate_node_pos (by omega : 0 < r)]
  have hfull : ValidNoRotationRun (truncate (.node root r l u))
      (opsL ++ opsR) (.node root r l u) (evL ++ evR) := by
    rw [htarget]
    exact hpath
  have hscope : OpsFrom (.node root r l u) (opsL ++ opsR) :=
    opsFrom_append (opsFrom_left_parent hopsL)
      (opsFrom_right_parent hopsR)
  rcases hboundary with ⟨hb⟩
  rcases hb.suffixRun with ⟨postEvents, hpost⟩
  have hafterRoot : level hb.after = r + 1 := by
    have he := hb.riseOnce
    change level hb.after = (p + 1) + 1 at he
    omega
  rw [hafterRoot] at hpost
  have hsuffix := hpost.append hsecond
  refine ⟨opsL ++ opsR, evL ++ evR, hfull, hscope, Or.inr ?_, ?_⟩
  refine ⟨{
    preOps := hb.preOps,
    boundaryOp := hb.boundaryOp,
    postOps := hb.postOps ++ opsR,
    before := hb.before, after := hb.after,
    split := ?_,
    prefixRun := ?_,
    boundaryStep := hb.boundaryStep,
    suffixRun := ?_,
    riseOnce := ?_ }⟩
  · calc
      opsL ++ opsR =
          (hb.preOps ++ hb.boundaryOp :: hb.postOps) ++ opsR :=
        congrArg (· ++ opsR) hb.split
      _ = hb.preOps ++ hb.boundaryOp :: (hb.postOps ++ opsR) := by
        simp [List.append_assoc]
  · rw [htarget]
    exact hb.prefixRun
  · rw [hafterRoot]
    exact ⟨postEvents ++ evR, hsuffix⟩
  · rw [htarget]
    exact hb.riseOnce
  · simp only [List.length_append]
    rw [hlenL, hlenR]
    rw [upLength_node_pos (k := root) (rank := r) (l := l) (u := u) (by omega)] <;> omega

theorem both11_rank_one_downSpec_keys (leftKey root rightKey : Rat)
    (hleft : leftKey < root) (hright : root < rightKey) :
    DownSpec (.node root 1
      (.node leftKey 0 .nil .nil) (.node rightKey 0 .nil .nil)) := by
  let leftLeaf : Tree := .node leftKey 0 .nil .nil
  let rightLeaf : Tree := .node rightKey 0 .nil .nil
  have hstart : WAVL (.node root 1 leftLeaf rightLeaf) := by
    apply wavl_parent (wavl_leaf leftKey).1 (wavl_leaf rightKey).1
    · simp [Ordered, keyWithin, hleft]
    · simp [Ordered, keyWithin, hright]
    · unfold edge
      left
      rfl
    · unfold edge
      left
      rfl
    · right
      simp
  have hmiddle : WAVL (.node root 1 .nil rightLeaf) :=
    (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right root rightKey hright)).1
  have hfinish : WAVL (.node root 0 .nil .nil) := wavl_leaf root
  have hstop : deleteBranch 1 .nil rightLeaf = .stop := rfl
  have hfirst : ValidNoRotationStep
      (.node root 1 leftLeaf rightLeaf) (.delete leftKey)
      (.node root 1 .nil rightLeaf)
      [.rawDeleteLeaf leftKey, .deleteStop root] := by
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftStop hleft
        (NoRotationDelete.raw leftKey) hstop),
      hstart, hmiddle⟩
  have hsecond : ValidNoRotationStep
      (.node root 1 .nil rightLeaf) (.delete rightKey)
      (.node root 0 .nil .nil)
      [.rawDeleteLeaf rightKey, .specialLeafDemote root] := by
    exact ⟨NoRotationStep.delete
      (NoRotationDelete.rightSpecial hright
        (NoRotationDelete.raw rightKey) deleteBranch_special_leaf),
      hmiddle, hfinish⟩
  have hpre : StableValidRun 2
      (.node root 1 leftLeaf rightLeaf) [.delete leftKey]
      (.node root 1 .nil rightLeaf)
      [.rawDeleteLeaf leftKey, .deleteStop root] := by
    simpa using StableValidRun.cons (n := 2) hfirst rfl
      (StableValidRun.nil (n := 2) hmiddle rfl)
  change DownSpec (.node root 1 leftLeaf rightLeaf)
  refine ⟨[.delete leftKey, .delete rightKey],
    [.rawDeleteLeaf leftKey, .deleteStop root,
      .rawDeleteLeaf rightKey, .specialLeafDemote root], ?_, ?_, Or.inr ?_, ?_⟩
  · change ValidNoRotationRun (.node root 1 leftLeaf rightLeaf)
      [.delete leftKey, .delete rightKey] (.node root 0 .nil .nil)
      [.rawDeleteLeaf leftKey, .deleteStop root,
        .rawDeleteLeaf rightKey, .specialLeafDemote root]
    simpa using ValidNoRotationRun.cons hfirst
      (ValidNoRotationRun.cons hsecond (ValidNoRotationRun.nil hfinish))
  · simp [OpsFrom, opKey, keys, leftLeaf, rightLeaf]
  · refine ⟨{
      preOps := [.delete leftKey], boundaryOp := .delete rightKey,
      postOps := [],
      before := .node root 1 .nil rightLeaf,
      after := .node root 0 .nil .nil,
      split := rfl,
      prefixRun := ⟨[.rawDeleteLeaf leftKey, .deleteStop root], hpre⟩,
      boundaryStep := ⟨[.rawDeleteLeaf rightKey, .specialLeafDemote root],
        hsecond⟩,
      suffixRun := ?_, dropOnce := rfl }⟩
    exact ⟨[], StableValidRun.nil hfinish rfl⟩
  · simp [downLength, truncate, level, leftLeaf, rightLeaf]

theorem both11_rank_one_upSpec_keys (leftKey root rightKey : Rat)
    (hleft : leftKey < root) (hright : root < rightKey) :
    UpSpec (.node root 1
      (.node leftKey 0 .nil .nil) (.node rightKey 0 .nil .nil)) := by
  let leftLeaf : Tree := .node leftKey 0 .nil .nil
  let rightLeaf : Tree := .node rightKey 0 .nil .nil
  have hstart : WAVL (.node root 0 .nil .nil) := wavl_leaf root
  have hmiddle : WAVL (.node root 1 leftLeaf .nil) :=
    (avl_iff_wavl_no22.mp (mixed_rank_one_avl leftKey root hleft)).1
  have hfinish : WAVL (.node root 1 leftLeaf rightLeaf) := by
    apply wavl_parent (wavl_leaf leftKey).1 (wavl_leaf rightKey).1
    · simp [Ordered, keyWithin, hleft]
    · simp [Ordered, keyWithin, hright]
    · unfold edge
      left
      rfl
    · unfold edge
      left
      rfl
    · right
      simp
  have hpromote : insertBranch 0 leftLeaf .nil = .promote := rfl
  have hstop : insertBranch 1 leftLeaf rightLeaf = .stop := rfl
  have hfirst : ValidNoRotationStep
      (.node root 0 .nil .nil) (.insert leftKey)
      (.node root 1 leftLeaf .nil)
      [.rawInsert leftKey, .promote root] := by
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote hleft
        (NoRotationInsert.raw leftKey) hpromote),
      hstart, hmiddle⟩
  have hsecond : ValidNoRotationStep
      (.node root 1 leftLeaf .nil) (.insert rightKey)
      (.node root 1 leftLeaf rightLeaf)
      [.rawInsert rightKey, .insertStop root] := by
    exact ⟨NoRotationStep.insert
      (NoRotationInsert.rightStop hright
        (NoRotationInsert.raw rightKey) hstop),
      hmiddle, hfinish⟩
  have hpost : StableValidRun 2
      (.node root 1 leftLeaf .nil) [.insert rightKey]
      (.node root 1 leftLeaf rightLeaf)
      [.rawInsert rightKey, .insertStop root] := by
    simpa using StableValidRun.cons (n := 2) hsecond rfl
      (StableValidRun.nil (n := 2) hfinish rfl)
  change UpSpec (.node root 1 leftLeaf rightLeaf)
  refine ⟨[.insert leftKey, .insert rightKey],
    [.rawInsert leftKey, .promote root,
      .rawInsert rightKey, .insertStop root], ?_, ?_, Or.inr ?_, ?_⟩
  · change ValidNoRotationRun (.node root 0 .nil .nil)
      [.insert leftKey, .insert rightKey] (.node root 1 leftLeaf rightLeaf)
      [.rawInsert leftKey, .promote root,
        .rawInsert rightKey, .insertStop root]
    simpa using ValidNoRotationRun.cons hfirst
      (ValidNoRotationRun.cons hsecond (ValidNoRotationRun.nil hfinish))
  · simp [OpsFrom, opKey, keys, leftLeaf, rightLeaf]
  · refine ⟨{
      preOps := [], boundaryOp := .insert leftKey,
      postOps := [.insert rightKey],
      before := .node root 0 .nil .nil,
      after := .node root 1 leftLeaf .nil,
      split := rfl,
      prefixRun := ⟨[], StableValidRun.nil hstart rfl⟩,
      boundaryStep := ⟨[.rawInsert leftKey, .promote root], hfirst⟩,
      suffixRun := ⟨[.rawInsert rightKey, .insertStop root], hpost⟩,
      riseOnce := rfl }⟩
  · simp [upLength, size, truncate, leftLeaf, rightLeaf]

theorem mixed12_rank_one_specs {root : Rat} {longL shortR : Tree}
    (hT : AVL (.node root 1 longL shortR))
    (hl : level longL = 1)
    (hs : level shortR + 2 = 2) :
    DownSpec (.node root 1 longL shortR) ∧
      UpSpec (.node root 1 longL shortR) := by
  have hshort : shortR = .nil := level_zero_nil (by omega)
  rcases wavl_level_one_leaf (rankAVL_wavl (avl_left_valid hT).1) hl with
    ⟨childKey, hlong⟩
  subst longL
  subst shortR
  have hkey : childKey < root := by
    have ho := hT.2.2.1
    simpa [Ordered, keyWithin] using ho.1.2 root rfl
  exact ⟨mixed_rank_one_downSpec_left childKey root hkey,
    mixed_rank_one_upSpec_left childKey root hkey⟩

theorem mixed21_rank_one_specs {root : Rat} {shortL longR : Tree}
    (hT : AVL (.node root 1 shortL longR))
    (hl : level shortL + 2 = 2)
    (hr : level longR = 1) :
    DownSpec (.node root 1 shortL longR) ∧
      UpSpec (.node root 1 shortL longR) := by
  have hshort : shortL = .nil := level_zero_nil (by omega)
  rcases wavl_level_one_leaf (rankAVL_wavl (avl_right_valid hT).1) hr with
    ⟨childKey, hlong⟩
  subst shortL
  subst longR
  have hkey : root < childKey := by
    have ho := hT.2.2.2
    simpa [Ordered, keyWithin] using ho.1.1 root rfl
  exact ⟨mixed_rank_one_downSpec_right root childKey hkey,
    mixed_rank_one_upSpec_right root childKey hkey⟩

theorem mixed12_downSpec {root : Rat} {r : Nat} {longL shortR : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r longL shortR))
    (hl : level longL = r)
    (hs : level shortR + 2 = r + 1)
    (hdownL : DownSpec longL) (hdownR : DownSpec shortR) :
    DownSpec (.node root r longL shortR) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hs ⊢
    exact (mixed12_rank_one_specs hT hl hs).1
  · exact mixed12_downSpec_high (by omega) hT hl hs hdownL hdownR

theorem mixed12_upSpec {root : Rat} {r : Nat} {longL shortR : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r longL shortR))
    (hl : level longL = r)
    (hs : level shortR + 2 = r + 1)
    (hupL : UpSpec longL) (hupR : UpSpec shortR) :
    UpSpec (.node root r longL shortR) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hs ⊢
    exact (mixed12_rank_one_specs hT hl hs).2
  · exact mixed12_upSpec_high (by omega) hT hl hs hupL hupR

theorem mixed21_downSpec {root : Rat} {r : Nat} {shortL longR : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r shortL longR))
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hdownL : DownSpec shortL) (hdownR : DownSpec longR) :
    DownSpec (.node root r shortL longR) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hs ⊢
    exact (mixed21_rank_one_specs hT hl hs).1
  · exact mixed21_downSpec_high (by omega) hT hl hs hdownL hdownR

theorem mixed21_upSpec {root : Rat} {r : Nat} {shortL longR : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r shortL longR))
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hupL : UpSpec shortL) (hupR : UpSpec longR) :
    UpSpec (.node root r shortL longR) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hs ⊢
    exact (mixed21_rank_one_specs hT hl hs).2
  · exact mixed21_upSpec_high (by omega) hT hl hs hupL hupR

theorem both11_rank_one_specs {root : Rat} {l u : Tree}
    (hT : AVL (.node root 1 l u))
    (hl : level l = 1) (hu : level u = 1) :
    DownSpec (.node root 1 l u) ∧ UpSpec (.node root 1 l u) := by
  rcases wavl_level_one_leaf (rankAVL_wavl (avl_left_valid hT).1) hl with
    ⟨leftKey, hleftShape⟩
  rcases wavl_level_one_leaf (rankAVL_wavl (avl_right_valid hT).1) hu with
    ⟨rightKey, hrightShape⟩
  subst l
  subst u
  have hleft : leftKey < root := by
    have ho := hT.2.2.1
    simpa [Ordered, keyWithin] using ho.1.2 root rfl
  have hright : root < rightKey := by
    have ho := hT.2.2.2
    simpa [Ordered, keyWithin] using ho.1.1 root rfl
  exact ⟨both11_rank_one_downSpec_keys leftKey root rightKey hleft hright,
    both11_rank_one_upSpec_keys leftKey root rightKey hleft hright⟩

theorem both11_downSpec {root : Rat} {r : Nat} {l u : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (hdownL : DownSpec l) (hdownR : DownSpec u)
    (hdownTruncL : DownSpec (truncate l))
    (hupTruncL : UpSpec (truncate l)) :
    DownSpec (.node root r l u) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hu ⊢
    exact (both11_rank_one_specs hT hl hu).1
  · exact both11_downSpec_high (by omega) hT hl hu
      hdownL hdownR hdownTruncL hupTruncL

theorem both11_upSpec {root : Rat} {r : Nat} {l u : Tree}
    (hr : 1 ≤ r)
    (hT : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (hupL : UpSpec l) (hupR : UpSpec u) :
    UpSpec (.node root r l u) := by
  by_cases hsmall : r = 1
  · rw [hsmall] at hT hl hu ⊢
    exact (both11_rank_one_specs hT hl hu).2
  · exact both11_upSpec_high (by omega) hT hl hu hupL hupR

end WAVLTree.Counted
