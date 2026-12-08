import WAVLTree.FlexibleShiftBranches

namespace WAVLTree.Raising
open Flexible

/-- Quantitative certificate for a single root drop with arbitrary endpoint.
It retains the original key operations, their validity, and their scope. -/
def RootDropProgram (start finish : Tree) (cost : Nat) : Prop :=
  ∃ ops ev, ValidNoRotationRun start ops finish ev ∧ OpsFrom start ops ∧
    ((start = .nil ∧ ops = []) ∨ Nonempty (DownBoundary start finish ops)) ∧
    ops.length = cost

theorem mixed12_down_first_child_high {cost : Nat} {finish : Tree} {root : Rat} {r : Nat}
    {l shortR : Tree}
    (hr : 2 ≤ r)
    (hl : level l = r)
    (hs : level shortR + 2 = r + 1)
    (hlo : Ordered none (some root) l)
    (hso : Ordered (some root) none shortR)
    (hsRank : RankWAVL shortR)
    (hdown : RootDropProgram l finish cost) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r l shortR) ops
        (.node root r (finish) shortR) ev ∧ OpsFrom l ops ∧ ops.length = cost := by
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

theorem mixed21_down_first_child_high {cost : Nat} {finish : Tree} {root : Rat} {r : Nat}
    {shortL longR : Tree}
    (hr : 2 ≤ r)
    (hl : level shortL + 2 = r + 1)
    (hs : level longR = r)
    (hlo : Ordered none (some root) shortL)
    (hso : Ordered (some root) none longR)
    (hlRank : RankWAVL shortL)
    (hdown : RootDropProgram longR finish cost) :
    ∃ ops ev,
      StableValidRun (r + 1) (.node root r shortL longR) ops
        (.node root r shortL (finish)) ev ∧ OpsFrom longR ops ∧ ops.length = cost := by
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

end WAVLTree.Raising
