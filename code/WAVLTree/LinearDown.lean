import WAVLTree.PruningRelations
import WAVLTree.PruningDown

namespace WAVLTree.Extension

theorem delete_run_balance {start finish : Tree} {ks : List Rat} {ev : List Event}
    (run : ValidNoRotationRun start (ks.map Operation.delete) finish ev) :
    size finish + ks.length = size start := by
  induction ks generalizing start ev with
  | nil => cases run; simp
  | cons key ks ih =>
    cases run with
    | cons step rest =>
      cases step.step with
      | delete deletion =>
        have change := deletion.size_pred
        have balance := ih rest
        simp only [List.length_cons]
        omega

theorem append_down_boundary {start middle finish : Tree} {first second : List Operation}
    {events : List Event} (existsBoundary : Nonempty (DownBoundary start middle first))
    (suffix : StableValidRun (level middle) middle second finish events) :
    Nonempty (DownBoundary start finish (first++second)) := by
  obtain ⟨boundary⟩ := existsBoundary
  obtain ⟨oldEvents,oldSuffix⟩ := boundary.suffixRun
  have levelEq := oldSuffix.end
  have shifted : StableValidRun (level boundary.after) middle second finish events := by
    simpa only [levelEq] using suffix
  exact ⟨{
    preOps := boundary.preOps
    boundaryOp := boundary.boundaryOp
    postOps := boundary.postOps++second
    before := boundary.before
    after := boundary.after
    split := by
      calc
        first++second = (boundary.preOps++boundary.boundaryOp::boundary.postOps)++second :=
          congrArg (fun ops => ops++second) boundary.split
        _ = boundary.preOps++boundary.boundaryOp::(boundary.postOps++second) := by
          simp only [List.append_assoc,List.cons_append]
    prefixRun := boundary.prefixRun
    boundaryStep := boundary.boundaryStep
    suffixRun := ⟨_,oldSuffix.append shifted⟩
    dropOnce := boundary.dropOnce }⟩

/-- Finish a deletion-only pruned Down with one globally scheduled
insertion extension. The extension has the same root level throughout. -/
theorem complete_pruned_down {a c : Tree} (valid : AVL a) (current : AVL c)
    (pruned : RankPruned (truncate a) c) (sameLevel : level c = level (truncate a))
    {deleted : List Rat} {deleteEvents : List Event}
    (deletion : ValidNoRotationRun a (deleted.map Operation.delete) c deleteEvents)
    (deleteScope : OpsFrom a (deleted.map Operation.delete))
    (boundary : (a = .nil ∧ deleted = []) ∨ Nonempty (DownBoundary a c (deleted.map Operation.delete))) :
    ∃ ops events, ValidNoRotationRun a ops (truncate a) events ∧ OpsFrom a ops ∧
      ((a = .nil ∧ ops = []) ∨ Nonempty (DownBoundary a (truncate a) ops)) ∧
      ops.length ≤ 2 * size a := by
  have target := truncate_valid valid
  have currentWAVL : WAVL c := ⟨rankAVL_wavl current.1,current.2⟩
  obtain ⟨inserted,insertEvents,insertion⟩ := avl_extension_run target pruned currentWAVL
  have stable := insertion.toStable_of_level_eq sameLevel
  have insertScope : OpsFrom a (inserted.map Operation.insert) := by
    intro op member
    obtain ⟨key,keyMember,rfl⟩ := List.mem_map.mp member
    exact keys_truncate_subset a key (insertion.inserted_mem key keyMember)
  have dbalance := delete_run_balance deletion
  have ibalance := insertion.length_balance
  have sizeBound := size_truncate_le a
  refine ⟨(deleted.map Operation.delete)++(inserted.map Operation.insert),_,
    deletion.append insertion.toValid,opsFrom_append deleteScope insertScope,?_,?_⟩
  · rcases boundary with empty | down
    · rcases empty with ⟨an,dn⟩
      have insEmpty : inserted=[] := by
        rw [an] at ibalance
        simp only [truncate,size] at ibalance
        have zero : inserted.length=0 := by omega
        cases inserted with
        | nil => rfl
        | cons key ks => simp at zero
      exact Or.inl ⟨an,by simp [dn,insEmpty]⟩
    · exact Or.inr (append_down_boundary down stable)
  · simp only [List.length_append,List.length_map]
    omega

theorem complete_pruned_down_program {a c : Tree} (valid : AVL a) (current : AVL c)
    (pruned : RankPruned (truncate a) c) (sameLevel : level c = level (truncate a))
    {deleted : List Rat} {deleteEvents : List Event}
    (deletion : ValidNoRotationRun a (deleted.map Operation.delete) c deleteEvents)
    (deleteScope : OpsFrom a (deleted.map Operation.delete))
    (boundary : (a = .nil ∧ deleted = []) ∨ Nonempty (DownBoundary a c (deleted.map Operation.delete))) :
    ∃ cost, Flexible.DownProgram a cost ∧ cost ≤ 2 * size a := by
  obtain ⟨ops,events,run,scope,down,bound⟩ :=
    complete_pruned_down valid current pruned sameLevel deletion deleteScope boundary
  exact ⟨ops.length,⟨ops,events,run,scope,down,rfl⟩,bound⟩

end WAVLTree.Extension

namespace WAVLTree.Pruning

theorem delete_keys_of_no_inserts {ops : List Operation} (zero : insertCount ops = 0) :
    ∃ deleted : List Rat, ops = deleted.map Operation.delete := by
  induction ops with
  | nil => exact ⟨[],rfl⟩
  | cons op ops ih =>
    cases op with
    | insert key => simp only [insertCount] at zero; omega
    | delete key =>
      obtain ⟨deleted,equal⟩ := ih zero
      exact ⟨key::deleted,by simp only [List.map_cons,equal]⟩

/-- Linear exact rank lowering for every AVL input, using the same
standard no-rotation updates and retaining the single-drop boundary. -/
theorem linear_down_program {t : Tree} (valid : AVL t) :
    ∃ cost, Flexible.DownProgram t cost ∧ cost ≤ 2 * size t := by
  obtain ⟨finish,current,pruned,sameLevel,ops,events,run,scope,boundary,zero⟩ := prune_down_avl t valid
  obtain ⟨deleted,rfl⟩ := delete_keys_of_no_inserts zero
  have down : (t = .nil ∧ deleted = []) ∨
      Nonempty (DownBoundary t finish (deleted.map Operation.delete)) := by
    rcases boundary with empty | nonempty
    · refine Or.inl ⟨empty.1,?_⟩
      have equal := empty.2
      cases deleted with
      | nil => rfl
      | cons key ks => simp at equal
    · exact Or.inr nonempty
  exact Extension.complete_pruned_down_program valid current pruned sameLevel run scope down

end WAVLTree.Pruning
