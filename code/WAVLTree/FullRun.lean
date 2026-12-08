import WAVLTree.FullCapacityUpdates

namespace WAVLTree.Full

/-- A call, including unsuccessful duplicate insertion or absent deletion.
Only successful cases change the state. Rotations belong to the call. -/
inductive Step : Tree → Operation → Tree → Prop where
  | insert {before key after} (update : Insert before key after) : Step before (.insert key) after
  | delete {before key after} (update : Delete before key after) : Step before (.delete key) after
  | duplicate {t key} (present : key∈keys t) : Step t (.insert key) t
  | absent {t key} (missing : key∉keys t) : Step t (.delete key) t

theorem Step.valid_after {before op after} (step : Step before op after) (valid : WAVL before) : WAVL after := by
  cases step with
  | insert update => exact ⟨update.rank_valid valid.1,update.ordered _ _ valid.2 (by simp [keyWithin])⟩
  | delete update => exact ⟨update.rank_valid valid.1,update.ordered _ _ valid.2⟩
  | duplicate h => exact valid
  | absent h => exact valid

theorem Step.exists (t : Tree) (op : Operation) (valid : WAVL t) : ∃ after,Step t op after := by
  cases op with
  | insert key =>
    by_cases present : key∈keys t
    · exact ⟨t,.duplicate present⟩
    · obtain ⟨after,update⟩:=Insert.exists t key valid present
      exact ⟨after,.insert update⟩
  | delete key =>
    by_cases present : key∈keys t
    · obtain ⟨after,update⟩:=Delete.exists t key valid present
      exact ⟨after,.delete update⟩
    · exact ⟨t,.absent present⟩

inductive Run : Tree → List Operation → Tree → Prop where
  | nil {t} (valid : WAVL t) : Run t [] t
  | cons {before middle after op ops} (valid : WAVL before) (step : Step before op middle)
      (rest : Run middle ops after) : Run before (op::ops) after

theorem Run.start_valid {before ops after} (run : Run before ops after) : WAVL before := by
  cases run with
  | nil valid => exact valid
  | cons valid step rest => exact valid

theorem Run.finish_valid {before ops after} (run : Run before ops after) : WAVL after := by
  induction run with
  | nil valid => exact valid
  | cons valid step rest ih => exact ih

theorem Run.append {before middle after first second} (a : Run before first middle)
    (b : Run middle second after) : Run before (first++second) after := by
  induction a with
  | nil valid => exact b
  | cons valid step rest ih => exact .cons valid step (ih b)

theorem Step.capacity_cost {before op after} (step : Step before op after) (valid : WAVL before) :
    2*avlCompletionPotential after+size before≤2*avlCompletionPotential before+size after+1 := by
  cases step with
  | insert update => have h:=update.capacity_growth valid.1; have s:=update.size_change; omega
  | delete update => have h:=update.capacity_le valid.1; have s:=update.size_change; omega
  | duplicate h => omega
  | absent h => omega

theorem Run.capacity_cost {before ops after} (run : Run before ops after) :
    2*avlCompletionPotential after+size before≤2*avlCompletionPotential before+size after+ops.length := by
  induction run with
  | nil valid => simp
  | cons valid step rest ih => have h:=step.capacity_cost valid; simp only [List.length_cons]; omega

theorem Run.length_add_size_lower {target ops} (run : Run .nil ops target) :
    2*avlCompletionPotential target≤ops.length+size target := by
  have h:=run.capacity_cost
  simp only [avlCompletionPotential,size] at h
  omega

end WAVLTree.Full
