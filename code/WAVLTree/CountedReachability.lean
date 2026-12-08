import WAVLTree.CountedPredecessor

namespace WAVLTree

/-! A derivation certificate for the existing AVL/deepest-22 construction.
It indexes the SAME ops and events as the valid run.  The terminal AVL
predecessor and ordered Restore costs expose the exact global recurrence. -/
inductive CountedConstruction : Tree → List Operation → List Event →
    Tree → List Nat → Prop where
  | base {target : Tree} {inserted : List Rat} {ev : List Event}
      (hAVL : AVL target)
      (horder : DepthOrderedKeys target (height target) inserted)
      (hrun : ValidNoRotationRun .nil (inserted.map Operation.insert) target ev)
      (hkeys : ∀ key, key ∈ inserted ↔ key ∈ keys target)
      (hlen : inserted.length = size target) :
      CountedConstruction target (inserted.map Operation.insert) ev target []
  | step {target pred base : Tree} {key : Rat} {rank : Nat} {a b : Tree}
      {path : List Side} {priorOps suffix : List Operation}
      {prefixEv suffixEv : List Event} {costs : List Nat}
      (hdeep : Deepest22 target (.node key rank a b) path)
      (hpred : ExplicitPredecessorSpec none none target pred suffix suffixEv)
      (hlen : suffix.length = restoreLength a)
      (hbound : suffix.length ≤ 4 ^ level target)
      (hsize : size pred = size target + (size a + 1))
      (hprefix : CountedConstruction pred priorOps prefixEv base costs) :
      CountedConstruction target (priorOps ++ suffix) (prefixEv ++ suffixEv)
        base (costs ++ [restoreLength a])

theorem CountedConstruction.validRun {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ValidNoRotationRun .nil ops target ev := by
  induction h with
  | base hAVL horder hrun hkeys hlen => exact hrun
  | step hdeep hpred hlen hbound hsize hp ih => exact ih.append hpred.2.2.2.2.1.toValid

theorem CountedConstruction.exact_length {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ops.length = size base + costs.sum := by
  induction h with
  | base hAVL horder hrun hkeys hlen => simpa using hlen
  | step hdeep hpred hlen hbound hsize hp ih =>
      simp only [List.length_append, List.sum_append, List.sum_cons, List.sum_nil]
      omega

theorem CountedConstruction.stage_count {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    costs.length = count22 target := by
  induction h with
  | base hAVL horder hrun hkeys hlen =>
      have hc := (count22_eq_zero_iff_no22 _).mpr (rankAVL_no22 hAVL.1)
      simpa using hc.symm
  | step hdeep hpred hlen hbound hsize hp ih =>
      have hc := hpred.2.2.2.1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem CountedConstruction.length_bound {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ops.length ≤ (count22 target + 1) * 4 ^ level target := by
  induction h with
  | @base target inserted ev hAVL horder hrun hkeys hlen =>
      have hc := (count22_eq_zero_iff_no22 _).mpr (rankAVL_no22 hAVL.1)
      have hs := rankWAVL_size_upper_at_level (rankAVL_wavl hAVL.1)
      have hp : 2 ^ level target ≤ 4 ^ level target :=
        Nat.pow_le_pow_left (by decide) _
      simp only [List.length_map, hlen, hc, Nat.zero_add, Nat.one_mul]
      omega
  | @step target pred base key rank a b path priorOps suffix prefixEv suffixEv costs
      hdeep hpred hlen hbound hsize hp ih =>
      have he := hpred.2.2.1
      have hc := hpred.2.2.2.1
      rw [he] at ih
      rw [List.length_append, ← hc]
      simp only [Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

theorem wavl_counted_construction_count22 (m : Nat) :
    ∀ target, count22 target = m → WAVL target →
      ∃ ops ev base costs, CountedConstruction target ops ev base costs := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro target hcount hT
      by_cases hzero : m = 0
      · have hz : count22 target = 0 := by omega
        have ha : AVL target := avl_iff_wavl_no22.mpr
          ⟨hT, (count22_eq_zero_iff_no22 target).mp hz⟩
        obtain ⟨inserted, ev, horder, hrun, hkeys, hlen, _, _⟩ :=
          avl_reachable_exact_counts ha
        exact ⟨_, ev, target, [], .base ha horder hrun hkeys hlen⟩
      · have hpos : 0 < count22 target := by omega
        obtain ⟨q, path, hdeep⟩ := deepest22_exists_of_count_pos target hpos
        cases q with
        | nil => cases hdeep.root22
        | node key rank a b =>
            obtain ⟨pred, suffix, suffixEv, hs, hlen, hb, hsize⟩ :=
              Counted.deepest22_predecessor hT hdeep
            have hc := hs.2.2.2.1
            have hlt : count22 pred < m := by omega
            obtain ⟨priorOps, prefixEv, base, costs, hp⟩ :=
              ih (count22 pred) hlt pred rfl hs.1
            exact ⟨_, _, base, costs ++ [restoreLength a],
              .step hdeep hs hlen hb hsize hp⟩

theorem CountedConstruction.exact_insert_delete {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    2 * insertCount ops = size base + costs.sum + size target ∧
      2 * deleteCount ops + size target = size base + costs.sum := by
  have hc := h.validRun.target_count_certificate
  have hb := hc.total_balance
  have hl := hc.length_balance
  have he := h.exact_length
  constructor <;> omega

theorem predecessor_count_recurrence {target pred a : Tree}
    {priorOps suffix : List Operation} {ev : List Event}
    (hs : ExplicitPredecessorSpec none none target pred suffix ev)
    (hlen : suffix.length = restoreLength a)
    (hsize : size pred = size target + (size a + 1)) :
    (priorOps ++ suffix).length = priorOps.length + restoreLength a ∧
    2 * insertCount (priorOps ++ suffix) + (size a + 1) =
      2 * insertCount priorOps + restoreLength a ∧
    2 * deleteCount (priorOps ++ suffix) =
      2 * deleteCount priorOps + restoreLength a + (size a + 1) := by
  have hc := Counted.predecessor_exact_counts hs hlen hsize
  simp only [List.length_append, insertCount_append, deleteCount_append]
  constructor
  · omega
  constructor <;> omega

theorem wavl_reachable_operation_bound {target : Tree} (hT : WAVL target) :
    ∃ ops ev base costs,
      CountedConstruction target ops ev base costs ∧
      ValidNoRotationRun .nil ops target ev ∧
      TargetCountCertificate target ops ∧
      costs.length = count22 target ∧
      ops.length = size base + costs.sum ∧
      ops.length ≤ (count22 target + 1) * 4 ^ level target ∧
      ops.length ≤ 4 * (size target + 1) ^ 5 := by
  obtain ⟨ops, ev, base, costs, hc⟩ :=
    wavl_counted_construction_count22 (count22 target) target rfl hT
  have hr := hc.validRun
  have hb := hc.length_bound
  have hp := rank_shift_power_size_bound hT.1
  have hm := count22_le_size target
  have hsize : (count22 target + 1) * 4 ^ level target ≤
      4 * (size target + 1) ^ 5 := by
    calc
      (count22 target + 1) * 4 ^ level target ≤
          (size target + 1) * (4 * (size target + 1) ^ 4) :=
        Nat.mul_le_mul (by omega) hp
      _ = 4 * (size target + 1) ^ 5 := by
        simp only [Nat.pow_succ]
        simp [Nat.mul_comm, Nat.mul_left_comm]
  exact ⟨ops, ev, base, costs, hc, hr, hr.target_count_certificate,
    hc.stage_count, hc.exact_length, hb, Nat.le_trans hb hsize⟩

theorem wavl_reachable_length_bound {target : Tree} (hT : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      TargetCountCertificate target ops ∧ ops.length ≤ 4 * (size target + 1) ^ 5 := by
  obtain ⟨ops, ev, base, costs, _, hr, hcounts, _, _, _, hb⟩ :=
    wavl_reachable_operation_bound hT
  exact ⟨ops, ev, hr, hcounts, hb⟩

end WAVLTree
