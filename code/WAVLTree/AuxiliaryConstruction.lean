import WAVLTree.CountedReachability
import WAVLTree.AuxiliaryNILBridge

namespace WAVLTree

theorem CountedConstruction.opsFrom_base {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) : OpsFrom base ops := by
  induction h with
  | base ha ho hr hk hl =>
      intro op hop
      simp only [List.mem_map] at hop
      obtain ⟨key, hm, rfl⟩ := hop
      exact (hk key).mp hm
  | step hd hp hl hb hsize hc ih =>
      obtain ⟨states, hs⟩ := hc.validRun.toStates
      have hsub := (hs.keys_subset_original
        (by simp [keys]) ih).1
      intro op hop
      rcases List.mem_append.mp hop with hop | hop
      · exact ih op hop
      · exact hsub (opKey op) (hp.2.2.2.2.2 op hop)

theorem CountedConstruction.base_avl {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) : AVL base := by
  induction h with
  | base ha _ _ _ _ => exact ha
  | step _ _ _ _ _ _ ih => exact ih

theorem CountedConstruction.lifecycle_trace {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ∃ states, RunStates .nil ops target ev states ∧
      (∀ p : Rat → Bool, livePeakWhere p .nil states = liveCountWhere p base) ∧
      peakSize .nil states = size base := by
  induction h with
  | @base target inserted ev ha ho hr hk hl =>
      obtain ⟨states, hs⟩ := hr.toStates
      have hins : ∀ op, op ∈ inserted.map Operation.insert → ∃ key, op = .insert key := by
        intro op hop
        simp only [List.mem_map] at hop
        obtain ⟨key, _, rfl⟩ := hop
        exact ⟨key, rfl⟩
      exact ⟨states, hs, fun p => hs.insert_only_live_peak p hins,
        Nat.le_antisymm (hs.insert_only_peak_le_finish hins) hs.endpoint_le_peak⟩
  | step hd hp hl hb hsize hc ih =>
      obtain ⟨sx, hx, hpx, hsizeX⟩ := ih
      obtain ⟨sy, hy⟩ := hp.2.2.2.2.1.toValid.toStates
      refine ⟨sx ++ sy, hx.append hy, ?_, ?_⟩
      · intro p
        have he := hx.live_endpoint_le_peak p
        rw [hpx p] at he
        have hb := hy.live_peak_le_pool p (by intro key hk; exact hk) hp.2.2.2.2.2
        rw [hx.live_peak_append hy p, hpx p]
        exact Nat.max_eq_left (Nat.le_trans hb he)
      · have he := hx.endpoint_le_peak
        rw [hsizeX] at he
        have hb := hy.peak_le_start_of_opsFrom hp.2.2.2.2.2
        rw [hx.peak_append hy, hsizeX]
        exact Nat.max_eq_left (Nat.le_trans hb he)

theorem CountedConstruction.aux_lifecycle {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ∃ states, AuxLifecycleWitness target .nil ops target ev states ∧
      auxPeak ops target = auxLiveCount target base ∧
      peakSize .nil states = size base := by
  obtain ⟨states, hs, hp, hsize⟩ := h.lifecycle_trace
  have he := hs.prefix_peak_exact (fun key => !targetKey target key)
  simp only [liveCountWhere] at he
  exact ⟨states, hs.aux_lifecycle target, by
    unfold auxPeak
    rw [he, hp], hsize⟩

/-! Strengthening the SAME predecessor proof with both original NIL
provenance and the previously proved exact suffix length. -/
theorem counted_predecessor_with_provenance
    {t : Tree} {path : List Side} {key : Rat} {rank : Nat} {a b : Tree}
    (hat : At (.node key rank a b) t path)
    (h22 : is22 (.node key rank a b)) (ha : RankAVL a) :
    ∀ {c : Nat} {original : Tree} {lo hi : Option Rat},
      OriginalProvenance c original t → WAVL t → Ordered lo hi t →
      ∃ pred ops ev, OriginalProvenance c original pred ∧
        ExplicitPredecessorSpec lo hi t pred ops ev ∧
        ops.length = restoreLength a ∧ size pred = size t + (size a + 1) := by
  induction hat with
  | here =>
      intro c original lo hi hp ht ho
      obtain ⟨ops, ev, hs, hl⟩ := Counted.explicit_local_predecessor ht ho h22 ha
      refine ⟨_, ops, ev, hp.mark_current22 h22 freshAux lo (some key), hs, hl, ?_⟩
      simp only [size, size_lift]
      omega
  | @left root parentRank l r subpath hsub ih =>
      intro c original lo hi hp ht ho
      cases hp with
      | nil hg => exact False.elim ((hsub.no22 hg.no22.2.1).1 h22)
      | same hpl hpr =>
          obtain ⟨pred, ops, ev, hprov, hs, hl, hsize⟩ :=
            ih hpl (wavl_left_valid ht) ho.2.1
          obtain ⟨parentEv, hparent⟩ := explicit_left_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .same hprov hpr, hparent, hl, ?_⟩
          simp only [size]
          omega
      | marked horig hpl hpr =>
          obtain ⟨pred, ops, ev, hprov, hs, hl, hsize⟩ :=
            ih hpl (wavl_left_valid ht) ho.2.1
          obtain ⟨parentEv, hparent⟩ := explicit_left_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .marked horig hprov hpr, hparent, hl, ?_⟩
          simp only [size]
          omega
  | @right root parentRank l r subpath hsub ih =>
      intro c original lo hi hp ht ho
      cases hp with
      | nil hg => exact False.elim ((hsub.no22 hg.no22.2.2).1 h22)
      | same hpl hpr =>
          obtain ⟨pred, ops, ev, hprov, hs, hl, hsize⟩ :=
            ih hpr (wavl_right_valid ht) ho.2.2
          obtain ⟨parentEv, hparent⟩ := explicit_right_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .same hpl hprov, hparent, hl, ?_⟩
          simp only [size]
          omega
      | marked horig hpl hpr =>
          obtain ⟨pred, ops, ev, hprov, hs, hl, hsize⟩ :=
            ih hpr (wavl_right_valid ht) ho.2.2
          obtain ⟨parentEv, hparent⟩ := explicit_right_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .marked horig hpl hprov, hparent, hl, ?_⟩
          simp only [size]
          omega

theorem counted_provenance_construction (original : Tree) (m : Nat) :
    ∀ current, count22 current = m → WAVL current →
      OriginalProvenance 0 original current →
      ∃ ops ev base costs, CountedConstruction current ops ev base costs ∧
        OriginalProvenance 0 original base := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro current hm ht hp
      by_cases hz : m = 0
      · have hc : count22 current = 0 := by omega
        have ha := avl_iff_wavl_no22.mpr ⟨ht, (count22_eq_zero_iff_no22 current).mp hc⟩
        obtain ⟨inserted, ev, ho, hr, hk, hl, _, _⟩ := avl_reachable_exact_counts ha
        exact ⟨_, ev, current, [], .base ha ho hr hk hl, hp⟩
      · obtain ⟨q, path, hd⟩ := deepest22_exists_of_count_pos current (by omega)
        cases q with
        | nil => cases hd.root22
        | node key rank a b =>
            have ha := (deepest22_children_avl ht hd).1.1
            obtain ⟨pred, suffix, suffixEv, hprov, hs, hl, hsize⟩ :=
              counted_predecessor_with_provenance hd.focusAt hd.root22 ha hp ht ht.2
            have hc := hs.2.2.2.1
            obtain ⟨priorOps, priorEv, base, costs, hprefix, hbaseProv⟩ :=
              ih (count22 pred) (by omega) pred rfl hs.1 hprov
            have hbound : suffix.length ≤ 4 ^ level current := by
              have hb := restoreLength_bound ha
              have hf := hd.focusAt.level_le ht.1
              have he := hd.root22.1
              change rank + 1 ≤ level current at hf
              change level a + 2 = rank + 1 at he
              have hh : level a + 1 ≤ level current := by omega
              have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) hh
              omega
            exact ⟨_, _, base, costs ++ [restoreLength a],
              .step hd hs hl hbound hsize hprefix, hbaseProv⟩

theorem wavl_reachable_auxiliary_lifecycle {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      CountedConstruction target ops ev base costs ∧
      AuxLifecycleWitness target .nil ops target ev states ∧
      OriginalProvenance 0 target base ∧
      TargetCountCertificate target ops ∧
      auxCreated target ops = auxDeleted target ops ∧
      auxPeak ops target = auxLiveCount target base ∧
      auxPeak ops target + size target = size base ∧
      auxPeak ops target ≤ size target * (size target + 1) ∧
      peakSize .nil states = size base ∧
      peakSize .nil states ≤ size target ^ 2 + 2 * size target ∧
      ops.length = size base + costs.sum ∧
      ops.length ≤ 4 * (size target + 1) ^ 5 := by
  obtain ⟨ops, ev, base, costs, hc, hp⟩ := counted_provenance_construction target
    (count22 target) target rfl ht (originalProvenance_refl target)
  obtain ⟨states, hw, hpeak, hsizePeak⟩ := hc.aux_lifecycle
  have hbaseValid : WAVL base := ⟨rankAVL_wavl hc.base_avl.1, hc.base_avl.2⟩
  have hexact := (hp.aux_live_exact hbaseValid.2).2
  have haux := hp.aux_live_bound ht.1 hbaseValid.2
  rw [externalNIL_eq_size_add_one] at haux
  have hsize := expanded_predecessor_size_by_original_nil ht.1 hp
  rw [externalNIL_eq_size_add_one] at hsize
  have hlen := hc.length_bound
  have hpow := rank_shift_power_size_bound ht.1
  have hcount := count22_le_size target
  have hfinal : ops.length ≤ 4 * (size target + 1) ^ 5 := by
    apply Nat.le_trans hlen
    calc
      (count22 target + 1) * 4 ^ level target ≤
          (size target + 1) * (4 * (size target + 1) ^ 4) :=
        Nat.mul_le_mul (by omega) hpow
      _ = 4 * (size target + 1) ^ 5 := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
  refine ⟨ops, ev, base, costs, states, hc, hw, hp,
    hc.validRun.target_count_certificate, hc.validRun.aux_created_eq_deleted,
    hpeak, by omega, ?_, hsizePeak, ?_, hc.exact_length, hfinal⟩
  · rw [hpeak, Nat.mul_comm]
    exact haux
  · rw [hsizePeak]
    simp only [Nat.pow_two, Nat.add_mul, Nat.one_mul] at hsize ⊢
    omega

end WAVLTree
