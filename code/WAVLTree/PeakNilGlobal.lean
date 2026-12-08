import WAVLTree.PeakProvenanceTrace

namespace WAVLTree

/-! The global recursion carries only proof provenance for the fixed original
target. Its update lists and intermediate states are the actual standard
no-rotation WAVL traces furnished by the existing construction. -/
theorem nil_accounted_run_count22 (original : Tree)
    (hOriginal : RankWAVL original)
    (hpositive : 1 ≤ size original) (n : Nat) :
    ∀ current, count22 current = n → WAVL current →
      OriginalProvenance 0 original current →
      ∃ ops ev states,
        RunStates .nil ops current ev states ∧
        peakSize .nil states ≤
          3 * size original * size original := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro current hcount hcurrent hprov
      by_cases hzero : n = 0
      · have hcountZero : count22 current = 0 := by omega
        have hAVL : AVL current :=
          avl_iff_wavl_no22.mpr
            ⟨hcurrent, (count22_eq_zero_iff_no22 current).mp hcountZero⟩
        rcases avl_reachable hAVL with
          ⟨inserted, ev, horder, hrun, hkeys⟩
        rcases hrun.toStates with ⟨states, hstates⟩
        have hIns : ∀ op, op ∈ inserted.map Operation.insert →
            ∃ key, op = .insert key := by
          intro op hmem
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨key, _, rfl⟩
          exact ⟨key, rfl⟩
        have hpeak := hstates.insert_only_peak_le_finish hIns
        have hsize := expanded_predecessor_quadratic_by_original_nil
          hOriginal hprov hpositive
        exact ⟨inserted.map Operation.insert, ev, states,
          hstates, Nat.le_trans hpeak hsize⟩
      · have hpositive22 : 0 < count22 current := by omega
        rcases deepest22_exists_of_count_pos current hpositive22 with
          ⟨q, path, hdeepest⟩
        cases q with
        | nil => cases hdeepest.root22
        | node key rank a b =>
            have ha : RankAVL a :=
              (deepest22_children_avl hcurrent hdeepest).1.1
            rcases predecessor_at_with_original_provenance
                hdeepest.focusAt hdeepest.root22 ha
                hprov hcurrent hcurrent.2 with
              ⟨pred, suffixOps, suffixEv, hpredProv, hspec⟩
            rcases hspec with
              ⟨hpredValid, hpredOrdered, hpredLevel,
                hpredCount, hsuffix, hops⟩
            have hstrict : count22 pred < n := by omega
            rcases ih (count22 pred) hstrict pred rfl hpredValid hpredProv with
              ⟨prefixOps, prefixEv, prefixStates,
                hprefix, hprefixPeak⟩
            rcases hsuffix.toValid.toStates with
              ⟨suffixStates, hsuffixStates⟩
            have hpredSize := expanded_predecessor_quadratic_by_original_nil
              hOriginal hpredProv hpositive
            have hsuffixPeak :=
              hsuffixStates.peak_le_start_of_opsFrom hops
            have happend := hprefix.append hsuffixStates
            refine ⟨prefixOps ++ suffixOps, prefixEv ++ suffixEv,
              prefixStates ++ suffixStates, happend, ?_⟩
            rw [hprefix.peak_append hsuffixStates]
            exact Nat.max_le.mpr
              ⟨hprefixPeak, Nat.le_trans hsuffixPeak hpredSize⟩

theorem wavl_reachable_peak_quadratic_via_nil_accounting
    {target : Tree} (hT : WAVL target) :
    ∃ ops ev states,
      RunStates .nil ops target ev states ∧
      ValidNoRotationRun .nil ops target ev ∧
      peakSize .nil states ≤ 3 * size target * size target := by
  cases target with
  | nil =>
      exact ⟨[], [], [], RunStates.nil wavl_nil,
        ValidNoRotationRun.nil wavl_nil, by simp [peakSize, size]⟩
  | node key rank l r =>
      let target : Tree := .node key rank l r
      have hpositive : 1 ≤ size target := by simp [target, size]
      rcases nil_accounted_run_count22 target hT.1 hpositive
          (count22 target) target rfl hT
          (originalProvenance_refl target) with
        ⟨ops, ev, states, hstates, hpeak⟩
      exact ⟨ops, ev, states, hstates, hstates.toValidRun, hpeak⟩

#print axioms wavl_reachable_peak_quadratic_via_nil_accounting

end WAVLTree
