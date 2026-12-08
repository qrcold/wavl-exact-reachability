import WAVLTree.AuxiliarySubprograms
import WAVLTree.OperationCountRegression

namespace WAVLTree.OperationCountRegression

def lifecycleBaseKeys : List Rat := depthInsertionKeys predecessor (height predecessor)
def lifecycleProgram : List Operation := lifecycleBaseKeys.map Operation.insert ++ suffix
def expectedAuxLives : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 3, 2, 1, 0, 0, 0]

theorem lifecycle_program_keys :
    lifecycleBaseKeys = [0, -4, 4, -6, -2, 2, 6, -7, -5, -3, -1] := by decide

theorem lifecycle_program_valid : ∃ ev, ValidNoRotationRun .nil lifecycleProgram target ev := by
  obtain ⟨baseEv, _, hb, _⟩ := depthInsertionKeys_trace predecessor_avl (height predecessor)
  rw [depthPrefix_eq_of_height_le predecessor_avl.1 (Nat.le_refl _)] at hb
  obtain ⟨suffixEv, hs⟩ := suffix_valid
  exact ⟨baseEv ++ suffixEv, hb.append hs⟩

theorem lifecycle_prefix_values :
    (operationPrefixes lifecycleProgram).map (auxPrefixLive target) = expectedAuxLives := by
  decide

theorem seven_node_auxiliary_lifecycle :
    ∃ ev states, AuxLifecycleWitness target .nil lifecycleProgram target ev states ∧
      0 :: states.map (auxLiveCount target) = expectedAuxLives ∧
      auxCreated target lifecycleProgram = 4 ∧
      auxDeleted target lifecycleProgram = 4 ∧
      auxPeak lifecycleProgram target = 4 ∧
      auxLiveCount target target = 0 ∧
      lifecycleProgram.length = 17 := by
  obtain ⟨ev, hr⟩ := lifecycle_program_valid
  obtain ⟨states, hs⟩ := hr.toStates
  have he := hs.prefix_values_exact (fun key => !targetKey target key)
  have htrace : 0 :: states.map (auxLiveCount target) = expectedAuxLives := by
    rw [← lifecycle_prefix_values]
    change 0 :: states.map (liveCountWhere (fun key => !targetKey target key)) =
      (operationPrefixes lifecycleProgram).map (fun xs =>
        insertCountWhere (fun key => !targetKey target key) xs -
          deleteCountWhere (fun key => !targetKey target key) xs)
    simpa only [liveCountWhere, Nat.zero_add] using he.symm
  exact ⟨ev, states, hs.aux_lifecycle target, htrace,
    by decide, by decide, by decide, auxLiveCount_target target, by decide⟩

/-! At the 16th boundary the original key -6 has just been deleted.
Static original-skeleton provenance cannot describe this state. -/
theorem lifecycle_static_provenance_failure :
    ∃ ev states middle prefixEv,
      RunStates .nil lifecycleProgram target ev states ∧
      RunStates .nil (lifecycleProgram.take 16) middle prefixEv (states.take 16) ∧
      origLiveCount target middle = 6 ∧
      ¬ OriginalProvenance 0 target middle := by
  obtain ⟨ev, hr⟩ := lifecycle_program_valid
  obtain ⟨states, hs⟩ := hr.toStates
  obtain ⟨middle, prefixEv, suffixEv, hp, _, _⟩ := hs.take_drop 16
  have hb := hp.classified_balance (targetKey target)
  change origLiveCount target middle + origDeleteCount target (lifecycleProgram.take 16) =
    0 + origInsertCount target (lifecycleProgram.take 16) at hb
  have hd : origDeleteCount target (lifecycleProgram.take 16) = 1 := by decide
  have hi : origInsertCount target (lifecycleProgram.take 16) = 7 := by decide
  have hsize : size target = 7 := by decide
  refine ⟨ev, states, middle, prefixEv, hs, hp, by omega, ?_⟩
  intro hprov
  have he := hprov.original_live_exact hp.finish_valid.2
  omega

end WAVLTree.OperationCountRegression
