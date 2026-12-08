import WAVLTree.ReplayLedgerFibers

namespace WAVLTree
noncomputable section
attribute [local instance] Classical.propDecidable

theorem replaySourceLedger_low (t : Tree) : ∀ v∈replaySourceLedger t,v.lowCredit≤0 := by
  cases t with
  | nil => simp [replaySourceLedger]
  | node key rank l r =>
    intro v member
    simp only [replaySourceLedger,List.mem_cons,List.mem_append,List.mem_map] at member
    rcases member with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · exact le_rfl
    · exact min_le_left _ _
    · exact min_le_left _ _

theorem replayLedgerWordMass_actual_negative (t : Tree) (w : List Bool) (C : StrictReplayCounts)
    (b A : ℝ) (negative : b+A<0) : replayLedgerWordMass (replaySourceLedger t) w C b A=0 := by
  unfold replayLedgerWordMass
  apply List.sum_eq_zero
  intro x member
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
  have low := replaySourceLedger_low t v hv
  have no : ¬(v.word=w ∧ v.counts=C ∧ 0≤b+A+v.lowCredit) := by
    intro h
    linarith only [low,negative,h.2.2]
  exact ite_eq_right no

theorem replayLedgerWordMass_cons (ledger : List ReplaySourceData) (v : ReplaySourceData)
    (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    replayLedgerWordMass (v::ledger) w C b A=
      replayLedgerWordMass [v] w C b A+replayLedgerWordMass ledger w C b A := by
  simp [replayLedgerWordMass]

theorem actualReplaySourceSteps_strict {key : Rat} {rank : Nat} {l r : Tree}
    (strict : ¬replayBalanced rank l r) :
    (actualReplaySourceSteps key rank l r).1.strict=true ∧
      (actualReplaySourceSteps key rank l r).2.strict=true := by
  simp only [actualReplaySourceSteps,ite_eq_right strict]
  split_ifs <;> exact ⟨rfl,rfl⟩

/-- Exact equality, not just domination, with the previously verified
fixed-word/exact-strict-count grammar on the actual original tree. -/
theorem replaySourceLedger_word_identity (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    replayLedgerWordMass (replaySourceLedger t) w C b A=strictReplayWordMass t w C b A := by
  induction t generalizing w C b with
  | nil => simp [replaySourceLedger,replayLedgerWordMass,strictReplayWordMass]
  | node key rank l r il ir =>
    by_cases bp : 0≤b+A
    · have negative : ¬b+A<0 := not_lt.mpr bp
      have kinds := actualReplaySourceSteps_kind key rank l r
      have weights := actualReplaySourceSteps_weights key rank l r
      by_cases balanced : replayBalanced rank l r
      · have steps : actualReplaySourceSteps key rank l r=(.left,.right) := by
          simp [actualReplaySourceSteps,balanced]
        rw [replaySourceLedger]
        rw [replayLedgerWordMass_cons]
        simp only [steps,replayLedgerWordMass_append,
          replayLedgerWordMass_root,replayLedgerWordMass_prepend_left _ _ _ _ _ bp,
          replayLedgerWordMass_prepend_right _ _ _ _ _ bp]
        rw [strictReplayWordMass,ite_eq_right negative,ite_eq_left balanced]
        have edges := actualReplayEdges_balanced (key:=key) balanced
        have marked := markedReplayWeights_balanced (key:=key) balanced
        cases w with
        | nil => simp only [bp,and_true,il,ir,add_zero,true_and]
        | cons bit w =>
          cases bit with
          | false =>
            simp only [List.cons_ne_nil,false_and,ite_false,zero_add,add_zero]
            rw [il,edges,marked]
            rfl
          | true =>
            simp only [List.cons_ne_nil,false_and,ite_false,zero_add,add_zero]
            rw [ir,edges,marked]
            have credit : b+ReplayEdgeKind.plainOne.credit=b+criticalTheta-1 := by
              simp only [ReplayEdgeKind.credit]
              ring
            rw [credit]
      · have strictSteps := actualReplaySourceSteps_strict (key:=key) balanced
        rw [replaySourceLedger]
        rw [replayLedgerWordMass_cons]
        simp only [replayLedgerWordMass_append,replayLedgerWordMass_root]
        rw [replayLedgerWordMass_prepend_strict _ _ strictSteps.1 _ _ _ _ bp,
          replayLedgerWordMass_prepend_strict _ _ strictSteps.2 _ _ _ _ bp]
        simp only [il,ir,kinds.1,kinds.2,weights.1,weights.2,bp,and_true]
        rw [strictReplayWordMass,ite_eq_right negative,ite_eq_right balanced]
        ring
    · have negative : b+A<0 := by linarith
      rw [replayLedgerWordMass_actual_negative _ _ _ _ _ negative,
        strictReplayWordMass_negative _ _ _ _ _ negative]

end
end WAVLTree
