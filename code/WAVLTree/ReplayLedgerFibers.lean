import WAVLTree.ReplaySourceLedger

namespace WAVLTree
noncomputable section
attribute [local instance] Classical.propDecidable

theorem ReplaySourceStep.consume_inverse (step : ReplaySourceStep) (strict : step.strict=true)
    (C D : StrictReplayCounts) : step.counts D=C ↔C.consume step.kind=some D := by
  cases step <;> simp only [ReplaySourceStep.strict,Bool.false_eq_true] at strict
  all_goals cases C; cases D
  all_goals simp only [ReplaySourceStep.counts,ReplaySourceStep.kind,StrictReplayCounts.consume]
  all_goals split_ifs <;> simp_all <;> omega

def replayLedgerWordMass (ledger : List ReplaySourceData) (w : List Bool)
    (C : StrictReplayCounts) (b A : ℝ) : ℝ :=
  (ledger.map (fun v => if v.word=w ∧ v.counts=C ∧ 0≤b+A+v.lowCredit then v.mass else 0)).sum

theorem replayLedgerWordMass_append (l r : List ReplaySourceData) (w : List Bool)
    (C : StrictReplayCounts) (b A : ℝ) :
    replayLedgerWordMass (l++r) w C b A=replayLedgerWordMass l w C b A+replayLedgerWordMass r w C b A := by
  simp [replayLedgerWordMass]

theorem replayLedgerWordMass_root (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    replayLedgerWordMass [ReplaySourceData.root] w C b A=
      if w=[] ∧ C=StrictReplayCounts.zero ∧ 0≤b+A then 1 else 0 := by
  simp only [replayLedgerWordMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ReplaySourceData.root,add_zero]
  congr 1
  simp only [eq_comm]

theorem replayLedgerWordMass_prepend_raw (ledger : List ReplaySourceData) (step : ReplaySourceStep)
    (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    replayLedgerWordMass (ledger.map (ReplaySourceData.prepend step)) w C b A=
      if 0≤b+A then step.weight*(ledger.map (fun v =>
        if step.word v.word=w ∧ step.counts v.counts=C ∧
          0≤b+step.kind.credit+A+v.lowCredit then v.mass else 0)).sum else 0 := by
  unfold replayLedgerWordMass
  rw [List.map_map]
  by_cases bp : 0≤b+A
  · rw [ite_eq_left bp]
    rw [←List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro v member
    simp only [Function.comp_def,ReplaySourceData.prepend]
    have barrier := ReplaySourceData.prepend_barrier step v b A
    change (if step.word v.word=w ∧ step.counts v.counts=C ∧
      0≤b+A+(v.prepend step).lowCredit then step.weight*v.mass else 0)=_
    simp only [barrier,bp,true_and]
    by_cases conditions : step.word v.word=w ∧ step.counts v.counts=C ∧ 0≤b+step.kind.credit+A+v.lowCredit
    · simp_all
    · simp_all
  · rw [ite_eq_right bp]
    apply List.sum_eq_zero
    intro x member
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
    simp only [Function.comp_def]
    have barrier := ReplaySourceData.prepend_barrier step v b A
    have no : ¬((v.prepend step).word=w ∧ (v.prepend step).counts=C ∧ 0≤b+A+(v.prepend step).lowCredit) := by
      intro h
      exact bp ((barrier.mp h.2.2).1)
    exact ite_eq_right no

theorem replayLedgerWordMass_prepend_left (ledger : List ReplaySourceData) (w : List Bool)
    (C : StrictReplayCounts) (b A : ℝ) (bp : 0≤b+A) :
    replayLedgerWordMass (ledger.map (ReplaySourceData.prepend .left)) w C b A=
      match w with
      | [] => 0
      | false::v => (1-criticalTheta)*replayLedgerWordMass ledger v C (b+criticalTheta) A
      | true::_ => 0 := by
  rw [replayLedgerWordMass_prepend_raw,ite_eq_left bp]
  cases w with
  | nil => simp [ReplaySourceStep.word]
  | cons bit w =>
    cases bit <;> simp [ReplaySourceStep.word,ReplaySourceStep.counts,ReplaySourceStep.kind,
      ReplaySourceStep.weight,ReplaySourceStep.mark,ReplaySourceStep.strict,
      ReplayEdgeKind.probability,ReplayEdgeKind.credit,replayLedgerWordMass]

theorem replayLedgerWordMass_prepend_right (ledger : List ReplaySourceData) (w : List Bool)
    (C : StrictReplayCounts) (b A : ℝ) (bp : 0≤b+A) :
    replayLedgerWordMass (ledger.map (ReplaySourceData.prepend .right)) w C b A=
      match w with
      | [] => 0
      | false::_ => 0
      | true::v => criticalTheta*replayLedgerWordMass ledger v C (b+criticalTheta-1) A := by
  rw [replayLedgerWordMass_prepend_raw,ite_eq_left bp]
  have credit : b+ReplayEdgeKind.plainOne.credit=b+criticalTheta-1 := by
    simp only [ReplayEdgeKind.credit]
    ring
  cases w with
  | nil => simp [ReplaySourceStep.word]
  | cons bit w =>
    cases bit <;> simp [ReplaySourceStep.word,ReplaySourceStep.counts,ReplaySourceStep.kind,
      ReplaySourceStep.weight,ReplaySourceStep.mark,ReplaySourceStep.strict,
      ReplayEdgeKind.probability,credit,replayLedgerWordMass]

theorem replayLedgerWordMass_prepend_strict (ledger : List ReplaySourceData) (step : ReplaySourceStep)
    (strict : step.strict=true) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) (bp : 0≤b+A) :
    replayLedgerWordMass (ledger.map (ReplaySourceData.prepend step)) w C b A=
      step.weight*(C.consume step.kind).elim 0 (fun D =>
        replayLedgerWordMass ledger w D (b+step.kind.credit) A) := by
  rw [replayLedgerWordMass_prepend_raw,ite_eq_left bp]
  have word (v : List Bool) : step.word v=v := by
    cases step <;> simp_all [ReplaySourceStep.strict,ReplaySourceStep.word]
  simp only [word,step.consume_inverse strict]
  cases consumed : C.consume step.kind with
  | none => simp
  | some D => simp [replayLedgerWordMass,eq_comm]

end
end WAVLTree
