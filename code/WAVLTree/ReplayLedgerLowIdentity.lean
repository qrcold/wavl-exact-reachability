import WAVLTree.ReplayBarrierSplit

namespace WAVLTree
noncomputable section
attribute [local instance] Classical.propDecidable

def replayLedgerLowKernel (ledger : List ReplaySourceData) (B m : Nat) (k : Int) (b A : ℝ) : ℝ :=
  (ledger.map (fun v =>
    if B≤m+v.word.count false ∧ 0≤b+A+v.lowCredit then v.kernelValue m k else 0)).sum

theorem replayLedgerLowKernel_append (l r : List ReplaySourceData) (B m : Nat) (k : Int) (b A : ℝ) :
    replayLedgerLowKernel (l++r) B m k b A=
      replayLedgerLowKernel l B m k b A+replayLedgerLowKernel r B m k b A := by
  simp [replayLedgerLowKernel]

theorem replayLedgerLowKernel_prepend (ledger : List ReplaySourceData) (step : ReplaySourceStep)
    (B m : Nat) (k : Int) (b A : ℝ) (bp : 0≤b+A) :
    replayLedgerLowKernel (ledger.map (ReplaySourceData.prepend step)) B m k b A=
      step.kind.source*replayLedgerLowKernel ledger B (m+step.kind.eligibleIncrement)
        (k-step.kind.rankCharge) (b+step.kind.credit) A := by
  unfold replayLedgerLowKernel
  rw [List.map_map,←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro v member
  simp only [Function.comp_def]
  have count : m+(step.word v.word).count false=(m+step.kind.eligibleIncrement)+v.word.count false := by
    rw [step.eligible_count]
    omega
  change (if B≤m+(step.word v.word).count false ∧ 0≤b+A+(v.prepend step).lowCredit
    then (v.prepend step).kernelValue m k else 0)=_
  simp only [count,ReplaySourceData.prepend_barrier,bp,true_and,ReplaySourceData.kernelValue_prepend]
  by_cases conditions : B≤m+step.kind.eligibleIncrement+v.word.count false ∧
      0≤b+step.kind.credit+A+v.lowCredit
  · simp only [conditions,true_and,ite_true]
  · simp only [conditions,ite_false,mul_zero]

theorem replayLedgerLowKernel_negative (t : Tree) (B m : Nat) (k : Int) (b A : ℝ) (negative : b+A<0) :
    replayLedgerLowKernel (replaySourceLedger t) B m k b A=0 := by
  unfold replayLedgerLowKernel
  apply List.sum_eq_zero
  intro x member
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
  have low := replaySourceLedger_low t v hv
  have no : ¬(B≤m+v.word.count false ∧ 0≤b+A+v.lowCredit) := by
    intro h
    linarith only [negative,low,h.2]
  exact ite_eq_right no

/-- Screened original deletion sources equal the corresponding actual
node ledger, with the exact kernel and the full path barrier retained. -/
theorem replaySourceLedger_low_identity (t : Tree) (B m : Nat) (k : Int) (b A : ℝ) :
    replayLedgerLowKernel (replaySourceLedger t) B m k b A=originalLowBarrierFold t B m k b A := by
  induction t generalizing m k b with
  | nil => simp [replayLedgerLowKernel,replaySourceLedger,originalLowBarrierFold]
  | node key rank l r il ir =>
    by_cases bp : 0≤b+A
    · have negative : ¬b+A<0 := not_lt.mpr bp
      have kinds := actualReplaySourceSteps_kind key rank l r
      have root : ReplaySourceData.root.kernelValue m k=replayKernel criticalTilt m k := by
        unfold ReplaySourceData.kernelValue
        rw [ReplaySourceData.sourceWeight_root]
        simp [ReplaySourceData.root,StrictReplayCounts.rankCharge,StrictReplayCounts.zero]
      rw [replaySourceLedger]
      change (if B≤m+ReplaySourceData.root.word.count false ∧ 0≤b+A+ReplaySourceData.root.lowCredit
        then ReplaySourceData.root.kernelValue m k else 0)+
        replayLedgerLowKernel
          ((replaySourceLedger l).map (ReplaySourceData.prepend (actualReplaySourceSteps key rank l r).1)++
           (replaySourceLedger r).map (ReplaySourceData.prepend (actualReplaySourceSteps key rank l r).2)) B m k b A=_
      rw [replayLedgerLowKernel_append,replayLedgerLowKernel_prepend _ _ _ _ _ _ _ bp,
        replayLedgerLowKernel_prepend _ _ _ _ _ _ _ bp,il,ir]
      rw [root]
      simp only [ReplaySourceData.root,List.count_nil,Nat.add_zero,add_zero,bp,and_true,root,
        originalLowBarrierFold,ite_eq_right negative,kinds.1,kinds.2]
      ring
    · have negative : b+A<0 := by linarith
      rw [replayLedgerLowKernel_negative _ _ _ _ _ _ negative,originalLowBarrierFold,ite_eq_left negative]

end
end WAVLTree
