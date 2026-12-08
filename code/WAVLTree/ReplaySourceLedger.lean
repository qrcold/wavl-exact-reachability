import WAVLTree.ReplaySourceSteps

namespace WAVLTree
noncomputable section

/-- One actual original-node position, with repetitions retained by a list. -/
structure ReplaySourceData where
  word : List Bool
  counts : StrictReplayCounts
  lowCredit : ℝ
  mass : ℝ

def ReplaySourceData.root : ReplaySourceData := ⟨[],StrictReplayCounts.zero,0,1⟩
def ReplaySourceData.endCredit (v : ReplaySourceData) : ℝ :=
  centeredWordBalance criticalTheta v.word+v.counts.credit
def ReplaySourceData.prepend (step : ReplaySourceStep) (v : ReplaySourceData) : ReplaySourceData :=
  ⟨step.word v.word,step.counts v.counts,min 0 (step.kind.credit+v.lowCredit),step.weight*v.mass⟩

def replaySourceLedger : Tree→List ReplaySourceData
  | .nil => []
  | .node key rank l r =>
    let steps := actualReplaySourceSteps key rank l r
    ReplaySourceData.root::((replaySourceLedger l).map (ReplaySourceData.prepend steps.1)++
      (replaySourceLedger r).map (ReplaySourceData.prepend steps.2))

theorem replaySourceLedger_length (t : Tree) : (replaySourceLedger t).length=size t := by
  induction t with
  | nil => rfl
  | node key rank l r il ir => simp [replaySourceLedger,size,il,ir]

theorem ReplaySourceData.prepend_endCredit (step : ReplaySourceStep) (v : ReplaySourceData) :
    (v.prepend step).endCredit=step.kind.credit+v.endCredit := by
  change centeredWordBalance criticalTheta (step.word v.word)+(step.counts v.counts).credit=_
  rw [step.word_balance]
  have counts := step.counts_credit v.counts
  unfold endCredit
  linarith only [counts]

theorem ReplaySourceData.prepend_barrier (step : ReplaySourceStep) (v : ReplaySourceData) (b A : ℝ) :
    0≤b+A+(v.prepend step).lowCredit ↔0≤b+A ∧ 0≤b+step.kind.credit+A+v.lowCredit := by
  change 0≤b+A+min 0 (step.kind.credit+v.lowCredit) ↔_
  by_cases negative : step.kind.credit+v.lowCredit≤0
  · rw [min_eq_right negative]
    constructor
    · intro h
      constructor <;> linarith only [h,negative]
    · rintro ⟨h1,h2⟩
      linarith only [h2]
  · have positive : 0≤step.kind.credit+v.lowCredit := by linarith
    rw [min_eq_left positive]
    constructor
    · intro h
      constructor <;> linarith only [h,positive]
    · rintro ⟨h1,h2⟩
      linarith only [h1]

theorem replaySourceLedger_nonnegative (t : Tree) : ∀ v∈replaySourceLedger t,0≤v.mass := by
  induction t with
  | nil => simp [replaySourceLedger]
  | node key rank l r il ir =>
    intro v member
    simp only [replaySourceLedger,List.mem_cons,List.mem_append,List.mem_map] at member
    rcases member with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · norm_num [ReplaySourceData.root]
    · exact mul_nonneg (ReplaySourceStep.weight_positive _).le (il u hu)
    · exact mul_nonneg (ReplaySourceStep.weight_positive _).le (ir u hu)

def ReplaySourceData.sourceWeight (v : ReplaySourceData) : ℝ :=
  v.mass/replayStrictMark^v.counts.total*Real.exp (-(criticalDualCreditLog*v.endCredit))

theorem ReplaySourceStep.mark_power (step : ReplaySourceStep) (C : StrictReplayCounts) :
    replayStrictMark^(step.counts C).total=step.mark*replayStrictMark^C.total := by
  rw [step.total_strict]
  cases step <;> simp [strict,mark,pow_succ,mul_comm]

theorem ReplaySourceData.sourceWeight_prepend (step : ReplaySourceStep) (v : ReplaySourceData) :
    (v.prepend step).sourceWeight=step.kind.source*v.sourceWeight := by
  have markp : 0<step.mark := by
    cases step <;> norm_num [ReplaySourceStep.mark,ReplaySourceStep.strict,replayStrictMark]
  have zp : 0<replayStrictMark := by norm_num [replayStrictMark]
  have powerp : replayStrictMark^v.counts.total≠0 := pow_ne_zero _ zp.ne'
  have credit := step.kind.probability_credit_source
  unfold sourceWeight
  rw [prepend_endCredit]
  change (step.weight*v.mass)/replayStrictMark^(step.counts v.counts).total*
    Real.exp (-(criticalDualCreditLog*(step.kind.credit+v.endCredit)))=_
  rw [step.mark_power,show -(criticalDualCreditLog*(step.kind.credit+v.endCredit))=
    -(criticalDualCreditLog*step.kind.credit)+-(criticalDualCreditLog*v.endCredit) by ring,Real.exp_add]
  unfold ReplaySourceStep.weight
  field_simp [markp.ne',powerp]
  rw [←credit]
  ring

theorem ReplaySourceData.sourceWeight_root : ReplaySourceData.root.sourceWeight=1 := by
  simp [sourceWeight,root,endCredit,centeredWordBalance,StrictReplayCounts.credit,StrictReplayCounts.total,
    StrictReplayCounts.zero]

def ReplaySourceData.kernelValue (v : ReplaySourceData) (m : Nat) (k : Int) : ℝ :=
  v.sourceWeight*replayKernel criticalTilt (m+v.word.count false)
    (k-(v.word.length+v.counts.rankCharge:Nat))

theorem ReplaySourceData.kernelValue_prepend (step : ReplaySourceStep) (v : ReplaySourceData)
    (m : Nat) (k : Int) :
    (v.prepend step).kernelValue m k=
      step.kind.source*v.kernelValue (m+step.kind.eligibleIncrement) (k-step.kind.rankCharge) := by
  unfold kernelValue
  rw [sourceWeight_prepend]
  change step.kind.source*v.sourceWeight*replayKernel criticalTilt (m+(step.word v.word).count false)
    (k-((step.word v.word).length+(step.counts v.counts).rankCharge:Nat))=_
  rw [step.eligible_count,step.total_charge]
  push_cast
  rw [show m+(step.kind.eligibleIncrement+v.word.count false)=
    m+step.kind.eligibleIncrement+v.word.count false by omega]
  rw [show k-((step.kind.rankCharge:Int)+((v.word.length:Int)+(v.counts.rankCharge:Int)))=
    k-(step.kind.rankCharge:Int)-((v.word.length:Int)+(v.counts.rankCharge:Int)) by ring]
  ring

/-- Exact finite reindexing of the old original-position deletion count. -/
theorem replaySourceLedger_kernel (t : Tree) (m : Nat) (k : Int) :
    ((replaySourceLedger t).map (fun v => v.kernelValue m k)).sum=originalReplayKernelFold t m k := by
  induction t generalizing m k with
  | nil => simp [replaySourceLedger,originalReplayKernelFold]
  | node key rank l r il ir =>
    have kinds := actualReplaySourceSteps_kind key rank l r
    have root : ReplaySourceData.root.kernelValue m k=replayKernel criticalTilt m k := by
      unfold ReplaySourceData.kernelValue
      rw [ReplaySourceData.sourceWeight_root]
      simp [ReplaySourceData.root,
        StrictReplayCounts.rankCharge,StrictReplayCounts.zero]
    simp only [replaySourceLedger,List.map_cons,List.map_append,List.map_map,List.sum_cons,List.sum_append,
      Function.comp_def,root,ReplaySourceData.kernelValue_prepend]
    rw [List.sum_map_mul_left,List.sum_map_mul_left,il,ir]
    simp only [originalReplayKernelFold,kinds.1,kinds.2]
    ring

end
end WAVLTree
