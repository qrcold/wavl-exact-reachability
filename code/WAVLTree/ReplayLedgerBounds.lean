import WAVLTree.ReplayBandDepthSum

namespace WAVLTree
noncomputable section
open Finset

theorem ReplaySourceStep.depth_increment (step : ReplaySourceStep) (w : List Bool) (C : StrictReplayCounts) :
    (step.word w).length+(step.counts C).total=w.length+C.total+1 := by
  rw [step.total_strict]
  cases step <;> simp [word,strict] <;> omega

theorem replaySourceLedger_depth (t : Tree) :
    ∀ v∈replaySourceLedger t,v.word.length+v.counts.total<size t := by
  induction t with
  | nil => simp [replaySourceLedger]
  | node key rank l r il ir =>
    intro v member
    simp only [replaySourceLedger,List.mem_cons,List.mem_append,List.mem_map] at member
    rcases member with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · simp [ReplaySourceData.root,StrictReplayCounts.total,StrictReplayCounts.zero,size]
    · change ((actualReplaySourceSteps key rank l r).1.word u.word).length+
        ((actualReplaySourceSteps key rank l r).1.counts u.counts).total<size (.node key rank l r)
      rw [ReplaySourceStep.depth_increment]
      have child := il u hu
      simp only [size]
      omega
    · change ((actualReplaySourceSteps key rank l r).2.word u.word).length+
        ((actualReplaySourceSteps key rank l r).2.counts u.counts).total<size (.node key rank l r)
      rw [ReplaySourceStep.depth_increment]
      have child := ir u hu
      simp only [size]
      omega

theorem replaySourceData_endpoint_upper (v : ReplaySourceData) : v.endCredit≤(v.word.length:ℝ) := by
  have negative := v.counts.credit_nonpositive
  have theta := criticalTheta_bounds.2
  have count : 0≤(v.word.count true:ℝ) := by positivity
  have length : 0≤(v.word.length:ℝ) := by positivity
  rw [ReplaySourceData.endCredit,centeredWordBalance_count]
  nlinarith only [negative,theta,count,length]

def replayAllCounts (N : Nat) : StrictReplayCounts := ⟨N,N,N⟩

/-- A finite cover of EVERY actual screened source, without discarding
repeated analysis signatures or replacing the original target tree. -/
theorem replaySourceLedger_band_cover (t : Tree) (v : ReplaySourceData) (member : v∈replaySourceLedger t)
    (B : Nat) (A : ℝ) (large : B≤v.word.count false) (barrier : 0≤A+v.lowCredit) :
    ∃ i∈range (size t+1),∃ C∈(replayAllCounts (size t)).below,
      ∃ j∈range (⌈A⌉₊+size t+1),replaySourceInBand v (B+i) C A j := by
  have depth := replaySourceLedger_depth t v member
  have eligible : v.word.count false≤v.word.length := List.count_le_length
  have big : B≤v.word.length := large.trans eligible
  let i := v.word.length-B
  have iEq : B+i=v.word.length := by dsimp [i]; omega
  have iBound : i<size t+1 := by dsimp [i]; omega
  have counts : v.counts∈(replayAllCounts (size t)).below := by
    apply (StrictReplayCounts.below_mem _ _).mpr
    change v.counts.one≤size t ∧ v.counts.two≤size t ∧ v.counts.cover≤size t
    unfold StrictReplayCounts.total at depth
    omega
  have endpoint := replaySourceLedger_low_endpoint t v member
  have positive : 0≤A+v.endCredit := by linarith only [barrier,endpoint]
  let j := ⌊A+v.endCredit⌋₊
  have lower : (j:ℝ)≤A+v.endCredit := Nat.floor_le positive
  have upper : A+v.endCredit<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have ceil : A≤(⌈A⌉₊:ℝ) := Nat.le_ceil A
  have endHi : v.endCredit≤(size t:ℝ) := (replaySourceData_endpoint_upper v).trans (by exact_mod_cast (show v.word.length≤size t by omega))
  have jBound : j≤⌈A⌉₊+size t := Nat.floor_le_of_le (by push_cast; linarith only [ceil,endHi])
  refine ⟨i,mem_range.mpr iBound,v.counts,counts,j,mem_range.mpr (by omega),?_⟩
  refine ⟨iEq.symm,rfl,barrier,?_,?_⟩
  · linarith only [lower]
  · linarith only [upper]

end
end WAVLTree
