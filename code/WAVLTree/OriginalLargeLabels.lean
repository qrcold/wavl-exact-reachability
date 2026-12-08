import WAVLTree.ReplayLowGlobalBudget

namespace WAVLTree
noncomputable section

def originalLargeLabels : Tree→Nat→Nat→Nat→Nat
  | .nil,_,_,_ => 0
  | .node key rank l r,B,c,m =>
    (if B≤m then m.choose (rank+c) else 0)+
      originalLargeLabels l B (c+if is22 (.node key rank l r) then 1 else 0)
        (m+if level l=rank ∧ level r=rank then 1 else 0)+
      originalLargeLabels r B c m

theorem target_original_parts_large (t : Tree) (B c m : Nat) :
    (targetLabelParts t c m).1≤2^B*size t+originalLargeLabels t B c m := by
  induction t generalizing c m with
  | nil => simp [targetLabelParts,originalLargeLabels,size]
  | node key rank l r il ir =>
    have source : m.choose (rank+c)≤2^B+(if B≤m then m.choose (rank+c) else 0) := by
      by_cases large : B≤m
      · simp only [ite_eq_left large]
        exact Nat.le_add_left _ _
      · rw [ite_eq_right large,Nat.add_zero]
        exact (Nat.choose_le_two_pow m (rank+c)).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have left := il (c+if is22 (.node key rank l r) then 1 else 0)
      (m+if level l=rank ∧ level r=rank then 1 else 0)
    have right := ir c m
    simp only [targetLabelParts,originalLargeLabels,size]
    nlinarith only [source,left,right]

theorem replaySource_normalization (edge : ReplayEdgeKind) (m : Nat) (k : Int) :
    edge.source*(criticalTilt^(k-(edge.rankCharge:Int))/(1+criticalTilt)^(m+edge.eligibleIncrement))=
      criticalTilt^k/(1+criticalTilt)^m := by
  have sp := criticalTilt_pos.ne'
  have ap : 1+criticalTilt≠0 := by linarith [criticalTilt_pos]
  rw [edge.source_charge,zpow_sub₀ sp,zpow_natCast,pow_add]
  field_simp
  <;> ring

/-- Exact normalization of the LARGE terms of the protected deletion
count, with all covers and eligible parameters inherited unchanged. -/
theorem originalEligibleKernelFold_exact {t : Tree} (ht : RankWAVL t) (B c m : Nat) :
    originalEligibleKernelFold t B m ((level t:Int)+c-1)=
      criticalTilt^((level t:Int)+c-1)/(1+criticalTilt)^m*(originalLargeLabels t B c m:ℝ) := by
  induction ht generalizing c m with
  | nil => simp [originalEligibleKernelFold,originalLargeLabels]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    let e := actualReplayEdges key rank l r
    have charges := actualReplay_rank_charges valid c
    have increments := actualReplay_eligible_increments key rank l r
    have parent : (level (.node key rank l r):Int)+c-1=(rank+c:Nat) := by
      simp only [level,Nat.cast_add,Nat.cast_one]
      omega
    have leftIndex : (rank+c:Int)-(e.1.rankCharge:Int)=
        (level l:Int)+(c+if is22 (.node key rank l r) then 1 else 0:Nat)-1 := charges.1.symm
    have rightIndex : (rank+c:Int)-(e.2.rankCharge:Int)=(level r:Int)+c-1 := charges.2.symm
    rw [originalEligibleKernelFold,parent]
    change (if B≤m then replayKernel criticalTilt m (rank+c:Nat) else 0)+
      e.1.source*originalEligibleKernelFold l B (m+e.1.eligibleIncrement) ((rank+c:Int)-e.1.rankCharge)+
      e.2.source*originalEligibleKernelFold r B (m+e.2.eligibleIncrement) ((rank+c:Int)-e.2.rankCharge)=_
    rw [leftIndex,rightIndex,il,ir]
    have leftScale := replaySource_normalization e.1 m (rank+c:Int)
    have rightScale := replaySource_normalization e.2 m (rank+c:Int)
    rw [leftIndex] at leftScale
    rw [rightIndex] at rightScale
    simp only [originalLargeLabels,Nat.cast_add]
    have lInc : e.1.eligibleIncrement=(if level l=rank ∧ level r=rank then 1 else 0) := increments.1
    have rInc : e.2.eligibleIncrement=0 := increments.2
    simp only [lInc,rInc,Nat.add_zero,Nat.cast_add] at leftScale rightScale ⊢
    have rootScale : (if B≤m then replayKernel criticalTilt m (rank+c:Nat) else 0)=
        criticalTilt^(rank+c:Int)/(1+criticalTilt)^m*((if B≤m then m.choose (rank+c) else 0:Nat):ℝ) := by
      by_cases large : B≤m
      · rw [ite_eq_left large,ite_eq_left large,replayKernel_nat criticalTilt criticalTilt_pos]
        have power : criticalTilt^(rank+c:Nat)=criticalTilt^(rank+c:Int) := by
          rw [←zpow_natCast]
          push_cast
          rfl
        rw [power]
        ring
      · simp only [large,ite_false,Nat.cast_zero,mul_zero]
    push_cast at rootScale
    rw [rootScale]
    by_cases large : B≤m <;> simp only [large,ite_true,ite_false,Nat.cast_zero]
    all_goals
      linear_combination
        (originalLargeLabels l B (c+if is22 (.node key rank l r) then 1 else 0)
          (m+if level l=rank ∧ level r=rank then 1 else 0):ℝ)*leftScale+
        (originalLargeLabels r B c m:ℝ)*rightScale

theorem restore_original_large_normalized {t : Tree} (ht : RankWAVL t) (B : Nat) :
    ((targetLabelParts t 1 0).1:ℝ)≤(2:ℝ)^B*(size t:ℝ)+
      (criticalTilt⁻¹)^level t*originalEligibleKernelFold t B 0 (level t) := by
  have labels : ((targetLabelParts t 1 0).1:ℝ)≤(2:ℝ)^B*(size t:ℝ)+(originalLargeLabels t B 1 0:ℝ) := by
    exact_mod_cast target_original_parts_large t B 1 0
  have exactKernel := originalEligibleKernelFold_exact ht B 1 0
  have index : (level t:Int)+(1:Nat)-1=(level t:Int) := by omega
  simp only [index,pow_zero,div_one,zpow_natCast] at exactKernel
  have cancellation : (criticalTilt⁻¹)^level t*criticalTilt^level t=1 := by
    rw [←mul_pow,inv_mul_cancel₀ criticalTilt_pos.ne',one_pow]
  have scale := congrArg (fun z : ℝ => (criticalTilt⁻¹)^level t*z) exactKernel
  rw [←mul_assoc,cancellation,one_mul] at scale
  rw [scale]
  exact labels

end
end WAVLTree
