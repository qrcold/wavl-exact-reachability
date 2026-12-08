import WAVLTree.ReplayBandContribution

namespace WAVLTree
noncomputable section
open Finset

theorem markedReplayRelativeBudget_positive : 0<markedReplayRelativeBudget := by
  unfold markedReplayRelativeBudget
  have a := markedReplayPositiveBudget_positive
  have b := markedReplaySurvivalBudget_positive
  positivity

theorem replayBandCost_nonnegative (C : StrictReplayCounts) (j : Nat) : 0≤replayBandCost C j := by
  unfold replayBandCost
  have a := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have b := markedReplayRelativeBudget_positive.le
  have c := critical_strict_credits_bounded.1.le
  positivity

theorem replayLedgerBandContribution_nonnegative (t : Tree) (d : Nat) (C : StrictReplayCounts)
    (A : ℝ) (j : Nat) (H : Int) :
    0≤replayLedgerBandContribution (replaySourceLedger t) d C A j H := by
  unfold replayLedgerBandContribution
  apply List.sum_nonneg
  intro x member
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
  split_ifs
  · unfold ReplaySourceData.kernelValue ReplaySourceData.sourceWeight
    have mass := replaySourceLedger_nonnegative t v hv
    have mark : 0<replayStrictMark := by norm_num [replayStrictMark]
    exact mul_nonneg (mul_nonneg (div_nonneg mass (pow_pos mark _).le) (Real.exp_pos _).le)
      (replayKernel_nonneg _ criticalTilt_pos _ _)
  · exact le_rfl

/-- One fixed endpoint band and exact strict counts, summed over EVERY
original depth, already has the desired three-halves cutoff saving. -/
theorem replayLedgerBandContribution_depth_sum {t : Tree} (ht : RankWAVL t)
    (B N : Nat) (large : 2≤B) (C : StrictReplayCounts) (A : ℝ) (j : Nat) (H : Int)
    (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) :
    (∑ i∈range (N+1),replayLedgerBandContribution (replaySourceLedger t) (B+i) C A j H)*
        ((B:ℝ)*Real.sqrt (B:ℝ))≤
      2*(Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
        replayBandCost C j*Real.sqrt (rankSlotDensity t) := by
  have each (i : Nat) (hi : i∈range (N+1)) :=
    replayLedgerBandContribution_cutoff ht B (B+i) large (by omega) C A j H Ap small
  have paid := sum_le_sum each
  rw [←sum_mul,←mul_sum] at paid
  have coefficient : 0≤(Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
      replayBandCost C j*Real.sqrt (rankSlotDensity t) := by
    have mark : 0<replayStrictMark := by norm_num [replayStrictMark]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos mark _).le)
      (replayBandCost_nonnegative C j)) (Real.sqrt_nonneg _)
  have kernels := mul_le_mul_of_nonneg_left (replayBandKernel_sum C A j B N H) coefficient
  nlinarith only [paid,kernels]

end
end WAVLTree
