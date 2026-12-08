import WAVLTree.ReplaySourceClassSum

namespace WAVLTree
noncomputable section
open Finset

/-- The full screened deletion sum, covering ALL original positions,
all genuine depths, all strict counts and all endpoint bands. -/
theorem originalLowBarrierFold_global {t : Tree} (ht : RankWAVL t)
    (B : Nat) (large : 2≤B) (A : ℝ) (H : Int) (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) :
    originalLowBarrierFold t B 0 H 0 A*((B:ℝ)*Real.sqrt (B:ℝ))≤
      2*replaySourceClassBudget*Real.exp (criticalDualCreditLog*A)*Real.sqrt (rankSlotDensity t) := by
  have cover := mul_le_mul_of_nonneg_right (originalLowBarrierFold_grid t B A H)
    (show 0≤(B:ℝ)*Real.sqrt (B:ℝ) by positivity)
  have grid := replayBandGrid_budget ht B large A H Ap small
  have factor :
      (∑ C∈(replayAllCounts (size t)).below,∑ j∈range (⌈A⌉₊+size t+1),
        2*(Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
          replayBandCost C j*Real.sqrt (rankSlotDensity t))=
      (2*Real.exp (criticalDualCreditLog*A)*Real.sqrt (rankSlotDensity t))*
        (∑ C∈(replayAllCounts (size t)).below,∑ j∈range (⌈A⌉₊+size t+1),replaySourceClassCoefficient C j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro C hC
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold replaySourceClassCoefficient
    rw [show criticalDualCreditLog*A-criticalDualCreditLog*(j:ℝ)=
      criticalDualCreditLog*A+-(criticalDualCreditLog*(j:ℝ)) by ring,Real.exp_add]
    ring
  rw [factor] at grid
  have total := mul_le_mul_of_nonneg_left
    (replaySourceClassCoefficient_total_sum (size t) (⌈A⌉₊+size t+1))
    (show 0≤2*Real.exp (criticalDualCreditLog*A)*Real.sqrt (rankSlotDensity t) by positivity)
  nlinarith only [cover,grid,total]

theorem originalLowBarrierFold_density {t : Tree} (ht : RankWAVL t)
    (B : Nat) (large : 2≤B) (A : ℝ) (H : Int) (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) :
    originalLowBarrierFold t B 0 H 0 A*((B:ℝ)*Real.sqrt (B:ℝ))≤
      2*replaySourceClassBudget*Real.exp (criticalDualCreditLog*A)*rankSlotDensity t := by
  have globalBound := originalLowBarrierFold_global ht B large A H Ap small
  have density := rankSlotDensity_ge_one ht
  have root := Real.sq_sqrt (rankSlotDensity_positive t).le
  have rootp := Real.sqrt_nonneg (rankSlotDensity t)
  have compare : Real.sqrt (rankSlotDensity t)≤rankSlotDensity t := by nlinarith only [density,root,rootp]
  have scaled := mul_le_mul_of_nonneg_left compare
    (show 0≤2*replaySourceClassBudget*Real.exp (criticalDualCreditLog*A) by
      have p := replaySourceClassBudget_positive.le
      positivity)
  exact globalBound.trans scaled

end
end WAVLTree
