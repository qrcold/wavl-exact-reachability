import WAVLTree.ReplayLedgerBounds

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def replayBandGrid (t : Tree) (B : Nat) (A : ℝ) (H : Int) : ℝ :=
  ∑ C∈(replayAllCounts (size t)).below,∑ j∈range (⌈A⌉₊+size t+1),
    ∑ i∈range (size t+1),replayLedgerBandContribution (replaySourceLedger t) (B+i) C A j H

theorem ReplaySourceData.kernelValue_nonnegative (v : ReplaySourceData) (m : Nat) (k : Int) (mass : 0≤v.mass) :
    0≤v.kernelValue m k := by
  unfold kernelValue sourceWeight
  have mark : 0<replayStrictMark := by norm_num [replayStrictMark]
  exact mul_nonneg (mul_nonneg (div_nonneg mass (pow_pos mark _).le) (Real.exp_pos _).le)
    (replayKernel_nonneg _ criticalTilt_pos _ _)

/-- Every screened large-binomial source is charged to one of its own
actual depth/count/endpoint bands. Repeated source positions remain counted. -/
theorem originalLowBarrierFold_grid (t : Tree) (B : Nat) (A : ℝ) (H : Int) :
    originalLowBarrierFold t B 0 H 0 A≤replayBandGrid t B A H := by
  let Ns := range (size t+1)
  let Cs := (replayAllCounts (size t)).below
  let Js := range (⌈A⌉₊+size t+1)
  let term := fun (v : ReplaySourceData) C j i =>
    if replaySourceInBand v (B+i) C A j then v.kernelValue 0 H else 0
  have each (v : ReplaySourceData) (member : v∈replaySourceLedger t) :
      (if B≤v.word.count false ∧ 0≤A+v.lowCredit then v.kernelValue 0 H else 0)≤
        ∑ C∈Cs,∑ j∈Js,∑ i∈Ns,term v C j i := by
    have kernel := ReplaySourceData.kernelValue_nonnegative v 0 H (replaySourceLedger_nonnegative t v member)
    have positive (C : StrictReplayCounts) (j i : Nat) : 0≤term v C j i := by
      dsimp [term]
      split_ifs
      · exact kernel
      · exact le_rfl
    by_cases screened : B≤v.word.count false ∧ 0≤A+v.lowCredit
    · rw [ite_eq_left screened]
      obtain ⟨i,hi,C,hC,j,hj,inside⟩ := replaySourceLedger_band_cover t v member B A screened.1 screened.2
      have first : v.kernelValue 0 H≤∑ i∈Ns,term v C j i := by
        have paid := single_le_sum (fun i hi => positive C j i) hi
        simpa only [term,inside,ite_true] using paid
      have second : (∑ i∈Ns,term v C j i)≤∑ j∈Js,∑ i∈Ns,term v C j i :=
        single_le_sum (fun j hj => sum_nonneg (fun i hi => positive C j i)) hj
      have third : (∑ j∈Js,∑ i∈Ns,term v C j i)≤∑ C∈Cs,∑ j∈Js,∑ i∈Ns,term v C j i :=
        single_le_sum (fun C hC => sum_nonneg (fun j hj => sum_nonneg (fun i hi => positive C j i))) hC
      exact first.trans (second.trans third)
    · rw [ite_eq_right screened]
      exact sum_nonneg (fun C hC => sum_nonneg (fun j hj => sum_nonneg (fun i hi => positive C j i)))
  have paid := replayLedger_sum_mono (replaySourceLedger t) _ _ each
  have grid : ((replaySourceLedger t).map (fun v => ∑ C∈Cs,∑ j∈Js,∑ i∈Ns,term v C j i)).sum=
      replayBandGrid t B A H := by
    rw [←replayLedger_finset_interchange]
    unfold replayBandGrid
    apply sum_congr rfl
    intro C hC
    rw [←replayLedger_finset_interchange]
    apply sum_congr rfl
    intro j hj
    rw [←replayLedger_finset_interchange]
    rfl
  rw [grid] at paid
  rw [←replaySourceLedger_low_identity]
  simpa only [replayLedgerLowKernel,Nat.zero_add,zero_add] using paid

theorem replayBandGrid_budget {t : Tree} (ht : RankWAVL t) (B : Nat) (large : 2≤B)
    (A : ℝ) (H : Int) (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) :
    replayBandGrid t B A H*((B:ℝ)*Real.sqrt (B:ℝ))≤
      ∑ C∈(replayAllCounts (size t)).below,∑ j∈range (⌈A⌉₊+size t+1),
        2*(Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
          replayBandCost C j*Real.sqrt (rankSlotDensity t) := by
  unfold replayBandGrid
  rw [sum_mul]
  apply sum_le_sum
  intro C hC
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  exact replayLedgerBandContribution_depth_sum ht B (size t) large C A j H Ap small

end
end WAVLTree
