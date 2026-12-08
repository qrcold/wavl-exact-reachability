import WAVLTree.ReplayBandKernel
import WAVLTree.ReplayLedgerLowIdentity

namespace WAVLTree
noncomputable section
attribute [local instance] Classical.propDecidable

theorem replayLedger_sum_mono {α : Type} (ledger : List α) (f g : α→ℝ)
    (bound : ∀ v∈ledger,f v≤g v) : (ledger.map f).sum≤(ledger.map g).sum := by
  induction ledger with
  | nil => rfl
  | cons v tail ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (bound v (by simp)) (ih (fun u hu => bound u (by simp [hu])))

def replaySourceInBand (v : ReplaySourceData) (d : Nat) (C : StrictReplayCounts) (A : ℝ) (j : Nat) : Prop :=
  v.word.length=d ∧ v.counts=C ∧ 0≤A+v.lowCredit ∧
    -A+j≤v.endCredit ∧ v.endCredit≤-A+j+1

def replayLedgerBandContribution (ledger : List ReplaySourceData) (d : Nat) (C : StrictReplayCounts)
    (A : ℝ) (j : Nat) (H : Int) : ℝ :=
  (ledger.map (fun v => if replaySourceInBand v d C A j then v.kernelValue 0 H else 0)).sum

theorem replaySourceInBand_kernel_bound (v : ReplaySourceData) (d : Nat) (C : StrictReplayCounts)
    (A : ℝ) (j : Nat) (H : Int) (massp : 0≤v.mass) (inside : replaySourceInBand v d C A j) :
    v.kernelValue 0 H≤
      (Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
        replayBandKernel C A j H d*v.mass := by
  obtain ⟨length,counts,barrier,lower,upper⟩ := inside
  have exponent : -(criticalDualCreditLog*v.endCredit)≤criticalDualCreditLog*A-criticalDualCreditLog*j := by
    nlinarith only [lower,criticalDualCreditLog_pos]
  have expBound := Real.exp_le_exp.mpr exponent
  have kernel := replayBandKernel_dominates v C A j d H counts length lower upper
  have product := mul_le_mul expBound kernel
    (replayKernel_nonneg criticalTilt criticalTilt_pos _ _) (Real.exp_pos _).le
  have den : 0<replayStrictMark^C.total := by norm_num [replayStrictMark]
  have paid := mul_le_mul_of_nonneg_left product (div_nonneg massp den.le)
  have total : v.counts.total=C.total := by rw [counts]
  unfold ReplaySourceData.kernelValue ReplaySourceData.sourceWeight
  simp only [Nat.zero_add,total]
  convert paid using 1 <;> ring

theorem replayLedgerBandContribution_mass (t : Tree) (d : Nat) (C : StrictReplayCounts)
    (A : ℝ) (j : Nat) (H : Int) :
    replayLedgerBandContribution (replaySourceLedger t) d C A j H≤
      (Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
        replayBandKernel C A j H d*strictReplayEndpointMass t d C 0 A (-A+j) 1 := by
  let factor := (Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
    replayBandKernel C A j H d
  have pointwise (v : ReplaySourceData) (member : v∈replaySourceLedger t) :
      (if replaySourceInBand v d C A j then v.kernelValue 0 H else 0)≤
        factor*(if replaySourceInBand v d C A j then v.mass else 0) := by
    by_cases inside : replaySourceInBand v d C A j
    · rw [ite_eq_left inside,ite_eq_left inside]
      exact replaySourceInBand_kernel_bound v d C A j H (replaySourceLedger_nonnegative t v member) inside
    · simp only [inside,ite_false,mul_zero,le_refl]
  have sum := replayLedger_sum_mono (replaySourceLedger t) _ _ pointwise
  rw [List.sum_map_mul_left] at sum
  rw [←replaySourceLedger_endpoint_identity]
  change replayLedgerBandContribution (replaySourceLedger t) d C A j H≤
    factor*replayLedgerEndpointMass (replaySourceLedger t) d C 0 A (-A+j) 1
  have equal : ((replaySourceLedger t).map (fun v => if replaySourceInBand v d C A j then v.mass else 0)).sum=
      replayLedgerEndpointMass (replaySourceLedger t) d C 0 A (-A+j) 1 := by
    unfold replayLedgerEndpointMass
    congr 1
    apply List.map_congr_left
    intro v member
    by_cases inside : replaySourceInBand v d C A j
    · have condition := inside
      simp only [replaySourceInBand] at condition
      simp only [inside,ite_true,zero_add,Nat.cast_one,condition,true_and]
    · have condition := inside
      simp only [replaySourceInBand] at condition
      simp only [inside,ite_false,zero_add,Nat.cast_one,condition]
  rw [←equal]
  exact sum

def replayBandCost (C : StrictReplayCounts) (j : Nat) : ℝ :=
  12*centeredBallotConstant criticalTheta*markedReplayRelativeBudget*(C.below.card:ℝ)*
    ((j:ℝ)+criticalStrictCreditBound*C.total+2)

/-- One endpoint band, exact strict counts, and an arbitrary genuine depth.
Its local mass and kernel are charged jointly. -/
theorem replayLedgerBandContribution_cutoff {t : Tree} (ht : RankWAVL t)
    (B d : Nat) (large : 2≤B) (later : B≤d) (C : StrictReplayCounts) (A : ℝ) (j : Nat) (H : Int)
    (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) :
    replayLedgerBandContribution (replaySourceLedger t) d C A j H*((B:ℝ)*Real.sqrt (B:ℝ))≤
      (Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
        replayBandCost C j*Real.sqrt (rankSlotDensity t)*replayBandKernel C A j H d := by
  have mass := replayLedgerBandContribution_mass t d C A j H
  have scale := mul_le_mul_of_nonneg_right mass
    (show 0≤(B:ℝ)*Real.sqrt (B:ℝ) by positivity)
  have endp : 0≤-A+(j:ℝ)+A := by
    have jp : 0≤(j:ℝ) := by positivity
    linarith only [jp]
  have localBound := strictReplayEndpointMass_cutoff_local ht B d large later C A (-A+j) 1 Ap small endp
  have coefficient : 0≤(Real.exp (criticalDualCreditLog*A-criticalDualCreditLog*j)/replayStrictMark^C.total)*
      replayBandKernel C A j H d := by
    have mark : 0<replayStrictMark := by norm_num [replayStrictMark]
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos mark _).le) (replayBandKernel_nonnegative C A j d H)
  have paid := mul_le_mul_of_nonneg_left localBound coefficient
  simp only [strictReplayEndpointBudget,replayBandCost,Nat.cast_one] at paid ⊢
  nlinarith only [scale,paid]

end
end WAVLTree
