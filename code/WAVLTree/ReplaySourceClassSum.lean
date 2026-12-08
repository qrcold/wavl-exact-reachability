import WAVLTree.ReplayGeometricBudget

namespace WAVLTree
noncomputable section
open Finset

def replayStrictDecay : ℝ := replayStrictMark⁻¹
def replayEndpointDecay : ℝ := Real.exp (-criticalDualCreditLog)

theorem replayStrictDecay_bounds : 0<replayStrictDecay ∧ replayStrictDecay<1 := by
  norm_num [replayStrictDecay,replayStrictMark]

theorem replayEndpointDecay_bounds : 0<replayEndpointDecay ∧ replayEndpointDecay<1 := by
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith [criticalDualCreditLog_pos])⟩

theorem replayEndpointDecay_power (j : Nat) :
    Real.exp (-(criticalDualCreditLog*(j:ℝ)))=replayEndpointDecay^j := by
  rw [show -(criticalDualCreditLog*(j:ℝ))=(j:ℝ)*(-criticalDualCreditLog) by ring,Real.exp_nat_mul]
  rfl

theorem replayGeometric_affine (r : ℝ) (rp : 0≤r) (small : r<1) (K : ℝ) (big : 1≤K) (J : Nat) :
    (∑ j∈range J,r^j*((j:ℝ)+K))≤K*replayGeometricSquare r := by
  have Kp : 0≤K := by linarith only [big]
  have each (j : Nat) : r^j*((j:ℝ)+K)≤K*(((j:ℝ)+1)^2*r^j) := by
    have jp : 0≤(j:ℝ) := by positivity
    have first := mul_nonneg jp (show 0≤K-1 by linarith only [big])
    have second := mul_nonneg (sq_nonneg (j:ℝ)) Kp
    have polynomial : (j:ℝ)+K≤((j:ℝ)+1)^2*K := by nlinarith only [jp,first,second]
    have paid := mul_le_mul_of_nonneg_left polynomial (pow_nonneg rp j)
    nlinarith only [paid]
  have paid := sum_le_sum (s:=range J) (fun j hj => each j)
  rw [←mul_sum] at paid
  exact paid.trans (mul_le_mul_of_nonneg_left (replayGeometricSquare_partial r rp small (range J)) Kp)

def replayBandCommonConstant : ℝ := 12*centeredBallotConstant criticalTheta*markedReplayRelativeBudget

theorem replayBandCommonConstant_positive : 0<replayBandCommonConstant := by
  unfold replayBandCommonConstant
  have a := centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)
  have b := markedReplayRelativeBudget_positive
  positivity

def replaySourceClassCoefficient (C : StrictReplayCounts) (j : Nat) : ℝ :=
  (Real.exp (-(criticalDualCreditLog*(j:ℝ)))/replayStrictMark^C.total)*replayBandCost C j

theorem replaySourceClassCoefficient_nonnegative (C : StrictReplayCounts) (j : Nat) :
    0≤replaySourceClassCoefficient C j := by
  have mark : 0<replayStrictMark := by norm_num [replayStrictMark]
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos mark _).le) (replayBandCost_nonnegative C j)

theorem replaySourceClassCoefficient_formula (C : StrictReplayCounts) (j : Nat) :
    replaySourceClassCoefficient C j=replayBandCommonConstant*(replayStrictDecay^C.total)*
      (C.below.card:ℝ)*(replayEndpointDecay^j*((j:ℝ)+(criticalStrictCreditBound*C.total+2))) := by
  unfold replaySourceClassCoefficient replayBandCost replayBandCommonConstant replayStrictDecay
  rw [replayEndpointDecay_power,div_eq_mul_inv,←inv_pow]
  ring

theorem replaySourceClassCoefficient_endpoint_sum (C : StrictReplayCounts) (J : Nat) :
    (∑ j∈range J,replaySourceClassCoefficient C j)≤
      replayBandCommonConstant*replayGeometricSquare replayEndpointDecay*
        (replayStrictDecay^C.total)*(C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2) := by
  have D := critical_strict_credits_bounded.1.le
  have costPositive : 0≤criticalStrictCreditBound*C.total := mul_nonneg D (Nat.cast_nonneg _)
  have big : 1≤criticalStrictCreditBound*C.total+2 := by linarith only [costPositive]
  have aff := replayGeometric_affine replayEndpointDecay replayEndpointDecay_bounds.1.le replayEndpointDecay_bounds.2
    (criticalStrictCreditBound*C.total+2) big J
  have factor : 0≤replayBandCommonConstant*(replayStrictDecay^C.total)*(C.below.card:ℝ) := by
    have a := replayBandCommonConstant_positive.le
    have r := replayStrictDecay_bounds.1.le
    positivity
  have paid := mul_le_mul_of_nonneg_left aff factor
  simp_rw [replaySourceClassCoefficient_formula]
  rw [←mul_sum]
  convert paid using 1 <;> ring

def replaySourceClassBudget : ℝ := replayBandCommonConstant*replayGeometricSquare replayEndpointDecay*
  (criticalStrictCreditBound+2)*(replayGeometricSquare replayStrictDecay)^3

theorem replaySourceClassBudget_positive : 0<replaySourceClassBudget := by
  unfold replaySourceClassBudget
  have a := replayBandCommonConstant_positive
  have b := replayGeometricSquare_positive _ replayEndpointDecay_bounds.1.le replayEndpointDecay_bounds.2
  have c := replayGeometricSquare_positive _ replayStrictDecay_bounds.1.le replayStrictDecay_bounds.2
  have d := critical_strict_credits_bounded.1
  positivity

theorem replaySourceClassCoefficient_total_sum (N J : Nat) :
    (∑ C∈(replayAllCounts N).below,∑ j∈range J,replaySourceClassCoefficient C j)≤replaySourceClassBudget := by
  have paid := sum_le_sum (s:=(replayAllCounts N).below)
    (fun C hC => replaySourceClassCoefficient_endpoint_sum C J)
  have common : 0≤replayBandCommonConstant*replayGeometricSquare replayEndpointDecay :=
    mul_nonneg replayBandCommonConstant_positive.le
      (replayGeometricSquare_positive _ replayEndpointDecay_bounds.1.le replayEndpointDecay_bounds.2).le
  have allCounts := mul_le_mul_of_nonneg_left
    (strictReplayCounts_geometric_budget replayStrictDecay replayStrictDecay_bounds.1.le replayStrictDecay_bounds.2 N) common
  have equal :
      (∑ C∈(replayAllCounts N).below,replayBandCommonConstant*replayGeometricSquare replayEndpointDecay*
        replayStrictDecay^C.total*(C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2))=
      (replayBandCommonConstant*replayGeometricSquare replayEndpointDecay)*
        (∑ C∈(replayAllCounts N).below,replayStrictDecay^C.total*(C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro C hC
    ring
  rw [equal] at paid
  unfold replaySourceClassBudget
  nlinarith only [paid,allCounts]

end
end WAVLTree
