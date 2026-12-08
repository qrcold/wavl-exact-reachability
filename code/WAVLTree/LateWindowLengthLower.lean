import WAVLTree.LateWindowReplayIdentity

namespace WAVLTree
noncomputable section
open Finset Filter Topology

def lateWindowDeletionRow (H d : Nat) : Nat :=
  let e := lateWindowEarly H
  let t := d-e
  let M := lateWindowRightCount e t (lateWindowBarrier H)
  (lateWindowWords e t (lateWindowBarrier H) M).card*(d-M).choose (H-d)

def lateWindowRowCoefficient : ℝ :=
  criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16*
    binomialWindowConstant (criticalTilt/(1+criticalTilt)) 32*Real.exp (-2*criticalDualCreditLog)/48

theorem lateWindowRowCoefficient_positive : 0<lateWindowRowCoefficient := by
  unfold lateWindowRowCoefficient criticalBinomialLowerConstant binomialWindowConstant
  positivity

theorem lateWindow_final_credit_eventually :
    ∀ᶠ H : Nat in atTop,∀ d∈criticalDepthWindow H,
      1≤criticalTheta*d-lateWindowRightCount (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)+lateWindowBarrier H ∧
      criticalTheta*d-lateWindowRightCount (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)+lateWindowBarrier H<2 := by
  filter_upwards [eventually_ge_atTop 1024,lateWindowInnerWidth_tendsto.eventually_ge_atTop 50] with H large Klarge
  intro d hd
  have scales := lateWindow_fixed_scale_conditions H d large Klarge hd
  have barrier := (lateWindowBarrier_properties H (by omega)).1
  have ep : (50:ℝ)≤lateWindowEarly H := by exact_mod_cast (show 50≤lateWindowEarly H by omega)
  have er : 0≤(lateWindowEarly H:ℝ) := by positivity
  have thetaE := mul_le_mul_of_nonneg_right (show (1/10:ℝ)≤criticalTheta by linarith [criticalTheta_bounds.1]) er
  have latePositive : 0≤criticalTheta*(d-lateWindowEarly H:Nat) :=
    mul_nonneg (by linarith [criticalTheta_bounds.1]) (Nat.cast_nonneg _)
  have nonnegative : 0≤criticalTheta*((lateWindowEarly H:ℝ)+(d-lateWindowEarly H:Nat))+lateWindowBarrier H-1 := by
    linarith only [ep,thetaE,latePositive,barrier]
  have ending := lateWindowRightCount_credit (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H) nonnegative
  have lenR : (lateWindowEarly H:ℝ)+((d-lateWindowEarly H:Nat):ℝ)=d := by exact_mod_cast scales.1
  simpa only [lenR] using ending

theorem lateWindow_row_lower_eventually :
    ∀ᶠ H : Nat in atTop,∀ d∈criticalDepthWindow H,
      lateWindowRowCoefficient*(H:ℝ)^criticalDensityPower≤
        (H:ℝ)^2*criticalTilt^H*(lateWindowDeletionRow H d:ℝ) := by
  filter_upwards [lateWindow_endpoint_lower_eventually,lateWindow_kernel_lower_eventually,
    lateWindow_final_credit_eventually,eventually_ge_atTop 1024,
    lateWindowInnerWidth_tendsto.eventually_ge_atTop 50] with H massBound kernelBound credits large Klarge
  intro d hd
  let e := lateWindowEarly H
  let t := d-e
  let A := lateWindowBarrier H
  let M := lateWindowRightCount e t A
  let μ := lateWindowEndpointMass e t A (criticalTheta*d-M)
  let K := replayKernel criticalTilt (d-M) (H-d:Nat)
  let W := Real.exp (-(criticalDualCreditLog*(criticalTheta*d-M)))
  have mass : criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16≤48*(H:ℝ)*Real.sqrt (H:ℝ)*μ := massBound d hd
  have kernel : binomialWindowConstant (criticalTilt/(1+criticalTilt)) 32≤K*Real.sqrt (H:ℝ) := kernelBound d hd
  have credit := credits d hd
  have weight : Real.exp (-2*criticalDualCreditLog)*(H:ℝ)^criticalDensityPower≤W :=
    lateWindow_endpoint_dual_lower H d M (by omega) (le_of_lt credit.2)
  have μp : 0≤μ := lateWindowEndpointMass_nonnegative e t A _
  have Kp : 0≤K := replayKernel_nonneg criticalTilt criticalTilt_pos (d-M) (H-d:Nat)
  have Wp : 0≤W := (Real.exp_pos _).le
  have cp : 0≤criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16 := by
    unfold criticalBinomialLowerConstant
    positivity
  have kernelConst : 0≤binomialWindowConstant (criticalTilt/(1+criticalTilt)) 32 := (Real.exp_pos _).le
  have joined := mul_le_mul mass kernel kernelConst (show 0≤48*(H:ℝ)*Real.sqrt (H:ℝ)*μ by positivity)
  have exponential := mul_le_mul_of_nonneg_left weight (mul_nonneg cp kernelConst)
  have joinedWeight := mul_le_mul_of_nonneg_right joined Wp
  have scales := lateWindow_fixed_scale_conditions H d large Klarge hd
  have identity := lateWindowWords_replay_identity H e t M A
    (lateWindowBarrier_properties H (by omega)).1 (by rw [scales.1]; exact Nat.le_of_lt (criticalDepthWindow_properties H d large hd).2.1)
  have lenR : (e:ℝ)+(t:ℝ)=d := by exact_mod_cast scales.1
  rw [scales.1,lenR] at identity
  change (lateWindowDeletionRow H d:ℝ)*criticalTilt^H=μ*W*K at identity
  have squareRoot := Real.sq_sqrt (show 0≤(H:ℝ) by positivity)
  have product : (48*(H:ℝ)*Real.sqrt (H:ℝ)*μ)*(K*Real.sqrt (H:ℝ))*W=
      48*(H:ℝ)^2*((lateWindowDeletionRow H d:ℝ)*criticalTilt^H) := by
    rw [identity]
    nlinarith only [congrArg (fun z : ℝ => 48*(H:ℝ)*μ*K*W*z) squareRoot]
  rw [product] at joinedWeight
  unfold lateWindowRowCoefficient
  nlinarith only [exponential,joinedWeight]

def lateWindowLengthCoefficient : ℝ := lateWindowRowCoefficient/8

theorem lateWindowLengthCoefficient_positive : 0<lateWindowLengthCoefficient :=
  div_pos lateWindowRowCoefficient_positive (by norm_num)

/-- The actual unmodified operation recipe gains the late-barrier weight
at square-root many disjoint original depths, at constant target density. -/
theorem lateWindowFamily_depth_lower_eventually :
    ∀ᶠ H : Nat in atTop,
      lateWindowLengthCoefficient*(criticalTilt⁻¹)^H*(H:ℝ)^criticalDensityPower≤
        (H:ℝ)*Real.sqrt (H:ℝ)*(recipeLength (lateWindowFamily H):ℝ) := by
  filter_upwards [lateWindow_row_lower_eventually,eventually_ge_atTop 1024] with H rows large
  have summed := sum_le_sum (fun d (hd : d∈criticalDepthWindow H) => rows d hd)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at summed
  have operation := lateWindowFamily_deletion_lower H large
  change 2*(∑ d∈criticalDepthWindow H,lateWindowDeletionRow H d)≤recipeLength (lateWindowFamily H) at operation
  have operationR : (2:ℝ)*(∑ d∈criticalDepthWindow H,(lateWindowDeletionRow H d:ℝ))≤
      (recipeLength (lateWindowFamily H):ℝ) := by exact_mod_cast operation
  have scaledOps := mul_le_mul_of_nonneg_left operationR (show 0≤(H:ℝ)^2*criticalTilt^H by
    have sp:=criticalTilt_pos; positivity)
  have count := criticalDepthWindow_card_lower H
  have countR : (H.sqrt+1:ℝ)≤16*((criticalDepthWindow H).card:ℝ) := by exact_mod_cast count
  have sqrtNat : Real.sqrt (H:ℝ)≤(H.sqrt+1:ℝ) := by
    have strict := Nat.lt_succ_sqrt' H
    have sqR : (H:ℝ)≤(H.sqrt+1:ℝ)^2 := by exact_mod_cast (Nat.le_of_lt strict)
    nlinarith only [sqR,Real.sq_sqrt (show 0≤(H:ℝ) by positivity),Real.sqrt_nonneg (H:ℝ),
      show (0:ℝ)≤H.sqrt+1 by positivity]
  have factorp : 0≤lateWindowRowCoefficient*(H:ℝ)^criticalDensityPower := by
    exact mul_nonneg lateWindowRowCoefficient_positive.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)
  have countPaid := mul_le_mul_of_nonneg_right (sqrtNat.trans countR) factorp
  have aggregate : lateWindowRowCoefficient*(H:ℝ)^criticalDensityPower*Real.sqrt (H:ℝ)≤
      8*(H:ℝ)^2*criticalTilt^H*(recipeLength (lateWindowFamily H):ℝ) := by
    nlinarith only [summed,scaledOps,countPaid]
  have Hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have rootp := Real.sqrt_pos.mpr Hp
  have rootSquare := Real.sq_sqrt Hp.le
  have reduced : lateWindowLengthCoefficient*(H:ℝ)^criticalDensityPower≤
      (H:ℝ)*Real.sqrt (H:ℝ)*criticalTilt^H*(recipeLength (lateWindowFamily H):ℝ) := by
    apply (mul_le_mul_iff_left₀ rootp).mp
    unfold lateWindowLengthCoefficient
    have substitute := congrArg (fun z : ℝ =>
      8*(H:ℝ)*criticalTilt^H*(recipeLength (lateWindowFamily H):ℝ)*z) rootSquare
    nlinarith only [aggregate,substitute]
  have spow : 0<criticalTilt^H := pow_pos criticalTilt_pos H
  have divided := (div_le_iff₀ spow).mpr (show lateWindowLengthCoefficient*(H:ℝ)^criticalDensityPower≤
      ((H:ℝ)*Real.sqrt (H:ℝ)*(recipeLength (lateWindowFamily H):ℝ))*criticalTilt^H by nlinarith only [reduced])
  calc
    _ = (lateWindowLengthCoefficient*(H:ℝ)^criticalDensityPower)/criticalTilt^H := by rw [inv_pow]; ring
    _ ≤ _ := divided

end
end WAVLTree
