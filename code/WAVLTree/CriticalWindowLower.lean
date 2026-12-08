import WAVLTree.CriticalWindowGeometry

namespace WAVLTree
noncomputable section
open Finset

def criticalWindowRowCoefficient : ℝ := Real.exp (-criticalWindowEntropyLoss-2*binomialStirlingLoss)

theorem criticalWindowRowCoefficient_pos : 0<criticalWindowRowCoefficient := Real.exp_pos _

theorem criticalWindow_row_lower (H d : Nat) (hH : 1024≤H) (hd : d∈criticalDepthWindow H) :
    criticalWindowRowCoefficient*(criticalTilt⁻¹)^H≤(H+1:ℝ)*
      (d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (H-d):Nat) := by
  have geometry := criticalDepthWindow_properties H d hH hd
  let m := criticalRightCount d
  let r := H-d
  let c := d-m-r
  have hm : 0<m := geometry.2.2.1
  have hr : 0<r := geometry.2.2.2.1
  have hc : 0<c := by dsimp [c,m,r]; omega
  have decomp : m+r+c=d := by dsimp [c,m,r]; omega
  have rankCost : H=d+r := by dsimp [r]; omega
  have dp : (0:ℝ)<d := by exact_mod_cast geometry.1
  have credit0 : (0:ℝ)≤criticalTheta*d-m := by
    have h := Nat.floor_le (mul_nonneg (by linarith [criticalTheta_bounds.1] : 0≤criticalTheta) dp.le)
    change (m:ℝ)≤criticalTheta*d at h
    linarith
  have credit1 : criticalTheta*d-m≤1 := by
    have h := Nat.lt_floor_add_one (criticalTheta*d)
    change criticalTheta*d<(m:ℝ)+1 at h
    linarith
  have entropy := critical_counts_window_entropy m r c d H hm hr hc decomp rankCost credit0 credit1 geometry.2.2.2.2.2
  have binomial := trinomial_log_sqrt_lower m r c hm hr hc
  have rc : r+c=d-m := by omega
  rw [decomp,rc] at binomial
  have decompR : (m:ℝ)+r+c=d := by exact_mod_cast decomp
  push_cast at binomial
  rw [decompR] at binomial
  have choose1 : 0<d.choose m := Nat.choose_pos (by omega)
  have choose2 : 0<(d-m).choose r := Nat.choose_pos (by omega)
  have coefficientPos := criticalWindowRowCoefficient_pos
  have sp := criticalTilt_pos
  have dh : (d:ℝ)≤H+1 := by exact_mod_cast (show d≤H+1 by omega)
  have logs := Real.log_le_log dp dh
  apply (Real.log_le_log_iff (by positivity : 0<criticalWindowRowCoefficient*(criticalTilt⁻¹)^H)
    (by positivity : (0:ℝ)<(H+1:ℝ)*(d.choose m*(d-m).choose r:Nat))).mp
  push_cast
  rw [Real.log_mul coefficientPos.ne' (by positivity),Real.log_pow,Real.log_inv,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    criticalWindowRowCoefficient,Real.log_exp]
  nlinarith

/-- Summing the square-root many disjoint fronts produces an additional
square-root gain. This is still the real original operation recipe. -/
theorem criticalFullTarget_window_lower (H : Nat) (hH : 1024≤H) :
    (criticalWindowRowCoefficient/8)*(criticalTilt⁻¹)^H*(H.sqrt+1:ℝ)≤
      (H+1:ℝ)^2*(recipeLength (criticalFullTarget H):ℝ) := by
  have coefficientPos := criticalWindowRowCoefficient_pos
  have sp := criticalTilt_pos
  have each : ∀ d∈criticalDepthWindow H,
      criticalWindowRowCoefficient*(criticalTilt⁻¹)^H≤(H+1:ℝ)*
        (d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (H-d):Nat) := by
    intro d hd
    exact criticalWindow_row_lower H d hH hd
  have sum := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at sum
  rw [←mul_sum] at sum
  push_cast at sum
  have operation := criticalFullTarget_frontier_binomial_sum H (by omega)
    (criticalDepthWindow H) (criticalDepthWindow_subset H hH)
  have opR : (2:ℝ)*(∑ d∈criticalDepthWindow H,
      (d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (H-d):Nat))≤
      (H+1:ℝ)*(recipeLength (criticalFullTarget H):ℝ) := by exact_mod_cast operation
  push_cast at opR
  have opScaled := mul_le_mul_of_nonneg_left opR (show (0:ℝ)≤H+1 by positivity)
  have card := criticalDepthWindow_card_lower H
  have cardR : (H.sqrt+1:ℝ)≤16*((criticalDepthWindow H).card:ℝ) := by exact_mod_cast card
  have cardScaled := mul_le_mul_of_nonneg_right cardR
    (show 0≤criticalWindowRowCoefficient*(criticalTilt⁻¹)^H by positivity)
  nlinarith

theorem criticalFullTarget_three_halves_depth_lower (H : Nat) (hH : 1024≤H) :
    (criticalWindowRowCoefficient/8)*(criticalTilt⁻¹)^H≤
      (H+1:ℝ)*Real.sqrt (H+1:ℝ)*(recipeLength (criticalFullTarget H):ℝ) := by
  have lower := criticalFullTarget_window_lower H hH
  have sp := criticalTilt_pos
  have coefficientPos := criticalWindowRowCoefficient_pos
  have rootPos : 0<Real.sqrt (H+1:ℝ) := by positivity
  have rootSquare := Real.sq_sqrt (show (0:ℝ)≤H+1 by positivity)
  have integerSquare : H+1≤(H.sqrt+1)^2 := by
    have h : H<(H.sqrt+1)^2 := by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' H
    omega
  have squareR : (H+1:ℝ)≤(H.sqrt+1:ℝ)^2 := by exact_mod_cast integerSquare
  have rootBound : Real.sqrt (H+1:ℝ)≤(H.sqrt+1:ℝ) := by
    nlinarith [show (0:ℝ)≤H.sqrt+1 by positivity]
  have rootScaled := mul_le_mul_of_nonneg_left rootBound
    (show 0≤(criticalWindowRowCoefficient/8)*(criticalTilt⁻¹)^H by positivity)
  have identity : (H+1:ℝ)^2*(recipeLength (criticalFullTarget H):ℝ)=
      ((H+1:ℝ)*Real.sqrt (H+1:ℝ)*(recipeLength (criticalFullTarget H):ℝ))*Real.sqrt (H+1:ℝ) := by
    have h := congrArg (fun z : ℝ => (H+1:ℝ)*(recipeLength (criticalFullTarget H):ℝ)*z) rootSquare
    nlinarith
  apply (mul_le_mul_iff_left₀ rootPos).mp
  nlinarith only [lower,rootScaled,identity]

end
end WAVLTree
