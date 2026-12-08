import WAVLTree.CriticalWindowEntropy

namespace WAVLTree
noncomputable section
open Finset

theorem criticalEndpointFraction_coarse : (1/4:ℝ)<criticalEndpointFraction ∧ criticalEndpointFraction<1/3 := by
  have tb := criticalTheta_bounds
  have sb := criticalTilt_bounds
  have sp := criticalTilt_pos
  have tp : 0<criticalTheta := by linarith
  have qp : (8/9:ℝ)≤1-criticalTheta := by linarith
  have qmul := mul_le_mul_of_nonneg_right qp sp.le
  have smul := mul_le_mul_of_nonneg_left sb.1.le (by norm_num : (0:ℝ)≤8/9)
  unfold criticalEndpointFraction
  constructor
  · apply (lt_div_iff₀ (by positivity : 0<1+criticalTilt)).mpr
    nlinarith
  · apply (div_lt_iff₀ (by positivity : 0<1+criticalTilt)).mpr
    nlinarith [mul_pos tp sp]

def criticalWindowCenter (H : Nat) : Nat := ⌊(H:ℝ)/(1+criticalEndpointFraction)⌋₊
def criticalWindowWidth (H : Nat) : Nat := H.sqrt/16
def criticalDepthWindow (H : Nat) : Finset Nat :=
  (range (criticalWindowWidth H+1)).image (criticalWindowCenter H+·)

theorem criticalDepthWindow_card (H : Nat) :
    (criticalDepthWindow H).card=criticalWindowWidth H+1 := by
  rw [criticalDepthWindow,card_image_of_injective _ (by intro a b e; exact Nat.add_left_cancel e),card_range]

theorem criticalDepthWindow_card_lower (H : Nat) :
    H.sqrt+1≤16*(criticalDepthWindow H).card := by
  rw [criticalDepthWindow_card]
  unfold criticalWindowWidth
  omega

/-- An entire square-root window of distinct depths has positive real
endpoint classes and a uniformly bounded quadratic entropy remainder. -/
theorem criticalDepthWindow_properties (H d : Nat) (hH : 1024≤H)
    (hd : d∈criticalDepthWindow H) :
    0<d ∧ d<H ∧ 0<criticalRightCount d ∧ 0<H-d ∧
      criticalRightCount d+(H-d)<d ∧
      ((1+criticalEndpointFraction)*d-H:ℝ)^2≤d := by
  have xb := criticalEndpointFraction_coarse
  have xp := criticalEndpointFraction_bounds.1
  have denp : 0<1+criticalEndpointFraction := by positivity
  let C := criticalWindowCenter H
  let t := criticalWindowWidth H
  have floorLow : (C:ℝ)≤(H:ℝ)/(1+criticalEndpointFraction) :=
    Nat.floor_le (by positivity)
  have floorHigh : (H:ℝ)/(1+criticalEndpointFraction)<(C:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have low := (le_div_iff₀ denp).mp floorLow
  have high := (div_lt_iff₀ denp).mp floorHigh
  have cn : (0:ℝ)≤C := by positivity
  have upperDen := mul_le_mul_of_nonneg_right (show 1+criticalEndpointFraction≤4/3 by linarith)
    (show (0:ℝ)≤C+1 by positivity)
  have lowerDen := mul_le_mul_of_nonneg_right (show (5/4:ℝ)≤1+criticalEndpointFraction by linarith) cn
  have upperC : 5*C≤4*H := by
    have realBound : (5:ℝ)*C≤4*H := by nlinarith
    exact_mod_cast realBound
  have lowerC : 3*H<4*(C+1) := by
    have realBound : (3:ℝ)*H<4*((C:ℝ)+1) := by nlinarith
    exact_mod_cast realBound
  obtain ⟨j,hj,eq⟩ := mem_image.mp hd
  have jt : j≤t := by simpa only [mem_range,Nat.lt_succ_iff] using hj
  have dj : d=C+j := by simpa only [C] using eq.symm
  have dLo : C≤d := by omega
  have dHi : d≤C+t := by omega
  have troot : 16*t≤H.sqrt := by dsimp [t,criticalWindowWidth]; omega
  have tH : 16*t≤H := troot.trans (Nat.sqrt_le_self H)
  have dH : d<H := by omega
  have dTwo : 2*H≤3*d := by omega
  have dLarge : 32≤d := by omega
  have sqrtLarge : 16≤H.sqrt := Nat.le_sqrt.mpr (by omega)
  have tPositive : 1≤t := by dsimp [t,criticalWindowWidth]; omega
  have mBound : 8*criticalRightCount d≤d := by
    have mR : (criticalRightCount d:ℝ)≤criticalTheta*d :=
      Nat.floor_le (mul_nonneg (by linarith [criticalTheta_bounds.1]) (by positivity))
    have comparison := mul_le_mul_of_nonneg_right (show criticalTheta≤(1/8:ℝ) by linarith [criticalTheta_bounds.2])
      (show (0:ℝ)≤d by positivity)
    have total : (8:ℝ)*criticalRightCount d≤d := by nlinarith
    exact_mod_cast total
  have mPositive : 0<criticalRightCount d := by
    apply Nat.floor_pos.mpr
    have compare := mul_le_mul_of_nonneg_right (show (1/10:ℝ)≤criticalTheta by linarith [criticalTheta_bounds.1])
      (show (0:ℝ)≤d by positivity)
    have dr : (32:ℝ)≤d := by exact_mod_cast dLarge
    nlinarith
  refine ⟨by omega,dH,mPositive,by omega,by omega,?_⟩
  let Δ : ℝ := (1+criticalEndpointFraction)*d-H
  have leftR : (0:ℝ)≤(d:ℝ)-C := by exact_mod_cast (show (0:Int)≤(d:Int)-C by omega)
  have rightR : (d:ℝ)-C≤t := by exact_mod_cast (show (d:Int)-(C:Int)≤t by omega)
  have lowPart := mul_nonneg denp.le leftR
  have highPart := mul_le_mul_of_nonneg_left rightR denp.le
  have coarseDen := mul_le_mul_of_nonneg_right (show 1+criticalEndpointFraction≤2 by linarith)
    (show (0:ℝ)≤t by positivity)
  have lowerΔ : -(2:ℝ)≤Δ := by dsimp [Δ]; nlinarith
  have upperΔ : Δ≤2*(t:ℝ) := by dsimp [Δ]; nlinarith
  have absBound : |Δ|≤2*((t:ℝ)+1) := by
    apply abs_le.mpr
    constructor <;> nlinarith [show (0:ℝ)≤t by positivity]
  have absSquare := pow_le_pow_left₀ (abs_nonneg Δ) absBound 2
  rw [sq_abs] at absSquare
  have squareNat := Nat.sqrt_le' H
  have tSquare : 256*t^2≤H := by nlinarith
  have tSquareR : (256:ℝ)*(t:ℝ)^2≤H := by exact_mod_cast tSquare
  have positiveR : (1:ℝ)≤t := by exact_mod_cast tPositive
  have stretch : 4*((t:ℝ)+1)^2≤16*(t:ℝ)^2 := by nlinarith
  have dTwoR : (2:ℝ)*H≤3*d := by exact_mod_cast dTwo
  change Δ^2≤(d:ℝ)
  nlinarith only [absSquare,stretch,tSquareR,dTwoR]

theorem criticalDepthWindow_subset (H : Nat) (hH : 1024≤H) :
    criticalDepthWindow H⊆range H := by
  intro d hd
  exact mem_range.mpr (criticalDepthWindow_properties H d hH hd).2.1

end
end WAVLTree
