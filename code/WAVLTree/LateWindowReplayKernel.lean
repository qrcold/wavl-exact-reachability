import WAVLTree.BinomialWindowLower

namespace WAVLTree
noncomputable section
open Finset Filter Topology

theorem criticalWindow_shifted_kernel_geometry (H d M : Nat) (A : ℝ) (large : 1024≤H)
    (hd : d∈criticalDepthWindow H) (Ap : 0≤A) (Asmall : A≤(H:ℝ)/16) (Asquare : A^2≤H)
    (ending : 1≤criticalTheta*d-M+A ∧ criticalTheta*d-M+A≤2) :
    M≤d ∧ 0<H-d ∧ H-d<d-M ∧ (H:ℝ)≤4*(d-M:Nat) ∧
      (((H-d:Nat):ℝ)-criticalTilt/(1+criticalTilt)*(d-M:Nat))^2≤32*(d-M:Nat) := by
  have geometry := criticalDepthWindow_properties H d large hd
  have dbig : 2*H≤3*d := by
    let C := criticalWindowCenter H
    have denp : 0<1+criticalEndpointFraction := by linarith [criticalEndpointFraction_coarse.1]
    have floorHi : (H:ℝ)/(1+criticalEndpointFraction)<(C:ℝ)+1 := Nat.lt_floor_add_one _
    have multiplied := (div_lt_iff₀ denp).mp floorHi
    have denBound := mul_le_mul_of_nonneg_right (show 1+criticalEndpointFraction≤4/3 by
      linarith [criticalEndpointFraction_coarse.2]) (show 0≤(C:ℝ)+1 by positivity)
    obtain ⟨j,hj,equal⟩ := mem_image.mp hd
    have cd : C≤d := by rw [←equal]; omega
    have cdR : (C:ℝ)≤d := by exact_mod_cast cd
    have HR : (1024:ℝ)≤H := by exact_mod_cast large
    have finalR : (2:ℝ)*H≤3*d := by nlinarith only [multiplied,denBound,cdR,HR]
    exact_mod_cast finalR
  have dbigR : (2:ℝ)*H≤3*d := by exact_mod_cast dbig
  have dH : d<H := geometry.2.1
  have dHR : (d:ℝ)≤H := by exact_mod_cast (Nat.le_of_lt dH)
  have HR : (1024:ℝ)≤H := by exact_mod_cast large
  have thetaD := mul_le_mul_of_nonneg_right (show criticalTheta≤(1/8:ℝ) by linarith [criticalTheta_bounds.2])
    (show 0≤(d:ℝ) by positivity)
  have Md : M≤d := by
    have MR : (M:ℝ)≤d := by linarith only [ending.1,thetaD,Asmall,dbigR,HR]
    exact_mod_cast MR
  have subtract : ((d-M:Nat):ℝ)=(d:ℝ)-M := Nat.cast_sub Md
  have rankSub : ((H-d:Nat):ℝ)=(H:ℝ)-d := Nat.cast_sub (Nat.le_of_lt dH)
  have sizeBudget : (H:ℝ)≤4*(d-M:Nat) := by rw [subtract]; linarith only [ending.1,thetaD,Asmall,dbigR,HR]
  have interior : H-d<d-M := by
    have comparison : ((H-d:Nat):ℝ)<(d-M:Nat) := by
      rw [subtract,rankSub]
      linarith only [ending.1,thetaD,Asmall,dbigR,HR]
    exact_mod_cast comparison
  refine ⟨Md,by omega,interior,sizeBudget,?_⟩
  let p := criticalTilt/(1+criticalTilt)
  let Δ := (1+criticalEndpointFraction)*(d:ℝ)-H
  let z := criticalTheta*d-M+A
  have sp := criticalTilt_pos
  have pp : 0<p := div_pos sp (by positivity)
  have p1 : p<1 := (div_lt_one (by positivity : 0<1+criticalTilt)).mpr (by linarith)
  have xEq : criticalEndpointFraction=(1-criticalTheta)*p := by unfold criticalEndpointFraction p; ring
  have residual : ((H-d:Nat):ℝ)-p*(d-M:Nat) = -Δ+p*(A-z) := by
    rw [subtract,rankSub]
    dsimp [Δ,z]
    rw [xEq]
    ring
  have deltaSquare : Δ^2≤(d:ℝ) := geometry.2.2.2.2.2
  have zp : 0≤z := by dsimp [z]; linarith only [ending.1]
  have z2 : z^2≤4 := by dsimp [z]; nlinarith only [ending.1,ending.2]
  have difference : (A-z)^2≤2*(H:ℝ)+8 := by nlinarith only [Asquare,z2,sq_nonneg (A+z)]
  have ppSquare : p^2≤1 := by nlinarith only [pp,p1]
  have weighted := mul_le_mul_of_nonneg_right ppSquare (sq_nonneg (A-z))
  change (((H-d:Nat):ℝ)-p*(d-M:Nat))^2≤32*(d-M:Nat)
  rw [residual]
  nlinarith only [deltaSquare,difference,weighted,dHR,HR,sizeBudget,sq_nonneg (Δ+p*(A-z))]

theorem criticalWindow_shifted_kernel_lower (H d M : Nat) (A : ℝ) (large : 1024≤H)
    (hd : d∈criticalDepthWindow H) (Ap : 0≤A) (Asmall : A≤(H:ℝ)/16) (Asquare : A^2≤H)
    (ending : 1≤criticalTheta*d-M+A ∧ criticalTheta*d-M+A≤2) :
    binomialWindowConstant (criticalTilt/(1+criticalTilt)) 32≤
      replayKernel criticalTilt (d-M) (H-d:Nat)*Real.sqrt (H:ℝ) := by
  have geometry := criticalWindow_shifted_kernel_geometry H d M A large hd Ap Asmall Asquare ending
  have bound := replayKernel_window_lower criticalTilt criticalTilt_pos (d-M) (H-d)
    geometry.2.1 geometry.2.2.1 32 geometry.2.2.2.2
  have nH : d-M≤H := (Nat.sub_le d M).trans (Nat.le_of_lt (criticalDepthWindow_properties H d large hd).2.1)
  have nHR : ((d-M:Nat):ℝ)≤H := by exact_mod_cast nH
  have root := Real.sqrt_le_sqrt nHR
  have paid := mul_le_mul_of_nonneg_left root (replayKernel_nonneg criticalTilt criticalTilt_pos (d-M) (H-d:Nat))
  exact bound.trans paid

theorem lateWindow_kernel_lower_eventually :
    ∀ᶠ H : Nat in atTop,∀ d∈criticalDepthWindow H,
      binomialWindowConstant (criticalTilt/(1+criticalTilt)) 32≤
        replayKernel criticalTilt
          (d-lateWindowRightCount (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)) (H-d:Nat)*Real.sqrt (H:ℝ) := by
  filter_upwards [eventually_ge_atTop 1024,lateWindowInnerWidth_tendsto.eventually_ge_atTop 50,
    lateWindow_barrier_small_eventually] with H large Klarge smallBarrier
  intro d hd
  have scales := lateWindow_fixed_scale_conditions H d large Klarge hd
  have barrier := lateWindowBarrier_properties H (by omega)
  have Kpositive : 1≤lateWindowInnerWidth H := by omega
  have Kw : (lateWindowInnerWidth H)^2≤criticalWindowWidth H := Nat.sqrt_le' _
  have Ksmall : lateWindowInnerWidth H≤criticalWindowWidth H := Nat.sqrt_le_self _
  have width : 16*criticalWindowWidth H≤H := by
    have widthRoot : 16*criticalWindowWidth H≤H.sqrt := by unfold criticalWindowWidth; omega
    exact widthRoot.trans (Nat.sqrt_le_self H)
  have KHR : (lateWindowInnerWidth H:ℝ)≤(H:ℝ)/16 := by
    have natural : 16*lateWindowInnerWidth H≤H := by omega
    have realBound : (16:ℝ)*lateWindowInnerWidth H≤H := by exact_mod_cast natural
    linarith only [realBound]
  have squareR : (lateWindowInnerWidth H:ℝ)^2≤H := by exact_mod_cast (show (lateWindowInnerWidth H)^2≤H by omega)
  have Asquare : (lateWindowBarrier H)^2≤H := by
    have bounded := pow_le_pow_left₀ barrier.1 smallBarrier 2
    exact bounded.trans squareR
  let M := lateWindowRightCount (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)
  have nonnegative : 0≤criticalTheta*((lateWindowEarly H:ℝ)+((d-lateWindowEarly H:Nat):ℝ))+lateWindowBarrier H-1 := by
    have ep : (50:ℝ)≤lateWindowEarly H := by exact_mod_cast (show 50≤lateWindowEarly H by omega)
    have er : 0≤(lateWindowEarly H:ℝ) := by positivity
    have thetaE := mul_le_mul_of_nonneg_right (show (1/10:ℝ)≤criticalTheta by linarith [criticalTheta_bounds.1]) er
    have latePositive : 0≤criticalTheta*(d-lateWindowEarly H:Nat) := mul_nonneg
      (by linarith [criticalTheta_bounds.1]) (Nat.cast_nonneg _)
    linarith only [ep,thetaE,latePositive,barrier.1]
  have ending := lateWindowRightCount_credit (lateWindowEarly H) (d-lateWindowEarly H)
    (lateWindowBarrier H) nonnegative
  have lenR : (lateWindowEarly H:ℝ)+((d-lateWindowEarly H:Nat):ℝ)=d := by exact_mod_cast scales.1
  change 1≤criticalTheta*((lateWindowEarly H:ℝ)+(d-lateWindowEarly H:Nat))-M+lateWindowBarrier H ∧
    criticalTheta*((lateWindowEarly H:ℝ)+(d-lateWindowEarly H:Nat))-M+lateWindowBarrier H<2 at ending
  rw [lenR] at ending
  exact criticalWindow_shifted_kernel_lower H d M (lateWindowBarrier H) large hd barrier.1
    (smallBarrier.trans KHR) Asquare ⟨ending.1,le_of_lt ending.2⟩

end
end WAVLTree
