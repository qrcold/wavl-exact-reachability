import WAVLTree.CriticalLabelTilt

namespace WAVLTree
noncomputable section

def criticalWindowEntropyLoss : ℝ := criticalDualCreditLog+
  1/criticalTheta+1/criticalEndpointFraction+4/criticalThirdFraction

theorem normalized_square_error {z q D C : ℝ} (hD : 0<D) (hq : 0<q)
    (he : (z-q*D)^2≤C*D) :
    D*((z/D-q)^2/q)≤C/q := by
  have identity : D*((z/D-q)^2/q)=((z-q*D)^2/D)/q := by field_simp
  rw [identity]
  apply div_le_div_of_nonneg_right _ hq.le
  exact (div_le_iff₀ hD).mpr he

set_option maxHeartbeats 1000000 in
/-- Rank-window entropy is within a fixed additive constant of the
critical exponential rate. Both rank and target density remain coupled. -/
theorem critical_counts_window_entropy (m r c d H : Nat)
    (hm : 0<m) (hr : 0<r) (hc : 0<c) (decomp : m+r+c=d) (rankCost : H=d+r)
    (credit0 : (0:ℝ)≤criticalTheta*d-m) (credit1 : criticalTheta*d-m≤1)
    (window : ((1+criticalEndpointFraction)*d-H:ℝ)^2≤d) :
    -(H:ℝ)*Real.log criticalTilt-criticalWindowEntropyLoss≤
      (d:ℝ)*ternaryEntropy (m/d) (r/d) := by
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have d1 : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have xp := criticalEndpointFraction_bounds.1
  have wp : 0<criticalThirdFraction := by unfold criticalThirdFraction; linarith [criticalEndpointFraction_bounds.2]
  have decR : (m:ℝ)+r+c=d := by exact_mod_cast decomp
  have rankR : (H:ℝ)=(d:ℝ)+r := by exact_mod_cast rankCost
  let b : ℝ := criticalTheta*d-m
  let Δ : ℝ := criticalEndpointFraction*d-r
  have b0 : 0≤b := credit0
  have b1 : b≤1 := credit1
  have Δsq : Δ^2≤d := by
    have eq : Δ=(1+criticalEndpointFraction)*d-H := by dsimp [Δ]; linarith
    rw [eq]
    exact window
  have mError : ((m:ℝ)-criticalTheta*d)^2≤(d:ℝ) := by
    have eq : (m:ℝ)-criticalTheta*d= -b := by dsimp [b]; ring
    rw [eq,neg_sq]
    nlinarith only [b0,b1,d1]
  have rError : ((r:ℝ)-criticalEndpointFraction*d)^2≤(d:ℝ) := by
    have eq : (r:ℝ)-criticalEndpointFraction*d= -Δ := by dsimp [Δ]; ring
    rw [eq,neg_sq]
    exact Δsq
  have cError : ((c:ℝ)-criticalThirdFraction*d)^2≤4*(d:ℝ) := by
    have eq : (c:ℝ)-criticalThirdFraction*d=b+Δ := by
      dsimp [b,Δ,criticalThirdFraction]
      nlinarith
    rw [eq]
    nlinarith only [b0,b1,Δsq,d1,sq_nonneg (b-Δ)]
  have mBound := normalized_square_error (C:=1) dp tp (by simpa only [one_mul] using mError)
  have rBound := normalized_square_error (C:=1) dp xp (by simpa only [one_mul] using rError)
  have cBound := normalized_square_error (C:=4) dp wp cError
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have cp : (0:ℝ)<c := by exact_mod_cast hc
  have rest : 1-(m:ℝ)/d-r/d=(c:ℝ)/d := by
    apply (eq_div_iff dp.ne').mpr
    field_simp
    nlinarith
  have entropy := ternaryEntropy_cross_quadratic (div_pos mp dp) (div_pos rp dp)
    (show 0<1-(m:ℝ)/d-r/d by rw [rest]; positivity)
  rw [rest] at entropy
  have scaled := mul_le_mul_of_nonneg_left entropy dp.le
  have source : (d:ℝ)*(-(m/d:ℝ)*Real.log criticalTheta-(r/d:ℝ)*Real.log criticalEndpointFraction-
      (c/d:ℝ)*Real.log criticalThirdFraction)=
      -((m:ℝ)*Real.log criticalTheta+r*Real.log criticalEndpointFraction+c*Real.log criticalThirdFraction) := by
    field_simp
    ring
  have weight := critical_label_log_weight m r c
  have totalRank : (m+r+c+r:ℝ)=H := by linarith
  rw [totalRank,decR] at weight
  have creditBound := mul_le_mul_of_nonneg_left b1 criticalDualCreditLog_pos.le
  change criticalDualCreditLog*(criticalTheta*d-m)≤criticalDualCreditLog*1 at creditBound
  unfold criticalWindowEntropyLoss
  nlinarith only [scaled,source,mBound,rBound,cBound,weight,creditBound]

end
end WAVLTree
