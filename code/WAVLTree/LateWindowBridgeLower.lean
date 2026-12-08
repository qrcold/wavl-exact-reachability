import WAVLTree.LateWindowConvolution

namespace WAVLTree
noncomputable section
open Finset

theorem centeredGoodMass_nonnegative {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (n m : Nat) :
    0≤centeredGoodMass p n m := by
  apply sum_nonneg
  exact fun w _ => centeredWordProbability_nonnegative p hp hp1 w

theorem lateWindowEndpointMass_nonnegative (e t : Nat) (A y : ℝ) : 0≤lateWindowEndpointMass e t A y := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  apply sum_nonneg
  intro w hw
  apply mul_nonneg (centeredWordProbability_nonnegative criticalTheta tp t1 w)
  split_ifs <;> norm_num

/-- Reverse legal late segments, then shift them by the actual final
credit. The early endpoint is shared exactly, not independently chosen. -/
theorem lateWindowEndpointMass_convolution_lower (e t M : Nat) (A : ℝ)
    (ending : 0≤criticalTheta*(e+t:ℝ)-M+A) (I : Finset Nat)
    (sub : I⊆range (e+1)) (counts : ∀ k∈I,k≤M ∧ M-k≤t) :
    (∑ k∈I,centeredGoodMass criticalTheta e k*
      centeredGoodMass (1-criticalTheta) t (t-(M-k)))≤
      lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-M) := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  rw [lateWindowEndpointMass_convolution]
  have each (k : Nat) (hk : k∈I) :
      centeredGoodMass criticalTheta e k*centeredGoodMass (1-criticalTheta) t (t-(M-k))≤
      centeredGoodMass criticalTheta e k*
        centeredEndpointMass criticalTheta t (criticalTheta*e-k+A) (criticalTheta*(e+t:ℝ)-M+A) 0 := by
    have requirements := counts k hk
    have firstSub : ((M-k:Nat):ℝ)=(M:ℝ)-k := Nat.cast_sub requirements.1
    have secondSub : ((t-(M-k):Nat):ℝ)=(t:ℝ)-(M-k:Nat) := Nat.cast_sub requirements.2
    have shifted := centeredGoodMass_shift_lower (p:=1-criticalTheta) (by linarith) (by linarith)
      t (t-(M-k)) (criticalTheta*(e+t:ℝ)-M+A) ending
    have endpoint : criticalTheta*(e+t:ℝ)-M+A+(1-criticalTheta)*t-(t-(M-k):Nat)=criticalTheta*e-k+A := by
      rw [secondSub,firstSub]
      push_cast
      ring
    rw [endpoint,←centeredEndpointMass_reverse criticalTheta t (criticalTheta*e-k+A)
      (criticalTheta*(e+t:ℝ)-M+A)] at shifted
    exact mul_le_mul_of_nonneg_left shifted (centeredGoodMass_nonnegative tp t1 e k)
  apply (sum_le_sum each).trans
  apply sum_le_sum_of_subset_of_nonneg sub
  intro k hk hn
  apply mul_nonneg (centeredGoodMass_nonnegative tp t1 e k)
  exact (centeredEndpointMass_bounds (p:=criticalTheta) (Or.inl rfl) t _ _ 0).1

/-- A finite interval of compatible early counts produces a simultaneous
lower bound. Each of the two positive-cut factors has a direct path
meaning, and the shared target endpoint is kept throughout. -/
theorem lateWindowEndpointMass_bridge_lower (e t M K₁ K₂ : Nat) (A C₁ C₂ : ℝ)
    (ending : 0≤criticalTheta*(e+t:ℝ)-M+A) (I : Finset Nat) (sub : I⊆range (e+1))
    (conditions : ∀ k∈I,
      k≤M ∧ M-k≤t ∧ 0<k ∧ k<e ∧ 0<t-(M-k) ∧ t-(M-k)<t ∧
      ((k:ℝ)-criticalTheta*e)^2≤C₁*e ∧
      (((t-(M-k):Nat):ℝ)-(1-criticalTheta)*t)^2≤C₂*t ∧
      (K₁:ℝ)≤criticalTheta*e-k ∧
      (K₂:ℝ)≤(1-criticalTheta)*t-(t-(M-k):Nat)) :
    (I.card:ℝ)*(K₁:ℝ)*(K₂:ℝ)*criticalBinomialLowerConstant C₁*criticalBinomialLowerConstant C₂≤
      (e:ℝ)*Real.sqrt (e:ℝ)*(t:ℝ)*Real.sqrt (t:ℝ)*
        lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-M) := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  have each (k : Nat) (hk : k∈I) :
      (K₁:ℝ)*(K₂:ℝ)*criticalBinomialLowerConstant C₁*criticalBinomialLowerConstant C₂≤
      ((e:ℝ)*Real.sqrt (e:ℝ)*(t:ℝ)*Real.sqrt (t:ℝ))*
        (centeredGoodMass criticalTheta e k*centeredGoodMass (1-criticalTheta) t (t-(M-k))) := by
    obtain ⟨mk,mt,kp,ke,rp,rt,earlyWindow,lateWindow,earlyCuts,lateCuts⟩ := conditions k hk
    have early := centeredGoodMass_sqrt_lower (p:=criticalTheta) (Or.inl rfl) e k K₁ kp ke C₁ earlyWindow earlyCuts
    have late := centeredGoodMass_sqrt_lower (p:=1-criticalTheta) (Or.inr rfl)
      t (t-(M-k)) K₂ rp rt C₂ lateWindow lateCuts
    have leftPositive : 0≤(K₂:ℝ)*criticalBinomialLowerConstant C₂ := by
      unfold criticalBinomialLowerConstant
      positivity
    have rightPositive : 0≤(e:ℝ)*Real.sqrt (e:ℝ)*centeredGoodMass criticalTheta e k := by
      exact mul_nonneg (by positivity) (centeredGoodMass_nonnegative tp t1 e k)
    have paid := mul_le_mul early late leftPositive rightPositive
    nlinarith only [paid]
  have summed := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,←mul_sum] at summed
  have convolution := lateWindowEndpointMass_convolution_lower e t M A ending I sub
    (by intro k hk; exact ⟨(conditions k hk).1,(conditions k hk).2.1⟩)
  have paid := mul_le_mul_of_nonneg_left convolution
    (show 0≤(e:ℝ)*Real.sqrt (e:ℝ)*(t:ℝ)*Real.sqrt (t:ℝ) by positivity)
  nlinarith only [summed,paid]

end
end WAVLTree
