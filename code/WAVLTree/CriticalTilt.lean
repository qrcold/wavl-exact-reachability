import WAVLTree.CriticalEntropy

namespace WAVLTree
noncomputable section

def criticalTiltLog (s : ℝ) : ℝ :=
  Real.log s+(1-criticalTheta)*Real.log (1+s)+Real.log 2/2

theorem criticalTiltLog_bracket : criticalTiltLog (7/15)<0 ∧ 0<criticalTiltLog (1/2) := by
  have th := criticalTheta_bounds
  have th0 : 0<criticalTheta := by linarith
  constructor
  · have comp : Real.log ((((7/15:ℝ)*(22/15))^2)*2)<0 := by
      have h := Real.log_lt_log (by positivity : 0<(((7/15:ℝ)*(22/15))^2)*2)
        (by norm_num : (((7/15:ℝ)*(22/15))^2)*2<1)
      simpa only [Real.log_one] using h
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)] at comp
    norm_num only [Nat.cast_ofNat] at comp
    have loss : 0<criticalTheta*Real.log (22/15:ℝ) :=
      mul_pos th0 (Real.log_pos (by norm_num))
    unfold criticalTiltLog
    norm_num only [show (1:ℝ)+7/15=22/15 by norm_num]
    nlinarith
  · have comp : Real.log ((2:ℝ)^9)<Real.log ((3/2:ℝ)^16) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow,Real.log_pow] at comp
    norm_num only [Nat.cast_ofNat] at comp
    have gain : 0<((1/9:ℝ)-criticalTheta)*Real.log (3/2:ℝ) :=
      mul_pos (by linarith) (Real.log_pos (by norm_num))
    unfold criticalTiltLog
    rw [show (1:ℝ)+1/2=3/2 by norm_num]
    have half : Real.log (1/2:ℝ)= -Real.log 2 := by rw [one_div,Real.log_inv]
    rw [half]
    nlinarith

theorem criticalTilt_exists : ∃ s : ℝ, 7/15<s ∧ s<1/2 ∧ criticalTiltLog s=0 := by
  have continuity : ContinuousOn criticalTiltLog (Set.Icc (7/15:ℝ) (1/2)) := by
    unfold criticalTiltLog
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · apply continuousOn_id.log
        intro x hx
        change x≠0
        linarith [hx.1]
      · apply continuousOn_const.mul
        apply (continuousOn_const.add continuousOn_id).log
        intro x hx
        change 1+x≠0
        linarith [hx.1]
    · exact continuousOn_const
  have image := intermediate_value_Ioo (by norm_num : (7/15:ℝ)≤1/2)
    continuity criticalTiltLog_bracket
  obtain ⟨s,hbounds,heq⟩ := image
  exact ⟨s,hbounds.1,hbounds.2,heq⟩

def criticalTilt : ℝ := Classical.choose criticalTilt_exists

theorem criticalTilt_bounds : (7/15:ℝ)<criticalTilt ∧ criticalTilt<1/2 :=
  ⟨(Classical.choose_spec criticalTilt_exists).1,
    (Classical.choose_spec criticalTilt_exists).2.1⟩

theorem criticalTilt_pos : 0<criticalTilt := by linarith [criticalTilt_bounds.1]

theorem criticalTilt_equation :
    Real.log criticalTilt+(1-criticalTheta)*Real.log (1+criticalTilt)= -Real.log 2/2 := by
  have h := (Classical.choose_spec criticalTilt_exists).2.2
  change criticalTiltLog criticalTilt=0 at h
  unfold criticalTiltLog at h
  linarith

theorem criticalTilt_unique {s : ℝ} (hs : 0<s) (heq : criticalTiltLog s=0) : s=criticalTilt := by
  have positive : 0<1-criticalTheta := by have h := criticalTheta_bounds.2; linarith
  have mono : StrictMonoOn criticalTiltLog (Set.Ioi 0) := by
    intro x hx y hy hxy
    change 0<x at hx
    change 0<y at hy
    have first := Real.log_lt_log hx hxy
    have second := Real.log_lt_log (by linarith : 0<1+x) (by linarith : 1+x<1+y)
    have mul := mul_lt_mul_of_pos_left second positive
    unfold criticalTiltLog
    linarith
  apply mono.injOn hs criticalTilt_pos
  rw [heq]
  exact (Classical.choose_spec criticalTilt_exists).2.2.symm

def criticalPolynomialExponent : ℝ := -2*Real.logb 2 criticalTilt

theorem criticalPolynomialExponent_gt_two : 2<criticalPolynomialExponent := by
  have comp := Real.log_lt_log criticalTilt_pos criticalTilt_bounds.2
  have half : Real.log (1/2:ℝ)= -Real.log 2 := by rw [one_div,Real.log_inv]
  rw [half] at comp
  unfold criticalPolynomialExponent Real.logb
  rw [←mul_div_assoc]
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  nlinarith

theorem criticalPolynomialExponent_lt_three : criticalPolynomialExponent<3 := by
  have sp := criticalTilt_pos
  have large : (1:ℝ)<8*criticalTilt^2 := by nlinarith [criticalTilt_bounds.1]
  have comp := Real.log_lt_log (by norm_num : (0:ℝ)<1) large
  rw [Real.log_one,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at comp
  have log8 : Real.log 8=3*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 3
    norm_num at h
    exact h
  rw [log8] at comp
  norm_num only [Nat.cast_ofNat] at comp
  unfold criticalPolynomialExponent Real.logb
  rw [←mul_div_assoc]
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  nlinarith

def criticalHolderExponent : ℝ :=
  Real.log ((1-criticalTheta)/criticalTheta)/Real.log (1+criticalTilt)

theorem criticalHolderExponent_bounds : 1<criticalHolderExponent ∧ criticalHolderExponent<6 := by
  have th := criticalTheta_bounds
  have ts := criticalTilt_bounds
  have tp : 0<criticalTheta := by linarith
  have lp : 0<Real.log (1+criticalTilt) := Real.log_pos (by linarith [criticalTilt_pos])
  have ratioLow : (8:ℝ)<(1-criticalTheta)/criticalTheta := (lt_div_iff₀ tp).mpr (by linarith)
  have ratioHigh : (1-criticalTheta)/criticalTheta<(9:ℝ) := (div_lt_iff₀ tp).mpr (by linarith)
  have ratioPos : 0<(1-criticalTheta)/criticalTheta := by linarith
  unfold criticalHolderExponent
  constructor
  · apply (lt_div_iff₀ lp).mpr
    have comp := Real.log_lt_log (by linarith [criticalTilt_pos] : 0<1+criticalTilt)
      (by linarith : 1+criticalTilt<(1-criticalTheta)/criticalTheta)
    linarith
  · apply (div_lt_iff₀ lp).mpr
    have high : (9:ℝ)<(1+criticalTilt)^6 := by
      calc
        (9:ℝ) < (22/15:ℝ)^6 := by norm_num
        _ < (1+criticalTilt)^6 := by gcongr; linarith
    have comp := Real.log_lt_log ratioPos (ratioHigh.trans high)
    rw [Real.log_pow] at comp
    norm_num only [Nat.cast_ofNat] at comp
    exact comp

end
end WAVLTree
