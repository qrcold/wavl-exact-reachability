import WAVLTree.BinomialEntropyLower
import Mathlib.Analysis.SpecificLimits.Basic

namespace WAVLTree
noncomputable section
open Filter Topology

def criticalSizeRate : ℝ := (1+criticalEndpointFraction)*Real.log 2/2

theorem criticalSizeRate_pos : 0<criticalSizeRate := by
  have hx := criticalEndpointFraction_bounds.1
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold criticalSizeRate
  positivity

theorem critical_entropy_rate :
    ternaryEntropy criticalTheta criticalEndpointFraction=
      criticalPolynomialExponent*criticalSizeRate := by
  have ht := criticalTheta_bounds
  have tp : 0<criticalTheta := by linarith
  have qp : 0<1-criticalTheta := by linarith
  have sp := criticalTilt_pos
  have denp : 0<1+criticalTilt := by positivity
  have rest : 1-criticalTheta-criticalEndpointFraction=(1-criticalTheta)/(1+criticalTilt) := by
    unfold criticalEndpointFraction
    field_simp
    ring
  have xlog : Real.log criticalEndpointFraction=
      Real.log (1-criticalTheta)+Real.log criticalTilt-Real.log (1+criticalTilt) := by
    rw [criticalEndpointFraction,Real.log_div (by positivity) denp.ne',Real.log_mul qp.ne' sp.ne']
  have rlog : Real.log (1-criticalTheta-criticalEndpointFraction)=
      Real.log (1-criticalTheta)-Real.log (1+criticalTilt) := by
    rw [rest,Real.log_div qp.ne' denp.ne']
  have entropy : ternaryEntropy criticalTheta criticalEndpointFraction=
      -(1+criticalEndpointFraction)*Real.log criticalTilt := by
    unfold ternaryEntropy Real.negMulLog
    rw [xlog,rlog]
    nlinarith [criticalEntropy_log_balance,criticalTilt_equation]
  rw [entropy]
  unfold criticalPolynomialExponent Real.logb criticalSizeRate
  have nz : Real.log 2≠0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp

theorem criticalRightCount_ratio :
    Tendsto (fun d : Nat => (criticalRightCount d:ℝ)/d) atTop (𝓝 criticalTheta) := by
  have h := (tendsto_nat_floor_mul_div_atTop (by linarith [criticalTheta_bounds.1] : 0≤criticalTheta)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : Nat => (d:ℝ)) atTop atTop)
  exact h

theorem criticalEndpoint_ratio :
    Tendsto (fun d : Nat => (criticalEndpoint d:ℝ)/d) atTop (𝓝 criticalEndpointFraction) := by
  exact (tendsto_nat_floor_mul_div_atTop criticalEndpointFraction_bounds.1.le).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : Nat => (d:ℝ)) atTop atTop)

theorem criticalBallotLevel_ratio :
    Tendsto (fun d : Nat => (criticalBallotLevel d:ℝ)/d) atTop (𝓝 (1+criticalEndpointFraction)) := by
  have base : Tendsto (fun d : Nat => (d:ℝ)/(d:ℝ)) atTop (𝓝 (1:ℝ)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0:Nat)] with d hd
    simp [ne_of_gt hd]
  have h := base.add criticalEndpoint_ratio
  convert h using 1
  ext d
  simp only [criticalBallotLevel,Nat.cast_add,add_div]

theorem log_affine_div_nat (a b : ℝ) (ha : 0<a) :
    Tendsto (fun d : Nat => Real.log (a*d+b)/d) atTop (𝓝 0) := by
  have affine : Tendsto (fun d : Nat => a*d+b) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun d : Nat => (d:ℝ)) atTop atTop).eventually_ge_atTop ((x-b)/a)] with d hd
    have h := (div_le_iff₀ ha).mp hd
    nlinarith
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1/a) (-b/a) 1 (by positivity)).comp affine
  convert h using 1
  ext d
  simp only [Function.comp_apply,pow_one]
  congr 1
  field_simp
  <;> ring

def criticalSizeEnvelope (d : Nat) : ℝ := (2*d+4:ℝ)*(Real.sqrt 2)^(criticalBallotLevel d)
def criticalLogLengthEnvelope (d : Nat) : ℝ :=
  d*ternaryEntropy (criticalRightCount d/d) (criticalEndpoint d/d)-3*Real.log (d+1)

theorem criticalSizeEnvelope_pos (d : Nat) : 0<criticalSizeEnvelope d := by
  unfold criticalSizeEnvelope
  positivity

theorem criticalSizeEnvelope_rate :
    Tendsto (fun d : Nat => Real.log (criticalSizeEnvelope d)/d) atTop (𝓝 criticalSizeRate) := by
  have a := log_affine_div_nat 2 4 (by norm_num)
  have b := criticalBallotLevel_ratio.mul_const (Real.log 2/2)
  have h := a.add b
  convert h using 1
  · ext d
    rw [criticalSizeEnvelope,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_sqrt (by norm_num)]
    ring
  · unfold criticalSizeRate; ring

theorem criticalLogLengthEnvelope_rate :
    Tendsto (fun d : Nat => criticalLogLengthEnvelope d/d) atTop
      (𝓝 (criticalPolynomialExponent*criticalSizeRate)) := by
  have e := ternaryEntropy_continuous.continuousAt.tendsto.comp
    (criticalRightCount_ratio.prodMk_nhds criticalEndpoint_ratio)
  change Tendsto (fun d : Nat => ternaryEntropy (criticalRightCount d/d) (criticalEndpoint d/d)) _ _ at e
  have l := (log_affine_div_nat 1 1 (by norm_num)).const_mul 3
  simp only [one_mul] at l
  have h := e.sub l
  simp only [Prod.fst,Prod.snd,critical_entropy_rate,mul_zero,sub_zero] at h
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0:Nat)] with d hd
  unfold criticalLogLengthEnvelope
  have nz : (d:ℝ)≠0 := by exact_mod_cast ne_of_gt hd
  field_simp

theorem criticalEndpointClasses_eventually :
    ∀ᶠ d : Nat in atTop, 0<criticalRightCount d ∧ 0<criticalEndpoint d ∧
      criticalRightCount d+criticalEndpoint d<d := by
  have th := criticalTheta_bounds
  have xb := criticalEndpointFraction_bounds
  have tr := (tendsto_order.mp criticalRightCount_ratio).1 0 (by linarith)
  have xr := (tendsto_order.mp criticalEndpoint_ratio).1 0 xb.1
  have sum := criticalRightCount_ratio.add criticalEndpoint_ratio
  have sr := (tendsto_order.mp sum).2 1 (by linarith)
  filter_upwards [tr,xr,sr,eventually_gt_atTop (0:Nat)] with d hm hr hs hd
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have mp : (0:ℝ)<criticalRightCount d := (div_pos_iff_of_pos_right dp).mp hm
  have rp : (0:ℝ)<criticalEndpoint d := (div_pos_iff_of_pos_right dp).mp hr
  have small : (criticalRightCount d:ℝ)+criticalEndpoint d<d := by
    rw [←add_div] at hs
    exact (div_lt_one dp).mp hs
  exact ⟨by exact_mod_cast mp,by exact_mod_cast rp,by exact_mod_cast small⟩

end
end WAVLTree
