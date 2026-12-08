import WAVLTree.CriticalFrontierSum

namespace WAVLTree
noncomputable section

def criticalDualCreditLog : ℝ := criticalCreditLog-Real.log (1+criticalTilt)

theorem criticalCreditLog_eq : criticalCreditLog=Real.log (1-criticalTheta)-Real.log criticalTheta := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  rw [criticalCreditLog,Real.log_div qp.ne' tp.ne']

theorem criticalDualCreditLog_pos : 0<criticalDualCreditLog := by
  have ratio := criticalHolder_log_ratio
  have pp := criticalHolderExponent_bounds.1
  have logPos : 0<Real.log (1+criticalTilt) := Real.log_pos (by linarith [criticalTilt_pos])
  rw [←criticalCreditLog_eq] at ratio
  unfold criticalDualCreditLog
  nlinarith

theorem criticalDualCreditLog_density : criticalDualCreditLog=criticalDensityPower*criticalCreditLog := by
  have ratio := criticalHolder_log_ratio
  rw [←criticalCreditLog_eq] at ratio
  have product := congrArg (fun z : ℝ => z*Real.log (1+criticalTilt)) criticalDensityPower_mul
  have scaled := congrArg (fun z : ℝ => criticalDensityPower*z) ratio
  unfold criticalDualCreditLog
  nlinarith

theorem criticalThirdFraction_eq : criticalThirdFraction=(1-criticalTheta)/(1+criticalTilt) := by
  unfold criticalThirdFraction criticalEndpointFraction
  have den : 1+criticalTilt≠0 := by linarith [criticalTilt_pos]
  field_simp
  ring

theorem criticalThirdFraction_log : Real.log criticalThirdFraction=
    Real.log (1-criticalTheta)-Real.log (1+criticalTilt) := by
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  rw [criticalThirdFraction_eq,Real.log_div qp.ne' (by linarith [criticalTilt_pos])]

theorem criticalEndpointFraction_log : Real.log criticalEndpointFraction=
    Real.log (1-criticalTheta)+Real.log criticalTilt-Real.log (1+criticalTilt) := by
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have sp := criticalTilt_pos
  rw [criticalEndpointFraction,Real.log_div (by positivity) (by linarith),Real.log_mul qp.ne' sp.ne']

theorem critical_right_tilt_log : Real.log criticalTheta=
    Real.log criticalTilt-criticalDualCreditLog*(1-criticalTheta) := by
  rw [criticalDualCreditLog,criticalCreditLog_eq]
  nlinarith [criticalEntropy_log_balance,criticalTilt_equation]

theorem critical_unselected_tilt_log : Real.log criticalThirdFraction=
    Real.log criticalTilt+criticalDualCreditLog*criticalTheta := by
  rw [criticalThirdFraction_log,criticalDualCreditLog,criticalCreditLog_eq]
  nlinarith [criticalEntropy_log_balance,criticalTilt_equation]

theorem critical_selected_tilt_log : Real.log criticalEndpointFraction=
    2*Real.log criticalTilt+criticalDualCreditLog*criticalTheta := by
  have third := critical_unselected_tilt_log
  rw [criticalThirdFraction_log] at third
  rw [criticalEndpointFraction_log]
  linarith

/-- The rank cost (one/two/one) and the final real credit completely
determine the critical three-letter log weight. -/
theorem critical_label_log_weight (m r c : Nat) :
    (m:ℝ)*Real.log criticalTheta+r*Real.log criticalEndpointFraction+c*Real.log criticalThirdFraction=
      (m+r+c+r:ℝ)*Real.log criticalTilt+
        criticalDualCreditLog*(criticalTheta*(m+r+c)-m) := by
  rw [critical_right_tilt_log,critical_selected_tilt_log,critical_unselected_tilt_log]
  ring

/-- Ordinary log(t)<=t-1 gives the quadratic entropy remainder without
assuming a local central limit theorem. -/
theorem mul_log_quadratic_upper {z q : ℝ} (hz : 0<z) (hq : 0<q) :
    z*Real.log z≤z*Real.log q+(z-q)+(z-q)^2/q := by
  have estimate := Real.log_le_sub_one_of_pos (div_pos hz hq)
  rw [Real.log_div hz.ne' hq.ne'] at estimate
  have weighted := mul_le_mul_of_nonneg_left estimate hz.le
  have identity : z*(z/q-1)=(z-q)+(z-q)^2/q := by field_simp; ring
  nlinarith

theorem ternaryEntropy_cross_quadratic {u v : ℝ} (hu : 0<u) (hv : 0<v) (hw : 0<1-u-v) :
    -u*Real.log criticalTheta-v*Real.log criticalEndpointFraction-
      (1-u-v)*Real.log criticalThirdFraction-
      ((u-criticalTheta)^2/criticalTheta+
        (v-criticalEndpointFraction)^2/criticalEndpointFraction+
        (1-u-v-criticalThirdFraction)^2/criticalThirdFraction)≤ternaryEntropy u v := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have xp := criticalEndpointFraction_bounds.1
  have wp : 0<criticalThirdFraction := by unfold criticalThirdFraction; linarith [criticalEndpointFraction_bounds.2]
  have a := mul_log_quadratic_upper hu tp
  have b := mul_log_quadratic_upper hv xp
  have c := mul_log_quadratic_upper hw wp
  unfold ternaryEntropy Real.negMulLog
  unfold criticalThirdFraction at c
  unfold criticalThirdFraction
  nlinarith

end
end WAVLTree
