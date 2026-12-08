import WAVLTree.CriticalTilt

namespace WAVLTree
noncomputable section

def criticalDensityPower : ℝ := 1-1/criticalHolderExponent
def criticalRankRatio : ℝ := (2:ℝ)^(-criticalDensityPower/2)

theorem criticalDensityPower_bounds : 0<criticalDensityPower ∧ criticalDensityPower<5/6 := by
  have hp := criticalHolderExponent_bounds
  have pos : 0<criticalHolderExponent := by linarith
  have small : 1/criticalHolderExponent<1 := (div_lt_one pos).mpr (by linarith)
  have large : (1/6:ℝ)<1/criticalHolderExponent := one_div_lt_one_div_of_lt pos hp.2
  unfold criticalDensityPower
  constructor <;> linarith

theorem criticalDensityPower_mul : criticalHolderExponent*criticalDensityPower=criticalHolderExponent-1 := by
  have nz : criticalHolderExponent≠0 := by linarith [criticalHolderExponent_bounds.1]
  unfold criticalDensityPower
  field_simp

theorem criticalRankRatio_pos : 0<criticalRankRatio := Real.rpow_pos_of_pos (by norm_num) _

theorem criticalRankRatio_log : Real.log criticalRankRatio= -criticalDensityPower/2*Real.log 2 := by
  rw [criticalRankRatio,Real.log_rpow (by norm_num)]

theorem criticalHolder_log_ratio :
    criticalHolderExponent*Real.log (1+criticalTilt)=
      Real.log (1-criticalTheta)-Real.log criticalTheta := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have op : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have lp : 0<Real.log (1+criticalTilt) := Real.log_pos (by linarith [criticalTilt_pos])
  rw [criticalHolderExponent,div_mul_cancel₀ _ lp.ne',Real.log_div op.ne' tp.ne']

theorem criticalEntropy_log_balance :
    criticalTheta*Real.log criticalTheta+(1-criticalTheta)*Real.log (1-criticalTheta)= -Real.log 2/2 := by
  have h := criticalTheta_entropy
  unfold Real.binEntropy at h
  rw [Real.log_inv,Real.log_inv] at h
  nlinarith

theorem critical_right_log_weight :
    criticalHolderExponent*(Real.log criticalTilt-Real.log criticalRankRatio)=Real.log criticalTheta := by
  have ratio := criticalHolder_log_ratio
  have root := criticalTilt_equation
  have entropy := criticalEntropy_log_balance
  have rootMul := congrArg (fun x : ℝ => criticalHolderExponent*x) root
  have ratioMul := congrArg (fun x : ℝ => (1-criticalTheta)*x) ratio
  have density := criticalDensityPower_mul
  have densityLog := congrArg (fun x : ℝ => x*Real.log 2) density
  rw [criticalRankRatio_log]
  nlinarith

theorem critical_right_weight_power :
    (criticalTilt/criticalRankRatio)^criticalHolderExponent=criticalTheta := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  apply (Real.mul_log_eq_log_iff (div_pos criticalTilt_pos criticalRankRatio_pos) tp).mp
  rw [Real.log_div criticalTilt_pos.ne' criticalRankRatio_pos.ne']
  exact critical_right_log_weight

theorem critical_left_weight_power :
    ((criticalTilt+criticalTilt^2)/criticalRankRatio)^criticalHolderExponent=1-criticalTheta := by
  have op : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have factor : (criticalTilt+criticalTilt^2)/criticalRankRatio=
      criticalTilt*(1+criticalTilt)/criticalRankRatio := by ring
  rw [factor]
  apply (Real.mul_log_eq_log_iff (by positivity) op).mp
  rw [Real.log_div (by positivity) tp.ne',Real.log_mul sp.ne' (by positivity)]
  nlinarith [critical_right_log_weight,criticalHolder_log_ratio]

theorem critical_right_weight :
    criticalTilt/criticalRankRatio=criticalTheta^(1-criticalDensityPower) := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have h := congrArg (fun x : ℝ => x^criticalHolderExponent⁻¹) critical_right_weight_power
  rw [Real.rpow_rpow_inv (by positivity : 0≤criticalTilt/criticalRankRatio)
    (by linarith [criticalHolderExponent_bounds.1])] at h
  convert h using 1
  congr 1
  unfold criticalDensityPower
  ring

theorem critical_left_weight :
    (criticalTilt+criticalTilt^2)/criticalRankRatio=(1-criticalTheta)^(1-criticalDensityPower) := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have h := congrArg (fun x : ℝ => x^criticalHolderExponent⁻¹) critical_left_weight_power
  rw [Real.rpow_rpow_inv (by positivity : 0≤(criticalTilt+criticalTilt^2)/criticalRankRatio)
    (by linarith [criticalHolderExponent_bounds.1])] at h
  convert h using 1
  congr 1
  unfold criticalDensityPower
  ring

theorem criticalRankRatio_lt_one : criticalRankRatio<1 := by
  unfold criticalRankRatio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [criticalDensityPower_bounds.1])

theorem criticalRankRatio_lower : (11/15:ℝ)<criticalRankRatio := by
  have bp := criticalDensityPower_bounds
  have power : criticalRankRatio^12=(2:ℝ)^(-6*criticalDensityPower) := by
    rw [criticalRankRatio,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  have exponent : (-5:ℝ)< -6*criticalDensityPower := by linarith
  have high := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) exponent
  have negFive : (2:ℝ)^(-5:ℝ)=1/32 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),show (5:ℝ)=((5:Nat):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  rw [negFive,←power] at high
  have low : (11/15:ℝ)^12<1/32 := by norm_num
  by_contra hn
  have h := pow_le_pow_left₀ criticalRankRatio_pos.le (le_of_not_gt hn) 12
  linarith

theorem criticalRankRatio_dominates :
    criticalTilt<criticalRankRatio ∧ 1<criticalRankRatio*(1+criticalTilt) := by
  have s := criticalTilt_bounds
  have t := criticalRankRatio_lower
  constructor
  · linarith
  · nlinarith [criticalTilt_pos,criticalRankRatio_pos]

end
end WAVLTree
