import WAVLTree.LateWindowLengthLower

namespace WAVLTree
noncomputable section
open Filter Topology

def lateWindowLogExponent : ℝ := 3/2-criticalDensityPower

theorem lateWindowLogExponent_bounds : (1/2:ℝ)<lateWindowLogExponent ∧ lateWindowLogExponent<3/2 := by
  unfold lateWindowLogExponent
  have bounds := criticalDensityPower_bounds
  constructor <;> linarith

theorem lateWindowLogExponent_eq : lateWindowLogExponent=1/2+1/criticalHolderExponent := by
  unfold lateWindowLogExponent criticalDensityPower
  ring

theorem lateWindowFamilyConstant_positive : 0<lateWindowFamilyConstant := by
  have budget := criticalPrefixRankBudget_bound 0 0 (by norm_num)
  simp only [criticalPrefixRankBudget,Finset.sum_range_zero,criticalCreditWeight,zero_mul,Real.exp_zero,mul_one] at budget
  have window := lateWindowFrontierConstant_positive
  unfold lateWindowFamilyConstant
  linarith only [budget,window]

theorem lateWindowFamily_size_power (H : Nat) (large : 1024≤H) :
    (size (lateWindowFamily H)+1:ℝ)^criticalPolynomialExponent≤
      lateWindowFamilyConstant^criticalPolynomialExponent*(criticalTilt⁻¹)^H := by
  have gp : 0≤criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have bound := Real.rpow_le_rpow (by positivity : 0≤(size (lateWindowFamily H)+1:ℝ))
    (lateWindowFamily_size_upper H large) gp
  rw [Real.mul_rpow lateWindowFamilyConstant_positive.le (by positivity),
    ←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤Real.sqrt 2),
    mul_comm (H:ℝ) criticalPolynomialExponent,Real.rpow_mul_natCast (by positivity),
    sqrt_two_rpow_criticalExponent] at bound
  exact bound

theorem lateWindowFamily_critical_depth_lower :
    ∀ᶠ H : Nat in atTop,lateWindowLengthCoefficient*(criticalTilt⁻¹)^H≤
      (H:ℝ)^lateWindowLogExponent*(recipeLength (lateWindowFamily H):ℝ) := by
  filter_upwards [lateWindowFamily_depth_lower_eventually,eventually_ge_atTop 1] with H lower Hp
  have Hr : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have powers : (H:ℝ)^lateWindowLogExponent*(H:ℝ)^criticalDensityPower=(H:ℝ)*Real.sqrt (H:ℝ) := by
    rw [←Real.rpow_add Hr,show lateWindowLogExponent+criticalDensityPower=1+1/2 by
      unfold lateWindowLogExponent; ring,Real.rpow_add Hr,Real.rpow_one,←Real.sqrt_eq_rpow]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos Hr criticalDensityPower)).mp
  rw [show ((H:ℝ)^lateWindowLogExponent*(recipeLength (lateWindowFamily H):ℝ))*(H:ℝ)^criticalDensityPower=
      ((H:ℝ)^lateWindowLogExponent*(H:ℝ)^criticalDensityPower)*(recipeLength (lateWindowFamily H):ℝ) by ring,powers]
  exact lower

def lateWindowDepthCoefficient : ℝ := lateWindowLengthCoefficient/lateWindowFamilyConstant^criticalPolynomialExponent

theorem lateWindowDepthCoefficient_positive : 0<lateWindowDepthCoefficient :=
  div_pos lateWindowLengthCoefficient_positive (Real.rpow_pos_of_pos lateWindowFamilyConstant_positive _)

theorem lateWindowFamily_size_depth_lower :
    ∀ᶠ H : Nat in atTop,
      lateWindowDepthCoefficient*(size (lateWindowFamily H)+1:ℝ)^criticalPolynomialExponent≤
        (H:ℝ)^lateWindowLogExponent*(recipeLength (lateWindowFamily H):ℝ) := by
  filter_upwards [lateWindowFamily_critical_depth_lower,eventually_ge_atTop 1024] with H lower large
  have bounded := mul_le_mul_of_nonneg_left (lateWindowFamily_size_power H large) lateWindowDepthCoefficient_positive.le
  have cancellation : lateWindowDepthCoefficient*lateWindowFamilyConstant^criticalPolynomialExponent=lateWindowLengthCoefficient := by
    unfold lateWindowDepthCoefficient
    field_simp [(Real.rpow_pos_of_pos lateWindowFamilyConstant_positive criticalPolynomialExponent).ne']
  rw [←mul_assoc,cancellation] at bounded
  exact bounded.trans lower

def lateWindowLogCoefficient : ℝ := lateWindowDepthCoefficient/(1+2/Real.log 2)^lateWindowLogExponent

theorem lateWindowLogCoefficient_positive : 0<lateWindowLogCoefficient := by
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold lateWindowLogCoefficient
  exact div_pos lateWindowDepthCoefficient_positive (Real.rpow_pos_of_pos (by positivity) _)

theorem lateWindowFamily_log_lower :
    ∀ᶠ H : Nat in atTop,
      lateWindowLogCoefficient*(size (lateWindowFamily H)+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (size (lateWindowFamily H)+1:ℝ))^lateWindowLogExponent*
          (recipeLength (lateWindowFamily H):ℝ) := by
  filter_upwards [lateWindowFamily_size_depth_lower,eventually_ge_atTop 1] with H lower Hp
  let M : ℝ := 1+2/Real.log 2
  let W : ℝ := 1+Real.log (size (lateWindowFamily H)+1:ℝ)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Mp : 0<M := by dsimp [M]; positivity
  have Wp : 0<W := by
    have nonnegative := Real.log_nonneg (show (1:ℝ)≤size (lateWindowFamily H)+1 by norm_cast; omega)
    dsimp [W]
    linarith only [nonnegative]
  have depth := rank_depth_log_bound (lateWindowFamily_wavl H (by omega)).1 H
    (by rw [lateWindowFamily_level]; omega)
  have Hpaid : (H:ℝ)≤M*W := by change (H+1:ℝ)≤M*W at depth; linarith only [depth]
  have kp : 0≤lateWindowLogExponent := by linarith [lateWindowLogExponent_bounds.1]
  have power := Real.rpow_le_rpow (Nat.cast_nonneg H) Hpaid kp
  rw [Real.mul_rpow Mp.le Wp.le] at power
  have paid := mul_le_mul_of_nonneg_right power (show 0≤(recipeLength (lateWindowFamily H):ℝ) by positivity)
  have denominator := Real.rpow_pos_of_pos Mp lateWindowLogExponent
  have combined := lower.trans paid
  change lateWindowLogCoefficient*_≤W^lateWindowLogExponent*_
  unfold lateWindowLogCoefficient
  calc
    _ = (lateWindowDepthCoefficient*(size (lateWindowFamily H)+1:ℝ)^criticalPolynomialExponent)/M^lateWindowLogExponent := by
      dsimp [M]
      ring
    _ ≤ _ := (div_le_iff₀ denominator).mpr (by nlinarith only [combined])

end
end WAVLTree
