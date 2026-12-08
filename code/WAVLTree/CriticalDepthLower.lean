import WAVLTree.CriticalEntropyRounding

namespace WAVLTree
noncomputable section
open Filter Topology

def criticalFamilyConstant : ℝ := criticalFillConstant+2
def criticalDepthCoefficient : ℝ :=
  Real.exp (-criticalRoundingConstant-criticalPolynomialExponent*Real.log criticalFamilyConstant)

theorem criticalFamilyConstant_gt_one : 1<criticalFamilyConstant := by
  unfold criticalFamilyConstant
  linarith [criticalFillConstant_ge_two]

theorem criticalDepthCoefficient_pos : 0<criticalDepthCoefficient := Real.exp_pos _

theorem criticalBallotStress_log_size (d : Nat) :
    Real.log (size (criticalBallotStress d)+1:ℝ)≤
      Real.log criticalFamilyConstant+criticalSizeRate*d := by
  have Cpos : 0<criticalFamilyConstant := lt_trans (by norm_num) criticalFamilyConstant_gt_one
  have sizeBound := criticalBallotStress_constant_density d
  have logged := Real.log_le_log (by positivity : (0:ℝ)<size (criticalBallotStress d)+1) sizeBound
  change _≤Real.log (criticalFamilyConstant*(Real.sqrt 2)^(criticalBallotLevel d)) at logged
  rw [Real.log_mul Cpos.ne' (by positivity),Real.log_pow,Real.log_sqrt (by norm_num)] at logged
  have floorBound : (criticalEndpoint d:ℝ)≤criticalEndpointFraction*d :=
    Nat.floor_le (mul_nonneg criticalEndpointFraction_bounds.1.le (by positivity))
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have count : (criticalBallotLevel d:ℝ)≤(1+criticalEndpointFraction)*d := by
    simp only [criticalBallotLevel,Nat.cast_add]
    nlinarith
  have scaled := mul_le_mul_of_nonneg_right count (by positivity : 0≤Real.log 2/2)
  unfold criticalSizeRate
  nlinarith

/-- Quantitative near-endpoint lower bound along the same family: the loss
is at most cubic in rank/depth, rather than an unspecified subpower. -/
theorem criticalBallotStress_cubic_depth_lower :
    ∀ᶠ d : Nat in atTop,
      criticalDepthCoefficient*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent≤
        (d+1:ℝ)^3*(recipeLength (criticalBallotStress d):ℝ) := by
  filter_upwards [critical_rounded_entropy_bounded_loss,criticalEndpointClasses_eventually,
    eventually_gt_atTop (0:Nat)] with d entropy classes hd
  have lower := criticalBallotStress_log_lower d classes.1 classes.2.1 classes.2.2
  rw [critical_entropy_rate] at entropy
  have strong : criticalPolynomialExponent*criticalSizeRate*d-criticalRoundingConstant≤
      Real.log (recipeLength (criticalBallotStress d))+3*Real.log (d+1) := by nlinarith
  have sizeBound := criticalBallotStress_log_size d
  have gammaPos : 0<criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have scaled := mul_le_mul_of_nonneg_left sizeBound gammaPos.le
  have cp := criticalDepthCoefficient_pos
  have np : 0<(size (criticalBallotStress d)+1:ℝ) := by positivity
  have lengthEq := recipeLength_deletion_labels (criticalBallotStress_wavl d hd).1
  have nonempty : 0<size (criticalBallotStress d) := by simp [criticalBallotStress,size]
  have lp : (0:ℝ)<recipeLength (criticalBallotStress d) := by
    have lpn : 0<recipeLength (criticalBallotStress d) := by omega
    exact_mod_cast lpn
  apply (Real.log_le_log_iff (by positivity : 0<criticalDepthCoefficient*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent)
    (by positivity : 0<(d+1:ℝ)^3*(recipeLength (criticalBallotStress d):ℝ))).mp
  rw [Real.log_mul cp.ne' (Real.rpow_pos_of_pos np _).ne',Real.log_rpow np,
    Real.log_mul (by positivity) lp.ne',Real.log_pow]
  rw [criticalDepthCoefficient,Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem criticalBallotStress_depth_log (d : Nat) (hd : 0<d) :
    (d+1:ℝ)≤(1+2/Real.log 2)*
      (1+Real.log (size (criticalBallotStress d)+1:ℝ)) := by
  have valid := (criticalBallotStress_wavl d hd).1
  have rankBound := rankWAVL_sqrt_slots valid
  have hlevel : d≤level (criticalBallotStress d) := by rw [criticalBallotStress_level]; unfold criticalBallotLevel; omega
  have sp : 1≤Real.sqrt 2 := by norm_num
  have powBound := pow_le_pow_right₀ sp hlevel
  have total := powBound.trans rankBound
  have logged := Real.log_le_log (by positivity : 0<(Real.sqrt 2)^d) total
  rw [Real.log_pow,Real.log_sqrt (by norm_num)] at logged
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logN : 0≤Real.log (size (criticalBallotStress d)+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  have divided : (d:ℝ)≤2*Real.log (size (criticalBallotStress d)+1:ℝ)/Real.log 2 := by
    apply (le_div_iff₀ logp).mpr
    nlinarith
  have positive := div_nonneg logN logp.le
  have normalized : 2*Real.log (size (criticalBallotStress d)+1:ℝ)/Real.log 2=
      (2/Real.log 2)*Real.log (size (criticalBallotStress d)+1:ℝ) := by ring
  rw [normalized] at divided
  have ratioPositive : 0≤(2:ℝ)/Real.log 2 := by positivity
  calc
    (d+1:ℝ) ≤ (2/Real.log 2)*Real.log (size (criticalBallotStress d)+1:ℝ)+1 := by linarith
    _ ≤ (1+2/Real.log 2)*(1+Real.log (size (criticalBallotStress d)+1:ℝ)) := by nlinarith

theorem criticalBallotStress_log_cubic_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d : Nat in atTop,
      c*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (size (criticalBallotStress d)+1:ℝ))^3*
          (recipeLength (criticalBallotStress d):ℝ) := by
  let M : ℝ := 1+2/Real.log 2
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Mp : 0<M := by dsimp [M]; positivity
  refine ⟨criticalDepthCoefficient/M^3,div_pos criticalDepthCoefficient_pos (by positivity),?_⟩
  filter_upwards [criticalBallotStress_cubic_depth_lower,eventually_gt_atTop (0:Nat)] with d lower hd
  have depth := criticalBallotStress_depth_log d hd
  change (d+1:ℝ)≤M*(1+Real.log (size (criticalBallotStress d)+1:ℝ)) at depth
  have raised := pow_le_pow_left₀ (by positivity : (0:ℝ)≤d+1) depth 3
  rw [mul_pow] at raised
  have lengthNonnegative : (0:ℝ)≤recipeLength (criticalBallotStress d) := by positivity
  have multiplied := mul_le_mul_of_nonneg_right raised lengthNonnegative
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0<M^3 by positivity)).mpr
  nlinarith

end
end WAVLTree
