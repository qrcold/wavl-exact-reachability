import WAVLTree.CriticalWindowLower

namespace WAVLTree
noncomputable section

theorem sqrt_two_rpow_criticalExponent :
    (Real.sqrt 2)^criticalPolynomialExponent=criticalTilt⁻¹ := by
  have sp := criticalTilt_pos
  have root : 0<Real.sqrt (2:ℝ) := by positivity
  have squared : ((Real.sqrt 2)^criticalPolynomialExponent)^2=(criticalTilt⁻¹)^2 := by
    rw [←Real.rpow_mul_natCast root.le]
    rw [mul_comm criticalPolynomialExponent (↑(2:Nat):ℝ),Real.rpow_natCast_mul root.le,
      Real.sq_sqrt (by norm_num),two_rpow_criticalExponent]
    unfold criticalDyadicBase
    rw [show 4*criticalReplayRoot^2=(2*criticalReplayRoot)^2 by ring,criticalReplayRoot_identity]
  nlinarith [Real.rpow_pos_of_pos root criticalPolynomialExponent,inv_pos.mpr sp]

def criticalFullDepthCoefficient : ℝ :=
  (criticalWindowRowCoefficient/8)/criticalFamilyConstant^criticalPolynomialExponent

theorem criticalFullDepthCoefficient_pos : 0<criticalFullDepthCoefficient := by
  have := criticalWindowRowCoefficient_pos
  have : 0<criticalFamilyConstant := by linarith [criticalFamilyConstant_gt_one]
  unfold criticalFullDepthCoefficient
  positivity

theorem criticalFullTarget_size_power (H : Nat) :
    (size (criticalFullTarget H)+1:ℝ)^criticalPolynomialExponent≤
      criticalFamilyConstant^criticalPolynomialExponent*(criticalTilt⁻¹)^H := by
  have gp : 0≤criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have cp : 0≤criticalFamilyConstant := by linarith [criticalFamilyConstant_gt_one]
  have bounded := Real.rpow_le_rpow (by positivity : (0:ℝ)≤size (criticalFullTarget H)+1)
    (criticalFullTarget_size_upper H) gp
  rw [Real.mul_rpow cp (by positivity),←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤Real.sqrt 2),
    mul_comm (H:ℝ) criticalPolynomialExponent,Real.rpow_mul_natCast (by positivity),
    sqrt_two_rpow_criticalExponent] at bounded
  exact bounded

theorem criticalFullTarget_depth_three_halves_lower (H : Nat) (hH : 1024≤H) :
    criticalFullDepthCoefficient*(size (criticalFullTarget H)+1:ℝ)^criticalPolynomialExponent≤
      (H+1:ℝ)*Real.sqrt (H+1:ℝ)*(recipeLength (criticalFullTarget H):ℝ) := by
  have cp : 0<criticalFamilyConstant := by linarith [criticalFamilyConstant_gt_one]
  have powerPos := Real.rpow_pos_of_pos cp criticalPolynomialExponent
  have bounded := criticalFullTarget_size_power H
  have weighted := mul_le_mul_of_nonneg_left bounded criticalFullDepthCoefficient_pos.le
  have cancel : criticalFullDepthCoefficient*criticalFamilyConstant^criticalPolynomialExponent=
      criticalWindowRowCoefficient/8 := by
    unfold criticalFullDepthCoefficient
    field_simp
  rw [←mul_assoc,cancel] at weighted
  exact weighted.trans (criticalFullTarget_three_halves_depth_lower H hH)

theorem rank_depth_log_bound {t : Tree} (ht : RankWAVL t) (H : Nat) (hH : H≤level t) :
    (H+1:ℝ)≤(1+2/Real.log 2)*(1+Real.log (size t+1:ℝ)) := by
  have rank := rankWAVL_sqrt_slots ht
  have powBound := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤Real.sqrt 2) hH
  have logged := Real.log_le_log (by positivity : 0<(Real.sqrt 2)^H) (powBound.trans rank)
  rw [Real.log_pow,Real.log_sqrt (by norm_num)] at logged
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have logN : 0≤Real.log (size t+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  have divided : (H:ℝ)≤2*Real.log (size t+1:ℝ)/Real.log 2 := by
    apply (le_div_iff₀ logp).mpr
    nlinarith
  have rp : 0≤(2:ℝ)/Real.log 2 := by positivity
  have identity : 2*Real.log (size t+1:ℝ)/Real.log 2=(2/Real.log 2)*Real.log (size t+1:ℝ) := by ring
  rw [identity] at divided
  nlinarith

def criticalLogThreeHalvesCoefficient : ℝ :=
  criticalFullDepthCoefficient/((1+2/Real.log 2)*Real.sqrt (1+2/Real.log 2))

theorem criticalLogThreeHalvesCoefficient_pos : 0<criticalLogThreeHalvesCoefficient := by
  have := criticalFullDepthCoefficient_pos
  have : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold criticalLogThreeHalvesCoefficient
  positivity

theorem criticalFullTarget_log_three_halves_lower (H : Nat) (hH : 1024≤H) :
    criticalLogThreeHalvesCoefficient*(size (criticalFullTarget H)+1:ℝ)^criticalPolynomialExponent≤
      (1+Real.log (size (criticalFullTarget H)+1:ℝ))*
        Real.sqrt (1+Real.log (size (criticalFullTarget H)+1:ℝ))*
          (recipeLength (criticalFullTarget H):ℝ) := by
  let M : ℝ := 1+2/Real.log 2
  let W : ℝ := 1+Real.log (size (criticalFullTarget H)+1:ℝ)
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Mp : 0<M := by dsimp [M]; positivity
  have Wp : 0<W := by
    have : 0≤Real.log (size (criticalFullTarget H)+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
    dsimp [W]
    linarith
  have bounded := rank_depth_log_bound (criticalFullTarget_wavl H (by omega)).1 H
    (by rw [criticalFullTarget_level]; omega)
  change (H+1:ℝ)≤M*W at bounded
  have roots := Real.sqrt_le_sqrt bounded
  rw [Real.sqrt_mul Mp.le] at roots
  have product := mul_le_mul bounded roots (by positivity : (0:ℝ)≤Real.sqrt (H+1:ℝ)) (by positivity : 0≤M*W)
  have withLength := mul_le_mul_of_nonneg_right product (by positivity : (0:ℝ)≤recipeLength (criticalFullTarget H))
  have lower := criticalFullTarget_depth_three_halves_lower H hH
  change criticalLogThreeHalvesCoefficient*_≤W*Real.sqrt W*_ 
  unfold criticalLogThreeHalvesCoefficient
  change (criticalFullDepthCoefficient/(M*Real.sqrt M))*_≤_
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0<M*Real.sqrt M by positivity)).mpr
  nlinarith only [lower,withLength]

end
end WAVLTree
