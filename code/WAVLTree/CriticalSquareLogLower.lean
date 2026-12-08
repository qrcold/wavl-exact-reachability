import WAVLTree.CriticalLogPowerTransfer

namespace WAVLTree
noncomputable section
open Filter Topology

theorem criticalBallotStress_log_stirling_lower (d : Nat)
    (hm : 0<criticalRightCount d) (hr : 0<criticalEndpoint d)
    (hrest : criticalRightCount d+criticalEndpoint d<d) :
    (d:ℝ)*ternaryEntropy (criticalRightCount d/d) (criticalEndpoint d/d)-
      2*Real.log (d+1)-2*binomialStirlingLoss≤Real.log (recipeLength (criticalBallotStress d)) := by
  let m := criticalRightCount d
  let r := criticalEndpoint d
  let c := d-m-r
  have hc : 0<c := by dsimp [c,m,r]; omega
  have decomp : m+r+c=d := by dsimp [c,m,r]; omega
  have rc : r+c=d-m := by omega
  have mean := trinomial_log_sqrt_lower m r c hm hr hc
  rw [decomp,rc] at mean
  have decompr : (m:ℝ)+r+c=d := by exact_mod_cast decomp
  push_cast at mean
  rw [decompr] at mean
  have labels := criticalBallotStress_binomial d hr
  have cp : 0<d.choose m := Nat.choose_pos (by dsimp [m]; omega)
  have rp : 0<(d-m).choose r := Nat.choose_pos (by dsimp [m,r]; omega)
  have lp : 0<recipeLength (criticalBallotStress d) := by dsimp [m,r] at cp rp; nlinarith
  have simple : d.choose m*(d-m).choose r≤(d+1)*recipeLength (criticalBallotStress d) := by dsimp [m,r]; omega
  have lr : ((d.choose m:ℝ)*((d-m).choose r:ℝ))≤(d+1:ℝ)*(recipeLength (criticalBallotStress d):ℝ) := by exact_mod_cast simple
  have logged := Real.log_le_log (by positivity : 0<(d.choose m:ℝ)*((d-m).choose r:ℝ)) lr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at logged
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have small : Real.log (d:ℝ)≤Real.log (d+1:ℝ) := Real.log_le_log dp (by linarith)
  dsimp [m,r] at mean logged
  linarith

def criticalSquareDepthCoefficient : ℝ := Real.exp
  (-criticalRoundingConstant-2*binomialStirlingLoss-criticalPolynomialExponent*Real.log criticalFamilyConstant)

theorem criticalSquareDepthCoefficient_pos : 0<criticalSquareDepthCoefficient := Real.exp_pos _

theorem criticalBallotStress_square_depth_lower :
    ∀ᶠ d : Nat in atTop,
      criticalSquareDepthCoefficient*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent≤
        (d+1:ℝ)^2*(recipeLength (criticalBallotStress d):ℝ) := by
  filter_upwards [critical_rounded_entropy_bounded_loss,criticalEndpointClasses_eventually,
    eventually_gt_atTop (0:Nat)] with d entropy classes hd
  have lower := criticalBallotStress_log_stirling_lower d classes.1 classes.2.1 classes.2.2
  rw [critical_entropy_rate] at entropy
  have strong : criticalPolynomialExponent*criticalSizeRate*d-criticalRoundingConstant-2*binomialStirlingLoss≤
      Real.log (recipeLength (criticalBallotStress d))+2*Real.log (d+1) := by nlinarith
  have sizeBound := criticalBallotStress_log_size d
  have gammaPos : 0<criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have scaled := mul_le_mul_of_nonneg_left sizeBound gammaPos.le
  have cp := criticalSquareDepthCoefficient_pos
  have np : 0<(size (criticalBallotStress d)+1:ℝ) := by positivity
  have lengthEq := recipeLength_deletion_labels (criticalBallotStress_wavl d hd).1
  have nonempty : 0<size (criticalBallotStress d) := by simp [criticalBallotStress,size]
  have lp : (0:ℝ)<recipeLength (criticalBallotStress d) := by
    have lpn : 0<recipeLength (criticalBallotStress d) := by omega
    exact_mod_cast lpn
  apply (Real.log_le_log_iff (by positivity : 0<criticalSquareDepthCoefficient*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent)
    (by positivity : 0<(d+1:ℝ)^2*(recipeLength (criticalBallotStress d):ℝ))).mp
  rw [Real.log_mul cp.ne' (Real.rpow_pos_of_pos np _).ne',Real.log_rpow np,
    Real.log_mul (by positivity) lp.ne',Real.log_pow]
  rw [criticalSquareDepthCoefficient,Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem criticalBallotStress_log_square_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d : Nat in atTop,
      c*(size (criticalBallotStress d)+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (size (criticalBallotStress d)+1:ℝ))^2*(recipeLength (criticalBallotStress d):ℝ) := by
  let M : ℝ := 1+2/Real.log 2
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Mp : 0<M := by dsimp [M]; positivity
  refine ⟨criticalSquareDepthCoefficient/M^2,div_pos criticalSquareDepthCoefficient_pos (by positivity),?_⟩
  filter_upwards [criticalBallotStress_square_depth_lower,eventually_gt_atTop (0:Nat)] with d lower hd
  have depth := criticalBallotStress_depth_log d hd
  change (d+1:ℝ)≤M*(1+Real.log (size (criticalBallotStress d)+1:ℝ)) at depth
  have raised := pow_le_pow_left₀ (by positivity : (0:ℝ)≤d+1) depth 2
  rw [mul_pow] at raised
  have multiplied := mul_le_mul_of_nonneg_right raised (show (0:ℝ)≤recipeLength (criticalBallotStress d) by positivity)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0<M^2 by positivity)).mpr
  nlinarith

theorem critical_exact_size_log_square_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^2*(recipeLength t:ℝ) := by
  obtain ⟨c,hc,lower⟩ := criticalBallotStress_log_square_lower
  exact critical_log_power_transfer 2 c hc lower

theorem critical_exact_size_actual_log_square_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
        LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^2*(ops.length:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_square_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,sizeEq,large⟩ := hN n hn
  obtain ⟨ops,ev,base,costs,states,hcon,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨t,ops,ev,base,costs,states,valid,sizeEq,hcon,hw,by rwa [he]⟩

theorem worstRecipeLength_log_square_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : Nat in atTop,
      c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^2*(worstRecipeLength n:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_square_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,large⟩ := hN n hn
  have maximal := recipeLength_le_worst valid
  rw [sz] at maximal
  have mr : (recipeLength t:ℝ)≤worstRecipeLength n := by exact_mod_cast maximal
  exact large.trans (mul_le_mul_of_nonneg_left mr (sq_nonneg _))

end
end WAVLTree
