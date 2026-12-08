import WAVLTree.SharpReplayLength

namespace WAVLTree
noncomputable section
open Filter Topology

def sharpReplayDyadicConstant : ℝ :=
  1+sharpReplayConstant*(2*(criticalCutoffDivisor:ℝ))^2*criticalDyadicBase

theorem sharpReplayDyadicConstant_positive : 0<sharpReplayDyadicConstant := by
  have c := sharpReplayConstant_positive
  have b : 0<criticalDyadicBase := by
    unfold criticalDyadicBase
    have r := criticalReplayRoot_pos
    positivity
  unfold sharpReplayDyadicConstant
  positivity

theorem recipeLength_sharp_dyadic :
    ∃ D : Nat,∀ t : Tree,RankWAVL t → ∀ d : Nat,D≤d → 2^d≤size t+1 →
      (recipeLength t:ℝ)*(d+1:ℝ)^lateWindowLogExponent≤
        sharpReplayDyadicConstant*(size t+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨G,hG⟩ := eventually_atTop.1
    (geometric_dominates_shifted_power 2 criticalCutoffGrowth_gt_one (by norm_num : (0:ℝ)<3))
  obtain ⟨B0,hB0⟩ := eventually_atTop.1 replayBalancingBarrier_small
  refine ⟨max G (criticalCutoffDivisor*(B0+2)),?_⟩
  intro t ht d hd hn
  let J := criticalCutoffDivisor
  let B := d/J
  let W : ℝ := (d+1:ℝ)^lateWindowLogExponent
  let N : ℝ := size t+1
  have Jp : 0<J := criticalCutoffDivisor_properties.1
  have threshold : B0+2≤B := by
    apply (Nat.le_div_iff_mul_le Jp).mpr
    have bound := (le_max_right G (J*(B0+2))).trans hd
    nlinarith only [bound]
  have conditions := hB0 B (by omega)
  have Bp : 0<B := by omega
  have Bpositive : 0<(B:ℝ) := by exact_mod_cast Bp
  have np : 0<N := by dsimp [N]; positivity
  have wp : 0<W := by dsimp [W]; positivity
  have kp : 0≤lateWindowLogExponent := by linarith [lateWindowLogExponent_bounds.1]
  have k2 : lateWindowLogExponent≤2 := by linarith [lateWindowLogExponent_bounds.2]
  have ratio := recipeLength_sharp_cutoff ht B conditions.1 conditions.2.2
  have massLower : (2:ℝ)^d≤N := by dsimp [N]; exact_mod_cast hn
  have balance := critical_cutoff_balance d
  have budgetPower := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(2:ℝ)^d) massLower criticalExcessPower_pos.le
  change (2:ℝ)^B*criticalCutoffGrowth^d≤((2:ℝ)^d)^criticalExcessPower at balance
  have replayBudget := balance.trans budgetPower
  have exponential := hG d ((le_max_left _ _).trans hd)
  have WSmall : W≤(d+1:ℝ)^2 := by
    dsimp [W]
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) k2
  have source : ((2:ℝ)^B+2)*W≤N^criticalExcessPower := by
    have one : (1:ℝ)≤2^B := one_le_pow₀ (by norm_num)
    have base : (2:ℝ)^B+2≤3*(2:ℝ)^B := by linarith only [one]
    have scaled := mul_le_mul_of_nonneg_right base wp.le
    have small := mul_le_mul_of_nonneg_left WSmall (by norm_num : (0:ℝ)≤3)
    have passed := mul_le_mul_of_nonneg_left (small.trans exponential.le) (by positivity : (0:ℝ)≤2^B)
    nlinarith only [scaled,passed,replayBudget]
  have merged : N^criticalExcessPower*N^2=N^criticalPolynomialExponent := by
    rw [←Real.rpow_natCast N 2,←Real.rpow_add np]
    congr 1
    unfold criticalExcessPower
    norm_num
  have sourceMass := mul_le_mul_of_nonneg_right source (sq_nonneg N)
  rw [merged] at sourceMass
  have remainder := Nat.mod_lt d Jp
  have division : J*B+d%J=d := Nat.div_add_mod d J
  have countBound : d+1≤2*J*B := by nlinarith only [division,remainder,threshold,Jp]
  have countReal : (d+1:ℝ)≤(2*(J:ℝ))*(B:ℝ) := by exact_mod_cast countBound
  have powerBound := Real.rpow_le_rpow (by positivity : (0:ℝ)≤d+1) countReal kp
  rw [Real.mul_rpow (by positivity : (0:ℝ)≤2*J) Bpositive.le] at powerBound
  have divisor : (2*(J:ℝ))^lateWindowLogExponent≤(2*(J:ℝ))^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤2*J by omega)) k2
  have divisorScaled := mul_le_mul_of_nonneg_right divisor (Real.rpow_pos_of_pos Bpositive lateWindowLogExponent).le
  have weight : W≤(2*(J:ℝ))^2*(B:ℝ)^lateWindowLogExponent := powerBound.trans divisorScaled
  have coefficient : sharpReplayCoefficient B*W≤sharpReplayConstant*(2*(J:ℝ))^2 := by
    have weighted := mul_le_mul_of_nonneg_left weight (sharpReplayCoefficient_positive B Bp).le
    unfold sharpReplayCoefficient at weighted
    have equality : sharpReplayConstant/(B:ℝ)^lateWindowLogExponent*
        ((2*(J:ℝ))^2*(B:ℝ)^lateWindowLogExponent)=sharpReplayConstant*(2*(J:ℝ))^2 := by
      field_simp [(Real.rpow_pos_of_pos Bpositive lateWindowLogExponent).ne']
    rw [equality] at weighted
    exact weighted
  have db : 0<criticalDyadicBase := by
    unfold criticalDyadicBase
    have r := criticalReplayRoot_pos
    positivity
  have largeMass := mul_le_mul_of_nonneg_right coefficient
    (show 0≤criticalDyadicBase*N^criticalPolynomialExponent by positivity)
  have multiplied := mul_le_mul_of_nonneg_right ratio wp.le
  unfold sharpReplayDyadicConstant
  dsimp [N,W,J] at sourceMass largeMass multiplied ⊢
  nlinarith only [sourceMass,largeMass,multiplied]

theorem recipeLength_sharp_log_upper :
    ∃ C : ℝ,0<C ∧ ∃ N : Nat,∀ t : Tree,RankWAVL t → N≤size t →
      (recipeLength t:ℝ)*(1+Real.log (size t+1:ℝ))^lateWindowLogExponent≤
        C*(size t+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨D,hD⟩ := recipeLength_sharp_dyadic
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Ap := sharpReplayDyadicConstant_positive
  have ep : 0≤lateWindowLogExponent := by linarith [lateWindowLogExponent_bounds.1]
  refine ⟨sharpReplayDyadicConstant*(1+Real.log 2)^lateWindowLogExponent,by positivity,2^D,?_⟩
  intro t ht hn
  let d := (size t+1).log2
  let S : ℝ := size t+1
  have sp : 0<S := by dsimp [S]; positivity
  have dn : D≤d := by
    by_contra bad
    have power := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤D by omega)
    have upper : size t+1<2^(d+1) := Nat.lt_log2_self
    omega
  have powLo : 2^d≤size t+1 := Nat.log2_self_le (by omega)
  have core := hD t ht d dn powLo
  have powHi : S≤(2:ℝ)^(d+1) := by
    dsimp [S]
    exact_mod_cast (show size t+1≤2^(d+1) from Nat.le_of_lt Nat.lt_log2_self)
  have logs := Real.log_le_log sp powHi
  rw [Real.log_pow] at logs
  push_cast at logs
  have logarithmic : 1+Real.log S≤(1+Real.log 2)*(d+1:ℝ) := by
    have nn : 0≤(d:ℝ) := by positivity
    nlinarith only [logs,nn]
  have logS : 0≤Real.log S := Real.log_nonneg (by dsimp [S]; norm_cast; omega)
  have powered := Real.rpow_le_rpow (show 0≤1+Real.log S by linarith only [logS]) logarithmic ep
  rw [Real.mul_rpow (by linarith only [logp] : 0≤1+Real.log 2) (by positivity : (0:ℝ)≤d+1)] at powered
  have paid := mul_le_mul_of_nonneg_left powered (show 0≤(recipeLength t:ℝ) by positivity)
  have scaled := mul_le_mul_of_nonneg_left core
    (Real.rpow_nonneg (by linarith only [logp] : 0≤1+Real.log 2) lateWindowLogExponent)
  dsimp [S] at paid scaled
  nlinarith only [paid,scaled]

theorem LeftLiftConstruction.sharp_log_upper :
    ∃ C : ℝ,0<C ∧ ∃ N : Nat,∀ target ops ev base costs,
      LeftLiftConstruction target ops ev base costs → RankWAVL target → N≤size target →
        (ops.length:ℝ)*(1+Real.log (size target+1:ℝ))^lateWindowLogExponent≤
          C*(size target+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_sharp_log_upper
  refine ⟨C,hC,N,?_⟩
  intro target ops ev base costs hc ht hn
  rw [hc.exact_length]
  exact hN target ht hn

theorem worstRecipeLength_sharp_log_upper :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : Nat in atTop,
      (worstRecipeLength n:ℝ)*(1+Real.log (n+1:ℝ))^lateWindowLogExponent≤
        C*(n+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_sharp_log_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [worstRecipeLength_eventually_attained,eventually_ge_atTop N] with n attained hn
  obtain ⟨t,valid,sz,len⟩ := attained
  have upper := hN t valid.1 (by omega)
  simpa only [sz,len] using upper

end
end WAVLTree
