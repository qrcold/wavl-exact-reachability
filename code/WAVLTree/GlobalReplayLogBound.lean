import WAVLTree.GlobalReplayLength

namespace WAVLTree
noncomputable section
open Filter Topology

def replayLogExponent : ℝ := (2-criticalDensityPower)/2

theorem replayLogExponent_bounds : (1:ℝ)/2<replayLogExponent ∧ replayLogExponent<1 := by
  unfold replayLogExponent
  have h := criticalDensityPower_bounds
  constructor <;> linarith

theorem replayTailCoefficient_budget (B : Nat) (Bp : 0<B) :
    replayTailCoefficient B*(B.sqrt+1:ℝ)^(2-criticalDensityPower)≤32 := by
  let W : ℝ := B.sqrt+1
  let root := Real.sqrt (B:ℝ)
  let e := 1-criticalDensityPower
  have rootp : 0<root := Real.sqrt_pos.mpr (by exact_mod_cast Bp)
  have Wp : 0<W := by dsimp [W]; positivity
  have bp := criticalDensityPower_bounds
  have ep : 0≤e := by dsimp [e]; linarith
  have e1 : e≤1 := by dsimp [e]; linarith
  have sq := Real.sq_sqrt (show 0≤(B:ℝ) by positivity)
  have natSq : (B.sqrt:ℝ)^2≤B := by exact_mod_cast Nat.sqrt_le' B
  have nr : (B.sqrt:ℝ)≤root := by
    have nn : (0:ℝ)≤B.sqrt := by positivity
    dsimp [root]
    nlinarith only [sq,natSq,nn,Real.sqrt_nonneg (B:ℝ)]
  have one : 1≤root := by
    have n : (1:ℝ)≤B := by exact_mod_cast Bp
    dsimp [root]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt n
  have ratio : W/root≤2 := (div_le_iff₀ rootp).mpr (by dsimp [W]; linarith)
  have powered := Real.rpow_le_rpow (div_nonneg Wp.le rootp.le) ratio ep
  have two := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) e1
  rw [Real.rpow_one] at two
  have identity : replayTailCoefficient B*W^(2-criticalDensityPower)=16*(W/root)^e := by
    unfold replayTailCoefficient
    change ((16/W)/root^e)*W^(2-criticalDensityPower)=16*(W/root)^e
    rw [show 2-criticalDensityPower=1+e by dsimp [e]; ring,
      Real.rpow_add Wp,Real.rpow_one,Real.div_rpow Wp.le rootp.le]
    field_simp
  rw [identity]
  nlinarith only [powered,two]

def replayGlobalDyadicConstant : ℝ := 1+32*(criticalCutoffDivisor:ℝ)^2*
  (replayTailConstant*criticalDyadicBase)

theorem replayGlobalDyadicConstant_positive : 0<replayGlobalDyadicConstant := by
  unfold replayGlobalDyadicConstant
  have cp := replayTailConstant_positive
  have dp : 0<criticalDyadicBase := by
    unfold criticalDyadicBase
    have rp := criticalReplayRoot_pos
    positivity
  positivity

theorem recipeLength_global_tail_dyadic :
    ∃ D : Nat, ∀ t : Tree, RankWAVL t → ∀ d : Nat,
      D≤d → 2^d≤size t+1 →
      (recipeLength t:ℝ)*(d.sqrt+1:ℝ)^(2-criticalDensityPower)≤
        replayGlobalDyadicConstant*(size t+1:ℝ)^criticalPolynomialExponent := by
  have growth := geometric_dominates_shifted_power 2 criticalCutoffGrowth_gt_one (by norm_num : (0:ℝ)<3)
  obtain ⟨D,hD⟩ := eventually_atTop.1 growth
  refine ⟨max D criticalCutoffDivisor,?_⟩
  intro t ht d hd hn
  let B := d/criticalCutoffDivisor
  let W : ℝ := (d.sqrt+1:ℝ)^(2-criticalDensityPower)
  let N : ℝ := size t+1
  have np : 0<N := by dsimp [N]; positivity
  have wp : 0<W := by dsimp [W]; positivity
  have bp := criticalDensityPower_bounds
  have kp : 0≤2-criticalDensityPower := by linarith
  have Jp := criticalCutoffDivisor_properties.1
  have Bp : 0<B := Nat.div_pos (le_trans (le_max_right D _) hd) Jp
  have ratio := recipeLength_global_tail_cutoff ht B Bp
  have massLower : (2:ℝ)^d≤N := by dsimp [N]; exact_mod_cast hn
  have balance := critical_cutoff_balance d
  have budgetPower := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(2:ℝ)^d) massLower criticalExcessPower_pos.le
  change (2:ℝ)^B*criticalCutoffGrowth^d≤((2:ℝ)^d)^criticalExcessPower at balance
  have replayBudget := balance.trans budgetPower
  have exponential := hD d (le_trans (le_max_left _ _) hd)
  have rootSmall : (d.sqrt+1:ℝ)≤d+1 := by exact_mod_cast Nat.add_le_add_right (Nat.sqrt_le_self d) 1
  have exponentSmall : (d.sqrt+1:ℝ)^(2-criticalDensityPower)≤(d.sqrt+1:ℝ)^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
  have WSmall : W≤(d+1:ℝ)^2 := exponentSmall.trans (pow_le_pow_left₀ (by positivity) rootSmall 2)
  have source : ((2:ℝ)^B+2)*W≤N^criticalExcessPower := by
    have one : (1:ℝ)≤2^B := one_le_pow₀ (by norm_num)
    have base : (2:ℝ)^B+2≤3*(2:ℝ)^B := by linarith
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
  have rootBound : (d.sqrt+1:ℝ)≤(criticalCutoffDivisor:ℝ)*(B.sqrt+1:ℝ) := by
    dsimp [B]
    exact_mod_cast sqrt_div_budget d criticalCutoffDivisor Jp
  have powerBound := Real.rpow_le_rpow (by positivity : (0:ℝ)≤d.sqrt+1) rootBound kp
  rw [Real.mul_rpow (by positivity : (0:ℝ)≤criticalCutoffDivisor) (by positivity : (0:ℝ)≤B.sqrt+1)] at powerBound
  have divisor : (criticalCutoffDivisor:ℝ)^(2-criticalDensityPower)≤(criticalCutoffDivisor:ℝ)^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Jp) (by linarith)
  have divisorScaled := mul_le_mul_of_nonneg_right divisor (Real.rpow_nonneg (by positivity : (0:ℝ)≤B.sqrt+1) (2-criticalDensityPower))
  have tailBudget := replayTailCoefficient_budget B Bp
  have eps := replayTailCoefficient_positive B Bp
  have weighted := mul_le_mul_of_nonneg_left (powerBound.trans divisorScaled) eps.le
  have scale := mul_le_mul_of_nonneg_left tailBudget (sq_nonneg (criticalCutoffDivisor:ℝ))
  have factor : replayTailCoefficient B*W≤32*(criticalCutoffDivisor:ℝ)^2 := by
    nlinarith only [weighted,scale]
  have Kp : 0<replayTailConstant*criticalDyadicBase := by
    have cp := replayTailConstant_positive
    have dp : 0<criticalDyadicBase := by
      unfold criticalDyadicBase
      have rp := criticalReplayRoot_pos
      positivity
    positivity
  have largeMass := mul_le_mul_of_nonneg_right factor
    (show 0≤(replayTailConstant*criticalDyadicBase)*N^criticalPolynomialExponent by positivity)
  have multiplied := mul_le_mul_of_nonneg_right ratio wp.le
  unfold replayGlobalDyadicConstant
  dsimp [N,W] at sourceMass largeMass multiplied
  nlinarith only [sourceMass,largeMass,multiplied]

theorem recipeLength_global_tail_log_upper :
    ∃ C : ℝ, 0<C ∧ ∃ N : Nat, ∀ t : Tree, RankWAVL t → N≤size t →
      (recipeLength t:ℝ)*(1+Real.log (size t+1:ℝ))^replayLogExponent≤
        C*(size t+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨D,hD⟩ := recipeLength_global_tail_dyadic
  have logp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have Ap := replayGlobalDyadicConstant_positive
  have kp := replayLogExponent_bounds.1
  have ep : 0≤replayLogExponent := by linarith
  refine ⟨replayGlobalDyadicConstant*(1+Real.log 2)^replayLogExponent,by positivity,2^D,?_⟩
  intro t ht hn
  let d := (size t+1).log2
  let W : ℝ := d.sqrt+1
  let S : ℝ := size t+1
  have sp : 0<S := by dsimp [S]; positivity
  have wp : 0<W := by dsimp [W]; positivity
  have dn : D≤d := by
    by_contra h
    have le : d+1≤D := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) le
    have bad : size t+1<2^(d+1) := Nat.lt_log2_self
    omega
  have powLo : 2^d≤size t+1 := Nat.log2_self_le (by omega)
  have core := hD t ht d dn powLo
  have powHi : S≤(2:ℝ)^(d+1) := by
    dsimp [S]
    exact_mod_cast (show size t+1≤2^(d+1) from Nat.le_of_lt Nat.lt_log2_self)
  have logs := Real.log_le_log sp powHi
  rw [Real.log_pow] at logs
  push_cast at logs
  have integerSquare : d+1≤(d.sqrt+1)^2 := by
    have strict : d<(d.sqrt+1)^2 := by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' d
    omega
  have square : (d+1:ℝ)≤W^2 := by dsimp [W]; exact_mod_cast integerSquare
  have coarse : 1+Real.log S≤(1+Real.log 2)*(d+1:ℝ) := by
    have nn : (0:ℝ)≤d := by positivity
    nlinarith only [logs,nn]
  have factor := mul_le_mul_of_nonneg_left square (show 0≤1+Real.log 2 by linarith)
  have logarithmic : 1+Real.log S≤(1+Real.log 2)*W^2 := coarse.trans factor
  have logS : 0≤Real.log S := Real.log_nonneg (by dsimp [S]; norm_cast; omega)
  have powered := Real.rpow_le_rpow (show 0≤1+Real.log S by linarith) logarithmic ep
  rw [Real.mul_rpow (by linarith : 0≤1+Real.log 2) (sq_nonneg W),
    ←Real.rpow_two W,←Real.rpow_mul wp.le] at powered
  have exponents : (2:ℝ)*replayLogExponent=2-criticalDensityPower := by unfold replayLogExponent; ring
  rw [exponents] at powered
  have paid := mul_le_mul_of_nonneg_left powered (show (0:ℝ)≤recipeLength t by positivity)
  have scaled := mul_le_mul_of_nonneg_left core (Real.rpow_nonneg (by linarith : 0≤1+Real.log 2) replayLogExponent)
  dsimp [W,S] at paid scaled
  nlinarith only [paid,scaled]

theorem LeftLiftConstruction.global_tail_log_upper :
    ∃ C : ℝ, 0<C ∧ ∃ N : Nat, ∀ target ops ev base costs,
      LeftLiftConstruction target ops ev base costs → RankWAVL target → N≤size target →
        (ops.length:ℝ)*(1+Real.log (size target+1:ℝ))^replayLogExponent≤
          C*(size target+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_global_tail_log_upper
  refine ⟨C,hC,N,?_⟩
  intro target ops ev base costs hc ht hn
  rw [hc.exact_length]
  exact hN target ht hn

theorem worstRecipeLength_global_tail_log_upper :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : Nat in atTop,
      (worstRecipeLength n:ℝ)*(1+Real.log (n+1:ℝ))^replayLogExponent≤
        C*(n+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨C,hC,N,hN⟩ := recipeLength_global_tail_log_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [worstRecipeLength_eventually_attained,eventually_ge_atTop N] with n attained hn
  obtain ⟨t,valid,sz,len⟩ := attained
  have upper := hN t valid.1 (by omega)
  simpa only [sz,len] using upper

end
end WAVLTree
