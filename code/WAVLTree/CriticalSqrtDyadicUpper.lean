import WAVLTree.ReplayKernelSqrtBound

namespace WAVLTree
noncomputable section
open Filter Topology

def criticalExcessPower : ℝ := criticalPolynomialExponent-2
def criticalCutoffDivisor : Nat := ⌈4/criticalExcessPower⌉₊+1
def criticalCutoffGrowth : ℝ := (2:ℝ)^(criticalExcessPower/2)
def criticalSqrtDyadicConstant : ℝ :=
  1+16*(criticalCutoffDivisor:ℝ)*(criticalWalkConstant*criticalDyadicBase)

theorem criticalExcessPower_pos : 0<criticalExcessPower := by
  unfold criticalExcessPower
  linarith [criticalPolynomialExponent_gt_two]

theorem criticalCutoffDivisor_properties : 0<criticalCutoffDivisor ∧
    2≤criticalExcessPower*(criticalCutoffDivisor:ℝ) := by
  have qp := criticalExcessPower_pos
  have rounded := Nat.le_ceil (4/criticalExcessPower)
  have scaled := mul_le_mul_of_nonneg_left rounded qp.le
  have cancel : criticalExcessPower*(4/criticalExcessPower)=4 := by field_simp
  rw [cancel] at scaled
  unfold criticalCutoffDivisor
  constructor
  · omega
  · push_cast
    nlinarith

theorem criticalCutoffGrowth_gt_one : 1<criticalCutoffGrowth := by
  unfold criticalCutoffGrowth
  exact Real.one_lt_rpow (by norm_num) (by linarith [criticalExcessPower_pos])

theorem sqrt_div_budget (d J : Nat) (hJ : 0<J) :
    d.sqrt+1≤J*((d/J).sqrt+1) := by
  let w := (d/J).sqrt+1
  have division := Nat.lt_mul_div_succ d hJ
  have square : d/J+1≤w*w := by
    have := Nat.lt_succ_sqrt' (d/J)
    dsimp [w]
    nlinarith
  have scaled := Nat.mul_le_mul_left J square
  have jj : J≤J*J := by nlinarith
  have raised := Nat.mul_le_mul_right (w*w) jj
  have total : d<(J*w)*(J*w) := by nlinarith
  have root : d.sqrt<J*w := Nat.sqrt_lt.mpr total
  dsimp [w] at root
  omega

theorem critical_cutoff_balance (d : Nat) :
    (2:ℝ)^(d/criticalCutoffDivisor)*criticalCutoffGrowth^d≤
      ((2:ℝ)^d)^criticalExcessPower := by
  have qp := criticalExcessPower_pos
  have Jp := criticalCutoffDivisor_properties
  have budget : ((d/criticalCutoffDivisor:Nat):ℝ)*(criticalCutoffDivisor:ℝ)≤d := by
    exact_mod_cast Nat.div_mul_le_self d criticalCutoffDivisor
  have bnon : (0:ℝ)≤(d/criticalCutoffDivisor:Nat) := by positivity
  have scaled1 := mul_le_mul_of_nonneg_right Jp.2 bnon
  have scaled2 := mul_le_mul_of_nonneg_left budget qp.le
  have exponent : ((d/criticalCutoffDivisor:Nat):ℝ)+criticalExcessPower/2*d≤(d:ℝ)*criticalExcessPower := by
    nlinarith
  rw [←Real.rpow_natCast (2:ℝ) (d/criticalCutoffDivisor),criticalCutoffGrowth,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num : (0:ℝ)<2),
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent

/-- A square-root dyadic gain in the SAME global recipe bound. Every
threshold here counts genuine eligible ancestor replays. -/
theorem recipeLength_critical_sqrt_dyadic :
    ∃ D : Nat, ∀ t : Tree, RankWAVL t → ∀ d : Nat,
      D≤d → 2^d≤size t+1 →
      (recipeLength t:ℝ)*(d.sqrt+1:ℝ)≤
        criticalSqrtDyadicConstant*(size t+1:ℝ)^criticalPolynomialExponent := by
  have growth := geometric_dominates_shifted_power 1 criticalCutoffGrowth_gt_one (by norm_num : (0:ℝ)<3)
  simp only [pow_one] at growth
  obtain ⟨D,hD⟩ := eventually_atTop.1 growth
  refine ⟨D,?_⟩
  intro t ht d hd hn
  let B := d/criticalCutoffDivisor
  let W : ℝ := d.sqrt+1
  let N : ℝ := size t+1
  have np : 0<N := by dsimp [N]; positivity
  have wp : 0<W := by dsimp [W]; positivity
  have cp := criticalWalkConstant_properties.1
  have rp := criticalReplayRoot_pos
  have Kp : 0<criticalWalkConstant*criticalDyadicBase := by unfold criticalDyadicBase; positivity
  have ratio := recipeLength_sqrt_cutoff ht B
  have massLower : (2:ℝ)^d≤N := by dsimp [N]; exact_mod_cast hn
  have balance := critical_cutoff_balance d
  have budgetPower := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(2:ℝ)^d) massLower criticalExcessPower_pos.le
  change (2:ℝ)^B*criticalCutoffGrowth^d≤((2:ℝ)^d)^criticalExcessPower at balance
  have replayBudget := balance.trans budgetPower
  have exponential := hD d hd
  have sqrtSmall : W≤d+1 := by dsimp [W]; exact_mod_cast (Nat.add_le_add_right (Nat.sqrt_le_self d) 1)
  have source : ((2:ℝ)^B+2)*W≤N^criticalExcessPower := by
    have one : (1:ℝ)≤2^B := one_le_pow₀ (by norm_num)
    have base : (2:ℝ)^B+2≤3*(2:ℝ)^B := by linarith
    have scaled := mul_le_mul_of_nonneg_right base wp.le
    have small := mul_le_mul_of_nonneg_left sqrtSmall (by positivity : (0:ℝ)≤3)
    have passed := mul_le_mul_of_nonneg_left (small.trans exponential.le) (by positivity : (0:ℝ)≤2^B)
    nlinarith
  have merged : N^criticalExcessPower*N^2=N^criticalPolynomialExponent := by
    rw [←Real.rpow_natCast N 2,←Real.rpow_add np]
    congr 1
    unfold criticalExcessPower
    norm_num
  have sourceMass := mul_le_mul_of_nonneg_right source (sq_nonneg N)
  rw [merged] at sourceMass
  have denom : 0<(B.sqrt+1:ℝ) := by positivity
  have rootBound : W≤(criticalCutoffDivisor:ℝ)*(B.sqrt+1:ℝ) := by
    dsimp [W,B]
    exact_mod_cast sqrt_div_budget d criticalCutoffDivisor criticalCutoffDivisor_properties.1
  have factor : (16/(B.sqrt+1:ℝ))*W≤16*(criticalCutoffDivisor:ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ denom).mpr
    nlinarith
  have largeMass := mul_le_mul_of_nonneg_right factor
    (show 0≤(criticalWalkConstant*criticalDyadicBase)*N^criticalPolynomialExponent by positivity)
  have multiplied := mul_le_mul_of_nonneg_right ratio wp.le
  dsimp [N] at sourceMass largeMass
  unfold criticalSqrtDyadicConstant
  dsimp [W] at multiplied sourceMass largeMass
  nlinarith

end
end WAVLTree
