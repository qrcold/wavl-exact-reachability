import WAVLTree.CriticalFullLogLower

namespace WAVLTree
noncomputable section
open Filter Topology

def criticalFullCore (k : Nat) : Tree := criticalFullTarget (criticalBallotLevel (2*k))

theorem criticalFullCore_level (k : Nat) : level (criticalFullCore k)=criticalBallotLevel (2*k)+2 := rfl

theorem criticalFullCore_wavl (k : Nat) (hk : 0<k) : WAVL (criticalFullCore k) := by
  apply criticalFullTarget_wavl
  unfold criticalBallotLevel
  omega

theorem criticalDenseBudget_full_core (k : Nat) :
    8*(size (criticalFullCore k)+1)≤criticalDenseBudget k := by
  have bound := criticalFullTarget_size_upper (criticalBallotLevel (2*k))
  change (size (criticalFullCore k)+1:ℝ)≤criticalFamilyConstant*(Real.sqrt 2)^(criticalBallotLevel (2*k)) at bound
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel (2*k))).1
  have Cpos : 0≤criticalFamilyConstant := by linarith [criticalFamilyConstant_gt_one]
  have multiplier := criticalPaddingMultiplier_properties.2
  have a := mul_le_mul_of_nonneg_left bracket Cpos
  have b := mul_le_mul_of_nonneg_right multiplier (by positivity : 0≤(2:ℝ)^(criticalBallotLevel (2*k)/2+1))
  have total : (8*(size (criticalFullCore k)+1):ℝ)≤(criticalDenseBudget k:ℝ) := by
    unfold criticalDenseBudget
    push_cast
    nlinarith
  exact_mod_cast total

theorem criticalDenseBudget_full_size (k : Nat) (hk : 0<k) :
    (criticalDenseBudget k:ℝ)≤(criticalPaddingMultiplier:ℝ)*(size (criticalFullCore k)+1:ℝ) := by
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel (2*k))).2
  have lower := criticalFullTarget_size_lower (criticalBallotLevel (2*k))
    (by unfold criticalBallotLevel; omega)
  change 2*(Real.sqrt 2)^(criticalBallotLevel (2*k))≤(size (criticalFullCore k)+1:ℝ) at lower
  have scaled := mul_le_mul_of_nonneg_left (bracket.trans lower)
    (show (0:ℝ)≤criticalPaddingMultiplier by positivity)
  simpa only [criticalDenseBudget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using scaled

theorem critical_full_exact_padding (k slots : Nat) (hk : criticalPaddingMultiplier+2≤k)
    (lo : criticalDenseBudget k≤slots) (hi : slots<criticalDenseBudget (k+1)) :
    ∃ t, WAVL t ∧ size t+1=slots ∧ recipeLength (criticalFullCore k)≤recipeLength t := by
  have kp := criticalPaddingMultiplier_properties.1
  have core := criticalDenseBudget_full_core k
  have cap := criticalDenseBudget_capacity k hk
  have heightEq := criticalFullCore_level k
  have minPower : 2^((level (criticalFullCore k)-1)/2+1)≤
      2*2^(criticalBallotLevel (2*k)/2+1) := by
    rw [heightEq]
    have exp : (criticalBallotLevel (2*k)+2-1)/2+1≤(criticalBallotLevel (2*k)/2+1)+1 := by omega
    have p := Nat.pow_le_pow_right (by decide : 0<2) exp
    simpa only [Nat.pow_succ,Nat.mul_comm] using p
  have budgetLarge : 4*(2*2^(criticalBallotLevel (2*k)/2+1))≤criticalDenseBudget k := by
    unfold criticalDenseBudget
    have scaled := Nat.mul_le_mul_right (2^(criticalBallotLevel (2*k)/2+1)) kp
    calc
      4*(2*2^(criticalBallotLevel (2*k)/2+1))=8*2^(criticalBallotLevel (2*k)/2+1) := by ring
      _ ≤ 16*2^(criticalBallotLevel (2*k)/2+1) := Nat.mul_le_mul_right _ (by decide : 8≤16)
      _ ≤ _ := scaled
  have lower : 2^((level (criticalFullCore k)-1)/2+1)≤slots-(size (criticalFullCore k)+1) := by omega
  have upper : slots-(size (criticalFullCore k)+1)≤2^(level (criticalFullCore k)-1) := by
    rw [heightEq,show criticalBallotLevel (2*k)+2-1=criticalBallotLevel (2*k)+1 by omega]
    omega
  exact pad_recipe_core (criticalFullCore_wavl k (by omega)).1 (by rw [heightEq]; omega) slots lower upper

theorem critical_exact_size_log_three_halves_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤
          (1+Real.log (n+1:ℝ))*Real.sqrt (1+Real.log (n+1:ℝ))*(recipeLength t:ℝ) := by
  let start := max 1024 (criticalPaddingMultiplier+2)
  let M : ℝ := 4*(criticalPaddingMultiplier:ℝ)
  have Kpos : 0<criticalPaddingMultiplier := by have h := criticalPaddingMultiplier_properties.1; omega
  have Mp : 0<M := by dsimp [M]; positivity
  have powerPos : 0<M^criticalPolynomialExponent := Real.rpow_pos_of_pos Mp _
  have cpos := criticalLogThreeHalvesCoefficient_pos
  refine ⟨criticalLogThreeHalvesCoefficient/M^criticalPolynomialExponent,div_pos cpos powerPos,criticalDenseBudget start,?_⟩
  intro n hn
  obtain ⟨k,ks,lo,hi⟩ := increasing_budget_band criticalDenseBudget criticalDenseBudget_pos
    (fun k => (criticalDenseBudget_growth k).1) start (n+1) (by omega)
  have kpadding : criticalPaddingMultiplier+2≤k := (Nat.le_max_right _ _).trans ks
  have klarge : 1024≤k := (Nat.le_max_left _ _).trans ks
  obtain ⟨t,valid,sizeEq,retained⟩ := critical_full_exact_padding k (n+1) kpadding lo hi
  have localLower := criticalFullTarget_log_three_halves_lower (criticalBallotLevel (2*k))
    (by unfold criticalBallotLevel; omega)
  change criticalLogThreeHalvesCoefficient*(size (criticalFullCore k)+1:ℝ)^criticalPolynomialExponent≤
    (1+Real.log (size (criticalFullCore k)+1:ℝ))*Real.sqrt (1+Real.log (size (criticalFullCore k)+1:ℝ))*
      (recipeLength (criticalFullCore k):ℝ) at localLower
  have core := criticalDenseBudget_full_core k
  have growth := (criticalDenseBudget_growth k).2
  have budget := criticalDenseBudget_full_size k (by omega)
  have coreFitsR : (size (criticalFullCore k)+1:ℝ)≤n+1 := by exact_mod_cast (show size (criticalFullCore k)+1≤n+1 by omega)
  have originalBand : (n+1:ℝ)≤M*(size (criticalFullCore k)+1:ℝ) := by
    have br : (n+1:ℝ)≤4*(criticalDenseBudget k:ℝ) := by exact_mod_cast (show n+1≤4*criticalDenseBudget k by omega)
    dsimp [M]
    nlinarith
  have gammaPos : 0≤criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have raised := Real.rpow_le_rpow (by positivity : (0:ℝ)≤n+1) originalBand gammaPos
  rw [Real.mul_rpow Mp.le (by positivity)] at raised
  have divided := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left raised cpos.le) powerPos.le
  have cancellation : criticalLogThreeHalvesCoefficient*(M^criticalPolynomialExponent*
      (size (criticalFullCore k)+1:ℝ)^criticalPolynomialExponent)/M^criticalPolynomialExponent=
      criticalLogThreeHalvesCoefficient*(size (criticalFullCore k)+1:ℝ)^criticalPolynomialExponent := by field_simp
  rw [cancellation] at divided
  have logCore : 0≤Real.log (size (criticalFullCore k)+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  have logBand := Real.log_le_log (by positivity : (0:ℝ)<size (criticalFullCore k)+1) coreFitsR
  have wb : 1+Real.log (size (criticalFullCore k)+1:ℝ)≤1+Real.log (n+1:ℝ) := by linarith
  have logTarget : 0≤Real.log (n+1:ℝ) := logCore.trans logBand
  have roots := Real.sqrt_le_sqrt wb
  have weight := mul_le_mul wb roots (by positivity) (by linarith : 0≤1+Real.log (n+1:ℝ))
  have retainedR : (recipeLength (criticalFullCore k):ℝ)≤recipeLength t := by exact_mod_cast retained
  have transferred := mul_le_mul weight retainedR (by positivity : (0:ℝ)≤recipeLength (criticalFullCore k))
    (by positivity : (0:ℝ)≤(1+Real.log (n+1:ℝ))*Real.sqrt (1+Real.log (n+1:ℝ)))
  refine ⟨t,valid,by omega,?_⟩
  rw [div_mul_eq_mul_div]
  exact divided.trans (localLower.trans transferred)

theorem critical_exact_size_actual_log_three_halves_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
        LeftLiftConstruction t ops ev base costs ∧
        OriginalSpaceWitness t ops ev base costs states ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤
          (1+Real.log (n+1:ℝ))*Real.sqrt (1+Real.log (n+1:ℝ))*(ops.length:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_three_halves_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,sizeEq,large⟩ := hN n hn
  obtain ⟨ops,ev,base,costs,states,hcon,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨t,ops,ev,base,costs,states,valid,sizeEq,hcon,hw,by rwa [he]⟩

theorem worstRecipeLength_log_three_halves_lower :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : Nat in atTop,
      c*(n+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (n+1:ℝ))*Real.sqrt (1+Real.log (n+1:ℝ))*(worstRecipeLength n:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := critical_exact_size_log_three_halves_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,large⟩ := hN n hn
  have maximal := recipeLength_le_worst valid
  rw [sz] at maximal
  have mr : (recipeLength t:ℝ)≤worstRecipeLength n := by exact_mod_cast maximal
  have logTarget : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  exact large.trans (mul_le_mul_of_nonneg_left mr (by positivity))

end
end WAVLTree
