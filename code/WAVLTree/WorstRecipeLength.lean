import WAVLTree.CriticalEndpoint

namespace WAVLTree
noncomputable section
open Filter Topology

def recipeLengthSpectrum (n : Nat) : Set Nat :=
  {m | ∃ t : Tree, WAVL t ∧ size t=n ∧ recipeLength t=m}

/-- A mathematical maximum over real target trees, with no enumeration or
replacement algorithm. The empty spectrum convention is irrelevant at infinity. -/
def worstRecipeLength (n : Nat) : Nat := sSup (recipeLengthSpectrum n)

theorem recipeLengthSpectrum_bounded (n : Nat) : BddAbove (recipeLengthSpectrum n) := by
  let K := (criticalWalkConstant+2)*criticalDyadicBase
  refine ⟨⌈K*(n+1:ℝ)^criticalPolynomialExponent⌉₊,?_⟩
  intro m hm
  obtain ⟨t,valid,sz,len⟩ := hm
  have bound := recipeLength_critical_real_upper valid.1
  rw [sz,len] at bound
  have round := Nat.le_ceil (K*(n+1:ℝ)^criticalPolynomialExponent)
  have total : (m:ℝ)≤(⌈K*(n+1:ℝ)^criticalPolynomialExponent⌉₊:ℝ) := bound.trans round
  exact_mod_cast total

theorem recipeLength_le_worst {t : Tree} (ht : WAVL t) :
    recipeLength t≤worstRecipeLength (size t) := by
  exact le_csSup (recipeLengthSpectrum_bounded _) ⟨t,ht,rfl,rfl⟩

theorem worstRecipeLength_attained {n : Nat} (hn : (recipeLengthSpectrum n).Nonempty) :
    ∃ t, WAVL t ∧ size t=n ∧ recipeLength t=worstRecipeLength n :=
  Nat.sSup_mem hn (recipeLengthSpectrum_bounded n)

theorem worstRecipeLength_eventually_attained :
    ∀ᶠ n : Nat in atTop, ∃ t, WAVL t ∧ size t=n ∧ recipeLength t=worstRecipeLength n := by
  obtain ⟨N,hN⟩ := critical_exact_size_power_lower (g:=0) (by norm_num)
    (by linarith [criticalPolynomialExponent_gt_two]) 1 (by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,len⟩ := hN n hn
  exact worstRecipeLength_attained ⟨recipeLength t,t,valid,sz,rfl⟩

theorem worstRecipeLength_critical_little_o (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : Nat in atTop,
      (worstRecipeLength n:ℝ)≤ε*(n+1:ℝ)^criticalPolynomialExponent := by
  obtain ⟨N,hN⟩ := recipeLength_critical_little_o ε hε
  filter_upwards [worstRecipeLength_eventually_attained,eventually_ge_atTop N] with n attained hn
  obtain ⟨t,valid,sz,len⟩ := attained
  have upper := hN t valid.1 (by omega)
  simpa only [sz,len] using upper

theorem worstRecipeLength_smaller_power {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∀ᶠ n : Nat in atTop, C*(n+1:ℝ)^g<(worstRecipeLength n:ℝ) := by
  obtain ⟨N,hN⟩ := critical_exact_size_power_lower hg hgc C hC
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,large⟩ := hN n hn
  have maximal := recipeLength_le_worst valid
  rw [sz] at maximal
  have mr : (recipeLength t:ℝ)≤worstRecipeLength n := by exact_mod_cast maximal
  exact large.trans_le mr

theorem worstRecipeLength_logarithmic_index :
    Tendsto (fun n : Nat => Real.log (worstRecipeLength n)/Real.log (n+1:ℝ))
      atTop (𝓝 criticalPolynomialExponent) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let g := max 0 ((a+criticalPolynomialExponent)/2)
    have gp : 0≤g := le_max_left _ _
    have gc : g<criticalPolynomialExponent := by
      apply max_lt
      · linarith [criticalPolynomialExponent_gt_two]
      · linarith
    have ag : a<g := by have := le_max_right (0:ℝ) ((a+criticalPolynomialExponent)/2); dsimp [g]; linarith
    filter_upwards [worstRecipeLength_smaller_power gp gc 1 (by norm_num),eventually_gt_atTop (0:Nat)] with n hl hn
    have np : 0<(n+1:ℝ) := by positivity
    have logp : 0<Real.log (n+1:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n+1 by omega))
    simp only [one_mul] at hl
    have wp : (0:ℝ)<worstRecipeLength n := (Real.rpow_pos_of_pos np g).trans hl
    have logs := Real.log_lt_log (Real.rpow_pos_of_pos np g) hl
    rw [Real.log_rpow np] at logs
    have lower : g<Real.log (worstRecipeLength n)/Real.log (n+1:ℝ) := (lt_div_iff₀ logp).mpr logs
    exact ag.trans lower
  · intro a ha
    filter_upwards [worstRecipeLength_critical_little_o 1 (by norm_num),
      worstRecipeLength_smaller_power (g:=0) (by norm_num) (by linarith [criticalPolynomialExponent_gt_two]) 1 (by norm_num),
      eventually_gt_atTop (0:Nat)] with n upper lower hn
    simp only [one_mul] at upper
    simp only [one_mul,Real.rpow_zero] at lower
    have wp : (0:ℝ)<worstRecipeLength n := by linarith
    have np : 0<(n+1:ℝ) := by positivity
    have logp : 0<Real.log (n+1:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n+1 by omega))
    have logs := Real.log_le_log wp upper
    rw [Real.log_rpow np] at logs
    have bound : Real.log (worstRecipeLength n)/Real.log (n+1:ℝ)≤criticalPolynomialExponent := (div_le_iff₀ logp).mpr logs
    exact bound.trans_lt ha

end
end WAVLTree
