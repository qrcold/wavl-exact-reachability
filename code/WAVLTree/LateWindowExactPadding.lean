import WAVLTree.LateWindowLogLower

namespace WAVLTree
noncomputable section
open Filter Topology

def lateWindowCore (k : Nat) : Tree := lateWindowFamily (2*k)
def lateWindowPaddingMultiplier : Nat := 16+⌈8*lateWindowFamilyConstant⌉₊
def lateWindowBudget (k : Nat) : Nat := lateWindowPaddingMultiplier*2^k

theorem lateWindowPaddingMultiplier_properties :
    16≤lateWindowPaddingMultiplier ∧ 8*lateWindowFamilyConstant≤(lateWindowPaddingMultiplier:ℝ) := by
  have bound := Nat.le_ceil (8*lateWindowFamilyConstant)
  unfold lateWindowPaddingMultiplier
  constructor
  · omega
  · push_cast
    linarith only [bound]

theorem lateWindowBudget_positive (k : Nat) : 0<lateWindowBudget k := by
  have P := lateWindowPaddingMultiplier_properties.1
  unfold lateWindowBudget
  positivity

theorem lateWindowBudget_succ (k : Nat) : lateWindowBudget (k+1)=2*lateWindowBudget k := by
  unfold lateWindowBudget
  rw [pow_succ]
  ring

theorem lateWindowBudget_growth (k : Nat) : lateWindowBudget k<lateWindowBudget (k+1) := by
  rw [lateWindowBudget_succ]
  have positive := lateWindowBudget_positive k
  omega

theorem lateWindowCore_size_upper (k : Nat) (large : 512≤k) :
    (size (lateWindowCore k)+1:ℝ)≤lateWindowFamilyConstant*(2:ℝ)^k := by
  have bound := lateWindowFamily_size_upper (2*k) (by omega)
  rwa [pow_mul,Real.sq_sqrt (by norm_num)] at bound

theorem lateWindowCore_size_lower (k : Nat) (positive : 0<k) :
    2*(2:ℝ)^k≤(size (lateWindowCore k)+1:ℝ) := by
  have bound := lateWindowFamily_size_lower (2*k) (by omega)
  rwa [pow_mul,Real.sq_sqrt (by norm_num)] at bound

theorem lateWindowBudget_core (k : Nat) (large : 512≤k) :
    8*(size (lateWindowCore k)+1)≤lateWindowBudget k := by
  have core := lateWindowCore_size_upper k large
  have paid := mul_le_mul_of_nonneg_right lateWindowPaddingMultiplier_properties.2
    (show 0≤(2:ℝ)^k by positivity)
  have realBound : (8*(size (lateWindowCore k)+1):ℝ)≤(lateWindowBudget k:ℝ) := by
    unfold lateWindowBudget
    push_cast
    nlinarith only [core,paid]
  exact_mod_cast realBound

theorem lateWindowBudget_size (k : Nat) (positive : 0<k) :
    (lateWindowBudget k:ℝ)≤(lateWindowPaddingMultiplier:ℝ)*(size (lateWindowCore k)+1:ℝ) := by
  have core := lateWindowCore_size_lower k positive
  have Pp : 0≤(lateWindowPaddingMultiplier:ℝ) := by positivity
  have paid := mul_le_mul_of_nonneg_left core Pp
  have remainder : 0≤(lateWindowPaddingMultiplier:ℝ)*(2:ℝ)^k := by positivity
  unfold lateWindowBudget
  push_cast
  nlinarith only [paid,remainder]

theorem lateWindow_exact_padding (k slots : Nat) (large : lateWindowPaddingMultiplier+512≤k)
    (lo : lateWindowBudget k≤slots) (hi : slots<lateWindowBudget (k+1)) :
    ∃ t,WAVL t ∧ size t+1=slots ∧ recipeLength (lateWindowCore k)≤recipeLength t := by
  have P := lateWindowPaddingMultiplier_properties.1
  have core := lateWindowBudget_core k (by omega)
  have height : level (lateWindowCore k)=2*k+2 := rfl
  have pLarge : lateWindowPaddingMultiplier≤2^k := by
    have exponential := Nat.lt_two_pow_self (n:=k)
    exact ((Nat.le_add_right lateWindowPaddingMultiplier 512).trans large).trans exponential.le
  have capacity : lateWindowBudget (k+1)≤2^(2*k+1) := by
    have paid := Nat.mul_le_mul_right (2*2^k) pLarge
    have identity : 2^(2*k+1)=2*(2^k)^2 := by
      rw [show 2*k+1=k+k+1 by omega,pow_add,pow_add]
      norm_num
      <;> ring
    rw [lateWindowBudget_succ,lateWindowBudget,identity]
    nlinarith only [paid]
  have minimum : 2^((level (lateWindowCore k)-1)/2+1)=2*2^k := by
    rw [height,show (2*k+2-1)/2+1=k+1 by omega,pow_succ]
    ring
  have budget16 : 16*2^k≤lateWindowBudget k := by
    exact Nat.mul_le_mul_right (2^k) P
  have lower : 2^((level (lateWindowCore k)-1)/2+1)≤slots-(size (lateWindowCore k)+1) := by
    rw [minimum]
    omega
  have upper : slots-(size (lateWindowCore k)+1)≤2^(level (lateWindowCore k)-1) := by
    rw [height,show 2*k+2-1=2*k+1 by omega]
    omega
  exact pad_recipe_core (lateWindowFamily_wavl (2*k) (by omega)).1 (by rw [lateWindowFamily_level]; omega) slots lower upper

/-- Every sufficiently large exact target size retains the new window
lower bound, through the old legal rank interpolation and old recipe. -/
theorem lateWindow_exact_size_log_lower :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n → ∃ t,WAVL t ∧ size t=n ∧
      c*(n+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (n+1:ℝ))^lateWindowLogExponent*(recipeLength t:ℝ) := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 lateWindowFamily_log_lower
  let start := max D (lateWindowPaddingMultiplier+512)
  let M : ℝ := 2*(lateWindowPaddingMultiplier:ℝ)
  have P := lateWindowPaddingMultiplier_properties.1
  have Mp : 0<M := by dsimp [M]; positivity
  have powerPos := Real.rpow_pos_of_pos Mp criticalPolynomialExponent
  refine ⟨lateWindowLogCoefficient/M^criticalPolynomialExponent,
    div_pos lateWindowLogCoefficient_positive powerPos,lateWindowBudget start,?_⟩
  intro n hn
  obtain ⟨k,ks,lo,hi⟩ := increasing_budget_band lateWindowBudget lateWindowBudget_positive
    lateWindowBudget_growth start (n+1) (by omega)
  have kpadding : lateWindowPaddingMultiplier+512≤k := (Nat.le_max_right _ _).trans ks
  have kD : D≤k := (Nat.le_max_left _ _).trans ks
  obtain ⟨t,valid,sizeEq,retained⟩ := lateWindow_exact_padding k (n+1) kpadding lo hi
  have localLower := hD (2*k) (by omega)
  change lateWindowLogCoefficient*(size (lateWindowCore k)+1:ℝ)^criticalPolynomialExponent≤
    (1+Real.log (size (lateWindowCore k)+1:ℝ))^lateWindowLogExponent*(recipeLength (lateWindowCore k):ℝ) at localLower
  have core := lateWindowBudget_core k (by omega)
  have budget := lateWindowBudget_size k (by omega)
  have coreFitsR : (size (lateWindowCore k)+1:ℝ)≤n+1 := by exact_mod_cast (show size (lateWindowCore k)+1≤n+1 by omega)
  have band : (n+1:ℝ)≤M*(size (lateWindowCore k)+1:ℝ) := by
    have natural : n+1≤2*lateWindowBudget k := by rw [lateWindowBudget_succ] at hi; omega
    have realBound : (n+1:ℝ)≤2*(lateWindowBudget k:ℝ) := by exact_mod_cast natural
    dsimp [M]
    nlinarith only [realBound,budget]
  have gp : 0≤criticalPolynomialExponent := by linarith [criticalPolynomialExponent_gt_two]
  have raised := Real.rpow_le_rpow (by positivity : 0≤(n+1:ℝ)) band gp
  rw [Real.mul_rpow Mp.le (by positivity)] at raised
  have divided := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left raised lateWindowLogCoefficient_positive.le) powerPos.le
  have cancellation : lateWindowLogCoefficient*(M^criticalPolynomialExponent*
      (size (lateWindowCore k)+1:ℝ)^criticalPolynomialExponent)/M^criticalPolynomialExponent=
      lateWindowLogCoefficient*(size (lateWindowCore k)+1:ℝ)^criticalPolynomialExponent := by field_simp
  rw [cancellation] at divided
  have logCore : 0≤Real.log (size (lateWindowCore k)+1:ℝ) := Real.log_nonneg (by norm_cast; omega)
  have logBand := Real.log_le_log (by positivity : 0<(size (lateWindowCore k)+1:ℝ)) coreFitsR
  have kp : 0≤lateWindowLogExponent := by linarith [lateWindowLogExponent_bounds.1]
  have logPower := Real.rpow_le_rpow (by linarith : 0≤1+Real.log (size (lateWindowCore k)+1:ℝ))
    (show 1+Real.log (size (lateWindowCore k)+1:ℝ)≤1+Real.log (n+1:ℝ) by linarith only [logBand]) kp
  have retainedR : (recipeLength (lateWindowCore k):ℝ)≤recipeLength t := by exact_mod_cast retained
  have transferred := mul_le_mul logPower retainedR (by positivity : 0≤(recipeLength (lateWindowCore k):ℝ))
    (Real.rpow_nonneg (by linarith only [logCore,logBand] : 0≤1+Real.log (n+1:ℝ)) _)
  refine ⟨t,valid,by omega,?_⟩
  rw [div_mul_eq_mul_div]
  exact divided.trans (localLower.trans transferred)

theorem lateWindow_exact_size_actual_log_lower :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      ∃ t ops ev base costs states,WAVL t ∧ size t=n ∧
        LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
        c*(n+1:ℝ)^criticalPolynomialExponent≤(1+Real.log (n+1:ℝ))^lateWindowLogExponent*(ops.length:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := lateWindow_exact_size_log_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,sz,lower⟩ := hN n hn
  obtain ⟨ops,ev,base,costs,states,hcon,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨t,ops,ev,base,costs,states,valid,sz,hcon,hw,by rwa [he]⟩

theorem worstRecipeLength_late_window_log_lower :
    ∃ c : ℝ,0<c ∧ ∀ᶠ n : Nat in atTop,
      c*(n+1:ℝ)^criticalPolynomialExponent≤
        (1+Real.log (n+1:ℝ))^lateWindowLogExponent*(worstRecipeLength n:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := lateWindow_exact_size_log_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨t,valid,sz,lower⟩ := hN n hn
  have maximal := recipeLength_le_worst valid
  rw [sz] at maximal
  have mr : (recipeLength t:ℝ)≤worstRecipeLength n := by exact_mod_cast maximal
  have wp : 0≤1+Real.log (n+1:ℝ) := by
    have h:=Real.log_nonneg (show (1:ℝ)≤n+1 by norm_cast; omega)
    linarith only [h]
  exact lower.trans (mul_le_mul_of_nonneg_left mr (Real.rpow_nonneg wp _))

end
end WAVLTree
