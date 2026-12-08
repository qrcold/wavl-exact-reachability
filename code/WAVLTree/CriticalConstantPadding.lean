import WAVLTree.CriticalDepthLower

namespace WAVLTree
noncomputable section
open Filter Topology

/-- Any sufficiently large fixed multiplier works. This ceiling is only a
padding constant; it is not a searched exponent certificate. -/
def criticalPaddingMultiplier : Nat := 16+⌈8*criticalFamilyConstant⌉₊
def criticalDenseBudget (k : Nat) : Nat :=
  criticalPaddingMultiplier*2^(criticalBallotLevel (2*k)/2+1)

theorem criticalPaddingMultiplier_properties :
    16≤criticalPaddingMultiplier ∧ 8*criticalFamilyConstant≤(criticalPaddingMultiplier:ℝ) := by
  have h := Nat.le_ceil (8*criticalFamilyConstant)
  unfold criticalPaddingMultiplier
  constructor
  · omega
  · push_cast
    linarith

theorem criticalDenseBudget_pos (k : Nat) : 0<criticalDenseBudget k := by
  have := criticalPaddingMultiplier_properties.1
  unfold criticalDenseBudget
  positivity

theorem criticalDenseBudget_growth (k : Nat) :
    criticalDenseBudget k<criticalDenseBudget (k+1) ∧
      criticalDenseBudget (k+1)≤4*criticalDenseBudget k := by
  have ep1 := criticalEndpoint_succ (2*k)
  have ep2 := criticalEndpoint_succ (2*k+1)
  have idx : 2*(k+1)=2*k+1+1 := by omega
  rw [←idx] at ep2
  have low : (criticalBallotLevel (2*k)/2+1)+1≤criticalBallotLevel (2*(k+1))/2+1 := by
    unfold criticalBallotLevel
    omega
  have high : criticalBallotLevel (2*(k+1))/2+1≤(criticalBallotLevel (2*k)/2+1)+2 := by
    unfold criticalBallotLevel
    omega
  have pl := Nat.pow_le_pow_right (by decide : 0<2) low
  have ph := Nat.pow_le_pow_right (by decide : 0<2) high
  rw [Nat.pow_succ 2 (criticalBallotLevel (2*k)/2+1)] at pl
  rw [Nat.pow_add 2 (criticalBallotLevel (2*k)/2+1) 2] at ph
  norm_num only [Nat.reducePow] at ph
  have Kp : 0<criticalPaddingMultiplier := by have := criticalPaddingMultiplier_properties.1; omega
  have pp : 0<2^(criticalBallotLevel (2*k)/2+1) := by positivity
  unfold criticalDenseBudget
  constructor <;> nlinarith

theorem criticalDenseBudget_core (k : Nat) :
    8*(size (criticalBallotStress (2*k))+1)≤criticalDenseBudget k := by
  have bound := criticalBallotStress_constant_density (2*k)
  change (size (criticalBallotStress (2*k))+1:ℝ)≤criticalFamilyConstant*(Real.sqrt 2)^(criticalBallotLevel (2*k)) at bound
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel (2*k))).1
  have Cpos : 0≤criticalFamilyConstant := by linarith [criticalFamilyConstant_gt_one]
  have multiplier := criticalPaddingMultiplier_properties.2
  have a := mul_le_mul_of_nonneg_left bracket Cpos
  have b := mul_le_mul_of_nonneg_right multiplier (by positivity : 0≤(2:ℝ)^(criticalBallotLevel (2*k)/2+1))
  have total : (8*(size (criticalBallotStress (2*k))+1):ℝ)≤(criticalDenseBudget k:ℝ) := by
    unfold criticalDenseBudget
    push_cast
    nlinarith
  exact_mod_cast total

theorem criticalDenseBudget_size (k : Nat) (hk : 0<k) :
    (criticalDenseBudget k:ℝ)≤(criticalPaddingMultiplier:ℝ)*(size (criticalBallotStress (2*k))+1:ℝ) := by
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel (2*k))).2
  have valid := (criticalBallotStress_wavl (2*k) (by omega)).1
  have lower := rankWAVL_sqrt_slots valid
  rw [criticalBallotStress_level,pow_add,Real.sq_sqrt (by norm_num)] at lower
  have scaled := mul_le_mul_of_nonneg_left (bracket.trans (by nlinarith :
      2*(Real.sqrt 2)^(criticalBallotLevel (2*k))≤(size (criticalBallotStress (2*k))+1:ℝ)))
    (show (0:ℝ)≤criticalPaddingMultiplier by positivity)
  simpa only [criticalDenseBudget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using scaled

theorem criticalDenseBudget_capacity (k : Nat) (hk : criticalPaddingMultiplier+2≤k) :
    criticalDenseBudget (k+1)≤2^(criticalBallotLevel (2*k)+1) := by
  have growth := (criticalDenseBudget_growth k).2
  have poly : 4*criticalPaddingMultiplier≤2^k := by
    have self : criticalPaddingMultiplier<2^criticalPaddingMultiplier := Nat.lt_two_pow_self
    have monotone := Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [Nat.pow_add 2 criticalPaddingMultiplier 2] at monotone
    norm_num only [Nat.reducePow] at monotone
    nlinarith
  have hlevel : 2*k≤criticalBallotLevel (2*k) := by unfold criticalBallotLevel; omega
  have compare := Nat.pow_le_pow_right (by decide : 0<2)
    (show k≤criticalBallotLevel (2*k)-criticalBallotLevel (2*k)/2 by omega)
  have coeff := poly.trans compare
  have scaled := Nat.mul_le_mul_right (2^(criticalBallotLevel (2*k)/2+1)) coeff
  rw [←Nat.pow_add,show criticalBallotLevel (2*k)-criticalBallotLevel (2*k)/2+
    (criticalBallotLevel (2*k)/2+1)=criticalBallotLevel (2*k)+1 by omega] at scaled
  unfold criticalDenseBudget at growth ⊢
  nlinarith

theorem critical_dense_exact_padding (k slots : Nat) (hk : criticalPaddingMultiplier+2≤k)
    (lo : criticalDenseBudget k≤slots) (hi : slots<criticalDenseBudget (k+1)) :
    ∃ t, WAVL t ∧ size t+1=slots ∧ recipeLength (criticalBallotStress (2*k))≤recipeLength t := by
  have kp := criticalPaddingMultiplier_properties.1
  have core := criticalDenseBudget_core k
  have cap := criticalDenseBudget_capacity k hk
  have heightEq := criticalBallotStress_level (2*k)
  have minPower : 2^((level (criticalBallotStress (2*k))-1)/2+1)≤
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
  have lower : 2^((level (criticalBallotStress (2*k))-1)/2+1)≤slots-(size (criticalBallotStress (2*k))+1) := by omega
  have upper : slots-(size (criticalBallotStress (2*k))+1)≤2^(level (criticalBallotStress (2*k))-1) := by
    rw [heightEq,show criticalBallotLevel (2*k)+2-1=criticalBallotLevel (2*k)+1 by omega]
    omega
  exact pad_recipe_core (criticalBallotStress_wavl (2*k) (by omega)).1
    (by rw [heightEq]; omega) slots lower upper

end
end WAVLTree
