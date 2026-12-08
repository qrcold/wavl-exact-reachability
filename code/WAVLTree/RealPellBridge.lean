import WAVLTree.DensityHCounters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WAVLTree
noncomputable section

def pellRoot : ℝ := 1 + Real.sqrt 2

theorem pellRoot_pos : 0 < pellRoot := by
  have := Real.sqrt_nonneg (2 : ℝ)
  unfold pellRoot; positivity

theorem pellRoot_gt_two : 2 < pellRoot := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg (2 : ℝ)
  unfold pellRoot; nlinarith

theorem pellRoot_lt_three : pellRoot < 3 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have nn := Real.sqrt_nonneg (2 : ℝ)
  unfold pellRoot; nlinarith

theorem pellRoot_square : pellRoot^2 = 2*pellRoot+1 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold pellRoot; nlinarith

theorem pellRoot_pow_step (h : Nat) :
    pellRoot^(h+2) = 2*pellRoot^(h+1)+pellRoot^h := by
  rw [pow_add, pellRoot_square, pow_succ]
  ring

/-- The lower comparison has no asymptotic or rank-dependent constant. -/
theorem shiftBudget_real_lower (h : Nat) : pellRoot^h ≤ (shiftBudget (h+1) : ℝ) := by
  induction h using Nat.twoStepInduction with
  | zero => norm_num [shiftBudget]
  | one => norm_num [shiftBudget]; linarith [pellRoot_lt_three]
  | more h ih iz =>
      rw [pellRoot_pow_step]
      have sum := add_le_add (mul_le_mul_of_nonneg_left iz (by norm_num : (0 : ℝ)≤2)) ih
      simpa only [shiftBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using sum

theorem shiftBudget_real_upper (h : Nat) : (shiftBudget (h+1) : ℝ) ≤ 2*pellRoot^h := by
  induction h using Nat.twoStepInduction with
  | zero => norm_num [shiftBudget]
  | one => norm_num [shiftBudget]; linarith [pellRoot_gt_two]
  | more h ih iz =>
      have sum := add_le_add (mul_le_mul_of_nonneg_left iz (by norm_num : (0 : ℝ)≤2)) ih
      rw [pellRoot_pow_step]
      simpa only [shiftBudget, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        mul_add, mul_assoc, mul_left_comm] using sum

theorem pellRoot_le_budget {h : Nat} (hh : 0<h) :
    pellRoot^h ≤ pellRoot*(shiftBudget h : ℝ) := by
  cases h with
  | zero => omega
  | succ h =>
      have bound := mul_le_mul_of_nonneg_left (shiftBudget_real_lower h) pellRoot_pos.le
      simpa only [pow_succ, mul_comm] using bound

def densityExponent : ℝ := Real.log 2 / Real.log 3
def densityRankFactor : ℝ := pellRoot / (2 : ℝ)^densityExponent

/-- The original real H, including its uniform constant and rank factor. -/
def RealDensityH : Prop := ∃ C : ℝ, 0<C ∧ ∀ t : Tree, RankWAVL t →
  (baseEnergy t : ℝ) ≤ C*(size t+1 : ℝ)^densityExponent * densityRankFactor^level t

theorem densityExponent_pos : 0<densityExponent := by
  unfold densityExponent
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem three_rpow_densityExponent : (3 : ℝ)^densityExponent = 2 := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  unfold densityExponent
  have nz : Real.log (3 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have prod : Real.log (3 : ℝ)*(Real.log 2/Real.log 3) = Real.log 2 := by field_simp
  rw [prod, Real.exp_log (by norm_num : (0 : ℝ)<2)]

theorem density_power_conversion (j : Nat) :
    ((3 : ℝ)^j)^densityExponent = (2 : ℝ)^j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ)≤3),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ)≤3),
    three_rpow_densityExponent, Real.rpow_natCast]

theorem realH_implies_DensityH (h : RealDensityH) : DensityH := by
  have rootPositive := pellRoot_pos
  obtain ⟨C, cp, cap⟩ := h
  obtain ⟨K, hk⟩ := exists_nat_gt (C*(2 : ℝ)^densityExponent*pellRoot)
  have coeffPos : 0<C*(2 : ℝ)^densityExponent*pellRoot := by
    exact mul_pos (mul_pos cp (Real.rpow_pos_of_pos (by norm_num) _)) pellRoot_pos
  refine ⟨K,by exact_mod_cast (lt_trans coeffPos hk),?_⟩
  intro j t ht budget
  by_cases hz : level t = 0
  · have nil := level_zero_nil hz
    subst t
    simp [baseEnergy, structuralBase, shiftEnergy, downLength, upLength, size, truncate]
  have hp : 0<level t := by omega
  have budgetR : (3 : ℝ)^j*(size t+1 : ℝ) ≤ 2*(2 : ℝ)^level t := by exact_mod_cast budget
  have density := Real.rpow_le_rpow (by positivity : (0 : ℝ)≤(3 : ℝ)^j*(size t+1 : ℝ))
    budgetR densityExponent_pos.le
  rw [Real.mul_rpow (by positivity) (by positivity), density_power_conversion,
    Real.mul_rpow (by norm_num) (by positivity)] at density
  have two : (((2 : ℝ)^level t)^densityExponent) = ((2 : ℝ)^densityExponent)^level t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ)≤2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ)≤2), Real.rpow_natCast]
  rw [two] at density
  have old := mul_le_mul_of_nonneg_left (cap t ht) (by positivity : (0 : ℝ)≤(2 : ℝ)^j)
  have factorPos : 0<((2 : ℝ)^densityExponent)^level t := by positivity
  have normalized : (2 : ℝ)^j*(baseEnergy t : ℝ) ≤ C*(2 : ℝ)^densityExponent*pellRoot^level t := by
    unfold densityRankFactor at old
    rw [div_pow] at old
    apply (mul_le_mul_iff_left₀ factorPos).mp
    calc
      _ ≤ ((2 : ℝ)^j*(C*(size t+1 : ℝ)^densityExponent*
        (pellRoot^level t/((2 : ℝ)^densityExponent)^level t)))*
        ((2 : ℝ)^densityExponent)^level t := mul_le_mul_of_nonneg_right old factorPos.le
      _ = C*pellRoot^level t*((2 : ℝ)^j*(size t+1 : ℝ)^densityExponent) := by
        field_simp
      _ ≤ C*pellRoot^level t*((2 : ℝ)^densityExponent*((2 : ℝ)^densityExponent)^level t) :=
        mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have pb := mul_le_mul_of_nonneg_left (pellRoot_le_budget hp)
    (by positivity : (0 : ℝ)≤C*(2 : ℝ)^densityExponent)
  have kb := mul_le_mul_of_nonneg_right hk.le (by positivity : (0 : ℝ)≤(shiftBudget (level t) : ℝ))
  have result : (2 : ℝ)^j*(baseEnergy t : ℝ) ≤ (K : ℝ)*(shiftBudget (level t) : ℝ) := by
    nlinarith [normalized, pb, kb]
  exact_mod_cast result

/-- Direct denial of the report's real H, not a denial of an integer proxy. -/
theorem not_realDensityH : ¬ RealDensityH :=
  fun h => not_DensityH (realH_implies_DensityH h)

end
end WAVLTree
