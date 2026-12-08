import WAVLTree.SkewPellGrowth
import WAVLTree.RationalLengthResults

namespace WAVLTree

/-- Integer rank-density formulation of the report's H. Allowing the
factor 2 in the density budget only changes a universal constant. -/
def DensityH : Prop := ∃ C : Nat, 0<C ∧ ∀ (j : Nat) (t : Tree),
  RankWAVL t → 3^j*(size t+1) ≤ 2*2^level t →
    2^j*baseEnergy t ≤ C*shiftBudget (level t)

/-- The report's H_N, with exactly its target-size and depth conventions. -/
def TargetBudgetH : Prop := ∃ C : Nat, 0<C ∧ ∀ (j : Nat) (t : Tree),
  RankWAVL t → size t+1 ≤ 3^j →
    2^j*baseEnergy t ≤ C*shiftBudget (2*balancedDepth j)

def densityStressTarget (m : Nat) : Tree :=
  skewThreshold (11*m) (22*m) 0 (11*m) none none

theorem densityStress_wavl (m : Nat) : WAVL (densityStressTarget m) := by
  refine ⟨skewThreshold_rank .., skewThreshold_ordered _ _ _ _ ?_⟩
  intro a z ha; cases ha

theorem densityStress_level (m : Nat) : level (densityStressTarget m) = 66*m+1 := by
  rw [densityStressTarget, skewThreshold_level]; omega

theorem densityStress_density (m : Nat) :
    3^(4*m)*(size (densityStressTarget m)+1) ≤ 2*2^level (densityStressTarget m) := by
  let r := 11*m
  let k := 22*m
  let b := 11*m
  have bound := skewThreshold_slots_upper r k 0 b none none
  simp only [Nat.zero_add] at bound
  have small : 3^(4*m) ≤ 2^k := by
    have h := Nat.pow_le_pow_left (by decide : 81 ≤ 4194304) m
    simpa only [k, Nat.pow_mul, Nat.reducePow] using h
  have other : 3^(4*m)*2^r ≤ 3^r := by
    have h := Nat.pow_le_pow_left (by decide : 165888 ≤ 177147) m
    change 3^(4*m)*2^(11*m) ≤ 3^(11*m)
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact h
  have prod : 4^(k+r) = 2^k*2^k*2^r*2^r := by
    rw [Nat.pow_add, show 4^k = 2^k*2^k from (Nat.mul_pow 2 2 k),
      show 4^r = 2^r*2^r from (Nat.mul_pow 2 2 r)]; ac_rfl
  have full : 2^(2*k+b+1+r) = 2^k*2^k*2^(b+1)*2^r := by
    rw [show 2*k+b+1+r = k+k+(b+1)+r by omega,
      Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have partialPow : 2^(k+b+r+1) = 2^k*2^(b+1)*2^r := by
    rw [show k+b+r+1 = k+(b+1)+r by omega, Nat.pow_add, Nat.pow_add]
  have a := Nat.mul_le_mul_right (3^r*2^(k+b+r+1)) small
  have z := Nat.mul_le_mul_right (2^k*2^k*2^(b+1)*2^r) other
  have scaled := Nat.mul_le_mul_left (3^(4*m)) bound
  rw [partialPow] at a scaled
  rw [prod] at scaled
  have total : 3^r*(3^(4*m)*(size (densityStressTarget m)+1)) ≤
      3^r*(2*2^(2*k+b+1+r)) := by
    change _ ≤ 3^r*(2*2^(2*k+b+1+r))
    rw [full]
    change 3^r*(3^(4*m)*(size (skewThreshold r k 0 b none none)+1)) ≤ _
    clear bound
    grind only
  have ans := Nat.le_of_mul_le_mul_left total (Nat.pow_pos (by decide : 0<3))
  simpa only [densityStressTarget, skewThreshold_level, r, k, b] using ans

theorem densityStress_energy_gain (m : Nat) :
    6^m*shiftBudget (level (densityStressTarget m)) ≤
      5^m*2^(4*m)*baseEnergy (densityStressTarget m) := by
  have credit := skewThreshold_energy_credit (11*m) (22*m) 0 (11*m) 0 none none (by omega)
  simp only [Nat.zero_add, Nat.sub_zero] at credit
  have cutIndex : 2*(22*m)+11*m+1-11*m = 44*m+1 := by omega
  rw [cutIndex, targetEnergyProfile_base] at credit
  have iter := skewPell_iterated_gain m (44*m+1)
  rw [show 44*m+1+22*m = 66*m+1 by omega, ← densityStress_level] at iter
  have scaled := Nat.mul_le_mul_left (80^m) credit
  have a : 80^m = 5^m*2^(4*m) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  have z : 12288^m = 6^m*2^(11*m) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  rw [a] at scaled
  rw [z, a] at iter
  have joined := Nat.le_trans iter scaled
  have result : 2^(11*m)*(6^m*shiftBudget (level (densityStressTarget m))) ≤
      2^(11*m)*(5^m*2^(4*m)*baseEnergy (densityStressTarget m)) := by
    simpa only [densityStressTarget, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using joined
  exact Nat.le_of_mul_le_mul_left result (Nat.pow_pos (by decide : 0<2))

theorem six_five_power_linear (m : Nat) : 5^m*(m+5) ≤ 5*6^m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have a := Nat.mul_le_mul_left 6 ih
      rw [Nat.pow_succ, Nat.pow_succ]
      grind only

theorem densityStress_violates_at (m C : Nat) (hm : 5*(C+1) ≤ m) :
    C*shiftBudget (level (densityStressTarget m)) <
      2^(4*m)*baseEnergy (densityStressTarget m) := by
  have growth := six_five_power_linear m
  have positive : 0<shiftBudget (level (densityStressTarget m)) := by
    rw [densityStress_level]
    have bound := shiftBudget_pow_lower (66*m)
    have pos := Nat.pow_pos (n := 66*m) (by decide : 0<2)
    omega
  have gain := densityStress_energy_gain m
  have scaled := Nat.mul_le_mul_right (shiftBudget (level (densityStressTarget m))) growth
  have paid : 5*6^m*shiftBudget (level (densityStressTarget m)) ≤
      5*(5^m*2^(4*m)*baseEnergy (densityStressTarget m)) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 5 gain
  have joined := Nat.le_trans scaled paid
  have mp : 0<5^m := Nat.pow_pos (by decide)
  have cancel : (m+5)*shiftBudget (level (densityStressTarget m)) ≤
      5*(2^(4*m)*baseEnergy (densityStressTarget m)) := by
    have factored : 5^m*((m+5)*shiftBudget (level (densityStressTarget m))) ≤
        5^m*(5*(2^(4*m)*baseEnergy (densityStressTarget m))) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using joined
    exact Nat.le_of_mul_le_mul_left factored mp
  have param := Nat.mul_le_mul_right (shiftBudget (level (densityStressTarget m))) hm
  simp only [Nat.mul_assoc, Nat.add_mul, Nat.mul_add] at param
  simp only [Nat.add_mul] at cancel
  omega

theorem densityStress_violates (C : Nat) :
    ∃ m, C*shiftBudget (level (densityStressTarget m)) <
      2^(4*m)*baseEnergy (densityStressTarget m) :=
  ⟨5*C+5, densityStress_violates_at (5*C+5) C (by omega)⟩

theorem not_DensityH : ¬ DensityH := by
  rintro ⟨C, _, h⟩
  obtain ⟨m, bad⟩ := densityStress_violates C
  have upper := h (4*m) (densityStressTarget m) (densityStress_wavl m).1
    (densityStress_density m)
  omega

theorem densityStress_sizes_unbounded (bound : Nat) :
    ∃ m, bound < size (densityStressTarget m) := by
  refine ⟨bound+1, ?_⟩
  have slots := skewThreshold_slots_lower (11*(bound+1)) (22*(bound+1)) 0
    (11*(bound+1)) none none
  have pow := Nat.pow_le_pow_right (by decide : 0<2)
    (show bound+2 ≤ 11*(bound+1)+11*(bound+1) by omega)
  have strict := Nat.lt_two_pow_self (n := bound+2)
  change 2^(11*(bound+1)+11*(bound+1)) ≤ size (densityStressTarget (bound+1))+1 at slots
  omega

/-- The counterexample energy is that of the base of the unchanged
original legal operation program, not of a freely chosen AVL tree. -/
theorem densityStress_actual_counterexample (C : Nat) :
    ∃ m ops ev base costs states,
      WAVL (densityStressTarget m) ∧
      LeftLiftConstruction (densityStressTarget m) ops ev base costs ∧
      OriginalSpaceWitness (densityStressTarget m) ops ev base costs states ∧
      3^(4*m)*(size (densityStressTarget m)+1) ≤ 2*2^level (densityStressTarget m) ∧
      C*shiftBudget (level (densityStressTarget m)) < 2^(4*m)*shiftEnergy base := by
  obtain ⟨m, bad⟩ := densityStress_violates C
  have valid := densityStress_wavl m
  obtain ⟨ops, ev, base, costs, states, hc, hw, _⟩ := wavl_exact_recipe_length valid
  have energy : shiftEnergy base = baseEnergy (densityStressTarget m) := hc.base_shape.shiftEnergy_eq.symm
  exact ⟨m,ops,ev,base,costs,states,valid,hc,hw,densityStress_density m,by rwa [energy]⟩

end WAVLTree
