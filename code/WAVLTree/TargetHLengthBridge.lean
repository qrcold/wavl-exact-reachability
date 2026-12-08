import WAVLTree.DensityHCounters

namespace WAVLTree

def TargetLengthH : Prop := ∃ C : Nat, 0<C ∧ ∀ (j : Nat) (t : Tree),
  WAVL t → size t+1 ≤ 3^j →
    2^j*recipeLength t ≤ C*shiftBudget (2*balancedDepth j)

theorem budget_linear_cost (j n : Nat) (hn : n ≤ 3^j) :
    2^j*n ≤ shiftBudget (2*balancedDepth j) := by
  let d := balancedDepth j
  have dp : 1 ≤ d := by dsimp [d, balancedDepth]; omega
  have low := (balancedDepth_bounds j).1
  have twice : 2^d = 2*2^(d-1) := by
    rw [show d = (d-1)+1 by omega, Nat.pow_succ]; exact Nat.mul_comm _ _
  change 2*3^j ≤ 2^d at low
  rw [twice] at low
  have powBound : 3^j ≤ 2^(d-1) := by omega
  have product := Nat.mul_le_mul powBound powBound
  have pe : 2^(d-1)*2^(d-1) = 2^(2*(d-1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [pe] at product
  have budget := shiftBudget_pow_lower (2*(d-1))
  have mono := shiftBudget_mono (show 2*(d-1)+1 ≤ 2*d by omega)
  have first := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) j) hn
  exact Nat.le_trans first (Nat.le_trans product (Nat.le_trans budget mono))

theorem targetH_energy_implies_length (h : TargetBudgetH) : TargetLengthH := by
  obtain ⟨C, pos, cap⟩ := h
  refine ⟨1+4*C, by omega, ?_⟩
  intro j t ht hn
  have e := cap j t ht.1 hn
  have l := Nat.mul_le_mul_left (2^j) (recipeLength_baseEnergy_bound ht.1)
  have linear := budget_linear_cost j (size t) (by omega)
  grind only

theorem balancedDepth_step_bound (j : Nat) :
    balancedDepth (j+1) ≤ balancedDepth j+2 := by
  let d := balancedDepth j
  let e := balancedDepth (j+1)
  have lo := (balancedDepth_bounds j).1
  have hi := (balancedDepth_bounds (j+1)).2
  change 2*3^j ≤ 2^d at lo
  change 2^e ≤ 4*3^(j+1) at hi
  rw [Nat.pow_succ] at hi
  have pos : 0<2^d := Nat.pow_pos (by decide)
  by_cases h : e ≤ d+2
  · exact h
  · have next := Nat.pow_le_pow_right (by decide : 0<2) (show d+3 ≤ e by omega)
    rw [Nat.pow_add] at next
    simp only [Nat.reducePow] at next
    omega

theorem shiftBudget_step_upper (h : Nat) (hp : 0<h) :
    shiftBudget (h+1) ≤ 3*shiftBudget h := by
  cases h with
  | zero => omega
  | succ h =>
      have mono := shiftBudget_step h
      rw [shiftBudget]; omega

theorem shiftBudget_growth_upper (h k : Nat) (hp : 0<h) :
    shiftBudget (h+k) ≤ 3^k*shiftBudget h := by
  induction k with
  | zero => simp
  | succ k ih =>
      have step := shiftBudget_step_upper (h+k) (by omega)
      have scaled := Nat.mul_le_mul_left 3 ih
      rw [show h+(k+1) = (h+k)+1 by omega, Nat.pow_succ]
      grind only

theorem targetH_length_implies_energy (h : TargetLengthH) : TargetBudgetH := by
  obtain ⟨C, pos, cap⟩ := h
  refine ⟨81*C, by omega, ?_⟩
  intro j t ht hn
  by_cases nil : t = .nil
  · subst t; simp [baseEnergy, structuralBase, shiftEnergy_nil]
  · let u := orderedCopy t none none
    have shape : RankShape t u := orderedCopy_shape ..
    have hu : WAVL u := ⟨shape.rankWAVL ht, orderedCopy_ordered _ (by intro a z ha; cases ha)⟩
    have nonnil : u ≠ .nil := by
      intro nu
      have lev := shape.level_eq
      rw [nu] at lev
      exact nil (level_zero_nil lev)
    obtain ⟨v, hv, sz, energy⟩ := baseEnergy_exposed_by_length hu nonnil
    have nv : size v+1 ≤ 3^(j+1) := by
      have sizes := shape.size_eq
      rw [Nat.pow_succ]; omega
    have upper := cap (j+1) v hv nv
    have en : baseEnergy t ≤ recipeLength v := by rw [shape.baseEnergy_eq]; exact energy
    have ee := Nat.mul_le_mul_left (2^(j+1)) en
    have depths := balancedDepth_step_bound j
    have mono := shiftBudget_mono (show 2*balancedDepth (j+1) ≤ 2*balancedDepth j+4 by omega)
    have growth := shiftBudget_growth_upper (2*balancedDepth j) 4
      (by unfold balancedDepth; omega)
    have final := Nat.mul_le_mul_left C (Nat.le_trans mono growth)
    simp only [Nat.reducePow] at final
    rw [Nat.pow_succ] at upper ee
    grind only

/-- This equivalence pays the factor-two target-size change in the old
energy exposure theorem; no same-target lower bound is assumed. -/
theorem targetH_energy_iff_length : TargetBudgetH ↔ TargetLengthH :=
  ⟨targetH_energy_implies_length, targetH_length_implies_energy⟩

theorem targetH_actual_program_upper (h : TargetBudgetH) {t base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (ht : WAVL t) (hc : LeftLiftConstruction t ops ev base costs) :
    ∃ C : Nat, 0<C ∧ ∀ j, size t+1 ≤ 3^j →
      2^j*ops.length ≤ C*shiftBudget (2*balancedDepth j) := by
  obtain ⟨C, pos, cap⟩ := targetH_energy_implies_length h
  exact ⟨C,pos,by intro j hn; rw [hc.exact_length]; exact cap j t ht hn⟩

end WAVLTree
