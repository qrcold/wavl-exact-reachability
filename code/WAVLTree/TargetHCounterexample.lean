import WAVLTree.BiasedPellGrowth

namespace WAVLTree

set_option exponentiation.threshold 1024

def targetBudgetStress (m : Nat) : Tree := biasedThreshold (200*m) (170*m) 0 none none

theorem targetBudgetStress_wavl (m : Nat) : WAVL (targetBudgetStress m) := by
  refine ⟨biasedThreshold_rank .., biasedThreshold_ordered _ _ _ ?_⟩
  intro a z ha; cases ha

theorem targetBudgetStress_level (m : Nat) : level (targetBudgetStress m) = 740*m+1 := by
  rw [targetBudgetStress, biasedThreshold_level]; omega

set_option maxRecDepth 4096 in
theorem targetBudgetStress_slots (m : Nat) :
    size (targetBudgetStress m)+1 ≤ 4*3^(234*m) := by
  have first : 2^(370*m) ≤ 3^(234*m) := by
    have h := Nat.pow_le_pow_left (by decide : 2^370 ≤ 3^234) m
    simpa only [Nat.pow_mul] using h
  have second : 4^(170*m)*10^(200*m) ≤ 3^(400*m)*3^(234*m) := by
    have h := Nat.pow_le_pow_left (by decide : 4^170*10^200 ≤ 3^400*3^234) m
    simpa only [Nat.mul_pow, Nat.pow_mul] using h
  have bound := biasedThreshold_slots_upper (200*m) (170*m) 0 none none
  have index : 0+2*(200*m) = 400*m := by omega
  rw [index, show 170*m+200*m+1 = 370*m+1 by omega, Nat.pow_succ] at bound
  have scaled := Nat.mul_le_mul_left (3^(400*m)) first
  have total : 3^(400*m)*(size (targetBudgetStress m)+1) ≤
      3^(400*m)*(4*3^(234*m)) := by
    change 3^(400*m)*(size (biasedThreshold (200*m) (170*m) 0 none none)+1) ≤ _
    grind only
  exact Nat.le_of_mul_le_mul_left total (Nat.pow_pos (by decide : 0<3))

theorem targetBudgetStress_energy (m : Nat) :
    shiftBudget (742*m+1) ≤ 2^(229*m)*baseEnergy (targetBudgetStress m) := by
  have credit := biasedThreshold_energy_credit (200*m) (170*m) 0 0 none none
  simp only [Nat.add_zero, Nat.zero_add, targetEnergyProfile_base] at credit
  have iter := biasedPell_iterated_gain m (340*m+1)
  rw [show 340*m+1+402*m = 742*m+1 by omega] at iter
  rw [show 2*(170*m)+1 = 340*m+1 by omega,
    show 2*(200*m) = 400*m by omega] at credit
  have joined := Nat.le_trans iter credit
  have power : 2^(400*m) = 2^(171*m)*2^(229*m) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [power] at joined
  have factored : 2^(171*m)*shiftBudget (742*m+1) ≤
      2^(171*m)*(2^(229*m)*baseEnergy (targetBudgetStress m)) := by
    simpa only [targetBudgetStress, Nat.mul_assoc] using joined
  exact Nat.le_of_mul_le_mul_left factored (Nat.pow_pos (by decide : 0<2))

set_option maxRecDepth 4096 in
theorem targetBudgetStress_depth (m : Nat) :
    balancedDepth (234*m+2) ≤ 371*m+6 := by
  have power : 3^(234*m+2) ≤ 2^(371*m+4) := by
    have h := Nat.pow_le_pow_left (by decide : 3^234 ≤ 2^371) m
    have scaled := Nat.mul_le_mul h (by decide : 3^2 ≤ 2^4)
    simpa only [Nat.pow_add, Nat.pow_mul] using scaled
  have bound := (balancedDepth_bounds (234*m+2)).2
  have scaled := Nat.mul_le_mul_left 4 power
  have cap : 4*2^(371*m+4) = 2^(371*m+6) := by
    calc
      _ = 2^2*2^(371*m+4) := rfl
      _ = 2^(2+(371*m+4)) := (Nat.pow_add ..).symm
      _ = _ := by congr 1; omega
  rw [cap] at scaled
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans bound scaled)

theorem targetBudgetStress_cap (m : Nat) :
    shiftBudget (2*balancedDepth (234*m+2)) ≤ 177147*shiftBudget (742*m+1) := by
  have depth := targetBudgetStress_depth m
  have mono := shiftBudget_mono (show 2*balancedDepth (234*m+2) ≤ 742*m+1+11 by omega)
  have grow := shiftBudget_growth_upper (742*m+1) 11 (by omega)
  exact Nat.le_trans mono grow

theorem targetBudgetStress_violates_power (m C : Nat) (hm : 177147*C < 2^(5*m)) :
    C*shiftBudget (2*balancedDepth (234*m+2)) <
      2^(234*m+2)*baseEnergy (targetBudgetStress m) := by
  have pos : 0<shiftBudget (742*m+1) := by
    have p := shiftBudget_pow_lower (742*m)
    have z := Nat.pow_pos (n := 742*m) (by decide : 0<2)
    omega
  have strict := Nat.mul_lt_mul_of_pos_right hm pos
  have scaled := Nat.mul_le_mul_left (2^(5*m)) (targetBudgetStress_energy m)
  have cap := Nat.mul_le_mul_left C (targetBudgetStress_cap m)
  have eq : 2^(5*m)*(2^(229*m)*baseEnergy (targetBudgetStress m)) =
      2^(234*m)*baseEnergy (targetBudgetStress m) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  rw [eq] at scaled
  have inc := Nat.mul_le_mul_right (baseEnergy (targetBudgetStress m))
    (Nat.pow_le_pow_right (by decide : 0<2) (show 234*m ≤ 234*m+2 by omega))
  have paid : C*shiftBudget (2*balancedDepth (234*m+2)) <
      2^(5*m)*shiftBudget (742*m+1) := by
    have left : C*(177147*shiftBudget (742*m+1)) =
        (177147*C)*shiftBudget (742*m+1) := by ac_rfl
    rw [left] at cap
    exact Nat.lt_of_le_of_lt cap strict
  exact Nat.lt_of_lt_of_le paid (Nat.le_trans scaled inc)

theorem targetBudgetStress_violates_at (m C : Nat) (hm : 177147*C < m) :
    C*shiftBudget (2*balancedDepth (234*m+2)) <
      2^(234*m+2)*baseEnergy (targetBudgetStress m) := by
  apply targetBudgetStress_violates_power
  exact Nat.lt_of_lt_of_le (Nat.lt_trans hm Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤5*m))

theorem targetBudgetStress_violates (C : Nat) :
    ∃ m, C*shiftBudget (2*balancedDepth (234*m+2)) <
      2^(234*m+2)*baseEnergy (targetBudgetStress m) :=
  ⟨177147*C+1,targetBudgetStress_violates_at (177147*C+1) C (by omega)⟩

theorem not_TargetBudgetH : ¬ TargetBudgetH := by
  rintro ⟨C, _, h⟩
  obtain ⟨m,bad⟩ := targetBudgetStress_violates C
  have upper := h (234*m+2) (targetBudgetStress m) (targetBudgetStress_wavl m).1
    (by have bound := targetBudgetStress_slots m; rw [Nat.pow_add]; omega)
  omega

theorem not_TargetLengthH : ¬ TargetLengthH := by
  intro h; exact not_TargetBudgetH (targetH_length_implies_energy h)

theorem targetBudgetStress_sizes_unbounded (bound : Nat) :
    ∃ m, bound < size (targetBudgetStress m) := by
  refine ⟨bound+1, ?_⟩
  have slots := biasedThreshold_slots_lower (200*(bound+1)) (170*(bound+1)) 0 none none
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show bound+2 ≤ 200*(bound+1) by omega)
  have strict := Nat.lt_two_pow_self (n := bound+2)
  change 2^(200*(bound+1)) ≤ size (targetBudgetStress (bound+1))+1 at slots
  omega

theorem targetBudgetStress_actual_counterexample (C : Nat) :
    ∃ m ops ev base costs states,
      WAVL (targetBudgetStress m) ∧
      LeftLiftConstruction (targetBudgetStress m) ops ev base costs ∧
      OriginalSpaceWitness (targetBudgetStress m) ops ev base costs states ∧
      size (targetBudgetStress m)+1 ≤ 3^(234*m+2) ∧
      C*shiftBudget (2*balancedDepth (234*m+2)) < 2^(234*m+2)*shiftEnergy base := by
  obtain ⟨m,bad⟩ := targetBudgetStress_violates C
  have valid := targetBudgetStress_wavl m
  obtain ⟨ops, ev, base, costs, states, hc, hw, _⟩ := wavl_exact_recipe_length valid
  have energy : shiftEnergy base = baseEnergy (targetBudgetStress m) := hc.base_shape.shiftEnergy_eq.symm
  refine ⟨m,ops,ev,base,costs,states,valid,hc,hw,?_,by rwa [energy]⟩
  have bound := targetBudgetStress_slots m
  rw [Nat.pow_add]; omega

end WAVLTree

