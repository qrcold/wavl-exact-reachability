import WAVLTree.TargetEnergyCubic

namespace WAVLTree

theorem baseEnergy_target_cube {t : Tree} (ht : RankWAVL t) :
    baseEnergy t^3 ≤ 2*(size t+1)^2*5^level t := by
  have he := baseEnergy_cut_cube ht 0
  simp only [TargetCubeBound, cut, Nat.sub_zero] at he
  have hv : 2*baseEnergy t ≤ energyEnvelope (structuralBase t) := by
    unfold baseEnergy energyEnvelope; omega
  have hs := Nat.pow_le_pow_left hv 3
  rw [Nat.mul_pow] at hs
  simp only [Nat.reducePow] at hs
  grind only

theorem baseEnergy_target_dyadic_cube {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t+1 ≤ 2^d) : baseEnergy t^3 ≤ 10*100^d := by
  have he := (baseEnergy_cut_cube ht 0).mono (target_level_dyadic ht d hn)
  simp only [TargetCubeBound, cut] at he
  have hv : 2*baseEnergy t ≤ energyEnvelope (structuralBase t) := by
    unfold baseEnergy energyEnvelope; omega
  have hs := Nat.pow_le_pow_left hv 3
  rw [Nat.mul_pow] at hs
  simp only [Nat.reducePow] at hs
  have ns := Nat.pow_le_pow_left hn 2
  have hm := Nat.mul_le_mul_right (16*5^(2*d+1)) ns
  have p2 : (2^d)^2 = (2^2)^d := by
    rw [← Nat.pow_mul, Nat.mul_comm d 2, Nat.pow_mul]
  have p5 : 5^(2*d+1) = 5*(5^2)^d := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
    exact Nat.mul_comm _ _
  have pe : (2^d)^2*5^(2*d+1) = 5*100^d := by
    calc
      _ = 5*((2^2)^d*(5^2)^d) := by
        rw [p2, p5]
        simp only [Nat.mul_left_comm]
      _ = 5*(2^2*5^2)^d := by rw [Nat.mul_pow]
      _ = _ := rfl
  grind only

theorem cube_sum_bound (a b : Nat) : (a+b)^3 ≤ 4*(a^3+b^3) := by
  have h := holder_cube_cross a b 1 1
  simpa only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd,
    Nat.one_mul, Nat.mul_one] using h

theorem recipeLength_target_dyadic_cube {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t+1 ≤ 2^d) : recipeLength t^3 ≤ 2564*100^d := by
  have he := baseEnergy_target_dyadic_cube ht d hn
  have hl := Nat.pow_le_pow_left (recipeLength_baseEnergy_bound ht) 3
  have hb := cube_sum_bound (size t) (4*baseEnergy t)
  have ns := Nat.pow_le_pow_left (show size t ≤ 2^d by omega) 3
  have np : (2^d)^3 ≤ 100^d := by
    rw [← Nat.pow_mul, Nat.mul_comm d 3, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide : 2^3 ≤ 100) d
  rw [Nat.mul_pow] at hb
  simp only [Nat.reducePow] at hb
  grind only

theorem LeftLiftConstruction.target_length_cube {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target)
    (d : Nat) (hn : size target+1 ≤ 2^d) : ops.length^3 ≤ 2564*100^d := by
  rw [hc.exact_length]
  exact recipeLength_target_dyadic_cube ht d hn

theorem wavl_reachable_cubic_length {t : Tree} (ht : WAVL t) :
    ∃ ops ev base costs states,
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      ops.length = recipeLength t ∧
      shiftEnergy base^3 ≤ 2*(size t+1)^2*5^level t ∧
      ∀ d, size t+1 ≤ 2^d → ops.length^3 ≤ 2564*100^d := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  refine ⟨ops, ev, base, costs, states, hc, hw, he, ?_, hc.target_length_cube ht.1⟩
  have hs := baseEnergy_target_cube ht.1
  unfold baseEnergy at hs
  rwa [hc.base_shape.shiftEnergy_eq] at hs

theorem maxRecipeLength_cubic_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64*3^j ≤ n+1 ∧ n+1 ≤ 192*3^j ∧
      MaxRecipeLength n m ∧
      shiftBudget (2*balancedDepth j) ≤ 2^(j-1)*m ∧
      ∀ d, n+1 ≤ 2^d → m^3 ≤ 2564*100^d := by
  obtain ⟨j, m, hj, hlo, hhi, hm, hl, _⟩ := maxRecipeLength_bounds n hn
  refine ⟨j, m, hj, hlo, hhi, hm, hl, ?_⟩
  obtain ⟨t, ht, hsize, he⟩ := hm.1
  intro d hd
  rw [← he]
  exact recipeLength_target_dyadic_cube ht.1 d (by rwa [hsize])

theorem target_state_cubic_upper {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (d : Nat) (hn : n+1 ≤ 2^d) :
    q 0 0^3 ≤ 10*100^d := by
  obtain ⟨t, ht, hn', hh, eq⟩ := hs
  have he := baseEnergy_target_dyadic_cube ht d (by rwa [hn'])
  have qq : baseEnergy t = q 0 0 := by rw [← eq, targetEnergyProfile_base]
  rwa [qq] at he

theorem maxTargetEnergyExact_cubic_bound {n e d : Nat}
    (hm : MaxTargetEnergyExact n e) (hn : n+1 ≤ 2^d) :
    e^3 ≤ 10*100^d := by
  obtain ⟨t, ht, hs, he⟩ := hm.1
  rw [← he]
  exact baseEnergy_target_dyadic_cube ht.1 d (by rwa [hs])

end WAVLTree
