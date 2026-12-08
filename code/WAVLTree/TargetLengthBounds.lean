import WAVLTree.TargetEnergyQuadratic

namespace WAVLTree

theorem baseEnergy_target_square {t : Tree} (ht : RankWAVL t) :
    5 ^ level t * baseEnergy t * baseEnergy t ≤
      4 * (size t + 1) * 17 ^ level t := by
  have he := baseEnergy_cut_square ht 0
  simp only [TargetSquareBound, cut, Nat.sub_zero, energyEnvelope] at he
  have hv : 2 * baseEnergy t ≤ energyEnvelope (structuralBase t) := by
    unfold baseEnergy energyEnvelope; omega
  have hs := Nat.mul_self_le_mul_self hv
  have hm := Nat.mul_le_mul_left (5 ^ level t) hs
  unfold baseEnergy energyEnvelope at *
  grind only

theorem target_level_dyadic {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t + 1 ≤ 2 ^ d) : level t ≤ 2*d+1 := by
  have hr := pow_level_quadratic ht
  have hm := Nat.mul_le_mul hn hn
  have he : 2 * (2 ^ d * 2 ^ d) = 2 ^ (2*d+1) := by
    rw [Nat.mul_comm 2 d, Nat.pow_add, Nat.pow_mul, Nat.pow_two]
    simp [Nat.mul_comm]
  have hp : 2 ^ level t ≤ 2 ^ (2*d+1) := by
    rw [Nat.pow_two] at hr
    rw [← he]
    exact Nat.le_trans hr (Nat.mul_le_mul_left 2 hm)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

theorem baseEnergy_target_dyadic_square {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t + 1 ≤ 2 ^ d) :
    5 * 25 ^ d * baseEnergy t * baseEnergy t ≤ 68 * 578 ^ d := by
  have hv := (baseEnergy_cut_square ht 0).mono (target_level_dyadic ht d hn)
  simp only [TargetSquareBound, cut] at hv
  have hs := Nat.mul_self_le_mul_self
    (show 2*baseEnergy t ≤ energyEnvelope (structuralBase t) by
      unfold baseEnergy energyEnvelope; omega)
  have hm := Nat.mul_le_mul_left (5^(2*d+1)) hs
  have hN := Nat.mul_le_mul_right (16*17^(2*d+1)) hn
  have p5 : 5^(2*d+1) = 5*25^d := by
    calc
      _ = 5*(5^2)^d := by
        rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
        exact Nat.mul_comm _ _
      _ = _ := rfl
  have p17 : 2^d * 17^(2*d+1) = 17*578^d := by
    calc
      _ = 17*(2^d*(17^2)^d) := by
        rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
        simp only [Nat.mul_comm, Nat.mul_left_comm]
      _ = 17*(2*17^2)^d := by rw [Nat.mul_pow]
      _ = _ := rfl
  have bound : 4*5^(2*d+1)*baseEnergy t*baseEnergy t ≤
      16*(2^d*17^(2*d+1)) := by
    unfold energyEnvelope baseEnergy at *
    grind only
  rw [p5, p17] at bound
  grind only

theorem recipeLength_target_dyadic_square {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t + 1 ≤ 2 ^ d) :
    5 * 25 ^ d * recipeLength t * recipeLength t ≤ 2186 * 578 ^ d := by
  have he := baseEnergy_target_dyadic_square ht d hn
  have hl := recipeLength_baseEnergy_bound ht
  have hs := Nat.mul_self_le_mul_self hl
  have ha := scaled_cauchy_nat (s := 1) (a := size t) (b := 4*baseEnergy t)
    (n := 1) (m := 1) (A := size t*size t) (B := (4*baseEnergy t)*(4*baseEnergy t))
    (by simp) (by simp)
  have hsize := Nat.mul_self_le_mul_self (show size t ≤ 2^d by omega)
  have hmult := Nat.mul_le_mul_left (5*25^d) hs
  have hamp := Nat.mul_le_mul_left (5*25^d) ha
  have e := Nat.mul_le_mul_left 32 he
  have n := Nat.mul_le_mul_left (10*25^d) hsize
  have p : 25^d*(2^d*2^d) = 100^d := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
  have pp := Nat.pow_le_pow_left (by decide : 100 ≤ 578) d
  grind only

theorem LeftLiftConstruction.target_length_square {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target)
    (d : Nat) (hn : size target + 1 ≤ 2 ^ d) :
    5 * 25 ^ d * ops.length * ops.length ≤ 2186 * 578 ^ d := by
  rw [hc.exact_length]
  exact recipeLength_target_dyadic_square ht d hn

theorem wavl_reachable_joint_length_bound {t : Tree} (ht : WAVL t) :
    ∃ ops ev base costs states,
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      ops.length = recipeLength t ∧
      5 ^ level t * shiftEnergy base * shiftEnergy base ≤
        4 * (size t + 1) * 17 ^ level t ∧
      ∀ d, size t + 1 ≤ 2 ^ d →
        5 * 25 ^ d * ops.length * ops.length ≤ 2186 * 578 ^ d := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  refine ⟨ops, ev, base, costs, states, hc, hw, he, ?_, ?_⟩
  · have eq := hc.base_shape.shiftEnergy_eq
    have h := baseEnergy_target_square ht.1
    unfold baseEnergy at h
    rwa [eq] at h
  · exact hc.target_length_square ht.1

theorem maxRecipeLength_joint_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64*3^j ≤ n+1 ∧ n+1 ≤ 192*3^j ∧
      MaxRecipeLength n m ∧
      shiftBudget (2*balancedDepth j) ≤ 2^(j-1)*m ∧
      ∀ d, n+1 ≤ 2^d → 5*25^d*m*m ≤ 2186*578^d := by
  obtain ⟨j, m, hj, hlo, hhi, hm, hl, _⟩ := maxRecipeLength_bounds n hn
  refine ⟨j, m, hj, hlo, hhi, hm, hl, ?_⟩
  obtain ⟨t, ht, hsize, he⟩ := hm.1
  intro d hd
  rw [← he]
  exact recipeLength_target_dyadic_square ht.1 d (by rwa [hsize])

end WAVLTree
