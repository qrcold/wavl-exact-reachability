import WAVLTree.RationalEnergyCube
import WAVLTree.CubicLengthResults

namespace WAVLTree

theorem baseEnergy_target_rational_cube {t : Tree} (ht : RankWAVL t) :
    100^level t*baseEnergy t^3 ≤ 2*(size t+1)^2*499^level t := by
  have he := baseEnergy_cut_rational_cube ht 0
  simp only [RationalCubeBound, cut, Nat.sub_zero] at he
  have hv : 2*baseEnergy t ≤ energyEnvelope (structuralBase t) := by
    unfold baseEnergy energyEnvelope; omega
  have hs := Nat.pow_le_pow_left hv 3
  rw [Nat.mul_pow] at hs
  simp only [Nat.reducePow] at hs
  have scaled := Nat.mul_le_mul_left (100^level t) hs
  grind only

theorem baseEnergy_target_rational_dyadic {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t+1 ≤ 2^d) :
    100^(2*d+1)*baseEnergy t^3 ≤ 998*996004^d := by
  have he := (baseEnergy_cut_rational_cube ht 0).mono (target_level_dyadic ht d hn)
  simp only [RationalCubeBound, cut] at he
  have hv : 2*baseEnergy t ≤ energyEnvelope (structuralBase t) := by
    unfold baseEnergy energyEnvelope; omega
  have hs := Nat.pow_le_pow_left hv 3
  rw [Nat.mul_pow] at hs
  simp only [Nat.reducePow] at hs
  have scaled := Nat.mul_le_mul_left (100^(2*d+1)) hs
  have ns := Nat.pow_le_pow_left hn 2
  have hm := Nat.mul_le_mul_right (16*499^(2*d+1)) ns
  have p2 : (2^d)^2 = 4^d := by
    rw [← Nat.pow_mul, Nat.mul_comm d 2, Nat.pow_mul]
  have p499 : 499^(2*d+1) = 499*249001^d := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]; exact Nat.mul_comm _ _
  have prod : 4^d*249001^d = 996004^d := (Nat.mul_pow 4 249001 d).symm
  have bigger : 100^(2*d+1)*(8*baseEnergy t^3) ≤ 16*(2^d)^2*499^(2*d+1) :=
    Nat.le_trans scaled (Nat.le_trans he
      (by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm))
  rw [p2, p499] at bigger
  have eq : 16*4^d*(499*249001^d) = 7984*996004^d := by
    calc
      _ = (16*499)*(4^d*249001^d) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = _ := by rw [prod]
  rw [eq] at bigger
  have bound : 8*(100^(2*d+1)*baseEnergy t^3) ≤ 7984*996004^d := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bigger
  omega

theorem recipeLength_target_rational_dyadic {t : Tree} (ht : RankWAVL t)
    (d : Nat) (hn : size t+1 ≤ 2^d) :
    10000^d*recipeLength t^3 ≤ 2559*996004^d := by
  have he := baseEnergy_target_rational_dyadic ht d hn
  have hl := Nat.pow_le_pow_left (recipeLength_baseEnergy_bound ht) 3
  have hb := cube_sum_bound (size t) (4*baseEnergy t)
  have ns := Nat.pow_le_pow_left (show size t ≤ 2^d by omega) 3
  have p2 : (2^d)^3 = 8^d := by
    rw [← Nat.pow_mul, Nat.mul_comm d 3, Nat.pow_mul]
  rw [p2] at ns
  have ns' := Nat.mul_le_mul_left (100^(2*d+1)) ns
  have denom : 100^(2*d+1) = 100*10000^d := by
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_one]; exact Nat.mul_comm _ _
  have prod : 10000^d*8^d = 80000^d := (Nat.mul_pow 10000 8 d).symm
  have less := Nat.pow_le_pow_left (by decide : 80000 ≤ 996004) d
  rw [denom] at he ns'
  have hb' := Nat.mul_le_mul_left (100*10000^d) hb
  have hl' := Nat.mul_le_mul_left (100*10000^d) hl
  rw [Nat.mul_pow] at hb'
  simp only [Nat.reducePow] at hb'
  have small : (100*10000^d)*size t^3 ≤ 100*996004^d := by grind only
  have result : 100*(10000^d*recipeLength t^3) ≤ 255888*996004^d := by grind only
  omega

theorem LeftLiftConstruction.rational_length_upper {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target)
    (d : Nat) (hn : size target+1 ≤ 2^d) :
    10000^d*ops.length^3 ≤ 2559*996004^d := by
  rw [hc.exact_length]; exact recipeLength_target_rational_dyadic ht d hn

theorem wavl_reachable_rational_length {t : Tree} (ht : WAVL t) :
    ∃ ops ev base costs states,
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      ops.length = recipeLength t ∧
      100^level t*shiftEnergy base^3 ≤ 2*(size t+1)^2*499^level t ∧
      ∀ d, size t+1 ≤ 2^d → 10000^d*ops.length^3 ≤ 2559*996004^d := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  refine ⟨ops, ev, base, costs, states, hc, hw, he, ?_, hc.rational_length_upper ht.1⟩
  have bound := baseEnergy_target_rational_cube ht.1
  unfold baseEnergy at bound
  rwa [hc.base_shape.shiftEnergy_eq] at bound

theorem maxRecipeLength_rational_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64*3^j ≤ n+1 ∧ n+1 ≤ 192*3^j ∧
      MaxRecipeLength n m ∧
      shiftBudget (2*balancedDepth j) ≤ 2^(j-1)*m ∧
      ∀ d, n+1 ≤ 2^d → 10000^d*m^3 ≤ 2559*996004^d := by
  obtain ⟨j, m, hj, hlo, hhi, hm, hl, _⟩ := maxRecipeLength_cubic_bounds n hn
  refine ⟨j, m, hj, hlo, hhi, hm, hl, ?_⟩
  obtain ⟨t, ht, hsize, he⟩ := hm.1
  intro d hd; rw [← he]
  exact recipeLength_target_rational_dyadic ht.1 d (by rwa [hsize])

end WAVLTree
