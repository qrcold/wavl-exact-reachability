import WAVLTree.WalkForkBound

namespace WAVLTree
noncomputable section

theorem originalRestoreLabels_weighted_capacity {t : Tree} (ht : RankWAVL t) :
    (originalRestoreLabels t:ℝ)≤16*(restoreForkCapacity t:ℝ)*walkReplayRoot^level t := by
  have rp := walkReplayRoot_pos
  induction ht with
  | nil => simp [originalRestoreLabels,restoreForkCapacity]
  | @node key rank l r hl hr el er guard il ir =>
      have ll : level l≤rank+1 := by unfold edge at el; omega
      have rr : level r≤rank+1 := by unfold edge at er; omega
      have lp := pow_le_pow_right₀ walkReplayRoot_one_le ll
      have rp' := pow_le_pow_right₀ walkReplayRoot_one_le rr
      have lc := mul_le_mul_of_nonneg_left lp (by positivity : 0≤16*(restoreForkCapacity l:ℝ))
      have rc := mul_le_mul_of_nonneg_left rp' (by positivity : 0≤16*(restoreForkCapacity r:ℝ))
      by_cases h22 : is22 (.node key rank l r)
      · have eq : level l=level r := by have a := h22.1; have b := h22.2; omega
        have charge := restore_original_fork_bound hl hr eq
        have lift := mul_le_mul_of_nonneg_left lp
          (by positivity : 0≤16*(size l+1:ℝ)*(size r+1:ℝ))
        simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_left h22,
          Nat.cast_add,Nat.cast_mul,Nat.cast_one,level]
        nlinarith
      · simp only [originalRestoreLabels,restoreForkCapacity,ite_eq_right h22,
          Nat.cast_add,Nat.cast_zero,add_zero,level]
        nlinarith

theorem originalRestoreLabels_structural_upper {t : Tree} (ht : RankWAVL t) :
    (originalRestoreLabels t:ℝ)≤8*(size t:ℝ)*(size t+1:ℝ)*walkReplayRoot^level t := by
  have bound := originalRestoreLabels_weighted_capacity ht
  have cap : 2*(restoreForkCapacity t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast restoreForkCapacity_bound t
  have scaled := mul_le_mul_of_nonneg_right cap
    (by have := walkReplayRoot_pos; positivity : 0≤8*walkReplayRoot^level t)
  nlinarith

/-- All operations of the original recipe, from the binomial labels and
the original-NIL pair charging. This is a fully unconditional upper bound. -/
theorem recipeLength_walk_structural_upper {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤17*(size t+1:ℝ)^2*walkReplayRoot^level t := by
  have exactL : (recipeLength t:ℝ)=(size t:ℝ)+2*(originalRestoreLabels t:ℝ)+
      2*(nilRestoreLabels t:ℝ) := by
    exact_mod_cast (recipeLength_original_remainder ht).1
  have orig := originalRestoreLabels_structural_upper ht
  have aux : 2*(nilRestoreLabels t:ℝ)≤(size t:ℝ)*(size t+1:ℝ) := by
    exact_mod_cast nilRestoreLabels_quadratic ht
  have weight : 1≤walkReplayRoot^level t := one_le_pow₀ walkReplayRoot_one_le
  have wp : 0≤walkReplayRoot^level t := by have := walkReplayRoot_pos; positivity
  have base := mul_le_mul_of_nonneg_left weight (sq_nonneg (size t+1:ℝ))
  have small : (size t:ℝ)*(size t+1:ℝ)≤(size t+1:ℝ)^2 := by nlinarith [show (0:ℝ)≤size t by positivity]
  have scaled := mul_le_mul_of_nonneg_right small wp
  nlinarith

theorem target_level_dyadic_sharp {t : Tree} (ht : RankWAVL t) (d : Nat)
    (hn : size t+1≤2^d) : level t≤2*d := by
  have rank := rankWAVL_level_slots_square ht
  have size := Nat.pow_le_pow_left hn 2
  have eq : (2^d)^2=2^(2*d) := by rw [←Nat.pow_mul,Nat.mul_comm]
  rw [eq] at size
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (rank.trans size)

def walkDyadicBase : ℝ := 4*walkReplayRoot^2

theorem walkDyadicBase_cube : walkDyadicBase^3=(1225/16:ℝ) := by
  have powers : (walkReplayRoot^2)^3=(walkReplayRoot^3)^2 := by
    rw [←pow_mul,←pow_mul]
  rw [walkDyadicBase,mul_pow,powers,walkReplayRoot_cube]
  norm_num

theorem recipeLength_walk_dyadic {t : Tree} (ht : RankWAVL t) (d : Nat)
    (hn : size t+1≤2^d) : (recipeLength t:ℝ)≤17*walkDyadicBase^d := by
  have rp := walkReplayRoot_pos
  have htbound := recipeLength_walk_structural_upper ht
  have level := target_level_dyadic_sharp ht d hn
  have sizeR : (size t+1:ℝ)≤(2:ℝ)^d := by exact_mod_cast hn
  have sizeP := pow_le_pow_left₀ (by positivity : 0≤(size t+1:ℝ)) sizeR 2
  have rankP := pow_le_pow_right₀ walkReplayRoot_one_le level
  have all := mul_le_mul sizeP rankP (by positivity)
    (by positivity : 0≤((2:ℝ)^d)^2)
  have factor : ((2:ℝ)^d)^2*walkReplayRoot^(2*d)=walkDyadicBase^d := by
    have first : ((2:ℝ)^d)^2=((2:ℝ)^2)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [first,pow_mul,←mul_pow]
    unfold walkDyadicBase
    norm_num
  rw [factor] at all
  nlinarith

/-- Integer dyadic form of exponent (2/3) log_2(35/4).
The base 1225/16 comes from (3^3+2^3)^2 / 16. -/
theorem recipeLength_walk_dyadic_cube {t : Tree} (ht : RankWAVL t) (d : Nat)
    (hn : size t+1≤2^d) : (recipeLength t:ℝ)^3≤4913*(1225/16:ℝ)^d := by
  have h := pow_le_pow_left₀ (by positivity : 0≤(recipeLength t:ℝ))
    (recipeLength_walk_dyadic ht d hn) 3
  have eq : (17*walkDyadicBase^d)^3=4913*(1225/16:ℝ)^d := by
    rw [mul_pow]
    have powers : (walkDyadicBase^d)^3=(walkDyadicBase^3)^d := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [powers,walkDyadicBase_cube]
    norm_num
  rwa [eq] at h

theorem LeftLiftConstruction.walk_dyadic_cube {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target)
    (d : Nat) (hn : size target+1≤2^d) : (ops.length:ℝ)^3≤4913*(1225/16:ℝ)^d := by
  rw [hc.exact_length]
  exact recipeLength_walk_dyadic_cube ht d hn

end
end WAVLTree
