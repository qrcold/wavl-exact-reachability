import WAVLTree.OriginalWalkCubic

namespace WAVLTree
noncomputable section

def walkReplayRoot : ℝ := (35/32:ℝ)^(1/3:ℝ)

theorem walkReplayRoot_pos : 0<walkReplayRoot := Real.rpow_pos_of_pos (by norm_num) _

theorem walkReplayRoot_cube : walkReplayRoot^3=(35/32:ℝ) := by
  rw [walkReplayRoot,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤35/32)]
  norm_num

theorem walkReplayRoot_one_le : 1≤walkReplayRoot := by
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) walkReplayRoot_pos.le
  norm_num [walkReplayRoot_cube]

theorem restore_original_cube {t : Tree} (ht : RankWAVL t) :
    ((targetLabelParts t 1 0).1:ℝ)^3≤
      4096*(size t+1:ℝ)^2*(4:ℝ)^level t*(walkReplayRoot^level t)^3 := by
  have half := restore_original_half_bound ht
  have cap := originalWalkWeight_cube ht
  have rwpos := originalWalkWeight_nonneg t
  have increase : ((targetLabelParts t 1 0).1:ℝ)≤
      (2:ℝ)^level t*(originalWalkWeight t+4) := by
    nlinarith [half,show (0:ℝ)≤(2:ℝ)^level t by positivity]
  have cube := pow_le_pow_left₀ (by positivity : 0≤((targetLabelParts t 1 0).1:ℝ)) increase 3
  have factor : ((2:ℝ)^level t)^3*walkRankFactor^level t=
      (4:ℝ)^level t*(walkReplayRoot^level t)^3 := by
    have e2 : ((2:ℝ)^level t)^3=(8:ℝ)^level t := by
      rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    have er : (walkReplayRoot^level t)^3=(35/32:ℝ)^level t := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,walkReplayRoot_cube]
    rw [e2,er,←mul_pow,←mul_pow]
    congr 1
    norm_num [walkRankFactor]
  have scaled := mul_le_mul_of_nonneg_left cap (by positivity : 0≤((2:ℝ)^level t)^3)
  rw [mul_pow] at cube
  have algebra : ((2:ℝ)^level t)^3*
      (4096*(size t+1:ℝ)^2*walkRankFactor^level t)=
      4096*(size t+1:ℝ)^2*(4:ℝ)^level t*(walkReplayRoot^level t)^3 := by
    calc
      _ = 4096*(size t+1:ℝ)^2*(((2:ℝ)^level t)^3*walkRankFactor^level t) := by ring
      _ = _ := by rw [factor]; ring
  rw [algebra] at scaled
  exact cube.trans scaled

theorem rank_fork_power_four {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) :
    (4:ℝ)^level l≤(size l+1:ℝ)*(size r+1:ℝ)^3 := by
  let j := (level l+1)/2
  have a : 2^j≤size l+1 := rankWAVL_ceil_slots hl
  have b : 2^j≤size r+1 := by simpa only [j,he] using rankWAVL_ceil_slots hr
  have hp : (4:Nat)^level l≤(2^j)^4 := by
    calc
      (4:Nat)^level l = 2^(2*level l) := by rw [Nat.pow_mul]
      _ ≤ 2^(j*4) := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [j]; omega)
      _ = (2^j)^4 := by rw [Nat.pow_mul]
  have mul := Nat.mul_le_mul a (Nat.pow_le_pow_left b 3)
  have bound : (4:Nat)^level l≤(size l+1)*(size r+1)^3 := by
    calc
      _ ≤ (2^j)^4 := hp
      _ = 2^j*(2^j)^3 := by ring
      _ ≤ _ := mul
  exact_mod_cast bound

/-- A real Restore's original labels are charged to its two actual
same-level sibling budgets, with a rank replay factor. -/
theorem restore_original_fork_bound {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) :
    ((targetLabelParts l 1 0).1:ℝ)≤
      16*(size l+1:ℝ)*(size r+1:ℝ)*walkReplayRoot^level l := by
  have rp := walkReplayRoot_pos
  have h := restore_original_cube hl
  have fork := rank_fork_power_four hl hr he
  have scaled := mul_le_mul_of_nonneg_left fork
    (by positivity : 0≤4096*(size l+1:ℝ)^2*(walkReplayRoot^level l)^3)
  have total : ((targetLabelParts l 1 0).1:ℝ)^3≤
      (16*(size l+1:ℝ)*(size r+1:ℝ)*walkReplayRoot^level l)^3 := by
    nlinarith
  exact le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity) total

end
end WAVLTree
