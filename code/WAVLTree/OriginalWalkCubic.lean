import WAVLTree.OriginalWalkWeight

namespace WAVLTree
noncomputable section

def walkRankFactor : ℝ := 35/64

theorem walkRankFactor_pos : 0<walkRankFactor := by norm_num [walkRankFactor]

theorem walk_size_rank_mass {t : Tree} (ht : RankWAVL t) :
    1≤(size t+1:ℝ)^2*walkRankFactor^level t := by
  have h : (2:ℝ)^level t≤(size t+1:ℝ)^2 := by exact_mod_cast rankWAVL_level_slots_square ht
  have weight : 1≤((2:ℝ)*walkRankFactor)^level t := one_le_pow₀ (by norm_num [walkRankFactor])
  rw [mul_pow] at weight
  have mul := mul_le_mul_of_nonneg_right h (pow_nonneg walkRankFactor_pos.le (level t))
  linarith

theorem walk_absorb_source {s z : ℝ} (hs : 0≤s) (hz : 1≤z) (bound : s^3≤2048*z) :
    (s+2)^3≤4096*z := by
  have slack : 0≤(s-6)^2*(7*s+30) := by positivity
  have alg : 9*(s+2)^3≤16*s^3+1152 := by nlinarith [slack]
  nlinarith

/-- The sole amplifying branch closes exactly at 35/64. Other branches
pay their source term from strict structural slack. -/
theorem originalWalkWeight_cube {t : Tree} (ht : RankWAVL t) :
    (originalWalkWeight t+4)^3≤4096*(size t+1:ℝ)^2*walkRankFactor^level t := by
  induction ht with
  | nil => norm_num [originalWalkWeight,size,level]
  | @node key rank l r hl hr el er leaf il ir =>
      have nl : 0<(size l+1:ℝ) := by positivity
      have nr : 0<(size r+1:ℝ) := by positivity
      have wl := originalWalkWeight_nonneg l
      have wr := originalWalkWeight_nonneg r
      have join (a b : ℝ) (ap : 0≤a) (bp : 0≤b) :
          (a*(originalWalkWeight l+4)+b*(originalWalkWeight r+4))^3≤
            4096*(a^3*walkRankFactor^level l+b^3*walkRankFactor^level r)*
              ((size l+1:ℝ)+(size r+1:ℝ))^2 := by
        have aa : (a*(originalWalkWeight l+4))^3≤
            (4096*a^3*walkRankFactor^level l)*(size l+1:ℝ)^2 := by
          have h := mul_le_mul_of_nonneg_left il (pow_nonneg ap 3)
          nlinarith [h]
        have bb : (b*(originalWalkWeight r+4))^3≤
            (4096*b^3*walkRankFactor^level r)*(size r+1:ℝ)^2 := by
          have h := mul_le_mul_of_nonneg_left ir (pow_nonneg bp 3)
          nlinarith [h]
        have combined := real_scaled_holder_cube (by positivity) (by positivity) nl nr aa bb
        nlinarith
      have slots : (size (.node key rank l r)+1:ℝ)=
          (size l+1:ℝ)+(size r+1:ℝ) := by simp only [size,Nat.cast_add,Nat.cast_one]; ring
      have whole : RankWAVL (.node key rank l r) := .node hl hr el er leaf
      have mass := walk_size_rank_mass whole
      rw [slots] at mass ⊢
      simp only [level] at mass ⊢
      have finish (a b : ℝ) (ap : 0≤a) (bp : 0≤b)
          (eq : originalWalkWeight (.node key rank l r)+4=
            a*(originalWalkWeight l+4)+b*(originalWalkWeight r+4)+2)
          (cap : a^3*walkRankFactor^level l+b^3*walkRankFactor^level r≤
            walkRankFactor^(rank+1)/2) :
          (originalWalkWeight (.node key rank l r)+4)^3≤
            4096*((size l+1:ℝ)+(size r+1:ℝ))^2*walkRankFactor^(rank+1) := by
        have h := join a b ap bp
        have scaled := mul_le_mul_of_nonneg_right cap
          (by positivity : 0≤4096*((size l+1:ℝ)+(size r+1:ℝ))^2)
        have bound : (a*(originalWalkWeight l+4)+b*(originalWalkWeight r+4))^3≤
            2048*(((size l+1:ℝ)+(size r+1:ℝ))^2*walkRankFactor^(rank+1)) := by
          nlinarith
        have result := walk_absorb_source (by positivity) mass bound
        rw [eq]
        nlinarith
      by_cases h22 : is22 (.node key rank l r)
      · refine finish (1/2) (1/4) (by norm_num) (by norm_num) ?_ ?_
        · simp only [originalWalkWeight,ite_eq_left h22]; ring
        · have lc := h22.1
          have rc : level r=level l := by have hh := h22.2; omega
          have pw : walkRankFactor^(rank+1)=walkRankFactor^2*walkRankFactor^level l := by
            rw [←lc,pow_add]; ring
          rw [rc,pw]
          have cap : (1/2:ℝ)^3+(1/4:ℝ)^3≤walkRankFactor^2/2 := by norm_num [walkRankFactor]
          have product := mul_le_mul_of_nonneg_right cap (pow_nonneg walkRankFactor_pos.le (level l))
          nlinarith
      · by_cases h11 : level l=rank ∧ level r=rank
        · have h := join (3/4) (1/2) (by norm_num) (by norm_num)
          have eq : originalWalkWeight (.node key rank l r)+4=
              (3/4:ℝ)*(originalWalkWeight l+4)+(1/2:ℝ)*(originalWalkWeight r+4) := by
            simp only [originalWalkWeight,ite_eq_right h22,ite_eq_left h11]; ring
          have pw : (3/4:ℝ)^3*walkRankFactor^level l+(1/2:ℝ)^3*walkRankFactor^level r=
              walkRankFactor^(rank+1) := by
            rw [h11.1,h11.2,pow_succ]
            unfold walkRankFactor
            ring
          rw [pw] at h
          rw [eq]
          nlinarith
        · rcases el with el | el <;> rcases er with er | er
          · have bad : level l=rank ∧ level r=rank := by constructor <;> omega
            contradiction
          · refine finish (1/2) (1/4) (by norm_num) (by norm_num) ?_ ?_
            · have ld : rank+1-level l=1 := by omega
              have rd : rank+1-level r=2 := by omega
              simp only [originalWalkWeight,ite_eq_right h22,ite_eq_right h11,ld,rd]
              norm_num only [pow_one,show (1/2:ℝ)^2=1/4 by norm_num]
              ring
            · have lc : level l=level r+1 := by omega
              have pw : walkRankFactor^(rank+1)=walkRankFactor^2*walkRankFactor^level r := by
                rw [←er,pow_add]; ring
              rw [lc,pw,pow_succ walkRankFactor (level r)]
              have cap : (1/2:ℝ)^3*walkRankFactor+(1/4:ℝ)^3≤walkRankFactor^2/2 := by norm_num [walkRankFactor]
              have product := mul_le_mul_of_nonneg_right cap (pow_nonneg walkRankFactor_pos.le (level r))
              nlinarith
          · refine finish (1/4) (1/2) (by norm_num) (by norm_num) ?_ ?_
            · have ld : rank+1-level l=2 := by omega
              have rd : rank+1-level r=1 := by omega
              simp only [originalWalkWeight,ite_eq_right h22,ite_eq_right h11,ld,rd]
              norm_num only [pow_one,show (1/2:ℝ)^2=1/4 by norm_num]
              ring
            · have rc : level r=level l+1 := by omega
              have pw : walkRankFactor^(rank+1)=walkRankFactor^2*walkRankFactor^level l := by
                rw [←el,pow_add]; ring
              rw [rc,pw,pow_succ walkRankFactor (level l)]
              have cap : (1/4:ℝ)^3+(1/2:ℝ)^3*walkRankFactor≤walkRankFactor^2/2 := by norm_num [walkRankFactor]
              have product := mul_le_mul_of_nonneg_right cap (pow_nonneg walkRankFactor_pos.le (level l))
              nlinarith
          · have bad : is22 (.node key rank l r) := ⟨el,er⟩
            contradiction

end
end WAVLTree
