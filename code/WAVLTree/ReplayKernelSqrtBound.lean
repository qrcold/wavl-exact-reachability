import WAVLTree.ReplayKernelPlateau

namespace WAVLTree
noncomputable section

theorem criticalReplay_uniform_sqrt (n : Nat) (i : Int) :
    replayKernel criticalTilt n i≤16/(n.sqrt+1:ℝ) := by
  have sp := criticalTilt_pos
  by_cases large : 64≤n
  · obtain ⟨k,kn,positive,maximal,quarter,third,leftCoef⟩ := criticalReplay_mode_interior n (by omega)
    let m := n.sqrt/8
    have sqrt8 : 8≤n.sqrt := Nat.le_sqrt.mpr (by omega)
    have mp : 0<m := by dsimp [m]; omega
    have divBound : 8*m≤n.sqrt := by dsimp [m]; omega
    have sq := Nat.sqrt_le' n
    have square : 64*m^2≤n := by nlinarith
    have cap : 3*m*(m+1)≤k := by nlinarith
    have smallm : 8*m≤n := divBound.trans (Nat.sqrt_le_self n)
    have fits : k+m≤n := by omega
    have plateau := criticalReplay_plateau_max n k m mp fits cap leftCoef
    have division : n.sqrt+1≤8*(m+1) := by dsimp [m]; omega
    have divisionR : (n.sqrt:ℝ)+1≤8*(m+1:ℝ) := by exact_mod_cast division
    have comparison : 2/(m+1:ℝ)≤16/(n.sqrt+1:ℝ) := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<m+1) (by positivity : (0:ℝ)<n.sqrt+1)).mpr
      nlinarith
    exact (maximal i).trans (plateau.trans comparison)
  · have sqrtSmall : n.sqrt<8 := Nat.sqrt_lt.mpr (by omega)
    have sqrtR : (n.sqrt:ℝ)+1≤8 := by exact_mod_cast (show n.sqrt+1≤8 by omega)
    have comparison : (1:ℝ)≤16/(n.sqrt+1:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<n.sqrt+1)).mpr
      linarith
    exact (replayKernel_le_one criticalTilt sp n i).trans comparison

theorem critical_choose_sqrt_cutoff (B m k : Nat) :
    (m.choose k:ℝ)≤(2:ℝ)^B+
      (16/(B.sqrt+1:ℝ))*(criticalTilt⁻¹)^k*(1+criticalTilt)^m := by
  have sp := criticalTilt_pos
  by_cases hm : B≤m
  · have bound := criticalReplay_uniform_sqrt m k
    have monotone : B.sqrt≤m.sqrt := Nat.sqrt_le_sqrt hm
    have comparison : 16/(m.sqrt+1:ℝ)≤16/(B.sqrt+1:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (show B.sqrt+1≤m.sqrt+1 by omega)
    have kernel := bound.trans comparison
    rw [replayKernel_nat criticalTilt sp] at kernel
    have den : 0<(1+criticalTilt)^m := by positivity
    have weighted := (div_le_iff₀ den).mp kernel
    have scale := mul_le_mul_of_nonneg_right weighted (by positivity : 0≤(criticalTilt⁻¹)^k)
    have cancel : criticalTilt^k*(criticalTilt⁻¹)^k=1 := by
      rw [←mul_pow,mul_inv_cancel₀ sp.ne',one_pow]
    have lhs : ((m.choose k:ℝ)*criticalTilt^k)*(criticalTilt⁻¹)^k=(m.choose k:ℝ) := by
      rw [mul_assoc,cancel,mul_one]
    rw [lhs] at scale
    have nonnegative : (0:ℝ)≤2^B := by positivity
    nlinarith
  · have bound : (m.choose k:ℝ)≤(2:ℝ)^B := by
      have h := Nat.choose_le_two_pow m k
      have power := Nat.pow_le_pow_right (by decide : 0<2) (show m≤B by omega)
      exact_mod_cast h.trans power
    have nonnegative : 0≤(16/(B.sqrt+1:ℝ))*(criticalTilt⁻¹)^k*(1+criticalTilt)^m := by positivity
    linarith

/-- A quantitative global estimate for every cutoff. It is a theorem of
the original recipe, not a conditional potential budget. -/
theorem recipeLength_sqrt_cutoff {t : Tree} (ht : RankWAVL t) (B : Nat) :
    (recipeLength t:ℝ)≤((2:ℝ)^B+2)*(size t+1:ℝ)^2+
      (16/(B.sqrt+1:ℝ))*(criticalWalkConstant*criticalDyadicBase)*
        (size t+1:ℝ)^criticalPolynomialExponent := by
  exact recipeLength_small_factor_real (by positivity) (by positivity)
    (critical_choose_sqrt_cutoff B) ht

end
end WAVLTree
