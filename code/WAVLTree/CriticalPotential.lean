import WAVLTree.CriticalPotentialBase

namespace WAVLTree
noncomputable section

/-- Global critical density potential for the SAME target-prefix polynomial.
The neutral branch is (1,1); all other legal branches have strict slack. -/
theorem originalWalkAt_critical_density {t : Tree} (ht : RankWAVL t) :
    originalWalkAt criticalTilt t+criticalSourceShift≤criticalWalkConstant*criticalTargetMass t := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have cp := criticalWalkConstant_properties.1
  have dp := criticalSourceShift_pos
  have bp := criticalDensityPower_bounds
  induction ht with
  | nil =>
      simpa only [originalWalkAt,zero_add,criticalTargetMass,size,Nat.cast_zero,zero_add,
        level,Real.one_rpow,pow_zero,mul_one] using criticalWalkConstant_properties.2.1
  | @node key rank l r hl hr el er guard il ir =>
      have whole : RankWAVL (.node key rank l r) := .node hl hr el er guard
      have mass := criticalTargetMass_ge_one whole
      have xl : 0≤(size l+1:ℝ) := by positivity
      have yr : 0≤(size r+1:ℝ) := by positivity
      have left (j : Nat) (hj : j≤level l) :
          originalWalkAt criticalTilt l+criticalSourceShift≤
            criticalWalkConstant*(size l+1:ℝ)^criticalDensityPower*criticalRankRatio^j := by
        have pow := pow_le_pow_of_le_one tp.le criticalRankRatio_lt_one.le hj
        have scaled := mul_le_mul_of_nonneg_left pow
          (by positivity : 0≤criticalWalkConstant*(size l+1:ℝ)^criticalDensityPower)
        have ih : originalWalkAt criticalTilt l+criticalSourceShift≤
            criticalWalkConstant*(size l+1:ℝ)^criticalDensityPower*criticalRankRatio^level l := by
          simpa only [criticalTargetMass,mul_assoc] using il
        exact ih.trans scaled
      have right (j : Nat) (hj : j≤level r) :
          originalWalkAt criticalTilt r+criticalSourceShift≤
            criticalWalkConstant*(size r+1:ℝ)^criticalDensityPower*criticalRankRatio^j := by
        have pow := pow_le_pow_of_le_one tp.le criticalRankRatio_lt_one.le hj
        have scaled := mul_le_mul_of_nonneg_left pow
          (by positivity : 0≤criticalWalkConstant*(size r+1:ℝ)^criticalDensityPower)
        have ih : originalWalkAt criticalTilt r+criticalSourceShift≤
            criticalWalkConstant*(size r+1:ℝ)^criticalDensityPower*criticalRankRatio^level r := by
          simpa only [criticalTargetMass,mul_assoc] using ir
        exact ih.trans scaled
      have slots : (size (.node key rank l r)+1:ℝ)=
          (size l+1:ℝ)+(size r+1:ℝ) := by simp only [size,Nat.cast_add,Nat.cast_one]; ring
      simp only [criticalTargetMass] at mass ⊢
      rw [slots] at mass ⊢
      simp only [level] at mass ⊢
      by_cases h22 : is22 (.node key rank l r)
      · have lc := h22.1
        have rc : level r=level l := by have h := h22.2; omega
        have mass' : 1≤((size l+1:ℝ)+(size r+1:ℝ))^criticalDensityPower*
            criticalRankRatio^(level l+2) := by simpa only [lc] using mass
        have result := critical_stopped_absorb xl yr (level l) (left _ (le_refl _))
          (right _ (by omega)) mass'
        have eq : originalWalkAt criticalTilt (.node key rank l r)+criticalSourceShift=
            criticalTilt*(originalWalkAt criticalTilt l+criticalSourceShift)+
              criticalTilt^2*(originalWalkAt criticalTilt r+criticalSourceShift)+criticalStoppedSource := by
          simp only [originalWalkAt,ite_eq_left h22,criticalStoppedSource]
          ring
        rw [eq]
        convert result using 1
        rw [lc]
        ring
      · by_cases h11 : level l=rank ∧ level r=rank
        · have a := left rank (by omega)
          have b := right rank (by omega)
          have al := mul_le_mul_of_nonneg_left a (by positivity : 0≤criticalTilt+criticalTilt^2)
          have br := mul_le_mul_of_nonneg_left b sp.le
          have join := critical_density_join_unscaled xl yr
          have scaled := mul_le_mul_of_nonneg_left join
            (by positivity : 0≤criticalWalkConstant*criticalRankRatio^rank)
          have eq : originalWalkAt criticalTilt (.node key rank l r)+criticalSourceShift=
              (criticalTilt+criticalTilt^2)*(originalWalkAt criticalTilt l+criticalSourceShift)+
                criticalTilt*(originalWalkAt criticalTilt r+criticalSourceShift) := by
            simp only [originalWalkAt,ite_eq_right h22,ite_eq_left h11]
            nlinarith [critical_source_neutral]
          rw [eq,pow_succ criticalRankRatio rank]
          nlinarith
        · rcases el with el | el <;> rcases er with er | er
          · have bad : level l=rank ∧ level r=rank := by constructor <;> omega
            contradiction
          · have mass' : 1≤((size l+1:ℝ)+(size r+1:ℝ))^criticalDensityPower*
                criticalRankRatio^(level r+2) := by simpa only [er] using mass
            have result := critical_stopped_absorb xl yr (level r)
              (left _ (by omega)) (right _ (le_refl _)) mass'
            have ld : rank+1-level l=1 := by omega
            have rd : rank+1-level r=2 := by omega
            have eq : originalWalkAt criticalTilt (.node key rank l r)+criticalSourceShift=
                criticalTilt*(originalWalkAt criticalTilt l+criticalSourceShift)+
                  criticalTilt^2*(originalWalkAt criticalTilt r+criticalSourceShift)+criticalStoppedSource := by
              simp only [originalWalkAt,ite_eq_right h22,ite_eq_right h11,ld,rd,pow_one,criticalStoppedSource]
              ring
            rw [eq]
            convert result using 1
            rw [er]
            ring
          · have mass' : 1≤((size r+1:ℝ)+(size l+1:ℝ))^criticalDensityPower*
                criticalRankRatio^(level l+2) := by
              simpa only [el,add_comm] using mass
            have result := critical_stopped_absorb yr xl (level l)
              (right _ (by omega)) (left _ (le_refl _)) mass'
            have ld : rank+1-level l=2 := by omega
            have rd : rank+1-level r=1 := by omega
            have eq : originalWalkAt criticalTilt (.node key rank l r)+criticalSourceShift=
                criticalTilt*(originalWalkAt criticalTilt r+criticalSourceShift)+
                  criticalTilt^2*(originalWalkAt criticalTilt l+criticalSourceShift)+criticalStoppedSource := by
              simp only [originalWalkAt,ite_eq_right h22,ite_eq_right h11,ld,rd,pow_one,criticalStoppedSource]
              ring
            rw [eq]
            convert result using 1
            rw [el,add_comm (size r+1:ℝ) (size l+1:ℝ)]
            ring
          · have bad : is22 (.node key rank l r) := ⟨el,er⟩
            contradiction

end
end WAVLTree
