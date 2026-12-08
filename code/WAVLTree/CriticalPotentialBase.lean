import WAVLTree.CriticalDensityJoin

namespace WAVLTree
noncomputable section

def criticalTargetMass (t : Tree) : ℝ :=
  (size t+1:ℝ)^criticalDensityPower*criticalRankRatio^level t

theorem criticalRankRatio_square : criticalRankRatio^2=(2:ℝ)^(-criticalDensityPower) := by
  rw [criticalRankRatio,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem criticalTargetMass_ge_one {t : Tree} (ht : RankWAVL t) : 1≤criticalTargetMass t := by
  have bp := criticalDensityPower_bounds
  have tp := criticalRankRatio_pos
  have np : 0<(size t+1:ℝ) := by positivity
  have rank : (2:ℝ)^level t≤(size t+1:ℝ)^2 := by exact_mod_cast rankWAVL_level_slots_square ht
  have powered := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^level t) rank bp.1.le
  have scaled := mul_le_mul_of_nonneg_right powered (by positivity : 0≤(criticalRankRatio^2)^level t)
  have swap (a : ℝ) (ha : 0≤a) (n : Nat) : (a^n)^criticalDensityPower=(a^criticalDensityPower)^n := by
    rw [←Real.rpow_natCast_mul ha,mul_comm (n:ℝ) criticalDensityPower,Real.rpow_mul_natCast ha]
  rw [swap 2 (by norm_num),swap (size t+1:ℝ) np.le,criticalRankRatio_square] at scaled
  have inv : (2:ℝ)^criticalDensityPower*(2:ℝ)^(-criticalDensityPower)=1 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
  rw [←mul_pow,inv,one_pow] at scaled
  have eq : criticalTargetMass t^2=
      ((size t+1:ℝ)^criticalDensityPower)^2*((2:ℝ)^(-criticalDensityPower))^level t := by
    unfold criticalTargetMass
    rw [mul_pow]
    have e : (criticalRankRatio^level t)^2=(criticalRankRatio^2)^level t := by
      rw [←pow_mul,←pow_mul,Nat.mul_comm]
    rw [e,criticalRankRatio_square]
  rw [←eq] at scaled
  have pos : 0≤criticalTargetMass t := by unfold criticalTargetMass; positivity
  nlinarith

def criticalSourceShift : ℝ := (2*criticalTilt+criticalTilt^2-1)⁻¹
def criticalStoppedSource : ℝ := 1+criticalSourceShift*(1-criticalTilt-criticalTilt^2)
def criticalWalkConstant : ℝ := criticalSourceShift+criticalStoppedSource/(1-criticalBranchFactor)+1

theorem criticalSourceShift_pos : 0<criticalSourceShift := by
  have sp := criticalTilt_pos
  have low := criticalTilt_bounds.1
  have den : 0<2*criticalTilt+criticalTilt^2-1 := by nlinarith [sq_nonneg (criticalTilt-7/15)]
  exact inv_pos.mpr den

theorem criticalStoppedSource_pos : 0<criticalStoppedSource := by
  have sp := criticalTilt_pos
  have sh := criticalSourceShift_pos
  have high := criticalTilt_bounds.2
  have square : criticalTilt^2<(1/2:ℝ)^2 := by gcongr
  have gap : 0<1-criticalTilt-criticalTilt^2 := by nlinarith
  unfold criticalStoppedSource
  nlinarith [mul_pos sh gap]

theorem criticalWalkConstant_properties : 0<criticalWalkConstant ∧
    criticalSourceShift≤criticalWalkConstant ∧
    criticalStoppedSource≤(1-criticalBranchFactor)*criticalWalkConstant := by
  have sh := criticalSourceShift_pos
  have source := criticalStoppedSource_pos
  have eta := criticalBranchFactor_bounds
  have ep : 0<1-criticalBranchFactor := by linarith
  have div := div_pos source ep
  have cancel := div_mul_cancel₀ criticalStoppedSource ep.ne'
  unfold criticalWalkConstant
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith [mul_pos sh ep]

theorem critical_source_neutral :
    1+criticalSourceShift*(1-(2*criticalTilt+criticalTilt^2))=0 := by
  have sh := criticalSourceShift_pos
  have den : 2*criticalTilt+criticalTilt^2-1≠0 := by
    intro h
    simp only [criticalSourceShift,h,inv_zero] at sh
    exact lt_irrefl _ sh
  have cancel := inv_mul_cancel₀ den
  unfold criticalSourceShift
  nlinarith

theorem critical_stopped_absorb {x y a b : ℝ} (hx : 0≤x) (hy : 0≤y) (h : Nat)
    (ha : a≤criticalWalkConstant*x^criticalDensityPower*criticalRankRatio^h)
    (hb : b≤criticalWalkConstant*y^criticalDensityPower*criticalRankRatio^h)
    (mass : 1≤(x+y)^criticalDensityPower*criticalRankRatio^(h+2)) :
    criticalTilt*a+criticalTilt^2*b+criticalStoppedSource≤
      criticalWalkConstant*(x+y)^criticalDensityPower*criticalRankRatio^(h+2) := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have c := criticalWalkConstant_properties
  have eta := criticalBranchFactor_bounds
  have cp := c.1
  have ep : 0≤1-criticalBranchFactor := by linarith [eta.2]
  have join := critical_stopped_join hx hy
  have scaled := mul_le_mul_of_nonneg_left join
    (by positivity : 0≤criticalWalkConstant*criticalRankRatio^h)
  have left := mul_le_mul_of_nonneg_left ha sp.le
  have right := mul_le_mul_of_nonneg_left hb (sq_nonneg criticalTilt)
  have extra := mul_le_mul_of_nonneg_left mass
    (by positivity : 0≤(1-criticalBranchFactor)*criticalWalkConstant)
  rw [pow_add] at mass extra ⊢
  nlinarith

end
end WAVLTree
