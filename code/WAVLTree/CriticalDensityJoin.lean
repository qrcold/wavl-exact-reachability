import WAVLTree.GeneralWalkWeight
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace WAVLTree
noncomputable section

theorem concave_density_join {q beta x y : ℝ} (q0 : 0<q) (q1 : q<1)
    (b0 : 0≤beta) (b1 : beta≤1) (hx : 0≤x) (hy : 0≤y) :
    (1-q)^(1-beta)*x^beta+q^(1-beta)*y^beta≤(x+y)^beta := by
  have oneq : 0<1-q := by linarith
  have h := (Real.concaveOn_rpow b0 b1).2
    (show x/(1-q)∈Set.Ici 0 from div_nonneg hx oneq.le)
    (show y/q∈Set.Ici 0 from div_nonneg hy q0.le)
    oneq.le q0.le (by ring)
  simp only [smul_eq_mul] at h
  have eq : (1-q)*(x/(1-q))+q*(y/q)=x+y := by
    field_simp
  have scale (a z : ℝ) (ha : 0<a) (hz : 0≤z) :
      a*(z/a)^beta=a^(1-beta)*z^beta := by
    rw [Real.div_rpow hz ha.le,Real.rpow_sub ha,Real.rpow_one]
    ring
  rw [eq,scale (1-q) x oneq hx,scale q y q0 hy] at h
  exact h

/-- Exact neutral join of the two genuine left-replay/right branches. -/
theorem critical_density_join {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    ((criticalTilt+criticalTilt^2)/criticalRankRatio)*x^criticalDensityPower+
      (criticalTilt/criticalRankRatio)*y^criticalDensityPower≤(x+y)^criticalDensityPower := by
  have th := criticalTheta_bounds
  have bp := criticalDensityPower_bounds
  rw [critical_left_weight,critical_right_weight]
  exact concave_density_join (by linarith) (by linarith) bp.1.le (by linarith) hx hy

theorem critical_density_join_unscaled {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    (criticalTilt+criticalTilt^2)*x^criticalDensityPower+criticalTilt*y^criticalDensityPower≤
      criticalRankRatio*(x+y)^criticalDensityPower := by
  have h := critical_density_join hx hy
  have eq : ((criticalTilt+criticalTilt^2)*x^criticalDensityPower+
      criticalTilt*y^criticalDensityPower)/criticalRankRatio=
      ((criticalTilt+criticalTilt^2)/criticalRankRatio)*x^criticalDensityPower+
        (criticalTilt/criticalRankRatio)*y^criticalDensityPower := by ring
  rw [←eq] at h
  have bound := (div_le_iff₀ criticalRankRatio_pos).mp h
  nlinarith

def criticalBranchFactor : ℝ :=
  max ((criticalRankRatio*(1+criticalTilt))⁻¹) (criticalTilt/criticalRankRatio)

theorem criticalBranchFactor_bounds : 0<criticalBranchFactor ∧ criticalBranchFactor<1 := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have dom := criticalRankRatio_dominates
  constructor
  · exact lt_max_of_lt_left (by positivity)
  · apply max_lt
    · exact inv_lt_one_of_one_lt₀ dom.2
    · exact (div_lt_one tp).mpr dom.1

/-- Every stopped/nonbalanced branch has genuine uniform slack. -/
theorem critical_stopped_join {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    criticalTilt*x^criticalDensityPower+criticalTilt^2*y^criticalDensityPower≤
      criticalBranchFactor*criticalRankRatio^2*(x+y)^criticalDensityPower := by
  have sp := criticalTilt_pos
  have tp := criticalRankRatio_pos
  have left : criticalTilt≤criticalBranchFactor*criticalRankRatio*(criticalTilt+criticalTilt^2) := by
    have h := le_max_left ((criticalRankRatio*(1+criticalTilt))⁻¹) (criticalTilt/criticalRankRatio)
    change (criticalRankRatio*(1+criticalTilt))⁻¹≤criticalBranchFactor at h
    have scaled := mul_le_mul_of_nonneg_right h
      (by positivity : 0≤criticalRankRatio*criticalTilt*(1+criticalTilt))
    have cancel : (criticalRankRatio*(1+criticalTilt))⁻¹*
        (criticalRankRatio*criticalTilt*(1+criticalTilt))=criticalTilt := by
      field_simp
    rw [cancel] at scaled
    nlinarith
  have right : criticalTilt^2≤criticalBranchFactor*criticalRankRatio*criticalTilt := by
    have h := le_max_right ((criticalRankRatio*(1+criticalTilt))⁻¹) (criticalTilt/criticalRankRatio)
    change criticalTilt/criticalRankRatio≤criticalBranchFactor at h
    have scaled := mul_le_mul_of_nonneg_right h (by positivity : 0≤criticalRankRatio*criticalTilt)
    have cancel : criticalTilt/criticalRankRatio*(criticalRankRatio*criticalTilt)=criticalTilt^2 := by
      field_simp
    rw [cancel] at scaled
    nlinarith
  have join := critical_density_join_unscaled hx hy
  have ep := criticalBranchFactor_bounds.1
  have pp : 0≤criticalBranchFactor*criticalRankRatio := by positivity
  have scaled := mul_le_mul_of_nonneg_left join pp
  have l := mul_le_mul_of_nonneg_right left (Real.rpow_nonneg hx criticalDensityPower)
  have r := mul_le_mul_of_nonneg_right right (Real.rpow_nonneg hy criticalDensityPower)
  nlinarith

end
end WAVLTree
