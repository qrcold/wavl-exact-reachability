import WAVLTree.SharpReplayLogUpper
import WAVLTree.LateWindowExactPadding

namespace WAVLTree
noncomputable section
open Filter Topology Asymptotics

/-- The matching scale of the protected original construction, not the
shortest reachability distance and not machine execution time. -/
def sharpRecipeScale (n : Nat) : ℝ :=
  (n+1:ℝ)^criticalPolynomialExponent/(1+Real.log (n+1:ℝ))^lateWindowLogExponent

theorem sharpRecipeScale_positive (n : Nat) : 0<sharpRecipeScale n := by
  have logarithm : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  unfold sharpRecipeScale
  exact div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by linarith only [logarithm]) _)

theorem worstRecipeLength_sharp_two_sided :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ᶠ n : Nat in atTop,
      c*sharpRecipeScale n≤(worstRecipeLength n:ℝ) ∧
        (worstRecipeLength n:ℝ)≤C*sharpRecipeScale n := by
  obtain ⟨c,hc,lower⟩ := worstRecipeLength_late_window_log_lower
  obtain ⟨C,hC,upper⟩ := worstRecipeLength_sharp_log_upper
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [lower,upper] with n lo hi
  have logarithm : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  have weight : 0<(1+Real.log (n+1:ℝ))^lateWindowLogExponent :=
    Real.rpow_pos_of_pos (by linarith only [logarithm]) _
  constructor
  · unfold sharpRecipeScale
    rw [←mul_div_assoc]
    apply (div_le_iff₀ weight).mpr
    nlinarith only [lo]
  · unfold sharpRecipeScale
    rw [←mul_div_assoc]
    apply (le_div_iff₀ weight).mpr
    exact hi

/-- Full asymptotic closure, including the nonconstant logarithmic factor,
at EVERY sufficiently large exact target size. -/
theorem worstRecipeLength_sharp_theta :
    IsTheta atTop (fun n : Nat => (worstRecipeLength n:ℝ)) sharpRecipeScale := by
  obtain ⟨c,C,hc,hC,bounds⟩ := worstRecipeLength_sharp_two_sided
  have upper : IsBigO atTop (fun n : Nat => (worstRecipeLength n:ℝ)) sharpRecipeScale := by
    apply IsBigO.of_bound C
    filter_upwards [bounds] with n bound
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstRecipeLength n:ℝ) by positivity),abs_of_pos (sharpRecipeScale_positive n)] using bound.2
  have lower : IsBigO atTop sharpRecipeScale (fun n : Nat => (worstRecipeLength n:ℝ)) := by
    apply IsBigO.of_bound c⁻¹
    filter_upwards [bounds] with n bound
    have paid := mul_le_mul_of_nonneg_left bound.1 (inv_pos.mpr hc).le
    have scale : c⁻¹*(c*sharpRecipeScale n)=sharpRecipeScale n := by field_simp [hc.ne']
    rw [scale] at paid
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstRecipeLength n:ℝ) by positivity),abs_of_pos (sharpRecipeScale_positive n)] using paid
  exact upper.antisymm lower

/-- Witness-level matching theorem: the upper bound applies to EVERY
original construction witness; a legal target of each exact large size
achieves the lower bound through that SAME original construction. -/
theorem wavl_exact_size_sharp_complexity :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      (∀ target ops ev base costs,LeftLiftConstruction target ops ev base costs → WAVL target → size target=n →
        (ops.length:ℝ)≤C*sharpRecipeScale n) ∧
      (∃ target ops ev base costs states,WAVL target ∧ size target=n ∧
        LeftLiftConstruction target ops ev base costs ∧ OriginalSpaceWitness target ops ev base costs states ∧
        c*sharpRecipeScale n≤(ops.length:ℝ)) := by
  obtain ⟨c,hc,Nlo,hlo⟩ := lateWindow_exact_size_actual_log_lower
  obtain ⟨C,hC,Nhi,hhi⟩ := LeftLiftConstruction.sharp_log_upper
  refine ⟨c,C,hc,hC,max Nlo Nhi,?_⟩
  intro n hn
  have logarithm : 0≤Real.log (n+1:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  have weight : 0<(1+Real.log (n+1:ℝ))^lateWindowLogExponent :=
    Real.rpow_pos_of_pos (by linarith only [logarithm]) _
  constructor
  · intro target ops ev base costs construction valid sz
    have bound := hhi target ops ev base costs construction valid.1 (by omega)
    rw [sz] at bound
    unfold sharpRecipeScale
    rw [←mul_div_assoc]
    exact (le_div_iff₀ weight).mpr bound
  · obtain ⟨target,ops,ev,base,costs,states,valid,sz,construction,space,lower⟩ := hlo n (by omega)
    refine ⟨target,ops,ev,base,costs,states,valid,sz,construction,space,?_⟩
    unfold sharpRecipeScale
    rw [←mul_div_assoc]
    apply (div_le_iff₀ weight).mpr
    nlinarith only [lower]

end
end WAVLTree
