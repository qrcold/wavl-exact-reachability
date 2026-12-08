import WAVLTree.CriticalSurvivalLimit

namespace WAVLTree
noncomputable section
open Filter Topology

theorem inverse_sqrt_step (n : Nat) (np : 0<n) :
    1/((n:ℝ)*Real.sqrt n)≤4*(1/Real.sqrt n-1/Real.sqrt (n+1:ℝ)) := by
  let x := Real.sqrt (n:ℝ)
  let y := Real.sqrt (n+1:ℝ)
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have xp : 0<x := by dsimp [x]; positivity
  have yp : 0<y := by dsimp [y]; positivity
  have x2 : x^2=n := Real.sq_sqrt (by positivity)
  have y2 : y^2=(n+1:ℝ) := Real.sq_sqrt (by positivity)
  have diff : 0≤y-x := sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by norm_num)))
  have product : y*(y+x)≤4*(n:ℝ) := by nlinarith only [nr,x2,y2,sq_nonneg (y-x)]
  have identity : (y+x)*(y-x)=1 := by nlinarith only [x2,y2]
  have scaled := mul_le_mul_of_nonneg_right product diff
  have cancel := congrArg (fun z : ℝ => y*z) identity
  have numerator : y≤4*(n:ℝ)*(y-x) := by nlinarith only [scaled,cancel]
  change 1/((n:ℝ)*x)≤4*(1/x-1/y)
  apply (div_le_iff₀ (show 0<(n:ℝ)*x by positivity)).mpr
  have normalize : 4*(1/x-1/y)*((n:ℝ)*x)=4*(n:ℝ)*(y-x)/y := by
    field_simp
    <;> ring
  rw [normalize]
  exact (le_div_iff₀ yp).mpr (by simpa only [one_mul] using numerator)

theorem criticalSurvival_corrected_increasing (n : Nat) (np : 0<n) :
    criticalSurvival n 0-4*criticalExitDensityConstant/Real.sqrt n≤
      criticalSurvival (n+1) 0-4*criticalExitDensityConstant/Real.sqrt (n+1:ℝ) := by
  have cp := criticalExitDensityConstant_pos
  have density := criticalNextExit_density n
  have dp : 0<(n:ℝ)*Real.sqrt n := by
    have nr : (0:ℝ)<n := by exact_mod_cast np
    positivity
  have divided : criticalNextExit n 0≤criticalExitDensityConstant/((n:ℝ)*Real.sqrt n) := by
    apply (le_div_iff₀ dp).mpr
    nlinarith only [density]
  have kernel := mul_le_mul_of_nonneg_left (inverse_sqrt_step n np) cp.le
  have exact := criticalSurvival_sub_succ n 0 (by norm_num)
  have upper : criticalSurvival n 0-criticalSurvival (n+1) 0≤
      4*criticalExitDensityConstant/Real.sqrt n-4*criticalExitDensityConstant/Real.sqrt (n+1:ℝ) := by
    calc
      _ = criticalNextExit n 0 := exact
      _ ≤ criticalExitDensityConstant/((n:ℝ)*Real.sqrt n) := divided
      _ ≤ criticalExitDensityConstant*(4*(1/Real.sqrt n-1/Real.sqrt (n+1:ℝ))) := by simpa only [mul_one_div] using kernel
      _ = _ := by ring
  linarith

/-- Sharp square-root survival bound on the same real target prefixes,
from first-stop density and the proved zero limit. -/
theorem criticalSurvival_sqrt_upper (n : Nat) :
    criticalSurvival n 0*Real.sqrt n≤4*criticalExitDensityConstant := by
  have cp := criticalExitDensityConstant_pos
  by_cases nz : n=0
  · subst n
    simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero]
    positivity
  have np : 0<n := by omega
  let Q (N : Nat) : ℝ := criticalSurvival N 0-4*criticalExitDensityConstant/Real.sqrt N
  have inverseRoot : Tendsto (fun N : Nat => (Real.sqrt (N:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have limit : Tendsto Q atTop (𝓝 0) := by
    simpa only [Q,div_eq_mul_inv,mul_zero,sub_zero] using
      criticalSurvival_tendsto_zero.sub (tendsto_const_nhds.mul inverseRoot)
  have increasing : ∀ N,n≤N → Q n≤Q N := by
    intro N bound
    induction N,bound using Nat.le_induction with
    | base => exact le_refl _
    | succ N bound ih =>
      apply ih.trans
      simpa only [Q,Nat.cast_add,Nat.cast_one] using criticalSurvival_corrected_increasing N (by omega)
  have eventually : ∀ᶠ N : Nat in atTop, Q n-Q N≤0 := by
    filter_upwards [eventually_ge_atTop n] with N bound
    have h := increasing N bound
    linarith
  have bounded : Q n≤0 := by
    have h := le_of_tendsto (tendsto_const_nhds.sub limit) eventually
    simpa only [sub_zero] using h
  have rootPos : 0<Real.sqrt (n:ℝ) := by
    have nr : (0:ℝ)<n := by exact_mod_cast np
    positivity
  apply (le_div_iff₀ rootPos).mp
  dsimp [Q] at bounded
  linarith

end
end WAVLTree
