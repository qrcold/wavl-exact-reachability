import WAVLTree.CriticalExitDensity

namespace WAVLTree
noncomputable section
open Finset Filter Topology

/-- High endpoints are paid by the first moment, and low endpoints by
the already proved whole-frontier density. This keeps their joint budget. -/
theorem criticalSurvival_two_scale (n : Nat) (np : 0<n) (R : ℝ) (Rp : 0≤R) :
    criticalSurvival n 0≤criticalFrontierDensityConstant*criticalCreditWeight R/(n:ℝ)+1/(R+1) := by
  let A : ℝ := criticalCreditWeight R/(Real.sqrt 2)^n
  have denominator : 0<R+1 := by linarith
  have powPos : 0<(Real.sqrt 2)^n := by positivity
  have weightPos : 0<criticalCreditWeight R := Real.exp_pos _
  have Ap : 0<A := div_pos weightPos powPos
  have each (w : List Bool) (hw : w∈criticalPrefixes n 0) :
      criticalPathProbability w≤A+criticalPathProbability w*(criticalBalance w+1)/(R+1) := by
    obtain ⟨hl,hg⟩ := (criticalPrefixes_mem n 0 (by norm_num) w).mp hw
    have endpoint := hg n (by rw [hl]; simp)
    rw [show w.take n=w by rw [←hl,List.take_length],neg_zero] at endpoint
    have pp := criticalPathProbability_positive w
    by_cases low : criticalBalance w≤R
    · have identity := criticalPathProbability_credit w
      rw [hl] at identity
      have monotone := criticalCreditWeight_monotone low
      have bounded : criticalPathProbability w≤A := by
        apply (le_div_iff₀ powPos).mpr
        exact identity.le.trans monotone
      have paid : 0≤criticalPathProbability w*(criticalBalance w+1)/(R+1) := by positivity
      linarith
    · have high : R≤criticalBalance w := le_of_not_ge low
      have product := mul_le_mul_of_nonneg_left (show R+1≤criticalBalance w+1 by linarith) pp.le
      have bounded : criticalPathProbability w≤criticalPathProbability w*(criticalBalance w+1)/(R+1) :=
        (le_div_iff₀ denominator).mpr product
      linarith
  have summed := sum_le_sum each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div] at summed
  have combined : criticalSurvival n 0≤((criticalPrefixes n 0).card:ℝ)*A+criticalPositiveMoment n 0/(R+1) := by
    simpa only [criticalSurvival,criticalPositiveMoment,criticalPrefixExpectation,zero_add,mul_one] using summed
  have moment : criticalPositiveMoment n 0≤1 := by simpa using criticalPositiveMoment_bound n 0 (by norm_num)
  have reduced := div_le_div_of_nonneg_right moment denominator.le
  have pre : criticalSurvival n 0≤((criticalPrefixes n 0).card:ℝ)*A+1/(R+1) := by linarith only [combined,reduced]
  have density := criticalPrefixes_density_upper n
  have dp : 0<(n:ℝ)*Real.sqrt n := by
    have nr : (0:ℝ)<n := by exact_mod_cast np
    positivity
  have scaled := mul_le_mul_of_nonneg_right density (show 0≤A by positivity)
  have cancel : criticalFrontierDensityConstant*(Real.sqrt 2)^n*A=
      criticalFrontierDensityConstant*criticalCreditWeight R := by dsimp [A]; field_simp
  rw [cancel] at scaled
  have divided : ((criticalPrefixes n 0).card:ℝ)*A≤
      criticalFrontierDensityConstant*criticalCreditWeight R/((n:ℝ)*Real.sqrt n) := by
    apply (le_div_iff₀ dp).mpr
    nlinarith only [scaled]
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have root : 1≤Real.sqrt (n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by exact_mod_cast np)
  have dn : (n:ℝ)≤(n:ℝ)*Real.sqrt n := by nlinarith
  have cp := criticalFrontierDensityConstant_pos
  have ratio := div_le_div_of_nonneg_left (show 0≤criticalFrontierDensityConstant*criticalCreditWeight R by positivity) nr dn
  exact pre.trans (by linarith only [divided.trans ratio])

/-- Eventual extinction of the finite accepted-prefix weight, proved
from explicit finite budgets; no external random-walk premise is used. -/
theorem criticalSurvival_tendsto_zero : Tendsto (fun n : Nat => criticalSurvival n 0) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro epsilon ep
  obtain ⟨R,hR⟩ := exists_nat_gt ((2:ℝ)/epsilon)
  have Rp : (0:ℝ)≤R := by positivity
  have denominator : 0<(R:ℝ)+1 := by positivity
  have small : 1/((R:ℝ)+1)<epsilon/2 := by
    have doubled : (2:ℝ)<epsilon*(R:ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ ep).mp hR
    apply (div_lt_iff₀ denominator).mpr
    nlinarith
  let C : ℝ := criticalFrontierDensityConstant*criticalCreditWeight R
  have cp : 0<C := by
    have h := criticalFrontierDensityConstant_pos
    have w : 0<criticalCreditWeight R := Real.exp_pos _
    exact mul_pos h w
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/epsilon)
  refine ⟨N+1,?_⟩
  intro n hn
  have np : 0<n := by omega
  have NR : (N:ℝ)<n := by exact_mod_cast (show N<n by omega)
  have nR : 0<(n:ℝ) := by exact_mod_cast np
  have bound : C/(n:ℝ)<epsilon/2 := by
    apply (div_lt_iff₀ nR).mpr
    have h : 2*C<epsilon*(N:ℝ) := by simpa only [mul_comm] using (div_lt_iff₀ ep).mp hN
    have mul := mul_lt_mul_of_pos_left NR ep
    nlinarith
  have total := criticalSurvival_two_scale n np R Rp
  have positive := criticalSurvival_nonnegative n 0 (by norm_num)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg positive]
  change criticalSurvival n 0<epsilon
  dsimp [C] at bound
  linarith

end
end WAVLTree
