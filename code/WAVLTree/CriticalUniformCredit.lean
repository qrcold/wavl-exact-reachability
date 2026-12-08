import WAVLTree.StoppedPrefixAnalysis

namespace WAVLTree
noncomputable section
open Filter Topology

def criticalSurvivalExtended (n : Nat) (b : ℝ) : ℝ :=
  if 0≤b then criticalSurvival n b else 0

theorem criticalSurvivalExtended_nonnegative (n : Nat) (b : ℝ) : 0≤criticalSurvivalExtended n b := by
  unfold criticalSurvivalExtended
  split
  · exact criticalSurvival_nonnegative n b (by assumption)
  · exact le_refl _

theorem criticalSurvivalExtended_step (n : Nat) (b : ℝ) (bp : 0≤b) :
    (1-criticalTheta)*criticalSurvivalExtended n (b+criticalTheta)+
      criticalTheta*criticalSurvivalExtended n (b-(1-criticalTheta))=criticalSurvival (n+1) b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  rw [criticalSurvival_succ]
  unfold criticalSurvivalExtended
  rw [ite_eq_left (by linarith : 0≤b+criticalTheta)]
  by_cases allowed : 1-criticalTheta≤b
  · rw [ite_eq_left (by linarith : 0≤b-(1-criticalTheta)),ite_eq_left allowed]
  · rw [ite_eq_right (by linarith : ¬0≤b-(1-criticalTheta)),ite_eq_right allowed,mul_zero]

theorem criticalHitUpper_survival_comparison (n M : Nat) (B : ℝ) (Bp : 0<B) :
    criticalSurvival n B*criticalHitUpper M 0 B≤criticalSurvival n 0 := by
  have pn := criticalSurvival_nonnegative n B Bp.le
  have point (x : ℝ) : criticalSurvival n B*(if B≤x then (1:ℝ) else 0)≤criticalSurvivalExtended n x := by
    by_cases hit : B≤x
    · rw [ite_eq_left hit,mul_one,criticalSurvivalExtended,ite_eq_left (by linarith : 0≤x)]
      exact criticalSurvival_credit_monotone n B x Bp.le hit
    · rw [ite_eq_right hit,mul_zero]
      exact criticalSurvivalExtended_nonnegative n x
  have lower := criticalStopped_monotone M 0 B
    (fun x => criticalSurvival n B*(if B≤x then 1 else 0)) (criticalSurvivalExtended n) point
  rw [criticalStopped_scale] at lower
  change criticalSurvival n B*criticalHitUpper M 0 B≤
    criticalStoppedExpectation M 0 B (criticalSurvivalExtended n) at lower
  have upper := criticalStopped_superharmonic M 0 B (criticalSurvivalExtended n) (by
    intro x xp xb
    rw [criticalSurvivalExtended_step n x xp,criticalSurvivalExtended,ite_eq_left xp]
    exact criticalSurvival_decreasing n x xp)
  have ext0 : criticalSurvivalExtended n 0=criticalSurvival n 0 := by simp [criticalSurvivalExtended]
  rw [ext0] at upper
  exact lower.trans upper

/-- Finite mean preservation and the immediate negative step give the
gambler-ruin comparison needed for a LINEAR initial-credit bound. -/
theorem criticalSurvival_hitting_credit (n : Nat) (B : ℝ) (Bp : 0<B) :
    criticalTheta*(1-criticalTheta)*criticalSurvival n B≤
      (B+criticalTheta)*criticalSurvival n 0 := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have pn := criticalSurvival_nonnegative n B Bp.le
  have comparison : ∀ᶠ M : Nat in atTop,
      criticalTheta*(1-criticalTheta)*criticalSurvival n B-
        B*criticalStillInside M 0 B*criticalSurvival n B≤(B+criticalTheta)*criticalSurvival n 0 := by
    filter_upwards [eventually_ge_atTop (1:Nat)] with M hM
    have budget := criticalHitUpper_finite_budget (M-1) B Bp
    rw [Nat.sub_add_cancel hM] at budget
    have paid := mul_le_mul_of_nonneg_right budget pn
    have hit := criticalHitUpper_survival_comparison n M B Bp
    have bounded := mul_le_mul_of_nonneg_left hit (show 0≤B+criticalTheta by linarith)
    nlinarith only [paid,bounded]
  have inside := criticalStillInside_tendsto_zero B
  have limit : Tendsto (fun M : Nat => criticalTheta*(1-criticalTheta)*criticalSurvival n B-
      B*criticalStillInside M 0 B*criticalSurvival n B) atTop
      (𝓝 (criticalTheta*(1-criticalTheta)*criticalSurvival n B)) := by
    simpa only [mul_zero,zero_mul,sub_zero] using
      (tendsto_const_nhds.sub ((tendsto_const_nhds.mul inside).mul tendsto_const_nhds))
  exact le_of_tendsto limit comparison

/-- Uniform square-root decay with a linear, rather than exponential,
dependence on actual initial path credit. -/
theorem criticalSurvival_linear_credit_sqrt (n : Nat) (b : ℝ) (bp : 0≤b) :
    criticalTheta*(1-criticalTheta)*criticalSurvival n b*Real.sqrt n≤
      4*criticalExitDensityConstant*(b+1) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have p0 := criticalSurvival_nonnegative n 0 (by norm_num)
  have base : criticalTheta*(1-criticalTheta)*criticalSurvival n b≤(b+1)*criticalSurvival n 0 := by
    by_cases positive : 0<b
    · have hitting := criticalSurvival_hitting_credit n b positive
      have coefficient := mul_le_mul_of_nonneg_right (show b+criticalTheta≤b+1 by linarith [criticalTheta_bounds.2]) p0
      exact hitting.trans coefficient
    · have equal : b=0 := by linarith
      subst b
      have mu : criticalTheta*(1-criticalTheta)≤1 := by nlinarith [sq_nonneg criticalTheta]
      have scaled := mul_le_mul_of_nonneg_right mu p0
      simpa only [zero_add,one_mul] using scaled
  have paid := mul_le_mul_of_nonneg_right base (Real.sqrt_nonneg (n:ℝ))
  have global := mul_le_mul_of_nonneg_left (criticalSurvival_sqrt_upper n) (show 0≤b+1 by linarith)
  nlinarith only [paid,global]

end
end WAVLTree
