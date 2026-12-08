import WAVLTree.StrictReplayMidpoint

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def strictReplayEndpointBudget (C : StrictReplayCounts) (A y : ℝ) (W : Nat) : ℝ :=
  (C.below.card:ℝ)*centeredBallotConstant criticalTheta*
    (y+A+criticalStrictCreditBound*C.total+W+1)*(W+2)

theorem strictReplayEndpointBudget_nonnegative (C : StrictReplayCounts) (A y : ℝ) (W : Nat)
    (ending : 0≤y+A) : 0≤strictReplayEndpointBudget C A y W := by
  have cb := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have strict := critical_strict_credits_bounded.1.le
  unfold strictReplayEndpointBudget
  positivity

theorem strictReplayEndpointMass_sum_local (t : Tree) (d : Nat) (C : StrictReplayCounts)
    (b A y : ℝ) (W : Nat) (Ap : 0≤A) (ending : 0≤y+A) :
    (∑ D∈C.below,strictReplayEndpointMass t d D b A y W)*((d:ℝ)*Real.sqrt (d:ℝ))≤
      strictReplayEndpointBudget C A y W*(max b 0+A+1) := by
  have each (D : StrictReplayCounts) (below : D∈C.below) :
      strictReplayEndpointMass t d D b A y W*((d:ℝ)*Real.sqrt (d:ℝ))≤
        centeredBallotConstant criticalTheta*(max b 0+A+1)*
          (y+A+criticalStrictCreditBound*C.total+W+1)*(W+2) := by
    by_cases start : 0≤b+A
    · have localBound := strictReplayEndpointMass_local_budget t d C D below b A y W start ending
      have increase : b+A+1≤max b 0+A+1 := by linarith [le_max_left b 0]
      have cb := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
      have strict := critical_strict_credits_bounded.1.le
      have factor : 0≤centeredBallotConstant criticalTheta*
          (y+A+criticalStrictCreditBound*C.total+W+1)*(W+2) := by positivity
      have scaled := mul_le_mul_of_nonneg_left increase factor
      nlinarith only [localBound,scaled]
    · rw [strictReplayEndpointMass_negative _ _ _ _ _ _ _ (by linarith),zero_mul]
      have cb := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
      have strict := critical_strict_credits_bounded.1.le
      have maxp := le_max_right b 0
      positivity
  have paid := sum_le_sum each
  rw [←sum_mul,sum_const,nsmul_eq_mul] at paid
  unfold strictReplayEndpointBudget
  nlinarith only [paid]

/-- A genuine midpoint uses the SAME density budget for the two portions.
Unlike independent survival bounds, the leading constant does not grow
with the lower barrier A when A is at most the square root of the cut. -/
theorem strictReplayEndpointMass_joint_local {t : Tree} (ht : RankWAVL t)
    (a d : Nat) (ap : 0<a) (dp : 0<d) (C : StrictReplayCounts) (A y : ℝ) (W : Nat)
    (Ap : 0≤A) (small : A≤Real.sqrt (a:ℝ)) (ending : 0≤y+A) :
    strictReplayEndpointMass t (a+d) C 0 A y W*((d:ℝ)*Real.sqrt (d:ℝ))≤
      strictReplayEndpointBudget C A y W*markedReplayRelativeBudget*Real.sqrt (rankSlotDensity t) := by
  let scale : ℝ := (d:ℝ)*Real.sqrt (d:ℝ)
  let suffix : Tree→ℝ→ℝ := fun u b => ∑ D∈C.below,strictReplayEndpointMass u d D b A y W
  let relative : Tree→ℝ→ℝ := fun _ b => max b 0+A+1
  let K := strictReplayEndpointBudget C A y W
  have cut := strictReplayEndpointMass_midpoint t a d dp C 0 A y W
  have scaled := mul_le_mul_of_nonneg_right cut (show 0≤scale by dsimp [scale]; positivity)
  have pointwise (u : Tree) (b : ℝ) : scale*suffix u b≤K*relative u b := by
    have paid := strictReplayEndpointMass_sum_local u d C b A y W Ap ending
    dsimp [scale,suffix,K,relative]
    nlinarith only [paid]
  have compare := markedReplayFrontier_monotone t a 0 (fun u b => scale*suffix u b)
    (fun u b => K*relative u b) pointwise
  rw [markedReplayFrontier_smul,markedReplayFrontier_smul] at compare
  have relativeBound := markedReplayFrontier_relative_root ht a ap A Ap small
  have last := mul_le_mul_of_nonneg_left relativeBound (strictReplayEndpointBudget_nonnegative C A y W ending)
  change scale*markedReplayFrontier t a 0 suffix≤K*markedReplayFrontier t a 0 relative at compare
  change K*markedReplayFrontier t a 0 relative≤_ at last
  dsimp [scale,K] at scaled compare last ⊢
  nlinarith only [scaled,compare,last]

end
end WAVLTree
