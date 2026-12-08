import WAVLTree.StrictReplayCounts
import WAVLTree.CenteredBallotDecay

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def strictReplayEndpointMass (t : Tree) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) : ℝ :=
  ∑ w∈centeredWordUniverse n,strictReplayWordMass t w C b A*
    (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
      b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)

theorem strictReplayEndpointMass_nonnegative (t : Tree) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) :
    0≤strictReplayEndpointMass t n C b A y W := by
  apply sum_nonneg
  intro w hw
  apply mul_nonneg (strictReplayWordMass_nonnegative t w C b A)
  split_ifs <;> norm_num

theorem strictReplayEndpointMass_ballot (t : Tree) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) :
    strictReplayEndpointMass t n C b A y W≤
      centeredEndpointMass criticalTheta n (b+A) (y+A-C.credit) W := by
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
  unfold strictReplayEndpointMass centeredEndpointMass
  apply sum_le_sum
  intro w hw
  have weight := centeredWordProbability_nonnegative criticalTheta tp t1 w
  by_cases endpoint : y≤b+centeredWordBalance criticalTheta w+C.credit ∧
      b+centeredWordBalance criticalTheta w+C.credit≤y+W
  · rw [ite_eq_left endpoint,mul_one]
    by_cases good : centeredWordFrom criticalTheta (b+A) w
    · have conditions : centeredWordFrom criticalTheta (b+A) w ∧
          y+A-C.credit≤b+A+centeredWordBalance criticalTheta w ∧
          b+A+centeredWordBalance criticalTheta w≤y+A-C.credit+W := by
        refine ⟨good,?_,?_⟩ <;> linarith only [endpoint.1,endpoint.2]
      rw [ite_eq_left conditions,mul_one]
      exact strictReplayWordMass_word_bound t w C b A
    · rw [strictReplayWordMass_illegal t w C b A good]
      apply mul_nonneg weight
      split_ifs <;> norm_num
  · rw [ite_eq_right endpoint,mul_zero]
    apply mul_nonneg weight
    split_ifs <;> norm_num

theorem strictReplayEndpointMass_local (t : Tree) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat)
    (start : 0≤b+A) (ending : 0≤y+A) :
    strictReplayEndpointMass t n C b A y W*(n:ℝ)*Real.sqrt (n:ℝ)≤
      centeredBallotConstant criticalTheta*(b+A+1)*(y+A-C.credit+W+1)*(W+2) := by
  have mass := strictReplayEndpointMass_ballot t n C b A y W
  have scaled := mul_le_mul_of_nonneg_right mass
    (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n:ℝ)))
  have relative : 0≤y+A-C.credit := by linarith only [ending,C.credit_nonpositive]
  have ballot := centeredEndpointMass_local (p:=criticalTheta) (Or.inl rfl) n (b+A) (y+A-C.credit) W start relative
  nlinarith only [scaled,ballot]

theorem StrictReplayCounts.credit_lower (C : StrictReplayCounts) :
    -criticalStrictCreditBound*(C.total:ℝ)≤C.credit := by
  have bounds := critical_strict_credits_bounded.2
  have one := bounds .plainOne (by simp)
  have two := bounds .plainTwo (by simp)
  have cover := bounds .coveredLeft (by simp)
  have first := mul_le_mul_of_nonneg_left one.1 (show 0≤(C.one:ℝ) by positivity)
  have second := mul_le_mul_of_nonneg_left two.1 (show 0≤(C.two:ℝ) by positivity)
  have third := mul_le_mul_of_nonneg_left cover.1 (show 0≤(C.cover:ℝ) by positivity)
  simp only [ReplayEdgeKind.credit] at first second third
  unfold credit total
  push_cast
  nlinarith only [first,second,third]

theorem strictReplayEndpointMass_local_budget (t : Tree) (n : Nat) (C D : StrictReplayCounts)
    (below : D∈C.below) (b A y : ℝ) (W : Nat) (start : 0≤b+A) (ending : 0≤y+A) :
    strictReplayEndpointMass t n D b A y W*(n:ℝ)*Real.sqrt (n:ℝ)≤
      centeredBallotConstant criticalTheta*(b+A+1)*(y+A+criticalStrictCreditBound*C.total+W+1)*(W+2) := by
  have localBound := strictReplayEndpointMass_local t n D b A y W start ending
  have components := (StrictReplayCounts.below_mem C D).mp below
  have total : D.total≤C.total := by unfold StrictReplayCounts.total; omega
  have totalR : (D.total:ℝ)≤C.total := by exact_mod_cast total
  have paid := mul_le_mul_of_nonneg_left totalR critical_strict_credits_bounded.1.le
  have credit := D.credit_lower
  have factor : y+A-D.credit+W+1≤y+A+criticalStrictCreditBound*C.total+W+1 := by
    linarith only [paid,credit]
  have positive := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have scaled := mul_le_mul_of_nonneg_left factor
    (show 0≤centeredBallotConstant criticalTheta*(b+A+1)*(W+2) by positivity)
  nlinarith only [localBound,scaled]

end
end WAVLTree
