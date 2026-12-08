import WAVLTree.CriticalConstantDensity
import WAVLTree.CriticalBallotWords

namespace WAVLTree
noncomputable section
open Finset

def criticalPrefixRankBudget (d : Nat) (b : ℝ) : ℝ :=
  ∑ j∈range d,((criticalPrefixes j b).card:ℝ)/(Real.sqrt 2)^j

theorem criticalPrefixes_card_succ (d : Nat) (b : ℝ) :
    ((criticalPrefixes (d+1) b).card:ℝ)=((criticalPrefixes d (b+criticalTheta)).card:ℝ)+
      if 1-criticalTheta≤b then ((criticalPrefixes d (b-(1-criticalTheta))).card:ℝ) else 0 := by
  rw [criticalPrefixes]
  by_cases allowed : 1-criticalTheta≤b
  · rw [ite_eq_left allowed,card_union_of_disjoint (ballotPrefixes_disjoint _ _),
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),ite_eq_left allowed]
    push_cast <;> rfl
  · rw [ite_eq_right allowed,union_empty,
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),ite_eq_right allowed,add_zero]

theorem criticalPrefixRankBudget_nonnegative (d : Nat) (b : ℝ) : 0≤criticalPrefixRankBudget d b := by
  apply sum_nonneg
  intro j hj
  positivity

theorem criticalPrefixRankBudget_succ (d : Nat) (b : ℝ) :
    Real.sqrt 2*criticalPrefixRankBudget (d+1) b=
      Real.sqrt 2+criticalPrefixRankBudget d (b+criticalTheta)+
        if 1-criticalTheta≤b then criticalPrefixRankBudget d (b-(1-criticalTheta)) else 0 := by
  have root : Real.sqrt (2:ℝ)≠0 := by positivity
  have step (j : Nat) :
      ((criticalPrefixes (j+1) b).card:ℝ)/(Real.sqrt 2)^(j+1)=
      (((criticalPrefixes j (b+criticalTheta)).card:ℝ)/(Real.sqrt 2)^j+
        if 1-criticalTheta≤b then ((criticalPrefixes j (b-(1-criticalTheta))).card:ℝ)/(Real.sqrt 2)^j else 0)/Real.sqrt 2 := by
    rw [criticalPrefixes_card_succ,pow_succ]
    split_ifs <;> field_simp <;> ring
  unfold criticalPrefixRankBudget
  rw [sum_range_succ']
  have zeroCard : (criticalPrefixes 0 b).card=1 := by simp [criticalPrefixes]
  simp only [zeroCard,Nat.cast_one,pow_zero,div_one]
  simp_rw [step]
  by_cases allowed : 1-criticalTheta≤b
  · simp only [ite_eq_left allowed]
    rw [←sum_div,sum_add_distrib]
    field_simp
    <;> ring
  · simp only [ite_eq_right allowed,add_zero]
    rw [←sum_div]
    field_simp
    <;> ring

def criticalPrefixBudgetShift : ℝ := Real.sqrt 2+1
def criticalPrefixBudgetConstant : ℝ := criticalFillConstant*criticalPrefixBudgetShift

theorem criticalPrefixBudgetShift_positive : 0<criticalPrefixBudgetShift := by
  unfold criticalPrefixBudgetShift
  positivity

theorem criticalPrefixBudgetConstant_positive : 0<criticalPrefixBudgetConstant := by
  unfold criticalPrefixBudgetConstant
  exact mul_pos (by linarith [criticalFillConstant_ge_two]) criticalPrefixBudgetShift_positive

theorem criticalPrefixRankBudget_bound (d : Nat) (b : ℝ) (bp : 0≤b) :
    criticalPrefixRankBudget d b≤criticalPrefixBudgetConstant*criticalCreditWeight b-criticalPrefixBudgetShift := by
  have root : 0<Real.sqrt (2:ℝ) := by positivity
  have shift : (Real.sqrt 2-1)*criticalPrefixBudgetShift=1 := by
    unfold criticalPrefixBudgetShift
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have pay : (2-Real.sqrt 2)*criticalPrefixBudgetShift=Real.sqrt 2 := by
    unfold criticalPrefixBudgetShift
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have Dp := criticalPrefixBudgetShift_positive
  have Kp := criticalPrefixBudgetConstant_positive
  have theta := criticalTheta_bounds
  induction d generalizing b with
  | zero =>
    have fill := mul_le_mul_of_nonneg_right criticalFillConstant_ge_two Dp.le
    change 2*criticalPrefixBudgetShift≤criticalPrefixBudgetConstant at fill
    have weight := mul_le_mul_of_nonneg_left (criticalCreditWeight_one_le bp) Kp.le
    simp only [criticalPrefixRankBudget,sum_range_zero]
    nlinarith only [fill,weight,Dp]
  | succ d ih =>
    have left := ih (b+criticalTheta) (by linarith)
    have recurrence := criticalPrefixRankBudget_succ d b
    have credits := congrArg (fun z : ℝ => criticalPrefixBudgetConstant*z) (criticalCredit_split b)
    apply (mul_le_mul_iff_right₀ root).mp
    by_cases allowed : 1-criticalTheta≤b
    · rw [ite_eq_left allowed] at recurrence
      have right := ih (b-(1-criticalTheta)) (by linarith)
      nlinarith only [left,right,recurrence,credits,pay]
    · rw [ite_eq_right allowed,add_zero] at recurrence
      have paid := congrArg (fun z : ℝ => criticalPrefixBudgetShift*z) (criticalFillConstant_balance b)
      have weight := mul_le_mul_of_nonneg_left (criticalCreditWeight_one_le bp)
        (show 0≤2*criticalPrefixBudgetShift by positivity)
      have missing : criticalPrefixBudgetShift≤criticalPrefixBudgetConstant*criticalCreditWeight (b-(1-criticalTheta)) := by
        unfold criticalPrefixBudgetConstant
        nlinarith only [paid,weight,Dp]
      nlinarith only [left,recurrence,credits,pay,missing]

end
end WAVLTree
