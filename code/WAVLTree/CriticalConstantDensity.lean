import WAVLTree.WorstRecipeLength

namespace WAVLTree
noncomputable section

theorem criticalCreditWeight_add (a b : ℝ) :
    criticalCreditWeight (a+b)=criticalCreditWeight a*criticalCreditWeight b := by
  unfold criticalCreditWeight
  rw [add_mul,Real.exp_add]

def criticalFillConstant : ℝ := 2*criticalCreditWeight (1-criticalTheta)

theorem criticalFillConstant_ge_two : 2≤criticalFillConstant := by
  have ht := criticalTheta_bounds.2
  have w := criticalCreditWeight_one_le (show 0≤1-criticalTheta by linarith)
  unfold criticalFillConstant
  linarith

theorem criticalFillConstant_balance (b : ℝ) :
    criticalFillConstant*criticalCreditWeight (b-(1-criticalTheta))=2*criticalCreditWeight b := by
  unfold criticalFillConstant
  rw [mul_assoc,←criticalCreditWeight_add,
    show (1-criticalTheta)+(b-(1-criticalTheta))=b by ring]

/-- The early stops can be charged to the same harmonic boundary weight.
No factor proportional to active depth is necessary in target size. -/
theorem criticalBallotTarget_constant_density (h d : Nat) (b : ℝ) (hb : 0≤b)
    (lo hi : Option Rat) :
    (size (criticalBallotTarget h d b lo hi)+1:ℝ)≤
      criticalFillConstant*(Real.sqrt 2)^h*criticalCreditWeight b := by
  have Cge := criticalFillConstant_ge_two
  have Cp : 0<criticalFillConstant := by linarith
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have wp (b : ℝ) : 0<criticalCreditWeight b := Real.exp_pos _
  induction d generalizing h b lo hi with
  | zero =>
      have fill := ballotFill_size_bound h lo hi
      have weight := criticalCreditWeight_one_le hb
      have Cweight : 2≤criticalFillConstant*criticalCreditWeight b := by
        nlinarith [mul_le_mul_of_nonneg_left weight Cp.le]
      have scaled := mul_le_mul_of_nonneg_right Cweight (by positivity : 0≤(Real.sqrt 2)^h)
      simpa only [criticalBallotTarget] using fill.trans (by nlinarith)
  | succ d ih =>
      cases h with
      | zero =>
          have w := criticalCreditWeight_one_le hb
          simp only [criticalBallotTarget,size,Nat.cast_zero,zero_add,pow_zero,mul_one]
          nlinarith [mul_le_mul_of_nonneg_left w Cp.le]
      | succ h =>
          let key := freshAux lo hi
          have left := ih h (b+criticalTheta) (by linarith) lo (some key)
          have right : (size (if 1-criticalTheta≤b then
              criticalBallotTarget h d (b-(1-criticalTheta)) (some key) hi
              else ballotFill h (some key) hi)+1:ℝ)≤
              criticalFillConstant*(Real.sqrt 2)^h*criticalCreditWeight (b-(1-criticalTheta)) := by
            by_cases afford : 1-criticalTheta≤b
            · rw [ite_eq_left afford]
              exact ih h (b-(1-criticalTheta)) (by linarith) (some key) hi
            · rw [ite_eq_right afford]
              have fill := ballotFill_size_bound h (some key) hi
              have w := criticalCreditWeight_one_le hb
              have identity := criticalFillConstant_balance b
              have scaled := mul_le_mul_of_nonneg_left w (by positivity : 0≤2*(Real.sqrt 2)^h)
              nlinarith
          have sum := add_le_add left right
          rw [←mul_add,criticalCredit_split] at sum
          simp only [criticalBallotTarget,size,Nat.cast_add,Nat.cast_one,pow_succ (Real.sqrt 2) h]
          dsimp only [key] at sum
          nlinarith

theorem criticalBallotStress_constant_density (d : Nat) :
    (size (criticalBallotStress d)+1:ℝ)≤
      (criticalFillConstant+2)*(Real.sqrt 2)^(criticalBallotLevel d) := by
  have left := criticalBallotTarget_constant_density (criticalBallotLevel d) d 0 (by norm_num)
    none (some (freshAux none none))
  have right := ballotFill_size_bound (criticalBallotLevel d) (some (freshAux none none)) none
  simp only [criticalCreditWeight,zero_mul,Real.exp_zero,mul_one] at left
  simp only [criticalBallotStress,size,Nat.cast_add,Nat.cast_one]
  nlinarith

end
end WAVLTree
