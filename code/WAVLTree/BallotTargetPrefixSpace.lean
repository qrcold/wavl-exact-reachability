import WAVLTree.CriticalPrefixRankBudget

namespace WAVLTree
noncomputable section

/-- Actual minimal-rank fillers are charged together with every active
original prefix. This is a size bound for the old input target generator. -/
theorem criticalBallotTarget_prefix_space (h d : Nat) (b : ℝ) (lo hi : Option Rat) :
    (size (criticalBallotTarget h d b lo hi)+1:ℝ)≤
      2*(Real.sqrt 2)^h*(1+criticalPrefixRankBudget d b) := by
  have root : 0<Real.sqrt (2:ℝ) := by positivity
  have rootOne : 1≤Real.sqrt (2:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  induction d generalizing h b lo hi with
  | zero =>
    simpa only [criticalBallotTarget,criticalPrefixRankBudget,Finset.sum_range_zero,add_zero,mul_one] using ballotFill_size_bound h lo hi
  | succ d ih =>
    cases h with
    | zero =>
      have budget := criticalPrefixRankBudget_nonnegative (d+1) b
      simp only [criticalBallotTarget,size,Nat.cast_zero,zero_add,pow_zero,mul_one]
      linarith
    | succ h =>
      let key := freshAux lo hi
      have left := ih h (b+criticalTheta) lo (some key)
      have equation := congrArg (fun x : ℝ => 2*(Real.sqrt 2)^h*x) (criticalPrefixRankBudget_succ d b)
      have room := mul_le_mul_of_nonneg_left rootOne (show 0≤4*(Real.sqrt 2)^h by positivity)
      by_cases allowed : 1-criticalTheta≤b
      · have right := ih h (b-(1-criticalTheta)) (some key) hi
        rw [ite_eq_left allowed] at equation
        simp only [criticalBallotTarget,ite_eq_left allowed,size,Nat.cast_add,Nat.cast_one,
          pow_succ (Real.sqrt 2) h]
        dsimp [key] at left right
        nlinarith only [left,right,equation,room]
      · have right := ballotFill_size_bound h (some key) hi
        rw [ite_eq_right allowed,add_zero] at equation
        simp only [criticalBallotTarget,ite_eq_right allowed,size,Nat.cast_add,Nat.cast_one,
          pow_succ (Real.sqrt 2) h]
        dsimp [key] at left right
        nlinarith only [left,right,equation,room]

end
end WAVLTree
