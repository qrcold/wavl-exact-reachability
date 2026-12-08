import WAVLTree.MarkedReplayClock

namespace WAVLTree
noncomputable section

def markedReplayPenaltyBudget : ℝ := replayNegativeConstant/(1-markedStrictContraction)

theorem markedReplayPenaltyBudget_positive : 0<markedReplayPenaltyBudget :=
  div_pos replayNegativeConstant_positive (by linarith [markedStrictContraction_bounds.2])

theorem markedReplayPenaltyBudget_identity :
    markedReplayPenaltyBudget*markedStrictContraction+replayNegativeConstant=markedReplayPenaltyBudget := by
  have gap : 1-markedStrictContraction≠0 := by linarith [markedStrictContraction_bounds.2]
  unfold markedReplayPenaltyBudget
  field_simp
  <;> ring

/-- Arbitrary fixed-clock stops and the actual NILs are paid by the same
half-exponential budget. Missing strict weight stops at nonnegative credit. -/
theorem markedReplay_terminal_half_bound {t : Tree} (ht : RankWAVL t) (n : Nat) (b R C : ℝ)
    (Cp : 0≤C) (f : ℝ→ℝ) (zeroPositive : ∀ x,0≤x → f x=0)
    (pointwise : ∀ x,f x≤C*Real.exp (-(criticalCreditLog*x)/2)) :
    markedReplayExpectation t n b R f≤C*Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity t) := by
  have boundary {u : Tree} (hu : RankWAVL u) (a : ℝ) :
      f a≤C*Real.exp (-(criticalCreditLog*a)/2)*Real.sqrt (rankSlotDensity u) := by
    have density : 1≤Real.sqrt (rankSlotDensity u) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (rankSlotDensity_ge_one hu)
    have paid := mul_le_mul_of_nonneg_left density (mul_nonneg Cp (Real.exp_pos (-(criticalCreditLog*a)/2)).le)
    exact (pointwise a).trans (by simpa only [mul_one] using paid)
  induction ht generalizing n b with
  | nil =>
    cases n <;> simpa only [markedReplayExpectation,rankSlotDensity_nil,Real.sqrt_one,mul_one] using pointwise b
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    cases n with
    | zero => simpa only [markedReplayExpectation] using boundary valid b
    | succ d =>
      by_cases hit : R≤b
      · simpa only [markedReplayExpectation,ite_eq_left hit] using boundary valid b
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit)) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit)) positive.2.le
        have combined := mul_le_mul_of_nonneg_left (markedReplay_half_density valid b) Cp
        have contraction := mul_le_mul_of_nonneg_right (markedReplayContraction_bounds rank l r).2
          (mul_nonneg (mul_nonneg Cp (Real.exp_pos (-(criticalCreditLog*b)/2)).le) (Real.sqrt_nonneg (rankSlotDensity (.node key rank l r))))
        rw [markedReplayExpectation,ite_eq_right hit]
        have killed := zeroPositive (max b 0) (le_max_right _ _)
        simp only [killed,mul_zero,add_zero]
        change q.1*markedReplayExpectation l next (b+e.1.credit) R f+
          q.2*markedReplayExpectation r next (b+e.2.credit) R f≤_
        nlinarith only [left,right,combined,contraction]

/-- All negative excursions at strict parents are paid at once, uniformly
in the remaining number of genuine 11 transitions and the upper barrier. -/
theorem markedReplayNegative_bound {t : Tree} (ht : RankWAVL t) (n : Nat) (b R : ℝ) :
    markedReplayNegative t n b R≤markedReplayPenaltyBudget*
      Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity t) := by
  have budgetPositive (u : Tree) (a : ℝ) :
      0≤markedReplayPenaltyBudget*Real.exp (-(criticalCreditLog*a)/2)*Real.sqrt (rankSlotDensity u) := by
    exact mul_nonneg (mul_nonneg markedReplayPenaltyBudget_positive.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  induction ht generalizing n b with
  | nil => cases n <;> exact budgetPositive .nil b
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    cases n with
    | zero => exact budgetPositive _ b
    | succ d =>
      by_cases hit : R≤b
      · simpa only [markedReplayNegative,ite_eq_left hit] using budgetPositive (.node key rank l r) b
      · let e := actualReplayEdges key rank l r
        let q := markedReplayWeights key rank l r
        let next := markedReplayNext rank l r d
        have positive := markedReplayWeights_positive key rank l r
        have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit)) positive.1.le
        have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit)) positive.2.le
        have combined := mul_le_mul_of_nonneg_left (markedReplay_half_density valid b)
          markedReplayPenaltyBudget_positive.le
        rw [markedReplayNegative,ite_eq_right hit]
        change q.1*markedReplayNegative l next (b+e.1.credit) R+
          q.2*markedReplayNegative r next (b+e.2.credit) R+
          (if replayBalanced rank l r then 0 else replayNegativePenalty b)≤_
        by_cases balanced : replayBalanced rank l r
        · rw [ite_eq_left balanced,add_zero]
          simp only [markedReplayContraction,ite_eq_left balanced,one_mul] at combined
          nlinarith only [left,right,combined]
        · rw [ite_eq_right balanced]
          simp only [markedReplayContraction,ite_eq_right balanced] at combined
          have density : 1≤Real.sqrt (rankSlotDensity (.node key rank l r)) := by
            simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (rankSlotDensity_ge_one valid)
          have penalty := replayNegativePenalty_half_exp b
          have enlarged := mul_le_mul_of_nonneg_left density
            (mul_nonneg replayNegativeConstant_positive.le (Real.exp_pos (-(criticalCreditLog*b)/2)).le)
          have paid := congrArg (fun z : ℝ => z*Real.exp (-(criticalCreditLog*b)/2)*
            Real.sqrt (rankSlotDensity (.node key rank l r))) markedReplayPenaltyBudget_identity
          nlinarith only [left,right,combined,penalty,enlarged,paid]

theorem markedReplay_negative_terminal {t : Tree} (ht : RankWAVL t) (n : Nat) (b R : ℝ) :
    markedReplayExpectation t n b R (fun x => max (-x) 0)≤
      replayNegativeConstant*Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity t) := by
  apply markedReplay_terminal_half_bound ht n b R replayNegativeConstant replayNegativeConstant_positive.le
  · intro x xp
    exact max_eq_right (by linarith)
  · intro x
    have penalty := replayNegativePenalty_half_exp x
    unfold replayNegativePenalty at penalty
    nlinarith only [penalty,sq_nonneg (max (-x) 0)]

end
end WAVLTree
