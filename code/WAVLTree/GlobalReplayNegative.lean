import WAVLTree.GlobalReplayStatistics

namespace WAVLTree
noncomputable section

def replayNegativePenalty (b : ℝ) : ℝ := max (-b) 0+(max (-b) 0)^2

def replayNegativeConstant : ℝ := (criticalCreditLog/2)⁻¹+2*((criticalCreditLog/2)⁻¹)^2

theorem replayNegativeConstant_positive : 0<replayNegativeConstant := by
  unfold replayNegativeConstant
  have h := criticalCreditLog_pos
  positivity

theorem replayNegativePenalty_nonnegative (b : ℝ) : 0≤replayNegativePenalty b := by
  unfold replayNegativePenalty
  exact add_nonneg (le_max_right _ _) (sq_nonneg _)

theorem replayNegativePenalty_half_exp (b : ℝ) :
    replayNegativePenalty b≤replayNegativeConstant*Real.exp (-(criticalCreditLog*b)/2) := by
  by_cases pos : 0≤b
  · have z : max (-b) 0=0 := max_eq_right (by linarith)
    simp only [replayNegativePenalty,z,zero_add,zero_pow (by omega : 2≠0)]
    exact mul_nonneg replayNegativeConstant_positive.le (Real.exp_pos _).le
  · have neg : b<0 := lt_of_not_ge pos
    let u := -b
    let a := criticalCreditLog/2
    have up : 0≤u := by dsimp [u]; linarith
    have ap : 0<a := by dsimp [a]; linarith [criticalCreditLog_pos]
    have ainv : 0≤a⁻¹ := inv_nonneg.mpr ap.le
    have linear : a*u≤Real.exp (a*u) := by linarith [Real.add_one_le_exp (a*u)]
    have taylor := Real.sum_le_exp_of_nonneg (mul_nonneg ap.le up) 3
    norm_num [Finset.sum_range_succ] at taylor
    have square : (a*u)^2≤2*Real.exp (a*u) := by nlinarith only [taylor,up,ap]
    have ll := mul_le_mul_of_nonneg_left linear ainv
    have ss := mul_le_mul_of_nonneg_left square (sq_nonneg a⁻¹)
    have cancel1 : a⁻¹*(a*u)=u := by field_simp
    have cancel2 : a⁻¹^2*(a*u)^2=u^2 := by field_simp
    rw [cancel1] at ll
    rw [cancel2] at ss
    have target := add_le_add ll ss
    have z : max (-b) 0=u := max_eq_left up
    unfold replayNegativePenalty replayNegativeConstant
    rw [z,show -(criticalCreditLog*b)/2=a*u by dsimp [a,u]; ring]
    change u+u^2≤(a⁻¹+2*a⁻¹^2)*Real.exp (a*u)
    nlinarith only [target]

theorem replayNegativePenalty_exp (b : ℝ) :
    replayNegativePenalty b≤replayNegativeConstant*Real.exp (-(criticalCreditLog*b)) := by
  by_cases pos : 0≤b
  · have z : max (-b) 0=0 := max_eq_right (by linarith)
    simp only [replayNegativePenalty,z,zero_add,zero_pow (by omega : 2≠0)]
    exact mul_nonneg replayNegativeConstant_positive.le (Real.exp_pos _).le
  · have h := replayNegativePenalty_half_exp b
    have powers : Real.exp (-(criticalCreditLog*b)/2)≤Real.exp (-(criticalCreditLog*b)) := by
      apply Real.exp_le_exp.mpr
      have nonneg : 0≤-(criticalCreditLog*b) := by nlinarith [criticalCreditLog_pos]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_left powers replayNegativeConstant_positive.le)

def replayStrictContraction : ℝ := Real.sqrt ((3:ℝ)/4)
def replayPenaltyBudget : ℝ := replayNegativeConstant/(1-replayStrictContraction)

theorem replayStrictContraction_bounds : 0≤replayStrictContraction ∧ replayStrictContraction<1 := by
  constructor
  · exact Real.sqrt_nonneg _
  · unfold replayStrictContraction
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem replayPenaltyBudget_positive : 0<replayPenaltyBudget :=
  div_pos replayNegativeConstant_positive (by linarith [replayStrictContraction_bounds.2])

theorem replayPenaltyBudget_identity :
    replayPenaltyBudget*replayStrictContraction+replayNegativeConstant=replayPenaltyBudget := by
  have nonzero : 1-replayStrictContraction≠0 := by linarith [replayStrictContraction_bounds.2]
  unfold replayPenaltyBudget
  field_simp
  <;> ring

/-- Expected total negative first and second credit at all strict original
nodes, using the same real-target edge probabilities. -/
def globalReplayNegative : Tree→ℝ→ℝ→ℝ
  | .nil,_,_ => 0
  | .node key rank l r,b,R =>
    if R≤b then 0 else
      let e := actualReplayEdges key rank l r
      e.1.probability*globalReplayNegative l (b+e.1.credit) R+
      e.2.probability*globalReplayNegative r (b+e.2.credit) R+
      if replayBalanced rank l r then 0 else replayNegativePenalty b

theorem globalReplayNegative_nonnegative (t : Tree) (b R : ℝ) : 0≤globalReplayNegative t b R := by
  induction t generalizing b with
  | nil => rfl
  | node key rank l r il ir =>
    rw [globalReplayNegative]
    split
    · rfl
    · dsimp only
      apply add_nonneg
      · exact add_nonneg (mul_nonneg (ReplayEdgeKind.probability_positive _).le (il _))
          (mul_nonneg (ReplayEdgeKind.probability_positive _).le (ir _))
      · split
        · rfl
        · exact replayNegativePenalty_nonnegative b

/-- The exact joint rank/NIL budget controls all negative excursions at once. -/
theorem globalReplayNegative_bound {t : Tree} (ht : RankWAVL t) (b R : ℝ) :
    globalReplayNegative t b R≤
      replayPenaltyBudget*Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity t) := by
  induction ht generalizing b with
  | nil =>
    simp only [globalReplayNegative]
    exact mul_nonneg (mul_nonneg replayPenaltyBudget_positive.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    by_cases hit : R≤b
    · rw [globalReplayNegative,ite_eq_left hit]
      exact mul_nonneg (mul_nonneg replayPenaltyBudget_positive.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    · let e := actualReplayEdges key rank l r
      have left := mul_le_mul_of_nonneg_left (il (b+e.1.credit)) e.1.probability_positive.le
      have right := mul_le_mul_of_nonneg_left (ir (b+e.2.credit)) e.2.probability_positive.le
      have combined := actualReplay_half_density valid b
      have scaled := mul_le_mul_of_nonneg_left combined replayPenaltyBudget_positive.le
      have children : e.1.probability*globalReplayNegative l (b+e.1.credit) R+
          e.2.probability*globalReplayNegative r (b+e.2.credit) R≤
          replayPenaltyBudget*Real.exp (-(criticalCreditLog*b)/2)*
            Real.sqrt (e.1.probability+e.2.probability)*Real.sqrt (rankSlotDensity (.node key rank l r)) := by
        nlinarith only [left,right,scaled]
      rw [globalReplayNegative,ite_eq_right hit]
      change e.1.probability*globalReplayNegative l (b+e.1.credit) R+
        e.2.probability*globalReplayNegative r (b+e.2.credit) R+
        (if replayBalanced rank l r then 0 else replayNegativePenalty b)≤_
      by_cases balanced : replayBalanced rank l r
      · rw [ite_eq_left balanced,add_zero]
        have edges := actualReplayEdges_balanced (key:=key) balanced
        have total : e.1.probability+e.2.probability=1 := by
          dsimp [e]
          rw [edges]
          exact critical_balanced_branch_statistics.1
        simpa only [total,Real.sqrt_one,mul_one] using children
      · rw [ite_eq_right balanced]
        have strict := (actualReplayEdges_strict (key:=key) balanced).1
        have sqbound : Real.sqrt (e.1.probability+e.2.probability)≤replayStrictContraction :=
          Real.sqrt_le_sqrt strict
        have density : 1≤Real.sqrt (rankSlotDensity (.node key rank l r)) := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (rankSlotDensity_ge_one valid)
        have penalty := replayNegativePenalty_half_exp b
        have enlarge := mul_le_mul_of_nonneg_left density
          (mul_nonneg replayNegativeConstant_positive.le (Real.exp_pos (-(criticalCreditLog*b)/2)).le)
        have contraction := mul_le_mul_of_nonneg_right sqbound
          (mul_nonneg (mul_nonneg replayPenaltyBudget_positive.le (Real.exp_pos (-(criticalCreditLog*b)/2)).le)
            (Real.sqrt_nonneg (rankSlotDensity (.node key rank l r))))
        have identity := congrArg (fun z : ℝ => z*Real.exp (-(criticalCreditLog*b)/2)*
            Real.sqrt (rankSlotDensity (.node key rank l r))) replayPenaltyBudget_identity
        nlinarith only [children,penalty,enlarge,contraction,identity]

theorem globalReplayNegative_root {t : Tree} (ht : RankWAVL t) (R : ℝ) :
    globalReplayNegative t 0 R≤replayPenaltyBudget*rankSlotDensity t := by
  have bound := globalReplayNegative_bound ht 0 R
  have density := rankSlotDensity_ge_one ht
  have sqrt : Real.sqrt (rankSlotDensity t)≤rankSlotDensity t := by
    have sq := Real.sq_sqrt (rankSlotDensity_positive t).le
    have sn := Real.sqrt_nonneg (rankSlotDensity t)
    nlinarith only [sq,sn,density]
  simp only [mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left sqrt replayPenaltyBudget_positive.le)

end
end WAVLTree
