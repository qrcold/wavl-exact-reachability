import WAVLTree.CriticalUniformCredit

namespace WAVLTree
noncomputable section

/-- The four kinds of actual original-target edge in the already proved
originalWalkAt recurrence. These are analysis labels, not tree operations. -/
inductive ReplayEdgeKind where
  | eligibleLeft | plainOne | plainTwo | coveredLeft
  deriving DecidableEq

def criticalCoverCredit : ℝ :=
  criticalHolderExponent*Real.log (2*criticalTilt)/criticalCreditLog

theorem criticalCoverCredit_negative : criticalCoverCredit<0 := by
  have pp : 0<criticalHolderExponent := by linarith [criticalHolderExponent_bounds.1]
  have sp := criticalTilt_pos
  have small : 2*criticalTilt<1 := by linarith [criticalTilt_bounds.2]
  have lp : Real.log (2*criticalTilt)<0 := Real.log_neg (by positivity) small
  unfold criticalCoverCredit
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pp lp) criticalCreditLog_pos

def ReplayEdgeKind.source : ReplayEdgeKind→ℝ
  | .eligibleLeft => criticalTilt+criticalTilt^2
  | .plainOne => criticalTilt
  | .plainTwo => criticalTilt^2
  | .coveredLeft => criticalTilt

def ReplayEdgeKind.rankCost : ReplayEdgeKind→ℝ
  | .eligibleLeft | .plainOne => (Real.sqrt 2)⁻¹
  | .plainTwo | .coveredLeft => 1/2

def ReplayEdgeKind.credit : ReplayEdgeKind→ℝ
  | .eligibleLeft => criticalTheta
  | .plainOne => criticalTheta-1
  | .plainTwo => 2*(criticalTheta-1)
  | .coveredLeft => criticalCoverCredit

def ReplayEdgeKind.probability : ReplayEdgeKind→ℝ
  | .eligibleLeft => 1-criticalTheta
  | .plainOne => criticalTheta
  | .plainTwo => criticalTheta^2
  | .coveredLeft => (1/2)*Real.exp (criticalCreditLog*criticalCoverCredit)

theorem ReplayEdgeKind.probability_positive (e : ReplayEdgeKind) : 0<e.probability := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  cases e <;> simp only [probability] <;> positivity

theorem ReplayEdgeKind.rankCost_positive (e : ReplayEdgeKind) : 0<e.rankCost := by
  cases e <;> simp only [rankCost] <;> positivity

private theorem probability_exp_cancel {q t z : ℝ} (qp : 0<q) (zp : 0<z)
    (exp : Real.exp t=z*q) : q*Real.exp (-t)=z⁻¹ := by
  rw [Real.exp_neg,exp]
  field_simp

/-- Exact rank/NIL cost identity for the branch sampling. -/
theorem ReplayEdgeKind.probability_credit_cost (e : ReplayEdgeKind) :
    e.probability*Real.exp (-(criticalCreditLog*e.credit))=e.rankCost := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have root : 0<Real.sqrt (2:ℝ) := by positivity
  have left := probability_exp_cancel qp root (by simpa only [mul_comm] using criticalCredit_left)
  have right := probability_exp_cancel tp root (by simpa only [mul_comm] using criticalCredit_right)
  cases e with
  | eligibleLeft => exact left
  | plainOne => exact right
  | coveredLeft =>
    simp only [probability,credit,rankCost]
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  | plainTwo =>
    change criticalTheta^2*Real.exp (-(criticalCreditLog*(2*(criticalTheta-1))))=(1:ℝ)/2
    rw [show -(criticalCreditLog*(2*(criticalTheta-1)))=(↑(2:Nat):ℝ)*(-(criticalCreditLog*(criticalTheta-1))) by norm_num; ring,
      Real.exp_nat_mul,←mul_pow,right,inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num

theorem critical_balanced_branch_statistics :
    ReplayEdgeKind.eligibleLeft.probability+ReplayEdgeKind.plainOne.probability=1 ∧
    ReplayEdgeKind.eligibleLeft.probability*ReplayEdgeKind.eligibleLeft.credit+
      ReplayEdgeKind.plainOne.probability*ReplayEdgeKind.plainOne.credit=0 ∧
    ReplayEdgeKind.eligibleLeft.probability*ReplayEdgeKind.eligibleLeft.credit^2+
      ReplayEdgeKind.plainOne.probability*ReplayEdgeKind.plainOne.credit^2=criticalTheta*(1-criticalTheta) := by
  simp only [ReplayEdgeKind.probability,ReplayEdgeKind.credit]
  constructor
  · ring
  · constructor <;> ring

theorem critical_covered_probability_small : ReplayEdgeKind.coveredLeft.probability<(1:ℝ)/2 := by
  have negative := mul_neg_of_pos_of_neg criticalCreditLog_pos criticalCoverCredit_negative
  have small := Real.exp_lt_one_iff.mpr negative
  simp only [ReplayEdgeKind.probability]
  linarith

/-- Every actual non-(1,1) parent has a uniform probability loss. -/
theorem critical_strict_branch_probability :
    ReplayEdgeKind.coveredLeft.probability+ReplayEdgeKind.plainTwo.probability≤(3:ℝ)/4 ∧
    ReplayEdgeKind.plainOne.probability+ReplayEdgeKind.plainTwo.probability≤(3:ℝ)/4 := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have th : criticalTheta<(1:ℝ)/2 := by linarith [criticalTheta_bounds.2]
  have square : criticalTheta^2<((1:ℝ)/2)^2 := by gcongr
  have small := critical_covered_probability_small
  simp only [ReplayEdgeKind.probability] at small ⊢
  constructor <;> nlinarith

def criticalStrictCreditBound : ℝ := 2*(1-criticalTheta)-criticalCoverCredit

theorem critical_strict_credits_bounded :
    0<criticalStrictCreditBound ∧
    (∀ e∈([ReplayEdgeKind.plainOne,.plainTwo,.coveredLeft]:List ReplayEdgeKind),
      -criticalStrictCreditBound≤e.credit ∧ e.credit≤0) := by
  have negative := criticalCoverCredit_negative
  have th := criticalTheta_bounds
  constructor
  · unfold criticalStrictCreditBound
    linarith
  · intro e he
    simp at he
    rcases he with rfl | rfl | rfl <;>
      simp only [ReplayEdgeKind.credit,criticalStrictCreditBound] <;> constructor <;> linarith

end
end WAVLTree
