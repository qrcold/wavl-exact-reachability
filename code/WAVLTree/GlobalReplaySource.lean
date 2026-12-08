import WAVLTree.GlobalReplayBranches

namespace WAVLTree
noncomputable section

theorem criticalCoverCredit_label :
    (criticalCreditLog-criticalDualCreditLog)*criticalCoverCredit=Real.log (2*criticalTilt) := by
  have ratio : criticalHolderExponent*(criticalCreditLog-criticalDualCreditLog)=criticalCreditLog := by
    have h := criticalHolder_log_ratio
    rw [←criticalCreditLog_eq] at h
    unfold criticalDualCreditLog
    nlinarith only [h]
  unfold criticalCoverCredit
  calc
    _ = (criticalHolderExponent*(criticalCreditLog-criticalDualCreditLog))*Real.log (2*criticalTilt)/criticalCreditLog := by ring
    _ = criticalCreditLog*Real.log (2*criticalTilt)/criticalCreditLog := by rw [ratio]
    _ = _ := by field_simp [criticalCreditLog_pos.ne']

theorem ReplayEdgeKind.source_positive (e : ReplayEdgeKind) : 0<e.source := by
  have sp := criticalTilt_pos
  cases e <;> simp only [source] <;> positivity

private theorem source_from_log {q a d : ℝ} (qp : 0<q) (ap : 0<a)
    (eq : Real.log a=Real.log q-criticalDualCreditLog*d) :
    q*Real.exp (-(criticalDualCreditLog*d))=a := by
  calc
    _ = Real.exp (Real.log q-criticalDualCreditLog*d) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log qp]
    _ = Real.exp (Real.log a) := by rw [eq]
    _ = a := Real.exp_log ap

/-- The new analysis weights reproduce the EXACT old source coefficients. -/
theorem ReplayEdgeKind.probability_credit_source (e : ReplayEdgeKind) :
    e.probability*Real.exp (-(criticalDualCreditLog*e.credit))=e.source := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have sp := criticalTilt_pos
  have right := source_from_log (d:=criticalTheta-1) tp sp (by nlinarith only [critical_right_tilt_log])
  cases e with
  | plainOne => exact right
  | eligibleLeft =>
    apply source_from_log qp (by positivity : 0<criticalTilt+criticalTilt^2)
    have third := critical_unselected_tilt_log
    rw [criticalThirdFraction_log] at third
    have product : Real.log (criticalTilt+criticalTilt^2)=Real.log criticalTilt+Real.log (1+criticalTilt) := by
      rw [show criticalTilt+criticalTilt^2=criticalTilt*(1+criticalTilt) by ring,Real.log_mul sp.ne' (by positivity)]
    change Real.log (criticalTilt+criticalTilt^2)=Real.log (1-criticalTheta)-criticalDualCreditLog*criticalTheta
    linarith only [third,product]
  | plainTwo =>
    change criticalTheta^2*Real.exp (-(criticalDualCreditLog*(2*(criticalTheta-1))))=criticalTilt^2
    rw [show -(criticalDualCreditLog*(2*(criticalTheta-1)))=(↑(2:Nat):ℝ)*(-(criticalDualCreditLog*(criticalTheta-1))) by norm_num; ring,
      Real.exp_nat_mul,←mul_pow,right]
  | coveredLeft =>
    simp only [probability,credit,source]
    rw [mul_assoc,←Real.exp_add,show criticalCreditLog*criticalCoverCredit+
      -(criticalDualCreditLog*criticalCoverCredit)=(criticalCreditLog-criticalDualCreditLog)*criticalCoverCredit by ring,
      criticalCoverCredit_label,Real.exp_log (by positivity)]
    ring

/-- Holder factorization on each ACTUAL rank edge. -/
theorem ReplayEdgeKind.source_factorization (e : ReplayEdgeKind) :
    e.source=e.rankCost^criticalDensityPower*e.probability^(1-criticalDensityPower) := by
  have ap := e.source_positive
  have cp := e.rankCost_positive
  have qp := e.probability_positive
  have cost := congrArg Real.log e.probability_credit_cost
  have source := congrArg Real.log e.probability_credit_source
  rw [Real.log_mul qp.ne' (Real.exp_pos _).ne',Real.log_exp] at cost source
  rw [criticalDualCreditLog_density] at source
  have paid := congrArg (fun z : ℝ => criticalDensityPower*z) cost
  have logs : Real.log e.source=Real.log (e.rankCost^criticalDensityPower*e.probability^(1-criticalDensityPower)) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos cp _).ne' (Real.rpow_pos_of_pos qp _).ne',
      Real.log_rpow cp,Real.log_rpow qp]
    nlinarith only [source,paid]
  calc
    _ = Real.exp (Real.log e.source) := (Real.exp_log ap).symm
    _ = Real.exp (Real.log (e.rankCost^criticalDensityPower*e.probability^(1-criticalDensityPower))) := congrArg Real.exp logs
    _ = _ := Real.exp_log (by positivity)

def actualReplayEdges (key : Rat) (rank : Nat) (l r : Tree) : ReplayEdgeKind×ReplayEdgeKind :=
  if is22 (.node key rank l r) then (.coveredLeft,.plainTwo)
  else if level l=rank ∧ level r=rank then (.eligibleLeft,.plainOne)
  else if level l=rank then (.plainOne,.plainTwo) else (.plainTwo,.plainOne)

/-- Direct connection to the protected originalWalkAt recurrence on every
legal original target node; no alternative witness is substituted. -/
theorem originalWalkAt_actual_edges (key : Rat) (rank : Nat) (l r : Tree)
    (ht : RankWAVL (.node key rank l r)) :
    originalWalkAt criticalTilt (.node key rank l r)=1+
      (actualReplayEdges key rank l r).1.source*originalWalkAt criticalTilt l+
      (actualReplayEdges key rank l r).2.source*originalWalkAt criticalTilt r := by
  cases ht with
  | node hl hr el er guard =>
    by_cases h22 : is22 (.node key rank l r)
    · simp [originalWalkAt,actualReplayEdges,h22,ReplayEdgeKind.source]
    · by_cases h11 : level l=rank ∧ level r=rank
      · simp [originalWalkAt,actualReplayEdges,h22,h11,ReplayEdgeKind.source]
      · by_cases left : level l=rank
        · have right : level r+2=rank+1 := by unfold edge at er; omega
          have rightNe : level r≠rank := by omega
          have ld : rank+1-level l=1 := by omega
          have rd : rank+1-level r=2 := by omega
          simp [originalWalkAt,actualReplayEdges,h22,h11,left,rightNe,ld,rd,ReplayEdgeKind.source]
        · have ld : rank+1-level l=2 := by unfold edge at el; omega
          have right : level r=rank := by
            by_contra bad
            have h : is22 (.node key rank l r) := by unfold is22 edge at *; constructor <;> omega
            contradiction
          have rd : rank+1-level r=1 := by omega
          simp [originalWalkAt,actualReplayEdges,h22,h11,left,ld,rd,ReplayEdgeKind.source]

end
end WAVLTree
