import WAVLTree.StrictReplayJointLocal

namespace WAVLTree
noncomputable section

/-- Actual 11 left/right edges and the three remaining original edge types. -/
inductive ReplaySourceStep where
  | left | right | one | two | cover
  deriving DecidableEq

def ReplaySourceStep.kind : ReplaySourceStep→ReplayEdgeKind
  | .left => .eligibleLeft
  | .right | .one => .plainOne
  | .two => .plainTwo
  | .cover => .coveredLeft

def ReplaySourceStep.strict : ReplaySourceStep→Bool
  | .left | .right => false
  | _ => true

def ReplaySourceStep.word (step : ReplaySourceStep) (w : List Bool) : List Bool :=
  match step with
  | .left => false::w
  | .right => true::w
  | _ => w

def ReplaySourceStep.counts (step : ReplaySourceStep) (C : StrictReplayCounts) : StrictReplayCounts :=
  match step with
  | .left | .right => C
  | .one => {C with one:=C.one+1}
  | .two => {C with two:=C.two+1}
  | .cover => {C with cover:=C.cover+1}

def ReplaySourceStep.mark (step : ReplaySourceStep) : ℝ := if step.strict then replayStrictMark else 1
def ReplaySourceStep.weight (step : ReplaySourceStep) : ℝ := step.mark*step.kind.probability

theorem ReplaySourceStep.weight_positive (step : ReplaySourceStep) : 0<step.weight := by
  have p := step.kind.probability_positive
  cases step <;> simp only [weight,mark,strict,Bool.false_eq_true,ite_false,ite_true,one_mul]
  all_goals first | exact p | exact mul_pos (by norm_num [replayStrictMark]) p

theorem ReplaySourceStep.counts_credit (step : ReplaySourceStep) (C : StrictReplayCounts) :
    centeredWordBalance criticalTheta (step.word [])+(step.counts C).credit=
      step.kind.credit+C.credit := by
  cases step <;> simp [word,counts,kind,StrictReplayCounts.credit,ReplayEdgeKind.credit,
    centeredWordBalance,criticalCoverCredit] <;> ring

theorem ReplaySourceStep.word_balance (step : ReplaySourceStep) (w : List Bool) :
    centeredWordBalance criticalTheta (step.word w)=
      centeredWordBalance criticalTheta (step.word [])+centeredWordBalance criticalTheta w := by
  cases step <;> simp [word,centeredWordBalance] <;> ring

theorem ReplaySourceStep.total_charge (step : ReplaySourceStep) (w : List Bool) (C : StrictReplayCounts) :
    (step.word w).length+(step.counts C).rankCharge=
      step.kind.rankCharge+(w.length+C.rankCharge) := by
  cases step <;> simp [word,counts,kind,StrictReplayCounts.rankCharge,ReplayEdgeKind.rankCharge] <;> omega

theorem ReplaySourceStep.eligible_count (step : ReplaySourceStep) (w : List Bool) :
    (step.word w).count false=step.kind.eligibleIncrement+w.count false := by
  cases step <;> simp [word,kind,ReplayEdgeKind.eligibleIncrement,Nat.add_comm]

theorem ReplaySourceStep.total_strict (step : ReplaySourceStep) (C : StrictReplayCounts) :
    (step.counts C).total=C.total+(if step.strict then 1 else 0) := by
  cases step <;> simp [counts,strict,StrictReplayCounts.total] <;> omega

def actualReplaySourceSteps (key : Rat) (rank : Nat) (l r : Tree) : ReplaySourceStep×ReplaySourceStep :=
  if replayBalanced rank l r then (.left,.right)
  else if is22 (.node key rank l r) then (.cover,.two)
  else if level l=rank then (.one,.two) else (.two,.one)

theorem actualReplaySourceSteps_kind (key : Rat) (rank : Nat) (l r : Tree) :
    (actualReplaySourceSteps key rank l r).1.kind=(actualReplayEdges key rank l r).1 ∧
      (actualReplaySourceSteps key rank l r).2.kind=(actualReplayEdges key rank l r).2 := by
  have incompatible : ¬(replayBalanced rank l r ∧ is22 (.node key rank l r)) := by
    simp only [replayBalanced,is22]
    omega
  unfold actualReplaySourceSteps actualReplayEdges
  split_ifs <;> simp_all [ReplaySourceStep.kind,replayBalanced]

theorem actualReplaySourceSteps_weights (key : Rat) (rank : Nat) (l r : Tree) :
    (actualReplaySourceSteps key rank l r).1.weight=(markedReplayWeights key rank l r).1 ∧
      (actualReplaySourceSteps key rank l r).2.weight=(markedReplayWeights key rank l r).2 := by
  have kinds := actualReplaySourceSteps_kind key rank l r
  have mark :
      (actualReplaySourceSteps key rank l r).1.mark=markedReplayMark rank l r ∧
      (actualReplaySourceSteps key rank l r).2.mark=markedReplayMark rank l r := by
    unfold actualReplaySourceSteps markedReplayMark
    split_ifs <;> simp [ReplaySourceStep.mark,ReplaySourceStep.strict]
  simp only [ReplaySourceStep.weight,kinds.1,kinds.2,mark.1,mark.2,markedReplayWeights,and_self]

end
end WAVLTree
