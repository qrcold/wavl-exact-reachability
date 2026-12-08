import WAVLTree.GlobalReplayTail

namespace WAVLTree
noncomputable section

def replayStrictMark : ℝ := 9/8
def markedReplayMark (rank : Nat) (l r : Tree) : ℝ :=
  if replayBalanced rank l r then 1 else replayStrictMark
def markedReplayWeights (key : Rat) (rank : Nat) (l r : Tree) : ℝ×ℝ :=
  let e := actualReplayEdges key rank l r
  (markedReplayMark rank l r*e.1.probability,markedReplayMark rank l r*e.2.probability)

theorem markedReplayMark_bounds (rank : Nat) (l r : Tree) :
    1≤markedReplayMark rank l r ∧ markedReplayMark rank l r≤9/8 := by
  unfold markedReplayMark replayStrictMark
  split <;> constructor <;> norm_num

theorem markedReplayWeights_positive (key : Rat) (rank : Nat) (l r : Tree) :
    0<(markedReplayWeights key rank l r).1 ∧ 0<(markedReplayWeights key rank l r).2 := by
  have mark : 0<markedReplayMark rank l r := by linarith [(markedReplayMark_bounds rank l r).1]
  exact ⟨mul_pos mark (ReplayEdgeKind.probability_positive _),mul_pos mark (ReplayEdgeKind.probability_positive _)⟩

theorem markedReplayWeights_balanced {key : Rat} {rank : Nat} {l r : Tree}
    (balanced : replayBalanced rank l r) :
    markedReplayWeights key rank l r=(1-criticalTheta,criticalTheta) := by
  simp only [markedReplayWeights,markedReplayMark,ite_eq_left balanced,
    actualReplayEdges_balanced balanced,ReplayEdgeKind.probability,one_mul]

theorem markedReplayWeights_strict {key : Rat} {rank : Nat} {l r : Tree}
    (strict : ¬replayBalanced rank l r) :
    (markedReplayWeights key rank l r).1+(markedReplayWeights key rank l r).2≤27/32 := by
  have bound := (actualReplayEdges_strict (key:=key) strict).1
  simp only [markedReplayWeights,markedReplayMark,ite_eq_right strict,replayStrictMark]
  nlinarith only [bound]

theorem markedReplayWeights_sum (key : Rat) (rank : Nat) (l r : Tree) :
    (markedReplayWeights key rank l r).1+(markedReplayWeights key rank l r).2≤1 := by
  by_cases balanced : replayBalanced rank l r
  · rw [markedReplayWeights_balanced balanced]
    linarith
  · exact (markedReplayWeights_strict (key:=key) balanced).trans (by norm_num)

def markedStrictContraction : ℝ := replayStrictMark*replayStrictContraction

theorem markedStrictContraction_bounds : 0≤markedStrictContraction ∧ markedStrictContraction<1 := by
  have root := Real.sq_sqrt (show (0:ℝ)≤3/4 by norm_num)
  have rootp := Real.sqrt_nonneg ((3:ℝ)/4)
  unfold markedStrictContraction replayStrictMark replayStrictContraction
  constructor
  · positivity
  · nlinarith only [root,rootp]

def markedReplayContraction (rank : Nat) (l r : Tree) : ℝ :=
  if replayBalanced rank l r then 1 else markedStrictContraction

theorem markedReplayContraction_bounds (rank : Nat) (l r : Tree) :
    0≤markedReplayContraction rank l r ∧ markedReplayContraction rank l r≤1 := by
  unfold markedReplayContraction
  split
  · norm_num
  · exact ⟨markedStrictContraction_bounds.1,markedStrictContraction_bounds.2.le⟩

/-- A fixed strict-step mark preserves the joint half-exponential rank
budget, with a strict contraction at every nonbalanced parent. -/
theorem markedReplay_half_density {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) (b : ℝ) :
    (markedReplayWeights key rank l r).1*
        Real.exp (-(criticalCreditLog*(b+(actualReplayEdges key rank l r).1.credit))/2)*Real.sqrt (rankSlotDensity l)+
      (markedReplayWeights key rank l r).2*
        Real.exp (-(criticalCreditLog*(b+(actualReplayEdges key rank l r).2.credit))/2)*Real.sqrt (rankSlotDensity r)≤
      markedReplayContraction rank l r*Real.exp (-(criticalCreditLog*b)/2)*Real.sqrt (rankSlotDensity (.node key rank l r)) := by
  let e := actualReplayEdges key rank l r
  let m := markedReplayMark rank l r
  have mp : 0≤m := by dsimp [m]; linarith [(markedReplayMark_bounds rank l r).1]
  have original := mul_le_mul_of_nonneg_left (actualReplay_half_density ht b) mp
  have multiplier : m*Real.sqrt (e.1.probability+e.2.probability)≤markedReplayContraction rank l r := by
    by_cases balanced : replayBalanced rank l r
    · have edges := actualReplayEdges_balanced (key:=key) balanced
      dsimp [m,e]
      rw [edges]
      simp only [markedReplayMark,markedReplayContraction,ite_eq_left balanced,ReplayEdgeKind.probability]
      rw [show 1-criticalTheta+criticalTheta=1 by ring,Real.sqrt_one,mul_one]
    · have strict := (actualReplayEdges_strict (key:=key) balanced).1
      have bounded := Real.sqrt_le_sqrt strict
      have paid := mul_le_mul_of_nonneg_left bounded (show 0≤replayStrictMark by norm_num [replayStrictMark])
      simpa only [m,markedReplayMark,markedReplayContraction,ite_eq_right balanced,
        markedStrictContraction,replayStrictContraction,e] using paid
  have factor := mul_le_mul_of_nonneg_right multiplier
    (mul_nonneg (Real.exp_pos (-(criticalCreditLog*b)/2)).le (Real.sqrt_nonneg (rankSlotDensity (.node key rank l r))))
  change (m*e.1.probability)*Real.exp (-(criticalCreditLog*(b+e.1.credit))/2)*Real.sqrt (rankSlotDensity l)+
    (m*e.2.probability)*Real.exp (-(criticalCreditLog*(b+e.2.credit))/2)*Real.sqrt (rankSlotDensity r)≤_
  nlinarith only [original,factor]

end
end WAVLTree
