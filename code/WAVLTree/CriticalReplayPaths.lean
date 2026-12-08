import WAVLTree.CriticalSqrtLogUpper

namespace WAVLTree
noncomputable section

/-- All original endpoint labels in the active prefix portion, including
all depths. h is remaining target level; m is the old eligible-ancestor count. -/
def criticalActiveLabels : Nat→ℝ→Nat→Nat
  | 0,_,_ => 0
  | h+1,b,m => m.choose (h+1)+criticalActiveLabels h (b+criticalTheta) (m+1)+
      if 1-criticalTheta≤b then criticalActiveLabels h (b-(1-criticalTheta)) m else 0

/-- Uncolored active paths that end at the virtual NIL boundary. These
are subtracted, since a virtual boundary is not an original deletion. -/
def criticalBoundaryPaths : Nat→ℝ→Nat
  | 0,_ => 1
  | h+1,b => criticalBoundaryPaths h (b+criticalTheta)+
      if 1-criticalTheta≤b then criticalBoundaryPaths h (b-(1-criticalTheta)) else 0

def criticalExtendedLabels (h : Nat) (b : ℝ) (m : Nat) : Nat :=
  criticalActiveLabels h b m+criticalBoundaryPaths h b

/-- Concrete three-letter walks: unselected left costs one rank unit,
selected/replayed left costs two, and right costs one. -/
def criticalReplayPaths : Nat→ℝ→Nat
  | 0,_ => 1
  | 1,b => 1+(if 1-criticalTheta≤b then 1 else 0)
  | h+2,b => criticalReplayPaths (h+1) (b+criticalTheta)+
      criticalReplayPaths h (b+criticalTheta)+
      if 1-criticalTheta≤b then criticalReplayPaths (h+1) (b-(1-criticalTheta)) else 0

theorem criticalExtended_zero (b : ℝ) (m : Nat) : criticalExtendedLabels 0 b m=1 := rfl

theorem criticalExtended_succ (h : Nat) (b : ℝ) (m : Nat) :
    criticalExtendedLabels (h+1) b m=m.choose (h+1)+
      criticalExtendedLabels h (b+criticalTheta) (m+1)+
      if 1-criticalTheta≤b then criticalExtendedLabels h (b-(1-criticalTheta)) m else 0 := by
  unfold criticalExtendedLabels
  rw [criticalActiveLabels,criticalBoundaryPaths]
  split <;> (try simp_all only [ite_true,ite_false]) <;> omega

/-- Pascal's identity records exactly the choice of replaying a left
ancestor. The virtual boundary makes the endpoint case exact. -/
theorem criticalExtended_pascal (h : Nat) (b : ℝ) (m : Nat) :
    criticalExtendedLabels (h+1) b (m+1)=
      criticalExtendedLabels (h+1) b m+criticalExtendedLabels h b m := by
  induction h generalizing b m with
  | zero =>
      simp only [criticalExtended_succ,criticalExtended_zero,Nat.reduceAdd,Nat.choose_one_right]
      omega
  | succ h ih =>
      rw [criticalExtended_succ (h+1) b (m+1),criticalExtended_succ (h+1) b m,
        criticalExtended_succ h b m,ih (b+criticalTheta) (m+1)]
      by_cases afford : 1-criticalTheta≤b
      · rw [ite_eq_left afford,ite_eq_left afford,ite_eq_left afford,
          ih (b-(1-criticalTheta)) m,Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        omega
      · simp only [ite_eq_right afford,add_zero]
        rw [Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        omega

theorem criticalExtended_replay_paths (h : Nat) (b : ℝ) :
    criticalExtendedLabels h b 0=criticalReplayPaths h b := by
  induction h using Nat.strong_induction_on generalizing b with
  | h h ih =>
      cases h with
      | zero => rfl
      | succ h => cases h with
        | zero => simp only [criticalExtended_succ,criticalExtended_zero,Nat.choose_zero_succ,zero_add,criticalReplayPaths]
        | succ h =>
            rw [criticalExtended_succ,Nat.choose_zero_succ,zero_add,
              criticalExtended_pascal h (b+criticalTheta) 0]
            rw [ih (h+1) (by omega),ih h (by omega)]
            by_cases afford : 1-criticalTheta≤b
            · rw [ite_eq_left afford,ih (h+1) (by omega),criticalReplayPaths,ite_eq_left afford]
            · rw [ite_eq_right afford,criticalReplayPaths,ite_eq_right afford]

theorem criticalActive_replay_paths (h : Nat) (b : ℝ) :
    criticalActiveLabels h b 0=criticalReplayPaths h b-criticalBoundaryPaths h b := by
  have exactCount := criticalExtended_replay_paths h b
  unfold criticalExtendedLabels at exactCount
  omega

/-- The active endpoint count is a subcount of the real Restore labels;
stopped filler branches contribute additional nonnegative original labels. -/
theorem criticalActiveLabels_le_original (h m : Nat) (b : ℝ) (lo hi : Option Rat) :
    criticalActiveLabels h b m≤(targetLabelParts (criticalBallotTarget h h b lo hi) 1 m).1 := by
  induction h generalizing b m lo hi with
  | zero => simp [criticalActiveLabels,criticalBallotTarget,ballotFill,targetLabelParts]
  | succ h ih =>
      have left := ih (m+1) (b+criticalTheta) lo (some (freshAux lo hi))
      by_cases afford : 1-criticalTheta≤b
      · have right := ih m (b-(1-criticalTheta)) (some (freshAux lo hi)) hi
        have no22 : ¬is22 (criticalBallotTarget (h+1) (h+1) b lo hi) := by
          simp only [criticalBallotTarget,is22,ite_eq_left afford,criticalBallotTarget_level]
          omega
        have levelLeft := criticalBallotTarget_level h h (b+criticalTheta) lo (some (freshAux lo hi))
        have levelRight := criticalBallotTarget_level h h (b-(1-criticalTheta)) (some (freshAux lo hi)) hi
        simp only [criticalActiveLabels,ite_eq_left afford]
        rw [criticalBallotTarget,ite_eq_left afford]
        simp only [criticalBallotTarget,ite_eq_left afford] at no22
        simp only [targetLabelParts,ite_eq_right no22,levelLeft,levelRight,and_self,ite_true,Nat.add_zero]
        omega
      · have no22 : ¬is22 (criticalBallotTarget (h+1) (h+1) b lo hi) := by
          simp only [criticalBallotTarget,is22,ite_eq_right afford,criticalBallotTarget_level,ballotFill_level]
          omega
        have levelLeft := criticalBallotTarget_level h h (b+criticalTheta) lo (some (freshAux lo hi))
        have levelRight := ballotFill_level h (some (freshAux lo hi)) hi
        simp only [criticalActiveLabels,ite_eq_right afford,add_zero]
        rw [criticalBallotTarget,ite_eq_right afford]
        simp only [criticalBallotTarget,ite_eq_right afford] at no22
        simp only [targetLabelParts,ite_eq_right no22,levelLeft,levelRight,and_self,ite_true,Nat.add_zero]
        omega

end
end WAVLTree
