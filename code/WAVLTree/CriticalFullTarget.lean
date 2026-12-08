import WAVLTree.CriticalReplayPaths
import WAVLTree.CriticalSquareLogLower

namespace WAVLTree
noncomputable section

/-- A single rank-indexed target with all affordable active depths.
It is a target family for the old algorithm, not a new algorithm. -/
def criticalFullTarget (h : Nat) : Tree :=
  let key := freshAux none none
  .node key (h+1) (criticalBallotTarget h h 0 none (some key))
    (ballotFill h (some key) none)

theorem criticalFullTarget_level (h : Nat) : level (criticalFullTarget h)=h+2 := rfl

theorem criticalFullTarget_root22 (h : Nat) : is22 (criticalFullTarget h) := by
  simp [criticalFullTarget,is22,criticalBallotTarget_level,ballotFill_level,Nat.add_assoc]

theorem criticalFullTarget_wavl (h : Nat) (hp : 0<h) : WAVL (criticalFullTarget h) := by
  constructor
  · apply RankWAVL.node (criticalBallotTarget_rank ..) (ballotFill_rank ..)
    · exact Or.inr (by rw [criticalBallotTarget_level])
    · exact Or.inr (by rw [ballotFill_level])
    · intro hn
      have metadata := criticalBallotTarget_level h h 0 none (some (freshAux none none))
      rw [hn] at metadata
      simp only [level] at metadata
      omega
  · have hv : ValidInterval none none := by intro a b ha; cases ha
    have hk := freshAux_within hv
    refine ⟨hk,criticalBallotTarget_ordered _ _ _ ?_,ballotFill_ordered _ ?_⟩
    · intro a b ha; cases ha
    · intro a b ha hb; cases hb

theorem criticalFullTarget_size_upper (h : Nat) :
    (size (criticalFullTarget h)+1:ℝ)≤criticalFamilyConstant*(Real.sqrt 2)^h := by
  have left := criticalBallotTarget_constant_density h h 0 (by norm_num)
    none (some (freshAux none none))
  have right := ballotFill_size_bound h (some (freshAux none none)) none
  simp only [criticalCreditWeight,zero_mul,Real.exp_zero,mul_one] at left
  unfold criticalFamilyConstant
  simp only [criticalFullTarget,size,Nat.cast_add,Nat.cast_one]
  nlinarith

theorem criticalFullTarget_size_lower (h : Nat) (hp : 0<h) :
    2*(Real.sqrt 2)^h≤(size (criticalFullTarget h)+1:ℝ) := by
  have bound := rankWAVL_sqrt_slots (criticalFullTarget_wavl h hp).1
  rw [criticalFullTarget_level,pow_add,Real.sq_sqrt (by norm_num)] at bound
  nlinarith

/-- The fixed three-letter recurrence is connected to real Restore
deletions. Virtual NIL endpoints are explicitly subtracted. -/
theorem criticalFullTarget_replay_lower (h : Nat) (hp : 0<h) :
    2*(criticalReplayPaths h 0-criticalBoundaryPaths h 0)≤recipeLength (criticalFullTarget h) := by
  have labels := criticalActiveLabels_le_original h 0 0 none (some (freshAux none none))
  rw [criticalActive_replay_paths] at labels
  have length := recipeLength_deletion_labels (criticalFullTarget_wavl h hp).1
  have root := restore_labels_target_partition (freshAux none none) (h+1)
    (criticalBallotTarget h h 0 none (some (freshAux none none)))
    (ballotFill h (some (freshAux none none)) none)
  change restoreDeletionLabels (criticalFullTarget h)=_ at root
  have root22 := criticalFullTarget_root22 h
  simp only [criticalFullTarget] at root22
  rw [ite_eq_left root22] at root
  omega

theorem criticalFullTarget_actual_replay (h : Nat) (hp : 0<h) :
    ∃ ops ev base costs states,
      LeftLiftConstruction (criticalFullTarget h) ops ev base costs ∧
      OriginalSpaceWitness (criticalFullTarget h) ops ev base costs states ∧
      2*(criticalReplayPaths h 0-criticalBoundaryPaths h 0)≤ops.length := by
  obtain ⟨ops,ev,base,costs,states,hc,hw,he⟩ := wavl_exact_recipe_length (criticalFullTarget_wavl h hp)
  exact ⟨ops,ev,base,costs,states,hc,hw,by rw [he]; exact criticalFullTarget_replay_lower h hp⟩

end
end WAVLTree
