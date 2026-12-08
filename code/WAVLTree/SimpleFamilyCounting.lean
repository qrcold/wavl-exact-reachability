import WAVLTree.DeletionPathCounting

namespace WAVLTree

private theorem raisedFamilyBase_rankAVL (k c : Nat) :
    RankAVL (raisedFamilyBase k c) := by
  induction k generalizing c with
  | zero => exact perfectAVL_rank ..
  | succ k ih =>
      apply RankAVL.node (ih (c+1)) (ih c)
      · left; rw [raisedFamilyBase_level]; omega
      · right; rw [raisedFamilyBase_level]; omega
      · left; rw [raisedFamilyBase_level]; omega

/-- Count of actual Down deletions on the rank-shape of the old all-(2,2)
base after c inherited lifts. It is a call count, not a new energy model. -/
def familyDownCalls (k c : Nat) : Nat :=
  deletionPathCount (raisedFamilyBase k c) 0

theorem familyDownCalls_twice (k c : Nat) :
    2 * familyDownCalls k c = familyEnergy k c := by
  have he := down_up_deletionPathCount _ _ (raisedFamilyBase_rankAVL k c)
    (Nat.le_refl _)
  have hh := raisedFamilyBase_energy k c
  unfold shiftEnergy at hh
  unfold familyDownCalls
  omega

/-- One real binary target level acts by [[1,1],[1,3]] on deletion counts.
No long period, optimized integer tuple, or enumeration is involved. -/
theorem all22_deletion_matrix (k : Nat) :
    familyDownCalls (k+1) 0 = familyDownCalls k 0 + familyDownCalls k 1 ∧
    familyDownCalls (k+1) 1 = familyDownCalls k 0 + 3 * familyDownCalls k 1 := by
  have h0 := familyDownCalls_twice k 0
  have h1 := familyDownCalls_twice k 1
  have h2 := familyDownCalls_twice k 2
  have n0 := familyDownCalls_twice (k+1) 0
  have n1 := familyDownCalls_twice (k+1) 1
  have hs := familyEnergy_shift k 0
  simp only [familyEnergy, Nat.zero_add, Nat.reduceAdd] at n0 n1 hs
  omega

theorem all22_deletion_initial : familyDownCalls 0 0 = 1 ∧
    familyDownCalls 0 1 = 2 := by
  have a := familyDownCalls_twice 0 0
  have b := familyDownCalls_twice 0 1
  simp only [familyEnergy, shiftBudget] at a b
  omega

theorem all22_length_deletion_recurrence (k : Nat) :
    familyLength (k+1) = 2 * familyLength k + 1 + 2 * familyDownCalls k 1 := by
  rw [familyLength, familyDownCalls_twice]

theorem all22_length_call_bounds (k : Nat) :
    familyDownCalls k 0 ≤ familyLength k ∧
      familyLength k + 1 ≤ 4 * familyDownCalls k 0 := by
  have he := familyDownCalls_twice k 0
  have hb := familyLength_energy_bounds k
  omega

/-- Both the target size and the call recurrence concern the same original
program witness, not an arbitrary large AVL tree chosen separately. -/
theorem all22_original_counting_witness (k : Nat) :
    ∃ ops ev base costs states,
      LeftLiftConstruction (all22Family k none none) ops ev base costs ∧
      OriginalSpaceWitness (all22Family k none none) ops ev base costs states ∧
      size (all22Family k none none) + 1 = 2 ^ (k+1) ∧
      ops.length = familyLength k ∧
      deleteCount ops = restoreDeletionLabels (all22Family k none none) := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he, _, _⟩ := all22_length_witness k
  exact ⟨ops, ev, base, costs, states, hc, hw,
    all22Family_size k none none, he, (hc.deletion_labels (all22Family_wavl k).1).1⟩

private theorem shiftBudget_two_step_lower (h : Nat) :
    5 * shiftBudget h ≤ shiftBudget (h+2) := by
  have hd : 2 * shiftBudget h ≤ shiftBudget (h+1) := by
    cases h with
    | zero => decide
    | succ h => rw [shiftBudget]; omega
  rw [shiftBudget]
  omega

private theorem shiftBudget_even_lower (k : Nat) :
    4 * 5^k ≤ shiftBudget (2*(k+1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hh := shiftBudget_two_step_lower (2*(k+1))
      have idx : 2*(k+1+1) = 2*(k+1)+2 := by omega
      rw [idx, Nat.pow_succ]
      omega

/-- Rank-only charging itself has a superquadratic family, even though the
ACTUAL operation lengths of that family grow by [[1,1],[1,3]]. This theorem
does not refute a quadratic operation bound. -/
theorem all22_rank_charges_growth (k : Nat) (lo hi : Option Rat) :
    4 * 5^k ≤ restoreRankCharges (all22Family (k+1) lo hi) := by
  have hh := shiftBudget_even_lower k
  have hc := all22Family_root22 k lo hi
  change _ ≤ restoreRankCharges (all22Family k lo (some (freshAux lo hi))) +
    restoreRankCharges (all22Family k (some (freshAux lo hi)) hi) +
      if is22 (all22Family (k+1) lo hi) then
        shiftBudget (level (all22Family k lo (some (freshAux lo hi)))+1) else 0
  rw [ite_eq_left hc, all22Family_level]
  have idx : 2*k+1+1 = 2*(k+1) := by omega
  rw [idx]
  omega

end WAVLTree
