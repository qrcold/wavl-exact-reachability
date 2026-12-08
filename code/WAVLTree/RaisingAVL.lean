import WAVLTree.LinearDown
import WAVLTree.CompletionPowerLower
import WAVLTree.RaisingContexts

namespace WAVLTree.Raising
open Extension

/-- Raise an AVL root by one while adding only the needed Fibonacci
frontier: at an 11 node only its left child is raised. -/
def raiseTree (lo hi : Option Rat) : Tree → Tree
  | .nil => .node (freshAux lo hi) 0 .nil .nil
  | .node k r l u =>
    if level l = r ∧ level u = r then
      .node k (r+1) (raiseTree lo (some k) l) u
    else .node k (r+1) (raiseTree lo (some k) l) (raiseTree (some k) hi u)

def raiseGrowth : Tree → Nat
  | .nil => 1
  | .node _ r l u =>
    if level l = r ∧ level u = r then raiseGrowth l else raiseGrowth l + raiseGrowth u

@[simp] theorem raiseTree_level (lo hi : Option Rat) (t : Tree) :
    level (raiseTree lo hi t) = level t + 1 := by
  cases t with
  | nil => rfl
  | node k r l u => simp only [raiseTree]; split <;> rfl

theorem raiseTree_rankAVL {t : Tree} (valid : RankAVL t) (lo hi : Option Rat) :
    RankAVL (raiseTree lo hi t) := by
  induction valid generalizing lo hi with
  | nil => exact RankAVL.node .nil .nil (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  | @node k r l u hl hu el eu one il iu =>
    by_cases balanced : level l = r ∧ level u = r
    · rw [raiseTree,ite_eq_left balanced]
      apply RankAVL.node (il lo (some k)) hu
      · unfold edge; rw [raiseTree_level]; left; omega
      · unfold edge; right; omega
      · left; rw [raiseTree_level]; omega
    · rw [raiseTree,ite_eq_right balanced]
      apply RankAVL.node (il lo (some k)) (iu (some k) hi)
      · unfold edge at el ⊢; rw [raiseTree_level]; omega
      · unfold edge at eu ⊢; rw [raiseTree_level]; omega
      · rw [raiseTree_level,raiseTree_level]; omega

theorem raiseTree_ordered {t : Tree} {lo hi : Option Rat} (ordered : Ordered lo hi t)
    (interval : ValidInterval lo hi) : Ordered lo hi (raiseTree lo hi t) := by
  induction t generalizing lo hi with
  | nil => exact ⟨freshAux_within interval,trivial,trivial⟩
  | node k r l u il iu =>
    obtain ⟨key,left,right⟩ := ordered
    have li : ValidInterval lo (some k) := by intro a b ha hb; cases hb; exact key.1 a ha
    have ui : ValidInterval (some k) hi := by intro a b ha hb; cases ha; exact key.2 b hb
    simp only [raiseTree]
    split
    · exact ⟨key,il left li,right⟩
    · exact ⟨key,il left li,iu right ui⟩

theorem raiseTree_contains (lo hi : Option Rat) (t : Tree) : RankPruned (raiseTree lo hi t) t := by
  induction t generalizing lo hi with
  | nil => exact .prune _
  | node k r l u il iu =>
    simp only [raiseTree]
    split
    · exact .node (by omega) (il _ _) (RankPruned.refl u)
    · exact .node (by omega) (il _ _) (iu _ _)

theorem truncate_raiseTree_pruned (lo hi : Option Rat) (t : Tree) :
    RankPruned t (truncate (raiseTree lo hi t)) := by
  induction t generalizing lo hi with
  | nil => exact .prune _
  | node k r l u il iu =>
    simp only [raiseTree]
    split
    · change RankPruned (.node k r l u) (.node k r _ _)
      exact .node (Nat.le_refl _) (il _ _) (truncate_pruned u)
    · change RankPruned (.node k r l u) (.node k r _ _)
      exact .node (Nat.le_refl _) (il _ _) (iu _ _)

theorem size_raiseTree (lo hi : Option Rat) (t : Tree) :
    size (raiseTree lo hi t) = size t + raiseGrowth t := by
  induction t generalizing lo hi with
  | nil => rfl
  | node k r l u il iu =>
    simp only [raiseTree,raiseGrowth]
    split <;> simp only [size,il,iu] <;> omega

theorem raiseGrowth_golden {t : Tree} (valid : RankAVL t) :
    (raiseGrowth t : ℝ) ≤ completionGoldenRatio ^ level t := by
  have gp : 0 < completionGoldenRatio := lt_trans (by norm_num) completionGoldenRatio_bounds.1
  have ge : 1 ≤ completionGoldenRatio := completionGoldenRatio_bounds.1.le
  induction valid with
  | nil => simp [raiseGrowth,level]
  | @node k r l u hl hu el eu one il iu =>
    cases r with
    | zero =>
      have ln : l = .nil := level_zero_nil (by unfold edge at el; omega)
      have un : u = .nil := level_zero_nil (by unfold edge at eu; omega)
      subst l; subst u
      simpa [raiseGrowth,level] using ge
    | succ r =>
      by_cases balanced : level l = r+1 ∧ level u = r+1
      · have bound : completionGoldenRatio^(r+1) ≤ completionGoldenRatio^(r+2) :=
          pow_le_pow_right₀ ge (by omega)
        simp only [raiseGrowth,ite_eq_left balanced]
        change (raiseGrowth l:ℝ) ≤ completionGoldenRatio^(r+2)
        rw [balanced.1] at il
        exact il.trans bound
      · have identity : completionGoldenRatio^(r+2) =
            completionGoldenRatio^(r+1) + completionGoldenRatio^r := by
          rw [pow_add,completionGoldenRatio_sq,pow_succ]
          ring
        have levels : (level l = r+1 ∧ level u = r) ∨ (level l = r ∧ level u = r+1) := by
          unfold edge at el eu
          omega
        simp only [raiseGrowth,ite_eq_right balanced,Nat.cast_add]
        change (raiseGrowth l:ℝ)+(raiseGrowth u:ℝ) ≤ completionGoldenRatio^(r+2)
        rw [identity]
        rcases levels with ⟨ll,ul⟩ | ⟨ll,ul⟩ <;> rw [ll] at il <;> rw [ul] at iu <;> linarith

theorem growth_bound {t : Tree} (valid : RankAVL t) (lo hi : Option Rat) :
    ((size (raiseTree lo hi t)-size t:Nat):ℝ) ≤ completionGoldenRatio^(level t+1) := by
  rw [size_raiseTree,Nat.add_sub_cancel_left]
  exact (raiseGrowth_golden valid).trans (pow_le_pow_right₀ completionGoldenRatio_bounds.1.le (by omega))

theorem size_raiseTree_golden {t : Tree} (valid : RankAVL t) (lo hi : Option Rat) :
    (size (raiseTree lo hi t):ℝ) ≤ (size t:ℝ) + completionGoldenRatio^(level t+1) := by
  rw [size_raiseTree,Nat.cast_add]
  have bound := (raiseGrowth_golden valid).trans
    (pow_le_pow_right₀ completionGoldenRatio_bounds.1.le (show level t ≤ level t+1 by omega))
  linarith

/-- Lower the statically raised tree once and then insert its remaining
missing original keys. Every operation belongs to the raised tree. -/
theorem raise_restore {t : Tree} (valid : AVL t) {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    ∃ ops events, ValidNoRotationRun (raiseTree lo hi t) ops t events ∧
      OpsFrom (raiseTree lo hi t) ops ∧ Nonempty (DownBoundary (raiseTree lo hi t) t ops) ∧
      ops.length ≤ 3 * size (raiseTree lo hi t) := by
  have raisedValid : AVL (raiseTree lo hi t) :=
    ⟨raiseTree_rankAVL valid.1 lo hi,ordered_global_of_bounded (raiseTree_ordered ordered interval)⟩
  obtain ⟨cost,program,bound⟩ := Pruning.linear_down_program raisedValid
  obtain ⟨ops,events,down,scope,boundary,len⟩ := program
  have pruned := truncate_raiseTree_pruned lo hi t
  have middle := truncate_valid raisedValid
  obtain ⟨inserted,insertEvents,insertion⟩ := avl_extension_run valid pruned
    (show WAVL (truncate (raiseTree lo hi t)) from ⟨rankAVL_wavl middle.1,middle.2⟩)
  have same : level (truncate (raiseTree lo hi t)) = level t := by
    rw [truncate_level,raiseTree_level]; omega
  have stable := insertion.toStable_of_level_eq same
  have insertScope : OpsFrom (raiseTree lo hi t) (inserted.map Operation.insert) := by
    intro op member
    obtain ⟨key,keyMember,rfl⟩ := List.mem_map.mp member
    exact (raiseTree_contains lo hi t).keys_subset key (insertion.inserted_mem key keyMember)
  have actualBoundary : Nonempty (DownBoundary (raiseTree lo hi t) (truncate (raiseTree lo hi t)) ops) := by
    rcases boundary with empty | nonempty
    · have height := raiseTree_level lo hi t
      rw [empty.1] at height
      change 0 = level t+1 at height
      omega
    · exact nonempty
  have sizeBound := (raiseTree_contains lo hi t).size_le
  have balance := insertion.length_balance
  refine ⟨ops++(inserted.map Operation.insert),_,down.append insertion.toValid,
    opsFrom_append scope insertScope,Extension.append_down_boundary actualBoundary stable,?_⟩
  simp only [List.length_append,List.length_map]
  omega

theorem raise_restore_program {t : Tree} (valid : AVL t) {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    ∃ cost, RootDropProgram (raiseTree lo hi t) t cost ∧
      cost ≤ 3 * size (raiseTree lo hi t) := by
  obtain ⟨ops,events,run,scope,boundary,bound⟩ := raise_restore valid ordered interval
  exact ⟨ops.length,⟨ops,events,run,scope,Or.inr boundary,rfl⟩,bound⟩

end WAVLTree.Raising
