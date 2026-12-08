import WAVLTree.LengthBaseEnergy
import Mathlib.Data.Nat.Choose.Basic

namespace WAVLTree

/-- Static labels (v,S): v is an actual node; S selects rank(v) eligible
left edges on its ancestor path. `inherited` counts the eligible edges
already passed. Repeated subsets are separate update occurrences. -/
def deletionPathCount : Tree → Nat → Nat
  | .nil, _ => 0
  | .node _ rank l r, inherited =>
      inherited.choose rank +
        deletionPathCount l
          (inherited + if level l = rank ∧ level r = rank then 1 else 0) +
        deletionPathCount r inherited

/-- Pascal's rule is the exact effect of allowing one more earlier
extra left descent. This is a count identity, not an error estimate. -/
theorem deletionPathCount_pascal {t : Tree} (ht : RankAVL t) (m : Nat) :
    deletionPathCount t (m + 1) =
      deletionPathCount t m + deletionPathCount (truncate t) m := by
  induction ht generalizing m with
  | nil => simp [deletionPathCount, truncate]
  | @node key rank l r hl hr el er one il ir =>
      cases rank with
      | zero =>
          have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
          have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
          subst l; subst r
          simp [deletionPathCount, truncate]
      | succ rank =>
          cases rank with
          | zero =>
              have tl : truncate l = .nil := level_zero_nil (by
                rw [truncate_level]; unfold edge at el; omega)
              have tr : truncate r = .nil := level_zero_nil (by
                rw [truncate_level]; unfold edge at er; omega)
              have il0 := il m
              have il1 := il (m+1)
              have ir0 := ir m
              simp only [tl, tr, deletionPathCount, Nat.add_zero] at il0 il1 ir0
              simp only [deletionPathCount, truncate, tl, tr, Nat.choose_succ_succ,
                Nat.choose_zero_right, Nat.add_zero, Nat.zero_add]
              split <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd,
                Nat.add_assoc, Nat.add_zero] at * <;> omega
          | succ rank =>
              have guard : (level (truncate l) = rank + 1 ∧
                  level (truncate r) = rank + 1) ↔
                  (level l = rank + 2 ∧ level r = rank + 2) := by
                rw [truncate_level, truncate_level]
                unfold edge at el er
                omega
              simp only [deletionPathCount, truncate, Nat.choose_succ_succ,
                guard, Nat.add_assoc]
              by_cases hh : level l = rank + 2 ∧ level r = rank + 2
              · simp only [ite_eq_left hh]
                have a := il (m+1)
                have b := ir m
                simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
                omega
              · simp only [ite_eq_right hh, Nat.add_zero]
                have a := il m
                have b := ir m
                simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
                omega

/-- The old Up/Down length is twice the number of static deletion labels. -/
theorem down_up_deletionPathCount (budget : Nat) :
    ∀ t, RankAVL t → level t ≤ budget →
      downLength t + upLength t = 2 * deletionPathCount t 0 := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
      intro t ht hb
      cases ht with
      | nil => simp [downLength, upLength, size, truncate, deletionPathCount]
      | @node key rank l r hl hr el er one =>
          cases rank with
          | zero =>
              have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
              have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
              subst l; subst r
              simp [downLength, upLength, size, truncate, deletionPathCount]
          | succ rank =>
              have lb : level l < budget := by
                unfold edge at el; simp only [level] at hb; omega
              have rb : level r < budget := by
                unfold edge at er; simp only [level] at hb; omega
              have tb : level (truncate l) < budget := by rw [truncate_level]; omega
              have a := ih (level l) lb l hl (Nat.le_refl _)
              have b := ih (level r) rb r hr (Nat.le_refl _)
              have c := ih (level (truncate l)) tb (truncate l)
                (rankAVL_truncate_valid hl) (Nat.le_refl _)
              have p := deletionPathCount_pascal hl 0
              rw [downLength_node_pos (by omega), upLength_node_pos (by omega)]
              simp only [deletionPathCount, Nat.choose_zero_succ, Nat.zero_add]
              split <;> simp only [Nat.zero_add] at * <;> omega

/-- Applies to the actual valid program, with the exact cost of the original
Down construction. No assumption about distinct deletion keys is made. -/
theorem down_program_deletionPathCount {t : Tree} (ht : RankAVL t)
    {ops : List Operation} {ev : List Event}
    (hrun : ValidNoRotationRun t ops (truncate t) ev)
    (hlen : ops.length = downLength t) :
    deleteCount ops = deletionPathCount t 0 := by
  obtain ⟨states, hs⟩ := hrun.toStates
  have hb := hs.prefix_size_accounting
  have hu := truncate_upLength_balance t
  have hc := operation_length_accounting ops
  have he := down_up_deletionPathCount (level t) t ht (Nat.le_refl _)
  omega

/-- A sharp local rank ceiling, attained by the already defined perfect AVL
family. `shiftBudget` is twice the ordinary Pell deletion recurrence. -/
theorem deletionPathCount_rank_bound {t : Tree} (ht : RankAVL t) :
    2 * deletionPathCount t 0 ≤ shiftBudget (level t) := by
  rw [← down_up_deletionPathCount (level t) t ht (Nat.le_refl _)]
  exact down_up_rank_budget (level t) t ht (Nat.le_refl _)

/-- Deletion labels of every Restore, indexed by ORIGINAL target (2,2)
positions. This preserves the original structural-base definition. -/
def restoreDeletionLabels : Tree → Nat
  | .nil => 0
  | .node key rank l r =>
      restoreDeletionLabels l + restoreDeletionLabels r +
        if is22 (.node key rank l r) then
          deletionPathCount (lift freshAux none none (structuralBase l)) 0 else 0

theorem recipeLength_deletion_labels {t : Tree} (ht : RankWAVL t) :
    recipeLength t = size t + 2 * restoreDeletionLabels t := by
  suffices h : repairWork t = 2 * restoreDeletionLabels t by
    rw [recipeLength_repairWork, h]
  induction ht with
  | nil => rfl
  | @node key rank l r hl hr el er guard il ir =>
      have hbase := rankAVL_lift_valid freshAux none none (structuralBase_rankAVL hl)
      have he := down_up_deletionPathCount _ _ hbase (Nat.le_refl _)
      simp only [repairWork, restoreDeletionLabels, il, ir, shiftEnergy]
      split <;> omega

/-- Exact combinatorial deletion count for the same real program. -/
theorem LeftLiftConstruction.deletion_labels {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target) :
    deleteCount ops = restoreDeletionLabels target ∧
      ops.length = size target + 2 * restoreDeletionLabels target := by
  have he := hc.exact_length
  have hf := recipeLength_deletion_labels ht
  have hb := hc.counted.validRun.target_count_certificate
  constructor <;> have hh := hb.length_balance <;> omega

theorem wavl_reachable_deletion_labels {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      deleteCount ops = restoreDeletionLabels target ∧
      ops.length = size target + 2 * restoreDeletionLabels target := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, _⟩ := wavl_exact_recipe_length ht
  exact ⟨ops, ev, base, costs, states, hc, hw, hc.deletion_labels ht.1⟩

/-- Charge each original (2,2) Restore once, using its own local input rank.
This quantity has no fitted parameters and does not use a common maximum
rank for every restoration. -/
def restoreRankCharges : Tree → Nat
  | .nil => 0
  | .node key rank l r => restoreRankCharges l + restoreRankCharges r +
      if is22 (.node key rank l r) then shiftBudget (level l + 1) else 0

theorem deletion_labels_local_rank_charges {t : Tree} (ht : RankWAVL t) :
    2 * restoreDeletionLabels t ≤ restoreRankCharges t := by
  induction ht with
  | nil => exact Nat.le_refl _
  | @node key rank l r hl hr el er guard il ir =>
      have hh := deletionPathCount_rank_bound
        (rankAVL_lift_valid freshAux none none (structuralBase_rankAVL hl))
      rw [lift_level, structuralBase_level] at hh
      simp only [restoreDeletionLabels, restoreRankCharges]
      split <;> omega

theorem restoreRankCharges_rank_bound {t : Tree} (ht : RankWAVL t) :
    restoreRankCharges t ≤ shiftBudget (level t) := by
  induction ht with
  | nil => simp [restoreRankCharges, level, shiftBudget]
  | @node key rank l r hl hr el er guard il ir =>
      cases rank with
      | zero =>
          have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
          have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
          subst l; subst r
          simp [restoreRankCharges, is22, level, shiftBudget]
      | succ rank =>
          by_cases hc : is22 (.node key (rank+1) l r)
          · have cl : level l = rank := by have hh := hc.1; omega
            have cr : level r = rank := by have hh := hc.2; omega
            rw [cl] at il
            rw [cr] at ir
            have hm := shiftBudget_step rank
            simp only [restoreRankCharges, ite_eq_left hc]
            rw [cl]
            change restoreRankCharges l + restoreRankCharges r + shiftBudget (rank+1) ≤
              shiftBudget (rank+2)
            rw [shiftBudget]
            omega
          · have cl : level l ≤ rank+1 := by unfold edge at el; omega
            have cr : level r ≤ rank+1 := by unfold edge at er; omega
            have ml := shiftBudget_mono cl
            have mr := shiftBudget_mono cr
            simp only [restoreRankCharges, ite_eq_right hc, Nat.add_zero]
            change restoreRankCharges l + restoreRankCharges r ≤ shiftBudget (rank+2)
            rw [shiftBudget]
            omega

/-- A transparent rank-sensitive operation bound, not a claimed quadratic
target-size bound. The same statement applies to the original program via
LeftLiftConstruction.exact_length. -/
theorem recipeLength_deletion_rank_bound {t : Tree} (ht : RankWAVL t) :
    recipeLength t ≤ size t + shiftBudget (level t) := by
  rw [recipeLength_deletion_labels ht]
  have a := deletion_labels_local_rank_charges ht
  have b := restoreRankCharges_rank_bound ht
  omega

end WAVLTree
