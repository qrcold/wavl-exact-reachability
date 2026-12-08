import WAVLTree.OptimalSpaceResults

namespace WAVLTree

def shiftBudget : Nat → Nat
  | 0 => 0
  | 1 => 2
  | h + 2 => 2 * shiftBudget (h + 1) + shiftBudget h

theorem shiftBudget_step (h : Nat) : shiftBudget h ≤ shiftBudget (h + 1) := by
  cases h with
  | zero => decide
  | succ h => rw [shiftBudget]; omega

theorem shiftBudget_mono {a b : Nat} (hab : a ≤ b) :
    shiftBudget a ≤ shiftBudget b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b hb ih => exact Nat.le_trans ih (shiftBudget_step b)

theorem shiftBudget_pow_lower (h : Nat) :
    2 ^ h ≤ shiftBudget (h + 1) := by
  induction h with
  | zero => decide
  | succ h ih => rw [shiftBudget, Nat.pow_succ]; omega

theorem down_up_rank_budget (budget : Nat) :
    ∀ t, RankAVL t → level t ≤ budget →
      downLength t + upLength t ≤ shiftBudget budget := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
      intro t ht hlevel
      cases ht with
      | nil => simp [downLength]
      | @node key rank l r hl hr el er one =>
          cases rank with
          | zero =>
              have hll : l = .nil := level_zero_nil (by unfold edge at el; omega)
              have hrr : r = .nil := level_zero_nil (by unfold edge at er; omega)
              subst l; subst r
              have hb := shiftBudget_mono (show 1 ≤ budget by
                simp only [level] at hlevel; omega)
              simpa [downLength, upLength_leaf, shiftBudget] using hb
          | succ rank =>
              have hll : level l ≤ rank + 1 := by unfold edge at el; omega
              have hrr : level r ≤ rank + 1 := by unfold edge at er; omega
              have hsmall : rank + 1 < budget := by simp only [level] at hlevel; omega
              have bl := ih (rank + 1) hsmall l hl hll
              have br := ih (rank + 1) hsmall r hr hrr
              rw [downLength_node_pos (by omega), upLength_node_pos (by omega)]
              split
              · rename_i hc
                have htl : level (truncate l) ≤ rank := by rw [truncate_level]; omega
                have bt := ih rank (by omega) (truncate l) (rankAVL_truncate_valid hl) htl
                have hm := shiftBudget_mono (show rank + 2 ≤ budget by
                  simp only [level] at hlevel; omega)
                rw [shiftBudget] at hm
                omega
              · have hm := shiftBudget_mono (show rank + 2 ≤ budget by
                  simp only [level] at hlevel; omega)
                rw [shiftBudget] at hm
                omega

theorem restore_rank_budget {a : Tree} (ha : RankAVL a) :
    restoreLength a ≤ shiftBudget (level a + 1) := by
  have hb := down_up_rank_budget (level a + 1) (lift freshAux none none a)
    (rankAVL_lift_valid freshAux none none ha) (by rw [lift_level]; exact Nat.le_refl _)
  unfold restoreLength
  omega

theorem CountedConstruction.pell_length_bound {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : CountedConstruction target ops ev base costs) :
    ops.length ≤ (count22 target + 1) * shiftBudget (level target + 1) := by
  induction hc with
  | @base target inserted ev ha ho hr hk hl =>
      have hs := rankWAVL_size_upper_at_level (rankAVL_wavl ha.1)
      have hb := shiftBudget_pow_lower (level target)
      simp only [List.length_map, hl]
      have hm := Nat.mul_le_mul_right (shiftBudget (level target + 1))
        (show 1 ≤ count22 target + 1 by omega)
      omega
  | @step target pred base key rank a b path priorOps suffix prefixEv suffixEv costs
      hd hp hl hb hs hc ih =>
      obtain ⟨states, hstates⟩ := hp.2.2.2.2.1.toValid.toStates
      have ht := hstates.finish_valid
      have ha := (deepest22_children_avl ht hd).1.1
      have br := restore_rank_budget ha
      have hf := hd.focusAt.level_le ht.1
      have he := hd.root22.1
      change level a + 2 = rank + 1 at he
      change rank + 1 ≤ level target at hf
      have hm := shiftBudget_mono (show level a + 1 ≤ level target + 1 by omega)
      have hr := hp.2.2.1
      have hcount := hp.2.2.2.1
      rw [hr] at ih
      rw [List.length_append, ← hcount]
      simp only [Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

end WAVLTree
