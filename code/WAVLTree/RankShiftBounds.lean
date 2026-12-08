import WAVLTree.CountedRankShift

namespace WAVLTree

theorem truncate_upLength_balance (t : Tree) :
    size (truncate t) + upLength t = size t := by
  have h := size_truncate_le t
  unfold upLength
  omega

theorem counted_down_exact_counts {t : Tree} (h : Counted.DownSpec t) :
    ∃ ops ev, ValidNoRotationRun t ops (truncate t) ev ∧ OpsFrom t ops ∧
      ops.length = downLength t ∧
      2 * insertCount ops + upLength t = downLength t ∧
      2 * deleteCount ops = downLength t + upLength t := by
  obtain ⟨ops, ev, hrun, hops, _, hlen⟩ := h
  obtain ⟨states, hs⟩ := hrun.toStates
  have hb := hs.prefix_size_accounting
  have hu := truncate_upLength_balance t
  have hl := operation_length_accounting ops
  exact ⟨ops, ev, hrun, hops, hlen, by omega, by omega⟩

theorem counted_up_exact_counts {t : Tree} (h : Counted.UpSpec t) :
    ∃ ops ev, ValidNoRotationRun (truncate t) ops t ev ∧ OpsFrom t ops ∧
      ops.length = upLength t ∧
      insertCount ops = upLength t ∧ deleteCount ops = 0 := by
  obtain ⟨ops, ev, hrun, hops, _, hlen⟩ := h
  obtain ⟨states, hs⟩ := hrun.toStates
  have hb := hs.prefix_size_accounting
  have hu := truncate_upLength_balance t
  have hl := operation_length_accounting ops
  exact ⟨ops, ev, hrun, hops, hlen, by omega, by omega⟩

theorem upLength_bound {t : Tree} (h : RankWAVL t) (budget : Nat)
    (hl : level t ≤ budget) : upLength t ≤ 4 ^ budget := by
  have hs := rankWAVL_size_upper budget h hl
  have hp : 2 ^ budget ≤ 4 ^ budget := Nat.pow_le_pow_left (by decide) budget
  have hd : upLength t ≤ size t := Nat.sub_le _ _
  omega

theorem downLength_bound (budget : Nat) :
    ∀ t, RankAVL t → level t ≤ budget → downLength t ≤ 4 ^ budget := by
  induction budget with
  | zero =>
      intro t ht hl
      have hn : t = .nil := level_zero_nil (by omega)
      subst t
      simp [downLength]
  | succ budget ih =>
      intro t ht hl
      cases ht with
      | nil => simp [downLength]
      | @node k rank l u hleft hright el er one =>
          cases rank with
          | zero =>
              rw [downLength]
              exact Nat.one_le_pow _ _ (by decide)
          | succ rank =>
              have hll : level l ≤ budget := by
                unfold edge at el
                simp only [level] at hl
                omega
              have hul : level u ≤ budget := by
                unfold edge at er
                simp only [level] at hl
                omega
              have htl : level (truncate l) ≤ budget := by
                rw [truncate_level]
                omega
              have bl := ih l hleft hll
              have br := ih u hright hul
              have bt := ih (truncate l) (rankAVL_truncate_valid hleft) htl
              have bu := upLength_bound
                (rankAVL_wavl (rankAVL_truncate_valid hleft)) budget htl
              rw [downLength]
              simp only [Nat.pow_succ]
              split <;> omega

/-! Auxiliary selectors affect keys, but not this exact structural cost.
This permits a single Restore cost while retaining the actual bounded lift. -/
theorem downLength_lift_key_independent
    (aux₁ aux₂ : Option Rat → Option Rat → Rat)
    (lo₁ hi₁ lo₂ hi₂ : Option Rat) (t : Tree) :
    downLength (lift aux₁ lo₁ hi₁ t) = downLength (lift aux₂ lo₂ hi₂ t) := by
  induction t generalizing lo₁ hi₁ lo₂ hi₂ with
  | nil => simp [lift, downLength]
  | node k rank l u ihl ihr =>
      simp only [lift]
      rw [downLength_node_pos (by omega), downLength_node_pos (by omega)]
      rw [ihl lo₁ (some k) lo₂ (some k), ihr (some k) hi₁ (some k) hi₂]
      simp only [lift_level, truncate_lift_any]

def restoreLength (a : Tree) : Nat := downLength (lift freshAux none none a)

theorem restoreLength_bound {a : Tree} (h : RankAVL a) :
    restoreLength a ≤ 4 ^ (level a + 1) := by
  unfold restoreLength
  apply downLength_bound (level a + 1) _ (rankAVL_lift_valid freshAux none none h)
  rw [lift_level] <;> omega

theorem At.level_le {focus t : Tree} {path : List Side}
    (hat : At focus t path) (ht : RankWAVL t) : level focus ≤ level t := by
  induction hat with
  | here => exact Nat.le_refl _
  | left hsub ih =>
      cases ht with
      | node hl hr el er leaf =>
          have hc := ih hl
          unfold edge at el
          simp only [level] at hc el ⊢
          omega
  | right hsub ih =>
      cases ht with
      | node hl hr el er leaf =>
          have hc := ih hr
          unfold edge at er
          simp only [level] at hc er ⊢
          omega

theorem count22_le_size (t : Tree) : count22 t ≤ size t := by
  induction t with
  | nil => simp [count22, size]
  | node k rank l u ihl ihr =>
      simp only [count22, size]
      split <;> omega

theorem pow_le_two_square_half (m : Nat) :
    2 ^ m ≤ 2 * (2 ^ (m / 2) * 2 ^ (m / 2)) := by
  let k := m / 2
  have hrem : m % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases heven : m % 2 = 0
  · have hm : m = k * 2 := by omega
    have hdiv : k * 2 / 2 = k := by omega
    rw [hm, hdiv, Nat.pow_mul, Nat.pow_two]
    omega
  · have hm : m = k * 2 + 1 := by omega
    have hdiv : (k * 2 + 1) / 2 = k := by omega
    rw [hm, hdiv, Nat.pow_add, Nat.pow_mul, Nat.pow_two, Nat.pow_one]
    simp [Nat.mul_comm]

theorem pow_level_quadratic {t : Tree} (ht : RankWAVL t) :
    2 ^ level t ≤ 2 * (size t + 1) ^ 2 := by
  have hb := rankWAVL_root_pow_size_bound ht
  have hsq := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb hb)
  have hp := pow_le_two_square_half (level t)
  simp only [Nat.pow_two]
  exact Nat.le_trans hp hsq

theorem rank_shift_power_size_bound {t : Tree} (ht : RankWAVL t) :
    4 ^ level t ≤ 4 * (size t + 1) ^ 4 := by
  have hb := pow_level_quadratic ht
  have hsq := Nat.mul_le_mul hb hb
  calc
    4 ^ level t = (2 ^ level t) * (2 ^ level t) := by
      rw [← Nat.mul_pow]
    _ ≤ (2 * (size t + 1) ^ 2) * (2 * (size t + 1) ^ 2) := hsq
    _ = 4 * (size t + 1) ^ 4 := by
      simp only [Nat.pow_succ, Nat.pow_zero,
        Nat.mul_comm, Nat.mul_left_comm]
      omega

end WAVLTree
