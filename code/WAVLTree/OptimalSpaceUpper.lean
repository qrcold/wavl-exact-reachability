import WAVLTree.BaseSizeFamily

namespace WAVLTree

theorem baseWeight_le_two_pow_level {t : Tree} (ht : RankWAVL t) :
    baseWeight t ≤ 2 ^ level t := by
  induction ht with
  | nil => simp [baseWeight, level]
  | @node key rank l r hl hr el er leaf ihl ihr =>
      by_cases h22 : is22 (.node key rank l r)
      · have dl := h22.1
        have dr := h22.2
        change level l + 2 = rank + 1 at dl
        change level r + 2 = rank + 1 at dr
        have he : level r = level l := by omega
        rw [he] at ihr
        have hb := Nat.add_le_add (Nat.mul_le_mul_left 2 ihl) ihr
        simp only [baseWeight, ite_eq_left h22, level]
        rw [← dl, Nat.pow_add]
        simp only [Nat.pow_succ, Nat.pow_zero] at *
        omega
      · have ll : level l ≤ rank := by unfold edge at el; omega
        have rr : level r ≤ rank := by unfold edge at er; omega
        have bl := Nat.le_trans ihl (Nat.pow_le_pow_right (by decide : 0 < 2) ll)
        have br := Nat.le_trans ihr (Nat.pow_le_pow_right (by decide : 0 < 2) rr)
        simp only [baseWeight, ite_eq_right h22, Nat.one_mul, level, Nat.pow_succ]
        omega

/-! A discrete supporting-line potential.  At a (2,2) root the LEFT
induction parameter is j-1, while the RIGHT one remains j.  The constants
match exactly: 6*2^(h-2+j-1)+2^(h-2+j) = 2^(h+j). -/
theorem baseWeight_tradeoff {t : Tree} (ht : RankWAVL t) (j : Nat) :
    3 ^ j * baseWeight t ≤ 6 ^ j * (size t + 1) + 2 ^ (level t + j) := by
  induction ht generalizing j with
  | nil =>
      have hp : 3 ^ j ≤ 6 ^ j := Nat.pow_le_pow_left (by decide) j
      simp only [baseWeight, size, level, Nat.mul_one, Nat.zero_add]
      exact Nat.le_trans hp (Nat.le_add_right ..)
  | @node key rank l r hl hr el er leaf ihl ihr =>
      cases j with
      | zero =>
          have hb := baseWeight_le_two_pow_level
            (RankWAVL.node (k := key) hl hr el er leaf)
          simp only [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
          omega
      | succ j =>
          by_cases h22 : is22 (.node key rank l r)
          · have dl := h22.1
            have dr := h22.2
            change level l + 2 = rank + 1 at dl
            change level r + 2 = rank + 1 at dr
            have he : level r = level l := by omega
            have hb := Nat.add_le_add (Nat.mul_le_mul_left 6 (ihl j)) (ihr (j + 1))
            have hpow : 2 ^ (rank + 1 + (j + 1)) = 8 * 2 ^ (level l + j) := by
              have hexp : rank + 1 + (j + 1) = (level l + j) + 3 := by omega
              rw [hexp, Nat.pow_add]
              simp [Nat.mul_comm]
            simp only [baseWeight, ite_eq_left h22, size, level]
            rw [hpow]
            rw [he] at hb
            simp only [Nat.pow_succ, Nat.pow_add] at hb ⊢
            grind
          · have ll : level l ≤ rank := by unfold edge at el; omega
            have rr : level r ≤ rank := by unfold edge at er; omega
            have pl := Nat.pow_le_pow_right (by decide : 0 < 2)
              (Nat.add_le_add_right ll (j + 1))
            have pr := Nat.pow_le_pow_right (by decide : 0 < 2)
              (Nat.add_le_add_right rr (j + 1))
            have hb := Nat.add_le_add (ihl (j + 1)) (ihr (j + 1))
            have he : 2 ^ (level l + (j + 1)) + 2 ^ (level r + (j + 1)) ≤
                2 ^ (rank + 1 + (j + 1)) := by
              have hh := Nat.add_le_add pl pr
              have hexp : rank + 1 + (j + 1) = (rank + (j + 1)) + 1 := by omega
              rw [hexp, Nat.pow_succ]
              omega
            simp only [baseWeight, ite_eq_right h22, Nat.one_mul, size, level]
            simp only [Nat.mul_add] at hb ⊢
            omega

theorem baseWeight_ternary_bound {t : Tree} (ht : RankWAVL t)
    (j : Nat) (hsize : size t + 1 ≤ 3 ^ j) :
    baseWeight t ≤ 3 * 2 ^ j * (size t + 1) := by
  have hb := baseWeight_tradeoff ht j
  have hp := pow_level_quadratic ht
  have hm := Nat.mul_le_mul_right (2 ^ j) hp
  have hn := Nat.mul_le_mul_right (size t + 1) hsize
  have hs := Nat.mul_le_mul_left (2 * 2 ^ j) hn
  have he : 6 ^ j = 3 ^ j * 2 ^ j := by rw [← Nat.mul_pow]
  rw [Nat.pow_add] at hb
  have herr : 2 ^ level t * 2 ^ j ≤ 2 * (6 ^ j * (size t + 1)) := by
    calc
      _ ≤ (2 * (size t + 1) ^ 2) * 2 ^ j := hm
      _ = (2 * 2 ^ j) * ((size t + 1) * (size t + 1)) := by
        simp [Nat.pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (2 * 2 ^ j) * (3 ^ j * (size t + 1)) := hs
      _ = 2 * (6 ^ j * (size t + 1)) := by rw [he]; ac_rfl
  have hsum := Nat.le_trans hb (Nat.add_le_add_left herr (6 ^ j * (size t + 1)))
  have heq : 6 ^ j * (size t + 1) + 2 * (6 ^ j * (size t + 1)) =
      3 ^ j * (3 * 2 ^ j * (size t + 1)) := by rw [he]; grind
  rw [heq] at hsum
  have hfinal := hsum
  exact Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by decide))

theorem baseWeight_ternary_envelope {t : Tree} (ht : RankWAVL t)
    (j : Nat) (hsize : size t + 1 ≤ 3 ^ j) :
    baseWeight t ≤ 3 * 6 ^ j := by
  have hb := baseWeight_ternary_bound ht j hsize
  have hm := Nat.mul_le_mul_left (3 * 2 ^ j) hsize
  apply Nat.le_trans hb
  apply Nat.le_trans hm
  rw [show 6 ^ j = 2 ^ j * 3 ^ j by rw [← Nat.mul_pow]]
  simp [Nat.mul_assoc]

theorem OriginalProvenance.avl_base_ternary_bound {target base : Tree}
    (hp : OriginalProvenance 0 target base) (ht : RankWAVL target) (ha : RankAVL base)
    (j : Nat) (hsize : size target + 1 ≤ 3 ^ j) :
    size base + 1 ≤ 3 * 6 ^ j := by
  have he := hp.avl_base_size (rankAVL_no22 ha)
  simp only [Nat.pow_zero, Nat.one_mul] at he
  rw [he]
  exact baseWeight_ternary_envelope ht j hsize

end WAVLTree
