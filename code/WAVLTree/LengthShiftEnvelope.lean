import WAVLTree.LengthCounterexamples

namespace WAVLTree

theorem shiftEnergy_nil : shiftEnergy .nil = 0 := by simp [shiftEnergy, downLength, upLength_nil]

theorem shiftEnergy_leaf (key : Rat) : shiftEnergy (.node key 0 .nil .nil) = 2 := by
  simp [shiftEnergy, downLength, upLength_leaf]

theorem shiftEnergy_small {t : Tree} (ht : RankAVL t) :
    (level t = 0 → shiftEnergy t = 0) ∧
    (level t = 1 → shiftEnergy t = 2) ∧
    (level t = 2 → 2 ≤ shiftEnergy t ∧ shiftEnergy t ≤ 4) := by
  cases ht with
  | nil => simp [level, shiftEnergy_nil]
  | @node key rank l r hl hr el er one =>
      constructor
      · simp [level]
      constructor
      · intro hh
        have hz : rank = 0 := by simp only [level] at hh; omega
        subst rank
        have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
        have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
        subst l; subst r
        exact shiftEnergy_leaf _
      · intro hh
        have hz : rank = 1 := by simp only [level] at hh; omega
        subst rank
        have child : ∀ u, RankAVL u → level u ≤ 1 →
            (level u = 0 ∧ shiftEnergy u = 0) ∨
            (level u = 1 ∧ shiftEnergy u = 2 ∧ shiftEnergy (truncate u) = 0) := by
          intro u hu hb
          cases hu with
          | nil => exact .inl ⟨rfl, shiftEnergy_nil⟩
          | @node k q a b ha hb' ea eb eo =>
              have hq : q = 0 := by simp only [level] at hb; omega
              subst q
              have aa : a = .nil := level_zero_nil (by unfold edge at ea; omega)
              have bb : b = .nil := level_zero_nil (by unfold edge at eb; omega)
              subst a; subst b
              exact .inr ⟨rfl, shiftEnergy_leaf _, shiftEnergy_nil⟩
        have ll := child l hl (by unfold edge at el; omega)
        have rr := child r hr (by unfold edge at er; omega)
        rw [shiftEnergy_node_pos (by decide)]
        rcases ll with ⟨ll, le⟩ | ⟨ll, le, lt⟩ <;>
          rcases rr with ⟨rr, re⟩ | ⟨rr, re, rt⟩
        all_goals simp only [ll, rr] at one ⊢
        all_goals simp_all

theorem shiftEnergy_truncate_node {key : Rat} {rank : Nat} {l r : Tree}
    (_el : edge (rank + 1) l) (_er : edge (rank + 1) r) (hp : 2 ≤ rank) :
    shiftEnergy (truncate (.node key rank l r)) =
      shiftEnergy (truncate l) + shiftEnergy (truncate r) +
        if level l = rank ∧ level r = rank then shiftEnergy (truncate (truncate l)) else 0 := by
  rw [truncate_node_pos (by omega), shiftEnergy_node_pos (by omega)]
  have he : (level (truncate l) = rank - 1 ∧ level (truncate r) = rank - 1) ↔
      (level l = rank ∧ level r = rank) := by
    rw [truncate_level, truncate_level]
    unfold edge at _el _er
    omega
  simp only [he]

theorem shiftEnergy_truncate_twice_node {key : Rat} {rank : Nat} {l r : Tree}
    (el : edge (rank + 1) l) (er : edge (rank + 1) r) (hp : 3 ≤ rank) :
    shiftEnergy (truncate (truncate (.node key rank l r))) =
      shiftEnergy (truncate (truncate l)) + shiftEnergy (truncate (truncate r)) +
        if level l = rank ∧ level r = rank then
          shiftEnergy (truncate (truncate (truncate l))) else 0 := by
  rw [truncate_node_pos (by omega), shiftEnergy_truncate_node]
  · have he : (level (truncate l) = rank - 1 ∧ level (truncate r) = rank - 1) ↔
        (level l = rank ∧ level r = rank) := by
      rw [truncate_level, truncate_level]
      unfold edge at el er
      omega
    simp only [he]
  · unfold edge at el ⊢; rw [truncate_level]; omega
  · unfold edge at er ⊢; rw [truncate_level]; omega
  · omega

/-! Two boundary-aware envelopes. The upper envelope applies only above
level one; omitting that condition would fail on every leaf. -/
theorem shiftEnergy_truncation_envelopes (budget : Nat) :
    ∀ t, RankAVL t → level t ≤ budget →
      shiftEnergy (truncate t) + shiftEnergy (truncate (truncate t)) ≤ shiftEnergy t ∧
      (2 ≤ level t → shiftEnergy t ≤
        2 * shiftEnergy (truncate t) + shiftEnergy (truncate (truncate t))) := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
      intro t ht hb
      cases ht with
      | nil => simp [shiftEnergy_nil, truncate, level]
      | @node key rank l r hl hr el er one =>
          have ll : level l ≤ rank := by unfold edge at el; omega
          have rr : level r ≤ rank := by unfold edge at er; omega
          have small : rank < budget := by simp only [level] at hb; omega
          have il := ih rank small l hl ll
          have ir := ih rank small r hr rr
          cases rank with
          | zero =>
              have le : l = .nil := level_zero_nil (by omega)
              have re : r = .nil := level_zero_nil (by omega)
              subst l; subst r
              simp [truncate, shiftEnergy_leaf, shiftEnergy_nil, level]
          | succ rank =>
              have ht : RankAVL (.node key (rank + 1) l r) := .node hl hr el er one
              cases rank with
              | zero =>
                  have he := (shiftEnergy_small ht).2.2 rfl
                  have he' := (shiftEnergy_small (rankAVL_truncate_valid ht)).2.1
                    (by rw [truncate_level]; rfl)
                  have he'' := (shiftEnergy_small
                    (rankAVL_truncate_valid (rankAVL_truncate_valid ht))).1
                    (by rw [truncate_level, truncate_level]; rfl)
                  simp only [level] at *
                  omega
              | succ rank =>
                  cases rank with
                  | zero =>
                      have child : ∀ u, RankAVL u → edge 3 u →
                          2 ≤ shiftEnergy u ∧ shiftEnergy u ≤ 4 ∧
                          shiftEnergy (truncate u) = (if level u = 2 then 2 else 0) := by
                        intro u hu eu
                        have ee : level u = 1 ∨ level u = 2 := by unfold edge at eu; omega
                        rcases ee with ee | ee
                        · have e := (shiftEnergy_small hu).2.1 ee
                          have z := (shiftEnergy_small (rankAVL_truncate_valid hu)).1
                            (by rw [truncate_level, ee])
                          simp [e, z, ee]
                        · have e := (shiftEnergy_small hu).2.2 ee
                          have z := (shiftEnergy_small (rankAVL_truncate_valid hu)).2.1
                            (by rw [truncate_level, ee])
                          simp [z, ee, e]
                      have cl := child l hl el
                      have cr := child r hr er
                      have et := (shiftEnergy_small
                        (rankAVL_truncate_valid (rankAVL_truncate_valid ht))).2.1
                        (by rw [truncate_level, truncate_level]; rfl)
                      rw [shiftEnergy_node_pos (by decide),
                        shiftEnergy_truncate_node el er (by decide)]
                      have zl := (shiftEnergy_small
                        (rankAVL_truncate_valid (rankAVL_truncate_valid hl))).1
                        (by rw [truncate_level, truncate_level]; unfold edge at el; omega)
                      have zr := (shiftEnergy_small
                        (rankAVL_truncate_valid (rankAVL_truncate_valid hr))).1
                        (by rw [truncate_level, truncate_level]; unfold edge at er; omega)
                      simp only [Nat.zero_add, Nat.reduceAdd] at et ⊢
                      by_cases ll2 : level l = 2 <;> by_cases rr2 : level r = 2
                      all_goals simp only [ll2, rr2, and_self, and_false, false_and,
                        ite_true, ite_false] at cl cr ⊢
                      · omega
                      · have rr1 : level r = 1 := by unfold edge at er; omega
                        have ee := (shiftEnergy_small hr).2.1 rr1
                        omega
                      · have ll1 : level l = 1 := by unfold edge at el; omega
                        have ee := (shiftEnergy_small hl).2.1 ll1
                        omega
                      · unfold edge at el er
                        omega
                  | succ rank =>
                      have tl : level (truncate l) ≤ rank + 3 := by rw [truncate_level]; omega
                      have it := ih (rank + 3) small (truncate l)
                        (rankAVL_truncate_valid hl) tl
                      have bl : 2 ≤ level l := by unfold edge at el; omega
                      have br : 2 ≤ level r := by unfold edge at er; omega
                      have bt : level l = rank + 3 → 2 ≤ level (truncate l) := by
                        intro ee; rw [truncate_level, ee]; omega
                      rw [shiftEnergy_node_pos (by omega),
                        shiftEnergy_truncate_node el er (by omega),
                        shiftEnergy_truncate_twice_node el er (by omega)]
                      split
                      · rename_i hc
                        have iu := it.2 (bt hc.1)
                        have iu' := il.2 bl
                        have iu'' := ir.2 br
                        omega
                      · have iu := il.2 bl
                        have iu' := ir.2 br
                        omega

theorem shiftEnergy_truncate_lower {t : Tree} (ht : RankAVL t) :
    shiftEnergy (truncate t) + shiftEnergy (truncate (truncate t)) ≤ shiftEnergy t :=
  (shiftEnergy_truncation_envelopes (level t) t ht (Nat.le_refl _)).1

theorem shiftEnergy_truncate_upper {t : Tree} (ht : RankAVL t) (hh : 2 ≤ level t) :
    shiftEnergy t ≤ 2 * shiftEnergy (truncate t) + shiftEnergy (truncate (truncate t)) :=
  (shiftEnergy_truncation_envelopes (level t) t ht (Nat.le_refl _)).2 hh

theorem shiftEnergy_lift_node (key : Rat) (rank : Nat) (l r : Tree) :
    shiftEnergy (lift freshAux none none (.node key rank l r)) =
      shiftEnergy (lift freshAux none (some key) l) +
      shiftEnergy (lift freshAux (some key) none r) +
        if level l = rank ∧ level r = rank then shiftEnergy l else 0 := by
  simp only [lift]
  rw [shiftEnergy_node_pos (by omega)]
  have he : (level (lift freshAux none (some key) l) = rank + 1 ∧
      level (lift freshAux (some key) none r) = rank + 1) ↔
      (level l = rank ∧ level r = rank) := by
    rw [lift_level, lift_level]; omega
  simp only [he, truncate_lift_any]

theorem shiftEnergy_lift_bounds {t : Tree} (ht : RankAVL t)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    shiftEnergy t + shiftEnergy (truncate t) ≤ shiftEnergy (lift aux lo hi t) ∧
    (t ≠ .nil → shiftEnergy (lift aux lo hi t) ≤
      2 * shiftEnergy t + shiftEnergy (truncate t)) := by
  suffices core : ∀ t, RankAVL t →
      shiftEnergy t + shiftEnergy (truncate t) ≤ shiftEnergy (lift freshAux none none t) ∧
      (t ≠ .nil → shiftEnergy (lift freshAux none none t) ≤
        2 * shiftEnergy t + shiftEnergy (truncate t)) by
    have hs := (RankShape.refl t).lift_shape aux freshAux lo hi none none
    have he : shiftEnergy (lift aux lo hi t) = shiftEnergy (lift freshAux none none t) := by
      unfold shiftEnergy; rw [hs.down_eq _ (Nat.le_refl _), hs.up_eq]
    rw [he]
    exact core t ht
  intro t ht
  induction ht with
  | nil => simp [lift, truncate, shiftEnergy_nil, shiftEnergy_leaf]
  | @node key rank l r hl hr el er one il ir =>
      have changeBounds (u : Tree) (low high : Option Rat) :
          shiftEnergy (lift freshAux low high u) = shiftEnergy (lift freshAux none none u) := by
        have hs := (RankShape.refl u).lift_shape freshAux freshAux low high none none
        unfold shiftEnergy; rw [hs.down_eq _ (Nat.le_refl _), hs.up_eq]
      rw [shiftEnergy_lift_node]
      simp only [changeBounds]
      cases rank with
      | zero =>
          have le : l = .nil := level_zero_nil (by unfold edge at el; omega)
          have re : r = .nil := level_zero_nil (by unfold edge at er; omega)
          subst l; subst r
          simp [shiftEnergy_leaf, shiftEnergy_nil, lift, truncate, level]
      | succ rank =>
          have valid : RankAVL (.node key (rank + 1) l r) := .node hl hr el er one
          cases rank with
          | zero =>
              have child : ∀ u, RankAVL u → level u ≤ 1 →
                  (level u = 0 ∧ shiftEnergy u = 0 ∧
                    shiftEnergy (lift freshAux none none u) = 2) ∨
                  (level u = 1 ∧ shiftEnergy u = 2 ∧
                    shiftEnergy (lift freshAux none none u) = 4) := by
                intro u hu hb
                cases hu with
                | nil => exact .inl ⟨rfl, shiftEnergy_nil, shiftEnergy_leaf _⟩
                | @node k q a b ha hb' ea eb eo =>
                    have hq : q = 0 := by simp only [level] at hb; omega
                    subst q
                    have aa : a = .nil := level_zero_nil (by unfold edge at ea; omega)
                    have bb : b = .nil := level_zero_nil (by unfold edge at eb; omega)
                    subst a; subst b
                    refine .inr ⟨rfl, shiftEnergy_leaf _, ?_⟩
                    simp [lift, shiftEnergy_node_pos, shiftEnergy_leaf, truncate, shiftEnergy_nil, level]
              have cl := child l hl (by unfold edge at el; omega)
              have cr := child r hr (by unfold edge at er; omega)
              have et := (shiftEnergy_small (rankAVL_truncate_valid valid)).2.1
                (by rw [truncate_level]; rfl)
              rw [shiftEnergy_node_pos (by decide)]
              simp only [Nat.zero_add] at et ⊢
              rcases cl with ⟨ll, le, lf⟩ | ⟨ll, le, lf⟩ <;>
                rcases cr with ⟨rr, re, rf⟩ | ⟨rr, re, rf⟩
              all_goals simp only [ll, rr, le, re, lf, rf] at one ⊢
              all_goals simp_all
              all_goals omega
          | succ rank =>
              have ln : l ≠ .nil := by intro hh; subst l; unfold edge at el; simp [level] at el
              have rn : r ≠ .nil := by intro hh; subst r; unfold edge at er; simp [level] at er
              have ul := il.2 ln
              have ur := ir.2 rn
              have fl := shiftEnergy_truncate_lower hl
              have pl := shiftEnergy_truncate_upper hl
              rw [shiftEnergy_node_pos (by omega), shiftEnergy_truncate_node el er (by omega)]
              by_cases hc : level l = rank + 2 ∧ level r = rank + 2
              · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
                have pu := pl (by omega)
                omega
              · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
                omega

end WAVLTree
