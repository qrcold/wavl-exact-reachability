import WAVLTree.LengthEnergyExtremal

namespace WAVLTree

theorem RankShape.rankAVL {t u : Tree} (hs : RankShape t u) (ht : RankAVL t) :
    RankAVL u := by
  induction hs with
  | nil => exact .nil
  | @node key key' rank l r l' r' sl sr il ir =>
      cases ht with
      | node hl hr el er one =>
          apply RankAVL.node (il hl) (ir hr)
          · unfold edge at el ⊢; rw [← sl.level_eq]; exact el
          · unfold edge at er ⊢; rw [← sr.level_eq]; exact er
          · rw [← sl.level_eq, ← sr.level_eq]; exact one

theorem RankShape.shiftEnergy_eq {t u : Tree} (hs : RankShape t u) :
    shiftEnergy t = shiftEnergy u := by
  unfold shiftEnergy
  rw [hs.down_eq _ (Nat.le_refl _), hs.up_eq]

theorem rankAVL_fibonacci_density {t : Tree} (ht : RankAVL t) :
    fibRank (level t) ≤ size t + 1 := by
  induction ht with
  | nil => decide
  | @node key rank l r hl hr el er one il ir =>
      cases rank with
      | zero =>
          have ll : l = .nil := level_zero_nil (by unfold edge at el; omega)
          have rr : r = .nil := level_zero_nil (by unfold edge at er; omega)
          subst l; subst r; simp [level, size, fibRank]
      | succ rank =>
          have ll : rank ≤ level l := by unfold edge at el; omega
          have rr : rank ≤ level r := by unfold edge at er; omega
          have bl := Nat.le_trans (fibRank_mono ll) il
          have br := Nat.le_trans (fibRank_mono rr) ir
          change level l + 1 = rank + 1 + 1 ∨ level r + 1 = rank + 1 + 1 at one
          change fibRank (rank + 2) ≤ size l + size r + 1 + 1
          rw [fibRank]
          rcases one with one | one
          · have hh : level l = rank + 1 := by omega
            rw [hh] at il; omega
          · have hh : level r = rank + 1 := by omega
            rw [hh] at ir; omega

theorem fibRank_six_growth (h : Nat) : 17 * fibRank h ≤ fibRank (h + 6) := by
  have a : fibRank (h + 1) + fibRank (h + 1) ≥ 3 * fibRank h := by
    cases h with
    | zero => decide
    | succ h =>
        have m : fibRank (h + 1) ≤ 2 * fibRank h := by
          cases h with
          | zero => decide
          | succ h =>
              have mh := fibRank_step h
              have eh : fibRank (h + 2) = fibRank (h + 1) + fibRank h := rfl
              simp only [Nat.add_assoc, Nat.reduceAdd] at *
              omega
        have e : fibRank (h + 2) = fibRank (h + 1) + fibRank h := rfl
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
  have b : fibRank (h + 6) = 8 * fibRank (h + 1) + 5 * fibRank h := by
    have e2 : fibRank (h + 2) = fibRank (h + 1) + fibRank h := rfl
    have e3 : fibRank (h + 3) = fibRank (h + 2) + fibRank (h + 1) := rfl
    have e4 : fibRank (h + 4) = fibRank (h + 3) + fibRank (h + 2) := rfl
    have e5 : fibRank (h + 5) = fibRank (h + 4) + fibRank (h + 3) := rfl
    have e6 : fibRank (h + 6) = fibRank (h + 5) + fibRank (h + 4) := rfl
    omega
  omega

theorem shiftBudget_six_growth (h : Nat) (hh : 1 ≤ h) :
    shiftBudget (h + 6) ≤ 204 * shiftBudget h := by
  have a : 2 * shiftBudget (h + 1) ≤ 5 * shiftBudget h := by
    cases h with
    | zero => omega
    | succ h =>
        cases h with
        | zero => decide
        | succ h =>
            have e : shiftBudget (h + 3) = 2 * shiftBudget (h + 2) + shiftBudget (h + 1) := rfl
            have f : shiftBudget (h + 2) = 2 * shiftBudget (h + 1) + shiftBudget h := rfl
            simp only [Nat.add_assoc, Nat.reduceAdd] at *
            omega
  have b : shiftBudget (h + 6) = 70 * shiftBudget (h + 1) + 29 * shiftBudget h := by
    have e2 : shiftBudget (h + 2) = 2 * shiftBudget (h + 1) + shiftBudget h := rfl
    have e3 : shiftBudget (h + 3) = 2 * shiftBudget (h + 2) + shiftBudget (h + 1) := rfl
    have e4 : shiftBudget (h + 4) = 2 * shiftBudget (h + 3) + shiftBudget (h + 2) := rfl
    have e5 : shiftBudget (h + 5) = 2 * shiftBudget (h + 4) + shiftBudget (h + 3) := rfl
    have e6 : shiftBudget (h + 6) = 2 * shiftBudget (h + 5) + shiftBudget (h + 4) := rfl
    omega
  omega

theorem fibRank_block_lower (j h : Nat) :
    17 ^ j * fibRank h ≤ fibRank (6 * j + h) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have b := fibRank_six_growth (6 * j + h)
      have m := Nat.mul_le_mul_left 17 ih
      rw [Nat.pow_succ]
      have e : 6 * (j + 1) + h = 6 * j + h + 6 := by omega
      rw [e]; grind only

theorem shiftBudget_block_upper (j : Nat) :
    shiftBudget (6 * j + 6) ≤ 140 * 204 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
      have b := shiftBudget_six_growth (6 * j + 6) (by omega)
      have m := Nat.mul_le_mul_left 204 ih
      rw [Nat.pow_succ]
      have e : 6 * (j + 1) + 6 = 6 * j + 6 + 6 := by omega
      rw [e]; grind only

theorem rankAVL_energy_base_scale {t : Tree} (ht : RankAVL t) (j : Nat)
    (hs : size t + 1 ≤ 17 ^ j) :
    level t ≤ 6 * j ∧ shiftEnergy t ≤ 140 * 204 ^ j := by
  have d := rankAVL_fibonacci_density ht
  have f := fibRank_block_lower j 1
  have h : level t ≤ 6 * j := by
    by_cases hn : level t ≤ 6 * j
    · exact hn
    · have m := fibRank_mono (show 6 * j + 1 ≤ level t by omega)
      have p : 0 < 17 ^ j := Nat.pow_pos (by decide)
      simp only [fibRank] at f
      omega
  have e := down_up_rank_budget (6 * j + 6) t ht (by omega)
  have b := shiftBudget_block_upper j
  exact ⟨h, Nat.le_trans e b⟩

theorem CountedConstruction.base_eq_of_avl {t b : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat}
    (hc : CountedConstruction t ops ev b costs) (ht : RankAVL t) : b = t := by
  cases hc with
  | base => rfl
  | step hd hp hl hb hs hc =>
      have hn := hd.focusAt.no22 (rankAVL_no22 ht)
      exact False.elim (hn.1 hd.root22)

theorem every_avl_is_actual_base {b : Tree} (hb : AVL b) :
    ∃ ops ev costs states,
      LeftLiftConstruction b ops ev b costs ∧
      OriginalSpaceWitness b ops ev b costs states ∧
      ops.length = size b ∧ baseEnergy b = shiftEnergy b := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ :=
    wavl_exact_recipe_length ⟨rankAVL_wavl hb.1, hb.2⟩
  have eq := hc.counted.base_eq_of_avl hb.1
  subst base
  refine ⟨ops, ev, costs, states, hc, hw, ?_, ?_⟩
  · rw [he, recipeLength_avl hb.1]
  · simp only [baseEnergy, structuralBase_no22 (rankAVL_no22 hb.1)]

def UniformAVLEnergyBound (n cap : Nat) : Prop :=
  ∀ b, AVL b → size b ≤ n → shiftEnergy b ≤ cap

theorem avl_energy_scale_bound (n j : Nat) (hn : n + 1 ≤ 17 ^ j) :
    UniformAVLEnergyBound n (140 * 204 ^ j) := by
  intro b hb hs
  exact (rankAVL_energy_base_scale hb.1 j (by omega)).2

theorem target_energy_from_base_size {n m cap : Nat}
    (hsize : ∀ t, WAVL t → size t ≤ n → size (structuralBase t) ≤ m)
    (hb : UniformAVLEnergyBound m cap) : UniformEnergyBound n cap := by
  intro t ht hs
  let b := orderedCopy (structuralBase t) none none
  have shape : RankShape (structuralBase t) b := orderedCopy_shape ..
  have valid : AVL b := ⟨shape.rankAVL (structuralBase_rankAVL ht.1),
    orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
  have bound := hb b valid (by rw [← shape.size_eq]; exact hsize t ht hs)
  simpa only [baseEnergy, ← shape.shiftEnergy_eq] using bound

theorem rankAVL_energy_fibonacci_scale {t : Tree} (ht : RankAVL t) (j : Nat)
    (hs : size t + 1 < fibRank (j + 1)) :
    level t ≤ j ∧ shiftEnergy t ≤ shiftBudget j := by
  have density := rankAVL_fibonacci_density ht
  have levelbound : level t ≤ j := by
    by_cases le : level t ≤ j
    · exact le
    · have m := fibRank_mono (show j + 1 ≤ level t by omega)
      omega
  exact ⟨levelbound, down_up_rank_budget j t ht levelbound⟩

end WAVLTree
