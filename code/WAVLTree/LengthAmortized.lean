import WAVLTree.LengthRecipe

namespace WAVLTree

/-! A single budget for both base growth and Restore work, summed over the
ORIGINAL (2,2) nodes. The actual dynamic subtrees are not counted repeatedly
against one common root-rank bound. -/
def restorePotential : Tree → Nat
  | .nil => 0
  | .node key rank l r =>
      restorePotential l + restorePotential r +
        if is22 (.node key rank l r) then 2 * shiftBudget (level l + 1) else 0

theorem restorePotential_no22 {t : Tree} (ht : No22 t) : restorePotential t = 0 := by
  induction t with
  | nil => rfl
  | node k rank l r ihl ihr =>
      simp only [restorePotential, ite_eq_right ht.1, ihl ht.2.1, ihr ht.2.2,
        Nat.add_zero]

theorem LeftLiftReplacement.potential_drop {a t p : Tree} (h : LeftLiftReplacement a t p) :
    restorePotential p + 2 * shiftBudget (level a + 1) = restorePotential t := by
  induction h with
  | @here key rank b h22 ha hb aux lo hi =>
      have hn : ¬ is22 (.node key rank (lift aux lo hi a) b) := by
        intro hh
        have hleft := hh.1
        rw [lift_level] at hleft
        have he := h22.1
        omega
      simp only [restorePotential, ite_eq_left h22, ite_eq_right hn,
        restorePotential_no22 (rankAVL_no22 ha), restorePotential_no22 (rankAVL_no22 hb),
        restorePotential_no22 (rankAVL_no22 (rankAVL_lift_valid aux lo hi ha)),
        Nat.add_zero]
  | @left key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank p r) := by
        simp only [is22, h.level_eq]
      simp only [restorePotential]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc), h.level_eq]
        omega
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        omega
  | @right key rank l r p h ih =>
      have he : is22 (.node key rank l r) ↔ is22 (.node key rank l p) := by
        simp only [is22, h.level_eq]
      simp only [restorePotential]
      by_cases hc : is22 (.node key rank l r)
      · rw [ite_eq_left hc, ite_eq_left (he.mp hc)]
        omega
      · rw [ite_eq_right hc, ite_eq_right (fun hh => hc (he.mpr hh))]
        omega

theorem restorePotential_rank_bound {t : Tree} (ht : RankWAVL t) :
    restorePotential t ≤ shiftBudget (level t + 1) := by
  induction ht with
  | nil => simp [restorePotential, level, shiftBudget]
  | @node key rank l r hl hr el er guard ihl ihr =>
      by_cases hc : is22 (.node key rank l r)
      · have dl := hc.1
        have dr := hc.2
        change level l + 2 = rank + 1 at dl
        change level r + 2 = rank + 1 at dr
        have he : level r = level l := by omega
        rw [he] at ihr
        simp only [restorePotential, ite_eq_left hc]
        change restorePotential l + restorePotential r + 2 * shiftBudget (level l + 1) ≤
          shiftBudget (rank + 2)
        have hm : rank + 2 = level l + 3 := by omega
        rw [hm, shiftBudget, shiftBudget]
        omega
      · have ll : level l ≤ rank := by unfold edge at el; omega
        have rr : level r ≤ rank := by unfold edge at er; omega
        have bl := shiftBudget_mono (Nat.add_le_add_right ll 1)
        have br := shiftBudget_mono (Nat.add_le_add_right rr 1)
        simp only [restorePotential, ite_eq_right hc, Nat.add_zero]
        change restorePotential l + restorePotential r ≤ shiftBudget (rank + 2)
        rw [shiftBudget]
        omega

theorem LeftLiftConstruction.amortized_bound {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (hc : LeftLiftConstruction target ops ev base costs) :
    ops.length ≤ size target + restorePotential target := by
  induction hc with
  | base ha hc =>
      have he := hc.exact_length
      simp only [List.sum_nil, Nat.add_zero] at he
      omega
  | @step target pred base key rank a b path priorOps suffix prefixEv suffixEv costs
      hd hp hlen hbound hsize hrep prior ih =>
      obtain ⟨states, hstates⟩ := hp.2.2.2.2.1.toValid.toStates
      have ht := hstates.finish_valid
      have ha := (deepest22_children_avl ht hd).1.1
      have hr := restore_rank_budget ha
      have hs := rankWAVL_size_upper_at_level (rankAVL_wavl ha)
      have hb := shiftBudget_pow_lower (level a)
      have hd := hrep.potential_drop
      rw [List.length_append]
      omega

theorem recipeLength_amortized_bound {target : Tree} (ht : WAVL target) :
    recipeLength target ≤ size target + restorePotential target := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  rw [← he]
  exact hc.amortized_bound

theorem recipeLength_rank_bound {target : Tree} (ht : WAVL target) :
    recipeLength target ≤ 2 * shiftBudget (level target + 1) := by
  have hb := recipeLength_amortized_bound ht
  have hp := restorePotential_rank_bound ht.1
  have hs := rankWAVL_size_upper_at_level ht.1
  have hr := shiftBudget_pow_lower (level target)
  omega

theorem recipeLength_dyadic_bound {target : Tree} (ht : WAVL target)
    (j : Nat) (hsize : size target + 1 ≤ 2 ^ j) :
    recipeLength target ≤ 2 * shiftBudget (2 * j + 2) := by
  have hr := pow_level_quadratic ht.1
  have hm := Nat.mul_le_mul hsize hsize
  have he : 2 * (2 ^ j * 2 ^ j) = 2 ^ (2 * j + 1) := by
    rw [Nat.mul_comm 2 j, Nat.pow_add, Nat.pow_mul, Nat.pow_two]
    simp [Nat.mul_comm]
  have hpow : 2 ^ level target ≤ 2 ^ (2 * j + 1) := by
    rw [Nat.pow_two] at hr
    rw [← he]
    exact Nat.le_trans hr (Nat.mul_le_mul_left 2 hm)
  have hlev : level target ≤ 2 * j + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hb := recipeLength_rank_bound ht
  have hmon := shiftBudget_mono (show level target + 1 ≤ 2 * j + 2 by omega)
  omega

end WAVLTree
