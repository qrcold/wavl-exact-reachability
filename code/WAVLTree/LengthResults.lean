import WAVLTree.ThresholdLength

namespace WAVLTree

theorem padded_threshold_length (j slots : Nat) (hj : 4 ≤ j)
    (hlo : 64 * 3 ^ j ≤ slots) (hhi : slots ≤ 192 * 3 ^ j) :
    ∃ target, WAVL target ∧ size target + 1 = slots ∧
      recipeLength (thresholdTarget j) ≤ recipeLength target := by
  let k := balancedDepth j
  have hk : 2 ≤ k := by dsimp [k, balancedDepth]; omega
  obtain ⟨bl, bu⟩ := balancedDepth_bounds j
  change 2 * 3 ^ j ≤ 2 ^ k at bl
  change 2 ^ k ≤ 4 * 3 ^ j at bu
  have hcore := (threshold_balanced_bounds j).2.1
  change thresholdSlots k j ≤ 40 * 3 ^ j at hcore
  have hcl : thresholdSlots k j ≤ slots := by omega
  have hrl : 2 ^ (k + 1) ≤ slots - thresholdSlots k j := by
    rw [Nat.pow_succ]
    omega
  have hP : 48 ≤ 3 ^ j := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    have hc : 48 ≤ 3 ^ 4 := by decide
    exact Nat.le_trans hc hp
  have hbig : 192 * 3 ^ j ≤ 2 ^ k * 2 ^ k := by
    calc
      _ = (4 * 3 ^ j) * 48 := by grind
      _ ≤ (4 * 3 ^ j) * 3 ^ j := Nat.mul_le_mul_left _ hP
      _ = (2 * 3 ^ j) * (2 * 3 ^ j) := by grind
      _ ≤ _ := Nat.mul_le_mul bl bl
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [Nat.mul_comm 2 k, Nat.pow_mul, Nat.pow_two]
  have hru : slots - thresholdSlots k j ≤ 2 ^ (2 * k) := by rw [hpow]; omega
  have hdiv : (2 * k) / 2 + 1 = k + 1 := by omega
  have hs := rankedSlots_interpolate (2 * k) (slots - thresholdSlots k j)
    (by omega) (by simpa only [hdiv] using hrl) hru
  obtain ⟨r, hrr, hor, hlr, hsr⟩ := hs (some 0) none (by
    intro a b ha hb; cases hb)
  let l := thresholdTree k j none (some 0)
  have hll : level l = 2 * k + 1 := thresholdTree_level _ _ _ _
  have hsl : size l + 1 = thresholdSlots k j := thresholdTree_size _ _ _ _
  have hrl' : RankWAVL l := thresholdTree_rank _ _ _ _
  have hol : Ordered none (some 0) l := thresholdTree_ordered _ _ (by
    intro a b ha hb; cases ha)
  let target := Tree.node 0 (2 * k + 1) l r
  have hrt : RankWAVL target := .node hrl' hrr
    (Or.inl (by rw [hll])) (Or.inr (by rw [hlr]))
    (by intro hnil; rw [hnil] at hll; simp only [level] at hll; omega)
  have hot : Ordered none none target := ⟨by simp [keyWithin], hol, hor⟩
  have hn : ¬ is22 target := by
    intro hc
    have hh := hc.1
    change level l + 2 = 2 * k + 1 + 1 at hh
    omega
  refine ⟨target, ⟨hrt, hot⟩, ?_, ?_⟩
  · change size l + size r + 1 + 1 = slots
    omega
  · have he : recipeLength l = recipeLength (thresholdTarget j) := by
      dsimp [l, thresholdTarget, k]
      rw [threshold_recipe_length, threshold_recipe_length]
    rw [← he]
    change recipeLength l ≤ recipeLength (.node 0 (2 * k + 1) l r)
    rw [recipeLength_node, ite_eq_right hn]
    omega

theorem wavl_reachable_length_refined {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      ops.length = recipeLength target ∧
      ops.length ≤ size target + restorePotential target ∧
      ops.length ≤ 2 * shiftBudget (level target + 1) ∧
      ∀ j, size target + 1 ≤ 2 ^ j → ops.length ≤ 2 * shiftBudget (2 * j + 2) := by
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  refine ⟨ops, ev, base, costs, states, hc, hw, he, ?_, ?_, ?_⟩
  · rw [he]; exact recipeLength_amortized_bound ht
  · rw [he]; exact recipeLength_rank_bound ht
  · intro j hj; rw [he]; exact recipeLength_dyadic_bound ht j hj

theorem worst_length_lower_every_size (n : Nat) (hn : 5184 ≤ n) :
    ∃ j target ops ev base costs states,
      4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      WAVL target ∧ size target = n ∧
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      shiftBudget (2 * balancedDepth j) ≤ 2 ^ (j - 1) * ops.length := by
  obtain ⟨j, hj, hl, hu⟩ := ternary_size_band (n + 1) (by omega)
  obtain ⟨target, ht, hs, hb⟩ := padded_threshold_length j (n + 1) hj hl hu
  obtain ⟨ops, ev, base, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length ht
  have hlow := threshold_target_length_lower (j - 1)
  have hj' : j - 1 + 1 = j := by omega
  rw [hj'] at hlow
  have hm := Nat.mul_le_mul_left (2 ^ (j - 1)) hb
  rw [← he] at hm
  exact ⟨j, target, ops, ev, base, costs, states, hj, hl, hu, ht, by omega, hc, hw,
    Nat.le_trans hlow hm⟩

def MaxRecipeLength (n m : Nat) : Prop :=
  (∃ target, WAVL target ∧ size target = n ∧ recipeLength target = m) ∧
    ∀ target, WAVL target → size target = n → recipeLength target ≤ m

private theorem bounded_length_max (cap : Nat) (P : Nat → Prop) :
    (∃ p, P p) → (∀ p, P p → p ≤ cap) →
      ∃ m, P m ∧ ∀ p, P p → p ≤ m := by
  classical
  induction cap with
  | zero =>
      intro hne hb
      obtain ⟨m, hm⟩ := hne
      refine ⟨m, hm, ?_⟩
      intro p hp
      have hbp := hb p hp
      omega
  | succ cap ih =>
      intro hne hb
      by_cases hp : P (cap + 1)
      · exact ⟨cap + 1, hp, hb⟩
      · have hb' : ∀ p, P p → p ≤ cap := by
          intro p hpp
          have hbp := hb p hpp
          have hne : p ≠ cap + 1 := by intro he; subst p; exact hp hpp
          omega
        exact ih hne hb'

theorem maxRecipeLength_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      MaxRecipeLength n m ∧
      shiftBudget (2 * balancedDepth j) ≤ 2 ^ (j - 1) * m ∧
      ∀ d, n + 1 ≤ 2 ^ d → m ≤ 2 * shiftBudget (2 * d + 2) := by
  obtain ⟨j, target, ops, ev, base, costs, states, hj, hl, hu, ht, hs, hc, hw, hlow⟩ :=
    worst_length_lower_every_size n hn
  let P := fun m => ∃ t, WAVL t ∧ size t = n ∧ recipeLength t = m
  have hnon : ∃ m, P m := ⟨recipeLength target, target, ht, hs, rfl⟩
  have hpow : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hb : ∀ p, P p → p ≤ 2 * shiftBudget (2 * (n + 1) + 2) := by
    intro p hp
    obtain ⟨t, htt, hsz, he⟩ := hp
    rw [← he]
    exact recipeLength_dyadic_bound htt (n + 1) (by simpa [hsz] using hpow)
  obtain ⟨m, hm, hmax⟩ := bounded_length_max _ P hnon hb
  have hbest := hmax _ (show P (recipeLength target) from ⟨target, ht, hs, rfl⟩)
  rw [hc.exact_length] at hlow
  refine ⟨j, m, hj, hl, hu, ⟨hm, ?_⟩, ?_, ?_⟩
  · intro t htv hsz
    exact hmax _ ⟨t, htv, hsz, rfl⟩
  · exact Nat.le_trans hlow (Nat.mul_le_mul_left _ hbest)
  · intro d hd
    obtain ⟨t, htv, hsz, he⟩ := hm
    rw [← he]
    exact recipeLength_dyadic_bound htv d (by simpa [hsz] using hd)

end WAVLTree
