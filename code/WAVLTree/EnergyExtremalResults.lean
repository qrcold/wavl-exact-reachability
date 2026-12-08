import WAVLTree.EnergyTargetProfile

namespace WAVLTree

theorem rankAVL_level_size {t : Tree} (ht : RankAVL t) : level t ≤ size t := by
  induction ht with
  | nil => decide
  | @node key rank l r hl hr el er one il ir =>
      change rank + 1 ≤ size l + size r + 1
      rcases one with one | one <;> omega

theorem rankWAVL_level_twice_size {t : Tree} (ht : RankWAVL t) :
    level t ≤ 2 * size t := by
  induction ht with
  | nil => decide
  | @node key rank l r hl hr el er guard il ir =>
      change rank + 1 ≤ 2 * (size l + size r + 1)
      unfold edge at el
      omega

/-! Exact-size extrema and cumulative extrema have distinct declarations.
The latter always have a nonempty feasible set, because NIL is feasible. -/
def MaxAVLEnergy (n e : Nat) : Prop :=
  (∃ b, AVL b ∧ size b = n ∧ shiftEnergy b = e) ∧
  ∀ b, AVL b → size b = n → shiftEnergy b ≤ e

def MaxAVLEnergyUpTo (n e : Nat) : Prop :=
  (∃ b, AVL b ∧ size b ≤ n ∧ shiftEnergy b = e) ∧
  UniformAVLEnergyBound n e

def MaxTargetEnergyUpTo (n e : Nat) : Prop :=
  (∃ t, WAVL t ∧ size t ≤ n ∧ baseEnergy t = e) ∧
  UniformEnergyBound n e

def MaxAVLEnergyAtLevel (n h e : Nat) : Prop :=
  (∃ q, AVLEnergyProfileState n h q ∧ q 0 = e) ∧
  ∀ q, AVLEnergyProfileState n h q → q 0 ≤ e

def MaxTargetEnergyAtLevel (n h e : Nat) : Prop :=
  (∃ q, TargetEnergyProfileState n h q ∧ q 0 0 = e) ∧
  ∀ q, TargetEnergyProfileState n h q → q 0 0 ≤ e

private theorem energy_bounded_max (cap : Nat) (P : Nat → Prop)
    (hne : ∃ e, P e) (hb : ∀ e, P e → e ≤ cap) :
    ∃ e, P e ∧ ∀ a, P a → a ≤ e := by
  classical
  induction cap with
  | zero =>
      obtain ⟨e, he⟩ := hne
      refine ⟨e, he, ?_⟩
      intro a ha
      have b := hb a ha; omega
  | succ cap ih =>
      by_cases top : P (cap + 1)
      · exact ⟨cap + 1, top, hb⟩
      · apply ih
        intro a ha
        have b := hb a ha
        have ne : a ≠ cap + 1 := by intro eq; subst a; exact top ha
        omega

theorem maxAVLEnergyAtLevel_exists {n h : Nat}
    (hne : ∃ q, AVLEnergyProfileState n h q) : ∃ e, MaxAVLEnergyAtLevel n h e := by
  let P := fun e => ∃ q, AVLEnergyProfileState n h q ∧ q 0 = e
  obtain ⟨q, hq⟩ := hne
  have non : ∃ e, P e := ⟨q 0, q, hq, rfl⟩
  have bound : ∀ e, P e → e ≤ shiftBudget h := by
    rintro e ⟨q, ⟨b, hb, hn, hh, eq⟩, he⟩
    have budget := down_up_rank_budget h b hb (Nat.le_of_eq hh)
    have qe : shiftEnergy b = e := by
      have a := congrFun eq 0
      change shiftEnergy b = q 0 at a
      omega
    change shiftEnergy b ≤ shiftBudget h at budget
    rwa [qe] at budget
  obtain ⟨e, he, hm⟩ := energy_bounded_max _ P non bound
  exact ⟨e, he, fun q hq => hm _ ⟨q, hq, rfl⟩⟩

theorem maxTargetEnergyAtLevel_exists {n h : Nat}
    (hne : ∃ q, TargetEnergyProfileState n h q) : ∃ e, MaxTargetEnergyAtLevel n h e := by
  let P := fun e => ∃ q, TargetEnergyProfileState n h q ∧ q 0 0 = e
  obtain ⟨q, hq⟩ := hne
  have non : ∃ e, P e := ⟨q 0 0, q, hq, rfl⟩
  have bound : ∀ e, P e → e ≤ shiftBudget h := by
    rintro e ⟨q, ⟨t, ht, hn, hh, eq⟩, he⟩
    have budget := targetEnergyProfile_rank_bound ht 0 0
    rw [eq, he, hh] at budget
    simpa only [Nat.add_zero, Nat.sub_zero] using budget
  obtain ⟨e, he, hm⟩ := energy_bounded_max _ P non bound
  exact ⟨e, he, fun q hq => hm _ ⟨q, hq, rfl⟩⟩

theorem maxAVLEnergy_exists {n : Nat} (hne : ∃ b, AVL b ∧ size b = n) :
    ∃ e, MaxAVLEnergy n e := by
  let P := fun e => ∃ b, AVL b ∧ size b = n ∧ shiftEnergy b = e
  obtain ⟨b, hb, hs⟩ := hne
  have non : ∃ e, P e := ⟨shiftEnergy b, b, hb, hs, rfl⟩
  have bound : ∀ e, P e → e ≤ shiftBudget n := by
    rintro e ⟨t, ht, hn, he⟩
    rw [← he]
    exact down_up_rank_budget n t ht.1 (by have h := rankAVL_level_size ht.1; omega)
  obtain ⟨e, he, hm⟩ := energy_bounded_max _ P non bound
  exact ⟨e, he, fun t ht hn => hm _ ⟨t, ht, hn, rfl⟩⟩

theorem maxAVLEnergyUpTo_exists (n : Nat) : ∃ e, MaxAVLEnergyUpTo n e := by
  let P := fun e => ∃ b, AVL b ∧ size b ≤ n ∧ shiftEnergy b = e
  have non : ∃ e, P e := ⟨0, .nil, ⟨.nil, trivial⟩, by simp [size], shiftEnergy_nil⟩
  have bound : ∀ e, P e → e ≤ shiftBudget n := by
    rintro e ⟨t, ht, hn, he⟩
    rw [← he]
    exact down_up_rank_budget n t ht.1 (by have h := rankAVL_level_size ht.1; omega)
  obtain ⟨e, he, hm⟩ := energy_bounded_max _ P non bound
  exact ⟨e, he, fun t ht hn => hm _ ⟨t, ht, hn, rfl⟩⟩

theorem maxTargetEnergyUpTo_exists (n : Nat) : ∃ e, MaxTargetEnergyUpTo n e := by
  let P := fun e => ∃ t, WAVL t ∧ size t ≤ n ∧ baseEnergy t = e
  have non : ∃ e, P e := ⟨0, .nil, wavl_nil, by simp [size],
    by simp [baseEnergy, structuralBase, shiftEnergy_nil]⟩
  have bound : ∀ e, P e → e ≤ shiftBudget (2 * n) := by
    rintro e ⟨t, ht, hn, he⟩
    rw [← he]
    have h := rankWAVL_level_twice_size ht.1
    exact down_up_rank_budget (2 * n) (structuralBase t) (structuralBase_rankAVL ht.1)
      (by rw [structuralBase_level]; omega)
  obtain ⟨e, he, hm⟩ := energy_bounded_max _ P non bound
  exact ⟨e, he, fun t ht hn => hm _ ⟨t, ht, hn, rfl⟩⟩

theorem maxAVLEnergy_scale {n e j : Nat} (hm : MaxAVLEnergy n e) (hn : n + 1 ≤ 17 ^ j) :
    e ≤ 140 * 204 ^ j := by
  obtain ⟨b, hb, hs, he⟩ := hm.1
  rw [← he]
  exact (rankAVL_energy_base_scale hb.1 j (by omega)).2

theorem maxAVLEnergy_perfect_lower (h : Nat) :
    ∃ e, MaxAVLEnergy (2 ^ h - 1) e ∧ shiftBudget h ≤ e := by
  have valid : AVL (perfectAVL h none none) :=
    ⟨perfectAVL_rank .., perfectAVL_ordered _ (by intro a b ha; cases ha)⟩
  have sizeeq : size (perfectAVL h none none) = 2 ^ h - 1 := by
    have a := perfectAVL_size h none none; omega
  obtain ⟨e, hm⟩ := maxAVLEnergy_exists ⟨_, valid, sizeeq⟩
  refine ⟨e, hm, ?_⟩
  have bound := hm.2 _ valid sizeeq
  rwa [perfectAVL_energy] at bound

theorem maxAVLEnergy_perfect_unbounded (bound : Nat) :
    ∃ h n e, bound ≤ n ∧ n = 2 ^ h - 1 ∧
      MaxAVLEnergy n e ∧ shiftBudget h ≤ e := by
  obtain ⟨e, hm, he⟩ := maxAVLEnergy_perfect_lower (bound + 1)
  have hp : bound + 1 < 2 ^ (bound + 1) := Nat.lt_two_pow_self
  exact ⟨bound + 1, 2 ^ (bound + 1) - 1, e, by omega, rfl, hm, he⟩

theorem maxTargetEnergy_profile_iff (n cap : Nat) :
    UniformEnergyBound n cap ↔
      ∀ m h q, m ≤ n → TargetEnergyProfileState m h q → q 0 0 ≤ cap := by
  constructor
  · intro bound m h q le state
    obtain ⟨t, ht, hn, hh, eq⟩ := state
    let u := orderedCopy t none none
    have sh : RankShape t u := orderedCopy_shape ..
    have valid : WAVL u := ⟨sh.rankWAVL ht,
      orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
    have b := bound u valid (by rw [← sh.size_eq, hn]; exact le)
    have qe : baseEnergy t = q 0 0 := by rw [← eq, targetEnergyProfile_base]
    rw [← sh.baseEnergy_eq, qe] at b; exact b
  · intro bound t ht hs
    have b := bound (size t) (level t) (targetEnergyProfile t) hs ⟨t, ht.1, rfl, rfl, rfl⟩
    rwa [targetEnergyProfile_base] at b

theorem targetEnergy_fibonacci_dyadic {t : Tree} (ht : WAVL t)
    (j : Nat) (hn : size t + 1 ≤ 2 ^ j) :
    baseEnergy t ≤ (size t + 1) * fibRank (2 * j + 1) := by
  have hr := pow_level_quadratic ht.1
  have hm := Nat.mul_le_mul hn hn
  have he : 2 * (2 ^ j * 2 ^ j) = 2 ^ (2 * j + 1) := by
    rw [Nat.mul_comm 2 j, Nat.pow_add, Nat.pow_mul, Nat.pow_two]
    simp [Nat.mul_comm]
  have hp : 2 ^ level t ≤ 2 ^ (2 * j + 1) := by
    rw [Nat.pow_two] at hr
    rw [← he]
    exact Nat.le_trans hr (Nat.mul_le_mul_left 2 hm)
  have hl : level t ≤ 2 * j + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  exact Nat.le_trans (baseEnergy_fibRank_bound ht.1)
    (Nat.mul_le_mul_left _ (fibRank_mono hl))

theorem maxTargetEnergy_current_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j e, 4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      MaxTargetEnergyUpTo n e ∧
      shiftBudget (2 * balancedDepth j) ≤ 2 ^ (j - 1) * (n + 4 * e) ∧
      ∀ d, n + 1 ≤ 2 ^ d → e ≤ (n + 1) * fibRank (2 * d + 1) := by
  obtain ⟨e, hm⟩ := maxTargetEnergyUpTo_exists n
  obtain ⟨j, t, ops, ev, base, costs, states, hj, lo, hi, ht, hs, hc, hw, lower⟩ :=
    worst_length_lower_every_size n hn
  have eb := hm.2 t ht (by omega)
  have lb := recipeLength_baseEnergy_bound ht.1
  have len : ops.length ≤ n + 4 * e := by rw [hc.exact_length]; omega
  refine ⟨j, e, hj, lo, hi, hm,
    Nat.le_trans lower (Nat.mul_le_mul_left _ len), ?_⟩
  intro d hd
  obtain ⟨u, hu, hn', eq⟩ := hm.1
  have bound := targetEnergy_fibonacci_dyadic hu d (by omega)
  have sizebound := Nat.mul_le_mul_right (fibRank (2 * d + 1)) (show size u + 1 ≤ n + 1 by omega)
  rw [eq] at bound
  exact Nat.le_trans bound sizebound

theorem maxTargetEnergy_length_transfer {n e : Nat} (hm : MaxTargetEnergyUpTo n e) :
    UniformLengthBound n (n + 4 * e) ∧
      ∃ t ops ev base costs states,
        WAVL t ∧ size t ≤ 2 * n + 1 ∧
        LeftLiftConstruction t ops ev base costs ∧
        OriginalSpaceWitness t ops ev base costs states ∧ e ≤ ops.length := by
  refine ⟨energy_bound_implies_length_bound hm.2, ?_⟩
  obtain ⟨u, hu, hn, he⟩ := hm.1
  by_cases nil : u = .nil
  · subst u
    have z : e = 0 := by simpa [baseEnergy, structuralBase, shiftEnergy_nil] using he.symm
    obtain ⟨ops, ev, base, costs, states, hc, hw, eq⟩ := wavl_exact_recipe_length wavl_nil
    exact ⟨.nil, ops, ev, base, costs, states, wavl_nil, by simp [size], hc, hw, by omega⟩
  · obtain ⟨t, ops, ev, base, costs, states, ht, hs, hc, hw, hb⟩ :=
      baseEnergy_exposed_by_original_program hu nil
    exact ⟨t, ops, ev, base, costs, states, ht, by omega, hc, hw, by omega⟩

end WAVLTree
