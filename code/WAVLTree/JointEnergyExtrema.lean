import WAVLTree.TargetEnergyPruning

namespace WAVLTree

def MaxTargetEnergyExact (n e : Nat) : Prop :=
  (∃ t, WAVL t ∧ size t = n ∧ baseEnergy t = e) ∧
    ∀ t, WAVL t → size t = n → baseEnergy t ≤ e

private theorem joint_bounded_max (cap : Nat) (P : Nat → Prop)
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
      by_cases top : P (cap+1)
      · exact ⟨cap+1, top, hb⟩
      · apply ih
        intro a ha
        have b := hb a ha
        have ne : a ≠ cap+1 := by intro eq; subst a; exact top ha
        omega

theorem maxTargetEnergyExact_exists (n : Nat)
    (hne : ∃ t, WAVL t ∧ size t = n) : ∃ e, MaxTargetEnergyExact n e := by
  obtain ⟨cap, hc⟩ := maxTargetEnergyUpTo_exists n
  obtain ⟨e, he, bound⟩ := joint_bounded_max cap
    (fun a => ∃ t, WAVL t ∧ size t = n ∧ baseEnergy t = a)
    (by obtain ⟨t, ht, hn⟩ := hne; exact ⟨baseEnergy t, t, ht, hn, rfl⟩)
    (by rintro a ⟨t, ht, hn, he⟩; rw [← he]; exact hc.2 t ht (by omega))
  exact ⟨e, he, fun t ht hn => bound _ ⟨t, ht, hn, rfl⟩⟩

theorem maxTargetEnergyExact_profile_iff (n e : Nat) :
    MaxTargetEnergyExact n e ↔
      FamilyEnergyMaximum (fun q => ∃ h, TargetEnergyProfileState n h q) e := by
  constructor
  · rintro ⟨⟨t, ht, hn, he⟩, bound⟩
    refine ⟨⟨targetEnergyProfile t, ⟨level t, t, ht.1, hn, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [targetEnergyProfile_base, he]
    · rintro q ⟨h, hs⟩
      obtain ⟨u, ops, ev, b, costs, states, hu, hun, huh, hc, hw, eq, _⟩ := hs.actual_program
      have en : baseEnergy u = q 0 0 := by
        unfold baseEnergy
        rw [hc.base_shape.shiftEnergy_eq, eq]
      rw [← en]; exact bound u hu hun
  · rintro ⟨⟨q, ⟨h, hs⟩, he⟩, bound⟩
    obtain ⟨t, ops, ev, b, costs, states, ht, hn, hh, hc, hw, eq, _⟩ := hs.actual_program
    refine ⟨⟨t, ht, hn, ?_⟩, ?_⟩
    · unfold baseEnergy; rw [hc.base_shape.shiftEnergy_eq, eq, he]
    · intro u hu hun
      have b := bound (targetEnergyProfile u) ⟨level u, u, hu.1, hun, rfl, rfl⟩
      rwa [targetEnergyProfile_base] at b

theorem maxTargetEnergyExact_joint_bounds (n : Nat) (hn : 5184 ≤ n) :
    ∃ j e, 4 ≤ j ∧ 64*3^j ≤ n+1 ∧ n+1 ≤ 192*3^j ∧
      MaxTargetEnergyExact n e ∧
      shiftBudget (2*balancedDepth j) ≤ 2^(j-1)*(n+4*e) ∧
      ∀ d, n+1 ≤ 2^d → 5*25^d*e*e ≤ 68*578^d := by
  obtain ⟨j, t, ops, ev, base, costs, states, hj, lo, hi, ht, hs, hc, hw, lower⟩ :=
    worst_length_lower_every_size n hn
  obtain ⟨e, hm⟩ := maxTargetEnergyExact_exists n ⟨t, ht, hs⟩
  have eb := hm.2 t ht hs
  have lb := recipeLength_baseEnergy_bound ht.1
  have len : ops.length ≤ n+4*e := by rw [hc.exact_length]; omega
  refine ⟨j, e, hj, lo, hi, hm, Nat.le_trans lower (Nat.mul_le_mul_left _ len), ?_⟩
  intro d hd
  obtain ⟨u, hu, hun, he⟩ := hm.1
  have b := baseEnergy_target_dyadic_square hu.1 d (by rwa [hun])
  rwa [he] at b

end WAVLTree
