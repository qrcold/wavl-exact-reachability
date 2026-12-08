import WAVLTree.CrossScaleClones

namespace WAVLTree

/-- Exact (2,2) cloning acts on the complete profile, not on a bounded
prefix of its negative coordinates. -/
def shiftedProfile (h : Nat) (q : EnergyProfile) : EnergyProfile :=
  joinTargetEnergyProfile (h+1) h h q q

def shiftedProfiles : Nat → Nat → EnergyProfile → EnergyProfile
  | _, 0, q => q
  | h, k+1, q => shiftedProfiles (h+2) k (shiftedProfile h q)

theorem shiftedProfiles_semigroup (h k j : Nat) (q : EnergyProfile) :
    shiftedProfiles h (k+j) q =
      shiftedProfiles (h+2*k) j (shiftedProfiles h k q) := by
  induction k generalizing h q with
  | zero => simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, shiftedProfiles]
  | succ k ih =>
      rw [show k+1+j = k+j+1 by omega]
      simp only [shiftedProfiles]
      rw [ih]
      rw [show h+2+2*k = h+2*(k+1) by omega]

theorem shiftedProfile_exact {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    targetEnergyProfile (shiftedClone t) =
      shiftedProfile (level t) (targetEnergyProfile t) :=
  targetEnergyProfile_node (shiftedClone_valid ht hp)

theorem shiftedProfiles_exact {t : Tree} (ht : RankWAVL t) (hp : 0 < level t)
    (k : Nat) : targetEnergyProfile (shiftedClones k t) =
      shiftedProfiles (level t) k (targetEnergyProfile t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
      have sh := (clone_slots_level t).2.2.2
      have hv := shiftedClone_valid ht hp
      have h := ih hv (by omega)
      simp only [shiftedClones, shiftedProfiles]
      rw [h, shiftedProfile_exact ht hp, sh]

theorem shiftedProfiles_mono {p q : EnergyProfile} (le : ProfileLe p q)
    (h k : Nat) : ProfileLe (shiftedProfiles h k p) (shiftedProfiles h k q) := by
  induction k generalizing h p q with
  | zero => exact le
  | succ k ih =>
      exact ih (joinTargetEnergyProfile_mono (h+1) h h le le) (h+2)

theorem TargetEnergyProfileState.shifted {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (hp : 0 < h) (k : Nat) :
    TargetEnergyProfileState (2^k*(n+1)-1) (h+2*k) (shiftedProfiles h k q) := by
  obtain ⟨t, ht, nt, hh, eq⟩ := hs
  have pos : 0 < level t := by omega
  have ns := shiftedClones_scaling t k
  refine ⟨shiftedClones k t, shiftedClones_valid ht pos k, ?_, ?_, ?_⟩
  · rw [nt] at ns
    omega
  · rw [hh] at ns
    exact ns.2.1
  · rw [shiftedProfiles_exact ht pos k, hh, eq]

theorem target_profile_lift_ge {t : Tree} (ht : RankWAVL t) :
    targetEnergyProfile t 0 0 ≤ targetEnergyProfile t 1 0 := by
  have sh := raisedView_lift_shape (structuralBase t) 0 freshAux none none
  simp only [raisedView_zero] at sh
  have bound := (shiftEnergy_lift_bounds (structuralBase_rankAVL ht) freshAux none none).1
  have eq : targetEnergyProfile t 1 0 =
      shiftEnergy (lift freshAux none none (structuralBase t)) := sh.shiftEnergy_eq.symm
  rw [targetEnergyProfile_base, eq]
  unfold baseEnergy
  omega

theorem shiftedClones_energy_growth {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (k : Nat) :
    2^k*baseEnergy t ≤ baseEnergy (shiftedClones k t) := by
  induction k generalizing t with
  | zero => simp only [shiftedClones, Nat.pow_zero, Nat.one_mul]; omega
  | succ k ih =>
      have valid := shiftedClone_valid ht hp
      have pos : 0 < level (shiftedClone t) := by rw [(clone_slots_level t).2.2.2]; omega
      have hh := ih valid pos
      have eq := shiftedClone_profile_positive ht hp 0
      have le := target_profile_lift_ge ht
      simp only [Nat.zero_add, targetEnergyProfile_base] at eq le
      have bound : 2*baseEnergy t ≤ baseEnergy (shiftedClone t) := by omega
      calc
        _ = 2^k*(2*baseEnergy t) := by rw [Nat.pow_succ]; grind only
        _ ≤ 2^k*baseEnergy (shiftedClone t) := Nat.mul_le_mul_left _ bound
        _ ≤ _ := hh

/-- A genuine cross-budget map. Its output is a feasible Pareto profile,
which dominates the exact scaled source. No inverse or finite quotient
is asserted. -/
theorem pareto_shifted_transport {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (hp : 0 < h) (k : Nat) :
    ∃ p, p ∈ paretoEnergyCell (2^k*(n+1)-1) (h+2*k) ∧
      ProfileLe (shiftedProfiles h k q) p ∧ 2^k*q 0 0 ≤ p 0 0 := by
  obtain ⟨p, mem, le⟩ :=
    (paretoEnergyCell_cover (2^k*(n+1)-1) (h+2*k)).2 _ (hs.shifted hp k)
  obtain ⟨t, ht, tn, th, eq⟩ := hs
  have pos : 0 < level t := by omega
  have growth := shiftedClones_energy_growth ht pos k
  have transform := shiftedProfiles_exact ht pos k
  rw [th, eq] at transform
  have e0 : baseEnergy t = q 0 0 := by rw [← eq, targetEnergyProfile_base]
  have e1 : baseEnergy (shiftedClones k t) = shiftedProfiles h k q 0 0 := by
    rw [← targetEnergyProfile_base, transform]
  rw [e0, e1] at growth
  exact ⟨p, mem, le, Nat.le_trans growth (le 0 0)⟩

noncomputable def paretoShiftMap {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (hp : 0 < h) (k : Nat) : EnergyProfile :=
  Classical.choose (pareto_shifted_transport hs hp k)

theorem paretoShiftMap_spec {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (hp : 0 < h) (k : Nat) :
    paretoShiftMap hs hp k ∈ paretoEnergyCell (2^k*(n+1)-1) (h+2*k) ∧
      ProfileLe (shiftedProfiles h k q) (paretoShiftMap hs hp k) ∧
      2^k*q 0 0 ≤ paretoShiftMap hs hp k 0 0 :=
  Classical.choose_spec (pareto_shifted_transport hs hp k)

/-- Dominance survives all subsequent scaled recursion and any legal
binary parent with a fixed sibling. -/
theorem shifted_transport_join_mono {p q sibling : EnergyProfile}
    (le : ProfileLe p q) (h k rank hl hr : Nat) :
    ProfileLe
      (joinTargetEnergyProfile rank hl hr (shiftedProfiles h k p) sibling)
      (joinTargetEnergyProfile rank hl hr (shiftedProfiles h k q) sibling) :=
  joinTargetEnergyProfile_mono rank hl hr (shiftedProfiles_mono le h k)
    (fun _ _ => Nat.le_refl _)

theorem pareto_shifted_actual_program {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (hp : 0 < h) (k : Nat) :
    ∃ t ops ev b costs states,
      WAVL t ∧ size t = 2^k*(n+1)-1 ∧ level t = h+2*k ∧
      LeftLiftConstruction t ops ev b costs ∧
      OriginalSpaceWitness t ops ev b costs states ∧ 2^k*q 0 0 ≤ shiftEnergy b := by
  obtain ⟨p, mem, le, growth⟩ := pareto_shifted_transport hs hp k
  have feasible := (paretoEnergyCell_cover _ _).1 p mem
  obtain ⟨t, ops, ev, b, costs, states, ht, tn, th, hc, hw, en, _⟩ := feasible.actual_program
  exact ⟨t, ops, ev, b, costs, states, ht, tn, th, hc, hw, by omega⟩

end WAVLTree
