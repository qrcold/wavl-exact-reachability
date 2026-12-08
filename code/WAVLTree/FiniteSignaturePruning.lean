import WAVLTree.SignatureGrowthObstruction

namespace WAVLTree

def ProfileMaximalIn (qs : List EnergyProfile) (q : EnergyProfile) : Prop :=
  q ∈ qs ∧ ∀ p, p ∈ qs → ProfileLe q p → ProfileLe p q

noncomputable def maximalProfiles (qs : List EnergyProfile) : List EnergyProfile := by
  classical
  exact qs.filter (fun q => ProfileMaximalIn qs q)

private theorem finite_profile_extension (qs : List EnergyProfile) (q : EnergyProfile) :
    ∃ p, (p = q ∨ p ∈ qs) ∧ ProfileLe q p ∧
      ∀ r, r ∈ qs → ProfileLe p r → ProfileLe r p := by
  classical
  induction qs generalizing q with
  | nil => exact ⟨q, Or.inl rfl, fun c k => Nat.le_refl _, by simp⟩
  | cons x xs ih =>
      by_cases le : ProfileLe q x
      · obtain ⟨p, origin, bound, maximal⟩ := ih x
        refine ⟨p, Or.inr ?_, fun c k => Nat.le_trans (le c k) (bound c k), ?_⟩
        · rcases origin with eq | mem
          · subst p; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ mem
        · intro r hr pr
          rcases List.mem_cons.mp hr with eq | mem
          · subst r; exact bound
          · exact maximal r mem pr
      · obtain ⟨p, origin, bound, maximal⟩ := ih q
        refine ⟨p, ?_, bound, ?_⟩
        · rcases origin with eq | mem
          · exact Or.inl eq
          · exact Or.inr (List.mem_cons_of_mem _ mem)
        · intro r hr pr
          rcases List.mem_cons.mp hr with eq | mem
          · subst r
            exact False.elim (le (fun c k => Nat.le_trans (bound c k) (pr c k)))
          · exact maximal r mem pr

theorem finite_profile_maximal_cover (qs : List EnergyProfile) :
    EnergyPruningCover (fun q => q ∈ qs) (fun q => q ∈ maximalProfiles qs) := by
  classical
  constructor
  · intro p hp
    exact (List.mem_filter.mp hp).1
  · intro q hq
    obtain ⟨p, origin, le, maximal⟩ := finite_profile_extension qs q
    have mem : p ∈ qs := by
      rcases origin with eq | mem
      · rwa [eq]
      · exact mem
    have mx : ProfileMaximalIn qs p := ⟨mem, maximal⟩
    exact ⟨p, List.mem_filter.mpr ⟨mem, by simpa using mx⟩, le⟩

theorem maximalProfiles_antichain {qs : List EnergyProfile} {p q : EnergyProfile}
    (hp : p ∈ maximalProfiles qs) (hq : q ∈ maximalProfiles qs)
    (le : ProfileLe p q) : p = q := by
  classical
  have pm : ProfileMaximalIn qs p := by simpa using (List.mem_filter.mp hp).2
  have qm : ProfileMaximalIn qs q := by simpa using (List.mem_filter.mp hq).2
  have back := pm.2 q qm.1 le
  funext c k
  exact Nat.le_antisymm (le c k) (back c k)

theorem maximalProfiles_preserve_maximum (qs : List EnergyProfile) (e : Nat) :
    FamilyEnergyMaximum (fun q => q ∈ qs) e ↔
      FamilyEnergyMaximum (fun q => q ∈ maximalProfiles qs) e :=
  (finite_profile_maximal_cover qs).maximum_iff e

theorem maximalProfiles_join_cover (ls rs : List EnergyProfile) (rank hl hr : Nat) :
    EnergyPruningCover
      (EnergyJoinFamily rank hl hr (fun q => q ∈ ls) (fun q => q ∈ rs))
      (EnergyJoinFamily rank hl hr
        (fun q => q ∈ maximalProfiles ls) (fun q => q ∈ maximalProfiles rs)) :=
  (finite_profile_maximal_cover ls).join (finite_profile_maximal_cover rs) rank hl hr

theorem maximalProfiles_join_feasible {nl nr hl hr rank : Nat}
    (ls rs : List EnergyProfile)
    (fl : ∀ q, q ∈ ls → TargetEnergyProfileState nl hl q)
    (fr : ∀ q, q ∈ rs → TargetEnergyProfileState nr hr q)
    (el : hl+1 = rank+1 ∨ hl+2 = rank+1)
    (er : hr+1 = rank+1 ∨ hr+2 = rank+1)
    (guard : hl = 0 → hr = 0 → rank = 0) :
    ∀ q, EnergyJoinFamily rank hl hr
        (fun q => q ∈ maximalProfiles ls) (fun q => q ∈ maximalProfiles rs) q →
      TargetEnergyProfileState (nl+nr+1) (rank+1) q := by
  apply energy_join_family_feasible _ _ el er guard
  · intro q hq; exact fl q ((finite_profile_maximal_cover ls).1 q hq)
  · intro q hq; exact fr q ((finite_profile_maximal_cover rs).1 q hq)

end WAVLTree
