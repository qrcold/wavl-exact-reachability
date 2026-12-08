import WAVLTree.JointTargetBudget

namespace WAVLTree

abbrev EnergyProfile := Nat → Nat → Nat
abbrev EnergyFamily := EnergyProfile → Prop

def ProfileLe (q p : EnergyProfile) : Prop := ∀ c k, q c k ≤ p c k

def EnergyPruningCover (all kept : EnergyFamily) : Prop :=
  (∀ p, kept p → all p) ∧ ∀ q, all q → ∃ p, kept p ∧ ProfileLe q p

def FamilyEnergyMaximum (family : EnergyFamily) (e : Nat) : Prop :=
  (∃ q, family q ∧ q 0 0 = e) ∧ ∀ q, family q → q 0 0 ≤ e

theorem EnergyPruningCover.trans {all mid kept : EnergyFamily}
    (a : EnergyPruningCover all mid) (b : EnergyPruningCover mid kept) :
    EnergyPruningCover all kept := by
  refine ⟨fun p hp => a.1 p (b.1 p hp), ?_⟩
  intro q hq
  obtain ⟨p, hp, le⟩ := a.2 q hq
  obtain ⟨r, hr, le'⟩ := b.2 p hp
  exact ⟨r, hr, fun c k => Nat.le_trans (le c k) (le' c k)⟩

theorem EnergyPruningCover.bound_iff {all kept : EnergyFamily}
    (cover : EnergyPruningCover all kept) (cap : Nat) :
    (∀ q, all q → q 0 0 ≤ cap) ↔ (∀ p, kept p → p 0 0 ≤ cap) := by
  constructor
  · intro h p hp; exact h p (cover.1 p hp)
  · intro h q hq
    obtain ⟨p, hp, le⟩ := cover.2 q hq
    exact Nat.le_trans (le 0 0) (h p hp)

theorem EnergyPruningCover.maximum_iff {all kept : EnergyFamily}
    (cover : EnergyPruningCover all kept) (e : Nat) :
    FamilyEnergyMaximum all e ↔ FamilyEnergyMaximum kept e := by
  constructor
  · rintro ⟨⟨q, hq, eq⟩, bound⟩
    obtain ⟨p, hp, le⟩ := cover.2 q hq
    have le' := bound p (cover.1 p hp)
    have eqp : p 0 0 = e := by have h := le 0 0; omega
    exact ⟨⟨p, hp, eqp⟩, (cover.bound_iff e).mp bound⟩
  · rintro ⟨⟨p, hp, eq⟩, bound⟩
    exact ⟨⟨p, cover.1 p hp, eq⟩, (cover.bound_iff e).mpr bound⟩

theorem energy_prune_dominated {family : EnergyFamily} {q p : EnergyProfile}
    (hp : family p) (le : ProfileLe q p) (neq : p ≠ q) :
    EnergyPruningCover family (fun r => family r ∧ r ≠ q) := by
  refine ⟨fun r hr => hr.1, ?_⟩
  intro r hr
  by_cases eq : r = q
  · subst r; exact ⟨p, ⟨hp, neq⟩, le⟩
  · exact ⟨r, ⟨hr, eq⟩, fun c k => Nat.le_refl _⟩

def EnergyJoinFamily (rank hl hr : Nat) (l r : EnergyFamily) : EnergyFamily :=
  fun q => ∃ ql qr, l ql ∧ r qr ∧ q = joinTargetEnergyProfile rank hl hr ql qr

theorem EnergyPruningCover.join {l r l' r' : EnergyFamily}
    (cl : EnergyPruningCover l l') (cr : EnergyPruningCover r r') (rank hl hr : Nat) :
    EnergyPruningCover (EnergyJoinFamily rank hl hr l r)
      (EnergyJoinFamily rank hl hr l' r') := by
  constructor
  · rintro q ⟨ql, qr, hll, hrr, eq⟩
    exact ⟨ql, qr, cl.1 ql hll, cr.1 qr hrr, eq⟩
  · rintro q ⟨ql, qr, hll, hrr, eq⟩
    obtain ⟨pl, hpl, lel⟩ := cl.2 ql hll
    obtain ⟨pr, hpr, ler⟩ := cr.2 qr hrr
    refine ⟨joinTargetEnergyProfile rank hl hr pl pr, ⟨pl, pr, hpl, hpr, rfl⟩, ?_⟩
    rw [eq]
    exact joinTargetEnergyProfile_mono rank hl hr lel ler

theorem energy_join_family_feasible {nl nr hl hr rank : Nat} {l r : EnergyFamily}
    (fl : ∀ q, l q → TargetEnergyProfileState nl hl q)
    (fr : ∀ q, r q → TargetEnergyProfileState nr hr q)
    (el : hl+1 = rank+1 ∨ hl+2 = rank+1)
    (er : hr+1 = rank+1 ∨ hr+2 = rank+1)
    (guard : hl = 0 → hr = 0 → rank = 0) :
    ∀ q, EnergyJoinFamily rank hl hr l r q →
      TargetEnergyProfileState (nl+nr+1) (rank+1) q := by
  rintro q ⟨ql, qr, hll, hrr, eq⟩
  apply (target_profile_state_node (nl+nr) rank q).mpr
  exact ⟨nl, nr, hl, hr, ql, qr, rfl, el, er, guard, fl ql hll, fr qr hrr, eq⟩

theorem finite_signature_pruning_cover {n h : Nat} {all kept : EnergyFamily}
    (feasible : ∀ q, all q → TargetEnergyProfileState n h q)
    (subset : ∀ p, kept p → all p)
    (coverage : ∀ q, all q → ∃ p, kept p ∧
      (∀ c, c ≤ h+1 → q c 0 ≤ p c 0) ∧
      (∀ k, k ≤ h → q 0 k ≤ p 0 k)) :
    EnergyPruningCover all kept := by
  refine ⟨subset, ?_⟩
  intro q hq
  obtain ⟨p, hp, pos, neg⟩ := coverage q hq
  obtain ⟨t, ht, hn, hh, eq⟩ := feasible q hq
  obtain ⟨s, hs, sn, sh, eq'⟩ := feasible p (subset p hp)
  refine ⟨p, hp, ?_⟩
  rw [← eq, ← eq'] at pos neg ⊢
  exact targetEnergyProfile_finite_dominance ht hs h (by omega) (by omega) pos neg

theorem target_state_new_upper {n h : Nat} {q : EnergyProfile}
    (hs : TargetEnergyProfileState n h q) (d : Nat) (hn : n+1 ≤ 2^d) :
    5*25^d*q 0 0*q 0 0 ≤ 68*578^d := by
  obtain ⟨t, ht, hn', hh, eq⟩ := hs
  have he := baseEnergy_target_dyadic_square ht d (by rwa [hn'])
  have qq : baseEnergy t = q 0 0 := by rw [← eq, targetEnergyProfile_base]
  rwa [qq] at he

end WAVLTree
