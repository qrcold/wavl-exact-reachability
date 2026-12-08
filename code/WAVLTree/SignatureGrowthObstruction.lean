import WAVLTree.SignatureTreeAutomaton

namespace WAVLTree

def profileListCap : List EnergyProfile → Nat
  | [] => 0
  | q::qs => q 0 0+profileListCap qs

theorem profileListCap_bounds {q : EnergyProfile} {qs : List EnergyProfile}
    (hq : q ∈ qs) : q 0 0 ≤ profileListCap qs := by
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
      rcases List.mem_cons.mp hq with eq | mem
      · subst q; simp only [profileListCap]; omega
      · have h := ih mem; simp only [profileListCap]; omega

/-- Even dominance cannot collapse all exact profiles into one finite
unscaled set. This does not preclude a finite *weighted quotient*. -/
theorem no_global_finite_profile_cover (qs : List EnergyProfile) :
    ∃ t, WAVL t ∧ ∀ p, p ∈ qs → ¬ ProfileLe (targetEnergyProfile t) p := by
  let cap := profileListCap qs
  let t := perfectAVL (cap+2) none none
  have ht : RankAVL t := perfectAVL_rank ..
  have valid : WAVL t := ⟨rankAVL_wavl ht,
    perfectAVL_ordered _ (by intro a b ha; cases ha)⟩
  have en : targetEnergyProfile t 0 0 = shiftBudget (cap+2) := by
    rw [targetEnergyProfile_base, baseEnergy,
      structuralBase_no22 (rankAVL_no22 ht)]
    exact perfectAVL_energy ..
  have low := shiftBudget_pow_lower (cap+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at low
  have strict : cap < shiftBudget (cap+2) := by
    have pow : cap+1 < 2^(cap+1) := Nat.lt_two_pow_self
    omega
  refine ⟨t, valid, ?_⟩
  intro p hp le
  have upper := profileListCap_bounds hp
  change p 0 0 ≤ cap at upper
  have bad := le 0 0
  rw [en] at bad
  omega

theorem target_profile_unbounded (cap : Nat) :
    ∃ s : EnergyRegisters, EnergyTreeRun s ∧ cap < s.profile 0 0 := by
  let t := perfectAVL (cap+2) none none
  have ht : RankAVL t := perfectAVL_rank ..
  have en : targetEnergyProfile t 0 0 = shiftBudget (cap+2) := by
    rw [targetEnergyProfile_base, baseEnergy, structuralBase_no22 (rankAVL_no22 ht)]
    exact perfectAVL_energy ..
  refine ⟨⟨size t, level t, targetEnergyProfile t⟩,
    energy_tree_run_of_target (rankAVL_wavl ht), ?_⟩
  change cap < targetEnergyProfile t 0 0
  rw [en]
  have low := shiftBudget_pow_lower (cap+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at low
  have pow : cap+1 < 2^(cap+1) := Nat.lt_two_pow_self
  omega

def profileHeightCap : List Tree → Nat
  | [] => 0
  | t::ts => level t+profileHeightCap ts

private theorem profileHeightCap_bounds {t : Tree} {ts : List Tree}
    (ht : t ∈ ts) : level t ≤ profileHeightCap ts := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
      rcases List.mem_cons.mp ht with eq | mem
      · subst t; simp only [profileHeightCap]; omega
      · have h := ih mem; simp only [profileHeightCap]; omega

/-- Scalar edge weights alone cannot turn a finite list of exact, unshifted
profiles into a global sufficient state set: cut supports are unbounded. -/
theorem no_global_finite_scaled_profile_cover (ts : List Tree) :
    ∃ t, WAVL t ∧ ∀ u, u ∈ ts → ∀ scale : Nat,
      ¬ ProfileLe (targetEnergyProfile t) (fun c k => scale*targetEnergyProfile u c k) := by
  let cap := profileHeightCap ts
  let t := perfectAVL (cap+1) none none
  have ht : RankAVL t := perfectAVL_rank ..
  have valid : WAVL t := ⟨rankAVL_wavl ht,
    perfectAVL_ordered _ (by intro a b ha; cases ha)⟩
  have en : targetEnergyProfile t 0 cap = 2 := by
    unfold targetEnergyProfile cutEnergyProfile
    rw [raisedView_zero, structuralBase_no22 (rankAVL_no22 ht), cut_perfectAVL]
    have sub : cap+1-cap = 1 := by omega
    rw [sub, perfectAVL_energy]; rfl
  refine ⟨t, valid, ?_⟩
  intro u hu scale le
  have height := profileHeightCap_bounds hu
  have nil : cut cap (structuralBase u) = .nil := by
    apply level_zero_nil
    rw [cut_level, structuralBase_level]
    dsimp [cap]; omega
  have zero : targetEnergyProfile u 0 cap = 0 := by
    simp only [targetEnergyProfile, cutEnergyProfile, raisedView_zero, nil, shiftEnergy_nil]
  have bad := le 0 cap
  change targetEnergyProfile t 0 cap ≤ scale*targetEnergyProfile u 0 cap at bad
  rw [en, zero, Nat.mul_zero] at bad
  omega

end WAVLTree

