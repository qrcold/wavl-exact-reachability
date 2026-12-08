import WAVLTree.FibonacciProfileAmplification

namespace WAVLTree

theorem profileFib_mono {h k : Nat} (hk : h ≤ k) : profileFib h ≤ profileFib k := by
  induction hk with
  | refl => exact Nat.le_refl _
  | step hk ih => exact Nat.le_trans ih (profileFib_step _)

theorem profileFib_six_upper {h : Nat} (hh : 6 ≤ h) :
    profileFib (h+6) ≤ 18*profileFib h := by
  have shift : profileFib (h+6) = 8*profileFib (h+1)+5*profileFib h := by
    have e2 : profileFib (h+2) = profileFib (h+1)+profileFib h := rfl
    have e3 : profileFib (h+3) = profileFib (h+2)+profileFib (h+1) := rfl
    have e4 : profileFib (h+4) = profileFib (h+3)+profileFib (h+2) := rfl
    have e5 : profileFib (h+5) = profileFib (h+4)+profileFib (h+3) := rfl
    have e6 : profileFib (h+6) = profileFib (h+5)+profileFib (h+4) := rfl
    omega
  have ratio : ∀ h, 6 ≤ h → 8*profileFib (h+1) ≤ 13*profileFib h := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
        intro hh
        by_cases e : h = 6
        · subst h; decide
        by_cases e : h = 7
        · subst h; decide
        have a := ih (h-1) (by omega) (by omega)
        have b := ih (h-2) (by omega) (by omega)
        have eh : h = (h-2)+2 := by omega
        have eh' : h+1 = (h-1)+2 := by omega
        have nextEq : profileFib (h+1) = profileFib h+profileFib (h-1) := by
          have e2 : profileFib ((h-1)+2) = profileFib ((h-1)+1)+profileFib (h-1) := rfl
          have z : h-1+1 = h := by omega
          rw [← eh', z] at e2; exact e2
        have f : profileFib h = profileFib (h-1)+profileFib (h-2) := by
          have e2 : profileFib ((h-2)+2) = profileFib ((h-2)+1)+profileFib (h-2) := rfl
          have z : h-2+1 = h-1 := by omega
          rw [← eh, z] at e2; exact e2
        have z : h-1+1 = h := by omega
        have z' : h-2+1 = h-1 := by omega
        rw [z] at a
        rw [z'] at b
        rw [nextEq]
        omega
  rw [shift]
  have b := ratio h hh
  omega

theorem profileFib_six_block_upper (m : Nat) :
    profileFib (6*m+6) ≤ 8*18^m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have b := profileFib_six_upper (h := 6*m+6) (by omega)
      have eq : 6*(m+1)+6 = (6*m+6)+6 := by omega
      rw [eq, Nat.pow_succ]; grind only

def fixedCutStressTarget (m : Nat) : Tree :=
  balancedClones (6*m+6) (fibonacciTarget (6*m+6))

def fixedCutStressApprox (K m : Nat) : Nat :=
  cutSweep (6*m+6) (retainedCuts K (targetEnergyProfile (fibonacciTarget (6*m+6)) 0)) 0

theorem fixedCutStress_scaled_lower (m : Nat) :
    330752*314432^m ≤ 2^(6*m+6)*baseEnergy (fixedCutStressTarget m) := by
  have low := fibRank_block_lower (3*m) 16
  have eq : 3*(6*m+6) = (6*(3*m)+16)+2 := by omega
  have bound : 5168*4913^m ≤ baseEnergy (fixedCutStressTarget m) := by
    unfold fixedCutStressTarget
    rw [fibonacci_context_energy, eq, profileFib_shift]
    have p : 17^(3*m) = 4913^m := by rw [Nat.pow_mul]
    rw [p] at low
    have f : fibRank 16 = 2584 := by decide
    rw [f] at low; omega
  have mult := Nat.mul_le_mul_left (2^(6*m+6)) bound
  have p : 2^(6*m+6) = 64*64^m := by
    rw [Nat.pow_add, Nat.pow_mul]; simp only [Nat.reducePow]; exact Nat.mul_comm _ _
  have prod : 64^m*4913^m = 314432^m := (Nat.mul_pow 64 4913 m).symm
  rw [p] at mult
  rw [p]
  calc
    _ = 330752*(64^m*4913^m) := by rw [prod]
    _ = 64*64^m*(5168*4913^m) := by grind only
    _ ≤ _ := mult

theorem fixedCutStress_scaled_upper (K m : Nat) :
    2^(6*m+6)*fixedCutStressApprox K m ≤ 250000*2^K*281250^m := by
  have hm : ∀ k, targetEnergyProfile (fibonacciTarget (6*m+6)) 0 k ≤
      targetEnergyProfile (fibonacciTarget (6*m+6)) 0 0 := by
    intro k; rw [fibonacciTarget_cut_profile, fibonacciTarget_cut_profile]
    simp only [Nat.sub_zero]
    exact Nat.mul_le_mul_left 2 (profileFib_mono (Nat.sub_le ..))
  have a := cutSweep_retained_weighted_bound (K := K) hm (6*m+6)
  rw [fibonacciTarget_cut_profile] at a
  simp only [Nat.sub_zero] at a
  have b := profileFib_six_block_upper m
  have p : 5^(6*m+6) = 15625*15625^m := by
    rw [Nat.pow_add, Nat.pow_mul]; simp only [Nat.reducePow]; exact Nat.mul_comm _ _
  have prod : 15625^m*18^m = 281250^m := (Nat.mul_pow 15625 18 m).symm
  have mult := Nat.mul_le_mul_left (5^(6*m+6)*2^K*2) b
  rw [p] at a mult
  change 2^(6*m+6)*fixedCutStressApprox K m ≤ _ at a
  grind only

/-- For every fixed K, the true energy/retained-profile estimate ratio is
unbounded. The contexts and source trees are all legal original targets. -/
theorem fixedCutStress_relative_failure (K j : Nat) :
    2^j*fixedCutStressApprox K (8*j) ≤
      2^K*baseEnergy (fixedCutStressTarget (8*j)) := by
  have upper := fixedCutStress_scaled_upper K (8*j)
  have lower := fixedCutStress_scaled_lower (8*j)
  have growth : 2^j*281250^(8*j) ≤ 314432^(8*j) := by
    have p := Nat.pow_le_pow_left (by decide : 2*281250^8 ≤ 314432^8) j
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm j 8] using p
  have m1 := Nat.mul_le_mul_left (2^j) upper
  have m2 := Nat.mul_le_mul_left (2^K) lower
  have m3 := Nat.mul_le_mul_left (250000*2^K) growth
  have result : 2^(6*(8*j)+6)*(2^j*fixedCutStressApprox K (8*j)) ≤
      2^(6*(8*j)+6)*(2^K*baseEnergy (fixedCutStressTarget (8*j))) := by grind only
  exact (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide))).mp result

theorem fixedCutStress_approx_positive (K m : Nat) : 0 < fixedCutStressApprox K m := by
  have zero : ∀ j q, 2^j*q 0 ≤ cutSweep j q 0 := by
    intro j; induction j with
    | zero => intro q; simp [cutSweep]
    | succ j ih =>
        intro q; have a := ih q
        simp only [cutSweep, Nat.pow_succ]; grind only
  have b := zero (6*m+6) (retainedCuts K (targetEnergyProfile (fibonacciTarget (6*m+6)) 0))
  simp only [retainedCuts, Nat.zero_le, ite_true, fibonacciTarget_cut_profile, Nat.sub_zero] at b
  have low := profileFib_mono (show 1 ≤ 6*m+6 by omega)
  have positive : 0 < profileFib (6*m+6) := by have f : profileFib 1 = 1 := rfl; omega
  have prod : 0 < 2^(6*m+6)*(2*profileFib (6*m+6)) :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.mul_pos (by decide : 0 < 2) positive)
  exact Nat.lt_of_lt_of_le prod b

theorem no_uniform_fixed_cut_context_factor (K C : Nat) :
    ∃ m, C*fixedCutStressApprox K m < baseEnergy (fixedCutStressTarget m) := by
  let j := K+C+1
  have failure := fixedCutStress_relative_failure K j
  have growth : 2^K*C < 2^j := by
    have p : C < 2^(C+1) := Nat.lt_trans (by omega) (Nat.lt_two_pow_self (n := C+1))
    have m : 2^K*C < 2^K*2^(C+1) :=
      Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (by decide : 0 < 2))
    have eq : j = K+(C+1) := by dsimp [j]; omega
    rw [eq, Nat.pow_add]; exact m
  have mult := Nat.mul_lt_mul_of_pos_right growth (fixedCutStress_approx_positive K (8*j))
  have bound := Nat.lt_of_lt_of_le mult failure
  refine ⟨8*j, ?_⟩
  have result : 2^K*(C*fixedCutStressApprox K (8*j)) <
      2^K*baseEnergy (fixedCutStressTarget (8*j)) := by simpa only [Nat.mul_assoc] using bound
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < 2))).mp result

/-- The omitted coordinates can account for an arbitrarily large fraction
of the true energy; this division-free statement avoids real asymptotics. -/
theorem no_uniform_fixed_cut_relative_remainder (K C : Nat) :
    ∃ m, C*baseEnergy (fixedCutStressTarget m) <
      (C+1)*cutSweep (6*m+6)
        (omittedCuts K (targetEnergyProfile (fibonacciTarget (6*m+6)) 0)) 0 := by
  obtain ⟨m, bad⟩ := no_uniform_fixed_cut_context_factor K (C+1)
  have eq := balanced_context_truncation_identity
    (rankAVL_wavl (fibonacciTarget_valid (6*m+6))) (6*m+6) K
    (by rw [fibonacciTarget_level]; exact Nat.le_refl _)
  change baseEnergy (fixedCutStressTarget m) = fixedCutStressApprox K m+_ at eq
  refine ⟨m, ?_⟩
  rw [eq] at bad ⊢
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul] at bad ⊢
  omega

theorem fixedCutStress_actual_program (m : Nat) :
    ∃ t ops ev b costs states,
      WAVL t ∧ RankShape (fixedCutStressTarget m) t ∧
      LeftLiftConstruction t ops ev b costs ∧ OriginalSpaceWitness t ops ev b costs states ∧
      size t+1 = 2^(6*m+6)*fibRank (6*m+6) ∧
      shiftEnergy b = 2*profileFib (18*m+18) ∧ ops.length = size t := by
  have av : RankAVL (fixedCutStressTarget m) := by
    have valid : ∀ j t, RankAVL t → RankAVL (balancedClones j t) := by
      intro j; induction j with
      | zero => intro t ht; exact ht
      | succ j ih =>
          intro t ht; apply ih
          apply RankAVL.node ht ht <;> exact .inl rfl
    exact valid _ _ (fibonacciTarget_valid _)
  obtain ⟨t, ops, ev, b, costs, states, sh, ht, hc, hw, len, energy, _⟩ :=
    rank_tree_exact_program (rankAVL_wavl av)
  refine ⟨t, ops, ev, b, costs, states, ht, sh, hc, hw, ?_, ?_, ?_⟩
  · rw [← sh.size_eq]; exact (balancedClones_scaling _ _).1.trans (by rw [fibonacciTarget_slots])
  · rw [energy]; unfold fixedCutStressTarget
    rw [fibonacci_context_energy]; congr 2; omega
  · rw [len, ← sh.size_eq]; exact recipeLength_avl av

theorem fixedCutStress_sizes_unbounded (bound : Nat) :
    ∃ m, bound < size (fixedCutStressTarget m) := by
  refine ⟨bound+1, ?_⟩
  have slots := (balancedClones_scaling (fibonacciTarget (6*(bound+1)+6)) (6*(bound+1)+6)).1
  change size (fixedCutStressTarget (bound+1))+1 = _ at slots
  have n : 1 ≤ size (fibonacciTarget (6*(bound+1)+6))+1 := by omega
  have p := Nat.mul_le_mul_left (2^(6*(bound+1)+6)) n
  simp only [Nat.mul_one] at p
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show bound+2 ≤ 6*(bound+1)+6 by omega)
  have greater : bound+2 < 2^(bound+2) := Nat.lt_two_pow_self
  omega

/-- The relative-error counterexample includes an ordered target and the
unchanged legal original construction certificate. -/
theorem no_uniform_fixed_cut_actual_energy (K C : Nat) :
    ∃ m t ops ev b costs states,
      WAVL t ∧ RankShape (fixedCutStressTarget m) t ∧
      LeftLiftConstruction t ops ev b costs ∧ OriginalSpaceWitness t ops ev b costs states ∧
      C*fixedCutStressApprox K m < shiftEnergy b ∧
      size t+1 = 2^(6*m+6)*fibRank (6*m+6) ∧ ops.length = size t := by
  obtain ⟨m, bad⟩ := no_uniform_fixed_cut_context_factor K C
  obtain ⟨t, ops, ev, b, costs, states, ht, sh, hc, hw, sizes, energy, len⟩ :=
    fixedCutStress_actual_program m
  have same : shiftEnergy b = baseEnergy (fixedCutStressTarget m) := by
    rw [energy]; unfold fixedCutStressTarget
    rw [fibonacci_context_energy]; congr 2; omega
  refine ⟨m, t, ops, ev, b, costs, states, ht, sh, hc, hw, ?_, sizes, len⟩
  rwa [same]

end WAVLTree
