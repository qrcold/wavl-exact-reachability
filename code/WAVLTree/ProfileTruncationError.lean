import WAVLTree.CrossScaleRegression

namespace WAVLTree

/-- The linear negative-profile transfer through a balanced context.
This is an analysis of the old target transformation, not an operation program. -/
def cutSweep : Nat → (Nat → Nat) → Nat → Nat
  | 0, q, k => q k
  | j+1, q, k => 2*cutSweep j q k+cutSweep j q (k+1)

theorem cutSweep_add (j : Nat) (q p : Nat → Nat) (k : Nat) :
    cutSweep j (fun i => q i+p i) k = cutSweep j q k+cutSweep j p k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih => simp only [cutSweep, ih]; omega

theorem cutSweep_mono {q p : Nat → Nat} (hp : ∀ k, q k ≤ p k)
    (j k : Nat) : cutSweep j q k ≤ cutSweep j p k := by
  induction j generalizing k with
  | zero => exact hp k
  | succ j ih => simp only [cutSweep]; have a := ih k; have b := ih (k+1); omega

theorem cutSweep_local_bound {q : Nat → Nat} {j k v : Nat}
    (hb : ∀ i, k ≤ i → i ≤ k+j → q i ≤ v) : cutSweep j q k ≤ 3^j*v := by
  induction j generalizing k with
  | zero => simpa only [cutSweep, Nat.pow_zero, Nat.one_mul] using hb k (by omega) (by omega)
  | succ j ih =>
      have a := ih (k := k) (by intro i hi hj; exact hb i hi (by omega))
      have b := ih (k := k+1) (by intro i hi hj; exact hb i (by omega) (by omega))
      simp only [cutSweep, Nat.pow_succ]; grind only

theorem balancedClones_succ (t : Tree) (j : Nat) :
    balancedClones (j+1) t = balancedClone (balancedClones j t) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => exact ih (balancedClone t)

/-- Exact transfer, up to the source rank boundary. Beyond this boundary,
new rank-zero roots contribute and this formula is not claimed. -/
theorem balanced_context_cutSweep {t : Tree} (ht : RankWAVL t) (j k : Nat)
    (hb : j+k ≤ level t) :
    targetEnergyProfile (balancedClones j t) 0 k =
      cutSweep j (targetEnergyProfile t 0) k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
      rw [balancedClones_succ,
        balancedClone_profile_cut (balancedClones_valid ht j) k
          (by rw [(balancedClones_scaling t j).2.1]; omega), cutSweep,
        ih k (by omega), ih (k+1) (by omega)]

/-- Keep coordinates 0 through K inclusive. This is explicitly an
approximation to the full old profile. -/
def retainedCuts (K : Nat) (q : Nat → Nat) (k : Nat) : Nat := if k ≤ K then q k else 0
def omittedCuts (K : Nat) (q : Nat → Nat) (k : Nat) : Nat := if K < k then q k else 0

theorem profile_split (K : Nat) (q : Nat → Nat) :
    q = fun k => retainedCuts K q k+omittedCuts K q k := by
  funext k; unfold retainedCuts omittedCuts; split <;> split <;> omega

/-- Exact, non-subtractive error accounting in a real legal context. -/
theorem balanced_context_truncation_identity {t : Tree} (ht : RankWAVL t)
    (j K : Nat) (hj : j ≤ level t) :
    baseEnergy (balancedClones j t) =
      cutSweep j (retainedCuts K (targetEnergyProfile t 0)) 0+
      cutSweep j (omittedCuts K (targetEnergyProfile t 0)) 0 := by
  rw [← targetEnergyProfile_base, balanced_context_cutSweep ht j 0 (by omega)]
  calc
    _ = cutSweep j (fun i => retainedCuts K (targetEnergyProfile t 0) i+
      omittedCuts K (targetEnergyProfile t 0) i) 0 :=
      congrArg (fun q => cutSweep j q 0) (profile_split K (targetEnergyProfile t 0))
    _ = _ := cutSweep_add ..

/-- A uniform absolute remainder bound with its necessary context multiplier.
No decay of the *relative* error is inferred from this estimate. -/
theorem balanced_context_truncation_bound {t : Tree} (ht : RankWAVL t)
    (j K : Nat) (hj : j ≤ level t) :
    baseEnergy (balancedClones j t) ≤
      cutSweep j (retainedCuts K (targetEnergyProfile t 0)) 0+
      3^j*shiftBudget (level t-(K+1)) := by
  rw [balanced_context_truncation_identity ht j K hj]
  apply Nat.add_le_add_left
  apply cutSweep_local_bound
  intro i _ _
  unfold omittedCuts
  split
  · exact Nat.le_trans (targetEnergyProfile_rank_bound ht 0 i)
      (shiftBudget_mono (by simp only [Nat.add_zero]; omega))
  · exact Nat.zero_le _

theorem cutSweep_retained_exact {q : Nat → Nat} (j K k : Nat) (hk : k+j ≤ K) :
    cutSweep j (retainedCuts K q) k = cutSweep j q k := by
  induction j generalizing k with
  | zero => simp only [cutSweep, retainedCuts, ite_eq_left (by omega : k ≤ K)]
  | succ j ih => rw [cutSweep, cutSweep, ih k (by omega), ih (k+1) (by omega)]

/-- The retained coordinate 0 is amplified by 2^j, even when every other
coordinate has been dropped. -/
theorem cutSweep_only_zero (q : Nat → Nat) (j : Nat) :
    cutSweep j (retainedCuts 0 q) 0 = 2^j*q 0 := by
  have gone : ∀ j k, 0 < k → cutSweep j (retainedCuts 0 q) k = 0 := by
    intro j; induction j with
    | zero => intro k hk; simp [cutSweep, retainedCuts, Nat.not_le.mpr hk]
    | succ j ih => intro k hk; simp only [cutSweep, ih k hk, ih (k+1) (by omega)]
  induction j with
  | zero => simp [cutSweep, retainedCuts]
  | succ j ih => rw [cutSweep, ih, gone j 1 (by decide), Nat.pow_succ]; grind only

/-- A weighted remainder estimate for arbitrary fixed K. The factor 5/2
is a bound on this linear context transfer, not on WAVL operation semantics. -/
theorem cutSweep_weighted_bound {q : Nat → Nat} {v : Nat}
    (hb : ∀ k, 2^k*q k ≤ v) (j k : Nat) :
    2^(j+k)*cutSweep j q k ≤ 5^j*v := by
  induction j generalizing k with
  | zero => simpa only [cutSweep, Nat.zero_add, Nat.pow_zero, Nat.one_mul] using hb k
  | succ j ih =>
      have a := ih k
      have b := ih (k+1)
      have p : 2^(j+1+k) = 2*2^(j+k) := by
        have eq : j+1+k = (j+k)+1 := by omega
        rw [eq, Nat.pow_succ]; exact Nat.mul_comm _ _
      have pe : j+(k+1) = j+1+k := by omega
      rw [pe, p] at b
      rw [cutSweep, p, Nat.pow_succ]
      grind only

theorem cutSweep_retained_weighted_bound {q : Nat → Nat} {K : Nat}
    (hm : ∀ k, q k ≤ q 0) (j : Nat) :
    2^j*cutSweep j (retainedCuts K q) 0 ≤ 5^j*2^K*q 0 := by
  have hb : ∀ k, 2^k*retainedCuts K q k ≤ 2^K*q 0 := by
    intro k; unfold retainedCuts
    split
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by assumption)) (hm k)
    · simp only [Nat.mul_zero]; exact Nat.zero_le _
  have b := cutSweep_weighted_bound hb j 0
  simpa only [Nat.add_zero, Nat.mul_assoc] using b

end WAVLTree
