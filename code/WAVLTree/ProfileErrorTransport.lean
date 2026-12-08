import WAVLTree.ProfileTruncationError

namespace WAVLTree

/-- An additive error budget for the existing complete energy profile. -/
def ProfileErrorLe (q p err : Nat → Nat → Nat) : Prop :=
  ∀ c k, q c k ≤ p c k+err c k

/-- Only the nonconstant part of the real parent transfer acts on errors.
The rank-zero boundary contributes the same 2 to both compared profiles. -/
def joinProfileError (rank hl hr : Nat) (l r : Nat → Nat → Nat) (c k : Nat) : Nat :=
  if rank+c+1 ≤ k ∨ rank+c+1 = k+1 then 0 else
    if hl+2 = rank+1 ∧ hr+2 = rank+1 then l (c+1) k+r c k
    else l c k+r c k+if hl = rank ∧ hr = rank then l c (k+1) else 0

theorem profile_error_join (rank hl hr : Nat) {ql qr pl pr el er : Nat → Nat → Nat}
    (left : ProfileErrorLe ql pl el) (right : ProfileErrorLe qr pr er) :
    ProfileErrorLe (joinTargetEnergyProfile rank hl hr ql qr)
      (joinTargetEnergyProfile rank hl hr pl pr) (joinProfileError rank hl hr el er) := by
  intro c k
  have a := left c k
  have b := right c k
  have a' := left (c+1) k
  have a'' := left c (k+1)
  unfold joinTargetEnergyProfile joinProfileError
  by_cases gone : rank+c+1 ≤ k
  · simp only [ite_eq_left gone]; omega
  · by_cases leaf : rank+c+1 = k+1
    · simp only [ite_eq_right gone, ite_eq_left leaf]; omega
    · have boundary : ¬ (rank+c+1 ≤ k ∨ rank+c+1 = k+1) := by omega
      simp only [ite_eq_right gone, ite_eq_right leaf, ite_eq_right boundary]
      split
      · omega
      · split <;> omega

theorem profile_error_trans {q p r e f : Nat → Nat → Nat}
    (first : ProfileErrorLe q p e) (second : ProfileErrorLe p r f) :
    ProfileErrorLe q r (fun c k => e c k+f c k) := by
  intro c k
  change q c k ≤ r c k+(e c k+f c k)
  have a := first c k; have b := second c k; omega

/-- No equality of source budgets or source ranks is required. The same
legal balanced context propagates a local negative-profile error by 3^j. -/
theorem balanced_context_additive_error {t u : Tree} (ht : RankWAVL t) (hu : RankWAVL u)
    (j v : Nat) (jt : j ≤ level t) (ju : j ≤ level u)
    (hb : ∀ k, k ≤ j → targetEnergyProfile t 0 k ≤ targetEnergyProfile u 0 k+v) :
    baseEnergy (balancedClones j t) ≤ baseEnergy (balancedClones j u)+3^j*v := by
  rw [← targetEnergyProfile_base, ← targetEnergyProfile_base,
    balanced_context_cutSweep ht j 0 (by omega), balanced_context_cutSweep hu j 0 (by omega)]
  have localMono : ∀ j k,
      (∀ i, k ≤ i → i ≤ k+j → targetEnergyProfile t 0 i ≤ targetEnergyProfile u 0 i+v) →
      cutSweep j (targetEnergyProfile t 0) k ≤ cutSweep j (fun i => targetEnergyProfile u 0 i+v) k := by
    intro j; induction j with
    | zero => intro k hh; exact hh k (by omega) (by omega)
    | succ j ih =>
        intro k hh
        have a := ih k (by intro i hi hj; exact hh i hi (by omega))
        have b := ih (k+1) (by intro i hi hj; exact hh i (by omega) (by omega))
        simp only [cutSweep]; omega
  have diff := localMono j 0 (by intro i _ hi; exact hb i (by omega))
  rw [cutSweep_add] at diff
  have constant := cutSweep_local_bound (q := fun _ => v) (j := j) (k := 0)
    (v := v) (by intro i _ _; exact Nat.le_refl _)
  omega

theorem target_parent_profile_error {key key' : Rat} {rank : Nat} {l r l' r' : Tree}
    (valid : RankWAVL (.node key rank l r)) (valid' : RankWAVL (.node key' rank l' r'))
    (hl : level l = level l') (hr : level r = level r')
    {el er : Nat → Nat → Nat}
    (left : ProfileErrorLe (targetEnergyProfile l) (targetEnergyProfile l') el)
    (right : ProfileErrorLe (targetEnergyProfile r) (targetEnergyProfile r') er) :
    ProfileErrorLe (targetEnergyProfile (.node key rank l r))
      (targetEnergyProfile (.node key' rank l' r'))
      (joinProfileError rank (level l) (level r) el er) := by
  rw [targetEnergyProfile_node valid, targetEnergyProfile_node valid', ← hl, ← hr]
  exact profile_error_join _ _ _ left right

theorem length_profile_error_join (rank hl hr : Nat) {ql qr pl pr el er : Nat → Nat → Nat}
    {ll lr ll' lr' dl dr : Nat}
    (left : ProfileErrorLe ql pl el) (_right : ProfileErrorLe qr pr er)
    (lenLeft : ll ≤ ll'+dl) (lenRight : lr ≤ lr'+dr) :
    joinRecipeLength rank hl hr ql ll lr ≤
      joinRecipeLength rank hl hr pl ll' lr'+dl+dr+
      if hl+2 = rank+1 ∧ hr+2 = rank+1 then el 1 0 else 0 := by
  have a := left 1 0
  unfold joinRecipeLength
  split <;> omega

end WAVLTree
