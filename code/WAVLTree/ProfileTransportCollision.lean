import WAVLTree.CrossScaleClones

namespace WAVLTree

def cloneAS (t : Tree) : Tree := balancedClone (shiftedClone t)
def cloneSA (t : Tree) : Tree := shiftedClone (balancedClone t)

theorem target_profile_cut_boundary {t : Tree} (ht : RankWAVL t) (k : Nat) :
    (level t ≤ k → targetEnergyProfile t 0 k = 0) ∧
    (level t = k+1 → targetEnergyProfile t 0 k = 2) := by
  have valid := cut_rankAVL k (structuralBase_rankAVL ht)
  have lev : level (cut k (structuralBase t)) = level t-k := by
    rw [cut_level, structuralBase_level]
  have small := shiftEnergy_small valid
  simp only [targetEnergyProfile, cutEnergyProfile, raisedView_zero]
  constructor
  · intro hk
    exact small.1 (by omega)
  · intro hk
    exact small.2.1 (by omega)

private theorem cut_up_boundary {b : Tree} (hb : RankAVL b) (hh : level b = 1) :
    upLength b = 1 := by
  cases hb with
  | nil => simp [level] at hh
  | @node key rank l r hl hr el er one =>
      have rr : rank = 0 := by simp only [level] at hh; omega
      subst rank
      have ln : l = .nil := level_zero_nil (by unfold edge at el; omega)
      have rn : r = .nil := level_zero_nil (by unfold edge at er; omega)
      subst l; subst r; rfl

theorem target_up_cut_boundary {t : Tree} (ht : RankWAVL t) (k : Nat) :
    (level t ≤ k → targetUpProfile t 0 k = 0) ∧
    (level t = k+1 → targetUpProfile t 0 k = 1) := by
  have valid := cut_rankAVL k (structuralBase_rankAVL ht)
  have lev : level (cut k (structuralBase t)) = level t-k := by
    rw [cut_level, structuralBase_level]
  constructor
  · intro hk
    have nil := level_zero_nil (show level (cut k (structuralBase t)) = 0 by omega)
    simp only [targetUpProfile, raisedView_zero, nil, upLength, size, truncate]
  · intro hk
    simp only [targetUpProfile, raisedView_zero]
    exact cut_up_boundary valid (by omega)

theorem clone_up_cut {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) (k : Nat) :
    (k < level t → targetUpProfile (balancedClone t) 0 k = 2*targetUpProfile t 0 k) ∧
    (k ≤ level t → targetUpProfile (shiftedClone t) 0 k =
      targetUpProfile t 1 k+targetUpProfile t 0 k) := by
  have a := congrFun (congrFun (targetUpProfile_node (balancedClone_valid ht)) 0) k
  have s := congrFun (congrFun (targetUpProfile_node (shiftedClone_valid ht hp)) 0) k
  have no : ¬ level t+2 = level t+1 := by omega
  constructor
  · intro hk
    have z : ¬ level t+0+1 ≤ k := by omega
    have leaf : ¬ level t+0+1 = k+1 := by omega
    simp only [joinTargetUpProfile, ite_eq_right z, ite_eq_right leaf,
      and_self, ite_eq_right no] at a
    change targetUpProfile (balancedClone t) 0 k = _ at a
    omega
  · intro hk
    have z : ¬ level t+1+0+1 ≤ k := by omega
    have leaf : ¬ level t+1+0+1 = k+1 := by omega
    simp only [joinTargetUpProfile, ite_eq_right z, ite_eq_right leaf,
      and_self, ite_true, Nat.zero_add] at s
    exact s

theorem balancedClone_positive_step {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (c : Nat) :
    targetEnergyProfile (balancedClone t) (c+1) 0 =
      2*targetEnergyProfile t (c+1) 0+targetEnergyProfile t c 0 := by
  rw [balancedClone_profile_positive ht hp,
    targetEnergyProfile_cut_positive t (c+1) 1 (by omega)]
  have sub : c+1-1 = c := by omega
  rw [sub]

theorem cloneAS_SA_positive {t : Tree} (ht : RankWAVL t) (hp : 0 < level t)
    (c : Nat) : targetEnergyProfile (cloneAS t) c 0 = targetEnergyProfile (cloneSA t) c 0 := by
  have sa := shiftedClone_valid ht hp
  have ab := balancedClone_valid ht
  have sp : 0 < level (shiftedClone t) := by rw [(clone_slots_level t).2.2.2]; omega
  have ap : 0 < level (balancedClone t) := by rw [(clone_slots_level t).2.2.1]; omega
  unfold cloneAS cloneSA
  cases c with
  | zero =>
      rw [balancedClone_profile_positive sa sp 0, shiftedClone_profile_positive ht hp 0,
        shiftedClone_profile_cut ht hp 1 (by omega),
        targetEnergyProfile_cut_positive t 1 1 (by omega)]
      rw [shiftedClone_profile_positive ab ap 0,
        balancedClone_positive_step ht hp 0, balancedClone_profile_positive ht hp 0]
      simp only [Nat.sub_self, Nat.zero_add]
      omega
  | succ c =>
      rw [balancedClone_positive_step sa sp c,
        shiftedClone_profile_positive ht hp (c+1), shiftedClone_profile_positive ht hp c,
        shiftedClone_profile_positive ab ap (c+1),
        balancedClone_positive_step ht hp (c+1), balancedClone_positive_step ht hp c]
      omega

theorem cloneAS_SA_cut_prefix {t : Tree} (ht : RankWAVL t) (hp : 0 < level t)
    (k : Nat) (hk : k ≤ level t) :
    targetEnergyProfile (cloneAS t) 0 k = targetEnergyProfile (cloneSA t) 0 k := by
  have sa := shiftedClone_valid ht hp
  have ab := balancedClone_valid ht
  have sh := (clone_slots_level t).2.2.2
  have ah := (clone_slots_level t).2.2.1
  by_cases zero : k = 0
  · subst k; exact cloneAS_SA_positive ht hp 0
  unfold cloneAS cloneSA
  rw [balancedClone_profile_cut sa k (by omega),
    shiftedClone_profile_cut ab (by omega) k (by omega)]
  by_cases last : k = level t
  · subst k
    have s1 := (target_profile_cut_boundary sa (level t+1)).2 (by omega)
    have s0 := shiftedClone_profile_cut ht hp (level t) (by omega)
    have t1 := (target_profile_cut_boundary ht (level t-1)).2 (by omega)
    have t0 := (target_profile_cut_boundary ht (level t)).1 (by omega)
    have a1 := balancedClone_profile_cut ht (level t-1) (by omega)
    have a0 := (target_profile_cut_boundary ab (level t)).2 (by omega)
    rw [targetEnergyProfile_cut_negative t 1 (level t) (by omega)] at s0
    rw [targetEnergyProfile_cut_negative (balancedClone t) 1 (level t) (by omega)]
    have sub : level t-1+1 = level t := by omega
    rw [sub] at a1
    omega
  · rw [shiftedClone_profile_cut ht hp k hk,
      shiftedClone_profile_cut ht hp (k+1) (by omega),
      targetEnergyProfile_cut_negative t 1 k (by omega),
      targetEnergyProfile_cut_negative t 1 (k+1) (by omega),
      targetEnergyProfile_cut_negative (balancedClone t) 1 k (by omega),
      balancedClone_profile_cut ht (k-1) (by omega),
      balancedClone_profile_cut ht k (by omega)]
    have s0 : k+1-1 = k := by omega
    have s1 : k-1+1 = k := by omega
    rw [s0, s1]
    omega

theorem cloneAS_SA_first_difference {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    targetEnergyProfile (cloneAS t) 0 (level t+1) = 4 ∧
    targetEnergyProfile (cloneSA t) 0 (level t+1) = 2 := by
  have sa := shiftedClone_valid ht hp
  have ab := balancedClone_valid ht
  have sh := (clone_slots_level t).2.2.2
  have ah := (clone_slots_level t).2.2.1
  have s1 := (target_profile_cut_boundary sa (level t+1)).2 (by omega)
  have s0 := (target_profile_cut_boundary sa (level t+1+1)).1 (by omega)
  have a1 := (target_profile_cut_boundary ab (level t)).2 (by omega)
  have a0 := (target_profile_cut_boundary ab (level t+1)).1 (by omega)
  unfold cloneAS cloneSA
  rw [balancedClone_profile_cut sa (level t+1) (by omega),
    shiftedClone_profile_cut ab (by omega) (level t+1) (by omega),
    targetEnergyProfile_cut_negative (balancedClone t) 1 (level t+1) (by omega)]
  have sub : level t+1-1 = level t := by omega
  rw [sub]
  omega

theorem cloneAS_SA_joint_prefix {t : Tree} (ht : RankWAVL t) (hp : 0 < level t)
    (k : Nat) (hk : k < level t) :
    targetUpProfile (cloneAS t) 0 k = targetUpProfile (cloneSA t) 0 k ∧
    targetDownProfile (cloneAS t) 0 k = targetDownProfile (cloneSA t) 0 k := by
  have sa := shiftedClone_valid ht hp
  have ab := balancedClone_valid ht
  have sh := (clone_slots_level t).2.2.2
  have ah := (clone_slots_level t).2.2.1
  have qu := cloneAS_SA_cut_prefix ht hp k (by omega)
  have us : targetUpProfile (cloneAS t) 0 k = targetUpProfile (cloneSA t) 0 k := by
    by_cases zero : k = 0
    · subst k
      have s := clone_up_down ht hp
      have aa := clone_up_down sa (by omega)
      have ss := clone_up_down ab (by omega)
      have b := (clone_base_slots t).1
      change targetUpProfile (balancedClone (shiftedClone t)) 0 0 =
        targetUpProfile (shiftedClone (balancedClone t)) 0 0
      omega
    · unfold cloneAS cloneSA
      rw [(clone_up_cut sa (by omega) k).1 (by omega),
        (clone_up_cut ht hp k).2 (by omega),
        (clone_up_cut ab (by omega) k).2 (by omega),
        targetUpProfile_cut_negative t 1 k (by omega),
        targetUpProfile_cut_negative (balancedClone t) 1 k (by omega),
        (clone_up_cut ht hp (k-1)).1 (by omega),
        (clone_up_cut ht hp k).1 hk]
      omega
  rw [target_profile_components, target_profile_components] at qu
  exact ⟨us, by omega⟩

theorem cloneAS_SA_metadata (t : Tree) :
    size (cloneAS t) = size (cloneSA t) ∧
    level (cloneAS t) = level (cloneSA t) ∧
    size (structuralBase (cloneAS t)) = size (structuralBase (cloneSA t)) := by
  have a := clone_slots_level t
  have b := clone_slots_level (shiftedClone t)
  have c := clone_slots_level (balancedClone t)
  have d := clone_base_slots t
  have e := clone_base_slots (shiftedClone t)
  have f := clone_base_slots (balancedClone t)
  unfold cloneAS cloneSA
  omega

theorem balancedClones_valid {t : Tree} (ht : RankWAVL t) (k : Nat) :
    RankWAVL (balancedClones k t) := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih => exact ih (balancedClone_valid ht)

/-- A deep cut-coordinate discrepancy is exposed by a real balanced
ancestor context. The depth is unbounded, not a fixed scalar signature. -/
theorem balanced_context_exposes_cut {t u : Tree} (ht : RankWAVL t) (hu : RankWAVL u)
    (j gap : Nat) (jt : j ≤ level t) (ju : j ≤ level u)
    (agree : ∀ k, k < j → targetEnergyProfile t 0 k = targetEnergyProfile u 0 k)
    (diff : targetEnergyProfile t 0 j = targetEnergyProfile u 0 j+gap) :
    baseEnergy (balancedClones j t) = baseEnergy (balancedClones j u)+gap := by
  induction j generalizing t u with
  | zero =>
      simpa only [balancedClones, targetEnergyProfile_base] using diff
  | succ j ih =>
      have p : ∀ k, k < j →
          targetEnergyProfile (balancedClone t) 0 k =
          targetEnergyProfile (balancedClone u) 0 k := by
        intro k hk
        rw [balancedClone_profile_cut ht k (by omega),
          balancedClone_profile_cut hu k (by omega),
          agree k (by omega), agree (k+1) (by omega)]
      have d : targetEnergyProfile (balancedClone t) 0 j =
          targetEnergyProfile (balancedClone u) 0 j+gap := by
        rw [balancedClone_profile_cut ht j (by omega), balancedClone_profile_cut hu j (by omega),
          agree j (by omega), diff]
        omega
      exact ih (balancedClone_valid ht) (balancedClone_valid hu)
        (by rw [(clone_slots_level t).2.2.1]; omega)
        (by rw [(clone_slots_level u).2.2.1]; omega) p d

theorem clone_order_context_separates {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    baseEnergy (balancedClones (level t+1) (cloneAS t)) =
      baseEnergy (balancedClones (level t+1) (cloneSA t))+2 := by
  have asv := balancedClone_valid (shiftedClone_valid ht hp)
  have sav := shiftedClone_valid (balancedClone_valid ht)
    (by rw [(clone_slots_level t).2.2.1]; omega)
  have sh := clone_slots_level (shiftedClone t)
  have ah := clone_slots_level (balancedClone t)
  have hh := clone_slots_level t
  apply balanced_context_exposes_cut asv sav (level t+1) 2
  · change level t+1 ≤ level (balancedClone (shiftedClone t)); omega
  · change level t+1 ≤ level (shiftedClone (balancedClone t)); omega
  · intro k hk; exact cloneAS_SA_cut_prefix ht hp k (by omega)
  · obtain ⟨da, ds⟩ := cloneAS_SA_first_difference ht hp
    change targetEnergyProfile (cloneAS t) 0 (level t+1) =
      targetEnergyProfile (cloneSA t) 0 (level t+1)+2
    rw [da, ds]

theorem clone_order_length_difference {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    recipeLength (cloneSA t) = recipeLength (cloneAS t)+baseEnergy t := by
  have ls := clone_recipe_lengths t
  have las := (clone_recipe_lengths (shiftedClone t)).1
  have lsa := (clone_recipe_lengths (balancedClone t)).2
  have q := balancedClone_positive_step ht hp 0
  simp only [Nat.zero_add, targetEnergyProfile_base] at q
  change recipeLength (shiftedClone (balancedClone t)) =
    recipeLength (balancedClone (shiftedClone t))+baseEnergy t
  omega

theorem clone_order_context_length_difference {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (j : Nat) :
    recipeLength (balancedClones j (cloneSA t)) =
      recipeLength (balancedClones j (cloneAS t))+2^j*baseEnergy t := by
  have d := clone_order_length_difference ht hp
  have a := (balancedClones_scaling (cloneAS t) j).2.2.2
  have b := (balancedClones_scaling (cloneSA t) j).2.2.2
  have scaled : 2^j*(recipeLength (cloneSA t)+1) =
      2^j*(recipeLength (cloneAS t)+1)+2^j*baseEnergy t := by
    rw [d]
    grind only
  omega

theorem RankShape.target_joint_profiles_eq {t u : Tree} (hs : RankShape t u) :
    targetEnergyProfile t = targetEnergyProfile u ∧
    targetDownProfile t = targetDownProfile u ∧ targetUpProfile t = targetUpProfile u := by
  constructor
  · funext c k
    exact ((hs.structuralBase_shape.raised_shape c).cut_shape k).shiftEnergy_eq
  constructor
  · funext c k
    exact ((hs.structuralBase_shape.raised_shape c).cut_shape k).down_eq _ (Nat.le_refl _)
  · funext c k
    exact ((hs.structuralBase_shape.raised_shape c).cut_shape k).up_eq

/-- Full energy-profile dominance can point in the opposite direction
from actual accumulated recipe length. Thus energy-only Pareto pruning
cannot be justified as length pruning by pointwise monotonicity. -/
theorem clone_order_full_profile_dominance {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) : ProfileLe (targetEnergyProfile (cloneSA t))
      (targetEnergyProfile (cloneAS t)) := by
  have av : RankWAVL (cloneAS t) := balancedClone_valid (shiftedClone_valid ht hp)
  have sv : RankWAVL (cloneSA t) := shiftedClone_valid (balancedClone_valid ht)
    (by rw [(clone_slots_level t).2.2.1]; omega)
  have ha : level (cloneAS t) = level t+3 := by
    unfold cloneAS
    rw [(clone_slots_level _).2.2.1, (clone_slots_level _).2.2.2]
  have hs : level (cloneSA t) = level t+3 := by
    exact (cloneAS_SA_metadata t).2.1.symm.trans ha
  have negative : ∀ k, targetEnergyProfile (cloneSA t) 0 k ≤
      targetEnergyProfile (cloneAS t) 0 k := by
    intro k
    by_cases hk : k ≤ level t
    · rw [cloneAS_SA_cut_prefix ht hp k hk]
      exact Nat.le_refl _
    · by_cases first : k = level t+1
      · subst k
        rw [(cloneAS_SA_first_difference ht hp).1, (cloneAS_SA_first_difference ht hp).2]
        decide
      · by_cases last : k = level t+2
        · subst k
          rw [(target_profile_cut_boundary av _).2 (by omega),
            (target_profile_cut_boundary sv _).2 (by omega)]
          exact Nat.le_refl _
        · rw [(target_profile_cut_boundary av _).1 (by omega),
            (target_profile_cut_boundary sv _).1 (by omega)]
          exact Nat.le_refl _
  intro c k
  by_cases pos : k ≤ c
  · rw [targetEnergyProfile_cut_positive _ c k pos,
      targetEnergyProfile_cut_positive _ c k pos,
      cloneAS_SA_positive ht hp (c-k)]
    exact Nat.le_refl _
  · have cut : c ≤ k := by omega
    rw [targetEnergyProfile_cut_negative _ c k cut,
      targetEnergyProfile_cut_negative _ c k cut]
    exact negative _

end WAVLTree
