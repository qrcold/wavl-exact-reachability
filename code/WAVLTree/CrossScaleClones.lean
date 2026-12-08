import WAVLTree.BudgetEnergyCells

namespace WAVLTree

set_option maxHeartbeats 600000

/-- Target-tree transformations, not replacement operation programs.
Ordering is restored by the old rank-shape copy when extracting a program. -/
def balancedClone (t : Tree) : Tree := .node 0 (level t) t t
def shiftedClone (t : Tree) : Tree := .node 0 (level t+1) t t

theorem balancedClone_valid {t : Tree} (ht : RankWAVL t) :
    RankWAVL (balancedClone t) := by
  apply RankWAVL.node ht ht
  · exact Or.inl rfl
  · exact Or.inl rfl
  · intro eq _; rw [eq]; rfl

theorem shiftedClone_valid {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    RankWAVL (shiftedClone t) := by
  apply RankWAVL.node ht ht
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · intro eq _
    have zero : level t = 0 := by rw [eq]; rfl
    omega

theorem clone_slots_level (t : Tree) :
    size (balancedClone t)+1 = 2*(size t+1) ∧
    size (shiftedClone t)+1 = 2*(size t+1) ∧
    level (balancedClone t) = level t+1 ∧
    level (shiftedClone t) = level t+2 := by
  constructor
  · change size t+size t+1+1 = 2*(size t+1); omega
  constructor
  · change size t+size t+1+1 = 2*(size t+1); omega
  constructor
  · rfl
  · change level t+1+1 = level t+2; omega

theorem balancedClone_base (t : Tree) :
    structuralBase (balancedClone t) =
      .node 0 (level t) (structuralBase t) (structuralBase t) := by
  have no : ¬ is22 (.node 0 (level t) t t) := by
    change ¬ (level t+2 = level t+1 ∧ level t+2 = level t+1)
    omega
  simp only [balancedClone, structuralBase, ite_eq_right no]

theorem shiftedClone_base (t : Tree) :
    structuralBase (shiftedClone t) =
      .node 0 (level t+1) (lift freshAux none none (structuralBase t)) (structuralBase t) := by
  have yes : is22 (.node 0 (level t+1) t t) := by constructor <;> rfl
  simp only [shiftedClone, structuralBase, ite_eq_left yes]

theorem clone_base_slots (t : Tree) :
    size (structuralBase (balancedClone t))+1 = 2*(size (structuralBase t)+1) ∧
    size (structuralBase (shiftedClone t))+1 = 3*(size (structuralBase t)+1) := by
  rw [balancedClone_base, shiftedClone_base]
  simp only [size, size_lift]; omega

theorem balancedClone_profile_positive {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (c : Nat) :
    targetEnergyProfile (balancedClone t) c 0 =
      2*targetEnergyProfile t c 0+targetEnergyProfile t c 1 := by
  have eq := congrFun (congrFun (targetEnergyProfile_node (balancedClone_valid ht)) c) 0
  have z : ¬ level t+c+1 ≤ 0 := by omega
  have leaf : ¬ level t+c+1 = 0+1 := by omega
  have no : ¬ (level t+2 = level t+1) := by omega
  change targetEnergyProfile (balancedClone t) c 0 = _ at eq
  simp only [joinTargetEnergyProfile, ite_eq_right z, ite_eq_right leaf,
    and_self, ite_eq_right no, ite_true, Nat.zero_add] at eq
  omega

theorem shiftedClone_profile_positive {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (c : Nat) :
    targetEnergyProfile (shiftedClone t) c 0 =
      targetEnergyProfile t (c+1) 0+targetEnergyProfile t c 0 := by
  have eq := congrFun (congrFun (targetEnergyProfile_node (shiftedClone_valid ht hp)) c) 0
  have z : ¬ level t+1+c+1 ≤ 0 := by omega
  have leaf : ¬ level t+1+c+1 = 0+1 := by omega
  have yes : level t+2 = (level t+1)+1 ∧ level t+2 = (level t+1)+1 := by omega
  change targetEnergyProfile (shiftedClone t) c 0 = _ at eq
  simpa only [joinTargetEnergyProfile, ite_eq_right z, ite_eq_right leaf,
    and_self, ite_true, Nat.zero_add, Nat.add_zero] using eq

theorem balancedClone_profile_cut {t : Tree} (ht : RankWAVL t)
    (k : Nat) (hk : k < level t) :
    targetEnergyProfile (balancedClone t) 0 k =
      2*targetEnergyProfile t 0 k+targetEnergyProfile t 0 (k+1) := by
  have eq := congrFun (congrFun (targetEnergyProfile_node (balancedClone_valid ht)) 0) k
  have z : ¬ level t+0+1 ≤ k := by omega
  have leaf : ¬ level t+0+1 = k+1 := by omega
  have no : ¬ (level t+2 = level t+1) := by omega
  change targetEnergyProfile (balancedClone t) 0 k = _ at eq
  simp only [joinTargetEnergyProfile, ite_eq_right z, ite_eq_right leaf,
    and_self, ite_eq_right no, ite_true, Nat.zero_add] at eq
  omega

theorem shiftedClone_profile_cut {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (k : Nat) (hk : k ≤ level t) :
    targetEnergyProfile (shiftedClone t) 0 k =
      targetEnergyProfile t 1 k+targetEnergyProfile t 0 k := by
  have eq := congrFun (congrFun (targetEnergyProfile_node (shiftedClone_valid ht hp)) 0) k
  have z : ¬ level t+1+0+1 ≤ k := by omega
  have leaf : ¬ level t+1+0+1 = k+1 := by omega
  have yes : level t+2 = (level t+1)+1 ∧ level t+2 = (level t+1)+1 := by omega
  change targetEnergyProfile (shiftedClone t) 0 k = _ at eq
  simpa only [joinTargetEnergyProfile, ite_eq_right z, ite_eq_right leaf,
    and_self, ite_true, Nat.zero_add, Nat.add_zero] using eq

theorem clone_up_down {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) :
    targetUpProfile (balancedClone t) 0 0 = 2*targetUpProfile t 0 0 ∧
    targetDownProfile (balancedClone t) 0 0 =
      2*targetDownProfile t 0 0+targetEnergyProfile t 0 1 ∧
    targetUpProfile (shiftedClone t) 0 0 =
      size (structuralBase t)+1+targetUpProfile t 0 0 ∧
    targetDownProfile (shiftedClone t) 0 0 =
      targetDownProfile t 1 0+targetDownProfile t 0 0 := by
  have a := congrFun (congrFun (targetUpProfile_node (balancedClone_valid ht)) 0) 0
  have s := congrFun (congrFun (targetUpProfile_node (shiftedClone_valid ht hp)) 0) 0
  change targetUpProfile (balancedClone t) 0 0 = _ at a
  change targetUpProfile (shiftedClone t) 0 0 = _ at s
  have z : ¬ level t+0+1 ≤ 0 := by omega
  have f : ¬ level t+0+1 = 0+1 := by omega
  have sz : ¬ level t+1+0+1 ≤ 0 := by omega
  have sf : ¬ level t+1+0+1 = 0+1 := by omega
  have no : ¬ (level t+2 = level t+1) := by omega
  have yes : level t+2 = (level t+1)+1 ∧ level t+2 = (level t+1)+1 := by omega
  simp only [joinTargetUpProfile, ite_eq_right z, ite_eq_right f, and_self, ite_eq_right no] at a
  simp only [joinTargetUpProfile, ite_eq_right sz, ite_eq_right sf, and_self, ite_true, Nat.zero_add, Nat.add_zero] at s
  rw [targetUpProfile_positive t 0] at s
  simp only [Nat.pow_zero, Nat.one_mul] at s
  have qa := balancedClone_profile_positive ht hp 0
  have qs := shiftedClone_profile_positive ht hp 0
  simp only [target_profile_components, Nat.zero_add] at qa qs
  have components := target_profile_components t 0 1
  have up1 := targetUpProfile_positive t 0
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at up1
  exact ⟨by omega, by omega, s, by omega⟩

theorem clone_recipe_lengths (t : Tree) :
    recipeLength (balancedClone t) = 2*recipeLength t+1 ∧
    recipeLength (shiftedClone t) =
      2*recipeLength t+1+targetEnergyProfile t 1 0 := by
  have a := recipeLength_node (key := 0) (rank := level t) (l := t) (r := t)
  have s := recipeLength_node (key := 0) (rank := level t+1) (l := t) (r := t)
  have no : ¬ is22 (balancedClone t) := by change ¬ (level t+2 = level t+1 ∧ _); omega
  have yes : is22 (shiftedClone t) := by constructor <;> rfl
  change ¬ is22 (.node 0 (level t) t t) at no
  change is22 (.node 0 (level t+1) t t) at yes
  simp only [ite_eq_right no, Nat.add_zero] at a
  simp only [ite_eq_left yes] at s
  have energy := restore_growth_energy (structuralBase t)
  have shape := raisedView_lift_shape (structuralBase t) 0 freshAux none none
  simp only [raisedView_zero] at shape
  have ep : targetEnergyProfile t 1 0 = shiftEnergy (lift freshAux none none (structuralBase t)) :=
    shape.shiftEnergy_eq.symm
  change recipeLength (balancedClone t) = _ at a
  change recipeLength (shiftedClone t) = _ at s
  exact ⟨by omega, by omega⟩

def balancedClones : Nat → Tree → Tree
  | 0, t => t
  | k+1, t => balancedClones k (balancedClone t)

def shiftedClones : Nat → Tree → Tree
  | 0, t => t
  | k+1, t => shiftedClones k (shiftedClone t)

theorem shiftedClones_valid {t : Tree} (ht : RankWAVL t) (hp : 0 < level t) (k : Nat) :
    RankWAVL (shiftedClones k t) := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih => exact ih (shiftedClone_valid ht hp) (by rw [(clone_slots_level t).2.2.2]; omega)

theorem shiftedClones_succ (t : Tree) (k : Nat) :
    shiftedClones (k+1) t = shiftedClone (shiftedClones k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
      exact ih (shiftedClone t)

theorem shiftedClones_length_step (t : Tree) (k : Nat) :
    recipeLength (shiftedClones (k+1) t) =
      2*recipeLength (shiftedClones k t)+1+
        targetEnergyProfile (shiftedClones k t) 1 0 := by
  rw [shiftedClones_succ]
  exact (clone_recipe_lengths _).2

theorem shiftedClones_scaling (t : Tree) (k : Nat) :
    size (shiftedClones k t)+1 = 2^k*(size t+1) ∧
    level (shiftedClones k t) = level t+2*k ∧
    size (structuralBase (shiftedClones k t))+1 =
      3^k*(size (structuralBase t)+1) := by
  induction k generalizing t with
  | zero => simp only [shiftedClones, Nat.pow_zero, Nat.one_mul, Nat.mul_zero, Nat.add_zero, and_self]
  | succ k ih =>
      have h := ih (shiftedClone t)
      have ns := clone_slots_level t
      have bs := clone_base_slots t
      constructor
      · calc
          _ = 2^k*(size (shiftedClone t)+1) := h.1
          _ = 2^k*(2*(size t+1)) := by rw [ns.2.1]
          _ = _ := by rw [Nat.pow_succ]; grind only
      constructor
      · have lev := h.2.1
        rw [ns.2.2.2] at lev
        change level (shiftedClones k (shiftedClone t)) = level t+2*(k+1)
        omega
      · calc
          _ = 3^k*(size (structuralBase (shiftedClone t))+1) := h.2.2
          _ = 3^k*(3*(size (structuralBase t)+1)) := by rw [bs.2]
          _ = _ := by rw [Nat.pow_succ]; grind only

theorem shiftedClones_up_conservation {t : Tree} (ht : RankWAVL t)
    (hp : 0 < level t) (k : Nat) :
    2*targetUpProfile (shiftedClones k t) 0 0+size (structuralBase t)+1 =
      3^k*(size (structuralBase t)+1)+2*targetUpProfile t 0 0 := by
  induction k generalizing t with
  | zero => simp only [shiftedClones, Nat.pow_zero, Nat.one_mul]; omega
  | succ k ih =>
      have valid := shiftedClone_valid ht hp
      have pos : 0 < level (shiftedClone t) := by rw [(clone_slots_level t).2.2.2]; omega
      have h := ih valid pos
      have u := (clone_up_down ht hp).2.2.1
      have b := (clone_base_slots t).2
      clear ih
      simp only [shiftedClones, Nat.pow_succ]
      grind only

theorem balancedClones_scaling (t : Tree) (k : Nat) :
    size (balancedClones k t)+1 = 2^k*(size t+1) ∧
    level (balancedClones k t) = level t+k ∧
    size (structuralBase (balancedClones k t))+1 =
      2^k*(size (structuralBase t)+1) ∧
    recipeLength (balancedClones k t)+1 = 2^k*(recipeLength t+1) := by
  induction k generalizing t with
  | zero => simp only [balancedClones, Nat.pow_zero, Nat.one_mul, Nat.add_zero, and_self]
  | succ k ih =>
      have h := ih (balancedClone t)
      have ns := clone_slots_level t
      have bs := (clone_base_slots t).1
      have ls := (clone_recipe_lengths t).1
      clear ih
      simp only [balancedClones, Nat.pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · grind only
      · omega
      · grind only
      · grind only

theorem RankShape.recipeLength_eq {t u : Tree} (hs : RankShape t u) :
    recipeLength t = recipeLength u := by
  induction hs with
  | nil => rfl
  | @node key key' rank l r l' r' sl sr il ir =>
      have yes : is22 (.node key rank l r) ↔ is22 (.node key' rank l' r') := by
        simp only [is22, sl.level_eq, sr.level_eq]
      have bs := sl.structuralBase_shape.size_eq
      have rs := sl.structuralBase_shape.restore_eq
      rw [recipeLength_node, recipeLength_node, il, ir]
      by_cases root : is22 (.node key rank l r)
      · rw [ite_eq_left root, ite_eq_left (yes.mp root), bs, rs]
      · rw [ite_eq_right root, ite_eq_right (fun h => root (yes.mpr h))]

/-- The raw structural transformations are re-keyed to honest ordered
targets, then use the unchanged LeftLiftConstruction program. -/
theorem rank_tree_exact_program {t : Tree} (ht : RankWAVL t) :
    ∃ u ops ev b costs states,
      RankShape t u ∧ WAVL u ∧
      LeftLiftConstruction u ops ev b costs ∧
      OriginalSpaceWitness u ops ev b costs states ∧
      ops.length = recipeLength t ∧ shiftEnergy b = baseEnergy t ∧
      size b = size (structuralBase t) := by
  let u := orderedCopy t none none
  have sh : RankShape t u := orderedCopy_shape ..
  have valid : WAVL u := ⟨sh.rankWAVL ht,
    orderedCopy_ordered _ (by intro a b ha; cases ha)⟩
  obtain ⟨ops, ev, b, costs, states, hc, hw, he⟩ := wavl_exact_recipe_length valid
  have bh := sh.structuralBase_shape.trans hc.base_shape
  refine ⟨u, ops, ev, b, costs, states, sh, valid, hc, hw, ?_, ?_, ?_⟩
  · exact he.trans sh.recipeLength_eq.symm
  · exact bh.shiftEnergy_eq.symm
  · exact bh.size_eq.symm

end WAVLTree
