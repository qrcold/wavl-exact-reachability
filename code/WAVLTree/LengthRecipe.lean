import WAVLTree.LengthStructure

namespace WAVLTree

theorem recipe_predecessor_at {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {a b : Tree}
    (hat : At (.node key rank a b) t path) (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) (hb : RankAVL b) :
    ∀ {c : Nat} {original : Tree} {lo hi : Option Rat},
      OriginalProvenance c original t → WAVL t → Ordered lo hi t →
      ∃ pred ops ev, LeftLiftReplacement a t pred ∧ OriginalProvenance c original pred ∧
        ExplicitPredecessorSpec lo hi t pred ops ev ∧
        ops.length = restoreLength a ∧ size pred = size t + (size a + 1) := by
  induction hat with
  | here =>
      intro c original lo hi hp ht ho
      obtain ⟨ops, ev, hs, hl⟩ := Counted.explicit_local_predecessor ht ho h22 ha
      refine ⟨_, ops, ev, .here h22 ha hb freshAux lo (some key),
        hp.mark_current22 h22 freshAux lo (some key), hs, hl, ?_⟩
      simp only [size, size_lift]
      omega
  | @left root parentRank l r subpath hsub ih =>
      intro c original lo hi hp ht ho
      cases hp with
      | nil hg => exact False.elim ((hsub.no22 hg.no22.2.1).1 h22)
      | same hpl hpr =>
          obtain ⟨pred, ops, ev, hrep, hprov, hs, hl, hsize⟩ :=
            ih hpl (wavl_left_valid ht) ho.2.1
          obtain ⟨parentEv, hparent⟩ := explicit_left_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .left hrep, .same hprov hpr, hparent, hl, ?_⟩
          simp only [size]; omega
      | marked horig hpl hpr =>
          obtain ⟨pred, ops, ev, hrep, hprov, hs, hl, hsize⟩ :=
            ih hpl (wavl_left_valid ht) ho.2.1
          obtain ⟨parentEv, hparent⟩ := explicit_left_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .left hrep, .marked horig hprov hpr, hparent, hl, ?_⟩
          simp only [size]; omega
  | @right root parentRank l r subpath hsub ih =>
      intro c original lo hi hp ht ho
      cases hp with
      | nil hg => exact False.elim ((hsub.no22 hg.no22.2.2).1 h22)
      | same hpl hpr =>
          obtain ⟨pred, ops, ev, hrep, hprov, hs, hl, hsize⟩ :=
            ih hpr (wavl_right_valid ht) ho.2.2
          obtain ⟨parentEv, hparent⟩ := explicit_right_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .right hrep, .same hpl hprov, hparent, hl, ?_⟩
          simp only [size]; omega
      | marked horig hpl hpr =>
          obtain ⟨pred, ops, ev, hrep, hprov, hs, hl, hsize⟩ :=
            ih hpr (wavl_right_valid ht) ho.2.2
          obtain ⟨parentEv, hparent⟩ := explicit_right_context ht ho
            (hsub.root_level_pos (by simp)) hs
          refine ⟨_, ops, parentEv, .right hrep, .marked horig hpl hprov, hparent, hl, ?_⟩
          simp only [size]; omega

/-! Same existing derivation with the exact left-lift shape retained. -/
inductive LeftLiftConstruction : Tree → List Operation → List Event → Tree → List Nat → Prop where
  | base {target ops ev} (ha : AVL target)
      (hc : CountedConstruction target ops ev target []) :
      LeftLiftConstruction target ops ev target []
  | step {target pred base key rank a b path priorOps suffix prefixEv suffixEv costs}
      (hd : Deepest22 target (.node key rank a b) path)
      (hp : ExplicitPredecessorSpec none none target pred suffix suffixEv)
      (hlen : suffix.length = restoreLength a)
      (hbound : suffix.length ≤ 4 ^ level target)
      (hsize : size pred = size target + (size a + 1))
      (hrep : LeftLiftReplacement a target pred)
      (prior : LeftLiftConstruction pred priorOps prefixEv base costs) :
      LeftLiftConstruction target (priorOps ++ suffix) (prefixEv ++ suffixEv)
        base (costs ++ [restoreLength a])

theorem LeftLiftConstruction.counted {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (h : LeftLiftConstruction target ops ev base costs) :
    CountedConstruction target ops ev base costs := by
  induction h with
  | base ha hc => exact hc
  | step hd hp hl hb hs hr prior ih => exact .step hd hp hl hb hs ih

theorem LeftLiftConstruction.exact_length {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (h : LeftLiftConstruction target ops ev base costs) :
    ops.length = recipeLength target := by
  induction h with
  | base ha hc =>
      rw [recipeLength_avl ha.1]
      simpa using hc.exact_length
  | step hd hp hl hb hs hr prior ih =>
      rw [List.length_append, ih, hl, ← hr.length_recurrence]

theorem LeftLiftConstruction.base_shape {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (h : LeftLiftConstruction target ops ev base costs) :
    RankShape (structuralBase target) base := by
  induction h with
  | base ha hc =>
      rw [structuralBase_no22 (rankAVL_no22 ha.1)]
      exact RankShape.refl _
  | step hd hp hl hb hs hr prior ih => exact hr.base_shape.trans ih

theorem LeftLiftConstruction.restores_exact {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} (h : LeftLiftConstruction target ops ev base costs) :
    costs.sum = structuralRestores target := by
  have he := h.counted.exact_length
  have hl := h.exact_length
  have hs := h.base_shape.size_eq
  unfold recipeLength at hl
  omega

theorem left_lift_construction (original : Tree) (m : Nat) :
    ∀ current, count22 current = m → WAVL current →
      OriginalProvenance 0 original current →
      ∃ ops ev base costs, LeftLiftConstruction current ops ev base costs ∧
        OriginalProvenance 0 original base := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro current hm ht hp
      by_cases hz : m = 0
      · have hc : count22 current = 0 := by omega
        have ha := avl_iff_wavl_no22.mpr ⟨ht, (count22_eq_zero_iff_no22 current).mp hc⟩
        obtain ⟨inserted, ev, ho, hr, hk, hl, _, _⟩ := avl_reachable_exact_counts ha
        exact ⟨_, ev, current, [], .base ha (.base ha ho hr hk hl), hp⟩
      · obtain ⟨q, path, hd⟩ := deepest22_exists_of_count_pos current (by omega)
        cases q with
        | nil => cases hd.root22
        | node key rank a b =>
            obtain ⟨ha, hb⟩ := deepest22_children_avl ht hd
            obtain ⟨pred, suffix, suffixEv, hrep, hprov, hs, hl, hsize⟩ :=
              recipe_predecessor_at hd.focusAt hd.root22 ha.1 hb.1 hp ht ht.2
            have hc := hs.2.2.2.1
            obtain ⟨priorOps, priorEv, base, costs, hprefix, hbaseProv⟩ :=
              ih (count22 pred) (by omega) pred rfl hs.1 hprov
            have hbound : suffix.length ≤ 4 ^ level current := by
              have hb := restoreLength_bound ha.1
              have hf := hd.focusAt.level_le ht.1
              have he := hd.root22.1
              change rank + 1 ≤ level current at hf
              change level a + 2 = rank + 1 at he
              have hpow := Nat.pow_le_pow_right (by decide : 0 < 4)
                (show level a + 1 ≤ level current by omega)
              omega
            exact ⟨_, _, base, costs ++ [restoreLength a],
              .step hd hs hl hbound hsize hrep hprefix, hbaseProv⟩

theorem wavl_exact_recipe_length {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      ops.length = recipeLength target := by
  obtain ⟨ops, ev, base, costs, hc, hp⟩ := left_lift_construction target
    (count22 target) target rfl ht (originalProvenance_refl target)
  obtain ⟨states, hw, _, he⟩ := hc.counted.aux_lifecycle
  exact ⟨ops, ev, base, costs, states, hc, ⟨hc.counted, hp, hw, he⟩, hc.exact_length⟩

theorem recipe_length_choice_independent {target firstBase secondBase : Tree}
    {firstOps secondOps : List Operation} {firstEv secondEv : List Event}
    {firstCosts secondCosts : List Nat}
    (hf : LeftLiftConstruction target firstOps firstEv firstBase firstCosts)
    (hs : LeftLiftConstruction target secondOps secondEv secondBase secondCosts) :
    firstOps.length = secondOps.length := by rw [hf.exact_length, hs.exact_length]

end WAVLTree
