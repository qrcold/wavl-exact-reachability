import WAVLTree.Deepest22

namespace WAVLTree

theorem wavl_is22_rank_ge_two {key : Rat} {rank : Nat} {a b : Tree}
    (h : WAVL (.node key rank a b))
    (h22 : is22 (.node key rank a b)) : 2 ≤ rank := by
  have ha : level a + 2 = rank + 1 := h22.1
  have hb : level b + 2 = rank + 1 := h22.2
  by_cases hge : 2 ≤ rank
  · exact hge
  have hr : rank = 1 := by omega
  have hal : level a = 0 := by omega
  have hbl : level b = 0 := by omega
  have han := level_zero_nil hal
  have hbn := level_zero_nil hbl
  subst a
  subst b
  cases h.1 with
  | node ha hb ea eb leaf =>
      have hzero := leaf rfl rfl
      omega

theorem wavl_is22_right_non_nil {key : Rat} {rank : Nat} {a b : Tree}
    (h : WAVL (.node key rank a b))
    (h22 : is22 (.node key rank a b)) : b ≠ .nil := by
  have hr := wavl_is22_rank_ge_two h h22
  intro heq
  subst b
  have hb : level (Tree.nil) + 2 = rank + 1 := h22.2
  simp [level] at hb
  omega

theorem local_predecessor_is12 {key : Rat} {rank : Nat}
    {a b : Tree} {lo : Option Rat}
    (h22 : is22 (.node key rank a b)) :
    level (lift freshAux lo (some key) a) + 1 = rank + 1 ∧
      level b + 2 = rank + 1 := by
  constructor
  · rw [lift_level]
    have ha := h22.1
    omega
  · exact h22.2

theorem local_predecessor_wavl {key : Rat} {rank : Nat} {a b : Tree}
    {lo : Option Rat}
    (hQ : WAVL (.node key rank a b))
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a)
    (haOrdered : Ordered lo (some key) a)
    (haux : AuxGood freshAux lo (some key) a) :
    WAVL (.node key rank (lift freshAux lo (some key) a) b) := by
  have hLiftRank : RankWAVL (lift freshAux lo (some key) a) :=
    rankAVL_wavl (rankAVL_lift_valid freshAux lo (some key) ha)
  have hLiftOrdered : Ordered lo (some key)
      (lift freshAux lo (some key) a) :=
    ordered_lift_valid freshAux haOrdered haux
  have hLiftEdge : edge (rank + 1)
      (lift freshAux lo (some key) a) := by
    unfold edge
    left
    rw [lift_level]
    have hh := h22.1
    omega
  have hRightEdge : edge (rank + 1) b := Or.inr h22.2
  have hRightNonNil := wavl_is22_right_non_nil hQ h22
  constructor
  · apply RankWAVL.node hLiftRank (wavl_right_valid hQ).1
      hLiftEdge hRightEdge
    intro _ heq
    exact False.elim (hRightNonNil heq)
  · exact ⟨by simp [keyWithin],
      ordered_remove_lower hLiftOrdered, hQ.2.2.2⟩

theorem local_predecessor_not22 {key : Rat} {rank : Nat}
    {a b : Tree} {lo : Option Rat}
    (h22 : is22 (.node key rank a b)) :
    ¬ is22 (.node key rank (lift freshAux lo (some key) a) b) := by
  intro hh
  have ha := h22.1
  have hla := hh.1
  rw [lift_level] at hla
  omega

theorem local_lift_no22 {key : Rat} {lo : Option Rat} {a : Tree}
    (ha : RankAVL a) :
    No22 (lift freshAux lo (some key) a) :=
  rankAVL_no22 (rankAVL_lift_valid freshAux lo (some key) ha)

theorem local_predecessor_count22 {key : Rat} {rank : Nat}
    {a b : Tree} {lo : Option Rat}
    (ha : RankAVL a)
    (h22 : is22 (.node key rank a b)) :
    count22 (.node key rank (lift freshAux lo (some key) a) b) + 1 =
      count22 (.node key rank a b) := by
  have hnoA : No22 a := rankAVL_no22 ha
  have hnoLift : No22 (lift freshAux lo (some key) a) :=
    rankAVL_no22 (rankAVL_lift_valid freshAux lo (some key) ha)
  have hcountA : count22 a = 0 :=
    (count22_eq_zero_iff_no22 a).2 hnoA
  have hcountLift : count22 (lift freshAux lo (some key) a) = 0 :=
    (count22_eq_zero_iff_no22 _).2 hnoLift
  have hnot := local_predecessor_not22 (lo := lo) h22
  change (if level (lift freshAux lo (some key) a) + 2 = rank + 1 ∧
      level b + 2 = rank + 1 then 1 else 0) +
      count22 (lift freshAux lo (some key) a) + count22 b + 1 =
      (if level a + 2 = rank + 1 ∧ level b + 2 = rank + 1 then 1 else 0) +
      count22 a + count22 b
  change ¬(level (lift freshAux lo (some key) a) + 2 = rank + 1 ∧
    level b + 2 = rank + 1) at hnot
  change level a + 2 = rank + 1 ∧ level b + 2 = rank + 1 at h22
  have hneq : level (lift freshAux lo (some key) a) + 1 ≠ rank := by
    intro heq
    apply hnot
    constructor
    · omega
    · exact h22.2
  simp [h22, hcountLift, hcountA, hneq]
  omega

theorem q_boundary_stop {key : Rat} {rank : Nat} {a b : Tree}
    (hQ : WAVL (.node key rank a b))
    (h22 : is22 (.node key rank a b)) :
    deleteBranch rank a b = .stop := by
  exact deleteBranch_stop_22_nonleaf h22.1 h22.2
    (Or.inr (wavl_is22_right_non_nil hQ h22))

theorem q_changed_child_two_not_three {key : Rat} {rank : Nat}
    {a b : Tree} (h22 : is22 (.node key rank a b)) :
    level a + 2 = rank + 1 ∧
      ¬ level a + 3 = rank + 1 := by
  constructor
  · exact h22.1
  · intro hthree
    have htwo := h22.1
    omega

theorem local_predecessor_trace {key : Rat} {rank : Nat} {a b : Tree}
    {lo : Option Rat}
    (hQ : WAVL (.node key rank a b))
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a)
    (haOrdered : Ordered lo (some key) a)
    (hinterval : ValidInterval lo (some key)) :
    ∃ ops ev,
      StableValidRun (rank + 1)
        (.node key rank (lift freshAux lo (some key) a) b)
        ops (.node key rank a b) ev ∧
      OpsFrom (lift freshAux lo (some key) a) ops := by
  have haux : AuxGood freshAux lo (some key) a :=
    auxGood_freshAux haOrdered hinterval
  rcases LiftDown freshAux ha haOrdered haux with
    ⟨⟨ops, ev, hb, hrun, hops, hlevel, hafterLevel⟩, hauxGone⟩
  have htrunc : truncate (lift freshAux lo (some key) a) = a :=
    truncate_lift_any freshAux lo (some key) a
  have hdown : DownSpec (lift freshAux lo (some key) a) := by
    refine ⟨ops, ev, ?_, hops, Or.inr ?_⟩
    · rw [htrunc]
      exact hrun
    · rw [htrunc]
      exact ⟨hb⟩
  have hr : 2 ≤ rank := wavl_is22_rank_ge_two hQ h22
  have hleftLevel : level (lift freshAux lo (some key) a) = rank := by
    have hh := h22.1
    omega
  have hLiftOrdered : Ordered none (some key)
      (lift freshAux lo (some key) a) :=
    ordered_remove_lower (ordered_lift_valid freshAux haOrdered haux)
  rcases mixed12_down_first_child_high hr hleftLevel h22.2
      hLiftOrdered hQ.2.2.2 (wavl_right_valid hQ).1 hdown with
    ⟨parentOps, parentEv, hparent, hparentOps⟩
  rw [htrunc] at hparent
  exact ⟨parentOps, parentEv, hparent, hparentOps⟩

end WAVLTree
