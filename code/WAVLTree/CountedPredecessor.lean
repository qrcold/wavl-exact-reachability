import WAVLTree.RankShiftBounds
import WAVLTree.PeakProvenanceTrace

namespace WAVLTree.Counted

theorem liftDown_bounded (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : RankAVL a) {lo hi : Option Rat}
    (hordered : Ordered lo hi a) (haux : AuxGood aux lo hi a) :
    ∃ ops ev,
      ValidNoRotationRun (lift aux lo hi a) ops a ev ∧
      OpsFrom (lift aux lo hi a) ops ∧
      Nonempty (DownBoundary (lift aux lo hi a) a ops) ∧
      ops.length = restoreLength a := by
  have hlift : AVL (lift aux lo hi a) :=
    ⟨rankAVL_lift_valid aux lo hi ha,
      ordered_global_of_bounded (ordered_lift_valid aux hordered haux)⟩
  have htrunc := truncate_lift_any aux lo hi a
  obtain ⟨ops, ev, hrun, hops, hb, hlen⟩ := downSpec_avl hlift
  rw [htrunc] at hrun hb
  rcases hb with hnil | hnonempty
  · have hn := hnil.1
    cases a <;> simp [lift] at hn
  refine ⟨ops, ev, hrun, hops, hnonempty, ?_⟩
  rw [hlen]
  exact downLength_lift_key_independent aux freshAux lo hi none none a

theorem local_predecessor_trace {key : Rat} {rank : Nat} {a b : Tree}
    {lo : Option Rat}
    (hQ : WAVL (.node key rank a b)) (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) (haOrdered : Ordered lo (some key) a)
    (hinterval : ValidInterval lo (some key)) :
    ∃ ops ev,
      StableValidRun (rank + 1)
        (.node key rank (lift freshAux lo (some key) a) b)
        ops (.node key rank a b) ev ∧
      OpsFrom (lift freshAux lo (some key) a) ops ∧
      ops.length = restoreLength a := by
  have haux := auxGood_freshAux haOrdered hinterval
  have hlift : AVL (lift freshAux lo (some key) a) :=
    ⟨rankAVL_lift_valid freshAux lo (some key) ha,
      ordered_global_of_bounded (ordered_lift_valid freshAux haOrdered haux)⟩
  have hdown := downSpec_avl hlift
  have hr : 2 ≤ rank := wavl_is22_rank_ge_two hQ h22
  have hleftLevel : level (lift freshAux lo (some key) a) = rank := by
    have hh := h22.1
    rw [lift_level]
    omega
  have hLiftOrdered := ordered_remove_lower (ordered_lift_valid freshAux haOrdered haux)
  obtain ⟨ops, ev, hparent, hops, hlen⟩ :=
    mixed12_down_first_child_high hr hleftLevel h22.2
      hLiftOrdered hQ.2.2.2 (wavl_right_valid hQ).1 hdown
  rw [truncate_lift_any] at hparent
  refine ⟨ops, ev, hparent, hops, ?_⟩
  rw [hlen]
  exact downLength_lift_key_independent freshAux freshAux lo (some key) none none a

theorem explicit_local_predecessor {key : Rat} {rank : Nat} {a b : Tree}
    {lo hi : Option Rat}
    (hQ : WAVL (.node key rank a b))
    (hordered : Ordered lo hi (.node key rank a b))
    (h22 : is22 (.node key rank a b)) (ha : RankAVL a) :
    ∃ ops ev, ExplicitPredecessorSpec lo hi
      (.node key rank a b)
      (.node key rank (lift freshAux lo (some key) a) b) ops ev ∧
      ops.length = restoreLength a := by
  have haOrdered := hordered.2.1
  have hinterval : ValidInterval lo (some key) := by
    intro lower upper hl hu
    cases hu
    exact hordered.1.1 lower hl
  have haux := auxGood_freshAux haOrdered hinterval
  obtain ⟨ops, ev, hrun, hops, hlen⟩ :=
    local_predecessor_trace hQ h22 ha haOrdered hinterval
  refine ⟨ops, ev, ⟨?_, ?_, rfl, ?_, hrun, opsFrom_left_parent hops⟩, hlen⟩
  · exact local_predecessor_wavl hQ h22 ha haOrdered haux
  · exact ⟨hordered.1, ordered_lift_valid freshAux haOrdered haux, hordered.2.2⟩
  · exact local_predecessor_count22 ha h22

theorem predecessor_at {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {a b : Tree}
    (hat : At (.node key rank a b) t path)
    (h22 : is22 (.node key rank a b)) (ha : RankAVL a) :
    ∀ (lo hi : Option Rat), WAVL t → Ordered lo hi t →
      ∃ pred ops ev, ExplicitPredecessorSpec lo hi t pred ops ev ∧
        ops.length = restoreLength a ∧ size pred = size t + (size a + 1) := by
  induction hat with
  | here =>
      intro lo hi hQ hordered
      obtain ⟨ops, ev, hs, hlen⟩ := explicit_local_predecessor hQ hordered h22 ha
      refine ⟨_, ops, ev, hs, hlen, ?_⟩
      simp only [size, size_lift]
      omega
  | @left root parentRank l r subpath hsub ih =>
      intro lo hi hparent hordered
      obtain ⟨pred, ops, ev, hs, hlen, hsize⟩ :=
        ih lo (some root) (wavl_left_valid hparent) hordered.2.1
      obtain ⟨parentEv, hp⟩ := explicit_left_context hparent hordered
        (hsub.root_level_pos (by simp)) hs
      refine ⟨_, ops, parentEv, hp, hlen, ?_⟩
      simp only [size]
      omega
  | @right root parentRank l r subpath hsub ih =>
      intro lo hi hparent hordered
      obtain ⟨pred, ops, ev, hs, hlen, hsize⟩ :=
        ih (some root) hi (wavl_right_valid hparent) hordered.2.2
      obtain ⟨parentEv, hp⟩ := explicit_right_context hparent hordered
        (hsub.root_level_pos (by simp)) hs
      refine ⟨_, ops, parentEv, hp, hlen, ?_⟩
      simp only [size]
      omega

theorem deepest22_predecessor {t : Tree} {key : Rat} {rank : Nat}
    {a b : Tree} {path : List Side}
    (ht : WAVL t) (hq : Deepest22 t (.node key rank a b) path) :
    ∃ pred ops ev, ExplicitPredecessorSpec none none t pred ops ev ∧
      ops.length = restoreLength a ∧ ops.length ≤ 4 ^ level t ∧
      size pred = size t + (size a + 1) := by
  have ha := (deepest22_children_avl ht hq).1.1
  obtain ⟨pred, ops, ev, hs, hlen, hsize⟩ :=
    predecessor_at hq.focusAt hq.root22 ha none none ht ht.2
  have hb := restoreLength_bound ha
  have hf := hq.focusAt.level_le ht.1
  have he := hq.root22.1
  have hlevel : level a + 1 ≤ level t := by
    change level a + 2 = rank + 1 at he
    change rank + 1 ≤ level t at hf
    omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 4) hlevel
  exact ⟨pred, ops, ev, hs, hlen, by omega, hsize⟩

theorem restore_exact_counts {a : Tree} {lo hi : Option Rat}
    {aux : Option Rat → Option Rat → Rat} {ops : List Operation} {ev : List Event}
    (hr : ValidNoRotationRun (lift aux lo hi a) ops a ev)
    (hlen : ops.length = restoreLength a) :
    2 * insertCount ops + (size a + 1) = restoreLength a ∧
      2 * deleteCount ops = restoreLength a + (size a + 1) := by
  obtain ⟨states, hs⟩ := hr.toStates
  have hb := hs.prefix_size_accounting
  rw [size_lift] at hb
  have hl := operation_length_accounting ops
  constructor <;> omega

theorem predecessor_exact_counts {target pred a : Tree}
    {ops : List Operation} {ev : List Event}
    (hs : ExplicitPredecessorSpec none none target pred ops ev)
    (hlen : ops.length = restoreLength a)
    (hsize : size pred = size target + (size a + 1)) :
    2 * insertCount ops + (size a + 1) = restoreLength a ∧
      2 * deleteCount ops = restoreLength a + (size a + 1) := by
  obtain ⟨states, hr⟩ := hs.2.2.2.2.1.toValid.toStates
  have hb := hr.prefix_size_accounting
  have hl := operation_length_accounting ops
  constructor <;> omega

end WAVLTree.Counted
