import WAVLTree.RankShift
import WAVLTree.AuxKeys

/-! The paper's §§11–14: lowering a lifted AVL subtree, then replacing
a deepest `(2,2)` node and replaying the resulting trace in context. -/

namespace WAVLTree

theorem liftDown (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : AVL a) (haux : AuxGood aux none none a) :
    ∃ ops ev,
      ValidNoRotationRun (lift aux none none a) ops a ev ∧
      OpsFrom (lift aux none none a) ops ∧
      Nonempty (DownBoundary (lift aux none none a) a ops) ∧
      level (lift aux none none a) = level a + 1 := by
  have hlift : AVL (lift aux none none a) := lift_valid aux ha haux
  have htrunc : truncate (lift aux none none a) = a :=
    truncate_lift aux ha
  rcases downSpec_avl hlift with ⟨ops, ev, hrun, hops, hb⟩
  rw [htrunc] at hrun hb
  rcases hb with hnil | hnonempty
  · rcases hnil with ⟨heq, _⟩
    cases a with
    | nil => simp [lift] at heq
    | node key rank left right => simp [lift] at heq
  exact ⟨ops, ev, hrun, hops, hnonempty, lift_level aux none none a⟩

theorem liftDown_fresh {a : Tree} (ha : AVL a) :
    ∃ ops ev,
      ValidNoRotationRun (lift freshAux none none a) ops a ev ∧
      OpsFrom (lift freshAux none none a) ops ∧
      Nonempty (DownBoundary (lift freshAux none none a) a ops) ∧
      level (lift freshAux none none a) = level a + 1 := by
  apply liftDown freshAux ha
  apply auxGood_freshAux ha.2
  intro x y hx
  cases hx

theorem liftDown_bounded (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : RankAVL a) {lo hi : Option Rat}
    (hordered : Ordered lo hi a) (haux : AuxGood aux lo hi a) :
    ∃ ops ev,
      ValidNoRotationRun (lift aux lo hi a) ops a ev ∧
      OpsFrom (lift aux lo hi a) ops ∧
      Nonempty (DownBoundary (lift aux lo hi a) a ops) ∧
      level (lift aux lo hi a) = level a + 1 := by
  have hlift : AVL (lift aux lo hi a) :=
    ⟨rankAVL_lift_valid aux lo hi ha,
      ordered_global_of_bounded (ordered_lift_valid aux hordered haux)⟩
  have htrunc : truncate (lift aux lo hi a) = a :=
    truncate_lift_any aux lo hi a
  rcases downSpec_avl hlift with ⟨ops, ev, hrun, hops, hb⟩
  rw [htrunc] at hrun hb
  rcases hb with hnil | hnonempty
  · rcases hnil with ⟨heq, _⟩
    cases a with
    | nil => simp [lift] at heq
    | node key rank left right => simp [lift] at heq
  exact ⟨ops, ev, hrun, hops, hnonempty, lift_level aux lo hi a⟩

theorem liftDown_fresh_bounded {a : Tree} (ha : RankAVL a)
    {lo hi : Option Rat} (hordered : Ordered lo hi a)
    (hinterval : ValidInterval lo hi) :
    ∃ ops ev,
      ValidNoRotationRun (lift freshAux lo hi a) ops a ev ∧
      OpsFrom (lift freshAux lo hi a) ops ∧
      Nonempty (DownBoundary (lift freshAux lo hi a) a ops) ∧
      level (lift freshAux lo hi a) = level a + 1 :=
  liftDown_bounded freshAux ha hordered
    (auxGood_freshAux hordered hinterval)

theorem liftDown_aux_keys_disappear
    (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : RankAVL a) {lo hi : Option Rat}
    (hordered : Ordered lo hi a) (haux : AuxGood aux lo hi a) :
    (∃ ops ev,
      ValidNoRotationRun (lift aux lo hi a) ops a ev ∧
      OpsFrom (lift aux lo hi a) ops ∧
      Nonempty (DownBoundary (lift aux lo hi a) a ops) ∧
      level (lift aux lo hi a) = level a + 1) ∧
    (∀ key, key ∈ auxKeys aux lo hi a → key ∉ keys a) :=
  ⟨liftDown_bounded aux ha hordered haux,
    auxKeys_disjoint aux hordered haux⟩

theorem liftDown_boundary_exact
    (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : RankAVL a) {lo hi : Option Rat}
    (hordered : Ordered lo hi a) (haux : AuxGood aux lo hi a) :
    ∃ ops ev, ∃ hb : DownBoundary (lift aux lo hi a) a ops,
      ValidNoRotationRun (lift aux lo hi a) ops a ev ∧
      OpsFrom (lift aux lo hi a) ops ∧
      level (lift aux lo hi a) = level a + 1 ∧
      level hb.after = level a := by
  rcases liftDown_bounded aux ha hordered haux with
    ⟨ops, ev, hrun, hops, ⟨hb⟩, hlevel⟩
  refine ⟨ops, ev, hb, hrun, hops, hlevel, ?_⟩
  have hdrop := hb.dropOnce
  omega

theorem LiftDown
    (aux : Option Rat → Option Rat → Rat)
    {a : Tree} (ha : RankAVL a) {lo hi : Option Rat}
    (hordered : Ordered lo hi a) (haux : AuxGood aux lo hi a) :
    (∃ ops ev, ∃ hb : DownBoundary (lift aux lo hi a) a ops,
      ValidNoRotationRun (lift aux lo hi a) ops a ev ∧
      OpsFrom (lift aux lo hi a) ops ∧
      level (lift aux lo hi a) = level a + 1 ∧
      level hb.after = level a) ∧
    (∀ key, key ∈ auxKeys aux lo hi a → key ∉ keys a) :=
  ⟨liftDown_boundary_exact aux ha hordered haux,
    auxKeys_disjoint aux hordered haux⟩

end WAVLTree
