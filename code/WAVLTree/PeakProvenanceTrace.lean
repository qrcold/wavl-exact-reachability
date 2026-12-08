import WAVLTree.PeakDown

namespace WAVLTree

private theorem peak_parent_valid {root : Rat} {rank : Nat} {l r : Tree}
    (hl : RankWAVL l) (hr : RankWAVL r)
    (hlo : Ordered none (some root) l)
    (hro : Ordered (some root) none r)
    (el : edge (rank + 1) l) (er : edge (rank + 1) r)
    (hnonleaf : l ≠ .nil ∨ r ≠ .nil) :
    WAVL (.node root rank l r) := by
  constructor
  · apply RankWAVL.node hl hr el er
    intro hleft hright
    rcases hnonleaf with h | h <;> contradiction
  · exact ⟨by simp [keyWithin], hlo, hro⟩

/-! The existing `PredecessorSpec` hides its witness. This explicit version
lets the ghost provenance follow exactly the same real standard trace. -/
def ExplicitPredecessorSpec (lo hi : Option Rat)
    (target pred : Tree) (ops : List Operation) (ev : List Event) : Prop :=
  WAVL pred ∧ Ordered lo hi pred ∧
  level pred = level target ∧
  count22 pred + 1 = count22 target ∧
  StableValidRun (level target) pred ops target ev ∧
  OpsFrom pred ops

theorem explicit_local_predecessor {key : Rat} {rank : Nat}
    {a b : Tree} {lo hi : Option Rat}
    (hQ : WAVL (.node key rank a b))
    (hordered : Ordered lo hi (.node key rank a b))
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) :
    ∃ ops ev, ExplicitPredecessorSpec lo hi
      (.node key rank a b)
      (.node key rank (lift freshAux lo (some key) a) b) ops ev := by
  have haOrdered := hordered.2.1
  have hinterval : ValidInterval lo (some key) := by
    intro lower upper hl hu
    cases hu
    exact hordered.1.1 lower hl
  have haux := auxGood_freshAux haOrdered hinterval
  rcases local_predecessor_trace hQ h22 ha haOrdered hinterval with
    ⟨ops, ev, hrun, hops⟩
  refine ⟨ops, ev, ?_, ?_, rfl, ?_, hrun,
    opsFrom_left_parent hops⟩
  · exact local_predecessor_wavl hQ h22 ha haOrdered haux
  · exact ⟨hordered.1,
      ordered_lift_valid freshAux haOrdered haux,
      hordered.2.2⟩
  · exact local_predecessor_count22 ha h22

theorem explicit_left_context {root : Rat} {rank : Nat}
    {l childPred r : Tree} {lo hi : Option Rat}
    {ops : List Operation} {ev : List Event}
    (hparent : WAVL (.node root rank l r))
    (hordered : Ordered lo hi (.node root rank l r))
    (hpos : 0 < level l)
    (hchild : ExplicitPredecessorSpec lo (some root)
      l childPred ops ev) :
    ∃ parentEv, ExplicitPredecessorSpec lo hi
      (.node root rank l r) (.node root rank childPred r) ops parentEv := by
  rcases hchild with
    ⟨hvalid, hchildOrdered, hlevel, hcount, hrun, hops⟩
  have hedges : edge (rank + 1) l ∧ edge (rank + 1) r := by
    cases hparent.1 with
    | node hl hr el er leaf => exact ⟨el, er⟩
  have hpredEdge : edge (rank + 1) childPred := by
    unfold edge at hedges ⊢
    rw [hlevel]
    exact hedges.1
  have hpredPos : 0 < level childPred := by omega
  have hpredNonNil : childPred ≠ .nil := by
    intro heq
    subst childPred
    simp [level] at hpredPos
  have hleftGlobal : Ordered none (some root) childPred :=
    ordered_remove_lower hchildOrdered
  have hrightGlobal : Ordered (some root) none r :=
    ordered_remove_upper hordered.2.2
  have hparentPred : WAVL (.node root rank childPred r) :=
    peak_parent_valid hvalid.1 (wavl_right_valid hparent).1
      hleftGlobal hrightGlobal hpredEdge hedges.2
      (Or.inl hpredNonNil)
  have hbelow := opsFrom_below hops hleftGlobal
  have hchildEdge : ∀ c, level c = level l → edge (rank + 1) c := by
    intro c hc
    unfold edge at hedges ⊢
    rw [hc]
    exact hedges.1
  rcases context_left_stable hrun hbelow hleftGlobal
      (wavl_right_valid hparent).1 hrightGlobal hpos
      hchildEdge hedges.2 with ⟨parentEv, hparentRun⟩
  refine ⟨parentEv, hparentPred, ?_, rfl, ?_, hparentRun,
    opsFrom_left_parent hops⟩
  · exact ⟨hordered.1, hchildOrdered, hordered.2.2⟩
  · change (if level childPred + 2 = rank + 1 ∧
      level r + 2 = rank + 1 then 1 else 0) +
      count22 childPred + count22 r + 1 =
      (if level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
        then 1 else 0) + count22 l + count22 r
    rw [hlevel]
    omega

theorem explicit_right_context {root : Rat} {rank : Nat}
    {l r childPred : Tree} {lo hi : Option Rat}
    {ops : List Operation} {ev : List Event}
    (hparent : WAVL (.node root rank l r))
    (hordered : Ordered lo hi (.node root rank l r))
    (hpos : 0 < level r)
    (hchild : ExplicitPredecessorSpec (some root) hi
      r childPred ops ev) :
    ∃ parentEv, ExplicitPredecessorSpec lo hi
      (.node root rank l r) (.node root rank l childPred) ops parentEv := by
  rcases hchild with
    ⟨hvalid, hchildOrdered, hlevel, hcount, hrun, hops⟩
  have hedges : edge (rank + 1) l ∧ edge (rank + 1) r := by
    cases hparent.1 with
    | node hl hr el er leaf => exact ⟨el, er⟩
  have hpredEdge : edge (rank + 1) childPred := by
    unfold edge at hedges ⊢
    rw [hlevel]
    exact hedges.2
  have hpredPos : 0 < level childPred := by omega
  have hpredNonNil : childPred ≠ .nil := by
    intro heq
    subst childPred
    simp [level] at hpredPos
  have hleftGlobal : Ordered none (some root) l :=
    ordered_remove_lower hordered.2.1
  have hrightGlobal : Ordered (some root) none childPred :=
    ordered_remove_upper hchildOrdered
  have hparentPred : WAVL (.node root rank l childPred) :=
    peak_parent_valid (wavl_left_valid hparent).1 hvalid.1
      hleftGlobal hrightGlobal hedges.1 hpredEdge
      (Or.inr hpredNonNil)
  have habove := opsFrom_above hops hrightGlobal
  have hchildEdge : ∀ c, level c = level r → edge (rank + 1) c := by
    intro c hc
    unfold edge at hedges ⊢
    rw [hc]
    exact hedges.2
  rcases context_right_stable hrun habove hrightGlobal
      (wavl_left_valid hparent).1 hleftGlobal hpos
      hchildEdge hedges.1 with ⟨parentEv, hparentRun⟩
  refine ⟨parentEv, hparentPred, ?_, rfl, ?_, hparentRun,
    opsFrom_right_parent hops⟩
  · exact ⟨hordered.1, hordered.2.1, hchildOrdered⟩
  · change (if level l + 2 = rank + 1 ∧
      level childPred + 2 = rank + 1 then 1 else 0) +
      count22 l + count22 childPred + 1 =
      (if level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
        then 1 else 0) + count22 l + count22 r
    rw [hlevel]
    omega

theorem predecessor_at_with_original_provenance
    {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {a b : Tree}
    (hat : At (.node key rank a b) t path)
    (h22 : is22 (.node key rank a b))
    (ha : RankAVL a) :
    ∀ {c : Nat} {original : Tree} {lo hi : Option Rat},
      OriginalProvenance c original t → WAVL t → Ordered lo hi t →
      ∃ pred ops ev,
        OriginalProvenance c original pred ∧
        ExplicitPredecessorSpec lo hi t pred ops ev := by
  induction hat with
  | here =>
      intro c original lo hi hprov hT hordered
      rcases explicit_local_predecessor hT hordered h22 ha with
        ⟨ops, ev, hspec⟩
      exact ⟨_, ops, ev,
        hprov.mark_current22 h22 freshAux lo (some key), hspec⟩
  | @left root parentRank l r subpath hsub ih =>
      intro c original lo hi hprov hT hordered
      cases hprov with
      | nil hgap =>
          have hn := hsub.no22 hgap.no22.2.1
          exact False.elim (hn.1 h22)
      | same hl hr =>
          rcases ih hl (wavl_left_valid hT) hordered.2.1 with
            ⟨childPred, ops, ev, hchildProv, hchildSpec⟩
          rcases explicit_left_context hT hordered
              (hsub.root_level_pos (by simp)) hchildSpec with
            ⟨parentEv, hparentSpec⟩
          exact ⟨_, ops, parentEv,
            OriginalProvenance.same hchildProv hr, hparentSpec⟩
      | marked horiginal hl hr =>
          rcases ih hl (wavl_left_valid hT) hordered.2.1 with
            ⟨childPred, ops, ev, hchildProv, hchildSpec⟩
          rcases explicit_left_context hT hordered
              (hsub.root_level_pos (by simp)) hchildSpec with
            ⟨parentEv, hparentSpec⟩
          exact ⟨_, ops, parentEv,
            OriginalProvenance.marked horiginal hchildProv hr,
            hparentSpec⟩
  | @right root parentRank l r subpath hsub ih =>
      intro c original lo hi hprov hT hordered
      cases hprov with
      | nil hgap =>
          have hn := hsub.no22 hgap.no22.2.2
          exact False.elim (hn.1 h22)
      | same hl hr =>
          rcases ih hr (wavl_right_valid hT) hordered.2.2 with
            ⟨childPred, ops, ev, hchildProv, hchildSpec⟩
          rcases explicit_right_context hT hordered
              (hsub.root_level_pos (by simp)) hchildSpec with
            ⟨parentEv, hparentSpec⟩
          exact ⟨_, ops, parentEv,
            OriginalProvenance.same hl hchildProv, hparentSpec⟩
      | marked horiginal hl hr =>
          rcases ih hr (wavl_right_valid hT) hordered.2.2 with
            ⟨childPred, ops, ev, hchildProv, hchildSpec⟩
          rcases explicit_right_context hT hordered
              (hsub.root_level_pos (by simp)) hchildSpec with
            ⟨parentEv, hparentSpec⟩
          exact ⟨_, ops, parentEv,
            OriginalProvenance.marked horiginal hl hchildProv,
            hparentSpec⟩

end WAVLTree
