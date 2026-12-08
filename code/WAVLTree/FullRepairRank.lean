import WAVLTree.FullRepairRules

namespace WAVLTree.Full

theorem rank_node_one {k r l u} (hl : RankWAVL l) (hu : RankWAVL u)
    (el : edge (r+1) l) (eu : edge (r+1) u)
    (one : level l=r ∨ level u=r) : RankWAVL (.node k r l u) := by
  refine .node hl hu el eu ?_
  intro ln un
  subst l; subst u
  simp only [level] at one
  omega

@[simp] theorem rank_mirror_iff (t : Tree) : RankWAVL (mirrorTree t) ↔ RankWAVL t := by
  constructor
  · intro h; simpa using h.mirror
  · exact RankWAVL.mirror

theorem insert_stop_edges {r l u} (guard : insertBranch r l u=.stop) :
    edge (r+1) l ∧ edge (r+1) u := by
  by_cases h : edge (r+1) l ∧ edge (r+1) u
  · exact h
  · simp only [insertBranch,ite_eq_right h] at guard
    split at guard <;> cases guard

theorem delete_stop_conditions {r l u} (guard : deleteBranch r l u=.stop) :
    edge (r+1) l ∧ edge (r+1) u ∧ leafOK r l u := by
  by_cases special : r=1 ∧ l=.nil ∧ u=.nil
  · simp [deleteBranch,special] at guard
  have edges : edge (r+1) l ∧ edge (r+1) u := by
    by_cases good : edge (r+1) l ∧ edge (r+1) u
    · exact good
    · simp only [deleteBranch,ite_eq_right special,ite_eq_right good] at guard
      split at guard
      · cases guard
      · split at guard <;> cases guard
  refine ⟨edges.1,edges.2,?_⟩
  intro ln un
  subst l; subst u
  simp only [edge,level] at edges
  simp only [and_true] at special
  omega

theorem delete_demote_conditions {r l u} (guard : deleteBranch r l u=.demote) :
    (level l+3=r+1 ∧ level u+2=r+1) ∨
      (level u+3=r+1 ∧ level l+2=r+1) := by
  unfold deleteBranch at guard
  split at guard
  · cases guard
  · split at guard
    · cases guard
    · split at guard
      · assumption
      · split at guard <;> cases guard

theorem InsertRepair.rank_valid {k r l u result} (step : InsertRepair k r l u result) :
    RankWAVL l → RankWAVL u → leafOK r l u → RankWAVL result := by
  induction step with
  | stop guard =>
    intro hl hu leaf
    have edges := insert_stop_edges guard
    exact .node hl hu edges.1 edges.2 leaf
  | @promote k r l u guard =>
    intro hl hu leaf
    have branch := insertBranch_promote_guard guard
    apply rank_node_one hl hu
    · unfold edge; rcases branch with h|h <;> omega
    · unfold edge; rcases branch with h|h <;> omega
    · rcases branch with h|h <;> omega
  | @single k x r a b c outer inner opposite =>
    intro hl hc leaf
    cases hl with
    | node ha hb ea eb hg =>
      have lower : RankWAVL (.node k r b c) := by
        apply rank_node_one hb hc
        · unfold edge; omega
        · unfold edge; omega
        · omega
      apply rank_node_one ha lower
      · unfold edge; omega
      · exact Or.inl rfl
      · exact Or.inl outer
  | @double k x y r a b c d outer opposite =>
    intro hl hd leaf
    cases hl with
    | node ha hy ea ey hg =>
      cases hy with
      | node hb hc eb ec hgy =>
        have left : RankWAVL (.node x r a b) :=
          rank_node_one ha hb (by unfold edge; omega) eb (Or.inl outer)
        have right : RankWAVL (.node k r c d) :=
          rank_node_one hc hd ec (by unfold edge; omega) (Or.inr opposite)
        apply rank_node_one left right <;> simp [edge,level]
  | @mirror k r l u result step ih =>
    intro hu hl leaf
    have a : RankWAVL l := (rank_mirror_iff l).mp hl
    have b : RankWAVL u := (rank_mirror_iff u).mp hu
    have oldLeaf : leafOK r l u := by
      intro ln un
      apply leaf <;> simp [ln,un,mirrorTree]
    exact (ih a b oldLeaf).mirror

theorem DeleteRepair.rank_valid {k r l u result} (step : DeleteRepair k r l u result) :
    RankWAVL l → RankWAVL u → RankWAVL result := by
  induction step with
  | special => intro _ _; exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by simp)
  | stop guard =>
    intro hl hu
    have good := delete_stop_conditions guard
    exact .node hl hu good.1 good.2.1 good.2.2
  | @demote k r l u guard =>
    intro hl hu
    have branch := delete_demote_conditions guard
    apply rank_node_one hl hu
    · unfold edge; rcases branch with h|h <;> omega
    · unfold edge; rcases branch with h|h <;> omega
    · rcases branch with h|h <;> omega
  | @doubleDemote k y r a b c deficient left right =>
    intro ha hy
    cases hy with
    | node hb hc eb ec hg =>
      have sibling : RankWAVL (.node y r b c) :=
        rank_node_one hb hc (by unfold edge; omega) (by unfold edge; omega) (Or.inl left)
      apply rank_node_one ha sibling <;> simp_all [edge,level]
  | @single k y r a b c deficient outer =>
    intro ha hy
    cases hy with
    | node hb hc eb ec hg =>
      have ib : level b=r ∨ level b=r+1 := by unfold edge at eb; omega
      by_cases leaves : a=.nil ∧ b=.nil
      · rcases leaves with ⟨rfl,rfl⟩
        have rz : r=0 := by simpa only [level] using deficient.symm
        cases rz
        simp only [demotedParent,ite_eq_left (show Tree.nil=Tree.nil ∧ Tree.nil=Tree.nil from ⟨rfl,rfl⟩)]
        have leaf : RankWAVL (.node k 0 .nil .nil) := .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by simp)
        apply RankWAVL.node leaf hc
        · simp [edge,level]
        · unfold edge; omega
        · intro h; cases h
      · have lower : RankWAVL (.node k (r+1) a b) := by
          refine .node ha hb ?_ ?_ ?_
          · unfold edge; omega
          · unfold edge; omega
          · intro an bn; exact False.elim (leaves ⟨an,bn⟩)
        simp only [demotedParent,ite_eq_right leaves]
        apply rank_node_one lower hc <;> simp_all [edge,level]
  | @double k y v r a b c d deficient outer =>
    intro ha hy
    cases hy with
    | node hv hd ev ed hgy =>
      cases hv with
      | node hb hc eb ec hgv =>
        have left : RankWAVL (.node k r a b) :=
          rank_node_one ha hb (by unfold edge; omega) eb (Or.inl deficient)
        have right : RankWAVL (.node y r c d) :=
          rank_node_one hc hd ec (by unfold edge; omega) (Or.inr outer)
        apply RankWAVL.node left right
        · simp [edge,level]
        · simp [edge,level]
        · intro h; cases h
  | @mirror k r l u result step ih =>
    intro hu hl
    exact (ih ((rank_mirror_iff l).mp hl) ((rank_mirror_iff u).mp hu)).mirror

end WAVLTree.Full
