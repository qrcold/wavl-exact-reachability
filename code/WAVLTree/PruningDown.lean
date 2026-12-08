import WAVLTree.PruningContexts
import WAVLTree.PruningRelations
import WAVLTree.RankShiftBounds

namespace WAVLTree.Pruning
open Extension

private theorem pruned_ordered {a b : Tree} (h : RankPruned a b)
    {lo hi : Option Rat} (ordered : Ordered lo hi a) : Ordered lo hi b := by
  induction h generalizing lo hi with
  | prune => trivial
  | node cap lp rp il iu => exact ⟨ordered.1, il ordered.2.1, iu ordered.2.2⟩

private theorem scope_pruned {a b : Tree} {ops : List Operation}
    (h : RankPruned a b) (scope : OpsFrom b ops) : OpsFrom a ops := by
  intro op member
  exact h.keys_subset (opKey op) (scope op member)

private def prepend_boundary {start middle finish : Tree} {pre ops : List Operation}
    {ev : List Event} (preRun : StableValidRun (level start) start pre middle ev)
    (boundary : DownBoundary middle finish ops) : DownBoundary start finish (pre++ops) where
  preOps := pre ++ boundary.preOps
  boundaryOp := boundary.boundaryOp
  postOps := boundary.postOps
  before := boundary.before
  after := boundary.after
  split := by simp [boundary.split, List.append_assoc]
  prefixRun := by
    obtain ⟨events, run⟩ := boundary.prefixRun
    have same := preRun.end
    rw [same] at run
    exact ⟨_, preRun.append run⟩
  boundaryStep := boundary.boundaryStep
  suffixRun := boundary.suffixRun
  dropOnce := by rw [boundary.dropOnce, preRun.end]

private theorem assemble {start middle finish : Tree} {pre ops : List Operation}
    {preEv ev : List Event}
    (preRun : StableValidRun (level start) start pre middle preEv)
    (suffix : ValidNoRotationRun middle ops finish ev)
    (boundary : Nonempty (DownBoundary middle finish ops))
    (preScope : OpsFrom start pre) (scope : OpsFrom start ops)
    (preZero : insertCount pre = 0) (zero : insertCount ops = 0) :
    ShrinkProgram start finish := by
  obtain ⟨bd⟩ := boundary
  exact ⟨pre++ops, preEv++ev, preRun.toValid.append suffix,
    opsFrom_append preScope scope, Or.inr ⟨prepend_boundary preRun bd⟩,
    by simp [preZero, zero]⟩

private theorem down_up_one {t : Tree} (valid : RankAVL t) (small : level t ≤ 1) :
    downLength t = upLength t := by
  cases valid with
  | nil => simp [downLength, upLength, size, truncate]
  | @node k r l u hl hu el eu one =>
    have rz : r=0 := by simp only [level] at small; omega
    subst r
    have ln : l=.nil := level_zero_nil (by unfold edge at el; omega)
    have un : u=.nil := level_zero_nil (by unfold edge at eu; omega)
    subst l; subst u
    simp [downLength, upLength, size, truncate]

private theorem down_up_small {t : Tree} (valid : RankAVL t) (small : level t ≤ 2) :
    downLength t = upLength t := by
  cases valid with
  | nil => simp [downLength, upLength, size, truncate]
  | @node k r l u hl hu el eu one =>
    by_cases zero : r=0
    · subst r
      have ln : l=.nil := level_zero_nil (by unfold edge at el; omega)
      have un : u=.nil := level_zero_nil (by unfold edge at eu; omega)
      subst l; subst u
      simp [downLength, upLength, size, truncate]
    · have rank : r=1 := by simp only [level] at small; omega
      subst r
      have ls : level l≤1 := by unfold edge at el; omega
      have us : level u≤1 := by unfold edge at eu; omega
      have dl := down_up_one hl ls
      have du := down_up_one hu us
      have tl : truncate l=.nil := level_zero_nil (by rw [truncate_level]; omega)
      rw [downLength_node_pos (by decide : 0<1), upLength_node_pos (by decide : 0<1)]
      simp [dl, du, tl, downLength, upLength, size, truncate]

/-- Every retained node is below its rank in truncate(t); the endpoint
itself remains AVL, and its root has fallen exactly once. -/
def PruneDownSpec (t : Tree) : Prop :=
  ∃ finish, AVL finish ∧ RankPruned (truncate t) finish ∧
    level finish = level (truncate t) ∧ ShrinkProgram t finish

private theorem prune_small {t : Tree} (valid : AVL t) (small : level t ≤ 2) :
    PruneDownSpec t := by
  obtain ⟨ops,ev,run,scope,boundary,len⟩ := Counted.downSpec_avl valid
  obtain ⟨states,hs⟩ := run.toStates
  have balance := hs.prefix_size_accounting
  have up := truncate_upLength_balance t
  have accounting := operation_length_accounting ops
  have equal := down_up_small valid.1 small
  have zero : insertCount ops=0 := by omega
  exact ⟨truncate t, truncate_valid valid, RankPruned.refl _, rfl,
    ops, ev, run, scope, boundary, zero⟩

theorem prune_down_avl (t : Tree) (valid : AVL t) : PruneDownSpec t := by
  suffices all : ∀ n (a : Tree), level a=n → AVL a → PruneDownSpec a from all _ t rfl valid
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a height valid
    by_cases small : level a ≤ 2
    · exact prune_small valid small
    cases a with
    | nil => simp [level] at small
    | node k r l u =>
      have high : 2≤r := by simp only [level] at height small; omega
      let p := r-1
      have hp : 1≤p := by dsimp [p]; omega
      have rankEq : p+1=r := by dsimp [p]; omega
      have lv := avl_left_valid valid
      have uv := avl_right_valid valid
      have lo : Ordered none (some k) l := valid.2.2.1
      have uo : Ordered (some k) none u := valid.2.2.2
      have edges : edge (r+1) l ∧ edge (r+1) u ∧
          (level l=r ∨ level u=r) := by
        cases valid.1 with
        | node a b el eu one => exact ⟨el,eu,by simpa using one⟩
      have ll : level l<n := by have e:=edges.1; unfold edge at e; simp only [level] at height; omega
      have ul : level u<n := by have e:=edges.2.1; unfold edge at e; simp only [level] at height; omega
      obtain ⟨l',lv',lp,le,ld⟩ := ih _ ll l rfl lv
      obtain ⟨u',uv',up,ue,ud⟩ := ih _ ul u rfl uv
      have lo' : Ordered none (some k) l' := pruned_ordered lp (ordered_truncate_valid lo)
      have uo' : Ordered (some k) none u' := pruned_ordered up (ordered_truncate_valid uo)
      by_cases both : level l=r ∧ level u=r
      · obtain ⟨opsL,evL,left,scopeL,zeroL⟩ := both11_down_left_first
          (by omega : 1≤r) both.1 both.2 lo uo (rankAVL_wavl uv.1) ld
        have lLevel : level l'=r-1 := by rw [le,truncate_level,both.1]
        have uLevel : level u'=r-1 := by rw [ue,truncate_level,both.2]
        obtain ⟨opsR,evR,right,scopeR,zeroR⟩ := mixed21_down_first_child_high
          high (by omega : level l'+2=r+1) both.2 lo' uo (rankAVL_wavl lv'.1) ud
        have extraLevel : level l'<n := by simp only [level] at height; omega
        obtain ⟨l'',lv'',lpp,lee,ldd⟩ := ih _ extraLevel l' rfl lv'
        have l''Level : level l''=r-2 := by rw [lee,truncate_level,lLevel]; omega
        have lpp' : RankPruned (truncate l) l'' :=
          lp.trans ((truncate_pruned l').trans lpp)
        have lo'' : Ordered none (some k) l'' := pruned_ordered lpp' (ordered_truncate_valid lo)
        obtain ⟨opsD,evD,last,scopeD,boundaryD,zeroD⟩ := mixed21_down_second_child_high hp
          (by omega : level u'+2=(p+1)+1) (by omega : level l'+2=(p+1)+1)
          lo' uo' (rankAVL_wavl uv'.1) ldd
        rw [rankEq] at last boundaryD
        have preRun := left.append right
        have prefixScope : OpsFrom (.node k r l u) (opsL++opsR) :=
          opsFrom_append (opsFrom_left_parent scopeL) (opsFrom_right_parent scopeR)
        have scopeDL : OpsFrom l opsD := scope_pruned ((truncate_pruned l).trans lp) scopeD
        have result : ShrinkProgram (.node k r l u) (.node k p l'' u') :=
          assemble preRun last boundaryD prefixScope (opsFrom_left_parent scopeDL)
            (by simp [zeroL,zeroR]) zeroD
        have finalAVL : AVL (.node k p l'' u') := by
          constructor
          · apply RankAVL.node lv''.1 uv'.1
            · unfold edge; right; omega
            · unfold edge; left; omega
            · right; omega
          · exact ⟨by simp [keyWithin],lo'',uo'⟩
        refine ⟨.node k p l'' u',finalAVL,?_,?_,result⟩
        · rw [truncate_node_pos (by omega : 0<r)]
          exact .node (by dsimp [p]; omega) lpp' up
        · rw [truncate_level]
          simp only [level]
          omega
      · rcases edges.2.2 with long | long
        · have short : level u+2=r+1 := by have e:=edges.2.1; unfold edge at e; omega
          obtain ⟨opsL,evL,left,scopeL,zeroL⟩ := mixed12_down_first_child_high
            high long short lo uo (rankAVL_wavl uv.1) ld
          have lLevel : level l'=r-1 := by rw [le,truncate_level,long]
          have uLevel : level u'=r-2 := by rw [ue,truncate_level]; omega
          obtain ⟨opsR,evR,last,scopeR,boundaryR,zeroR⟩ := mixed12_down_second_child_high hp
            (by omega : level l'+2=(p+1)+1) (by omega : level u+2=(p+1)+1)
            lo' uo (rankAVL_wavl lv'.1) ud
          rw [rankEq] at last boundaryR
          have result : ShrinkProgram (.node k r l u) (.node k p l' u') :=
            assemble left last boundaryR (opsFrom_left_parent scopeL)
              (opsFrom_right_parent scopeR) zeroL zeroR
          have finalAVL : AVL (.node k p l' u') := by
            constructor
            · apply RankAVL.node lv'.1 uv'.1
              · unfold edge; left; omega
              · unfold edge; right; omega
              · left; omega
            · exact ⟨by simp [keyWithin],lo',uo'⟩
          refine ⟨.node k p l' u',finalAVL,?_,?_,result⟩
          · rw [truncate_node_pos (by omega : 0<r)]
            exact .node (by dsimp [p]; omega) lp up
          · rw [truncate_level]
            simp only [level]
            omega
        · have short : level l+2=r+1 := by have e:=edges.1; unfold edge at e; omega
          obtain ⟨opsR,evR,right,scopeR,zeroR⟩ := mixed21_down_first_child_high
            high short long lo uo (rankAVL_wavl lv.1) ud
          have lLevel : level l'=r-2 := by rw [le,truncate_level]; omega
          have uLevel : level u'=r-1 := by rw [ue,truncate_level,long]
          obtain ⟨opsL,evL,last,scopeL,boundaryL,zeroL⟩ := mixed21_down_second_child_high hp
            (by omega : level u'+2=(p+1)+1) (by omega : level l+2=(p+1)+1)
            lo uo' (rankAVL_wavl uv'.1) ld
          rw [rankEq] at last boundaryL
          have result : ShrinkProgram (.node k r l u) (.node k p l' u') :=
            assemble right last boundaryL (opsFrom_right_parent scopeR)
              (opsFrom_left_parent scopeL) zeroR zeroL
          have finalAVL : AVL (.node k p l' u') := by
            constructor
            · apply RankAVL.node lv'.1 uv'.1
              · unfold edge; right; omega
              · unfold edge; left; omega
              · right; omega
            · exact ⟨by simp [keyWithin],lo',uo'⟩
          refine ⟨.node k p l' u',finalAVL,?_,?_,result⟩
          · rw [truncate_node_pos (by omega : 0<r)]
            exact .node (by dsimp [p]; omega) lp up
          · rw [truncate_level]
            simp only [level]
            omega

end WAVLTree.Pruning
