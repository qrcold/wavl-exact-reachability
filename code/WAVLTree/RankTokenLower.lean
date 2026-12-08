import WAVLTree.ShortestDistance

namespace WAVLTree

attribute [local instance] Classical.propDecidable

def rankToken (r : Nat) : Nat := 2^((r-1)/2)
def rankDropToken (r : Nat) : Nat := 2^(r/2)-1

theorem rankToken_succ (r : Nat) : rankToken (r+1)=rankDropToken r+1 := by
  have positive : 0<2^(r/2) := Nat.pow_pos (by decide)
  simp only [rankToken,rankDropToken,Nat.add_sub_cancel]
  omega

theorem rankToken_step (r : Nat) : rankToken r≤rankToken (r+1) := by
  unfold rankToken
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rankDropToken_rec (r : Nat) :
    rankDropToken (r+2)=rankToken (r+1)+rankDropToken r := by
  have positive : 0<2^(r/2) := Nat.pow_pos (by decide)
  simp only [rankToken,rankDropToken,Nat.add_sub_cancel,
    show (r+2)/2=r/2+1 by omega,Nat.pow_succ]
  omega

def rankTokenPotential : Tree→Nat
  | .nil => 0
  | .node _ r l u => (if level l+2=r+1 ∧ level u+2=r+1 then rankToken r else 0)+
      rankTokenPotential l+rankTokenPotential u

def rankRootDropToken : Tree→Nat
  | .nil => 0
  | .node _ r _ _ => rankDropToken r

private theorem rootDropToken_of_level (t : Tree) (r : Nat) (hl : level t=r+1) :
    rankRootDropToken t=rankDropToken r := by
  cases t with
  | nil => simp only [level] at hl; omega
  | node k q l u =>
    simp only [level] at hl
    have eq : q=r := by omega
    subst q
    rfl

private theorem token_children {k r l u} (h : RankWAVL (.node k r l u)) :
    RankWAVL l ∧ RankWAVL u ∧ edge (r+1) l ∧ edge (r+1) u := by
  cases h with
  | node hl hr el er _ => exact ⟨hl,hr,el,er⟩

private theorem token_node_not22 {k r l u} (hn : ¬is22 (.node k r l u)) :
    rankTokenPotential (.node k r l u)=rankTokenPotential l+rankTokenPotential u := by
  change ¬(level l+2=r+1 ∧ level u+2=r+1) at hn
  simp only [rankTokenPotential,ite_eq_right hn,Nat.zero_add]

private theorem token_left_mono {k r l l' u}
    (hc : rankTokenPotential l'≤rankTokenPotential l) (hm : level l≤level l')
    (he : edge (r+1) l) :
    rankTokenPotential (.node k r l' u)≤rankTokenPotential (.node k r l u) := by
  simp only [rankTokenPotential]
  unfold edge at he
  split_ifs <;> omega

private theorem token_right_mono {k r l u u'}
    (hc : rankTokenPotential u'≤rankTokenPotential u) (hm : level u≤level u')
    (he : edge (r+1) u) :
    rankTokenPotential (.node k r l u')≤rankTokenPotential (.node k r l u) := by
  simp only [rankTokenPotential]
  unfold edge at he
  split_ifs <;> omega

theorem NoRotationInsert.rankToken_le {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationInsert before key after ev) (hb : RankWAVL before) :
    rankTokenPotential after≤rankTokenPotential before := by
  induction h with
  | raw key => simp [rankTokenPotential,level]
  | leftStop hk child branch ih =>
    exact token_left_mono (ih (token_children hb).1) child.level_growth.1 (token_children hb).2.2.1
  | rightStop hk child branch ih =>
    exact token_right_mono (ih (token_children hb).2.1) child.level_growth.1 (token_children hb).2.2.2
  | leftPromote hk child branch ih =>
    have hc := ih (token_children hb).1
    have hg := insertBranch_promote_guard branch
    have he := (token_children hb).2.2.2
    unfold edge at he
    simp only [rankTokenPotential]
    split_ifs <;> omega
  | rightPromote hk child branch ih =>
    have hc := ih (token_children hb).2.1
    have hg := insertBranch_promote_guard branch
    have he := (token_children hb).2.2.1
    unfold edge at he
    simp only [rankTokenPotential]
    split_ifs <;> omega

private theorem token_demote_guard {rank l u}
    (h : deleteBranch rank l u=.demote) :
    (level l+3=rank+1 ∧ level u+2=rank+1) ∨
      (level u+3=rank+1 ∧ level l+2=rank+1) := by
  unfold deleteBranch at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · assumption
      · split at h <;> contradiction

private theorem token_double_guard {rank l u}
    (h : deleteBranch rank l u=.doubleDemote) :
    (level l+3=rank+1 ∧ level u+1=rank+1 ∧ is22 u) ∨
      (level u+3=rank+1 ∧ level l+1=rank+1 ∧ is22 l) := by
  unfold deleteBranch at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · assumption
        · contradiction

/-- Weighted creation and the amount consumed by a root rank decrease are proved jointly. -/
theorem NoRotationDelete.rankToken_growth {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationDelete before key after ev) (hb : RankWAVL before) :
    rankTokenPotential after≤rankTokenPotential before+1 ∧
      (level after<level before → rankTokenPotential after+rankRootDropToken before≤rankTokenPotential before) := by
  induction h with
  | raw key => simp [rankTokenPotential,rankRootDropToken,rankDropToken,level]
  | @leftStop key root rank l l' t ev hk child branch ih =>
    have hc := ih (token_children hb).1
    have hd := child.level_drop
    constructor
    · by_cases same : level l'=level l
      · simp only [rankTokenPotential,same]
        omega
      · have drop : level l'<level l := by omega
        have strong := hc.2 drop
        by_cases new22 : level l'+2=rank+1 ∧ level t+2=rank+1
        · cases rank with
          | zero => omega
          | succ r =>
            have childLevel : level l=r+1 := by omega
            rw [rootDropToken_of_level l r childLevel] at strong
            have token := rankToken_succ r
            simp only [rankTokenPotential,ite_eq_left new22]
            split_ifs <;> omega
        · simp only [rankTokenPotential,ite_eq_right new22]
          split_ifs <;> omega
    · simp only [level]; omega
  | @rightStop key root rank l t t' ev hk child branch ih =>
    have hc := ih (token_children hb).2.1
    have hd := child.level_drop
    constructor
    · by_cases same : level t'=level t
      · simp only [rankTokenPotential,same]
        omega
      · have drop : level t'<level t := by omega
        have strong := hc.2 drop
        by_cases new22 : level l+2=rank+1 ∧ level t'+2=rank+1
        · cases rank with
          | zero => omega
          | succ r =>
            have childLevel : level t=r+1 := by omega
            rw [rootDropToken_of_level t r childLevel] at strong
            have token := rankToken_succ r
            simp only [rankTokenPotential,ite_eq_left new22]
            split_ifs <;> omega
        · simp only [rankTokenPotential,ite_eq_right new22]
          split_ifs <;> omega
    · simp only [level]; omega
  | @leftDemote key root rank l l' t ev hk child branch ih =>
    have hc := ih (token_children hb).1
    have hd := child.level_drop
    have he := (token_children hb).2.2.1
    have hf := (token_children hb).2.2.2
    have hg := token_demote_guard branch
    unfold edge at he hf
    cases rank with
    | zero => omega
    | succ r =>
      have drop : level l'<level l := by omega
      have childLevel : level l=r+1 := by omega
      have strong := hc.2 drop
      rw [rootDropToken_of_level l r childLevel] at strong
      have recurrence := rankDropToken_rec r
      have monotone := rankToken_step (r+1)
      simp only [rankTokenPotential,rankRootDropToken]
      split_ifs <;> simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega
  | @rightDemote key root rank l t t' ev hk child branch ih =>
    have hc := ih (token_children hb).2.1
    have hd := child.level_drop
    have he := (token_children hb).2.2.2
    have hf := (token_children hb).2.2.1
    have hg := token_demote_guard branch
    unfold edge at he hf
    cases rank with
    | zero => omega
    | succ r =>
      have drop : level t'<level t := by omega
      have childLevel : level t=r+1 := by omega
      have strong := hc.2 drop
      rw [rootDropToken_of_level t r childLevel] at strong
      have recurrence := rankDropToken_rec r
      have monotone := rankToken_step (r+1)
      simp only [rankTokenPotential,rankRootDropToken]
      split_ifs <;> simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega
  | leftSpecial hk child branch ih =>
    unfold deleteBranch at branch
    split at branch
    · rename_i special
      obtain ⟨_,rfl,rfl⟩ := special
      simp [rankTokenPotential,rankRootDropToken,rankDropToken,level]
    · split at branch <;> try contradiction
  | rightSpecial hk child branch ih =>
    unfold deleteBranch at branch
    split at branch
    · rename_i special
      obtain ⟨_,rfl,rfl⟩ := special
      simp [rankTokenPotential,rankRootDropToken,rankDropToken,level]
    · split at branch <;> try contradiction
  | @leftDoubleDemote key root sibling r l l' sl sr ev hk child branch ih =>
    have hc := ih (token_children hb).1
    have hd := child.level_drop
    have he := (token_children hb).2.2.1
    have hg := token_double_guard branch
    change (level l'+3=r+3 ∧ r+2+1=r+3 ∧ is22 (.node sibling (r+1) sl sr)) ∨
      (r+2+3=r+3 ∧ level l'+1=r+3 ∧ is22 l') at hg
    have sibling22 : level sl+2=r+2 ∧ level sr+2=r+2 := by
      rcases hg with hg | hg
      · simpa only [is22,Nat.add_assoc] using hg.2.2
      · omega
    unfold edge at he
    have drop : level l'<level l := by omega
    have childLevel : level l=r+1 := by omega
    have strong := hc.2 drop
    rw [rootDropToken_of_level l r childLevel] at strong
    have recurrence := rankDropToken_rec r
    have sn : ¬(level sl+2=r+1 ∧ level sr+2=r+1) := by omega
    have sc : rankTokenPotential (.node sibling r sl sr)+rankToken (r+1)=
        rankTokenPotential (.node sibling (r+1) sl sr) := by
      simp only [rankTokenPotential,ite_eq_right sn,
        ite_eq_left (show level sl+2=r+1+1 ∧ level sr+2=r+1+1 by omega)]
      omega
    have oldNo : ¬is22 (.node root (r+2) l (.node sibling (r+1) sl sr)) := by
      simp only [is22,level]; omega
    have newNo : ¬is22 (.node root (r+1) l' (.node sibling r sl sr)) := by
      simp only [is22,level]; omega
    rw [token_node_not22 oldNo,token_node_not22 newNo]
    simp only [rankRootDropToken]
    omega
  | @rightDoubleDemote key root sibling r t t' sl sr ev hk child branch ih =>
    have hc := ih (token_children hb).2.1
    have hd := child.level_drop
    have he := (token_children hb).2.2.2
    have hg := token_double_guard branch
    change (r+2+3=r+3 ∧ level t'+1=r+3 ∧ is22 t') ∨
      (level t'+3=r+3 ∧ r+2+1=r+3 ∧ is22 (.node sibling (r+1) sl sr)) at hg
    have sibling22 : level sl+2=r+2 ∧ level sr+2=r+2 := by
      rcases hg with hg | hg
      · omega
      · simpa only [is22,Nat.add_assoc] using hg.2.2
    unfold edge at he
    have drop : level t'<level t := by omega
    have childLevel : level t=r+1 := by omega
    have strong := hc.2 drop
    rw [rootDropToken_of_level t r childLevel] at strong
    have recurrence := rankDropToken_rec r
    have sn : ¬(level sl+2=r+1 ∧ level sr+2=r+1) := by omega
    have sc : rankTokenPotential (.node sibling r sl sr)+rankToken (r+1)=
        rankTokenPotential (.node sibling (r+1) sl sr) := by
      simp only [rankTokenPotential,ite_eq_right sn,
        ite_eq_left (show level sl+2=r+1+1 ∧ level sr+2=r+1+1 by omega)]
      omega
    have oldNo : ¬is22 (.node root (r+2) (.node sibling (r+1) sl sr) t) := by
      simp only [is22,level]; omega
    have newNo : ¬is22 (.node root (r+1) (.node sibling r sl sr) t') := by
      simp only [is22,level]; omega
    rw [token_node_not22 oldNo,token_node_not22 newNo]
    simp only [rankRootDropToken]
    omega

theorem ValidNoRotationRun.rankToken_le_deletions {start target : Tree}
    {ops : List Operation} {ev : List Event} (h : ValidNoRotationRun start ops target ev) :
    rankTokenPotential target≤rankTokenPotential start+deleteCount ops := by
  induction h with
  | nil ht => simp [deleteCount]
  | @cons before middle after op ops ev more hs hr ih =>
    cases hs.step with
    | insert hi =>
      have step := hi.rankToken_le hs.beforeValid.1
      simp only [deleteCount]
      omega
    | delete hd =>
      have step := (hd.rankToken_growth hs.beforeValid.1).1
      simp only [deleteCount]
      omega

theorem run_deleteCount_ge_rankToken {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : rankTokenPotential target≤deleteCount ops := by
  simpa only [rankTokenPotential,Nat.zero_add] using h.rankToken_le_deletions

theorem run_length_ge_rankToken {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    size target+2*rankTokenPotential target≤ops.length := by
  have lower := run_deleteCount_ge_rankToken h
  have balance := h.target_count_certificate.length_balance
  omega

theorem shortestDistance_rankToken_lower {target : Tree} (ht : WAVL target) :
    size target+2*rankTokenPotential target≤shortestDistance target :=
  shortestDistance_ge_of_forall_runs ht (fun _ _ hr => run_length_ge_rankToken hr)

/-- A fresh ordered perfect binary shape, with rank difference two at each internal edge. -/
def rankTokenFamily : Nat→Option Rat→Option Rat→Tree
  | 0,lo,hi => .node (freshAux lo hi) 0 .nil .nil
  | h+1,lo,hi =>
    let key := freshAux lo hi
    .node key (2*h+2) (rankTokenFamily h lo (some key)) (rankTokenFamily h (some key) hi)

theorem rankTokenFamily_level (h : Nat) (lo hi : Option Rat) :
    level (rankTokenFamily h lo hi)=2*h+1 := by
  cases h with
  | zero => rfl
  | succ h => simp only [rankTokenFamily,level]; omega

theorem rankTokenFamily_rank (h : Nat) (lo hi : Option Rat) :
    RankWAVL (rankTokenFamily h lo hi) := by
  induction h generalizing lo hi with
  | zero =>
    exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by intros; rfl)
  | succ h ih =>
    apply RankWAVL.node (ih lo (some (freshAux lo hi))) (ih (some (freshAux lo hi)) hi)
    · apply Or.inr
      rw [rankTokenFamily_level]
    · apply Or.inr
      rw [rankTokenFamily_level]
    · intro ln _
      have levels := rankTokenFamily_level h lo (some (freshAux lo hi))
      rw [ln] at levels
      simp only [level] at levels
      omega

theorem rankTokenFamily_ordered (h : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (rankTokenFamily h lo hi) := by
  induction h generalizing lo hi with
  | zero => exact ⟨freshAux_within hv,trivial,trivial⟩
  | succ h ih =>
    have hk := freshAux_within hv
    refine ⟨hk,ih ?_,ih ?_⟩
    · intro a b ha hb
      cases hb
      exact hk.1 a ha
    · intro a b ha hb
      cases ha
      exact hk.2 b hb

theorem rankTokenFamily_slots (h : Nat) (lo hi : Option Rat) :
    size (rankTokenFamily h lo hi)+1=2^(h+1) := by
  induction h generalizing lo hi with
  | zero => rfl
  | succ h ih =>
    have left := ih lo (some (freshAux lo hi))
    have right := ih (some (freshAux lo hi)) hi
    simp only [rankTokenFamily,size]
    rw [Nat.pow_succ]
    omega

theorem rankTokenFamily_potential (h : Nat) (lo hi : Option Rat) :
    2*rankTokenPotential (rankTokenFamily h lo hi)=h*2^h := by
  induction h generalizing lo hi with
  | zero => simp [rankTokenFamily,rankTokenPotential,level]
  | succ h ih =>
    have left := ih lo (some (freshAux lo hi))
    have right := ih (some (freshAux lo hi)) hi
    have token : rankToken (2*h+2)=2^h := by
      unfold rankToken
      rw [show (2*h+2-1)/2=h by omega]
    simp only [rankTokenFamily,rankTokenPotential,rankTokenFamily_level,token,
      and_self,ite_true]
    rw [Nat.pow_succ,Nat.add_mul,Nat.one_mul,←Nat.mul_assoc]
    omega

def rankTokenTarget (h : Nat) : Tree := rankTokenFamily h none none

theorem rankTokenTarget_wavl (h : Nat) : WAVL (rankTokenTarget h) :=
  ⟨rankTokenFamily_rank h none none,
    rankTokenFamily_ordered h (by intro a b ha; cases ha)⟩

/-- An exact integer n log n bound: n+1=2^(h+1), while every run has
at least (h+2)*2^h-1 operations. -/
theorem rankTokenTarget_run_lower (h : Nat) {ops : List Operation} {ev : List Event}
    (hr : ValidNoRotationRun .nil ops (rankTokenTarget h) ev) :
    (h+2)*2^h≤ops.length+1 := by
  have slots := rankTokenFamily_slots h none none
  have tokens := rankTokenFamily_potential h none none
  have lower := run_length_ge_rankToken hr
  change size (rankTokenTarget h)+1=_ at slots
  change 2*rankTokenPotential (rankTokenTarget h)=_ at tokens
  rw [Nat.pow_succ] at slots
  rw [Nat.add_mul]
  omega

theorem rankTokenTarget_shortest_lower (h : Nat) :
    (h+2)*2^h≤shortestDistance (rankTokenTarget h)+1 := by
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained (rankTokenTarget_wavl h)
  rw [←he]
  exact rankTokenTarget_run_lower h hr

theorem rankTokenTarget_size_growth (h : Nat) :
    size (rankTokenTarget h)<size (rankTokenTarget (h+1)) := by
  have before := rankTokenFamily_slots h none none
  have after := rankTokenFamily_slots (h+1) none none
  have positive : 0<2^(h+1) := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at after
  change size (rankTokenTarget h)+1=_ at before
  change size (rankTokenTarget (h+1))+1=_ at after
  omega

/-- Already seven nodes force strictly more deletions than the number of final (2,2) nodes. -/
theorem rankTokenTarget_seven_strict :
    size (rankTokenTarget 2)=7 ∧ count22 (rankTokenTarget 2)=3 ∧
      size (rankTokenTarget 2)+2*count22 (rankTokenTarget 2)<shortestDistance (rankTokenTarget 2) := by
  have sz : size (rankTokenTarget 2)=7 := by decide
  have count : count22 (rankTokenTarget 2)=3 := by decide
  have lower := rankTokenTarget_shortest_lower 2
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at lower
  exact ⟨sz,count,by omega⟩

end WAVLTree
