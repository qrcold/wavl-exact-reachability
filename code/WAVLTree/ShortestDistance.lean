import WAVLTree.OperationAccounting
import WAVLTree.Reachability
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.SplitIfs

namespace WAVLTree

attribute [local instance] Classical.propDecidable

private theorem rank_children {k r l u} (h : RankWAVL (.node k r l u)) :
    RankWAVL l ∧ RankWAVL u ∧ edge (r+1) l ∧ edge (r+1) u := by
  cases h with
  | node hl hr el er _ => exact ⟨hl,hr,el,er⟩

theorem NoRotationInsert.level_growth {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationInsert before key after ev) :
    level before ≤ level after ∧ level after ≤ level before+1 := by
  cases h <;> simp only [level] <;> omega

private theorem count22_node_left_mono {k r l l' u}
    (hc : count22 l' ≤ count22 l) (hm : level l ≤ level l')
    (he : edge (r+1) l) :
    count22 (.node k r l' u) ≤ count22 (.node k r l u) := by
  simp only [count22]
  unfold edge at he
  split_ifs <;> omega

private theorem count22_node_right_mono {k r l u u'}
    (hc : count22 u' ≤ count22 u) (hm : level u ≤ level u')
    (he : edge (r+1) u) :
    count22 (.node k r l u') ≤ count22 (.node k r l u) := by
  simp only [count22]
  unfold edge at he
  split_ifs <;> omega

private theorem count22_node_not22 {k r l u} (hn : ¬is22 (.node k r l u)) :
    count22 (.node k r l u)=count22 l+count22 u := by
  change ¬(level l+2=r+1 ∧ level u+2=r+1) at hn
  simp only [count22,ite_eq_right hn,Nat.zero_add]

/-- A legal insertion can consume existing (2,2) nodes but cannot create one. -/
theorem NoRotationInsert.count22_le {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationInsert before key after ev) (hb : RankWAVL before) :
    count22 after ≤ count22 before := by
  induction h with
  | raw key => simp [count22,level]
  | @leftStop key root rank l l' t ev hk hchild hbranch ih =>
    exact count22_node_left_mono (ih (rank_children hb).1) hchild.level_growth.1 (rank_children hb).2.2.1
  | @rightStop key root rank l t t' ev hk hchild hbranch ih =>
    exact count22_node_right_mono (ih (rank_children hb).2.1) hchild.level_growth.1 (rank_children hb).2.2.2
  | leftPromote hk hchild hbranch ih =>
    have hc := ih (rank_children hb).1
    have hg := insertBranch_promote_guard hbranch
    have he := (rank_children hb).2.2.2
    unfold edge at he
    simp only [count22]
    split_ifs <;> omega
  | rightPromote hk hchild hbranch ih =>
    have hc := ih (rank_children hb).2.1
    have hg := insertBranch_promote_guard hbranch
    have he := (rank_children hb).2.2.1
    unfold edge at he
    simp only [count22]
    split_ifs <;> omega

theorem NoRotationDelete.level_drop {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationDelete before key after ev) :
    level after ≤ level before ∧ level before ≤ level after+1 := by
  cases h <;> simp only [level] <;> omega

private theorem delete_demote_guard {rank l u}
    (h : deleteBranch rank l u = .demote) :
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

private theorem delete_double_guard {rank l u}
    (h : deleteBranch rank l u = .doubleDemote) :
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

/-- Joint invariant: creation is possible only when the subtree root does not fall. -/
theorem NoRotationDelete.count22_growth {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationDelete before key after ev) (hb : RankWAVL before) :
    count22 after ≤ count22 before+1 ∧
      (level after < level before → count22 after ≤ count22 before) := by
  induction h with
  | raw key => simp [count22,level]
  | @leftStop key root rank l l' t ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).1
    have hd := hchild.level_drop
    constructor
    · by_cases eq : level l' = level l
      · simp only [count22]
        split_ifs <;> omega
      · have strong := hc.2 (show level l' < level l by omega)
        simp only [count22]
        split_ifs <;> omega
    · simp only [level]; omega
  | @rightStop key root rank l t t' ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).2.1
    have hd := hchild.level_drop
    constructor
    · by_cases eq : level t' = level t
      · simp only [count22]
        split_ifs <;> omega
      · have strong := hc.2 (show level t' < level t by omega)
        simp only [count22]
        split_ifs <;> omega
    · simp only [level]; omega
  | @leftDemote key root rank l l' t ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).1
    have hd := hchild.level_drop
    have he := (rank_children hb).2.2.1
    have hf := (rank_children hb).2.2.2
    have hg := delete_demote_guard hbranch
    unfold edge at he hf
    have drop : level l' < level l := by omega
    have strong := hc.2 drop
    simp only [count22]
    split_ifs <;> omega
  | @rightDemote key root rank l t t' ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).2.1
    have hd := hchild.level_drop
    have he := (rank_children hb).2.2.2
    have hf := (rank_children hb).2.2.1
    have hg := delete_demote_guard hbranch
    unfold edge at he hf
    have drop : level t' < level t := by omega
    have strong := hc.2 drop
    simp only [count22]
    split_ifs <;> omega
  | leftSpecial hk hchild hbranch ih =>
    unfold deleteBranch at hbranch
    split at hbranch
    · rename_i special
      obtain ⟨_,rfl,rfl⟩ := special
      simp [count22,level]
    · split at hbranch <;> try contradiction
  | rightSpecial hk hchild hbranch ih =>
    unfold deleteBranch at hbranch
    split at hbranch
    · rename_i special
      obtain ⟨_,rfl,rfl⟩ := special
      simp [count22,level]
    · split at hbranch <;> try contradiction
  | @leftDoubleDemote key root sibling r l l' sl sr ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).1
    have hd := hchild.level_drop
    have he := (rank_children hb).2.2.1
    have hg := delete_double_guard hbranch
    have sibling22 : is22 (.node sibling (r+1) sl sr) := by
      simp only [level] at hg
      rcases hg with hg | hg
      · exact hg.2.2
      · omega
    simp only [is22] at sibling22
    have sn : ¬(level sl+2=r+1 ∧ level sr+2=r+1) := by omega
    have sc : count22 (.node sibling r sl sr)+1=count22 (.node sibling (r+1) sl sr) := by
      simp only [count22,ite_eq_right sn,ite_eq_left sibling22]
      omega
    have oldNo : ¬is22 (.node root (r+2) l (.node sibling (r+1) sl sr)) := by
      simp only [is22,level]; omega
    have newNo : ¬is22 (.node root (r+1) l' (.node sibling r sl sr)) := by
      simp only [is22,level]; omega
    have bound : count22 (.node root (r+1) l' (.node sibling r sl sr)) ≤
        count22 (.node root (r+2) l (.node sibling (r+1) sl sr)) := by
      rw [count22_node_not22 oldNo,count22_node_not22 newNo]
      omega
    exact ⟨by omega,fun _ => bound⟩
  | @rightDoubleDemote key root sibling r t t' sl sr ev hk hchild hbranch ih =>
    have hc := ih (rank_children hb).2.1
    have hd := hchild.level_drop
    have he := (rank_children hb).2.2.2
    have hg := delete_double_guard hbranch
    have sibling22 : is22 (.node sibling (r+1) sl sr) := by
      simp only [level] at hg
      rcases hg with hg | hg
      · omega
      · exact hg.2.2
    simp only [is22] at sibling22
    have sn : ¬(level sl+2=r+1 ∧ level sr+2=r+1) := by omega
    have sc : count22 (.node sibling r sl sr)+1=count22 (.node sibling (r+1) sl sr) := by
      simp only [count22,ite_eq_right sn,ite_eq_left sibling22]
      omega
    have oldNo : ¬is22 (.node root (r+2) (.node sibling (r+1) sl sr) t) := by
      simp only [is22,level]; omega
    have newNo : ¬is22 (.node root (r+1) (.node sibling r sl sr) t') := by
      simp only [is22,level]; omega
    have bound : count22 (.node root (r+1) (.node sibling r sl sr) t') ≤
        count22 (.node root (r+2) (.node sibling (r+1) sl sr) t) := by
      rw [count22_node_not22 oldNo,count22_node_not22 newNo]
      omega
    exact ⟨by omega,fun _ => bound⟩

theorem ValidNoRotationRun.count22_le_deletions {start target : Tree}
    {ops : List Operation} {ev : List Event} (h : ValidNoRotationRun start ops target ev) :
    count22 target ≤ count22 start+deleteCount ops := by
  induction h with
  | nil ht => simp [deleteCount]
  | @cons before middle after op ops ev more hs hr ih =>
    cases hs.step with
    | insert hi =>
      have step := hi.count22_le hs.beforeValid.1
      simp only [deleteCount]
      omega
    | delete hd =>
      have step := (hd.count22_growth hs.beforeValid.1).1
      simp only [deleteCount]
      omega

theorem run_deleteCount_ge_count22 {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : count22 target ≤ deleteCount ops := by
  simpa only [count22,Nat.zero_add] using h.count22_le_deletions

theorem run_length_ge_size_add_twice_count22 {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    size target+2*count22 target ≤ ops.length := by
  have lower := run_deleteCount_ge_count22 h
  have balance := h.target_count_certificate.length_balance
  omega

theorem run_without_deletions_avl {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) (hd : deleteCount ops=0) : AVL target := by
  have count := run_deleteCount_ge_count22 h
  have hz : count22 target=0 := by omega
  obtain ⟨states,hs⟩ := h.toStates
  exact avl_iff_wavl_no22.mpr ⟨hs.finish_valid,(count22_eq_zero_iff_no22 target).mp hz⟩

private theorem run_length_exists {target : Tree} (ht : WAVL target) :
    ∃ n : Nat, ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧ ops.length=n := by
  obtain ⟨ops,ev,hr⟩ := wavl_reachable ht
  exact ⟨ops.length,ops,ev,hr,rfl⟩

/-- Minimum over the unchanged real update relation. Values on invalid trees are zero. -/
noncomputable def shortestDistance (target : Tree) : Nat :=
  if ht : WAVL target then Nat.find (run_length_exists ht) else 0

theorem shortestDistance_attained {target : Tree} (ht : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧ ops.length=shortestDistance target := by
  classical
  simpa only [shortestDistance,dite_eq_left ht] using Nat.find_spec (run_length_exists ht)

theorem shortestDistance_le_run {target : Tree} (ht : WAVL target)
    {ops : List Operation} {ev : List Event} (h : ValidNoRotationRun .nil ops target ev) :
    shortestDistance target ≤ ops.length := by
  classical
  simp only [shortestDistance,dite_eq_left ht]
  exact Nat.find_min' (run_length_exists ht) ⟨ops,ev,h,rfl⟩

theorem shortestDistance_ge_of_forall_runs {target : Tree} (ht : WAVL target) {lower : Nat}
    (h : ∀ ops ev, ValidNoRotationRun .nil ops target ev → lower ≤ ops.length) :
    lower ≤ shortestDistance target := by
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained ht
  rw [←he]
  exact h ops ev hr

theorem shortestDistance_minimum {target : Tree} (ht : WAVL target) :
    (∃ ops ev, ValidNoRotationRun .nil ops target ev ∧ ops.length=shortestDistance target) ∧
      ∀ ops ev, ValidNoRotationRun .nil ops target ev → shortestDistance target ≤ ops.length :=
  ⟨shortestDistance_attained ht,fun _ _ hr => shortestDistance_le_run ht hr⟩

theorem shortestDistance_lower {target : Tree} (ht : WAVL target) :
    size target+2*count22 target ≤ shortestDistance target := by
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained ht
  rw [←he]
  exact run_length_ge_size_add_twice_count22 hr

theorem shortestDistance_eq_size_iff_avl {target : Tree} (ht : WAVL target) :
    shortestDistance target=size target ↔ AVL target := by
  constructor
  · intro equality
    have lower := shortestDistance_lower ht
    have hz : count22 target=0 := by omega
    exact avl_iff_wavl_no22.mpr ⟨ht,(count22_eq_zero_iff_no22 target).mp hz⟩
  · intro ha
    obtain ⟨inserted,ev,order,hr,keys⟩ := avl_reachable ha
    have balance := hr.target_count_certificate.length_balance
    have noDelete := deleteCount_map_insert inserted
    have upper := shortestDistance_le_run ht hr
    have lower := shortestDistance_lower ht
    omega

end WAVLTree


