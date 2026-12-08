import WAVLTree.FullRun
import WAVLTree.GoldenDistanceComplexity

namespace WAVLTree.Full

theorem embed_insert {before key after ev} (old : NoRotationInsert before key after ev) : Insert before key after := by
  induction old with
  | raw key => exact .raw key
  | leftStop hk child guard ih => exact .left hk ih (.stop guard)
  | leftPromote hk child guard ih => exact .left hk ih (.promote guard)
  | rightStop hk child guard ih => exact .right hk ih (.stop guard)
  | rightPromote hk child guard ih => exact .right hk ih (.promote guard)

theorem delete_double_guard {r l u} (guard : deleteBranch r l u=.doubleDemote) :
    (level l+3=r+1 ∧ level u+1=r+1 ∧ is22 u) ∨
      (level u+3=r+1 ∧ level l+1=r+1 ∧ is22 l) := by
  unfold deleteBranch at guard
  split at guard
  · cases guard
  · split at guard
    · cases guard
    · split at guard
      · cases guard
      · split at guard
        · assumption
        · cases guard

theorem delete_special_guard {r l u} (guard : deleteBranch r l u=.specialLeafDemote) :
    r=1 ∧ l=.nil ∧ u=.nil := by
  unfold deleteBranch at guard
  split at guard
  · assumption
  · split at guard
    · cases guard
    · split at guard
      · cases guard
      · split at guard <;> cases guard

theorem embed_delete {before key after ev} (old : NoRotationDelete before key after ev) : Delete before key after := by
  induction old with
  | raw key => exact .spliceLeft key 0 .nil
  | leftStop hk child guard ih => exact .left hk ih (.stop guard)
  | leftDemote hk child guard ih => exact .left hk ih (.demote guard)
  | leftSpecial hk child guard ih =>
    have h:=delete_special_guard guard
    rcases h.2 with ⟨rfl,rfl⟩
    exact .left hk ih .special
  | @leftDoubleDemote key root sibling r l l' b c ev hk child guard ih =>
    have branch:=delete_double_guard guard
    have forced : level l'=r ∧ level b=r ∧ level c=r := by
      rcases branch with h|h
      · have shape : level b+2=r+2 ∧ level c+2=r+2 :=h.2.2
        have deficient : level l'+3=r+3 :=h.1
        omega
      · have impossible : (r+2)+3=r+3 :=h.1; omega
    exact .left hk ih (.doubleDemote forced.1 forced.2.1 forced.2.2)
  | rightStop hk child guard ih => exact .right hk ih (.stop guard)
  | rightDemote hk child guard ih => exact .right hk ih (.demote guard)
  | rightSpecial hk child guard ih =>
    have h:=delete_special_guard guard
    rcases h.2 with ⟨rfl,rfl⟩
    exact .right hk ih .special
  | @rightDoubleDemote key root sibling r u u' b c ev hk child guard ih =>
    have branch:=delete_double_guard guard
    have forced : level u'=r ∧ level b=r ∧ level c=r := by
      rcases branch with h|h
      · have impossible : (r+2)+3=r+3 :=h.1; omega
      · have shape : level b+2=r+2 ∧ level c+2=r+2 :=h.2.2
        have deficient : level u'+3=r+3 :=h.1
        omega
    have repair : DeleteRepair root (r+2) (.node sibling (r+1) b c) u'
        (.node root (r+1) (.node sibling r b c) u') := by
      have reflected : DeleteRepair (-root) (r+2) (mirrorTree u')
          (.node (-sibling) (r+1) (mirrorTree c) (mirrorTree b))
          (.node (-root) (r+1) (mirrorTree u') (.node (-sibling) r (mirrorTree c) (mirrorTree b))) :=
        .doubleDemote (by simpa using forced.1) (by simpa using forced.2.2) (by simpa using forced.2.1)
      simpa [mirrorTree] using reflected.mirror
    exact .right hk ih repair

theorem embed_step {before op after ev} (old : NoRotationStep before op after ev) : Step before op after := by
  cases old with
  | insert update => exact .insert (embed_insert update)
  | delete update => exact .delete (embed_delete update)

theorem embed_run {before ops after ev} (old : ValidNoRotationRun before ops after ev) : Run before ops after := by
  induction old with
  | nil valid => exact .nil valid
  | cons step rest ih => exact .cons step.beforeValid (embed_step step.step) ih

theorem full_reachable {target} (valid : WAVL target) : ∃ ops,Run .nil ops target := by
  obtain ⟨ops,ev,old⟩:=wavl_reachable valid
  exact ⟨ops,embed_run old⟩

theorem full_fibonacci_construction {target} (valid : WAVL target) :
    ∃ ops,Run .nil ops target ∧
      (ops.length:ℝ)≤(8*weightedRankConstant^2)*(size target+1:ℝ)^completionPowerExponent := by
  obtain ⟨ops,ev,old,bound⟩:=Fibonacci.fibonacci_construction_power valid
  exact ⟨ops,embed_run old,bound⟩

end WAVLTree.Full
