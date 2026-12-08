import WAVLTree.ReplayLedgerWordIdentity

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

theorem replayLedger_finset_interchange {α β : Type} (ledger : List α) (S : Finset β) (f : α→β→ℝ) :
    (∑ b∈S,(ledger.map (fun a => f a b)).sum)=
      (ledger.map (fun a => ∑ b∈S,f a b)).sum := by
  induction ledger with
  | nil => simp
  | cons v tail ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

def replayLedgerEndpointMass (ledger : List ReplaySourceData) (n : Nat) (C : StrictReplayCounts)
    (b A y : ℝ) (W : Nat) : ℝ :=
  (ledger.map (fun v =>
    if v.word.length=n ∧ v.counts=C ∧ 0≤b+A+v.lowCredit ∧
      y≤b+v.endCredit ∧ b+v.endCredit≤y+W then v.mass else 0)).sum

theorem replaySourceLedger_endpoint_identity (t : Tree) (n : Nat) (C : StrictReplayCounts)
    (b A y : ℝ) (W : Nat) :
    replayLedgerEndpointMass (replaySourceLedger t) n C b A y W=
      strictReplayEndpointMass t n C b A y W := by
  have expand (w : List Bool) :
      strictReplayWordMass t w C b A*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
          b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)=
      ((replaySourceLedger t).map (fun v =>
        (if v.word=w ∧ v.counts=C ∧ 0≤b+A+v.lowCredit then v.mass else 0)*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
          b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0))).sum := by
    rw [←replaySourceLedger_word_identity]
    exact (List.sum_map_mul_right _ _ _).symm
  unfold strictReplayEndpointMass
  simp_rw [expand]
  rw [replayLedger_finset_interchange]
  unfold replayLedgerEndpointMass
  congr 1
  apply List.map_congr_left
  intro v member
  have each (w : List Bool) :
      (if v.word=w ∧ v.counts=C ∧ 0≤b+A+v.lowCredit then v.mass else 0)*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
          b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)=
      if v.word=w then
        (if v.counts=C ∧ 0≤b+A+v.lowCredit ∧ y≤b+v.endCredit ∧ b+v.endCredit≤y+W then v.mass else 0)
      else 0 := by
    by_cases word : v.word=w
    · rw [ite_eq_left word]
      by_cases counts : v.counts=C
      · simp only [←word,←counts,true_and,and_true,ReplaySourceData.endCredit,add_assoc,ite_true]
        by_cases barrier : 0≤b+(A+v.lowCredit)
        <;> by_cases finish : y≤b+(centeredWordBalance criticalTheta v.word+v.counts.credit) ∧
          b+(centeredWordBalance criticalTheta v.word+v.counts.credit)≤y+W
        <;> simp only [barrier,finish,true_and,false_and,ite_true,ite_false,mul_one,mul_zero,zero_mul]
      · simp only [counts,and_false,false_and,ite_false,zero_mul]
    · simp only [word,false_and,ite_false,zero_mul]
  simp_rw [each]
  simp only [sum_ite_eq,sum_ite_eq',centeredWordUniverse_mem]
  by_cases length : v.word.length=n
  · simp only [length,ite_true,true_and]
  · simp only [length,ite_false,false_and]

theorem replaySourceLedger_low_endpoint (t : Tree) : ∀ v∈replaySourceLedger t,v.lowCredit≤v.endCredit := by
  induction t with
  | nil => simp [replaySourceLedger]
  | node key rank l r il ir =>
    intro v member
    simp only [replaySourceLedger,List.mem_cons,List.mem_append,List.mem_map] at member
    rcases member with rfl | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · norm_num [ReplaySourceData.root,ReplaySourceData.endCredit,centeredWordBalance,
        StrictReplayCounts.credit,StrictReplayCounts.zero]
    · rw [ReplaySourceData.prepend_endCredit]
      exact (min_le_right _ _).trans (add_le_add le_rfl (il u hu))
    · rw [ReplaySourceData.prepend_endCredit]
      exact (min_le_right _ _).trans (add_le_add le_rfl (ir u hu))

end
end WAVLTree
