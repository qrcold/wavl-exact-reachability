import WAVLTree.StrictReplayEndpointMass

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

theorem strictReplayEndpointMass_nil (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) :
    strictReplayEndpointMass .nil n C b A y W=0 := by
  simp [strictReplayEndpointMass,strictReplayWordMass]

theorem strictReplayEndpointMass_negative (t : Tree) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat)
    (negative : b+A<0) : strictReplayEndpointMass t n C b A y W=0 := by
  simp only [strictReplayEndpointMass,strictReplayWordMass_negative _ _ _ _ _ negative,zero_mul,sum_const_zero]

theorem strictReplayEndpointMass_balanced_succ (key : Rat) (rank : Nat) (l r : Tree)
    (balanced : replayBalanced rank l r) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) (bp : 0≤b+A) :
    strictReplayEndpointMass (.node key rank l r) (n+1) C b A y W=
      (1-criticalTheta)*strictReplayEndpointMass l n C (b+criticalTheta) A y W+
        criticalTheta*strictReplayEndpointMass r n C (b+criticalTheta-1) A y W := by
  have negative : ¬b+A<0 := not_lt.mpr bp
  have edges := actualReplayEdges_balanced (key:=key) balanced
  have weights := markedReplayWeights_balanced (key:=key) balanced
  have falseMass (w : List Bool) : strictReplayWordMass (.node key rank l r) (false::w) C b A=
      (1-criticalTheta)*strictReplayWordMass l w C (b+criticalTheta) A := by
    rw [strictReplayWordMass,ite_eq_right negative,ite_eq_left balanced]
    change (markedReplayWeights key rank l r).1*strictReplayWordMass l w C
      (b+(actualReplayEdges key rank l r).1.credit) A=_
    rw [weights,edges]
    rfl
  have trueMass (w : List Bool) : strictReplayWordMass (.node key rank l r) (true::w) C b A=
      criticalTheta*strictReplayWordMass r w C (b+criticalTheta-1) A := by
    rw [strictReplayWordMass,ite_eq_right negative,ite_eq_left balanced]
    change (markedReplayWeights key rank l r).2*strictReplayWordMass r w C
      (b+(actualReplayEdges key rank l r).2.credit) A=_
    rw [weights,edges]
    congr 2
    simp only [ReplayEdgeKind.credit]
    ring
  unfold strictReplayEndpointMass
  rw [centeredWordUniverse,sum_union (ballotPrefixes_disjoint _ _),
    sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
    sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2)]
  have fs (w : List Bool) :
      strictReplayWordMass (.node key rank l r) (false::w) C b A*
        (if y≤b+centeredWordBalance criticalTheta (false::w)+C.credit ∧
          b+centeredWordBalance criticalTheta (false::w)+C.credit≤y+W then 1 else 0)=
      (1-criticalTheta)*(strictReplayWordMass l w C (b+criticalTheta) A*
        (if y≤b+criticalTheta+centeredWordBalance criticalTheta w+C.credit ∧
          b+criticalTheta+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)) := by
    rw [falseMass]
    have balance : centeredWordBalance criticalTheta (false::w)=criticalTheta+centeredWordBalance criticalTheta w := by
      simp [centeredWordBalance]
    rw [balance,show b+(criticalTheta+centeredWordBalance criticalTheta w)+C.credit=
      b+criticalTheta+centeredWordBalance criticalTheta w+C.credit by ring]
    ring
  have ts (w : List Bool) :
      strictReplayWordMass (.node key rank l r) (true::w) C b A*
        (if y≤b+centeredWordBalance criticalTheta (true::w)+C.credit ∧
          b+centeredWordBalance criticalTheta (true::w)+C.credit≤y+W then 1 else 0)=
      criticalTheta*(strictReplayWordMass r w C (b+criticalTheta-1) A*
        (if y≤b+criticalTheta-1+centeredWordBalance criticalTheta w+C.credit ∧
          b+criticalTheta-1+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)) := by
    rw [trueMass]
    have balance : centeredWordBalance criticalTheta (true::w)=criticalTheta-1+centeredWordBalance criticalTheta w := by
      simp [centeredWordBalance]
    rw [balance,show b+(criticalTheta-1+centeredWordBalance criticalTheta w)+C.credit=
      b+criticalTheta-1+centeredWordBalance criticalTheta w+C.credit by ring]
    ring
  simp_rw [fs,ts]
  rw [←mul_sum,←mul_sum]

private theorem strictReplay_consume_endpoint_sum (t : Tree) (edge : ReplayEdgeKind) (n : Nat)
    (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) :
    (∑ w∈centeredWordUniverse n,
      (C.consume edge).elim 0 (fun D => strictReplayWordMass t w D (b+edge.credit) A)*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
          b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0))=
      (C.consume edge).elim 0 (fun D => strictReplayEndpointMass t n D (b+edge.credit) A y W) := by
  cases consumed : C.consume edge with
  | none => simp
  | some D =>
    have credit := StrictReplayCounts.consume_credit consumed
    change (∑ w∈centeredWordUniverse n,strictReplayWordMass t w D (b+edge.credit) A*
      (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧
        b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0))=_
    unfold strictReplayEndpointMass
    apply sum_congr rfl
    intro w hw
    rw [credit,show b+centeredWordBalance criticalTheta w+(edge.credit+D.credit)=
      b+edge.credit+centeredWordBalance criticalTheta w+D.credit by ring]

theorem strictReplayEndpointMass_strict_succ (key : Rat) (rank : Nat) (l r : Tree)
    (strict : ¬replayBalanced rank l r) (n : Nat) (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) (bp : 0≤b+A) :
    let e := actualReplayEdges key rank l r
    let q := markedReplayWeights key rank l r
    strictReplayEndpointMass (.node key rank l r) (n+1) C b A y W=
      q.1*(C.consume e.1).elim 0 (fun D => strictReplayEndpointMass l (n+1) D (b+e.1.credit) A y W)+
      q.2*(C.consume e.2).elim 0 (fun D => strictReplayEndpointMass r (n+1) D (b+e.2.credit) A y W) := by
  let e := actualReplayEdges key rank l r
  let q := markedReplayWeights key rank l r
  have negative : ¬b+A<0 := not_lt.mpr bp
  unfold strictReplayEndpointMass
  have each (w : List Bool) (hw : w∈centeredWordUniverse (n+1)) :
      strictReplayWordMass (.node key rank l r) w C b A*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧ b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)=
      q.1*((C.consume e.1).elim 0 (fun D => strictReplayWordMass l w D (b+e.1.credit) A)*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧ b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0))+
      q.2*((C.consume e.2).elim 0 (fun D => strictReplayWordMass r w D (b+e.2.credit) A)*
        (if y≤b+centeredWordBalance criticalTheta w+C.credit ∧ b+centeredWordBalance criticalTheta w+C.credit≤y+W then 1 else 0)) := by
    have len := (centeredWordUniverse_mem (n+1) w).mp hw
    have nonempty : w≠[] := by intro empty; rw [empty] at len; simp at len
    have noRoot : ¬(w=[] ∧ C=StrictReplayCounts.zero) := fun h => nonempty h.1
    rw [strictReplayWordMass,ite_eq_right negative,ite_eq_right strict,ite_eq_right noRoot,zero_add]
    ring
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum,←mul_sum]
  rw [strictReplay_consume_endpoint_sum,strictReplay_consume_endpoint_sum]
  rfl

end
end WAVLTree
