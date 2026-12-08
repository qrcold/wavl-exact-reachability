import WAVLTree.StrictReplayEndpointRecurrence
import WAVLTree.MarkedReplayFrontier

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

theorem markedReplayFrontier_nonnegative (t : Tree) (n : Nat) (b : ℝ) (f : Tree→ℝ→ℝ)
    (positive : ∀ u x,0≤f u x) : 0≤markedReplayFrontier t n b f := by
  have compare := markedReplayFrontier_monotone t n b (fun _ _ => 0) f positive
  simpa only [markedReplayFrontier_constant,zero_mul] using compare

theorem strictReplayEndpointMass_sum_mono {C D : StrictReplayCounts}
    (one : D.one≤C.one) (two : D.two≤C.two) (cover : D.cover≤C.cover)
    (t : Tree) (n : Nat) (b A y : ℝ) (W : Nat) :
    (∑ F∈D.below,strictReplayEndpointMass t n F b A y W)≤
      ∑ F∈C.below,strictReplayEndpointMass t n F b A y W := by
  apply sum_le_sum_of_subset_of_nonneg (StrictReplayCounts.below_mono one two cover)
  intro F member absent
  exact strictReplayEndpointMass_nonnegative t n F b A y W

/-- Cut the actual original tree after a fixed number of balanced transitions.
The suffix retains its actual subtree and credit. Only the prefix barrier and
the exact number of already consumed strict edges are relaxed. -/
theorem strictReplayEndpointMass_midpoint (t : Tree) (a d : Nat) (dp : 0<d)
    (C : StrictReplayCounts) (b A y : ℝ) (W : Nat) :
    strictReplayEndpointMass t (a+d) C b A y W≤
      markedReplayFrontier t a b (fun u x =>
        ∑ D∈C.below,strictReplayEndpointMass u d D x A y W) := by
  induction t generalizing a C b with
  | nil =>
    rw [strictReplayEndpointMass_nil]
    exact markedReplayFrontier_nonnegative _ _ _ _ (fun u x =>
      sum_nonneg (fun D hD => strictReplayEndpointMass_nonnegative u d D x A y W))
  | node key rank l r il ir =>
    cases a with
    | zero =>
      simp only [zero_add,markedReplayFrontier]
      exact single_le_sum (fun D hD => strictReplayEndpointMass_nonnegative (.node key rank l r) d D b A y W)
        (StrictReplayCounts.self_mem_below C)
    | succ a =>
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      have qp := markedReplayWeights_positive key rank l r
      have positive (u : Tree) (x : ℝ) :
          0≤∑ D∈C.below,strictReplayEndpointMass u d D x A y W :=
        sum_nonneg (fun D hD => strictReplayEndpointMass_nonnegative u d D x A y W)
      by_cases bp : 0≤b+A
      · have count : a+1+d=(a+d)+1 := by omega
        by_cases balanced : replayBalanced rank l r
        · rw [count,strictReplayEndpointMass_balanced_succ key rank l r balanced _ _ _ _ _ _ bp]
          rw [markedReplayFrontier]
          have edges := actualReplayEdges_balanced (key:=key) balanced
          have weights := markedReplayWeights_balanced (key:=key) balanced
          have next : markedReplayNext rank l r a=a := by simp [markedReplayNext,balanced]
          rw [weights,edges,next]
          have left := il a C (b+criticalTheta)
          have right := ir a C (b+criticalTheta-1)
          have credit : b+ReplayEdgeKind.plainOne.credit=b+criticalTheta-1 := by
            simp only [ReplayEdgeKind.credit]
            ring
          rw [credit]
          exact add_le_add (mul_le_mul_of_nonneg_left left (by linarith [criticalTheta_bounds.2]))
            (mul_le_mul_of_nonneg_left right (by linarith [criticalTheta_bounds.1]))
        · rw [count,strictReplayEndpointMass_strict_succ key rank l r balanced _ _ _ _ _ _ bp]
          rw [markedReplayFrontier]
          have next : markedReplayNext rank l r a=a+1 := by simp [markedReplayNext,balanced]
          rw [next]
          have suffix (u : Tree) (ih : ∀ a C b,strictReplayEndpointMass u (a+d) C b A y W≤
              markedReplayFrontier u a b (fun v x => ∑ D∈C.below,strictReplayEndpointMass v d D x A y W))
              (edge : ReplayEdgeKind) :
              (C.consume edge).elim 0 (fun D => strictReplayEndpointMass u ((a+d)+1) D (b+edge.credit) A y W)≤
                markedReplayFrontier u (a+1) (b+edge.credit)
                  (fun v x => ∑ D∈C.below,strictReplayEndpointMass v d D x A y W) := by
            cases consumed : C.consume edge with
            | none =>
              exact markedReplayFrontier_nonnegative _ _ _ _ positive
            | some D =>
              have components := StrictReplayCounts.consume_components consumed
              have localBound := ih (a+1) D (b+edge.credit)
              have compare := markedReplayFrontier_monotone u (a+1) (b+edge.credit)
                (fun v x => ∑ F∈D.below,strictReplayEndpointMass v d F x A y W)
                (fun v x => ∑ F∈C.below,strictReplayEndpointMass v d F x A y W)
                (fun v x => strictReplayEndpointMass_sum_mono components.1 components.2.1 components.2.2 v d x A y W)
              simpa only [Option.elim_some,show a+1+d=a+d+1 by omega] using localBound.trans compare
          exact add_le_add (mul_le_mul_of_nonneg_left (suffix l il e.1) qp.1.le)
            (mul_le_mul_of_nonneg_left (suffix r ir e.2) qp.2.le)
      · rw [strictReplayEndpointMass_negative _ _ _ _ _ _ _ (by linarith)]
        exact markedReplayFrontier_nonnegative _ _ _ _ positive

end
end WAVLTree
