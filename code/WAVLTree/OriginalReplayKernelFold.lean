import WAVLTree.MarkedReplayFrontier

namespace WAVLTree
noncomputable section

def ReplayEdgeKind.rankCharge : ReplayEdgeKind→Nat
  | .plainTwo => 2
  | _ => 1
def ReplayEdgeKind.eligibleIncrement : ReplayEdgeKind→Nat
  | .eligibleLeft => 1
  | _ => 0

theorem ReplayEdgeKind.source_charge (e : ReplayEdgeKind) :
    e.source=criticalTilt^e.rankCharge*(1+criticalTilt)^e.eligibleIncrement := by
  cases e <;> norm_num [source,rankCharge,eligibleIncrement] <;> ring

theorem actualReplay_eligible_increments (key : Rat) (rank : Nat) (l r : Tree) :
    (actualReplayEdges key rank l r).1.eligibleIncrement=(if replayBalanced rank l r then 1 else 0) ∧
      (actualReplayEdges key rank l r).2.eligibleIncrement=0 := by
  by_cases balanced : replayBalanced rank l r
  · rw [actualReplayEdges_balanced balanced]
    simp only [ReplayEdgeKind.eligibleIncrement,ite_eq_left balanced,and_self]
  · unfold actualReplayEdges
    split
    · simp [ReplayEdgeKind.eligibleIncrement,balanced]
    · split
      · exact False.elim (balanced ‹level l=rank ∧ level r=rank›)
      · split <;> simp [ReplayEdgeKind.eligibleIncrement,balanced]

theorem actualReplay_rank_charges {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) (c : Nat) :
    ((level l:Int)+(c+if is22 (.node key rank l r) then 1 else 0:Nat)-1)=
        ((rank:Int)+c)-(actualReplayEdges key rank l r).1.rankCharge ∧
      ((level r:Int)+c-1)=((rank:Int)+c)-(actualReplayEdges key rank l r).2.rankCharge := by
  cases ht with
  | node hl hr el er guard =>
    unfold edge at el er
    by_cases cover : is22 (.node key rank l r)
    · have ranks := cover
      simp only [is22] at ranks
      simp only [actualReplayEdges,ite_eq_left cover,ReplayEdgeKind.rankCharge]
      omega
    · by_cases balanced : level l=rank ∧ level r=rank
      · simp only [actualReplayEdges,ite_eq_right cover,ite_eq_left balanced,ReplayEdgeKind.rankCharge]
        omega
      · by_cases left : level l=rank
        · simp only [actualReplayEdges,ite_eq_right cover,ite_eq_right balanced,ite_eq_left left,ReplayEdgeKind.rankCharge]
          omega
        · simp only [actualReplayEdges,ite_eq_right cover,ite_eq_right balanced,ite_eq_right left,ReplayEdgeKind.rankCharge]
          simp only [is22] at cover
          omega

/-- The normalized original-position binomials, recursively on the SAME
real target. The integer index only zero-extends the existing replay kernel. -/
def originalReplayKernelFold : Tree→Nat→Int→ℝ
  | .nil,_,_ => 0
  | .node key rank l r,m,k =>
    let e := actualReplayEdges key rank l r
    replayKernel criticalTilt m k+
      e.1.source*originalReplayKernelFold l (m+e.1.eligibleIncrement) (k-e.1.rankCharge)+
      e.2.source*originalReplayKernelFold r (m+e.2.eligibleIncrement) (k-e.2.rankCharge)

private theorem originalReplay_scale (edge : ReplayEdgeKind) (m : Nat) (k : Int) :
    edge.source*(criticalTilt^(k-(edge.rankCharge: Int))/(1+criticalTilt)^(m+edge.eligibleIncrement))=
      criticalTilt^k/(1+criticalTilt)^m := by
  have sp := criticalTilt_pos.ne'
  have ap : 1+criticalTilt≠0 := by linarith [criticalTilt_pos]
  rw [edge.source_charge,zpow_sub₀ sp,zpow_natCast,pow_add]
  field_simp
  <;> ring

/-- Exact normalization of the old targetLabelParts, including inherited
22 covers and eligible 11 sites. No pointwise source upper bound is used. -/
theorem originalReplayKernelFold_exact {t : Tree} (ht : RankWAVL t) (c m : Nat) :
    originalReplayKernelFold t m ((level t:Int)+c-1)=
      criticalTilt^((level t:Int)+c-1)/(1+criticalTilt)^m*((targetLabelParts t c m).1:ℝ) := by
  induction ht generalizing c m with
  | nil => simp [originalReplayKernelFold,targetLabelParts]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    let e := actualReplayEdges key rank l r
    have charges := actualReplay_rank_charges valid c
    have increments := actualReplay_eligible_increments key rank l r
    have parent : (level (.node key rank l r):Int)+c-1=(rank+c:Nat) := by simp only [level,Nat.cast_add,Nat.cast_one]; omega
    have leftIndex : (rank+c: Int)-(e.1.rankCharge:Int)=
        (level l:Int)+(c+if is22 (.node key rank l r) then 1 else 0:Nat)-1 := charges.1.symm
    have rightIndex : (rank+c: Int)-(e.2.rankCharge:Int)=(level r:Int)+c-1 := charges.2.symm
    rw [originalReplayKernelFold,parent]
    change replayKernel criticalTilt m (rank+c:Nat)+
      e.1.source*originalReplayKernelFold l (m+e.1.eligibleIncrement) ((rank+c:Int)-e.1.rankCharge)+
      e.2.source*originalReplayKernelFold r (m+e.2.eligibleIncrement) ((rank+c:Int)-e.2.rankCharge)=_
    rw [leftIndex,rightIndex,il,ir,replayKernel_nat criticalTilt criticalTilt_pos]
    have leftScale := originalReplay_scale e.1 m (rank+c:Int)
    have rightScale := originalReplay_scale e.2 m (rank+c:Int)
    rw [leftIndex] at leftScale
    rw [rightIndex] at rightScale
    simp only [targetLabelParts,Nat.cast_add]
    have lInc : e.1.eligibleIncrement=(if level l=rank ∧ level r=rank then 1 else 0) := increments.1
    have rInc : e.2.eligibleIncrement=0 := increments.2
    simp only [lInc,rInc,Nat.add_zero,Nat.cast_add] at leftScale rightScale ⊢
    have kernelPower : criticalTilt^(rank+c:Nat)=criticalTilt^((rank+c:Nat):Int) := (zpow_natCast _ _).symm
    push_cast at kernelPower
    rw [kernelPower]
    linear_combination
      ((targetLabelParts l (c+if is22 (.node key rank l r) then 1 else 0)
        (m+if level l=rank ∧ level r=rank then 1 else 0)).1:ℝ)*leftScale+
      ((targetLabelParts r c m).1:ℝ)*rightScale

end
end WAVLTree
