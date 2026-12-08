import WAVLTree.GlobalReplayTail

namespace WAVLTree
noncomputable section

theorem globalReplaySourceTail_monotone {t : Tree} (ht : RankWAVL t) (d : Nat) :
    globalReplaySourceTail t (d+1)≤globalReplaySourceTail t d := by
  induction ht generalizing d with
  | nil => cases d <;> simp [globalReplaySourceTail,originalWalkAt]
  | @node key rank l r hl hr el er guard il ir =>
    let e := actualReplayEdges key rank l r
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    cases d with
    | zero =>
      rw [globalReplaySourceTail,globalReplaySourceTail,originalWalkAt_actual_edges key rank l r valid]
      split
      · simp only [globalReplaySourceTail]
        change e.1.source*originalWalkAt criticalTilt l+e.2.source*originalWalkAt criticalTilt r≤
          1+e.1.source*originalWalkAt criticalTilt l+e.2.source*originalWalkAt criticalTilt r
        linarith
      · have left := mul_le_mul_of_nonneg_left (il 0) e.1.source_positive.le
        have right := mul_le_mul_of_nonneg_left (ir 0) e.2.source_positive.le
        simp only [globalReplaySourceTail] at left right
        nlinarith only [left,right]
    | succ d =>
      rw [globalReplaySourceTail,globalReplaySourceTail]
      split
      · exact add_le_add (mul_le_mul_of_nonneg_left (il d) e.1.source_positive.le)
          (mul_le_mul_of_nonneg_left (ir d) e.2.source_positive.le)
      · exact add_le_add (mul_le_mul_of_nonneg_left (il (d+1)) e.1.source_positive.le)
          (mul_le_mul_of_nonneg_left (ir (d+1)) e.2.source_positive.le)

theorem globalReplaySourceTail_step (key : Rat) (rank : Nat) (l r : Tree) (d : Nat) (dp : 0<d) :
    globalReplaySourceTail (.node key rank l r) d=
      if replayBalanced rank l r then
        (actualReplayEdges key rank l r).1.source*globalReplaySourceTail l (d-1)+
          (actualReplayEdges key rank l r).2.source*globalReplaySourceTail r (d-1)
      else (actualReplayEdges key rank l r).1.source*globalReplaySourceTail l d+
        (actualReplayEdges key rank l r).2.source*globalReplaySourceTail r d := by
  cases d with
  | zero => omega
  | succ d => simp only [globalReplaySourceTail,Nat.add_sub_cancel]

theorem actualReplayEdges_plain_source {key : Rat} {rank : Nat} {l r : Tree}
    (ht : RankWAVL (.node key rank l r)) (no22 : ¬is22 (.node key rank l r))
    (no11 : ¬replayBalanced rank l r) :
    (actualReplayEdges key rank l r).1.source=criticalTilt^(rank+1-level l) ∧
      (actualReplayEdges key rank l r).2.source=criticalTilt^(rank+1-level r) := by
  cases ht with
  | node hl hr el er guard =>
    change ¬(level l=rank ∧ level r=rank) at no11
    by_cases left : level l=rank
    · have right : level r+2=rank+1 := by unfold edge at er; omega
      have rightNe : level r≠rank := by omega
      have ld : rank+1-level l=1 := by omega
      have rd : rank+1-level r=2 := by omega
      simp [actualReplayEdges,no22,no11,left,rightNe,ReplayEdgeKind.source,ld,rd]
    · have ld : rank+1-level l=2 := by unfold edge at el; omega
      have right : level r=rank := by
        by_contra bad
        have h : is22 (.node key rank l r) := by unfold is22 edge at *; constructor <;> omega
        contradiction
      have rd : rank+1-level r=1 := by omega
      simp [actualReplayEdges,no22,no11,left,ReplayEdgeKind.source,ld,rd]

/-- The same exact original-position deletion labels, with all large-binomial
terms confined to paths with at least B genuine (1,1) transitions. -/
theorem target_original_parts_tail {t : Tree} (ht : RankWAVL t) (B c m : Nat) (hc : 1≤c) :
    ((targetLabelParts t c m).1:ℝ)≤(2:ℝ)^B*(size t:ℝ)+
      (16/(B.sqrt+1:ℝ))*(criticalTilt⁻¹)^(level t+c-1)*(1+criticalTilt)^m*
        globalReplaySourceTail t (B-m) := by
  have sp := criticalTilt_pos
  let A : ℝ := (2:ℝ)^B
  let eps : ℝ := 16/(B.sqrt+1:ℝ)
  have ep : 0≤eps := by dsimp [eps]; positivity
  induction ht generalizing c m with
  | nil =>
    have zero : globalReplaySourceTail .nil (B-m)=0 := by
      cases B-m <;> simp [globalReplaySourceTail,originalWalkAt]
    simp [targetLabelParts,size,zero]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    by_cases large : B≤m
    · have bound := target_original_parts_small_factor sp (critical_choose_sqrt_cutoff B) valid c m hc
      simpa only [Nat.sub_eq_zero_of_le large,globalReplaySourceTail] using bound
    · have small : m<B := lt_of_not_ge large
      have source : (m.choose (rank+c):ℝ)≤A := by
        have h := (Nat.choose_le_two_pow m (rank+c)).trans (Nat.pow_le_pow_right (by decide : 0<2) small.le)
        dsimp [A]
        exact_mod_cast h
      have right := ir c m hc
      have ne : level (.node key rank l r)+c-1=rank+c := by rw [show level (.node key rank l r)=rank+1 from rfl]; omega
      rw [ne]
      have dp : 0<B-m := by omega
      by_cases h22 : is22 (.node key rank l r)
      · have ll := h22.1
        have rr := h22.2
        have no11 : ¬replayBalanced rank l r := by unfold replayBalanced; omega
        have left := il (c+1) m (by omega)
        have ls := inverse_power_factor sp (level l+(c+1)-1) (rank+c) 1 m (by omega)
        have rs := inverse_power_factor sp (level r+c-1) (rank+c) 2 m (by omega)
        have lsε := congrArg (fun x : ℝ => eps*x) ls
        have rsε := congrArg (fun x : ℝ => eps*x) rs
        simp only [←mul_assoc] at lsε rsε
        change ((targetLabelParts l (c+1) m).1:ℝ)≤A*(size l:ℝ)+eps*(criticalTilt⁻¹)^(level l+(c+1)-1)*(1+criticalTilt)^m*globalReplaySourceTail l (B-m) at left
        change ((targetLabelParts r c m).1:ℝ)≤A*(size r:ℝ)+eps*(criticalTilt⁻¹)^(level r+c-1)*(1+criticalTilt)^m*globalReplaySourceTail r (B-m) at right
        rw [lsε] at left
        rw [rsε] at right
        simp only [targetLabelParts,ite_eq_left h22,ite_eq_right (show ¬(level l=rank ∧ level r=rank) from no11),
          Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
        rw [globalReplaySourceTail_step key rank l r (B-m) dp,ite_eq_right no11]
        simp only [actualReplayEdges,ite_eq_left h22,ReplayEdgeKind.source,pow_one] at *
        change _≤A*((size l:ℝ)+(size r:ℝ)+1)+eps*(criticalTilt⁻¹)^(rank+c)*(1+criticalTilt)^m*
          (criticalTilt*globalReplaySourceTail l (B-m)+criticalTilt^2*globalReplaySourceTail r (B-m))
        nlinarith only [left,right,source]
      · by_cases h11 : replayBalanced rank l r
        · have levels : level l=rank ∧ level r=rank := h11
          have left := il c (m+1) hc
          have ls := inverse_power_factor sp (level l+c-1) (rank+c) 1 m (by omega)
          have rs := inverse_power_factor sp (level r+c-1) (rank+c) 1 m (by omega)
          have difference : B-m-1=B-(m+1) := by omega
          have next : B-(m+1)+1=B-m := by omega
          have mono := globalReplaySourceTail_monotone hr (B-(m+1))
          rw [next] at mono
          have scaled := mul_le_mul_of_nonneg_left mono
            (show 0≤eps*(criticalTilt⁻¹)^(level r+c-1)*(1+criticalTilt)^m by positivity)
          have rform : ((targetLabelParts r c m).1:ℝ)≤A*(size r:ℝ)+
              eps*(criticalTilt⁻¹)^(level r+c-1)*(1+criticalTilt)^m*globalReplaySourceTail r (B-(m+1)) := by
            nlinarith only [right,scaled]
          change ((targetLabelParts l c (m+1)).1:ℝ)≤A*(size l:ℝ)+eps*(criticalTilt⁻¹)^(level l+c-1)*(1+criticalTilt)^(m+1)*globalReplaySourceTail l (B-(m+1)) at left
          rw [pow_succ (1+criticalTilt) m] at left
          have lf : eps*(criticalTilt⁻¹)^(level l+c-1)*(1+criticalTilt)^m*(1+criticalTilt)=
              eps*(criticalTilt⁻¹)^(rank+c)*(1+criticalTilt)^m*(criticalTilt+criticalTilt^2) := by
            have h := congrArg (fun x : ℝ => eps*x*(1+criticalTilt)) ls
            nlinarith only [h]
          have lform : ((targetLabelParts l c (m+1)).1:ℝ)≤A*(size l:ℝ)+
              eps*(criticalTilt⁻¹)^(rank+c)*(1+criticalTilt)^m*(criticalTilt+criticalTilt^2)*globalReplaySourceTail l (B-(m+1)) := by
            convert left using 1
            rw [←mul_assoc,lf]
          have rsε := congrArg (fun x : ℝ => eps*x) rs
          simp only [←mul_assoc] at rsε
          rw [rsε] at rform
          simp only [targetLabelParts,ite_eq_right h22,ite_eq_left levels,Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
          rw [globalReplaySourceTail_step key rank l r (B-m) dp,ite_eq_left h11,difference,
            actualReplayEdges_balanced (key:=key) h11]
          simp only [ReplayEdgeKind.source,pow_one] at *
          change _≤A*((size l:ℝ)+(size r:ℝ)+1)+eps*(criticalTilt⁻¹)^(rank+c)*(1+criticalTilt)^m*
            ((criticalTilt+criticalTilt^2)*globalReplaySourceTail l (B-(m+1))+criticalTilt*globalReplaySourceTail r (B-(m+1)))
          nlinarith only [lform,rform,source]
        · have left := il c m hc
          have le : level l≤rank := by unfold edge at el; omega
          have re : level r≤rank := by unfold edge at er; omega
          have ls := inverse_power_factor sp (level l+c-1) (rank+c) (rank+1-level l) m (by omega)
          have rs := inverse_power_factor sp (level r+c-1) (rank+c) (rank+1-level r) m (by omega)
          have lsε := congrArg (fun x : ℝ => eps*x) ls
          have rsε := congrArg (fun x : ℝ => eps*x) rs
          simp only [←mul_assoc] at lsε rsε
          change ((targetLabelParts l c m).1:ℝ)≤A*(size l:ℝ)+eps*(criticalTilt⁻¹)^(level l+c-1)*(1+criticalTilt)^m*globalReplaySourceTail l (B-m) at left
          change ((targetLabelParts r c m).1:ℝ)≤A*(size r:ℝ)+eps*(criticalTilt⁻¹)^(level r+c-1)*(1+criticalTilt)^m*globalReplaySourceTail r (B-m) at right
          rw [lsε] at left
          rw [rsε] at right
          simp only [targetLabelParts,ite_eq_right h22,ite_eq_right (show ¬(level l=rank ∧ level r=rank) from h11),
            Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
          rw [globalReplaySourceTail_step key rank l r (B-m) dp,ite_eq_right h11]
          have edges := actualReplayEdges_plain_source valid h22 h11
          rw [edges.1,edges.2]
          change _≤A*((size l:ℝ)+(size r:ℝ)+1)+eps*(criticalTilt⁻¹)^(rank+c)*(1+criticalTilt)^m*
            (criticalTilt^(rank+1-level l)*globalReplaySourceTail l (B-m)+criticalTilt^(rank+1-level r)*globalReplaySourceTail r (B-m))
          nlinarith only [left,right,source]

end
end WAVLTree
