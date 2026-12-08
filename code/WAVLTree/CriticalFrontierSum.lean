import WAVLTree.CriticalFullTarget

namespace WAVLTree
noncomputable section
open Finset

def criticalFrontierLabels (h d : Nat) (b : ℝ) (m : Nat) : Nat :=
  ∑ w∈criticalPrefixes d b,(m+w.count false).choose (h-d)

theorem criticalFrontierLabels_zero (h m : Nat) (b : ℝ) :
    criticalFrontierLabels h 0 b m=m.choose h := by
  simp [criticalFrontierLabels,criticalPrefixes]

theorem criticalFrontierLabels_succ (h d m : Nat) (b : ℝ) :
    criticalFrontierLabels (h+1) (d+1) b m=
      criticalFrontierLabels h d (b+criticalTheta) (m+1)+
      if 1-criticalTheta≤b then criticalFrontierLabels h d (b-(1-criticalTheta)) m else 0 := by
  unfold criticalFrontierLabels
  have fs (w : List Bool) : (m+(false::w).count false).choose (h-d)=
      (m+1+w.count false).choose (h-d) := by simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ts (w : List Bool) : (m+(true::w).count false).choose (h-d)=
      (m+w.count false).choose (h-d) := by simp
  rw [Nat.succ_sub_succ_eq_sub,criticalPrefixes]
  by_cases afford : 1-criticalTheta≤b
  · rw [ite_eq_left afford,ite_eq_left afford,sum_union (ballotPrefixes_disjoint _ _)]
    rw [sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2),
      sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
    simp only [fs,ts]
  · rw [ite_eq_right afford,ite_eq_right afford,union_empty,add_zero]
    rw [sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
    simp only [fs]

/-- Different depths are disjoint original endpoints. The complete active
count is their sum, so no endpoint is reused when combining frontiers. -/
theorem criticalActiveLabels_frontier_sum (h m : Nat) (b : ℝ) :
    criticalActiveLabels h b m=∑ d∈range h,criticalFrontierLabels h d b m := by
  induction h generalizing b m with
  | zero => simp [criticalActiveLabels]
  | succ h ih =>
      rw [criticalActiveLabels,sum_range_succ']
      simp_rw [criticalFrontierLabels_succ]
      rw [criticalFrontierLabels_zero]
      by_cases afford : 1-criticalTheta≤b
      · simp only [ite_eq_left afford]
        rw [sum_add_distrib,←ih (m+1) (b+criticalTheta),←ih m (b-(1-criticalTheta))]
        omega
      · simp only [ite_eq_right afford,add_zero]
        rw [←ih (m+1) (b+criticalTheta)]
        omega

theorem criticalFrontier_binomial (h d m : Nat) (hm : (m:ℝ)≤criticalTheta*d) :
    d.choose m*(d-m).choose (h-d)≤(d+1)*criticalFrontierLabels h d 0 0 := by
  classical
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (criticalWords_prefix_subset d m)
    (fun _ _ _ => Nat.zero_le _)
    (f:=fun w : List Bool => (0+w.count false).choose (h-d))
  have each : ∀ w∈criticalWords d m,(0+w.count false).choose (h-d)=(d-m).choose (h-d) := by
    intro w hw
    have props := (binaryWords_mem d m w).mp (mem_filter.mp hw).1
    have count := bool_count_total w
    rw [props.1,props.2] at count
    have falseCount : w.count false=d-m := by omega
    rw [falseCount,Nat.zero_add]
  rw [sum_congr rfl each] at sub
  simp only [sum_const,nsmul_eq_mul] at sub
  have rotation := criticalWords_rotation_bound d m hm
  have scaled1 := Nat.mul_le_mul_right ((d-m).choose (h-d)) rotation
  have scaled2 := Nat.mul_le_mul_left (d+1) sub
  unfold criticalFrontierLabels
  nlinarith

/-- A simultaneous integer lower bound from any set of distinct active
depths in one genuine target and one genuine Restore. -/
theorem criticalFullTarget_frontier_binomial_sum (h : Nat) (hp : 0<h)
    (D : Finset Nat) (hD : D⊆range h) :
    2*(∑ d∈D,d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (h-d))≤
      (h+1)*recipeLength (criticalFullTarget h) := by
  have rows : ∀ d∈D,
      d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (h-d)≤
        (h+1)*criticalFrontierLabels h d 0 0 := by
    intro d hd
    have condition : (criticalRightCount d:ℝ)≤criticalTheta*d :=
      Nat.floor_le (mul_nonneg (by linarith [criticalTheta_bounds.1]) (by positivity))
    have row := criticalFrontier_binomial h d (criticalRightCount d) condition
    have dh : d+1≤h+1 := by have := hD hd; simp only [mem_range] at this; omega
    exact row.trans (Nat.mul_le_mul_right _ dh)
  have total := sum_le_sum rows
  rw [←mul_sum] at total
  have subset := sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => Nat.zero_le _)
    (f:=fun d => criticalFrontierLabels h d 0 0)
  rw [←criticalActiveLabels_frontier_sum] at subset
  have labels := criticalActiveLabels_le_original h 0 0 none (some (freshAux none none))
  have length := recipeLength_deletion_labels (criticalFullTarget_wavl h hp).1
  have root := restore_labels_target_partition (freshAux none none) (h+1)
    (criticalBallotTarget h h 0 none (some (freshAux none none)))
    (ballotFill h (some (freshAux none none)) none)
  change restoreDeletionLabels (criticalFullTarget h)=_ at root
  have root22 := criticalFullTarget_root22 h
  simp only [criticalFullTarget] at root22
  rw [ite_eq_left root22] at root
  have originalBound : 2*criticalActiveLabels h 0 0≤recipeLength (criticalFullTarget h) := by omega
  have scale1 := Nat.mul_le_mul_left (h+1) subset
  have scale2 := Nat.mul_le_mul_left (h+1) originalBound
  nlinarith

end
end WAVLTree
