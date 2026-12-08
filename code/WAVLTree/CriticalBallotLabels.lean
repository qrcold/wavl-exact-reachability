import WAVLTree.CriticalBallotWords

namespace WAVLTree
noncomputable section

private theorem critical_originalParts_11 (key : Rat) (rank m : Nat) (l r : Tree)
    (hl : level l=rank) (hr : level r=rank) :
    (targetLabelParts (.node key rank l r) 1 m).1 =
      m.choose (rank+1)+(targetLabelParts l 1 (m+1)).1+(targetLabelParts r 1 m).1 := by
  have no22 : ¬is22 (.node key rank l r) := by simp only [is22,hl,hr]; omega
  simp only [targetLabelParts,ite_eq_right no22,hl,hr,and_self,ite_true,Nat.add_zero]

/-- Each accepted critical-prefix word selects a real endpoint in the same
original Restore input. Its false letters are exactly eligible replay sites. -/
theorem criticalTarget_original_labels (h d m : Nat) (b : ℝ) (hh : 0<h)
    (lo hi : Option Rat) :
    (∑ w∈criticalPrefixes d b, (m+w.count false).choose h)≤
      (targetLabelParts (criticalBallotTarget (h+d) d b lo hi) 1 m).1 := by
  induction d generalizing b m lo hi with
  | zero =>
      simpa only [criticalPrefixes,Finset.sum_singleton,List.count_nil,Nat.add_zero,criticalBallotTarget]
        using ballotFill_original_root h m hh lo hi
  | succ d ih =>
      have left := ih (m+1) (b+criticalTheta) lo (some (freshAux lo hi))
      have fs (w : List Bool) : (m+(false::w).count false).choose h=
          (m+1+w.count false).choose h := by simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      have ts (w : List Bool) : (m+(true::w).count false).choose h=
          (m+w.count false).choose h := by simp
      by_cases hb : 1-criticalTheta≤b
      · have right := ih m (b-(1-criticalTheta)) (some (freshAux lo hi)) hi
        rw [criticalPrefixes,ite_eq_left hb,Finset.sum_union (ballotPrefixes_disjoint _ _)]
        rw [Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2),
          Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
        simp only [fs,ts]
        simp only [Nat.add_succ,criticalBallotTarget,ite_eq_left hb,Nat.add_zero]
        rw [critical_originalParts_11]
        · simp only [Nat.succ_eq_add_one] at ⊢
          change _≤m.choose (h+d+1)+
            (targetLabelParts (criticalBallotTarget (h+d) d (b+criticalTheta) lo (some (freshAux lo hi))) 1 (m+1)).1+
            (targetLabelParts (criticalBallotTarget (h+d) d (b-(1-criticalTheta)) (some (freshAux lo hi)) hi) 1 m).1
          omega
        · exact criticalBallotTarget_level _ _ _ _ _
        · exact criticalBallotTarget_level _ _ _ _ _
      · rw [criticalPrefixes,ite_eq_right hb,Finset.union_empty]
        rw [Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
        simp only [fs]
        simp only [Nat.add_succ,criticalBallotTarget,ite_eq_right hb,Nat.add_zero]
        rw [critical_originalParts_11]
        · simp only [Nat.succ_eq_add_one] at ⊢
          change _≤m.choose (h+d+1)+
            (targetLabelParts (criticalBallotTarget (h+d) d (b+criticalTheta) lo (some (freshAux lo hi))) 1 (m+1)).1+
            (targetLabelParts (ballotFill (h+d) (some (freshAux lo hi)) hi) 1 m).1
          omega
        · exact criticalBallotTarget_level _ _ _ _ _
        · exact ballotFill_level _ _ _

theorem criticalWords_prefix_subset (n m : Nat) :
    criticalWords n m⊆criticalPrefixes n 0 := by
  classical
  intro w hw
  obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
  have props := (binaryWords_mem n m w).mp hw
  exact (criticalPrefixes_mem n 0 (by norm_num) w).mpr ⟨props.1,hg⟩

theorem criticalTarget_binomial_labels (h d m : Nat) (hh : 0<h)
    (hm : (m:ℝ)≤criticalTheta*d) (lo hi : Option Rat) :
    d.choose m*(d-m).choose h≤
      (d+1)*(targetLabelParts (criticalBallotTarget (h+d) d 0 lo hi) 1 0).1 := by
  classical
  have paths := criticalTarget_original_labels h d 0 0 hh lo hi
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (criticalWords_prefix_subset d m)
    (fun _ _ _ => Nat.zero_le _)
    (f:=fun w : List Bool => (0+w.count false).choose h)
  have exactSum : (∑ w∈criticalWords d m, (0+w.count false).choose h)=
      (criticalWords d m).card*(d-m).choose h := by
    have each : ∀ w∈criticalWords d m, (0+w.count false).choose h=(d-m).choose h := by
      intro w hw
      have p := (binaryWords_mem d m w).mp (Finset.mem_filter.mp hw).1
      have sum := bool_count_total w
      rw [p.1,p.2] at sum
      have wc : w.count false=d-m := by omega
      rw [wc,Nat.zero_add]
    rw [Finset.sum_congr rfl each]
    simp
  rw [exactSum] at sub
  have count := criticalWords_rotation_bound d m hm
  have first := Nat.mul_le_mul_right ((d-m).choose h) count
  have second := Nat.mul_le_mul_left (d+1) (sub.trans paths)
  nlinarith

theorem criticalBallotStress_binomial (d : Nat) (hr : 0<criticalEndpoint d) :
    2*(d.choose (criticalRightCount d)*(d-criticalRightCount d).choose (criticalEndpoint d))≤
      (d+1)*recipeLength (criticalBallotStress d) := by
  have tp : 0≤criticalTheta*d := mul_nonneg (by linarith [criticalTheta_bounds.1]) (by positivity)
  have mean : (criticalRightCount d:ℝ)≤criticalTheta*d := Nat.floor_le tp
  have lower := criticalTarget_binomial_labels (criticalEndpoint d) d (criticalRightCount d)
    hr mean none (some (freshAux none none))
  have hd : 0<d := by
    by_contra hn
    have dz : d=0 := by omega
    simp [dz,criticalEndpoint] at hr
  have valid := (criticalBallotStress_wavl d hd).1
  have length := recipeLength_deletion_labels valid
  have partition := restore_labels_target_partition (freshAux none none) (criticalBallotLevel d+1)
    (criticalBallotTarget (criticalBallotLevel d) d 0 none (some (freshAux none none)))
    (ballotFill (criticalBallotLevel d) (some (freshAux none none)) none)
  change restoreDeletionLabels (criticalBallotStress d)=_ at partition
  have root := criticalBallotStress_root22 d
  simp only [criticalBallotStress] at root
  rw [ite_eq_left root] at partition
  have cost : 2*(targetLabelParts
      (criticalBallotTarget (criticalBallotLevel d) d 0 none (some (freshAux none none))) 1 0).1≤
      recipeLength (criticalBallotStress d) := by omega
  have reorder : criticalEndpoint d+d=criticalBallotLevel d := by unfold criticalBallotLevel; omega
  rw [reorder] at lower
  nlinarith

end
end WAVLTree
