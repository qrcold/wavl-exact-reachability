import WAVLTree.LateWindowWindowScales

namespace WAVLTree
noncomputable section
open Finset

private theorem window_originalParts_11 (key : Rat) (rank m : Nat) (l r : Tree)
    (hl : level l=rank) (hr : level r=rank) :
    (targetLabelParts (.node key rank l r) 1 m).1=
      m.choose (rank+1)+(targetLabelParts l 1 (m+1)).1+(targetLabelParts r 1 m).1 := by
  have no22 : ¬is22 (.node key rank l r) := by simp only [is22,hl,hr]; omega
  simp only [targetLabelParts,ite_eq_right no22,hl,hr,and_self,ite_true,Nat.add_zero]

theorem criticalTarget_frontier_prefix_sum (H d : Nat) (b : ℝ) (m : Nat)
    (depth : d≤H) (lo hi : Option Rat) :
    (∑ j∈range d,criticalFrontierLabels H j b m)≤
      (targetLabelParts (criticalBallotTarget H d b lo hi) 1 m).1 := by
  induction d generalizing H b m lo hi with
  | zero => simp
  | succ d ih =>
    cases H with
    | zero => omega
    | succ H =>
      have ds : d≤H := by omega
      have left := ih H (b+criticalTheta) (m+1) ds lo (some (freshAux lo hi))
      rw [sum_range_succ',criticalFrontierLabels_zero]
      simp_rw [criticalFrontierLabels_succ]
      by_cases allowed : 1-criticalTheta≤b
      · have right := ih H (b-(1-criticalTheta)) m ds (some (freshAux lo hi)) hi
        simp only [ite_eq_left allowed]
        rw [sum_add_distrib]
        simp only [criticalBallotTarget,ite_eq_left allowed]
        rw [window_originalParts_11 _ _ _ _ _ (criticalBallotTarget_level ..) (criticalBallotTarget_level ..)]
        omega
      · simp only [ite_eq_right allowed,add_zero]
        simp only [criticalBallotTarget,ite_eq_right allowed]
        rw [window_originalParts_11 _ _ _ _ _ (criticalBallotTarget_level ..) (ballotFill_level ..)]
        omega

def lateWindowFrontierLabels (H e j : Nat) (b A : ℝ) (m : Nat) : Nat :=
  ∑ w∈lateWindowPrefixes e j b A,(m+w.count false).choose (H-j)

theorem lateWindowFrontierLabels_zero (H e m : Nat) (b A : ℝ) :
    lateWindowFrontierLabels H e 0 b A m=m.choose H := by
  simp [lateWindowFrontierLabels,lateWindowPrefixes]

theorem lateWindowFrontierLabels_zero_early (H j m : Nat) (b A : ℝ) :
    lateWindowFrontierLabels H 0 j b A m=criticalFrontierLabels H j (b+A) m := by
  simp only [lateWindowFrontierLabels,criticalFrontierLabels,lateWindowPrefixes_zero_early]

theorem lateWindowFrontierLabels_succ (H e j m : Nat) (b A : ℝ) :
    lateWindowFrontierLabels (H+1) (e+1) (j+1) b A m=
      lateWindowFrontierLabels H e j (b+criticalTheta) A (m+1)+
        if 1-criticalTheta≤b then lateWindowFrontierLabels H e j (b-(1-criticalTheta)) A m else 0 := by
  unfold lateWindowFrontierLabels
  have fs (w : List Bool) : (m+(false::w).count false).choose (H-j)=(m+1+w.count false).choose (H-j) := by
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have ts (w : List Bool) : (m+(true::w).count false).choose (H-j)=(m+w.count false).choose (H-j) := by simp
  rw [Nat.succ_sub_succ_eq_sub,lateWindowPrefixes]
  by_cases allowed : 1-criticalTheta≤b
  · rw [ite_eq_left allowed,ite_eq_left allowed,sum_union (ballotPrefixes_disjoint _ _),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2)]
    simp only [fs,ts]
  · rw [ite_eq_right allowed,ite_eq_right allowed,union_empty,add_zero,
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2)]
    simp only [fs]

/-- The entire finite active depth range counts different real original
positions in one Restore input. Its Pascal multiplicities are unchanged. -/
theorem lateWindowTarget_frontier_sum (H e d : Nat) (b A : ℝ) (m : Nat)
    (depth : e+d≤H) (lo hi : Option Rat) :
    (∑ j∈range (e+d),lateWindowFrontierLabels H e j b A m)≤
      (targetLabelParts (lateWindowTarget H e d b A lo hi) 1 m).1 := by
  induction e generalizing H b m lo hi with
  | zero =>
    simpa only [Nat.zero_add,lateWindowTarget,lateWindowFrontierLabels_zero_early] using
      criticalTarget_frontier_prefix_sum H d (b+A) m (by omega) lo hi
  | succ e ih =>
    cases H with
    | zero => omega
    | succ H =>
      have ds : e+d≤H := by omega
      have left := ih H (b+criticalTheta) (m+1) ds lo (some (freshAux lo hi))
      rw [show e+1+d=(e+d)+1 by omega,sum_range_succ',lateWindowFrontierLabels_zero]
      simp_rw [lateWindowFrontierLabels_succ]
      by_cases allowed : 1-criticalTheta≤b
      · have right := ih H (b-(1-criticalTheta)) m ds (some (freshAux lo hi)) hi
        simp only [ite_eq_left allowed]
        rw [sum_add_distrib]
        simp only [lateWindowTarget,ite_eq_left allowed]
        rw [window_originalParts_11 _ _ _ _ _ (lateWindowTarget_level ..) (lateWindowTarget_level ..)]
        omega
      · simp only [ite_eq_right allowed,add_zero]
        simp only [lateWindowTarget,ite_eq_right allowed]
        rw [window_originalParts_11 _ _ _ _ _ (lateWindowTarget_level ..) (ballotFill_level ..)]
        omega

theorem lateWindowStress_frontier_sum (H e d : Nat) (A : ℝ) (Hp : 0<H)
    (depth : e+d≤H) (D : Finset Nat) (sub : D⊆range (e+d)) :
    2*(∑ j∈D,lateWindowFrontierLabels H e j 0 A 0)≤recipeLength (lateWindowStress H e d A) := by
  have selected := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    (f:=fun j => lateWindowFrontierLabels H e j 0 A 0)
  have labels := lateWindowTarget_frontier_sum H e d 0 A 0 depth none (some (freshAux none none))
  have length := recipeLength_deletion_labels (lateWindowStress_wavl H e d A Hp).1
  have root := restore_labels_target_partition (freshAux none none) (H+1)
    (lateWindowTarget H e d 0 A none (some (freshAux none none))) (ballotFill H (some (freshAux none none)) none)
  change restoreDeletionLabels (lateWindowStress H e d A)=_ at root
  have root22 := lateWindowStress_root22 H e d A
  simp only [lateWindowStress] at root22
  rw [ite_eq_left root22] at root
  omega

theorem lateWindowFrontier_fixed_count (H e j m : Nat) (A : ℝ) (Ap : 0≤A) (ej : e≤j) :
    (lateWindowWords e (j-e) A m).card*(j-m).choose (H-j)≤lateWindowFrontierLabels H e j 0 A 0 := by
  have len : e+(j-e)=j := Nat.add_sub_of_le ej
  have subset : lateWindowWords e (j-e) A m⊆lateWindowPrefixes e j 0 A := by
    intro w hw
    have accepted := (mem_filter.mp hw).1
    simpa only [len] using accepted
  have selected := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
    (f:=fun w : List Bool => (0+w.count false).choose (H-j))
  have each (w : List Bool) (hw : w∈lateWindowWords e (j-e) A m) :
      (0+w.count false).choose (H-j)=(j-m).choose (H-j) := by
    obtain ⟨accepted,count⟩ := mem_filter.mp hw
    have wordLen := ((lateWindowPrefixes_mem e (e+(j-e)) 0 A (by norm_num) Ap w).mp accepted).1
    rw [len] at wordLen
    have total := bool_count_total w
    have falseCount : w.count false=j-m := by omega
    rw [falseCount,Nat.zero_add]
  rw [sum_congr rfl each] at selected
  simpa [lateWindowFrontierLabels] using selected

theorem lateWindowFamily_deletion_lower (H : Nat) (large : 1024≤H) :
    2*(∑ j∈criticalDepthWindow H,
      (lateWindowWords (lateWindowEarly H) (j-lateWindowEarly H) (lateWindowBarrier H)
        (lateWindowRightCount (lateWindowEarly H) (j-lateWindowEarly H) (lateWindowBarrier H))).card*
        (j-lateWindowRightCount (lateWindowEarly H) (j-lateWindowEarly H) (lateWindowBarrier H)).choose (H-j))≤
      recipeLength (lateWindowFamily H) := by
  have early := lateWindowEarly_bounds H large
  have earlyEq := early.2.2
  let C := criticalWindowCenter H
  let w := criticalWindowWidth H
  have lastMem : C+w∈criticalDepthWindow H := mem_image.mpr ⟨w,mem_range.mpr (by omega),rfl⟩
  have last := criticalDepthWindow_properties H (C+w) large lastMem
  have depth : lateWindowEarly H+lateWindowDuration H≤H := by
    unfold lateWindowDuration
    change lateWindowEarly H+2*w=C at earlyEq
    omega
  have sub : criticalDepthWindow H⊆range (lateWindowEarly H+lateWindowDuration H) := by
    intro j hj
    obtain ⟨i,hi,equal⟩ := mem_image.mp hj
    have iw : i≤w := by simpa only [mem_range,Nat.lt_succ_iff] using hi
    have je : j=C+i := equal.symm
    apply mem_range.mpr
    unfold lateWindowDuration
    omega
  have summed := lateWindowStress_frontier_sum H (lateWindowEarly H) (lateWindowDuration H)
    (lateWindowBarrier H) (by omega) depth (criticalDepthWindow H) sub
  have each (j : Nat) (hj : j∈criticalDepthWindow H) := lateWindowFrontier_fixed_count H (lateWindowEarly H) j
    (lateWindowRightCount (lateWindowEarly H) (j-lateWindowEarly H) (lateWindowBarrier H))
    (lateWindowBarrier H) (lateWindowBarrier_properties H (by omega)).1 (by
      obtain ⟨i,hi,equal⟩ := mem_image.mp hj
      have je : j=C+i := equal.symm
      omega)
  have selected := sum_le_sum each
  have paid := Nat.mul_le_mul_left 2 selected
  exact paid.trans summed

end
end WAVLTree
