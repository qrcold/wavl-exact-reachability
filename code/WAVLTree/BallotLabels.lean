import WAVLTree.BallotWords

namespace WAVLTree

def ballotFrom (b : Nat) (w : List Bool) : Prop :=
  ∀ j∈Finset.range (w.length+1), -(b:Int)≤ballotBalance (w.take j)

theorem ballotBalance_false (w : List Bool) : ballotBalance (false::w)=1+ballotBalance w := rfl
theorem ballotBalance_true (w : List Bool) : ballotBalance (true::w)= -8+ballotBalance w := rfl

theorem ballotFrom_nil (b : Nat) : ballotFrom b [] := by
  intro j hj
  simp only [List.take_nil,ballotBalance,List.map_nil,List.sum_nil]
  omega

theorem ballotFrom_false (b : Nat) (w : List Bool) :
    ballotFrom b (false::w) ↔ ballotFrom (b+1) w := by
  constructor
  · intro good j hj
    have h := good (j+1) (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
    simp only [List.take_succ_cons,ballotBalance_false] at h
    push_cast
    omega
  · intro good j hj
    cases j with
    | zero => simp [ballotBalance]
    | succ j =>
        have h := good j (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
        simp only [List.take_succ_cons,ballotBalance_false]
        push_cast at h
        omega

theorem ballotFrom_true (b : Nat) (w : List Bool) :
    ballotFrom b (true::w) ↔ 8≤b ∧ ballotFrom (b-8) w := by
  constructor
  · intro good
    have first := good 1 (by simp)
    have hb : 8≤b := by norm_num [ballotBalance] at first; omega
    refine ⟨hb,?_⟩
    intro j hj
    have h := good (j+1) (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
    simp only [List.take_succ_cons,ballotBalance_true] at h
    rw [Nat.cast_sub hb]
    norm_num
    omega
  · rintro ⟨hb,good⟩ j hj
    cases j with
    | zero => simp [ballotBalance]
    | succ j =>
        have h := good j (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
        simp only [List.take_succ_cons,ballotBalance_true]
        rw [Nat.cast_sub hb] at h
        norm_num at h
        omega

def ballotPrefixes : Nat → Nat → Finset (List Bool)
  | 0,_ => {[]}
  | d+1,b => (ballotPrefixes d (b+1)).image (false::·) ∪
      if 8≤b then (ballotPrefixes d (b-8)).image (true::·) else ∅

theorem ballotPrefixes_mem (d b : Nat) (w : List Bool) :
    w∈ballotPrefixes d b ↔ w.length=d ∧ ballotFrom b w := by
  induction d generalizing b w with
  | zero =>
      cases w with
      | nil => simp [ballotPrefixes,ballotFrom_nil]
      | cons a w => simp [ballotPrefixes]
  | succ d ih =>
      cases w with
      | nil => by_cases hb : 8≤b <;> simp [ballotPrefixes,hb]
      | cons a w =>
          cases a <;> by_cases hb : 8≤b <;>
            simp [ballotPrefixes,hb,ih,ballotFrom_false,ballotFrom_true]

theorem ballotPrefixes_disjoint (a b : Finset (List Bool)) :
    Disjoint (a.image (false::·)) (b.image (true::·)) := by
  apply Finset.disjoint_left.mpr
  intro w hw hw'
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp hw
  obtain ⟨v,hv,e'⟩ := Finset.mem_image.mp hw'
  rw [←e] at e'
  cases e'

theorem ballotFill_original_root (h m : Nat) (hh : 0<h) (lo hi : Option Rat) :
    m.choose h≤(targetLabelParts (ballotFill h lo hi) 1 m).1 := by
  cases h with
  | zero => omega
  | succ h => cases h with
    | zero => simp only [ballotFill,targetLabelParts]; omega
    | succ h => cases h <;> simp only [ballotFill,targetLabelParts,Nat.add_assoc,Nat.reduceAdd] <;> omega

private theorem originalParts_11 (key : Rat) (rank m : Nat) (l r : Tree)
    (hl : level l=rank) (hr : level r=rank) :
    (targetLabelParts (.node key rank l r) 1 m).1 =
      m.choose (rank+1)+(targetLabelParts l 1 (m+1)).1+(targetLabelParts r 1 m).1 := by
  have no22 : ¬is22 (.node key rank l r) := by simp only [is22,hl,hr]; omega
  simp only [targetLabelParts,ite_eq_right no22,hl,hr,and_self,ite_true,Nat.add_zero]

/-- Every accepted path contributes its original endpoint labels to the
SAME Restore input. The left letter increments the genuine eligible count. -/
theorem ballotTarget_original_labels (h d b m : Nat) (hh : 0<h) (lo hi : Option Rat) :
    (∑ w∈ballotPrefixes d b, (m+w.count false).choose h)≤
      (targetLabelParts (ballotTarget (h+d) d b lo hi) 1 m).1 := by
  induction d generalizing b m lo hi with
  | zero =>
      simpa only [ballotPrefixes,Finset.sum_singleton,List.count_nil,Nat.add_zero,ballotTarget]
        using ballotFill_original_root h m hh lo hi
  | succ d ih =>
      have left := ih (b+1) (m+1) lo (some (freshAux lo hi))
      have hl := ballotTarget_level (h+d) d (b+1) lo (some (freshAux lo hi))
      have fs (w : List Bool) : (m+(false::w).count false).choose h=
          (m+1+w.count false).choose h := by
        simp [List.count_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
      have ts (w : List Bool) : (m+(true::w).count false).choose h=
          (m+w.count false).choose h := by simp [List.count_cons]
      by_cases hb : 8≤b
      · have right := ih (b-8) m (some (freshAux lo hi)) hi
        have hr := ballotTarget_level (h+d) d (b-8) (some (freshAux lo hi)) hi
        rw [ballotPrefixes,ite_eq_left hb,
          Finset.sum_union (ballotPrefixes_disjoint _ _)]
        rw [Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2),
          Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
        simp only [fs,ts]
        simp only [Nat.add_succ,ballotTarget,ite_eq_left hb]
        simp only [Nat.add_zero]
        rw [originalParts_11]
        · simp only [Nat.succ_eq_add_one] at ⊢
          change _≤m.choose (h+d+1)+
            (targetLabelParts (ballotTarget (h+d) d (b+1) lo (some (freshAux lo hi))) 1 (m+1)).1+
            (targetLabelParts (ballotTarget (h+d) d (b-8) (some (freshAux lo hi)) hi) 1 m).1
          omega
        · exact ballotTarget_level _ _ _ _ _
        · exact ballotTarget_level _ _ _ _ _
      · have hr := ballotFill_level (h+d) (some (freshAux lo hi)) hi
        rw [ballotPrefixes,ite_eq_right hb,Finset.union_empty]
        rw [Finset.sum_image (by intro a ha b hb eq; exact List.cons.inj eq |>.2)]
        simp only [fs]
        simp only [Nat.add_succ,ballotTarget,ite_eq_right hb]
        simp only [Nat.add_zero]
        rw [originalParts_11]
        · simp only [Nat.succ_eq_add_one] at ⊢
          change _≤m.choose (h+d+1)+
            (targetLabelParts (ballotTarget (h+d) d (b+1) lo (some (freshAux lo hi))) 1 (m+1)).1+
            (targetLabelParts (ballotFill (h+d) (some (freshAux lo hi)) hi) 1 m).1
          omega
        · exact ballotTarget_level _ _ _ _ _
        · exact ballotFill_level _ _ _

theorem bool_count_total (w : List Bool) : w.count false+w.count true=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp at ih ⊢ <;> omega

theorem ballotWords_prefix_subset (n m : Nat) :
    ballotWords n m⊆ballotPrefixes n 0 := by
  intro w hw
  obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
  have props := (binaryWords_mem n m w).mp hw
  apply (ballotPrefixes_mem n 0 w).mpr
  exact ⟨props.1,by simpa only [ballotFrom,ballotGood,Nat.cast_zero,neg_zero] using hg⟩

/-- A closed, exact integer lower bound, with only a linear rotation loss.
Both sides refer to the ORIGINAL target's fixed Restore labels. -/
theorem ballotTarget_balanced_labels (h j : Nat) (hh : 0<h) (lo hi : Option Rat) :
    (9*j).choose j*(8*j).choose h≤
      (9*j+1)*(targetLabelParts (ballotTarget (h+9*j) (9*j) 0 lo hi) 1 0).1 := by
  have paths := ballotTarget_original_labels h (9*j) 0 0 hh lo hi
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (ballotWords_prefix_subset (9*j) j)
    (fun _ _ _ => Nat.zero_le _)
    (f:=fun w : List Bool => (0+w.count false).choose h)
  have exactSum : (∑ w∈ballotWords (9*j) j, (0+w.count false).choose h)=
      (ballotWords (9*j) j).card*(8*j).choose h := by
    have each : ∀ w∈ballotWords (9*j) j, (0+w.count false).choose h=(8*j).choose h := by
      intro w hw
      have p := (binaryWords_mem (9*j) j w).mp (Finset.mem_filter.mp hw).1
      have sum := bool_count_total w
      rw [p.1,p.2] at sum
      have wc : w.count false=8*j := by omega
      rw [wc,Nat.zero_add]
    rw [Finset.sum_congr rfl each]
    simp
  rw [exactSum] at sub
  have count := ballotWords_rotation_bound j
  have first := Nat.mul_le_mul_right ((8*j).choose h) count
  have second := Nat.mul_le_mul_left (9*j+1) (sub.trans paths)
  nlinarith

theorem ballotCore_original_labels (k : Nat) (hk : 0<k) (lo hi : Option Rat) :
    (27*k).choose (3*k)*(24*k).choose (8*k)≤
      (27*k+1)*(targetLabelParts (ballotTarget (35*k) (27*k) 0 lo hi) 1 0).1 := by
  have h := ballotTarget_balanced_labels (8*k) (3*k) (by omega) lo hi
  simpa only [show 9*(3*k)=27*k by omega,show 8*(3*k)=24*k by omega,
    show 8*k+27*k=35*k by omega] using h

end WAVLTree
