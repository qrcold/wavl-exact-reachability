import WAVLTree.CriticalBallotSize

namespace WAVLTree
noncomputable section

/-- A cyclic minimum works for real increments and nonnegative total. -/
theorem rotate_real_nonnegative_prefix (l : List ℝ) (hs : 0≤l.sum) :
    ∃ i≤l.length, ∀ j≤l.length, 0≤((l.rotate i).take j).sum := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (Finset.range (l.length+1))
    (fun j => (l.take j).sum) (by exact ⟨0,by simp⟩)
  have il : i≤l.length := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
  refine ⟨i,il,?_⟩
  intro j jl
  rw [List.rotate_eq_drop_append_take il]
  by_cases ij : j≤l.length-i
  · rw [List.take_append_of_le_length (by simpa only [List.length_drop] using ij)]
    have minimum := hm (i+j) (by simp only [Finset.mem_range]; omega)
    have sum := congrArg (fun w : List ℝ => w.sum) (List.take_add (l:=l) (i:=i) (j:=j))
    rw [List.sum_append] at sum
    linarith
  · have cut : j - (l.length - i) ≤ i := by omega
    rw [List.take_append,List.take_of_length_le (by simp only [List.length_drop]; omega),
      List.sum_append,List.length_drop,List.take_take,min_eq_left cut]
    have minimum := hm (j-(l.length-i)) (by simp only [Finset.mem_range]; omega)
    have sum := List.sum_take_add_sum_drop l i
    linarith

def criticalBalance (w : List Bool) : ℝ :=
  (w.map (fun b => if b then criticalTheta-1 else criticalTheta)).sum

theorem criticalBalance_count (w : List Bool) :
    criticalBalance w=criticalTheta*w.length-w.count true := by
  induction w with
  | nil => simp [criticalBalance]
  | cons b w ih =>
      cases b <;> simp [criticalBalance] at ih ⊢ <;> push_cast <;> linarith

def criticalFrom (b : ℝ) (w : List Bool) : Prop :=
  ∀ j∈Finset.range (w.length+1), -b≤criticalBalance (w.take j)

theorem criticalFrom_nil {b : ℝ} (hb : 0≤b) : criticalFrom b [] := by
  intro j hj
  simp only [List.take_nil,criticalBalance,List.map_nil,List.sum_nil]
  linarith

theorem criticalFrom_false {b : ℝ} (hb : 0≤b) (w : List Bool) :
    criticalFrom b (false::w) ↔ criticalFrom (b+criticalTheta) w := by
  constructor
  · intro good j hj
    have h := good (j+1) (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
    simp only [List.take_succ_cons,criticalBalance,List.map_cons,Bool.false_eq_true,ite_false,List.sum_cons] at h ⊢
    linarith
  · intro good j hj
    cases j with
    | zero => simp only [List.take_zero,criticalBalance,List.map_nil,List.sum_nil]; linarith
    | succ j =>
        have h := good j (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
        simp only [List.take_succ_cons,criticalBalance,List.map_cons,Bool.false_eq_true,ite_false,List.sum_cons]
        unfold criticalBalance at h
        linarith

theorem criticalFrom_true {b : ℝ} (hb : 0≤b) (w : List Bool) :
    criticalFrom b (true::w) ↔ 1-criticalTheta≤b ∧ criticalFrom (b-(1-criticalTheta)) w := by
  constructor
  · intro good
    have first := good 1 (by simp)
    have spend : 1-criticalTheta≤b := by norm_num [criticalBalance] at first; linarith
    refine ⟨spend,?_⟩
    intro j hj
    have h := good (j+1) (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
    simp only [List.take_succ_cons,criticalBalance,List.map_cons,ite_true,List.sum_cons] at h ⊢
    linarith
  · rintro ⟨spend,good⟩ j hj
    cases j with
    | zero => simp only [List.take_zero,criticalBalance,List.map_nil,List.sum_nil]; linarith
    | succ j =>
        have h := good j (by simp only [List.length_cons,Finset.mem_range] at hj ⊢; omega)
        simp only [List.take_succ_cons,criticalBalance,List.map_cons,ite_true,List.sum_cons]
        unfold criticalBalance at h
        linarith

def criticalPrefixes : Nat → ℝ → Finset (List Bool)
  | 0,_ => {[]}
  | d+1,b => (criticalPrefixes d (b+criticalTheta)).image (false::·) ∪
      if 1-criticalTheta≤b then (criticalPrefixes d (b-(1-criticalTheta))).image (true::·) else ∅

theorem criticalPrefixes_mem (d : Nat) (b : ℝ) (hb : 0≤b) (w : List Bool) :
    w∈criticalPrefixes d b ↔ w.length=d ∧ criticalFrom b w := by
  have ht := criticalTheta_bounds
  induction d generalizing b w with
  | zero =>
      cases w with
      | nil => simp [criticalPrefixes,criticalFrom_nil hb]
      | cons a w => simp [criticalPrefixes]
  | succ d ih =>
      cases w with
      | nil => by_cases h : 1-criticalTheta≤b <;> simp [criticalPrefixes,h]
      | cons a w =>
          have bl : 0≤b+criticalTheta := by linarith
          cases a <;> by_cases h : 1-criticalTheta≤b
          · simp [criticalPrefixes,h,ih _ bl,criticalFrom_false hb]
          · simp [criticalPrefixes,h,ih _ bl,criticalFrom_false hb]
          · have br : 0≤b-(1-criticalTheta) := by linarith
            simp [criticalPrefixes,h,ih _ br,criticalFrom_true hb]
          · simp [criticalPrefixes,h,criticalFrom_true hb]

def criticalWords (n m : Nat) : Finset (List Bool) := by
  classical
  exact (binaryWords n m).filter (criticalFrom 0)

theorem criticalGood_rotation {w : List Bool} {n m : Nat}
    (hl : w.length=n) (hc : w.count true=m) (hm : (m:ℝ)≤criticalTheta*n) :
    ∃ i≤w.length, criticalFrom 0 (w.rotate i) := by
  have total : 0≤criticalBalance w := by rw [criticalBalance_count,hl,hc]; linarith
  obtain ⟨i,hi,good⟩ := rotate_real_nonnegative_prefix
    (w.map (fun b : Bool => if b then criticalTheta-1 else criticalTheta)) total
  simp only [List.length_map] at hi good
  refine ⟨i,hi,?_⟩
  intro j hj
  have bound : j≤w.length := by simpa only [List.length_rotate,Finset.mem_range,Nat.lt_succ_iff] using hj
  have h := good j bound
  simpa only [criticalBalance,List.map_rotate,List.map_take,neg_zero] using h

theorem criticalWords_rotation_bound (n m : Nat) (hm : (m:ℝ)≤criticalTheta*n) :
    n.choose m≤(n+1)*(criticalWords n m).card := by
  classical
  let all := binaryWords n m
  let good := criticalWords n m
  let fiber (i : Nat) := all.filter (fun w => criticalFrom 0 (w.rotate i))
  have cover : all⊆(Finset.range (n+1)).biUnion fiber := by
    intro w hw
    have props := (binaryWords_mem _ _ w).mp hw
    obtain ⟨i,hi,hgood⟩ := criticalGood_rotation props.1 props.2 hm
    apply Finset.mem_biUnion.mpr
    refine ⟨i,by simp only [Finset.mem_range]; omega,?_⟩
    exact Finset.mem_filter.mpr ⟨hw,hgood⟩
  have each (i : Nat) : (fiber i).card≤good.card := by
    have sub : (fiber i).image (fun w => w.rotate i)⊆good := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ha,hg⟩ := Finset.mem_filter.mp hw
      have props := (binaryWords_mem _ _ w).mp ha
      apply Finset.mem_filter.mpr
      refine ⟨(binaryWords_mem _ _ _).mpr ⟨?_,?_⟩,hg⟩
      · simpa only [List.length_rotate] using props.1
      · exact ((w.rotate_perm i).count_eq true).trans props.2
    have card := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ (List.rotate_injective i)] at card
  calc
    n.choose m = all.card := (binaryWords_card _ _).symm
    _ ≤ ((Finset.range (n+1)).biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ i∈Finset.range (n+1), (fiber i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈Finset.range (n+1), good.card := Finset.sum_le_sum (fun i _ => each i)
    _ = (n+1)*good.card := by simp

end
end WAVLTree
