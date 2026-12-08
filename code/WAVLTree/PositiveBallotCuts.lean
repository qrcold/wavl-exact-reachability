import WAVLTree.RankDensityBudget

namespace WAVLTree
noncomputable section
open Finset

/-- Distinct admissible cyclic cuts of a bounded-upward-increment path. -/
theorem positive_path_cuts (n K : Nat) (f : Nat→ℝ) (u : ℝ) (up : 0<u)
    (fzero : f 0=0) (endpoint : (K:ℝ)*u≤f n)
    (step : ∀ i < n, f (i+1)≤f i+u) :
    ∃ I : Finset Nat, I⊆range n ∧ I.card=K ∧
      ∀ i∈I, ∀ k ≤ n, f i≤f k+(if k < i then f n else 0) := by
  classical
  obtain ⟨a,ha,minimal⟩ := exists_min_image (range (n+1)) f (by exact ⟨0,by simp⟩)
  have minimumZero : f a≤0 := by have h := minimal 0 (by simp); simpa only [fzero] using h
  let B (j : Nat) := (range (n+1)).filter (fun i => f i≤f a+(j:ℝ)*u)
  have nonempty (j : Nat) : (B j).Nonempty := by
    refine ⟨a,mem_filter.mpr ⟨ha,?_⟩⟩
    have h : 0≤(j:ℝ)*u := by positivity
    linarith
  let cut (j : Nat) := (B j).max' (nonempty j)
  have member (j : Nat) : cut j∈B j := max'_mem _ _
  have below (j : Nat) : f (cut j)≤f a+(j:ℝ)*u := (mem_filter.mp (member j)).2
  have short (j : Nat) (hj : j<K) : cut j<n := by
    have bounded : cut j≤n := by
      have h := (mem_filter.mp (member j)).1
      simpa only [mem_range,Nat.lt_succ_iff] using h
    have jK : (j:ℝ)<K := by exact_mod_cast hj
    have strict := mul_lt_mul_of_pos_right jK up
    have bad : f (cut j)<f n := by linarith [below j]
    have different : cut j≠n := by intro equal; rw [equal] at bad; exact lt_irrefl _ bad
    omega
  have increasing : ∀ j∈range K, ∀ k∈range K, j<k → cut j<cut k := by
    intro j hj k hk jk
    have jK : j<K := mem_range.mp hj
    have cs := step (cut j) (short j jK)
    have jkR : (j:ℝ)+1≤k := by exact_mod_cast (show j+1≤k by omega)
    have scaled := mul_le_mul_of_nonneg_right jkR up.le
    have nextMem : cut j+1∈B k := by
      apply mem_filter.mpr
      constructor
      · exact mem_range.mpr (by have h := short j jK; omega)
      · linarith [below j]
    have maximum : cut j+1≤cut k := le_max' _ _ nextMem
    omega
  have injective : Set.InjOn cut ↑(range K) := by
    intro j hj k hk equal
    by_contra different
    rcases lt_or_gt_of_ne different with jk | kj
    · have h := increasing j hj k hk jk
      omega
    · have h := increasing k hk j hj kj
      omega
  refine ⟨(range K).image cut,?_,by rw [card_image_of_injOn injective,card_range],?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (short j (mem_range.mp hj))
  · intro i hi k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have jK : j<K := mem_range.mp hj
    have cap : (j:ℝ)*u≤f n := by
      have jle : (j:ℝ)≤K := by exact_mod_cast (Nat.le_of_lt jK)
      exact (mul_le_mul_of_nonneg_right jle up.le).trans endpoint
    by_cases ki : k<cut j
    · rw [if_pos ki]
      have mk := minimal k (mem_range.mpr (by omega))
      linarith [below j]
    · rw [if_neg ki]
      by_cases equal : k=cut j
      · simp only [equal,add_zero,le_refl]
      · have bigger : cut j<k := by omega
        have notMem : k∉B j := by
          intro bad
          have h : k≤cut j := le_max' _ _ bad
          omega
        have strict : f a+(j:ℝ)*u<f k := by
          by_contra bad
          apply notMem
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),le_of_not_gt bad⟩
        linarith [below j]

/-- The cuts above really are nonnegative-prefix rotations of the list. -/
theorem list_positive_cuts (l : List ℝ) (K : Nat) (u : ℝ) (up : 0<u)
    (total : (K:ℝ)*u≤l.sum) (bounded : ∀ x∈l, x≤u) :
    ∃ I : Finset Nat, I⊆range l.length ∧ I.card=K ∧
      ∀ i∈I, ∀ j≤l.length, 0≤((l.rotate i).take j).sum := by
  let f (i : Nat) := (l.take i).sum
  have step (i : Nat) (_hi : i<l.length) : f (i+1)≤f i+u := by
    have sum := congrArg (fun w : List ℝ => w.sum) (List.take_add (l:=l) (i:=i) (j:=1))
    rw [List.sum_append] at sum
    have last : ((l.drop i).take 1).sum≤u := by
      cases hd : l.drop i with
      | nil => simp only [List.take_nil,List.sum_nil]; exact up.le
      | cons a tail =>
        have mem : a∈l := List.mem_of_mem_drop (by rw [hd]; simp)
        simpa only [List.take_succ_cons,List.take_zero,List.sum_cons,List.sum_nil,add_zero] using bounded a mem
    dsimp [f]
    linarith
  obtain ⟨I,sub,card,good⟩ := positive_path_cuts l.length K f u up (by simp [f])
    (by simpa only [f,List.take_length] using total) step
  refine ⟨I,sub,card,?_⟩
  intro i hi j hj
  have il : i≤l.length := Nat.le_of_lt (mem_range.mp (sub hi))
  rw [List.rotate_eq_drop_append_take il]
  by_cases ij : j≤l.length-i
  · rw [List.take_append_of_le_length (by simpa only [List.length_drop] using ij)]
    have criterion := good i hi (i+j) (by omega)
    rw [if_neg (by omega : ¬i+j < i),add_zero] at criterion
    have sum := congrArg (fun w : List ℝ => w.sum) (List.take_add (l:=l) (i:=i) (j:=j))
    rw [List.sum_append] at sum
    dsimp [f] at criterion
    linarith
  · let k := j-(l.length-i)
    have kl : k ≤ i := by dsimp [k]; omega
    rw [List.take_append,List.take_of_length_le (by simp only [List.length_drop]; omega),
      List.sum_append,List.length_drop,List.take_take,min_eq_left kl]
    have sum := List.sum_take_add_sum_drop l i
    have criterion := good i hi k (by omega)
    dsimp [f] at criterion
    by_cases ki : k < i
    · rw [if_pos ki] at criterion
      simp only [List.take_length] at criterion
      change 0≤(l.drop i).sum+(l.take k).sum
      linarith
    · have equal : k=i := by omega
      rw [if_neg ki,equal] at criterion
      have positive : 0≤l.sum := (mul_nonneg (by positivity : (0:ℝ)≤K) up.le).trans total
      change 0≤(l.drop i).sum+(l.take k).sum
      rw [equal]
      linarith

theorem criticalWords_many_rotations (n m K : Nat) (hK : (K:ℝ)≤criticalTheta*n-m) :
    K*n.choose m≤n*(criticalWords n m).card := by
  classical
  let all := binaryWords n m
  let good := criticalWords n m
  let fiber (w : List Bool) := (range n).filter (fun i => criticalFrom 0 (w.rotate i))
  have enough (w : List Bool) (hw : w∈all) : K≤(fiber w).card := by
    obtain ⟨hl,hc⟩ := (binaryWords_mem n m w).mp hw
    let l := w.map (fun b => if b then criticalTheta-1 else criticalTheta)
    have total : (K:ℝ)*1≤l.sum := by
      change (K:ℝ)*1≤criticalBalance w
      rw [criticalBalance_count,hl,hc]
      linarith
    have bounded : ∀ x∈l, x≤(1:ℝ) := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith [criticalTheta_bounds.2]
    obtain ⟨I,sub,card,valid⟩ := list_positive_cuts l K 1 (by norm_num) total bounded
    have subset : I⊆fiber w := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨?_,?_⟩
      · simpa only [l,List.length_map,hl] using sub hi
      · intro j hj
        have jb : j≤l.length := by
          simp only [List.length_rotate,mem_range,Nat.lt_succ_iff] at hj
          simpa only [l,List.length_map] using hj
        have h := valid i hi j jb
        simpa only [l,criticalBalance,List.map_rotate,List.map_take,neg_zero] using h
    rw [←card]
    exact card_le_card subset
  have each (i : Nat) : (all.filter (fun w => criticalFrom 0 (w.rotate i))).card≤good.card := by
    have sub : ((all.filter (fun w => criticalFrom 0 (w.rotate i))).image (fun w => w.rotate i))⊆good := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨ha,hg⟩ := mem_filter.mp hw
      have props := (binaryWords_mem n m w).mp ha
      apply mem_filter.mpr
      refine ⟨(binaryWords_mem n m _).mpr ⟨?_,?_⟩,hg⟩
      · simpa only [List.length_rotate] using props.1
      · exact ((w.rotate_perm i).count_eq true).trans props.2
    have card := card_le_card sub
    rwa [card_image_of_injective _ (List.rotate_injective i)] at card
  calc
    K*n.choose m=∑ _w∈all, K := by simp [all,binaryWords_card,Nat.mul_comm]
    _ ≤ ∑ w∈all, (fiber w).card := sum_le_sum enough
    _ = ∑ i∈range n, (all.filter (fun w => criticalFrom 0 (w.rotate i))).card := by
      simp only [fiber,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _i∈range n, good.card := sum_le_sum (fun i _ => each i)
    _ = n*good.card := by simp

end
end WAVLTree
