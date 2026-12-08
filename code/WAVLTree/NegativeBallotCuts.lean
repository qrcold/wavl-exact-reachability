import WAVLTree.PositiveBallotCuts

namespace WAVLTree
noncomputable section
open Finset

theorem negative_path_cut_packing (n q : Nat) (qp : 0<q) (f : Nat→ℝ) (negative : f n<0)
    (I : Finset Nat) (inside : I⊆range n)
    (forward : ∀ i∈I, ∀ k ≤ n, i ≤ k → k-i≤n-q → f i≤f k)
    (backward : ∀ i∈I, ∀ k ≤ i, n-i+k ≤ n-q → f i≤f k+f n) :
    I.card≤2*q := by
  classical
  by_cases empty : I=∅
  · simp [empty]
  have nonempty : I.Nonempty := nonempty_iff_ne_empty.mpr empty
  let a := I.min' nonempty
  have member : a∈I := min'_mem _ _
  have aBound : a<n := mem_range.mp (inside member)
  have covered : I⊆Ico a (a+q) ∪ Ico (n-q) n := by
    intro j hj
    have aj : a ≤ j := min'_le _ _ hj
    have jn : j<n := mem_range.mp (inside hj)
    by_cases low : j<a+q
    · exact mem_union_left _ (mem_Ico.mpr ⟨aj,low⟩)
    · have gap : q≤j-a := by omega
      have far : n-q<j-a := by
        by_contra bad
        have right := forward a member j (by omega) aj (le_of_not_gt bad)
        have left := backward j hj a aj (by omega)
        linarith
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,jn⟩)
  calc
    I.card ≤ (Ico a (a+q) ∪ Ico (n-q) n).card := card_le_card covered
    _ ≤ (Ico a (a+q)).card+(Ico (n-q) n).card := card_union_le _ _
    _ ≤ 2*q := by simp only [Nat.card_Ico]; omega

theorem rotation_forward_prefix (l : List ℝ) (i k : Nat) (ik : i ≤ k) (kn : k≤l.length) :
    ((l.rotate i).take (k-i)).sum=(l.take k).sum-(l.take i).sum := by
  rw [List.rotate_eq_drop_append_take (by omega),List.take_append_of_le_length
    (by simp only [List.length_drop]; omega)]
  have sum := congrArg (fun w : List ℝ => w.sum) (List.take_add (l:=l) (i:=i) (j:=k-i))
  rw [show i+(k-i)=k by omega,List.sum_append] at sum
  linarith

theorem rotation_backward_prefix (l : List ℝ) (i k : Nat) (ki : k ≤ i) (il : i≤l.length) :
    ((l.rotate i).take (l.length-i+k)).sum=
      l.sum-(l.take i).sum+(l.take k).sum := by
  rw [List.rotate_eq_drop_append_take il,List.take_append,
    List.take_of_length_le (by simp only [List.length_drop]; omega),List.sum_append,List.length_drop]
  rw [show l.length-i+k-(l.length-i)=k by omega,List.take_take,min_eq_left ki]
  have sum := List.sum_take_add_sum_drop l i
  linarith

/-- A negative-total cyclic path has at most 2q rotations whose first
length-q increments all have nonnegative prefix sums. -/
theorem negative_total_few_long_rotations (l : List ℝ) (q : Nat) (qp : 0<q) (negative : l.sum<0) :
    ((range l.length).filter (fun i => ∀ j≤l.length-q,
      0≤((l.rotate i).take j).sum)).card≤2*q := by
  classical
  let I := (range l.length).filter (fun i => ∀ j≤l.length-q,0≤((l.rotate i).take j).sum)
  apply negative_path_cut_packing l.length q qp (fun i => (l.take i).sum)
    (by simpa only [List.take_length] using negative) I (filter_subset _ _)
  · intro i hi k kn ik bound
    have good := (mem_filter.mp hi).2 (k-i) bound
    rw [rotation_forward_prefix l i k ik kn] at good
    linarith
  · intro i hi k ki bound
    have il : i≤l.length := Nat.le_of_lt (mem_range.mp (mem_filter.mp hi).1)
    have good := (mem_filter.mp hi).2 (l.length-i+k) bound
    rw [rotation_backward_prefix l i k ki il] at good
    simp only [List.take_length]
    linarith

def criticalLongWords (N m q : Nat) : Finset (List Bool) := by
  classical
  exact (binaryWords N m).filter (fun w => ∀ j≤N-q,0≤criticalBalance (w.take j))

/-- The negative-total cut packing bound is transferred to the SAME
binary words and critical prefix increments used in the real target. -/
theorem criticalLongWords_rotation_upper (N m q : Nat) (qp : 0<q)
    (negative : criticalTheta*N<(m:ℝ)) :
    N*(criticalLongWords N m q).card≤2*q*N.choose m := by
  classical
  let all := binaryWords N m
  let property (w : List Bool) := ∀ j≤N-q,0≤criticalBalance (w.take j)
  let fiber (w : List Bool) := (range N).filter (fun i => property (w.rotate i))
  have few (w : List Bool) (hw : w∈all) : (fiber w).card≤2*q := by
    obtain ⟨hl,hc⟩ := (binaryWords_mem N m w).mp hw
    let l := w.map (fun b => if b then criticalTheta-1 else criticalTheta)
    have total : l.sum<0 := by
      change criticalBalance w<0
      rw [criticalBalance_count,hl,hc]
      linarith
    have bound := negative_total_few_long_rotations l q qp total
    simpa only [l,List.length_map,hl,List.map_rotate,List.map_take,fiber,property,criticalBalance] using bound
  have each (i : Nat) (hi : i∈range N) :
      (all.filter (fun w => property (w.rotate i))).card=(criticalLongWords N m q).card := by
    apply card_bij (fun w _ => w.rotate i)
    · intro w hw
      obtain ⟨ha,hg⟩ := mem_filter.mp hw
      obtain ⟨hl,hc⟩ := (binaryWords_mem N m w).mp ha
      apply mem_filter.mpr
      exact ⟨(binaryWords_mem N m _).mpr ⟨by simpa only [List.length_rotate] using hl,
        ((w.rotate_perm i).count_eq true).trans hc⟩,hg⟩
    · intro a ha b hb equal
      exact List.rotate_injective i equal
    · intro v hv
      obtain ⟨ha,hg⟩ := mem_filter.mp hv
      obtain ⟨hl,hc⟩ := (binaryWords_mem N m v).mp ha
      let w := v.rotate (N-i)
      have inverse : w.rotate i=v := by
        dsimp [w]
        rw [List.rotate_rotate,show N-i+i=N by have h:=mem_range.mp hi; omega,←hl,List.rotate_length]
      refine ⟨w,?_,inverse⟩
      apply mem_filter.mpr
      constructor
      · apply (binaryWords_mem N m w).mpr
        exact ⟨by simpa only [w,List.length_rotate] using hl,
          ((v.rotate_perm (N-i)).count_eq true).trans hc⟩
      · change property (w.rotate i)
        rw [inverse]
        exact hg
  calc
    N*(criticalLongWords N m q).card=
        ∑ _i∈range N, (criticalLongWords N m q).card := by simp
    _ = ∑ i∈range N, (all.filter (fun w => property (w.rotate i))).card :=
      sum_congr rfl (fun i hi => (each i hi).symm)
    _ = ∑ w∈all, (fiber w).card := by
      simp only [fiber,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _w∈all, 2*q := sum_le_sum few
    _ = 2*q*N.choose m := by simp [all,binaryWords_card,Nat.mul_comm,Nat.mul_assoc]

/-- Appending an arbitrary fixed-count suffix gives an injective family
of long-legal prefixes. This is an exact finite combinatorial comparison. -/
theorem criticalWords_append_bound (n m q k : Nat) :
    (criticalWords n m).card*q.choose k≤(criticalLongWords (n+q) (m+k) q).card := by
  classical
  let pairs := (criticalWords n m) ×ˢ (binaryWords q k)
  let join (v : List Bool×List Bool) := v.1++v.2
  have injective : Set.InjOn join ↑pairs := by
    intro a ha b hb equal
    have pa := mem_product.mp ha
    have pb := mem_product.mp hb
    have al := ((binaryWords_mem n m a.1).mp (mem_filter.mp pa.1).1).1
    have bl := ((binaryWords_mem n m b.1).mp (mem_filter.mp pb.1).1).1
    have e := List.append_inj equal (al.trans bl.symm)
    exact Prod.ext e.1 e.2
  have subset : pairs.image join⊆criticalLongWords (n+q) (m+k) q := by
    intro w hw
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨pa,good⟩ := mem_filter.mp ha
    obtain ⟨al,ac⟩ := (binaryWords_mem n m a).mp pa
    obtain ⟨bl,bc⟩ := (binaryWords_mem q k b).mp hb
    change criticalFrom 0 a at good
    apply mem_filter.mpr
    constructor
    · apply (binaryWords_mem (n+q) (m+k) _).mpr
      simp only [join,List.length_append,List.count_append,al,ac,bl,bc,Prod.fst,Prod.snd]
      trivial
    · intro j hj
      have bound : j≤a.length := by omega
      change 0≤criticalBalance ((a++b).take j)
      rw [List.take_append_of_le_length bound]
      have h := good j (mem_range.mpr (by omega))
      simpa only [neg_zero] using h
  have card := card_le_card subset
  rw [card_image_of_injOn injective,card_product,binaryWords_card] at card
  exact card

/-- The suffix is chosen only to make the total negative; there is no
searched numerical certificate or asymptotic extrapolation. -/
theorem criticalWords_negative_suffix_upper (n m q k : Nat) (qp : 0<q)
    (negative : criticalTheta*(n+q)<(m+k:Nat)) :
    (n+q)*(criticalWords n m).card*q.choose k≤2*q*(n+q).choose (m+k) := by
  have append := criticalWords_append_bound n m q k
  have scale := Nat.mul_le_mul_left (n+q) append
  have upper := criticalLongWords_rotation_upper (n+q) (m+k) q qp (by simpa only [Nat.cast_add] using negative)
  nlinarith only [scale,upper]

end
end WAVLTree
