import WAVLTree.CenteredWordSegments
import WAVLTree.BinomialMassGlobal

namespace WAVLTree
noncomputable section
open Finset

def centeredWordUniverse : Nat→Finset (List Bool)
  | 0 => {[]}
  | n+1 => (centeredWordUniverse n).image (false::·) ∪ (centeredWordUniverse n).image (true::·)

theorem centeredWordUniverse_mem (n : Nat) (w : List Bool) :
    w∈centeredWordUniverse n ↔w.length=n := by
  induction n generalizing w with
  | zero => simp [centeredWordUniverse]
  | succ n ih => cases w with
    | nil => simp [centeredWordUniverse]
    | cons bit w => cases bit <;> simp [centeredWordUniverse,ih]

theorem centeredWordPrefixes_subset_universe (p : ℝ) (hp : 0<p) (n : Nat) (b : ℝ) (bp : 0≤b) :
    centeredWordPrefixes p n b⊆centeredWordUniverse n := by
  intro w hw
  exact (centeredWordUniverse_mem n w).mpr ((centeredWordPrefixes_mem p hp n b bp w).mp hw).1

theorem centeredWordUniverse_count_fiber (n k : Nat) :
    (centeredWordUniverse n).filter (fun w => w.count true=k)=binaryWords n k := by
  classical
  ext w
  simp only [Finset.mem_filter,centeredWordUniverse_mem,binaryWords_mem]

theorem centeredWordUniverse_split_sum (n m : Nat) (f : List Bool→ℝ) :
    (∑ w∈centeredWordUniverse (n+m),f w)=
      ∑ u∈centeredWordUniverse n,∑ v∈centeredWordUniverse m,f (u++v) := by
  classical
  rw [←sum_product' (centeredWordUniverse n) (centeredWordUniverse m) (fun u v => f (u++v))]
  symm
  apply sum_bij (fun pair _ => pair.1++pair.2)
  · intro pair hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    rw [centeredWordUniverse_mem] at hu hv ⊢
    simp only [List.length_append,hu,hv]
  · intro a ha b hb equal
    obtain ⟨al,ar⟩ := mem_product.mp ha
    obtain ⟨bl,br⟩ := mem_product.mp hb
    have len := ((centeredWordUniverse_mem n a.1).mp al).trans ((centeredWordUniverse_mem n b.1).mp bl).symm
    have split := List.append_inj equal len
    exact Prod.ext split.1 split.2
  · intro w hw
    have len := (centeredWordUniverse_mem (n+m) w).mp hw
    refine ⟨(w.take n,w.drop n),mem_product.mpr ⟨?_,?_⟩,List.take_append_drop n w⟩
    · apply (centeredWordUniverse_mem n _).mpr
      simp only [List.length_take,len,min_eq_left (by omega : n≤n+m)]
    · apply (centeredWordUniverse_mem m _).mpr
      simp only [List.length_drop,len,Nat.add_sub_cancel_left]
  · intro pair hp
    rfl

theorem centeredWordUniverse_weighted_split (p : ℝ) (n m : Nat) (f : List Bool→ℝ) :
    (∑ w∈centeredWordUniverse (n+m),centeredWordProbability p w*f w)=
      ∑ u∈centeredWordUniverse n,centeredWordProbability p u*
        ∑ v∈centeredWordUniverse m,centeredWordProbability p v*f (u++v) := by
  rw [centeredWordUniverse_split_sum]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [centeredWordProbability_append]
  ring

theorem centeredWordUniverse_mass (p : ℝ) (n : Nat) :
    (∑ w∈centeredWordUniverse n,centeredWordProbability p w)=1 := by
  induction n with
  | zero => simp [centeredWordUniverse,centeredWordProbability]
  | succ n ih =>
    rw [centeredWordUniverse,sum_union (ballotPrefixes_disjoint _ _),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2)]
    change (∑ w∈centeredWordUniverse n,(1-p)*centeredWordProbability p w)+
      (∑ w∈centeredWordUniverse n,p*centeredWordProbability p w)=1
    rw [←mul_sum,←mul_sum,ih]
    ring

theorem centeredWordProbability_nonnegative (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (w : List Bool) :
    0≤centeredWordProbability p w := by
  rw [centeredWordProbability_counts]
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

theorem centeredWordUniverse_class_mass (p : ℝ) (n k : Nat) :
    (∑ w∈binaryWords n k,centeredWordProbability p w)=(n.choose k:ℝ)*p^k*(1-p)^(n-k) := by
  classical
  have each (w : List Bool) (hw : w∈binaryWords n k) :
      centeredWordProbability p w=p^k*(1-p)^(n-k) := by
    obtain ⟨hl,hc⟩ := (binaryWords_mem n k w).mp hw
    have total := bool_count_total w
    have falseCount : w.count false=n-k := by omega
    rw [centeredWordProbability_counts,hc,falseCount]
  rw [sum_congr rfl each]
  simp only [sum_const,nsmul_eq_mul,binaryWords_card,Nat.cast_mul]
  ring

/-- Fixed-size words can be regrouped by their exact number of negative
increments; no endpoint count is dropped in this finite identity. -/
theorem centeredWordUniverse_count_sum (p : ℝ) (n : Nat) (g : Nat→ℝ) :
    (∑ w∈centeredWordUniverse n,centeredWordProbability p w*g (w.count true))=
      ∑ k∈range (n+1),(n.choose k:ℝ)*p^k*(1-p)^(n-k)*g k := by
  classical
  have maps (w : List Bool) (hw : w∈centeredWordUniverse n) : w.count true∈range (n+1) := by
    have len := (centeredWordUniverse_mem n w).mp hw
    have counts := bool_count_total w
    simp only [Finset.mem_range]
    omega
  have grouped := sum_fiberwise_of_maps_to maps (fun w => centeredWordProbability p w*g (w.count true))
  rw [←grouped]
  apply sum_congr rfl
  intro k hk
  rw [centeredWordUniverse_count_fiber]
  have each (w : List Bool) (hw : w∈binaryWords n k) :
      centeredWordProbability p w*g (w.count true)=centeredWordProbability p w*g k := by
    rw [((binaryWords_mem n k w).mp hw).2]
  rw [sum_congr rfl each,←sum_mul,centeredWordUniverse_class_mass]

end
end WAVLTree
