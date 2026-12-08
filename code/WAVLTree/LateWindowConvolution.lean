import WAVLTree.CenteredPositiveCuts

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

theorem centeredEndpointConditions_reverse (p b y : ℝ) (w : List Bool) :
    (centeredWordFrom p b w ∧ b+centeredWordBalance p w=y) ↔
      (centeredWordFrom (1-p) y (centeredDualReverse w) ∧
        y+centeredWordBalance (1-p) (centeredDualReverse w)=b) := by
  have balance : centeredWordBalance (1-p) (centeredDualReverse w)=-centeredWordBalance p w := by
    rw [centeredDualReverse,centeredWordBalance_dual,centeredWordBalance_reverse]
  constructor
  · rintro ⟨good,endpoint⟩
    have reverse := centeredWordFrom_reverse_dual p b w good
    rw [endpoint] at reverse
    exact ⟨reverse,by rw [balance]; linarith only [endpoint]⟩
  · rintro ⟨good,endpoint⟩
    have reverse := centeredWordFrom_reverse_dual (1-p) y (centeredDualReverse w) good
    rw [endpoint,sub_sub_cancel,show (centeredDualReverse w).reverse.map Bool.not=w from
      centeredDualReverse_involution w] at reverse
    exact ⟨reverse,by rw [balance] at endpoint; linarith only [endpoint]⟩

theorem centeredEndpointMass_reverse (p : ℝ) (n : Nat) (b y : ℝ) :
    centeredEndpointMass p n b y 0=centeredEndpointMass (1-p) n y b 0 := by
  have transform := centeredWordUniverse_dual_sum p n (fun w =>
    if centeredWordFrom (1-p) y w ∧ b≤y+centeredWordBalance (1-p) w ∧
      y+centeredWordBalance (1-p) w≤b+0 then (1:ℝ) else 0)
  unfold centeredEndpointMass
  simp only [Nat.cast_zero]
  rw [←transform]
  apply sum_congr rfl
  intro w hw
  have conditions := centeredEndpointConditions_reverse p b y w
  have eqv : (centeredWordFrom p b w ∧ y≤b+centeredWordBalance p w ∧ b+centeredWordBalance p w≤y+0) ↔
      (centeredWordFrom (1-p) y (centeredDualReverse w) ∧ b≤y+centeredWordBalance (1-p) (centeredDualReverse w) ∧
        y+centeredWordBalance (1-p) (centeredDualReverse w)≤b+0) := by
    constructor
    · rintro ⟨good,lo,hi⟩
      obtain ⟨reverse,ending⟩ := conditions.mp ⟨good,by linarith only [lo,hi]⟩
      exact ⟨reverse,by linarith only [ending],by linarith only [ending]⟩
    · rintro ⟨good,lo,hi⟩
      obtain ⟨reverse,ending⟩ := conditions.mpr ⟨good,by linarith only [lo,hi]⟩
      exact ⟨reverse,by linarith only [ending],by linarith only [ending]⟩
  simp only [eqv]

theorem centeredGoodMass_shift_lower {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (n m : Nat)
    (b : ℝ) (bp : 0≤b) :
    centeredGoodMass p n m≤centeredEndpointMass p n b (b+p*n-m) 0 := by
  have subset : centeredWords p n m⊆centeredWordUniverse n := by
    intro w hw
    exact (centeredWordUniverse_mem n w).mpr ((binaryWords_mem n m w).mp (mem_filter.mp hw).1).1
  have bound : (∑ w∈centeredWords p n m,centeredWordProbability p w)≤
      ∑ w∈centeredWords p n m,centeredWordProbability p w*
        (if centeredWordFrom p b w ∧ b+p*n-m≤b+centeredWordBalance p w ∧
          b+centeredWordBalance p w≤b+p*n-m+0 then 1 else 0) := by
    apply sum_le_sum
    intro w hw
    obtain ⟨counts,good⟩ := mem_filter.mp hw
    obtain ⟨len,count⟩ := (binaryWords_mem n m w).mp counts
    have shifted := centeredWordFrom_monotone p w bp good
    have ending : b+centeredWordBalance p w=b+p*n-m := by rw [centeredWordBalance_count,len,count]; ring
    rw [if_pos ⟨shifted,by linarith only [ending],by linarith only [ending]⟩,mul_one]
  apply bound.trans
  unfold centeredEndpointMass
  simp only [Nat.cast_zero]
  apply sum_le_sum_of_subset_of_nonneg subset
  intro w hw hn
  apply mul_nonneg (centeredWordProbability_nonnegative p hp hp1 w)
  split_ifs <;> norm_num

/-- Exact sum over the shared early endpoint. It is the same two-barrier
word family, with no independent maximization of the two segments. -/
theorem lateWindowEndpointMass_convolution (e t : Nat) (A y : ℝ) :
    lateWindowEndpointMass e t A y=
      ∑ k∈range (e+1),centeredGoodMass criticalTheta e k*
        centeredEndpointMass criticalTheta t (criticalTheta*e-k+A) (y+A) 0 := by
  have split : lateWindowEndpointMass e t A y=
      ∑ u∈centeredWordUniverse e,centeredWordProbability criticalTheta u*
        (if centeredWordFrom criticalTheta 0 u then
          centeredEndpointMass criticalTheta t (centeredWordBalance criticalTheta u+A) (y+A) 0 else 0) := by
    unfold lateWindowEndpointMass
    rw [centeredWordUniverse_weighted_split]
    apply sum_congr rfl
    intro u hu
    have len := (centeredWordUniverse_mem e u).mp hu
    congr 1
    by_cases good : centeredWordFrom criticalTheta 0 u
    · rw [if_pos good]
      unfold centeredEndpointMass
      apply sum_congr rfl
      intro v hv
      have leg := lateWindowWordFrom_append e 0 A u v len
      simp only [zero_add] at leg
      have conditions : (lateWindowWordFrom e 0 A (u++v) ∧ centeredWordBalance criticalTheta (u++v)=y) ↔
          (centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
           y+A≤centeredWordBalance criticalTheta u+A+centeredWordBalance criticalTheta v ∧
           centeredWordBalance criticalTheta u+A+centeredWordBalance criticalTheta v≤y+A+0) := by
        rw [leg,centeredWordBalance_append]
        constructor
        · rintro ⟨⟨_,lateGood⟩,ending⟩
          exact ⟨lateGood,by linarith only [ending],by linarith only [ending]⟩
        · rintro ⟨lateGood,lo,hi⟩
          exact ⟨⟨good,lateGood⟩,by linarith only [lo,hi]⟩
      simp only [conditions,Nat.cast_zero]
    · rw [if_neg good]
      apply sum_eq_zero
      intro v hv
      have bad : ¬(lateWindowWordFrom e 0 A (u++v) ∧ centeredWordBalance criticalTheta (u++v)=y) := by
        intro legal
        exact good ((lateWindowWordFrom_append e 0 A u v len).mp legal.1).1
      simp only [if_neg bad,mul_zero]
  rw [split]
  have maps (w : List Bool) (hw : w∈centeredWordUniverse e) : w.count true∈range (e+1) := by
    have len := (centeredWordUniverse_mem e w).mp hw
    have total := bool_count_total w
    exact mem_range.mpr (by omega)
  have grouped := sum_fiberwise_of_maps_to maps (fun u => centeredWordProbability criticalTheta u*
    (if centeredWordFrom criticalTheta 0 u then centeredEndpointMass criticalTheta t
      (centeredWordBalance criticalTheta u+A) (y+A) 0 else 0))
  rw [←grouped]
  apply sum_congr rfl
  intro k hk
  rw [centeredWordUniverse_count_fiber]
  have each (u : List Bool) (hu : u∈binaryWords e k) :
      centeredWordProbability criticalTheta u*(if centeredWordFrom criticalTheta 0 u then
        centeredEndpointMass criticalTheta t (centeredWordBalance criticalTheta u+A) (y+A) 0 else 0)=
      (if centeredWordFrom criticalTheta 0 u then centeredWordProbability criticalTheta u else 0)*
        centeredEndpointMass criticalTheta t (criticalTheta*e-k+A) (y+A) 0 := by
    obtain ⟨len,count⟩ := (binaryWords_mem e k u).mp hu
    rw [centeredWordBalance_count,len,count]
    split_ifs <;> ring
  rw [sum_congr rfl each,←sum_mul,←sum_filter]
  rfl

end
end WAVLTree
