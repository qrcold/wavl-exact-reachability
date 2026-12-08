import WAVLTree.ReplayBinomialKernel

namespace WAVLTree
noncomputable section
open Finset

theorem replayKernel_finite_sum_le (s : ℝ) (hs : 0<s) (n : Nat) (F : Finset Int) :
    (∑ k∈F,replayKernel s n k)≤1 := by
  let support : Finset Int := (range (n+1)).image (fun j : Nat => (j:Int))
  have zero : ∀ k, k∉support → replayKernel s n k=0 := by
    intro k hk
    by_cases neg : k<0
    · exact replayKernel_negative s n k neg
    · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤k)
      have outside : n<j := by
        by_contra hn
        apply hk
        exact mem_image.mpr ⟨j,by simp only [mem_range]; omega,rfl⟩
      exact replayKernel_support s hs n j (by omega)
  have all : (∑ k∈F∪support,replayKernel s n k)=∑ k∈support,replayKernel s n k := by
    symm
    apply sum_subset (subset_union_right)
    intro k hk ho
    exact zero k ho
  have norm : (∑ k∈support,replayKernel s n k)=1 := by
    rw [show support=(range (n+1)).image (fun j : Nat => (j:Int)) from rfl,
      sum_image (by intro a ha b hb e; exact Int.ofNat_inj.mp e),replayKernel_sum s hs n]
  calc
    _ ≤ ∑ k∈F∪support,replayKernel s n k :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun k _ _ => replayKernel_nonneg s hs n k)
    _ = 1 := all.trans norm

theorem replayKernel_translated_sum (s : ℝ) (hs : 0<s) (n m : Nat) (k : Int) :
    (∑ j∈range (m+1),replayKernel s n (k-j))≤1 := by
  have h := replayKernel_finite_sum_le s hs n ((range (m+1)).image (fun j : Nat => k-j))
  rwa [sum_image (by intro a ha b hb e; exact Int.ofNat_inj.mp (sub_right_inj.mp e))] at h

theorem replayKernel_le_one (s : ℝ) (hs : 0<s) (n : Nat) (k : Int) : replayKernel s n k≤1 := by
  simpa only [sum_singleton] using replayKernel_finite_sum_le s hs n {k}

/-- The ordinary binomial convolution, proved from the same Pascal replay. -/
theorem replayKernel_convolution (s : ℝ) (hs : 0<s) (n m : Nat) (k : Int) :
    replayKernel s (n+m) k=
      ∑ j∈range (m+1),replayKernel s m j*replayKernel s n (k-j) := by
  induction m generalizing k with
  | zero => simp [replayKernel]
  | succ m ih =>
      have left : (∑ j∈range (m+1+1),replayKernel s m j*replayKernel s n (k-j))=
          ∑ j∈range (m+1),replayKernel s m j*replayKernel s n (k-j) := by
        rw [sum_range_succ,replayKernel_support s hs m ((m+1:Nat):Int) (by omega)]
        simp
      have right : (∑ j∈range (m+1+1),replayKernel s m ((j:Int)-1)*replayKernel s n (k-j))=
          ∑ j∈range (m+1),replayKernel s m j*replayKernel s n ((k-1)-j) := by
        rw [sum_range_succ']
        norm_num only [Nat.cast_zero,zero_sub,replayKernel_negative s m (-1) (by norm_num),zero_mul,add_zero]
        apply sum_congr rfl
        intro j hj
        have one : ((j+1:Nat):Int)-1=j := by omega
        have two : k-((j+1:Nat):Int)=(k-1)-j := by omega
        rw [one,two]
      calc
        _ = ((∑ j∈range (m+1),replayKernel s m j*replayKernel s n (k-j))+
            s*(∑ j∈range (m+1),replayKernel s m j*replayKernel s n ((k-1)-j)))/(1+s) := by
          rw [Nat.add_succ,replayKernel,ih,ih]
        _ = ((∑ j∈range (m+1+1),replayKernel s m j*replayKernel s n (k-j))+
            s*(∑ j∈range (m+1+1),replayKernel s m ((j:Int)-1)*replayKernel s n (k-j)))/(1+s) := by
          rw [left,right]
        _ = _ := by
          rw [mul_sum,←sum_add_distrib,sum_div]
          apply sum_congr rfl
          intro j hj
          rw [replayKernel]
          ring

theorem replayKernel_block_minimum (s : ℝ) (hs : 0<s) (m : Nat) :
    ∃ μ : ℝ, 0<μ ∧ (m+1:ℝ)*μ≤1 ∧
      ∀ j∈range (m+1), μ≤replayKernel s m j := by
  obtain ⟨j,hj,small⟩ := exists_min_image (range (m+1)) (fun j => replayKernel s m j)
    (by exact ⟨0,by simp⟩)
  refine ⟨replayKernel s m j,replayKernel_positive s hs m j (by simpa only [mem_range,Nat.lt_succ_iff] using hj),?_,small⟩
  have bound := sum_le_sum small
  simpa only [sum_const,card_range,nsmul_eq_mul,replayKernel_sum s hs m,Nat.cast_add,Nat.cast_one] using bound

/-- A full positive block forces dispersion. This is a uniform estimate
for every replay endpoint, not a fixed-index limit. -/
theorem replayKernel_block_contraction (s : ℝ) (hs : 0<s) (n m : Nat) (k : Int)
    (μ M : ℝ) (hμ : 0≤μ) (floor : ∀ j∈range (m+1), μ≤replayKernel s m j)
    (bound : ∀ i : Int, replayKernel s n i≤M) :
    replayKernel s (n+m) k≤μ+(1-(m+1:ℝ)*μ)*M := by
  rw [replayKernel_convolution s hs n m k]
  have sumBound := replayKernel_translated_sum s hs n m k
  have remainder :
      (∑ j∈range (m+1),(replayKernel s m j-μ)*replayKernel s n (k-j))≤
      (∑ j∈range (m+1),(replayKernel s m j-μ))*M := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (bound _) (sub_nonneg.mpr (floor j hj))
  have normalized : (∑ j∈range (m+1),(replayKernel s m j-μ))=1-(m+1:ℝ)*μ := by
    rw [sum_sub_distrib,replayKernel_sum s hs m]
    simp
  rw [normalized] at remainder
  have identity :
      (∑ j∈range (m+1),replayKernel s m j*replayKernel s n (k-j))=
      μ*(∑ j∈range (m+1),replayKernel s n (k-j))+
      (∑ j∈range (m+1),(replayKernel s m j-μ)*replayKernel s n (k-j)) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  rw [identity]
  nlinarith [mul_le_mul_of_nonneg_left sumBound hμ]

end
end WAVLTree
