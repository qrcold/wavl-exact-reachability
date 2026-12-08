import WAVLTree.GlobalReplayTail

namespace WAVLTree
noncomputable section
open Finset

/-- Lower-tail mass of the SAME normalized replay binomial. -/
def replayCDF (s : ℝ) (n k : Nat) : ℝ := ∑ j∈range k,replayKernel s n j

theorem replayCDF_nonnegative (s : ℝ) (hs : 0<s) (n k : Nat) : 0≤replayCDF s n k :=
  Finset.sum_nonneg (fun j _ => replayKernel_nonneg s hs n j)

theorem replayCDF_le_one (s : ℝ) (hs : 0<s) (n k : Nat) : replayCDF s n k≤1 :=
  replayKernel_partial_sum s hs n k

theorem replayCDF_index_mono (s : ℝ) (hs : 0<s) (n : Nat) {k l : Nat} (h : k≤l) :
    replayCDF s n k≤replayCDF s n l :=
  Finset.sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ => replayKernel_nonneg s hs n j)

theorem replayCDF_succ (s : ℝ) (n k : Nat) :
    replayCDF s n (k+1)=replayCDF s n k+replayKernel s n k := by
  exact Finset.sum_range_succ _ k

theorem replayCDF_pascal (s : ℝ) (hs : 0<s) (n k : Nat) :
    replayCDF s (n+1) (k+1)=(replayCDF s n (k+1)+s*replayCDF s n k)/(1+s) := by
  unfold replayCDF
  simp_rw [replayKernel]
  rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum]
  congr 2
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_sub,replayKernel_negative s n (-1) (by norm_num),zero_add]
  simp only [add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  omega

theorem replayCDF_time_step (s : ℝ) (hs : 0<s) (n k : Nat) :
    replayCDF s (n+1) k≤replayCDF s n k := by
  cases k with
  | zero => simp [replayCDF]
  | succ k =>
    rw [replayCDF_pascal s hs]
    apply (div_le_iff₀ (by positivity : 0<1+s)).mpr
    have h := mul_le_mul_of_nonneg_left
      (replayCDF_index_mono s hs n (Nat.le_succ k)) hs.le
    nlinarith only [h]

theorem replayCDF_time_mono (s : ℝ) (hs : 0<s) {n m : Nat} (h : n≤m) (k : Nat) :
    replayCDF s m k≤replayCDF s n k := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (replayCDF_time_step s hs m k).trans ih

theorem replayKernel_antidiagonal_step (s : ℝ) (hs : 0<s) (n m k l : Nat)
    (hn : n≤m) (hk : l<k) :
    replayKernel s n k+replayCDF s m (l+1)≤replayCDF s n (k+1) := by
  have time := replayCDF_time_mono s hs hn (l+1)
  have index := replayCDF_index_mono s hs n (show l+1≤k by omega)
  rw [replayCDF_succ s n k]
  linarith

/-- Along an antidiagonal, the replay point events are disjoint: trials
increase while the required number of successes strictly decreases. -/
theorem replayKernel_antidiagonal_sum (s : ℝ) (hs : 0<s) (M K : Nat→Nat) (d : Nat)
    (hm : ∀ i<d,M i≤M (i+1)) (hk : ∀ i<d,K (i+1)<K i) :
    (∑ i∈range (d+1),replayKernel s (M i) (K i))≤1 := by
  have core : ∀ d (M K : Nat→Nat),
      (∀ i<d,M i≤M (i+1)) → (∀ i<d,K (i+1)<K i) →
      (∑ i∈range (d+1),replayKernel s (M i) (K i))≤replayCDF s (M 0) (K 0+1) := by
    intro n
    induction n with
    | zero =>
      intro M K hm hk
      simp only [zero_add,Finset.sum_range_one]
      rw [replayCDF_succ]
      linarith [replayCDF_nonnegative s hs (M 0) (K 0)]
    | succ n ih =>
      intro M K hm hk
      have tail := ih (fun i => M (i+1)) (fun i => K (i+1))
        (by intro i hi; exact hm (i+1) (by omega))
        (by intro i hi; exact hk (i+1) (by omega))
      have first := replayKernel_antidiagonal_step s hs (M 0) (M 1) (K 0) (K 1)
        (hm 0 (by omega)) (hk 0 (by omega))
      rw [Finset.sum_range_succ']
      simp only [zero_add] at tail first ⊢
      linarith
  exact (core d M K hm hk).trans (replayCDF_le_one s hs (M 0) (K 0+1))

end
end WAVLTree
