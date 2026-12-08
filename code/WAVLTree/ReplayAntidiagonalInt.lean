import WAVLTree.ReplayAntidiagonal
import WAVLTree.StrictReplayCutoffLocal

namespace WAVLTree
noncomputable section
open Finset

def replayIntCDF (s : ℝ) (n : Nat) (k : Int) : ℝ := replayCDF s n (k+1).toNat

theorem replayIntCDF_le_one (s : ℝ) (hs : 0<s) (n : Nat) (k : Int) : replayIntCDF s n k≤1 :=
  replayCDF_le_one s hs n _

theorem replayKernel_antidiagonal_int_step (s : ℝ) (hs : 0<s) (n m : Nat) (k l : Int)
    (hn : n≤m) (hk : l<k) :
    replayKernel s n k+replayIntCDF s m l≤replayIntCDF s n k := by
  by_cases positive : 0≤k
  · obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le positive
    have index : (l+1).toNat≤j := by omega
    have time := replayCDF_time_mono s hs hn (l+1).toNat
    have threshold := replayCDF_index_mono s hs n index
    have cast : ((j:Int)+1).toNat=j+1 := by omega
    simp only [replayIntCDF,cast]
    rw [replayCDF_succ]
    linarith only [time,threshold]
  · have k0 : (k+1).toNat=0 := by omega
    have l0 : (l+1).toNat=0 := by omega
    simp [replayKernel_negative s n k (by omega),replayIntCDF,k0,l0,replayCDF]

theorem replayKernel_antidiagonal_int_sum (s : ℝ) (hs : 0<s) (M : Nat→Nat) (K : Nat→Int) (d : Nat)
    (hm : ∀ i<d,M i≤M (i+1)) (hk : ∀ i<d,K (i+1)<K i) :
    (∑ i∈range (d+1),replayKernel s (M i) (K i))≤1 := by
  have core : ∀ d (M : Nat→Nat) (K : Nat→Int),
      (∀ i<d,M i≤M (i+1)) → (∀ i<d,K (i+1)<K i) →
      (∑ i∈range (d+1),replayKernel s (M i) (K i))≤replayIntCDF s (M 0) (K 0) := by
    intro n
    induction n with
    | zero =>
      intro M K hm hk
      simp only [zero_add,sum_range_one]
      by_cases positive : 0≤K 0
      · obtain ⟨k,equal⟩ := Int.eq_ofNat_of_zero_le positive
        rw [equal]
        have cast : ((k:Int)+1).toNat=k+1 := by omega
        simp only [replayIntCDF,cast]
        rw [replayCDF_succ]
        linarith [replayCDF_nonnegative s hs (M 0) k]
      · rw [replayKernel_negative s (M 0) (K 0) (by omega)]
        exact replayCDF_nonnegative s hs _ _
    | succ n ih =>
      intro M K hm hk
      have tail := ih (fun i => M (i+1)) (fun i => K (i+1))
        (by intro i hi; exact hm (i+1) (by omega))
        (by intro i hi; exact hk (i+1) (by omega))
      have first := replayKernel_antidiagonal_int_step s hs (M 0) (M 1) (K 0) (K 1)
        (hm 0 (by omega)) (hk 0 (by omega))
      rw [sum_range_succ']
      simp only [zero_add] at tail first ⊢
      linarith only [tail,first]
  exact (core d M K hm hk).trans (replayIntCDF_le_one s hs (M 0) (K 0))

end
end WAVLTree
