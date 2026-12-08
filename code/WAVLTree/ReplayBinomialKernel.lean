import WAVLTree.CriticalLengthIndex
import Mathlib.Data.Nat.Choose.Vandermonde

namespace WAVLTree
noncomputable section
open Finset

/-- The normalized coefficient in the genuine replay binomial. The integer
index only gives a convenient zero extension outside the coefficient range. -/
def replayKernel (s : ℝ) : Nat→Int→ℝ
  | 0,k => if k=0 then 1 else 0
  | n+1,k => (replayKernel s n k+s*replayKernel s n (k-1))/(1+s)

theorem replayKernel_negative (s : ℝ) (n : Nat) (k : Int) (hk : k<0) :
    replayKernel s n k=0 := by
  induction n generalizing k with
  | zero => simp [replayKernel,ne_of_lt hk]
  | succ n ih => rw [replayKernel,ih k hk,ih (k-1) (by omega)]; simp

theorem replayKernel_nat (s : ℝ) (hs : 0<s) (n k : Nat) :
    replayKernel s n k=(n.choose k:ℝ)*s^k/(1+s)^n := by
  have den : 1+s≠0 := by positivity
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp [replayKernel]
      | succ k =>
          have nz : ((k+1:Nat):Int)≠0 := by omega
          simp only [replayKernel,if_neg nz,Nat.choose_zero_succ,Nat.cast_zero,zero_mul,zero_div]
  | succ n ih =>
      cases k with
      | zero =>
          rw [replayKernel,ih]
          norm_num only [Nat.cast_zero,zero_sub]
          rw [replayKernel_negative s n (-1) (by norm_num)]
          simp only [Nat.choose_zero_right,pow_zero,mul_one,Nat.cast_one,mul_zero,add_zero]
          rw [pow_succ]
          field_simp
      | succ k =>
          have diff : ((k+1:Nat):Int)-1=k := by omega
          rw [replayKernel,diff,ih,ih,Nat.choose_succ_succ,pow_succ s k,pow_succ (1+s) n]
          push_cast
          field_simp
          <;> ring

theorem replayKernel_nonneg (s : ℝ) (hs : 0<s) (n : Nat) (k : Int) :
    0≤replayKernel s n k := by
  by_cases hk : 0≤k
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [replayKernel_nat s hs]
    positivity
  · rw [replayKernel_negative s n k (by omega)]

theorem replayKernel_support (s : ℝ) (hs : 0<s) (n : Nat) (k : Int) (hk : (n:Int)<k) :
    replayKernel s n k=0 := by
  have kp : 0≤k := by omega
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le kp
  rw [replayKernel_nat s hs,Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem replayKernel_positive (s : ℝ) (hs : 0<s) (n j : Nat) (hj : j≤n) :
    0<replayKernel s n j := by
  rw [replayKernel_nat s hs]
  have h := Nat.choose_pos hj
  positivity

theorem replayKernel_sum (s : ℝ) (hs : 0<s) (n : Nat) :
    (∑ j∈range (n+1),replayKernel s n j)=1 := by
  simp_rw [replayKernel_nat s hs]
  rw [←Finset.sum_div]
  have expansion : (∑ j∈range (n+1),(n.choose j:ℝ)*s^j)=(1+s)^n := by
    have h := add_pow s 1 n
    simp only [one_pow,mul_one] at h
    rw [add_comm s 1] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [expansion,div_self (by positivity)]

theorem replayKernel_partial_sum (s : ℝ) (hs : 0<s) (n l : Nat) :
    (∑ j∈range l,replayKernel s n j)≤1 := by
  by_cases small : l≤n+1
  · calc
      _ ≤ ∑ j∈range (n+1),replayKernel s n j :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_mono small)
          (fun j _ _ => replayKernel_nonneg s hs n j)
      _ = 1 := replayKernel_sum s hs n
  · have eq : (∑ j∈range l,replayKernel s n j)=
        ∑ j∈range (n+1),replayKernel s n j := by
      symm
      apply Finset.sum_subset (range_mono (by omega))
      intro j hj hn
      exact replayKernel_support s hs n j (by simp only [mem_range] at hn; omega)
    rw [eq,replayKernel_sum s hs n]

end
end WAVLTree
