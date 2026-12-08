import WAVLTree.BallotLabels
import Mathlib.Data.Nat.Choose.Sum

namespace WAVLTree

def binomialMeanTerm (m n j : Nat) : Nat :=
  (m+n).choose j*m^j*n^(m+n-j)

theorem binomialMeanTerm_ratio (m n j : Nat) (hj : j<m+n) :
    binomialMeanTerm m n (j+1)*(j+1)*n=
      binomialMeanTerm m n j*(m+n-j)*m := by
  have cut : m+n-j=(m+n-(j+1))+1 := by omega
  calc
    _ = ((m+n).choose (j+1)*(j+1))*m^j*m*n^(m+n-(j+1))*n := by
      unfold binomialMeanTerm; rw [pow_succ]; ring
    _ = ((m+n).choose j*(m+n-j))*m^j*m*n^(m+n-(j+1))*n := by
      rw [Nat.choose_succ_right_eq]
    _ = _ := by unfold binomialMeanTerm; rw [cut,pow_succ]; ring

theorem binomialMeanTerm_increasing {m n j : Nat} (hn : 0<n) (hj : j<m) :
    binomialMeanTerm m n j≤binomialMeanTerm m n (j+1) := by
  have den : 0<(j+1)*n := by positivity
  have coef : (j+1)*n≤(m+n-j)*m := by
    have cut : j≤m+n := by omega
    have sum := Nat.sub_add_cancel cut
    nlinarith
  have ratio := binomialMeanTerm_ratio m n j (by omega)
  have h := Nat.mul_le_mul_left (binomialMeanTerm m n j) coef
  have total : binomialMeanTerm m n j*((j+1)*n)≤
      binomialMeanTerm m n (j+1)*((j+1)*n) := by nlinarith
  exact Nat.le_of_mul_le_mul_right total den

theorem binomialMeanTerm_decreasing {m n j : Nat} (hn : 0<n)
    (hm : m≤j) (hj : j<m+n) :
    binomialMeanTerm m n (j+1)≤binomialMeanTerm m n j := by
  have den : 0<(j+1)*n := by positivity
  have coef : (m+n-j)*m≤(j+1)*n := by
    have sum := Nat.sub_add_cancel hj.le
    nlinarith
  have ratio := binomialMeanTerm_ratio m n j hj
  have h := Nat.mul_le_mul_left (binomialMeanTerm m n j) coef
  have total : binomialMeanTerm m n (j+1)*((j+1)*n)≤
      binomialMeanTerm m n j*((j+1)*n) := by nlinarith
  exact Nat.le_of_mul_le_mul_right total den

theorem binomialMeanTerm_maximum (m n : Nat) (hn : 0<n) (j : Nat) (hj : j≤m+n) :
    binomialMeanTerm m n j≤binomialMeanTerm m n m := by
  by_cases jm : j≤m
  · apply Nat.decreasingInduction (motive:=fun i _ =>
        binomialMeanTerm m n i≤binomialMeanTerm m n m) ?_ (Nat.le_refl _) jm
    intro i hi ih
    exact (binomialMeanTerm_increasing hn hi).trans ih
  · have mj : m≤j := by omega
    clear jm
    induction j,mj using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ i mi ih =>
        exact (binomialMeanTerm_decreasing hn mi (by omega)).trans (ih (by omega))

/-- Elementary entropy lower bound at the integral binomial mean.
It follows from the binomial theorem and the maximality of its mean term. -/
theorem binomial_mean_lower (m n : Nat) (hn : 0<n) :
    (m+n)^(m+n)≤(m+n+1)*((m+n).choose m*m^m*n^n) := by
  have sum : (m+n)^(m+n)=∑ j∈Finset.range (m+n+1),binomialMeanTerm m n j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    unfold binomialMeanTerm
    norm_cast
    ring
  rw [sum]
  have h := Finset.sum_le_sum (s:=Finset.range (m+n+1))
    (fun j hj => binomialMeanTerm_maximum m n hn j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj))
  simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul,binomialMeanTerm,
    Nat.add_sub_cancel_left] using h

/-- Cancellation of the common scale in the binomial-mean inequality. -/
theorem binomial_scaled_mean_lower (a b k : Nat) (hb : 0<b) (hk : 0<k) :
    (a+b)^((a+b)*k)≤((a+b)*k+1)*
      (((a+b)*k).choose (a*k)*a^(a*k)*b^(b*k)) := by
  have h := binomial_mean_lower (a*k) (b*k) (Nat.mul_pos hb hk)
  rw [←Nat.add_mul] at h
  have ex : (a+b)*k=a*k+b*k := by ring
  have scaled : (a+b)^((a+b)*k)*k^((a+b)*k)≤
      (((a+b)*k+1)*(((a+b)*k).choose (a*k)*a^(a*k)*b^(b*k)))*k^((a+b)*k) := by
    convert h using 1
    · rw [mul_pow]
    · rw [mul_pow,mul_pow,ex,pow_add]
      ring
  exact Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos hk)

end WAVLTree
