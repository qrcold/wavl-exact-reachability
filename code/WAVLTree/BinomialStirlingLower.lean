import WAVLTree.CriticalSqrtLogUpper
import Mathlib.Analysis.SpecialFunctions.Stirling

namespace WAVLTree
noncomputable section

/-- A coarse global upper factorial bound, directly from Mathlib's
proved decreasing Stirling sequence. -/
theorem log_factorial_stirling_upper (n : Nat) (hn : 0<n) :
    Real.log (n.factorial:ℝ)≤(n:ℝ)*Real.log n-n+Real.log n/2+1 := by
  cases n with
  | zero => omega
  | succ n =>
      have monotone := Stirling.log_stirlingSeq'_antitone (show 0≤n by omega)
      change Real.log (Stirling.stirlingSeq (n+1))≤Real.log (Stirling.stirlingSeq 1) at monotone
      rw [Stirling.log_stirlingSeq_formula,Stirling.stirlingSeq_one] at monotone
      rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),
        Real.log_div (by positivity) (Real.exp_pos 1).ne',
        Real.log_div (Real.exp_pos 1).ne' (by positivity),Real.log_sqrt (by norm_num)] at monotone
      simp only [Real.log_exp] at monotone
      push_cast at monotone ⊢
      linarith

def binomialStirlingLoss : ℝ := 2-Real.log (2*Real.pi)/2

theorem binomial_log_sqrt_lower (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n-
      Real.log (m+n)/2-binomialStirlingLoss≤Real.log ((m+n).choose m) := by
  have upperM := log_factorial_stirling_upper m hm
  have upperN := log_factorial_stirling_upper n hn
  have lower := Stirling.le_log_factorial_stirling (show m+n≠0 by omega)
  have coeffPos : 0<(m+n).choose m := Nat.choose_pos (by omega)
  have identity : (m+n).choose m*m.factorial*n.factorial=(m+n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m≤m+n by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have identityR : ((m+n).choose m:ℝ)*(m.factorial:ℝ)*(n.factorial:ℝ)=((m+n).factorial:ℝ) := by exact_mod_cast identity
  have logged := congrArg Real.log identityR
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at logged
  have lm := Real.log_le_log (show (0:ℝ)<m by exact_mod_cast hm)
    (show (m:ℝ)≤m+n from le_add_of_nonneg_right (by positivity))
  have ln := Real.log_le_log (show (0:ℝ)<n by exact_mod_cast hn)
    (show (n:ℝ)≤m+n from le_add_of_nonneg_left (by positivity))
  push_cast at lower
  unfold binomialStirlingLoss
  linarith

theorem trinomial_log_sqrt_lower (m r c : Nat) (hm : 0<m) (hr : 0<r) (hc : 0<c) :
    (m+r+c:ℝ)*ternaryEntropy (m/(m+r+c)) (r/(m+r+c))-
      Real.log (m+r+c)-2*binomialStirlingLoss≤
      Real.log ((m+r+c).choose m)+Real.log ((r+c).choose r) := by
  have a := binomial_log_sqrt_lower m (r+c) hm (by omega)
  have b := binomial_log_sqrt_lower r c hr hc
  have positive : (0:ℝ)<r+c := by
    have rp : (0:ℝ)<r := by exact_mod_cast hr
    have cp : (0:ℝ)<c := by exact_mod_cast hc
    linarith
  have mp : (0:ℝ)≤m := by positivity
  have count : (r+c:ℝ)≤m+r+c := by linarith
  have logs := Real.log_le_log positive count
  rw [ternaryEntropy_counts m r c hm hr hc]
  simp only [Nat.add_assoc,Nat.cast_add,add_assoc] at a b logs ⊢
  linarith

end
end WAVLTree
