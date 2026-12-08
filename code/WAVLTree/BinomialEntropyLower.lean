import WAVLTree.CriticalBallotLabels

namespace WAVLTree
noncomputable section

/-- An elementary logarithmic binomial estimate: binomial theorem plus the
maximal mean term, with no Stirling asymptotics. -/
theorem binomial_log_mean_lower (m n : Nat) (hm : 0<m) (hn : 0<n) :
    (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n≤
      Real.log (m+n+1)+Real.log ((m+n).choose m) := by
  have raw := binomial_mean_lower m n hn
  have posChoose : 0<(m+n).choose m := Nat.choose_pos (by omega)
  have rawR : ((m+n:ℝ)^(m+n))≤(m+n+1:ℝ)*(((m+n).choose m:ℝ)*(m:ℝ)^m*(n:ℝ)^n) := by
    exact_mod_cast raw
  have logged := Real.log_le_log (by positivity : 0<(m+n:ℝ)^(m+n)) rawR
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at logged
  push_cast at logged
  linarith

def ternaryEntropy (u v : ℝ) : ℝ :=
  Real.negMulLog u+Real.negMulLog v+Real.negMulLog (1-u-v)

theorem ternaryEntropy_continuous : Continuous (fun p : ℝ×ℝ => ternaryEntropy p.1 p.2) := by
  unfold ternaryEntropy
  fun_prop

theorem ternaryEntropy_counts (m r c : Nat) (hm : 0<m) (hr : 0<r) (hc : 0<c) :
    (m+r+c:ℝ)*ternaryEntropy (m/(m+r+c)) (r/(m+r+c))=
      (m+r+c:ℝ)*Real.log (m+r+c)-m*Real.log m-r*Real.log r-c*Real.log c := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have cp : 0<(c:ℝ) := by exact_mod_cast hc
  have dp : 0<(m+r+c:ℝ) := by positivity
  have rest : (1:ℝ)-m/(m+r+c)-r/(m+r+c)=c/(m+r+c) := by field_simp; ring
  unfold ternaryEntropy Real.negMulLog
  rw [rest,Real.log_div mp.ne' dp.ne',Real.log_div rp.ne' dp.ne',Real.log_div cp.ne' dp.ne']
  field_simp
  <;> ring

theorem trinomial_log_lower (m r c : Nat) (hm : 0<m) (hr : 0<r) (hc : 0<c) :
    (m+r+c:ℝ)*ternaryEntropy (m/(m+r+c)) (r/(m+r+c))≤
      Real.log (m+r+c+1)+Real.log (r+c+1)+
      Real.log ((m+r+c).choose m)+Real.log ((r+c).choose r) := by
  have a := binomial_log_mean_lower m (r+c) hm (by omega)
  have b := binomial_log_mean_lower r c hr hc
  rw [ternaryEntropy_counts m r c hm hr hc]
  simp only [Nat.add_assoc,Nat.cast_add,add_assoc] at a b ⊢
  linarith

/-- Logarithmic actual recipe lower bound for every critical target whose
three endpoint classes are nonempty. -/
theorem criticalBallotStress_log_lower (d : Nat)
    (hm : 0<criticalRightCount d) (hr : 0<criticalEndpoint d)
    (hrest : criticalRightCount d+criticalEndpoint d<d) :
    (d:ℝ)*ternaryEntropy (criticalRightCount d/d) (criticalEndpoint d/d)-
      3*Real.log (d+1)≤Real.log (recipeLength (criticalBallotStress d)) := by
  let m := criticalRightCount d
  let r := criticalEndpoint d
  let c := d-m-r
  have hc : 0<c := by dsimp [c,m,r]; omega
  have decomp : m+r+c=d := by dsimp [c,m,r]; omega
  have rc : r+c=d-m := by omega
  have mean := trinomial_log_lower m r c hm hr hc
  rw [decomp,rc] at mean
  have decompr : (m:ℝ)+r+c=d := by exact_mod_cast decomp
  have rcr : (r:ℝ)+c=(d-m:Nat) := by exact_mod_cast rc
  push_cast at mean
  rw [decompr,rcr] at mean
  have labels := criticalBallotStress_binomial d hr
  have cp : 0<d.choose m := Nat.choose_pos (by dsimp [m]; omega)
  have rp : 0<(d-m).choose r := Nat.choose_pos (by dsimp [m,r]; omega)
  have lp : 0<recipeLength (criticalBallotStress d) := by dsimp [m,r] at cp rp; nlinarith
  have simple : d.choose m*(d-m).choose r≤(d+1)*recipeLength (criticalBallotStress d) := by
    dsimp [m,r]; omega
  have lr : ((d.choose m:ℝ)*((d-m).choose r:ℝ))≤(d+1:ℝ)*(recipeLength (criticalBallotStress d):ℝ) := by exact_mod_cast simple
  have logged := Real.log_le_log (by positivity : 0<(d.choose m:ℝ)*((d-m).choose r:ℝ)) lr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at logged
  have small : Real.log ((d-m:Nat)+1:ℝ)≤Real.log (d+1:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show (d-m:Nat)+1≤d+1 by omega))
  dsimp [m,r] at mean logged small
  push_cast at mean logged small
  linarith

end
end WAVLTree
