import WAVLTree.NegativeBallotCuts

namespace WAVLTree
noncomputable section

/-- Probability weight of a fixed-count binary word class, for the same
theta already used in the real target. Not a new energy definition. -/
def criticalBinomialMass (m n : Nat) : ℝ :=
  ((m+n).choose m:ℝ)*criticalTheta^m*(1-criticalTheta)^n

theorem criticalBinomialMass_pos (m n : Nat) : 0<criticalBinomialMass m n := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have coeff : 0<(m+n).choose m := Nat.choose_pos (by omega)
  unfold criticalBinomialMass
  positivity

theorem criticalBinomialMass_log (m n : Nat) :
    Real.log (criticalBinomialMass m n)=Real.log ((m+n).choose m)+
      m*Real.log criticalTheta+n*Real.log (1-criticalTheta) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have coeff : 0<(m+n).choose m := Nat.choose_pos (by omega)
  unfold criticalBinomialMass
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]

theorem critical_counts_entropy_nonpositive (m n : Nat) (mp : 0<m) (np : 0<n) :
    (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n+
      m*Real.log criticalTheta+n*Real.log (1-criticalTheta)≤0 := by
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have a := Real.log_le_sub_one_of_pos (show 0<criticalTheta*(m+n:ℝ)/m by positivity)
  have b := Real.log_le_sub_one_of_pos (show 0<(1-criticalTheta)*(m+n:ℝ)/n by positivity)
  rw [Real.log_div (by positivity) mr.ne',Real.log_mul tp.ne' (by positivity)] at a
  rw [Real.log_div (by positivity) nr.ne',Real.log_mul qp.ne' (by positivity)] at b
  have wa := mul_le_mul_of_nonneg_left a mr.le
  have wb := mul_le_mul_of_nonneg_left b nr.le
  have ca : (m:ℝ)*(criticalTheta*(m+n:ℝ)/m-1)=criticalTheta*(m+n:ℝ)-m := by field_simp
  have cb : (n:ℝ)*((1-criticalTheta)*(m+n:ℝ)/n-1)=(1-criticalTheta)*(m+n:ℝ)-n := by field_simp
  rw [ca] at wa
  rw [cb] at wb
  nlinarith only [wa,wb]

theorem binomial_log_stirling_upper (m n : Nat) (mp : 0<m) (np : 0<n) :
    Real.log ((m+n).choose m)≤
      (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n+
        Real.log (m+n)/2-Real.log m/2-Real.log n/2+1-Real.log (2*Real.pi) := by
  have upper := log_factorial_stirling_upper (m+n) (by omega)
  have lm := Stirling.le_log_factorial_stirling (show m≠0 by omega)
  have ln := Stirling.le_log_factorial_stirling (show n≠0 by omega)
  have coeff : 0<(m+n).choose m := Nat.choose_pos (by omega)
  have identity : (m+n).choose m*m.factorial*n.factorial=(m+n).factorial := by
    simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial (show m≤m+n by omega)
  have identityR : ((m+n).choose m:ℝ)*(m.factorial:ℝ)*(n.factorial:ℝ)=((m+n).factorial:ℝ) := by exact_mod_cast identity
  have logs := congrArg Real.log identityR
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at logs
  push_cast at upper
  linarith

theorem criticalBinomialMass_log_upper (m n : Nat) (mp : 0<m) (np : 0<n)
    (mi : (m+n:ℝ)/20≤m) (ni : (m+n:ℝ)/20≤n) :
    Real.log (criticalBinomialMass m n)≤
      -Real.log (m+n)/2+(1-Real.log (2*Real.pi)+Real.log 20) := by
  have entropy := critical_counts_entropy_nonpositive m n mp np
  have upper := binomial_log_stirling_upper m n mp np
  have total : (0:ℝ)<m+n := by
    have : (0:ℝ)<m := by exact_mod_cast mp
    positivity
  have lm := Real.log_le_log (show (0:ℝ)<(m+n:ℝ)/20 by positivity) mi
  have ln := Real.log_le_log (show (0:ℝ)<(m+n:ℝ)/20 by positivity) ni
  rw [Real.log_div total.ne' (by norm_num)] at lm ln
  rw [criticalBinomialMass_log]
  linarith

theorem critical_counts_entropy_quadratic (m n : Nat) (mp : 0<m) (np : 0<n) :
    -((m-criticalTheta*(m+n:ℝ))^2/(criticalTheta*(m+n:ℝ))+
      (n-(1-criticalTheta)*(m+n:ℝ))^2/((1-criticalTheta)*(m+n:ℝ)))≤
      (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n+
        m*Real.log criticalTheta+n*Real.log (1-criticalTheta) := by
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have a := mul_log_quadratic_upper mr (show 0<criticalTheta*(m+n:ℝ) by positivity)
  have b := mul_log_quadratic_upper nr (show 0<(1-criticalTheta)*(m+n:ℝ) by positivity)
  rw [Real.log_mul tp.ne' (by positivity)] at a
  rw [Real.log_mul qp.ne' (by positivity)] at b
  nlinarith only [a,b]

theorem criticalBinomialMass_log_lower (m n : Nat) (mp : 0<m) (np : 0<n) (C : ℝ)
    (window : (m-criticalTheta*(m+n:ℝ))^2≤C*(m+n:ℝ)) :
    -Real.log (m+n)/2-binomialStirlingLoss-C*(1/criticalTheta+1/(1-criticalTheta))≤
      Real.log (criticalBinomialMass m n) := by
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have total : (0:ℝ)<m+n := by positivity
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have first := normalized_square_error (z:=(m:ℝ)) (q:=criticalTheta) total tp window
  have opposite : (n-(1-criticalTheta)*(m+n:ℝ))^2=(m-criticalTheta*(m+n:ℝ))^2 := by ring
  have second := normalized_square_error (z:=(n:ℝ)) (q:=1-criticalTheta) total qp (by rw [opposite]; exact window)
  have identity (z q : ℝ) : (m+n:ℝ)*((z/(m+n:ℝ)-q)^2/q)=(z-q*(m+n:ℝ))^2/(q*(m+n:ℝ)) := by
    field_simp
  rw [identity] at first second
  have entropy := critical_counts_entropy_quadratic m n mp np
  have lower := binomial_log_sqrt_lower m n mp np
  rw [criticalBinomialMass_log]
  rw [show C*(1/criticalTheta+1/(1-criticalTheta))=C/criticalTheta+C/(1-criticalTheta) by ring]
  nlinarith only [first,second,entropy,lower]

def criticalBinomialUpperConstant : ℝ := Real.exp (1-Real.log (2*Real.pi)+Real.log 20)
def criticalBinomialLowerConstant (C : ℝ) : ℝ :=
  Real.exp (-binomialStirlingLoss-C*(1/criticalTheta+1/(1-criticalTheta)))

theorem criticalBinomialMass_sqrt_upper (m n : Nat) (mp : 0<m) (np : 0<n)
    (mi : (m+n:ℝ)/20≤m) (ni : (m+n:ℝ)/20≤n) :
    criticalBinomialMass m n*Real.sqrt (m+n:ℝ)≤criticalBinomialUpperConstant := by
  have massPos := criticalBinomialMass_pos m n
  have total : (0:ℝ)<m+n := by
    have : (0:ℝ)<m := by exact_mod_cast mp
    positivity
  have logged := criticalBinomialMass_log_upper m n mp np mi ni
  apply (Real.log_le_log_iff (by positivity : 0<criticalBinomialMass m n*Real.sqrt (m+n:ℝ))
    (Real.exp_pos _)).mp
  rw [Real.log_mul massPos.ne' (by positivity),Real.log_sqrt total.le,
    Real.log_exp]
  linarith

theorem criticalBinomialMass_sqrt_lower (m n : Nat) (mp : 0<m) (np : 0<n) (C : ℝ)
    (window : (m-criticalTheta*(m+n:ℝ))^2≤C*(m+n:ℝ)) :
    criticalBinomialLowerConstant C≤criticalBinomialMass m n*Real.sqrt (m+n:ℝ) := by
  have massPos := criticalBinomialMass_pos m n
  have total : (0:ℝ)<m+n := by
    have : (0:ℝ)<m := by exact_mod_cast mp
    positivity
  have logged := criticalBinomialMass_log_lower m n mp np C window
  apply (Real.log_le_log_iff (Real.exp_pos _)
    (by positivity : 0<criticalBinomialMass m n*Real.sqrt (m+n:ℝ))).mp
  rw [Real.log_exp,
    Real.log_mul massPos.ne' (by positivity),Real.log_sqrt total.le]
  linarith

end
end WAVLTree
