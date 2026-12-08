import WAVLTree.LateWindowDeletionLabels

namespace WAVLTree
noncomputable section

def binomialWindowConstant (p C : ℝ) : ℝ :=
  Real.exp (-binomialStirlingLoss-C*(1/p+1/(1-p)))

theorem binomial_weight_sqrt_lower (p : ℝ) (pp : 0<p) (p1 : p<1) (m n : Nat)
    (mp : 0<m) (np : 0<n) (C : ℝ) (window : ((m:ℝ)-p*(m+n:ℝ))^2≤C*(m+n:ℝ)) :
    binomialWindowConstant p C≤((m+n).choose m:ℝ)*p^m*(1-p)^n*Real.sqrt (m+n:ℝ) := by
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have total : 0<(m+n:ℝ) := by positivity
  have qp : 0<1-p := by linarith
  have a := mul_log_quadratic_upper mr (show 0<p*(m+n:ℝ) by positivity)
  have b := mul_log_quadratic_upper nr (show 0<(1-p)*(m+n:ℝ) by positivity)
  rw [Real.log_mul pp.ne' total.ne'] at a
  rw [Real.log_mul qp.ne' total.ne'] at b
  have first := normalized_square_error (z:=(m:ℝ)) (q:=p) total pp window
  have opposite : ((n:ℝ)-(1-p)*(m+n:ℝ))^2=((m:ℝ)-p*(m+n:ℝ))^2 := by ring
  have second := normalized_square_error (z:=(n:ℝ)) (q:=1-p) total qp (by rw [opposite]; exact window)
  have identity (z q : ℝ) : (m+n:ℝ)*((z/(m+n:ℝ)-q)^2/q)=(z-q*(m+n:ℝ))^2/(q*(m+n:ℝ)) := by field_simp
  rw [identity] at first second
  have entropy : -(C/p+C/(1-p))≤
      (m+n:ℝ)*Real.log (m+n)-m*Real.log m-n*Real.log n+m*Real.log p+n*Real.log (1-p) := by
    nlinarith only [a,b,first,second]
  have stirling := binomial_log_sqrt_lower m n mp np
  have coeff : 0<(m+n).choose m := Nat.choose_pos (by omega)
  have constantPos : 0<binomialWindowConstant p C := Real.exp_pos _
  apply (Real.log_le_log_iff constantPos (by positivity :
    0<((m+n).choose m:ℝ)*p^m*(1-p)^n*Real.sqrt (m+n:ℝ))).mp
  rw [binomialWindowConstant,Real.log_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_sqrt total.le]
  rw [show C*(1/p+1/(1-p))=C/p+C/(1-p) by ring]
  nlinarith only [entropy,stirling]

theorem replayKernel_window_lower (s : ℝ) (sp : 0<s) (N k : Nat) (kp : 0<k) (kn : k<N)
    (C : ℝ) (window : ((k:ℝ)-s/(1+s)*N)^2≤C*N) :
    binomialWindowConstant (s/(1+s)) C≤replayKernel s N k*Real.sqrt (N:ℝ) := by
  let p := s/(1+s)
  have pp : 0<p := div_pos sp (by positivity)
  have p1 : p<1 := (div_lt_one (by positivity : 0<1+s)).mpr (by linarith)
  have sumN : k+(N-k)=N := by omega
  have sumR : (k:ℝ)+((N-k:Nat):ℝ)=N := by exact_mod_cast sumN
  have ordinary := binomial_weight_sqrt_lower p pp p1 k (N-k) kp (by omega) C (by rw [sumR]; exact window)
  rw [sumN,sumR] at ordinary
  have q : 1-p=1/(1+s) := by dsimp [p]; field_simp; ring
  have probability : p^k*(1-p)^(N-k)=s^k/(1+s)^N := by
    rw [q]
    dsimp [p]
    rw [div_pow,div_pow,one_pow]
    have power : (1+s)^k*(1+s)^(N-k)=(1+s)^N := by rw [←pow_add,sumN]
    field_simp
    nlinarith only [power]
  change binomialWindowConstant p C≤replayKernel s N k*Real.sqrt (N:ℝ)
  rw [replayKernel_nat s sp]
  calc
    _ ≤ (N.choose k:ℝ)*(p^k*(1-p)^(N-k))*Real.sqrt (N:ℝ) := by nlinarith only [ordinary]
    _ = _ := by rw [probability]; ring

end
end WAVLTree
