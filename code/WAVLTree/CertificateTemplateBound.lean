import WAVLTree.CertificateInstances

namespace WAVLTree
noncomputable section

theorem pellCoeff_evaluate (s : Nat) :
    (pellCoeff s).1+(pellCoeff s).2*pellRoot = (pellRoot^s : ℝ) := by
  induction s with
  | zero => simp [pellCoeff]
  | succ s ih =>
    have square := congrArg (fun x : ℝ => (pellCoeff s).2*x) pellRoot_square
    rw [pow_succ,←ih]
    simp only [pellCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem biasedCoeff_evaluate (r : Nat) :
    (biasedCoeff r).1+(biasedCoeff r).2*pellRoot = ((1+4*pellRoot)^r : ℝ) := by
  induction r with
  | zero => simp [biasedCoeff]
  | succ r ih =>
    have square := congrArg (fun x : ℝ => (biasedCoeff r).2*x) pellRoot_square
    rw [pow_succ,←ih]
    simp only [biasedCoeff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem certificate_weighted_transfer (c : BiasedCertificate) (valid : ValidBiasedCertificate c) :
    (2 : ℝ)^c.payment*pellRoot^c.pellShift ≤ (1+4*pellRoot)^c.layers := by
  obtain ⟨_,_,_,_,ha,hb,_⟩ := valid
  have a : (2 : ℝ)^c.payment*(pellCoeff c.pellShift).1 ≤ (biasedCoeff c.layers).1 := by exact_mod_cast ha
  have b : (2 : ℝ)^c.payment*(pellCoeff c.pellShift).2 ≤ (biasedCoeff c.layers).2 := by exact_mod_cast hb
  have total := add_le_add a (mul_le_mul_of_nonneg_right b pellRoot_pos.le)
  rw [←pellCoeff_evaluate,←biasedCoeff_evaluate]
  nlinarith

theorem certificate_growth_cap (c : BiasedCertificate) (valid : ValidBiasedCertificate c) :
    pellRoot^c.gain/(2 : ℝ)^c.loss ≤
      pellRoot^(2*c.density)*((1+4*pellRoot)/4)^c.layers := by
  have rootPositive := pellRoot_pos
  have weighted := certificate_weighted_transfer c valid
  have pay := valid.2.2.2.1
  have sum : c.loss+c.payment=2*c.layers := Nat.sub_add_cancel pay
  have four : (4 : ℝ)^c.layers=(2 : ℝ)^c.loss*(2 : ℝ)^c.payment := by
    rw [←pow_add,sum]
    have h : ((2 : ℝ)^2)^c.layers=(2 : ℝ)^(2*c.layers) := pow_mul .. |>.symm
    norm_num at h; exact h
  have credit : (pellRoot^c.gain/(2 : ℝ)^c.loss)*(4 : ℝ)^c.layers ≤
      pellRoot^(2*c.density)*(1+4*pellRoot)^c.layers := by
    calc
      _ = pellRoot^(2*c.density)*((2 : ℝ)^c.payment*pellRoot^c.pellShift) := by
        rw [BiasedCertificate.gain,pow_add,four]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left weighted (by positivity)
  rw [div_pow,←mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr credit

theorem pellRoot_sixth : pellRoot^6=70*pellRoot+29 := by
  have cubic : pellRoot^3=5*pellRoot+2 := by
    rw [pow_succ,pellRoot_square]
    nlinarith [pellRoot_square]
  calc
    pellRoot^6=(pellRoot^3)^2 := by ring
    _=(5*pellRoot+2)^2 := by rw [cubic]
    _=70*pellRoot+29 := by nlinarith [pellRoot_square]

theorem certificate_local_constants : pellRoot^6≤256 ∧
    ((1+4*pellRoot)/4)^3*81≤1600 := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have nonnegative := Real.sqrt_nonneg (2 : ℝ)
  have upper : pellRoot<(5 : ℝ)/2 := by unfold pellRoot; nlinarith
  have cubic : pellRoot^3=5*pellRoot+2 := by
    rw [pow_succ,pellRoot_square]
    nlinarith [pellRoot_square]
  constructor
  · rw [pellRoot_sixth]; linarith
  · have square := pellRoot_square
    nlinarith

private theorem power_power_swap (x : ℝ) (i j : Nat) : (x^i)^j=(x^j)^i := by
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

/-- A uniform limitation of the admitted integer-certificate template. -/
theorem valid_certificate_exponent_le_two (c : BiasedCertificate) (valid : ValidBiasedCertificate c) :
    c.exponent≤2 := by
  have rootPositive := pellRoot_pos
  have qb := valid.2.2.1
  have growth := certificate_growth_cap c valid
  obtain ⟨_,_,_,_,_,_,ha,hb,_⟩ := valid
  let a : ℝ := (3 : ℝ)^c.budget
  let b : ℝ := pellRoot^c.gain/(2 : ℝ)^c.loss
  have ap : 1<a := by
    dsimp [a]
    have h := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ)<3)).mpr qb
    simpa using h
  have bp : 0<b := by dsimp [b]; positivity
  have first : (2 : ℝ)^(c.density+c.layers)≤a := by dsimp [a]; exact_mod_cast ha
  have second : (4 : ℝ)^c.density*(10 : ℝ)^c.layers ≤ (3 : ℝ)^(2*c.layers)*a := by dsimp [a]; exact_mod_cast hb
  have combined := mul_le_mul (pow_le_pow_left₀ (by positivity) first 4)
    (pow_le_pow_left₀ (by positivity) second 2) (by positivity) (by positivity)
  have cost : (256 : ℝ)^c.density*(1600 : ℝ)^c.layers ≤ a^6*(81 : ℝ)^c.layers := by
    have x : ((2 : ℝ)^(c.density+c.layers))^4=(16 : ℝ)^c.density*(16 : ℝ)^c.layers := by
      rw [power_power_swap,pow_add]; norm_num
    have y : ((4 : ℝ)^c.density*(10 : ℝ)^c.layers)^2=(16 : ℝ)^c.density*(100 : ℝ)^c.layers := by
      rw [mul_pow,power_power_swap 4,power_power_swap 10]; norm_num
    rw [x,y] at combined
    have left : (16 : ℝ)^c.density*16^c.layers*(16^c.density*100^c.layers)=256^c.density*1600^c.layers := by
      rw [show (16 : ℝ)^c.density*16^c.layers*(16^c.density*100^c.layers) =
        (16^c.density*16^c.density)*(16^c.layers*100^c.layers) by ring,
        ←mul_pow,←mul_pow]
      norm_num
    have right : a^4*((3 : ℝ)^(2*c.layers)*a)^2=a^6*(81 : ℝ)^c.layers := by
      rw [mul_pow,←pow_mul (3 : ℝ) (2*c.layers) 2,
        show 2*c.layers*2=4*c.layers by omega, pow_mul (3 : ℝ) 4 c.layers]
      norm_num
      ring
    rwa [left,right] at combined
  have grown := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le growth 3)
    (by positivity : (0 : ℝ)≤81^c.layers)
  have normalized : (pellRoot^(2*c.density)*((1+4*pellRoot)/4)^c.layers)^3*81^c.layers =
      (pellRoot^6)^c.density*(((1+4*pellRoot)/4)^3*81)^c.layers := by
    rw [mul_pow,←pow_mul,show 2*c.density*3=6*c.density by omega,pow_mul,
      power_power_swap ((1+4*pellRoot)/4),mul_assoc,←mul_pow]
  rw [normalized] at grown
  have constants := certificate_local_constants
  have estimate := mul_le_mul (pow_le_pow_left₀ (by positivity) constants.1 c.density)
    (pow_le_pow_left₀ (by positivity) constants.2 c.layers) (by positivity) (by positivity)
  have bound : b^3≤a^6 := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ)<81^c.layers)).mp
    exact le_trans grown (le_trans estimate cost)
  have logs := Real.log_le_log (pow_pos bp 3) bound
  rw [Real.log_pow,Real.log_pow] at logs
  change Real.log b/Real.log a≤2
  apply (div_le_iff₀ (Real.log_pos ap)).mpr
  norm_num at logs
  linarith

end
end WAVLTree
