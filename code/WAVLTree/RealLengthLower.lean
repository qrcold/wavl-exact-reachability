import WAVLTree.RealPellBridge
import WAVLTree.BiasedLengthLower

namespace WAVLTree
noncomputable section
set_option exponentiation.threshold 1024

/-- Growth exponent supplied by a Pell-index gain, binary loss and ternary budget. -/
def certificateExponent (gain loss budget : Nat) : ℝ :=
  Real.log (pellRoot^gain / (2 : ℝ)^loss) / Real.log ((3 : ℝ)^budget)

theorem certificateExponent_formula (gain loss budget : Nat) :
    certificateExponent gain loss budget =
      ((gain : ℝ)*Real.log pellRoot-(loss : ℝ)*Real.log 2) /
        ((budget : ℝ)*Real.log 3) := by
  have rootPositive := pellRoot_pos
  unfold certificateExponent
  rw [Real.log_div (by positivity : pellRoot^gain ≠ 0) (by positivity : (2 : ℝ)^loss ≠ 0),
    Real.log_pow, Real.log_pow, Real.log_pow]

theorem certificate_growth_gt_one {gain loss : Nat} (h : loss<gain) :
    1 < pellRoot^gain / (2 : ℝ)^loss := by
  have powers : (2 : ℝ)^gain ≤ pellRoot^gain :=
    pow_le_pow_left₀ (by norm_num) pellRoot_gt_two.le _
  have strict : (2 : ℝ)^loss < (2 : ℝ)^gain :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ)<2)).mpr h
  exact (lt_div_iff₀ (by positivity)).mpr (by simpa using lt_of_lt_of_le strict powers)

theorem certificateExponent_pos {gain loss budget : Nat} (h : loss<gain) (q : 0<budget) :
    0<certificateExponent gain loss budget := by
  unfold certificateExponent
  apply div_pos (Real.log_pos (certificate_growth_gt_one h))
  apply Real.log_pos
  have : (3 : ℝ)^0 < (3 : ℝ)^budget :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ)<3)).mpr q
  simpa using this

theorem logarithmic_power (a b : ℝ) (ha : 1<a) (hb : 0<b) :
    a^(Real.log b/Real.log a) = b := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have nz := ne_of_gt (Real.log_pos ha)
  have cancel : Real.log a*(Real.log b/Real.log a) = Real.log b := by field_simp
  rw [cancel, Real.exp_log hb]

theorem logarithmic_power_layer (a b : ℝ) (ha : 1<a) (hb : 0<b) (m : Nat) :
    (a^m)^(Real.log b/Real.log a) = b^m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0≤a), mul_comm,
    Real.rpow_mul (by linarith : 0≤a), logarithmic_power a b ha hb,
    Real.rpow_natCast]

/-- Conversion of the actual integer length credit, retaining a uniform constant. -/
theorem pell_credit_to_real_power {gain loss budget m slots length : Nat}
    (hg : loss<gain) (hq : 0<budget)
    (band : slots ≤ 16*3^(budget*(m+1)))
    (credit : shiftBudget (gain*m+1) ≤ 2^(loss*m)*length) :
    ((16*(3 : ℝ)^budget)^certificateExponent gain loss budget)⁻¹ *
      (slots : ℝ)^certificateExponent gain loss budget ≤ (length : ℝ) := by
  have rootPositive := pellRoot_pos
  let a : ℝ := (3 : ℝ)^budget
  let b : ℝ := pellRoot^gain/(2 : ℝ)^loss
  let g := certificateExponent gain loss budget
  have ap : 1<a := by
    dsimp [a]
    have h := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ)<3)).mpr hq
    simpa using h
  have bp : 1<b := certificate_growth_gt_one hg
  have gp : 0<g := certificateExponent_pos hg hq
  have creditR : (shiftBudget (gain*m+1) : ℝ) ≤ (2 : ℝ)^(loss*m)*(length : ℝ) := by exact_mod_cast credit
  have lower := le_trans (shiftBudget_real_lower (gain*m)) creditR
  have energy : b^m ≤ (length : ℝ) := by
    dsimp [b]
    rw [div_pow, ← pow_mul, ← pow_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using lower
  have bandR : (slots : ℝ) ≤ (16*a)*a^m := by
    have h : (slots : ℝ) ≤ 16*(3 : ℝ)^(budget*(m+1)) := by exact_mod_cast band
    simpa only [a, pow_mul, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have monotone := Real.rpow_le_rpow (by positivity : (0 : ℝ)≤(slots : ℝ)) bandR gp.le
  rw [Real.mul_rpow (by positivity) (pow_nonneg (by linarith : 0≤a) m),
    show (a^m)^g = b^m from logarithmic_power_layer a b ap (by linarith) m] at monotone
  have positive : 0<(16*a)^g := Real.rpow_pos_of_pos (by positivity) _
  have scaled := mul_le_mul_of_nonneg_left monotone (inv_nonneg.mpr positive.le)
  have result : ((16*a)^g)⁻¹*(slots : ℝ)^g ≤ (length : ℝ) := by
    calc
      _ ≤ ((16*a)^g)⁻¹*((16*a)^g*b^m) := scaled
      _ = b^m := by field_simp
      _ ≤ _ := energy
  exact result

def biasedLengthExponent : ℝ := certificateExponent 742 229 234
def biasedLengthConstant : ℝ := ((16*(3 : ℝ)^234)^biasedLengthExponent)⁻¹

theorem biasedLengthExponent_formula : biasedLengthExponent =
    (742*(Real.log pellRoot/Real.log 2)-229)/(234*(Real.log 3/Real.log 2)) := by
  rw [biasedLengthExponent, certificateExponent_formula]
  have h2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h3 : Real.log (3 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  ring

theorem biasedLengthConstant_pos : 0<biasedLengthConstant := by
  unfold biasedLengthConstant
  exact inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)

/-- Fully real lower bound, for every exact size, on the original insert/delete program. -/
theorem biased_length_real_every_size (n : Nat) (hn : 16*3^468 ≤ n+1) :
    ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
      LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
      biasedLengthConstant*(n+1 : ℝ)^biasedLengthExponent ≤ (ops.length : ℝ) := by
  obtain ⟨m,t,ops,ev,base,costs,states,_,_,hi,valid,count,hc,hw,credit⟩ :=
    biased_length_lower_every_size n hn
  refine ⟨t,ops,ev,base,costs,states,valid,count,hc,hw,?_⟩
  simpa only [biasedLengthConstant,biasedLengthExponent,Nat.cast_add,Nat.cast_one] using
    pell_credit_to_real_power (by decide : 229<742) (by decide : 0<234) hi credit

/-- Existence form of the asymptotic lower bound; no separate definition of L_max is needed. -/
def RealLengthLowerBound (g : ℝ) : Prop := ∃ c : ℝ, 0<c ∧ ∃ threshold : Nat,
  ∀ n : Nat, threshold≤n → ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
    LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
    c*(n+1 : ℝ)^g ≤ (ops.length : ℝ)

theorem biased_length_real_lower_bound : RealLengthLowerBound biasedLengthExponent := by
  refine ⟨biasedLengthConstant,biasedLengthConstant_pos,16*3^468-1,?_⟩
  intro n hn
  apply biased_length_real_every_size
  omega

end
end WAVLTree
