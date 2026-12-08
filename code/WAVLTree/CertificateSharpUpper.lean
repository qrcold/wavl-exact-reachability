import WAVLTree.CertificateTemplateBound

namespace WAVLTree
noncomputable section

def templateTailFactor : ℝ := (1+4*pellRoot)/4
def templateDensityLog : ℝ := Real.log ((10 : ℝ)/9)
def templateBalance : ℝ := 1-templateDensityLog/Real.log 2
def templateDualRight : ℝ :=
  (2*Real.log pellRoot-Real.log templateTailFactor)/(2*Real.log 2-templateDensityLog)
def templateDualLeft : ℝ :=
  (2*Real.log templateTailFactor-2*Real.log pellRoot*templateDensityLog/Real.log 2)/
    (2*Real.log 2-templateDensityLog)
def templateSharpExponent : ℝ := templateDualLeft+templateDualRight
def certificateTemplateExponents : Set ℝ := {g | ∃ c : BiasedCertificate, ValidBiasedCertificate c ∧ g=c.exponent}
def certificateTemplateSup : ℝ := sSup certificateTemplateExponents

theorem templateTailFactor_gt_two : 2<templateTailFactor := by
  unfold templateTailFactor; linarith [pellRoot_gt_two]

theorem templateDensityLog_pos : 0<templateDensityLog := by
  exact Real.log_pos (by norm_num : (1 : ℝ)<10/9)

theorem templateDensityLog_quarter : 4*templateDensityLog<Real.log 2 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ)<((10 : ℝ)/9)^4)
    (by norm_num : ((10 : ℝ)/9)^4<2)
  simpa only [templateDensityLog,Real.log_pow,Nat.cast_ofNat] using h

theorem template_denominator_pos : 0<2*Real.log 2-templateDensityLog := by
  have two := Real.log_pos (by norm_num : (1 : ℝ)<2)
  linarith [templateDensityLog_quarter]

theorem templateDualRight_pos : 0<templateDualRight := by
  have rootPositive := pellRoot_pos
  have tailPositive := lt_trans (by norm_num : (0 : ℝ)<2) templateTailFactor_gt_two
  have comparison : templateTailFactor<pellRoot^2 := by
    rw [pellRoot_square]; unfold templateTailFactor; linarith
  have logs := Real.log_lt_log tailPositive comparison
  rw [Real.log_pow] at logs
  unfold templateDualRight
  apply div_pos _ template_denominator_pos
  norm_num at logs; linarith

theorem templateDualLeft_pos : 0<templateDualLeft := by
  have a := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have d := templateDensityLog_pos
  have x := Real.log_pos (lt_trans (by norm_num : (1 : ℝ)<2) pellRoot_gt_two)
  have y := Real.log_lt_log (by norm_num : (0 : ℝ)<2) templateTailFactor_gt_two
  have xx : Real.log pellRoot<2*Real.log 2 := by
    have h := Real.log_lt_log pellRoot_pos (lt_trans pellRoot_lt_three (by norm_num : (3 : ℝ)<2^2))
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have xd := mul_lt_mul_of_pos_right xx d
  have da := mul_lt_mul_of_pos_left templateDensityLog_quarter a
  have yy := mul_lt_mul_of_pos_right y a
  have bound : Real.log pellRoot*templateDensityLog/Real.log 2 < Real.log templateTailFactor := by
    apply (div_lt_iff₀ a).mpr
    nlinarith
  unfold templateDualLeft
  apply div_pos _ template_denominator_pos
  rw [show 2*Real.log pellRoot*templateDensityLog/Real.log 2 =
    2*(Real.log pellRoot*templateDensityLog/Real.log 2) by ring]
  linarith

theorem template_dual_equations :
    (templateDualLeft+2*templateDualRight)*Real.log 2=2*Real.log pellRoot ∧
    templateDualLeft*Real.log 2+templateDualRight*templateDensityLog=Real.log templateTailFactor := by
  have a := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ)<2))
  have d := ne_of_gt template_denominator_pos
  constructor <;> unfold templateDualLeft templateDualRight <;> field_simp <;> ring

theorem templateSharpExponent_formula : templateSharpExponent =
    (2*templateBalance*Real.log pellRoot+Real.log templateTailFactor)/
      ((1+templateBalance)*Real.log 2) := by
  have a := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ)<2))
  have denominator : (1+templateBalance)*Real.log 2 = 2*Real.log 2-templateDensityLog := by
    unfold templateBalance
    field_simp
    ring
  rw [denominator]
  unfold templateSharpExponent templateDualLeft templateDualRight
  rw [← add_div]
  congr 1
  unfold templateBalance
  field_simp
  ring

theorem templateBalance_range : 0<templateBalance ∧ templateBalance<1 := by
  have a := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have d := templateDensityLog_pos
  have small : templateDensityLog<Real.log 2 := by linarith [templateDensityLog_quarter]
  have ratio := (div_lt_one a).mpr small
  have positive := div_pos d a
  unfold templateBalance; constructor <;> linarith

theorem templateSharpExponent_lt_two : templateSharpExponent<2 := by
  have rootPositive := pellRoot_pos
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have nn := Real.sqrt_nonneg (2 : ℝ)
  have half : pellRoot<(5 : ℝ)/2 := by unfold pellRoot; nlinarith
  have power : pellRoot^2*templateTailFactor < (2 : ℝ)^4 := by
    rw [pellRoot_square]
    unfold templateTailFactor
    nlinarith [pellRoot_square]
  have tailPositive := lt_trans (by norm_num : (0 : ℝ)<2) templateTailFactor_gt_two
  have logs := Real.log_lt_log (by positivity : (0 : ℝ)<pellRoot^2*templateTailFactor) power
  rw [Real.log_mul (by positivity) (ne_of_gt tailPositive),Real.log_pow,Real.log_pow] at logs
  norm_num at logs
  have a := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have x := Real.log_lt_log (by norm_num : (0 : ℝ)<2) pellRoot_gt_two
  have tau := templateBalance_range
  have slack := mul_nonneg (sub_nonneg.mpr x.le) (sub_nonneg.mpr tau.2.le)
  rw [templateSharpExponent_formula]
  apply (div_lt_iff₀ (mul_pos (by linarith [tau.1]) a)).mpr
  nlinarith

/-- Sharp continuous budget relaxation: rank density and transfer are combined before maximizing. -/
theorem valid_certificate_exponent_le_sharp (c : BiasedCertificate) (valid : ValidBiasedCertificate c) :
    c.exponent≤templateSharpExponent := by
  have rootPositive := pellRoot_pos
  have tailPositive := lt_trans (by norm_num : (0 : ℝ)<2) templateTailFactor_gt_two
  have growth := certificate_growth_cap c valid
  have qb := valid.2.2.1
  obtain ⟨_,_,_,_,_,_,ha,hb,_⟩ := valid
  have first : (2 : ℝ)^(c.density+c.layers)≤(3 : ℝ)^c.budget := by exact_mod_cast ha
  have second : (4 : ℝ)^c.density*(10 : ℝ)^c.layers ≤ (3 : ℝ)^(2*c.layers)*(3 : ℝ)^c.budget := by exact_mod_cast hb
  have budgetOne := Real.log_le_log (by positivity : (0 : ℝ)<2^(c.density+c.layers)) first
  rw [Real.log_pow,Real.log_pow,Nat.cast_add] at budgetOne
  have budgetTwo := Real.log_le_log (by positivity : (0 : ℝ)<4^c.density*10^c.layers) second
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at budgetTwo
  have logFour : Real.log (4 : ℝ)=2*Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have densityEq : templateDensityLog=Real.log (10 : ℝ)-2*Real.log 3 := by
    unfold templateDensityLog
    rw [Real.log_div (by norm_num) (by norm_num),show (9 : ℝ)=3^2 by norm_num,Real.log_pow]
    norm_num
  rw [logFour] at budgetTwo
  have budgetTwo' : 2*(c.density : ℝ)*Real.log 2+(c.layers : ℝ)*templateDensityLog ≤
      (c.budget : ℝ)*Real.log 3 := by
    push_cast at budgetTwo
    rw [densityEq]; nlinarith
  have logGrowth := Real.log_le_log (by positivity : (0 : ℝ)<pellRoot^c.gain/2^c.loss) growth
  change Real.log (pellRoot^c.gain/(2 : ℝ)^c.loss) ≤
    Real.log (pellRoot^(2*c.density)*templateTailFactor^c.layers) at logGrowth
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at logGrowth
  push_cast at logGrowth
  have leftBudget := mul_le_mul_of_nonneg_left budgetOne templateDualLeft_pos.le
  have rightBudget := mul_le_mul_of_nonneg_left budgetTwo' templateDualRight_pos.le
  have equations := template_dual_equations
  have bound : Real.log (pellRoot^c.gain/(2 : ℝ)^c.loss) ≤
      templateSharpExponent*((c.budget : ℝ)*Real.log 3) := by
    unfold templateSharpExponent
    nlinarith
  unfold BiasedCertificate.exponent certificateExponent
  rw [Real.log_pow]
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast qb) (Real.log_pos (by norm_num)))).mpr
  exact bound

theorem certificateTemplateExponents_nonempty : certificateTemplateExponents.Nonempty :=
  ⟨improvedLengthCertificate.exponent,improvedLengthCertificate,improvedLengthCertificate_valid,rfl⟩

theorem certificateTemplateExponents_bounded : BddAbove certificateTemplateExponents := by
  refine ⟨templateSharpExponent,?_⟩
  rintro g ⟨c,hc,eq⟩; subst g
  exact valid_certificate_exponent_le_sharp c hc

theorem certificateTemplateSup_le_sharp : certificateTemplateSup≤templateSharpExponent := by
  apply csSup_le certificateTemplateExponents_nonempty
  rintro g ⟨c,hc,eq⟩; subst g
  exact valid_certificate_exponent_le_sharp c hc

theorem improved_exponent_le_templateSup : improvedLengthCertificate.exponent≤certificateTemplateSup :=
  le_csSup certificateTemplateExponents_bounded
    ⟨improvedLengthCertificate,improvedLengthCertificate_valid,rfl⟩

/-- The conjecture that these integer certificates approach exponent two is false. -/
theorem certificateTemplateSup_lt_two : certificateTemplateSup<2 :=
  lt_of_le_of_lt certificateTemplateSup_le_sharp templateSharpExponent_lt_two

theorem certificateTemplateSup_ne_two : certificateTemplateSup≠2 := ne_of_lt certificateTemplateSup_lt_two

theorem template_cannot_approach_two :
    ¬ (∀ epsilon : ℝ, 0<epsilon → ∃ c : BiasedCertificate,
      ValidBiasedCertificate c ∧ 2-epsilon<c.exponent) := by
  intro h
  obtain ⟨c,hc,bad⟩ := h (2-templateSharpExponent) (by linarith [templateSharpExponent_lt_two])
  have cap := valid_certificate_exponent_le_sharp c hc
  linarith

end
end WAVLTree
