import WAVLTree.OriginalCertificateRegression

namespace WAVLTree
noncomputable section
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-- Smallest layer count observed in the documented finite search, not a global minimum theorem. -/
def compactLengthCertificate : BiasedCertificate := ⟨4,2,6,6,4,7⟩
def auditLengthCertificate : BiasedCertificate := ⟨80,68,162,67,94,149⟩
/-- Best numerical candidate in the documented bounded search. Validity is independently kernel checked. -/
def improvedLengthCertificate : BiasedCertificate := ⟨198,168,460,91,231,367⟩

theorem compactLengthCertificate_valid : ValidBiasedCertificate compactLengthCertificate := by decide
theorem auditLengthCertificate_valid : ValidBiasedCertificate auditLengthCertificate := by decide
theorem improvedLengthCertificate_valid : ValidBiasedCertificate improvedLengthCertificate := by decide

theorem compact_certificate_lower_bound : RealLengthLowerBound compactLengthCertificate.exponent :=
  valid_certificate_lower_bound compactLengthCertificate compactLengthCertificate_valid

theorem audit_certificate_lower_bound : RealLengthLowerBound auditLengthCertificate.exponent :=
  valid_certificate_lower_bound auditLengthCertificate auditLengthCertificate_valid

theorem improved_certificate_lower_bound : RealLengthLowerBound improvedLengthCertificate.exponent :=
  valid_certificate_lower_bound improvedLengthCertificate improvedLengthCertificate_valid

theorem improved_certificate_real_every_size (n : Nat) (hn : 16*3^462≤n+1) :
    ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
      LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
      ((16*(3 : ℝ)^231)^improvedLengthCertificate.exponent)⁻¹ *
        (n+1 : ℝ)^improvedLengthCertificate.exponent ≤ (ops.length : ℝ) :=
  certificate_real_every_size improvedLengthCertificate improvedLengthCertificate_valid n hn

theorem pellRoot_fourth : pellRoot^4 = 12*pellRoot+5 := by
  calc
    pellRoot^4 = (pellRoot^2)^2 := by ring
    _ = (2*pellRoot+1)^2 := by rw [pellRoot_square]
    _ = 12*pellRoot+5 := by nlinarith [pellRoot_square]

theorem pellRoot_log_separation : 5*Real.log (2 : ℝ) < 4*Real.log pellRoot := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have root := Real.sqrt_nonneg (2 : ℝ)
  have gt : (9 : ℝ)/4 < pellRoot := by unfold pellRoot; nlinarith
  have power : (2 : ℝ)^5 < pellRoot^4 := by rw [pellRoot_fourth]; norm_num; linarith
  have logs := Real.log_lt_log (by norm_num : (0 : ℝ)<2^5) power
  simpa only [Real.log_pow,Nat.cast_ofNat] using logs

/-- Strict improvement is proved symbolically; decimal approximations are not proof inputs. -/
theorem improved_certificate_exponent_gt_original : biasedLengthExponent < improvedLengthCertificate.exponent := by
  have log3 := Real.log_pos (by norm_num : (1 : ℝ)<3)
  have log2 := Real.log_pos (by norm_num : (1 : ℝ)<2)
  have separation := pellRoot_log_separation
  rw [biasedLengthExponent, BiasedCertificate.exponent,
    certificateExponent_formula,certificateExponent_formula]
  change (742*Real.log pellRoot-229*Real.log 2)/(234*Real.log 3) <
    (796*Real.log pellRoot-305*Real.log 2)/(231*Real.log 3)
  apply (div_lt_div_iff₀ (by positivity : (0 : ℝ)<234*Real.log 3)
    (by positivity : (0 : ℝ)<231*Real.log 3)).mpr
  have positive : 0<14862*Real.log pellRoot-18471*Real.log 2 := by nlinarith
  nlinarith

end
end WAVLTree
