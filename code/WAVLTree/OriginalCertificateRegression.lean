import WAVLTree.IntegerLengthCertificates

namespace WAVLTree
noncomputable section
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def originalLengthCertificate : BiasedCertificate := ⟨200,170,402,171,234,371⟩

theorem originalLengthCertificate_valid : ValidBiasedCertificate originalLengthCertificate := by decide

theorem originalLengthCertificate_exponent : originalLengthCertificate.exponent = biasedLengthExponent := rfl

theorem originalLengthCertificate_core (m : Nat) :
    certificateCore originalLengthCertificate m = biasedLengthCore m := rfl

/-- Same certificate, same family and same threshold, now through the parameterized theorem. -/
theorem original_certificate_real_every_size (n : Nat) (hn : 16*3^468≤n+1) :
    ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
      LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
      biasedLengthConstant*(n+1 : ℝ)^biasedLengthExponent ≤ (ops.length : ℝ) :=
  certificate_real_every_size originalLengthCertificate originalLengthCertificate_valid n hn

theorem original_certificate_real_lower_bound : RealLengthLowerBound biasedLengthExponent :=
  valid_certificate_lower_bound originalLengthCertificate originalLengthCertificate_valid

end
end WAVLTree
