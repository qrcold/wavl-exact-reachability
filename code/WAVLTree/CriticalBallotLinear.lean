import WAVLTree.CenteredBallotDecay

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

/-- Exact point mass on the SAME criticalWords previously used in the
real target family, not an approximate endpoint signature. -/
theorem criticalGoodMass_as_endpoint (n m : Nat) :
    centeredEndpointMass criticalTheta n 0 (criticalTheta*n-m) 0=criticalGoodMass n m := by
  rw [centeredEndpointMass_critical_prefixes n 0 (criticalTheta*n-m) 0 (by norm_num)]
  simp only [zero_add,Nat.cast_zero,add_zero,mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have sets : (criticalPrefixes n 0).filter (fun w => criticalTheta*n-m≤criticalBalance w ∧
        criticalBalance w≤criticalTheta*n-m)=criticalWords n m := by
    rw [←criticalWords_prefix_fiber]
    apply filter_congr
    intro w hw
    have len := ((criticalPrefixes_mem n 0 (by norm_num) w).mp hw).1
    rw [criticalBalance_count,len]
    constructor
    · intro h
      have count : (w.count true:ℝ)=(m:ℝ) := by linarith [h.1,h.2]
      exact_mod_cast count
    · intro count
      simp only [count,le_refl,and_self]
  rw [sets]
  have each (w : List Bool) (hw : w∈criticalWords n m) :
      criticalPathProbability w=criticalTheta^m*(1-criticalTheta)^(n-m) := by
    have words := (mem_filter.mp hw).1
    obtain ⟨len,count⟩ := (binaryWords_mem n m w).mp words
    have total := bool_count_total w
    have falseCount : w.count false=n-m := by omega
    simp only [criticalPathProbability,count,falseCount]
  rw [sum_congr rfl each]
  simp only [sum_const,nsmul_eq_mul,criticalGoodMass]
  ring

/-- The old cubic endpoint-credit loss is replaced by a linear one,
for actual legal target prefixes and the original q-weights. -/
theorem criticalGoodMass_linear_endpoint (n m : Nat) (credit : (m:ℝ)≤criticalTheta*n) :
    criticalGoodMass n m*(n:ℝ)*Real.sqrt (n:ℝ)≤
      2*centeredBallotConstant criticalTheta*(criticalTheta*n-m+1) := by
  have bound := centeredEndpointMass_local (p:=criticalTheta) (Or.inl rfl) n 0
    (criticalTheta*n-m) 0 (by norm_num) (by linarith)
  rw [criticalGoodMass_as_endpoint] at bound
  norm_num only [Nat.cast_zero,zero_add,add_zero,mul_one] at bound
  nlinarith only [bound]

end
end WAVLTree
