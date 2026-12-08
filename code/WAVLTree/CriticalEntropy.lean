import WAVLTree.StructuralRealBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.IntermediateValue

namespace WAVLTree
noncomputable section

private theorem binEntropy_tenth : Real.binEntropy (1/10:ℝ)=Real.log 10-(9/10:ℝ)*Real.log 9 := by
  unfold Real.binEntropy
  norm_num only [show (1/10:ℝ)⁻¹=10 by norm_num,
    show (1:ℝ)-1/10=9/10 by norm_num,show (9/10:ℝ)⁻¹=10/9 by norm_num]
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

private theorem binEntropy_ninth : Real.binEntropy (1/9:ℝ)=Real.log 9-(8/9:ℝ)*Real.log 8 := by
  unfold Real.binEntropy
  norm_num only [show (1/9:ℝ)⁻¹=9 by norm_num,
    show (1:ℝ)-1/9=8/9 by norm_num,show (8/9:ℝ)⁻¹=9/8 by norm_num]
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

theorem criticalEntropy_bracket :
    Real.binEntropy (1/10:ℝ)<Real.log 2/2 ∧ Real.log 2/2<Real.binEntropy (1/9:ℝ) := by
  constructor
  · have comp : Real.log ((10:ℝ)^20)<Real.log ((2:ℝ)^10*(9:ℝ)^18) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at comp
    norm_num only [Nat.cast_ofNat] at comp
    rw [binEntropy_tenth]
    linarith
  · have comp : Real.log ((2:ℝ)^9*(8:ℝ)^16)<Real.log ((9:ℝ)^18) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at comp
    norm_num only [Nat.cast_ofNat] at comp
    rw [binEntropy_ninth]
    linarith

theorem criticalTheta_exists : ∃ theta : ℝ, 1/10<theta ∧ theta<1/9 ∧
    Real.binEntropy theta=Real.log 2/2 := by
  have bracket := criticalEntropy_bracket
  have image := intermediate_value_Ioo (by norm_num : (1/10:ℝ)≤1/9)
    Real.binEntropy_continuous.continuousOn bracket
  obtain ⟨theta,hbounds,heq⟩ := image
  exact ⟨theta,hbounds.1,hbounds.2,heq⟩

/-- Unique rank-density entropy balance; this is not a searched certificate. -/
def criticalTheta : ℝ := Classical.choose criticalTheta_exists

theorem criticalTheta_bounds : (1/10:ℝ)<criticalTheta ∧ criticalTheta<1/9 :=
  ⟨(Classical.choose_spec criticalTheta_exists).1,
    (Classical.choose_spec criticalTheta_exists).2.1⟩

theorem criticalTheta_entropy : Real.binEntropy criticalTheta=Real.log 2/2 :=
  (Classical.choose_spec criticalTheta_exists).2.2

theorem criticalTheta_unique {theta : ℝ} (h0 : 0≤theta) (h1 : theta≤1/2)
    (heq : Real.binEntropy theta=Real.log 2/2) : theta=criticalTheta := by
  apply Real.binEntropy_strictMonoOn.injOn
  · exact ⟨h0,by simpa only [inv_eq_one_div] using h1⟩
  · have h := criticalTheta_bounds
    constructor <;> norm_num only [inv_eq_one_div] <;> linarith
  · rw [heq,criticalTheta_entropy]

end
end WAVLTree
