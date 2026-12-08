import WAVLTree.LateWindowSpaceBudget
import WAVLTree.CriticalWindowGeometry

namespace WAVLTree
noncomputable section
open Finset

def lateWindowEarly (H : Nat) : Nat := criticalWindowCenter H-2*criticalWindowWidth H
def lateWindowDuration (H : Nat) : Nat := 3*criticalWindowWidth H+1
def lateWindowBarrier (H : Nat) : ℝ := Real.log (H:ℝ)/criticalCreditLog
def lateWindowFamily (H : Nat) : Tree :=
  lateWindowStress H (lateWindowEarly H) (lateWindowDuration H) (lateWindowBarrier H)

theorem lateWindowEarly_bounds (H : Nat) (large : 1024≤H) :
    0<lateWindowEarly H ∧ H≤4*lateWindowEarly H ∧
      lateWindowEarly H+2*criticalWindowWidth H=criticalWindowCenter H := by
  have centerMem : criticalWindowCenter H∈criticalDepthWindow H := by
    apply mem_image.mpr
    exact ⟨0,mem_range.mpr (by omega),by simp⟩
  have properties := criticalDepthWindow_properties H (criticalWindowCenter H) large centerMem
  have centerR : (3:ℝ)*(criticalWindowCenter H+1:ℝ)>2*H := by
    let C := criticalWindowCenter H
    have denp : 0<1+criticalEndpointFraction := by linarith [criticalEndpointFraction_coarse.1]
    have high : (H:ℝ)/(1+criticalEndpointFraction)<(C:ℝ)+1 := Nat.lt_floor_add_one _
    have multiplied := (div_lt_iff₀ denp).mp high
    have Cp : 0≤(C:ℝ)+1 := by positivity
    have denBound := mul_le_mul_of_nonneg_right
      (show 1+criticalEndpointFraction≤3/2 by linarith [criticalEndpointFraction_coarse.2]) Cp
    dsimp [C] at multiplied denBound
    nlinarith only [multiplied,denBound]
  have centerNat : 2*H<3*(criticalWindowCenter H+1) := by exact_mod_cast centerR
  have widthRoot : 16*criticalWindowWidth H≤H.sqrt := by unfold criticalWindowWidth; omega
  have widthH := widthRoot.trans (Nat.sqrt_le_self H)
  unfold lateWindowEarly
  omega

theorem lateWindowDuration_bound (H : Nat) (large : 1024≤H) :
    (lateWindowDuration H:ℝ)≤4*Real.sqrt (H:ℝ) := by
  have widthRoot : 16*criticalWindowWidth H≤H.sqrt := by unfold criticalWindowWidth; omega
  have sqrtp : 1≤H.sqrt := Nat.le_sqrt.mpr (by omega)
  have natural : lateWindowDuration H≤4*H.sqrt := by unfold lateWindowDuration; omega
  have naturalR : (lateWindowDuration H:ℝ)≤4*(H.sqrt:ℝ) := by exact_mod_cast natural
  have sq := Nat.sqrt_le' H
  have sqR : (H.sqrt:ℝ)^2≤H := by exact_mod_cast sq
  have roots : (H.sqrt:ℝ)≤Real.sqrt (H:ℝ) := by
    have hp : (0:ℝ)≤H.sqrt := by positivity
    nlinarith only [hp,sqR,Real.sq_sqrt (show 0≤(H:ℝ) by positivity),Real.sqrt_nonneg (H:ℝ)]
  linarith only [naturalR,roots]

theorem lateWindowBarrier_properties (H : Nat) (positive : 0<H) :
    0≤lateWindowBarrier H ∧ criticalCreditWeight (lateWindowBarrier H)=(H:ℝ) := by
  have Hp : 0<(H:ℝ) := by exact_mod_cast positive
  have H1 : (1:ℝ)≤H := by exact_mod_cast positive
  constructor
  · exact div_nonneg (Real.log_nonneg H1) criticalCreditLog_pos.le
  · unfold criticalCreditWeight lateWindowBarrier
    rw [div_mul_cancel₀ _ criticalCreditLog_pos.ne',Real.exp_log Hp]

theorem lateWindowFamily_budget (H : Nat) (large : 1024≤H) :
    (lateWindowDuration H:ℝ)*criticalCreditWeight (lateWindowBarrier H)≤
      32*(lateWindowEarly H:ℝ)*Real.sqrt (lateWindowEarly H:ℝ) := by
  have early := lateWindowEarly_bounds H large
  have sizeR : (H:ℝ)≤4*(lateWindowEarly H:ℝ) := by exact_mod_cast early.2.1
  have Hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have ep : 0<(lateWindowEarly H:ℝ) := by exact_mod_cast early.1
  have roots : Real.sqrt (H:ℝ)≤2*Real.sqrt (lateWindowEarly H:ℝ) := by
    nlinarith only [sizeR,Real.sq_sqrt Hp.le,Real.sq_sqrt ep.le,
      Real.sqrt_nonneg (H:ℝ),Real.sqrt_nonneg (lateWindowEarly H:ℝ)]
  rw [(lateWindowBarrier_properties H (by omega)).2]
  have duration := lateWindowDuration_bound H large
  have first := mul_le_mul_of_nonneg_right duration Hp.le
  have second := mul_le_mul sizeR roots (Real.sqrt_nonneg (H:ℝ)) (by positivity : 0≤4*(lateWindowEarly H:ℝ))
  nlinarith only [first,second]

def lateWindowFamilyConstant : ℝ :=
  2*(1+criticalPrefixBudgetConstant-criticalPrefixBudgetShift+32*lateWindowFrontierConstant)+2

theorem lateWindowFamily_wavl (H : Nat) (positive : 0<H) : WAVL (lateWindowFamily H) :=
  lateWindowStress_wavl H _ _ _ positive

theorem lateWindowFamily_level (H : Nat) : level (lateWindowFamily H)=H+2 := rfl

/-- The growing late window and logarithmically descending barrier are
realizable at the same constant target density as the old family. -/
theorem lateWindowFamily_size_upper (H : Nat) (large : 1024≤H) :
    (size (lateWindowFamily H)+1:ℝ)≤lateWindowFamilyConstant*(Real.sqrt 2)^H := by
  have early := lateWindowEarly_bounds H large
  have barrier := lateWindowBarrier_properties H (by omega)
  have left := lateWindowTarget_uniform_space H (lateWindowEarly H) (lateWindowDuration H)
    (lateWindowBarrier H) 32 early.1 barrier.1 (lateWindowFamily_budget H large)
    none (some (freshAux none none))
  have right := ballotFill_size_bound H (some (freshAux none none)) none
  simp only [lateWindowFamily,lateWindowStress,size,Nat.cast_add,Nat.cast_one]
  unfold lateWindowFamilyConstant
  nlinarith only [left,right]

theorem lateWindowFamily_size_lower (H : Nat) (positive : 0<H) :
    2*(Real.sqrt 2)^H≤(size (lateWindowFamily H)+1:ℝ) := by
  have bound := rankWAVL_sqrt_slots (lateWindowFamily_wavl H positive).1
  rw [lateWindowFamily_level,pow_add,Real.sq_sqrt (by norm_num)] at bound
  nlinarith only [bound]

end
end WAVLTree
