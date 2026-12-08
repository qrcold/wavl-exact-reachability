import WAVLTree.OriginalLargeLabels
import WAVLTree.LateWindowLogLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace WAVLTree
noncomputable section
open Filter Topology

def replayBalancingBarrier (B : Nat) : ℝ := Real.log (B:ℝ)/criticalCreditLog
def sharpReplayConstant : ℝ := 2*replaySourceClassBudget+16*criticalWalkConstant

theorem sharpReplayConstant_positive : 0<sharpReplayConstant := by
  unfold sharpReplayConstant
  have a := replaySourceClassBudget_positive
  have b := criticalWalkConstant_properties.1
  positivity

theorem replayBalancingBarrier_exponentials (B : Nat) (Bp : 0<B) :
    Real.exp (criticalDualCreditLog*replayBalancingBarrier B)=(B:ℝ)^criticalDensityPower ∧
      Real.exp (-(criticalCreditRemainder*replayBalancingBarrier B))=(B:ℝ)^(criticalDensityPower-1) := by
  have positive : 0<(B:ℝ) := by exact_mod_cast Bp
  constructor
  · rw [Real.rpow_def_of_pos positive]
    congr 1
    rw [criticalDualCreditLog_density]
    unfold replayBalancingBarrier
    field_simp [criticalCreditLog_pos.ne']
  · rw [Real.rpow_def_of_pos positive]
    congr 1
    unfold criticalCreditRemainder replayBalancingBarrier
    rw [criticalDualCreditLog_density]
    field_simp [criticalCreditLog_pos.ne']
    <;> ring

theorem replayBalancingBarrier_small :
    ∀ᶠ B : Nat in atTop,2≤B ∧ 0≤replayBalancingBarrier B ∧
      replayBalancingBarrier B≤Real.sqrt (B/2:Nat) := by
  have logarithm := (isLittleO_log_rpow_atTop (r:=(1:ℝ)/2) (by norm_num)).bound
    (show 0<criticalCreditLog/2 by have := criticalCreditLog_pos; positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually logarithm,eventually_ge_atTop 2] with B bound large
  have castB : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by omega)
  have rootB := Real.sq_sqrt (show 0≤(B:ℝ) by positivity)
  have rootHalf := Real.sq_sqrt (show (0:ℝ)≤(B/2:Nat) by positivity)
  have half : B≤4*(B/2) := by omega
  have halfR : (B:ℝ)≤4*(B/2:Nat) := by exact_mod_cast half
  have roots : Real.sqrt (B:ℝ)/2≤Real.sqrt (B/2:Nat) := by
    nlinarith only [rootB,rootHalf,halfR,Real.sqrt_nonneg (B:ℝ),Real.sqrt_nonneg (B/2:Nat)]
  simp only [Real.norm_eq_abs] at bound
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity : 0≤(B:ℝ)) ((1:ℝ)/2)),
    ←Real.sqrt_eq_rpow] at bound
  have logBound : Real.log (B:ℝ)≤criticalCreditLog/2*Real.sqrt (B:ℝ) := (le_abs_self _).trans bound
  have barrier : replayBalancingBarrier B≤Real.sqrt (B:ℝ)/2 := by
    unfold replayBalancingBarrier
    apply (div_le_iff₀ criticalCreditLog_pos).mpr
    nlinarith only [logBound]
  refine ⟨large,div_nonneg (Real.log_nonneg castB) criticalCreditLog_pos.le,barrier.trans roots⟩

theorem originalEligibleKernelFold_balanced {t : Tree} (ht : RankWAVL t) (B : Nat) (large : 2≤B)
    (small : replayBalancingBarrier B≤Real.sqrt (B/2:Nat)) (H : Int) :
    originalEligibleKernelFold t B 0 H*(B:ℝ)^lateWindowLogExponent≤sharpReplayConstant*rankSlotDensity t := by
  have Bp : 0<B := by omega
  have positive : 0<(B:ℝ) := by exact_mod_cast Bp
  have castB : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by omega)
  have Ap : 0≤replayBalancingBarrier B := div_nonneg (Real.log_nonneg castB) criticalCreditLog_pos.le
  have low := originalLowBarrierFold_density ht B large (replayBalancingBarrier B) H Ap small
  have high := originalHighBarrierFold_budget ht B 0 H 0 (replayBalancingBarrier B)
  simp only [add_zero] at high
  rw [(replayBalancingBarrier_exponentials B Bp).1] at low
  rw [(replayBalancingBarrier_exponentials B Bp).2] at high
  have sqrtB := Real.sq_sqrt positive.le
  have successor : (B:ℝ)<((B.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' B
  have rootBound : Real.sqrt (B:ℝ)≤(B.sqrt:ℝ)+1 := by
    have nonnegative : 0≤(B.sqrt:ℝ) := by positivity
    nlinarith only [sqrtB,successor,nonnegative,Real.sqrt_nonneg (B:ℝ)]
  have rootPaid : (16/(B.sqrt+1:ℝ))*Real.sqrt (B:ℝ)≤16 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0:ℝ)<B.sqrt+1 by positivity)).mpr
    nlinarith only [rootBound]
  have merge : (B:ℝ)*(B:ℝ)^(criticalDensityPower-1)=(B:ℝ)^criticalDensityPower := by
    calc
      _ = (B:ℝ)^(1:ℝ)*(B:ℝ)^(criticalDensityPower-1) := by rw [Real.rpow_one]
      _ = (B:ℝ)^((1:ℝ)+(criticalDensityPower-1)) := (Real.rpow_add positive _ _).symm
      _ = _ := by congr 1; ring
  have eps : (16/(B.sqrt+1:ℝ))*((B:ℝ)*Real.sqrt (B:ℝ))*(B:ℝ)^(criticalDensityPower-1)≤
      16*(B:ℝ)^criticalDensityPower := by
    have paid := mul_le_mul_of_nonneg_right rootPaid (Real.rpow_pos_of_pos positive criticalDensityPower).le
    have cancel : (16/(B.sqrt+1:ℝ))*((B:ℝ)*Real.sqrt (B:ℝ))*(B:ℝ)^(criticalDensityPower-1)=
        ((16/(B.sqrt+1:ℝ))*Real.sqrt (B:ℝ))*(B:ℝ)^criticalDensityPower := by
      rw [←merge]
      ring
    rw [cancel]
    exact paid
  have highScale := mul_le_mul_of_nonneg_right high
    (show 0≤(B:ℝ)*Real.sqrt (B:ℝ) by positivity)
  have highPaid := mul_le_mul_of_nonneg_right eps
    (mul_nonneg criticalWalkConstant_properties.1.le (rankSlotDensity_positive t).le)
  have split := originalEligibleKernelFold_barrier_split t B 0 H 0 (replayBalancingBarrier B)
  have full : originalEligibleKernelFold t B 0 H*((B:ℝ)*Real.sqrt (B:ℝ))≤
      sharpReplayConstant*(B:ℝ)^criticalDensityPower*rankSlotDensity t := by
    unfold sharpReplayConstant
    rw [split]
    nlinarith only [low,highScale,highPaid]
  have scale : (B:ℝ)*Real.sqrt (B:ℝ)=(B:ℝ)^lateWindowLogExponent*(B:ℝ)^criticalDensityPower := by
    calc
      _ = (B:ℝ)^((1:ℝ)+1/2) := by
        simpa only [Real.rpow_one,←Real.sqrt_eq_rpow] using (Real.rpow_add positive (1:ℝ) ((1:ℝ)/2)).symm
      _ = (B:ℝ)^(lateWindowLogExponent+criticalDensityPower) := by
        congr 1
        unfold lateWindowLogExponent
        ring
      _ = _ := Real.rpow_add positive _ _
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos positive criticalDensityPower)).mp
  rw [scale] at full
  convert full using 1 <;> ring

end
end WAVLTree
