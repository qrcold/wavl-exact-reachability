import WAVLTree.OptimalDistanceBounds
import WAVLTree.OptimalSpaceUpper
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Defs

namespace WAVLTree

open Filter Asymptotics

/-- The exponent in the existing ternary space bound, with no optimized parameter. -/
noncomputable def spaceDistanceExponent : ℝ := Real.logb 3 6

theorem spaceDistanceExponent_bounds : 1<spaceDistanceExponent ∧ spaceDistanceExponent<2 := by
  unfold spaceDistanceExponent
  constructor
  · apply (Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ)<3) (by norm_num : (0:ℝ)<6)).mpr
    norm_num
  · apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<3) (by norm_num : (0:ℝ)<6)).mpr
    norm_num

theorem three_rpow_spaceDistanceExponent : (3:ℝ)^spaceDistanceExponent=6 := by
  exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem space_ternary_power_identity (j : Nat) :
    ((3:ℝ)^j)^spaceDistanceExponent=(6:ℝ)^j := by
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),
    mul_comm (j:ℝ) spaceDistanceExponent,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),three_rpow_spaceDistanceExponent]

/-- Direct conversion of the proved integer baseWeight_ternary_envelope.
The integer log chooses one ternary band and loses a fixed factor six. -/
theorem baseWeight_space_power {target : Tree} (valid : RankWAVL target) :
    (baseWeight target:ℝ)≤18*(size target+1:ℝ)^spaceDistanceExponent := by
  let j := Nat.log 3 (size target+1)
  have lo : 3^j≤size target+1 := Nat.pow_log_le_self 3 (by omega)
  have hi : size target+1<3^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1<3) _
  have envelope := baseWeight_ternary_envelope valid (j+1) (Nat.le_of_lt hi)
  have envelopeR : (baseWeight target:ℝ)≤18*(6:ℝ)^j := by
    have cast : (baseWeight target:ℝ)≤3*(6:ℝ)^(j+1) := by exact_mod_cast envelope
    rw [pow_succ] at cast
    nlinarith only [cast]
  have loR : (3:ℝ)^j≤(size target+1:ℝ) := by exact_mod_cast lo
  have exponent : 0≤spaceDistanceExponent := by linarith [spaceDistanceExponent_bounds.1]
  have raised := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(3:ℝ)^j) loR exponent
  rw [space_ternary_power_identity] at raised
  exact envelopeR.trans (mul_le_mul_of_nonneg_left raised (by norm_num : (0:ℝ)≤18))

theorem structuralBase_slots_space_power {target : Tree} (valid : RankWAVL target) :
    (size (structuralBase target)+1:ℝ)≤18*(size target+1:ℝ)^spaceDistanceExponent := by
  have bound := baseWeight_space_power valid
  rw [←structuralBase_slots] at bound
  simpa only [Nat.cast_add,Nat.cast_one] using bound

theorem structuralBase_space_power {target : Tree} (valid : RankWAVL target) :
    (size (structuralBase target):ℝ)≤18*(size target+1:ℝ)^spaceDistanceExponent := by
  have bound := structuralBase_slots_space_power valid
  linarith only [bound]

/-- An interface assumption discharged by the new actual construction.
This statement asserts actual runs, with no reference to the old recipe length. -/
def LinearRestoreConstructionBound : Prop :=
  ∀ target : Tree, WAVL target → ∃ ops ev,
    ValidNoRotationRun .nil ops target ev ∧ ops.length≤5*size (structuralBase target)

theorem shortestDistance_ternary_from_linear_restore (construction : LinearRestoreConstructionBound)
    {target : Tree} (valid : WAVL target) (j : Nat) (sizeBound : size target+1≤3^j) :
    shortestDistance target≤15*6^j := by
  obtain ⟨ops,ev,run,length⟩ := construction target valid
  have minimal := shortestDistance_le_run valid run
  have slots := structuralBase_slots target
  have space := baseWeight_ternary_envelope valid.1 j sizeBound
  omega

theorem worstShortestDistance_ternary_from_linear_restore (construction : LinearRestoreConstructionBound)
    (n j : Nat) (sizeBound : n+1≤3^j) : worstShortestDistance n≤15*6^j := by
  unfold worstShortestDistance
  apply csSup_le'
  rintro d ⟨target,valid,sz,rfl⟩
  exact shortestDistance_ternary_from_linear_restore construction valid j (by rw [sz]; exact sizeBound)

theorem linear_restore_power_construction (construction : LinearRestoreConstructionBound)
    {target : Tree} (valid : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      (ops.length:ℝ)≤90*(size target+1:ℝ)^spaceDistanceExponent := by
  obtain ⟨ops,ev,run,length⟩ := construction target valid
  have lengthR : (ops.length:ℝ)≤5*(size (structuralBase target):ℝ) := by exact_mod_cast length
  have space := structuralBase_space_power valid.1
  exact ⟨ops,ev,run,by nlinarith only [lengthR,space]⟩

theorem shortestDistance_space_power (construction : LinearRestoreConstructionBound)
    {target : Tree} (valid : WAVL target) :
    (shortestDistance target:ℝ)≤90*(size target+1:ℝ)^spaceDistanceExponent := by
  obtain ⟨ops,ev,run,length⟩ := linear_restore_power_construction construction valid
  have minimal : (shortestDistance target:ℝ)≤ops.length := by exact_mod_cast shortestDistance_le_run valid run
  exact minimal.trans length

theorem worstShortestDistance_space_power (construction : LinearRestoreConstructionBound) (n : Nat) :
    (worstShortestDistance n:ℝ)≤90*(n+1:ℝ)^spaceDistanceExponent := by
  by_cases nonempty : (distanceSpectrum n).Nonempty
  · obtain ⟨target,valid,sz,attained⟩ := Nat.sSup_mem nonempty (distanceSpectrum_bounded n)
    have bound := shortestDistance_space_power construction valid
    rw [sz,attained] at bound
    exact bound
  · have empty : distanceSpectrum n=∅ := Set.not_nonempty_iff_eq_empty.mp nonempty
    have zero : worstShortestDistance n=0 := by
      unfold worstShortestDistance
      rw [empty,csSup_empty]
      rfl
    simpa only [zero,Nat.cast_zero] using
      (show (0:ℝ)≤90*(n+1:ℝ)^spaceDistanceExponent by positivity)

theorem worstShortestDistance_space_bigO (construction : LinearRestoreConstructionBound) :
    IsBigO atTop (fun n : Nat => (worstShortestDistance n:ℝ))
      (fun n : Nat => (n+1:ℝ)^spaceDistanceExponent) := by
  apply IsBigO.of_bound 90
  exact Eventually.of_forall (fun n => by
    have bound := worstShortestDistance_space_power construction n
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (show 0≤(worstShortestDistance n:ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (show 0≤(n+1:ℝ) by positivity) _)] using bound)

end WAVLTree
