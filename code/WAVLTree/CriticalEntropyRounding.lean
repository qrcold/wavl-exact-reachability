import WAVLTree.CriticalConstantDensity

namespace WAVLTree
noncomputable section
open Filter Topology

/-- The entropy of a fixed positive three-way distribution loses only a
bounded amount under the actual integer roundings. -/
theorem negMulLog_interval_lipschitz {a x y : ℝ} (ha : 0<a)
    (hx : x∈Set.Icc a 1) (hy : y∈Set.Icc a 1) :
    |Real.negMulLog y-Real.negMulLog x|≤(1-Real.log a)*|y-x| := by
  have derivatives : ∀ z∈Set.Icc a (1:ℝ),
      HasDerivWithinAt Real.negMulLog (-Real.log z-1) (Set.Icc a 1) z := by
    intro z hz
    exact (Real.hasDerivAt_negMulLog (ne_of_gt (ha.trans_le hz.1))).hasDerivWithinAt
  have bound : ∀ z∈Set.Icc a (1:ℝ), ‖-Real.log z-1‖≤1-Real.log a := by
    intro z hz
    have zp : 0<z := ha.trans_le hz.1
    have loglo := Real.log_le_log ha hz.1
    have loghi : Real.log z≤0 := Real.log_nonpos zp.le hz.2
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have result := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le derivatives bound
    (convex_Icc a 1) hx hy
  simpa only [Real.norm_eq_abs] using result

def criticalThirdFraction : ℝ := 1-criticalTheta-criticalEndpointFraction
def criticalSimplexMargin : ℝ := min criticalTheta (min criticalEndpointFraction criticalThirdFraction)/2
def criticalRoundingConstant : ℝ := 4*(1-Real.log criticalSimplexMargin)

theorem criticalSimplexMargin_properties :
    0<criticalSimplexMargin ∧
    2*criticalSimplexMargin≤criticalTheta ∧
    2*criticalSimplexMargin≤criticalEndpointFraction ∧
    2*criticalSimplexMargin≤criticalThirdFraction ∧
    criticalTheta<1 ∧ criticalEndpointFraction<1 ∧ criticalThirdFraction<1 := by
  have th := criticalTheta_bounds
  have xb := criticalEndpointFraction_bounds
  have wp : 0<criticalThirdFraction := by unfold criticalThirdFraction; linarith
  have first := min_le_left criticalTheta (min criticalEndpointFraction criticalThirdFraction)
  have second := (min_le_right criticalTheta (min criticalEndpointFraction criticalThirdFraction)).trans
    (min_le_left criticalEndpointFraction criticalThirdFraction)
  have third := (min_le_right criticalTheta (min criticalEndpointFraction criticalThirdFraction)).trans
    (min_le_right criticalEndpointFraction criticalThirdFraction)
  have positive : 0<min criticalTheta (min criticalEndpointFraction criticalThirdFraction) := by
    exact lt_min (by linarith) (lt_min xb.1 wp)
  unfold criticalSimplexMargin
  refine ⟨by positivity,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  unfold criticalThirdFraction
  linarith

theorem floor_ratio_error {a : ℝ} (ha : 0≤a) (d : Nat) (hd : 0<d) :
    |(⌊a*d⌋₊:ℝ)/d-a|≤1/(d:ℝ) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have low := Nat.floor_le (mul_nonneg ha dp.le)
  have high := Nat.lt_floor_add_one (a*d)
  apply abs_le.mpr
  constructor
  · have target : -(1:ℝ)≤(⌊a*d⌋₊:ℝ)-a*d := by linarith
    have fraction := div_le_div_of_nonneg_right target dp.le
    convert fraction using 1 <;> field_simp <;> ring
  · have ratio : (⌊a*d⌋₊:ℝ)/d≤a := (div_le_iff₀ dp).mpr low
    have ip : (0:ℝ)≤1/d := by positivity
    linarith

theorem critical_rounded_entropy_bounded_loss :
    ∀ᶠ d : Nat in atTop,
      (d:ℝ)*ternaryEntropy criticalTheta criticalEndpointFraction-criticalRoundingConstant≤
        d*ternaryEntropy (criticalRightCount d/d) (criticalEndpoint d/d) := by
  have props := criticalSimplexMargin_properties
  let a := criticalSimplexMargin
  have ap : 0<a := props.1
  have thLow : a<criticalTheta := by dsimp [a]; linarith [props.2.1]
  have xLow : a<criticalEndpointFraction := by dsimp [a]; linarith [props.2.2.1]
  have wLow : a<criticalThirdFraction := by dsimp [a]; linarith [props.2.2.2.1]
  have th := (tendsto_order.mp criticalRightCount_ratio).1 a thLow
  have xr := (tendsto_order.mp criticalEndpoint_ratio).1 a xLow
  have oneLimit : Tendsto (fun _d : Nat => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have restLimit := (oneLimit.sub criticalRightCount_ratio).sub criticalEndpoint_ratio
  change Tendsto (fun d : Nat => 1-(criticalRightCount d:ℝ)/d-(criticalEndpoint d:ℝ)/d)
    atTop (𝓝 criticalThirdFraction) at restLimit
  have wr := (tendsto_order.mp restLimit).1 a wLow
  filter_upwards [th,xr,wr,criticalEndpointClasses_eventually,eventually_gt_atTop (0:Nat)] with d hth hx hw classes hd
  let u : ℝ := criticalRightCount d/d
  let v : ℝ := criticalEndpoint d/d
  let w : ℝ := 1-u-v
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have up : 0<u := ap.trans hth
  have vp : 0<v := ap.trans hx
  have wp : 0<w := ap.trans hw
  have uq : u∈Set.Icc a 1 := ⟨hth.le,by dsimp [w] at wp; linarith⟩
  have vq : v∈Set.Icc a 1 := ⟨hx.le,by dsimp [w] at wp; linarith⟩
  have wq : w∈Set.Icc a 1 := ⟨hw.le,by dsimp [w]; linarith⟩
  have θq : criticalTheta∈Set.Icc a 1 := ⟨thLow.le,props.2.2.2.2.1.le⟩
  have xq : criticalEndpointFraction∈Set.Icc a 1 := ⟨xLow.le,props.2.2.2.2.2.1.le⟩
  have rq : criticalThirdFraction∈Set.Icc a 1 := ⟨wLow.le,props.2.2.2.2.2.2.le⟩
  have e1 := floor_ratio_error (by linarith [criticalTheta_bounds.1] : 0≤criticalTheta) d hd
  have e2 := floor_ratio_error criticalEndpointFraction_bounds.1.le d hd
  change |u-criticalTheta|≤1/(d:ℝ) at e1
  change |v-criticalEndpointFraction|≤1/(d:ℝ) at e2
  have e3 : |w-criticalThirdFraction|≤2/(d:ℝ) := by
    have h := abs_add_le (u-criticalTheta) (v-criticalEndpointFraction)
    have eq : w-criticalThirdFraction= -((u-criticalTheta)+(v-criticalEndpointFraction)) := by
      dsimp [w,criticalThirdFraction]; ring
    rw [eq,abs_neg]
    calc
      _ ≤ |u-criticalTheta|+|v-criticalEndpointFraction| := h
      _ ≤ 1/(d:ℝ)+1/(d:ℝ) := add_le_add e1 e2
      _ = 2/(d:ℝ) := by ring
  let C : ℝ := 1-Real.log a
  have Cp : 0≤C := by
    have a1 : a≤1 := θq.1.trans θq.2
    have loga := Real.log_nonpos ap.le a1
    dsimp [C]; linarith
  have b1 := negMulLog_interval_lipschitz ap θq uq
  have b2 := negMulLog_interval_lipschitz ap xq vq
  have b3 := negMulLog_interval_lipschitz ap rq wq
  have bound1 := b1.trans (mul_le_mul_of_nonneg_left e1 Cp)
  have bound2 := b2.trans (mul_le_mul_of_nonneg_left e2 Cp)
  have bound3 := b3.trans (mul_le_mul_of_nonneg_left e3 Cp)
  have l1 := (abs_le.mp bound1).1
  have l2 := (abs_le.mp bound2).1
  have l3 := (abs_le.mp bound3).1
  have scaled1 := mul_le_mul_of_nonneg_left l1 dp.le
  have scaled2 := mul_le_mul_of_nonneg_left l2 dp.le
  have scaled3 := mul_le_mul_of_nonneg_left l3 dp.le
  have one : (d:ℝ)*(C*(1/(d:ℝ)))=C := by field_simp
  have two : (d:ℝ)*(C*(2/(d:ℝ)))=2*C := by field_simp
  dsimp [C] at one two
  simp only [mul_neg,one,two] at scaled1 scaled2 scaled3
  change _≤(d:ℝ)*(Real.negMulLog u+Real.negMulLog v+Real.negMulLog w)
  unfold ternaryEntropy criticalRoundingConstant
  change (d:ℝ)*(Real.negMulLog criticalTheta+Real.negMulLog criticalEndpointFraction+
      Real.negMulLog criticalThirdFraction)-4*(1-Real.log a)≤_
  nlinarith

end
end WAVLTree
