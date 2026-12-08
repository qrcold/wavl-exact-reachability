import WAVLTree.LateWindowBridgeGeometry

namespace WAVLTree
noncomputable section
open Finset Filter Topology

def lateWindowInnerWidth (H : Nat) : Nat := (criticalWindowWidth H).sqrt

theorem lateWindowInnerWidth_tendsto : Tendsto lateWindowInnerWidth atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop ((16*k^2)^2)] with H large
  have first : 16*k^2≤H.sqrt := Nat.le_sqrt.mpr (by simpa only [pow_two] using large)
  have second : k^2≤criticalWindowWidth H := by unfold criticalWindowWidth; omega
  exact Nat.le_sqrt.mpr (by simpa only [pow_two] using second)

theorem lateWindow_height_inner_power (H : Nat) (positive : 1≤lateWindowInnerWidth H) :
    H≤4096*(lateWindowInnerWidth H)^4 := by
  let K := lateWindowInnerWidth H
  let w := criticalWindowWidth H
  have width : H.sqrt+1≤16*(w+1) := by dsimp [w,criticalWindowWidth]; omega
  have inner : w+1≤(K+1)^2 := by
    have strict := Nat.lt_succ_sqrt' w
    change w<(K+1)^2 at strict
    omega
  have first : H.sqrt+1≤16*(K+1)^2 := by omega
  have squared := Nat.mul_le_mul first first
  have root := Nat.lt_succ_sqrt' H
  have double : K+1≤2*K := by change 1≤K at positive; omega
  have fourth : (K+1)^4≤(2*K)^4 := by gcongr
  change H≤4096*K^4
  nlinarith only [squared,root,fourth]

theorem lateWindow_barrier_small_eventually :
    ∀ᶠ H : Nat in atTop,lateWindowBarrier H≤(lateWindowInnerWidth H:ℝ) := by
  have Lp := criticalCreditLog_pos
  have smallR := Real.isLittleO_log_id_atTop.bound (show 0<criticalCreditLog/8 by positivity)
  have small := tendsto_natCast_atTop_atTop.eventually smallR
  have large := tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*Real.log 4096/criticalCreditLog)
  have forK : ∀ᶠ K : Nat in atTop,
      Real.log 4096+4*Real.log (K:ℝ)≤criticalCreditLog*K := by
    filter_upwards [small,large] with K logarithm constant
    simp only [Real.norm_eq_abs,id_eq] at logarithm
    rw [abs_of_nonneg (show 0≤(K:ℝ) by positivity)] at logarithm
    have logUpper : Real.log (K:ℝ)≤criticalCreditLog/8*K := (le_abs_self _).trans logarithm
    have paid := (div_le_iff₀ Lp).mp constant
    nlinarith only [logUpper,paid]
  filter_upwards [lateWindowInnerWidth_tendsto.eventually forK,
    lateWindowInnerWidth_tendsto.eventually_ge_atTop 1,eventually_ge_atTop 1] with H smallK Kp Hp
  have Kpos : 0<(lateWindowInnerWidth H:ℝ) := by exact_mod_cast (show 0<lateWindowInnerWidth H by omega)
  have Hpos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have height : (H:ℝ)≤4096*(lateWindowInnerWidth H:ℝ)^4 := by
    exact_mod_cast lateWindow_height_inner_power H Kp
  have logged := Real.log_le_log Hpos height
  rw [Real.log_mul (by norm_num : (4096:ℝ)≠0) (pow_ne_zero _ Kpos.ne'),Real.log_pow] at logged
  norm_num only [Nat.cast_ofNat] at logged
  unfold lateWindowBarrier
  apply (div_le_iff₀ Lp).mpr
  nlinarith only [logged,smallK]

theorem lateWindow_fixed_scale_conditions (H d : Nat) (large : 1024≤H)
    (Klarge : 50≤lateWindowInnerWidth H) (hd : d∈criticalDepthWindow H) :
    let e := lateWindowEarly H
    let t := d-e
    let K := lateWindowInnerWidth H
    e+t=d ∧ 100*K≤e ∧ 9*K^2≤e ∧ 100*K≤t ∧ K^2≤t ∧ t≤12*K^2 := by
  let e := lateWindowEarly H
  let w := criticalWindowWidth H
  let K := lateWindowInnerWidth H
  have Kr : 50≤K := Klarge
  have Kw : K^2≤w := Nat.sqrt_le' w
  have wUpper : w<(K+1)^2 := Nat.lt_succ_sqrt' w
  have wPositive : 1≤w := by nlinarith only [Kr,Kw]
  have widthRoot : 16*w≤H.sqrt := by dsimp [w,criticalWindowWidth]; omega
  have squared := Nat.mul_le_mul widthRoot widthRoot
  have root := Nat.sqrt_le' H
  have wSquare : w≤w^2 := by nlinarith only [wPositive]
  have hBudget : 256*K^2≤H := by nlinarith only [squared,root,wSquare,Kw]
  have early := lateWindowEarly_bounds H large
  change 0<e ∧ H≤4*e ∧ e+2*w=criticalWindowCenter H at early
  obtain ⟨j,hj,equal⟩ := mem_image.mp hd
  have jw : j≤w := by simpa only [mem_range,Nat.lt_succ_iff] using hj
  have dj : d=criticalWindowCenter H+j := equal.symm
  have de : e≤d := by omega
  have tLo : 2*w≤d-e := by omega
  have tHi : d-e≤3*w := by omega
  have Kl : 100*K≤2*K^2 := by nlinarith only [Kr]
  have Ktwo : K+1≤2*K := by omega
  have Ksquare : (K+1)^2≤4*K^2 := by nlinarith only [Ktwo,Kr]
  change e+(d-e)=d ∧ 100*K≤e ∧ 9*K^2≤e ∧ 100*K≤d-e ∧ K^2≤d-e ∧ d-e≤12*K^2
  refine ⟨Nat.add_sub_of_le de,?_,?_,?_,?_,?_⟩
  · nlinarith only [hBudget,early.2.1,Kl]
  · omega
  · omega
  · omega
  · nlinarith only [tHi,wUpper,Ksquare]

/-- The bridge lower bound applies at every critical depth of every
sufficiently large real input family, with a uniform positive constant. -/
theorem lateWindow_endpoint_lower_eventually :
    ∀ᶠ H : Nat in atTop,∀ d∈criticalDepthWindow H,
      criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16≤
        48*(H:ℝ)*Real.sqrt (H:ℝ)*
          lateWindowEndpointMass (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)
            (criticalTheta*d-lateWindowRightCount (lateWindowEarly H) (d-lateWindowEarly H) (lateWindowBarrier H)) := by
  filter_upwards [eventually_ge_atTop 1024,lateWindowInnerWidth_tendsto.eventually_ge_atTop 50,
    lateWindow_barrier_small_eventually] with H large Klarge smallBarrier
  intro d hd
  have conditions := lateWindow_fixed_scale_conditions H d large Klarge hd
  let e := lateWindowEarly H
  let t := d-e
  have barrier := lateWindowBarrier_properties H (by omega)
  have bound := lateWindowEndpointMass_window_lower e t (lateWindowInnerWidth H) (lateWindowBarrier H)
    (by omega) conditions.2.1 conditions.2.2.1 conditions.2.2.2.1 conditions.2.2.2.2.1
    conditions.2.2.2.2.2 barrier.1 smallBarrier
  have geometry := criticalDepthWindow_properties H d large hd
  have eH : e≤H := by have he:=conditions.1; omega
  have eHR : (e:ℝ)≤H := by exact_mod_cast eH
  have squareRoot := Real.sqrt_le_sqrt eHR
  have volume := mul_le_mul eHR squareRoot (Real.sqrt_nonneg (e:ℝ)) (Nat.cast_nonneg H)
  have mass := lateWindowEndpointMass_nonnegative e t (lateWindowBarrier H)
    (criticalTheta*(e+t:ℝ)-lateWindowRightCount e t (lateWindowBarrier H))
  have paid := mul_le_mul_of_nonneg_right volume mass
  have lengthR : (e:ℝ)+(t:ℝ)=d := by exact_mod_cast conditions.1
  change criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16≤
    48*(H:ℝ)*Real.sqrt (H:ℝ)*lateWindowEndpointMass e t (lateWindowBarrier H)
      (criticalTheta*d-lateWindowRightCount e t (lateWindowBarrier H))
  rw [←lengthR]
  nlinarith only [bound,paid]

end
end WAVLTree
