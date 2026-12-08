import WAVLTree.LateWindowReplayKernel
import WAVLTree.GlobalReplaySource

namespace WAVLTree
noncomputable section
open Finset

theorem criticalWord_source_weight (w : List Bool) :
    centeredWordProbability criticalTheta w*Real.exp (-(criticalDualCreditLog*centeredWordBalance criticalTheta w))=
      criticalTilt^w.length*(1+criticalTilt)^(w.count false) := by
  induction w with
  | nil => simp [centeredWordProbability,centeredWordBalance]
  | cons bit w ih =>
    cases bit with
    | false =>
      have edge := ReplayEdgeKind.probability_credit_source .eligibleLeft
      change (1-criticalTheta)*Real.exp (-(criticalDualCreditLog*criticalTheta))=criticalTilt+criticalTilt^2 at edge
      have probability : centeredWordProbability criticalTheta (false::w)=
          (1-criticalTheta)*centeredWordProbability criticalTheta w := rfl
      have balance : centeredWordBalance criticalTheta (false::w)=criticalTheta+centeredWordBalance criticalTheta w := by
        simp [centeredWordBalance]
      rw [probability,balance,show -(criticalDualCreditLog*(criticalTheta+centeredWordBalance criticalTheta w))=
        -(criticalDualCreditLog*criticalTheta)+-(criticalDualCreditLog*centeredWordBalance criticalTheta w) by ring,Real.exp_add]
      calc
        _ = ((1-criticalTheta)*Real.exp (-(criticalDualCreditLog*criticalTheta)))*
            (centeredWordProbability criticalTheta w*Real.exp (-(criticalDualCreditLog*centeredWordBalance criticalTheta w))) := by ring
        _ = (criticalTilt+criticalTilt^2)*(criticalTilt^w.length*(1+criticalTilt)^(w.count false)) := by rw [edge,ih]
        _ = _ := by simp [List.length_cons,List.count_cons,pow_succ] <;> ring
    | true =>
      have edge := ReplayEdgeKind.probability_credit_source .plainOne
      change criticalTheta*Real.exp (-(criticalDualCreditLog*(criticalTheta-1)))=criticalTilt at edge
      have probability : centeredWordProbability criticalTheta (true::w)=
          criticalTheta*centeredWordProbability criticalTheta w := rfl
      have balance : centeredWordBalance criticalTheta (true::w)=criticalTheta-1+centeredWordBalance criticalTheta w := by
        simp [centeredWordBalance]
      rw [probability,balance,show -(criticalDualCreditLog*(criticalTheta-1+centeredWordBalance criticalTheta w))=
        -(criticalDualCreditLog*(criticalTheta-1))+-(criticalDualCreditLog*centeredWordBalance criticalTheta w) by ring,Real.exp_add]
      calc
        _ = (criticalTheta*Real.exp (-(criticalDualCreditLog*(criticalTheta-1))))*
            (centeredWordProbability criticalTheta w*Real.exp (-(criticalDualCreditLog*centeredWordBalance criticalTheta w))) := by ring
        _ = criticalTilt*(criticalTilt^w.length*(1+criticalTilt)^(w.count false)) := by rw [edge,ih]
        _ = _ := by simp [List.length_cons,List.count_cons,pow_succ] <;> ring

/-- The path mass and normalized binomial kernel reproduce EXACTLY the
integer original-position replay multiplicities in the unchanged program. -/
theorem lateWindowWords_replay_identity (H e t M : Nat) (A : ℝ) (Ap : 0≤A) (depth : e+t≤H) :
    (((lateWindowWords e t A M).card*(e+t-M).choose (H-(e+t)):Nat):ℝ)*criticalTilt^H=
      lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-M)*
        Real.exp (-(criticalDualCreditLog*(criticalTheta*(e+t:ℝ)-M)))*
          replayKernel criticalTilt (e+t-M) (H-(e+t):Nat) := by
  have sumWeight : lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-M)*
      Real.exp (-(criticalDualCreditLog*(criticalTheta*(e+t:ℝ)-M)))=
      ((lateWindowWords e t A M).card:ℝ)*criticalTilt^(e+t)*(1+criticalTilt)^(e+t-M) := by
    rw [lateWindowEndpointMass_fiber e t A Ap M,sum_mul]
    have each (w : List Bool) (hw : w∈lateWindowWords e t A M) :
        centeredWordProbability criticalTheta w*Real.exp (-(criticalDualCreditLog*(criticalTheta*(e+t:ℝ)-M)))=
          criticalTilt^(e+t)*(1+criticalTilt)^(e+t-M) := by
      obtain ⟨accepted,count⟩ := mem_filter.mp hw
      have len := ((lateWindowPrefixes_mem e (e+t) 0 A (by norm_num) Ap w).mp accepted).1
      have counts := bool_count_total w
      have falseCount : w.count false=e+t-M := by omega
      have endpoint : centeredWordBalance criticalTheta w=criticalTheta*(e+t:ℝ)-M := by
        rw [centeredWordBalance_count,len,count]
        push_cast
        rfl
      rw [←endpoint,criticalWord_source_weight,len,falseCount]
    rw [sum_congr rfl each]
    simp only [sum_const,nsmul_eq_mul]
    ring
  rw [sumWeight,replayKernel_nat criticalTilt criticalTilt_pos]
  have denominator : (1+criticalTilt)^(e+t-M)≠0 := pow_ne_zero _ (by linarith [criticalTilt_pos])
  have power : criticalTilt^(e+t)*criticalTilt^(H-(e+t))=criticalTilt^H := by rw [←pow_add,Nat.add_sub_of_le depth]
  push_cast
  field_simp
  have scaled := congrArg (fun z : ℝ => ((lateWindowWords e t A M).card:ℝ)*
    ((e+t-M).choose (H-(e+t)):ℝ)*z) power
  nlinarith only [scaled]

theorem lateWindowBarrier_dual_weight (H : Nat) (positive : 0<H) :
    Real.exp (criticalDualCreditLog*lateWindowBarrier H)=(H:ℝ)^criticalDensityPower := by
  have Hp : 0<(H:ℝ) := by exact_mod_cast positive
  rw [criticalDualCreditLog_density,lateWindowBarrier,Real.rpow_def_of_pos Hp]
  congr 1
  field_simp [criticalCreditLog_pos.ne']
  <;> ring

theorem lateWindow_endpoint_dual_lower (H d M : Nat) (positive : 0<H)
    (ending : criticalTheta*d-M+lateWindowBarrier H≤2) :
    Real.exp (-2*criticalDualCreditLog)*(H:ℝ)^criticalDensityPower≤
      Real.exp (-(criticalDualCreditLog*(criticalTheta*d-M))) := by
  have vp := criticalDualCreditLog_pos
  have exponents : -2*criticalDualCreditLog+criticalDualCreditLog*lateWindowBarrier H≤
      -(criticalDualCreditLog*(criticalTheta*d-M)) := by nlinarith only [ending,vp]
  have bound := Real.exp_le_exp.mpr exponents
  rw [Real.exp_add,lateWindowBarrier_dual_weight H positive] at bound
  exact bound

end
end WAVLTree
