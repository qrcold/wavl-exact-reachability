import WAVLTree.GlobalReplaySurvival

namespace WAVLTree
noncomputable section

theorem two_budget_holder {x y u v beta : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hu : 0≤u) (hv : 0≤v) (b0 : 0<beta) (b1 : beta<1) :
    x^beta*u^(1-beta)+y^beta*v^(1-beta)≤(x+y)^beta*(u+v)^(1-beta) := by
  have ep : 0<1-beta := by linarith
  by_cases uz : u=0
  · simp only [uz,Real.zero_rpow (ne_of_gt ep),mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy (by linarith) b0.le) (Real.rpow_nonneg hv _)
  by_cases vz : v=0
  · simp only [vz,Real.zero_rpow (ne_of_gt ep),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (by linarith) b0.le) (Real.rpow_nonneg hu _)
  have up : 0<u := lt_of_le_of_ne hu (Ne.symm uz)
  have vp : 0<v := lt_of_le_of_ne hv (Ne.symm vz)
  have sum : 0<u+v := add_pos up vp
  have q0 : 0<v/(u+v) := div_pos vp sum
  have q1 : v/(u+v)<1 := (div_lt_one sum).mpr (by linarith)
  have base := concave_density_join q0 q1 b0.le b1.le hx hy
  have other : 1-v/(u+v)=u/(u+v) := by field_simp; ring
  rw [other] at base
  have scale :
      x^beta*u^(1-beta)+y^beta*v^(1-beta)=
      (u+v)^(1-beta)*((u/(u+v))^(1-beta)*x^beta+(v/(u+v))^(1-beta)*y^beta) := by
    rw [Real.div_rpow hu sum.le,Real.div_rpow hv sum.le]
    have nz : (u+v)^(1-beta)≠0 := (Real.rpow_pos_of_pos sum _).ne'
    field_simp
    <;> ring
  rw [scale]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left base (Real.rpow_nonneg sum.le (1-beta))

/-- Source mass supported only after d actual (1,1) transitions. The source
at depth zero is the existing originalWalkAt of the protected construction. -/
def globalReplaySourceTail : Tree→Nat→ℝ
  | t,0 => originalWalkAt criticalTilt t
  | .nil,_+1 => 0
  | .node key rank l r,d+1 =>
    let e := actualReplayEdges key rank l r
    if replayBalanced rank l r then
      e.1.source*globalReplaySourceTail l d+e.2.source*globalReplaySourceTail r d
    else e.1.source*globalReplaySourceTail l (d+1)+e.2.source*globalReplaySourceTail r (d+1)

private theorem replay_holder_scale (edge : ReplayEdgeKind) (delta u : ℝ) (hd : 0≤delta) (hu : 0≤u) :
    edge.source*delta^criticalDensityPower*u^(1-criticalDensityPower)=
      (edge.rankCost*delta)^criticalDensityPower*(edge.probability*u)^(1-criticalDensityPower) := by
  rw [edge.source_factorization,Real.mul_rpow edge.rankCost_positive.le hd,
    Real.mul_rpow edge.probability_positive.le hu]
  ring

theorem globalReplaySourceTail_holder {t : Tree} (ht : RankWAVL t) (d : Nat) :
    globalReplaySourceTail t d≤criticalWalkConstant*(rankSlotDensity t)^criticalDensityPower*
      (globalReplaySurvival t d)^(1-criticalDensityPower) := by
  have cp := criticalWalkConstant_properties.1
  have bp := criticalDensityPower_bounds
  have ep : 0<1-criticalDensityPower := by linarith
  induction ht generalizing d with
  | nil =>
    cases d <;> simp [globalReplaySourceTail,globalReplaySurvival,originalWalkAt,rankSlotDensity_nil,
      Real.zero_rpow (ne_of_gt ep),cp.le]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    cases d with
    | zero =>
      have bound := originalWalkAt_critical_density valid
      rw [criticalTargetMass_rankSlotDensity] at bound
      have shift := criticalSourceShift_pos
      simpa only [globalReplaySourceTail,globalReplaySurvival,Real.one_rpow,mul_one] using
        (show originalWalkAt criticalTilt (.node key rank l r)≤criticalWalkConstant*(rankSlotDensity (.node key rank l r))^criticalDensityPower by linarith)
    | succ d =>
      let e := actualReplayEdges key rank l r
      have combine (k : Nat) :
          e.1.source*globalReplaySourceTail l k+e.2.source*globalReplaySourceTail r k≤
          criticalWalkConstant*(rankSlotDensity (.node key rank l r))^criticalDensityPower*
            (e.1.probability*globalReplaySurvival l k+e.2.probability*globalReplaySurvival r k)^(1-criticalDensityPower) := by
        have left := mul_le_mul_of_nonneg_left (il k) e.1.source_positive.le
        have right := mul_le_mul_of_nonneg_left (ir k) e.2.source_positive.le
        have holder := two_budget_holder
          (mul_nonneg e.1.rankCost_positive.le (rankSlotDensity_positive l).le)
          (mul_nonneg e.2.rankCost_positive.le (rankSlotDensity_positive r).le)
          (mul_nonneg e.1.probability_positive.le (globalReplaySurvival_bounds l k).1)
          (mul_nonneg e.2.probability_positive.le (globalReplaySurvival_bounds r k).1)
          bp.1 (by linarith : criticalDensityPower<1)
        have density := rankSlotDensity_join key rank l r valid
        change rankSlotDensity (.node key rank l r)=e.1.rankCost*rankSlotDensity l+e.2.rankCost*rankSlotDensity r at density
        rw [←density,←replay_holder_scale e.1 _ _ (rankSlotDensity_positive l).le (globalReplaySurvival_bounds l k).1,
          ←replay_holder_scale e.2 _ _ (rankSlotDensity_positive r).le (globalReplaySurvival_bounds r k).1] at holder
        have scaled := mul_le_mul_of_nonneg_left holder cp.le
        nlinarith only [left,right,scaled]
      rw [globalReplaySourceTail,globalReplaySurvival]
      split
      · exact combine d
      · exact combine (d+1)

theorem globalReplaySourceTail_decay {t : Tree} (ht : RankWAVL t) (d : Nat) (dp : 0<d) :
    globalReplaySourceTail t d*(Real.sqrt (d:ℝ))^(1-criticalDensityPower)≤
      criticalWalkConstant*replaySurvivalBudget^(1-criticalDensityPower)*rankSlotDensity t := by
  have bp := criticalDensityPower_bounds
  have ep : 0<1-criticalDensityPower := by linarith
  have survival := globalReplaySurvival_sqrt ht d dp
  have powered := Real.rpow_le_rpow
    (mul_nonneg (globalReplaySurvival_bounds t d).1 (Real.sqrt_nonneg _)) survival ep.le
  rw [Real.mul_rpow (globalReplaySurvival_bounds t d).1 (Real.sqrt_nonneg _),
    Real.mul_rpow replaySurvivalBudget_positive.le (rankSlotDensity_positive t).le] at powered
  have scaled := mul_le_mul_of_nonneg_left powered
    (mul_nonneg criticalWalkConstant_properties.1.le (Real.rpow_nonneg (rankSlotDensity_positive t).le criticalDensityPower))
  have tail := mul_le_mul_of_nonneg_right (globalReplaySourceTail_holder ht d)
    (Real.rpow_nonneg (Real.sqrt_nonneg (d:ℝ)) (1-criticalDensityPower))
  have powers : (rankSlotDensity t)^criticalDensityPower*(rankSlotDensity t)^(1-criticalDensityPower)=rankSlotDensity t := by
    rw [←Real.rpow_add (rankSlotDensity_positive t),add_sub_cancel,Real.rpow_one]
  calc
    _ ≤ criticalWalkConstant*((rankSlotDensity t)^criticalDensityPower*
        (globalReplaySurvival t d)^(1-criticalDensityPower)*(Real.sqrt (d:ℝ))^(1-criticalDensityPower)) := by nlinarith only [tail]
    _ ≤ criticalWalkConstant*((rankSlotDensity t)^criticalDensityPower*
        (replaySurvivalBudget^(1-criticalDensityPower)*(rankSlotDensity t)^(1-criticalDensityPower))) := by nlinarith only [scaled]
    _ = _ := by rw [show (rankSlotDensity t)^criticalDensityPower*
        (replaySurvivalBudget^(1-criticalDensityPower)*(rankSlotDensity t)^(1-criticalDensityPower))=
        replaySurvivalBudget^(1-criticalDensityPower)*((rankSlotDensity t)^criticalDensityPower*(rankSlotDensity t)^(1-criticalDensityPower)) by ring,powers]; ring

end
end WAVLTree
