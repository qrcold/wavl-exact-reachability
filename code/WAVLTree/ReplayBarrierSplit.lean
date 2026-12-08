import WAVLTree.ReplayLedgerEndpointIdentity

namespace WAVLTree
noncomputable section

def criticalCreditRemainder : ℝ := criticalCreditLog-criticalDualCreditLog

theorem criticalCreditRemainder_positive : 0<criticalCreditRemainder := by
  rw [criticalCreditRemainder,criticalDualCreditLog_density]
  have beta : criticalDensityPower<1 := by linarith [criticalDensityPower_bounds.2]
  nlinarith only [criticalCreditLog_pos,beta]

theorem ReplayEdgeKind.source_credit_rank (edge : ReplayEdgeKind) (b : ℝ) :
    edge.source*Real.exp (-(criticalCreditRemainder*(b+edge.credit)))=
      edge.rankCost*Real.exp (-(criticalCreditRemainder*b)) := by
  rw [←edge.probability_credit_source]
  rw [mul_assoc,←Real.exp_add]
  rw [show -(criticalDualCreditLog*edge.credit)+-(criticalCreditRemainder*(b+edge.credit))=
    -(criticalCreditLog*edge.credit)+-(criticalCreditRemainder*b) by unfold criticalCreditRemainder; ring,
    Real.exp_add,←mul_assoc,edge.probability_credit_cost]

def originalEligibleKernelFold : Tree→Nat→Nat→Int→ℝ
  | .nil,_,_,_ => 0
  | .node key rank l r,B,m,k =>
    let e := actualReplayEdges key rank l r
    (if B≤m then replayKernel criticalTilt m k else 0)+
      e.1.source*originalEligibleKernelFold l B (m+e.1.eligibleIncrement) (k-e.1.rankCharge)+
      e.2.source*originalEligibleKernelFold r B (m+e.2.eligibleIncrement) (k-e.2.rankCharge)

def originalLowBarrierFold : Tree→Nat→Nat→Int→ℝ→ℝ→ℝ
  | .nil,_,_,_,_,_ => 0
  | .node key rank l r,B,m,k,b,A =>
    if b+A<0 then 0 else
      let e := actualReplayEdges key rank l r
      (if B≤m then replayKernel criticalTilt m k else 0)+
        e.1.source*originalLowBarrierFold l B (m+e.1.eligibleIncrement) (k-e.1.rankCharge) (b+e.1.credit) A+
        e.2.source*originalLowBarrierFold r B (m+e.2.eligibleIncrement) (k-e.2.rankCharge) (b+e.2.credit) A

def originalHighBarrierFold : Tree→Nat→Nat→Int→ℝ→ℝ→ℝ
  | .nil,_,_,_,_,_ => 0
  | .node key rank l r,B,m,k,b,A =>
    if b+A<0 then originalEligibleKernelFold (.node key rank l r) B m k else
      let e := actualReplayEdges key rank l r
      e.1.source*originalHighBarrierFold l B (m+e.1.eligibleIncrement) (k-e.1.rankCharge) (b+e.1.credit) A+
        e.2.source*originalHighBarrierFold r B (m+e.2.eligibleIncrement) (k-e.2.rankCharge) (b+e.2.credit) A

theorem originalEligibleKernelFold_barrier_split (t : Tree) (B m : Nat) (k : Int) (b A : ℝ) :
    originalEligibleKernelFold t B m k=
      originalLowBarrierFold t B m k b A+originalHighBarrierFold t B m k b A := by
  induction t generalizing m k b with
  | nil => simp [originalEligibleKernelFold,originalLowBarrierFold,originalHighBarrierFold]
  | node key rank l r il ir =>
    rw [originalLowBarrierFold,originalHighBarrierFold]
    by_cases negative : b+A<0
    · simp only [ite_eq_left negative,zero_add]
    · simp only [ite_eq_right negative]
      rw [originalEligibleKernelFold,il,ir]
      ring

theorem originalEligibleKernelFold_walk {t : Tree} (ht : RankWAVL t) (B m : Nat) (k : Int) :
    originalEligibleKernelFold t B m k≤(16/(B.sqrt+1:ℝ))*originalWalkAt criticalTilt t := by
  induction ht generalizing m k with
  | nil => simp [originalEligibleKernelFold,originalWalkAt]
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    let e := actualReplayEdges key rank l r
    have source : (if B≤m then replayKernel criticalTilt m k else 0)≤16/(B.sqrt+1:ℝ) := by
      by_cases large : B≤m
      · rw [ite_eq_left large]
        have bound := criticalReplay_uniform_sqrt m k
        have comparison : 16/(m.sqrt+1:ℝ)≤16/(B.sqrt+1:ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact_mod_cast Nat.succ_le_succ (Nat.sqrt_le_sqrt large)
        exact bound.trans comparison
      · rw [ite_eq_right large]
        positivity
    have left := mul_le_mul_of_nonneg_left (il (m+e.1.eligibleIncrement) (k-e.1.rankCharge)) e.1.source_positive.le
    have right := mul_le_mul_of_nonneg_left (ir (m+e.2.eligibleIncrement) (k-e.2.rankCharge)) e.2.source_positive.le
    rw [originalEligibleKernelFold,originalWalkAt_actual_edges key rank l r valid]
    nlinarith only [source,left,right]

theorem originalWalkAt_linear_density {t : Tree} (ht : RankWAVL t) :
    originalWalkAt criticalTilt t≤criticalWalkConstant*rankSlotDensity t := by
  have bound := originalWalkAt_critical_density ht
  rw [criticalTargetMass_rankSlotDensity] at bound
  have density : (rankSlotDensity t)^criticalDensityPower≤rankSlotDensity t := by
    have h := Real.rpow_le_rpow_of_exponent_le (rankSlotDensity_ge_one ht)
      (show criticalDensityPower≤1 by linarith [criticalDensityPower_bounds.2])
    simpa only [Real.rpow_one] using h
  have scaled := mul_le_mul_of_nonneg_left density criticalWalkConstant_properties.1.le
  linarith only [bound,scaled,criticalSourceShift_pos]

/-- First-crossing subtrees are paid once by the exact original rank budget.
The proof follows the original tree and has no independence assumption. -/
theorem originalHighBarrierFold_budget {t : Tree} (ht : RankWAVL t)
    (B m : Nat) (k : Int) (b A : ℝ) :
    originalHighBarrierFold t B m k b A≤
      (16/(B.sqrt+1:ℝ))*criticalWalkConstant*
        Real.exp (-(criticalCreditRemainder*(A+b)))*rankSlotDensity t := by
  let K : ℝ := (16/(B.sqrt+1:ℝ))*criticalWalkConstant
  have Kp : 0≤K := by dsimp [K]; have := criticalWalkConstant_properties.1; positivity
  induction ht generalizing m k b with
  | nil =>
    simp only [originalHighBarrierFold]
    exact mul_nonneg (mul_nonneg Kp (Real.exp_pos _).le) (rankSlotDensity_positive .nil).le
  | @node key rank l r hl hr el er guard il ir =>
    have valid : RankWAVL (.node key rank l r) := .node hl hr el er guard
    let e := actualReplayEdges key rank l r
    by_cases negative : b+A<0
    · rw [originalHighBarrierFold,ite_eq_left negative]
      have first := originalEligibleKernelFold_walk valid B m k
      have second := mul_le_mul_of_nonneg_left (originalWalkAt_linear_density valid)
        (show (0:ℝ)≤16/(B.sqrt+1:ℝ) by positivity)
      have exponent : 0≤-(criticalCreditRemainder*(A+b)) := by
        have w := criticalCreditRemainder_positive
        nlinarith only [w,negative]
      have expOne : 1≤Real.exp (-(criticalCreditRemainder*(A+b))) := Real.one_le_exp_iff.mpr exponent
      have third := mul_le_mul_of_nonneg_left expOne
        (mul_nonneg Kp (rankSlotDensity_positive (.node key rank l r)).le)
      dsimp [K] at third
      nlinarith only [first,second,third]
    · rw [originalHighBarrierFold,ite_eq_right negative]
      have left := mul_le_mul_of_nonneg_left (il (m+e.1.eligibleIncrement) (k-e.1.rankCharge) (b+e.1.credit)) e.1.source_positive.le
      have right := mul_le_mul_of_nonneg_left (ir (m+e.2.eligibleIncrement) (k-e.2.rankCharge) (b+e.2.credit)) e.2.source_positive.le
      have leftCost := e.1.source_credit_rank (A+b)
      have rightCost := e.2.source_credit_rank (A+b)
      simp only [show A+(b+e.1.credit)=A+b+e.1.credit by ring,
        show A+(b+e.2.credit)=A+b+e.2.credit by ring] at left right
      have lScale := congrArg (fun z : ℝ => K*z*rankSlotDensity l) leftCost
      have rScale := congrArg (fun z : ℝ => K*z*rankSlotDensity r) rightCost
      have join := rankSlotDensity_join key rank l r valid
      have densityScale := congrArg (fun z : ℝ => K*Real.exp (-(criticalCreditRemainder*(A+b)))*z) join
      dsimp [K] at lScale rScale densityScale
      nlinarith only [left,right,lScale,rScale,densityScale]

end
end WAVLTree
