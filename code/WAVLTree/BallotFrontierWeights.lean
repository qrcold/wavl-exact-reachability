import WAVLTree.BallotEndpointMass

namespace WAVLTree
noncomputable section

def criticalCreditRatio : ℝ := (1-criticalTheta)/criticalTheta
def criticalFrontierRatio : ℝ := 8/criticalCreditRatio

theorem criticalCreditRatio_gt_eight : 8<criticalCreditRatio := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  unfold criticalCreditRatio
  apply (lt_div_iff₀ tp).mpr
  linarith [criticalTheta_bounds.2]

theorem criticalFrontierRatio_bounds : 0<criticalFrontierRatio ∧ criticalFrontierRatio<1 := by
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  unfold criticalFrontierRatio
  exact ⟨by positivity,(div_lt_one rp).mpr criticalCreditRatio_gt_eight⟩

theorem criticalCreditWeight_counts (m k : Nat) :
    criticalCreditWeight (criticalTheta*(m+k:ℝ)-m)=
      (Real.sqrt 2)^(m+k)*criticalTheta^m*(1-criticalTheta)^k := by
  unfold criticalCreditWeight
  rw [show (criticalTheta*(m+k:ℝ)-m)*criticalCreditLog=
      (m:ℝ)*((criticalTheta-1)*criticalCreditLog)+(k:ℝ)*(criticalTheta*criticalCreditLog) by ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,criticalCredit_right,criticalCredit_left,
    mul_pow,mul_pow,pow_add]
  ring

theorem criticalCreditWeight_lower_nat (b : ℝ) (j : Nat) (bound : (j:ℝ)≤b) :
    criticalCreditRatio^j≤criticalCreditWeight b := by
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  have weighted := mul_le_mul_of_nonneg_right bound criticalCreditLog_pos.le
  have exponent := Real.exp_le_exp.mpr weighted
  rw [Real.exp_nat_mul] at exponent
  have identity : Real.exp criticalCreditLog=criticalCreditRatio := by
    change Real.exp (Real.log criticalCreditRatio)=criticalCreditRatio
    exact Real.exp_log rp
  rw [identity] at exponent
  exact exponent

theorem nat_cube_le_eight_pow (B : Nat) : (B:ℝ)^3≤(8:ℝ)^B := by
  have small : (B:ℝ)≤(2:ℝ)^B := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=B)))
  have powered := pow_le_pow_left₀ (show (0:ℝ)≤B by positivity) small 3
  have identity : ((2:ℝ)^B)^3=(8:ℝ)^B := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rwa [identity] at powered

/-- A weighted endpoint bound with a summable geometric dependence on
the actual final credit. No independent maximum over credits is taken. -/
theorem criticalWords_weighted_endpoint (n m r : Nat) (mr : m≤r)
    (lo : (r:ℝ)≤criticalTheta*n) (hi : criticalTheta*n<(r+1:ℝ)) :
    ((criticalWords n m).card:ℝ)*(n:ℝ)*Real.sqrt n≤
      (8*criticalEndpointMassConstant)*(Real.sqrt 2)^n*criticalFrontierRatio^(r-m) := by
  let j := r-m
  have jEq : (j:ℝ)=(r:ℝ)-m := by dsimp [j]; exact Nat.cast_sub mr
  have cl : (j+1:ℝ)-1≤criticalTheta*n-m := by push_cast; rw [jEq]; linarith
  have ch : criticalTheta*n-m<(j+1:ℝ) := by push_cast; rw [jEq]; linarith
  have mass := criticalGoodMass_endpoint_upper n m (j+1) (by omega)
    (by simpa only [Nat.cast_add,Nat.cast_one] using cl)
    (by simpa only [Nat.cast_add,Nat.cast_one] using ch)
  push_cast at mass
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have mn : m≤n := by
    have h := mul_le_mul_of_nonneg_right (show criticalTheta≤1 by linarith [criticalTheta_bounds.2])
      (show (0:ℝ)≤n by positivity)
    exact_mod_cast (show (m:ℝ)≤n by linarith [show (m:ℝ)≤r by exact_mod_cast mr])
  have countWeight := criticalCreditWeight_counts m (n-m)
  have countEq : (m:ℝ)+((n-m:Nat):ℝ)=n := by exact_mod_cast (Nat.add_sub_of_le mn)
  have countNat : m+(n-m)=n := Nat.add_sub_of_le mn
  rw [countEq,countNat] at countWeight
  have lowerWeight := criticalCreditWeight_lower_nat (criticalTheta*n-m) j (by rw [jEq]; linarith)
  have cp : 0<criticalEndpointMassConstant := by
    unfold criticalEndpointMassConstant criticalBinomialUpperConstant criticalBinomialLowerConstant
    positivity
  have massIdentity : criticalGoodMass n m*(Real.sqrt 2)^n=
      ((criticalWords n m).card:ℝ)*criticalCreditWeight (criticalTheta*n-m) := by
    rw [countWeight]
    unfold criticalGoodMass
    ring
  have scaled := mul_le_mul_of_nonneg_right mass (show 0≤(Real.sqrt 2)^n by positivity)
  have scaledWeight := mul_le_mul_of_nonneg_left lowerWeight
    (show (0:ℝ)≤((criticalWords n m).card:ℝ)*n*Real.sqrt n by positivity)
  have weighted : criticalCreditRatio^j*(((criticalWords n m).card:ℝ)*n*Real.sqrt n)≤
      criticalEndpointMassConstant*(j+1:ℝ)^3*(Real.sqrt 2)^n := by
    have identity := congrArg (fun z : ℝ => z*(n:ℝ)*Real.sqrt n) massIdentity
    nlinarith only [scaled,scaledWeight,identity]
  have cube := nat_cube_le_eight_pow (j+1)
  push_cast at cube
  have bounded := mul_le_mul_of_nonneg_right cube
    (show 0≤criticalEndpointMassConstant*(Real.sqrt 2)^n by positivity)
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  have divided : ((criticalWords n m).card:ℝ)*n*Real.sqrt n≤
      criticalEndpointMassConstant*(j+1:ℝ)^3*(Real.sqrt 2)^n/criticalCreditRatio^j := by
    apply (le_div_iff₀ (pow_pos rp j)).mpr
    nlinarith only [weighted]
  have factor : (8:ℝ)^(j+1)/criticalCreditRatio^j=8*criticalFrontierRatio^j := by
    rw [pow_succ,criticalFrontierRatio,div_pow]
    ring
  have next : criticalEndpointMassConstant*(j+1:ℝ)^3*(Real.sqrt 2)^n/criticalCreditRatio^j≤
      criticalEndpointMassConstant*(8:ℝ)^(j+1)*(Real.sqrt 2)^n/criticalCreditRatio^j :=
    div_le_div_of_nonneg_right (by nlinarith only [bounded]) (by positivity)
  have finish := divided.trans next
  rw [show criticalEndpointMassConstant*(8:ℝ)^(j+1)*(Real.sqrt 2)^n/criticalCreditRatio^j=
    criticalEndpointMassConstant*(Real.sqrt 2)^n*((8:ℝ)^(j+1)/criticalCreditRatio^j) by ring,factor] at finish
  dsimp [j] at finish
  nlinarith only [finish]

end
end WAVLTree
