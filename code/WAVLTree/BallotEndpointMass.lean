import WAVLTree.BallotAppendParameters

namespace WAVLTree
noncomputable section

def criticalGoodMass (n m : Nat) : ℝ :=
  ((criticalWords n m).card:ℝ)*criticalTheta^m*(1-criticalTheta)^(n-m)

theorem criticalGoodMass_nonnegative (n m : Nat) : 0≤criticalGoodMass n m := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  unfold criticalGoodMass
  positivity

theorem criticalGoodMass_suffix (n m q k : Nat) (qp : 0<q) (mn : m≤n) (kq : k≤q)
    (negative : criticalTheta*(n+q)<(m+k:Nat)) :
    (n+q:ℝ)*criticalGoodMass n m*criticalBinomialMass k (q-k)≤
      2*q*criticalBinomialMass (m+k) (n+q-(m+k)) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have op : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  let W : ℝ := criticalTheta^(m+k)*(1-criticalTheta)^(n+q-(m+k))
  have weight : (criticalTheta^m*(1-criticalTheta)^(n-m))*
      (criticalTheta^k*(1-criticalTheta)^(q-k))=W := by
    dsimp [W]
    rw [pow_add,show n+q-(m+k)=(n-m)+(q-k) by omega,pow_add]
    ring
  have product : criticalGoodMass n m*criticalBinomialMass k (q-k)=
      ((criticalWords n m).card:ℝ)*(q.choose k:ℝ)*W := by
    unfold criticalGoodMass criticalBinomialMass
    rw [show k+(q-k)=q by omega]
    calc
      _ = ((criticalWords n m).card:ℝ)*(q.choose k:ℝ)*
          ((criticalTheta^m*(1-criticalTheta)^(n-m))*(criticalTheta^k*(1-criticalTheta)^(q-k))) := by ring
      _ = _ := by rw [weight]
  have total : criticalBinomialMass (m+k) (n+q-(m+k))=((n+q).choose (m+k):ℝ)*W := by
    unfold criticalBinomialMass
    rw [show m+k+(n+q-(m+k))=n+q by omega]
    dsimp [W]
    ring
  have integer := criticalWords_negative_suffix_upper n m q k qp negative
  have real : (n+q:ℝ)*((criticalWords n m).card:ℝ)*(q.choose k:ℝ)≤
      2*q*((n+q).choose (m+k):ℝ) := by exact_mod_cast integer
  have scaled := mul_le_mul_of_nonneg_right real (show 0≤W by dsimp [W]; positivity)
  rw [total,show (n+q:ℝ)*criticalGoodMass n m*criticalBinomialMass k (q-k)=
      (n+q:ℝ)*(criticalGoodMass n m*criticalBinomialMass k (q-k)) by ring,product]
  nlinarith only [scaled]

def criticalEndpointMassConstant : ℝ :=
  2000000*criticalBinomialUpperConstant/criticalBinomialLowerConstant 1

/-- A genuine ballot upper bound, proved by appending a fixed-count
suffix and using Stirling, not by a random-walk limit theorem. -/
theorem criticalGoodMass_endpoint_upper (n m B : Nat) (bp : 0<B)
    (creditLo : (B:ℝ)-1≤criticalTheta*n-m) (creditHi : criticalTheta*n-m<B) :
    criticalGoodMass n m*(n:ℝ)*Real.sqrt n≤criticalEndpointMassConstant*(B:ℝ)^3 := by
  let q := ballotAppendLength B
  let k := ballotAppendRights B
  have block := ballotAppend_block B bp
  have params := ballotAppend_total n m B bp creditLo creditHi
  have qp : 0<q := by unfold q ballotAppendLength; positivity
  have kp : 0<k := block.1
  have kq : k<q := block.2.1
  have Mn : m+k<n+q := params.2.2.1
  have mass := criticalGoodMass_suffix n m q k qp params.1 (by omega)
    (by simpa only [Nat.cast_add] using params.2.1)
  have sumQ : (k:ℝ)+((q-k:Nat):ℝ)=q := by exact_mod_cast (show k+(q-k)=q by omega)
  have window : (k-criticalTheta*((k:ℝ)+((q-k:Nat):ℝ)))^2≤1*((k:ℝ)+((q-k:Nat):ℝ)) := by
    rw [sumQ,one_mul]
    exact block.2.2.2.2
  have lower := criticalBinomialMass_sqrt_lower k (q-k) kp (by omega) 1 window
  rw [sumQ] at lower
  have sumN : ((m+k:Nat):ℝ)+(n+q-(m+k):Nat)=n+q := by
    exact_mod_cast (show m+k+(n+q-(m+k))=n+q by omega)
  have im : ((m+k:Nat):ℝ)+(n+q-(m+k):Nat)=((n+q:Nat):ℝ) := by exact_mod_cast (show m+k+(n+q-(m+k))=n+q by omega)
  have upper := criticalBinomialMass_sqrt_upper (m+k) (n+q-(m+k)) (by omega) (by omega)
    (by rw [im]; exact params.2.2.2.1)
    (by rw [im,Nat.cast_sub (by omega : m+k≤n+q)]; exact params.2.2.2.2)
  rw [sumN] at upper
  have gp := criticalGoodMass_nonnegative n m
  have lp : 0<criticalBinomialLowerConstant 1 := Real.exp_pos _
  have cp : 0<criticalBinomialUpperConstant := Real.exp_pos _
  have Np : (0:ℝ)<n+q := by
    have h : (0:ℝ)<q := by exact_mod_cast qp
    positivity
  have rootQ : (0:ℝ)≤Real.sqrt q := Real.sqrt_nonneg _
  have rootN : (0:ℝ)≤Real.sqrt (n+q:ℝ) := Real.sqrt_nonneg _
  have a := mul_le_mul_of_nonneg_right mass rootN
  have b := mul_le_mul_of_nonneg_left upper (show (0:ℝ)≤2*q by positivity)
  have combined : (n+q:ℝ)*criticalGoodMass n m*criticalBinomialMass k (q-k)*Real.sqrt (n+q:ℝ)≤
      2*q*criticalBinomialUpperConstant := by nlinarith only [a,b]
  have c := mul_le_mul_of_nonneg_right combined rootQ
  have d := mul_le_mul_of_nonneg_left lower (show 0≤(n+q:ℝ)*criticalGoodMass n m*Real.sqrt (n+q:ℝ) by positivity)
  have full : criticalBinomialLowerConstant 1*(criticalGoodMass n m*(n+q:ℝ)*Real.sqrt (n+q:ℝ))≤
      2*criticalBinomialUpperConstant*(q:ℝ)*Real.sqrt q := by nlinarith only [c,d]
  have nN : (n:ℝ)≤n+q := le_add_of_nonneg_right (by positivity)
  have rootMono := Real.sqrt_le_sqrt nN
  have times := mul_le_mul nN rootMono (by positivity) Np.le
  have smaller := mul_le_mul_of_nonneg_left times gp
  have cost := mul_le_mul_of_nonneg_left smaller lp.le
  have qr : (q:ℝ)=10000*(B:ℝ)^2 := by simp [q,ballotAppendLength]
  have Br : (0:ℝ)≤B := by positivity
  have rootIdentity : Real.sqrt q=100*(B:ℝ) := by
    have sq := Real.sq_sqrt (show (0:ℝ)≤q by positivity)
    nlinarith only [qr,Br,rootQ,sq]
  have qcube : (q:ℝ)*Real.sqrt q=1000000*(B:ℝ)^3 := by rw [rootIdentity,qr]; ring
  rw [show 2*criticalBinomialUpperConstant*(q:ℝ)*Real.sqrt q=
    2*criticalBinomialUpperConstant*((q:ℝ)*Real.sqrt q) by ring,qcube] at full
  unfold criticalEndpointMassConstant
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ lp).mpr
  nlinarith only [full,cost]

end
end WAVLTree
