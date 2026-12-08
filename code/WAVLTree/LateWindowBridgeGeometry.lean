import WAVLTree.LateWindowBridgeLower

namespace WAVLTree
noncomputable section
open Finset

def lateWindowRightCount (e t : Nat) (A : ℝ) : Nat := ⌊criticalTheta*(e+t:ℝ)+A-1⌋₊
def lateWindowEarlyCounts (e K : Nat) : Finset Nat :=
  (range K).image (fun j => ⌊criticalTheta*(e:ℝ)-2*K⌋₊-j)

theorem lateWindowRightCount_credit (e t : Nat) (A : ℝ)
    (nonnegative : 0≤criticalTheta*(e+t:ℝ)+A-1) :
    1≤criticalTheta*(e+t:ℝ)-lateWindowRightCount e t A+A ∧
      criticalTheta*(e+t:ℝ)-lateWindowRightCount e t A+A<2 := by
  have lo := Nat.floor_le nonnegative
  have hi := Nat.lt_floor_add_one (criticalTheta*(e+t:ℝ)+A-1)
  change (lateWindowRightCount e t A:ℝ)≤_ at lo
  change criticalTheta*(e+t:ℝ)+A-1<(lateWindowRightCount e t A:ℝ)+1 at hi
  constructor <;> linarith only [lo,hi]

theorem lateWindowEarlyCounts_geometry (e K : Nat) (Kp : 2≤K) (eLarge : 100*K≤e) :
    (lateWindowEarlyCounts e K).card=K ∧ lateWindowEarlyCounts e K⊆range (e+1) ∧
      ∀ k∈lateWindowEarlyCounts e K,0<k ∧ k<e ∧
        2*(K:ℝ)≤criticalTheta*e-k ∧ criticalTheta*e-k<3*K := by
  let r := ⌊criticalTheta*(e:ℝ)-2*K⌋₊
  have Kr : (2:ℝ)≤K := by exact_mod_cast Kp
  have eR : (100:ℝ)*K≤e := by exact_mod_cast eLarge
  have ep : 0≤(e:ℝ) := by positivity
  have thetaLo := mul_le_mul_of_nonneg_right (show (1/10:ℝ)≤criticalTheta by linarith [criticalTheta_bounds.1]) ep
  have thetaHi := mul_le_mul_of_nonneg_right (show criticalTheta≤(1/8:ℝ) by linarith [criticalTheta_bounds.2]) ep
  have positive : 0≤criticalTheta*(e:ℝ)-2*K := by linarith only [thetaLo,eR,Kr]
  have lo : (r:ℝ)≤criticalTheta*e-2*K := Nat.floor_le positive
  have hi : criticalTheta*e-2*K<(r:ℝ)+1 := Nat.lt_floor_add_one _
  have rK : K≤r := by
    have compare : (K:ℝ)≤r := by linarith only [thetaLo,eR,Kr,hi]
    exact_mod_cast compare
  have injective : Set.InjOn (fun j => r-j) ↑(range K) := by
    intro j hj k hk equal
    change r-j=r-k at equal
    have jl := mem_range.mp hj
    have kl := mem_range.mp hk
    omega
  have card : (lateWindowEarlyCounts e K).card=K := by
    change ((range K).image (fun j => r-j)).card=K
    rw [card_image_of_injOn injective,card_range]
  have geometry (k : Nat) (hk : k∈lateWindowEarlyCounts e K) :
      0<k ∧ k<e ∧ 2*(K:ℝ)≤criticalTheta*e-k ∧ criticalTheta*e-k<3*K := by
    obtain ⟨j,hj,equal⟩ := mem_image.mp hk
    have jK : j<K := mem_range.mp hj
    have jr : j≤r := by omega
    have kEq : (k:ℝ)=(r:ℝ)-j := by
      rw [←equal]
      exact Nat.cast_sub jr
    have jR : (j:ℝ)+1≤K := by exact_mod_cast (show j+1≤K by omega)
    have jp : 0≤(j:ℝ) := by positivity
    have creditLo : 2*(K:ℝ)≤criticalTheta*e-k := by linarith only [lo,kEq,jp]
    have creditHi : criticalTheta*e-k<3*K := by linarith only [hi,kEq,jR]
    have kpR : 0<(k:ℝ) := by linarith only [creditHi,thetaLo,eR,Kr]
    have keR : (k:ℝ)<e := by linarith only [creditLo,thetaHi,Kr]
    exact ⟨by exact_mod_cast kpR,by exact_mod_cast keR,creditLo,creditHi⟩
  refine ⟨card,?_,geometry⟩
  intro k hk
  exact mem_range.mpr (by have h:=(geometry k hk).2.1; omega)

theorem lateWindowBridge_parameters (e t K : Nat) (A : ℝ) (Kp : 2≤K)
    (eLarge : 100*K≤e) (eSquare : 9*K^2≤e) (tLarge : 100*K≤t) (tSquare : K^2≤t)
    (Ap : 0≤A) (AK : A≤K) :
    let M := lateWindowRightCount e t A
    let I := lateWindowEarlyCounts e K
    0≤criticalTheta*(e+t:ℝ)-M+A ∧ ∀ k∈I,
      k≤M ∧ M-k≤t ∧ 0<k ∧ k<e ∧ 0<t-(M-k) ∧ t-(M-k)<t ∧
      ((k:ℝ)-criticalTheta*e)^2≤1*e ∧
      (((t-(M-k):Nat):ℝ)-(1-criticalTheta)*t)^2≤16*t ∧
      (K:ℝ)≤criticalTheta*e-k ∧ (K:ℝ)≤(1-criticalTheta)*t-(t-(M-k):Nat) := by
  let M := lateWindowRightCount e t A
  have Kr : (2:ℝ)≤K := by exact_mod_cast Kp
  have eR : (100:ℝ)*K≤e := by exact_mod_cast eLarge
  have tR : (100:ℝ)*K≤t := by exact_mod_cast tLarge
  have ep : 0≤(e:ℝ) := by positivity
  have thetaE := mul_le_mul_of_nonneg_right (show (1/10:ℝ)≤criticalTheta by linarith [criticalTheta_bounds.1]) ep
  have thetaT := mul_le_mul_of_nonneg_right (show criticalTheta≤(1/8:ℝ) by linarith [criticalTheta_bounds.2])
    (show 0≤(t:ℝ) by positivity)
  have nonnegative : 0≤criticalTheta*(e+t:ℝ)+A-1 := by
    have tt : 0≤criticalTheta*(t:ℝ) := mul_nonneg (by linarith [criticalTheta_bounds.1]) (Nat.cast_nonneg t)
    push_cast
    linarith only [thetaE,eR,Kr,tt,Ap]
  have ending := lateWindowRightCount_credit e t A nonnegative
  change 1≤criticalTheta*(e+t:ℝ)-M+A ∧ criticalTheta*(e+t:ℝ)-M+A<2 at ending
  refine ⟨by linarith only [ending.1],?_⟩
  intro k hk
  obtain ⟨kp,ke,creditLo,creditHi⟩ := (lateWindowEarlyCounts_geometry e K Kp eLarge).2.2 k hk
  let u : ℝ := (M:ℝ)-k-criticalTheta*t
  have uLo : (K:ℝ)≤u := by dsimp [u]; push_cast at ending; linarith only [ending.2,creditLo,Ap,Kr]
  have uHi : u≤4*K := by dsimp [u]; push_cast at ending; linarith only [ending.1,creditHi,AK]
  have tp : 0≤criticalTheta*(t:ℝ) := mul_nonneg (by linarith [criticalTheta_bounds.1]) (Nat.cast_nonneg t)
  have mk : k≤M := by
    have bound : (k:ℝ)≤M := by dsimp [u] at uLo; linarith only [uLo,tp,Kr]
    exact_mod_cast bound
  have subtract : ((M-k:Nat):ℝ)=(M:ℝ)-k := Nat.cast_sub mk
  have mtp : 0<M-k := by
    have bound : (0:ℝ)<(M-k:Nat) := by rw [subtract]; dsimp [u] at uLo; linarith only [uLo,tp,Kr]
    exact_mod_cast bound
  have mtt : M-k<t := by
    have bound : ((M-k:Nat):ℝ)<t := by rw [subtract]; dsimp [u] at uHi; linarith only [uHi,thetaT,tR,Kr]
    exact_mod_cast bound
  have reverseSub : ((t-(M-k):Nat):ℝ)=(t:ℝ)-(M-k:Nat) := Nat.cast_sub (Nat.le_of_lt mtt)
  have reverseCredit : (1-criticalTheta)*t-(t-(M-k):Nat)=u := by rw [reverseSub,subtract]; dsimp [u]; ring
  have squareEarly : ((k:ℝ)-criticalTheta*e)^2≤(e:ℝ) := by
    have sq : (9:ℝ)*(K:ℝ)^2≤e := by exact_mod_cast eSquare
    nlinarith only [sq,creditLo,creditHi,sq_nonneg (criticalTheta*e-k-3*K)]
  have squareLate : (((t-(M-k):Nat):ℝ)-(1-criticalTheta)*t)^2≤16*(t:ℝ) := by
    have sq : (K:ℝ)^2≤t := by exact_mod_cast tSquare
    rw [show (((t-(M-k):Nat):ℝ)-(1-criticalTheta)*t)^2=
      ((1-criticalTheta)*t-(t-(M-k):Nat))^2 by ring,reverseCredit]
    nlinarith only [sq,uLo,uHi,Kr,sq_nonneg (u-4*K)]
  exact ⟨mk,Nat.le_of_lt mtt,kp,ke,by omega,by omega,by simpa only [one_mul] using squareEarly,
    squareLate,by linarith only [creditLo,Kr],by rw [reverseCredit]; exact uLo⟩

/-- A square-root-sized band of shared early endpoints has total mass
of order e^(-3/2), uniformly through a late window of order K^2. -/
theorem lateWindowEndpointMass_window_lower (e t K : Nat) (A : ℝ) (Kp : 2≤K)
    (eLarge : 100*K≤e) (eSquare : 9*K^2≤e) (tLarge : 100*K≤t) (tSquare : K^2≤t)
    (tUpper : t≤12*K^2) (Ap : 0≤A) (AK : A≤K) :
    criticalBinomialLowerConstant 1*criticalBinomialLowerConstant 16≤
      48*(e:ℝ)*Real.sqrt (e:ℝ)*
        lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-lateWindowRightCount e t A) := by
  have geometry := lateWindowEarlyCounts_geometry e K Kp eLarge
  have parameters := lateWindowBridge_parameters e t K A Kp eLarge eSquare tLarge tSquare Ap AK
  have bridge := lateWindowEndpointMass_bridge_lower e t (lateWindowRightCount e t A) K K A 1 16
    parameters.1 (lateWindowEarlyCounts e K) geometry.2.1 parameters.2
  rw [geometry.1] at bridge
  have Kpos : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have tR : (t:ℝ)≤12*(K:ℝ)^2 := by exact_mod_cast tUpper
  have root : Real.sqrt (t:ℝ)≤4*(K:ℝ) := by
    nlinarith only [tR,Real.sq_sqrt (show 0≤(t:ℝ) by positivity),Real.sqrt_nonneg (t:ℝ),Kpos]
  have volume := mul_le_mul tR root (Real.sqrt_nonneg (t:ℝ)) (by positivity : 0≤12*(K:ℝ)^2)
  have mass := lateWindowEndpointMass_nonnegative e t A (criticalTheta*(e+t:ℝ)-lateWindowRightCount e t A)
  have enlarged := mul_le_mul_of_nonneg_left volume
    (show 0≤(e:ℝ)*Real.sqrt (e:ℝ)*lateWindowEndpointMass e t A
      (criticalTheta*(e+t:ℝ)-lateWindowRightCount e t A) by positivity)
  apply (mul_le_mul_iff_left₀ (pow_pos Kpos 3)).mp
  nlinarith only [bridge,enlarged]

end
end WAVLTree
