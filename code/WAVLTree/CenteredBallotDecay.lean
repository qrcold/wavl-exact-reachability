import WAVLTree.CenteredBallotLocal

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def centeredSurvivalConstant (p : ℝ) : ℝ := 1+3/(p*(1-p))

theorem centeredSurvivalConstant_positive {p : ℝ} (hp : criticalOrientation p) :
    0<centeredSurvivalConstant p := by
  have b := criticalOrientation_bounds hp
  unfold centeredSurvivalConstant
  have mu : 0<p*(1-p) := mul_pos b.1 (by linarith)
  positivity

theorem centeredSurvivalConstant_dual (p : ℝ) : centeredSurvivalConstant (1-p)=centeredSurvivalConstant p := by
  unfold centeredSurvivalConstant
  rw [show (1-p)*(1-(1-p))=p*(1-p) by ring]

theorem centeredSurvival_nonnegative (p : ℝ) (hp : 0<p) (hp1 : p<1) (n : Nat) (b : ℝ) (bp : 0≤b) :
    0≤centeredSurvival p n b := by
  rw [←centeredWordPrefixes_mass p hp hp1 n b bp]
  exact sum_nonneg (fun w _ => centeredWordProbability_nonnegative p hp.le hp1.le w)

theorem centeredEndpointMass_bounds {p : ℝ} (hp : criticalOrientation p) (n : Nat) (b y : ℝ) (W : Nat) :
    0≤centeredEndpointMass p n b y W ∧ centeredEndpointMass p n b y W≤1 := by
  have pb := criticalOrientation_bounds hp
  have each (w : List Bool) (hw : w∈centeredWordUniverse n) :
      0≤centeredWordProbability p w*(if centeredWordFrom p b w ∧ y≤b+centeredWordBalance p w ∧
        b+centeredWordBalance p w≤y+W then 1 else 0) ∧
      centeredWordProbability p w*(if centeredWordFrom p b w ∧ y≤b+centeredWordBalance p w ∧
        b+centeredWordBalance p w≤y+W then 1 else 0)≤centeredWordProbability p w := by
    have pp := centeredWordProbability_nonnegative p pb.1.le pb.2.le w
    split_ifs <;> simp_all
  constructor
  · exact sum_nonneg (fun w hw => (each w hw).1)
  · have h := sum_le_sum (fun w hw => (each w hw).2)
    rw [centeredWordUniverse_mass] at h
    exact h

/-- Linear dependence on both endpoint distances, before converting the
three freely chosen block lengths to the total length. -/
theorem centeredEndpointMass_three_scale {p : ℝ} (hp : criticalOrientation p) (a c d : Nat)
    (b y : ℝ) (W : Nat) (bp : 0≤b) (yp : 0≤y) :
    centeredEndpointMass p (a+(c+d)) b y W*Real.sqrt (a:ℝ)*Real.sqrt (c:ℝ)*Real.sqrt (d:ℝ)≤
      criticalBinomialGlobalConstant*(W+2)*(centeredSurvivalConstant p)^2*(b+1)*(y+W+1) := by
  have pb := criticalOrientation_bounds hp
  have qp : 0<1-p := by linarith
  have q1 : 1-p<1 := by linarith
  have Yp : 0≤y+W := by positivity
  have cn := (centeredSurvivalConstant_positive hp).le
  have left := centeredSurvival_sqrt p pb.1 pb.2 a b bp
  have right := centeredSurvival_sqrt (1-p) qp q1 d (y+W) Yp
  change centeredSurvival p a b*Real.sqrt (a:ℝ)≤centeredSurvivalConstant p*(b+1) at left
  change centeredSurvival (1-p) d (y+W)*Real.sqrt (d:ℝ)≤centeredSurvivalConstant (1-p)*(y+W+1) at right
  rw [centeredSurvivalConstant_dual] at right
  have product := mul_le_mul left right
    (mul_nonneg (centeredSurvival_nonnegative (1-p) qp q1 d (y+W) Yp) (Real.sqrt_nonneg _))
    (mul_nonneg cn (by linarith : 0≤b+1))
  have mid := centeredEndpointMass_middle hp a c d b y W bp yp
  have midScale := mul_le_mul_of_nonneg_right mid
    (mul_nonneg (Real.sqrt_nonneg (a:ℝ)) (Real.sqrt_nonneg (d:ℝ)))
  have const : 0≤criticalBinomialGlobalConstant*(W+2) := by
    have h := criticalBinomialGlobalConstant_positive
    positivity
  have paid := mul_le_mul_of_nonneg_left product const
  nlinarith only [midScale,paid]

def centeredBallotConstant (p : ℝ) : ℝ :=
  64*(1+criticalBinomialGlobalConstant*(centeredSurvivalConstant p)^2)

theorem centeredBallotConstant_positive {p : ℝ} (hp : criticalOrientation p) : 0<centeredBallotConstant p := by
  unfold centeredBallotConstant
  have h := criticalBinomialGlobalConstant_positive
  positivity

/-- Uniform local ballot density for the SAME critical prefix words and
for their reversed orientation. No fixed-depth approximation is used. -/
theorem centeredEndpointMass_local {p : ℝ} (hp : criticalOrientation p) (n : Nat) (b y : ℝ) (W : Nat)
    (bp : 0≤b) (yp : 0≤y) :
    centeredEndpointMass p n b y W*(n:ℝ)*Real.sqrt (n:ℝ)≤
      centeredBallotConstant p*(b+1)*(y+W+1)*(W+2) := by
  have mass := centeredEndpointMass_bounds hp n b y W
  have Kp : 0≤criticalBinomialGlobalConstant*(centeredSurvivalConstant p)^2 := by
    have h := criticalBinomialGlobalConstant_positive
    positivity
  have const : 18*criticalBinomialGlobalConstant*(centeredSurvivalConstant p)^2≤centeredBallotConstant p := by
    unfold centeredBallotConstant
    nlinarith only [Kp]
  have Fp : 0≤(b+1)*(y+W+1)*(W+2) := by positivity
  by_cases large : 6≤n
  · let k := n/3
    let d := n-2*k
    have division := Nat.mod_add_div n 3
    have remainder := Nat.mod_lt n (by decide : 0<3)
    have kp : 2≤k := by dsimp [k]; omega
    have dk : k≤d := by dsimp [k,d]; omega
    have kn : n≤6*k := by dsimp [k]; omega
    have length : k+(k+d)=n := by dsimp [k,d]; omega
    have core := centeredEndpointMass_three_scale hp k k d b y W bp yp
    rw [length] at core
    have ksq := Real.sq_sqrt (show 0≤(k:ℝ) by positivity)
    rw [show centeredEndpointMass p n b y W*Real.sqrt (k:ℝ)*Real.sqrt (k:ℝ)*Real.sqrt (d:ℝ)=
        centeredEndpointMass p n b y W*(Real.sqrt (k:ℝ))^2*Real.sqrt (d:ℝ) by ring,ksq] at core
    have knR : (n:ℝ)≤6*(k:ℝ) := by exact_mod_cast kn
    have dkR : (k:ℝ)≤d := by exact_mod_cast dk
    have nD : (n:ℝ)≤9*(d:ℝ) := by linarith
    have nsq := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have dsq := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
    have root : Real.sqrt (n:ℝ)≤3*Real.sqrt (d:ℝ) := by
      nlinarith only [nD,nsq,dsq,Real.sqrt_nonneg (n:ℝ),Real.sqrt_nonneg (d:ℝ)]
    have front := mul_le_mul knR root (Real.sqrt_nonneg (n:ℝ)) (show 0≤6*(k:ℝ) by positivity)
    have weighted := mul_le_mul_of_nonneg_left front mass.1
    have paid := mul_le_mul_of_nonneg_left core (by norm_num : (0:ℝ)≤18)
    have factor := mul_le_mul_of_nonneg_right const Fp
    nlinarith only [weighted,paid,factor]
  · have small : (n:ℝ)≤5 := by exact_mod_cast (show n≤5 by omega)
    have sq := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have root : Real.sqrt (n:ℝ)≤3 := by nlinarith only [sq,small,Real.sqrt_nonneg (n:ℝ)]
    have volume := mul_le_mul small root (Real.sqrt_nonneg (n:ℝ)) (by norm_num : (0:ℝ)≤5)
    have weighted := mul_le_mul_of_nonneg_right mass.2
      (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg (n:ℝ)))
    have p1 : (1:ℝ)≤b+1 := by linarith
    have Wn : (0:ℝ)≤W := by positivity
    have p2 : (1:ℝ)≤y+W+1 := by linarith
    have p3 : (1:ℝ)≤W+2 := by linarith
    have f1 := mul_le_mul p1 p2 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤b+1)
    have f2 := mul_le_mul f1 p3 (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(b+1)*(y+W+1))
    have C : 64≤centeredBallotConstant p := by unfold centeredBallotConstant; nlinarith only [Kp]
    have enlarged := mul_le_mul_of_nonneg_left f2 (centeredBallotConstant_positive hp).le
    nlinarith only [volume,weighted,C,enlarged]

end
end WAVLTree
