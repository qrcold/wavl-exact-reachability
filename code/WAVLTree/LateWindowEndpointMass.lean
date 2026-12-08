import WAVLTree.LateWindowWordSemantics
import WAVLTree.CriticalBallotLinear
import WAVLTree.CenteredPrefixMoment

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def lateWindowEndpointMass (e t : Nat) (A y : ℝ) : ℝ :=
  ∑ w∈centeredWordUniverse (e+t),centeredWordProbability criticalTheta w*
    (if lateWindowWordFrom e 0 A w ∧ centeredWordBalance criticalTheta w=y then 1 else 0)

theorem centeredWordUniverse_positive_moment (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : Nat) (b : ℝ) (bp : 0≤b) :
    (∑ w∈centeredWordUniverse n,centeredWordProbability p w*
      (if centeredWordFrom p b w then b+centeredWordBalance p w+1 else 0))≤b+1 := by
  have sets : (centeredWordUniverse n).filter (centeredWordFrom p b)=centeredWordPrefixes p n b := by
    ext w
    simp only [mem_filter,centeredWordUniverse_mem,centeredWordPrefixes_mem p hp n b bp]
  simp only [mul_ite,mul_zero]
  rw [←sum_filter,sets]
  exact centeredPrefixExpectation_positive_moment p hp hp1 n b bp

private def lateWindowInner (e : Nat) (A y : ℝ) (v : List Bool) : ℝ :=
  ∑ u∈centeredWordUniverse e,centeredWordProbability criticalTheta u*
    (if centeredWordFrom criticalTheta 0 u ∧
      centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
      centeredWordBalance criticalTheta u+centeredWordBalance criticalTheta v=y then 1 else 0)

private theorem lateWindowInner_bound (e : Nat) (A y : ℝ) (Ap : 0≤A) (v : List Bool) :
    lateWindowInner e A y v*(e:ℝ)*Real.sqrt (e:ℝ)≤
      2*centeredBallotConstant criticalTheta*
        (if centeredWordFrom (1-criticalTheta) (y+A) (centeredDualReverse v)
          then y+A+centeredWordBalance (1-criticalTheta) (centeredDualReverse v)+1 else 0) := by
  let x := y-centeredWordBalance criticalTheta v
  let G := centeredWordFrom (1-criticalTheta) (y+A) (centeredDualReverse v)
  have dual : centeredWordBalance (1-criticalTheta) (centeredDualReverse v)=
      -centeredWordBalance criticalTheta v := by
    rw [centeredDualReverse,centeredWordBalance_dual,centeredWordBalance_reverse]
  have Cpos : 0≤2*centeredBallotConstant criticalTheta := by
    have := centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)
    positivity
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta<1 := by linarith [criticalTheta_bounds.2]
  have forward (u : List Bool)
      (good : centeredWordFrom criticalTheta 0 u ∧
        centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
        centeredWordBalance criticalTheta u+centeredWordBalance criticalTheta v=y) :
      G ∧ centeredWordBalance criticalTheta u=x := by
    have reversed := centeredWordFrom_reverse_dual criticalTheta
      (centeredWordBalance criticalTheta u+A) v good.2.1
    have endpoint : centeredWordBalance criticalTheta u+A+centeredWordBalance criticalTheta v=y+A := by
      linarith only [good.2.2]
    rw [endpoint] at reversed
    exact ⟨reversed,by dsimp [x]; linarith only [good.2.2]⟩
  by_cases reverse : G
  · rw [if_pos reverse,dual]
    have terminal := reverse (centeredDualReverse v).length (by rfl)
    rw [List.take_length,dual] at terminal
    have xA : 0≤x+A := by dsimp [x]; linarith only [terminal]
    by_cases xp : 0≤x
    · have mass : lateWindowInner e A y v≤centeredEndpointMass criticalTheta e 0 x 0 := by
        unfold lateWindowInner centeredEndpointMass
        apply sum_le_sum
        intro u hu
        have weight := centeredWordProbability_nonnegative criticalTheta tp.le t1.le u
        apply mul_le_mul_of_nonneg_left _ weight
        by_cases good : centeredWordFrom criticalTheta 0 u ∧
            centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
            centeredWordBalance criticalTheta u+centeredWordBalance criticalTheta v=y
        · obtain ⟨_,endpoint⟩ := forward u good
          simp only [if_pos good,zero_add,Nat.cast_zero,add_zero]
          rw [if_pos ⟨good.1,by linarith only [endpoint],by linarith only [endpoint]⟩]
        · rw [if_neg good]
          split_ifs <;> norm_num
      have scaled := mul_le_mul_of_nonneg_right mass
        (mul_nonneg (Nat.cast_nonneg e) (Real.sqrt_nonneg (e:ℝ)))
      have localBound := centeredEndpointMass_local (p:=criticalTheta) (Or.inl rfl) e 0 x 0
        (by norm_num) xp
      norm_num only [Nat.cast_zero,zero_add,add_zero,mul_one] at localBound
      have addCost := mul_nonneg Cpos Ap
      dsimp [x] at localBound
      nlinarith only [scaled,localBound,addCost]
    · have innerZero : lateWindowInner e A y v=0 := by
        unfold lateWindowInner
        apply sum_eq_zero
        intro u hu
        have bad : ¬(centeredWordFrom criticalTheta 0 u ∧
            centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
            centeredWordBalance criticalTheta u+centeredWordBalance criticalTheta v=y) := by
          intro good
          have endpoint := (forward u good).2
          have nonnegative := good.1 u.length (by rfl)
          rw [List.take_length] at nonnegative
          apply xp
          linarith only [endpoint,nonnegative]
        simp only [if_neg bad,mul_zero]
      rw [innerZero,zero_mul,zero_mul]
      apply mul_nonneg Cpos
      dsimp [x] at xA
      linarith only [xA]
  · rw [if_neg reverse]
    have innerZero : lateWindowInner e A y v=0 := by
      unfold lateWindowInner
      apply sum_eq_zero
      intro u hu
      have bad : ¬(centeredWordFrom criticalTheta 0 u ∧
          centeredWordFrom criticalTheta (centeredWordBalance criticalTheta u+A) v ∧
          centeredWordBalance criticalTheta u+centeredWordBalance criticalTheta v=y) := by
        exact fun good => reverse (forward u good).1
      simp only [if_neg bad,mul_zero]
    simp only [innerZero,zero_mul,mul_zero,le_refl]

/-- All early endpoints are summed jointly using the reverse terminal
moment. The bound is uniform in the late duration and barrier shift. -/
theorem lateWindowEndpointMass_linear (e t : Nat) (A y : ℝ) (Ap : 0≤A) (yp : 0≤y+A) :
    lateWindowEndpointMass e t A y*(e:ℝ)*Real.sqrt (e:ℝ)≤
      2*centeredBallotConstant criticalTheta*(y+A+1) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta<1 := by linarith [criticalTheta_bounds.2]
  have split : lateWindowEndpointMass e t A y=
      ∑ v∈centeredWordUniverse t,centeredWordProbability criticalTheta v*lateWindowInner e A y v := by
    unfold lateWindowEndpointMass
    rw [centeredWordUniverse_weighted_split]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    unfold lateWindowInner
    rw [mul_sum]
    apply sum_congr rfl
    intro u hu
    have len := (centeredWordUniverse_mem e u).mp hu
    have legality := lateWindowWordFrom_append e 0 A u v len
    simp only [zero_add] at legality
    rw [legality,centeredWordBalance_append]
    simp only [and_assoc]
    ring
  rw [split]
  have termBound := sum_le_sum (fun v (hv : v∈centeredWordUniverse t) =>
    mul_le_mul_of_nonneg_left (lateWindowInner_bound e A y Ap v)
      (centeredWordProbability_nonnegative criticalTheta tp.le t1.le v))
  have rearrange :
      (∑ v∈centeredWordUniverse t,centeredWordProbability criticalTheta v*
        (2*centeredBallotConstant criticalTheta*
          (if centeredWordFrom (1-criticalTheta) (y+A) (centeredDualReverse v) then
            y+A+centeredWordBalance (1-criticalTheta) (centeredDualReverse v)+1 else 0)))=
      (2*centeredBallotConstant criticalTheta)*
        ∑ v∈centeredWordUniverse t,centeredWordProbability (1-criticalTheta) v*
          (if centeredWordFrom (1-criticalTheta) (y+A) v then
            y+A+centeredWordBalance (1-criticalTheta) v+1 else 0) := by
    have factor (v : List Bool) :
        centeredWordProbability criticalTheta v*(2*centeredBallotConstant criticalTheta*
          (if centeredWordFrom (1-criticalTheta) (y+A) (centeredDualReverse v) then
            y+A+centeredWordBalance (1-criticalTheta) (centeredDualReverse v)+1 else 0))=
        (2*centeredBallotConstant criticalTheta)*(centeredWordProbability criticalTheta v*
          (if centeredWordFrom (1-criticalTheta) (y+A) (centeredDualReverse v) then
            y+A+centeredWordBalance (1-criticalTheta) (centeredDualReverse v)+1 else 0)) := by ring
    simp_rw [factor]
    rw [←mul_sum]
    congr 1
    exact centeredWordUniverse_dual_sum criticalTheta t (fun w =>
      if centeredWordFrom (1-criticalTheta) (y+A) w then
        y+A+centeredWordBalance (1-criticalTheta) w+1 else 0)
  rw [rearrange] at termBound
  have moment := centeredWordUniverse_positive_moment (1-criticalTheta) (by linarith) (by linarith)
    t (y+A) yp
  have Cpos := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have paid := mul_le_mul_of_nonneg_left moment (show 0≤2*centeredBallotConstant criticalTheta by positivity)
  have leftRewrite :
      (∑ v∈centeredWordUniverse t,centeredWordProbability criticalTheta v*lateWindowInner e A y v)*(e:ℝ)*Real.sqrt (e:ℝ)=
      ∑ v∈centeredWordUniverse t,centeredWordProbability criticalTheta v*
        (lateWindowInner e A y v*(e:ℝ)*Real.sqrt (e:ℝ)) := by simp_rw [sum_mul]; apply sum_congr rfl; intro v hv; ring
  rw [←leftRewrite] at termBound
  exact termBound.trans paid

end
end WAVLTree
