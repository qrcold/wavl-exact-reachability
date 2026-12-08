import WAVLTree.CenteredWordTransport

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def centeredEndpointMass (p : ℝ) (n : Nat) (b y : ℝ) (W : Nat) : ℝ :=
  ∑ w∈centeredWordUniverse n,centeredWordProbability p w*
    (if centeredWordFrom p b w ∧ y≤b+centeredWordBalance p w ∧ b+centeredWordBalance p w≤y+W then 1 else 0)

private def centeredThreeInner (p b y : ℝ) (W c : Nat) (u v : List Bool) : ℝ :=
  ∑ z∈centeredWordUniverse c,
    if centeredWordFrom p b (u++z++v) ∧ y≤b+centeredWordBalance p (u++z++v) ∧
        b+centeredWordBalance p (u++z++v)≤y+W then centeredWordProbability p z else 0

private theorem centeredThreeInner_bound {p : ℝ} (hp : criticalOrientation p)
    (b y : ℝ) (W c : Nat) (u v : List Bool) :
    centeredThreeInner p b y W c u v*Real.sqrt (c:ℝ)≤
      criticalBinomialGlobalConstant*(W+2)*
        (if centeredWordFrom p b u then 1 else 0)*
        (if centeredWordFrom (1-p) (y+W) (centeredDualReverse v) then 1 else 0) := by
  let A : ℝ := b+centeredWordBalance p u+centeredWordBalance p v+p*c-y-W
  let Iu : ℝ := if centeredWordFrom p b u then 1 else 0
  let Iv : ℝ := if centeredWordFrom (1-p) (y+W) (centeredDualReverse v) then 1 else 0
  let G (z : List Bool) := centeredWordFrom p b (u++z++v) ∧
    y≤b+centeredWordBalance p (u++z++v) ∧ b+centeredWordBalance p (u++z++v)≤y+W
  let countGood (z : List Bool) := A≤(z.count true:ℝ) ∧ (z.count true:ℝ)≤A+W
  have pbound := criticalOrientation_bounds hp
  have indicator : 0≤Iu*Iv := by dsimp [Iu,Iv]; split_ifs <;> norm_num
  have each (z : List Bool) (hz : z∈centeredWordUniverse c) :
      (if G z then centeredWordProbability p z else 0)≤
        (Iu*Iv)*(if countGood z then centeredWordProbability p z else 0) := by
    by_cases good : G z
    · have conditions := centeredThreeBlocks_conditions p b y W c u z v
        ((centeredWordUniverse_mem c z).mp hz) good.1 ⟨good.2.1,good.2.2⟩
      have count : countGood z := by
        dsimp [countGood,A]
        constructor <;> linarith only [conditions.2.2.1,conditions.2.2.2]
      simp only [ite_eq_left good,Iu,Iv,ite_eq_left conditions.1,ite_eq_left conditions.2.1,one_mul,ite_eq_left count,le_refl]
    · rw [ite_eq_right good]
      apply mul_nonneg indicator
      split
      · exact centeredWordProbability_nonnegative p pbound.1.le pbound.2.le z
      · exact le_rfl
  have summed := sum_le_sum each
  rw [←mul_sum] at summed
  have interval : (∑ z∈centeredWordUniverse c,if countGood z then centeredWordProbability p z else 0)=
      ∑ z∈(centeredWordUniverse c).filter countGood,centeredWordProbability p z := by rw [sum_filter]
  rw [interval] at summed
  change centeredThreeInner p b y W c u v≤(Iu*Iv)*
    ∑ z∈(centeredWordUniverse c).filter countGood,centeredWordProbability p z at summed
  have countBound := centeredCountInterval_mass hp c W A
  have first := mul_le_mul_of_nonneg_right summed (Real.sqrt_nonneg (c:ℝ))
  have second := mul_le_mul_of_nonneg_left countBound indicator
  change centeredThreeInner p b y W c u v*Real.sqrt (c:ℝ)≤criticalBinomialGlobalConstant*(W+2)*Iu*Iv
  nlinarith only [first,second]

/-- Three-block joint endpoint estimate. Both endpoint legality budgets
are retained, and only the middle block uses ordinary binomial mass. -/
theorem centeredEndpointMass_middle {p : ℝ} (hp : criticalOrientation p) (a c d : Nat)
    (b y : ℝ) (W : Nat) (bp : 0≤b) (yp : 0≤y) :
    centeredEndpointMass p (a+(c+d)) b y W*Real.sqrt (c:ℝ)≤
      criticalBinomialGlobalConstant*(W+2)*centeredSurvival p a b*
        centeredSurvival (1-p) d (y+W) := by
  have pb := criticalOrientation_bounds hp
  have qp : 0<1-p := by linarith
  have q1 : 1-p<1 := by linarith
  have Yp : 0≤y+W := by positivity
  let Iu (u : List Bool) : ℝ := if centeredWordFrom p b u then 1 else 0
  let Iv (v : List Bool) : ℝ := if centeredWordFrom (1-p) (y+W) (centeredDualReverse v) then 1 else 0
  have firstMass : (∑ u∈centeredWordUniverse a,centeredWordProbability p u*Iu u)=centeredSurvival p a b :=
    centeredWordUniverse_from_mass p pb.1 pb.2 a b bp
  have lastMass : (∑ v∈centeredWordUniverse d,centeredWordProbability p v*Iv v)=centeredSurvival (1-p) d (y+W) := by
    rw [centeredWordUniverse_dual_sum p d (fun w => if centeredWordFrom (1-p) (y+W) w then 1 else 0)]
    exact centeredWordUniverse_from_mass (1-p) qp q1 d (y+W) Yp
  have expression : centeredEndpointMass p (a+(c+d)) b y W=
      ∑ u∈centeredWordUniverse a,centeredWordProbability p u*
        ∑ v∈centeredWordUniverse d,centeredWordProbability p v*centeredThreeInner p b y W c u v := by
    rw [centeredEndpointMass,centeredWordUniverse_three_split]
    apply sum_congr rfl
    intro u hu
    congr 1
    apply sum_congr rfl
    intro v hv
    congr 1
    simp only [centeredThreeInner,mul_ite,mul_one,mul_zero]
  calc
    _ = ∑ u∈centeredWordUniverse a,centeredWordProbability p u*
        ∑ v∈centeredWordUniverse d,centeredWordProbability p v*
          (centeredThreeInner p b y W c u v*Real.sqrt (c:ℝ)) := by
      rw [expression]
      simp_rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [sum_mul]
      apply sum_congr rfl
      intro v hv
      ring
    _ ≤ ∑ u∈centeredWordUniverse a,centeredWordProbability p u*
        ∑ v∈centeredWordUniverse d,centeredWordProbability p v*
          (criticalBinomialGlobalConstant*(W+2)*Iu u*Iv v) := by
      apply sum_le_sum
      intro u hu
      apply mul_le_mul_of_nonneg_left _ (centeredWordProbability_nonnegative p pb.1.le pb.2.le u)
      apply sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (centeredThreeInner_bound hp b y W c u v)
        (centeredWordProbability_nonnegative p pb.1.le pb.2.le v)
    _ = criticalBinomialGlobalConstant*(W+2)*
        (∑ u∈centeredWordUniverse a,centeredWordProbability p u*Iu u)*
        (∑ v∈centeredWordUniverse d,centeredWordProbability p v*Iv v) := by
      have factor (u : List Bool) :
          centeredWordProbability p u*(∑ v∈centeredWordUniverse d,centeredWordProbability p v*
            (criticalBinomialGlobalConstant*(W+2)*Iu u*Iv v))=
          (criticalBinomialGlobalConstant*(W+2)*(centeredWordProbability p u*Iu u))*
            (∑ v∈centeredWordUniverse d,centeredWordProbability p v*Iv v) := by
        rw [mul_sum,mul_sum]
        apply sum_congr rfl
        intro v hv
        ring
      calc
        _ = (∑ u∈centeredWordUniverse a,criticalBinomialGlobalConstant*(W+2)*
              (centeredWordProbability p u*Iu u))*
            (∑ v∈centeredWordUniverse d,centeredWordProbability p v*Iv v) := by
          rw [sum_mul]
          exact sum_congr rfl (fun u _ => factor u)
        _ = _ := by rw [←mul_sum]
    _ = _ := by rw [firstMass,lastMass]

theorem centeredEndpointMass_prefixes (p : ℝ) (hp : 0<p) (n : Nat) (b y : ℝ) (W : Nat) (bp : 0≤b) :
    centeredEndpointMass p n b y W=
      ∑ w∈centeredWordPrefixes p n b,centeredWordProbability p w*
        (if y≤b+centeredWordBalance p w ∧ b+centeredWordBalance p w≤y+W then 1 else 0) := by
  have sets : (centeredWordUniverse n).filter (centeredWordFrom p b)=centeredWordPrefixes p n b := by
    ext w
    simp only [mem_filter,centeredWordUniverse_mem,centeredWordPrefixes_mem p hp n b bp]
  rw [centeredEndpointMass,←sets,sum_filter]
  apply sum_congr rfl
  intro w hw
  by_cases first : centeredWordFrom p b w
  · by_cases last : y≤b+centeredWordBalance p w ∧ b+centeredWordBalance p w≤y+W <;> simp [first,last]
  · simp [first]

theorem centeredEndpointMass_critical_prefixes (n : Nat) (b y : ℝ) (W : Nat) (bp : 0≤b) :
    centeredEndpointMass criticalTheta n b y W=
      ∑ w∈criticalPrefixes n b,criticalPathProbability w*
        (if y≤b+criticalBalance w ∧ b+criticalBalance w≤y+W then 1 else 0) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  rw [centeredEndpointMass_prefixes criticalTheta tp n b y W bp,centeredWordPrefixes_critical]
  simp only [centeredWordProbability_critical,centeredWordBalance_critical]
  apply sum_congr rfl
  intro w hw
  by_cases h : y≤b+criticalBalance w ∧ b+criticalBalance w≤y+W <;> simp [h]

end
end WAVLTree
