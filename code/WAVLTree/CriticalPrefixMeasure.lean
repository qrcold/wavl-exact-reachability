import WAVLTree.BallotFrontierDensity

namespace WAVLTree
noncomputable section
open Finset

def criticalPathProbability (w : List Bool) : ℝ :=
  criticalTheta^(w.count true)*(1-criticalTheta)^(w.count false)

theorem criticalPathProbability_positive (w : List Bool) : 0<criticalPathProbability w := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  unfold criticalPathProbability
  positivity

theorem criticalPathProbability_false (w : List Bool) :
    criticalPathProbability (false::w)=(1-criticalTheta)*criticalPathProbability w := by
  simp [criticalPathProbability,List.count_cons,Nat.add_comm,pow_succ]
  <;> ring

theorem criticalPathProbability_true (w : List Bool) :
    criticalPathProbability (true::w)=criticalTheta*criticalPathProbability w := by
  simp [criticalPathProbability,List.count_cons,Nat.add_comm,pow_succ]
  <;> ring

/-- A finite weighted sum on the already proved real target-prefix set.
It adds no operation semantics or alternate energy theory. -/
def criticalPrefixExpectation (n : Nat) (b : ℝ) (f : ℝ→ℝ) : ℝ :=
  ∑ w∈criticalPrefixes n b, criticalPathProbability w*f (b+criticalBalance w)

theorem criticalPrefixExpectation_zero (b : ℝ) (f : ℝ→ℝ) :
    criticalPrefixExpectation 0 b f=f b := by
  simp [criticalPrefixExpectation,criticalPrefixes,criticalPathProbability,criticalBalance]

theorem criticalPrefixExpectation_succ (n : Nat) (b : ℝ) (f : ℝ→ℝ) :
    criticalPrefixExpectation (n+1) b f=
      (1-criticalTheta)*criticalPrefixExpectation n (b+criticalTheta) f+
        if 1-criticalTheta≤b then criticalTheta*criticalPrefixExpectation n (b-(1-criticalTheta)) f else 0 := by
  have falseForm (w : List Bool) : criticalPathProbability (false::w)*f (b+criticalBalance (false::w))=
      (1-criticalTheta)*(criticalPathProbability w*f ((b+criticalTheta)+criticalBalance w)) := by
    rw [criticalPathProbability_false]
    have balance : criticalBalance (false::w)=criticalTheta+criticalBalance w := by simp [criticalBalance]
    rw [balance,show b+(criticalTheta+criticalBalance w)=b+criticalTheta+criticalBalance w by ring]
    ring
  have trueForm (w : List Bool) : criticalPathProbability (true::w)*f (b+criticalBalance (true::w))=
      criticalTheta*(criticalPathProbability w*f ((b-(1-criticalTheta))+criticalBalance w)) := by
    rw [criticalPathProbability_true]
    have balance : criticalBalance (true::w)=criticalTheta-1+criticalBalance w := by simp [criticalBalance]
    rw [balance,show b+(criticalTheta-1+criticalBalance w)=b-(1-criticalTheta)+criticalBalance w by ring]
    ring
  unfold criticalPrefixExpectation
  rw [criticalPrefixes]
  by_cases allowed : 1-criticalTheta≤b
  · rw [ite_eq_left allowed,sum_union (ballotPrefixes_disjoint _ _),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_left allowed]
    simp_rw [falseForm,trueForm]
    rw [←mul_sum,←mul_sum]
  · rw [ite_eq_right allowed,union_empty,
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_right allowed,add_zero]
    simp_rw [falseForm]
    rw [←mul_sum]

theorem criticalPrefixExpectation_nonnegative (n : Nat) (b : ℝ) (bp : 0≤b)
    (f : ℝ→ℝ) (positive : ∀ x,0≤x → 0≤f x) : 0≤criticalPrefixExpectation n b f := by
  apply sum_nonneg
  intro w hw
  obtain ⟨hl,hg⟩ := (criticalPrefixes_mem n b bp w).mp hw
  have last := hg n (by rw [hl]; simp)
  rw [show w.take n=w by rw [←hl,List.take_length]] at last
  have weight := criticalPathProbability_positive w
  exact mul_nonneg weight.le (positive _ (by linarith))

def criticalSurvival (n : Nat) (b : ℝ) : ℝ := criticalPrefixExpectation n b (fun _ => 1)
def criticalPositiveMoment (n : Nat) (b : ℝ) : ℝ := criticalPrefixExpectation n b (fun x => x+1)
def criticalNextExit (n : Nat) (b : ℝ) : ℝ :=
  criticalPrefixExpectation n b (fun x => if x<1-criticalTheta then criticalTheta else 0)

theorem criticalSurvival_succ (n : Nat) (b : ℝ) :
    criticalSurvival (n+1) b=(1-criticalTheta)*criticalSurvival n (b+criticalTheta)+
      if 1-criticalTheta≤b then criticalTheta*criticalSurvival n (b-(1-criticalTheta)) else 0 :=
  criticalPrefixExpectation_succ n b _

theorem criticalPositiveMoment_bound (n : Nat) (b : ℝ) (bp : 0≤b) :
    criticalPositiveMoment n b≤b+1 := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction n generalizing b with
  | zero => exact le_of_eq (criticalPrefixExpectation_zero b _)
  | succ n ih =>
    unfold criticalPositiveMoment
    rw [criticalPrefixExpectation_succ]
    have left := mul_le_mul_of_nonneg_left (ih (b+criticalTheta) (by linarith)) qp.le
    by_cases allowed : 1-criticalTheta≤b
    · rw [ite_eq_left allowed]
      have right := mul_le_mul_of_nonneg_left (ih (b-(1-criticalTheta)) (by linarith)) tp.le
      change (1-criticalTheta)*criticalPositiveMoment n (b+criticalTheta)+
        criticalTheta*criticalPositiveMoment n (b-(1-criticalTheta))≤b+1
      nlinarith only [left,right]
    · rw [ite_eq_right allowed,add_zero]
      change (1-criticalTheta)*criticalPositiveMoment n (b+criticalTheta)≤b+1
      nlinarith [mul_nonneg tp.le bp]

theorem criticalSurvival_nonnegative (n : Nat) (b : ℝ) (bp : 0≤b) :
    0≤criticalSurvival n b := criticalPrefixExpectation_nonnegative n b bp _ (by intro x hx; norm_num)

theorem criticalNextExit_nonnegative (n : Nat) (b : ℝ) (bp : 0≤b) :
    0≤criticalNextExit n b := by
  apply criticalPrefixExpectation_nonnegative n b bp
  intro x hx
  split
  · linarith [criticalTheta_bounds.1]
  · exact le_refl _

theorem criticalSurvival_zero (b : ℝ) : criticalSurvival 0 b=1 := criticalPrefixExpectation_zero b _

theorem criticalNextExit_zero (b : ℝ) :
    criticalNextExit 0 b=if b<1-criticalTheta then criticalTheta else 0 := criticalPrefixExpectation_zero b _

theorem criticalNextExit_succ (n : Nat) (b : ℝ) :
    criticalNextExit (n+1) b=(1-criticalTheta)*criticalNextExit n (b+criticalTheta)+
      if 1-criticalTheta≤b then criticalTheta*criticalNextExit n (b-(1-criticalTheta)) else 0 :=
  criticalPrefixExpectation_succ n b _

/-- Exact first-stop accounting on the actual accepted prefix set. -/
theorem criticalSurvival_sub_succ (n : Nat) (b : ℝ) (bp : 0≤b) :
    criticalSurvival n b-criticalSurvival (n+1) b=criticalNextExit n b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  induction n generalizing b with
  | zero =>
    rw [criticalSurvival_zero,criticalSurvival_succ,criticalSurvival_zero,criticalSurvival_zero,
      criticalNextExit_zero]
    by_cases allowed : 1-criticalTheta≤b
    · rw [ite_eq_left allowed,ite_eq_right (not_lt_of_ge allowed)]
      ring
    · rw [ite_eq_right allowed,ite_eq_left (lt_of_not_ge allowed)]
      ring
  | succ n ih =>
    rw [criticalSurvival_succ (n+1) b,criticalSurvival_succ n b,criticalNextExit_succ]
    have left := ih (b+criticalTheta) (by linarith)
    by_cases allowed : 1-criticalTheta≤b
    · rw [ite_eq_left allowed,ite_eq_left allowed,ite_eq_left allowed]
      have right := ih (b-(1-criticalTheta)) (by linarith)
      rw [←left,←right]
      ring
    · rw [ite_eq_right allowed,ite_eq_right allowed,ite_eq_right allowed]
      rw [←left]
      ring

theorem criticalSurvival_decreasing (n : Nat) (b : ℝ) (bp : 0≤b) :
    criticalSurvival (n+1) b≤criticalSurvival n b := by
  have exact := criticalSurvival_sub_succ n b bp
  have positive := criticalNextExit_nonnegative n b bp
  linarith

theorem criticalSurvival_le_one (n : Nat) (b : ℝ) (bp : 0≤b) : criticalSurvival n b≤1 := by
  induction n with
  | zero => exact le_of_eq (criticalSurvival_zero b)
  | succ n ih => exact (criticalSurvival_decreasing n b bp).trans ih

theorem criticalPrefixes_credit_subset (n : Nat) (b c : ℝ) (bp : 0≤b) (bc : b≤c) :
    criticalPrefixes n b⊆criticalPrefixes n c := by
  intro w hw
  obtain ⟨hl,hg⟩ := (criticalPrefixes_mem n b bp w).mp hw
  apply (criticalPrefixes_mem n c (by linarith) w).mpr
  refine ⟨hl,?_⟩
  intro j hj
  have bound := hg j hj
  linarith

theorem criticalSurvival_credit_monotone (n : Nat) (b c : ℝ) (bp : 0≤b) (bc : b≤c) :
    criticalSurvival n b≤criticalSurvival n c := by
  unfold criticalSurvival criticalPrefixExpectation
  simp only [mul_one]
  exact sum_le_sum_of_subset_of_nonneg (criticalPrefixes_credit_subset n b c bp bc)
    (fun w _ _ => (criticalPathProbability_positive w).le)

end
end WAVLTree
