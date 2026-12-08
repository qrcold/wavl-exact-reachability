import WAVLTree.CenteredWordUniverse

namespace WAVLTree
noncomputable section
open Finset

def centeredPrefixExpectation (p : ℝ) (n : Nat) (b : ℝ) (f : ℝ→ℝ) : ℝ :=
  ∑ w∈centeredWordPrefixes p n b,centeredWordProbability p w*f (b+centeredWordBalance p w)

theorem centeredPrefixExpectation_zero (p b : ℝ) (f : ℝ→ℝ) :
    centeredPrefixExpectation p 0 b f=f b := by
  simp [centeredPrefixExpectation,centeredWordPrefixes,centeredWordProbability,centeredWordBalance]

theorem centeredPrefixExpectation_succ (p : ℝ) (n : Nat) (b : ℝ) (f : ℝ→ℝ) :
    centeredPrefixExpectation p (n+1) b f=
      (1-p)*centeredPrefixExpectation p n (b+p) f+
      if 1-p≤b then p*centeredPrefixExpectation p n (b-(1-p)) f else 0 := by
  have falseForm (w : List Bool) : centeredWordProbability p (false::w)*f (b+centeredWordBalance p (false::w))=
      (1-p)*(centeredWordProbability p w*f ((b+p)+centeredWordBalance p w)) := by
    have prob : centeredWordProbability p (false::w)=(1-p)*centeredWordProbability p w := rfl
    have balance : centeredWordBalance p (false::w)=p+centeredWordBalance p w := by simp [centeredWordBalance]
    rw [prob,balance,show b+(p+centeredWordBalance p w)=b+p+centeredWordBalance p w by ring]
    ring
  have trueForm (w : List Bool) : centeredWordProbability p (true::w)*f (b+centeredWordBalance p (true::w))=
      p*(centeredWordProbability p w*f ((b-(1-p))+centeredWordBalance p w)) := by
    have prob : centeredWordProbability p (true::w)=p*centeredWordProbability p w := rfl
    have balance : centeredWordBalance p (true::w)=p-1+centeredWordBalance p w := by simp [centeredWordBalance]
    rw [prob,balance,show b+(p-1+centeredWordBalance p w)=b-(1-p)+centeredWordBalance p w by ring]
    ring
  unfold centeredPrefixExpectation
  rw [centeredWordPrefixes]
  by_cases allowed : 1-p≤b
  · rw [ite_eq_left allowed,sum_union (ballotPrefixes_disjoint _ _),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_left allowed]
    simp_rw [falseForm,trueForm]
    rw [←mul_sum,←mul_sum]
  · rw [ite_eq_right allowed,union_empty,
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_right allowed,add_zero]
    simp_rw [falseForm]
    rw [←mul_sum]

theorem centeredPrefixExpectation_critical (n : Nat) (b : ℝ) (f : ℝ→ℝ) :
    centeredPrefixExpectation criticalTheta n b f=criticalPrefixExpectation n b f := by
  simp only [centeredPrefixExpectation,criticalPrefixExpectation,centeredWordPrefixes_critical,
    centeredWordProbability_critical,centeredWordBalance_critical]

theorem centeredPrefixExpectation_nonnegative (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : Nat) (b : ℝ) (bp : 0≤b) (f : ℝ→ℝ) (hf : ∀ x,0≤x → 0≤f x) :
    0≤centeredPrefixExpectation p n b f := by
  apply sum_nonneg
  intro w hw
  obtain ⟨len,good⟩ := (centeredWordPrefixes_mem p hp n b bp w).mp hw
  have ending := good n (by omega)
  rw [show w.take n=w by rw [←len,List.take_length]] at ending
  exact mul_nonneg (centeredWordProbability_nonnegative p hp.le hp1.le w) (hf _ ending)

/-- Weighted terminal positive credit of the exact legal prefix words.
The same statement is available for the reverse orientation. -/
theorem centeredPrefixExpectation_positive_moment (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : Nat) (b : ℝ) (bp : 0≤b) :
    centeredPrefixExpectation p n b (fun x => x+1)≤b+1 := by
  induction n generalizing b with
  | zero => exact le_of_eq (centeredPrefixExpectation_zero p b _)
  | succ n ih =>
    rw [centeredPrefixExpectation_succ]
    have left := mul_le_mul_of_nonneg_left (ih (b+p) (by linarith)) (show 0≤1-p by linarith)
    by_cases allowed : 1-p≤b
    · rw [ite_eq_left allowed]
      have right := mul_le_mul_of_nonneg_left (ih (b-(1-p)) (by linarith)) hp.le
      nlinarith only [left,right]
    · rw [ite_eq_right allowed,add_zero]
      have pb := mul_nonneg hp.le bp
      nlinarith only [left,pb,sq_nonneg p]

end
end WAVLTree
