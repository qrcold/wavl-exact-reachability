import WAVLTree.CriticalSurvivalSqrt

namespace WAVLTree
noncomputable section

/-- Finite stopping of the SAME two critical prefix increments at the
two endpoints of [0,B). This is an analysis operator, never an update program. -/
def criticalStoppedExpectation : Nat→ℝ→ℝ→(ℝ→ℝ)→ℝ
  | 0,b,_,f => f b
  | M+1,b,B,f => if b<0 ∨ B≤b then f b else
      (1-criticalTheta)*criticalStoppedExpectation M (b+criticalTheta) B f+
        criticalTheta*criticalStoppedExpectation M (b-(1-criticalTheta)) B f

theorem criticalStopped_absorbed (M : Nat) (b B : ℝ) (f : ℝ→ℝ) (outside : b<0 ∨ B≤b) :
    criticalStoppedExpectation M b B f=f b := by
  cases M <;> simp only [criticalStoppedExpectation,ite_eq_left outside]

theorem criticalStopped_constant (M : Nat) (b B c : ℝ) :
    criticalStoppedExpectation M b B (fun _ => c)=c := by
  induction M generalizing b with
  | zero => rfl
  | succ M ih =>
    rw [criticalStoppedExpectation]
    split
    · rfl
    · rw [ih,ih]
      ring

theorem criticalStopped_mean (M : Nat) (b B : ℝ) :
    criticalStoppedExpectation M b B (fun x => x)=b := by
  induction M generalizing b with
  | zero => rfl
  | succ M ih =>
    rw [criticalStoppedExpectation]
    split
    · rfl
    · rw [ih,ih]
      ring

theorem criticalStopped_add (M : Nat) (b B : ℝ) (f g : ℝ→ℝ) :
    criticalStoppedExpectation M b B (fun x => f x+g x)=
      criticalStoppedExpectation M b B f+criticalStoppedExpectation M b B g := by
  induction M generalizing b with
  | zero => rfl
  | succ M ih =>
    simp only [criticalStoppedExpectation]
    split
    · rfl
    · rw [ih,ih]
      ring

theorem criticalStopped_scale (M : Nat) (b B c : ℝ) (f : ℝ→ℝ) :
    criticalStoppedExpectation M b B (fun x => c*f x)=c*criticalStoppedExpectation M b B f := by
  induction M generalizing b with
  | zero => rfl
  | succ M ih =>
    simp only [criticalStoppedExpectation]
    split
    · rfl
    · rw [ih,ih]
      ring

theorem criticalStopped_monotone (M : Nat) (b B : ℝ) (f g : ℝ→ℝ) (bound : ∀ x,f x≤g x) :
    criticalStoppedExpectation M b B f≤criticalStoppedExpectation M b B g := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction M generalizing b with
  | zero => exact bound b
  | succ M ih =>
    simp only [criticalStoppedExpectation]
    split
    · exact bound b
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih _) qp.le) (mul_le_mul_of_nonneg_left (ih _) tp.le)

theorem criticalStopped_monotone_on_range (M : Nat) (b B : ℝ) (Bp : 0≤B)
    (bl : -(1-criticalTheta)≤b) (bu : b≤B+criticalTheta) (f g : ℝ→ℝ)
    (bound : ∀ x,-(1-criticalTheta)≤x → x≤B+criticalTheta → f x≤g x) :
    criticalStoppedExpectation M b B f≤criticalStoppedExpectation M b B g := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction M generalizing b with
  | zero => exact bound b bl bu
  | succ M ih =>
    simp only [criticalStoppedExpectation]
    split
    · exact bound b bl bu
    · rename_i inside
      have pos : 0≤b := by simp only [not_or,not_lt,not_le] at inside; exact inside.1
      have below : b<B := by simp only [not_or,not_lt,not_le] at inside; exact inside.2
      have left := ih (b+criticalTheta) (by linarith) (by linarith)
      have right := ih (b-(1-criticalTheta)) (by linarith) (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_left left qp.le) (mul_le_mul_of_nonneg_left right tp.le)

theorem criticalStopped_superharmonic (M : Nat) (b B : ℝ) (f : ℝ→ℝ)
    (localBound : ∀ x,0≤x → x<B →
      (1-criticalTheta)*f (x+criticalTheta)+criticalTheta*f (x-(1-criticalTheta))≤f x) :
    criticalStoppedExpectation M b B f≤f b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction M generalizing b with
  | zero => exact le_refl _
  | succ M ih =>
    rw [criticalStoppedExpectation]
    split
    · exact le_refl _
    · rename_i inside
      have pos : 0≤b := by simp only [not_or,not_lt,not_le] at inside; exact inside.1
      have below : b<B := by simp only [not_or,not_lt,not_le] at inside; exact inside.2
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) qp.le)
        (mul_le_mul_of_nonneg_left (ih _) tp.le)).trans (localBound b pos below)

def criticalHitUpper (M : Nat) (b B : ℝ) : ℝ :=
  criticalStoppedExpectation M b B (fun x => if B≤x then 1 else 0)
def criticalStillInside (M : Nat) (b B : ℝ) : ℝ :=
  criticalStoppedExpectation M b B (fun x => if 0≤x ∧ x<B then 1 else 0)
def criticalNegativeCredit (M : Nat) (b B : ℝ) : ℝ :=
  criticalStoppedExpectation M b B (fun x => min x 0)

theorem criticalNegativeCredit_nonpositive (M : Nat) (b B : ℝ) : criticalNegativeCredit M b B≤0 := by
  have bound := criticalStopped_monotone M b B (fun x => min x 0) (fun _ => 0)
    (fun x => min_le_right x 0)
  rwa [criticalStopped_constant] at bound

theorem criticalNegativeCredit_immediate (M : Nat) (B : ℝ) (Bp : 0<B) :
    criticalNegativeCredit (M+1) 0 B≤-criticalTheta*(1-criticalTheta) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  unfold criticalNegativeCredit
  rw [criticalStoppedExpectation,ite_eq_right (by simp; linarith),zero_add]
  rw [criticalStopped_absorbed M (0-(1-criticalTheta)) B (fun x => min x 0) (Or.inl (by linarith))]
  rw [min_eq_left (by linarith : 0-(1-criticalTheta)≤0)]
  have bound := criticalNegativeCredit_nonpositive M criticalTheta B
  change criticalStoppedExpectation M criticalTheta B (fun x => min x 0)≤0 at bound
  nlinarith

theorem criticalHitUpper_finite_budget (M : Nat) (B : ℝ) (Bp : 0<B) :
    criticalTheta*(1-criticalTheta)≤(B+criticalTheta)*criticalHitUpper (M+1) 0 B+
      B*criticalStillInside (M+1) 0 B := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have pointwise (x : ℝ) (_lower : -(1-criticalTheta)≤x) (upper : x≤B+criticalTheta) :
      x≤(B+criticalTheta)*(if B≤x then 1 else 0)+
        B*(if 0≤x ∧ x<B then 1 else 0)+min x 0 := by
    by_cases hit : B≤x
    · rw [ite_eq_left hit,ite_eq_right (by rintro ⟨h0,h1⟩; linarith : ¬(0≤x ∧ x<B)),min_eq_right (by linarith : 0≤x)]
      simpa using upper
    · rw [ite_eq_right hit]
      by_cases positive : 0≤x
      · rw [ite_eq_left ⟨positive,lt_of_not_ge hit⟩,min_eq_right positive]
        simp only [mul_zero,mul_one,zero_add,add_zero]
        exact le_of_not_ge hit
      · rw [ite_eq_right (by simp [positive]),min_eq_left (le_of_not_ge positive)]
        simp
  have budget := criticalStopped_monotone_on_range (M+1) 0 B Bp.le (by linarith) (by linarith)
    (fun x => x) (fun x => (B+criticalTheta)*(if B≤x then 1 else 0)+
      B*(if 0≤x ∧ x<B then 1 else 0)+min x 0) pointwise
  rw [criticalStopped_mean] at budget
  simp only [criticalStopped_add,criticalStopped_scale] at budget
  change 0≤(B+criticalTheta)*criticalHitUpper (M+1) 0 B+
    B*criticalStillInside (M+1) 0 B+criticalNegativeCredit (M+1) 0 B at budget
  have negative := criticalNegativeCredit_immediate M B Bp
  linarith only [budget,negative]

theorem criticalStillInside_nonnegative (M : Nat) (b B : ℝ) : 0≤criticalStillInside M b B := by
  have bound := criticalStopped_monotone M b B (fun _ => 0)
    (fun x => if 0≤x ∧ x<B then 1 else 0) (by intro x; split <;> norm_num)
  rwa [criticalStopped_constant] at bound

theorem criticalStillInside_le_survival (M : Nat) (b B : ℝ) (bp : 0≤b) :
    criticalStillInside M b B≤criticalSurvival M b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction M generalizing b with
  | zero =>
    rw [criticalSurvival_zero]
    change (if 0≤b ∧ b<B then (1:ℝ) else 0)≤1
    split <;> norm_num
  | succ M ih =>
    by_cases hit : B≤b
    · unfold criticalStillInside
      rw [criticalStopped_absorbed (M+1) b B _ (Or.inr hit),ite_eq_right (by rintro ⟨h0,h1⟩; linarith : ¬(0≤b ∧ b<B))]
      exact criticalSurvival_nonnegative (M+1) b bp
    · unfold criticalStillInside
      rw [criticalStoppedExpectation,ite_eq_right (by simp [not_lt.mpr bp,hit]),criticalSurvival_succ]
      have left := mul_le_mul_of_nonneg_left (ih (b+criticalTheta) (by linarith)) qp.le
      by_cases allowed : 1-criticalTheta≤b
      · rw [ite_eq_left allowed]
        have right := mul_le_mul_of_nonneg_left (ih (b-(1-criticalTheta)) (by linarith)) tp.le
        change (1-criticalTheta)*criticalStillInside M (b+criticalTheta) B+
          criticalTheta*criticalStillInside M (b-(1-criticalTheta)) B≤_
        linarith only [left,right]
      · rw [ite_eq_right allowed]
        have h : ¬0≤b-(1-criticalTheta) := by linarith
        rw [criticalStopped_absorbed M (b-(1-criticalTheta)) B _ (Or.inl (by linarith)),
          ite_eq_right (by simp [h]),mul_zero,add_zero,add_zero]
        exact left

theorem criticalStillInside_tendsto_zero (B : ℝ) :
    Filter.Tendsto (fun M : Nat => criticalStillInside M 0 B) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro epsilon ep
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 criticalSurvival_tendsto_zero epsilon ep
  refine ⟨N,?_⟩
  intro M hM
  have small := hN M hM
  have positive := criticalStillInside_nonnegative M 0 B
  have sp := criticalSurvival_nonnegative M 0 (by norm_num)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg sp] at small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg positive]
  exact (criticalStillInside_le_survival M 0 B (by norm_num)).trans_lt small

end
end WAVLTree
