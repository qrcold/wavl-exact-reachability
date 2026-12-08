import WAVLTree.LateWindowPrefixBudget
import WAVLTree.CenteredWordSegments

namespace WAVLTree
noncomputable section

def lateWindowWordFrom (e : Nat) (b A : ℝ) (w : List Bool) : Prop :=
  centeredWordFrom criticalTheta b (w.take e) ∧
    centeredWordFrom criticalTheta (b+centeredWordBalance criticalTheta (w.take e)+A) (w.drop e)

theorem lateWindowWordFrom_nil (e : Nat) (b A : ℝ) (bp : 0≤b) (Ap : 0≤A) :
    lateWindowWordFrom e b A [] := by
  simp only [lateWindowWordFrom,List.take_nil,List.drop_nil,centeredWordBalance,List.map_nil,List.sum_nil,add_zero,
    centeredWordFrom_nil]
  exact ⟨bp,add_nonneg bp Ap⟩

theorem lateWindowWordFrom_zero (b A : ℝ) (w : List Bool) (bp : 0≤b) :
    lateWindowWordFrom 0 b A w ↔centeredWordFrom criticalTheta (b+A) w := by
  simp [lateWindowWordFrom,centeredWordFrom_nil,centeredWordBalance,bp]

theorem lateWindowWordFrom_false (e : Nat) (b A : ℝ) (w : List Bool) (bp : 0≤b) :
    lateWindowWordFrom (e+1) b A (false::w) ↔lateWindowWordFrom e (b+criticalTheta) A w := by
  unfold lateWindowWordFrom
  rw [List.take_succ_cons,List.drop_succ_cons,centeredWordFrom_false _ _ _ bp]
  have balance : centeredWordBalance criticalTheta (false::w.take e)=criticalTheta+centeredWordBalance criticalTheta (w.take e) := by
    simp [centeredWordBalance]
  rw [balance,show b+(criticalTheta+centeredWordBalance criticalTheta (w.take e))+A=
    b+criticalTheta+centeredWordBalance criticalTheta (w.take e)+A by ring]

theorem lateWindowWordFrom_true (e : Nat) (b A : ℝ) (w : List Bool) (bp : 0≤b) :
    lateWindowWordFrom (e+1) b A (true::w) ↔
      1-criticalTheta≤b ∧ lateWindowWordFrom e (b-(1-criticalTheta)) A w := by
  unfold lateWindowWordFrom
  rw [List.take_succ_cons,List.drop_succ_cons,centeredWordFrom_true _ _ _ bp]
  have balance : centeredWordBalance criticalTheta (true::w.take e)=criticalTheta-1+centeredWordBalance criticalTheta (w.take e) := by
    simp [centeredWordBalance]
  rw [balance,show b+(criticalTheta-1+centeredWordBalance criticalTheta (w.take e))+A=
    b-(1-criticalTheta)+centeredWordBalance criticalTheta (w.take e)+A by ring]
  tauto

/-- Exact two-barrier legality of the actual late-window source addresses. -/
theorem lateWindowPrefixes_mem (e n : Nat) (b A : ℝ) (bp : 0≤b) (Ap : 0≤A) (w : List Bool) :
    w∈lateWindowPrefixes e n b A ↔w.length=n ∧ lateWindowWordFrom e b A w := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  induction n generalizing e b w with
  | zero =>
    cases w with
    | nil => simp [lateWindowPrefixes,lateWindowWordFrom_nil e b A bp Ap]
    | cons bit w => simp [lateWindowPrefixes]
  | succ n ih =>
    cases e with
    | zero =>
      rw [lateWindowPrefixes_zero_early,criticalPrefixes_mem (n+1) (b+A) (add_nonneg bp Ap)]
      rw [lateWindowWordFrom_zero b A w bp,centeredWordFrom_critical]
    | succ e =>
      cases w with
      | nil => by_cases h : 1-criticalTheta≤b <;> simp [lateWindowPrefixes,h]
      | cons bit w =>
        have left : 0≤b+criticalTheta := by linarith
        cases bit <;> by_cases h : 1-criticalTheta≤b
        · simp [lateWindowPrefixes,h,ih _ _ left,lateWindowWordFrom_false e b A w bp]
        · simp [lateWindowPrefixes,h,ih _ _ left,lateWindowWordFrom_false e b A w bp]
        · have right : 0≤b-(1-criticalTheta) := by linarith
          simp [lateWindowPrefixes,h,ih _ _ right,lateWindowWordFrom_true e b A w bp]
        · simp [lateWindowPrefixes,h,lateWindowWordFrom_true e b A w bp]

theorem lateWindowWordFrom_append (e : Nat) (b A : ℝ) (u v : List Bool) (len : u.length=e) :
    lateWindowWordFrom e b A (u++v) ↔centeredWordFrom criticalTheta b u ∧
      centeredWordFrom criticalTheta (b+centeredWordBalance criticalTheta u+A) v := by
  rw [←len]
  simp [lateWindowWordFrom]

end
end WAVLTree
