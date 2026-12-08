import WAVLTree.CenteredWalkVariance

namespace WAVLTree
noncomputable section
open Finset

def centeredWordProbability (p : ℝ) (w : List Bool) : ℝ :=
  (w.map (fun bit => if bit then p else 1-p)).prod

def centeredWordBalance (p : ℝ) (w : List Bool) : ℝ :=
  (w.map (fun bit => if bit then p-1 else p)).sum

def centeredWordPrefixes (p : ℝ) : Nat→ℝ→Finset (List Bool)
  | 0,_ => {[]}
  | n+1,b => (centeredWordPrefixes p n (b+p)).image (false::·) ∪
      if 1-p≤b then (centeredWordPrefixes p n (b-(1-p))).image (true::·) else ∅

theorem centeredWordBalance_count (p : ℝ) (w : List Bool) :
    centeredWordBalance p w=p*w.length-w.count true := by
  induction w with
  | nil => simp [centeredWordBalance]
  | cons bit w ih =>
    cases bit <;> simp [centeredWordBalance] at ih ⊢ <;> push_cast <;> linarith

theorem centeredWordProbability_counts (p : ℝ) (w : List Bool) :
    centeredWordProbability p w=p^(w.count true)*(1-p)^(w.count false) := by
  induction w with
  | nil => simp [centeredWordProbability]
  | cons bit w ih =>
    unfold centeredWordProbability at ih
    cases bit <;> simp [centeredWordProbability,List.count_cons,ih,pow_succ] <;> ring

theorem centeredWordProbability_critical (w : List Bool) :
    centeredWordProbability criticalTheta w=criticalPathProbability w := by
  exact centeredWordProbability_counts criticalTheta w

theorem centeredWordBalance_critical (w : List Bool) :
    centeredWordBalance criticalTheta w=criticalBalance w := rfl

theorem centeredWordProbability_reverse (p : ℝ) (w : List Bool) :
    centeredWordProbability p w.reverse=centeredWordProbability p w := by
  simp [centeredWordProbability,List.map_reverse,List.prod_reverse]

theorem centeredWordProbability_dual (p : ℝ) (w : List Bool) :
    centeredWordProbability (1-p) (w.map Bool.not)=centeredWordProbability p w := by
  induction w with
  | nil => simp [centeredWordProbability]
  | cons bit w ih =>
    cases bit <;> simp only [List.map_cons,centeredWordProbability,List.map_cons,List.prod_cons] at ih ⊢ <;>
      simp_all <;> ring

theorem centeredWordBalance_dual (p : ℝ) (w : List Bool) :
    centeredWordBalance (1-p) (w.map Bool.not)=-centeredWordBalance p w := by
  induction w with
  | nil => simp [centeredWordBalance]
  | cons bit w ih =>
    cases bit <;> simp [centeredWordBalance] at ih ⊢ <;> linarith

theorem centeredWordPrefixes_critical (n : Nat) (b : ℝ) :
    centeredWordPrefixes criticalTheta n b=criticalPrefixes n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [centeredWordPrefixes,criticalPrefixes,ih]

private theorem centeredWordProbability_false (p : ℝ) (w : List Bool) :
    centeredWordProbability p (false::w)=(1-p)*centeredWordProbability p w := by
  simp [centeredWordProbability]

private theorem centeredWordProbability_true (p : ℝ) (w : List Bool) :
    centeredWordProbability p (true::w)=p*centeredWordProbability p w := by
  simp [centeredWordProbability]

private theorem centeredWordPrefixes_sum_succ (p : ℝ) (n : Nat) (b : ℝ) :
    (∑ w∈centeredWordPrefixes p (n+1) b,centeredWordProbability p w)=
      (1-p)*(∑ w∈centeredWordPrefixes p n (b+p),centeredWordProbability p w)+
      if 1-p≤b then p*(∑ w∈centeredWordPrefixes p n (b-(1-p)),centeredWordProbability p w) else 0 := by
  rw [centeredWordPrefixes]
  by_cases allowed : 1-p≤b
  · rw [ite_eq_left allowed,sum_union (ballotPrefixes_disjoint _ _),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_left allowed]
    simp_rw [centeredWordProbability_false,centeredWordProbability_true]
    rw [←mul_sum,←mul_sum]
  · rw [ite_eq_right allowed,union_empty,
      sum_image (by intro a ha c hc equal; exact List.cons.inj equal |>.2),ite_eq_right allowed,add_zero]
    simp_rw [centeredWordProbability_false]
    rw [←mul_sum]

theorem centeredSurvival_negative (p : ℝ) (n : Nat) (b : ℝ) (bn : b<0) :
    centeredSurvival p n b=0 := by cases n <;> simp [centeredSurvival,bn]

/-- The finite variance fold exactly equals the weighted prefix set; it
is not a different reachability model. -/
theorem centeredWordPrefixes_mass (p : ℝ) (hp : 0<p) (hp1 : p<1) (n : Nat) (b : ℝ) (bp : 0≤b) :
    (∑ w∈centeredWordPrefixes p n b,centeredWordProbability p w)=centeredSurvival p n b := by
  induction n generalizing b with
  | zero => simp [centeredWordPrefixes,centeredWordProbability,centeredSurvival,not_lt.mpr bp]
  | succ n ih =>
    rw [centeredWordPrefixes_sum_succ,centeredSurvival,ite_eq_right (not_lt.mpr bp),ih _ (by linarith)]
    by_cases allowed : 1-p≤b
    · rw [ite_eq_left allowed,ih _ (by linarith)]
    · rw [ite_eq_right allowed,centeredSurvival_negative p n (b-(1-p)) (by linarith)]
      ring

theorem centeredSurvival_critical (n : Nat) (b : ℝ) (bp : 0≤b) :
    centeredSurvival criticalTheta n b=criticalSurvival n b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta<1 := by linarith [criticalTheta_bounds.2]
  rw [←centeredWordPrefixes_mass criticalTheta tp t1 n b bp,centeredWordPrefixes_critical]
  simp only [criticalSurvival,criticalPrefixExpectation,mul_one,centeredWordProbability_critical]

theorem criticalSurvival_variance_sqrt (n : Nat) (b : ℝ) (bp : 0≤b) :
    criticalSurvival n b*Real.sqrt (n:ℝ)≤(1+3/(criticalTheta*(1-criticalTheta)))*(b+1) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have t1 : criticalTheta<1 := by linarith [criticalTheta_bounds.2]
  rw [←centeredSurvival_critical n b bp]
  exact centeredSurvival_sqrt criticalTheta tp t1 n b bp

end
end WAVLTree
