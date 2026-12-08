import WAVLTree.LateWindowTarget
import WAVLTree.BallotTargetPrefixSpace

namespace WAVLTree
noncomputable section
open Finset

/-- Actual accepted source addresses of the late-window INPUT tree. -/
def lateWindowPrefixes : Nat→Nat→ℝ→ℝ→Finset (List Bool)
  | _,0,_,_ => {[]}
  | 0,n+1,b,A => criticalPrefixes (n+1) (b+A)
  | e+1,n+1,b,A => (lateWindowPrefixes e n (b+criticalTheta) A).image (false::·) ∪
      if 1-criticalTheta≤b then (lateWindowPrefixes e n (b-(1-criticalTheta)) A).image (true::·) else ∅

theorem lateWindowPrefixes_zero_early (n : Nat) (b A : ℝ) :
    lateWindowPrefixes 0 n b A=criticalPrefixes n (b+A) := by cases n <;> rfl

theorem lateWindowPrefixes_card_succ (e n : Nat) (b A : ℝ) :
    ((lateWindowPrefixes (e+1) (n+1) b A).card:ℝ)=
      ((lateWindowPrefixes e n (b+criticalTheta) A).card:ℝ)+
      if 1-criticalTheta≤b then ((lateWindowPrefixes e n (b-(1-criticalTheta)) A).card:ℝ) else 0 := by
  rw [lateWindowPrefixes]
  by_cases allowed : 1-criticalTheta≤b
  · rw [ite_eq_left allowed,card_union_of_disjoint (ballotPrefixes_disjoint _ _),
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),ite_eq_left allowed]
    push_cast <;> rfl
  · rw [ite_eq_right allowed,union_empty,
      card_image_of_injective _ (by intro a c equal; exact List.cons.inj equal |>.2),ite_eq_right allowed,add_zero]

def lateWindowRankBudget (e n : Nat) (b A : ℝ) : ℝ :=
  ∑ j∈range n,((lateWindowPrefixes e j b A).card:ℝ)/(Real.sqrt 2)^j

theorem lateWindowRankBudget_zero_early (n : Nat) (b A : ℝ) :
    lateWindowRankBudget 0 n b A=criticalPrefixRankBudget n (b+A) := by
  simp only [lateWindowRankBudget,criticalPrefixRankBudget,lateWindowPrefixes_zero_early]

theorem lateWindowRankBudget_nonnegative (e n : Nat) (b A : ℝ) : 0≤lateWindowRankBudget e n b A := by
  apply sum_nonneg
  intro j hj
  positivity

theorem lateWindowRankBudget_succ (e n : Nat) (b A : ℝ) :
    Real.sqrt 2*lateWindowRankBudget (e+1) (n+1) b A=
      Real.sqrt 2+lateWindowRankBudget e n (b+criticalTheta) A+
      if 1-criticalTheta≤b then lateWindowRankBudget e n (b-(1-criticalTheta)) A else 0 := by
  have root : Real.sqrt (2:ℝ)≠0 := by positivity
  have step (j : Nat) :
      ((lateWindowPrefixes (e+1) (j+1) b A).card:ℝ)/(Real.sqrt 2)^(j+1)=
      (((lateWindowPrefixes e j (b+criticalTheta) A).card:ℝ)/(Real.sqrt 2)^j+
        if 1-criticalTheta≤b then ((lateWindowPrefixes e j (b-(1-criticalTheta)) A).card:ℝ)/(Real.sqrt 2)^j else 0)/Real.sqrt 2 := by
    rw [lateWindowPrefixes_card_succ,pow_succ]
    split_ifs <;> field_simp <;> ring
  unfold lateWindowRankBudget
  rw [sum_range_succ']
  have zeroCard : (lateWindowPrefixes (e+1) 0 b A).card=1 := by simp [lateWindowPrefixes]
  simp only [zeroCard,Nat.cast_one,pow_zero,div_one]
  simp_rw [step]
  by_cases allowed : 1-criticalTheta≤b
  · simp only [ite_eq_left allowed]
    rw [←sum_div,sum_add_distrib]
    field_simp
    <;> ring
  · simp only [ite_eq_right allowed,add_zero]
    rw [←sum_div]
    field_simp
    <;> ring

/-- The complete real INPUT size is bounded by its simultaneous accepted
prefix budget, including every actual minimal-rank filler. -/
theorem lateWindowTarget_prefix_space (h e d : Nat) (b A : ℝ) (lo hi : Option Rat) :
    (size (lateWindowTarget h e d b A lo hi)+1:ℝ)≤
      2*(Real.sqrt 2)^h*(1+lateWindowRankBudget e (e+d) b A) := by
  have root : 0<Real.sqrt (2:ℝ) := by positivity
  have rootOne : 1≤Real.sqrt (2:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  induction e generalizing h b lo hi with
  | zero =>
    simpa only [lateWindowTarget,Nat.zero_add,lateWindowRankBudget_zero_early] using
      criticalBallotTarget_prefix_space h d (b+A) lo hi
  | succ e ih =>
    cases h with
    | zero =>
      have budget := lateWindowRankBudget_nonnegative (e+1) (e+1+d) b A
      simp only [lateWindowTarget,size,Nat.cast_zero,zero_add,pow_zero,mul_one]
      linarith
    | succ h =>
      let key := freshAux lo hi
      have left := ih h (b+criticalTheta) lo (some key)
      have recurrence := lateWindowRankBudget_succ e (e+d) b A
      rw [show e+d+1=e+1+d by omega] at recurrence
      have equation := congrArg (fun x : ℝ => 2*(Real.sqrt 2)^h*x) recurrence
      have room := mul_le_mul_of_nonneg_left rootOne (show 0≤4*(Real.sqrt 2)^h by positivity)
      by_cases allowed : 1-criticalTheta≤b
      · have right := ih h (b-(1-criticalTheta)) (some key) hi
        rw [ite_eq_left allowed] at equation
        simp only [lateWindowTarget,ite_eq_left allowed,size,Nat.cast_add,Nat.cast_one,
          pow_succ (Real.sqrt 2) h]
        dsimp [key] at left right
        nlinarith only [left,right,equation,room]
      · have right := ballotFill_size_bound h (some key) hi
        rw [ite_eq_right allowed,add_zero] at equation
        simp only [lateWindowTarget,ite_eq_right allowed,size,Nat.cast_add,Nat.cast_one,
          pow_succ (Real.sqrt 2) h]
        dsimp [key] at left right
        nlinarith only [left,right,equation,room]

end
end WAVLTree
