import WAVLTree.CriticalUniformCredit

namespace WAVLTree
noncomputable section

/-- A finite weighted fold of the two actual centered prefix increments.
The parameter also allows the reversed increments, p=1-criticalTheta. -/
def centeredStopped : ℝ→Nat→ℝ→ℝ→(ℝ→ℝ)→ℝ
  | _,0,b,_,f => f b
  | p,n+1,b,R,f =>
    if b<0 ∨ R≤b then f b else
      (1-p)*centeredStopped p n (b+p) R f+p*centeredStopped p n (b-(1-p)) R f

def centeredActivity : ℝ→Nat→ℝ→ℝ→ℝ
  | _,0,_,_ => 0
  | p,n+1,b,R =>
    if b<0 ∨ R≤b then 0 else
      1+(1-p)*centeredActivity p n (b+p) R+p*centeredActivity p n (b-(1-p)) R

def centeredSurvival : ℝ→Nat→ℝ→ℝ
  | _,0,b => if b<0 then 0 else 1
  | p,n+1,b => if b<0 then 0 else
      (1-p)*centeredSurvival p n (b+p)+p*centeredSurvival p n (b-(1-p))

def centeredHit (p : ℝ) (n : Nat) (b R : ℝ) : ℝ :=
  centeredStopped p n b R (fun x => if R≤x then 1 else 0)

def centeredInside (p : ℝ) (n : Nat) (b R : ℝ) : ℝ :=
  centeredStopped p n b R (fun x => if 0≤x ∧ x<R then 1 else 0)

private theorem centeredStopped_constant (p : ℝ) (n : Nat) (b R c : ℝ) :
    centeredStopped p n b R (fun _ => c)=c := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [centeredStopped]
    split
    · rfl
    · rw [ih,ih]
      ring

private theorem centeredStopped_add (p : ℝ) (n : Nat) (b R : ℝ) (f g : ℝ→ℝ) :
    centeredStopped p n b R (fun x => f x+g x)=centeredStopped p n b R f+centeredStopped p n b R g := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [centeredStopped,centeredStopped,centeredStopped]
    split
    · rfl
    · rw [ih,ih]
      ring

private theorem centeredStopped_smul (p : ℝ) (n : Nat) (b R c : ℝ) (f : ℝ→ℝ) :
    centeredStopped p n b R (fun x => c*f x)=c*centeredStopped p n b R f := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [centeredStopped,centeredStopped]
    split
    · rfl
    · rw [ih,ih]
      ring

private theorem centeredStopped_compare (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (n : Nat) (b R : ℝ) (f g : ℝ→ℝ) (h : ∀ x,f x≤g x) :
    centeredStopped p n b R f≤centeredStopped p n b R g := by
  induction n generalizing b with
  | zero => exact h b
  | succ n ih =>
    rw [centeredStopped,centeredStopped]
    split
    · exact h b
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (by linarith))
        (mul_le_mul_of_nonneg_left (ih _) hp)

private theorem centeredStopped_support (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (n : Nat) (b R : ℝ) (f g : ℝ→ℝ) (lo : -1≤b) (hi : b≤R+1)
    (h : ∀ x,-1≤x → x≤R+1 → f x≤g x) :
    centeredStopped p n b R f≤centeredStopped p n b R g := by
  induction n generalizing b with
  | zero => exact h b lo hi
  | succ n ih =>
    rw [centeredStopped,centeredStopped]
    split
    · exact h b lo hi
    · have inside : 0≤b ∧ b<R := by push_neg at *; assumption
      exact add_le_add (mul_le_mul_of_nonneg_left
        (ih (b+p) (by linarith) (by linarith)) (by linarith))
        (mul_le_mul_of_nonneg_left (ih (b-(1-p)) (by linarith) (by linarith)) hp)

private theorem centeredStopped_mean (p : ℝ) (n : Nat) (b R : ℝ) :
    centeredStopped p n b R id=b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [centeredStopped]
    split
    · rfl
    · rw [ih,ih]
      ring

private theorem centeredStopped_square (p : ℝ) (n : Nat) (b R : ℝ) :
    centeredStopped p n b R (fun x => x^2)=b^2+p*(1-p)*centeredActivity p n b R := by
  induction n generalizing b with
  | zero => simp [centeredStopped,centeredActivity]
  | succ n ih =>
    rw [centeredStopped,centeredActivity]
    split
    · simp
    · rw [ih,ih]
      ring

private theorem centeredSurvival_bounds (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : Nat) (b : ℝ) :
    0≤centeredSurvival p n b ∧ centeredSurvival p n b≤1 := by
  induction n generalizing b with
  | zero => simp only [centeredSurvival]; split <;> norm_num
  | succ n ih =>
    rw [centeredSurvival]
    split
    · norm_num
    · have left := ih (b+p)
      have right := ih (b-(1-p))
      have q : 0≤1-p := by linarith
      constructor
      · exact add_nonneg (mul_nonneg q left.1) (mul_nonneg hp right.1)
      · have ll := mul_le_mul_of_nonneg_left left.2 q
        have rr := mul_le_mul_of_nonneg_left right.2 hp
        nlinarith only [ll,rr]

private theorem centeredInside_bounds (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : Nat) (b R : ℝ) :
    0≤centeredInside p n b R ∧ centeredInside p n b R≤1 := by
  have lo := centeredStopped_compare p hp hp1 n b R (fun _ => 0)
    (fun x => if 0≤x ∧ x<R then 1 else 0) (by intro x; split <;> norm_num)
  have hi := centeredStopped_compare p hp hp1 n b R
    (fun x => if 0≤x ∧ x<R then 1 else 0) (fun _ => 1) (by intro x; split <;> norm_num)
  simpa only [centeredStopped_constant,centeredInside] using And.intro lo hi

private theorem centeredActivity_inside (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : Nat) (b R : ℝ) :
    (n:ℝ)*centeredInside p n b R≤centeredActivity p n b R := by
  induction n generalizing b with
  | zero => simp [centeredActivity]
  | succ n ih =>
    unfold centeredInside
    rw [centeredStopped,centeredActivity]
    split
    · have outside : ¬(0≤b ∧ b<R) := by
        intro good
        rcases ‹b<0 ∨ R≤b› with bad | bad <;> linarith [good.1,good.2]
      simp [outside]
    · have left := mul_le_mul_of_nonneg_left (ih (b+p)) (show 0≤1-p by linarith)
      have right := mul_le_mul_of_nonneg_left (ih (b-(1-p))) hp
      have bound := (centeredInside_bounds p hp hp1 (n+1) b R).2
      unfold centeredInside at bound
      rw [centeredStopped,ite_eq_right ‹¬(b<0 ∨ R≤b)›] at bound
      unfold centeredInside at left right
      push_cast
      nlinarith only [left,right,bound]

private theorem centeredSurvival_cut (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (n : Nat) (b R : ℝ) (Rp : 0<R) :
    centeredSurvival p n b≤centeredHit p n b R+centeredInside p n b R := by
  induction n generalizing b with
  | zero =>
    unfold centeredHit centeredInside
    simp only [centeredSurvival,centeredStopped]
    split_ifs <;> simp_all <;> linarith
  | succ n ih =>
    by_cases neg : b<0
    · have nohit : ¬R≤b := by linarith
      have noinside : ¬(0≤b ∧ b<R) := by rintro ⟨a,c⟩; linarith
      simp [centeredSurvival,centeredHit,centeredInside,centeredStopped,neg,nohit,noinside]
    · by_cases upper : R≤b
      · have noinside : ¬(0≤b ∧ b<R) := by rintro ⟨a,c⟩; linarith
        simpa only [centeredHit,centeredInside,centeredStopped,ite_eq_left (Or.inr upper),
          ite_eq_left upper,ite_eq_right noinside,add_zero] using (centeredSurvival_bounds p hp hp1 (n+1) b).2
      · have stop : ¬(b<0 ∨ R≤b) := by tauto
        have left := mul_le_mul_of_nonneg_left (ih (b+p)) (show 0≤1-p by linarith)
        have right := mul_le_mul_of_nonneg_left (ih (b-(1-p))) hp
        unfold centeredHit centeredInside at *
        rw [centeredSurvival,ite_eq_right neg,centeredStopped,centeredStopped,ite_eq_right stop,ite_eq_right stop]
        nlinarith only [left,right]

private theorem centeredStopped_positive (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : Nat)
    (b R : ℝ) (lo : -1≤b) (hi : b≤R+1) :
    centeredStopped p n b R (fun x => max x 0)≤b+1 := by
  have negative := centeredStopped_support p hp hp1 n b R (fun x => max (-x) 0) (fun _ => 1)
    lo hi (by intro x xl xh; exact max_le (by linarith) (by norm_num))
  rw [centeredStopped_constant] at negative
  have identity : (fun x : ℝ => max x 0)=(fun x => id x+max (-x) 0) := by
    funext x
    by_cases h : 0≤x
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have hx : x≤0 := (lt_of_not_ge h).le
      simp [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
  rw [identity,centeredStopped_add,centeredStopped_mean]
  linarith

private theorem centeredStopped_square_bound (p : ℝ) (hp : 0≤p) (hp1 : p≤1)
    (n : Nat) (b R : ℝ) (Rp : 0≤R) (lo : -1≤b) (hi : b≤R+1) :
    centeredStopped p n b R (fun x => x^2)≤(R+1)*(b+1)+1 := by
  have pointwise (x : ℝ) (xl : -1≤x) (xh : x≤R+1) :
      x^2≤(R+1)*max x 0+max (-x) 0 := by
    by_cases pos : 0≤x
    · rw [max_eq_left pos,max_eq_right (neg_nonpos.mpr pos)]
      nlinarith only [mul_nonneg pos (show 0≤R+1-x by linarith)]
    · have neg : x≤0 := (lt_of_not_ge pos).le
      rw [max_eq_right neg,max_eq_left (neg_nonneg.mpr neg)]
      nlinarith only [mul_nonneg (show 0≤x+1 by linarith) (show 0≤-x by linarith)]
  have bound := centeredStopped_support p hp hp1 n b R _ _ lo hi pointwise
  rw [centeredStopped_add,centeredStopped_smul] at bound
  have positive := mul_le_mul_of_nonneg_left (centeredStopped_positive p hp hp1 n b R lo hi) (show 0≤R+1 by linarith)
  have negative := centeredStopped_support p hp hp1 n b R (fun x => max (-x) 0) (fun _ => 1)
    lo hi (by intro x xl xh; exact max_le (by linarith) (by norm_num))
  rw [centeredStopped_constant] at negative
  linarith

private theorem centeredHit_paid (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (n : Nat) (b R : ℝ)
    (Rp : 0≤R) (lo : -1≤b) (hi : b≤R+1) :
    R*centeredHit p n b R≤b+1 := by
  have pointwise (x : ℝ) : R*(if R≤x then 1 else 0)≤max x 0 := by
    split
    · simpa only [mul_one] using (show R≤x from ‹R≤x›).trans (le_max_left x 0)
    · simpa only [mul_zero] using le_max_right x 0
  have bound := centeredStopped_compare p hp hp1 n b R _ _ pointwise
  rw [centeredStopped_smul] at bound
  exact bound.trans (centeredStopped_positive p hp hp1 n b R lo hi)

/-- Uniform survival from a finite first/second-moment calculation, for
both orientations of the actual two-point prefix walk. -/
theorem centeredSurvival_sqrt (p : ℝ) (hp : 0<p) (hp1 : p<1) (n : Nat) (b : ℝ) (bp : 0≤b) :
    centeredSurvival p n b*Real.sqrt (n:ℝ)≤(1+3/(p*(1-p)))*(b+1) := by
  let mu : ℝ := p*(1-p)
  have mup : 0<mu := mul_pos hp (by linarith)
  have constant : 1≤1+3/mu := by have h := div_pos (by norm_num : (0:ℝ)<3) mup; linarith
  change centeredSurvival p n b*Real.sqrt (n:ℝ)≤(1+3/mu)*(b+1)
  cases n with
  | zero =>
    simp only [Nat.cast_zero,Real.sqrt_zero,mul_zero]
    exact mul_nonneg (by linarith) (by linarith)
  | succ n =>
    push_cast
    let R := Real.sqrt (n+1:ℝ)
    have Rp : 0<R := Real.sqrt_pos.mpr (by positivity)
    have Rone : 1≤R := by
      dsimp [R]
      exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num)
    have Rsq : R^2=(n+1:ℝ) := Real.sq_sqrt (by positivity)
    by_cases upper : R≤b
    · have bound := mul_le_mul_of_nonneg_right (centeredSurvival_bounds p hp.le hp1.le (n+1) b).2 Rp.le
      have scale := mul_le_mul_of_nonneg_right constant (show 0≤b+1 by linarith)
      change centeredSurvival p (n+1) b*R≤_
      nlinarith only [bound,scale,upper]
    · have lo : -1≤b := by linarith
      have hi : b≤R+1 := by linarith [lt_of_not_ge upper]
      have cut := centeredSurvival_cut p hp.le hp1.le (n+1) b R Rp
      have hit := centeredHit_paid p hp.le hp1.le (n+1) b R Rp.le lo hi
      have activity := centeredActivity_inside p hp.le hp1.le (n+1) b R
      have square := centeredStopped_square p (n+1) b R
      have upperSquare := centeredStopped_square_bound p hp.le hp1.le (n+1) b R Rp.le lo hi
      have scaled := mul_le_mul_of_nonneg_left activity mup.le
      have F : mu*((n+1:ℝ)*centeredInside p (n+1) b R)≤(R+1)*(b+1)+1 := by
        push_cast at scaled
        nlinarith only [scaled,square,upperSquare,sq_nonneg b]
      have simplify : (R+1)*(b+1)+1≤3*R*(b+1) := by
        have h := mul_le_mul_of_nonneg_right Rone (show 0≤b+1 by linarith)
        nlinarith only [Rone,bp,h]
      rw [←Rsq] at F
      have inside : mu*(R*centeredInside p (n+1) b R)≤3*(b+1) := by
        apply (mul_le_mul_iff_right₀ Rp).mp
        nlinarith only [F,simplify]
      have identity : mu*(1+3/mu)=mu+3 := by
        rw [mul_add,mul_one,mul_div_cancel₀ _ mup.ne']
      have cutScaled := mul_le_mul_of_nonneg_left cut (mul_nonneg mup.le Rp.le)
      have hitScaled := mul_le_mul_of_nonneg_left hit mup.le
      change centeredSurvival p (n+1) b*R≤_
      apply (mul_le_mul_iff_right₀ mup).mp
      have targetIdentity := congrArg (fun x : ℝ => x*(b+1)) identity
      nlinarith only [inside,cutScaled,hitScaled,targetIdentity]

end
end WAVLTree
