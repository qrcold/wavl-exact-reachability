import WAVLTree.LateWindowFrontier

namespace WAVLTree
noncomputable section
open Finset

theorem lateWindowPrefixes_early (e n : Nat) (b A : ℝ) (early : n≤e) :
    lateWindowPrefixes e n b A=criticalPrefixes n b := by
  induction n generalizing e b with
  | zero => simp only [lateWindowPrefixes,criticalPrefixes]
  | succ n ih =>
    cases e with
    | zero => omega
    | succ e =>
      have ne : n≤e := by omega
      simp only [lateWindowPrefixes,criticalPrefixes,ih e _ ne]

theorem lateWindowRankBudget_split (e d : Nat) (b A : ℝ) :
    lateWindowRankBudget e (e+d) b A=criticalPrefixRankBudget e b+
      ∑ t∈range d,((lateWindowPrefixes e (e+t) b A).card:ℝ)/(Real.sqrt 2)^(e+t) := by
  unfold lateWindowRankBudget
  rw [sum_range_add]
  congr 1
  unfold criticalPrefixRankBudget
  apply sum_congr rfl
  intro n hn
  rw [lateWindowPrefixes_early e n b A (by have h:=mem_range.mp hn; omega)]

theorem lateWindowFrontierConstant_positive : 0<lateWindowFrontierConstant := by
  have C := centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)
  have ratio := criticalFrontierRatio_bounds.2
  unfold lateWindowFrontierConstant
  positivity

/-- The window cost is charged to its duration times its barrier weight,
not to an independent maximum over all endpoint credits. -/
theorem lateWindowRankBudget_scaled (e d : Nat) (A : ℝ) (Ap : 0≤A) :
    lateWindowRankBudget e (e+d) 0 A*(e:ℝ)*Real.sqrt (e:ℝ)≤
      criticalPrefixRankBudget e 0*(e:ℝ)*Real.sqrt (e:ℝ)+
        (d:ℝ)*lateWindowFrontierConstant*criticalCreditWeight A := by
  rw [lateWindowRankBudget_split,add_mul,add_mul]
  apply add_le_add le_rfl
  have each (t : Nat) (ht : t∈range d) :
      (((lateWindowPrefixes e (e+t) 0 A).card:ℝ)/(Real.sqrt 2)^(e+t))*(e:ℝ)*Real.sqrt (e:ℝ)≤
        lateWindowFrontierConstant*criticalCreditWeight A := by
    have positive : 0<(Real.sqrt 2)^(e+t) := by positivity
    have given := lateWindowPrefixes_density_upper e t A Ap
    calc
      _ = ((lateWindowPrefixes e (e+t) 0 A).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ)/(Real.sqrt 2)^(e+t) := by ring
      _ ≤ _ := (div_le_iff₀ positive).mpr (by simpa only [mul_assoc] using given)
  have total := sum_le_sum each
  simpa only [←sum_mul,sum_const,card_range,nsmul_eq_mul,mul_assoc] using total

theorem lateWindowRankBudget_bound (e d : Nat) (A K : ℝ) (ep : 0<e) (Ap : 0≤A)
    (budget : (d:ℝ)*criticalCreditWeight A≤K*(e:ℝ)*Real.sqrt (e:ℝ)) :
    lateWindowRankBudget e (e+d) 0 A≤criticalPrefixBudgetConstant-criticalPrefixBudgetShift+
      lateWindowFrontierConstant*K := by
  have scaled := lateWindowRankBudget_scaled e d A Ap
  have early := criticalPrefixRankBudget_bound e 0 (by norm_num)
  simp only [criticalCreditWeight,zero_mul,Real.exp_zero,mul_one] at early
  have volume : 0<(e:ℝ)*Real.sqrt (e:ℝ) := by
    have er : 0<(e:ℝ) := by exact_mod_cast ep
    exact mul_pos er (Real.sqrt_pos.mpr er)
  have earlyPaid := mul_le_mul_of_nonneg_right early volume.le
  have latePaid := mul_le_mul_of_nonneg_left budget lateWindowFrontierConstant_positive.le
  apply (mul_le_mul_iff_left₀ volume).mp
  nlinarith only [scaled,earlyPaid,latePaid]

theorem lateWindowTarget_uniform_space (h e d : Nat) (A K : ℝ) (ep : 0<e) (Ap : 0≤A)
    (budget : (d:ℝ)*criticalCreditWeight A≤K*(e:ℝ)*Real.sqrt (e:ℝ)) (lo hi : Option Rat) :
    (size (lateWindowTarget h e d 0 A lo hi)+1:ℝ)≤
      2*(1+criticalPrefixBudgetConstant-criticalPrefixBudgetShift+lateWindowFrontierConstant*K)*(Real.sqrt 2)^h := by
  have space := lateWindowTarget_prefix_space h e d 0 A lo hi
  have cost := lateWindowRankBudget_bound e d A K ep Ap budget
  have paid := mul_le_mul_of_nonneg_left cost (show 0≤2*(Real.sqrt 2)^h by positivity)
  nlinarith only [space,paid]

end
end WAVLTree
