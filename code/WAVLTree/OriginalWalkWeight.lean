import WAVLTree.BallotNonquadratic

namespace WAVLTree
noncomputable section

/-- Positive evaluation at 1/2 of the ORIGINAL target-prefix path polynomial.
The extra left (1,1) branch is an actual replay choice. -/
def originalWalkWeight : Tree → ℝ
  | .nil => 0
  | .node key rank l r =>
      if is22 (.node key rank l r) then
        1+(1/2:ℝ)*originalWalkWeight l+(1/4:ℝ)*originalWalkWeight r
      else if level l=rank ∧ level r=rank then
        1+(3/4:ℝ)*originalWalkWeight l+(1/2:ℝ)*originalWalkWeight r
      else 1+(1/2:ℝ)^(rank+1-level l)*originalWalkWeight l+
        (1/2:ℝ)^(rank+1-level r)*originalWalkWeight r

theorem originalWalkWeight_nonneg (t : Tree) : 0≤originalWalkWeight t := by
  induction t with
  | nil => exact le_refl _
  | node key rank l r il ir =>
      simp only [originalWalkWeight]
      split
      · positivity
      · split <;> positivity

theorem choose_half_bound (m k : Nat) : (m.choose k:ℝ)≤(2:ℝ)^k*(3/2:ℝ)^m := by
  by_cases hk : k≤m
  · have h : (1/2:ℝ)^k*1^(m-k)*(m.choose k:ℝ)≤((1/2:ℝ)+1)^m := by
      rw [add_pow]
      apply Finset.single_le_sum (f:=fun j : Nat =>
        (1/2:ℝ)^j*1^(m-j)*(m.choose j:ℝ)) (fun j _ => by positivity)
      exact Finset.mem_range.mpr (by omega)
    norm_num only [one_pow,mul_one,show (1/2:ℝ)+1=3/2 by norm_num] at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^k)
    have cancel : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [←mul_pow]; norm_num
    calc
      (m.choose k:ℝ) = (2:ℝ)^k*((1/2:ℝ)^k*(m.choose k:ℝ)) := by rw [←mul_assoc,cancel,one_mul]
      _ ≤ _ := hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega : m<k),Nat.cast_zero]
    positivity

theorem half_power_factor (a b d m : Nat) (h : a+d=b) :
    (2:ℝ)^a*(3/2:ℝ)^m=(2:ℝ)^b*(3/2:ℝ)^m*(1/2:ℝ)^d := by
  rw [←h,pow_add]
  have cancel : (2:ℝ)^d*(1/2:ℝ)^d=1 := by rw [←mul_pow]; norm_num
  have eq := congrArg (fun x : ℝ => (2:ℝ)^a*(3/2:ℝ)^m*x) cancel
  nlinarith

/-- A direct binomial single-term bound, with actual target rank and covers.
No independent envelope of arbitrary AVL trees is used. -/
theorem target_original_parts_half {t : Tree} (ht : RankWAVL t) (c m : Nat) (hc : 1≤c) :
    ((targetLabelParts t c m).1:ℝ)≤
      (2:ℝ)^(level t+c-1)*(3/2:ℝ)^m*originalWalkWeight t := by
  induction ht generalizing c m with
  | nil => simp [targetLabelParts,originalWalkWeight]
  | @node key rank l r hl hr el er guard il ir =>
      let F : ℝ := (2:ℝ)^(rank+c)*(3/2:ℝ)^m
      have fp : 0≤F := by dsimp [F]; positivity
      have source := choose_half_bound m (rank+c)
      have right := ir c m hc
      have ne : level (.node key rank l r)+c-1=rank+c := by simp only [level]; omega
      rw [ne]
      by_cases h22 : is22 (.node key rank l r)
      · have ll := h22.1
        have rr := h22.2
        have left := il (c+1) m (by omega)
        have ls := half_power_factor (level l+(c+1)-1) (rank+c) 1 m (by omega)
        have rs := half_power_factor (level r+c-1) (rank+c) 2 m (by omega)
        rw [ls] at left
        rw [rs] at right
        simp only [targetLabelParts,originalWalkWeight,ite_eq_left h22]
        have no11 : ¬(level l=rank ∧ level r=rank) := by omega
        simp only [ite_eq_right no11,Nat.add_zero,Nat.cast_add]
        norm_num only [pow_one,show (1/2:ℝ)^2=1/4 by norm_num] at left right
        dsimp [F] at fp
        nlinarith
      · by_cases h11 : level l=rank ∧ level r=rank
        · have left := il c (m+1) hc
          have ls := half_power_factor (level l+c-1) (rank+c) 1 m (by omega)
          have rs := half_power_factor (level r+c-1) (rank+c) 1 m (by omega)
          rw [pow_succ] at left
          have lf : (2:ℝ)^(level l+c-1)*(3/2:ℝ)^m*(3/2:ℝ)=
              (2:ℝ)^(rank+c)*(3/2:ℝ)^m*(3/4:ℝ) := by rw [ls]; ring
          have lform : ((targetLabelParts l c (m+1)).1:ℝ)≤
              (2:ℝ)^(rank+c)*(3/2:ℝ)^m*(3/4:ℝ)*originalWalkWeight l := by
            convert left using 1
            rw [←mul_assoc,lf]
          rw [rs] at right
          simp only [targetLabelParts,originalWalkWeight,ite_eq_right h22,ite_eq_left h11,
            Nat.add_zero,Nat.cast_add]
          norm_num only [pow_one] at right
          nlinarith
        · have left := il c m hc
          have le : level l≤rank := by unfold edge at el; omega
          have re : level r≤rank := by unfold edge at er; omega
          have ls := half_power_factor (level l+c-1) (rank+c) (rank+1-level l) m (by omega)
          have rs := half_power_factor (level r+c-1) (rank+c) (rank+1-level r) m (by omega)
          rw [ls] at left
          rw [rs] at right
          simp only [targetLabelParts,originalWalkWeight,ite_eq_right h22,ite_eq_right h11,
            Nat.add_zero,Nat.cast_add]
          nlinarith

theorem restore_original_half_bound {t : Tree} (ht : RankWAVL t) :
    ((targetLabelParts t 1 0).1:ℝ)≤(2:ℝ)^level t*originalWalkWeight t := by
  simpa only [Nat.add_sub_cancel,pow_zero,mul_one] using target_original_parts_half ht 1 0 (by decide)

end
end WAVLTree
