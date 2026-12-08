import WAVLTree.CriticalDuality

namespace WAVLTree
noncomputable section

/-- The same original-node prefix polynomial, evaluated at a positive s.
This is an analysis function, not a new construction or update semantics. -/
def originalWalkAt (s : ℝ) : Tree → ℝ
  | .nil => 0
  | .node key rank l r =>
      if is22 (.node key rank l r) then 1+s*originalWalkAt s l+s^2*originalWalkAt s r
      else if level l=rank ∧ level r=rank then
        1+(s+s^2)*originalWalkAt s l+s*originalWalkAt s r
      else 1+s^(rank+1-level l)*originalWalkAt s l+s^(rank+1-level r)*originalWalkAt s r

theorem originalWalkAt_half (t : Tree) : originalWalkAt (1/2) t=originalWalkWeight t := by
  induction t with
  | nil => rfl
  | node key rank l r il ir =>
      simp only [originalWalkAt,originalWalkWeight,il,ir]
      split
      · norm_num
      · split <;> norm_num

theorem originalWalkAt_nonneg {s : ℝ} (hs : 0≤s) (t : Tree) : 0≤originalWalkAt s t := by
  induction t with
  | nil => exact le_refl _
  | node key rank l r il ir =>
      simp only [originalWalkAt]
      split
      · positivity
      · split <;> positivity

theorem choose_positive_weight {s : ℝ} (hs : 0<s) (m k : Nat) :
    (m.choose k:ℝ)≤(s⁻¹)^k*(1+s)^m := by
  by_cases hk : k≤m
  · have h : s^k*1^(m-k)*(m.choose k:ℝ)≤(s+1)^m := by
      rw [add_pow]
      apply Finset.single_le_sum (f:=fun j : Nat =>s^j*1^(m-j)*(m.choose j:ℝ))
        (fun j _ => by positivity)
      exact Finset.mem_range.mpr (by omega)
    simp only [one_pow,mul_one] at h
    have mul := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_pos.mpr hs).le k)
    have cancel : (s⁻¹)^k*s^k=1 := by rw [←mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
    calc
      (m.choose k:ℝ)=(s⁻¹)^k*(s^k*(m.choose k:ℝ)) := by rw [←mul_assoc,cancel,one_mul]
      _ ≤ (s⁻¹)^k*(s+1)^m := mul
      _ = _ := by rw [add_comm s 1]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m<k),Nat.cast_zero]
    positivity

theorem inverse_power_factor {s : ℝ} (hs : 0<s) (a b d m : Nat) (h : a+d=b) :
    (s⁻¹)^a*(1+s)^m=(s⁻¹)^b*(1+s)^m*s^d := by
  rw [←h,pow_add]
  have cancel : (s⁻¹)^d*s^d=1 := by rw [←mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
  have eq := congrArg (fun x : ℝ => (s⁻¹)^a*(1+s)^m*x) cancel
  nlinarith

theorem target_original_parts_positive {s : ℝ} (hs : 0<s) {t : Tree}
    (ht : RankWAVL t) (c m : Nat) (hc : 1≤c) :
    ((targetLabelParts t c m).1:ℝ)≤(s⁻¹)^(level t+c-1)*(1+s)^m*originalWalkAt s t := by
  induction ht generalizing c m with
  | nil => simp [targetLabelParts,originalWalkAt]
  | @node key rank l r hl hr el er guard il ir =>
      have source := choose_positive_weight hs m (rank+c)
      have right := ir c m hc
      have ne : level (.node key rank l r)+c-1=rank+c := by simp only [level]; omega
      rw [ne]
      by_cases h22 : is22 (.node key rank l r)
      · have ll := h22.1
        have rr := h22.2
        have left := il (c+1) m (by omega)
        have ls := inverse_power_factor hs (level l+(c+1)-1) (rank+c) 1 m (by omega)
        have rs := inverse_power_factor hs (level r+c-1) (rank+c) 2 m (by omega)
        rw [ls] at left
        rw [rs] at right
        simp only [targetLabelParts,originalWalkAt,ite_eq_left h22]
        have no11 : ¬(level l=rank ∧ level r=rank) := by omega
        simp only [ite_eq_right no11,Nat.add_zero,Nat.cast_add]
        simp only [pow_one] at left
        nlinarith
      · by_cases h11 : level l=rank ∧ level r=rank
        · have left := il c (m+1) hc
          have ls := inverse_power_factor hs (level l+c-1) (rank+c) 1 m (by omega)
          have rs := inverse_power_factor hs (level r+c-1) (rank+c) 1 m (by omega)
          rw [pow_succ] at left
          have lf : (s⁻¹)^(level l+c-1)*(1+s)^m*(1+s)=
              (s⁻¹)^(rank+c)*(1+s)^m*(s+s^2) := by rw [ls]; ring
          have lform : ((targetLabelParts l c (m+1)).1:ℝ)≤
              (s⁻¹)^(rank+c)*(1+s)^m*(s+s^2)*originalWalkAt s l := by
            convert left using 1
            rw [←mul_assoc,lf]
          rw [rs] at right
          simp only [targetLabelParts,originalWalkAt,ite_eq_right h22,ite_eq_left h11,
            Nat.add_zero,Nat.cast_add]
          simp only [pow_one] at right
          nlinarith
        · have left := il c m hc
          have le : level l≤rank := by unfold edge at el; omega
          have re : level r≤rank := by unfold edge at er; omega
          have ls := inverse_power_factor hs (level l+c-1) (rank+c) (rank+1-level l) m (by omega)
          have rs := inverse_power_factor hs (level r+c-1) (rank+c) (rank+1-level r) m (by omega)
          rw [ls] at left
          rw [rs] at right
          simp only [targetLabelParts,originalWalkAt,ite_eq_right h22,ite_eq_right h11,
            Nat.add_zero,Nat.cast_add]
          nlinarith

theorem restore_original_positive_bound {s : ℝ} (hs : 0<s) {t : Tree} (ht : RankWAVL t) :
    ((targetLabelParts t 1 0).1:ℝ)≤(s⁻¹)^level t*originalWalkAt s t := by
  simpa only [Nat.add_sub_cancel,pow_zero,mul_one] using target_original_parts_positive hs ht 1 0 (by decide)

end
end WAVLTree
