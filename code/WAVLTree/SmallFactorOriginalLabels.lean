import WAVLTree.ReplayKernelDispersion

namespace WAVLTree
noncomputable section

/-- Uniform coefficient improvements pass through the genuine original-node
label recursion. The additive term counts actual target endpoints once. -/
theorem target_original_parts_small_factor {s A ε : ℝ} (hs : 0<s)
    (sourceBound : ∀ m k : Nat, (m.choose k:ℝ)≤A+ε*(s⁻¹)^k*(1+s)^m)
    {t : Tree} (ht : RankWAVL t) (c m : Nat) (hc : 1≤c) :
    ((targetLabelParts t c m).1:ℝ)≤A*(size t:ℝ)+
      ε*(s⁻¹)^(level t+c-1)*(1+s)^m*originalWalkAt s t := by
  induction ht generalizing c m with
  | nil => simp [targetLabelParts,originalWalkAt,size]
  | @node key rank l r hl hr el er guard il ir =>
      have source := sourceBound m (rank+c)
      have right := ir c m hc
      have ne : level (.node key rank l r)+c-1=rank+c := by simp only [level]; omega
      rw [ne]
      by_cases h22 : is22 (.node key rank l r)
      · have ll := h22.1
        have rr := h22.2
        have left := il (c+1) m (by omega)
        have ls := inverse_power_factor hs (level l+(c+1)-1) (rank+c) 1 m (by omega)
        have rs := inverse_power_factor hs (level r+c-1) (rank+c) 2 m (by omega)
        have lsε := congrArg (fun x : ℝ => ε*x) ls
        have rsε := congrArg (fun x : ℝ => ε*x) rs
        simp only [←mul_assoc] at lsε rsε
        rw [lsε] at left
        rw [rsε] at right
        simp only [targetLabelParts,originalWalkAt,ite_eq_left h22]
        have no11 : ¬(level l=rank ∧ level r=rank) := by omega
        simp only [ite_eq_right no11,Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
        simp only [pow_one] at left
        nlinarith
      · by_cases h11 : level l=rank ∧ level r=rank
        · have left := il c (m+1) hc
          have ls := inverse_power_factor hs (level l+c-1) (rank+c) 1 m (by omega)
          have rs := inverse_power_factor hs (level r+c-1) (rank+c) 1 m (by omega)
          rw [pow_succ (1+s) m] at left
          have lf : ε*(s⁻¹)^(level l+c-1)*(1+s)^m*(1+s)=
              ε*(s⁻¹)^(rank+c)*(1+s)^m*(s+s^2) := by
            have h := congrArg (fun x : ℝ => ε*x*(1+s)) ls
            nlinarith
          have lform : ((targetLabelParts l c (m+1)).1:ℝ)≤A*(size l:ℝ)+
              ε*(s⁻¹)^(rank+c)*(1+s)^m*(s+s^2)*originalWalkAt s l := by
            convert left using 1
            rw [←mul_assoc,lf]
          have rsε := congrArg (fun x : ℝ => ε*x) rs
          simp only [←mul_assoc] at rsε
          rw [rsε] at right
          simp only [targetLabelParts,originalWalkAt,ite_eq_right h22,ite_eq_left h11,
            Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
          simp only [pow_one] at right
          nlinarith
        · have left := il c m hc
          have le : level l≤rank := by unfold edge at el; omega
          have re : level r≤rank := by unfold edge at er; omega
          have ls := inverse_power_factor hs (level l+c-1) (rank+c) (rank+1-level l) m (by omega)
          have rs := inverse_power_factor hs (level r+c-1) (rank+c) (rank+1-level r) m (by omega)
          have lsε := congrArg (fun x : ℝ => ε*x) ls
          have rsε := congrArg (fun x : ℝ => ε*x) rs
          simp only [←mul_assoc] at lsε rsε
          rw [lsε] at left
          rw [rsε] at right
          simp only [targetLabelParts,originalWalkAt,ite_eq_right h22,ite_eq_right h11,
            Nat.add_zero,Nat.cast_add,size,Nat.cast_one]
          nlinarith

theorem restore_original_small_factor {s A ε : ℝ} (hs : 0<s)
    (sourceBound : ∀ m k : Nat, (m.choose k:ℝ)≤A+ε*(s⁻¹)^k*(1+s)^m)
    {t : Tree} (ht : RankWAVL t) :
    ((targetLabelParts t 1 0).1:ℝ)≤A*(size t:ℝ)+ε*(s⁻¹)^level t*originalWalkAt s t := by
  simpa only [Nat.add_sub_cancel,pow_zero,mul_one] using
    target_original_parts_small_factor hs sourceBound ht 1 0 (by decide)

end
end WAVLTree
