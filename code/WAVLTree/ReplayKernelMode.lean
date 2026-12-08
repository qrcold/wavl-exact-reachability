import WAVLTree.CriticalLogLower

namespace WAVLTree
noncomputable section
open Finset

theorem replayKernel_ratio (s : ℝ) (hs : 0<s) (n k : Nat) :
    replayKernel s n ((k+1:Nat):Int)*(k+1:ℝ)=
      s*(n-k:Nat)*replayKernel s n k := by
  have coeff : (n.choose (k+1):ℝ)*(k+1:ℝ)=(n.choose k:ℝ)*(n-k:Nat) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  calc
    _ = ((n.choose (k+1):ℝ)*(k+1:ℝ))*s^(k+1)/(1+s)^n := by
      rw [replayKernel_nat s hs]
      ring
    _ = ((n.choose k:ℝ)*(n-k:Nat))*s^(k+1)/(1+s)^n := by rw [coeff]
    _ = _ := by rw [replayKernel_nat s hs,pow_succ s k]; ring

theorem replayKernel_mode (s : ℝ) (hs : 0<s) (n : Nat) :
    ∃ k : Nat, k≤n ∧ 0<replayKernel s n k ∧
      ∀ i : Int, replayKernel s n i≤replayKernel s n k := by
  obtain ⟨k,hk,maximal⟩ := exists_max_image (range (n+1)) (fun k : Nat => replayKernel s n k)
    (by exact ⟨0,by simp⟩)
  have kn : k≤n := by simpa only [mem_range,Nat.lt_succ_iff] using hk
  have positive := (replayKernel_positive s hs n 0 (by omega)).trans_le (maximal 0 (by simp))
  refine ⟨k,kn,positive,?_⟩
  intro i
  by_cases neg : i<0
  · rw [replayKernel_negative s n i neg]
    exact positive.le
  · obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
    by_cases inside : i≤n
    · exact maximal i (by simpa only [mem_range,Nat.lt_succ_iff] using inside)
    · rw [replayKernel_support s hs n i (by omega)]
      exact positive.le

/-- Every critical replay mode lies a fixed distance from both ends.
The constants are deliberately coarse and follow from 7/15<s<1/2. -/
theorem criticalReplay_mode_interior (n : Nat) (hn : 10≤n) :
    ∃ k : Nat, k≤n ∧ 0<replayKernel criticalTilt n k ∧
      (∀ i : Int, replayKernel criticalTilt n i≤replayKernel criticalTilt n k) ∧
      n≤4*k ∧ 3*k≤n+1 ∧ (k:ℝ)≤criticalTilt*((n:ℝ)-k+1) := by
  obtain ⟨k,kn,positive,maximal⟩ := replayKernel_mode criticalTilt criticalTilt_pos n
  have sp := criticalTilt_pos
  have sb := criticalTilt_bounds
  have knR : (k:ℝ)≤n := by exact_mod_cast kn
  have right := replayKernel_ratio criticalTilt sp n k
  have next := maximal ((k+1:Nat):Int)
  have weighted := mul_le_mul_of_nonneg_right next (by positivity : 0≤(k+1:ℝ))
  rw [right] at weighted
  have coefficient : criticalTilt*(n-k:Nat)≤(k+1:ℝ) := by
    exact (mul_le_mul_iff_left₀ positive).mp (by nlinarith [weighted])
  rw [Nat.cast_sub kn] at coefficient
  have lowered := mul_le_mul_of_nonneg_right sb.1.le (sub_nonneg.mpr knR)
  have quarterR : (n:ℝ)≤4*k := by
    have nr : (10:ℝ)≤n := by exact_mod_cast hn
    nlinarith
  have quarter : n≤4*k := by exact_mod_cast quarterR
  have kp : 0<k := by omega
  have left := replayKernel_ratio criticalTilt sp n (k-1)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at left
  have prevCast : ((k-1:Nat):ℝ)+1=(k:ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 1≤k))
  rw [prevCast] at left
  have prev := maximal ((k-1:Nat):Int)
  have cp : 0≤criticalTilt*(n-(k-1):Nat) := by positivity
  have prevWeighted := mul_le_mul_of_nonneg_left prev cp
  have leftCoefficient : (k:ℝ)≤criticalTilt*(n-(k-1):Nat) := by
    exact (mul_le_mul_iff_left₀ positive).mp (by nlinarith [left,prevWeighted])
  have diff : n-(k-1)=n-k+1 := by omega
  rw [diff,Nat.cast_add,Nat.cast_sub kn,Nat.cast_one] at leftCoefficient
  have upper := mul_le_mul_of_nonneg_right sb.2.le (show 0≤(n:ℝ)-k+1 by linarith)
  have thirdR : (3:ℝ)*k≤n+1 := by nlinarith
  exact ⟨k,kn,positive,maximal,quarter,by exact_mod_cast thirdR,leftCoefficient⟩

end
end WAVLTree
