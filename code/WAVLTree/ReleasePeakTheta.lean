import WAVLTree.OptimalSpaceResults
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

namespace WAVLTree
open Filter Topology Asymptotics
noncomputable section

def originalPeakExponent : ℝ := Real.log 6 / Real.log 3

def originalPeakScale (n : Nat) : ℝ := (n+1 : ℝ)^originalPeakExponent

def worstOriginalPeak (n : Nat) : Nat := sSup {p | SpaceAtSize n p}

theorem worstOriginalPeak_eq_of_max {n m : Nat} (h : MaxSpace n m) :
    worstOriginalPeak n = m := by
  have bound : BddAbove {p | SpaceAtSize n p} := ⟨m, fun p hp => h.2 p hp⟩
  exact Nat.le_antisymm (h.2 _ (Nat.sSup_mem ⟨m,h.1⟩ bound)) (le_csSup bound h.1)

theorem originalPeakExponent_pos : 0 < originalPeakExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem originalPeakScale_pos (n : Nat) : 0 < originalPeakScale n :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem three_rpow_originalPeakExponent : (3 : ℝ)^originalPeakExponent = 6 := by
  rw [Real.rpow_def_of_pos (by norm_num), originalPeakExponent,
    mul_comm (Real.log 3),
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<3)).ne', Real.exp_log (by norm_num)]

theorem worstOriginalPeak_two_sided :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : Nat, 5184 ≤ n →
      c * originalPeakScale n ≤ (worstOriginalPeak n : ℝ) ∧
        (worstOriginalPeak n : ℝ) ≤ C * originalPeakScale n := by
  let b : ℝ := (192 : ℝ)^originalPeakExponent
  have bp : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2/b, 23328, div_pos (by norm_num) bp, by norm_num, ?_⟩
  intro n hn
  obtain ⟨j, m, _, lo, hi, maximum, lowPeak, highPeak⟩ := maxSpace_matching n hn
  rw [worstOriginalPeak_eq_of_max maximum]
  have three : ((3 : ℝ)^j)^originalPeakExponent = (6 : ℝ)^j := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3), mul_comm (j:ℝ),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3), three_rpow_originalPeakExponent]
  have lo' : (3:ℝ)^j ≤ n+1 := by
    exact_mod_cast (show 3^j ≤ n+1 by omega)
  have hi' : (n+1:ℝ) ≤ 192*(3:ℝ)^j := by exact_mod_cast hi
  have lower := Real.rpow_le_rpow (by positivity) lo' originalPeakExponent_pos.le
  have upper := Real.rpow_le_rpow (by positivity) hi' originalPeakExponent_pos.le
  rw [three] at lower
  rw [Real.mul_rpow (by norm_num) (by positivity), three] at upper
  change originalPeakScale n ≤ b*(6:ℝ)^j at upper
  change (6:ℝ)^j ≤ originalPeakScale n at lower
  have lp : (4:ℝ)*6^j ≤ (m:ℝ)+1 := by exact_mod_cast lowPeak
  have hp : (m:ℝ)+1 ≤ (23328:ℝ)*6^j := by exact_mod_cast highPeak
  have one : (1:ℝ) ≤ 6^j := one_le_pow₀ (by norm_num)
  constructor
  · have twice : 2*(6:ℝ)^j ≤ (m:ℝ) := by linarith only [lp,one]
    have pay := mul_le_mul_of_nonneg_right twice bp.le
    have scale := mul_le_mul_of_nonneg_left upper (show (0:ℝ)≤2 by norm_num)
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ bp).mpr (by nlinarith only [pay,scale])
  · nlinarith only [lower,hp]

theorem worstOriginalPeak_theta :
    IsTheta atTop (fun n : Nat => (worstOriginalPeak n : ℝ)) originalPeakScale := by
  obtain ⟨c,C,hc,hC,all⟩ := worstOriginalPeak_two_sided
  have upper : IsBigO atTop (fun n : Nat => (worstOriginalPeak n : ℝ)) originalPeakScale := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop 5184] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstOriginalPeak n:ℝ) by positivity),
      abs_of_pos (originalPeakScale_pos n)] using (all n hn).2
  have lower : IsBigO atTop originalPeakScale (fun n : Nat => (worstOriginalPeak n : ℝ)) := by
    apply IsBigO.of_bound c⁻¹
    filter_upwards [eventually_ge_atTop 5184] with n hn
    have paid := mul_le_mul_of_nonneg_left (all n hn).1 (inv_pos.mpr hc).le
    have cancel : c⁻¹*(c*originalPeakScale n)=originalPeakScale n := by field_simp [hc.ne']
    rw [cancel] at paid
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstOriginalPeak n:ℝ) by positivity),
      abs_of_pos (originalPeakScale_pos n)] using paid
  exact upper.antisymm lower

end
end WAVLTree
