import WAVLTree.FullDistanceLower
import WAVLTree.FullContents

namespace WAVLTree.Full

open Filter Topology Asymptotics

theorem worstDistance_attained (n : Nat) (large : 64≤n) :
    ∃ t,WAVL t ∧ size t=n ∧ distance t=worstDistance n := by
  obtain ⟨t,valid,count,_,_⟩:=exact_size_fibonacci_lower n large
  have inhabited : (spectrum n).Nonempty:=⟨distance t,t,valid,count,rfl⟩
  exact Nat.sSup_mem inhabited (spectrum_bounded n)

theorem full_worst_distance_two_sided :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      c*goldenDistanceScale n≤(worstDistance n:ℝ) ∧
        (worstDistance n:ℝ)≤C*goldenDistanceScale n := by
  obtain ⟨c,hc,N,lower⟩:=worstDistance_lower
  exact ⟨c,8*weightedRankConstant^2,hc,by positivity [weightedRankConstant_pos],
    N,fun n hn => ⟨lower n hn,worstDistance_fibonacci_upper n⟩⟩

/-- Matching worst shortest distance in the FULL HST bottom-up update
system, at every sufficiently large exact target size. -/
theorem full_worst_distance_theta :
    IsTheta atTop (fun n : Nat => (worstDistance n:ℝ)) goldenDistanceScale := by
  obtain ⟨c,C,hc,hC,N,bounds⟩:=full_worst_distance_two_sided
  have eventual:=Filter.eventually_atTop.mpr ⟨N,bounds⟩
  have upper : IsBigO atTop (fun n : Nat => (worstDistance n:ℝ)) goldenDistanceScale := by
    apply IsBigO.of_bound C
    filter_upwards [eventual] with n h
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstDistance n:ℝ) by positivity),
      abs_of_pos (goldenDistanceScale_pos n)] using h.2
  have lower : IsBigO atTop goldenDistanceScale (fun n : Nat => (worstDistance n:ℝ)) := by
    apply IsBigO.of_bound c⁻¹
    filter_upwards [eventual] with n h
    have paid:=mul_le_mul_of_nonneg_left h.1 (inv_pos.mpr hc).le
    have cancel : c⁻¹*(c*goldenDistanceScale n)=goldenDistanceScale n:=by field_simp [hc.ne']
    rw [cancel] at paid
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstDistance n:ℝ) by positivity),
      abs_of_pos (goldenDistanceScale_pos n)] using paid
  exact upper.antisymm lower

theorem full_exact_size_optimal_complexity :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      (∀ t,WAVL t → size t=n → ∃ ops,Run .nil ops t ∧
        (ops.length:ℝ)≤C*goldenDistanceScale n) ∧
      (∃ t,WAVL t ∧ size t=n ∧ ∀ ops,Run .nil ops t →
        c*goldenDistanceScale n≤(ops.length:ℝ)) := by
  obtain ⟨c,hc,N,lower⟩:=exact_size_all_programs_lower
  refine ⟨c,8*weightedRankConstant^2,hc,by positivity [weightedRankConstant_pos],N,?_⟩
  intro n hn
  constructor
  · intro t valid count
    obtain ⟨ops,run,bound⟩:=full_fibonacci_construction valid
    exact ⟨ops,run,by simpa only [count,goldenDistanceScale] using bound⟩
  · exact lower n hn

end WAVLTree.Full
