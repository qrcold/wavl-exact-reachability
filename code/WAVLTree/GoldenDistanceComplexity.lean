import WAVLTree.FibonacciConstruction
import WAVLTree.GlobalDistanceResults

namespace WAVLTree

open Filter Topology Asymptotics

/-- The optimal worst distance for the unchanged `ValidNoRotationRun`
relation. This statement makes no lower-bound assertion for extra
rotation or internal-key-deletion rules outside that relation. -/
noncomputable def goldenDistanceScale (n : Nat) : ℝ :=
  (n+1:ℝ)^completionPowerExponent

theorem goldenDistanceScale_pos (n : Nat) : 0<goldenDistanceScale n := by
  exact Real.rpow_pos_of_pos (by positivity) _

theorem worstShortestDistance_fibonacci_upper (n : Nat) :
    (worstShortestDistance n:ℝ)≤(8*weightedRankConstant^2)*goldenDistanceScale n := by
  by_cases inhabited : (distanceSpectrum n).Nonempty
  · obtain ⟨target,valid,sz,he⟩ := Nat.sSup_mem inhabited (distanceSpectrum_bounded n)
    have bound := Fibonacci.shortestDistance_fibonacci_upper valid
    rw [sz,he] at bound
    exact bound
  · have empty : distanceSpectrum n=∅ := Set.not_nonempty_iff_eq_empty.mp inhabited
    have zero : worstShortestDistance n=0 := by simp [worstShortestDistance,empty]
    rw [zero,Nat.cast_zero]
    exact mul_nonneg (by positivity) (goldenDistanceScale_pos n).le

theorem worstShortestDistance_golden_two_sided :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      c*goldenDistanceScale n≤(worstShortestDistance n:ℝ) ∧
        (worstShortestDistance n:ℝ)≤C*goldenDistanceScale n := by
  obtain ⟨c,hc,N,lower⟩ := exact_size_shortest_completion_power_lower
  refine ⟨c,8*weightedRankConstant^2,hc,by positivity [weightedRankConstant_pos],N,?_⟩
  intro n hn
  obtain ⟨target,valid,sz,large⟩ := lower n hn
  have maximal := shortestDistance_le_worst valid
  rw [sz] at maximal
  have cast : (shortestDistance target:ℝ)≤worstShortestDistance n := by exact_mod_cast maximal
  exact ⟨large.trans cast,worstShortestDistance_fibonacci_upper n⟩

/-- The maximum is taken over the shortest lengths of ALL legal runs,
not over one recipe. Both sides hold at every sufficiently large exact
integer target size. -/
theorem worstShortestDistance_golden_theta :
    IsTheta atTop (fun n : Nat => (worstShortestDistance n:ℝ)) goldenDistanceScale := by
  obtain ⟨c,C,hc,hC,N,bounds⟩ := worstShortestDistance_golden_two_sided
  have eventuallyBounds := Filter.eventually_atTop.mpr ⟨N,bounds⟩
  have upper : IsBigO atTop (fun n : Nat => (worstShortestDistance n:ℝ)) goldenDistanceScale := by
    apply IsBigO.of_bound C
    filter_upwards [eventuallyBounds] with n bound
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstShortestDistance n:ℝ) by positivity),
      abs_of_pos (goldenDistanceScale_pos n)] using bound.2
  have lower : IsBigO atTop goldenDistanceScale (fun n : Nat => (worstShortestDistance n:ℝ)) := by
    apply IsBigO.of_bound c⁻¹
    filter_upwards [eventuallyBounds] with n bound
    have paid := mul_le_mul_of_nonneg_left bound.1 (inv_pos.mpr hc).le
    have cancel : c⁻¹*(c*goldenDistanceScale n)=goldenDistanceScale n := by field_simp [hc.ne']
    rw [cancel] at paid
    simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤(worstShortestDistance n:ℝ) by positivity),
      abs_of_pos (goldenDistanceScale_pos n)] using paid
  exact upper.antisymm lower

/-- Upper: a real standard-subsystem program for every target.
Lower: a target at each exact large size defeating every such program.
The constants and threshold are independent of targets and programs. -/
theorem wavl_exact_size_optimal_distance_complexity :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      (∀ target,WAVL target → size target=n →
        ∃ ops ev,ValidNoRotationRun .nil ops target ev ∧
          (ops.length:ℝ)≤C*goldenDistanceScale n) ∧
      (∃ target,WAVL target ∧ size target=n ∧
        ∀ ops ev,ValidNoRotationRun .nil ops target ev →
          c*goldenDistanceScale n≤(ops.length:ℝ)) := by
  obtain ⟨c,hc,N,lower⟩ := exact_size_completion_power_run_lower
  refine ⟨c,8*weightedRankConstant^2,hc,by positivity [weightedRankConstant_pos],N,?_⟩
  intro n hn
  constructor
  · intro target valid sz
    obtain ⟨ops,ev,run,bound⟩ := Fibonacci.fibonacci_construction_power valid
    refine ⟨ops,ev,run,?_⟩
    simpa only [sz,goldenDistanceScale] using bound
  · exact lower n hn

end WAVLTree
