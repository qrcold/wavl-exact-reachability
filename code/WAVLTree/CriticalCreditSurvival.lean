import WAVLTree.CriticalSurvivalSqrt

namespace WAVLTree
noncomputable section
open Filter Topology

/-- A forced initial left prefix is a genuine accepted word prefix. -/
theorem criticalSurvival_forced_left (n k : Nat) (b : ℝ) (bp : 0≤b) :
    (1-criticalTheta)^k*criticalSurvival n (b+(k:ℝ)*criticalTheta)≤criticalSurvival (n+k) b := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have previous := ih (b+criticalTheta) (by linarith)
    have paid := mul_le_mul_of_nonneg_left previous qp.le
    have leftOnly : (1-criticalTheta)*criticalSurvival (n+k) (b+criticalTheta)≤
        criticalSurvival (n+k+1) b := by
      rw [criticalSurvival_succ]
      by_cases allowed : 1-criticalTheta≤b
      · rw [ite_eq_left allowed]
        have positive := criticalSurvival_nonnegative (n+k) (b-(1-criticalTheta)) (by linarith)
        nlinarith
      · rw [ite_eq_right allowed,add_zero]
    have credit : b+((k+1:Nat):ℝ)*criticalTheta=(b+criticalTheta)+(k:ℝ)*criticalTheta := by push_cast; ring
    rw [credit,pow_succ]
    have total := paid.trans leftOnly
    simpa only [Nat.add_assoc] using (show (1-criticalTheta)^k*(1-criticalTheta)*
      criticalSurvival n ((b+criticalTheta)+(k:ℝ)*criticalTheta)≤criticalSurvival (n+k+1) b by nlinarith only [total])

theorem criticalSurvival_credit_comparison (n k : Nat) (b : ℝ) (bp : 0≤b)
    (credit : b≤(k:ℝ)*criticalTheta) :
    (1-criticalTheta)^k*criticalSurvival n b≤criticalSurvival (n+k) 0 := by
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  have monotone := criticalSurvival_credit_monotone n b ((k:ℝ)*criticalTheta) bp credit
  have forced := criticalSurvival_forced_left n k 0 (by norm_num)
  simp only [zero_add] at forced
  exact (mul_le_mul_of_nonneg_left monotone (pow_pos qp k).le).trans forced

theorem criticalSurvival_all_credits_tendsto_zero (b : ℝ) (bp : 0≤b) :
    Tendsto (fun n : Nat => criticalSurvival n b) atTop (𝓝 0) := by
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have qp : 0<1-criticalTheta := by linarith [criticalTheta_bounds.2]
  obtain ⟨k,hk⟩ := exists_nat_ge (b/criticalTheta)
  have credit : b≤(k:ℝ)*criticalTheta := (div_le_iff₀ tp).mp hk
  apply Metric.tendsto_atTop.2
  intro epsilon ep
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 criticalSurvival_tendsto_zero
    (epsilon*(1-criticalTheta)^k) (mul_pos ep (pow_pos qp k))
  refine ⟨N,?_⟩
  intro n hn
  have small := hN (n+k) (by omega)
  have zeroPos := criticalSurvival_nonnegative (n+k) 0 (by norm_num)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg zeroPos] at small
  have bound := criticalSurvival_credit_comparison n k b bp credit
  have positive := criticalSurvival_nonnegative n b bp
  rw [Real.dist_eq,sub_zero,abs_of_nonneg positive]
  have p : 0<(1-criticalTheta)^k := pow_pos qp k
  nlinarith only [small,bound,p]

end
end WAVLTree
