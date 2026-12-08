import WAVLTree.CriticalExactPadding

namespace WAVLTree
noncomputable section
open Filter Topology

/-- The critical lower index covers every sufficiently large exact target
size. The threshold may depend on the smaller exponent and its constant. -/
theorem critical_exact_size_power_lower {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧ C*(n+1:ℝ)^g<(recipeLength t:ℝ) := by
  have factorPos : 0<C*(64:ℝ)^g := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) g)
  obtain ⟨D,hD⟩ := (eventually_atTop.1
    (criticalBallotStress_envelope_lower hg hgc (C*(64:ℝ)^g) factorPos))
  let start := max D 64
  refine ⟨criticalPaddingBudget start,?_⟩
  intro n hn
  have startLo : criticalPaddingBudget start≤n+1 := by omega
  obtain ⟨d,ds,lo,hi⟩ := increasing_budget_band criticalPaddingBudget criticalPaddingBudget_pos
    (fun d => (criticalPaddingBudget_growth d).1) start (n+1) startLo
  have d64 : 64≤d := le_trans (Nat.le_max_right D 64) ds
  have dD : D≤d := le_trans (Nat.le_max_left D 64) ds
  obtain ⟨t,valid,sizeEq,retained⟩ := critical_exact_padding d (n+1) d64 lo hi
  have lengthLower := hD d dD
  have growth := (criticalPaddingBudget_growth d).2
  have env := criticalPaddingBudget_envelope d
  have band : (n+1:ℝ)≤64*criticalSizeEnvelope d := by
    have bn : n+1≤4*criticalPaddingBudget d := by omega
    have br : (n+1:ℝ)≤(4*criticalPaddingBudget d:Nat) := by exact_mod_cast bn
    exact br.trans (by exact_mod_cast env)
  have raised := Real.rpow_le_rpow (by positivity : (0:ℝ)≤n+1) band hg
  rw [Real.mul_rpow (by norm_num) (criticalSizeEnvelope_pos d).le] at raised
  have comparison := mul_le_mul_of_nonneg_left raised hC.le
  have retainedR : (recipeLength (criticalBallotStress d):ℝ)≤recipeLength t := by exact_mod_cast retained
  refine ⟨t,valid,by omega,?_⟩
  nlinarith

/-- Exact-size lower statements include genuine unchanged insert/delete
programs and the original legal-run, lifecycle, and peak witness. -/
theorem critical_exact_size_actual_lower {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧
        LeftLiftConstruction t ops ev base costs ∧
        OriginalSpaceWitness t ops ev base costs states ∧
        C*(n+1:ℝ)^g<(ops.length:ℝ) := by
  obtain ⟨N,hN⟩ := critical_exact_size_power_lower hg hgc C hC
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨t,valid,sizeEq,large⟩ := hN n hn
  obtain ⟨ops,ev,base,costs,states,hc,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨t,ops,ev,base,costs,states,valid,sizeEq,hc,hw,by rwa [he]⟩

/-- A precise closure of the polynomial index, without claiming a
pure-power Theta bound at the critical endpoint. -/
theorem critical_polynomial_index :
    (∃ K : ℝ, 0<K ∧ ∀ t : Tree, RankWAVL t →
      (recipeLength t:ℝ)≤K*(size t+1:ℝ)^criticalPolynomialExponent) ∧
    (∀ g : ℝ, 0≤g → g<criticalPolynomialExponent →
      ∀ C : ℝ, 0<C → ∃ N : Nat, ∀ n : Nat, N≤n →
        ∃ t, WAVL t ∧ size t=n ∧ C*(n+1:ℝ)^g<(recipeLength t:ℝ)) := by
  constructor
  · refine ⟨(criticalWalkConstant+2)*criticalDyadicBase,?_,?_⟩
    · have cp := criticalWalkConstant_properties.1
      have bp : 0<criticalDyadicBase := by
        have rp := criticalReplayRoot_pos
        unfold criticalDyadicBase
        positivity
      positivity
    · intro t ht
      exact recipeLength_critical_real_upper ht
  · intro g hg hgc C hC
    exact critical_exact_size_power_lower hg hgc C hC

end
end WAVLTree
