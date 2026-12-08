import WAVLTree

namespace WAVLTree.Audit

theorem original_same_run_length_and_peak {target : Tree} (valid : WAVL target) :
    ∃ ops ev base costs states,
      LeftLiftConstruction target ops ev base costs ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      ops.length = recipeLength target ∧ peakSize .nil states ≤ 3 * size target * size target := by
  obtain ⟨ops, ev, base, costs, states, recipe, space, length⟩ := wavl_exact_recipe_length valid
  refine ⟨ops, ev, base, costs, states, recipe, space, length, ?_⟩
  rw [space.peak_eq]
  by_cases small : size target = 0
  · have bound := expanded_predecessor_size_by_original_nil valid.1 space.provenance
    simpa [small] using bound
  · exact expanded_predecessor_quadratic_by_original_nil valid.1 space.provenance (by omega)

theorem fibonacci_peak_exists {target : Tree} (valid : WAVL target) :
    ∃ ops ev states, RunStates .nil ops target ev states ∧
      (peakSize .nil states : ℝ) ≤
        2 * weightedRankConstant * (size target + 1 : ℝ)^completionPowerExponent := by
  let base := Fibonacci.fibBase none none target
  have interval : ValidInterval none none := by
    intro a b h
    cases h
  have baseAVL : AVL base :=
    ⟨Fibonacci.fibBase_rank valid.1 none none,
      Fibonacci.fibBase_ordered valid.2 interval⟩
  obtain ⟨inserted, prefixEvents, _, prefixRun, _⟩ := avl_reachable baseAVL
  obtain ⟨rest, suffixEvents, restore, scope, _⟩ :=
    Fibonacci.fibonacci_restore valid.1 valid.2 interval
  obtain ⟨prefixStates, p⟩ := prefixRun.toStates
  obtain ⟨suffixStates, s⟩ := restore.toValid.toStates
  have initialPeak : peakSize .nil prefixStates ≤ size base := by
    apply p.insert_only_peak_le_finish
    intro op member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact ⟨key, rfl⟩
  have suffixPeak : peakSize base suffixStates ≤ size base :=
    s.peak_le_start_of_opsFrom scope
  have combined := p.append s
  have peak : peakSize .nil (prefixStates ++ suffixStates) ≤ size base := by
    rw [p.peak_append s]
    exact max_le initialPeak suffixPeak
  have peakReal : (peakSize .nil (prefixStates ++ suffixStates) : ℝ) ≤ size base :=
    by exact_mod_cast peak
  have baseBound := Fibonacci.fibBase_size valid.1 none none
  have mass := weightedRankMass_level_bound valid.1
  have density := weightedRank_ratio_density valid.1
  have constant := weightedRankConstant_pos
  have paid := mul_le_mul_of_nonneg_left density
    (show 0 ≤ weightedRankConstant * (size target + 1 : ℝ) by positivity)
  have power : (size target + 1 : ℝ) *
      (size target + 1 : ℝ)^(completionPowerExponent - 1) =
        (size target + 1 : ℝ)^completionPowerExponent := by
    calc
      _ = (size target + 1 : ℝ)^(1 : ℝ) *
          (size target + 1 : ℝ)^(completionPowerExponent - 1) := by rw [Real.rpow_one]
      _ = (size target + 1 : ℝ)^(1 + (completionPowerExponent - 1)) := by
        rw [Real.rpow_add (by positivity : 0 < (size target + 1 : ℝ))]
      _ = _ := by congr 1; ring
  have result := mass.trans paid
  rw [mul_assoc, power] at result
  refine ⟨_, _, _, combined, ?_⟩
  change (size base : ℝ) ≤ _ at baseBound
  linarith only [peakReal, baseBound, result]

#print axioms fibonacci_peak_exists
#print axioms original_same_run_length_and_peak

end WAVLTree.Audit
