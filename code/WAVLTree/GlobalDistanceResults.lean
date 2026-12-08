import WAVLTree.OptimalDistanceBounds
import WAVLTree.ExactSizeRankLower

namespace WAVLTree

theorem worstShortestDistance_attained {n : Nat} (large : 64 ≤ n) :
    ∃ target, WAVL target ∧ size target=n ∧ shortestDistance target=worstShortestDistance n := by
  obtain ⟨target,valid,sz,lower⟩ := exact_size_shortest_rankToken_lower n large
  have nonempty : (distanceSpectrum n).Nonempty := ⟨shortestDistance target,target,valid,sz,rfl⟩
  exact Nat.sSup_mem nonempty (distanceSpectrum_bounded n)

theorem worstShortestDistance_logarithmic_lower (n : Nat) (large : 64 ≤ n) :
    (n+1).log2*(n+1) ≤ 16*worstShortestDistance n := by
  obtain ⟨target,valid,sz,lower⟩ := exact_size_shortest_rankToken_lower n large
  have maximal := shortestDistance_le_worst valid
  rw [sz] at maximal
  omega

/-- The maximum is over minima of ALL legal runs in the unchanged
    no-rotation standard-update relation, not over the original recipe. -/
theorem global_shortest_distance_bounds (n : Nat) (large : 64 ≤ n) :
    (n+1).log2*(n+1) ≤ 16*worstShortestDistance n ∧
      worstShortestDistance n ≤ n^2 :=
  ⟨worstShortestDistance_logarithmic_lower n large,worstShortestDistance_quadratic n⟩

theorem no_uniform_linear_shortest_bound (factor : Nat) :
    ∃ target, WAVL target ∧ factor*size target < shortestDistance target := by
  let h := 2*factor+2
  refine ⟨rankTokenTarget h,rankTokenTarget_wavl h,?_⟩
  have slots := rankTokenFamily_slots h none none
  have lower := rankTokenTarget_shortest_lower h
  have positive : 0 < 2^h := Nat.pow_pos (by decide)
  change size (rankTokenTarget h)+1=2^(h+1) at slots
  rw [Nat.pow_succ] at slots
  dsimp only [h] at lower
  nlinarith

end WAVLTree
