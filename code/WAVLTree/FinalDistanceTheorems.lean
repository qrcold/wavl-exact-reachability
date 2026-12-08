import WAVLTree.LinearRestoration
import WAVLTree.SpaceToDistance
import WAVLTree.CompletionPowerLower
import WAVLTree.GlobalDistanceResults

namespace WAVLTree

theorem actual_linear_restore_bound : LinearRestoreConstructionBound :=
  fun _ valid => Pruning.linear_restore_construction valid

theorem global_shortest_ternary_upper (n : Nat) :
    (worstShortestDistance n:ℝ)≤90*(n+1:ℝ)^spaceDistanceExponent :=
  worstShortestDistance_space_power actual_linear_restore_bound n

theorem global_shortest_completion_lower :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      c*(n+1:ℝ)^completionPowerExponent≤(worstShortestDistance n:ℝ) := by
  obtain ⟨c,hc,N,lower⟩ := exact_size_shortest_completion_power_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨target,valid,sz,large⟩ := lower n hn
  have maximal := shortestDistance_le_worst valid
  rw [sz] at maximal
  have cast : (shortestDistance target:ℝ)≤worstShortestDistance n := by exact_mod_cast maximal
  exact large.trans cast

theorem global_shortest_power_interval :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      c*(n+1:ℝ)^completionPowerExponent≤(worstShortestDistance n:ℝ) ∧
      (worstShortestDistance n:ℝ)≤90*(n+1:ℝ)^spaceDistanceExponent := by
  obtain ⟨c,hc,N,lower⟩ := global_shortest_completion_lower
  exact ⟨c,hc,N,fun n hn => ⟨lower n hn,global_shortest_ternary_upper n⟩⟩

end WAVLTree
