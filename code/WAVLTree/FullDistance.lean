import WAVLTree.FullEmbedding
import Mathlib.Order.Lattice.Nat

namespace WAVLTree.Full

private theorem length_exists {t} (valid : WAVL t) : ∃ n : Nat,∃ ops,Run .nil ops t ∧ ops.length=n := by
  obtain ⟨ops,run⟩:=full_reachable valid
  exact ⟨ops.length,ops,run,rfl⟩

/-- Minimum over all complete bottom-up standard programs, with both
binary-node replacement choices and unsuccessful no-op calls included. -/
noncomputable def distance (t : Tree) : Nat := by
  classical
  exact if valid : WAVL t then Nat.find (length_exists valid) else 0

theorem distance_attained {t} (valid : WAVL t) : ∃ ops,Run .nil ops t ∧ ops.length=distance t := by
  classical
  simpa only [distance,dite_eq_left valid] using Nat.find_spec (length_exists valid)

theorem distance_le_run {t ops} (valid : WAVL t) (run : Run .nil ops t) : distance t≤ops.length := by
  classical
  simp only [distance,dite_eq_left valid]
  exact Nat.find_min' (length_exists valid) ⟨ops,run,rfl⟩

theorem distance_le_restricted {t} (valid : WAVL t) : distance t≤shortestDistance t := by
  obtain ⟨ops,ev,run,count⟩:=shortestDistance_attained valid
  rw [←count]
  exact distance_le_run valid (embed_run run)

theorem distance_fibonacci_upper {t} (valid : WAVL t) :
    (distance t:ℝ)≤(8*weightedRankConstant^2)*(size t+1:ℝ)^completionPowerExponent := by
  have low : (distance t:ℝ)≤shortestDistance t := by exact_mod_cast distance_le_restricted valid
  exact low.trans (Fibonacci.shortestDistance_fibonacci_upper valid)

theorem distance_capacity_lower {t} (valid : WAVL t) :
    2*avlCompletionPotential t≤distance t+size t := by
  obtain ⟨ops,run,count⟩:=distance_attained valid
  rw [←count]
  exact run.length_add_size_lower

def spectrum (n : Nat) : Set Nat := {d | ∃ t,WAVL t ∧ size t=n ∧ distance t=d}
noncomputable def worstDistance (n : Nat) : Nat := sSup (spectrum n)

theorem spectrum_bounded (n : Nat) : BddAbove (spectrum n) := by
  refine ⟨n^2,?_⟩
  rintro d ⟨t,valid,count,rfl⟩
  have h:=(distance_le_restricted valid).trans (shortestDistance_quadratic valid)
  simpa only [count] using h

theorem distance_le_worst {t} (valid : WAVL t) : distance t≤worstDistance (size t) :=
  le_csSup (spectrum_bounded _) ⟨t,valid,rfl,rfl⟩

theorem worstDistance_fibonacci_upper (n : Nat) :
    (worstDistance n:ℝ)≤(8*weightedRankConstant^2)*goldenDistanceScale n := by
  by_cases inhabited : (spectrum n).Nonempty
  · obtain ⟨t,valid,count,equal⟩:=Nat.sSup_mem inhabited (spectrum_bounded n)
    have h:=distance_fibonacci_upper valid
    rw [count,equal] at h
    exact h
  · have empty : spectrum n=∅:=Set.not_nonempty_iff_eq_empty.mp inhabited
    have zero : worstDistance n=0:=by simp [worstDistance,empty]
    rw [zero,Nat.cast_zero]
    exact mul_nonneg (by positivity) (goldenDistanceScale_pos n).le

end WAVLTree.Full
