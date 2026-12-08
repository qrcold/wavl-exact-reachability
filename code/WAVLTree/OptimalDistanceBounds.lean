import WAVLTree.OrientedRestoration
import WAVLTree.RankTokenLower
import WAVLTree.RankedSizeInterpolation
import Mathlib.Order.Lattice.Nat

namespace WAVLTree

theorem shortestDistance_quadratic {target : Tree} (valid : WAVL target) :
    shortestDistance target ≤ (size target)^2 := by
  obtain ⟨ops,ev,run,exactLength,upper⟩ := Oriented.quadratic_actual_construction valid
  exact (shortestDistance_le_run valid run).trans upper

theorem shortestDistance_structural_interval {target : Tree} (valid : WAVL target) :
    size target + 2*rankTokenPotential target ≤ shortestDistance target ∧
      shortestDistance target ≤ (size target)^2 :=
  ⟨shortestDistance_rankToken_lower valid, shortestDistance_quadratic valid⟩

def distanceSpectrum (n : Nat) : Set Nat :=
  {d | ∃ target, WAVL target ∧ size target=n ∧ shortestDistance target=d}

noncomputable def worstShortestDistance (n : Nat) : Nat := sSup (distanceSpectrum n)

theorem distanceSpectrum_bounded (n : Nat) : BddAbove (distanceSpectrum n) := by
  refine ⟨n^2,?_⟩
  rintro d ⟨target,valid,sz,rfl⟩
  simpa [sz] using shortestDistance_quadratic valid

theorem shortestDistance_le_worst {target : Tree} (valid : WAVL target) :
    shortestDistance target ≤ worstShortestDistance (size target) := by
  exact le_csSup (distanceSpectrum_bounded _) ⟨target,valid,rfl,rfl⟩

theorem worstShortestDistance_quadratic (n : Nat) : worstShortestDistance n ≤ n^2 := by
  unfold worstShortestDistance
  apply csSup_le'
  rintro d ⟨target,valid,sz,rfl⟩
  simpa [sz] using shortestDistance_quadratic valid

end WAVLTree
