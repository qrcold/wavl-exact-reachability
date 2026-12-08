import WAVLTree.CertificateSharpUpper

namespace WAVLTree
noncomputable section

/-- A bound on the length of the unchanged left-lift construction. -/
def QuadraticRecipeBound : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ t : Tree, WAVL t →
    (recipeLength t : ℝ)≤c*(size t+1 : ℝ)^2

/-- The budget is the target size, not the size of its AVL predecessor. -/
def QuadraticTargetEnergyBound : Prop :=
  ∃ c : ℝ, 0<c ∧ ∀ t : Tree, RankWAVL t →
    (baseEnergy t : ℝ)≤c*(size t+1 : ℝ)^2

theorem target_energy_to_quadratic_recipe {c : ℝ}
    (bound : ∀ t : Tree, RankWAVL t → (baseEnergy t : ℝ)≤c*(size t+1 : ℝ)^2) :
    ∀ t : Tree, WAVL t → (recipeLength t : ℝ)≤(1+4*c)*(size t+1 : ℝ)^2 := by
  intro t ht
  have estimate : (recipeLength t : ℝ)≤(size t : ℝ)+4*(baseEnergy t : ℝ) := by
    exact_mod_cast recipeLength_baseEnergy_bound ht.1
  have energy := bound t ht.1
  have sizePositive : (0 : ℝ)≤size t := by positivity
  nlinarith

theorem target_energy_le_shifted_recipe {t : Tree} (ht : RankWAVL t) :
    baseEnergy t≤recipeLength (shiftedClone t) := by
  have energy := target_profile_lift_ge ht
  rw [targetEnergyProfile_base] at energy
  have length := (clone_recipe_lengths t).2
  omega

/-- Re-keying preserves the exact original recipe; the new target has twice
the number of NIL slots, and its restore suffix exposes the source energy. -/
theorem quadratic_recipe_to_target_energy {c : ℝ} (positive : 0<c)
    (bound : ∀ t : Tree, WAVL t → (recipeLength t : ℝ)≤c*(size t+1 : ℝ)^2) :
    ∀ t : Tree, RankWAVL t → (baseEnergy t : ℝ)≤(4*c)*(size t+1 : ℝ)^2 := by
  intro t ht
  by_cases empty : t=.nil
  · subst t
    simp only [baseEnergy, structuralBase, shiftEnergy_nil, size, Nat.cast_zero]
    positivity
  · have hp : 0<level t := by
      by_contra failure
      have zero : level t=0 := by omega
      exact empty (level_zero_nil zero)
    have valid := shiftedClone_valid ht hp
    obtain ⟨u, ops, ev, b, costs, states, shape, hu, hc, hw, length, energy, sizeBase⟩ :=
      rank_tree_exact_program valid
    have ub := bound u hu
    rw [←shape.recipeLength_eq,←shape.size_eq] at ub
    have cost : (baseEnergy t : ℝ)≤recipeLength (shiftedClone t) := by
      exact_mod_cast target_energy_le_shifted_recipe ht
    have slots : (size (shiftedClone t)+1 : ℝ)=2*(size t+1 : ℝ) := by
      exact_mod_cast (clone_slots_level t).2.1
    rw [slots] at ub
    nlinarith

theorem quadratic_recipe_iff_target_energy : QuadraticRecipeBound ↔ QuadraticTargetEnergyBound := by
  constructor
  · rintro ⟨c,positive,bound⟩
    exact ⟨4*c,by positivity,quadratic_recipe_to_target_energy positive bound⟩
  · rintro ⟨c,positive,bound⟩
    exact ⟨1+4*c,by positivity,target_energy_to_quadratic_recipe bound⟩

/-- Every witness from the original construction has the same quadratic
question. Arbitrary legal programs with redundant operations are excluded. -/
theorem quadratic_recipe_iff_construction : QuadraticRecipeBound ↔
    ∃ c : ℝ, 0<c ∧ ∀ (t : Tree) (ops : List Operation) (ev : List Event)
      (b : Tree) (costs : List Nat), WAVL t → LeftLiftConstruction t ops ev b costs →
        (ops.length : ℝ)≤c*(size t+1 : ℝ)^2 := by
  constructor
  · rintro ⟨c,positive,bound⟩
    refine ⟨c,positive,?_⟩
    intro t ops ev b costs ht hc
    rw [hc.exact_length]
    exact bound t ht
  · rintro ⟨c,positive,bound⟩
    refine ⟨c,positive,?_⟩
    intro t ht
    obtain ⟨ops,ev,b,costs,states,hc,hw,length⟩ := wavl_exact_recipe_length ht
    have estimate := bound t ops ev b costs ht hc
    rwa [length] at estimate

end
end WAVLTree
