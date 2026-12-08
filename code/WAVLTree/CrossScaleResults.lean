import WAVLTree.ProfileTransportCollision
import WAVLTree.ParetoScaleTransport

namespace WAVLTree

/-- An entire positive tail and an arbitrary *fixed* negative prefix.
This is a candidate scale-independent summary, not the old complete
budget signature (which stores a rank-dependent number of coordinates). -/
def ShallowJointAgreement (K : Nat) (t u : Tree) : Prop :=
  size t = size u ∧ level t = level u ∧
  size (structuralBase t) = size (structuralBase u) ∧
  (∀ c, targetEnergyProfile t c 0 = targetEnergyProfile u c 0) ∧
  ∀ k, k ≤ K →
    targetDownProfile t 0 k = targetDownProfile u 0 k ∧
    targetUpProfile t 0 k = targetUpProfile u 0 k

def collisionSeed (K : Nat) : Tree := perfectAVL (K+1) none none
def collisionAS (K : Nat) : Tree := cloneAS (collisionSeed K)
def collisionSA (K : Nat) : Tree := cloneSA (collisionSeed K)

theorem collisionSeed_valid (K : Nat) :
    RankWAVL (collisionSeed K) ∧ level (collisionSeed K) = K+1 ∧
    size (collisionSeed K)+1 = 2^(K+1) ∧ baseEnergy (collisionSeed K) = shiftBudget (K+1) := by
  have av := perfectAVL_rank (K+1) none none
  refine ⟨rankAVL_wavl av, perfectAVL_level .., perfectAVL_size .., ?_⟩
  rw [baseEnergy, collisionSeed, structuralBase_no22 (rankAVL_no22 av)]
  exact perfectAVL_energy ..

theorem collision_family (K : Nat) :
    RankWAVL (collisionAS K) ∧ RankWAVL (collisionSA K) ∧
    ShallowJointAgreement K (collisionAS K) (collisionSA K) ∧
    size (collisionAS K)+1 = 2^(K+3) ∧ level (collisionAS K) = K+4 ∧
    targetEnergyProfile (collisionAS K) 0 (K+2) = 4 ∧
    targetEnergyProfile (collisionSA K) 0 (K+2) = 2 ∧
    baseEnergy (balancedClones (K+2) (collisionAS K)) =
      baseEnergy (balancedClones (K+2) (collisionSA K))+2 ∧
    recipeLength (collisionSA K) =
      recipeLength (collisionAS K)+shiftBudget (K+1) := by
  obtain ⟨ht, hh, nn, en⟩ := collisionSeed_valid K
  have hp : 0 < level (collisionSeed K) := by omega
  have avalid := balancedClone_valid (shiftedClone_valid ht hp)
  have svalid := shiftedClone_valid (balancedClone_valid ht)
    (by rw [(clone_slots_level _).2.2.1]; omega)
  have same := cloneAS_SA_metadata (collisionSeed K)
  have n0 := (clone_slots_level (collisionSeed K)).2.1
  have n1 := (clone_slots_level (shiftedClone (collisionSeed K))).1
  have h0 := (clone_slots_level (collisionSeed K)).2.2.2
  have h1 := (clone_slots_level (shiftedClone (collisionSeed K))).2.2.1
  have df := cloneAS_SA_first_difference ht hp
  have expose := clone_order_context_separates ht hp
  have ld := clone_order_length_difference ht hp
  rw [hh] at df expose
  rw [en] at ld
  refine ⟨avalid, svalid, ?_, ?_, ?_, ?_, ?_, ?_, ld⟩
  · refine ⟨same.1, same.2.1, same.2.2, cloneAS_SA_positive ht hp, ?_⟩
    intro k hk
    have j := cloneAS_SA_joint_prefix ht hp k (by omega)
    exact ⟨j.2, j.1⟩
  · change size (balancedClone (shiftedClone (collisionSeed K)))+1 = _
    calc
      _ = 2*(2*2^(K+1)) := by omega
      _ = _ := by rw [show K+3 = K+1+2 by omega, Nat.pow_add]; grind only
  · change level (balancedClone (shiftedClone (collisionSeed K))) = _; omega
  · simpa only [collisionAS, Nat.add_assoc, Nat.reduceAdd] using df.1
  · simpa only [collisionSA, Nat.add_assoc, Nat.reduceAdd] using df.2
  · simpa only [collisionAS, collisionSA, Nat.add_assoc, Nat.reduceAdd] using expose

/-- For every fixed cutoff there are genuine ordered WAVL targets which
agree on the candidate summary but have different actual recipe lengths. -/
theorem fixed_cut_signature_insufficient (K : Nat) :
    ∃ t u ops ev b costs states ops' ev' b' costs' states',
      WAVL t ∧ WAVL u ∧ ShallowJointAgreement K t u ∧
      size t+1 = 2^(K+3) ∧
      LeftLiftConstruction t ops ev b costs ∧
      OriginalSpaceWitness t ops ev b costs states ∧
      LeftLiftConstruction u ops' ev' b' costs' ∧
      OriginalSpaceWitness u ops' ev' b' costs' states' ∧
      ops'.length = ops.length+shiftBudget (K+1) := by
  obtain ⟨va, vb, same, nn, hh, _, _, _, ld⟩ := collision_family K
  obtain ⟨t, ops, ev, b, costs, states, sa, vt, hc, hw, la, _, _⟩ :=
    rank_tree_exact_program va
  obtain ⟨u, ops', ev', b', costs', states', sb, vu, hc', hw', lb, _, _⟩ :=
    rank_tree_exact_program vb
  have ap := sa.target_joint_profiles_eq
  have bp := sb.target_joint_profiles_eq
  refine ⟨t, u, ops, ev, b, costs, states, ops', ev', b', costs', states',
    vt, vu, ?_, ?_, hc, hw, hc', hw', ?_⟩
  · rcases same with ⟨sn, sh, sw, qp, du⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← sa.size_eq, ← sb.size_eq]; exact sn
    · rw [← sa.level_eq, ← sb.level_eq]; exact sh
    · rw [← sa.structuralBase_shape.size_eq, ← sb.structuralBase_shape.size_eq]; exact sw
    · intro c; rw [← ap.1, ← bp.1]; exact qp c
    · intro k hk
      rw [← ap.2.1, ← bp.2.1, ← ap.2.2, ← bp.2.2]
      exact du k hk
  · rw [← sa.size_eq]; exact nn
  · omega

/-- The missing coordinate is dynamically observable by a legal context,
at arbitrarily large scales. Re-keying connects both contexts to their
actual original programs and AVL bases. -/
theorem fixed_cut_context_actual_separation (K : Nat) :
    ∃ t u ops ev b costs states ops' ev' b' costs' states',
      WAVL t ∧ WAVL u ∧ size t = size u ∧ size t+1 = 2^(2*K+5) ∧
      LeftLiftConstruction t ops ev b costs ∧
      OriginalSpaceWitness t ops ev b costs states ∧
      LeftLiftConstruction u ops' ev' b' costs' ∧
      OriginalSpaceWitness u ops' ev' b' costs' states' ∧
      shiftEnergy b = shiftEnergy b'+2 ∧
      ops'.length = ops.length+2^(K+2)*shiftBudget (K+1) := by
  obtain ⟨va, vb, same, nn, hh, _, _, en, _⟩ := collision_family K
  obtain ⟨ht, hseed, nseed, eseed⟩ := collisionSeed_valid K
  have ld := clone_order_context_length_difference ht (by omega) (K+2)
  rw [eseed] at ld
  change recipeLength (balancedClones (K+2) (collisionSA K)) =
    recipeLength (balancedClones (K+2) (collisionAS K))+2^(K+2)*shiftBudget (K+1) at ld
  obtain ⟨t, ops, ev, b, costs, states, sa, vt, hc, hw, la, ea, _⟩ :=
    rank_tree_exact_program (balancedClones_valid va (K+2))
  obtain ⟨u, ops', ev', b', costs', states', sb, vu, hc', hw', lb, eb, _⟩ :=
    rank_tree_exact_program (balancedClones_valid vb (K+2))
  have na := (balancedClones_scaling (collisionAS K) (K+2)).1
  have nb := (balancedClones_scaling (collisionSA K) (K+2)).1
  rw [nn] at na
  refine ⟨t, u, ops, ev, b, costs, states, ops', ev', b', costs', states',
    vt, vu, ?_, ?_, hc, hw, hc', hw', ?_, ?_⟩
  · rw [← same.1, nn] at nb
    rw [← sa.size_eq, ← sb.size_eq]; omega
  · rw [← sa.size_eq, na, ← Nat.pow_add]
    congr 1; omega
  · rw [ea, eb]; exact en
  · omega

theorem collision_sizes_unbounded (m : Nat) :
    ∃ K, m < size (collisionAS K) := by
  have nn := (collision_family (m+1)).2.2.2.1
  have bound : m+1+3 < 2^(m+1+3) := Nat.lt_two_pow_self
  exact ⟨m+1, by omega⟩

theorem context_length_gap_linear (K : Nat) :
    2^(2*K+5) ≤ 8*(2^(K+2)*shiftBudget (K+1)) := by
  have p := shiftBudget_pow_lower K
  have scaled := Nat.mul_le_mul_left (8*2^(K+2)) p
  have identity : 8*2^(K+2)*2^K = 2^(2*K+5) := by
    change 2^3*2^(K+2)*2^K = _
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [identity] at scaled
  simpa only [Nat.mul_assoc] using scaled

end WAVLTree
