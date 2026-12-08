import WAVLTree.TargetHCounterexample
import WAVLTree.ParetoScaleTransport

namespace WAVLTree

set_option exponentiation.threshold 1024

/-- One old (2,2) exposure root turns the base energy into real Restore
work. Keys are copied only to make the target ordered. -/
def biasedLengthCore (m : Nat) : Tree := shiftedClone (targetBudgetStress m)

theorem biasedLengthCore_valid (m : Nat) : RankWAVL (biasedLengthCore m) :=
  shiftedClone_valid (targetBudgetStress_wavl m).1 (by rw [targetBudgetStress_level]; omega)

theorem biasedLengthCore_bounds (m : Nat) :
    level (biasedLengthCore m) = 740*m+3 ∧
    size (biasedLengthCore m)+1 ≤ 8*3^(234*m) ∧
    shiftBudget (742*m+1) ≤ 2^(229*m)*recipeLength (biasedLengthCore m) := by
  have metadata := clone_slots_level (targetBudgetStress m)
  have slots := targetBudgetStress_slots m
  have energy := targetBudgetStress_energy m
  have length := (clone_recipe_lengths (targetBudgetStress m)).2
  have lift := target_profile_lift_ge (targetBudgetStress_wavl m).1
  rw [targetEnergyProfile_base] at lift
  have exposed : baseEnergy (targetBudgetStress m) ≤ recipeLength (biasedLengthCore m) := by
    dsimp only [biasedLengthCore]; omega
  refine ⟨?_,?_,Nat.le_trans energy (Nat.mul_le_mul_left (2^(229*m)) exposed)⟩
  · dsimp only [biasedLengthCore]; rw [metadata.2.2.2, targetBudgetStress_level]
  · dsimp only [biasedLengthCore]; omega

/-- General exact-size padding by a legal (1,2) parent. The operation
length of the left core is preserved as a summand of the same recipe. -/
theorem pad_recipe_core {core : Tree} (ht : RankWAVL core) (hp : 2≤level core)
    (slots : Nat) (lo : 2^((level core-1)/2+1) ≤ slots-(size core+1))
    (hi : slots-(size core+1) ≤ 2^(level core-1)) :
    ∃ t, WAVL t ∧ size t+1 = slots ∧ recipeLength core ≤ recipeLength t := by
  have pos : 0<slots-(size core+1) := by
    have p := Nat.pow_pos (n := (level core-1)/2+1) (by decide : 0<2)
    omega
  obtain ⟨r, hr, ordered, height, count⟩ :=
    rankedSlots_interpolate (level core-1) (slots-(size core+1)) (by omega) lo hi
      (some 0) none (by intro a z ha hz; cases hz)
  let l := orderedCopy core none (some 0)
  have shape : RankShape core l := orderedCopy_shape ..
  let t := Tree.node 0 (level core) l r
  have rank : RankWAVL t := by
    apply RankWAVL.node (shape.rankWAVL ht) hr
    · exact Or.inl (by rw [← shape.level_eq])
    · exact Or.inr (by rw [height]; omega)
    · intro ln _
      have bad : level l = 0 := by rw [ln]; rfl
      rw [← shape.level_eq] at bad
      omega
  have order : Ordered none none t := ⟨by simp [keyWithin],
    orderedCopy_ordered core (by intro a z ha; cases ha), ordered⟩
  have no22 : ¬is22 t := by
    intro hc; have h := hc.1
    change level l+2 = level core+1 at h
    rw [← shape.level_eq] at h; omega
  refine ⟨t,⟨rank,order⟩,?_,?_⟩
  · have lc := shape.size_eq
    change size l+size r+1+1 = slots
    omega
  · rw [shape.recipeLength_eq]
    change recipeLength l ≤ recipeLength (.node 0 (level core) l r)
    rw [recipeLength_node, ite_eq_right no22]; omega

set_option maxRecDepth 4096 in
theorem biasedLength_exact_padding (m slots : Nat) (hm : 2≤m)
    (lo : 16*3^(234*m) ≤ slots) (hi : slots ≤ 16*3^(234*(m+1))) :
    ∃ t, WAVL t ∧ size t+1 = slots ∧
      shiftBudget (742*m+1) ≤ 2^(229*m)*recipeLength t := by
  obtain ⟨height, count, energy⟩ := biasedLengthCore_bounds m
  have p370 : 2^(370*m) ≤ 3^(234*m) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left (by decide : 2^370≤3^234) m
  have p371 : 3^(234*(m+1)) ≤ 2^(371*(m+1)) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left (by decide : 3^234≤2^371) (m+1)
  have lower : 2^((level (biasedLengthCore m)-1)/2+1) ≤
      slots-(size (biasedLengthCore m)+1) := by
    rw [height, show (740*m+3-1)/2+1 = 370*m+2 by omega,
      Nat.pow_add]
    simp only [Nat.reducePow]
    omega
  have upper : slots-(size (biasedLengthCore m)+1) ≤ 2^(level (biasedLengthCore m)-1) := by
    rw [height, show 740*m+3-1 = 740*m+2 by omega]
    have scaled := Nat.mul_le_mul_left 16 p371
    have pow : 16*2^(371*(m+1)) = 2^(371*(m+1)+4) := by
      calc
        _ = 2^(371*(m+1))*2^4 := Nat.mul_comm ..
        _ = _ := (Nat.pow_add ..).symm
    rw [pow] at scaled
    have mono := Nat.pow_le_pow_right (by decide : 0<2)
      (show 371*(m+1)+4 ≤ 740*m+2 by omega)
    omega
  obtain ⟨t, valid, sizeEq, length⟩ := pad_recipe_core (biasedLengthCore_valid m)
    (by rw [height]; omega) slots lower upper
  exact ⟨t,valid,sizeEq,Nat.le_trans energy (Nat.mul_le_mul_left (2^(229*m)) length)⟩

theorem geometric_size_band (a c slots : Nat) (ha : 2≤a) (hc : 0<c)
    (hs : c*a^2 ≤ slots) :
    ∃ m, 2≤m ∧ c*a^m ≤ slots ∧ slots ≤ c*a^(m+1) := by
  induction slots with
  | zero =>
      have p := Nat.pow_pos (n := 2) (by omega : 0<a)
      have pos := Nat.mul_pos hc p
      omega
  | succ slots ih =>
      by_cases prev : c*a^2 ≤ slots
      · obtain ⟨m, positive, low, high⟩ := ih prev
        by_cases fits : slots+1 ≤ c*a^(m+1)
        · exact ⟨m,positive,by omega,fits⟩
        · have p := Nat.mul_pos hc (Nat.pow_pos (n := m+1) (by omega : 0<a))
          have growth : c*a^(m+1)+1 ≤ c*a^((m+1)+1) := by
            rw [Nat.pow_succ a (m+1)]
            have scaled := Nat.mul_le_mul_left (c*a^(m+1)) ha
            have expr : c*(a^(m+1)*a) = (c*a^(m+1))*a := (Nat.mul_assoc ..).symm
            rw [expr]
            exact Nat.le_trans (by omega) scaled
          exact ⟨m+1,by omega,by omega,by omega⟩
      · have same : slots+1 = c*a^2 := by omega
        have step : c*a^2 ≤ c*a^3 := Nat.mul_le_mul_left c
          (Nat.pow_le_pow_right (by omega : 0<a) (by decide : 2≤3))
        exact ⟨2,by decide,by omega,by simpa only [Nat.reduceAdd, same] using step⟩

/-- A stronger lower certificate for every sufficiently large exact
target size, with the actual unchanged operation program. -/
theorem biased_length_lower_every_size (n : Nat) (hn : 16*3^468 ≤ n+1) :
    ∃ m t ops ev base costs states,
      2≤m ∧ 16*3^(234*m) ≤ n+1 ∧ n+1 ≤ 16*3^(234*(m+1)) ∧
      WAVL t ∧ size t = n ∧
      LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
      shiftBudget (742*m+1) ≤ 2^(229*m)*ops.length := by
  have start : 16*(3^234)^2 ≤ n+1 := by
    rw [← Nat.pow_mul]; exact hn
  obtain ⟨m, hm, lo, hi⟩ := geometric_size_band (3^234) 16 (n+1) (by decide) (by decide) start
  rw [← Nat.pow_mul] at lo hi
  obtain ⟨t, valid, count, lower⟩ := biasedLength_exact_padding m (n+1) hm lo hi
  obtain ⟨ops, ev, base, costs, states, hc, hw, len⟩ := wavl_exact_recipe_length valid
  exact ⟨m,t,ops,ev,base,costs,states,hm,lo,hi,valid,by omega,hc,hw,by rwa [len]⟩

set_option maxRecDepth 4096 in
theorem maxRecipeLength_biased_bounds (n : Nat) (hn : 16*3^468 ≤ n+1) :
    ∃ m maximum, 2≤m ∧ 16*3^(234*m) ≤ n+1 ∧ n+1 ≤ 16*3^(234*(m+1)) ∧
      MaxRecipeLength n maximum ∧
      shiftBudget (742*m+1) ≤ 2^(229*m)*maximum ∧
      ∀ d, n+1 ≤ 2^d → 10000^d*maximum^3 ≤ 2559*996004^d := by
  have large : 5184≤n := by
    have numeric : 5185≤16*3^468 := by decide
    omega
  obtain ⟨_, maximum, _, _, _, max, _, upper⟩ := maxRecipeLength_rational_bounds n large
  obtain ⟨m,t,ops,ev,base,costs,states,hm,lo,hi,valid,count,hc,_,lower⟩ :=
    biased_length_lower_every_size n hn
  rw [hc.exact_length] at lower
  have bound := max.2 t valid count
  exact ⟨m,maximum,hm,lo,hi,max,
    Nat.le_trans lower (Nat.mul_le_mul_left (2^(229*m)) bound),upper⟩

end WAVLTree

