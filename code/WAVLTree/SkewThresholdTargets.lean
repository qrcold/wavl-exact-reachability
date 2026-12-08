import WAVLTree.ProfileTransportCollision
import WAVLTree.ThresholdLength

namespace WAVLTree

/-- A target obtained by giving every terminal NIL of the old threshold
target b extra AVL levels. This changes the target, not its construction. -/
def paddedThreshold : Nat → Nat → Nat → Option Rat → Option Rat → Tree
  | k, 0, b, lo, hi => perfectAVL (2*k+b+1) lo hi
  | 0, _+1, b, lo, hi => perfectAVL (b+1) lo hi
  | k+1, j+1, b, lo, hi =>
      let key := freshAux lo hi
      .node key (2*(k+1)+b)
        (paddedThreshold k j b lo (some key))
        (paddedThreshold k (j+1) b (some key) hi)

theorem paddedThreshold_level (k j b : Nat) (lo hi : Option Rat) :
    level (paddedThreshold k j b lo hi) = 2*k+b+1 := by
  cases j with
  | zero => rw [paddedThreshold, perfectAVL_level]
  | succ j =>
      cases k with
      | zero => rw [paddedThreshold, perfectAVL_level]; omega
      | succ k => rfl

theorem paddedThreshold_rank (k j b : Nat) (lo hi : Option Rat) :
    RankWAVL (paddedThreshold k j b lo hi) := by
  induction k generalizing j lo hi with
  | zero => cases j <;> exact rankAVL_wavl (perfectAVL_rank ..)
  | succ k ih =>
      cases j with
      | zero => exact rankAVL_wavl (perfectAVL_rank ..)
      | succ j =>
          apply RankWAVL.node (ih j _ _) (ih (j+1) _ _)
          · exact Or.inr (by rw [paddedThreshold_level]; omega)
          · exact Or.inr (by rw [paddedThreshold_level]; omega)
          · intro hn
            have hh := paddedThreshold_level k j b lo (some (freshAux lo hi))
            rw [hn] at hh; simp only [level] at hh; omega

theorem paddedThreshold_ordered (k j b : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (paddedThreshold k j b lo hi) := by
  induction k generalizing j lo hi with
  | zero => cases j <;> exact perfectAVL_ordered _ hv
  | succ k ih =>
      cases j with
      | zero => exact perfectAVL_ordered _ hv
      | succ j =>
          have hk := freshAux_within hv
          refine ⟨hk, ih j ?_, ih (j+1) ?_⟩
          · intro a z ha hz; cases hz; exact hk.1 a ha
          · intro a z ha hz; cases ha; exact hk.2 z hz

theorem paddedThreshold_slots (k j b : Nat) (lo hi : Option Rat) :
    size (paddedThreshold k j b lo hi)+1 = 2^b*thresholdSlots k j := by
  induction k generalizing j lo hi with
  | zero =>
      cases j <;> rw [paddedThreshold, perfectAVL_size]
      all_goals simp [thresholdSlots, Nat.pow_succ, Nat.mul_comm]
  | succ k ih =>
      cases j with
      | zero =>
          rw [paddedThreshold, perfectAVL_size, thresholdSlots]
          have p : 2^(2*(k+1)+b+1) = 2^b*(2*4^(k+1)) := by
            rw [show 2*(k+1)+b+1 = b+1+(k+1)*2 by omega, Nat.pow_add,
              Nat.pow_mul, Nat.pow_two, Nat.pow_succ]
            rw [← Nat.mul_pow]
            ac_rfl
          exact p
      | succ j =>
          have a := ih j lo (some (freshAux lo hi))
          have z := ih (j+1) (some (freshAux lo hi)) hi
          simp only [paddedThreshold, size, thresholdSlots]; grind only

theorem paddedThreshold_base_shape (k j b : Nat) (lo hi : Option Rat) :
    RankShape (structuralBase (paddedThreshold k j b lo hi))
      (raisedThresholdBase k j b) := by
  induction k generalizing j lo hi with
  | zero =>
      cases j <;> simp only [paddedThreshold, raisedThresholdBase]
      all_goals rw [structuralBase_no22 (rankAVL_no22 (perfectAVL_rank ..))]
      all_goals simpa only [Nat.mul_zero, Nat.zero_add] using perfectAVL_shape ..
  | succ k ih =>
      cases j with
      | zero =>
          rw [paddedThreshold, structuralBase_no22 (rankAVL_no22 (perfectAVL_rank ..))]
          exact perfectAVL_shape ..
      | succ j =>
          have hc : is22 (paddedThreshold (k+1) (j+1) b lo hi) := by
            change level (paddedThreshold k j b lo _) + 2 = _ ∧
              level (paddedThreshold k (j+1) b _ hi) + 2 = _
            rw [paddedThreshold_level, paddedThreshold_level]; constructor <;> omega
          change RankShape (.node _ _ (if is22 (paddedThreshold (k+1) (j+1) b lo hi)
            then _ else _) _) (raisedThresholdBase (k+1) (j+1) b)
          rw [ite_eq_left hc]
          have a := ((ih j lo (some (freshAux lo hi))).lift_shape
            freshAux freshAux none none none none).trans
              (raisedThresholdBase_lift_shape k j b freshAux none none)
          exact .node a (ih (j+1) (some (freshAux lo hi)) hi)

theorem raisedThresholdBase_truncate_shape (k j c : Nat) :
    RankShape (truncate (raisedThresholdBase k j (c+1))) (raisedThresholdBase k j c) := by
  induction k generalizing j c with
  | zero =>
      cases j <;> simp only [raisedThresholdBase, Nat.mul_zero, Nat.zero_add,
        perfectAVL_truncate] <;> exact .refl _
  | succ k ih =>
      cases j with
      | zero =>
          simp only [raisedThresholdBase]
          rw [show 2*(k+1)+(c+1)+1 = (2*(k+1)+c+1)+1 by omega,
            perfectAVL_truncate]
          exact .refl _
      | succ j =>
          simp only [raisedThresholdBase]
          rw [truncate_node_pos (by omega)]
          have e : 2*(k+1)+(c+1)-1 = 2*(k+1)+c := by omega
          rw [e]
          exact .node (ih j (c+1)) (ih (j+1) c)

theorem raisedThresholdBase_cut_shape (k j c d : Nat) :
    RankShape (cut d (raisedThresholdBase k j (c+d))) (raisedThresholdBase k j c) := by
  induction d generalizing c with
  | zero => simp only [Nat.add_zero, cut]; exact .refl _
  | succ d ih =>
      have s := (ih (c+1)).truncate_shape
      rw [show c+1+d = c+(d+1) by omega] at s
      exact s.trans (raisedThresholdBase_truncate_shape k j c)

theorem paddedThreshold_profile (k j b d : Nat) (lo hi : Option Rat) (hd : d ≤ b) :
    targetEnergyProfile (paddedThreshold k j b lo hi) 0 d = thresholdEnergy k j (b-d) := by
  have shape := (paddedThreshold_base_shape k j b lo hi).cut_shape d
  have cutshape := raisedThresholdBase_cut_shape k j (b-d) d
  rw [show b-d+d = b by omega] at cutshape
  have en := (shape.trans cutshape).shiftEnergy_eq
  simp only [targetEnergyProfile, raisedView_zero, cutEnergyProfile]
  exact en.trans (raisedThresholdBase_energy k j (b-d))

/-- A real (1,1) target context. Each right descent consumes one more
threshold credit. All child levels are equal. -/
def skewThreshold : Nat → Nat → Nat → Nat → Option Rat → Option Rat → Tree
  | 0, k, j, b, lo, hi => paddedThreshold k j b lo hi
  | r+1, k, j, b, lo, hi =>
      let key := freshAux lo hi
      .node key (2*k+b+1+r)
        (skewThreshold r k j b lo (some key))
        (skewThreshold r k (j+1) b (some key) hi)

theorem skewThreshold_level (r k j b : Nat) (lo hi : Option Rat) :
    level (skewThreshold r k j b lo hi) = 2*k+b+1+r := by
  cases r with
  | zero => exact paddedThreshold_level ..
  | succ r => rfl

theorem skewThreshold_rank (r k j b : Nat) (lo hi : Option Rat) :
    RankWAVL (skewThreshold r k j b lo hi) := by
  induction r generalizing j lo hi with
  | zero => exact paddedThreshold_rank ..
  | succ r ih =>
      apply RankWAVL.node (ih j _ _) (ih (j+1) _ _)
      · exact Or.inl (by rw [skewThreshold_level])
      · exact Or.inl (by rw [skewThreshold_level])
      · intro hn
        have hh := skewThreshold_level r k j b lo (some (freshAux lo hi))
        rw [hn] at hh; simp only [level] at hh; omega

theorem skewThreshold_ordered (r k j b : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (skewThreshold r k j b lo hi) := by
  induction r generalizing j lo hi with
  | zero => exact paddedThreshold_ordered k j b hv
  | succ r ih =>
      have hk := freshAux_within hv
      refine ⟨hk, ih j ?_, ih (j+1) ?_⟩
      · intro a z ha hz; cases hz; exact hk.1 a ha
      · intro a z ha hz; cases ha; exact hk.2 z hz

theorem skewThreshold_profile_step (r k j b d : Nat) (lo hi : Option Rat) (hd : d ≤ b) :
    targetEnergyProfile (skewThreshold (r+1) k j b lo hi) 0 d =
      targetEnergyProfile (skewThreshold r k j b lo (some (freshAux lo hi))) 0 d +
      targetEnergyProfile (skewThreshold r k (j+1) b (some (freshAux lo hi)) hi) 0 d +
      targetEnergyProfile (skewThreshold r k j b lo (some (freshAux lo hi))) 0 (d+1) := by
  have e := congrFun (congrFun (targetEnergyProfile_node
    (skewThreshold_rank (r+1) k j b lo hi)) 0) d
  change targetEnergyProfile (skewThreshold (r+1) k j b lo hi) 0 d = _ at e
  rw [skewThreshold_level, skewThreshold_level] at e
  simp only [joinTargetEnergyProfile, Nat.add_zero] at e
  have z : ¬2*k+b+1+r+1 ≤ d := by omega
  have leaf : ¬2*k+b+1+r+1 = d+1 := by omega
  have no22 : ¬2*k+b+1+r+2 = 2*k+b+1+r+1 := by omega
  simpa only [ite_eq_right z, ite_eq_right leaf, ite_eq_right no22, and_self,
    ite_true] using e

end WAVLTree
