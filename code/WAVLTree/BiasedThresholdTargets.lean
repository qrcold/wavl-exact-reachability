import WAVLTree.TargetHLengthBridge

namespace WAVLTree

private theorem reverse_shape {t u : Tree} (h : RankShape t u) : RankShape u t := by
  induction h with
  | nil => exact .nil
  | node _ _ il ir => exact .node il ir

/-- A (2,2) context whose right subtree consumes two threshold credits.
Every child still has exactly the required rank; this is a target family. -/
def biasedThreshold : Nat → Nat → Nat → Option Rat → Option Rat → Tree
  | 0, k, j, lo, hi => thresholdTree k j lo hi
  | r+1, k, j, lo, hi =>
      let key := freshAux lo hi
      .node key (2*(k+r+1))
        (biasedThreshold r k j lo (some key))
        (biasedThreshold r k (j+2) (some key) hi)

theorem biasedThreshold_level (r k j : Nat) (lo hi : Option Rat) :
    level (biasedThreshold r k j lo hi) = 2*(k+r)+1 := by
  cases r with
  | zero => simpa only [biasedThreshold, Nat.add_zero] using thresholdTree_level k j lo hi
  | succ r => simp only [biasedThreshold, level]; omega

theorem biasedThreshold_rank (r k j : Nat) (lo hi : Option Rat) :
    RankWAVL (biasedThreshold r k j lo hi) := by
  induction r generalizing j lo hi with
  | zero => exact thresholdTree_rank ..
  | succ r ih =>
      apply RankWAVL.node (ih j _ _) (ih (j+2) _ _)
      · exact Or.inr (by rw [biasedThreshold_level]; omega)
      · exact Or.inr (by rw [biasedThreshold_level]; omega)
      · intro hn
        have hh := biasedThreshold_level r k j lo (some (freshAux lo hi))
        rw [hn] at hh; simp only [level] at hh; omega

theorem biasedThreshold_ordered (r k j : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (biasedThreshold r k j lo hi) := by
  induction r generalizing j lo hi with
  | zero => exact thresholdTree_ordered k j hv
  | succ r ih =>
      have hk := freshAux_within hv
      refine ⟨hk, ih j ?_, ih (j+2) ?_⟩
      · intro a z ha hz; cases hz; exact hk.1 a ha
      · intro a z ha hz; cases ha; exact hk.2 z hz

theorem biasedThreshold_profile_step (r k j c : Nat) (lo hi : Option Rat) :
    targetEnergyProfile (biasedThreshold (r+1) k j lo hi) c 0 =
      targetEnergyProfile (biasedThreshold r k j lo (some (freshAux lo hi))) (c+1) 0 +
      targetEnergyProfile (biasedThreshold r k (j+2) (some (freshAux lo hi)) hi) c 0 := by
  have e := congrFun (congrFun (targetEnergyProfile_node
    (biasedThreshold_rank (r+1) k j lo hi)) c) 0
  change targetEnergyProfile (biasedThreshold (r+1) k j lo hi) c 0 = _ at e
  rw [biasedThreshold_level, biasedThreshold_level] at e
  have root22 : 2*(k+r)+1+2 = 2*(k+r+1)+1 := by omega
  have z : ¬2*(k+r+1)+c+1 ≤ 0 := by omega
  have leaf : ¬2*(k+r+1)+c+1 = 0+1 := by omega
  simpa only [joinTargetEnergyProfile, ite_eq_right z, ite_eq_right leaf,
    root22, and_self, ite_true] using e

theorem threshold_positive_profile (k j c : Nat) (lo hi : Option Rat) :
    targetEnergyProfile (thresholdTree k j lo hi) c 0 = thresholdEnergy k j c := by
  have s := (threshold_structural_base_shape k j lo hi).raised_shape c
  have view : ∀ c d, RankShape (raisedView c (raisedThresholdBase k j d))
      (raisedThresholdBase k j (d+c)) := by
    intro c; induction c with
    | zero => intro d; rw [raisedView_zero, Nat.add_zero]; exact .refl _
    | succ c ih =>
        intro d
        have a := raisedView_lift_shape (raisedThresholdBase k j d) c freshAux none none
        have z := (raisedThresholdBase_lift_shape k j d freshAux none none).raised_shape c
        have total := (reverse_shape a).trans (z.trans (ih (d+1)))
        simpa only [show d+1+c = d+(c+1) by omega] using total
  have all := s.trans (by simpa only [Nat.zero_add] using view c 0)
  simp only [targetEnergyProfile, cutEnergyProfile, cut]
  exact all.shiftEnergy_eq.trans (raisedThresholdBase_energy k j c)

end WAVLTree
