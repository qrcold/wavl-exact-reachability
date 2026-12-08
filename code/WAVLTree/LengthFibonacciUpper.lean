import WAVLTree.LengthBaseEnergy

namespace WAVLTree

def fibRank : Nat → Nat
  | 0 => 1
  | 1 => 2
  | h + 2 => fibRank (h + 1) + fibRank h

theorem fibRank_step (h : Nat) : fibRank h ≤ fibRank (h + 1) := by
  cases h with
  | zero => decide
  | succ h => rw [fibRank]; omega

theorem fibRank_mono {h k : Nat} (hh : h ≤ k) : fibRank h ≤ fibRank k := by
  induction hh with
  | refl => exact Nat.le_refl _
  | step hh ih => exact Nat.le_trans ih (fibRank_step _)

theorem fibRank_lift_allowance (h : Nat) : 5 * fibRank (h + 1) ≤ 2 * fibRank (h + 3) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => decide
      | succ h =>
          cases h with
          | zero => decide
          | succ h =>
              have a := ih h (by omega)
              have b := ih (h + 1) (by omega)
              simp only [Nat.add_assoc, Nat.reduceAdd] at a b ⊢
              have e : fibRank (h + 5) = fibRank (h + 4) + fibRank (h + 3) := rfl
              have f : fibRank (h + 3) = fibRank (h + 2) + fibRank (h + 1) := rfl
              omega

def energyEnvelope (t : Tree) : Nat := 2 * shiftEnergy t + shiftEnergy (truncate t)

theorem energyEnvelope_node {key : Rat} {rank : Nat} {l r : Tree}
    (el : edge (rank + 1) l) (er : edge (rank + 1) r) (hh : 2 ≤ rank) :
    energyEnvelope (.node key rank l r) = energyEnvelope l + energyEnvelope r +
      if level l = rank ∧ level r = rank then energyEnvelope (truncate l) else 0 := by
  unfold energyEnvelope
  rw [shiftEnergy_node_pos (by omega), shiftEnergy_truncate_node el er hh]
  split <;> omega

theorem energyEnvelope_lift {t : Tree} (ht : RankAVL t) (hn : t ≠ .nil) :
    2 * energyEnvelope (lift freshAux none none t) ≤ 5 * energyEnvelope t := by
  have he := (shiftEnergy_lift_bounds ht freshAux none none).2 hn
  unfold energyEnvelope
  rw [truncate_lift_any]
  omega

def cut : Nat → Tree → Tree
  | 0, t => t
  | k + 1, t => truncate (cut k t)

theorem cut_rankAVL (k : Nat) {t : Tree} (ht : RankAVL t) : RankAVL (cut k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact rankAVL_truncate_valid ih

theorem cut_level (k : Nat) (t : Tree) : level (cut k t) = level t - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cut, truncate_level, ih]; omega

theorem cut_node (k rank : Nat) (key : Rat) (l r : Tree) (hh : k ≤ rank) :
    cut k (.node key rank l r) = .node key (rank - k) (cut k l) (cut k r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cut, ih (by omega), truncate_node_pos (by omega)]
      simp only [cut]
      have he : rank - k - 1 = rank - (k + 1) := by omega
      rw [he]

theorem cut_lift (k : Nat) (t : Tree) :
    cut (k + 1) (lift freshAux none none t) = cut k t := by
  induction k with
  | zero => exact truncate_lift_any ..
  | succ k ih => rw [cut, ih]; rfl

theorem baseEnergy_cut_envelope {t : Tree} (ht : RankWAVL t) (k : Nat) :
    energyEnvelope (cut k (structuralBase t)) ≤
      2 * (size t + 1) * fibRank (level t - k) := by
  induction ht generalizing k with
  | nil =>
      have z : cut k (structuralBase .nil) = .nil := by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut, ih]; rfl
      simp [z, energyEnvelope, shiftEnergy_nil, truncate, level]
  | @node key rank l r hl hr el er guard il ir =>
      change _ ≤ 2 * (size (.node key rank l r) + 1) * fibRank (rank + 1 - k)
      have valid := cut_rankAVL k (structuralBase_rankAVL (RankWAVL.node (k := key) hl hr el er guard))
      have lev : level (cut k (structuralBase (.node key rank l r))) = rank + 1 - k := by
        rw [cut_level, structuralBase_level]; rfl
      have ns : 2 ≤ size (.node key rank l r) + 1 := by simp only [size]; omega
      by_cases small : rank + 1 - k ≤ 2
      · have es := shiftEnergy_small valid
        have et := shiftEnergy_small (rankAVL_truncate_valid valid)
        unfold energyEnvelope
        by_cases hh0 : rank + 1 - k = 0
        · have ee := es.1 (by omega)
          have ez := et.1 (by rw [truncate_level, lev, hh0])
          rw [ee, ez]; omega
        · by_cases hh1 : rank + 1 - k = 1
          · have ee := es.2.1 (by omega)
            have ez := et.1 (by rw [truncate_level, lev, hh1])
            simp only [level, hh1, fibRank] at *
            omega
          · have hh2 : rank + 1 - k = 2 := by omega
            have ee := es.2.2 (by omega)
            have ez := et.2.1 (by rw [truncate_level, lev, hh2])
            simp only [level, hh2, fibRank] at *
            omega
      · have kp : k ≤ rank := by omega
        have pos : 2 ≤ rank - k := by omega
        have ll : level l ≤ rank := by unfold edge at el; omega
        have rr : level r ≤ rank := by unfold edge at er; omega
        by_cases hc : is22 (.node key rank l r)
        · have dl := hc.1
          have dr := hc.2
          simp only [structuralBase, ite_eq_left hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank - k + 1) (cut k (lift freshAux none none (structuralBase l))) := by
            unfold edge; rw [cut_level, lift_level, structuralBase_level]; left; omega
          have cer : edge (rank - k + 1) (cut k (structuralBase r)) := by
            unfold edge; rw [cut_level, structuralBase_level]; right; omega
          rw [energyEnvelope_node cel cer pos]
          have nc : ¬ (level (cut k (lift freshAux none none (structuralBase l))) = rank - k ∧
              level (cut k (structuralBase r)) = rank - k) := by
            rw [cut_level, cut_level, lift_level, structuralBase_level, structuralBase_level]
            omega
          rw [ite_eq_right nc, Nat.add_zero]
          cases k with
          | zero =>
              have ihl := il 0
              have ihr := ir 0
              have ln : structuralBase l ≠ .nil := by
                intro hh; have hh' := structuralBase_level l; rw [hh] at hh';
                have ng : level l = 0 := by simpa [level] using hh'.symm
                have rg : rank = 1 := by omega
                have lg := level_zero_nil ng
                have rnil := level_zero_nil (show level r = 0 by omega)
                have gg := guard lg rnil
                omega
              have hg := energyEnvelope_lift (structuralBase_rankAVL hl) ln
              have levl : level l + 2 = rank + 1 := dl
              have levr : level r = level l := by omega
              have fb := fibRank_lift_allowance (level l - 1)
              have lp : 1 ≤ level l := by
                by_cases hz : level l = 0
                · have ln' := level_zero_nil hz; subst l
                  simp only [structuralBase] at ln; contradiction
                · omega
              have hn : level l - 1 + 1 = level l := by omega
              have hn' : level l - 1 + 3 = rank + 1 := by omega
              rw [hn, hn'] at fb
              have gm := Nat.mul_le_mul_left (2 * (size l + 1)) fb
              have rm := Nat.mul_le_mul_left (2 * (size r + 1))
                (fibRank_mono (show level r ≤ rank + 1 by omega))
              simp only [cut, Nat.sub_zero, size] at ihl ihr ⊢
              grind
          | succ k =>
              rw [cut_lift]
              have ihl := il k
              have ihr := ir (k + 1)
              have fl := fibRank_mono (show level l - k ≤ rank + 1 - (k + 1) by omega)
              have fr := fibRank_mono (show level r - (k + 1) ≤ rank + 1 - (k + 1) by omega)
              have ml := Nat.mul_le_mul_left (2 * (size l + 1)) fl
              have mr := Nat.mul_le_mul_left (2 * (size r + 1)) fr
              simp only [size] at *
              grind
        · simp only [structuralBase, ite_eq_right hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank - k + 1) (cut k (structuralBase l)) := by
            unfold edge at el ⊢; rw [cut_level, structuralBase_level]; omega
          have cer : edge (rank - k + 1) (cut k (structuralBase r)) := by
            unfold edge at er ⊢; rw [cut_level, structuralBase_level]; omega
          rw [energyEnvelope_node cel cer pos]
          have ihl := il k
          have ihr := ir k
          by_cases hb : level (cut k (structuralBase l)) = rank - k ∧
              level (cut k (structuralBase r)) = rank - k
          · rw [ite_eq_left hb]
            have hll : level l = rank := by
              have hh := hb.1; rw [cut_level, structuralBase_level] at hh
              unfold edge at el; omega
            have hrr : level r = rank := by
              have hh := hb.2; rw [cut_level, structuralBase_level] at hh
              unfold edge at er; omega
            have ihlt := il (k + 1)
            change energyEnvelope (cut k (structuralBase l)) + energyEnvelope (cut k (structuralBase r)) +
              energyEnvelope (cut (k + 1) (structuralBase l)) ≤ _
            have fe : fibRank (rank + 1 - k) = fibRank (rank - k) + fibRank (rank - (k + 1)) := by
              have re : rank + 1 - k = (rank - (k + 1)) + 2 := by omega
              rw [re, fibRank]
              have re' : rank - (k + 1) + 1 = rank - k := by omega
              rw [re']
            have fm := fibRank_mono (show rank - k ≤ rank + 1 - k by omega)
            have mr := Nat.mul_le_mul_left (2 * (size r + 1)) fm
            rw [hll] at ihl ihlt
            rw [hrr] at ihr
            have lb : energyEnvelope (cut k (structuralBase l)) +
                energyEnvelope (cut (k + 1) (structuralBase l)) ≤
                2 * (size l + 1) * fibRank (rank + 1 - k) := by
              rw [fe, Nat.mul_add]
              exact Nat.add_le_add ihl ihlt
            have rb := Nat.le_trans ihr mr
            calc
              _ = (energyEnvelope (cut k (structuralBase l)) +
                energyEnvelope (cut (k + 1) (structuralBase l))) +
                energyEnvelope (cut k (structuralBase r)) := by omega
              _ ≤ 2 * (size l + 1) * fibRank (rank + 1 - k) +
                2 * (size r + 1) * fibRank (rank + 1 - k) := Nat.add_le_add lb rb
              _ = _ := by simp only [size]; grind only
          · rw [ite_eq_right hb, Nat.add_zero]
            have fl := fibRank_mono (show level l - k ≤ rank + 1 - k by omega)
            have fr := fibRank_mono (show level r - k ≤ rank + 1 - k by omega)
            have ml := Nat.mul_le_mul_left (2 * (size l + 1)) fl
            have mr := Nat.mul_le_mul_left (2 * (size r + 1)) fr
            simp only [size] at *
            grind

theorem baseEnergy_fibRank_bound {t : Tree} (ht : RankWAVL t) :
    baseEnergy t ≤ (size t + 1) * fibRank (level t) := by
  have h := baseEnergy_cut_envelope ht 0
  simp only [cut, Nat.sub_zero, energyEnvelope, baseEnergy, Nat.mul_assoc] at h ⊢
  omega

theorem recipeLength_fibRank_bound {t : Tree} (ht : RankWAVL t) :
    recipeLength t ≤ size t + 4 * (size t + 1) * fibRank (level t) := by
  have he := recipeLength_baseEnergy_bound ht
  have hf := baseEnergy_fibRank_bound ht
  grind

end WAVLTree
