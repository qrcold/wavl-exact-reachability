import WAVLTree.TargetPruning

namespace WAVLTree

/-- A small legal target at each level, used only to fill inactive branches.
This does not define a new update program. -/
def ballotFill : Nat → Option Rat → Option Rat → Tree
  | 0,_,_ => .nil
  | 1,lo,hi => .node (freshAux lo hi) 0 .nil .nil
  | 2,lo,hi =>
      let key := freshAux lo hi
      .node key 1 (ballotFill 1 lo (some key)) .nil
  | h+3,lo,hi =>
      let key := freshAux lo hi
      .node key (h+2) (ballotFill (h+1) lo (some key))
        (ballotFill (h+1) (some key) hi)

theorem ballotFill_level (h : Nat) (lo hi : Option Rat) :
    level (ballotFill h lo hi)=h := by
  cases h with
  | zero => rfl
  | succ h => cases h with
    | zero => rfl
    | succ h => cases h <;> rfl

theorem ballotFill_rank (h : Nat) (lo hi : Option Rat) :
    RankWAVL (ballotFill h lo hi) := by
  induction h using Nat.strong_induction_on generalizing lo hi with
  | h h ih =>
      cases h with
      | zero => exact .nil
      | succ h => cases h with
        | zero => exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by intros; rfl)
        | succ h => cases h with
          | zero =>
              exact .node (ih 1 (by omega) _ _) .nil (Or.inl rfl) (Or.inr rfl)
                (by intro hn; have hh := ballotFill_level 1 lo (some (freshAux lo hi));
                    rw [hn] at hh; contradiction)
          | succ h =>
              apply RankWAVL.node (ih (h+1) (by omega) _ _) (ih (h+1) (by omega) _ _)
              · exact Or.inr (by rw [ballotFill_level])
              · exact Or.inr (by rw [ballotFill_level])
              · intro hn
                have hh := ballotFill_level (h+1) lo (some (freshAux lo hi))
                rw [hn] at hh; simp only [level] at hh; omega

theorem ballotFill_ordered (h : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (ballotFill h lo hi) := by
  induction h using Nat.strong_induction_on generalizing lo hi with
  | h h ih =>
      have hk := freshAux_within hv
      have vl : ValidInterval lo (some (freshAux lo hi)) := by
        intro a b ha hb; cases hb; exact hk.1 a ha
      have vr : ValidInterval (some (freshAux lo hi)) hi := by
        intro a b ha hb; cases ha; exact hk.2 b hb
      cases h with
      | zero => trivial
      | succ h => cases h with
        | zero => exact ⟨hk,trivial,trivial⟩
        | succ h => cases h with
          | zero => exact ⟨hk,ih 1 (by omega) vl,trivial⟩
          | succ h => exact ⟨hk,ih (h+1) (by omega) vl,ih (h+1) (by omega) vr⟩

/-- An active left edge earns one credit, an active right edge spends eight.
An unaffordable right edge is filled at its required level. -/
def ballotTarget : Nat → Nat → Nat → Option Rat → Option Rat → Tree
  | h,0,_,lo,hi => ballotFill h lo hi
  | 0,_+1,_,_,_ => .nil
  | h+1,d+1,b,lo,hi =>
      let key := freshAux lo hi
      .node key h (ballotTarget h d (b+1) lo (some key))
        (if 8≤b then ballotTarget h d (b-8) (some key) hi
         else ballotFill h (some key) hi)

theorem ballotTarget_level (h d b : Nat) (lo hi : Option Rat) :
    level (ballotTarget h d b lo hi)=h := by
  cases d with
  | zero => simpa only [ballotTarget] using ballotFill_level h lo hi
  | succ d => cases h <;> rfl

theorem ballotTarget_rank (h d b : Nat) (lo hi : Option Rat) :
    RankWAVL (ballotTarget h d b lo hi) := by
  induction d generalizing h b lo hi with
  | zero => simpa only [ballotTarget] using ballotFill_rank h lo hi
  | succ d ih =>
      cases h with
      | zero => exact .nil
      | succ h =>
          have left := ih h (b+1) lo (some (freshAux lo hi))
          have right : RankWAVL (if 8≤b then
              ballotTarget h d (b-8) (some (freshAux lo hi)) hi
              else ballotFill h (some (freshAux lo hi)) hi) := by
            split
            · exact ih _ _ _ _
            · exact ballotFill_rank _ _ _
          have rl : level (if 8≤b then
              ballotTarget h d (b-8) (some (freshAux lo hi)) hi
              else ballotFill h (some (freshAux lo hi)) hi)=h := by
            split <;> simp only [ballotTarget_level,ballotFill_level]
          apply RankWAVL.node left right
          · exact Or.inl (by rw [ballotTarget_level])
          · exact Or.inl (by rw [rl])
          · intro ln rn
            have hh := ballotTarget_level h d (b+1) lo (some (freshAux lo hi))
            rw [ln] at hh
            simpa only [level] using hh.symm

theorem ballotTarget_ordered (h d b : Nat) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (ballotTarget h d b lo hi) := by
  induction d generalizing h b lo hi with
  | zero => simpa only [ballotTarget] using ballotFill_ordered h hv
  | succ d ih =>
      cases h with
      | zero => trivial
      | succ h =>
          have hk := freshAux_within hv
          have vl : ValidInterval lo (some (freshAux lo hi)) := by
            intro a z ha hz; cases hz; exact hk.1 a ha
          have vr : ValidInterval (some (freshAux lo hi)) hi := by
            intro a z ha hz; cases ha; exact hk.2 z hz
          refine ⟨hk,ih _ _ vl,?_⟩
          split
          · exact ih _ _ vr
          · exact ballotFill_ordered _ vr

def ballotCore (k : Nat) : Tree := ballotTarget (35*k) (27*k) 0 none none

theorem ballotCore_wavl (k : Nat) : WAVL (ballotCore k) :=
  ⟨ballotTarget_rank ..,ballotTarget_ordered _ _ _ (by intro a b ha; cases ha)⟩

theorem ballotCore_level (k : Nat) : level (ballotCore k)=35*k := ballotTarget_level ..

/-- The outer genuine (2,2) target invokes the OLD Restore on its left base. -/
def ballotStress (k : Nat) : Tree :=
  let key := freshAux none none
  .node key (35*k+1) (ballotTarget (35*k) (27*k) 0 none (some key))
    (ballotFill (35*k) (some key) none)

theorem ballotStress_root22 (k : Nat) : is22 (ballotStress k) := by
  simp [ballotStress,is22,ballotTarget_level,ballotFill_level,Nat.add_assoc]

theorem ballotStress_wavl (k : Nat) (hk : 0<k) : WAVL (ballotStress k) := by
  constructor
  · apply RankWAVL.node (ballotTarget_rank ..) (ballotFill_rank ..)
    · exact Or.inr (by rw [ballotTarget_level])
    · exact Or.inr (by rw [ballotFill_level])
    · intro hn
      have h := ballotTarget_level (35*k) (27*k) 0 none (some (freshAux none none))
      rw [hn] at h; simp only [level] at h; omega
  · have hv : ValidInterval none none := by intro a b ha; cases ha
    have f := freshAux_within hv
    refine ⟨f,ballotTarget_ordered _ _ _ ?_,ballotFill_ordered _ ?_⟩
    · intro a b ha; cases ha
    · intro a b ha hb; cases hb

end WAVLTree
