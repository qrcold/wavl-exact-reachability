import WAVLTree.CriticalLengthUpper

namespace WAVLTree
noncomputable section

/-- A single critical-prefix target, not a parameter search. Left earns
theta; right spends 1-theta. Unaffordable branches use the old legal filler. -/
def criticalBallotTarget : Nat → Nat → ℝ → Option Rat → Option Rat → Tree
  | h,0,_,lo,hi => ballotFill h lo hi
  | 0,_+1,_,_,_ => .nil
  | h+1,d+1,b,lo,hi =>
      let key := freshAux lo hi
      .node key h (criticalBallotTarget h d (b+criticalTheta) lo (some key))
        (if 1-criticalTheta≤b then criticalBallotTarget h d (b-(1-criticalTheta)) (some key) hi
         else ballotFill h (some key) hi)

theorem criticalBallotTarget_level (h d : Nat) (b : ℝ) (lo hi : Option Rat) :
    level (criticalBallotTarget h d b lo hi)=h := by
  cases d with
  | zero => simpa only [criticalBallotTarget] using ballotFill_level h lo hi
  | succ d => cases h <;> rfl

theorem criticalBallotTarget_rank (h d : Nat) (b : ℝ) (lo hi : Option Rat) :
    RankWAVL (criticalBallotTarget h d b lo hi) := by
  induction d generalizing h b lo hi with
  | zero => simpa only [criticalBallotTarget] using ballotFill_rank h lo hi
  | succ d ih =>
      cases h with
      | zero => exact .nil
      | succ h =>
          have left := ih h (b+criticalTheta) lo (some (freshAux lo hi))
          have right : RankWAVL (if 1-criticalTheta≤b then
              criticalBallotTarget h d (b-(1-criticalTheta)) (some (freshAux lo hi)) hi
              else ballotFill h (some (freshAux lo hi)) hi) := by
            split
            · exact ih _ _ _ _
            · exact ballotFill_rank _ _ _
          have rl : level (if 1-criticalTheta≤b then
              criticalBallotTarget h d (b-(1-criticalTheta)) (some (freshAux lo hi)) hi
              else ballotFill h (some (freshAux lo hi)) hi)=h := by
            split <;> simp only [criticalBallotTarget_level,ballotFill_level]
          apply RankWAVL.node left right
          · exact Or.inl (by rw [criticalBallotTarget_level])
          · exact Or.inl (by rw [rl])
          · intro ln rn
            have hh := criticalBallotTarget_level h d (b+criticalTheta) lo (some (freshAux lo hi))
            rw [ln] at hh
            simpa only [level] using hh.symm

theorem criticalBallotTarget_ordered (h d : Nat) (b : ℝ) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (criticalBallotTarget h d b lo hi) := by
  induction d generalizing h b lo hi with
  | zero => simpa only [criticalBallotTarget] using ballotFill_ordered h hv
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

def criticalEndpointFraction : ℝ := (1-criticalTheta)*criticalTilt/(1+criticalTilt)
def criticalEndpoint (d : Nat) : Nat := ⌊criticalEndpointFraction*d⌋₊
def criticalRightCount (d : Nat) : Nat := ⌊criticalTheta*d⌋₊
def criticalBallotLevel (d : Nat) : Nat := d+criticalEndpoint d

theorem criticalEndpointFraction_bounds : 0<criticalEndpointFraction ∧ criticalEndpointFraction<1-criticalTheta := by
  have th := criticalTheta_bounds
  have sp := criticalTilt_pos
  have op : 0<1-criticalTheta := by linarith
  unfold criticalEndpointFraction
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0<1+criticalTilt)).mpr
    nlinarith

def criticalBallotStress (d : Nat) : Tree :=
  let key := freshAux none none
  .node key (criticalBallotLevel d+1)
    (criticalBallotTarget (criticalBallotLevel d) d 0 none (some key))
    (ballotFill (criticalBallotLevel d) (some key) none)

theorem criticalBallotStress_root22 (d : Nat) : is22 (criticalBallotStress d) := by
  simp [criticalBallotStress,is22,criticalBallotTarget_level,ballotFill_level,Nat.add_assoc]

theorem criticalBallotStress_wavl (d : Nat) (hd : 0<d) : WAVL (criticalBallotStress d) := by
  constructor
  · apply RankWAVL.node (criticalBallotTarget_rank ..) (ballotFill_rank ..)
    · exact Or.inr (by rw [criticalBallotTarget_level])
    · exact Or.inr (by rw [ballotFill_level])
    · intro hn
      have h := criticalBallotTarget_level (criticalBallotLevel d) d 0 none (some (freshAux none none))
      rw [hn] at h
      simp only [level,criticalBallotLevel] at h
      omega
  · have hv : ValidInterval none none := by intro a b ha; cases ha
    have hk := freshAux_within hv
    refine ⟨hk,criticalBallotTarget_ordered _ _ _ ?_,ballotFill_ordered _ ?_⟩
    · intro a b ha; cases ha
    · intro a b ha hb; cases hb

theorem criticalBallotStress_level (d : Nat) : level (criticalBallotStress d)=criticalBallotLevel d+2 := rfl

end
end WAVLTree
