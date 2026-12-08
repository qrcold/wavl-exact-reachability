import WAVLTree.CriticalBallotTarget

namespace WAVLTree
noncomputable section

/-- A family of INPUT targets: the old ballot target is used unchanged
once the early window ends, with the global lower credit barrier shifted.
The WAVL reachability algorithm and all its operations remain untouched. -/
def lateWindowTarget : Nat→Nat→Nat→ℝ→ℝ→Option Rat→Option Rat→Tree
  | h,0,d,b,A,lo,hi => criticalBallotTarget h d (b+A) lo hi
  | 0,_+1,_,_,_,_,_ => .nil
  | h+1,e+1,d,b,A,lo,hi =>
    let key := freshAux lo hi
    .node key h (lateWindowTarget h e d (b+criticalTheta) A lo (some key))
      (if 1-criticalTheta≤b then lateWindowTarget h e d (b-(1-criticalTheta)) A (some key) hi
       else ballotFill h (some key) hi)

theorem lateWindowTarget_level (h e d : Nat) (b A : ℝ) (lo hi : Option Rat) :
    level (lateWindowTarget h e d b A lo hi)=h := by
  cases e with
  | zero => simpa only [lateWindowTarget] using criticalBallotTarget_level h d (b+A) lo hi
  | succ e => cases h <;> rfl

theorem lateWindowTarget_rank (h e d : Nat) (b A : ℝ) (lo hi : Option Rat) :
    RankWAVL (lateWindowTarget h e d b A lo hi) := by
  induction e generalizing h b lo hi with
  | zero => simpa only [lateWindowTarget] using criticalBallotTarget_rank h d (b+A) lo hi
  | succ e ih =>
    cases h with
    | zero => exact .nil
    | succ h =>
      have left := ih h (b+criticalTheta) lo (some (freshAux lo hi))
      have right : RankWAVL (if 1-criticalTheta≤b then
          lateWindowTarget h e d (b-(1-criticalTheta)) A (some (freshAux lo hi)) hi
          else ballotFill h (some (freshAux lo hi)) hi) := by
        split
        · exact ih _ _ _ _
        · exact ballotFill_rank _ _ _
      have levelRight : level (if 1-criticalTheta≤b then
          lateWindowTarget h e d (b-(1-criticalTheta)) A (some (freshAux lo hi)) hi
          else ballotFill h (some (freshAux lo hi)) hi)=h := by
        split <;> simp only [lateWindowTarget_level,ballotFill_level]
      apply RankWAVL.node left right
      · exact Or.inl (by rw [lateWindowTarget_level])
      · exact Or.inl (by rw [levelRight])
      · intro ln rn
        have hh := lateWindowTarget_level h e d (b+criticalTheta) A lo (some (freshAux lo hi))
        rw [ln] at hh
        simpa only [level] using hh.symm

theorem lateWindowTarget_ordered (h e d : Nat) (b A : ℝ) {lo hi : Option Rat}
    (hv : ValidInterval lo hi) : Ordered lo hi (lateWindowTarget h e d b A lo hi) := by
  induction e generalizing h b lo hi with
  | zero => simpa only [lateWindowTarget] using criticalBallotTarget_ordered h d (b+A) hv
  | succ e ih =>
    cases h with
    | zero => trivial
    | succ h =>
      have hk := freshAux_within hv
      have vl : ValidInterval lo (some (freshAux lo hi)) := by
        intro a z ha hz
        cases hz
        exact hk.1 a ha
      have vr : ValidInterval (some (freshAux lo hi)) hi := by
        intro a z ha hz
        cases ha
        exact hk.2 z hz
      refine ⟨hk,ih _ _ vl,?_⟩
      split
      · exact ih _ _ vr
      · exact ballotFill_ordered _ vr

theorem lateWindowTarget_no_late (h e : Nat) (b A : ℝ) (lo hi : Option Rat) :
    lateWindowTarget h e 0 b A lo hi=criticalBallotTarget h e b lo hi := by
  induction e generalizing h b lo hi with
  | zero => simp only [lateWindowTarget,criticalBallotTarget]
  | succ e ih =>
    cases h with
    | zero => rfl
    | succ h => simp only [lateWindowTarget,criticalBallotTarget,ih]

def lateWindowStress (H e d : Nat) (A : ℝ) : Tree :=
  let key := freshAux none none
  .node key (H+1) (lateWindowTarget H e d 0 A none (some key)) (ballotFill H (some key) none)

theorem lateWindowStress_level (H e d : Nat) (A : ℝ) : level (lateWindowStress H e d A)=H+2 := rfl

theorem lateWindowStress_root22 (H e d : Nat) (A : ℝ) : is22 (lateWindowStress H e d A) := by
  simp [lateWindowStress,is22,lateWindowTarget_level,ballotFill_level,Nat.add_assoc]

theorem lateWindowStress_wavl (H e d : Nat) (A : ℝ) (Hp : 0<H) : WAVL (lateWindowStress H e d A) := by
  constructor
  · apply RankWAVL.node (lateWindowTarget_rank ..) (ballotFill_rank ..)
    · exact Or.inr (by rw [lateWindowTarget_level])
    · exact Or.inr (by rw [ballotFill_level])
    · intro nilLeft
      have h := lateWindowTarget_level H e d 0 A none (some (freshAux none none))
      rw [nilLeft] at h
      simp only [level] at h
      omega
  · have hv : ValidInterval none none := by intro a b ha; cases ha
    have hk := freshAux_within hv
    refine ⟨hk,lateWindowTarget_ordered _ _ _ _ _ ?_,ballotFill_ordered _ ?_⟩
    · intro a b ha
      cases ha
    · intro a b ha hb
      cases hb

end
end WAVLTree
