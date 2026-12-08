import WAVLTree.StrictReplayWordMass

namespace WAVLTree
noncomputable section
attribute [local instance] Classical.propDecidable

theorem centeredWordFrom_cons_increment (p b : ℝ) (bit : Bool) (w : List Bool) (bp : 0≤b) :
    centeredWordFrom p b (bit::w) ↔centeredWordFrom p (b+if bit then p-1 else p) w := by
  cases bit with
  | false => simpa only [Bool.false_eq_true,ite_false] using centeredWordFrom_false p b w bp
  | true =>
    simp only [ite_true]
    rw [centeredWordFrom_true p b w bp]
    have same : b+(p-1)=b-(1-p) := by ring
    rw [same]
    constructor
    · exact fun h => h.2
    · intro good
      have initial := good 0 (by omega)
      simp only [List.take_zero,centeredWordBalance,List.map_nil,List.sum_nil,add_zero] at initial
      exact ⟨by linarith only [initial],good⟩

/-- Deleting the strictly negative increments can only make a legal
original path easier. Every accepted source therefore has a legal neutral word. -/
theorem strictReplayWordMass_illegal (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ)
    (bad : ¬centeredWordFrom criticalTheta (b+A) w) : strictReplayWordMass t w C b A=0 := by
  induction t generalizing w C b with
  | nil => rfl
  | node key rank l r il ir =>
    by_cases negative : b+A<0
    · exact strictReplayWordMass_negative _ _ _ _ _ negative
    · have bp : 0≤b+A := le_of_not_gt negative
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      rw [strictReplayWordMass,ite_eq_right negative]
      by_cases balanced : replayBalanced rank l r
      · rw [ite_eq_left balanced]
        have edges := actualReplayEdges_balanced (key:=key) balanced
        cases w with
        | nil => exact False.elim (bad ((centeredWordFrom_nil criticalTheta (b+A)).mpr bp))
        | cons bit w =>
          have badTail : ¬centeredWordFrom criticalTheta
              ((b+A)+if bit then criticalTheta-1 else criticalTheta) w := by
            exact fun good => bad ((centeredWordFrom_cons_increment criticalTheta (b+A) bit w bp).mpr good)
          cases bit with
          | false =>
            have credit : e.1.credit=criticalTheta := by dsimp [e]; rw [edges]; rfl
            have tailBad : ¬centeredWordFrom criticalTheta (b+criticalTheta+A) w := by
              simpa only [Bool.false_eq_true,ite_false,add_assoc,add_left_comm,add_comm] using badTail
            change q.1*strictReplayWordMass l w C (b+e.1.credit) A=0
            rw [credit,il w C (b+criticalTheta) tailBad,mul_zero]
          | true =>
            have credit : e.2.credit=criticalTheta-1 := by dsimp [e]; rw [edges]; rfl
            have tailBad : ¬centeredWordFrom criticalTheta (b+(criticalTheta-1)+A) w := by
              simpa only [ite_true,add_assoc,add_left_comm,add_comm] using badTail
            change q.2*strictReplayWordMass r w C (b+e.2.credit) A=0
            rw [credit,ir w C (b+(criticalTheta-1)) tailBad,mul_zero]
      · rw [ite_eq_right balanced]
        have noRoot : ¬(w=[] ∧ C=StrictReplayCounts.zero) := by
          rintro ⟨empty,_⟩
          subst w
          exact bad ((centeredWordFrom_nil criticalTheta (b+A)).mpr bp)
        rw [ite_eq_right noRoot,zero_add]
        have bounds := actualReplayEdges_strict (key:=key) balanced
        have leftBad : ¬centeredWordFrom criticalTheta (b+e.1.credit+A) w := by
          intro good
          apply bad
          exact centeredWordFrom_monotone criticalTheta w (by linarith only [bounds.2.1.2]) good
        have rightBad : ¬centeredWordFrom criticalTheta (b+e.2.credit+A) w := by
          intro good
          apply bad
          exact centeredWordFrom_monotone criticalTheta w (by linarith only [bounds.2.2.2]) good
        have leftZero : (C.consume e.1).elim 0 (fun D => strictReplayWordMass l w D (b+e.1.credit) A)=0 := by
          cases consumed : C.consume e.1 with
          | none => rfl
          | some D => exact il w D (b+e.1.credit) leftBad
        have rightZero : (C.consume e.2).elim 0 (fun D => strictReplayWordMass r w D (b+e.2.credit) A)=0 := by
          cases consumed : C.consume e.2 with
          | none => rfl
          | some D => exact ir w D (b+e.2.credit) rightBad
        change q.1*(C.consume e.1).elim 0 (fun D => strictReplayWordMass l w D (b+e.1.credit) A)+
          q.2*(C.consume e.2).elim 0 (fun D => strictReplayWordMass r w D (b+e.2.credit) A)=0
        rw [leftZero,rightZero,mul_zero,mul_zero,add_zero]

theorem strictReplayWordMass_legal_word_bound (t : Tree) (w : List Bool) (C : StrictReplayCounts) (b A : ℝ) :
    strictReplayWordMass t w C b A≤centeredWordProbability criticalTheta w*
      (if centeredWordFrom criticalTheta (b+A) w then 1 else 0) := by
  by_cases good : centeredWordFrom criticalTheta (b+A) w
  · rw [ite_eq_left good,mul_one]
    exact strictReplayWordMass_word_bound t w C b A
  · rw [ite_eq_right good,mul_zero,strictReplayWordMass_illegal t w C b A good]

end
end WAVLTree
