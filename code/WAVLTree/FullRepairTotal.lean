import WAVLTree.FullUpdateCorrect

namespace WAVLTree.Full

def rootMixed : Tree → Prop
  | .nil => False
  | .node _ r l u => (level l=r ∧ level u+1=r) ∨ (level u=r ∧ level l+1=r)

@[simp] theorem rootMixed_mirror (t : Tree) : rootMixed (mirrorTree t) ↔ rootMixed t := by
  cases t <;> simp [rootMixed,mirrorTree,or_comm]

theorem InsertRepair.raised_mixed {k r l u result} (step : InsertRepair k r l u result) :
    level result=r+2 → rootMixed result := by
  induction step with
  | stop h => simp [level]
  | @promote k r l u guard =>
    intro _
    have branch:=insertBranch_promote_guard guard
    change (level l=r+1 ∧ level u+1=r+1) ∨ (level u=r+1 ∧ level l+1=r+1)
    exact branch
  | single a b c => simp [level]
  | double a b => simp [level]
  | mirror step ih => simpa using ih

theorem Insert.raised_shape {before after key} (run : Insert before key after) :
    level after=level before+1 →
      (∃ k,after=.node k 0 .nil .nil) ∨ rootMixed after := by
  cases run with
  | raw key => exact fun _ => Or.inl ⟨key,rfl⟩
  | left hk child repair => exact fun h => Or.inr (repair.raised_mixed h)
  | right hk child repair => exact fun h => Or.inr (repair.raised_mixed h)

theorem insert_repair_left_exists (k : Rat) (r : Nat) (old l u : Tree)
    (oldEdge : edge (r+1) old) (otherEdge : edge (r+1) u)
    (changeLevel : level l=level old ∨ level l=level old+1)
    (shape : level l=level old+1 → (∃ x,l=.node x 0 .nil .nil) ∨ rootMixed l) :
    ∃ result,InsertRepair k r l u result := by
  by_cases good : edge (r+1) l
  · exact ⟨_,.stop (by simp [insertBranch,good,otherEdge])⟩
  have high : level l=r+1 := by unfold edge at oldEdge good; omega
  by_cases otherOne : level u=r
  · exact ⟨_,.promote (insertBranch_promote_left high (by omega))⟩
  have otherTwo : level u+2=r+1 := by unfold edge at otherEdge; omega
  have rose : level l=level old+1 := by unfold edge at oldEdge; omega
  have mixed := shape rose
  cases r with
  | zero => omega
  | succ r =>
    cases l with
    | nil => simp only [level] at high; omega
    | node x s a b =>
      have sr : s=r+1 := by simp only [level] at high; omega
      cases sr
      rcases mixed with ⟨x',bad⟩|mixed
      · cases bad
      · change (level a=r+1 ∧ level b+1=r+1) ∨ (level b=r+1 ∧ level a+1=r+1) at mixed
        rcases mixed with left|right
        · exact ⟨_,.single left.1 (by omega) (by omega)⟩
        · cases b with
          | nil => simp only [level] at right; omega
          | node y s c d =>
            have sr : s=r := by simp only [level] at right; omega
            cases sr
            exact ⟨_,.double (by omega) (by omega)⟩

theorem insert_repair_right_exists (k : Rat) (r : Nat) (l old u : Tree)
    (otherEdge : edge (r+1) l) (oldEdge : edge (r+1) old)
    (changeLevel : level u=level old ∨ level u=level old+1)
    (shape : level u=level old+1 → (∃ x,u=.node x 0 .nil .nil) ∨ rootMixed u) :
    ∃ result,InsertRepair k r l u result := by
  have reflected : level (mirrorTree u)=level (mirrorTree old) ∨
      level (mirrorTree u)=level (mirrorTree old)+1 := by simpa using changeLevel
  have shape' : level (mirrorTree u)=level (mirrorTree old)+1 →
      (∃ x,mirrorTree u=.node x 0 .nil .nil) ∨ rootMixed (mirrorTree u) := by
    intro h
    rcases shape (by simpa using h) with ⟨x,hx⟩|hm
    · exact Or.inl ⟨-x,by simp [hx,mirrorTree]⟩
    · exact Or.inr ((rootMixed_mirror u).mpr hm)
  obtain ⟨result,repair⟩ := insert_repair_left_exists (-k) r (mirrorTree old) (mirrorTree u) (mirrorTree l)
    (by simpa using oldEdge) (by simpa using otherEdge) reflected shape'
  exact ⟨mirrorTree result,by simpa using repair.mirror⟩

theorem delete_repair_left_exists (k : Rat) (r : Nat) (old l u : Tree)
    (validOther : RankWAVL u) (oldEdge : edge (r+1) old) (otherEdge : edge (r+1) u)
    (changeLevel : level l=level old ∨ level l+1=level old) :
    ∃ result,DeleteRepair k r l u result := by
  by_cases special : r=1 ∧ l=.nil ∧ u=.nil
  · rcases special with ⟨rfl,rfl,rfl⟩; exact ⟨_,.special⟩
  by_cases good : edge (r+1) l
  · exact ⟨_,.stop (by simp [deleteBranch,special,good,otherEdge])⟩
  have deficient : level l+3=r+1 := by unfold edge at oldEdge good; omega
  by_cases otherTwo : level u+2=r+1
  · cases r with
    | zero => omega
    | succ r => exact ⟨_,.demote (deleteBranch_demote_left deficient otherTwo)⟩
  have otherOne : level u=r := by unfold edge at otherEdge; omega
  cases r with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ r =>
      cases u with
      | nil => simp only [level] at otherOne; omega
      | node y s b c =>
        have sr : s=r+1 := by simp only [level] at otherOne; omega
        cases sr
        cases validOther with
        | node hb hc eb ec leaf =>
          by_cases outerOne : level c=r+1
          · exact ⟨_,.single (by omega) outerOne⟩
          have outerTwo : level c=r := by unfold edge at ec; omega
          by_cases innerTwo : level b=r
          · exact ⟨_,.doubleDemote (by omega) innerTwo outerTwo⟩
          have innerOne : level b=r+1 := by unfold edge at eb; omega
          cases b with
          | nil => simp only [level] at innerOne; omega
          | node v s a d =>
            have sr : s=r := by simp only [level] at innerOne; omega
            cases sr
            exact ⟨_,.double (by omega) outerTwo⟩

theorem delete_repair_right_exists (k : Rat) (r : Nat) (l old u : Tree)
    (validOther : RankWAVL l) (otherEdge : edge (r+1) l) (oldEdge : edge (r+1) old)
    (changeLevel : level u=level old ∨ level u+1=level old) :
    ∃ result,DeleteRepair k r l u result := by
  obtain ⟨result,repair⟩ := delete_repair_left_exists (-k) r (mirrorTree old) (mirrorTree u) (mirrorTree l)
    validOther.mirror (by simpa using oldEdge) (by simpa using otherEdge) (by simpa using changeLevel)
  exact ⟨mirrorTree result,by simpa using repair.mirror⟩

end WAVLTree.Full
