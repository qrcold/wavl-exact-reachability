import WAVLTree.FullUpdateTotal

namespace WAVLTree.Full

theorem capacity_one {r l u} (el : edge (r+1) l) (eu : edge (r+1) u)
    (one : level l=r ∨ level u=r) :
    minAVLSize (r+1)≤1+avlCompletionPotential l+avlCompletionPotential u := by
  have lm:=minAVLSize_level_le_completion l
  have um:=minAVLSize_level_le_completion u
  cases r with
  | zero => simp only [minAVLSize]; omega
  | succ r =>
    have lowerL : r≤level l := by unfold edge at el; omega
    have lowerU : r≤level u := by unfold edge at eu; omega
    have left := (minAVLSize_mono lowerL).trans lm
    have right := (minAVLSize_mono lowerU).trans um
    rw [minAVLSize]
    rcases one with one|one
    · rw [one] at lm; omega
    · rw [one] at um; omega

theorem completion_node_one {k r l u} (el : edge (r+1) l) (eu : edge (r+1) u)
    (one : level l=r ∨ level u=r) :
    avlCompletionPotential (.node k r l u)=1+avlCompletionPotential l+avlCompletionPotential u := by
  have cap:=capacity_one el eu one
  exact Nat.max_eq_right cap

theorem completion_rank_le {k x r s l u} (h : r≤s) :
    avlCompletionPotential (.node k r l u)≤avlCompletionPotential (.node x s l u) := by
  have threshold:=minAVLSize_mono (show r+1≤s+1 by omega)
  simp only [avlCompletionPotential]
  omega

theorem InsertRepair.capacity {k r l u result} (step : InsertRepair k r l u result) :
    RankWAVL l → RankWAVL u →
      avlCompletionPotential result≤avlCompletionPotential (.node k r l u) := by
  induction step with
  | stop guard => intro _ _; exact le_refl _
  | @promote k r l u guard =>
    intro hl hu
    have branch:=insertBranch_promote_guard guard
    have cap : minAVLSize (r+2)≤1+avlCompletionPotential l+avlCompletionPotential u := by
      have lm:=minAVLSize_level_le_completion l
      have um:=minAVLSize_level_le_completion u
      rw [minAVLSize]
      rcases branch with h|h
      · have old : level u=r := by omega
        rw [h.1] at lm; rw [old] at um; omega
      · have old : level l=r := by omega
        rw [h.1] at um; rw [old] at lm; omega
    simp only [avlCompletionPotential]
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega
  | @single k x r a b c outer inner opposite =>
    intro hl hc
    have lower : avlCompletionPotential (.node k r b c)=1+avlCompletionPotential b+avlCompletionPotential c :=
      completion_node_one (by unfold edge; omega) (by unfold edge; omega) (Or.inl inner)
    have upper : avlCompletionPotential (.node x (r+1) a (.node k r b c))=
        1+avlCompletionPotential a+avlCompletionPotential (.node k r b c) :=
      completion_node_one (by unfold edge; omega) (Or.inl rfl) (Or.inl outer)
    rw [upper,lower]
    simp only [avlCompletionPotential]
    omega
  | @double k x y r a b c d outer opposite =>
    intro hl hd
    cases hl with
    | node ha hy ea ey leaf =>
      cases hy with
      | node hb hc eb ec leafy =>
        have left : avlCompletionPotential (.node x r a b)=1+avlCompletionPotential a+avlCompletionPotential b :=
          completion_node_one (by unfold edge; omega) eb (Or.inl outer)
        have right : avlCompletionPotential (.node k r c d)=1+avlCompletionPotential c+avlCompletionPotential d :=
          completion_node_one ec (by unfold edge; omega) (Or.inr opposite)
        have top : avlCompletionPotential (.node y (r+1) (.node x r a b) (.node k r c d))=
            1+avlCompletionPotential (.node x r a b)+avlCompletionPotential (.node k r c d) :=
          completion_node_one (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        rw [top,left,right]
        simp only [avlCompletionPotential]
        omega
  | @mirror k r l u result step ih =>
    intro hu hl
    have bound:=ih ((rank_mirror_iff l).mp hl) ((rank_mirror_iff u).mp hu)
    change avlCompletionPotential (mirrorTree result)≤
      avlCompletionPotential (mirrorTree (.node k r l u))
    simpa only [completion_mirror] using bound

/-- A repair may spend the pre-deletion capacity of the deficient child.
The two credit premises refer only to an actual one-level root drop,
not to an assumed auxiliary potential budget. -/
theorem DeleteRepair.capacity_budget {k r l u result} (step : DeleteRepair k r l u result) :
    ∀ L U : Nat,RankWAVL l → RankWAVL u →
      avlCompletionPotential l≤L → avlCompletionPotential u≤U →
      (level l+3=r+1 → minAVLSize (level l+1)≤L) →
      (level u+3=r+1 → minAVLSize (level u+1)≤U) →
      avlCompletionPotential result≤max (minAVLSize (r+1)) (1+L+U) := by
  induction step with
  | special => intro L U hl hu lb ub lc uc; simp only [avlCompletionPotential,minAVLSize]; omega
  | stop guard => intro L U hl hu lb ub lc uc; simp only [avlCompletionPotential]; omega
  | @demote k r l u guard =>
    intro L U hl hu lb ub lc uc
    have monotone:=minAVLSize_step (r+1)
    simp only [avlCompletionPotential]
    omega
  | @doubleDemote k y r a b c deficient left right =>
    intro L U ha hy lb ub lc uc
    have sibling:=completion_rank_le (k:=y) (x:=y) (l:=b) (u:=c) (show r≤r+1 by omega)
    have threshold:=minAVLSize_step (r+2)
    change max (minAVLSize (r+2)) (1+avlCompletionPotential a+avlCompletionPotential (.node y r b c))≤_
    omega
  | @single k y r a b c deficient outer =>
    intro L U ha hy lb ub lc uc
    cases hy with
    | node hb hc eb ec leaf =>
      have credit : minAVLSize (r+1)≤L := by
        have h:=lc (by omega)
        simpa only [deficient] using h
      have innerLevel : r≤level b := by unfold edge at eb; omega
      have innerCap := (minAVLSize_mono innerLevel).trans (minAVLSize_level_le_completion b)
      have threshold : minAVLSize (r+2)≤1+L+avlCompletionPotential b := by rw [minAVLSize]; omega
      have parent : avlCompletionPotential (demotedParent k (r+1) a b)≤1+L+avlCompletionPotential b := by
        unfold demotedParent
        split
        · simp only [avlCompletionPotential,minAVLSize]; omega
        · simp only [avlCompletionPotential,Nat.add_assoc,Nat.reduceAdd]; omega
      change max (minAVLSize (r+3))
        (1+avlCompletionPotential (demotedParent k (r+1) a b)+avlCompletionPotential c)≤_
      simp only [avlCompletionPotential] at ub
      simp only [Nat.add_assoc,Nat.reduceAdd] at *
      omega
  | @double k y v r a b c d deficient outer =>
    intro L U ha hy lb ub lc uc
    cases hy with
    | node hv hd ev ed leafy =>
      cases hv with
      | node hb hc eb ec leafv =>
        have left : avlCompletionPotential (.node k r a b)=1+avlCompletionPotential a+avlCompletionPotential b :=
          completion_node_one (by unfold edge; omega) eb (Or.inl deficient)
        have right : avlCompletionPotential (.node y r c d)=1+avlCompletionPotential c+avlCompletionPotential d :=
          completion_node_one ec (by unfold edge; omega) (Or.inr outer)
        change max (minAVLSize (r+3))
          (1+avlCompletionPotential (.node k r a b)+avlCompletionPotential (.node y r c d))≤_
        rw [left,right]
        simp only [avlCompletionPotential] at ub
        simp only [Nat.add_assoc,Nat.reduceAdd] at *
        omega
  | @mirror k r l u result step ih =>
    intro U L hu hl ub lb uc lc
    have bound:=ih L U ((rank_mirror_iff l).mp hl) ((rank_mirror_iff u).mp hu)
      (by simpa using lb) (by simpa using ub) (by simpa using lc) (by simpa using uc)
    simpa only [completion_mirror,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

theorem deletion_left_capacity {oldKey newKey r old l u result}
    (repair : DeleteRepair newKey r l u result) (hl : RankWAVL l) (hu : RankWAVL u)
    (oldEdge : edge (r+1) old) (otherEdge : edge (r+1) u)
    (changeLevel : level l=level old ∨ level l+1=level old)
    (budget : avlCompletionPotential l≤avlCompletionPotential old) :
    avlCompletionPotential result≤avlCompletionPotential (.node oldKey r old u) := by
  apply repair.capacity_budget (avlCompletionPotential old) (avlCompletionPotential u) hl hu budget (le_refl _)
  · intro deficient
    have oldLevel : level old=level l+1 := by unfold edge at oldEdge; omega
    have cap:=minAVLSize_level_le_completion old
    rw [oldLevel] at cap
    exact cap
  · intro impossible
    unfold edge at otherEdge
    omega

theorem deletion_right_capacity {oldKey newKey r l old u result}
    (repair : DeleteRepair newKey r l u result) (hl : RankWAVL l) (hu : RankWAVL u)
    (otherEdge : edge (r+1) l) (oldEdge : edge (r+1) old)
    (changeLevel : level u=level old ∨ level u+1=level old)
    (budget : avlCompletionPotential u≤avlCompletionPotential old) :
    avlCompletionPotential result≤avlCompletionPotential (.node oldKey r l old) := by
  apply repair.capacity_budget (avlCompletionPotential l) (avlCompletionPotential old) hl hu (le_refl _) budget
  · intro impossible
    unfold edge at otherEdge
    omega
  · intro deficient
    have oldLevel : level old=level u+1 := by unfold edge at oldEdge; omega
    have cap:=minAVLSize_level_le_completion old
    rw [oldLevel] at cap
    exact cap

end WAVLTree.Full
