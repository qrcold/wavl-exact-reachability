import WAVLTree.MirrorUpdates
import WAVLTree.AVLCompletionLower

/-! Haeupler--Sen--Tarjan, Rank-Balanced Trees, bottom-up algorithm,
Section 4, Figures 2 and 3. The basic deletion rotation is used, including
the extra demotion when its old parent becomes a leaf. Section 7's
alternative deletion and Section 5's forced top-down resets are not used.
Symmetric rules are represented by exact key-order reflection.
-/
namespace WAVLTree.Full

def rootOne : Tree → Prop
  | .nil => False
  | .node _ r l u => level l+1=r+1 ∨ level u+1=r+1

def leafOK (r : Nat) (l u : Tree) : Prop := l=.nil → u=.nil → r=0

inductive InsertRepair : Rat → Nat → Tree → Tree → Tree → Prop where
  | stop {k r l u} (guard : insertBranch r l u=.stop) :
      InsertRepair k r l u (.node k r l u)
  | promote {k r l u} (guard : insertBranch r l u=.promote) :
      InsertRepair k r l u (.node k (r+1) l u)
  | single {k x r a b c}
      (outer : level a=r+1) (inner : level b=r) (opposite : level c=r) :
      InsertRepair k (r+1) (.node x (r+1) a b) c
        (.node x (r+1) a (.node k r b c))
  | double {k x y r a b c d}
      (outer : level a=r) (opposite : level d=r) :
      InsertRepair k (r+1) (.node x (r+1) a (.node y r b c)) d
        (.node y (r+1) (.node x r a b) (.node k r c d))
  | mirror {k r l u result} (step : InsertRepair k r l u result) :
      InsertRepair (-k) r (mirrorTree u) (mirrorTree l) (mirrorTree result)

/-- The second demotion in deletion's single rotation is mandatory
exactly when the old parent has become a leaf. -/
def demotedParent (k : Rat) (r : Nat) (l u : Tree) : Tree :=
  if l=.nil ∧ u=.nil then .node k 0 .nil .nil else .node k r l u

inductive DeleteRepair : Rat → Nat → Tree → Tree → Tree → Prop where
  | special {k} : DeleteRepair k 1 .nil .nil (.node k 0 .nil .nil)
  | stop {k r l u} (guard : deleteBranch r l u=.stop) :
      DeleteRepair k r l u (.node k r l u)
  | demote {k r l u} (guard : deleteBranch (r+1) l u=.demote) :
      DeleteRepair k (r+1) l u (.node k r l u)
  | doubleDemote {k y r a b c}
      (deficient : level a=r) (left : level b=r) (right : level c=r) :
      DeleteRepair k (r+2) a (.node y (r+1) b c)
        (.node k (r+1) a (.node y r b c))
  | single {k y r a b c}
      (deficient : level a=r) (outer : level c=r+1) :
      DeleteRepair k (r+2) a (.node y (r+1) b c)
        (.node y (r+2) (demotedParent k (r+1) a b) c)
  | double {k y v r a b c d}
      (deficient : level a=r) (outer : level d=r) :
      DeleteRepair k (r+2) a (.node y (r+1) (.node v r b c) d)
        (.node v (r+2) (.node k r a b) (.node y r c d))
  | mirror {k r l u result} (step : DeleteRepair k r l u result) :
      DeleteRepair (-k) r (mirrorTree u) (mirrorTree l) (mirrorTree result)

@[simp] theorem rootOne_mirror (t : Tree) : rootOne (mirrorTree t) ↔ rootOne t := by
  cases t <;> simp [rootOne,mirrorTree,or_comm]

@[simp] theorem completion_mirror (t : Tree) :
    avlCompletionPotential (mirrorTree t)=avlCompletionPotential t := by
  induction t with
  | nil => rfl
  | node k r l u il iu => simp [mirrorTree,avlCompletionPotential,il,iu,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem InsertRepair.size {k r l u result} (step : InsertRepair k r l u result) :
    size result=1+size l+size u := by
  induction step with
  | stop h => simp [WAVLTree.size]; omega
  | promote h => simp [WAVLTree.size]; omega
  | single a b c => simp [WAVLTree.size]; omega
  | double a b => simp [WAVLTree.size]; omega
  | mirror step ih => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih

theorem DeleteRepair.size {k r l u result} (step : DeleteRepair k r l u result) :
    size result=1+size l+size u := by
  induction step with
  | special => rfl
  | stop h => simp [WAVLTree.size]; omega
  | demote h => simp [WAVLTree.size]; omega
  | doubleDemote a b c => simp [WAVLTree.size]; omega
  | single a b => simp only [demotedParent]; split <;> simp_all [WAVLTree.size] <;> omega
  | double a b => simp [WAVLTree.size]; omega
  | mirror step ih => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih

theorem InsertRepair.level_bounds {k r l u result} (step : InsertRepair k r l u result) :
    (level result=r+1 ∨ level result=r+2) ∧ (level result=r+2 → rootOne result) := by
  induction step with
  | stop h => simp [WAVLTree.level]
  | @promote k r l u guard =>
    have branch := insertBranch_promote_guard guard
    refine ⟨Or.inr rfl,?_⟩
    intro _
    change level l+1=(r+1)+1 ∨ level u+1=(r+1)+1
    rcases branch with h|h <;> omega
  | single a b c => simp [WAVLTree.level]
  | double a b => simp [WAVLTree.level]
  | mirror step ih => simpa using ih

theorem DeleteRepair.level_bounds {k r l u result} (step : DeleteRepair k r l u result) :
    level result=r+1 ∨ level result+1=r+1 := by
  induction step with
  | special => simp [WAVLTree.level]
  | stop h => simp [WAVLTree.level]
  | demote h => simp [WAVLTree.level]
  | doubleDemote a b c => simp [WAVLTree.level]
  | single a b => simp [WAVLTree.level]
  | double a b => simp [WAVLTree.level]
  | mirror step ih => simpa using ih

end WAVLTree.Full
