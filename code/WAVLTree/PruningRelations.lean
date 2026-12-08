import WAVLTree.InsertionExtension

namespace WAVLTree.Extension

theorem RankPruned.refl (t : Tree) : RankPruned t t := by
  induction t with
  | nil => exact .prune .nil
  | node k r l u il iu => exact .node (Nat.le_refl _) il iu

theorem RankPruned.trans {a b c : Tree} (ab : RankPruned a b) (bc : RankPruned b c) :
    RankPruned a c := by
  induction ab generalizing c with
  | prune target => cases bc; exact .prune target
  | @node k ra rb a b l u cap lp rp il iu =>
    cases bc with
    | prune => exact .prune _
    | node cap' lc uc => exact .node (Nat.le_trans cap' cap) (il lc) (iu uc)

theorem truncate_pruned (t : Tree) : RankPruned t (truncate t) := by
  induction t with
  | nil => exact .prune .nil
  | node k r l u il iu =>
    cases r with
    | zero => exact .prune _
    | succ r => exact .node (by omega) il iu

theorem RankPruned.truncate {a b : Tree} (pruned : RankPruned a b) :
    RankPruned (truncate a) (truncate b) := by
  induction pruned with
  | prune target => exact .prune _
  | @node k ra rb a b l u cap lp rp il iu =>
    cases rb with
    | zero => exact .prune _
    | succ rb =>
      cases ra with
      | zero => omega
      | succ ra => exact .node (by omega) il iu

theorem RankPruned.size_le {a b : Tree} (pruned : RankPruned a b) : size b ≤ size a := by
  induction pruned with
  | prune => exact Nat.zero_le _
  | node cap lp rp il iu => simp only [size]; omega

theorem RankPruned.level_le {a b : Tree} (pruned : RankPruned a b) : level b ≤ level a := by
  cases pruned with
  | prune => exact Nat.zero_le _
  | node cap lp rp => simp only [level]; omega

theorem RankPruned.keys_subset {a b : Tree} (pruned : RankPruned a b) :
    ∀ key, key ∈ keys b → key ∈ keys a := by
  induction pruned with
  | prune => simp [keys]
  | @node k ra rb a b l u cap lp rp il iu =>
    intro key member
    simp only [keys,List.mem_cons,List.mem_append] at member ⊢
    rcases member with same | left | right
    · exact Or.inl same
    · exact Or.inr (Or.inl (il key left))
    · exact Or.inr (Or.inr (iu key right))

/-- Insertion roots are monotone, so equal endpoint levels make every
intermediate root level equal as well. -/
theorem InsertionRun.toStable {a b : Tree} {ks : List Rat} {ev : List Event} {n : Nat}
    (run : InsertionRun a ks b ev) (startLevel : level a = n) (endLevel : level b = n) :
    StableValidRun n a (ks.map Operation.insert) b ev := by
  induction run with
  | nil valid => exact .nil valid startLevel
  | @cons before middle after key ks ev more step valid rest ih =>
    have change := insert_root_level_change step
    have mono := rest.level_mono
    have middleLevel : level middle = n := by omega
    exact .cons ⟨.insert step,valid,rest.start_valid⟩ startLevel (ih middleLevel endLevel)

theorem InsertionRun.toStable_of_level_eq {a b : Tree} {ks : List Rat} {ev : List Event}
    (run : InsertionRun a ks b ev) (same : level a = level b) :
    StableValidRun (level a) a (ks.map Operation.insert) b ev :=
  run.toStable rfl same.symm

end WAVLTree.Extension
