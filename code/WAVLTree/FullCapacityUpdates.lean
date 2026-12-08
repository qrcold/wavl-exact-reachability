import WAVLTree.FullCapacityRepair

namespace WAVLTree.Full

theorem Insert.capacity_growth {before after key} (run : Insert before key after) :
    RankWAVL before → avlCompletionPotential after≤avlCompletionPotential before+1 := by
  induction run with
  | raw key => intro _; simp [avlCompletionPotential,minAVLSize]
  | left hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      have bound:=repair.capacity (child.rank_valid hl) hu
      have cb:=ih hl
      simp only [avlCompletionPotential] at bound ⊢
      omega
  | right hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      have bound:=repair.capacity hl (child.rank_valid hu)
      have cb:=ih hu
      simp only [avlCompletionPotential] at bound ⊢
      omega

theorem ExtractMin.capacity_le {before after key} (run : ExtractMin before key after) :
    RankWAVL before → avlCompletionPotential after≤avlCompletionPotential before := by
  induction run with
  | here key r u => intro _; simp only [avlCompletionPotential]; omega
  | left child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      exact deletion_left_capacity repair (child.rank_valid hl) hu el eu (child.level_bounds hl) (ih hl)

theorem ExtractMax.capacity_le {before after key} (run : ExtractMax before key after)
    (valid : RankWAVL before) : avlCompletionPotential after≤avlCompletionPotential before := by
  have bound:=ExtractMin.capacity_le run valid.mirror
  simpa only [completion_mirror] using bound

theorem Delete.capacity_le {before after key} (run : Delete before key after) :
    RankWAVL before → avlCompletionPotential after≤avlCompletionPotential before := by
  induction run with
  | spliceLeft key r u => intro _; simp only [avlCompletionPotential]; omega
  | spliceRight key r l => intro _; simp only [avlCompletionPotential]; omega
  | left hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      exact deletion_left_capacity repair (child.rank_valid hl) hu el eu (child.level_bounds hl) (ih hl)
  | right hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      exact deletion_right_capacity repair hl (child.rank_valid hu) el eu (child.level_bounds hu) (ih hu)
  | successor ln un extract repair =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      exact deletion_right_capacity repair hl (extract.rank_valid hu) el eu (extract.level_bounds hu) (extract.capacity_le hu)
  | predecessor ln un extract repair =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      exact deletion_left_capacity repair (ExtractMax.rank_valid extract hl) hu el eu
        (ExtractMax.level_bounds extract hl) (ExtractMax.capacity_le extract hl)

end WAVLTree.Full
