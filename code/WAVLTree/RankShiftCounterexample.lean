import WAVLTree.RankShiftSpec

/-!
The smallest `(1,2)` AVL tree exposes a branch mismatch in paper §5.
After lowering its 1-child, the rank-one parent is an illegal `(2,2)`
leaf. Standard deletion takes the special leaf demotion immediately;
the paper's proposed Stop followed by demotion after lowering the
2-child cannot be the actual trace, because that child is NIL.
-/

namespace WAVLTree

theorem mixed_rank_one_avl (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    AVL (.node rootKey 1 (.node childKey 0 .nil .nil) .nil) := by
  constructor
  · apply RankAVL.node
      (rankWAVL_no22_avl (wavl_leaf childKey).1 (by simp [No22, is22, level]))
      RankAVL.nil
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · simp [Ordered, keyWithin, hkey]

theorem mixed_rank_one_first_delete_is_special :
    deleteBranch 1 .nil .nil = .specialLeafDemote :=
  deleteBranch_special_leaf

theorem mixed_rank_one_first_delete_not_stop :
    deleteBranch 1 .nil .nil ≠ .stop := by
  rw [mixed_rank_one_first_delete_is_special]
  decide

theorem mixed_rank_one_actual_down (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    ValidNoRotationRun
      (.node rootKey 1 (.node childKey 0 .nil .nil) .nil)
      [.delete childKey]
      (truncate (.node rootKey 1 (.node childKey 0 .nil .nil) .nil))
      [.rawDeleteLeaf childKey, .specialLeafDemote rootKey] := by
  change ValidNoRotationRun
    (.node rootKey 1 (.node childKey 0 .nil .nil) .nil)
    [.delete childKey] (.node rootKey 0 .nil .nil)
    [.rawDeleteLeaf childKey, .specialLeafDemote rootKey]
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.delete
      (NoRotationDelete.leftSpecial hkey
        (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1,
      wavl_leaf rootKey⟩
  exact ValidNoRotationRun.nil (wavl_leaf rootKey)

theorem mixed_rank_one_avl_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    AVL (.node rootKey 1 .nil (.node childKey 0 .nil .nil)) := by
  constructor
  · apply RankAVL.node RankAVL.nil
      (rankWAVL_no22_avl (wavl_leaf childKey).1 (by simp [No22, is22, level]))
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [Ordered, keyWithin, hkey]

theorem mixed_rank_one_actual_down_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    ValidNoRotationRun
      (.node rootKey 1 .nil (.node childKey 0 .nil .nil))
      [.delete childKey]
      (truncate (.node rootKey 1 .nil (.node childKey 0 .nil .nil)))
      [.rawDeleteLeaf childKey, .specialLeafDemote rootKey] := by
  change ValidNoRotationRun
    (.node rootKey 1 .nil (.node childKey 0 .nil .nil))
    [.delete childKey] (.node rootKey 0 .nil .nil)
    [.rawDeleteLeaf childKey, .specialLeafDemote rootKey]
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.delete
      (NoRotationDelete.rightSpecial hkey
        (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1,
      wavl_leaf rootKey⟩
  exact ValidNoRotationRun.nil (wavl_leaf rootKey)

theorem mixed_rank_one_up_left (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    ValidNoRotationRun
      (truncate (.node rootKey 1 (.node childKey 0 .nil .nil) .nil))
      [.insert childKey]
      (.node rootKey 1 (.node childKey 0 .nil .nil) .nil)
      [.rawInsert childKey, .promote rootKey] := by
  have hbranch :
      insertBranch 0 (.node childKey 0 .nil .nil) .nil = .promote := rfl
  change ValidNoRotationRun (.node rootKey 0 .nil .nil)
    [.insert childKey]
    (.node rootKey 1 (.node childKey 0 .nil .nil) .nil)
    [.rawInsert childKey, .promote rootKey]
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote hkey (NoRotationInsert.raw childKey) hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1⟩
  exact ValidNoRotationRun.nil
    (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1

theorem mixed_rank_one_up_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    ValidNoRotationRun
      (truncate (.node rootKey 1 .nil (.node childKey 0 .nil .nil)))
      [.insert childKey]
      (.node rootKey 1 .nil (.node childKey 0 .nil .nil))
      [.rawInsert childKey, .promote rootKey] := by
  have hbranch :
      insertBranch 0 .nil (.node childKey 0 .nil .nil) = .promote := rfl
  change ValidNoRotationRun (.node rootKey 0 .nil .nil)
    [.insert childKey]
    (.node rootKey 1 .nil (.node childKey 0 .nil .nil))
    [.rawInsert childKey, .promote rootKey]
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.insert
      (NoRotationInsert.rightPromote hkey (NoRotationInsert.raw childKey) hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1⟩
  exact ValidNoRotationRun.nil
    (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1

theorem mixed_rank_one_downSpec_left (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    DownSpec (.node rootKey 1 (.node childKey 0 .nil .nil) .nil) := by
  apply downSpec_of_single_step
  · exact ⟨NoRotationStep.delete
      (NoRotationDelete.leftSpecial hkey (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1,
      wavl_leaf rootKey⟩
  · simp [opKey, keys]
  · rfl

theorem mixed_rank_one_downSpec_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    DownSpec (.node rootKey 1 .nil (.node childKey 0 .nil .nil)) := by
  apply downSpec_of_single_step
  · exact ⟨NoRotationStep.delete
      (NoRotationDelete.rightSpecial hkey (NoRotationDelete.raw childKey)
        mixed_rank_one_first_delete_is_special),
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1,
      wavl_leaf rootKey⟩
  · simp [opKey, keys]
  · rfl

theorem mixed_rank_one_upSpec_left (childKey rootKey : Rat)
    (hkey : childKey < rootKey) :
    UpSpec (.node rootKey 1 (.node childKey 0 .nil .nil) .nil) := by
  have hbranch :
      insertBranch 0 (.node childKey 0 .nil .nil) .nil = .promote := rfl
  apply upSpec_of_single_step
  · exact ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote hkey (NoRotationInsert.raw childKey)
        hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl childKey rootKey hkey)).1⟩
  · simp [opKey, keys]
  · rfl

theorem mixed_rank_one_upSpec_right (rootKey childKey : Rat)
    (hkey : rootKey < childKey) :
    UpSpec (.node rootKey 1 .nil (.node childKey 0 .nil .nil)) := by
  have hbranch :
      insertBranch 0 .nil (.node childKey 0 .nil .nil) = .promote := rfl
  apply upSpec_of_single_step
  · exact ⟨NoRotationStep.insert
      (NoRotationInsert.rightPromote hkey (NoRotationInsert.raw childKey)
        hbranch),
      wavl_leaf rootKey,
      (avl_iff_wavl_no22.mp (mixed_rank_one_avl_right rootKey childKey hkey)).1⟩
  · simp [opKey, keys]
  · rfl

end WAVLTree
