import WAVLTree.FullRepairTotal

namespace WAVLTree.Full

theorem Insert.exists (t : Tree) (key : Rat) (valid : WAVL t) (fresh : key∉keys t) :
    ∃ after,Insert t key after := by
  induction t with
  | nil => exact ⟨_,.raw key⟩
  | node root r l u il iu =>
    obtain ⟨rank,order⟩ := valid
    cases rank with
    | node hl hu el eu leaf =>
      by_cases less : key<root
      · have freshL : key∉keys l := by intro h; exact fresh (by simp [keys,h])
        obtain ⟨l',child⟩ := il ⟨hl,ordered_global_of_bounded order.2.1⟩ freshL
        obtain ⟨after,repair⟩ := insert_repair_left_exists root r l l' u el eu child.level_bounds.1 child.raised_shape
        exact ⟨after,.left less child repair⟩
      · have neq : key≠root := by intro h; subst key; exact fresh (by simp [keys])
        have greater : root<key := lt_of_le_of_ne (le_of_not_gt less) (Ne.symm neq)
        have freshU : key∉keys u := by intro h; exact fresh (by simp [keys,h])
        obtain ⟨u',child⟩ := iu ⟨hu,ordered_global_of_bounded order.2.2⟩ freshU
        obtain ⟨after,repair⟩ := insert_repair_right_exists root r l u u' el eu child.level_bounds.1 child.raised_shape
        exact ⟨after,.right greater child repair⟩

theorem ExtractMin.exists (t : Tree) (valid : RankWAVL t) (nonempty : t≠.nil) :
    ∃ key after,ExtractMin t key after := by
  induction t with
  | nil => exact False.elim (nonempty rfl)
  | node root r l u il iu =>
    cases valid with
    | node hl hu el eu leaf =>
      by_cases ln : l=.nil
      · subst l; exact ⟨root,u,.here root r u⟩
      · obtain ⟨key,l',child⟩ := il hl ln
        obtain ⟨after,repair⟩ := delete_repair_left_exists root r l l' u hu el eu (child.level_bounds hl)
        exact ⟨key,after,.left child repair⟩

theorem ExtractMax.exists (t : Tree) (valid : RankWAVL t) (nonempty : t≠.nil) :
    ∃ key after,ExtractMax t key after := by
  obtain ⟨key,after,run⟩ := ExtractMin.exists (mirrorTree t) valid.mirror (by simpa using nonempty)
  refine ⟨-key,mirrorTree after,?_⟩
  simpa [ExtractMax] using run

theorem Delete.exists (t : Tree) (key : Rat) (valid : WAVL t) (present : key∈keys t) :
    ∃ after,Delete t key after := by
  induction t with
  | nil => simp [keys] at present
  | node root r l u il iu =>
    obtain ⟨rank,order⟩ := valid
    cases rank with
    | node hl hu el eu leaf =>
      by_cases same : key=root
      · subst key
        by_cases ln : l=.nil
        · subst l; exact ⟨u,.spliceLeft root r u⟩
        by_cases un : u=.nil
        · subst u; exact ⟨l,.spliceRight root r l⟩
        obtain ⟨replacement,u',extract⟩ := ExtractMin.exists u hu un
        obtain ⟨after,repair⟩ := delete_repair_right_exists replacement r l u u' hl el eu (extract.level_bounds hu)
        exact ⟨after,.successor ln un extract repair⟩
      by_cases less : key<root
      · have member : key∈keys l := by
          simp only [keys,List.mem_cons,List.mem_append] at present
          rcases present with h|h|h
          · exact False.elim (same h)
          · exact h
          · exact False.elim (lt_asymm less (ordered_keys_above order.2.2 key h))
        obtain ⟨l',child⟩ := il ⟨hl,ordered_global_of_bounded order.2.1⟩ member
        obtain ⟨after,repair⟩ := delete_repair_left_exists root r l l' u hu el eu (child.level_bounds hl)
        exact ⟨after,.left less child repair⟩
      · have greater : root<key := lt_of_le_of_ne (le_of_not_gt less) (Ne.symm same)
        have member : key∈keys u := by
          simp only [keys,List.mem_cons,List.mem_append] at present
          rcases present with h|h|h
          · exact False.elim (same h)
          · exact False.elim (lt_asymm greater (ordered_keys_below order.2.1 key h))
          · exact h
        obtain ⟨u',child⟩ := iu ⟨hu,ordered_global_of_bounded order.2.2⟩ member
        obtain ⟨after,repair⟩ := delete_repair_right_exists root r l u u' hl el eu (child.level_bounds hu)
        exact ⟨after,.right greater child repair⟩

/-- The alternative binary-node choice is executable as well, not merely
an unreachable constructor in the deletion relation. -/
theorem Delete.predecessor_exists {key r l u} (valid : WAVL (.node key r l u))
    (ln : l≠.nil) (un : u≠.nil) :
    ∃ replacement l' after,ExtractMax l replacement l' ∧
      DeleteRepair replacement r l' u after ∧ Delete (.node key r l u) key after := by
  cases valid.1 with
  | node hl hu el eu leaf =>
    obtain ⟨replacement,l',extract⟩ := ExtractMax.exists l hl ln
    obtain ⟨after,repair⟩ := delete_repair_left_exists replacement r l l' u hu el eu (ExtractMax.level_bounds extract hl)
    exact ⟨replacement,l',after,extract,repair,.predecessor ln un extract repair⟩

end WAVLTree.Full
