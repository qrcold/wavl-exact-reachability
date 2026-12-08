import WAVLTree.FullUpdates

namespace WAVLTree.Full

theorem Insert.rank_valid {before after key} (run : Insert before key after) :
    RankWAVL before → RankWAVL after := by
  induction run with
  | raw key => intro _; exact .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by simp)
  | left hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      apply repair.rank_valid (ih hl) hu
      intro ln _
      exact False.elim (child.result_nonempty ln)
  | right hk child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf =>
      apply repair.rank_valid hl (ih hu)
      intro _ un
      exact False.elim (child.result_nonempty un)

theorem Insert.ordered {before after key} (run : Insert before key after) :
    ∀ lo hi, Ordered lo hi before → keyWithin lo hi key → Ordered lo hi after := by
  induction run with
  | raw key => intro lo hi _ within; exact ⟨within,trivial,trivial⟩
  | @left key root r l l' u result hk child repair ih =>
    intro lo hi order within
    apply repair.ordered lo hi
    refine ⟨order.1,ih lo (some root) order.2.1 ⟨within.1,?_⟩,order.2.2⟩
    intro b hb; cases hb; exact hk
  | @right key root r l u u' result hk child repair ih =>
    intro lo hi order within
    apply repair.ordered lo hi
    refine ⟨order.1,order.2.1,ih (some root) hi order.2.2 ⟨?_,within.2⟩⟩
    intro a ha; cases ha; exact hk

theorem Insert.key_effect {before after key} (run : Insert before key after) (q : Rat) :
    q∈keys after ↔ q=key ∨ q∈keys before := by
  induction run with
  | raw key => simp [keys]
  | left hk child repair ih => rw [repair.keys]; simp only [keys,List.mem_cons,List.mem_append,ih]; tauto
  | right hk child repair ih => rw [repair.keys]; simp only [keys,List.mem_cons,List.mem_append,ih]; tauto

theorem Insert.fresh {before after key} (run : Insert before key after) :
    ∀ lo hi, Ordered lo hi before → key∉keys before := by
  induction run with
  | raw key => simp [keys]
  | @left key root r l l' u result hk child repair ih =>
    intro lo hi order mem
    simp only [keys,List.mem_cons,List.mem_append] at mem
    rcases mem with equal|left|right
    · exact (ne_of_lt hk) equal
    · exact ih _ _ order.2.1 left
    · exact (lt_asymm hk) (ordered_keys_above order.2.2 key right)
  | @right key root r l u u' result hk child repair ih =>
    intro lo hi order mem
    simp only [keys,List.mem_cons,List.mem_append] at mem
    rcases mem with equal|left|right
    · exact (ne_of_gt hk) equal
    · exact (lt_asymm hk) (ordered_keys_below order.2.1 key left)
    · exact ih _ _ order.2.2 right

theorem ExtractMin.rank_valid {before after key} (run : ExtractMin before key after) :
    RankWAVL before → RankWAVL after := by
  induction run with
  | here key r u => intro valid; cases valid with | node hl hu el eu leaf => exact hu
  | left child repair ih =>
    intro valid
    cases valid with
    | node hl hu el eu leaf => exact repair.rank_valid (ih hl) hu

theorem ExtractMax.rank_valid {before after key} (run : ExtractMax before key after)
    (valid : RankWAVL before) : RankWAVL after := by
  exact (rank_mirror_iff after).mp (ExtractMin.rank_valid run valid.mirror)

theorem ExtractMin.ordered {before after key} (run : ExtractMin before key after) :
    ∀ lo hi, Ordered lo hi before → keyWithin lo hi key ∧ Ordered (some key) hi after := by
  induction run with
  | here key r u => intro lo hi order; exact ⟨order.1,order.2.2⟩
  | @left root r l u key l' result child repair ih =>
    intro lo hi order
    obtain ⟨within,remaining⟩ := ih lo (some root) order.2.1
    have lower : key<root := within.2 root rfl
    refine ⟨⟨within.1,?_⟩,repair.ordered _ _ ⟨⟨?_,order.1.2⟩,remaining,order.2.2⟩⟩
    · intro b hb; exact lt_trans lower (order.1.2 b hb)
    · intro a ha; cases ha; exact lower

theorem ExtractMax.ordered {before after key} (run : ExtractMax before key after)
    {lo hi} (order : Ordered lo hi before) : keyWithin lo hi key ∧ Ordered lo (some key) after := by
  obtain ⟨within,remaining⟩ := ExtractMin.ordered run _ _ order.mirror
  refine ⟨(keyWithin_mirror lo hi key).mp within,?_⟩
  have reflected := remaining.mirror
  simpa [mirrorBound] using reflected

theorem ordered_upper_increase {lo : Option Rat} {a b : Rat} {t : Tree}
    (order : Ordered lo (some a) t) (less : a<b) : Ordered lo (some b) t := by
  induction t generalizing lo with
  | nil => trivial
  | node k r l u il iu =>
    refine ⟨⟨order.1.1,?_⟩,order.2.1,iu order.2.2⟩
    intro z hz; cases hz; exact lt_trans (order.1.2 a rfl) less

theorem ordered_lower_decrease {hi : Option Rat} {a b : Rat} {t : Tree}
    (order : Ordered (some b) hi t) (less : a<b) : Ordered (some a) hi t := by
  induction t generalizing hi with
  | nil => trivial
  | node k r l u il iu =>
    refine ⟨⟨?_,order.1.2⟩,il order.2.1,order.2.2⟩
    intro z hz; cases hz; exact lt_trans less (order.1.1 b rfl)

theorem ordered_lower_bound {lo hi : Option Rat} {b : Rat} {t : Tree}
    (order : Ordered (some b) hi t) (below : ∀ a,lo=some a → a<b) : Ordered lo hi t := by
  induction t generalizing hi with
  | nil => trivial
  | node k r l u il iu =>
    refine ⟨⟨?_,order.1.2⟩,il order.2.1,order.2.2⟩
    intro a ha; exact lt_trans (below a ha) (order.1.1 b rfl)

theorem ordered_upper_bound {lo hi : Option Rat} {b : Rat} {t : Tree}
    (order : Ordered lo (some b) t) (above : ∀ a,hi=some a → b<a) : Ordered lo hi t := by
  induction t generalizing lo with
  | nil => trivial
  | node k r l u il iu =>
    refine ⟨⟨order.1.1,?_⟩,order.2.1,iu order.2.2⟩
    intro a ha; exact lt_trans (order.1.2 b rfl) (above a ha)

theorem Delete.rank_valid {before after key} (run : Delete before key after) :
    RankWAVL before → RankWAVL after := by
  induction run with
  | spliceLeft key r u => intro valid; cases valid with | node hl hu el eu leaf => exact hu
  | spliceRight key r l => intro valid; cases valid with | node hl hu el eu leaf => exact hl
  | left hk child repair ih =>
    intro valid; cases valid with | node hl hu el eu leaf => exact repair.rank_valid (ih hl) hu
  | right hk child repair ih =>
    intro valid; cases valid with | node hl hu el eu leaf => exact repair.rank_valid hl (ih hu)
  | successor ln un extract repair =>
    intro valid; cases valid with | node hl hu el eu leaf => exact repair.rank_valid hl (extract.rank_valid hu)
  | predecessor ln un extract repair =>
    intro valid; cases valid with | node hl hu el eu leaf => exact repair.rank_valid (ExtractMax.rank_valid extract hl) hu

theorem Delete.ordered {before after key} (run : Delete before key after) :
    ∀ lo hi, Ordered lo hi before → Ordered lo hi after := by
  induction run with
  | spliceLeft key r u =>
    intro lo hi order
    exact ordered_lower_bound order.2.2 order.1.1
  | spliceRight key r l =>
    intro lo hi order
    exact ordered_upper_bound order.2.1 order.1.2
  | left hk child repair ih =>
    intro lo hi order; exact repair.ordered _ _ ⟨order.1,ih _ _ order.2.1,order.2.2⟩
  | right hk child repair ih =>
    intro lo hi order; exact repair.ordered _ _ ⟨order.1,order.2.1,ih _ _ order.2.2⟩
  | @successor key replacement r l u u' result ln un extract repair =>
    intro lo hi order
    obtain ⟨within,remaining⟩ := extract.ordered (some key) hi order.2.2
    have less : key<replacement := within.1 key rfl
    apply repair.ordered lo hi
    refine ⟨⟨?_,within.2⟩,ordered_upper_increase order.2.1 less,remaining⟩
    intro a ha; exact lt_trans (order.1.1 a ha) less
  | @predecessor key replacement r l u l' result ln un extract repair =>
    intro lo hi order
    obtain ⟨within,remaining⟩ := ExtractMax.ordered extract order.2.1
    have less : replacement<key := within.2 key rfl
    apply repair.ordered lo hi
    refine ⟨⟨within.1,?_⟩,remaining,ordered_lower_decrease order.2.2 less⟩
    intro b hb; exact lt_trans less (order.1.2 b hb)

end WAVLTree.Full
