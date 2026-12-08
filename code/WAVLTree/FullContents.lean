import WAVLTree.FullEmbedding

namespace WAVLTree.Full

theorem ExtractMin.contents {before after key} (run : ExtractMin before key after) :
    ∀ lo hi,Ordered lo hi before → key∈keys before ∧
      ∀ q : Rat,q∈keys after ↔ q∈keys before ∧ q≠key := by
  induction run with
  | here key r u =>
    intro lo hi order
    refine ⟨by simp [keys],?_⟩
    intro q
    simp only [keys,List.nil_append,List.mem_cons]
    constructor
    · intro mem
      exact ⟨Or.inr mem,ne_of_gt (ordered_keys_above order.2.2 q mem)⟩
    · rintro ⟨equal|mem,neq⟩
      · exact False.elim (neq equal)
      · exact mem
  | @left root r l u key l' result child repair ih =>
    intro lo hi order
    obtain ⟨present,effect⟩:=ih _ _ order.2.1
    have lower : key<root := (child.ordered _ _ order.2.1).1.2 root rfl
    have absent : key∉keys u := by
      intro h; exact lt_asymm lower (ordered_keys_above order.2.2 key h)
    refine ⟨by simp [keys,present],?_⟩
    intro q
    rw [repair.keys]
    simp only [keys,List.mem_cons,List.mem_append,effect q]
    by_cases eq : q=key
    · subst q; simp [ne_of_lt lower,absent]
    · tauto

theorem ExtractMax.contents {before after key} (run : ExtractMax before key after)
    {lo hi} (order : Ordered lo hi before) : key∈keys before ∧
      ∀ q : Rat,q∈keys after ↔ q∈keys before ∧ q≠key := by
  obtain ⟨present,effect⟩:=ExtractMin.contents run _ _ order.mirror
  refine ⟨by simpa using present,?_⟩
  intro q
  have ne : (-q≠-key) ↔ q≠key := by
    constructor
    · intro h eq; exact h (congrArg Neg.neg eq)
    · intro h eq; apply h; simpa using congrArg Neg.neg eq
  simpa only [mem_keys_mirror,neg_neg,ne] using effect (-q)

theorem Delete.contents {before after key} (run : Delete before key after) :
    ∀ lo hi,Ordered lo hi before → key∈keys before ∧
      ∀ q : Rat,q∈keys after ↔ q∈keys before ∧ q≠key := by
  induction run with
  | spliceLeft key r u => exact ExtractMin.contents (.here key r u)
  | spliceRight key r l =>
    intro lo hi order
    refine ⟨by simp [keys],?_⟩
    intro q
    simp only [keys,List.append_nil,List.mem_cons]
    constructor
    · intro mem
      exact ⟨Or.inr mem,ne_of_lt (ordered_keys_below order.2.1 q mem)⟩
    · rintro ⟨equal|mem,neq⟩
      · exact False.elim (neq equal)
      · exact mem
  | @left key root r l l' u result less child repair ih =>
    intro lo hi order
    obtain ⟨present,effect⟩:=ih _ _ order.2.1
    have absent : key∉keys u := by intro h; exact lt_asymm less (ordered_keys_above order.2.2 key h)
    refine ⟨by simp [keys,present],?_⟩
    intro q
    rw [repair.keys]
    simp only [keys,List.mem_cons,List.mem_append,effect q]
    by_cases eq : q=key
    · subst q; simp [ne_of_lt less,absent]
    · tauto
  | @right key root r l u u' result greater child repair ih =>
    intro lo hi order
    obtain ⟨present,effect⟩:=ih _ _ order.2.2
    have absent : key∉keys l := by intro h; exact lt_asymm greater (ordered_keys_below order.2.1 key h)
    refine ⟨by simp [keys,present],?_⟩
    intro q
    rw [repair.keys]
    simp only [keys,List.mem_cons,List.mem_append,effect q]
    by_cases eq : q=key
    · subst q; simp [ne_of_gt greater,absent]
    · tauto
  | @successor key replacement r l u u' result ln un extract repair =>
    intro lo hi order
    obtain ⟨present,effect⟩:=extract.contents _ _ order.2.2
    have greater : key<replacement := (extract.ordered _ _ order.2.2).1.1 key rfl
    have absentL : key∉keys l := by intro h; exact lt_irrefl key (ordered_keys_below order.2.1 key h)
    have absentU : key∉keys u := by intro h; exact lt_irrefl key (ordered_keys_above order.2.2 key h)
    refine ⟨by simp [keys],?_⟩
    intro q
    rw [repair.keys]
    simp only [keys,List.mem_cons,List.mem_append,effect q]
    by_cases eq : q=key
    · subst q; simp [ne_of_lt greater,absentL,absentU]
    by_cases eq' : q=replacement
    · subst q; simp [present,ne_of_gt greater]
    · tauto
  | @predecessor key replacement r l u l' result ln un extract repair =>
    intro lo hi order
    obtain ⟨present,effect⟩:=ExtractMax.contents extract order.2.1
    have lower : replacement<key := (ExtractMax.ordered extract order.2.1).1.2 key rfl
    have absentL : key∉keys l := by intro h; exact lt_irrefl key (ordered_keys_below order.2.1 key h)
    have absentU : key∉keys u := by intro h; exact lt_irrefl key (ordered_keys_above order.2.2 key h)
    refine ⟨by simp [keys],?_⟩
    intro q
    rw [repair.keys]
    simp only [keys,List.mem_cons,List.mem_append,effect q]
    by_cases eq : q=key
    · subst q; simp [ne_of_gt lower,absentL,absentU]
    by_cases eq' : q=replacement
    · subst q; simp [present,ne_of_lt lower]
    · tauto

end WAVLTree.Full
