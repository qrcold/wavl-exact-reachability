import WAVLTree.Basic

namespace WAVLTree

def auxKeys (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) : Tree → List Rat
  | .nil => [aux lo hi]
  | .node key _ l r =>
      auxKeys aux lo (some key) l ++ auxKeys aux (some key) hi r

private theorem rat_lt_trans_aux {a b c : Rat}
    (hab : a < b) (hbc : b < c) : a < c := by
  apply (Rat.lt_iff_le_and_not_ge).2
  constructor
  · exact Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  · intro hca
    exact (Rat.lt_iff_le_and_not_ge.mp hab).2
      (Rat.le_trans (Rat.le_of_lt hbc) hca)

private theorem rat_lt_asymm_aux {a b : Rat}
    (hab : a < b) (hba : b < a) : False :=
  (Rat.lt_iff_le_and_not_ge.mp hab).2 (Rat.le_of_lt hba)

private theorem within_left_outer {lo hi : Option Rat} {root key : Rat}
    (hkey : keyWithin lo (some root) key)
    (hroot : keyWithin lo hi root) : keyWithin lo hi key := by
  constructor
  · exact hkey.1
  · intro upper hu
    exact rat_lt_trans_aux (hkey.2 root rfl) (hroot.2 upper hu)

private theorem within_right_outer {lo hi : Option Rat} {root key : Rat}
    (hkey : keyWithin (some root) hi key)
    (hroot : keyWithin lo hi root) : keyWithin lo hi key := by
  constructor
  · intro lower hl
    exact rat_lt_trans_aux (hroot.1 lower hl) (hkey.1 root rfl)
  · exact hkey.2

theorem auxKeys_within (aux : Option Rat → Option Rat → Rat)
    {lo hi : Option Rat} {t : Tree}
    (hordered : Ordered lo hi t) (haux : AuxGood aux lo hi t) :
    ∀ key, key ∈ auxKeys aux lo hi t → keyWithin lo hi key := by
  induction t generalizing lo hi with
  | nil =>
      intro key hmem
      simp only [auxKeys, List.mem_singleton] at hmem
      subst key
      exact haux
  | node root rank l r ihl ihr =>
      rcases hordered with ⟨hroot, hlo, hro⟩
      rcases haux with ⟨hal, har⟩
      intro key hmem
      simp only [auxKeys, List.mem_append] at hmem
      rcases hmem with hleft | hright
      · exact within_left_outer (ihl hlo hal key hleft) hroot
      · exact within_right_outer (ihr hro har key hright) hroot

theorem auxKeys_disjoint (aux : Option Rat → Option Rat → Rat)
    {lo hi : Option Rat} {t : Tree}
    (hordered : Ordered lo hi t) (haux : AuxGood aux lo hi t) :
    ∀ key, key ∈ auxKeys aux lo hi t → key ∉ keys t := by
  induction t generalizing lo hi with
  | nil =>
      intro key hmem hkey
      cases hkey
  | node root rank l r ihl ihr =>
      rcases hordered with ⟨hroot, hlo, hro⟩
      rcases haux with ⟨hal, har⟩
      intro key hmem hkey
      simp only [auxKeys, List.mem_append] at hmem
      simp only [keys, List.mem_cons, List.mem_append] at hkey
      rcases hmem with hleft | hright
      · have hkeyBelow : key < root :=
          (auxKeys_within aux hlo hal key hleft).2 root rfl
        rcases hkey with hrootKey | hleftKey | hrightKey
        · subst key
          exact rat_lt_asymm_aux hkeyBelow hkeyBelow
        · exact ihl hlo hal key hleft hleftKey
        · exact rat_lt_asymm_aux hkeyBelow
            (ordered_keys_above hro key hrightKey)
      · have hkeyAbove : root < key :=
          (auxKeys_within aux hro har key hright).1 root rfl
        rcases hkey with hrootKey | hleftKey | hrightKey
        · subst key
          exact rat_lt_asymm_aux hkeyAbove hkeyAbove
        · exact rat_lt_asymm_aux
            (ordered_keys_below hlo key hleftKey) hkeyAbove
        · exact ihr hro har key hright hrightKey

end WAVLTree
