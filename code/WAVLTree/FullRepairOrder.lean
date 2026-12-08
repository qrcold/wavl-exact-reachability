import WAVLTree.FullRepairRank

namespace WAVLTree.Full

theorem rotate_right_ordered {lo hi : Option Rat} {k x : Rat} {r s p q : Nat} {a b c : Tree}
    (order : Ordered lo hi (.node k r (.node x s a b) c)) :
    Ordered lo hi (.node x p a (.node k q b c)) := by
  obtain ⟨hk,⟨hx,ha,hb⟩,hc⟩ := order
  have xk : x<k := hx.2 k rfl
  refine ⟨⟨hx.1,?_⟩,ha,⟨⟨?_,hk.2⟩,hb,hc⟩⟩
  · intro z hz; exact lt_trans xk (hk.2 z hz)
  · intro z hz; cases hz; exact xk

theorem rotate_left_ordered {lo hi : Option Rat} {k y : Rat} {r s p q : Nat} {a b c : Tree}
    (order : Ordered lo hi (.node k r a (.node y s b c))) :
    Ordered lo hi (.node y p (.node k q a b) c) := by
  obtain ⟨hk,ha,⟨hy,hb,hc⟩⟩ := order
  have ky : k<y := hy.1 k rfl
  refine ⟨⟨?_,hy.2⟩,⟨⟨hk.1,?_⟩,ha,hb⟩,hc⟩
  · intro z hz; exact lt_trans (hk.1 z hz) ky
  · intro z hz; cases hz; exact ky

theorem rotate_lr_ordered {lo hi : Option Rat} {k x y : Rat} {r s t p q z : Nat} {a b c d : Tree}
    (order : Ordered lo hi (.node k r (.node x s a (.node y t b c)) d)) :
    Ordered lo hi (.node y p (.node x q a b) (.node k z c d)) := by
  have first : Ordered lo hi (.node k r (.node y p (.node x q a b) c) d) := by
    exact ⟨order.1,rotate_left_ordered order.2.1,order.2.2⟩
  exact rotate_right_ordered first

theorem rotate_rl_ordered {lo hi : Option Rat} {k y v : Rat} {r s t p q z : Nat} {a b c d : Tree}
    (order : Ordered lo hi (.node k r a (.node y s (.node v t b c) d))) :
    Ordered lo hi (.node v p (.node k q a b) (.node y z c d)) := by
  have first : Ordered lo hi (.node k r a (.node v p b (.node y z c d))) := by
    exact ⟨order.1,order.2.1,rotate_right_ordered order.2.2⟩
  exact rotate_left_ordered first

theorem demotedParent_ordered {lo hi : Option Rat} {k : Rat} {r s : Nat} {l u : Tree}
    (order : Ordered lo hi (.node k s l u)) : Ordered lo hi (demotedParent k r l u) := by
  unfold demotedParent
  split
  · next h => rcases h with ⟨rfl,rfl⟩; exact order
  · exact order

theorem InsertRepair.ordered {k r l u result} (step : InsertRepair k r l u result) :
    ∀ lo hi, Ordered lo hi (.node k r l u) → Ordered lo hi result := by
  induction step with
  | stop h => exact fun _ _ order => order
  | promote h => exact fun _ _ order => order
  | single a b c => exact fun _ _ order => rotate_right_ordered order
  | double a b => exact fun _ _ order => rotate_lr_ordered order
  | mirror step ih =>
    intro lo hi order
    have original := order.mirror
    simp only [mirrorTree,mirrorTree_involutive,neg_neg] at original
    have result := (ih _ _ original).mirror
    simpa using result

theorem DeleteRepair.ordered {k r l u result} (step : DeleteRepair k r l u result) :
    ∀ lo hi, Ordered lo hi (.node k r l u) → Ordered lo hi result := by
  induction step with
  | special => exact fun _ _ order => order
  | stop h => exact fun _ _ order => order
  | demote h => exact fun _ _ order => order
  | doubleDemote a b c => exact fun _ _ order => order
  | @single k y r a b c deficient outer =>
    intro lo hi order
    have rotated : Ordered lo hi (.node y (r+2) (.node k (r+1) a b) c) := rotate_left_ordered order
    exact ⟨rotated.1,demotedParent_ordered rotated.2.1,rotated.2.2⟩
  | double a b => exact fun _ _ order => rotate_rl_ordered order
  | mirror step ih =>
    intro lo hi order
    have original := order.mirror
    simp only [mirrorTree,mirrorTree_involutive,neg_neg] at original
    have result := (ih _ _ original).mirror
    simpa using result

theorem InsertRepair.keys {k r l u result} (step : InsertRepair k r l u result) (q : Rat) :
    q∈WAVLTree.keys result ↔ q∈WAVLTree.keys (.node k r l u) := by
  induction step generalizing q with
  | stop h => rfl
  | promote h => rfl
  | single a b c => simp [WAVLTree.keys,or_comm,or_left_comm,or_assoc]
  | double a b => simp [WAVLTree.keys,or_comm,or_left_comm,or_assoc]
  | @mirror k r l u result step ih =>
    change q∈WAVLTree.keys (mirrorTree result) ↔ q∈WAVLTree.keys (mirrorTree (.node k r l u))
    simpa only [WAVLTree.mem_keys_mirror] using ih (-q)

theorem DeleteRepair.keys {k r l u result} (step : DeleteRepair k r l u result) (q : Rat) :
    q∈WAVLTree.keys result ↔ q∈WAVLTree.keys (.node k r l u) := by
  induction step generalizing q with
  | special => rfl
  | stop h => rfl
  | demote h => rfl
  | doubleDemote a b c => rfl
  | single a b =>
    simp only [demotedParent]
    split <;> simp_all [WAVLTree.keys,or_comm,or_left_comm,or_assoc]
  | double a b => simp [WAVLTree.keys,or_comm,or_left_comm,or_assoc]
  | @mirror k r l u result step ih =>
    change q∈WAVLTree.keys (mirrorTree result) ↔ q∈WAVLTree.keys (mirrorTree (.node k r l u))
    simpa only [WAVLTree.mem_keys_mirror] using ih (-q)

end WAVLTree.Full
