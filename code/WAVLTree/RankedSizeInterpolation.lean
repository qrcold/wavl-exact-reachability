import WAVLTree.ThresholdSpaceFamily

namespace WAVLTree

/-! Target-tree interpolation only. No update operation or construction program
is changed. Every witness satisfies the original rank and Ordered predicates. -/
def RankedSlots (h slots : Nat) : Prop :=
  ∀ lo hi, ValidInterval lo hi →
    ∃ t, RankWAVL t ∧ Ordered lo hi t ∧ level t = h ∧ size t + 1 = slots

theorem perfectAVL_slots (h : Nat) : RankedSlots h (2 ^ h) := by
  intro lo hi hv
  exact ⟨perfectAVL h lo hi, rankAVL_wavl (perfectAVL_rank _ _ _),
    perfectAVL_ordered _ hv, perfectAVL_level _ _ _, perfectAVL_size _ _ _⟩

theorem unary_slots : RankedSlots 2 3 := by
  intro lo hi hv
  let key := freshAux lo hi
  have hk := freshAux_within hv
  have hvleft : ValidInterval lo (some key) := by
    intro a b ha hb; cases hb; exact hk.1 a ha
  let l := perfectAVL 1 lo (some key)
  have hl : RankAVL l := perfectAVL_rank _ _ _
  have hlevel : level l = 1 := perfectAVL_level _ _ _
  have hsize : size l + 1 = 2 := perfectAVL_size _ _ _
  have ha : RankAVL (.node key 1 l .nil) :=
    .node hl .nil (Or.inl (by rw [hlevel])) (Or.inr rfl) (Or.inl (by rw [hlevel]))
  refine ⟨.node key 1 l .nil, rankAVL_wavl ha,
    ⟨hk, perfectAVL_ordered _ hvleft, trivial⟩, rfl, ?_⟩
  simp only [size]
  omega

theorem RankedSlots.join {h hl hr nl nr : Nat}
    (sl : RankedSlots hl nl) (sr : RankedSlots hr nr)
    (hpos : 0 < h) (hlpos : 0 < hl)
    (el : hl + 1 = h ∨ hl + 2 = h) (er : hr + 1 = h ∨ hr + 2 = h) :
    RankedSlots h (nl + nr) := by
  intro lo hi hv
  let key := freshAux lo hi
  have hk := freshAux_within hv
  have hvl : ValidInterval lo (some key) := by
    intro a b ha hb; cases hb; exact hk.1 a ha
  have hvr : ValidInterval (some key) hi := by
    intro a b ha hb; cases ha; exact hk.2 b hb
  obtain ⟨l, hrl, hol, hll, hsl⟩ := sl lo (some key) hvl
  obtain ⟨r, hrr, hor, hlr, hsr⟩ := sr (some key) hi hvr
  have hh : h - 1 + 1 = h := by omega
  have ell : edge (h - 1 + 1) l := by unfold edge; rw [hll, hh]; exact el
  have err : edge (h - 1 + 1) r := by unfold edge; rw [hlr, hh]; exact er
  have hguard : l = .nil → r = .nil → h - 1 = 0 := by
    intro hnil
    rw [hnil] at hll
    simp only [level] at hll
    omega
  refine ⟨.node key (h - 1) l r, .node hrl hrr ell err hguard,
    ⟨hk, hol, hor⟩, hh, ?_⟩
  simp only [size]
  omega

theorem level_three_slots (slots : Nat) (hlo : 4 ≤ slots) (hhi : slots ≤ 8) :
    RankedSlots 3 slots := by
  have hh : slots = 4 ∨ slots = 5 ∨ slots = 6 ∨ slots = 7 ∨ slots = 8 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact (perfectAVL_slots 1).join (perfectAVL_slots 1) (by decide) (by decide)
      (Or.inr rfl) (Or.inr rfl)
  · exact unary_slots.join (perfectAVL_slots 1) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl)
  · exact (perfectAVL_slots 2).join (perfectAVL_slots 1) (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl)
  · exact unary_slots.join (perfectAVL_slots 2) (by decide) (by decide)
      (Or.inl rfl) (Or.inl rfl)
  · exact perfectAVL_slots 3

/-! A sufficient interval, intentionally not claiming the minimum possible size.
For h≥1 every slot count between 2^(floor(h/2)+1) and 2^h is realizable. -/
theorem rankedSlots_interpolate (h slots : Nat) (hpos : 0 < h)
    (hlo : 2 ^ (h / 2 + 1) ≤ slots) (hhi : slots ≤ 2 ^ h) :
    RankedSlots h slots := by
  induction h using Nat.strongRecOn generalizing slots with
  | ind h ih =>
      by_cases h1 : h = 1
      · subst h
        have hs : slots = 2 := by simpa using (show slots = 2 by omega)
        subst slots
        exact perfectAVL_slots 1
      by_cases h2 : h = 2
      · subst h
        have hs : slots = 4 := by omega
        subst slots
        exact perfectAVL_slots 2
      by_cases h3 : h = 3
      · subst h
        exact level_three_slots slots hlo hhi
      have hge : 4 ≤ h := by omega
      by_cases hcut : slots ≤ 2 ^ (h - 1)
      · have hemin : 2 * 2 ^ ((h - 2) / 2 + 1) = 2 ^ (h / 2 + 1) := by
          have he : h / 2 + 1 = ((h - 2) / 2 + 1) + 1 := by omega
          rw [he, Nat.pow_succ]
          omega
        have hemax : 2 * 2 ^ (h - 2) = 2 ^ (h - 1) := by
          have he : h - 1 = (h - 2) + 1 := by omega
          rw [he, Nat.pow_succ]
          omega
        have bl : 2 ^ ((h - 2) / 2 + 1) ≤ slots / 2 := by omega
        have br : 2 ^ ((h - 2) / 2 + 1) ≤ slots - slots / 2 := by omega
        have ul : slots / 2 ≤ 2 ^ (h - 2) := by omega
        have ur : slots - slots / 2 ≤ 2 ^ (h - 2) := by omega
        have sl := ih (h - 2) (by omega) (slots / 2) (by omega) bl ul
        have sr := ih (h - 2) (by omega) (slots - slots / 2) (by omega) br ur
        have hj := sl.join sr hpos (by omega) (Or.inr (by omega)) (Or.inr (by omega))
        have he : slots / 2 + (slots - slots / 2) = slots := by omega
        rw [he] at hj
        exact hj
      · have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show (h - 1) / 2 + 1 ≤ h - 2 by omega)
        have hemin : 2 * 2 ^ (h - 2) = 2 ^ (h - 1) := by
          have he : h - 1 = (h - 2) + 1 := by omega
          rw [he, Nat.pow_succ]
          omega
        have hemax : 2 * 2 ^ (h - 1) = 2 ^ h := by
          have he : h = (h - 1) + 1 := by omega
          calc
            _ = 2 ^ ((h - 1) + 1) := by rw [Nat.pow_succ]; omega
            _ = 2 ^ h := by rw [← he]
        have bl : 2 ^ ((h - 1) / 2 + 1) ≤ slots / 2 := by omega
        have br : 2 ^ ((h - 1) / 2 + 1) ≤ slots - slots / 2 := by omega
        have ul : slots / 2 ≤ 2 ^ (h - 1) := by omega
        have ur : slots - slots / 2 ≤ 2 ^ (h - 1) := by omega
        have sl := ih (h - 1) (by omega) (slots / 2) (by omega) bl ul
        have sr := ih (h - 1) (by omega) (slots - slots / 2) (by omega) br ur
        have hj := sl.join sr hpos (by omega) (Or.inl (by omega)) (Or.inl (by omega))
        have he : slots / 2 + (slots - slots / 2) = slots := by omega
        rw [he] at hj
        exact hj

end WAVLTree
