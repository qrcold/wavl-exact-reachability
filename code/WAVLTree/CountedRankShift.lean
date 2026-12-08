import WAVLTree.CountedRankShiftBranches

/-! Mutual strong induction for exact rank shift. The induction measure is
`level`, equal to the paper rank plus one for every nonempty AVL tree. -/

namespace WAVLTree.Counted

theorem rank_shift_specs (t : Tree) (hT : AVL t) :
    DownSpec t ∧ UpSpec t := by
  suffices h : ∀ n (u : Tree), level u = n → AVL u →
      DownSpec u ∧ UpSpec u from h (level t) t rfl hT
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro u hlevel hAVL
      cases u with
      | nil => exact ⟨down_spec_nil, up_spec_nil⟩
      | node root r l right =>
          have hleftValid : AVL l := avl_left_valid hAVL
          have hrightValid : AVL right := avl_right_valid hAVL
          have hedges : edge (r + 1) l ∧ edge (r + 1) right ∧
              (level l + 1 = r + 1 ∨ level right + 1 = r + 1) := by
            cases hAVL.1 with
            | node hl hr el er one => exact ⟨el, er, one⟩
          rcases hedges with ⟨hel, her, hone⟩
          have hleftLt : level l < n := by
            unfold edge at hel
            simp only [level] at hlevel
            omega
          have hrightLt : level right < n := by
            unfold edge at her
            simp only [level] at hlevel
            omega
          have hleftSpecs := ih (level l) hleftLt l rfl hleftValid
          have hrightSpecs := ih (level right) hrightLt right rfl hrightValid
          by_cases hzero : r = 0
          · rw [hzero] at hel her hlevel hAVL ⊢
            have hll : level l = 0 := by
              unfold edge at hel
              omega
            have hrl : level right = 0 := by
              unfold edge at her
              omega
            have heql := level_zero_nil hll
            have heqr := level_zero_nil hrl
            subst l
            subst right
            exact ⟨down_spec_leaf root, up_spec_leaf root⟩
          have hr : 1 ≤ r := by omega
          rcases hel with hel1 | hel2
          · rcases her with her1 | her2
            · have htruncValid : AVL (truncate l) :=
                truncate_valid hleftValid
              have htruncLt : level (truncate l) < n := by
                have ht := truncate_level l
                omega
              have htruncSpecs := ih (level (truncate l)) htruncLt
                (truncate l) rfl htruncValid
              exact ⟨both11_downSpec hr hAVL (by omega) (by omega)
                  hleftSpecs.1 hrightSpecs.1 htruncSpecs.1 htruncSpecs.2,
                both11_upSpec hr hAVL (by omega) (by omega)
                  hleftSpecs.2 hrightSpecs.2⟩
            · exact ⟨mixed12_downSpec hr hAVL (by omega) her2
                  hleftSpecs.1 hrightSpecs.1,
                mixed12_upSpec hr hAVL (by omega) her2
                  hleftSpecs.2 hrightSpecs.2⟩
          · rcases her with her1 | her2
            · exact ⟨mixed21_downSpec hr hAVL hel2 (by omega)
                  hleftSpecs.1 hrightSpecs.1,
                mixed21_upSpec hr hAVL hel2 (by omega)
                  hleftSpecs.2 hrightSpecs.2⟩
            · omega

theorem downSpec_avl {t : Tree} (h : AVL t) : DownSpec t :=
  (rank_shift_specs t h).1

theorem upSpec_avl {t : Tree} (h : AVL t) : UpSpec t :=
  (rank_shift_specs t h).2

end WAVLTree.Counted
