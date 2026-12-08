import WAVLTree.ShortestDistance
import WAVLTree.MirrorUpdates
import WAVLTree.LengthRecipe

namespace WAVLTree

/-! Small certificates use only the constructors of the unchanged update
relations. The local tactics discharge concrete branch guards by reduction. -/

local macro "concreteWAVL" : tactic => `(tactic| (
  constructor
  · repeat' first | exact RankWAVL.nil | apply RankWAVL.node
    all_goals decide
  · dsimp +zetaDelta [Ordered, keyWithin] <;> decide))

private abbrev exLeaf (k : Rat) : Tree := .node k 0 .nil .nil

abbrev smallest22Example : Tree := .node 0 2 (exLeaf (-1)) (exLeaf 1)

def smallest22Ops : List Operation :=
  [.insert 0, .insert (-1), .insert 1, .insert (-2), .delete (-2)]

theorem smallest22Example_valid : WAVL smallest22Example := by concreteWAVL

/-- Four insertions and one ordinary leaf deletion create the smallest
non-AVL target. Every intermediate state is a legal ordered WAVL tree. -/
theorem smallest22_five_updates :
    ∃ ev, ValidNoRotationRun .nil smallest22Ops smallest22Example ev := by
  let t₁ := exLeaf 0
  let t₂ := Tree.node 0 1 (exLeaf (-1)) .nil
  let t₃ := Tree.node 0 1 (exLeaf (-1)) (exLeaf 1)
  let t₄ := Tree.node 0 2 (.node (-1) 1 (exLeaf (-2)) .nil) (exLeaf 1)
  have s₁ : ∃ ev, ValidNoRotationStep .nil (.insert 0) t₁ ev := by
    exact ⟨_, ⟨.insert (.raw 0), by concreteWAVL, by concreteWAVL⟩⟩
  have s₂ : ∃ ev, ValidNoRotationStep t₁ (.insert (-1)) t₂ ev := by
    exact ⟨_, ⟨.insert (NoRotationInsert.leftPromote (by decide)
      (NoRotationInsert.raw (-1)) (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₃ : ∃ ev, ValidNoRotationStep t₂ (.insert 1) t₃ ev := by
    exact ⟨_, ⟨.insert (NoRotationInsert.rightStop (by decide)
      (NoRotationInsert.raw 1) (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₄ : ∃ ev, ValidNoRotationStep t₃ (.insert (-2)) t₄ ev := by
    exact ⟨_, ⟨.insert (NoRotationInsert.leftPromote (by decide)
      (NoRotationInsert.leftPromote (by decide) (NoRotationInsert.raw (-2)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₅ : ∃ ev, ValidNoRotationStep t₄ (.delete (-2)) smallest22Example ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.leftSpecial (by decide) (NoRotationDelete.raw (-2)) (by decide))
      (by decide)), by concreteWAVL, smallest22Example_valid⟩⟩
  obtain ⟨e₁, h₁⟩ := s₁
  obtain ⟨e₂, h₂⟩ := s₂
  obtain ⟨e₃, h₃⟩ := s₃
  obtain ⟨e₄, h₄⟩ := s₄
  obtain ⟨e₅, h₅⟩ := s₅
  exact ⟨_, .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄
    (.cons h₅ (.nil smallest22Example_valid)))))⟩

theorem smallest22_shortestDistance : shortestDistance smallest22Example = 5 := by
  obtain ⟨ev, hr⟩ := smallest22_five_updates
  have upper := shortestDistance_le_run smallest22Example_valid hr
  have lower := shortestDistance_lower smallest22Example_valid
  have sz : size smallest22Example = 3 := by decide
  have ct : count22 smallest22Example = 1 := by decide
  have len : smallest22Ops.length = 5 := rfl
  omega

theorem smallest22_old_recipe : recipeLength smallest22Example = 7 := by
  simp [recipeLength, structuralBase,
    structuralRestores, is22, level, restoreLength, downLength,
    lift, truncate, size, freshAux]

theorem smallest22_old_recipe_not_shortest :
    shortestDistance smallest22Example < recipeLength smallest22Example := by
  rw [smallest22_shortestDistance, smallest22_old_recipe]
  decide

abbrev perfect3Example : Tree :=
  .node 8 3
    (.node 4 2 (.node 2 1 (exLeaf 1) (exLeaf 3))
      (.node 6 1 (exLeaf 5) (exLeaf 7)))
    (.node 12 2 (.node 10 1 (exLeaf 9) (exLeaf 11))
      (.node 14 1 (exLeaf 13) (exLeaf 15)))

def perfect3TwelveOps : List Operation :=
  [.delete 1, .delete 3, .delete 5, .delete 7,
   .delete 9, .delete 11, .delete 13, .delete 15,
   .delete 2, .delete 6, .insert 2, .insert 6]

theorem perfect3Example_valid : WAVL perfect3Example := by concreteWAVL

/-- Deleting eight bottom leaves prepares two (2,2) siblings. The next
two deletions lower the left root twice; the latter deletion also double
demotes the global root and right sibling. Only two keys are restored. -/
theorem perfect3_twelve_update_down :
    ∃ ev, ValidNoRotationRun perfect3Example perfect3TwelveOps
      (truncate perfect3Example) ev := by
  let l₀ := Tree.node 4 2 (.node 2 1 (exLeaf 1) (exLeaf 3))
    (.node 6 1 (exLeaf 5) (exLeaf 7))
  let l₁ := Tree.node 4 2 (.node 2 1 .nil (exLeaf 3))
    (.node 6 1 (exLeaf 5) (exLeaf 7))
  let l₂ := Tree.node 4 2 (exLeaf 2) (.node 6 1 (exLeaf 5) (exLeaf 7))
  let l₃ := Tree.node 4 2 (exLeaf 2) (.node 6 1 .nil (exLeaf 7))
  let l₄ := Tree.node 4 2 (exLeaf 2) (exLeaf 6)
  let r₀ := Tree.node 12 2 (.node 10 1 (exLeaf 9) (exLeaf 11))
    (.node 14 1 (exLeaf 13) (exLeaf 15))
  let r₁ := Tree.node 12 2 (.node 10 1 .nil (exLeaf 11))
    (.node 14 1 (exLeaf 13) (exLeaf 15))
  let r₂ := Tree.node 12 2 (exLeaf 10) (.node 14 1 (exLeaf 13) (exLeaf 15))
  let r₃ := Tree.node 12 2 (exLeaf 10) (.node 14 1 .nil (exLeaf 15))
  let r₄ := Tree.node 12 2 (exLeaf 10) (exLeaf 14)
  let l₅ := Tree.node 4 1 .nil (exLeaf 6)
  let r₅ := Tree.node 12 1 (exLeaf 10) (exLeaf 14)
  let l₆ := Tree.node 4 1 (exLeaf 2) .nil
  let l₇ := Tree.node 4 1 (exLeaf 2) (exLeaf 6)
  have s₁ : ∃ ev, ValidNoRotationStep (.node 8 3 l₀ r₀) (.delete 1)
      (.node 8 3 l₁ r₀) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.leftStop (by decide)
        (NoRotationDelete.leftStop (by decide) (.raw 1) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₂ : ∃ ev, ValidNoRotationStep (.node 8 3 l₁ r₀) (.delete 3)
      (.node 8 3 l₂ r₀) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.leftStop (by decide)
        (NoRotationDelete.rightSpecial (by decide) (.raw 3) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₃ : ∃ ev, ValidNoRotationStep (.node 8 3 l₂ r₀) (.delete 5)
      (.node 8 3 l₃ r₀) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.rightStop (by decide)
        (NoRotationDelete.leftStop (by decide) (.raw 5) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₄ : ∃ ev, ValidNoRotationStep (.node 8 3 l₃ r₀) (.delete 7)
      (.node 8 3 l₄ r₀) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.rightStop (by decide)
        (NoRotationDelete.rightSpecial (by decide) (.raw 7) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₅ : ∃ ev, ValidNoRotationStep (.node 8 3 l₄ r₀) (.delete 9)
      (.node 8 3 l₄ r₁) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.rightStop (by decide)
      (NoRotationDelete.leftStop (by decide)
        (NoRotationDelete.leftStop (by decide) (.raw 9) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₆ : ∃ ev, ValidNoRotationStep (.node 8 3 l₄ r₁) (.delete 11)
      (.node 8 3 l₄ r₂) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.rightStop (by decide)
      (NoRotationDelete.leftStop (by decide)
        (NoRotationDelete.rightSpecial (by decide) (.raw 11) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₇ : ∃ ev, ValidNoRotationStep (.node 8 3 l₄ r₂) (.delete 13)
      (.node 8 3 l₄ r₃) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.rightStop (by decide)
      (NoRotationDelete.rightStop (by decide)
        (NoRotationDelete.leftStop (by decide) (.raw 13) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₈ : ∃ ev, ValidNoRotationStep (.node 8 3 l₄ r₃) (.delete 15)
      (.node 8 3 l₄ r₄) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.rightStop (by decide)
      (NoRotationDelete.rightStop (by decide)
        (NoRotationDelete.rightSpecial (by decide) (.raw 15) (by decide)) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₉ : ∃ ev, ValidNoRotationStep (.node 8 3 l₄ r₄) (.delete 2)
      (.node 8 3 l₅ r₄) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftStop (by decide)
      (NoRotationDelete.leftDemote (by decide) (.raw 2) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₁₀ : ∃ ev, ValidNoRotationStep (.node 8 3 l₅ r₄) (.delete 6)
      (.node 8 2 (exLeaf 4) r₅) ev := by
    exact ⟨_, ⟨.delete (NoRotationDelete.leftDoubleDemote (by decide)
      (NoRotationDelete.rightSpecial (by decide) (.raw 6) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₁₁ : ∃ ev, ValidNoRotationStep (.node 8 2 (exLeaf 4) r₅) (.insert 2)
      (.node 8 2 l₆ r₅) ev := by
    exact ⟨_, ⟨.insert (NoRotationInsert.leftStop (by decide)
      (NoRotationInsert.leftPromote (by decide) (.raw 2) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  have s₁₂ : ∃ ev, ValidNoRotationStep (.node 8 2 l₆ r₅) (.insert 6)
      (.node 8 2 l₇ r₅) ev := by
    exact ⟨_, ⟨.insert (NoRotationInsert.leftStop (by decide)
      (NoRotationInsert.rightStop (by decide) (.raw 6) (by decide))
      (by decide)), by concreteWAVL, by concreteWAVL⟩⟩
  obtain ⟨e₁,h₁⟩ := s₁
  obtain ⟨e₂,h₂⟩ := s₂
  obtain ⟨e₃,h₃⟩ := s₃
  obtain ⟨e₄,h₄⟩ := s₄
  obtain ⟨e₅,h₅⟩ := s₅
  obtain ⟨e₆,h₆⟩ := s₆
  obtain ⟨e₇,h₇⟩ := s₇
  obtain ⟨e₈,h₈⟩ := s₈
  obtain ⟨e₉,h₉⟩ := s₉
  obtain ⟨e₁₀,h₁₀⟩ := s₁₀
  obtain ⟨e₁₁,h₁₁⟩ := s₁₁
  obtain ⟨e₁₂,h₁₂⟩ := s₁₂
  have finish : WAVL (.node 8 2 l₇ r₅) := by concreteWAVL
  exact ⟨_, .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆
    (.cons h₇ (.cons h₈ (.cons h₉ (.cons h₁₀ (.cons h₁₁
      (.cons h₁₂ (.nil finish))))))))))))⟩

theorem perfect3_old_down_length : downLength perfect3Example = 16 := by
  simp [downLength, truncate, level, upLength, size]

theorem perfect3_old_down_not_optimal :
    ∃ ops ev, ValidNoRotationRun perfect3Example ops (truncate perfect3Example) ev ∧
      ops.length < downLength perfect3Example := by
  obtain ⟨ev, hr⟩ := perfect3_twelve_update_down
  refine ⟨perfect3TwelveOps, ev, hr, ?_⟩
  rw [perfect3_old_down_length]
  decide

end WAVLTree
