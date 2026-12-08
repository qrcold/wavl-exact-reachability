import WAVLTree.CountedReachability

namespace WAVLTree.OperationCountRegression

private def leaf (key : Rat) : Tree := .node key 0 .nil .nil
def target : Tree :=
  .node 0 3 (.node (-4) 1 (leaf (-6)) (leaf (-2)))
    (.node 4 1 (leaf 2) (leaf 6))
private def rightTree : Tree := .node 4 1 (leaf 2) (leaf 6)
def predecessor : Tree :=
  .node 0 3
    (.node (-4) 2
      (.node (-6) 1 (leaf (-7)) (leaf (-5)))
      (.node (-2) 1 (leaf (-3)) (leaf (-1)))) rightTree
private def p₁ : Tree :=
  .node 0 3
    (.node (-4) 2
      (.node (-6) 1 .nil (leaf (-5)))
      (.node (-2) 1 (leaf (-3)) (leaf (-1)))) rightTree
private def p₂ : Tree :=
  .node 0 3
    (.node (-4) 2 (leaf (-6))
      (.node (-2) 1 (leaf (-3)) (leaf (-1)))) rightTree
private def p₃ : Tree :=
  .node 0 3
    (.node (-4) 2 (leaf (-6)) (.node (-2) 1 .nil (leaf (-1)))) rightTree
private def p₄ : Tree :=
  .node 0 3 (.node (-4) 2 (leaf (-6)) (leaf (-2))) rightTree
private def p₅ : Tree :=
  .node 0 3 (.node (-4) 1 .nil (leaf (-2))) rightTree

def suffix : List Operation :=
  [.delete (-7), .delete (-5), .delete (-3), .delete (-1),
    .delete (-6), .insert (-6)]

macro "reg_unfold" : tactic =>
  `(tactic| dsimp [predecessor, p₁, p₂, p₃, p₄, p₅, target, rightTree, leaf])
macro "reg_rank" : tactic =>
  `(tactic| repeat' first | exact RankWAVL.nil | apply RankWAVL.node | decide)
macro "reg_wavl" : tactic =>
  `(tactic| exact ⟨by reg_unfold; reg_rank,
    by simp [Ordered, keyWithin, predecessor, p₁, p₂, p₃,
      p₄, p₅, target, rightTree, leaf] <;> decide⟩)
theorem target_valid : WAVL target := by reg_wavl
theorem predecessor_avl : AVL predecessor := by
  refine ⟨?_, ?_⟩
  · reg_unfold
    repeat' first | exact RankAVL.nil | apply RankAVL.node | decide
  · exact (by reg_wavl : WAVL predecessor).2

theorem suffix_valid : ∃ ev, ValidNoRotationRun predecessor suffix target ev := by
  have s₁ : ∃ ev, NoRotationDelete predecessor (-7) p₁ ev := by
    refine ⟨[.rawDeleteLeaf (-7), .deleteStop (-6), .deleteStop (-4), .deleteStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.leftStop (by decide)
        (.leftStop (by decide) (.raw (-7)) (by decide)) (by decide)) (by decide)
  have s₂ : ∃ ev, NoRotationDelete p₁ (-5) p₂ ev := by
    refine ⟨[.rawDeleteLeaf (-5), .specialLeafDemote (-6), .deleteStop (-4), .deleteStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.leftStop (by decide)
        (.rightSpecial (by decide) (.raw (-5)) (by decide)) (by decide)) (by decide)
  have s₃ : ∃ ev, NoRotationDelete p₂ (-3) p₃ ev := by
    refine ⟨[.rawDeleteLeaf (-3), .deleteStop (-2), .deleteStop (-4), .deleteStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.rightStop (by decide)
        (.leftStop (by decide) (.raw (-3)) (by decide)) (by decide)) (by decide)
  have s₄ : ∃ ev, NoRotationDelete p₃ (-1) p₄ ev := by
    refine ⟨[.rawDeleteLeaf (-1), .specialLeafDemote (-2), .deleteStop (-4), .deleteStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.rightStop (by decide)
        (.rightSpecial (by decide) (.raw (-1)) (by decide)) (by decide)) (by decide)
  have s₅ : ∃ ev, NoRotationDelete p₄ (-6) p₅ ev := by
    refine ⟨[.rawDeleteLeaf (-6), .demote (-4), .deleteStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.leftDemote (by decide) (.raw (-6)) (by decide)) (by decide)
  have s₆ : ∃ ev, NoRotationInsert p₅ (-6) target ev := by
    refine ⟨[.rawInsert (-6), .insertStop (-4), .insertStop 0], ?_⟩
    reg_unfold
    exact .leftStop (by decide)
      (.leftStop (by decide) (.raw (-6)) (by decide)) (by decide)
  obtain ⟨ev₁, h₁⟩ := s₁
  obtain ⟨ev₂, h₂⟩ := s₂
  obtain ⟨ev₃, h₃⟩ := s₃
  obtain ⟨ev₄, h₄⟩ := s₄
  obtain ⟨ev₅, h₅⟩ := s₅
  obtain ⟨ev₆, h₆⟩ := s₆
  refine ⟨_, .cons ⟨.delete h₁, by reg_wavl, by reg_wavl⟩
    (.cons ⟨.delete h₂, by reg_wavl, by reg_wavl⟩
    (.cons ⟨.delete h₃, by reg_wavl, by reg_wavl⟩
    (.cons ⟨.delete h₄, by reg_wavl, by reg_wavl⟩
    (.cons ⟨.delete h₅, by reg_wavl, by reg_wavl⟩
    (.cons ⟨.insert h₆, by reg_wavl, target_valid⟩ (.nil target_valid))))))⟩

/-! The prefix is the real AVL base program, not an invented list.
The suffix is checked against the actual branch classifiers at all six steps. -/
theorem seven_node_classified_counts :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      TargetCountCertificate target ops ∧
      size target = 7 ∧ ops.length = 17 ∧
      origInsertCount target ops = 8 ∧ origDeleteCount target ops = 1 ∧
      auxInsertCount target ops = 4 ∧ auxDeleteCount target ops = 4 ∧
      deleteCount ops = 5 := by
  obtain ⟨inserted, baseEv, _, hb, _, hlen, hi, hd⟩ :=
    avl_reachable_exact_counts predecessor_avl
  obtain ⟨suffixEv, hs⟩ := suffix_valid
  obtain ⟨states, hstates⟩ := hb.toStates
  have ho := hstates.classified_balance (targetKey target)
  have ha := hstates.classified_balance (fun key => !targetKey target key)
  have hz₁ : deleteCountWhere (targetKey target) (inserted.map Operation.insert) = 0 := by
    exact deleteCountWhere_map_insert _ _
  have hz₂ : deleteCountWhere (fun key => !targetKey target key)
      (inserted.map Operation.insert) = 0 := by
    exact deleteCountWhere_map_insert _ _
  have hlo : origLiveCount target predecessor = 7 := by decide
  have hla : auxLiveCount target predecessor = 4 := by decide
  change origLiveCount target predecessor + _ = 0 + _ at ho
  change auxLiveCount target predecessor + _ = 0 + _ at ha
  rw [hlo, hz₁] at ho
  rw [hla, hz₂] at ha
  have hsize : size predecessor = 11 := by decide
  have hsuffix : suffix.length = 6 ∧
      origInsertCount target suffix = 1 ∧ origDeleteCount target suffix = 1 ∧
      auxInsertCount target suffix = 0 ∧ auxDeleteCount target suffix = 4 ∧
      deleteCount suffix = 5 := by decide
  have hr := hb.append hs
  refine ⟨_, _, hr, hr.target_count_certificate, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp [origInsertCount, origDeleteCount, auxInsertCount, auxDeleteCount] at *
    simp only [List.length_append, List.length_map, insertCountWhere_append,
      deleteCountWhere_append, deleteCount_append]
    omega

end WAVLTree.OperationCountRegression
