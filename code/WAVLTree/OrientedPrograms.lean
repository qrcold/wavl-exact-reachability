import WAVLTree.OrientedEnergy
import WAVLTree.MirrorUpdates
import WAVLTree.FlexibleShiftBranches

namespace WAVLTree.Flexible

theorem DownProgram.mirror {t : Tree} {cost : Nat} (h : DownProgram t cost) :
    DownProgram (mirrorTree t) cost := by
  obtain ⟨ops, ev, run, scope, boundary, len⟩ := h
  refine ⟨ops.map mirrorOp, ev.map mirrorEvent, by simpa using run.mirror,
    scope.mirror, ?_, by simpa using len⟩
  rcases boundary with hz | hn
  · exact .inl ⟨by simp [hz.1, mirrorTree], by simp [hz.2]⟩
  · obtain ⟨bd⟩ := hn
    exact .inr ⟨by simpa using bd.mirror⟩

theorem up_mirror {t : Tree} (h : Counted.UpSpec t) : Counted.UpSpec (mirrorTree t) := by
  obtain ⟨ops, ev, run, scope, boundary, len⟩ := h
  refine ⟨ops.map mirrorOp, ev.map mirrorEvent, by simpa using run.mirror,
    scope.mirror, ?_, ?_⟩
  · rcases boundary with hz | hn
    · exact .inl ⟨by simp [hz.1, mirrorTree], by simp [hz.2]⟩
    · obtain ⟨bd⟩ := hn
      exact .inr ⟨by simpa using bd.mirror⟩
  · simpa [upLength, ← mirrorTree_truncate] using len

theorem both11_down_right_high {root : Rat} {r dl dr dt : Nat} {l u : Tree}
    (hr : 2 ≤ r) (valid : AVL (.node root r l u))
    (hl : level l = r) (hu : level u = r)
    (left : DownProgram l dl) (right : DownProgram u dr)
    (tail : DownProgram (truncate u) dt) (up : Counted.UpSpec (truncate u)) :
    DownProgram (.node root r l u) (dl + dr + dt + upLength (truncate u)) := by
  have run := both11_downSpec_high hr valid.mirror
    (by simpa using hu) (by simpa using hl) right.mirror left.mirror
    (by simpa using tail.mirror) (by simpa using up_mirror up)
  have back := run.mirror
  simpa [mirrorTree, upLength, ← mirrorTree_truncate, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using back

end WAVLTree.Flexible

namespace WAVLTree.Oriented

@[simp] theorem erase_eq_nil_iff (p : Plan) : erase p = .nil ↔ p = .nil := by
  cases p <;> simp [erase]

@[simp] theorem downCost_nil : downCost .nil = 0 := by simp [downCost, view, downLength]

theorem downCost_node_pos (d : Bool) (k : Rat) (r : Nat) (l u : Plan) (positive : 0 < r) :
    downCost (.node d k r l u) = downCost l + downCost u +
      if level (erase l) = r ∧ level (erase u) = r then
        energy (trunc (if d then u else l)) else 0 := by
  cases d
  · unfold downCost
    rw [view, downLength_node_pos positive]
    simp only [erase_level, ← view_trunc, ← upCost_view]
    simp only [Bool.false_eq_true, ite_false, energy_costs, downCost]
  · unfold downCost
    rw [view, downLength_node_pos positive]
    have eq : (level (erase u) = r ∧ level (erase l) = r) ↔
        (level (erase l) = r ∧ level (erase u) = r) := and_comm
    simp only [erase_level, eq, ← view_trunc, ← upCost_view]
    rw [Nat.add_comm (downLength (view u)) (downLength (view l))]
    simp only [ite_true, energy_costs, downCost]

theorem plan_level_le_one (p : Plan) (valid : RankAVL (erase p)) (small : level (erase p) ≤ 1) :
    downCost p = downLength (erase p) ∧ trunc p = .nil := by
  cases p with
  | nil => exact ⟨rfl, rfl⟩
  | node d k r l u =>
    have zero : r = 0 := by simpa [erase, level] using small
    subst r
    cases valid with
    | node hl hu el eu one =>
      have le : erase l = .nil := level_zero_nil (by unfold edge at el; omega)
      have ue : erase u = .nil := level_zero_nil (by unfold edge at eu; omega)
      have lp : l = .nil := (erase_eq_nil_iff l).mp le
      have up : u = .nil := (erase_eq_nil_iff u).mp ue
      subst l; subst u
      cases d <;> exact ⟨rfl,rfl⟩

theorem downCost_small (p : Plan) (valid : RankAVL (erase p)) (small : level (erase p) ≤ 2) :
    downCost p = downLength (erase p) := by
  cases p with
  | nil => rfl
  | node d k r l u =>
    cases valid with
    | node hl hu el eu one =>
      have rank : r ≤ 1 := by simpa [erase, level] using small
      have le := plan_level_le_one l hl (by unfold edge at el; omega)
      have ue := plan_level_le_one u hu (by unfold edge at eu; omega)
      cases r with
      | zero => cases d <;> simp [downCost, view, erase, downLength]
      | succ r =>
        have rz : r = 0 := by omega
        subst r
        rw [downCost_node_pos d k 1 l u (by decide)]
        simp only [erase, downLength_node_pos (by decide : 0 < 1), le.1, ue.1]
        have lt : truncate (erase l) = .nil := by rw [← erase_trunc, le.2]; rfl
        cases d <;> simp [le.2, ue.2, lt, downCost, energy_costs, upCost, erase, upLength, size, truncate, view, downLength]

theorem plan_down_program (p : Plan) (valid : AVL (erase p)) :
    Flexible.DownProgram (erase p) (downCost p) := by
  suffices all : ∀ n (q : Plan), level (erase q) = n → AVL (erase q) →
      Flexible.DownProgram (erase q) (downCost q) from all _ p rfl valid
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q levelq valid
    by_cases small : level (erase q) ≤ 2
    · rw [downCost_small q valid.1 small]
      exact Flexible.old_down (Counted.downSpec_avl valid)
    cases q with
    | nil => exact False.elim (small (by simp [erase, level]))
    | node d k r l u =>
      have rank : 2 ≤ r := by change r + 1 = n at levelq; change ¬r+1 ≤ 2 at small; omega
      have leftValid := avl_left_valid valid
      have rightValid := avl_right_valid valid
      have edges : edge (r+1) (erase l) ∧ edge (r+1) (erase u) ∧
          (level (erase l) = r ∨ level (erase u) = r) := by
        cases valid.1 with
        | node a b el eu one => exact ⟨el,eu,by simpa using one⟩
      have leftLevel : level (erase l) < n := by
        have e := edges.1; unfold edge at e; change r+1=n at levelq; omega
      have rightLevel : level (erase u) < n := by
        have e := edges.2.1; unfold edge at e; change r+1=n at levelq; omega
      have left := ih _ leftLevel l rfl leftValid
      have right := ih _ rightLevel u rfl rightValid
      rw [downCost_node_pos d k r l u (by omega)]
      by_cases both : level (erase l) = r ∧ level (erase u) = r
      · rw [ite_eq_left both]
        cases d
        · have tl : level (erase (trunc l)) < n := by rw [erase_trunc, truncate_level]; omega
          have td := ih _ tl (trunc l) rfl (by simpa using truncate_valid leftValid)
          have up := Counted.upSpec_avl (truncate_valid leftValid)
          have run := Flexible.both11_downSpec_high rank valid both.1 both.2 left right
            (by simpa using td) up
          simpa [energy_costs, upCost, erase_trunc, erase, Nat.add_assoc] using run
        · have tu : level (erase (trunc u)) < n := by rw [erase_trunc, truncate_level]; omega
          have td := ih _ tu (trunc u) rfl (by simpa using truncate_valid rightValid)
          have up := Counted.upSpec_avl (truncate_valid rightValid)
          have run := Flexible.both11_down_right_high rank valid both.1 both.2 left right
            (by simpa using td) up
          simpa [energy_costs, upCost, erase_trunc, erase, Nat.add_assoc] using run
      · rw [ite_eq_right both, Nat.add_zero]
        rcases edges.2.2 with hl | hu
        · have hr : level (erase u)+2=r+1 := by have e:=edges.2.1; unfold edge at e; omega
          exact Flexible.mixed12_downSpec_high rank valid hl hr left right
        · have hl : level (erase l)+2=r+1 := by have e:=edges.1; unfold edge at e; omega
          exact Flexible.mixed21_downSpec_high rank valid hl hu left right

end WAVLTree.Oriented
