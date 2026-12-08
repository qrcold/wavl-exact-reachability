import WAVLTree.BudgetSignature

namespace WAVLTree

structure EnergyRegisters where
  nodes : Nat
  height : Nat
  profile : EnergyProfile

def EnergyRegisters.Feasible (s : EnergyRegisters) : Prop :=
  TargetEnergyProfileState s.nodes s.height s.profile

/-- Binary transitions retain the sibling budget. They are not unary
scale multipliers on E(0,0). -/
def EnergyJoinTransition (l r p : EnergyRegisters) : Prop :=
  ∃ rank,
    p.nodes = l.nodes+r.nodes+1 ∧ p.height = rank+1 ∧
    (l.height+1 = rank+1 ∨ l.height+2 = rank+1) ∧
    (r.height+1 = rank+1 ∨ r.height+2 = rank+1) ∧
    (l.height = 0 → r.height = 0 → rank = 0) ∧
    p.profile = joinTargetEnergyProfile rank l.height r.height l.profile r.profile

inductive EnergyTreeRun : EnergyRegisters → Prop where
  | nil : EnergyTreeRun ⟨0, 0, fun c k => shiftBudget (c-k)⟩
  | join {l r p} : EnergyTreeRun l → EnergyTreeRun r →
      EnergyJoinTransition l r p → EnergyTreeRun p

theorem energy_join_transition_feasible {l r p : EnergyRegisters}
    (hl : l.Feasible) (hr : r.Feasible) (edge : EnergyJoinTransition l r p) :
    p.Feasible := by
  obtain ⟨rank, hn, hh, el, er, guard, eq⟩ := edge
  unfold EnergyRegisters.Feasible
  rw [hn, hh]
  exact (target_profile_state_node (l.nodes+r.nodes) rank p.profile).mpr
    ⟨l.nodes, r.nodes, l.height, r.height, l.profile, r.profile,
      rfl, el, er, guard, hl, hr, eq⟩

theorem EnergyTreeRun.feasible {s : EnergyRegisters} (run : EnergyTreeRun s) :
    s.Feasible := by
  induction run with
  | nil => exact target_profile_state_nil.mpr rfl
  | join _ _ edge il ir => exact energy_join_transition_feasible il ir edge

theorem energy_tree_run_of_target {t : Tree} (ht : RankWAVL t) :
    EnergyTreeRun ⟨size t, level t, targetEnergyProfile t⟩ := by
  induction ht with
  | nil =>
      have eq : targetEnergyProfile .nil = fun c k => shiftBudget (c-k) := by
        funext c k; exact targetEnergyProfile_nil c k
      rw [eq]; exact .nil
  | @node key rank l r hl hr el er guard il ir =>
      apply EnergyTreeRun.join il ir
      refine ⟨rank, rfl, rfl, el, er, ?_, targetEnergyProfile_node (.node hl hr el er guard)⟩
      intro ll rr
      exact guard (level_zero_nil ll) (level_zero_nil rr)

theorem energy_tree_run_iff (s : EnergyRegisters) : EnergyTreeRun s ↔ s.Feasible := by
  constructor
  · exact EnergyTreeRun.feasible
  · rintro ⟨t, ht, hn, hh, eq⟩
    have run := energy_tree_run_of_target ht
    cases s
    simp only at hn hh eq ⊢
    rw [hn, hh, eq] at run; exact run

def EnergyChildEdge (a b : EnergyRegisters) : Prop :=
  ∃ sibling, EnergyJoinTransition a sibling b ∨ EnergyJoinTransition sibling a b

inductive EnergyReachable : EnergyRegisters → EnergyRegisters → Prop where
  | refl (s) : EnergyReachable s s
  | step {a b c} : EnergyReachable a b → EnergyChildEdge b c → EnergyReachable a c

theorem energy_child_edge_growth {a b : EnergyRegisters} (edge : EnergyChildEdge a b) :
    a.nodes < b.nodes ∧ a.height < b.height := by
  obtain ⟨sibling, edge | edge⟩ := edge <;>
    obtain ⟨rank, hn, hh, el, er, guard, eq⟩ := edge <;> omega

theorem EnergyReachable.trans {a b c : EnergyRegisters}
    (ab : EnergyReachable a b) (bc : EnergyReachable b c) : EnergyReachable a c := by
  induction bc with
  | refl => exact ab
  | step _ edge ih => exact .step ih edge

theorem EnergyReachable.monotone {a b : EnergyRegisters} (path : EnergyReachable a b) :
    a.nodes ≤ b.nodes ∧ a.height ≤ b.height := by
  induction path with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | step _ edge ih => have h := energy_child_edge_growth edge; omega

theorem energy_child_edge_no_return {a b : EnergyRegisters}
    (edge : EnergyChildEdge a b) : ¬ EnergyReachable b a := by
  intro path
  have h := energy_child_edge_growth edge
  have r := path.monotone
  omega

theorem EnergyTreeRun.actual_program {s : EnergyRegisters} (run : EnergyTreeRun s) :
    ∃ t ops ev base costs states,
      WAVL t ∧ size t = s.nodes ∧ level t = s.height ∧
      LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      shiftEnergy base = s.profile 0 0 ∧ ops.length ≤ s.nodes+4*s.profile 0 0 :=
  run.feasible.actual_program

theorem EnergyTreeRun.budget_signature {s : EnergyRegisters}
    (run : EnergyTreeRun s) (budget : Nat) (hn : s.nodes ≤ budget) :
    ∃ (sig : BudgetSignature budget) (t : Tree) (ht : RankWAVL t) (nt : size t ≤ budget),
      sig ∈ allBudgetSignatures budget ∧ sig = encodeBudgetSignature budget t ht nt ∧
      size t = s.nodes ∧ level t = s.height ∧ targetEnergyProfile t = s.profile := by
  obtain ⟨t, ht, ns, hs, eq⟩ := run.feasible
  have nt : size t ≤ budget := by omega
  exact ⟨encodeBudgetSignature budget t ht nt, t, ht, nt,
    allBudgetSignatures_complete .., rfl, ns, hs, eq⟩

theorem EnergyTreeRun.cubic_bound {s : EnergyRegisters} (run : EnergyTreeRun s)
    (d : Nat) (hn : s.nodes+1 ≤ 2^d) : s.profile 0 0^3 ≤ 10*100^d :=
  target_state_cubic_upper run.feasible d hn

end WAVLTree
