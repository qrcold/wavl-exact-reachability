import WAVLTree.FiniteSignaturePruning

namespace WAVLTree

def CellProfileCode (budget n h : Nat) (sig : BudgetSignature budget)
    (q : EnergyProfile) : Prop :=
  ∃ (t : Tree) (ht : RankWAVL t) (nt : size t ≤ budget),
    size t = n ∧ level t = h ∧
    encodeBudgetSignature budget t ht nt = sig ∧ targetEnergyProfile t = q

theorem cell_profile_code_unique {budget n h : Nat} {sig : BudgetSignature budget}
    {p q : EnergyProfile} (hp : CellProfileCode budget n h sig p)
    (hq : CellProfileCode budget n h sig q) : p = q := by
  obtain ⟨t, ht, nt, tn, th, ts, tp⟩ := hp
  obtain ⟨u, hu, nu, un, uh, us, uq⟩ := hq
  have eq := encodeBudgetSignature_sufficient budget ht hu nt nu (ts.trans us.symm)
  rw [tp, uq] at eq
  exact eq.2.2.2.1

/-- Classical feasibility selection gives a mathematical finite cell.
It is not claimed to be an executable feasibility oracle. The experimental
DP instead constructs feasibility through the proved binary grammar. -/
noncomputable def cellProfileOptions (budget n h : Nat) (sig : BudgetSignature budget) :
    List EnergyProfile := by
  classical
  exact if ex : ∃ q, CellProfileCode budget n h sig q then [Classical.choose ex] else []

theorem cellProfileOptions_exact {budget n h : Nat} {sig : BudgetSignature budget}
    (q : EnergyProfile) :
    q ∈ cellProfileOptions budget n h sig ↔ CellProfileCode budget n h sig q := by
  classical
  unfold cellProfileOptions
  split
  · rename_i ex
    constructor
    · intro mem
      have eq := List.mem_singleton.mp mem
      rw [eq]; exact Classical.choose_spec ex
    · intro code
      exact List.mem_singleton.mpr (cell_profile_code_unique code (Classical.choose_spec ex))
  · rename_i no
    constructor
    · simp
    · intro code; exact False.elim (no ⟨q, code⟩)

noncomputable def allCellProfiles (n h : Nat) : List EnergyProfile :=
  (allBudgetSignatures n).flatMap (cellProfileOptions n n h)

theorem allCellProfiles_exact (n h : Nat) (q : EnergyProfile) :
    q ∈ allCellProfiles n h ↔ TargetEnergyProfileState n h q := by
  constructor
  · intro mem
    obtain ⟨sig, _, mq⟩ := List.mem_flatMap.mp mem
    obtain ⟨t, ht, nt, tn, th, ts, tq⟩ := (cellProfileOptions_exact q).mp mq
    exact ⟨t, ht, tn, th, tq⟩
  · rintro ⟨t, ht, tn, th, tq⟩
    have nt : size t ≤ n := by omega
    apply List.mem_flatMap.mpr
    refine ⟨encodeBudgetSignature n t ht nt, allBudgetSignatures_complete .., ?_⟩
    exact (cellProfileOptions_exact q).mpr ⟨t, ht, nt, tn, th, rfl, tq⟩

noncomputable def paretoEnergyCell (n h : Nat) : List EnergyProfile :=
  maximalProfiles (allCellProfiles n h)

theorem paretoEnergyCell_cover (n h : Nat) :
    EnergyPruningCover (TargetEnergyProfileState n h)
      (fun q => q ∈ paretoEnergyCell n h) := by
  have cover := finite_profile_maximal_cover (allCellProfiles n h)
  refine ⟨fun q hq => (allCellProfiles_exact n h q).mp (cover.1 q hq), ?_⟩
  intro q hq
  exact cover.2 q ((allCellProfiles_exact n h q).mpr hq)

theorem paretoEnergyCell_antichain {n h : Nat} {p q : EnergyProfile}
    (hp : p ∈ paretoEnergyCell n h) (hq : q ∈ paretoEnergyCell n h)
    (le : ProfileLe p q) : p = q := maximalProfiles_antichain hp hq le

theorem paretoEnergyCell_exact_maximum (n h e : Nat) :
    MaxTargetEnergyAtLevel n h e ↔
      FamilyEnergyMaximum (fun q => q ∈ paretoEnergyCell n h) e :=
  (paretoEnergyCell_cover n h).maximum_iff e

theorem paretoEnergyCell_join_cover (nl nr hl hr rank : Nat) :
    EnergyPruningCover
      (EnergyJoinFamily rank hl hr
        (TargetEnergyProfileState nl hl) (TargetEnergyProfileState nr hr))
      (EnergyJoinFamily rank hl hr
        (fun q => q ∈ paretoEnergyCell nl hl) (fun q => q ∈ paretoEnergyCell nr hr)) :=
  (paretoEnergyCell_cover nl hl).join (paretoEnergyCell_cover nr hr) rank hl hr

theorem paretoEnergyCell_join_actual {nl nr hl hr rank : Nat}
    {ql qr : EnergyProfile}
    (ll : ql ∈ paretoEnergyCell nl hl) (rr : qr ∈ paretoEnergyCell nr hr)
    (el : hl+1 = rank+1 ∨ hl+2 = rank+1)
    (er : hr+1 = rank+1 ∨ hr+2 = rank+1)
    (guard : hl = 0 → hr = 0 → rank = 0) :
    TargetEnergyProfileState (nl+nr+1) (rank+1)
      (joinTargetEnergyProfile rank hl hr ql qr) := by
  exact (target_profile_state_node (nl+nr) rank _).mpr
    ⟨nl, nr, hl, hr, ql, qr, rfl, el, er, guard,
      (paretoEnergyCell_cover nl hl).1 ql ll,
      (paretoEnergyCell_cover nr hr).1 qr rr, rfl⟩

def PrunedNodeCandidates (n rank : Nat) : EnergyFamily := fun q =>
  ∃ nl nr hl hr ql qr,
    nl+nr = n ∧
    (hl+1 = rank+1 ∨ hl+2 = rank+1) ∧
    (hr+1 = rank+1 ∨ hr+2 = rank+1) ∧
    (hl = 0 → hr = 0 → rank = 0) ∧
    ql ∈ paretoEnergyCell nl hl ∧ qr ∈ paretoEnergyCell nr hr ∧
    q = joinTargetEnergyProfile rank hl hr ql qr

theorem prunedNodeCandidates_cover (n rank : Nat) :
    EnergyPruningCover (TargetEnergyProfileState (n+1) (rank+1))
      (PrunedNodeCandidates n rank) := by
  constructor
  · rintro q ⟨nl, nr, hl, hr, ql, qr, nn, el, er, guard, ll, rr, eq⟩
    have state := paretoEnergyCell_join_actual ll rr el er guard
    rw [eq, nn] at *
    exact state
  · intro q hq
    obtain ⟨nl, nr, hl, hr, ql, qr, nn, el, er, guard, ll, rr, eq⟩ :=
      (target_profile_state_node n rank q).mp hq
    obtain ⟨pl, lp, le⟩ := (paretoEnergyCell_cover nl hl).2 ql ll
    obtain ⟨pr, rp, re⟩ := (paretoEnergyCell_cover nr hr).2 qr rr
    refine ⟨joinTargetEnergyProfile rank hl hr pl pr,
      ⟨nl, nr, hl, hr, pl, pr, nn, el, er, guard, lp, rp, rfl⟩, ?_⟩
    rw [eq]; exact joinTargetEnergyProfile_mono rank hl hr le re

/-- Every undominated parent has an exact transition from undominated
children. This proves recursive pruning, not merely one-step feasibility. -/
theorem paretoEnergyCell_recursive {n rank : Nat} {q : EnergyProfile}
    (hq : q ∈ paretoEnergyCell (n+1) (rank+1)) :
    PrunedNodeCandidates n rank q := by
  have feasible := (paretoEnergyCell_cover (n+1) (rank+1)).1 q hq
  obtain ⟨p, hp, le⟩ := (prunedNodeCandidates_cover n rank).2 q feasible
  have pp := (prunedNodeCandidates_cover n rank).1 p hp
  have qm : ProfileMaximalIn (allCellProfiles (n+1) (rank+1)) q := by
    classical
    simpa using (List.mem_filter.mp hq).2
  have back := qm.2 p ((allCellProfiles_exact ..).mpr pp) le
  have eq : q = p := by
    funext c k; exact Nat.le_antisymm (le c k) (back c k)
  rwa [eq]

theorem prunedNodeCandidates_preserve_maximum (n rank e : Nat) :
    MaxTargetEnergyAtLevel (n+1) (rank+1) e ↔
      FamilyEnergyMaximum (PrunedNodeCandidates n rank) e :=
  (prunedNodeCandidates_cover n rank).maximum_iff e

inductive ParetoEnergyTreeRun : EnergyRegisters → Prop where
  | nil {s} : s.Feasible → s.nodes = 0 → ParetoEnergyTreeRun s
  | join {l r p} : ParetoEnergyTreeRun l → ParetoEnergyTreeRun r →
      p.profile ∈ paretoEnergyCell p.nodes p.height →
      EnergyJoinTransition l r p → ParetoEnergyTreeRun p

theorem ParetoEnergyTreeRun.original_run {s : EnergyRegisters}
    (run : ParetoEnergyTreeRun s) : EnergyTreeRun s := by
  induction run with
  | nil feasible _ => exact (energy_tree_run_iff _).mpr feasible
  | join _ _ _ edge il ir => exact .join il ir edge

theorem paretoEnergyCell_complete_run {n h : Nat} {q : EnergyProfile}
    (hq : q ∈ paretoEnergyCell n h) : ParetoEnergyTreeRun ⟨n,h,q⟩ := by
  induction n using Nat.strongRecOn generalizing h q with
  | ind n ih =>
      cases n with
      | zero => exact .nil ((paretoEnergyCell_cover 0 h).1 q hq) rfl
      | succ n =>
          cases h with
          | zero =>
              obtain ⟨t, ht, tn, th, tq⟩ := (paretoEnergyCell_cover (n+1) 0).1 q hq
              have nil := level_zero_nil th
              rw [nil] at tn
              simp only [size] at tn; omega
          | succ rank =>
              obtain ⟨nl, nr, hl, hr, ql, qr, nn, el, er, guard, ll, rr, eq⟩ :=
                paretoEnergyCell_recursive hq
              apply ParetoEnergyTreeRun.join
                (ih nl (by omega) ll) (ih nr (by omega) rr) hq
              refine ⟨rank, ?_, rfl, el, er, guard, eq⟩
              change n+1 = nl+nr+1
              omega

end WAVLTree
