import WAVLTree.CubicLengthResults

namespace WAVLTree

def boundedFunctions : (width cap : Nat) → List (Fin width → Fin cap)
  | 0, _ => [Fin.elim0]
  | width+1, cap => (List.finRange cap).flatMap fun head =>
      (boundedFunctions width cap).map fun tail => Fin.cases head tail

theorem boundedFunctions_complete (width cap : Nat) (f : Fin width → Fin cap) :
    f ∈ boundedFunctions width cap := by
  induction width with
  | zero =>
      have eq : f = Fin.elim0 := by funext i; exact Fin.elim0 i
      simp [boundedFunctions, eq]
  | succ width ih =>
      apply List.mem_flatMap.mpr
      refine ⟨f 0, List.mem_finRange _, List.mem_map.mpr ?_⟩
      refine ⟨fun i => f i.succ, ih _, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def signatureCap (budget : Nat) : Nat := shiftBudget (4*budget+1)

/-- A finite, *budget-indexed* signature. The budget is not a finite control
state. Energy coordinates determine the Pell tail; U and base size retain
the separate D/U certificate. -/
structure BudgetSignature (budget : Nat) where
  nodes : Fin (budget+1)
  height : Fin (2*budget+1)
  baseNodes : Fin (signatureCap budget+1)
  positive : Fin (2*budget+2) → Fin (signatureCap budget+1)
  negative : Fin (2*budget+1) → Fin (signatureCap budget+1)
  upNegative : Fin (2*budget+1) → Fin (signatureCap budget+1)

def allBudgetSignatures (budget : Nat) : List (BudgetSignature budget) :=
  (List.finRange (budget+1)).flatMap fun n =>
  (List.finRange (2*budget+1)).flatMap fun h =>
  (List.finRange (signatureCap budget+1)).flatMap fun b =>
  (boundedFunctions (2*budget+2) (signatureCap budget+1)).flatMap fun p =>
  (boundedFunctions (2*budget+1) (signatureCap budget+1)).flatMap fun q =>
  (boundedFunctions (2*budget+1) (signatureCap budget+1)).map fun u =>
    ⟨n, h, b, p, q, u⟩

theorem allBudgetSignatures_complete (budget : Nat) (s : BudgetSignature budget) :
    s ∈ allBudgetSignatures budget := by
  apply List.mem_flatMap.mpr
  refine ⟨s.nodes, List.mem_finRange _, List.mem_flatMap.mpr ?_⟩
  refine ⟨s.height, List.mem_finRange _, List.mem_flatMap.mpr ?_⟩
  refine ⟨s.baseNodes, List.mem_finRange _, List.mem_flatMap.mpr ?_⟩
  refine ⟨s.positive, boundedFunctions_complete .., List.mem_flatMap.mpr ?_⟩
  refine ⟨s.negative, boundedFunctions_complete .., List.mem_map.mpr ?_⟩
  exact ⟨s.upNegative, boundedFunctions_complete .., rfl⟩

theorem budget_signature_bounds {t : Tree} (ht : RankWAVL t) (budget : Nat)
    (hn : size t ≤ budget) :
    level t ≤ 2*budget ∧ size (structuralBase t) ≤ signatureCap budget ∧
    (∀ c, c ≤ 2*budget+1 → targetEnergyProfile t c 0 ≤ signatureCap budget) ∧
    (∀ k, k ≤ 2*budget → targetEnergyProfile t 0 k ≤ signatureCap budget) ∧
    (∀ k, k ≤ 2*budget → targetUpProfile t 0 k ≤ signatureCap budget) := by
  have hh : level t ≤ 2*budget := by
    have h := rankWAVL_level_twice_size ht; omega
  have qp := targetEnergyProfile_signature_bound ht (2*budget) hh
  have twice : 2*(2*budget)+1 = 4*budget+1 := by omega
  have pos : ∀ c, c ≤ 2*budget+1 →
      targetEnergyProfile t c 0 ≤ signatureCap budget := by
    intro c hc
    simpa only [signatureCap, twice] using qp.1 c hc
  have neg : ∀ k, k ≤ 2*budget →
      targetEnergyProfile t 0 k ≤ signatureCap budget := by
    intro k hk
    simpa only [signatureCap, twice] using qp.2 k hk
  have up : ∀ k, k ≤ 2*budget →
      targetUpProfile t 0 k ≤ signatureCap budget := by
    intro k hk
    have h := neg k hk
    rw [target_profile_components] at h; omega
  have base := pos 1 (by omega)
  rw [target_profile_components, targetUpProfile_positive t 0] at base
  simp only [Nat.pow_zero, Nat.one_mul] at base
  exact ⟨hh, by omega, pos, neg, up⟩

def encodeBudgetSignature (budget : Nat) (t : Tree)
    (ht : RankWAVL t) (hn : size t ≤ budget) : BudgetSignature budget :=
  let bounds := budget_signature_bounds ht budget hn
  { nodes := ⟨size t, by omega⟩
    height := ⟨level t, by have h := bounds.1; omega⟩
    baseNodes := ⟨size (structuralBase t), by have h := bounds.2.1; omega⟩
    positive := fun c => ⟨targetEnergyProfile t c.val 0,
      by have h := bounds.2.2.1 c.val (by omega); omega⟩
    negative := fun k => ⟨targetEnergyProfile t 0 k.val,
      by have h := bounds.2.2.2.1 k.val (by omega); omega⟩
    upNegative := fun k => ⟨targetUpProfile t 0 k.val,
      by have h := bounds.2.2.2.2 k.val (by omega); omega⟩ }

theorem encodeBudgetSignature_sufficient {t u : Tree} (budget : Nat)
    (ht : RankWAVL t) (hu : RankWAVL u)
    (nt : size t ≤ budget) (nu : size u ≤ budget)
    (eq : encodeBudgetSignature budget t ht nt = encodeBudgetSignature budget u hu nu) :
    size t = size u ∧ level t = level u ∧
      size (structuralBase t) = size (structuralBase u) ∧
      targetEnergyProfile t = targetEnergyProfile u ∧
      targetDownProfile t = targetDownProfile u ∧ targetUpProfile t = targetUpProfile u := by
  have ns := congrArg (fun s : BudgetSignature budget => s.nodes.val) eq
  have hs := congrArg (fun s : BudgetSignature budget => s.height.val) eq
  have bs := congrArg (fun s : BudgetSignature budget => s.baseNodes.val) eq
  have pp := congrArg BudgetSignature.positive eq
  have qq := congrArg BudgetSignature.negative eq
  have uu := congrArg BudgetSignature.upNegative eq
  have hh := budget_signature_bounds ht budget nt
  have hh' := budget_signature_bounds hu budget nu
  have pos : ∀ c, c ≤ 2*budget+1 →
      targetEnergyProfile t c 0 = targetEnergyProfile u c 0 := by
    intro c hc
    exact congrArg Fin.val (congrFun pp ⟨c, by omega⟩)
  have neg : ∀ k, k ≤ 2*budget →
      targetEnergyProfile t 0 k = targetEnergyProfile u 0 k := by
    intro k hk
    exact congrArg Fin.val (congrFun qq ⟨k, by omega⟩)
  have up : ∀ k, k ≤ 2*budget →
      targetUpProfile t 0 k = targetUpProfile u 0 k := by
    intro k hk
    exact congrArg Fin.val (congrFun uu ⟨k, by omega⟩)
  have du := target_joint_finite_determination ht hu (2*budget) hh.1 hh'.1 bs pos neg up
  exact ⟨ns, hs, bs,
    targetEnergyProfile_finite_determination ht hu _ hh.1 hh'.1 pos neg, du⟩

end WAVLTree
