import WAVLTree.Update

/-!
Strengthened specifications for the mutual rank-shift construction.
Their witnesses are actual key-directed, bottom-up update traces. The
single boundary step is distinguished, and all prefixes before and after
it are required to have the stated root level. `DownSpec` and `UpSpec`
are proved only for the leaf base case here; the inductive cases remain.
-/

namespace WAVLTree

theorem insert_root_level_change {before after : Tree} {key : Rat}
    {events : List Event} (h : NoRotationInsert before key after events) :
    level after = level before ∨ level after = level before + 1 := by
  cases h <;> simp [level]

theorem delete_root_level_change {before after : Tree} {key : Rat}
    {events : List Event} (h : NoRotationDelete before key after events) :
    level after = level before ∨ level after + 1 = level before := by
  cases h <;> simp [level] <;> omega

theorem boundary_drop_is_delete {before after : Tree}
    {op : Operation} {events : List Event}
    (hstep : ValidNoRotationStep before op after events)
    (hdrop : level after + 1 = level before) :
    ∃ key, op = .delete key ∧
      NoRotationDelete before key after events := by
  cases hstep.step with
  | insert h =>
      rcases insert_root_level_change h with hs | hs <;> omega
  | delete h => exact ⟨_, rfl, h⟩

theorem boundary_rise_is_insert {before after : Tree}
    {op : Operation} {events : List Event}
    (hstep : ValidNoRotationStep before op after events)
    (hrise : level after = level before + 1) :
    ∃ key, op = .insert key ∧
      NoRotationInsert before key after events := by
  cases hstep.step with
  | insert h => exact ⟨_, rfl, h⟩
  | delete h =>
      rcases delete_root_level_change h with hs | hs <;> omega

def RootStable (n : Nat) (start : Tree) (ops : List Operation) : Prop :=
  ∀ (preOps postOps : List Operation) (atBoundary : Tree) (events : List Event),
    ops = preOps ++ postOps →
    NoRotationRun start preOps atBoundary events →
    level atBoundary = n

def OpsFrom (t : Tree) (ops : List Operation) : Prop :=
  ∀ op, op ∈ ops → opKey op ∈ keys t

theorem opsFrom_below {t : Tree} {ops : List Operation} {root : Rat}
    (hops : OpsFrom t ops) (hordered : Ordered none (some root) t) :
    ∀ op, op ∈ ops → opKey op < root := by
  intro op hmem
  exact ordered_keys_below hordered (opKey op) (hops op hmem)

theorem opsFrom_above {t : Tree} {ops : List Operation} {root : Rat}
    (hops : OpsFrom t ops) (hordered : Ordered (some root) none t) :
    ∀ op, op ∈ ops → root < opKey op := by
  intro op hmem
  exact ordered_keys_above hordered (opKey op) (hops op hmem)

theorem opsFrom_split {t : Tree} {ops pre post : List Operation}
    {boundary : Operation} (h : OpsFrom t ops)
    (hsplit : ops = pre ++ boundary :: post) :
    OpsFrom t pre ∧ opKey boundary ∈ keys t ∧ OpsFrom t post := by
  constructor
  · intro op hmem
    apply h op
    rw [hsplit]
    simp [hmem]
  constructor
  · apply h boundary
    rw [hsplit]
    simp
  · intro op hmem
    apply h op
    rw [hsplit]
    simp [hmem]

theorem opsFrom_append {t : Tree} {first second : List Operation}
    (hfirst : OpsFrom t first) (hsecond : OpsFrom t second) :
    OpsFrom t (first ++ second) := by
  intro op hmem
  simp only [List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · exact hfirst op hmem
  · exact hsecond op hmem

theorem opsFrom_truncate {t : Tree} {ops : List Operation}
    (h : OpsFrom (truncate t) ops) : OpsFrom t ops := by
  intro op hmem
  exact keys_truncate_subset t (opKey op) (h op hmem)

theorem opsFrom_left_parent {root : Rat} {rank : Nat}
    {l t : Tree} {ops : List Operation}
    (h : OpsFrom l ops) : OpsFrom (.node root rank l t) ops := by
  intro op hmem
  simp only [keys, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (h op hmem))

theorem opsFrom_right_parent {root : Rat} {rank : Nat}
    {l t : Tree} {ops : List Operation}
    (h : OpsFrom t ops) : OpsFrom (.node root rank l t) ops := by
  intro op hmem
  simp only [keys, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (h op hmem))

theorem rootStable_nil (t : Tree) : RootStable (level t) t [] := by
  intro preOps postOps atBoundary events hsplit hrun
  have hp : preOps = [] := by
    cases preOps with
    | nil => rfl
    | cons op rest => simp at hsplit
  subst preOps
  cases hrun
  rfl

theorem RootStable.start {n : Nat} {start : Tree} {ops : List Operation}
    (h : RootStable n start ops) : level start = n := by
  exact h [] ops start [] (by simp) (NoRotationRun.nil start)

theorem RootStable.end {n : Nat} {start finish : Tree}
    {ops : List Operation} {ev : List Event}
    (h : RootStable n start ops) (hrun : NoRotationRun start ops finish ev) :
    level finish = n := by
  exact h ops [] finish ev (by simp) hrun

theorem RootStable.tail {n : Nat} {start middle : Tree}
    {op : Operation} {ops : List Operation} {ev : List Event}
    (h : RootStable n start (op :: ops))
    (hstep : NoRotationStep start op middle ev) :
    RootStable n middle ops := by
  intro pre post atBoundary events hsplit hrun
  have hfull : op :: ops = (op :: pre) ++ post := by
    rw [hsplit]
    rfl
  exact h (op :: pre) post atBoundary (ev ++ events) hfull
    (NoRotationRun.cons hstep hrun)

inductive StableValidRun (n : Nat) :
    Tree → List Operation → Tree → List Event → Prop where
  | nil {t : Tree} (hvalid : WAVL t) (hlevel : level t = n) :
      StableValidRun n t [] t []
  | cons {before middle after op ops ev more}
      (hstep : ValidNoRotationStep before op middle ev)
      (hlevel : level before = n)
      (hrest : StableValidRun n middle ops after more) :
      StableValidRun n before (op :: ops) after (ev ++ more)

theorem StableValidRun.toValid {n : Nat} {start finish : Tree}
    {ops : List Operation} {events : List Event}
    (h : StableValidRun n start ops finish events) :
    ValidNoRotationRun start ops finish events := by
  induction h with
  | nil hvalid hlevel => exact ValidNoRotationRun.nil hvalid
  | cons hstep hlevel hrest ih => exact ValidNoRotationRun.cons hstep ih

theorem StableValidRun.start {n : Nat} {start finish : Tree}
    {ops : List Operation} {events : List Event}
    (h : StableValidRun n start ops finish events) : level start = n := by
  cases h with
  | nil hvalid hlevel => exact hlevel
  | cons hstep hlevel hrest => exact hlevel

theorem StableValidRun.end {n : Nat} {start finish : Tree}
    {ops : List Operation} {events : List Event}
    (h : StableValidRun n start ops finish events) : level finish = n := by
  induction h with
  | nil hvalid hlevel => exact hlevel
  | cons hstep hlevel hrest ih => exact ih

theorem StableValidRun.append {n : Nat} {start middle finish : Tree}
    {ops₁ ops₂ : List Operation} {ev₁ ev₂ : List Event}
    (h₁ : StableValidRun n start ops₁ middle ev₁)
    (h₂ : StableValidRun n middle ops₂ finish ev₂) :
    StableValidRun n start (ops₁ ++ ops₂) finish (ev₁ ++ ev₂) := by
  induction h₁ with
  | nil hvalid hlevel => simpa using h₂
  | cons hstep hlevel hrest ih =>
      simpa [List.cons_append, List.append_assoc] using
        (StableValidRun.cons hstep hlevel (ih h₂))

structure DownBoundary (start finish : Tree) (ops : List Operation) where
  preOps : List Operation
  boundaryOp : Operation
  postOps : List Operation
  before : Tree
  after : Tree
  split : ops = preOps ++ boundaryOp :: postOps
  prefixRun : ∃ ev, StableValidRun (level start) start preOps before ev
  boundaryStep : ∃ ev, ValidNoRotationStep before boundaryOp after ev
  suffixRun : ∃ ev, StableValidRun (level after) after postOps finish ev
  dropOnce : level after + 1 = level start

structure UpBoundary (start finish : Tree) (ops : List Operation) where
  preOps : List Operation
  boundaryOp : Operation
  postOps : List Operation
  before : Tree
  after : Tree
  split : ops = preOps ++ boundaryOp :: postOps
  prefixRun : ∃ ev, StableValidRun (level start) start preOps before ev
  boundaryStep : ∃ ev, ValidNoRotationStep before boundaryOp after ev
  suffixRun : ∃ ev, StableValidRun (level after) after postOps finish ev
  riseOnce : level after = level start + 1

def DownSpec (t : Tree) : Prop :=
  ∃ ops ev, ValidNoRotationRun t ops (truncate t) ev ∧
    OpsFrom t ops ∧
    ((t = .nil ∧ ops = []) ∨ Nonempty (DownBoundary t (truncate t) ops))

def UpSpec (t : Tree) : Prop :=
  ∃ ops ev, ValidNoRotationRun (truncate t) ops t ev ∧
    OpsFrom t ops ∧
    ((t = .nil ∧ ops = []) ∨ Nonempty (UpBoundary (truncate t) t ops))

theorem down_spec_nil : DownSpec .nil := by
  refine ⟨[], [], ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
  · exact ValidNoRotationRun.nil wavl_nil
  · simp [OpsFrom]

theorem up_spec_nil : UpSpec .nil := by
  refine ⟨[], [], ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
  · exact ValidNoRotationRun.nil wavl_nil
  · simp [OpsFrom]

theorem down_spec_leaf (key : Rat) :
    DownSpec (.node key 0 .nil .nil) := by
  refine ⟨[.delete key], [.rawDeleteLeaf key], ?_, ?_, Or.inr ?_⟩
  · exact ValidNoRotationRun.cons
      ⟨NoRotationStep.delete (NoRotationDelete.raw key),
        wavl_leaf key, wavl_nil⟩
      (ValidNoRotationRun.nil wavl_nil)
  · simp [OpsFrom, opKey, keys]
  · refine ⟨{
      preOps := [], boundaryOp := .delete key, postOps := [],
      before := .node key 0 .nil .nil, after := .nil,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, dropOnce := ?_ }⟩
    · exact ⟨[], StableValidRun.nil (wavl_leaf key) rfl⟩
    · exact ⟨[.rawDeleteLeaf key],
        ⟨NoRotationStep.delete (NoRotationDelete.raw key),
          wavl_leaf key, wavl_nil⟩⟩
    · exact ⟨[], StableValidRun.nil wavl_nil rfl⟩
    · rfl

theorem up_spec_leaf (key : Rat) :
    UpSpec (.node key 0 .nil .nil) := by
  refine ⟨[.insert key], [.rawInsert key], ?_, ?_, Or.inr ?_⟩
  · exact ValidNoRotationRun.cons
      ⟨NoRotationStep.insert (NoRotationInsert.raw key),
        wavl_nil, wavl_leaf key⟩
      (ValidNoRotationRun.nil (wavl_leaf key))
  · simp [OpsFrom, opKey, keys]
  · refine ⟨{
      preOps := [], boundaryOp := .insert key, postOps := [],
      before := .nil, after := .node key 0 .nil .nil,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, riseOnce := ?_ }⟩
    · exact ⟨[], StableValidRun.nil wavl_nil rfl⟩
    · exact ⟨[.rawInsert key],
        ⟨NoRotationStep.insert (NoRotationInsert.raw key),
          wavl_nil, wavl_leaf key⟩⟩
    · exact ⟨[], StableValidRun.nil (wavl_leaf key) rfl⟩
    · rfl

theorem downSpec_of_single_step {t : Tree} {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep t op (truncate t) ev)
    (hkey : opKey op ∈ keys t)
    (hdrop : level (truncate t) + 1 = level t) : DownSpec t := by
  refine ⟨[op], ev, ?_, ?_, Or.inr ?_⟩
  · simpa using ValidNoRotationRun.cons hstep
      (ValidNoRotationRun.nil hstep.afterValid)
  · intro op' hmem
    simp only [List.mem_singleton] at hmem
    subst op'
    exact hkey
  · refine ⟨{
      preOps := [], boundaryOp := op, postOps := [],
      before := t, after := truncate t,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, dropOnce := hdrop }⟩
    · exact ⟨[], StableValidRun.nil hstep.beforeValid rfl⟩
    · exact ⟨ev, hstep⟩
    · exact ⟨[], StableValidRun.nil hstep.afterValid rfl⟩

theorem upSpec_of_single_step {t : Tree} {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep (truncate t) op t ev)
    (hkey : opKey op ∈ keys t)
    (hrise : level t = level (truncate t) + 1) : UpSpec t := by
  refine ⟨[op], ev, ?_, ?_, Or.inr ?_⟩
  · simpa using ValidNoRotationRun.cons hstep
      (ValidNoRotationRun.nil hstep.afterValid)
  · intro op' hmem
    simp only [List.mem_singleton] at hmem
    subst op'
    exact hkey
  · refine ⟨{
      preOps := [], boundaryOp := op, postOps := [],
      before := truncate t, after := t,
      split := rfl, prefixRun := ?_, boundaryStep := ?_,
      suffixRun := ?_, riseOnce := hrise }⟩
    · exact ⟨[], StableValidRun.nil hstep.beforeValid rfl⟩
    · exact ⟨ev, hstep⟩
    · exact ⟨[], StableValidRun.nil hstep.afterValid rfl⟩

end WAVLTree
