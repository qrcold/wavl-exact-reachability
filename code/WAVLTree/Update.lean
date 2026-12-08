import WAVLTree.Basic

/-!
The classifiers encode the priority of the standard bottom-up repair rules.
`NoRotationInsert` and `NoRotationDelete` are the exact standard paths on
which those classifiers select only Stop, Promotion, or Demotion. A rotation
branch is explicitly represented by the classifier, but its tree transform
is not yet formalized. In particular, these relations cannot be used to
assert that an arbitrary update has been implemented.
-/

namespace WAVLTree

inductive InsertBranch where
  | stop | promote | rotate
  deriving DecidableEq, Repr

inductive DeleteBranch where
  | stop | demote | specialLeafDemote | doubleDemote | rotate
  deriving DecidableEq, Repr

def insertBranch (rank : Nat) (l t : Tree) : InsertBranch :=
  if edge (rank + 1) l ∧ edge (rank + 1) t then .stop
  else if (level l = rank + 1 ∧ level t + 1 = rank + 1) ∨
      (level t = rank + 1 ∧ level l + 1 = rank + 1) then .promote
  else .rotate

def deleteBranch (rank : Nat) (l t : Tree) : DeleteBranch :=
  if rank = 1 ∧ l = .nil ∧ t = .nil then .specialLeafDemote
  else if edge (rank + 1) l ∧ edge (rank + 1) t then .stop
  else if (level l + 3 = rank + 1 ∧ level t + 2 = rank + 1) ∨
      (level t + 3 = rank + 1 ∧ level l + 2 = rank + 1) then .demote
  else if (level l + 3 = rank + 1 ∧ level t + 1 = rank + 1 ∧ is22 t) ∨
      (level t + 3 = rank + 1 ∧ level l + 1 = rank + 1 ∧ is22 l)
    then .doubleDemote
  else .rotate

/-! These are guard checks for the specific standard branches required by
    the paper. They make no existential assertion about a complete trace. -/

theorem insertBranch_promote_left {r : Nat} {l t : Tree}
    (hzero : level l = r + 1) (hsibling : level t + 1 = r + 1) :
    insertBranch r l t = .promote := by
  have hstop : ¬ (edge (r + 1) l ∧ edge (r + 1) t) := by
    intro h
    unfold edge at h
    omega
  simp [insertBranch, hstop, hzero, hsibling]

theorem insertBranch_promote_right {r : Nat} {l t : Tree}
    (hzero : level t = r + 1) (hsibling : level l + 1 = r + 1) :
    insertBranch r l t = .promote := by
  have hstop : ¬ (edge (r + 1) l ∧ edge (r + 1) t) := by
    intro h
    unfold edge at h
    omega
  simp [insertBranch, hstop, hzero, hsibling]

theorem insertBranch_promote_guard {r : Nat} {l t : Tree}
    (h : insertBranch r l t = .promote) :
    (level l = r + 1 ∧ level t + 1 = r + 1) ∨
    (level t = r + 1 ∧ level l + 1 = r + 1) := by
  unfold insertBranch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem deleteBranch_special_leaf :
    deleteBranch 1 .nil .nil = .specialLeafDemote := by
  simp [deleteBranch]

theorem deleteBranch_demote_left {r : Nat} {l t : Tree}
    (hdeficient : level l + 3 = r + 1)
    (hsibling : level t + 2 = r + 1) :
    deleteBranch r l t = .demote := by
  have hspecial : ¬ (r = 1 ∧ l = .nil ∧ t = .nil) := by
    intro h
    rcases h with ⟨hr, hl, _⟩
    subst l
    simp [level] at hdeficient
    omega
  have hstop : ¬ (edge (r + 1) l ∧ edge (r + 1) t) := by
    intro h
    unfold edge at h
    omega
  simp [deleteBranch, hspecial, hstop, hdeficient, hsibling]

theorem deleteBranch_demote_right {r : Nat} {l t : Tree}
    (hdeficient : level t + 3 = r + 1)
    (hsibling : level l + 2 = r + 1) :
    deleteBranch r l t = .demote := by
  have hspecial : ¬ (r = 1 ∧ l = .nil ∧ t = .nil) := by
    intro h
    rcases h with ⟨hr, _, ht⟩
    subst t
    simp [level] at hdeficient
    omega
  have hstop : ¬ (edge (r + 1) l ∧ edge (r + 1) t) := by
    intro h
    unfold edge at h
    omega
  simp [deleteBranch, hspecial, hstop, hdeficient, hsibling]

theorem deleteBranch_stop_22_nonleaf {r : Nat} {l t : Tree}
    (hl : level l + 2 = r + 1) (ht : level t + 2 = r + 1)
    (hnonleaf : l ≠ .nil ∨ t ≠ .nil) :
    deleteBranch r l t = .stop := by
  have hspecial : ¬ (r = 1 ∧ l = .nil ∧ t = .nil) := by
    intro h
    rcases h with ⟨_, hleft, hright⟩
    rcases hnonleaf with hnonleaf | hnonleaf <;> contradiction
  have hstop : edge (r + 1) l ∧ edge (r + 1) t := by
    exact ⟨Or.inr hl, Or.inr ht⟩
  simp [deleteBranch, hspecial, hstop]

inductive Event where
  | rawInsert (key : Rat)
  | rawDeleteLeaf (key : Rat)
  | insertStop (key : Rat)
  | promote (key : Rat)
  | deleteStop (key : Rat)
  | demote (key : Rat)
  | specialLeafDemote (key : Rat)
  | doubleDemote (parent sibling : Rat)
  deriving DecidableEq, Repr

/-! `NoRotationInsert` searches by key and performs a raw insertion at NIL.
    Each ancestor uses the classifier on its actual updated child. -/
inductive NoRotationInsert : Tree → Rat → Tree → List Event → Prop where
  | raw (key : Rat) :
      NoRotationInsert .nil key (.node key 0 .nil .nil) [.rawInsert key]
  | leftStop {key root rank l l' t ev}
      (hkey : key < root)
      (hchild : NoRotationInsert l key l' ev)
      (hbranch : insertBranch rank l' t = .stop) :
      NoRotationInsert (.node root rank l t) key (.node root rank l' t)
        (ev ++ [.insertStop root])
  | leftPromote {key root rank l l' t ev}
      (hkey : key < root)
      (hchild : NoRotationInsert l key l' ev)
      (hbranch : insertBranch rank l' t = .promote) :
      NoRotationInsert (.node root rank l t) key (.node root (rank + 1) l' t)
        (ev ++ [.promote root])
  | rightStop {key root rank l t t' ev}
      (hkey : root < key)
      (hchild : NoRotationInsert t key t' ev)
      (hbranch : insertBranch rank l t' = .stop) :
      NoRotationInsert (.node root rank l t) key (.node root rank l t')
        (ev ++ [.insertStop root])
  | rightPromote {key root rank l t t' ev}
      (hkey : root < key)
      (hchild : NoRotationInsert t key t' ev)
      (hbranch : insertBranch rank l t' = .promote) :
      NoRotationInsert (.node root rank l t) key (.node root (rank + 1) l t')
        (ev ++ [.promote root])

/-! Only a current rank-zero leaf may be raw-deleted. This matches every
    raw deletion in the paper's `Down` construction and avoids transplant. -/
inductive NoRotationDelete : Tree → Rat → Tree → List Event → Prop where
  | raw (key : Rat) :
      NoRotationDelete (.node key 0 .nil .nil) key .nil [.rawDeleteLeaf key]
  | leftStop {key root rank l l' t ev}
      (hkey : key < root)
      (hchild : NoRotationDelete l key l' ev)
      (hbranch : deleteBranch rank l' t = .stop) :
      NoRotationDelete (.node root rank l t) key (.node root rank l' t)
        (ev ++ [.deleteStop root])
  | leftDemote {key root rank l l' t ev}
      (hkey : key < root)
      (hchild : NoRotationDelete l key l' ev)
      (hbranch : deleteBranch (rank + 1) l' t = .demote) :
      NoRotationDelete (.node root (rank + 1) l t) key
        (.node root rank l' t) (ev ++ [.demote root])
  | leftSpecial {key root l l' t ev}
      (hkey : key < root)
      (hchild : NoRotationDelete l key l' ev)
      (hbranch : deleteBranch 1 l' t = .specialLeafDemote) :
      NoRotationDelete (.node root 1 l t) key
        (.node root 0 l' t) (ev ++ [.specialLeafDemote root])
  | leftDoubleDemote {key root sibling r l l' sl sr ev}
      (hkey : key < root)
      (hchild : NoRotationDelete l key l' ev)
      (hbranch : deleteBranch (r + 2) l' (.node sibling (r + 1) sl sr) =
        .doubleDemote) :
      NoRotationDelete
        (.node root (r + 2) l (.node sibling (r + 1) sl sr)) key
        (.node root (r + 1) l' (.node sibling r sl sr))
        (ev ++ [.doubleDemote root sibling])

  | rightStop {key root rank l t t' ev}
      (hkey : root < key)
      (hchild : NoRotationDelete t key t' ev)
      (hbranch : deleteBranch rank l t' = .stop) :
      NoRotationDelete (.node root rank l t) key (.node root rank l t')
        (ev ++ [.deleteStop root])
  | rightDemote {key root rank l t t' ev}
      (hkey : root < key)
      (hchild : NoRotationDelete t key t' ev)
      (hbranch : deleteBranch (rank + 1) l t' = .demote) :
      NoRotationDelete (.node root (rank + 1) l t) key
        (.node root rank l t') (ev ++ [.demote root])
  | rightSpecial {key root l t t' ev}
      (hkey : root < key)
      (hchild : NoRotationDelete t key t' ev)
      (hbranch : deleteBranch 1 l t' = .specialLeafDemote) :
      NoRotationDelete (.node root 1 l t) key
        (.node root 0 l t') (ev ++ [.specialLeafDemote root])
  | rightDoubleDemote {key root sibling r t t' sl sr ev}
      (hkey : root < key)
      (hchild : NoRotationDelete t key t' ev)
      (hbranch : deleteBranch (r + 2) (.node sibling (r + 1) sl sr) t' =
        .doubleDemote) :
      NoRotationDelete
        (.node root (r + 2) (.node sibling (r + 1) sl sr) t) key
        (.node root (r + 1) (.node sibling r sl sr) t')
        (ev ++ [.doubleDemote root sibling])

theorem NoRotationInsert.ordered {before after : Tree} {key : Rat}
    {events : List Event} (h : NoRotationInsert before key after events)
    {lo hi : Option Rat} (hordered : Ordered lo hi before)
    (hwithin : keyWithin lo hi key) : Ordered lo hi after := by
  induction h generalizing lo hi with
  | raw key => exact ⟨hwithin, trivial, trivial⟩
  | @leftStop key root rank l l' t ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      refine ⟨hk, ih hl ?_, hr⟩
      exact ⟨hwithin.1, by
        intro b hb
        cases hb
        exact hkey⟩
  | @leftPromote key root rank l l' t ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      refine ⟨hk, ih hl ?_, hr⟩
      exact ⟨hwithin.1, by
        intro b hb
        cases hb
        exact hkey⟩
  | @rightStop key root rank l t t' ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      refine ⟨hk, hl, ih hr ?_⟩
      exact ⟨by
        intro a ha
        cases ha
        exact hkey, hwithin.2⟩
  | @rightPromote key root rank l t t' ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      refine ⟨hk, hl, ih hr ?_⟩
      exact ⟨by
        intro a ha
        cases ha
        exact hkey, hwithin.2⟩

theorem NoRotationDelete.ordered {before after : Tree} {key : Rat}
    {events : List Event} (h : NoRotationDelete before key after events)
    {lo hi : Option Rat} (hordered : Ordered lo hi before) :
    Ordered lo hi after := by
  induction h generalizing lo hi with
  | raw key => trivial
  | @leftStop key root rank l l' t ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, ih hl, hr⟩
  | @leftDemote key root rank l l' t ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, ih hl, hr⟩
  | @leftSpecial key root l l' t ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, ih hl, hr⟩
  | @leftDoubleDemote key root sibling r l l' sl sr ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      rcases hr with ⟨hsk, hsl, hsr⟩
      exact ⟨hk, ih hl, ⟨hsk, hsl, hsr⟩⟩
  | @rightStop key root rank l t t' ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, hl, ih hr⟩
  | @rightDemote key root rank l t t' ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, hl, ih hr⟩
  | @rightSpecial key root l t t' ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      exact ⟨hk, hl, ih hr⟩
  | @rightDoubleDemote key root sibling r t t' sl sr ev hkey hchild hbranch ih =>
      rcases hordered with ⟨hk, hl, hr⟩
      rcases hl with ⟨hsk, hsl, hsr⟩
      exact ⟨hk, ⟨hsk, hsl, hsr⟩, ih hr⟩
inductive Operation where
  | insert (key : Rat)
  | delete (key : Rat)
  deriving DecidableEq, Repr

def opKey : Operation → Rat
  | .insert k => k
  | .delete k => k

inductive NoRotationStep : Tree → Operation → Tree → List Event → Prop where
  | insert {before after key ev}
      (h : NoRotationInsert before key after ev) :
      NoRotationStep before (.insert key) after ev
  | delete {before after key ev}
      (h : NoRotationDelete before key after ev) :
      NoRotationStep before (.delete key) after ev

theorem NoRotationStep.ordered {before after : Tree} {op : Operation}
    {events : List Event} (h : NoRotationStep before op after events)
    {lo hi : Option Rat} (hordered : Ordered lo hi before)
    (hwithin : keyWithin lo hi (opKey op)) : Ordered lo hi after := by
  cases h with
  | insert h => exact h.ordered hordered hwithin
  | delete h => exact h.ordered hordered

inductive NoRotationRun : Tree → List Operation → Tree → List Event → Prop where
  | nil (t : Tree) : NoRotationRun t [] t []
  | cons {before middle after op ops ev more}
      (hstep : NoRotationStep before op middle ev)
      (hrest : NoRotationRun middle ops after more) :
      NoRotationRun before (op :: ops) after (ev ++ more)

structure ValidNoRotationStep
    (before : Tree) (op : Operation) (after : Tree) (events : List Event) : Prop where
  step : NoRotationStep before op after events
  beforeValid : WAVL before
  afterValid : WAVL after

inductive ValidNoRotationRun : Tree → List Operation → Tree → List Event → Prop where
  | nil {t : Tree} (h : WAVL t) : ValidNoRotationRun t [] t []
  | cons {before middle after op ops ev more}
      (hstep : ValidNoRotationStep before op middle ev)
      (hrest : ValidNoRotationRun middle ops after more) :
      ValidNoRotationRun before (op :: ops) after (ev ++ more)

theorem ValidNoRotationRun.ordered_of_within {before after : Tree}
    {ops : List Operation} {events : List Event}
    (h : ValidNoRotationRun before ops after events)
    {lo hi : Option Rat} (hordered : Ordered lo hi before)
    (hops : ∀ op, op ∈ ops → keyWithin lo hi (opKey op)) :
    Ordered lo hi after := by
  induction h generalizing lo hi with
  | nil => exact hordered
  | @cons before middle after op ops ev more hstep hrest ih =>
      have hkey : keyWithin lo hi (opKey op) :=
        hops op (by simp)
      have hmid := hstep.step.ordered hordered hkey
      apply ih hmid
      intro op' hmem
      exact hops op' (by simp [hmem])

theorem ValidNoRotationRun.toNoRotationRun {before after : Tree}
    {ops : List Operation} {events : List Event}
    (h : ValidNoRotationRun before ops after events) :
    NoRotationRun before ops after events := by
  induction h with
  | nil => exact NoRotationRun.nil _
  | cons hstep hrest ih => exact NoRotationRun.cons hstep.step ih

theorem ValidNoRotationRun.append {start middle finish : Tree}
    {ops₁ ops₂ : List Operation} {ev₁ ev₂ : List Event}
    (h₁ : ValidNoRotationRun start ops₁ middle ev₁)
    (h₂ : ValidNoRotationRun middle ops₂ finish ev₂) :
    ValidNoRotationRun start (ops₁ ++ ops₂) finish (ev₁ ++ ev₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hstep hrest ih =>
      simpa [List.cons_append, List.append_assoc] using
        (ValidNoRotationRun.cons hstep (ih h₂))

def NoRotationReachable (t : Tree) : Prop :=
  ∃ ops ev, NoRotationRun .nil ops t ev

/-! The rank-one `(1,1)` case executes two real key-directed updates.
    The second deletion takes the exceptional leaf demotion, while the
    first insertion promotes the parent with a 1-child sibling. -/

theorem rank_one_down_run (leftKey rootKey rightKey : Rat)
    (hleft : leftKey < rootKey) (hright : rootKey < rightKey) :
    NoRotationRun
      (.node rootKey 1
        (.node leftKey 0 .nil .nil) (.node rightKey 0 .nil .nil))
      [.delete leftKey, .delete rightKey]
      (.node rootKey 0 .nil .nil)
      [.rawDeleteLeaf leftKey, .deleteStop rootKey,
        .rawDeleteLeaf rightKey, .specialLeafDemote rootKey] := by
  have hstop : deleteBranch 1 .nil (.node rightKey 0 .nil .nil) = .stop := by
    rfl
  have hspecial : deleteBranch 1 .nil .nil = .specialLeafDemote :=
    deleteBranch_special_leaf
  apply NoRotationRun.cons
    (NoRotationStep.delete
      (NoRotationDelete.leftStop hleft (NoRotationDelete.raw leftKey) hstop))
  apply NoRotationRun.cons
    (NoRotationStep.delete
      (NoRotationDelete.rightSpecial hright
        (NoRotationDelete.raw rightKey) hspecial))
  exact NoRotationRun.nil _

theorem rank_one_up_run (leftKey rootKey rightKey : Rat)
    (hleft : leftKey < rootKey) (hright : rootKey < rightKey) :
    NoRotationRun (.node rootKey 0 .nil .nil)
      [.insert leftKey, .insert rightKey]
      (.node rootKey 1
        (.node leftKey 0 .nil .nil) (.node rightKey 0 .nil .nil))
      [.rawInsert leftKey, .promote rootKey,
        .rawInsert rightKey, .insertStop rootKey] := by
  have hpromote :
      insertBranch 0 (.node leftKey 0 .nil .nil) .nil = .promote := by
    rfl
  have hstop :
      insertBranch 1 (.node leftKey 0 .nil .nil)
        (.node rightKey 0 .nil .nil) = .stop := by
    rfl
  apply NoRotationRun.cons
    (NoRotationStep.insert
      (NoRotationInsert.leftPromote hleft (NoRotationInsert.raw leftKey) hpromote))
  apply NoRotationRun.cons
    (NoRotationStep.insert
      (NoRotationInsert.rightStop hright
        (NoRotationInsert.raw rightKey) hstop))
  exact NoRotationRun.nil _

private theorem wavl_rank_one_two_leaves (a x b : Rat)
    (ha : a < x) (hb : x < b) :
    WAVL (.node x 1 (.node a 0 .nil .nil) (.node b 0 .nil .nil)) := by
  constructor
  · apply RankWAVL.node (wavl_leaf a).1 (wavl_leaf b).1
    · exact Or.inl rfl
    · exact Or.inl rfl
    · intro h
      cases h
  · simp [Ordered, keyWithin, ha, hb]

private theorem wavl_rank_one_right_leaf (x b : Rat) (hb : x < b) :
    WAVL (.node x 1 .nil (.node b 0 .nil .nil)) := by
  constructor
  · apply RankWAVL.node RankWAVL.nil (wavl_leaf b).1
    · exact Or.inr rfl
    · exact Or.inl rfl
    · intro _ h
      cases h
  · simp [Ordered, keyWithin, hb]

private theorem wavl_rank_one_left_leaf (a x : Rat) (ha : a < x) :
    WAVL (.node x 1 (.node a 0 .nil .nil) .nil) := by
  constructor
  · apply RankWAVL.node (wavl_leaf a).1 RankWAVL.nil
    · exact Or.inl rfl
    · exact Or.inr rfl
    · intro h _
      cases h
  · simp [Ordered, keyWithin, ha]

theorem rank_one_down_valid_run (a x b : Rat)
    (ha : a < x) (hb : x < b) :
    ValidNoRotationRun
      (.node x 1 (.node a 0 .nil .nil) (.node b 0 .nil .nil))
      [.delete a, .delete b] (.node x 0 .nil .nil)
      [.rawDeleteLeaf a, .deleteStop x,
        .rawDeleteLeaf b, .specialLeafDemote x] := by
  have hstop : deleteBranch 1 .nil (.node b 0 .nil .nil) = .stop := rfl
  have hspecial := deleteBranch_special_leaf
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.delete
      (NoRotationDelete.leftStop ha (NoRotationDelete.raw a) hstop),
      wavl_rank_one_two_leaves a x b ha hb,
      wavl_rank_one_right_leaf x b hb⟩
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.delete
      (NoRotationDelete.rightSpecial hb (NoRotationDelete.raw b) hspecial),
      wavl_rank_one_right_leaf x b hb, wavl_leaf x⟩
  exact ValidNoRotationRun.nil (wavl_leaf x)

theorem rank_one_up_valid_run (a x b : Rat)
    (ha : a < x) (hb : x < b) :
    ValidNoRotationRun (.node x 0 .nil .nil)
      [.insert a, .insert b]
      (.node x 1 (.node a 0 .nil .nil) (.node b 0 .nil .nil))
      [.rawInsert a, .promote x, .rawInsert b, .insertStop x] := by
  have hpromote : insertBranch 0 (.node a 0 .nil .nil) .nil = .promote := rfl
  have hstop : insertBranch 1 (.node a 0 .nil .nil)
      (.node b 0 .nil .nil) = .stop := rfl
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.insert
      (NoRotationInsert.leftPromote ha (NoRotationInsert.raw a) hpromote),
      wavl_leaf x, wavl_rank_one_left_leaf a x ha⟩
  apply ValidNoRotationRun.cons
    ⟨NoRotationStep.insert
      (NoRotationInsert.rightStop hb (NoRotationInsert.raw b) hstop),
      wavl_rank_one_left_leaf a x ha,
      wavl_rank_one_two_leaves a x b ha hb⟩
  exact ValidNoRotationRun.nil (wavl_rank_one_two_leaves a x b ha hb)

end WAVLTree
