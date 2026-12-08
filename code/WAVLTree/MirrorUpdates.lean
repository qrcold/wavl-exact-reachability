import WAVLTree.RankShiftCost
import Mathlib.Data.Rat.Lemmas

namespace WAVLTree

private theorem mirror_lt {a b : Rat} (h : a < b) : -b < -a := by
  simpa using h

/-- Reflection changes key signs and exchanges the two children. -/
def mirrorTree : Tree → Tree
  | .nil => .nil
  | .node k r l u => .node (-k) r (mirrorTree u) (mirrorTree l)

def mirrorOp : Operation → Operation
  | .insert k => .insert (-k)
  | .delete k => .delete (-k)

def mirrorEvent : Event → Event
  | .rawInsert k => .rawInsert (-k)
  | .rawDeleteLeaf k => .rawDeleteLeaf (-k)
  | .insertStop k => .insertStop (-k)
  | .promote k => .promote (-k)
  | .deleteStop k => .deleteStop (-k)
  | .demote k => .demote (-k)
  | .specialLeafDemote k => .specialLeafDemote (-k)
  | .doubleDemote k s => .doubleDemote (-k) (-s)

def mirrorBound (b : Option Rat) : Option Rat := b.map Neg.neg

@[simp] theorem mirrorTree_involutive (t : Tree) : mirrorTree (mirrorTree t) = t := by
  induction t with
  | nil => rfl
  | node k r l u il iu => simp [mirrorTree, il, iu]

@[simp] theorem mirrorOp_involutive (op : Operation) : mirrorOp (mirrorOp op) = op := by
  cases op <;> simp [mirrorOp]

@[simp] theorem mirrorEvent_involutive (e : Event) : mirrorEvent (mirrorEvent e) = e := by
  cases e <;> simp [mirrorEvent]

@[simp] theorem mirrorOps_involutive (ops : List Operation) :
    (ops.map mirrorOp).map mirrorOp = ops := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem mirrorEvents_involutive (ev : List Event) :
    (ev.map mirrorEvent).map mirrorEvent = ev := by
  simp [List.map_map, Function.comp_def]

@[simp] theorem insertCount_mirror (ops : List Operation) :
    insertCount (ops.map mirrorOp) = insertCount ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [mirrorOp, insertCount, ih]

@[simp] theorem deleteCount_mirror (ops : List Operation) :
    deleteCount (ops.map mirrorOp) = deleteCount ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [mirrorOp, deleteCount, ih]

@[simp] theorem mirrorBound_involutive (b : Option Rat) : mirrorBound (mirrorBound b) = b := by
  cases b <;> simp [mirrorBound]

@[simp] theorem mirrorTree_level (t : Tree) : level (mirrorTree t) = level t := by
  cases t <;> rfl

@[simp] theorem mirrorTree_size (t : Tree) : size (mirrorTree t) = size t := by
  induction t with
  | nil => rfl
  | node k r l u il iu => simp [mirrorTree, size, il, iu, Nat.add_comm]

@[simp] theorem mirrorTree_eq_nil (t : Tree) : mirrorTree t = .nil ↔ t = .nil := by
  cases t <;> simp [mirrorTree]

@[simp] theorem mirrorTree_truncate (t : Tree) :
    mirrorTree (truncate t) = truncate (mirrorTree t) := by
  induction t with
  | nil => rfl
  | node k r l u il iu => cases r <;> simp [truncate, mirrorTree, il, iu]

@[simp] theorem mirrorTree_edge (p : Nat) (t : Tree) : edge p (mirrorTree t) ↔ edge p t := by
  simp only [edge, mirrorTree_level]

@[simp] theorem mirrorTree_is22 (t : Tree) : is22 (mirrorTree t) ↔ is22 t := by
  cases t <;> simp [is22, mirrorTree, and_comm]

theorem RankWAVL.mirror {t : Tree} (h : RankWAVL t) : RankWAVL (mirrorTree t) := by
  induction h with
  | nil => exact .nil
  | @node k r l u hl hu el eu leaf il iu =>
      apply RankWAVL.node iu il
      · simpa using eu
      · simpa using el
      · intro hu' hl'
        exact leaf ((mirrorTree_eq_nil l).mp hl') ((mirrorTree_eq_nil u).mp hu')

theorem RankAVL.mirror {t : Tree} (h : RankAVL t) : RankAVL (mirrorTree t) := by
  induction h with
  | nil => exact .nil
  | @node k r l u hl hu el eu one il iu =>
      apply RankAVL.node iu il
      · simpa using eu
      · simpa using el
      · simpa [or_comm] using one

@[simp] theorem keyWithin_mirror (lo hi : Option Rat) (k : Rat) :
    keyWithin (mirrorBound hi) (mirrorBound lo) (-k) ↔ keyWithin lo hi k := by
  cases lo <;> cases hi <;> simp [mirrorBound, keyWithin, and_comm]

theorem Ordered.mirror {lo hi : Option Rat} {t : Tree} (h : Ordered lo hi t) :
    Ordered (mirrorBound hi) (mirrorBound lo) (mirrorTree t) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node k r l u il iu =>
      rcases h with ⟨hk, hl, hu⟩
      refine ⟨(keyWithin_mirror lo hi k).mpr hk, ?_, ?_⟩
      · simpa [mirrorBound] using iu hu
      · simpa [mirrorBound] using il hl

theorem WAVL.mirror {t : Tree} (h : WAVL t) : WAVL (mirrorTree t) := by
  exact ⟨h.1.mirror, by simpa [mirrorBound] using h.2.mirror⟩

theorem AVL.mirror {t : Tree} (h : AVL t) : AVL (mirrorTree t) := by
  exact ⟨h.1.mirror, by simpa [mirrorBound] using h.2.mirror⟩

@[simp] theorem insertBranch_mirror (r : Nat) (l u : Tree) :
    insertBranch r (mirrorTree u) (mirrorTree l) = insertBranch r l u := by
  simp [insertBranch, and_comm, or_comm]

@[simp] theorem deleteBranch_mirror (r : Nat) (l u : Tree) :
    deleteBranch r (mirrorTree u) (mirrorTree l) = deleteBranch r l u := by
  simp [deleteBranch, and_comm, and_left_comm, and_assoc, or_comm]

theorem NoRotationInsert.mirror {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationInsert before key after ev) :
    NoRotationInsert (mirrorTree before) (-key) (mirrorTree after) (ev.map mirrorEvent) := by
  induction h with
  | raw key => exact .raw (-key)
  | leftStop hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationInsert.rightStop (mirror_lt hkey) ih (by simpa using hb))
  | leftPromote hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationInsert.rightPromote (mirror_lt hkey) ih (by simpa using hb))
  | rightStop hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationInsert.leftStop (mirror_lt hkey) ih (by simpa using hb))
  | rightPromote hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationInsert.leftPromote (mirror_lt hkey) ih (by simpa using hb))

theorem NoRotationDelete.mirror {before after : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationDelete before key after ev) :
    NoRotationDelete (mirrorTree before) (-key) (mirrorTree after) (ev.map mirrorEvent) := by
  induction h with
  | raw key => exact .raw (-key)
  | leftStop hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.rightStop (mirror_lt hkey) ih (by simpa using hb))
  | leftDemote hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.rightDemote (mirror_lt hkey) ih (by simpa using hb))
  | leftSpecial hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.rightSpecial (mirror_lt hkey) ih (by simpa using hb))
  | @leftDoubleDemote key root sibling r l l' sl sr ev hkey hc hb ih =>
      have hb' : deleteBranch (r+2) (mirrorTree (.node sibling (r+1) sl sr))
          (mirrorTree l') = .doubleDemote := by simpa using hb
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.rightDoubleDemote (mirror_lt hkey) ih hb')
  | rightStop hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.leftStop (mirror_lt hkey) ih (by simpa using hb))
  | rightDemote hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.leftDemote (mirror_lt hkey) ih (by simpa using hb))
  | rightSpecial hkey hc hb ih =>
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.leftSpecial (mirror_lt hkey) ih (by simpa using hb))
  | @rightDoubleDemote key root sibling r u u' sl sr ev hkey hc hb ih =>
      have hb' : deleteBranch (r+2) (mirrorTree u')
          (mirrorTree (.node sibling (r+1) sl sr)) = .doubleDemote := by simpa using hb
      simpa [mirrorTree, mirrorEvent] using
        (NoRotationDelete.leftDoubleDemote (mirror_lt hkey) ih hb')

@[simp] theorem mirrorOp_key (op : Operation) : opKey (mirrorOp op) = -(opKey op) := by
  cases op <;> rfl

theorem NoRotationStep.mirror {before after : Tree} {op : Operation} {ev : List Event}
    (h : NoRotationStep before op after ev) :
    NoRotationStep (mirrorTree before) (mirrorOp op) (mirrorTree after) (ev.map mirrorEvent) := by
  cases h with
  | insert h => exact .insert h.mirror
  | delete h => exact .delete h.mirror

theorem ValidNoRotationStep.mirror {before after : Tree} {op : Operation} {ev : List Event}
    (h : ValidNoRotationStep before op after ev) :
    ValidNoRotationStep (mirrorTree before) (mirrorOp op) (mirrorTree after) (ev.map mirrorEvent) :=
  ⟨h.step.mirror, h.beforeValid.mirror, h.afterValid.mirror⟩

theorem NoRotationRun.mirror {before after : Tree} {ops : List Operation} {ev : List Event}
    (h : NoRotationRun before ops after ev) :
    NoRotationRun (mirrorTree before) (ops.map mirrorOp) (mirrorTree after) (ev.map mirrorEvent) := by
  induction h with
  | nil t => exact .nil _
  | cons hs hr ih => simpa using NoRotationRun.cons hs.mirror ih

theorem ValidNoRotationRun.mirror {before after : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun before ops after ev) :
    ValidNoRotationRun (mirrorTree before) (ops.map mirrorOp) (mirrorTree after) (ev.map mirrorEvent) := by
  induction h with
  | nil ht => exact .nil ht.mirror
  | cons hs hr ih => simpa using ValidNoRotationRun.cons hs.mirror ih

@[simp] theorem mem_keys_mirror (t : Tree) (k : Rat) :
    k ∈ keys (mirrorTree t) ↔ -k ∈ keys t := by
  induction t with
  | nil => simp [mirrorTree, keys]
  | node root r l u il iu =>
      have eq : (k = -root) ↔ (-k = root) := by
        constructor
        · intro h; rw [h]; simp
        · intro h
          have hn := congrArg (fun q : Rat => -q) h
          simpa using hn
      simp [mirrorTree, keys, il, iu, eq, or_comm]

theorem OpsFrom.mirror {t : Tree} {ops : List Operation} (h : OpsFrom t ops) :
    OpsFrom (mirrorTree t) (ops.map mirrorOp) := by
  intro op hop
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hop
  simpa using h p hp

theorem RootStable.mirror {n : Nat} {start : Tree} {ops : List Operation}
    (h : RootStable n start ops) : RootStable n (mirrorTree start) (ops.map mirrorOp) := by
  intro pre post atBoundary events hsplit hrun
  have split : ops = pre.map mirrorOp ++ post.map mirrorOp := by
    have reflected := congrArg (List.map mirrorOp) hsplit
    rw [mirrorOps_involutive, List.map_append] at reflected
    exact reflected
  have run : NoRotationRun start (pre.map mirrorOp) (mirrorTree atBoundary)
      (events.map mirrorEvent) := by simpa using hrun.mirror
  have root := h _ _ _ _ split run
  simpa using root

theorem StableValidRun.mirror {n : Nat} {before after : Tree}
    {ops : List Operation} {ev : List Event} (h : StableValidRun n before ops after ev) :
    StableValidRun n (mirrorTree before) (ops.map mirrorOp) (mirrorTree after) (ev.map mirrorEvent) := by
  induction h with
  | nil ht hl => exact .nil ht.mirror (by simpa using hl)
  | cons hs hl hr ih => simpa using StableValidRun.cons hs.mirror (by simpa using hl) ih

def DownBoundary.mirror {start finish : Tree} {ops : List Operation}
    (h : DownBoundary start finish ops) :
    DownBoundary (mirrorTree start) (mirrorTree finish) (ops.map mirrorOp) where
  preOps := h.preOps.map mirrorOp
  boundaryOp := mirrorOp h.boundaryOp
  postOps := h.postOps.map mirrorOp
  before := mirrorTree h.before
  after := mirrorTree h.after
  split := by simp [h.split]
  prefixRun := by obtain ⟨ev, he⟩ := h.prefixRun; exact ⟨ev.map mirrorEvent, by simpa using he.mirror⟩
  boundaryStep := by obtain ⟨ev, he⟩ := h.boundaryStep; exact ⟨ev.map mirrorEvent, he.mirror⟩
  suffixRun := by obtain ⟨ev, he⟩ := h.suffixRun; exact ⟨ev.map mirrorEvent, by simpa using he.mirror⟩
  dropOnce := by simpa using h.dropOnce

def UpBoundary.mirror {start finish : Tree} {ops : List Operation}
    (h : UpBoundary start finish ops) :
    UpBoundary (mirrorTree start) (mirrorTree finish) (ops.map mirrorOp) where
  preOps := h.preOps.map mirrorOp
  boundaryOp := mirrorOp h.boundaryOp
  postOps := h.postOps.map mirrorOp
  before := mirrorTree h.before
  after := mirrorTree h.after
  split := by simp [h.split]
  prefixRun := by obtain ⟨ev, he⟩ := h.prefixRun; exact ⟨ev.map mirrorEvent, by simpa using he.mirror⟩
  boundaryStep := by obtain ⟨ev, he⟩ := h.boundaryStep; exact ⟨ev.map mirrorEvent, he.mirror⟩
  suffixRun := by obtain ⟨ev, he⟩ := h.suffixRun; exact ⟨ev.map mirrorEvent, by simpa using he.mirror⟩
  riseOnce := by simpa using h.riseOnce

theorem DownSpec.mirror {t : Tree} (h : DownSpec t) : DownSpec (mirrorTree t) := by
  obtain ⟨ops, ev, hr, hs, hb⟩ := h
  refine ⟨ops.map mirrorOp, ev.map mirrorEvent, by simpa using hr.mirror, hs.mirror, ?_⟩
  rcases hb with hb | hb
  · obtain ⟨ht, ho⟩ := hb
    exact Or.inl ⟨by simp [ht, mirrorTree], by simp [ho]⟩
  · obtain ⟨hb⟩ := hb
    exact Or.inr ⟨by simpa using hb.mirror⟩

theorem UpSpec.mirror {t : Tree} (h : UpSpec t) : UpSpec (mirrorTree t) := by
  obtain ⟨ops, ev, hr, hs, hb⟩ := h
  refine ⟨ops.map mirrorOp, ev.map mirrorEvent, by simpa using hr.mirror, hs.mirror, ?_⟩
  rcases hb with hb | hb
  · obtain ⟨ht, ho⟩ := hb
    exact Or.inl ⟨by simp [ht, mirrorTree], by simp [ho]⟩
  · obtain ⟨hb⟩ := hb
    exact Or.inr ⟨by simpa using hb.mirror⟩

end WAVLTree
