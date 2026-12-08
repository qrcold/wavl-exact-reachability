import WAVLTree.PeakDown

/-! Counts are update occurrences.  The fixed final target is used only to
classify keys; no assumption that a target key is inserted just once is made.
The live-key interface is compatible with the original NIL provenance and
does not introduce allocation identities. -/

namespace WAVLTree

def insertCountWhere (p : Rat → Bool) : List Operation → Nat
  | [] => 0
  | .insert k :: ops => insertCountWhere p ops + if p k then 1 else 0
  | .delete _ :: ops => insertCountWhere p ops

def deleteCountWhere (p : Rat → Bool) : List Operation → Nat
  | [] => 0
  | .insert _ :: ops => deleteCountWhere p ops
  | .delete k :: ops => deleteCountWhere p ops + if p k then 1 else 0

def liveCountWhere (p : Rat → Bool) : Tree → Nat
  | .nil => 0
  | .node k _ l r => liveCountWhere p l + liveCountWhere p r +
      if p k then 1 else 0

def targetKey (target : Tree) (key : Rat) : Bool := decide (key ∈ keys target)

abbrev origInsertCount (target : Tree) := insertCountWhere (targetKey target)
abbrev origDeleteCount (target : Tree) := deleteCountWhere (targetKey target)
abbrev auxInsertCount (target : Tree) := insertCountWhere (fun k => !targetKey target k)
abbrev auxDeleteCount (target : Tree) := deleteCountWhere (fun k => !targetKey target k)
abbrev origLiveCount (target : Tree) := liveCountWhere (targetKey target)
abbrev auxLiveCount (target : Tree) := liveCountWhere (fun k => !targetKey target k)

@[simp] theorem insertCount_append (a b : List Operation) :
    insertCount (a ++ b) = insertCount a + insertCount b := by
  induction a with
  | nil => simp [insertCount]
  | cons op a ih => cases op <;> simp only [List.cons_append, insertCount] <;> omega

@[simp] theorem deleteCount_append (a b : List Operation) :
    deleteCount (a ++ b) = deleteCount a + deleteCount b := by
  induction a with
  | nil => simp [deleteCount]
  | cons op a ih => cases op <;> simp only [List.cons_append, deleteCount] <;> omega

@[simp] theorem insertCountWhere_append (p : Rat → Bool) (a b : List Operation) :
    insertCountWhere p (a ++ b) = insertCountWhere p a + insertCountWhere p b := by
  induction a with
  | nil => simp [insertCountWhere]
  | cons op a ih =>
      cases op <;> simp only [List.cons_append, insertCountWhere] <;> omega

@[simp] theorem deleteCountWhere_append (p : Rat → Bool) (a b : List Operation) :
    deleteCountWhere p (a ++ b) = deleteCountWhere p a + deleteCountWhere p b := by
  induction a with
  | nil => simp [deleteCountWhere]
  | cons op a ih =>
      cases op <;> simp only [List.cons_append, deleteCountWhere] <;> omega

theorem operation_length_accounting (ops : List Operation) :
    ops.length = insertCount ops + deleteCount ops := by
  induction ops with
  | nil => simp [insertCount, deleteCount]
  | cons op ops ih => cases op <;> simp [insertCount, deleteCount] at * <;> omega

theorem insertCountWhere_partition (p : Rat → Bool) (ops : List Operation) :
    insertCountWhere p ops + insertCountWhere (fun k => !p k) ops = insertCount ops := by
  induction ops with
  | nil => simp [insertCountWhere, insertCount]
  | cons op ops ih =>
      cases op with
      | insert k => cases hp : p k <;> simp [insertCountWhere, insertCount, hp] at * <;> omega
      | delete k => simpa [insertCountWhere, insertCount] using ih

theorem deleteCountWhere_partition (p : Rat → Bool) (ops : List Operation) :
    deleteCountWhere p ops + deleteCountWhere (fun k => !p k) ops = deleteCount ops := by
  induction ops with
  | nil => simp [deleteCountWhere, deleteCount]
  | cons op ops ih =>
      cases op with
      | delete k => cases hp : p k <;> simp [deleteCountWhere, deleteCount, hp] at * <;> omega
      | insert k => simpa [deleteCountWhere, deleteCount] using ih

theorem liveCountWhere_eq_size {p : Rat → Bool} {t : Tree}
    (hall : ∀ k, k ∈ keys t → p k = true) : liveCountWhere p t = size t := by
  induction t with
  | nil => rfl
  | node k rank l r ihl ihr =>
      have hk := hall k (by simp [keys])
      have hl := ihl (by intro x hx; exact hall x (by simp [keys, hx]))
      have hr := ihr (by intro x hx; exact hall x (by simp [keys, hx]))
      simp [liveCountWhere, size, hk, hl, hr]

theorem liveCountWhere_eq_zero {p : Rat → Bool} {t : Tree}
    (hall : ∀ k, k ∈ keys t → p k = false) : liveCountWhere p t = 0 := by
  induction t with
  | nil => rfl
  | node k rank l r ihl ihr =>
      have hk := hall k (by simp [keys])
      have hl := ihl (by intro x hx; exact hall x (by simp [keys, hx]))
      have hr := ihr (by intro x hx; exact hall x (by simp [keys, hx]))
      simp [liveCountWhere, hk, hl, hr]

@[simp] theorem origLiveCount_target (target : Tree) :
    origLiveCount target target = size target := by
  apply liveCountWhere_eq_size
  intro k hk
  simp [targetKey, hk]

@[simp] theorem auxLiveCount_target (target : Tree) :
    auxLiveCount target target = 0 := by
  apply liveCountWhere_eq_zero
  intro k hk
  simp [targetKey, hk]

theorem NoRotationInsert.live_count {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev) (p : Rat → Bool) :
    liveCountWhere p after = liveCountWhere p before + if p key then 1 else 0 := by
  induction h <;> simp [liveCountWhere] at * <;> omega

theorem NoRotationDelete.live_count {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationDelete before key after ev) (p : Rat → Bool) :
    liveCountWhere p after + (if p key then 1 else 0) = liveCountWhere p before := by
  induction h <;> simp [liveCountWhere] at * <;> omega

theorem RunStates.classified_balance {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) (p : Rat → Bool) :
    liveCountWhere p finish + deleteCountWhere p ops =
      liveCountWhere p start + insertCountWhere p ops := by
  induction h with
  | nil => simp [insertCountWhere, deleteCountWhere]
  | cons hstep hrest ih =>
      cases hstep.step with
      | insert hi =>
          have hs := hi.live_count p
          simp only [insertCountWhere, deleteCountWhere]
          omega
      | delete hd =>
          have hs := hd.live_count p
          simp only [insertCountWhere, deleteCountWhere]
          omega

structure TargetCountCertificate (target : Tree) (ops : List Operation) : Prop where
  original_balance : origInsertCount target ops = size target + origDeleteCount target ops
  auxiliary_balance : auxInsertCount target ops = auxDeleteCount target ops
  insert_partition : insertCount ops = origInsertCount target ops + auxInsertCount target ops
  delete_partition : deleteCount ops = origDeleteCount target ops + auxDeleteCount target ops
  total_balance : insertCount ops = size target + deleteCount ops
  length_balance : ops.length = size target + 2 * deleteCount ops
  classified_length : ops.length =
    size target + 2 * (origDeleteCount target ops + auxDeleteCount target ops)

theorem TargetCountCertificate.original_sub {target : Tree} {ops : List Operation}
    (h : TargetCountCertificate target ops) :
    origInsertCount target ops - origDeleteCount target ops = size target := by
  have hb := h.original_balance
  omega

theorem TargetCountCertificate.auxiliary_sub {target : Tree} {ops : List Operation}
    (h : TargetCountCertificate target ops) :
    auxInsertCount target ops - auxDeleteCount target ops = 0 := by
  rw [h.auxiliary_balance]
  omega

theorem classified_counts_append (target : Tree) (xs ys : List Operation) :
    origInsertCount target (xs ++ ys) =
      origInsertCount target xs + origInsertCount target ys ∧
    origDeleteCount target (xs ++ ys) =
      origDeleteCount target xs + origDeleteCount target ys ∧
    auxInsertCount target (xs ++ ys) =
      auxInsertCount target xs + auxInsertCount target ys ∧
    auxDeleteCount target (xs ++ ys) =
      auxDeleteCount target xs + auxDeleteCount target ys := by
  simp [origInsertCount, origDeleteCount, auxInsertCount, auxDeleteCount]

theorem RunStates.target_count_certificate {target : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates .nil ops target ev states) : TargetCountCertificate target ops := by
  have ho := h.classified_balance (targetKey target)
  have ha := h.classified_balance (fun k => !targetKey target k)
  change origLiveCount target target + origDeleteCount target ops =
    0 + origInsertCount target ops at ho
  change auxLiveCount target target + auxDeleteCount target ops =
    0 + auxInsertCount target ops at ha
  rw [origLiveCount_target] at ho
  rw [auxLiveCount_target] at ha
  have hi := insertCountWhere_partition (targetKey target) ops
  have hd := deleteCountWhere_partition (targetKey target) ops
  have ht := h.prefix_size_accounting
  have hl := operation_length_accounting ops
  simp only [size, Nat.zero_add] at ht
  refine ⟨?_, ?_, hi.symm, hd.symm, ?_, ?_, ?_⟩ <;>
    dsimp [origInsertCount, origDeleteCount, auxInsertCount, auxDeleteCount] at * <;> omega

theorem ValidNoRotationRun.target_count_certificate {target : Tree}
    {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : TargetCountCertificate target ops := by
  obtain ⟨states, hs⟩ := h.toStates
  exact hs.target_count_certificate

theorem wavl_reachable_classified_counts {target : Tree} (hT : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧ TargetCountCertificate target ops := by
  obtain ⟨ops, ev, hrun⟩ := wavl_reachable hT
  exact ⟨ops, ev, hrun, hrun.target_count_certificate⟩

@[simp] theorem insertCount_map_insert (ks : List Rat) :
    insertCount (ks.map Operation.insert) = ks.length := by
  induction ks <;> simp [insertCount, *]

@[simp] theorem deleteCount_map_insert (ks : List Rat) :
    deleteCount (ks.map Operation.insert) = 0 := by
  induction ks <;> simp [deleteCount, *]

@[simp] theorem deleteCountWhere_map_insert (p : Rat → Bool) (ks : List Rat) :
    deleteCountWhere p (ks.map Operation.insert) = 0 := by
  induction ks <;> simp [deleteCountWhere, *]

theorem avl_reachable_exact_counts {target : Tree} (hT : AVL target) :
    ∃ inserted ev,
      DepthOrderedKeys target (height target) inserted ∧
      ValidNoRotationRun .nil (inserted.map Operation.insert) target ev ∧
      (∀ key, key ∈ inserted ↔ key ∈ keys target) ∧
      inserted.length = size target ∧
      insertCount (inserted.map Operation.insert) = size target ∧
      deleteCount (inserted.map Operation.insert) = 0 := by
  obtain ⟨inserted, ev, horder, hrun, hkeys⟩ := avl_reachable hT
  have hbalance := hrun.target_count_certificate.total_balance
  simp only [insertCount_map_insert, deleteCount_map_insert, Nat.add_zero] at hbalance
  exact ⟨inserted, ev, horder, hrun, hkeys, hbalance, by simpa, by simp⟩

end WAVLTree
