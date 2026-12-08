import WAVLTree.AuxiliaryConstruction

namespace WAVLTree

theorem RunStates.live_peak_eq_start_of_opsFrom {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) (p : Rat → Bool) (ho : OpsFrom start ops) :
    livePeakWhere p start states = liveCountWhere p start :=
  Nat.le_antisymm (h.live_peak_le_pool p (fun _ hk => hk) ho)
    (livePeakWhere_start_le p start states)

theorem insert_only_of_deleteCount_zero (ops : List Operation) (h : deleteCount ops = 0) :
    ∀ op, op ∈ ops → ∃ key, op = .insert key := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
      cases op with
      | delete key => simp [deleteCount] at h
      | insert key =>
          have ht : deleteCount ops = 0 := by simpa [deleteCount] using h
          intro op hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨key, rfl⟩
          · exact ih ht op hm

theorem avl_auxiliary_lifecycle (finalTarget : Tree) {base : Tree} (ha : AVL base) :
    ∃ inserted ev states,
      DepthOrderedKeys base (height base) inserted ∧
      AuxLifecycleWitness finalTarget .nil (inserted.map Operation.insert) base ev states ∧
      auxCreated finalTarget (inserted.map Operation.insert) = auxLiveCount finalTarget base ∧
      auxDeleted finalTarget (inserted.map Operation.insert) = 0 ∧
      auxPeak (inserted.map Operation.insert) finalTarget = auxLiveCount finalTarget base := by
  obtain ⟨inserted, ev, ho, hr, _, _, _, hd⟩ := avl_reachable_exact_counts ha
  obtain ⟨states, hs⟩ := hr.toStates
  have hz : auxDeleted finalTarget (inserted.map Operation.insert) = 0 :=
    deleteCountWhere_map_insert _ _
  have hb := hs.classified_balance (fun key => !targetKey finalTarget key)
  change auxLiveCount finalTarget base + auxDeleted finalTarget (inserted.map Operation.insert) =
    0 + auxCreated finalTarget (inserted.map Operation.insert) at hb
  have hp := hs.insert_only_live_peak (fun key => !targetKey finalTarget key)
    (insert_only_of_deleteCount_zero _ hd)
  have he := hs.prefix_peak_exact (fun key => !targetKey finalTarget key)
  simp only [liveCountWhere] at he
  refine ⟨inserted, ev, states, ho, hs.aux_lifecycle finalTarget, by omega, hz, ?_⟩
  unfold auxPeak
  rw [he, hp]

theorem counted_up_auxiliary_lifecycle (finalTarget : Tree) {t : Tree}
    (hu : Counted.UpSpec t) :
    ∃ ops ev states, AuxLifecycleWitness finalTarget (truncate t) ops t ev states ∧
      ops.length = upLength t ∧
      auxDeleted finalTarget ops = 0 ∧
      auxCreated finalTarget ops + auxLiveCount finalTarget (truncate t) =
        auxLiveCount finalTarget t ∧
      auxStatePeak finalTarget (truncate t) states = auxLiveCount finalTarget t := by
  obtain ⟨ops, ev, hr, _, hl, _, hd⟩ := counted_up_exact_counts hu
  obtain ⟨states, hs⟩ := hr.toStates
  have hpart := deleteCountWhere_partition (targetKey finalTarget) ops
  have hz : auxDeleted finalTarget ops = 0 := by
    change deleteCountWhere (fun key => !targetKey finalTarget key) ops = 0
    omega
  have hb := hs.classified_balance (fun key => !targetKey finalTarget key)
  change auxLiveCount finalTarget t + auxDeleted finalTarget ops =
    auxLiveCount finalTarget (truncate t) + auxCreated finalTarget ops at hb
  exact ⟨ops, ev, states, hs.aux_lifecycle finalTarget, hl, hz, by omega,
    hs.insert_only_live_peak _ (insert_only_of_deleteCount_zero ops hd)⟩

theorem counted_down_auxiliary_lifecycle (finalTarget : Tree) {t : Tree}
    (hd : Counted.DownSpec t) :
    ∃ ops ev states, AuxLifecycleWitness finalTarget t ops (truncate t) ev states ∧
      ops.length = downLength t ∧
      auxStatePeak finalTarget t states = auxLiveCount finalTarget t := by
  obtain ⟨ops, ev, hr, ho, _, hl⟩ := hd
  obtain ⟨states, hs⟩ := hr.toStates
  exact ⟨ops, ev, states, hs.aux_lifecycle finalTarget, hl,
    hs.live_peak_eq_start_of_opsFrom _ ho⟩

theorem counted_restore_auxiliary_lifecycle (finalTarget : Tree) {a : Tree}
    (ha : RankAVL a) {lo hi : Option Rat} (ho : Ordered lo hi a)
    (hv : ValidInterval lo hi) :
    ∃ ops ev states,
      AuxLifecycleWitness finalTarget (lift freshAux lo hi a) ops a ev states ∧
      ops.length = restoreLength a ∧
      auxStatePeak finalTarget (lift freshAux lo hi a) states =
        auxLiveCount finalTarget (lift freshAux lo hi a) := by
  obtain ⟨ops, ev, hr, hops, _, hl⟩ := Counted.liftDown_bounded freshAux ha ho
    (auxGood_freshAux ho hv)
  obtain ⟨states, hs⟩ := hr.toStates
  exact ⟨ops, ev, states, hs.aux_lifecycle finalTarget, hl,
    hs.live_peak_eq_start_of_opsFrom _ hops⟩

theorem counted_predecessor_auxiliary_lifecycle (finalTarget : Tree)
    {t : Tree} {key : Rat} {rank : Nat} {a b : Tree} {path : List Side}
    (ht : WAVL t) (hd : Deepest22 t (.node key rank a b) path) :
    ∃ pred ops ev states, ExplicitPredecessorSpec none none t pred ops ev ∧
      AuxLifecycleWitness finalTarget pred ops t ev states ∧
      ops.length = restoreLength a ∧
      auxStatePeak finalTarget pred states = auxLiveCount finalTarget pred := by
  obtain ⟨pred, ops, ev, hp, hl, _, _⟩ := Counted.deepest22_predecessor ht hd
  obtain ⟨states, hs⟩ := hp.2.2.2.2.1.toValid.toStates
  exact ⟨pred, ops, ev, states, hp, hs.aux_lifecycle finalTarget, hl,
    hs.live_peak_eq_start_of_opsFrom _ hp.2.2.2.2.2⟩

/-! Executable keys for precisely the existing left-before-right layer fill.
Only the existential AVL base witness is exposed; no update is changed. -/
def depthLayerKeys : Tree → Nat → List Rat
  | .nil, _ => []
  | .node key _ _ _, 0 => [key]
  | .node _ _ l r, d + 1 => depthLayerKeys l d ++ depthLayerKeys r d

def depthInsertionKeys (t : Tree) : Nat → List Rat
  | 0 => []
  | d + 1 => depthInsertionKeys t d ++ depthLayerKeys t d

theorem depthLayerKeys_frontier (t : Tree) (d : Nat) :
    FrontierRun t d (depthPrefix t d) (depthLayerKeys t d) (depthPrefix t (d + 1)) := by
  induction d generalizing t with
  | zero =>
      cases t with
      | nil => exact .nil (.nil _)
      | node key rank l r =>
          simpa [depthPrefix, depthLayerKeys, heightNode, level] using
            (FrontierRun.cons (FrontierInsert.raw (k := key) (r := rank) (l := l) (t := r))
              (FrontierRun.nil DepthFrontier.present))
  | succ d ih =>
      cases t with
      | nil => exact .nil (.nil _)
      | node key rank l r =>
          have hl := ih l
          have hr := ih r
          simpa [depthPrefix, depthLayerKeys] using
            ((hl.lift_left (depthPrefix_empty_frontier r d)).append
              (hr.lift_right (depthPrefix_full_frontier l d)))

theorem depthInsertionKeys_trace {t : Tree} (ha : AVL t) (d : Nat) :
    ∃ ev, DepthOrderedKeys t d (depthInsertionKeys t d) ∧
      ValidNoRotationRun .nil ((depthInsertionKeys t d).map Operation.insert)
        (depthPrefix t d) ev ∧
      (∀ key, key ∈ depthInsertionKeys t d ↔ key ∈ keys (depthPrefix t d)) := by
  induction d with
  | zero => exact ⟨[], .nil, by simpa [depthInsertionKeys] using ValidNoRotationRun.nil wavl_nil,
      by simp [depthInsertionKeys, keys]⟩
  | succ d ih =>
      obtain ⟨ev, ho, hr, hk⟩ := ih
      have hl := depthLayerKeys_frontier t d
      obtain ⟨layerEv, hrun⟩ := hl.validNoRotationRun ha
      refine ⟨ev ++ layerEv, .next ho hl.allTargetDepth, ?_, ?_⟩
      · simpa [depthInsertionKeys, List.map_append] using hr.append hrun
      · intro key
        simp only [depthInsertionKeys, List.mem_append]
        rw [hk key]
        exact (hl.keys_after_iff key).symm

end WAVLTree
