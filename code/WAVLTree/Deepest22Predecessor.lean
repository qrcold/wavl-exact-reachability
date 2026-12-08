import WAVLTree.PredecessorContext

namespace WAVLTree

theorem deepest22_predecessor {t q : Tree} {path : List Side}
    (ht : WAVL t) (hq : Deepest22 t q path) :
    ∃ tminus ops ev,
      WAVL tminus ∧
      count22 tminus + 1 = count22 t ∧
      ValidNoRotationRun tminus ops t ev ∧
      StableValidRun (level t) tminus ops t ev ∧
      OpsFrom tminus ops := by
  cases q with
  | nil => cases hq.root22
  | node key rank a b =>
      have hchildren := deepest22_children_avl ht hq
      rcases predecessor_at hq.focusAt hq.root22 hchildren.1.1
          none none ht ht.2 with
        ⟨tminus, ops, ev, hvalid, hordered, hlevel,
          hcount, hrun, hops⟩
      exact ⟨tminus, ops, ev, hvalid, hcount,
        hrun.toValid, hrun, hops⟩

theorem Deepest22Predecessor {t q : Tree} {path : List Side}
    (ht : WAVL t) (hq : Deepest22 t q path) :
    ∃ tminus ops ev,
      WAVL tminus ∧
      count22 tminus + 1 = count22 t ∧
      ValidNoRotationRun tminus ops t ev ∧
      StableValidRun (level t) tminus ops t ev ∧
      OpsFrom tminus ops :=
  deepest22_predecessor ht hq

end WAVLTree
