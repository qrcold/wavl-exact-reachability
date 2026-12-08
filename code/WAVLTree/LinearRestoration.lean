import WAVLTree.LinearDown
import WAVLTree.OrientedRestoration
import WAVLTree.EnergyBaseScale

namespace WAVLTree.Pruning

/-- The old left-lift completion, with actual interval-respecting keys. -/
def boundedBase (lo hi : Option Rat) : Tree → Tree
  | .nil => .nil
  | .node k r l u => .node k r
      (if is22 (.node k r l u) then
        lift freshAux lo (some k) (boundedBase lo (some k) l)
       else boundedBase lo (some k) l)
      (boundedBase (some k) hi u)

theorem boundedBase_shape (t : Tree) (lo hi : Option Rat) :
    RankShape (structuralBase t) (boundedBase lo hi t) := by
  induction t generalizing lo hi with
  | nil => exact .nil
  | node k r l u il iu =>
    by_cases cover : is22 (.node k r l u)
    · simp only [structuralBase,boundedBase,ite_eq_left cover]
      exact .node ((il lo (some k)).lift_shape freshAux freshAux none none lo (some k))
        (iu (some k) hi)
    · simp only [structuralBase,boundedBase,ite_eq_right cover]
      exact .node (il lo (some k)) (iu (some k) hi)

@[simp] theorem boundedBase_level (t : Tree) (lo hi : Option Rat) :
    level (boundedBase lo hi t)=level t := by
  cases t <;> rfl

theorem boundedBase_rank {t : Tree} (valid : RankWAVL t) (lo hi : Option Rat) :
    RankAVL (boundedBase lo hi t) :=
  (boundedBase_shape t lo hi).rankAVL (structuralBase_rankAVL valid)

theorem boundedBase_ordered {t : Tree} {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    Ordered lo hi (boundedBase lo hi t) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node k r l u il iu =>
    obtain ⟨key,ol,ou⟩ := ordered
    have li : ValidInterval lo (some k) := by
      intro a b ha hb; cases hb; exact key.1 a ha
    have ri : ValidInterval (some k) hi := by
      intro a b ha hb; cases ha; exact key.2 b hb
    have left := il ol li
    have right := iu ou ri
    refine ⟨key,?_,right⟩
    by_cases cover : is22 (.node k r l u)
    · simp only [ite_eq_left cover]
      exact ordered_lift_valid freshAux left (auxGood_freshAux left li)
    · simpa only [boundedBase,ite_eq_right cover] using left

theorem linear_restore {t : Tree} (valid : RankWAVL t) {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    ∃ ops ev,
      StableValidRun (level t) (boundedBase lo hi t) ops t ev ∧
      OpsFrom (boundedBase lo hi t) ops ∧
      ops.length + 4*size t ≤ 4*size (boundedBase lo hi t) := by
  induction valid generalizing lo hi with
  | nil => exact ⟨[],[],.nil wavl_nil rfl,by simp [OpsFrom],by simp [boundedBase,size]⟩
  | @node k r l u hl hu el eu guard il iu =>
    have rank : RankWAVL (.node k r l u) := .node hl hu el eu guard
    obtain ⟨key,ol,ou⟩ := ordered
    have li : ValidInterval lo (some k) := by
      intro a b ha hb; cases hb; exact key.1 a ha
    have ri : ValidInterval (some k) hi := by
      intro a b ha hb; cases ha; exact key.2 b hb
    obtain ⟨lops,lev,left,lscope,lbound⟩ := il ol li
    obtain ⟨rops,rev,right,rscope,rbound⟩ := iu ou ri
    have ar := boundedBase_rank hl lo (some k)
    have br := boundedBase_rank hu (some k) hi
    have ao := boundedBase_ordered ol li
    have bo := boundedBase_ordered ou ri
    obtain ⟨tev,tail⟩ := Oriented.restore_children rank
      (ordered_remove_lower ao) (ordered_remove_upper bo)
      (ordered_remove_lower ol) (ordered_remove_upper ou)
      (rankAVL_wavl ar) (rankAVL_wavl br) left lscope right rscope
    by_cases cover : is22 (.node k r l u)
    · have high := Oriented.rankWAVL_22_rank_ge_two rank cover
      have liftOrder := ordered_lift_valid freshAux ao (auxGood_freshAux ao li)
      have liftRank := rankAVL_lift_valid freshAux lo (some k) ar
      obtain ⟨cost,down,costBound⟩ := linear_down_program
        (show AVL (lift freshAux lo (some k) (boundedBase lo (some k) l)) from
          ⟨liftRank,ordered_global_of_bounded liftOrder⟩)
      have al : level (lift freshAux lo (some k) (boundedBase lo (some k) l))=r := by
        rw [lift_level,boundedBase_level]; have e:=cover.1; omega
      have ul : level (boundedBase (some k) hi u)+2=r+1 := by
        rw [boundedBase_level]; exact cover.2
      obtain ⟨dops,dev,drop,dscope,dlen⟩ := Flexible.mixed12_down_first_child_high
        high al ul (ordered_remove_lower liftOrder) (ordered_remove_upper bo)
        (rankAVL_wavl br) down
      have drop' : StableValidRun (r+1)
          (.node k r (lift freshAux lo (some k) (boundedBase lo (some k) l))
            (boundedBase (some k) hi u)) dops
          (.node k r (boundedBase lo (some k) l) (boundedBase (some k) hi u)) dev := by
        simpa only [truncate_lift_any] using drop
      refine ⟨dops++(lops++rops),dev++tev,?_,?_,?_⟩
      · simpa only [boundedBase,ite_eq_left cover,level] using drop'.append tail
      · simp only [boundedBase,ite_eq_left cover]
        apply opsFrom_append (opsFrom_left_parent dscope)
        apply opsFrom_append
        · apply opsFrom_left_parent
          apply opsFrom_truncate
          simpa only [truncate_lift_any] using lscope
        · exact opsFrom_right_parent rscope
      · simp only [List.length_append,dlen,boundedBase,ite_eq_left cover,size,size_lift] at costBound ⊢
        omega
    · refine ⟨lops++rops,tev,?_,?_,?_⟩
      · simpa only [boundedBase,ite_eq_right cover,level] using tail
      · simp only [boundedBase,ite_eq_right cover]
        exact opsFrom_append (opsFrom_left_parent lscope) (opsFrom_right_parent rscope)
      · simp only [List.length_append,boundedBase,ite_eq_right cover,size]
        omega

/-- A new program, using the old completion tree but only linear work
    per removed scaffold; no old Restore suffix is replayed. -/
theorem linear_restore_construction {target : Tree} (valid : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      ops.length ≤ 5*size (structuralBase target) := by
  have interval : ValidInterval none none := by intro a b h; cases h
  have ar := boundedBase_rank valid.1 none none
  have ao := boundedBase_ordered valid.2 interval
  obtain ⟨rest,rev,restore,scope,rbound⟩ := linear_restore valid.1 valid.2 interval
  obtain ⟨inserted,iev,order,build,keys,ilen,counts⟩ :=
    avl_reachable_exact_counts (show AVL (boundedBase none none target) from ⟨ar,ao⟩)
  refine ⟨inserted.map Operation.insert++rest,_,build.append restore.toValid,?_⟩
  have shape := (boundedBase_shape target none none).size_eq
  simp only [List.length_append,List.length_map,ilen]
  omega

end WAVLTree.Pruning
