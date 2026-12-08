import WAVLTree.OrientedPrograms

namespace WAVLTree.Oriented

def restoreCost (lo hi : Option Rat) : Tree → Nat
  | .nil => 0
  | .node k r l u => restoreCost lo (some k) l + restoreCost (some k) hi u +
    if is22 (.node k r l u) then
      if chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) then
        downCost (lift freshAux (some k) hi (orientedBase (some k) hi u))
      else downCost (lift freshAux lo (some k) (orientedBase lo (some k) l))
    else 0

theorem lift_growth_energy (p : Plan) (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    size (erase (lift aux lo hi p)) + downCost (lift aux lo hi p) =
      size (erase p) + energy (lift aux lo hi p) := by
  rw [energy_costs]
  unfold upCost upLength
  rw [erase_lift, truncate_lift_any, size_lift]
  omega

theorem restoration_length_identity (t : Tree) (lo hi : Option Rat) :
    size (erase (orientedBase lo hi t)) + restoreCost lo hi t = length lo hi t := by
  induction t generalizing lo hi with
  | nil => simp [orientedBase, restoreCost, length, repairWork, erase, size]
  | node k r l u il iu =>
    have a := il lo (some k)
    have b := iu (some k) hi
    have al := lift_growth_energy (orientedBase lo (some k) l) freshAux lo (some k)
    have bl := lift_growth_energy (orientedBase (some k) hi u) freshAux (some k) hi
    unfold length at a b ⊢
    by_cases cover : is22 (.node k r l u)
    · cases choice : chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) <;>
        simp only [orientedBase, restoreCost, repairWork, ite_eq_left cover, choice,
          Bool.false_eq_true, ite_false, ite_true, erase, size] <;> omega
    · simp only [orientedBase, restoreCost, repairWork, ite_eq_right cover, erase, size]
      omega

theorem stable_zero_empty {start finish : Tree} {ops : List Operation} {ev : List Event}
    (h : StableValidRun 0 start ops finish ev) : ops = [] := by
  cases h with
  | nil => rfl
  | @cons before middle after op ops ev more step beforeLevel rest =>
    have bn := level_zero_nil beforeLevel
    have mn := level_zero_nil rest.start
    cases bn
    cases mn
    cases step.step with
    | insert h => cases h
    | delete h => cases h

theorem context_left_any {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {ev : List Event}
    (run : StableValidRun n start ops finish ev)
    (below : ∀ op, op ∈ ops → opKey op < root)
    (ordered : Ordered none (some root) start)
    (siblingRank : RankWAVL sibling) (siblingOrdered : Ordered (some root) none sibling)
    (activeEdge : ∀ c, level c = n → edge (rank+1) c)
    (siblingEdge : edge (rank+1) sibling)
    (valid : WAVL (.node root rank start sibling)) :
    ∃ events, StableValidRun (rank+1) (.node root rank start sibling) ops
      (.node root rank finish sibling) events := by
  by_cases positive : 0 < n
  · exact context_left_stable run below ordered siblingRank siblingOrdered positive activeEdge siblingEdge
  · have nz : n = 0 := by omega
    subst n
    have empty := stable_zero_empty run
    have sn := level_zero_nil run.start
    have fn := level_zero_nil run.end
    subst start; subst finish; subst ops
    exact ⟨[], StableValidRun.nil valid rfl⟩

theorem context_right_any {root : Rat} {rank n : Nat}
    {start finish sibling : Tree} {ops : List Operation} {ev : List Event}
    (run : StableValidRun n start ops finish ev)
    (above : ∀ op, op ∈ ops → root < opKey op)
    (ordered : Ordered (some root) none start)
    (siblingRank : RankWAVL sibling) (siblingOrdered : Ordered none (some root) sibling)
    (activeEdge : ∀ c, level c = n → edge (rank+1) c)
    (siblingEdge : edge (rank+1) sibling)
    (valid : WAVL (.node root rank sibling start)) :
    ∃ events, StableValidRun (rank+1) (.node root rank sibling start) ops
      (.node root rank sibling finish) events := by
  by_cases positive : 0 < n
  · exact context_right_stable run above ordered siblingRank siblingOrdered positive activeEdge siblingEdge
  · have nz : n = 0 := by omega
    subst n
    have empty := stable_zero_empty run
    have sn := level_zero_nil run.start
    have fn := level_zero_nil run.end
    subst start; subst finish; subst ops
    exact ⟨[], StableValidRun.nil valid rfl⟩

theorem parent_rank_same_levels {k : Rat} {r : Nat} {l u a b : Tree}
    (valid : RankWAVL (.node k r l u)) (ar : RankWAVL a) (br : RankWAVL b)
    (alevel : level a = level l) (blevel : level b = level u) :
    RankWAVL (.node k r a b) := by
  cases valid with
  | node hl hu el eu guard =>
    apply RankWAVL.node ar br
    · simpa only [edge, alevel] using el
    · simpa only [edge, blevel] using eu
    · intro an bn
      apply guard
      · apply level_zero_nil; rw [←alevel, an]; rfl
      · apply level_zero_nil; rw [←blevel, bn]; rfl

theorem opsFrom_lift {p : Plan} {ops : List Operation}
    (scope : OpsFrom (erase p) ops) (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    OpsFrom (erase (lift aux lo hi p)) ops := by
  rw [erase_lift]
  apply opsFrom_truncate
  simpa only [truncate_lift_any] using scope

/-- Restore the two already completed children while their root levels remain fixed. -/
theorem restore_children {k : Rat} {r : Nat} {l u a b : Tree}
    (valid : RankWAVL (.node k r l u))
    (ao : Ordered none (some k) a) (bo : Ordered (some k) none b)
    (lo : Ordered none (some k) l) (uo : Ordered (some k) none u)
    (ar : RankWAVL a) (br : RankWAVL b)
    {lops rops : List Operation} {lev rev : List Event}
    (left : StableValidRun (level l) a lops l lev) (lscope : OpsFrom a lops)
    (right : StableValidRun (level u) b rops u rev) (rscope : OpsFrom b rops) :
    ∃ events, StableValidRun (r+1) (.node k r a b) (lops++rops) (.node k r l u) events := by
  have ae := left.start
  have be := right.start
  have initial : WAVL (.node k r a b) :=
    ⟨parent_rank_same_levels valid ar br ae be, ⟨by simp [keyWithin], ao, bo⟩⟩
  have middle : WAVL (.node k r l b) :=
    ⟨parent_rank_same_levels valid (by cases valid; assumption) br rfl be,
      ⟨by simp [keyWithin], lo, bo⟩⟩
  have edges : edge (r+1) l ∧ edge (r+1) u := by cases valid; constructor <;> assumption
  obtain ⟨firstEvents,first⟩ := context_left_any left (opsFrom_below lscope ao) ao br bo
    (by intro c hc; simpa only [edge,hc] using edges.1)
    (by simpa only [edge,be] using edges.2) initial
  obtain ⟨lastEvents,last⟩ := context_right_any right (opsFrom_above rscope bo) bo
    (by cases valid; assumption) lo
    (by intro c hc; simpa only [edge,hc] using edges.2) edges.1 middle
  exact ⟨_, first.append last⟩

theorem oriented_restore {t : Tree} (rankValid : RankWAVL t) {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    ∃ ops events,
      StableValidRun (level t) (erase (orientedBase lo hi t)) ops t events ∧
      OpsFrom (erase (orientedBase lo hi t)) ops ∧ ops.length = restoreCost lo hi t := by
  induction rankValid generalizing lo hi with
  | nil => exact ⟨[],[],StableValidRun.nil wavl_nil rfl,by simp [OpsFrom],rfl⟩
  | @node k r l u hl hu el eu guard il iu =>
    have valid : RankWAVL (.node k r l u) := .node hl hu el eu guard
    obtain ⟨key,ol,ou⟩ := ordered
    have li : ValidInterval lo (some k) := by
      intro a b ha hb; cases hb; exact key.1 a ha
    have ui : ValidInterval (some k) hi := by
      intro a b ha hb; cases ha; exact key.2 b hb
    obtain ⟨lops,lev,left,lscope,llength⟩ := il ol li
    obtain ⟨rops,rev,right,rscope,rlength⟩ := iu ou ui
    have ar := erase_base_rankAVL hl lo (some k)
    have br := erase_base_rankAVL hu (some k) hi
    have ao := erase_base_ordered ol li
    have bo := erase_base_ordered ou ui
    obtain ⟨tailEvents,tail⟩ := restore_children valid (ordered_remove_lower ao) (ordered_remove_upper bo)
      (ordered_remove_lower ol) (ordered_remove_upper ou) (rankAVL_wavl ar) (rankAVL_wavl br)
      left lscope right rscope
    by_cases cover : is22 (.node k r l u)
    · have high := rankWAVL_22_rank_ge_two valid cover
      cases choice : chooseRight (orientedBase lo (some k) l) (orientedBase (some k) hi u) with
      | false =>
        have alo := ordered_lift_valid freshAux ao (auxGood_freshAux ao li)
        have alr := rankAVL_lift_valid freshAux lo (some k) ar
        have down := plan_down_program (lift freshAux lo (some k) (orientedBase lo (some k) l))
          (by simpa only [erase_lift] using (show AVL (WAVLTree.lift freshAux lo (some k)
            (erase (orientedBase lo (some k) l))) from ⟨alr,ordered_global_of_bounded alo⟩))
        have alLevel : level (erase (lift freshAux lo (some k) (orientedBase lo (some k) l))) = r := by
          rw [erase_lift,lift_level,erase_base_level]; have e:=cover.1; omega
        have bLevel : level (erase (orientedBase (some k) hi u))+2 = r+1 := by
          rw [erase_base_level]; exact cover.2
        obtain ⟨dops,dev,drop,dscope,dlength⟩ := Flexible.mixed12_down_first_child_high high alLevel bLevel
          (by simpa only [erase_lift] using ordered_remove_lower alo)
          (ordered_remove_upper bo) (rankAVL_wavl br) down
        have drop' : StableValidRun (r+1)
            (.node k r (erase (lift freshAux lo (some k) (orientedBase lo (some k) l)))
              (erase (orientedBase (some k) hi u))) dops
            (.node k r (erase (orientedBase lo (some k) l)) (erase (orientedBase (some k) hi u))) dev := by
          simpa only [erase_lift,truncate_lift_any] using drop
        refine ⟨dops++(lops++rops),dev++tailEvents,?_,?_,?_⟩
        · simpa only [orientedBase,ite_eq_left cover,choice,Bool.false_eq_true,ite_false,erase,level]
            using drop'.append tail
        · simp only [orientedBase,ite_eq_left cover,choice,Bool.false_eq_true,ite_false,erase]
          exact opsFrom_append (opsFrom_left_parent dscope)
            (opsFrom_append (opsFrom_left_parent (opsFrom_lift lscope freshAux lo (some k)))
              (opsFrom_right_parent rscope))
        · simp only [List.length_append,dlength,llength,rlength,restoreCost,ite_eq_left cover,
            choice,Bool.false_eq_true,ite_false]
          omega
      | true =>
        have blo := ordered_lift_valid freshAux bo (auxGood_freshAux bo ui)
        have blr := rankAVL_lift_valid freshAux (some k) hi br
        have down := plan_down_program (lift freshAux (some k) hi (orientedBase (some k) hi u))
          (by simpa only [erase_lift] using (show AVL (WAVLTree.lift freshAux (some k) hi
            (erase (orientedBase (some k) hi u))) from ⟨blr,ordered_global_of_bounded blo⟩))
        have blLevel : level (erase (lift freshAux (some k) hi (orientedBase (some k) hi u))) = r := by
          rw [erase_lift,lift_level,erase_base_level]; have e:=cover.2; omega
        have aLevel : level (erase (orientedBase lo (some k) l))+2 = r+1 := by
          rw [erase_base_level]; exact cover.1
        obtain ⟨dops,dev,drop,dscope,dlength⟩ := Flexible.mixed21_down_first_child_high high aLevel blLevel
          (ordered_remove_lower ao)
          (by simpa only [erase_lift] using ordered_remove_upper blo) (rankAVL_wavl ar) down
        have drop' : StableValidRun (r+1)
            (.node k r (erase (orientedBase lo (some k) l))
              (erase (lift freshAux (some k) hi (orientedBase (some k) hi u)))) dops
            (.node k r (erase (orientedBase lo (some k) l)) (erase (orientedBase (some k) hi u))) dev := by
          simpa only [erase_lift,truncate_lift_any] using drop
        refine ⟨dops++(lops++rops),dev++tailEvents,?_,?_,?_⟩
        · simpa only [orientedBase,ite_eq_left cover,choice,ite_true,erase,level] using drop'.append tail
        · simp only [orientedBase,ite_eq_left cover,choice,ite_true,erase]
          exact opsFrom_append (opsFrom_right_parent dscope)
            (opsFrom_append (opsFrom_left_parent lscope)
              (opsFrom_right_parent (opsFrom_lift rscope freshAux (some k) hi)))
        · simp only [List.length_append,dlength,llength,rlength,restoreCost,ite_eq_left cover,choice,ite_true]
          omega
    · refine ⟨lops++rops,tailEvents,?_,?_,?_⟩
      · simpa only [orientedBase,ite_eq_right cover,erase,level] using tail
      · simp only [orientedBase,ite_eq_right cover,erase]
        exact opsFrom_append (opsFrom_left_parent lscope) (opsFrom_right_parent rscope)
      · simp only [List.length_append,llength,rlength,restoreCost,ite_eq_right cover,Nat.add_zero]

/-- An actual standard no-rotation construction, with every key operation counted. -/
theorem quadratic_actual_construction {target : Tree} (valid : WAVL target) :
    ∃ ops events, ValidNoRotationRun .nil ops target events ∧
      ops.length = length none none target ∧ ops.length ≤ (size target)^2 := by
  have interval : ValidInterval none none := by intro a b h; cases h
  have baseRank := erase_base_rankAVL valid.1 none none
  have baseOrdered := erase_base_ordered valid.2 interval
  obtain ⟨rest,restEvents,run,scope,rlen⟩ := oriented_restore valid.1 valid.2 interval
  obtain ⟨inserted,insertEvents,order,build,keyset,ilen,counts⟩ :=
    avl_reachable_exact_counts (show AVL (erase (orientedBase none none target)) from
      ⟨baseRank,baseOrdered⟩)
  have exactLength : ((inserted.map Operation.insert)++rest).length = length none none target := by
    rw [List.length_append,List.length_map,ilen,rlen,restoration_length_identity]
  refine ⟨(inserted.map Operation.insert)++rest,_,build.append run.toValid,exactLength,?_⟩
  rw [exactLength]
  exact length_quadratic valid.1 none none

end WAVLTree.Oriented
