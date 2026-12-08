import WAVLTree.OrientedRestoration

namespace WAVLTree.Extension

/-- Pruning may remove a whole subtree; every retained node keeps its key
and position, and has no greater rank than its node in the larger tree. -/
inductive RankPruned : Tree → Tree → Prop
  | prune (target : Tree) : RankPruned target .nil
  | node {k : Rat} {targetRank currentRank : Nat} {a b l u : Tree}
      (rank : currentRank ≤ targetRank) (left : RankPruned a l) (right : RankPruned b u) :
      RankPruned (.node k targetRank a b) (.node k currentRank l u)

/-- A valid run consisting solely of genuine no-rotation insertions. -/
inductive InsertionRun : Tree → List Rat → Tree → List Event → Prop
  | nil {t : Tree} (valid : WAVL t) : InsertionRun t [] t []
  | cons {before middle after : Tree} {key : Rat} {ks : List Rat} {ev more : List Event}
      (step : NoRotationInsert before key middle ev) (valid : WAVL before)
      (rest : InsertionRun middle ks after more) :
      InsertionRun before (key::ks) after (ev++more)

theorem InsertionRun.start_valid {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : WAVL a := by cases h <;> assumption

theorem InsertionRun.end_valid {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : WAVL b := by induction h <;> assumption

theorem InsertionRun.toValid {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ValidNoRotationRun a (ks.map Operation.insert) b ev := by
  induction h with
  | nil v => exact .nil v
  | cons step valid rest ih => exact .cons ⟨.insert step,valid,rest.start_valid⟩ ih

theorem InsertionRun.level_mono {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : level a ≤ level b := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons step valid rest ih =>
    have change := insert_root_level_change step
    omega

theorem InsertionRun.length_balance {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : size a + ks.length = size b := by
  induction h with
  | nil => simp
  | cons step valid rest ih =>
    have change := step.size_succ
    simp only [List.length_cons]
    omega

theorem inserted_key_mem {a b : Tree} {key : Rat} {ev : List Event}
    (h : NoRotationInsert a key b ev) : key ∈ keys b := by
  induction h <;> simp_all [keys]

theorem InsertionRun.keys_mono {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ∀ key, key ∈ keys a → key ∈ keys b := by
  induction h with
  | nil => intro key member; exact member
  | cons step valid rest ih => intro key member; exact ih key (step.keys_before key member)

theorem InsertionRun.inserted_mem {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ∀ key ∈ ks, key ∈ keys b := by
  induction h with
  | nil => simp
  | @cons before middle after key ks ev more step valid rest ih =>
    intro x member
    rcases List.mem_cons.mp member with equal | old
    · subst x; exact rest.keys_mono key (inserted_key_mem step)
    · exact ih x old

/-- A left insertion can be attached exactly when it stops below the
parent or its sibling is ready for the single promotion. -/
theorem attach_left {root key : Rat} {r R : Nat} {l l' u : Tree} {ev : List Event}
    (before : WAVL (.node root r l u)) (step : NoRotationInsert l key l' ev)
    (after : WAVL l') (below : key < root) (rankCap : r ≤ R) (childCap : level l' ≤ R)
    (ready : level l' < r+1 ∨ level u = r) :
    ∃ r' events, r' ≤ R ∧
      NoRotationInsert (.node root r l u) key (.node root r' l' u) events ∧
      WAVL (.node root r' l' u) := by
  have edges : edge (r+1) l ∧ edge (r+1) u := by cases before.1; constructor <;> assumption
  have change := insert_root_level_change step
  have order := step.ordered before.2.2.1 (Flexible.keyWithin_below below)
  have un := (wavl_right_valid before).1
  have nonnil : l' ≠ .nil := by
    intro empty
    have member := inserted_key_mem step
    rw [empty] at member
    simp [keys] at member
  by_cases stop : level l' < r+1
  · have edgeAfter : edge (r+1) l' := by unfold edge at edges ⊢; omega
    refine ⟨r,ev++[.insertStop root],rankCap,
      .leftStop below step (Flexible.insert_stop_of_edges edgeAfter edges.2),?_⟩
    exact Flexible.wavl_parent after.1 un order before.2.2.2 edgeAfter edges.2 (Or.inl nonnil)
  · have up : level l' = r+1 := by unfold edge at edges; omega
    have sibling : level u = r := by rcases ready with impossible | done; contradiction; exact done
    have branch := insertBranch_promote_left up (by omega : level u+1=r+1)
    refine ⟨r+1,ev++[.promote root],by omega,.leftPromote below step branch,?_⟩
    exact Flexible.wavl_parent after.1 un order before.2.2.2
      (by unfold edge; left; omega) (by unfold edge; right; omega) (Or.inl nonnil)

theorem attach_right {root key : Rat} {r R : Nat} {l u u' : Tree} {ev : List Event}
    (before : WAVL (.node root r l u)) (step : NoRotationInsert u key u' ev)
    (after : WAVL u') (above : root < key) (rankCap : r ≤ R) (childCap : level u' ≤ R)
    (ready : level u' < r+1 ∨ level l = r) :
    ∃ r' events, r' ≤ R ∧
      NoRotationInsert (.node root r l u) key (.node root r' l u') events ∧
      WAVL (.node root r' l u') := by
  have edges : edge (r+1) l ∧ edge (r+1) u := by cases before.1; constructor <;> assumption
  have change := insert_root_level_change step
  have order := step.ordered before.2.2.2 (Flexible.keyWithin_above above)
  have ln := (wavl_left_valid before).1
  have nonnil : u' ≠ .nil := by
    intro empty
    have member := inserted_key_mem step
    rw [empty] at member
    simp [keys] at member
  by_cases stop : level u' < r+1
  · have edgeAfter : edge (r+1) u' := by unfold edge at edges ⊢; omega
    refine ⟨r,ev++[.insertStop root],rankCap,
      .rightStop above step (Flexible.insert_stop_of_edges edges.1 edgeAfter),?_⟩
    exact Flexible.wavl_parent ln after.1 before.2.2.1 order edges.1 edgeAfter (Or.inr nonnil)
  · have up : level u' = r+1 := by unfold edge at edges; omega
    have sibling : level l = r := by rcases ready with impossible | done; contradiction; exact done
    have branch := insertBranch_promote_right up (by omega : level l+1=r+1)
    refine ⟨r+1,ev++[.promote root],by omega,.rightPromote above step branch,?_⟩
    exact Flexible.wavl_parent ln after.1 before.2.2.1 order
      (by unfold edge; right; omega) (by unfold edge; left; omega) (Or.inr nonnil)

theorem ready_when_sibling_finished {r R : Nat} {sibling : Tree} {afterLevel : Nat}
    (targetEdge : edge (R+1) sibling) (currentEdge : edge (r+1) sibling)
    (cap : afterLevel ≤ R) (oneStep : afterLevel ≤ r+1) :
    afterLevel < r+1 ∨ level sibling = r := by
  unfold edge at targetEdge currentEdge
  omega

/-- Interleave two complete child scripts. A blocked rise on one side
forces the other script to have an available Stop step. No key is replayed. -/
theorem merge {root : Rat} {R r : Nat} {a b l u : Tree}
    {leftKeys rightKeys : List Rat} {leftEvents rightEvents : List Event}
    (target : AVL (.node root R a b)) (before : WAVL (.node root r l u))
    (cap : r ≤ R) (left : InsertionRun l leftKeys a leftEvents)
    (right : InsertionRun u rightKeys b rightEvents) :
    ∃ keys events, InsertionRun (.node root r l u) keys (.node root R a b) events ∧
      keys.length = leftKeys.length + rightKeys.length := by
  have targetEdges : edge (R+1) a ∧ edge (R+1) b ∧ (level a = R ∨ level b = R) := by
    cases target.1 with
    | node ha hb ea eb one => exact ⟨ea,eb,by simpa using one⟩
  have core : ∀ n r l u (xs ys : List Rat) (ex ey : List Event), xs.length+ys.length=n →
      WAVL (.node root r l u) → r ≤ R → InsertionRun l xs a ex → InsertionRun u ys b ey →
      ∃ keys events, InsertionRun (.node root r l u) keys (.node root R a b) events ∧
        keys.length = xs.length+ys.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro r l u xs ys ex ey total before cap left right
      have edges : edge (r+1) l ∧ edge (r+1) u := by cases before.1; constructor <;> assumption
      cases left with
      | nil lv =>
        cases right with
        | nil rv =>
          have rank : r=R := by
            unfold edge at edges targetEdges
            omega
          subst r
          exact ⟨[],[],.nil before,by simp⟩
        | @cons ub um _ key ks ev more step uv rest =>
          have upper : level um ≤ R := by
            have mono := rest.level_mono
            have bound := targetEdges.2.1
            unfold edge at bound
            omega
          have stepBound : level um ≤ r+1 := by
            have change := insert_root_level_change step
            unfold edge at edges
            omega
          have ready := ready_when_sibling_finished targetEdges.1 edges.1 upper stepBound
          have above : root < key := ordered_keys_above target.2.2.2 key
            ((InsertionRun.cons step uv rest).inserted_mem key (by simp))
          obtain ⟨r',parentEvents,rcap,parentStep,parentValid⟩ :=
            attach_right before step rest.start_valid above cap upper ready
          obtain ⟨tailKeys,tailEvents,tail,tailLength⟩ := ih (0+ks.length)
            (by simp only [List.length_nil,List.length_cons] at total ⊢; omega)
            r' a um [] ks [] more rfl parentValid rcap (.nil lv) rest
          refine ⟨key::tailKeys,parentEvents++tailEvents,.cons parentStep before tail,?_⟩
          simp only [List.length_cons,List.length_nil] at tailLength ⊢
          omega
      | @cons lb lm _ key ks ev more step lv rest =>
        have upper : level lm ≤ R := by
          have mono := rest.level_mono
          have bound := targetEdges.1
          unfold edge at bound
          omega
        have stepBound : level lm ≤ r+1 := by
          have change := insert_root_level_change step
          unfold edge at edges
          omega
        have below : key < root := ordered_keys_below target.2.2.1 key
          ((InsertionRun.cons step lv rest).inserted_mem key (by simp))
        by_cases ready : level lm < r+1 ∨ level u = r
        · obtain ⟨r',parentEvents,rcap,parentStep,parentValid⟩ :=
            attach_left before step rest.start_valid below cap upper ready
          obtain ⟨tailKeys,tailEvents,tail,tailLength⟩ := ih (ks.length+ys.length)
            (by simp only [List.length_cons] at total; omega)
            r' lm u ks ys more ey rfl parentValid rcap rest right
          refine ⟨key::tailKeys,parentEvents++tailEvents,.cons parentStep before tail,?_⟩
          simp only [List.length_cons]
          omega
        · cases right with
          | nil rv =>
            exact False.elim (ready (ready_when_sibling_finished targetEdges.2.1 edges.2 upper stepBound))
          | @cons ub um _ rkey rks rev rmore rstep uv rrest =>
            have rightUpper : level um ≤ R := by
              have mono := rrest.level_mono
              have bound := targetEdges.2.1
              unfold edge at bound
              omega
            have rightReady : level um < r+1 ∨ level l = r := by
              left
              have change := insert_root_level_change rstep
              unfold edge at edges
              omega
            have above : root < rkey := ordered_keys_above target.2.2.2 rkey
              ((InsertionRun.cons rstep uv rrest).inserted_mem rkey (by simp))
            obtain ⟨r',parentEvents,rcap,parentStep,parentValid⟩ :=
              attach_right before rstep rrest.start_valid above cap rightUpper rightReady
            obtain ⟨tailKeys,tailEvents,tail,tailLength⟩ := ih ((key::ks).length+rks.length)
              (by simp only [List.length_cons] at total ⊢; omega)
              r' l um (key::ks) rks (ev++more) rmore rfl parentValid rcap (.cons step lv rest) rrest
            refine ⟨rkey::tailKeys,parentEvents++tailEvents,.cons parentStep before tail,?_⟩
            simp only [List.length_cons] at tailLength ⊢
            omega
  exact core _ r l u leftKeys rightKeys leftEvents rightEvents rfl before cap left right

theorem InsertionRun.inserted_absent {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ∀ key ∈ ks, key ∉ keys a := by
  induction h with
  | nil => simp
  | @cons before middle after key ks ev more step valid rest ih =>
    intro x member
    rcases List.mem_cons.mp member with equal | old
    · subst x; exact step.key_absent valid.2
    · intro prior
      exact ih x old (step.keys_before x prior)

theorem InsertionRun.keys_after {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ∀ key, key ∈ keys b → key ∈ keys a ∨ key ∈ ks := by
  induction h with
  | nil => intro key member; exact Or.inl member
  | @cons before middle after key ks ev more step valid rest ih =>
    intro x member
    rcases ih x member with middleMember | tailMember
    · rcases step.keys_after x middleMember with initial | same
      · exact Or.inl initial
      · subst x; exact Or.inr (by simp)
    · exact Or.inr (by simp [tailMember])

theorem InsertionRun.inserted_iff {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) (key : Rat) :
    key ∈ ks ↔ key ∈ keys b ∧ key ∉ keys a := by
  constructor
  · intro member; exact ⟨h.inserted_mem key member,h.inserted_absent key member⟩
  · rintro ⟨member,absent⟩
    rcases h.keys_after key member with old | inserted
    · exact False.elim (absent old)
    · exact inserted

theorem InsertionRun.nodup {a b : Tree} {ks : List Rat} {ev : List Event}
    (h : InsertionRun a ks b ev) : ks.Nodup := by
  induction h with
  | nil => simp
  | @cons before middle after key ks ev more step valid rest ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro member
    exact rest.inserted_absent key member (inserted_key_mem step)

/-- Every rank-pruned valid subtree of an AVL tree can be completed by
inserting its missing keys, with a suitable interleaving and no rotations. -/
theorem avl_extension_run {target current : Tree} (targetValid : AVL target)
    (pruned : RankPruned target current) (currentValid : WAVL current) :
    ∃ inserted events, InsertionRun current inserted target events := by
  induction target generalizing current with
  | nil =>
    cases pruned
    exact ⟨[],[],.nil currentValid⟩
  | node root R a b ia ib =>
    have ta := avl_left_valid targetValid
    have tb := avl_right_valid targetValid
    cases pruned with
    | prune =>
      obtain ⟨lkeys,lev,left⟩ := ia ta (.prune a) wavl_nil
      obtain ⟨rkeys,rev,right⟩ := ib tb (.prune b) wavl_nil
      obtain ⟨merged,mergeEvents,run,len⟩ := merge targetValid (wavl_leaf root) (Nat.zero_le R) left right
      exact ⟨root::merged,_,.cons (.raw root) wavl_nil run⟩
    | @node _ _ r _ _ l u cap lp rp =>
      obtain ⟨lkeys,lev,left⟩ := ia ta lp (wavl_left_valid currentValid)
      obtain ⟨rkeys,rev,right⟩ := ib tb rp (wavl_right_valid currentValid)
      obtain ⟨merged,mergeEvents,run,len⟩ := merge targetValid currentValid cap left right
      exact ⟨merged,mergeEvents,run⟩

/-- The completion uses every missing key exactly once and attains the
cardinality lower bound for an insertion-only extension. -/
theorem avl_extension {target current : Tree} (targetValid : AVL target)
    (pruned : RankPruned target current) (currentValid : WAVL current) :
    ∃ (inserted : List Rat) (events : List Event),
      ValidNoRotationRun current (inserted.map Operation.insert) target events ∧
      inserted.length = size target - size current ∧ inserted.Nodup ∧
      ∀ key, key ∈ inserted ↔ key ∈ keys target ∧ key ∉ keys current := by
  obtain ⟨inserted,events,run⟩ := avl_extension_run targetValid pruned currentValid
  refine ⟨inserted,events,run.toValid,?_,run.nodup,run.inserted_iff⟩
  have balance := run.length_balance
  omega

end WAVLTree.Extension
