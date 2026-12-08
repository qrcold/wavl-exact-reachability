import WAVLTree.Reachability

/-! Quantitative observations of the existing standard WAVL traces.
`RunStates` records the actual tree after every operation of a
`ValidNoRotationRun`; its list omits the initial tree, which is supplied
separately to `peakSize`. -/

namespace WAVLTree

def size : Tree → Nat
  | .nil => 0
  | .node _ _ l r => size l + size r + 1

inductive RunStates : Tree → List Operation → Tree →
    List Event → List Tree → Prop where
  | nil {t : Tree} (h : WAVL t) : RunStates t [] t [] []
  | cons {before middle after op ops ev more states}
      (hstep : ValidNoRotationStep before op middle ev)
      (hrest : RunStates middle ops after more states) :
      RunStates before (op :: ops) after (ev ++ more) (middle :: states)

def peakSize (start : Tree) : List Tree → Nat
  | [] => size start
  | state :: rest => max (size start) (peakSize state rest)

theorem RunStates.toValidRun {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) :
    ValidNoRotationRun start ops finish ev := by
  induction h with
  | nil hvalid => exact ValidNoRotationRun.nil hvalid
  | cons hstep hrest ih => exact ValidNoRotationRun.cons hstep ih

theorem ValidNoRotationRun.toStates {start finish : Tree}
    {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun start ops finish ev) :
    ∃ states, RunStates start ops finish ev states := by
  induction h with
  | nil hvalid => exact ⟨[], RunStates.nil hvalid⟩
  | cons hstep hrest ih =>
      rcases ih with ⟨states, hs⟩
      exact ⟨_ :: states, RunStates.cons hstep hs⟩

theorem peakSize_start_le (start : Tree) (states : List Tree) :
    size start ≤ peakSize start states := by
  cases states with
  | nil => exact Nat.le_refl _
  | cons state rest => exact Nat.le_max_left _ _

theorem RunStates.endpoint_le_peak {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) :
    size finish ≤ peakSize start states := by
  induction h with
  | nil hvalid => exact Nat.le_refl _
  | cons hstep hrest ih =>
      simp only [peakSize]
      exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem RunStates.single_step {before after : Tree}
    {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep before op after ev) :
    RunStates before [op] after ev [after] := by
  simpa using (RunStates.cons hstep (RunStates.nil hstep.afterValid))

theorem peakSize_single_step (before after : Tree) :
    peakSize before [after] = max (size before) (size after) := rfl

theorem RunStates.append {start middle finish : Tree}
    {ops₁ ops₂ : List Operation} {ev₁ ev₂ : List Event}
    {states₁ states₂ : List Tree}
    (h₁ : RunStates start ops₁ middle ev₁ states₁)
    (h₂ : RunStates middle ops₂ finish ev₂ states₂) :
    RunStates start (ops₁ ++ ops₂) finish (ev₁ ++ ev₂)
      (states₁ ++ states₂) := by
  induction h₁ with
  | nil hvalid => simpa using h₂
  | cons hstep hrest ih =>
      simpa [List.cons_append, List.append_assoc] using
        (RunStates.cons hstep (ih h₂))

theorem RunStates.peak_append {start middle finish : Tree}
    {ops₁ ops₂ : List Operation} {ev₁ ev₂ : List Event}
    {states₁ states₂ : List Tree}
    (h₁ : RunStates start ops₁ middle ev₁ states₁)
    (h₂ : RunStates middle ops₂ finish ev₂ states₂) :
    peakSize start (states₁ ++ states₂) =
      max (peakSize start states₁) (peakSize middle states₂) := by
  induction h₁ with
  | nil hvalid =>
      simp only [List.nil_append, peakSize]
      exact (Nat.max_eq_right (peakSize_start_le _ states₂)).symm
  | cons hstep hrest ih =>
      simp only [List.cons_append, peakSize]
      rw [ih h₂]
      exact (Nat.max_assoc _ _ _).symm

theorem RunStates.exact_endpoint_le_peak {start target : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops target ev states) :
    size target ≤ peakSize start states := h.endpoint_le_peak

theorem size_lift (aux : Option Rat → Option Rat → Rat)
    (lo hi : Option Rat) (t : Tree) :
    size (lift aux lo hi t) = 2 * size t + 1 := by
  induction t generalizing lo hi with
  | nil => simp [lift, size]
  | node key rank l r ihl ihr =>
      simp only [lift, size, ihl, ihr]
      omega

/-! The shape replacing one original external NIL after `k` coverings.
The auxiliary key assignment and its interval may differ at every lift. -/
inductive NestedLiftGap : Nat → Tree → Prop where
  | zero : NestedLiftGap 0 .nil
  | succ {k t} (h : NestedLiftGap k t)
      (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
      NestedLiftGap (k + 1) (lift aux lo hi t)

theorem NestedLiftGap.size_add_one {k : Nat} {gap : Tree}
    (h : NestedLiftGap k gap) : size gap + 1 = 2 ^ k := by
  induction h with
  | zero => simp [size]
  | succ h aux lo hi ih =>
      change size (lift aux lo hi _) + 1 = 2 ^ _ * 2
      rw [size_lift]
      omega

theorem nested_lift_size_bound {k : Nat} {gap : Tree}
    (h : NestedLiftGap k gap) : size gap = 2 ^ k - 1 := by
  have hh := h.size_add_one
  omega

def externalNIL : Tree → Nat
  | .nil => 1
  | .node _ _ l r => externalNIL l + externalNIL r

theorem externalNIL_eq_size_add_one (t : Tree) :
    externalNIL t = size t + 1 := by
  induction t with
  | nil => rfl
  | node key rank l r ihl ihr =>
      simp only [externalNIL, size, ihl, ihr]
      omega

/-! A WAVL node of level at least `2*(k+1)` has two children of level
at least `2*k`.  Both therefore contain at least `2^k` leaf slots.
This is the rank-size estimate needed by the paper, without logarithms. -/
theorem rankWAVL_pow_size_bound (k : Nat) {t : Tree}
    (h : RankWAVL t) (hlevel : 2 * k ≤ level t) :
    2 ^ k ≤ size t + 1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
      cases h with
      | nil => simp [level] at hlevel
      | @node key rank l r hl hr el er leaf =>
          have hleft : 2 * k ≤ level l := by
            unfold edge at el
            rcases el with el | el <;> simp [level] at hlevel <;> omega
          have hright : 2 * k ≤ level r := by
            unfold edge at er
            rcases er with er | er <;> simp [level] at hlevel <;> omega
          have bl := ih hl hleft
          have br := ih hr hright
          change 2 ^ k * 2 ≤ size l + size r + 1 + 1
          omega

theorem rankWAVL_root_pow_size_bound {t : Tree} (h : RankWAVL t) :
    2 ^ (level t / 2) ≤ size t + 1 := by
  apply rankWAVL_pow_size_bound (level t / 2) h
  omega

/-! This count is attached to an external NIL of the *original* tree.
It counts distinct original `(2,2)` ancestors on its root-to-NIL path. -/
inductive OriginalExternal22 : Tree → List Side → Nat → Prop where
  | nil : OriginalExternal22 .nil [] 0
  | left {key rank l r path k}
      (h : OriginalExternal22 l path k) :
      OriginalExternal22 (.node key rank l r) (.left :: path)
        ((if is22 (.node key rank l r) then 1 else 0) + k)
  | right {key rank l r path k}
      (h : OriginalExternal22 r path k) :
      OriginalExternal22 (.node key rank l r) (.right :: path)
        ((if is22 (.node key rank l r) then 1 else 0) + k)

theorem original_external_22_rank_bound {t : Tree}
    {path : List Side} {k : Nat}
    (h : OriginalExternal22 t path k) (hvalid : RankWAVL t) :
    2 * k ≤ level t := by
  induction h with
  | nil => simp [level]
  | @left key rank l r path k hchild ih =>
      cases hvalid with
      | node hl hr el er leaf =>
          have hsub := ih hl
          by_cases h22 : is22 (.node key rank l r)
          · have he := h22.1
            simp only [ite_eq_left h22, level]
            omega
          · simp only [ite_eq_right h22, level]
            unfold edge at el
            rcases el with el | el <;> omega
  | @right key rank l r path k hchild ih =>
      cases hvalid with
      | node hl hr el er leaf =>
          have hsub := ih hr
          by_cases h22 : is22 (.node key rank l r)
          · have he := h22.2
            simp only [ite_eq_left h22, level]
            omega
          · simp only [ite_eq_right h22, level]
            unfold edge at er
            rcases er with er | er <;> omega

theorem rankWAVL_size_upper (budget : Nat) {t : Tree}
    (h : RankWAVL t) (hlevel : level t ≤ budget) :
    size t + 1 ≤ 2 ^ budget := by
  induction budget generalizing t with
  | zero =>
      cases t with
      | nil => simp [size]
      | node key rank l r => simp [level] at hlevel
  | succ budget ih =>
      cases h with
      | nil =>
          change 1 ≤ 2 ^ (budget + 1)
          exact Nat.le_trans
            (ih RankWAVL.nil (by simp [level]))
            (Nat.pow_le_pow_right (by decide) (by omega))
      | @node key rank l r hl hr el er leaf =>
          have hleft : level l ≤ budget := by
            unfold edge at el
            rcases el with el | el <;> simp [level] at hlevel <;> omega
          have hright : level r ≤ budget := by
            unfold edge at er
            rcases er with er | er <;> simp [level] at hlevel <;> omega
          have bl := ih hl hleft
          have br := ih hr hright
          change size l + size r + 1 + 1 ≤ 2 ^ budget * 2
          omega

theorem rankWAVL_size_upper_at_level {t : Tree} (h : RankWAVL t) :
    size t + 1 ≤ 2 ^ level t :=
  rankWAVL_size_upper (level t) h (Nat.le_refl _)

private theorem pow_level_le_two_square (m : Nat) :
    2 ^ m ≤ 2 * (2 ^ (m / 2) * 2 ^ (m / 2)) := by
  let k := m / 2
  have hrem : m % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases heven : m % 2 = 0
  · have hm : m = k * 2 := by omega
    have hdiv : k * 2 / 2 = k := by omega
    rw [hm, hdiv, Nat.pow_mul, Nat.pow_two]
    omega
  · have hm : m = k * 2 + 1 := by omega
    have hdiv : (k * 2 + 1) / 2 = k := by omega
    rw [hm, hdiv, Nat.pow_add, Nat.pow_mul, Nat.pow_two, Nat.pow_one]
    simp [Nat.mul_comm]

theorem wavl_uniform_quadratic_size {original current : Tree}
    (hOriginal : RankWAVL original) (hCurrent : RankWAVL current)
    (hlevel : level current ≤ level original) :
    size current + 1 ≤ 2 * (size original + 1) * (size original + 1) := by
  have hupper : size current + 1 ≤ 2 ^ level original :=
    rankWAVL_size_upper (level original) hCurrent hlevel
  have hlower := rankWAVL_root_pow_size_bound hOriginal
  have hpow := pow_level_le_two_square (level original)
  have hmul :
      2 * (2 ^ (level original / 2) * 2 ^ (level original / 2)) ≤
      2 * ((size original + 1) * (size original + 1)) := by
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul hlower hlower
  calc
    size current + 1 ≤ 2 ^ level original := hupper
    _ ≤ 2 * (2 ^ (level original / 2) * 2 ^ (level original / 2)) := hpow
    _ ≤ 2 * ((size original + 1) * (size original + 1)) := hmul
    _ = 2 * (size original + 1) * (size original + 1) := by
      simp [Nat.mul_assoc]

theorem RunStates.all_valid {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) :
    ∀ state, state ∈ states → WAVL state := by
  induction h with
  | nil => intro state hmem; cases hmem
  | cons hstep hrest ih =>
      intro state hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hstep.afterValid
      · exact ih state hmem

theorem RunStates.insert_only_levels {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hops : ∀ op, op ∈ ops → ∃ key, op = .insert key) :
    level start ≤ level finish ∧
      ∀ state, state ∈ states → level state ≤ level finish := by
  induction h with
  | nil =>
      exact ⟨Nat.le_refl _, by intro state hmem; cases hmem⟩
  | @cons before middle after op ops ev more states hstep hrest ih =>
      rcases hops op (by simp) with ⟨key, hkey⟩
      subst op
      have htail : ∀ op, op ∈ ops → ∃ key, op = .insert key := by
        intro op hmem
        exact hops op (by simp [hmem])
      rcases ih htail with ⟨hrestLevel, hstates⟩
      cases hstep.step with
      | insert hinsert =>
          have hfirst : level before ≤ level middle := by
            rcases insert_root_level_change hinsert with hsame | hrise <;> omega
          constructor
          · exact Nat.le_trans hfirst hrestLevel
          · intro state hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hrestLevel
            · exact hstates state hmem

theorem StableValidRun.toStates_with_level {n : Nat}
    {start finish : Tree} {ops : List Operation} {ev : List Event}
    (h : StableValidRun n start ops finish ev) :
    ∃ states, RunStates start ops finish ev states ∧
      level start = n ∧
      (∀ state, state ∈ states → level state = n) := by
  induction h with
  | nil hvalid hlevel =>
      exact ⟨[], RunStates.nil hvalid, hlevel,
        by intro state hmem; cases hmem⟩
  | cons hstep hlevel hrest ih =>
      rcases ih with ⟨states, hstatesRun, hmiddleLevel, hlevels⟩
      refine ⟨_ :: states, RunStates.cons hstep hstatesRun,
        hlevel, ?_⟩
      intro state hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hmiddleLevel
      · exact hlevels state hmem

def RootBoundedRun (target : Tree) : Prop :=
  ∃ ops ev states, RunStates .nil ops target ev states ∧
    (∀ state, state ∈ states → level state ≤ level target)

theorem root_bounded_run_count22 (n : Nat) :
    ∀ target, count22 target = n → WAVL target → RootBoundedRun target := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro target hcount hT
      by_cases hzero : n = 0
      · have htargetZero : count22 target = 0 := by omega
        have hAVL : AVL target :=
          avl_iff_wavl_no22.mpr
            ⟨hT, (count22_eq_zero_iff_no22 target).mp htargetZero⟩
        rcases avl_reachable hAVL with
          ⟨inserted, ev, horder, hrun, hkeys⟩
        rcases hrun.toStates with ⟨states, hstates⟩
        have hIns : ∀ op, op ∈ inserted.map Operation.insert →
            ∃ key, op = .insert key := by
          intro op hmem
          simp only [List.mem_map] at hmem
          rcases hmem with ⟨key, _, rfl⟩
          exact ⟨key, rfl⟩
        exact ⟨inserted.map Operation.insert, ev, states,
          hstates, (hstates.insert_only_levels hIns).2⟩
      · have hpositive : 0 < count22 target := by omega
        rcases deepest22_exists_of_count_pos target hpositive with
          ⟨q, path, hdeepest⟩
        rcases deepest22_predecessor hT hdeepest with
          ⟨tminus, suffixOps, suffixEv, hminusValid,
            hminusCount, hsuffix, hstable, hops⟩
        have hstrict : count22 tminus < n := by omega
        rcases ih (count22 tminus) hstrict tminus rfl hminusValid with
          ⟨prefixOps, prefixEv, prefixStates, hprefix, hprefixLevels⟩
        rcases hstable.toStates_with_level with
          ⟨suffixStates, hsuffixStates, hminusLevel, hsuffixLevels⟩
        refine ⟨prefixOps ++ suffixOps, prefixEv ++ suffixEv,
          prefixStates ++ suffixStates,
          hprefix.append hsuffixStates, ?_⟩
        intro state hmem
        simp only [List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · have hh := hprefixLevels state hmem
          omega
        · rw [hsuffixLevels state hmem]
          exact Nat.le_refl _

theorem peakSize_le_of_bound {start : Tree}
    {states : List Tree} {bound : Nat}
    (hstart : size start ≤ bound)
    (hstates : ∀ state, state ∈ states → size state ≤ bound) :
    peakSize start states ≤ bound := by
  induction states generalizing start with
  | nil => exact hstart
  | cons state rest ih =>
      simp only [peakSize]
      apply Nat.max_le.mpr
      constructor
      · exact hstart
      · exact ih (start := state)
          (hstates state (by simp))
          (by intro later hmem; exact hstates later (by simp [hmem]))

private theorem square_bound (n : Nat) (hn : 1 ≤ n) :
    2 * (n + 1) * (n + 1) ≤ 8 * n * n := by
  have hdouble : n + 1 ≤ 2 * n := by omega
  calc
    2 * (n + 1) * (n + 1) = 2 * ((n + 1) * (n + 1)) := by
      simp [Nat.mul_assoc]
    _ ≤ 2 * ((2 * n) * (2 * n)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul hdouble hdouble)
    _ = 8 * n * n := by
      simp [Nat.mul_comm, Nat.mul_left_comm]

theorem wavl_reachable_peak_quadratic {target : Tree} (hT : WAVL target) :
    ∃ ops ev states,
      RunStates .nil ops target ev states ∧
      ValidNoRotationRun .nil ops target ev ∧
      peakSize .nil states ≤ 8 * size target * size target := by
  cases target with
  | nil =>
      exact ⟨[], [], [], RunStates.nil wavl_nil,
        ValidNoRotationRun.nil wavl_nil, by simp [peakSize, size]⟩
  | node key rank l r =>
      let target : Tree := .node key rank l r
      have hpositive : 1 ≤ size target := by simp [target, size]
      rcases root_bounded_run_count22 (count22 target) target rfl hT with
        ⟨ops, ev, states, hstatesRun, hlevels⟩
      have hstateSize : ∀ state, state ∈ states →
          size state ≤ 8 * size target * size target := by
        intro state hmem
        have hvalid := (hstatesRun.all_valid state hmem).1
        have hlevel := hlevels state hmem
        have hquad := wavl_uniform_quadratic_size hT.1 hvalid hlevel
        change size state + 1 ≤
          2 * (size target + 1) * (size target + 1) at hquad
        have hsquare := square_bound (size target) hpositive
        omega
      have hpeak : peakSize .nil states ≤
          8 * size target * size target :=
        peakSize_le_of_bound (start := .nil)
          (by simp [size]) hstateSize
      exact ⟨ops, ev, states, hstatesRun,
        hstatesRun.toValidRun, hpeak⟩

end WAVLTree
