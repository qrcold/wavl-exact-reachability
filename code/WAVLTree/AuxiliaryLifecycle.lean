import WAVLTree.OperationAccounting
import WAVLTree.PeakNilGlobal

namespace WAVLTree

abbrev auxCreated (target : Tree) := auxInsertCount target
abbrev auxDeleted (target : Tree) := auxDeleteCount target
def auxPrefixLive (target : Tree) (ops : List Operation) : Nat :=
  auxCreated target ops - auxDeleted target ops
def liveAuxKeys (target current : Tree) : List Rat :=
  (keys current).filter (fun key => !targetKey target key)

theorem liveCountWhere_filter (p : Rat → Bool) (t : Tree) :
    liveCountWhere p t = ((keys t).filter p).length := by
  induction t with
  | nil => rfl
  | node k rank l r ihl ihr =>
      cases hp : p k <;>
        simp [liveCountWhere, keys, hp, List.filter_append, ihl, ihr] <;> omega

theorem liveAuxKeys_nodup {target current : Tree} (h : WAVL current) :
    (liveAuxKeys target current).Nodup :=
  (ordered_keys_nodup h.2).filter _

theorem liveAuxKeys_mem (target current : Tree) (key : Rat) :
    key ∈ liveAuxKeys target current ↔ key ∈ keys current ∧ key ∉ keys target := by
  simp [liveAuxKeys, targetKey]

theorem liveAuxKeys_length (target current : Tree) :
    (liveAuxKeys target current).length = auxLiveCount target current :=
  (liveCountWhere_filter _ _).symm

theorem liveCountWhere_le_size (p : Rat → Bool) (t : Tree) :
    liveCountWhere p t ≤ size t := by
  induction t with
  | nil => exact Nat.le_refl _
  | node k rank l r ihl ihr =>
      cases hp : p k <;> simp [liveCountWhere, size, hp] at * <;> omega

theorem liveCountWhere_mono {small pool : Tree}
    (p : Rat → Bool) (hs : Ordered none none small)
    (hsub : ∀ key, key ∈ keys small → key ∈ keys pool) :
    liveCountWhere p small ≤ liveCountWhere p pool := by
  rw [liveCountWhere_filter, liveCountWhere_filter]
  have hnf : ((keys small).filter p).Nodup := (ordered_keys_nodup hs).filter p
  apply hnf.length_le_of_subset
  intro key hk
  simp only [List.mem_filter] at hk ⊢
  exact ⟨hsub key hk.1, hk.2⟩

theorem liveCountWhere_partition (p : Rat → Bool) (t : Tree) :
    liveCountWhere p t + liveCountWhere (fun key => !p key) t = size t := by
  induction t with
  | nil => rfl
  | node k rank l r ihl ihr =>
      cases hp : p k <;> simp [liveCountWhere, size, hp] at * <;> omega

/-! A typed split at every operation boundary. Event lists are split at the
same operation boundary, not by their length. -/
theorem RunStates.take_drop {start finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates start ops finish ev states)
    (n : Nat) :
    ∃ middle prefixEv suffixEv,
      RunStates start (ops.take n) middle prefixEv (states.take n) ∧
      RunStates middle (ops.drop n) finish suffixEv (states.drop n) ∧
      ev = prefixEv ++ suffixEv := by
  induction h generalizing n with
  | nil ht => exact ⟨_, [], [], by simpa using RunStates.nil ht,
      by simpa using RunStates.nil ht, rfl⟩
  | cons hstep hrest ih =>
      cases n with
      | zero => exact ⟨_, [], _, .nil hstep.beforeValid, .cons hstep hrest, rfl⟩
      | succ n =>
          obtain ⟨middle, prefixEv, suffixEv, hp, hs, he⟩ := ih n
          refine ⟨middle, _, suffixEv, .cons hstep hp, hs, ?_⟩
          simp only [he, List.append_assoc]

theorem RunStates.aux_prefix_exact {finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates .nil ops finish ev states)
    (target : Tree) (n : Nat) :
    ∃ middle prefixEv,
      RunStates .nil (ops.take n) middle prefixEv (states.take n) ∧
      auxCreated target (ops.take n) =
        auxDeleted target (ops.take n) + auxLiveCount target middle ∧
      auxDeleted target (ops.take n) ≤ auxCreated target (ops.take n) ∧
      auxPrefixLive target (ops.take n) = (liveAuxKeys target middle).length := by
  obtain ⟨middle, prefixEv, suffixEv, hp, _, _⟩ := h.take_drop n
  have hb := hp.classified_balance (fun key => !targetKey target key)
  change auxLiveCount target middle + auxDeleted target (ops.take n) =
    0 + auxCreated target (ops.take n) at hb
  refine ⟨middle, prefixEv, hp, by omega, by omega, ?_⟩
  rw [liveAuxKeys_length]
  unfold auxPrefixLive
  omega

@[simp] theorem auxPrefixLive_nil (target : Tree) : auxPrefixLive target [] = 0 := rfl

theorem ValidNoRotationRun.aux_created_eq_deleted {target : Tree}
    {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    auxCreated target ops = auxDeleted target ops :=
  h.target_count_certificate.auxiliary_balance

theorem ValidNoRotationRun.aux_final_zero {target : Tree}
    {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : auxPrefixLive target ops = 0 := by
  unfold auxPrefixLive
  rw [h.aux_created_eq_deleted]
  omega

/-! Every finite prefix, including [] and the full list. This is a
computable list of prefixes; no operational semantics is replaced. -/
def operationPrefixes : List Operation → List (List Operation)
  | [] => [[]]
  | op :: ops => [] :: (operationPrefixes ops).map (fun xs => op :: xs)

theorem operationPrefixes_mem_iff (xs ops : List Operation) :
    xs ∈ operationPrefixes ops ↔ ∃ rest, ops = xs ++ rest := by
  induction ops generalizing xs with
  | nil =>
      cases xs <;> simp [operationPrefixes]
  | cons op ops ih =>
      cases xs with
      | nil => simp [operationPrefixes]
      | cons x xs =>
          simp only [operationPrefixes, List.mem_cons, List.mem_map]
          constructor
          · rintro (h | ⟨ys, hy, he⟩)
            · cases h
            · cases he
              obtain ⟨rest, hr⟩ := (ih xs).mp hy
              exact ⟨rest, by simp [hr]⟩
          · rintro ⟨rest, he⟩
            simp only [List.cons_append, List.cons.injEq] at he
            rcases he with ⟨rfl, he⟩
            exact Or.inr ⟨xs, (ih xs).mpr ⟨rest, he⟩, rfl⟩

def prefixCountPeak (p : Rat → Bool) (initial : Nat) (ops : List Operation) : Nat :=
  ((operationPrefixes ops).map
    (fun xs => initial + insertCountWhere p xs - deleteCountWhere p xs)).foldr max 0

def livePeakWhere (p : Rat → Bool) (start : Tree) : List Tree → Nat
  | [] => liveCountWhere p start
  | state :: rest => max (liveCountWhere p start) (livePeakWhere p state rest)

abbrev auxStatePeak (target : Tree) := livePeakWhere (fun key => !targetKey target key)
def auxPeak (ops : List Operation) (target : Tree) : Nat :=
  prefixCountPeak (fun key => !targetKey target key) 0 ops

@[simp] theorem prefixCountPeak_nil (p : Rat → Bool) (initial : Nat) :
    prefixCountPeak p initial [] = initial := by
  simp [prefixCountPeak, operationPrefixes, insertCountWhere, deleteCountWhere]

theorem prefixCountPeak_cons (p : Rat → Bool) (initial next : Nat)
    (op : Operation) (ops : List Operation)
    (hupdate : next + deleteCountWhere p [op] =
      initial + insertCountWhere p [op]) :
    prefixCountPeak p initial (op :: ops) = max initial (prefixCountPeak p next ops) := by
  have hnet : ∀ xs, initial + insertCountWhere p (op :: xs) -
      deleteCountWhere p (op :: xs) =
      next + insertCountWhere p xs - deleteCountWhere p xs := by
    intro xs
    cases op <;> simp only [insertCountWhere, deleteCountWhere] at hupdate ⊢ <;> omega
  simp only [prefixCountPeak, operationPrefixes, List.map_cons, List.map_map, List.foldr_cons]
  simp only [insertCountWhere, deleteCountWhere, Nat.add_zero, Nat.sub_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro xs _
  exact hnet xs

theorem foldr_max_le_iff (values : List Nat) (bound : Nat) :
    values.foldr max 0 ≤ bound ↔ ∀ value, value ∈ values → value ≤ bound := by
  induction values with
  | nil => simp
  | cons value values ih => simp [List.foldr_cons, Nat.max_le, ih]

theorem prefixCountPeak_le_iff (p : Rat → Bool) (initial : Nat)
    (ops : List Operation) (bound : Nat) :
    prefixCountPeak p initial ops ≤ bound ↔
      ∀ xs, (∃ rest, ops = xs ++ rest) →
        initial + insertCountWhere p xs - deleteCountWhere p xs ≤ bound := by
  unfold prefixCountPeak
  rw [foldr_max_le_iff]
  constructor
  · intro h xs hx
    exact h _ (List.mem_map.mpr ⟨xs, (operationPrefixes_mem_iff xs ops).mpr hx, rfl⟩)
  · intro h value hv
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hv
    exact h xs ((operationPrefixes_mem_iff xs ops).mp hx)

theorem auxPeak_prefix_le (target : Tree) (ops xs : List Operation)
    (hx : ∃ rest, ops = xs ++ rest) :
    auxPrefixLive target xs ≤ auxPeak ops target := by
  simpa [auxPrefixLive] using
    (prefixCountPeak_le_iff _ 0 ops (auxPeak ops target)).mp (Nat.le_refl _) xs hx

theorem foldr_max_attained (values : List Nat) (hne : values ≠ []) :
    ∃ value, value ∈ values ∧ values.foldr max 0 = value := by
  induction values with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
      cases values with
      | nil => exact ⟨value, by simp, by simp⟩
      | cons head tail =>
          obtain ⟨best, hb, he⟩ := ih (by simp)
          by_cases hl : value ≤ best
          · exact ⟨best, by simp [hb], by
              change max value ((head :: tail).foldr max 0) = best
              rw [he]
              exact Nat.max_eq_right hl⟩
          · exact ⟨value, by simp, by
              change max value ((head :: tail).foldr max 0) = value
              rw [he]
              exact Nat.max_eq_left (by omega)⟩

theorem auxPeak_attained (target : Tree) (ops : List Operation) :
    ∃ xs, (∃ rest, ops = xs ++ rest) ∧ auxPeak ops target = auxPrefixLive target xs := by
  let values := (operationPrefixes ops).map
    (fun xs => 0 + auxCreated target xs - auxDeleted target xs)
  have hne : values ≠ [] := by cases ops <;> simp [values, operationPrefixes]
  obtain ⟨value, hv, he⟩ := foldr_max_attained values hne
  obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hv
  exact ⟨xs, (operationPrefixes_mem_iff xs ops).mp hx,
    by simpa [auxPeak, prefixCountPeak, auxPrefixLive, values] using he⟩

theorem auxPrefixLive_nonnegative (target : Tree) (ops : List Operation) :
    0 ≤ auxPrefixLive target ops := Nat.zero_le _

theorem livePeakWhere_start_le (p : Rat → Bool) (start : Tree) (states : List Tree) :
    liveCountWhere p start ≤ livePeakWhere p start states := by
  cases states with
  | nil => exact Nat.le_refl _
  | cons => exact Nat.le_max_left _ _

theorem RunStates.live_endpoint_le_peak {start finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates start ops finish ev states)
    (p : Rat → Bool) : liveCountWhere p finish ≤ livePeakWhere p start states := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs hr ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem RunStates.prefix_peak_exact {start finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates start ops finish ev states)
    (p : Rat → Bool) :
    prefixCountPeak p (liveCountWhere p start) ops = livePeakWhere p start states := by
  induction h with
  | nil => simp [livePeakWhere]
  | cons hs hr ih =>
      have hb := (RunStates.single_step hs).classified_balance p
      rw [prefixCountPeak_cons p _ _ _ _ hb, ih]
      rfl

theorem RunStates.prefix_values_exact {start finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates start ops finish ev states)
    (p : Rat → Bool) :
    (operationPrefixes ops).map (fun xs =>
      liveCountWhere p start + insertCountWhere p xs - deleteCountWhere p xs) =
      liveCountWhere p start :: states.map (liveCountWhere p) := by
  induction h with
  | nil => simp [operationPrefixes, insertCountWhere, deleteCountWhere]
  | @cons before middle after op ops ev more states hs hr ih =>
      have hb := (RunStates.single_step hs).classified_balance p
      have hnet : ∀ xs, liveCountWhere p before + insertCountWhere p (op :: xs) -
          deleteCountWhere p (op :: xs) =
          liveCountWhere p middle + insertCountWhere p xs - deleteCountWhere p xs := by
        intro xs
        cases op <;> simp only [insertCountWhere, deleteCountWhere] at hb ⊢ <;> omega
      simp only [operationPrefixes, List.map_cons, List.map_map,
        insertCountWhere, deleteCountWhere, Nat.add_zero, Nat.sub_zero]
      rw [← ih]
      congr 1
      apply List.map_congr_left
      intro xs _
      exact hnet xs

theorem RunStates.live_peak_append {start middle finish : Tree}
    {xs ys : List Operation} {ex ey : List Event} {sx sy : List Tree}
    (hx : RunStates start xs middle ex sx) (hy : RunStates middle ys finish ey sy)
    (p : Rat → Bool) :
    livePeakWhere p start (sx ++ sy) =
      max (livePeakWhere p start sx) (livePeakWhere p middle sy) := by
  induction hx with
  | nil ht => simp [livePeakWhere, Nat.max_eq_right (livePeakWhere_start_le p _ sy)]
  | cons hs hr ih =>
      simp only [List.cons_append, livePeakWhere]
      rw [ih hy]
      exact (Nat.max_assoc _ _ _).symm

theorem RunStates.prefix_peak_append {start middle finish : Tree}
    {xs ys : List Operation} {ex ey : List Event} {sx sy : List Tree}
    (hx : RunStates start xs middle ex sx) (hy : RunStates middle ys finish ey sy)
    (p : Rat → Bool) :
    prefixCountPeak p (liveCountWhere p start) (xs ++ ys) =
      max (prefixCountPeak p (liveCountWhere p start) xs)
        (prefixCountPeak p (liveCountWhere p middle) ys) := by
  rw [(hx.append hy).prefix_peak_exact, hx.live_peak_append hy,
    hx.prefix_peak_exact, hy.prefix_peak_exact]

theorem ValidNoRotationStep.live_single_peak {before after : Tree} {op : Operation}
    {ev : List Event} (h : ValidNoRotationStep before op after ev) (p : Rat → Bool) :
    prefixCountPeak p (liveCountWhere p before) [op] =
      max (liveCountWhere p before) (liveCountWhere p after) :=
  (RunStates.single_step h).prefix_peak_exact p

theorem livePeakWhere_le_peakSize (p : Rat → Bool) (start : Tree) (states : List Tree) :
    livePeakWhere p start states ≤ peakSize start states := by
  induction states generalizing start with
  | nil => exact liveCountWhere_le_size p start
  | cons state states ih =>
      exact Nat.max_le.mpr ⟨Nat.le_trans (liveCountWhere_le_size p start)
        (Nat.le_max_left _ _), Nat.le_trans (ih state) (Nat.le_max_right _ _)⟩

theorem livePeakWhere_le_of_bound (p : Rat → Bool) {start : Tree}
    {states : List Tree} {bound : Nat} (hs : liveCountWhere p start ≤ bound)
    (hall : ∀ state, state ∈ states → liveCountWhere p state ≤ bound) :
    livePeakWhere p start states ≤ bound := by
  induction states generalizing start with
  | nil => exact hs
  | cons state states ih =>
      exact Nat.max_le.mpr ⟨hs, ih (hall state (by simp))
        (by intro t ht; exact hall t (by simp [ht]))⟩

theorem RunStates.live_peak_le_pool {start finish pool : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) (p : Rat → Bool)
    (hstart : ∀ key, key ∈ keys start → key ∈ keys pool) (hops : OpsFrom pool ops) :
    livePeakWhere p start states ≤ liveCountWhere p pool := by
  have hsub := h.keys_subset_original hstart hops
  have hvalid : WAVL start := by cases h with | nil ht => exact ht | cons hs _ => exact hs.beforeValid
  exact livePeakWhere_le_of_bound p (liveCountWhere_mono p hvalid.2 hstart)
    (by intro state hs; exact liveCountWhere_mono p (h.all_valid state hs).2 (hsub.2 state hs))

theorem RunStates.insert_only_live_peak {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) (p : Rat → Bool)
    (hops : ∀ op, op ∈ ops → ∃ key, op = .insert key) :
    livePeakWhere p start states = liveCountWhere p finish := by
  induction h with
  | nil => rfl
  | @cons before middle after op more ev moreEv states hs hr ih =>
      obtain ⟨key, rfl⟩ := hops op (by simp)
      have htail : ∀ op, op ∈ more → ∃ key, op = .insert key := by
        intro op hop
        exact hops op (by simp [hop])
      have he := ih htail
      cases hs.step with
      | insert hi =>
          have hb := hi.live_count p
          have hm := livePeakWhere_start_le p middle states
          rw [he] at hm
          simp only [livePeakWhere]
          rw [he]
          apply Nat.max_eq_right
          omega

structure AuxLifecycleWitness (target start : Tree) (ops : List Operation)
    (finish : Tree) (ev : List Event) (states : List Tree) : Prop where
  run : RunStates start ops finish ev states
  conservation : auxLiveCount target finish + auxDeleted target ops =
    auxLiveCount target start + auxCreated target ops
  peak_exact : prefixCountPeak (fun key => !targetKey target key)
    (auxLiveCount target start) ops = auxStatePeak target start states

theorem RunStates.aux_lifecycle {start finish : Tree} {ops : List Operation}
    {ev : List Event} {states : List Tree} (h : RunStates start ops finish ev states)
    (target : Tree) : AuxLifecycleWitness target start ops finish ev states :=
  ⟨h, h.classified_balance _, h.prefix_peak_exact _⟩

theorem wavl_reachable_aux_peak_baseline {target : Tree} (hT : WAVL target) :
    ∃ ops ev states, AuxLifecycleWitness target .nil ops target ev states ∧
      auxPeak ops target ≤ 3 * size target * size target := by
  obtain ⟨ops, ev, states, hr, _, hb⟩ :=
    wavl_reachable_peak_quadratic_via_nil_accounting hT
  have hp := hr.prefix_peak_exact (fun key => !targetKey target key)
  simp only [liveCountWhere] at hp
  refine ⟨ops, ev, states, hr.aux_lifecycle target, ?_⟩
  unfold auxPeak
  rw [hp]
  exact Nat.le_trans (livePeakWhere_le_peakSize _ _ _) hb

end WAVLTree
