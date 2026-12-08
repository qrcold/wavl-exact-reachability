import WAVLTree.RankedSizeInterpolation

namespace WAVLTree

structure OriginalSpaceWitness (target : Tree) (ops : List Operation)
    (ev : List Event) (base : Tree) (costs : List Nat) (states : List Tree) : Prop where
  construction : CountedConstruction target ops ev base costs
  provenance : OriginalProvenance 0 target base
  lifecycle : AuxLifecycleWitness target .nil ops target ev states
  peak_eq : peakSize .nil states = size base

theorem originalSpaceWitness_exists {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states, OriginalSpaceWitness target ops ev base costs states := by
  obtain ⟨ops, ev, base, costs, states, hc, hp, hw, _, he, _, _, _, _⟩ :=
    wavl_reachable_subquadratic_space ht
  exact ⟨ops, ev, base, costs, states, ⟨hc, hp, hw, he⟩⟩

theorem OriginalSpaceWitness.weight {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} {states : List Tree}
    (hw : OriginalSpaceWitness target ops ev base costs states) :
    peakSize .nil states + 1 = baseWeight target := by
  rw [hw.peak_eq]
  exact hw.construction.base_weight hw.provenance

theorem OriginalSpaceWitness.ternary_bound {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} {states : List Tree}
    (hw : OriginalSpaceWitness target ops ev base costs states) (ht : RankWAVL target)
    (j : Nat) (hsize : size target + 1 ≤ 3 ^ j) :
    peakSize .nil states + 1 ≤ 3 * 6 ^ j := by
  rw [hw.weight]
  exact baseWeight_ternary_envelope ht j hsize

/-! Exact-size TARGET padding. The old left-lift reachability program is used
unchanged afterwards. The threshold core is the left child of a (1,2) root. -/
theorem padded_threshold_target (j slots : Nat) (hj : 4 ≤ j)
    (hlo : 64 * 3 ^ j ≤ slots) (hhi : slots ≤ 192 * 3 ^ j) :
    ∃ target, WAVL target ∧ size target + 1 = slots ∧
      4 * 6 ^ j ≤ baseWeight target := by
  let k := balancedDepth j
  have hk : 2 ≤ k := by dsimp [k, balancedDepth]; omega
  obtain ⟨bl, bu⟩ := balancedDepth_bounds j
  change 2 * 3 ^ j ≤ 2 ^ k at bl
  change 2 ^ k ≤ 4 * 3 ^ j at bu
  have hcore := (threshold_balanced_bounds j).2.1
  change thresholdSlots k j ≤ 40 * 3 ^ j at hcore
  have hcl : thresholdSlots k j ≤ slots := by omega
  have hrl : 2 ^ (k + 1) ≤ slots - thresholdSlots k j := by
    rw [Nat.pow_succ]
    omega
  have hP : 48 ≤ 3 ^ j := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    have hc : 48 ≤ 3 ^ 4 := by decide
    exact Nat.le_trans hc hp
  have hbig : 192 * 3 ^ j ≤ 2 ^ k * 2 ^ k := by
    calc
      _ = (4 * 3 ^ j) * 48 := by grind
      _ ≤ (4 * 3 ^ j) * 3 ^ j := Nat.mul_le_mul_left _ hP
      _ = (2 * 3 ^ j) * (2 * 3 ^ j) := by grind
      _ ≤ _ := Nat.mul_le_mul bl bl
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [Nat.mul_comm 2 k, Nat.pow_mul, Nat.pow_two]
  have hru : slots - thresholdSlots k j ≤ 2 ^ (2 * k) := by rw [hpow]; omega
  have hdiv : (2 * k) / 2 + 1 = k + 1 := by omega
  have hs := rankedSlots_interpolate (2 * k) (slots - thresholdSlots k j)
    (by omega) (by simpa only [hdiv] using hrl) hru
  obtain ⟨r, hrr, hor, hlr, hsr⟩ := hs (some 0) none (by
    intro a b ha hb; cases hb)
  let l := thresholdTree k j none (some 0)
  have hll : level l = 2 * k + 1 := thresholdTree_level _ _ _ _
  have hsl : size l + 1 = thresholdSlots k j := thresholdTree_size _ _ _ _
  have hrl' : RankWAVL l := thresholdTree_rank _ _ _ _
  have hol : Ordered none (some 0) l := thresholdTree_ordered _ _ (by
    intro a b ha hb; cases ha)
  let target := Tree.node 0 (2 * k + 1) l r
  have hrt : RankWAVL target := .node hrl' hrr
    (Or.inl (by rw [hll])) (Or.inr (by rw [hlr]))
    (by intro hnil; rw [hnil] at hll; simp only [level] at hll; omega)
  have hot : Ordered none none target := ⟨by simp [keyWithin], hol, hor⟩
  have hn : ¬ is22 target := by
    intro hc
    have hh := hc.1
    change level l + 2 = 2 * k + 1 + 1 at hh
    omega
  have hb := (threshold_balanced_bounds j).2.2
  change 4 * 6 ^ j ≤ thresholdWeight k j at hb
  refine ⟨target, ⟨hrt, hot⟩, ?_, ?_⟩
  · change size l + size r + 1 + 1 = slots
    omega
  · change 4 * 6 ^ j ≤ (if is22 target then 2 else 1) * baseWeight l + baseWeight r
    rw [ite_eq_right hn, Nat.one_mul]
    have he : baseWeight l = thresholdWeight k j := thresholdTree_weight _ _ _ _
    rw [he]
    omega

theorem exact_size_peak_lower (j slots : Nat) (hj : 4 ≤ j)
    (hlo : 64 * 3 ^ j ≤ slots) (hhi : slots ≤ 192 * 3 ^ j) :
    ∃ target ops ev base costs states,
      WAVL target ∧ size target + 1 = slots ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      4 * 6 ^ j ≤ peakSize .nil states + 1 := by
  obtain ⟨target, ht, hs, hb⟩ := padded_threshold_target j slots hj hlo hhi
  obtain ⟨ops, ev, base, costs, states, hw⟩ := originalSpaceWitness_exists ht
  exact ⟨target, ops, ev, base, costs, states, ht, hs, hw, by rw [hw.weight]; exact hb⟩

theorem ternary_size_band (slots : Nat) :
    5185 ≤ slots → ∃ j, 4 ≤ j ∧ 64 * 3 ^ j ≤ slots ∧ slots ≤ 192 * 3 ^ j := by
  induction slots with
  | zero => intro hh; omega
  | succ slots ih =>
      intro hh
      by_cases hp : 5185 ≤ slots
      · obtain ⟨j, hj, hl, hu⟩ := ih hp
        by_cases hb : slots + 1 ≤ 192 * 3 ^ j
        · exact ⟨j, hj, by omega, hb⟩
        · have hP : 0 < 3 ^ j := Nat.pow_pos (by decide)
          have he : 64 * 3 ^ (j + 1) = 192 * 3 ^ j := by rw [Nat.pow_succ]; omega
          have hu' : 192 * 3 ^ (j + 1) = 576 * 3 ^ j := by rw [Nat.pow_succ]; omega
          refine ⟨j + 1, by omega, ?_, ?_⟩
          · rw [he]; omega
          · rw [hu']; omega
      · have he : slots + 1 = 5185 := by omega
        refine ⟨4, by decide, ?_, ?_⟩ <;> rw [he] <;> decide

theorem OriginalSpaceWitness.band_upper {target base : Tree} {ops : List Operation}
    {ev : List Event} {costs : List Nat} {states : List Tree}
    (hw : OriginalSpaceWitness target ops ev base costs states) (ht : RankWAVL target)
    (j : Nat) (hsize : size target + 1 ≤ 192 * 3 ^ j) :
    peakSize .nil states + 1 ≤ 23328 * 6 ^ j := by
  have he : 192 * 3 ^ j ≤ 3 ^ (j + 5) := by
    rw [Nat.pow_add]
    have hc : 192 ≤ 3 ^ 5 := by decide
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (3 ^ j) hc
  have hb := hw.ternary_bound ht (j + 5) (Nat.le_trans hsize he)
  have heq : 3 * 6 ^ (j + 5) = 23328 * 6 ^ j := by
    rw [Nat.pow_add]
    change 3 * (6 ^ j * 7776) = (3 * 7776) * 6 ^ j
    ac_rfl
  rwa [heq] at hb

/-! Integer formulation of the MATCHING worst-case bounds for EVERY n≥5184.
The first clause bounds every original-recipe witness; the second supplies
an actual target of EXACTLY n nodes and its unchanged construction program. -/
theorem optimal_space_every_size (n : Nat) (hn : 5184 ≤ n) :
    ∃ j, 4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      (∀ {target base : Tree} {ops : List Operation} {ev : List Event}
        {costs : List Nat} {states : List Tree},
        WAVL target → size target = n →
        OriginalSpaceWitness target ops ev base costs states →
        peakSize .nil states + 1 ≤ 23328 * 6 ^ j) ∧
      ∃ target ops ev base costs states,
        WAVL target ∧ size target = n ∧
        OriginalSpaceWitness target ops ev base costs states ∧
        4 * 6 ^ j ≤ peakSize .nil states + 1 := by
  obtain ⟨j, hj, hl, hu⟩ := ternary_size_band (n + 1) (by omega)
  refine ⟨j, hj, hl, hu, ?_, ?_⟩
  · intro target base ops ev costs states ht hs hw
    exact hw.band_upper ht.1 j (by simpa [hs] using hu)
  · obtain ⟨target, ops, ev, base, costs, states, ht, hs, hw, hb⟩ :=
      exact_size_peak_lower j (n + 1) hj hl hu
    exact ⟨target, ops, ev, base, costs, states, ht, by omega, hw, hb⟩

theorem threshold_dyadic_counter_bounds (k : Nat) :
    size (thresholdTarget (25 * k)) + 1 ≤ 2 ^ (40 * k + 6) ∧
      4 * (2 ^ k * 3 ^ (40 * k)) ≤ baseWeight (thresholdTarget (25 * k)) := by
  have hu := (thresholdTarget_bounds (25 * k)).2.1
  have hl := (thresholdTarget_bounds (25 * k)).2.2
  have hsmall : 3 ^ 25 ≤ 2 ^ 40 := by decide
  have hbig : 2 * 3 ^ 40 ≤ 6 ^ 25 := by decide
  have hs := Nat.pow_le_pow_left hsmall k
  have hb := Nat.pow_le_pow_left hbig k
  have hs' : 3 ^ (25 * k) ≤ 2 ^ (40 * k) := by
    simpa only [← Nat.pow_mul] using hs
  have hb' : 2 ^ k * 3 ^ (40 * k) ≤ 6 ^ (25 * k) := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using hb
  have hum := Nat.mul_le_mul_left 40 hs'
  have hcap : 40 * 2 ^ (40 * k) ≤ 2 ^ (40 * k + 6) := by
    rw [Nat.pow_add]
    have hc : 40 ≤ 2 ^ 6 := by decide
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 ^ (40 * k)) hc
  exact ⟨Nat.le_trans hu (Nat.le_trans hum hcap), Nat.le_trans
    (Nat.mul_le_mul_left 4 hb') hl⟩

/-! For every fixed multiplicative factor and every size threshold, an actual
original-recipe program violates the putative dyadic log_2(3) envelope.
N≤2^d but peak+1>factor*3^d, using only integer powers. -/
theorem log2_three_space_counterexample (factor bound : Nat) :
    ∃ target ops ev base costs states d,
      WAVL target ∧ bound ≤ size target ∧
      OriginalSpaceWitness target ops ev base costs states ∧
      size target + 1 ≤ 2 ^ d ∧ factor * 3 ^ d < peakSize .nil states + 1 := by
  let k := 729 * factor + bound + 1
  let j := 25 * k
  have hsmall : bound ≤ j := by dsimp [j, k]; omega
  have hs := (thresholdTarget_bounds j).1
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have hpow : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by decide) j
  have hsize : bound ≤ size (thresholdTarget j) := by omega
  have hg : k < 2 ^ k := Nat.lt_two_pow_self
  have hfactor : factor * 729 < 4 * 2 ^ k := by
    have hkb : 729 * factor ≤ k := by dsimp [k]; omega
    omega
  have hm := Nat.mul_lt_mul_of_pos_right hfactor
    (Nat.pow_pos (by decide) : 0 < 3 ^ (40 * k))
  have he : factor * 3 ^ (40 * k + 6) = (factor * 729) * 3 ^ (40 * k) := by
    rw [Nat.pow_add]
    change factor * (3 ^ (40 * k) * 729) = (factor * 729) * 3 ^ (40 * k)
    ac_rfl
  have hf : factor * 3 ^ (40 * k + 6) < baseWeight (thresholdTarget j) := by
    rw [he]
    have hb := (threshold_dyadic_counter_bounds k).2
    have hn : (4 * 2 ^ k) * 3 ^ (40 * k) = 4 * (2 ^ k * 3 ^ (40 * k)) := by ac_rfl
    rw [hn] at hm
    exact Nat.lt_of_lt_of_le hm hb
  obtain ⟨ops, ev, base, costs, states, hw⟩ :=
    originalSpaceWitness_exists (thresholdTarget_wavl j)
  refine ⟨thresholdTarget j, ops, ev, base, costs, states, 40 * k + 6,
    thresholdTarget_wavl j, hsize, hw, (threshold_dyadic_counter_bounds k).1, ?_⟩
  rw [hw.weight]
  exact hf

def SpaceAtSize (n p : Nat) : Prop :=
  ∃ target ops ev base costs states,
    WAVL target ∧ size target = n ∧
    OriginalSpaceWitness target ops ev base costs states ∧ peakSize .nil states = p

def MaxSpace (n m : Nat) : Prop :=
  SpaceAtSize n m ∧ ∀ p, SpaceAtSize n p → p ≤ m

private theorem bounded_nat_max (cap : Nat) (P : Nat → Prop) :
    (∃ p, P p) → (∀ p, P p → p ≤ cap) →
      ∃ m, P m ∧ ∀ p, P p → p ≤ m := by
  classical
  induction cap with
  | zero =>
      intro hne hb
      obtain ⟨m, hm⟩ := hne
      refine ⟨m, hm, ?_⟩
      intro p hp
      have hbp := hb p hp
      omega
  | succ cap ih =>
      intro hne hb
      by_cases hp : P (cap + 1)
      · exact ⟨cap + 1, hp, hb⟩
      · have hb' : ∀ p, P p → p ≤ cap := by
          intro p hpp
          have hbp := hb p hpp
          have hne : p ≠ cap + 1 := by intro he; subst p; exact hp hpp
          omega
        exact ih hne hb'

theorem MaxSpace.unique {n first second : Nat}
    (hf : MaxSpace n first) (hs : MaxSpace n second) : first = second :=
  Nat.le_antisymm (hs.2 first hf.1) (hf.2 second hs.1)

/-! A maximum is ATTAINED, with matching bounds for every sufficiently large
EXACT target size. This is the integer counterpart of Theta(n^(log_3 6)). -/
theorem maxSpace_matching (n : Nat) (hn : 5184 ≤ n) :
    ∃ j m, 4 ≤ j ∧ 64 * 3 ^ j ≤ n + 1 ∧ n + 1 ≤ 192 * 3 ^ j ∧
      MaxSpace n m ∧ 4 * 6 ^ j ≤ m + 1 ∧ m + 1 ≤ 23328 * 6 ^ j := by
  obtain ⟨j, hj, hl, hu, hall, target, ops, ev, base, costs, states,
    ht, hs, hw, hlow⟩ := optimal_space_every_size n hn
  have hatt : SpaceAtSize n (peakSize .nil states) :=
    ⟨target, ops, ev, base, costs, states, ht, hs, hw, rfl⟩
  have hb : ∀ p, SpaceAtSize n p → p ≤ 23328 * 6 ^ j := by
    intro p hp
    obtain ⟨t, o, e, b, c, s, htv, hsz, hsw, hpeq⟩ := hp
    have hh := hall htv hsz hsw
    rw [hpeq] at hh
    omega
  obtain ⟨m, hm, hmax⟩ := bounded_nat_max (23328 * 6 ^ j) (SpaceAtSize n)
    ⟨_, hatt⟩ hb
  have hupper : m + 1 ≤ 23328 * 6 ^ j := by
    obtain ⟨t, o, e, b, c, s, htv, hsz, hsw, hpeq⟩ := hm
    simpa [hpeq] using hall htv hsz hsw
  have hbest := hmax _ hatt
  exact ⟨j, m, hj, hl, hu, ⟨hm, hmax⟩, by omega, hupper⟩

end WAVLTree
