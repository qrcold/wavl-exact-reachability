import WAVLTree.AuxiliaryConstruction

namespace WAVLTree

/-! Exact external-NIL weight of the ORIGINAL left-lift construction.
An original (2,2) node doubles only the weights in its left subtree. -/
def baseWeight : Tree → Nat
  | .nil => 1
  | .node key rank l r =>
      (if is22 (.node key rank l r) then 2 else 1) * baseWeight l + baseWeight r

/-! One entry for each original external NIL, counting LEFT (2,2) ancestors. -/
def originalLeftCoverDepths : Tree → List Nat
  | .nil => [0]
  | .node key rank l r =>
      (if is22 (.node key rank l r) then
        (originalLeftCoverDepths l).map Nat.succ else originalLeftCoverDepths l) ++
      originalLeftCoverDepths r

theorem originalLeftCoverDepths_length (t : Tree) :
    (originalLeftCoverDepths t).length = size t + 1 := by
  induction t with
  | nil => simp [originalLeftCoverDepths, size]
  | node key rank l r ihl ihr =>
      simp only [originalLeftCoverDepths, List.length_append, size]
      split <;> simp only [List.length_map, ihl, ihr] <;> omega

private theorem sum_power_succ (xs : List Nat) :
    ((xs.map Nat.succ).map (fun k => 2 ^ k)).sum =
      2 * (xs.map (fun k => 2 ^ k)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.pow_succ]
      grind

theorem baseWeight_nil_sum (t : Tree) :
    baseWeight t = ((originalLeftCoverDepths t).map (fun k => 2 ^ k)).sum := by
  induction t with
  | nil => simp [baseWeight, originalLeftCoverDepths]
  | node key rank l r ihl ihr =>
      by_cases h22 : is22 (.node key rank l r)
      · simp only [baseWeight, originalLeftCoverDepths, ite_eq_left h22,
          List.map_append, List.sum_append, sum_power_succ, ← ihl, ← ihr]
      · simp only [baseWeight, originalLeftCoverDepths, ite_eq_right h22,
          List.map_append, List.sum_append, ← ihl, ← ihr, Nat.one_mul]

private theorem sum_gap_capacities (xs : List Nat) :
    (xs.map (fun k => 2 ^ k)).sum =
      xs.length + (xs.map (fun k => 2 ^ k - 1)).sum := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

def originalLeftCoverCount : Tree → List Side → Nat
  | .nil, _ => 0
  | .node _ _ _ _, [] => 0
  | .node key rank l r, .left :: path =>
      (if is22 (.node key rank l r) then 1 else 0) + originalLeftCoverCount l path
  | .node _ _ _ r, .right :: path => originalLeftCoverCount r path

theorem OriginalNILCover.provenance {c k : Nat} {original expanded gap : Tree}
    {path : List Side} (h : OriginalNILCover c original expanded path k gap) :
    OriginalProvenance c original expanded := by
  induction h with
  | nil hg => exact .nil hg
  | sameLeft hl hr ih => exact .same ih hr
  | sameRight hl hr ih => exact .same hl ih
  | markedLeft h22 hl hr ih => exact .marked h22 ih hr
  | markedRight h22 hl hr ih => exact .marked h22 hl ih

theorem OriginalNILCover.avl_cover_exact {c k : Nat} {original expanded gap : Tree}
    {path : List Side} (h : OriginalNILCover c original expanded path k gap)
    (hn : No22 expanded) :
    k = c + originalLeftCoverCount original path := by
  induction h with
  | nil hg => simp [originalLeftCoverCount]
  | @sameLeft c rank k key l r cl cr gap path hl hr ih =>
      have hnot : ¬ is22 (.node key rank l r) := by
        intro h22
        apply hn.1
        have hll := hl.provenance.level_shift
        have hrr := hr.level_shift
        change level cl + 2 = rank + c + 1 ∧ level cr + 2 = rank + c + 1
        change level l + 2 = rank + 1 ∧ level r + 2 = rank + 1 at h22
        omega
      simpa [originalLeftCoverCount, hnot] using ih hn.2.1
  | sameRight hl hr ih =>
      exact ih hn.2.2
  | markedLeft h22 hl hr ih =>
      have he := ih hn.2.1
      simp only [originalLeftCoverCount, ite_eq_left h22]
      omega
  | markedRight h22 hl hr ih =>
      exact ih hn.2.2

theorem coverCount_avl_exact {original expanded : Tree} {path : List Side} {k : Nat}
    (hc : coverCount original expanded path k) (ha : RankAVL expanded) :
    k = originalLeftCoverCount original path := by
  obtain ⟨gap, hg⟩ := hc
  simpa using hg.avl_cover_exact (rankAVL_no22 ha)

theorem OriginalProvenance.avl_base_size {c : Nat} {original expanded : Tree}
    (hp : OriginalProvenance c original expanded) (hn : No22 expanded) :
    size expanded + 1 = 2 ^ c * baseWeight original := by
  induction hp with
  | nil hg => simpa [baseWeight] using hg.size_add_one
  | @same c rank key l r cl cr hl hr ihl ihr =>
      have hnot : ¬ is22 (.node key rank l r) := by
        intro h22
        apply hn.1
        have hll := hl.level_shift
        have hrr := hr.level_shift
        change level cl + 2 = rank + c + 1 ∧ level cr + 2 = rank + c + 1
        change level l + 2 = rank + 1 ∧ level r + 2 = rank + 1 at h22
        omega
      have he : size (.node key (rank + c) cl cr) + 1 =
          (size cl + 1) + (size cr + 1) := by simp only [size]; omega
      rw [he, ihl hn.2.1, ihr hn.2.2]
      simp [baseWeight, hnot, Nat.mul_add]
  | @marked c rank key l r cl cr h22 hl hr ihl ihr =>
      have he : size (.node key (rank + c) cl cr) + 1 =
          (size cl + 1) + (size cr + 1) := by simp only [size]; omega
      rw [he, ihl hn.2.1, ihr hn.2.2]
      simp [baseWeight, h22, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]

theorem avl_base_size_unique {original first second : Tree}
    (hfirst : OriginalProvenance 0 original first) (haf : RankAVL first)
    (hsecond : OriginalProvenance 0 original second) (has : RankAVL second) :
    size first = size second := by
  have hf := hfirst.avl_base_size (rankAVL_no22 haf)
  have hs := hsecond.avl_base_size (rankAVL_no22 has)
  simp only [Nat.pow_zero, Nat.one_mul] at hf hs
  omega

theorem OriginalProvenance.avl_aux_nil_sum {original base : Tree}
    (hp : OriginalProvenance 0 original base) (ha : AVL base) :
    auxLiveCount original base =
      ((originalLeftCoverDepths original).map (fun k => 2 ^ k - 1)).sum := by
  have hs := hp.avl_base_size (rankAVL_no22 ha.1)
  simp only [Nat.pow_zero, Nat.one_mul] at hs
  rw [baseWeight_nil_sum] at hs
  have hg := sum_gap_capacities (originalLeftCoverDepths original)
  rw [originalLeftCoverDepths_length] at hg
  have he := (hp.aux_live_exact ha.2).2
  omega

/-! Integer polynomial inequalities: no real powers or unproved asymptotics. -/
theorem cube_add_le (a b : Nat) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  have ordered : ∀ x d : Nat, (x + (x + d)) ^ 3 ≤ 4 * (x ^ 3 + (x + d) ^ 3) := by
    intro x d
    have he : 4 * (x ^ 3 + (x + d) ^ 3) =
        (x + (x + d)) ^ 3 + 3 * d ^ 2 * (2 * x + d) := by grind
    rw [he]
    omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact ordered a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa [Nat.add_comm] using ordered b d

private theorem twice_product_le_squares (a b : Nat) :
    2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have ordered : ∀ x d : Nat, 2 * x * (x + d) ≤ x ^ 2 + (x + d) ^ 2 := by
    intro x d
    have he : x ^ 2 + (x + d) ^ 2 = 2 * x * (x + d) + d ^ 2 := by grind
    rw [he]
    omega
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact ordered a d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm] using ordered b d

theorem cube_two_add_le (a b : Nat) : (2 * a + b) ^ 3 ≤ 16 * (a ^ 3 + b ^ 3) := by
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have he : 16 * (a ^ 3 + (a + d) ^ 3) =
        (2 * a + (a + d)) ^ 3 +
          (5 * a ^ 3 + 21 * a ^ 2 * d + 39 * a * d ^ 2 + 15 * d ^ 3) := by grind
    rw [he]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hb := Nat.mul_le_mul_right (3 * b) (twice_product_le_squares d b)
    have hb' : 6 * d * b ^ 2 ≤ 3 * d ^ 2 * b + 3 * b ^ 3 := by
      simpa [Nat.pow_succ, Nat.add_mul, Nat.mul_add,
        Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
    have he : 16 * ((b + d) ^ 3 + b ^ 3) + 6 * d * b ^ 2 =
        (2 * (b + d) + b) ^ 3 + (8 * d ^ 3 + 12 * d ^ 2 * b + 5 * b ^ 3) := by grind
    have hh : 3 * d ^ 2 * b + 3 * b ^ 3 ≤
        8 * d ^ 3 + 12 * d ^ 2 * b + 5 * b ^ 3 := by
      simp only [Nat.mul_assoc]
      omega
    simp only [Nat.mul_assoc] at hb' he hh ⊢
    omega

theorem baseWeight_cube_rank_bound {t : Tree} (ht : RankWAVL t) :
    baseWeight t ^ 3 ≤ (size t + 1) * 4 ^ level t := by
  induction ht with
  | nil => simp [baseWeight, size, level]
  | @node key rank l r hl hr el er leaf ihl ihr =>
      have hlr : level l ≤ rank := by unfold edge at el; omega
      have hrr : level r ≤ rank := by unfold edge at er; omega
      by_cases h22 : is22 (.node key rank l r)
      · have dl := h22.1
        have dr := h22.2
        change level l + 2 = rank + 1 at dl
        change level r + 2 = rank + 1 at dr
        have hrank : rank + 1 = level l + 2 := by omega
        have heq : level r = level l := by omega
        have hs := Nat.add_le_add ihl ihr
        rw [heq] at hs
        have hm := Nat.mul_le_mul_left 16 hs
        have hc := cube_two_add_le (baseWeight l) (baseWeight r)
        simp only [baseWeight, ite_eq_left h22, size, level]
        apply Nat.le_trans hc
        apply Nat.le_trans hm
        rw [hrank, Nat.pow_add]
        simp only [Nat.pow_succ, Nat.pow_zero]
        grind
      · have hpl := Nat.pow_le_pow_right (by decide : 0 < 4) hlr
        have hpr := Nat.pow_le_pow_right (by decide : 0 < 4) hrr
        have bl := Nat.le_trans ihl (Nat.mul_le_mul_left (size l + 1) hpl)
        have br := Nat.le_trans ihr (Nat.mul_le_mul_left (size r + 1) hpr)
        have hm := Nat.mul_le_mul_left 4 (Nat.add_le_add bl br)
        have hc := cube_add_le (baseWeight l) (baseWeight r)
        simp only [baseWeight, ite_eq_right h22, Nat.one_mul, size, level]
        apply Nat.le_trans hc
        apply Nat.le_trans hm
        rw [Nat.pow_succ]
        grind

theorem baseWeight_cube_size_bound {t : Tree} (ht : RankWAVL t) :
    baseWeight t ^ 3 ≤ 4 * (size t + 1) ^ 5 := by
  have hr := baseWeight_cube_rank_bound ht
  have hs := Nat.mul_le_mul_left (size t + 1) (rank_shift_power_size_bound ht)
  apply Nat.le_trans hr
  apply Nat.le_trans hs
  simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem OriginalProvenance.avl_base_cube_bound {target base : Tree}
    (hp : OriginalProvenance 0 target base) (ht : RankWAVL target) (ha : RankAVL base) :
    (size base + 1) ^ 3 ≤ 4 * (size target + 1) ^ 5 := by
  have he := hp.avl_base_size (rankAVL_no22 ha)
  simp only [Nat.pow_zero, Nat.one_mul] at he
  rw [he]
  exact baseWeight_cube_size_bound ht

/-! An entirely natural-number version of a vanishing quadratic ratio.
For every denominator q, the threshold is explicit and uniform in the target
and in every AVL base carrying the original left-lift provenance. -/
theorem OriginalProvenance.avl_base_small_quadratic_ratio {target base : Tree}
    (hp : OriginalProvenance 0 target base) (ht : RankWAVL target) (ha : RankAVL base)
    (q : Nat) (hlarge : 4 * q ^ 3 ≤ size target + 1) :
    q * (size base + 1) ≤ (size target + 1) ^ 2 := by
  have hc := hp.avl_base_cube_bound ht ha
  have hm : (q * (size base + 1)) ^ 3 ≤ ((size target + 1) ^ 2) ^ 3 := by
    calc
      (q * (size base + 1)) ^ 3 = q ^ 3 * (size base + 1) ^ 3 := Nat.mul_pow .. 
      _ ≤ q ^ 3 * (4 * (size target + 1) ^ 5) := Nat.mul_le_mul_left _ hc
      _ = (4 * q ^ 3) * (size target + 1) ^ 5 := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      _ ≤ (size target + 1) * (size target + 1) ^ 5 :=
        Nat.mul_le_mul_right _ hlarge
      _ = ((size target + 1) ^ 2) ^ 3 := by
        simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hm

theorem CountedConstruction.base_weight {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : CountedConstruction target ops ev base costs)
    (hp : OriginalProvenance 0 target base) :
    size base + 1 = baseWeight target := by
  simpa using hp.avl_base_size (rankAVL_no22 hc.base_avl.1)

theorem CountedConstruction.aux_peak_nil_sum {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : CountedConstruction target ops ev base costs)
    (hp : OriginalProvenance 0 target base) :
    auxPeak ops target =
      ((originalLeftCoverDepths target).map (fun k => 2 ^ k - 1)).sum := by
  obtain ⟨states, hw, he, _⟩ := hc.aux_lifecycle
  rw [he]
  exact hp.avl_aux_nil_sum hc.base_avl

theorem wavl_reachable_subquadratic_space {target : Tree} (ht : WAVL target) :
    ∃ ops ev base costs states,
      CountedConstruction target ops ev base costs ∧
      OriginalProvenance 0 target base ∧
      AuxLifecycleWitness target .nil ops target ev states ∧
      size base + 1 = baseWeight target ∧
      peakSize .nil states = size base ∧
      auxPeak ops target + size target = size base ∧
      (peakSize .nil states + 1) ^ 3 ≤ 4 * (size target + 1) ^ 5 ∧
      (auxPeak ops target + size target + 1) ^ 3 ≤ 4 * (size target + 1) ^ 5 ∧
      ops.length = size base + costs.sum := by
  obtain ⟨ops, ev, base, costs, hc, hp⟩ := counted_provenance_construction target
    (count22 target) target rfl ht (originalProvenance_refl target)
  obtain ⟨states, hw, haux, hpeak⟩ := hc.aux_lifecycle
  have hlive := (hp.aux_live_exact hc.base_avl.2).2
  have hmass : auxPeak ops target + size target = size base := by omega
  have hcube := hp.avl_base_cube_bound ht.1 hc.base_avl.1
  exact ⟨ops, ev, base, costs, states, hc, hp, hw, hc.base_weight hp, hpeak,
    hmass, by simpa [hpeak] using hcube, by simpa [hmass] using hcube, hc.exact_length⟩

end WAVLTree
