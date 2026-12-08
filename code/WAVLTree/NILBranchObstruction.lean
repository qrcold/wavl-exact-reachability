import WAVLTree.TargetPathPartition

namespace WAVLTree

/-- Eligible left edges on an existing `At` path. The function is only used
with a separately proved path; it does not identify keys or allocations. -/
def pathEligible : Tree → List Side → Nat
  | .nil, _ => 0
  | .node _ _ _ _, [] => 0
  | .node _ rank l r, .left :: path =>
      (if level l = rank ∧ level r = rank then 1 else 0) + pathEligible l path
  | .node _ _ _ r, .right :: path => pathEligible r path

private theorem pathEligible_empty (t : Tree) : pathEligible t [] = 0 := by
  cases t <;> rfl

/-- Covers are charged to ORIGINAL left-(2,2) edges, as in the old provenance. -/
def pathCovers : Tree → List Side → Nat
  | .nil, _ => 0
  | .node _ _ _ _, [] => 0
  | .node key rank l r, .left :: path =>
      (if is22 (.node key rank l r) then 1 else 0) + pathCovers l path
  | .node _ _ _ r, .right :: path => pathCovers r path

private theorem pathCovers_empty (t : Tree) : pathCovers t [] = 0 := by
  cases t <;> rfl

/-- The two counts consume ONE shared rank-drop budget on an original path. -/
theorem At.original_path_budget {focus target : Tree} {path : List Side}
    (h : At focus target path) (ht : RankWAVL target) :
    pathEligible target path + 2*pathCovers target path + level focus ≤ level target := by
  induction h with
  | here => simp only [pathEligible_empty, pathCovers_empty, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add]; exact Nat.le_refl _
  | @left key rank l r path hc ih =>
      cases ht with
      | node hl hr el er guard =>
          have a := ih hl
          simp only [pathEligible, pathCovers]
          change _ ≤ rank+1
          by_cases h22 : is22 (.node key rank l r)
          <;> by_cases h11 : level l = rank ∧ level r = rank
          <;> simp only [h22, h11, and_self, ite_true, ite_false]
          <;> unfold is22 at h22
          <;> unfold edge at el
          <;> omega
  | @right key rank l r path hc ih =>
      cases ht with
      | node hl hr el er guard =>
          have a := ih hr
          simp only [pathEligible, pathCovers]
          change _ ≤ rank+1
          unfold edge at er
          omega

theorem At.deletion_labels_le {gap root : Tree} {path : List Side}
    (h : At gap root path) (m : Nat) :
    deletionPathCount gap (m + pathEligible root path) ≤ deletionPathCount root m := by
  induction h generalizing m with
  | here => simp only [pathEligible_empty, Nat.add_zero]; exact Nat.le_refl _
  | @left key rank l r path hc ih =>
      have a := ih (m + if level l = rank ∧ level r = rank then 1 else 0)
      simp only [pathEligible, deletionPathCount, Nat.add_assoc] at *
      omega
  | @right key rank l r path hc ih =>
      have a := ih m
      simp only [pathEligible, deletionPathCount] at *
      omega

/-- This is a REAL original NIL in EVERY AVL provenance base of the old
all-(2,2) target. Exactly one eligible original edge precedes the gap. -/
theorem all22_leftmost_nil_labels (k c : Nat) (lo hi : Option Rat)
    {expanded : Tree} (hp : OriginalProvenance c (all22Family k lo hi) expanded)
    (ha : RankAVL expanded) :
    ∃ gap, OriginalNILCover c (all22Family k lo hi) expanded
      (List.replicate (k+1) Side.left) (c+k) gap ∧
      pathEligible expanded (List.replicate (k+1) Side.left) = 1 := by
  induction k generalizing c lo hi expanded with
  | zero =>
      change OriginalProvenance c (.node _ 0 .nil .nil) expanded at hp
      cases hp with
      | @same _ _ _ _ _ cl cr hl hr =>
          cases hl with
          | nil gl =>
              cases hr with
              | nil gr =>
                  refine ⟨cl, ?_, ?_⟩
                  · simpa only [all22Family, Nat.add_zero, List.replicate_succ,
                      List.replicate_zero] using
                      (OriginalNILCover.sameLeft (OriginalNILCover.nil gl)
                        (OriginalProvenance.nil gr))
                  · simp only [List.replicate_succ, List.replicate_zero, pathEligible,
                      nestedLiftGap_level gl, nestedLiftGap_level gr, Nat.zero_add,
                      and_self, ite_true, pathEligible_empty, Nat.add_zero]
      | marked h22 hl hr => simp [is22, level] at h22
  | succ k ih =>
      change OriginalProvenance c (.node _ _ _ _) expanded at hp
      have root22 := all22Family_root22 k lo hi
      cases hp with
      | @same _ rank key l r cl cr hl hr =>
          have a := hl.level_shift
          have b := hr.level_shift
          cases ha with
          | node hal har el er one =>
              rw [all22Family_level] at a b
              change level cl + 1 = 2*(k+1)+c+1 ∨
                level cr + 1 = 2*(k+1)+c+1 at one
              omega
      | @marked _ rank key l r cl cr h22 hl hr =>
          have a := hl.level_shift
          have b := hr.level_shift
          cases ha with
          | node hal har el er one =>
              obtain ⟨gap, hg, he⟩ := ih (c+1) lo (some (freshAux lo hi)) hl hal
              refine ⟨gap, ?_, ?_⟩
              · have hc := OriginalNILCover.markedLeft h22 hg hr
                simpa only [all22Family, List.replicate_succ, Nat.add_assoc,
                  Nat.add_comm, Nat.add_left_comm] using hc
              · simp only [List.replicate_succ, pathEligible]
                have no11 : ¬ (level cl = 2*(k+1)+c ∧ level cr = 2*(k+1)+c) := by
                  rw [all22Family_level] at b
                  omega
                rw [ite_eq_right no11, Nat.zero_add]
                exact he

private theorem pell_two_steps (h : Nat) :
    5 * shiftBudget h ≤ shiftBudget (h+2) := by
  have hd : 2 * shiftBudget h ≤ shiftBudget (h+1) := by
    cases h with
    | zero => decide
    | succ h => rw [shiftBudget]; omega
  rw [shiftBudget]
  omega

private theorem pell_even (j : Nat) : 4*5^j ≤ shiftBudget (2*j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
      have h := pell_two_steps (2*j+2)
      have e : 2*(j+1)+2 = (2*j+2)+2 := by omega
      rw [e, Nat.pow_succ]
      omega

private theorem five_four_growth (j : Nat) : (j+4)*4^j ≤ 4*5^j := by
  induction j with
  | zero => decide
  | succ j ih =>
      have a := Nat.mul_le_mul_left 5 ih
      have b := Nat.mul_le_mul_right (4^j) (show (j+1+4)*4 ≤ 5*(j+4) by omega)
      simp only [Nat.pow_succ]
      calc
        (j+1+4)*(4^j*4) = ((j+1+4)*4)*4^j := by ac_rfl
        _ ≤ (5*(j+4))*4^j := b
        _ = 5*((j+4)*4^j) := by ac_rfl
        _ ≤ 5*(4*5^j) := a
        _ = 4*(5^j*5) := by ac_rfl

/-- A single ACTUAL original-NIL group can exceed ANY linear target budget.
The full program is retained; this is not a claim of superquadratic length. -/
theorem original_nil_linear_charge_false (factor : Nat) :
    ∃ k ops ev base costs states gap,
      LeftLiftConstruction (all22Family k none none) ops ev base costs ∧
      OriginalSpaceWitness (all22Family k none none) ops ev base costs states ∧
      OriginalNILCover 0 (all22Family k none none) base
        (List.replicate (k+1) Side.left) k gap ∧
      pathEligible base (List.replicate (k+1) Side.left) = 1 ∧
      factor * (size (all22Family k none none)+1) < deletionPathCount gap 1 := by
  let j := 16*factor
  let k := 2*j+2
  obtain ⟨ops, ev, base, costs, states, hc, hw, _⟩ :=
    wavl_exact_recipe_length (all22Family_wavl k)
  obtain ⟨gap, hg, he⟩ := all22_leftmost_nil_labels k 0 none none
    hw.provenance hc.counted.base_avl.1
  refine ⟨k, ops, ev, base, costs, states, gap, hc, hw, ?_, he, ?_⟩
  · simpa only [Nat.zero_add] using hg
  · have eq := hg.gap_lifts.deletion_labels 1
    simp only [Nat.zero_add] at eq
    have lower := pell_even j
    have gz := perfect_gap_deletion_zero k
    have gp := perfect_gap_deletion_pascal (k-1) 0
    have pos : k-1+1 = k := by dsimp [k]
    rw [pos] at gp
    simp only [Nat.zero_add] at gp
    rw [eq]
    have growth := five_four_growth j
    have power : 2^(k+1) = 8*4^j := by
      dsimp [k]
      rw [show 2*j+2+1 = 2*j+3 by omega, Nat.pow_add, Nat.pow_mul]
      simp only [Nat.reducePow]
      ac_rfl
    have sz := all22Family_size k none none
    rw [sz, power]
    have pp : 0 < 4^j := Nat.pow_pos (by decide)
    have strict := Nat.mul_lt_mul_of_pos_right (show 16*factor < j+4 by dsimp [j]; omega) pp
    have lo : 4*5^j ≤ 2 * deletionPathCount (perfectAVL k none none) 1 := by
      change 4*5^j ≤ shiftBudget k at lower
      omega
    have hh := Nat.lt_of_lt_of_le strict (growth.trans lo)
    have rr : 2*(factor*(8*4^j)) = 16*factor*4^j := by
      rw [Nat.mul_left_comm factor 8, ← Nat.mul_assoc 2 8]
      simp only [Nat.reduceMul, Nat.mul_assoc]
    omega

end WAVLTree
