import WAVLTree.RankTokenLower
import WAVLTree.LengthFibonacciUpper
import Mathlib.Tactic.Linarith

namespace WAVLTree

/-- The minimum number of nodes in an AVL tree of the given level. -/
def minAVLSize : Nat → Nat
  | 0 => 0
  | 1 => 1
  | h+2 => 1 + minAVLSize (h+1) + minAVLSize h

theorem minAVLSize_step (h : Nat) : minAVLSize h ≤ minAVLSize (h+1) := by
  cases h with
  | zero => decide
  | succ h =>
    change minAVLSize (h+1) ≤ minAVLSize (h+2)
    rw [minAVLSize]
    omega

theorem minAVLSize_mono {a b : Nat} (h : a ≤ b) : minAVLSize a ≤ minAVLSize b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n h ih => exact Nat.le_trans ih (minAVLSize_step n)

theorem minAVLSize_add_one_eq_fibRank (h : Nat) : minAVLSize h + 1 = fibRank h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero => rfl
    | succ h =>
      cases h with
      | zero => rfl
      | succ h =>
        have a := ih (h+1) (by omega)
        have b := ih h (by omega)
        change minAVLSize (h+2)+1=fibRank (h+2)
        rw [minAVLSize, fibRank]
        omega

/-- A four-level block has a uniform growth factor strictly above four. -/
theorem minAVLSize_four_step (h : Nat) :
    5 * (minAVLSize h + 1) ≤ minAVLSize (h+4) + 1 := by
  have step := minAVLSize_step h
  have a : minAVLSize (h+2)=1+minAVLSize (h+1)+minAVLSize h := rfl
  have b : minAVLSize (h+3)=1+minAVLSize (h+2)+minAVLSize (h+1) := rfl
  have c : minAVLSize (h+4)=1+minAVLSize (h+3)+minAVLSize (h+2) := rfl
  omega

theorem minAVLSize_odd_block_lower (k : Nat) :
    2 * 5^k ≤ minAVLSize (4*k+1)+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have block := minAVLSize_four_step (4*k+1)
    have index : 4*(k+1)+1=(4*k+1)+4 := by omega
    rw [index, Nat.pow_succ]
    omega

/-- A current rank retains a lower bound on historical insertions even
when later deletions have removed the nodes which supported promotions. -/
def avlCompletionPotential : Tree → Nat
  | .nil => 0
  | .node _ r l u => max (minAVLSize (r+1))
      (1 + avlCompletionPotential l + avlCompletionPotential u)

theorem minAVLSize_level_le_completion (t : Tree) :
    minAVLSize (level t) ≤ avlCompletionPotential t := by
  cases t with
  | nil => exact Nat.le_refl _
  | node k r l u => exact Nat.le_max_left _ _

private theorem completion_node_mono {ka kb : Rat} {r s : Nat} {l l' u u' : Tree}
    (rank : r ≤ s) (left : avlCompletionPotential l' ≤ avlCompletionPotential l)
    (right : avlCompletionPotential u' ≤ avlCompletionPotential u) :
    avlCompletionPotential (.node ka r l' u') ≤ avlCompletionPotential (.node kb s l u) := by
  have threshold := minAVLSize_mono (show r+1 ≤ s+1 by omega)
  simp only [avlCompletionPotential]
  omega

private theorem completion_promote_cap {r : Nat} {l u : Tree}
    (guard : insertBranch r l u = .promote) :
    minAVLSize (r+2) ≤ 1 + avlCompletionPotential l + avlCompletionPotential u := by
  have left := minAVLSize_level_le_completion l
  have right := minAVLSize_level_le_completion u
  have branch := insertBranch_promote_guard guard
  rw [minAVLSize]
  rcases branch with branch | branch
  · have sibling : level u = r := by omega
    rw [branch.1] at left
    rw [sibling] at right
    omega
  · have sibling : level l = r := by omega
    rw [branch.1] at right
    rw [sibling] at left
    omega

/-- The statement needs only the original update relation, with no plan,
key scope, or validity assumption on the before tree. -/
theorem NoRotationInsert.completion_growth {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev) :
    avlCompletionPotential after ≤ avlCompletionPotential before + 1 := by
  induction h with
  | raw key => simp [avlCompletionPotential, minAVLSize]
  | @leftStop key root rank l l' u ev hk child branch ih =>
    have old := Nat.le_max_right (minAVLSize (rank+1))
      (1+avlCompletionPotential l+avlCompletionPotential u)
    simp only [avlCompletionPotential, Nat.add_assoc]
    omega
  | @rightStop key root rank l u u' ev hk child branch ih =>
    have old := Nat.le_max_right (minAVLSize (rank+1))
      (1+avlCompletionPotential l+avlCompletionPotential u)
    simp only [avlCompletionPotential, Nat.add_assoc]
    omega
  | @leftPromote key root rank l l' u ev hk child branch ih =>
    have cap := completion_promote_cap branch
    have old := Nat.le_max_right (minAVLSize (rank+1))
      (1+avlCompletionPotential l+avlCompletionPotential u)
    simp only [avlCompletionPotential, Nat.add_assoc, Nat.reduceAdd]
    omega
  | @rightPromote key root rank l u u' ev hk child branch ih =>
    have cap := completion_promote_cap branch
    have old := Nat.le_max_right (minAVLSize (rank+1))
      (1+avlCompletionPotential l+avlCompletionPotential u)
    simp only [avlCompletionPotential, Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Leaf removal and every demotion can only lower the completion budget. -/
theorem NoRotationDelete.completion_le {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationDelete before key after ev) :
    avlCompletionPotential after ≤ avlCompletionPotential before := by
  induction h with
  | raw key => simp [avlCompletionPotential, minAVLSize]
  | leftStop hk child branch ih => exact completion_node_mono (by omega) ih (Nat.le_refl _)
  | leftDemote hk child branch ih => exact completion_node_mono (by omega) ih (Nat.le_refl _)
  | leftSpecial hk child branch ih => exact completion_node_mono (by omega) ih (Nat.le_refl _)
  | leftDoubleDemote hk child branch ih =>
    exact completion_node_mono (by omega) ih
      (completion_node_mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
  | rightStop hk child branch ih => exact completion_node_mono (by omega) (Nat.le_refl _) ih
  | rightDemote hk child branch ih => exact completion_node_mono (by omega) (Nat.le_refl _) ih
  | rightSpecial hk child branch ih => exact completion_node_mono (by omega) (Nat.le_refl _) ih
  | rightDoubleDemote hk child branch ih =>
    exact completion_node_mono (by omega)
      (completion_node_mono (by omega) (Nat.le_refl _) (Nat.le_refl _)) ih

theorem NoRotationRun.completion_le_insertions {start target : Tree}
    {ops : List Operation} {ev : List Event} (h : NoRotationRun start ops target ev) :
    avlCompletionPotential target ≤ avlCompletionPotential start + insertCount ops := by
  induction h with
  | nil t => simp [insertCount]
  | @cons before middle after op ops ev more step rest ih =>
    cases step with
    | insert hi =>
      have bound := hi.completion_growth
      simp only [insertCount]
      omega
    | delete hd =>
      have bound := hd.completion_le
      simp only [insertCount]
      omega

theorem ValidNoRotationRun.completion_le_insertions {start target : Tree}
    {ops : List Operation} {ev : List Event} (h : ValidNoRotationRun start ops target ev) :
    avlCompletionPotential target ≤ avlCompletionPotential start + insertCount ops :=
  h.toNoRotationRun.completion_le_insertions

theorem run_insertCount_ge_completion {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : avlCompletionPotential target ≤ insertCount ops := by
  simpa only [avlCompletionPotential, Nat.zero_add] using h.completion_le_insertions

theorem run_insertCount_ge_minAVLSize {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) : minAVLSize (level target) ≤ insertCount ops :=
  Nat.le_trans (minAVLSize_level_le_completion target) (run_insertCount_ge_completion h)

theorem run_length_add_size_ge_completion {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    2 * avlCompletionPotential target ≤ ops.length + size target := by
  have lower := run_insertCount_ge_completion h
  have length := operation_length_accounting ops
  have balance := h.target_count_certificate.total_balance
  omega

theorem run_deleteCount_add_size_ge_completion {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    avlCompletionPotential target ≤ deleteCount ops + size target := by
  have lower := run_insertCount_ge_completion h
  have balance := h.target_count_certificate.total_balance
  omega

theorem run_deleteCount_ge_completion_sub {target : Tree} {ops : List Operation} {ev : List Event}
    (h : ValidNoRotationRun .nil ops target ev) :
    avlCompletionPotential target - size target ≤ deleteCount ops := by
  have lower := run_deleteCount_add_size_ge_completion h
  omega

theorem shortestDistance_completion_lower {target : Tree} (ht : WAVL target) :
    2 * avlCompletionPotential target ≤ shortestDistance target + size target := by
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained ht
  rw [←he]
  exact run_length_add_size_ge_completion hr

theorem shortestDistance_minAVLSize_lower {target : Tree} (ht : WAVL target) :
    2 * minAVLSize (level target) ≤ shortestDistance target + size target := by
  have lower := shortestDistance_completion_lower ht
  have root := minAVLSize_level_le_completion target
  omega

theorem rankTokenTarget_insertCount_minAVLSize (h : Nat)
    {ops : List Operation} {ev : List Event}
    (hr : ValidNoRotationRun .nil ops (rankTokenTarget h) ev) :
    minAVLSize (2*h+1) ≤ insertCount ops := by
  have lower := run_insertCount_ge_minAVLSize hr
  simpa only [rankTokenTarget, rankTokenFamily_level] using lower

theorem rankTokenTarget_shortest_minAVLSize (h : Nat) :
    2 * minAVLSize (2*h+1) ≤ shortestDistance (rankTokenTarget h) + 2^(h+1)-1 := by
  have lower := shortestDistance_minAVLSize_lower (rankTokenTarget_wavl h)
  have slots := rankTokenFamily_slots h none none
  change size (rankTokenTarget h)+1=_ at slots
  have level : level (rankTokenTarget h)=2*h+1 := rankTokenFamily_level h none none
  rw [level] at lower
  omega

theorem rankTokenTarget_shortest_fibonacci (h : Nat) :
    2 * fibRank (2*h+1) ≤ shortestDistance (rankTokenTarget h) + 2^(h+1) + 1 := by
  have lower := rankTokenTarget_shortest_minAVLSize h
  have fibonacci := minAVLSize_add_one_eq_fibRank (2*h+1)
  have positive : 0<2^(h+1) := Nat.pow_pos (by decide)
  omega

/-- An integer exponential bound along a subsequence of the same legal
targets: their size plus one is exactly twice four to the k. -/
theorem rankTokenTarget_shortest_block_lower (k : Nat) :
    4 * 5^k ≤ shortestDistance (rankTokenTarget (2*k)) + 2 * 4^k + 1 := by
  have lower := rankTokenTarget_shortest_minAVLSize (2*k)
  have exponential := minAVLSize_odd_block_lower k
  have index : 2*(2*k)+1=4*k+1 := by omega
  have power : 2^(2*k+1)=2*4^k := by
    rw [Nat.pow_succ, Nat.pow_mul]
    simp only [Nat.reducePow, Nat.mul_comm]
  rw [index, power] at lower
  omega

private theorem linear_four_pow_le_five_pow (k : Nat) :
    (k+4)*4^k ≤ 4*5^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have scaled := Nat.mul_le_mul_left 5 ih
    rw [Nat.pow_succ, Nat.pow_succ]
    have comparison : (k+1+4)*4≤5*(k+4) := by omega
    have paid := Nat.mul_le_mul_right (4^k) comparison
    nlinarith

theorem rankTokenTarget_shortest_unbounded_linear_ratio (C : Nat) :
    C * (size (rankTokenTarget (2*(2*C))) + 1) <
      shortestDistance (rankTokenTarget (2*(2*C))) + 1 := by
  let k := 2*C
  have lower := rankTokenTarget_shortest_block_lower k
  have growth := linear_four_pow_le_five_pow k
  have slots := rankTokenFamily_slots (2*k) none none
  have power : 2^(2*k+1)=2*4^k := by
    rw [Nat.pow_succ, Nat.pow_mul]
    simp only [Nat.reducePow, Nat.mul_comm]
  rw [power] at slots
  change size (rankTokenTarget (2*k))+1=_ at slots
  have positive : 0<4^k := Nat.pow_pos (by decide)
  change C*(size (rankTokenTarget (2*k))+1)<shortestDistance (rankTokenTarget (2*k))+1
  rw [slots]
  dsimp [k] at lower growth positive ⊢
  nlinarith

/-- The seven-node rank-four tree already needs twelve historical
insertions, hence at least seventeen total operations. -/
theorem rankTokenTarget_seven_completion_lower :
    17 ≤ shortestDistance (rankTokenTarget 2) := by
  have lower := rankTokenTarget_shortest_minAVLSize 2
  have size : minAVLSize 5=12 := rfl
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at lower
  rw [size] at lower
  omega

end WAVLTree
