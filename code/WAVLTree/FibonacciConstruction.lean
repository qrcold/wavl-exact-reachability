import WAVLTree.RaisingAVL
import WAVLTree.WeightedRankBudget
import WAVLTree.RaisingContexts

namespace WAVLTree.Fibonacci

/-- Complete each original child first. At an original (2,2) node,
raise only its completed left child by the Fibonacci AVL extension. -/
def fibBase (lo hi : Option Rat) : Tree → Tree
  | .nil => .nil
  | .node k r l u => .node k r
      (if is22 (.node k r l u) then
        Raising.raiseTree lo (some k) (fibBase lo (some k) l)
       else fibBase lo (some k) l)
      (fibBase (some k) hi u)

@[simp] theorem fibBase_level (t : Tree) (lo hi : Option Rat) :
    level (fibBase lo hi t) = level t := by
  cases t <;> rfl

theorem fibBase_rank {t : Tree} (valid : RankWAVL t) (lo hi : Option Rat) :
    RankAVL (fibBase lo hi t) := by
  induction valid generalizing lo hi with
  | nil => exact .nil
  | @node k r l u hl hu el eu guard il iu =>
    have left := il lo (some k)
    have right := iu (some k) hi
    by_cases cover : is22 (.node k r l u)
    · simp only [fibBase,ite_eq_left cover]
      apply RankAVL.node (Raising.raiseTree_rankAVL left lo (some k)) right
      · unfold edge
        rw [Raising.raiseTree_level,fibBase_level]
        left; have e:=cover.1; omega
      · unfold edge at eu ⊢
        rw [fibBase_level]
        exact eu
      · left
        rw [Raising.raiseTree_level,fibBase_level]
        have e:=cover.1; omega
    · simp only [fibBase,ite_eq_right cover]
      apply RankAVL.node left right
      · simpa only [edge,fibBase_level] using el
      · simpa only [edge,fibBase_level] using eu
      · rw [fibBase_level,fibBase_level]
        unfold edge at el eu
        unfold is22 at cover
        omega

theorem fibBase_ordered {t : Tree} {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    Ordered lo hi (fibBase lo hi t) := by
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
      exact Raising.raiseTree_ordered left li
    · simpa only [fibBase,ite_eq_right cover] using left

private theorem mass_nonneg (t : Tree) : 0 ≤ weightedRankMass t := by
  exact weightedRankMass_nonneg t

private theorem volume_nonneg (t : Tree) : 0 ≤ weightedRankVolume t := by
  exact weightedRankVolume_nonneg t

private theorem mass_le_volume (t : Tree) : weightedRankMass t ≤ weightedRankVolume t := by
  cases t with
  | nil => exact le_refl 0
  | node k r l u =>
    have left := volume_nonneg l
    have right := volume_nonneg u
    simp only [weightedRankVolume]
    linarith

private theorem raised_size_bound {a : Tree} (valid : RankAVL a) (lo hi : Option Rat) :
    (size (Raising.raiseTree lo hi a):ℝ) ≤ (size a:ℝ) + completionGoldenRatio^(level a+1) := by
  exact Raising.size_raiseTree_golden valid lo hi

theorem fibBase_size {t : Tree} (valid : RankWAVL t) (lo hi : Option Rat) :
    (size (fibBase lo hi t):ℝ) ≤ 2*weightedRankMass t := by
  induction valid generalizing lo hi with
  | nil => simp [fibBase,size,weightedRankMass]
  | @node k r l u hl hu el eu guard il iu =>
    have left := il lo (some k)
    have right := iu (some k) hi
    have one : (1:ℝ)≤completionGoldenRatio^(r+1) :=
      one_le_pow₀ completionGoldenRatio_bounds.1.le
    by_cases cover : is22 (.node k r l u)
    · have growth := raised_size_bound (fibBase_rank hl lo (some k)) lo (some k)
      have power : completionGoldenRatio^(level (fibBase lo (some k) l)+1) ≤
          completionGoldenRatio^(r+1) := by
        apply pow_le_pow_right₀ completionGoldenRatio_bounds.1.le
        rw [fibBase_level]
        have e:=cover.1; omega
      simp only [fibBase,ite_eq_left cover,size,Nat.cast_add,Nat.cast_one,weightedRankMass]
      linarith
    · simp only [fibBase,ite_eq_right cover,size,Nat.cast_add,Nat.cast_one,weightedRankMass]
      linarith

theorem fibBase_raised_size {k : Rat} {r : Nat} {l u : Tree}
    (valid : RankWAVL (.node k r l u)) (cover : is22 (.node k r l u))
    (lo _hi : Option Rat) :
    (size (Raising.raiseTree lo (some k) (fibBase lo (some k) l)):ℝ) ≤
      2*weightedRankMass (.node k r l u) := by
  cases valid with
  | node hl hu el eu guard =>
    have base := fibBase_size hl lo (some k)
    have growth := raised_size_bound (fibBase_rank hl lo (some k)) lo (some k)
    have power : completionGoldenRatio^(level (fibBase lo (some k) l)+1) ≤
        completionGoldenRatio^(r+1) := by
      apply pow_le_pow_right₀ completionGoldenRatio_bounds.1.le
      rw [fibBase_level]
      have e:=cover.1; omega
    have nonnegative := mass_nonneg u
    have gp : 0≤completionGoldenRatio^(r+1) :=
      pow_nonneg (by linarith [completionGoldenRatio_bounds.1]) _
    simp only [weightedRankMass]
    linarith

/-- Restore each original root before restoring its children. The only
local rank drop is the genuine raise/linear-down/extension program. -/
theorem fibonacci_restore {t : Tree} (valid : RankWAVL t) {lo hi : Option Rat}
    (ordered : Ordered lo hi t) (interval : ValidInterval lo hi) :
    ∃ ops ev, StableValidRun (level t) (fibBase lo hi t) ops t ev ∧
      OpsFrom (fibBase lo hi t) ops ∧ (ops.length:ℝ) ≤ 6*weightedRankVolume t := by
  induction valid generalizing lo hi with
  | nil =>
    exact ⟨[],[],.nil wavl_nil rfl,by simp [OpsFrom],by simp [weightedRankVolume]⟩
  | @node k r l u hl hu el eu guard il iu =>
    have rank : RankWAVL (.node k r l u) := .node hl hu el eu guard
    obtain ⟨key,ol,ou⟩ := ordered
    have li : ValidInterval lo (some k) := by
      intro a b ha hb; cases hb; exact key.1 a ha
    have ri : ValidInterval (some k) hi := by
      intro a b ha hb; cases ha; exact key.2 b hb
    obtain ⟨lops,lev,left,lscope,lbound⟩ := il ol li
    obtain ⟨rops,rev,right,rscope,rbound⟩ := iu ou ri
    have ar := fibBase_rank hl lo (some k)
    have br := fibBase_rank hu (some k) hi
    have ao := fibBase_ordered ol li
    have bo := fibBase_ordered ou ri
    obtain ⟨tev,tail⟩ := Oriented.restore_children rank
      (ordered_remove_lower ao) (ordered_remove_upper bo)
      (ordered_remove_lower ol) (ordered_remove_upper ou)
      (rankAVL_wavl ar) (rankAVL_wavl br) left lscope right rscope
    by_cases cover : is22 (.node k r l u)
    · have high := Oriented.rankWAVL_22_rank_ge_two rank cover
      have raisedOrder := Raising.raiseTree_ordered ao li
      obtain ⟨cost,down,costBound⟩ := Raising.raise_restore_program
        (show AVL (fibBase lo (some k) l) from ⟨ar,ordered_global_of_bounded ao⟩) ao li
      have al : level (Raising.raiseTree lo (some k) (fibBase lo (some k) l))=r := by
        rw [Raising.raiseTree_level,fibBase_level]
        have e:=cover.1; omega
      have ul : level (fibBase (some k) hi u)+2=r+1 := by
        rw [fibBase_level]; exact cover.2
      obtain ⟨dops,dev,drop,dscope,dlen⟩ := Raising.mixed12_down_first_child_high
        high al ul (ordered_remove_lower raisedOrder) (ordered_remove_upper bo)
        (rankAVL_wavl br) down
      have sizeBound := fibBase_raised_size rank cover lo hi
      have costReal : (cost:ℝ) ≤ 3*(size (Raising.raiseTree lo (some k)
          (fibBase lo (some k) l)):ℝ) := by exact_mod_cast costBound
      have paid : (dops.length:ℝ) ≤ 6*weightedRankMass (.node k r l u) := by
        rw [dlen]
        linarith
      refine ⟨dops++(lops++rops),dev++tev,?_,?_,?_⟩
      · simpa only [fibBase,ite_eq_left cover,level] using drop.append tail
      · simp only [fibBase,ite_eq_left cover]
        apply opsFrom_append (opsFrom_left_parent dscope)
        apply opsFrom_append
        · apply opsFrom_left_parent
          intro op member
          exact (Raising.raiseTree_contains lo (some k) (fibBase lo (some k) l)).keys_subset
            (opKey op) (lscope op member)
        · exact opsFrom_right_parent rscope
      · simp only [List.length_append,Nat.cast_add,weightedRankVolume]
        linarith
    · refine ⟨lops++rops,tev,?_,?_,?_⟩
      · simpa only [fibBase,ite_eq_right cover,level] using tail
      · simp only [fibBase,ite_eq_right cover]
        exact opsFrom_append (opsFrom_left_parent lscope) (opsFrom_right_parent rscope)
      · have root := mass_nonneg (.node k r l u)
        simp only [List.length_append,Nat.cast_add,weightedRankVolume]
        linarith

/-- A complete real no-rotation construction whose cost is charged to
one fixed rank volume of the original target. -/
theorem fibonacci_construction {target : Tree} (valid : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      (ops.length:ℝ) ≤ 8*weightedRankVolume target := by
  have interval : ValidInterval none none := by intro a b h; cases h
  have rank := fibBase_rank valid.1 none none
  have ordered := fibBase_ordered valid.2 interval
  obtain ⟨rest,rev,restore,scope,rbound⟩ := fibonacci_restore valid.1 valid.2 interval
  obtain ⟨inserted,iev,order,build,keys,ilen,counts⟩ :=
    avl_reachable_exact_counts (show AVL (fibBase none none target) from ⟨rank,ordered⟩)
  have base := fibBase_size valid.1 none none
  have volume := mass_le_volume target
  refine ⟨inserted.map Operation.insert++rest,_,build.append restore.toValid,?_⟩
  simp only [List.length_append,List.length_map,ilen,Nat.cast_add]
  linarith

theorem fibonacci_construction_power {target : Tree} (valid : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev ∧
      (ops.length:ℝ) ≤ (8*weightedRankConstant^2)*(size target+1:ℝ)^completionPowerExponent := by
  obtain ⟨ops,ev,run,bound⟩ := fibonacci_construction valid
  have volume := weightedRankVolume_power_bound valid.1
  refine ⟨ops,ev,run,?_⟩
  nlinarith

theorem shortestDistance_fibonacci_upper {target : Tree} (valid : WAVL target) :
    (shortestDistance target:ℝ) ≤
      (8*weightedRankConstant^2)*(size target+1:ℝ)^completionPowerExponent := by
  obtain ⟨ops,ev,run,bound⟩ := fibonacci_construction_power valid
  have shortest : (shortestDistance target:ℝ) ≤ (ops.length:ℝ) := by
    exact_mod_cast shortestDistance_le_run valid run
  exact shortest.trans bound

end WAVLTree.Fibonacci
