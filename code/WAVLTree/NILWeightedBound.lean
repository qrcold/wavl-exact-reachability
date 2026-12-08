import WAVLTree.NILBranchObstruction
import WAVLTree.RealPellBridge

namespace WAVLTree
noncomputable section

set_option maxHeartbeats 800000

/-- Weighted ORIGINAL NIL paths: a cover has weight 1+sqrt(2), and an
eligible original left edge has weight sqrt(2). No execution is replaced. -/
def nilPathMass : Tree → ℝ
  | .nil => 1
  | .node key rank l r =>
      (if is22 (.node key rank l r) then pellRoot else
        if level l = rank ∧ level r = rank then Real.sqrt 2 else 1) * nilPathMass l +
      nilPathMass r

theorem nilPathMass_nonneg (t : Tree) : 0 ≤ nilPathMass t := by
  induction t with
  | nil => norm_num [nilPathMass]
  | node key rank l r il ir =>
      have hp := pellRoot_pos
      simp only [nilPathMass]
      split <;> (try split) <;> positivity

private theorem sqrt_pell : pellRoot * Real.sqrt 2 = pellRoot+1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold pellRoot
  nlinarith

private theorem perfect_gap_step (h : Nat) :
    deletionPathCount (perfectAVL (h+2) none none) 0 =
      2*deletionPathCount (perfectAVL (h+1) none none) 0 +
      deletionPathCount (perfectAVL h none none) 0 := by
  have a := perfect_gap_deletion_zero (h+2)
  have b := perfect_gap_deletion_zero (h+1)
  have c := perfect_gap_deletion_zero h
  rw [shiftBudget] at a
  omega

theorem perfect_gap_weight_bound (h m : Nat) :
    pellRoot * (deletionPathCount (perfectAVL h none none) m : ℝ) ≤
      pellRoot^h * (Real.sqrt 2)^m := by
  induction m generalizing h with
  | zero =>
      simp only [pow_zero, mul_one]
      induction h using Nat.twoStepInduction with
      | zero => simp [perfectAVL, deletionPathCount]
      | one => simp [perfectAVL, deletionPathCount]
      | more h ih iz =>
          rw [perfect_gap_step, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            pellRoot_pow_step]
          nlinarith
  | succ m ih =>
      cases h with
      | zero => simp [perfectAVL, deletionPathCount]
      | succ h =>
          rw [perfect_gap_deletion_pascal, Nat.cast_add]
          have a := ih (h+1)
          have b := ih h
          have identity : pellRoot^(h+1)*(Real.sqrt 2)^(m+1) =
              (pellRoot^(h+1)+pellRoot^h)*(Real.sqrt 2)^m := by
            rw [pow_succ pellRoot, pow_succ (Real.sqrt 2)]
            calc
              _ = (pellRoot*Real.sqrt 2)*(pellRoot^h*(Real.sqrt 2)^m) := by ring
              _ = _ := by rw [sqrt_pell]; ring
          rw [identity]
          nlinarith

theorem target_nil_parts_weight (t : Tree) (c m : Nat) :
    pellRoot * ((targetLabelParts t c m).2 : ℝ) ≤
      pellRoot^c * (Real.sqrt 2)^m * nilPathMass t := by
  induction t generalizing c m with
  | nil => simpa only [targetLabelParts, nilPathMass, mul_one] using perfect_gap_weight_bound c m
  | node key rank l r il ir =>
      by_cases h22 : is22 (.node key rank l r)
      · have no11 : ¬(level l = rank ∧ level r = rank) := by
          have h := h22.1
          omega
        have a := il (c+1) m
        have b := ir c m
        simp only [targetLabelParts, nilPathMass, ite_eq_left h22, ite_eq_right no11,
          Nat.add_zero, Nat.cast_add]
        rw [pow_succ] at a
        nlinarith
      · by_cases h11 : level l = rank ∧ level r = rank
        · have a := il c (m+1)
          have b := ir c m
          simp only [targetLabelParts, nilPathMass, ite_eq_right h22, ite_eq_left h11,
            Nat.add_zero, Nat.cast_add]
          rw [pow_succ] at a
          nlinarith
        · have a := il c m
          have b := ir c m
          simp only [targetLabelParts, nilPathMass, ite_eq_right h22, ite_eq_right h11,
            Nat.add_zero, Nat.cast_add]
          nlinarith

theorem restore_nil_parts_le_mass (t : Tree) :
    ((targetLabelParts t 1 0).2 : ℝ) ≤ nilPathMass t := by
  have h := target_nil_parts_weight t 1 0
  simp only [pow_one, pow_zero, mul_one] at h
  exact (mul_le_mul_iff_right₀ pellRoot_pos).mp (by nlinarith [h])

theorem real_scaled_holder_cube {a b n m A B : ℝ}
    (ha0 : 0≤a) (hb0 : 0≤b) (hn : 0<n) (hm : 0<m)
    (ha : a^3≤A*n^2) (hb : b^3≤B*m^2) :
    (a+b)^3≤(A+B)*(n+m)^2 := by
  have positive : 0<n^2*m^2 := by positivity
  have slack : 0≤(m*a-n*b)^2*(m*(2*n+m)*a+n*(n+2*m)*b) := by positivity
  have cross : n^2*m^2*(a+b)^3 ≤ (n+m)^2*(m^2*a^3+n^2*b^3) := by
    nlinarith [slack]
  have aa := mul_le_mul_of_nonneg_left ha (sq_nonneg m)
  have bb := mul_le_mul_of_nonneg_left hb (sq_nonneg n)
  have ab := mul_le_mul_of_nonneg_left (add_le_add aa bb) (sq_nonneg (n+m))
  have final : (n^2*m^2)*(a+b)^3≤(n^2*m^2)*((A+B)*(n+m)^2) := by
    nlinarith [cross,ab]
  exact (mul_le_mul_iff_right₀ positive).mp (by nlinarith [final])

private theorem mass_weight_caps :
    (Real.sqrt 2)^3+1≤(4:ℝ) ∧ pellRoot^3+1≤16 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have nn := Real.sqrt_nonneg (2:ℝ)
  have cube : (Real.sqrt 2)^3=2*Real.sqrt 2 := by
    calc
      _ = (Real.sqrt 2)^2*Real.sqrt 2 := by ring
      _ = _ := by rw [sq]
  have pc : pellRoot^3=5*pellRoot+2 := by
    calc
      _ = pellRoot*pellRoot^2 := by ring
      _ = pellRoot*(2*pellRoot+1) := by rw [pellRoot_square]
      _ = 2*pellRoot^2+pellRoot := by ring
      _ = _ := by rw [pellRoot_square]; ring
  rw [cube, pc]
  unfold pellRoot
  constructor <;> nlinarith

theorem nilPathMass_cube {t : Tree} (ht : RankWAVL t) :
    (nilPathMass t)^3≤(size t+1:ℝ)^2*(4:ℝ)^level t := by
  induction ht with
  | nil => norm_num [nilPathMass, size, level]
  | @node key rank l r hl hr el er leaf il ir =>
      have nl : 0<(size l+1:ℝ) := by positivity
      have nr : 0<(size r+1:ℝ) := by positivity
      have wl := nilPathMass_nonneg l
      have wr := nilPathMass_nonneg r
      have join (a b : ℝ) (ap : 0≤a) (bp : 0≤b) :
          (a*nilPathMass l+b*nilPathMass r)^3≤
            (a^3*(4:ℝ)^level l+b^3*(4:ℝ)^level r)*
              ((size l+1:ℝ)+(size r+1:ℝ))^2 := by
        apply real_scaled_holder_cube (mul_nonneg ap wl) (mul_nonneg bp wr) nl nr
        · have h := mul_le_mul_of_nonneg_left il (pow_nonneg ap 3)
          nlinarith [h]
        · have h := mul_le_mul_of_nonneg_left ir (pow_nonneg bp 3)
          nlinarith [h]
      have slots : (size (.node key rank l r)+1:ℝ) =
          (size l+1:ℝ)+(size r+1:ℝ) := by simp only [size, Nat.cast_add, Nat.cast_one]; ring
      rw [slots]
      change _ ≤ ((size l+1:ℝ)+(size r+1:ℝ))^2*(4:ℝ)^(rank+1)
      by_cases h22 : is22 (.node key rank l r)
      · have lc : level l+2=rank+1 := h22.1
        have rc : level r=level l := by have hh := h22.2; omega
        have j := join pellRoot 1 pellRoot_pos.le (by norm_num)
        have cap := mass_weight_caps.2
        have pw : (4:ℝ)^(rank+1)=16*(4:ℝ)^level l := by rw [←lc,pow_add]; norm_num; ring
        simp only [nilPathMass,ite_eq_left h22]
        rw [rc] at j
        rw [pw]
        have pp : 0≤(4:ℝ)^level l := by positivity
        have ss : 0≤((size l+1:ℝ)+(size r+1:ℝ))^2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap pp) ss]
      · by_cases h11 : level l=rank ∧ level r=rank
        · have j := join (Real.sqrt 2) 1 (Real.sqrt_nonneg _) (by norm_num)
          have cap := mass_weight_caps.1
          simp only [nilPathMass,ite_eq_right h22,ite_eq_left h11]
          rw [h11.1,h11.2] at j
          rw [pow_succ (4:ℝ)]
          have pp : 0≤(4:ℝ)^rank := by positivity
          have ss : 0≤((size l+1:ℝ)+(size r+1:ℝ))^2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap pp) ss]
        · have j := join 1 1 (by norm_num) (by norm_num)
          have ll : level l≤rank := by unfold edge at el; omega
          have rr : level r≤rank := by unfold edge at er; omega
          have lp : (4:ℝ)^level l≤(4:ℝ)^rank := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<4) ll
          have rp : (4:ℝ)^level r≤(4:ℝ)^rank := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<4) rr
          simp only [nilPathMass,ite_eq_right h22,ite_eq_right h11,one_mul]
          simp only [one_pow,one_mul] at j
          rw [pow_succ (4:ℝ)]
          have pp : 0≤(4:ℝ)^rank := by positivity
          have ss : 0≤((size l+1:ℝ)+(size r+1:ℝ))^2 := sq_nonneg _
          have mul := mul_le_mul_of_nonneg_right (add_le_add lp rp) ss
          nlinarith

theorem rankWAVL_odd_slots (j : Nat) {t : Tree} (ht : RankWAVL t)
    (hh : 2*j+1≤level t) : 2^(j+1)≤size t+1 := by
  induction j generalizing t with
  | zero =>
      cases ht with
      | nil => simp [level] at hh
      | node hl hr el er guard => simp only [size]; norm_num
  | succ j ih =>
      cases ht with
      | nil => simp [level] at hh
      | @node key rank l r hl hr el er guard =>
          have lc : 2*j+1≤level l := by unfold edge at el; simp only [level] at hh; omega
          have rc : 2*j+1≤level r := by unfold edge at er; simp only [level] at hh; omega
          have a := ih hl lc
          have b := ih hr rc
          simp only [size, pow_succ]
          omega

theorem rankWAVL_ceil_slots {t : Tree} (ht : RankWAVL t) :
    2^((level t+1)/2)≤size t+1 := by
  let j := level t/2
  have rem := Nat.mod_lt (level t) (by decide : 0<2)
  have eq := Nat.mod_add_div (level t) 2
  by_cases odd : level t%2=1
  · have h : 2*j+1≤level t := by dsimp [j]; omega
    have a := rankWAVL_odd_slots j ht h
    have ix : (level t+1)/2=j+1 := by dsimp [j]; omega
    rw [ix]; exact a
  · have ix : (level t+1)/2=j := by dsimp [j]; omega
    rw [ix]
    exact rankWAVL_root_pow_size_bound ht

theorem rankWAVL_level_slots_square {t : Tree} (ht : RankWAVL t) :
    2^level t≤(size t+1)^2 := by
  have a := rankWAVL_ceil_slots ht
  have h : level t≤((level t+1)/2)*2 := by omega
  have p := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.pow_mul] at p
  exact p.trans (Nat.pow_le_pow_left a 2)

theorem nilPathMass_fork_bound {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) : nilPathMass l≤(size l+1:ℝ)*(size r+1:ℝ) := by
  let j := (level l+1)/2
  have a : 2^j≤size l+1 := rankWAVL_ceil_slots hl
  have b : 2^j≤size r+1 := by simpa only [j,he] using rankWAVL_ceil_slots hr
  have hp : (4:Nat)^level l≤(2^j)^4 := by
    calc
      (4:Nat)^level l = 2^(2*level l) := by rw [Nat.pow_mul]
      _ ≤ 2^(j*4) := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [j]; omega)
      _ = (2^j)^4 := by rw [Nat.pow_mul]
  have mul := Nat.mul_le_mul a (Nat.pow_le_pow_left b 3)
  have bound : (4:Nat)^level l≤(size l+1)*(size r+1)^3 := by
    calc
      _ ≤ (2^j)^4 := hp
      _ = 2^j*(2^j)^3 := by ring
      _ ≤ _ := mul
  have br : (4:ℝ)^level l≤(size l+1:ℝ)*(size r+1:ℝ)^3 := by exact_mod_cast bound
  have cube := nilPathMass_cube hl
  have product := mul_le_mul_of_nonneg_left br (sq_nonneg (size l+1:ℝ))
  have total : (nilPathMass l)^3≤((size l+1:ℝ)*(size r+1:ℝ))^3 := by
    nlinarith [cube,product]
  exact le_of_pow_le_pow_left₀ (by decide : 3≠0) (by positivity) total

theorem restore_nil_parts_fork_bound {l r : Tree} (hl : RankWAVL l) (hr : RankWAVL r)
    (he : level l=level r) : (targetLabelParts l 1 0).2≤(size l+1)*(size r+1) := by
  have h := (restore_nil_parts_le_mass l).trans (nilPathMass_fork_bound hl hr he)
  exact_mod_cast h

/-- These are the two disjoint STATIC label groups of the original recipe.
No statement about arbitrary equal-length witnesses' per-key histories is used. -/
def nilRestoreLabels : Tree → Nat
  | .nil => 0
  | .node key rank l r => nilRestoreLabels l+nilRestoreLabels r+
      if is22 (.node key rank l r) then (targetLabelParts l 1 0).2 else 0

def originalRestoreLabels : Tree → Nat
  | .nil => 0
  | .node key rank l r => originalRestoreLabels l+originalRestoreLabels r+
      if is22 (.node key rank l r) then (targetLabelParts l 1 0).1 else 0

theorem restore_labels_partition (t : Tree) :
    restoreDeletionLabels t=originalRestoreLabels t+nilRestoreLabels t := by
  induction t with
  | nil => rfl
  | node key rank l r il ir =>
      rw [restore_labels_target_partition]
      simp only [originalRestoreLabels,nilRestoreLabels,il,ir]
      split <;> omega

theorem nilRestoreLabels_capacity {t : Tree} (ht : RankWAVL t) :
    nilRestoreLabels t≤restoreForkCapacity t := by
  induction ht with
  | nil => exact Nat.le_refl _
  | @node key rank l r hl hr el er guard il ir =>
      by_cases h22 : is22 (.node key rank l r)
      · have eq : level l=level r := by have a := h22.1; have b := h22.2; omega
        have charge := restore_nil_parts_fork_bound hl hr eq
        simp only [nilRestoreLabels,restoreForkCapacity,ite_eq_left h22]
        omega
      · simp only [nilRestoreLabels,restoreForkCapacity,ite_eq_right h22]
        omega

theorem nilRestoreLabels_quadratic {t : Tree} (ht : RankWAVL t) :
    2*nilRestoreLabels t≤size t*(size t+1) := by
  have a := nilRestoreLabels_capacity ht
  have b := restoreForkCapacity_bound t
  omega

theorem recipeLength_original_remainder {t : Tree} (ht : RankWAVL t) :
    recipeLength t=size t+2*originalRestoreLabels t+2*nilRestoreLabels t ∧
      recipeLength t≤size t^2+2*size t+2*originalRestoreLabels t := by
  rw [recipeLength_deletion_labels ht, restore_labels_partition]
  have b := nilRestoreLabels_quadratic ht
  constructor
  · omega
  · nlinarith

theorem LeftLiftConstruction.original_remainder {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target) :
    ops.length=size target+2*originalRestoreLabels target+2*nilRestoreLabels target ∧
      ops.length≤size target^2+2*size target+2*originalRestoreLabels target := by
  rw [hc.exact_length]
  exact recipeLength_original_remainder ht

end
end WAVLTree
