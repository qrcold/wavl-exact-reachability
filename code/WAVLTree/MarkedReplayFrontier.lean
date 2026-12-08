import WAVLTree.MarkedReplaySurvival

namespace WAVLTree
noncomputable section

/-- The actual subtree and credit at a cut of n genuine 11 transitions.
Strict branches keep the same remaining clock and their fixed mark. -/
def markedReplayFrontier : Tree→Nat→ℝ→(Tree→ℝ→ℝ)→ℝ
  | t,0,b,f => f t b
  | .nil,_+1,_,_ => 0
  | .node key rank l r,d+1,b,f =>
    let e := actualReplayEdges key rank l r
    let q := markedReplayWeights key rank l r
    let next := markedReplayNext rank l r d
    q.1*markedReplayFrontier l next (b+e.1.credit) f+
    q.2*markedReplayFrontier r next (b+e.2.credit) f

theorem markedReplayFrontier_add (t : Tree) (n : Nat) (b : ℝ) (f g : Tree→ℝ→ℝ) :
    markedReplayFrontier t n b (fun u x => f u x+g u x)=
      markedReplayFrontier t n b f+markedReplayFrontier t n b g := by
  induction t generalizing n b with
  | nil => cases n <;> simp [markedReplayFrontier]
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      simp only [markedReplayFrontier]
      rw [il,ir]
      ring

theorem markedReplayFrontier_smul (t : Tree) (n : Nat) (b c : ℝ) (f : Tree→ℝ→ℝ) :
    markedReplayFrontier t n b (fun u x => c*f u x)=c*markedReplayFrontier t n b f := by
  induction t generalizing n b with
  | nil => cases n <;> simp [markedReplayFrontier]
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      simp only [markedReplayFrontier]
      rw [il,ir]
      ring

theorem markedReplayFrontier_monotone (t : Tree) (n : Nat) (b : ℝ) (f g : Tree→ℝ→ℝ)
    (bound : ∀ u x,f u x≤g u x) : markedReplayFrontier t n b f≤markedReplayFrontier t n b g := by
  induction t generalizing n b with
  | nil => cases n with
    | zero => exact bound .nil b
    | succ d => rfl
  | node key rank l r il ir =>
    cases n with
    | zero => exact bound _ b
    | succ d =>
      rw [markedReplayFrontier,markedReplayFrontier]
      have positive := markedReplayWeights_positive key rank l r
      exact add_le_add (mul_le_mul_of_nonneg_left (il _ _) positive.1.le)
        (mul_le_mul_of_nonneg_left (ir _ _) positive.2.le)

theorem markedReplayFrontier_mass (t : Tree) (n : Nat) (b : ℝ) :
    markedReplayFrontier t n b (fun _ _ => 1)=markedReplaySurvival t n := by
  induction t generalizing n b with
  | nil => cases n <;> rfl
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d => simp only [markedReplayFrontier,markedReplaySurvival,il,ir]

theorem markedReplayFrontier_constant (t : Tree) (n : Nat) (b c : ℝ) :
    markedReplayFrontier t n b (fun _ _ => c)=c*markedReplaySurvival t n := by
  have scaled := markedReplayFrontier_smul t n b c (fun _ _ => 1)
  simpa only [mul_one,markedReplayFrontier_mass] using scaled

/-- A finite upper barrier above every possible original position makes
the fixed-clock frontier a nonnegative part of the complete stopped fold. -/
theorem markedReplayFrontier_le_expectation (t : Tree) (n : Nat) (b R : ℝ) (f : ℝ→ℝ)
    (positive : ∀ x,0≤f x) (room : b+(size t:ℝ)<R) :
    markedReplayFrontier t n b (fun _ x => f x)≤markedReplayExpectation t n b R f := by
  induction t generalizing n b with
  | nil => cases n with
    | zero => rfl
    | succ d => exact positive b
  | node key rank l r il ir =>
    cases n with
    | zero => rfl
    | succ d =>
      let e := actualReplayEdges key rank l r
      let q := markedReplayWeights key rank l r
      let next := markedReplayNext rank l r d
      have qp := markedReplayWeights_positive key rank l r
      have inside : b<R := by
        have s : 0≤(size (.node key rank l r):ℝ) := by positivity
        linarith only [room,s]
      have leftSize : (size l:ℝ)+1≤(size (.node key rank l r):ℝ) := by
        simp only [size,Nat.cast_add,Nat.cast_one]
        have nonnegative : 0≤(size r:ℝ) := by positivity
        linarith only [nonnegative]
      have rightSize : (size r:ℝ)+1≤(size (.node key rank l r):ℝ) := by
        simp only [size,Nat.cast_add,Nat.cast_one]
        have nonnegative : 0≤(size l:ℝ) := by positivity
        linarith only [nonnegative]
      have theta : criticalTheta≤1 := by linarith [criticalTheta_bounds.2]
      have leftRoom : b+e.1.credit+(size l:ℝ)<R := by linarith [e.1.credit_le_theta]
      have rightRoom : b+e.2.credit+(size r:ℝ)<R := by linarith [e.2.credit_le_theta]
      have left := mul_le_mul_of_nonneg_left (il next (b+e.1.credit) leftRoom) qp.1.le
      have right := mul_le_mul_of_nonneg_left (ir next (b+e.2.credit) rightRoom) qp.2.le
      have gap : 0≤1-q.1-q.2 := by
        have sum:=markedReplayWeights_sum key rank l r
        change q.1+q.2≤1 at sum
        linarith only [sum]
      have killed := mul_nonneg gap (positive (max b 0))
      rw [markedReplayFrontier,markedReplayExpectation,ite_eq_right (not_le.mpr inside)]
      nlinarith only [left,right,killed]

theorem markedReplayFrontier_positive_root {t : Tree} (ht : RankWAVL t) (n : Nat) :
    markedReplayFrontier t n 0 (fun _ x => max x 0)≤markedReplayPositiveBudget*Real.sqrt (rankSlotDensity t) := by
  have compare := markedReplayFrontier_le_expectation t n 0 ((size t:ℝ)+1) (fun x => max x 0)
    (fun x => le_max_right x 0) (by linarith)
  exact compare.trans (markedReplay_positive_root ht n _)

def markedReplayRelativeBudget : ℝ := markedReplayPositiveBudget+2*markedReplaySurvivalBudget

/-- At a fixed real cut, the starting credit of the second block and its
survival mass share one budget. A growing barrier costs no extra log factor. -/
theorem markedReplayFrontier_relative_root {t : Tree} (ht : RankWAVL t) (d : Nat) (dp : 0<d)
    (A : ℝ) (Ap : 0≤A) (small : A≤Real.sqrt (d:ℝ)) :
    markedReplayFrontier t d 0 (fun _ x => max x 0+A+1)≤
      markedReplayRelativeBudget*Real.sqrt (rankSlotDensity t) := by
  have equality : markedReplayFrontier t d 0 (fun _ x => max x 0+A+1)=
      markedReplayFrontier t d 0 (fun _ x => max x 0)+(A+1)*markedReplaySurvival t d := by
    have sum := markedReplayFrontier_add t d 0 (fun _ x => max x 0) (fun _ _ => A+1)
    simpa only [add_assoc,markedReplayFrontier_constant] using sum
  rw [equality]
  have positive := markedReplayFrontier_positive_root ht d
  have survival := markedReplaySurvival_sqrt ht d dp
  have root : 0<Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast dp)
  have rootOne : 1≤Real.sqrt (d:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ)≤d by exact_mod_cast dp)
  have barrier : A+1≤2*Real.sqrt (d:ℝ) := by linarith only [small,rootOne]
  have first := mul_le_mul_of_nonneg_right barrier (markedReplaySurvival_bounds t d).1
  have second := mul_le_mul_of_nonneg_left survival (by norm_num : (0:ℝ)≤2)
  unfold markedReplayRelativeBudget
  nlinarith only [positive,first,second]

end
end WAVLTree
