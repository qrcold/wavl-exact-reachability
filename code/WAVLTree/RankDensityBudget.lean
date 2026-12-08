import WAVLTree.CriticalFullPadding

namespace WAVLTree
noncomputable section

/-- Weights of genuine original (1,1) nodes and mixed nodes, respectively.
No auxiliary predecessor positions are introduced here. -/
def rankDensityCharges : Tree → ℝ×ℝ
  | .nil => (0,0)
  | .node key rank l r =>
    let a := rankDensityCharges l
    let b := rankDensityCharges r
    if level l=rank ∧ level r=rank then
      (a.1+b.1+(Real.sqrt 2)^(rank+1),a.2+b.2)
    else if is22 (.node key rank l r) then
      (a.1+b.1,a.2+b.2)
    else (a.1+b.1,a.2+b.2+(Real.sqrt 2)^(rank+1))

theorem rankDensityCharges_nonnegative (t : Tree) :
    0≤(rankDensityCharges t).1 ∧ 0≤(rankDensityCharges t).2 := by
  induction t with
  | nil => simp [rankDensityCharges]
  | node key rank l r il ir =>
    rcases il with ⟨il1,il2⟩
    rcases ir with ⟨ir1,ir2⟩
    simp only [rankDensityCharges]
    split
    · constructor <;> positivity
    · split <;> constructor <;> positivity

/-- Exact simultaneous rank budget of the ORIGINAL target. Every (1,1)
node that can increment the replay parameter is charged to this budget. -/
theorem rankDensityCharges_exact {t : Tree} (ht : RankWAVL t) :
    (size t+1:ℝ)=(Real.sqrt 2)^level t+
      (Real.sqrt 2-1)*(rankDensityCharges t).1+
      ((Real.sqrt 2-1)/2)*(rankDensityCharges t).2 := by
  have q2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  induction ht with
  | nil => simp [size,level,rankDensityCharges]
  | @node key rank l r hl hr el er guard il ir =>
    have slots : (size (.node key rank l r)+1:ℝ)=(size l+1:ℝ)+(size r+1:ℝ) := by
      simp only [size,Nat.cast_add,Nat.cast_one]
      ring
    rw [slots,il,ir]
    rw [show level (.node key rank l r)=rank+1 from rfl]
    simp only [rankDensityCharges]
    by_cases h11 : level l=rank ∧ level r=rank
    · simp only [ite_eq_left h11]
      rw [h11.1,h11.2,pow_succ]
      have e := congrArg (fun z : ℝ => (Real.sqrt 2)^rank*z) q2
      nlinarith only [e]
    · simp only [ite_eq_right h11]
      by_cases h22 : is22 (.node key rank l r)
      · simp only [ite_eq_left h22]
        have rankEq : rank+1=level l+2 := by have h := h22.1; omega
        have rightEq : level r=level l := by have h := h22.2; have h' := h22.1; omega
        rw [rankEq,rightEq,pow_add,q2]
        ring
      · simp only [ite_eq_right h22]
        rcases el with el | el <;> rcases er with er | er
        · exact False.elim (h11 ⟨by omega,by omega⟩)
        · have le : level l=level r+1 := by omega
          have pe : rank+1=level r+2 := by omega
          rw [le,pe,pow_succ,pow_add,q2]
          have e := congrArg (fun z : ℝ => (Real.sqrt 2)^level r*z) q2
          nlinarith only [e]
        · have re : level r=level l+1 := by omega
          have pe : rank+1=level l+2 := by omega
          rw [re,pe,pow_succ,pow_add,q2]
          have e := congrArg (fun z : ℝ => (Real.sqrt 2)^level l*z) q2
          nlinarith only [e]
        · exact False.elim (h22 ⟨el,er⟩)

theorem rankDensityCharges_replay_budget {t : Tree} (ht : RankWAVL t) :
    (Real.sqrt 2-1)*(rankDensityCharges t).1≤
      (size t+1:ℝ)-(Real.sqrt 2)^level t := by
  have identity := rankDensityCharges_exact ht
  have positive := rankDensityCharges_nonnegative t
  have second := positive.2
  have q : 1≤Real.sqrt (2:ℝ) := by norm_num
  have nonnegative : 0≤((Real.sqrt 2-1)/2)*(rankDensityCharges t).2 := by positivity
  linarith

end
end WAVLTree
