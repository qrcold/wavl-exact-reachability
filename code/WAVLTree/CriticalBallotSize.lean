import WAVLTree.CriticalBallotTarget

namespace WAVLTree
noncomputable section

def criticalCreditLog : ℝ := Real.log ((1-criticalTheta)/criticalTheta)
def criticalCreditWeight (b : ℝ) : ℝ := Real.exp (b*criticalCreditLog)

theorem criticalCreditLog_pos : 0<criticalCreditLog := by
  have ht := criticalTheta_bounds
  unfold criticalCreditLog
  apply Real.log_pos
  apply (one_lt_div (by linarith : 0<criticalTheta)).mpr
  linarith

theorem criticalCreditWeight_one_le {b : ℝ} (hb : 0≤b) : 1≤criticalCreditWeight b := by
  exact Real.one_le_exp_iff.mpr (mul_nonneg hb criticalCreditLog_pos.le)

theorem criticalCredit_left :
    Real.exp (criticalTheta*criticalCreditLog)=Real.sqrt 2*(1-criticalTheta) := by
  have ht := criticalTheta_bounds
  have tp : 0<criticalTheta := by linarith
  have op : 0<1-criticalTheta := by linarith
  have eq : criticalTheta*criticalCreditLog=Real.log (Real.sqrt 2)+Real.log (1-criticalTheta) := by
    rw [criticalCreditLog,Real.log_div op.ne' tp.ne',Real.log_sqrt (by norm_num)]
    nlinarith [criticalEntropy_log_balance]
  rw [eq,Real.exp_add,Real.exp_log (by positivity),Real.exp_log op]

theorem criticalCredit_right :
    Real.exp ((criticalTheta-1)*criticalCreditLog)=Real.sqrt 2*criticalTheta := by
  have ht := criticalTheta_bounds
  have tp : 0<criticalTheta := by linarith
  have op : 0<1-criticalTheta := by linarith
  have eq : (criticalTheta-1)*criticalCreditLog=Real.log (Real.sqrt 2)+Real.log criticalTheta := by
    rw [criticalCreditLog,Real.log_div op.ne' tp.ne',Real.log_sqrt (by norm_num)]
    nlinarith [criticalEntropy_log_balance]
  rw [eq,Real.exp_add,Real.exp_log (by positivity),Real.exp_log tp]

theorem criticalCredit_split (b : ℝ) :
    criticalCreditWeight (b+criticalTheta)+criticalCreditWeight (b-(1-criticalTheta))=
      Real.sqrt 2*criticalCreditWeight b := by
  have left : (b+criticalTheta)*criticalCreditLog=b*criticalCreditLog+criticalTheta*criticalCreditLog := by ring
  have right : (b-(1-criticalTheta))*criticalCreditLog=b*criticalCreditLog+(criticalTheta-1)*criticalCreditLog := by ring
  unfold criticalCreditWeight
  rw [left,right,Real.exp_add,Real.exp_add,criticalCredit_left,criticalCredit_right]
  ring

/-- The target budget includes every stopped branch, not just the final frontier. -/
theorem criticalBallotTarget_size (h d : Nat) (b : ℝ) (hd : d≤h) (hb : 0≤b)
    (lo hi : Option Rat) :
    (size (criticalBallotTarget h d b lo hi)+1:ℝ)≤
      2*(d+1:ℝ)*(Real.sqrt 2)^h*criticalCreditWeight b := by
  have sp : 0<Real.sqrt 2 := by positivity
  have wp (b : ℝ) : 0<criticalCreditWeight b := Real.exp_pos _
  have th := criticalTheta_bounds
  induction d generalizing h b lo hi with
  | zero =>
      have fill := ballotFill_size_bound h lo hi
      have mul := mul_le_mul_of_nonneg_left (criticalCreditWeight_one_le hb)
        (by positivity : 0≤2*(Real.sqrt 2)^h)
      have bound := fill.trans (by simpa only [mul_one] using mul)
      simpa only [criticalBallotTarget,Nat.cast_zero,zero_add,mul_one] using bound
  | succ d ih =>
      cases h with
      | zero => omega
      | succ h =>
          have dh : d≤h := by omega
          let key := freshAux lo hi
          have left := ih h (b+criticalTheta) dh (by linarith) lo (some key)
          have split := criticalCredit_split b
          have lower := criticalCreditWeight_one_le hb
          have leftWeight : criticalCreditWeight (b+criticalTheta)≤Real.sqrt 2*criticalCreditWeight b := by
            have := wp (b-(1-criticalTheta)); linarith
          simp only [criticalBallotTarget,size,Nat.cast_add,Nat.cast_one]
          rw [pow_succ (Real.sqrt 2) h]
          by_cases affordable : 1-criticalTheta≤b
          · rw [ite_eq_left affordable]
            have right := ih h (b-(1-criticalTheta)) dh (by linarith) (some key) hi
            have both := add_le_add left right
            rw [←mul_add,split] at both
            dsimp only [key] at both
            have positive : 0≤(Real.sqrt 2)^h*Real.sqrt 2*criticalCreditWeight b := by positivity
            nlinarith
          · rw [ite_eq_right affordable]
            have right := ballotFill_size_bound h (some key) hi
            have lp := mul_le_mul_of_nonneg_left leftWeight
              (by positivity : 0≤2*(d+1:ℝ)*(Real.sqrt 2)^h)
            have low : 2*(Real.sqrt 2)^h≤2*(Real.sqrt 2)^h*Real.sqrt 2*criticalCreditWeight b := by
              have sg : 1≤Real.sqrt 2 := by norm_num
              have prod := one_le_mul_of_one_le_of_one_le sg lower
              nlinarith [mul_le_mul_of_nonneg_left prod (by positivity : 0≤2*(Real.sqrt 2)^h)]
            dsimp only [key] at left right
            push_cast at left lp
            nlinarith

theorem criticalBallotStress_size (d : Nat) :
    (size (criticalBallotStress d)+1:ℝ)≤
      (2*d+4:ℝ)*(Real.sqrt 2)^(criticalBallotLevel d) := by
  have left := criticalBallotTarget_size (criticalBallotLevel d) d 0
    (by unfold criticalBallotLevel; omega) (by norm_num) none (some (freshAux none none))
  have right := ballotFill_size_bound (criticalBallotLevel d) (some (freshAux none none)) none
  simp only [criticalCreditWeight,zero_mul,Real.exp_zero,mul_one] at left
  simp only [criticalBallotStress,size,Nat.cast_add,Nat.cast_one]
  push_cast at left
  nlinarith

end
end WAVLTree
