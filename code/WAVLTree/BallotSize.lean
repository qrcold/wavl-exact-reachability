import WAVLTree.BallotTargets

namespace WAVLTree
noncomputable section

def ballotWeight : ℝ := (8:ℝ)^(1/9:ℝ)
def ballotGrowth : ℝ := 9*ballotWeight/8

theorem ballotWeight_pos : 0<ballotWeight := Real.rpow_pos_of_pos (by norm_num) _

theorem ballotWeight_ninth : ballotWeight^9=8 := by
  rw [ballotWeight,←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤8)]
  norm_num

theorem ballotWeight_one_le : 1≤ballotWeight := by
  apply le_of_pow_le_pow_left₀ (by decide : 9≠0) ballotWeight_pos.le
  norm_num [ballotWeight_ninth]

theorem ballotGrowth_split : ballotGrowth=ballotWeight+ballotWeight^(-8:ℤ) := by
  have nz := ne_of_gt ballotWeight_pos
  have pow9 := ballotWeight_ninth
  simp only [ballotGrowth,zpow_neg,zpow_natCast]
  have eq : ballotWeight^8*ballotWeight=8 := by simpa [pow_succ,mul_comm] using pow9
  field_simp
  nlinarith [eq]

theorem ballotGrowth_eighteenth : ballotGrowth^18=(3:ℝ)^36/(2:ℝ)^48 := by
  have t18 : ballotWeight^18=64 := by
    rw [show 18=9*2 by decide,pow_mul,ballotWeight_ninth]
    norm_num
  rw [ballotGrowth,div_pow,mul_pow,t18]
  norm_num

theorem ballotGrowth_ge_sqrt : Real.sqrt 2≤ballotGrowth := by
  have pos : 0≤ballotGrowth := by have := ballotWeight_pos; unfold ballotGrowth; positivity
  have sq18 : (Real.sqrt 2)^18=(2:ℝ)^9 := by
    rw [show 18=2*9 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
  have h : (Real.sqrt 2)^18≤ballotGrowth^18 := by
    rw [sq18,ballotGrowth_eighteenth]
    norm_num
  exact le_of_pow_le_pow_left₀ (by decide : 18≠0) pos h

theorem ballotFill_size_bound (h : Nat) (lo hi : Option Rat) :
    (size (ballotFill h lo hi)+1:ℝ)≤2*(Real.sqrt 2)^h := by
  induction h using Nat.strong_induction_on generalizing lo hi with
  | h h ih =>
      cases h with
      | zero => norm_num [ballotFill,size]
      | succ h => cases h with
        | zero =>
            have one : 1≤Real.sqrt 2 := by
              have := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
              have := Real.sqrt_nonneg (2:ℝ)
              nlinarith
            norm_num [ballotFill,size]
        | succ h => cases h with
          | zero => norm_num [ballotFill,size,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
          | succ h =>
              have a := ih (h+1) (by omega) lo (some (freshAux lo hi))
              have b := ih (h+1) (by omega) (some (freshAux lo hi)) hi
              have p : (Real.sqrt 2)^(h+3)=2*(Real.sqrt 2)^(h+1) := by
                rw [show h+3=(h+1)+2 by omega,pow_add,Real.sq_sqrt (by norm_num)]
                ring
              simp only [ballotFill,size,Nat.cast_add,Nat.cast_one]
              rw [p]
              linarith

theorem ballot_balance_weights (b : Nat) (hb : 8≤b) :
    ballotWeight^(b+1)+ballotWeight^(b-8)=ballotGrowth*ballotWeight^b := by
  have e : b=(b-8)+8 := by omega
  have e9 : ballotWeight^8*ballotWeight=8 := by
    simpa only [pow_succ] using ballotWeight_ninth
  rw [e,pow_succ,pow_add]
  simp only [Nat.add_sub_cancel]
  unfold ballotGrowth
  have eB := congrArg (fun x : ℝ => ballotWeight^(b-8)*x) e9
  nlinarith [e9,eB]

/-- This counts all early filler branches as well as the final frontier.
The budget is the ORIGINAL TARGET size, not its expanded AVL base. -/
theorem ballotTarget_size_bound (h d b : Nat) (hd : d≤h) (lo hi : Option Rat) :
    (size (ballotTarget h d b lo hi)+1:ℝ)≤
      2*(d+1:ℝ)*(Real.sqrt 2)^(h-d)*ballotGrowth^d*ballotWeight^b := by
  have t1 := ballotWeight_one_le
  have tp := ballotWeight_pos
  have sg : 1≤Real.sqrt 2 := by norm_num
  have cg := ballotGrowth_ge_sqrt
  have c1 : 1≤ballotGrowth := sg.trans cg
  have cp : 0<ballotGrowth := lt_of_lt_of_le (by norm_num) c1
  have tc : ballotWeight≤ballotGrowth := by unfold ballotGrowth; linarith
  induction d generalizing h b lo hi with
  | zero =>
      have a := ballotFill_size_bound h lo hi
      have w : 1≤ballotWeight^b := one_le_pow₀ t1
      have aw := mul_le_mul_of_nonneg_left w (by positivity : 0≤2*(Real.sqrt 2)^h)
      have both : (size (ballotFill h lo hi)+1:ℝ)≤2*(Real.sqrt 2)^h*ballotWeight^b := by
        nlinarith
      simpa only [ballotTarget,Nat.cast_zero,zero_add,pow_zero,mul_one,Nat.sub_zero] using both
  | succ d ih =>
      cases h with
      | zero => omega
      | succ h =>
          have dh : d≤h := by omega
          let key := freshAux lo hi
          let v : ℝ := (Real.sqrt 2)^(h-d)*ballotGrowth^d
          have vp : 0≤v := by dsimp [v]; positivity
          have left : (size (ballotTarget h d (b+1) lo (some key))+1:ℝ)≤
            2*(d+1:ℝ)*v*ballotWeight^(b+1) := by
            convert ih h (b+1) dh lo (some key) using 1 <;> dsimp [v] <;> ring
          have form : 2*(d+1+1:ℝ)*(Real.sqrt 2)^(h+1-(d+1))*
              ballotGrowth^(d+1)*ballotWeight^b =
              2*(d+2:ℝ)*v*ballotGrowth*ballotWeight^b := by
            rw [Nat.succ_sub_succ_eq_sub,pow_succ]
            dsimp [v]; ring
          simp only [ballotTarget,size,Nat.cast_add,Nat.cast_one]
          rw [form]
          by_cases hb : 8≤b
          · rw [ite_eq_left hb]
            have right : (size (ballotTarget h d (b-8) (some key) hi)+1:ℝ)≤
              2*(d+1:ℝ)*v*ballotWeight^(b-8) := by
              convert ih h (b-8) dh (some key) hi using 1 <;> dsimp [v] <;> ring
            have eq := ballot_balance_weights b hb
            have both := add_le_add left right
            rw [←mul_add,eq] at both
            dsimp only [key] at both
            have positive : 0≤v*ballotGrowth*ballotWeight^b := by positivity
            nlinarith

          · rw [ite_eq_right hb]
            have right := ballotFill_size_bound h (some key) hi
            have pow : (Real.sqrt 2)^d≤ballotGrowth^d := pow_le_pow_left₀ (by positivity) cg d
            have er : (Real.sqrt 2)^h=(Real.sqrt 2)^(h-d)*(Real.sqrt 2)^d := by
              rw [←pow_add,Nat.sub_add_cancel dh]
            have vr : (Real.sqrt 2)^h≤v := by
              rw [er]; exact mul_le_mul_of_nonneg_left pow (by positivity)
            have weight : 1≤ballotGrowth*ballotWeight^b := by
              exact one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ t1)
            have low : (size (ballotFill h (some key) hi)+1:ℝ)≤
                2*v*ballotGrowth*ballotWeight^b := by
              have a : 2*(Real.sqrt 2)^h≤2*v := by linarith
              have w := mul_le_mul_of_nonneg_left weight (by positivity : 0≤2*v)
              exact right.trans (a.trans (by simpa only [mul_assoc,mul_one] using w))
            have lp : ballotWeight^(b+1)≤ballotGrowth*ballotWeight^b := by
              rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left tc (by positivity : 0≤ballotWeight^b)]
            have lk := mul_le_mul_of_nonneg_left lp (by positivity : 0≤2*(d+1:ℝ)*v)
            dsimp only [key] at left low
            nlinarith


def ballotSizeBase : ℝ := (3:ℝ)^54/(2:ℝ)^68
def ballotLabelBase : ℝ := (3:ℝ)^78/(2:ℝ)^88

theorem ballotSizeBase_factor : (Real.sqrt 2)^8*ballotGrowth^27=ballotSizeBase := by
  have t27 : ballotWeight^27=512 := by
    rw [show 27=9*3 by decide,pow_mul,ballotWeight_ninth]
    norm_num
  have s8 : (Real.sqrt 2)^8=16 := by
    rw [show 8=2*4 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [s8,ballotGrowth,div_pow,mul_pow,t27,ballotSizeBase]
  norm_num

theorem ballotCore_size_bound (k : Nat) (lo hi : Option Rat) :
    (size (ballotTarget (35*k) (27*k) 0 lo hi)+1:ℝ)≤2*(27*k+1:ℝ)*ballotSizeBase^k := by
  have h := ballotTarget_size_bound (35*k) (27*k) 0 (by omega) lo hi
  rw [show 35*k-27*k=8*k by omega,pow_zero,mul_one] at h
  have eq : (Real.sqrt 2)^(8*k)*ballotGrowth^(27*k)=ballotSizeBase^k := by
    rw [pow_mul,pow_mul,←mul_pow,ballotSizeBase_factor]
  convert h using 1
  push_cast
  rw [←eq]
  ring

theorem ballotStress_size_bound (k : Nat) :
    (size (ballotStress k)+1:ℝ)≤(54*k+4:ℝ)*ballotSizeBase^k := by
  have l := ballotCore_size_bound k none (some (freshAux none none))
  have r := ballotFill_size_bound (35*k) (some (freshAux none none)) none
  have lp := ballotTarget_size_bound (35*k) (27*k) 0 (by omega) none (some (freshAux none none))
  have sg : 1≤Real.sqrt 2 := by norm_num
  have cp := ballotGrowth_ge_sqrt
  have cut : (Real.sqrt 2)^(35*k)≤ballotSizeBase^k := by
    have pp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤Real.sqrt 2) cp (27*k)
    have mul := mul_le_mul_of_nonneg_left pp (by positivity : 0≤(Real.sqrt 2)^(8*k))
    rw [←pow_add,show 8*k+27*k=35*k by omega] at mul
    have rhs : (Real.sqrt 2)^(8*k)*ballotGrowth^(27*k)=ballotSizeBase^k := by
      rw [pow_mul,pow_mul,←mul_pow,ballotSizeBase_factor]
    rw [rhs] at mul
    exact mul
  simp only [ballotStress,size,Nat.cast_add,Nat.cast_one]
  push_cast at l
  nlinarith

theorem ballot_bases_separated : ballotSizeBase^2<ballotLabelBase := by
  norm_num [ballotSizeBase,ballotLabelBase]

end
end WAVLTree
