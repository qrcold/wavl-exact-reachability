import WAVLTree.CriticalPowerLower
import WAVLTree.BiasedLengthLower

namespace WAVLTree
noncomputable section
open Filter Topology

theorem criticalEndpoint_succ (d : Nat) :
    criticalEndpoint d≤criticalEndpoint (d+1) ∧ criticalEndpoint (d+1)≤criticalEndpoint d+1 := by
  have xb := criticalEndpointFraction_bounds
  have xp : 0≤criticalEndpointFraction := xb.1.le
  have x1 : criticalEndpointFraction<1 := by linarith [criticalTheta_bounds.1]
  constructor
  · apply Nat.floor_mono
    push_cast
    nlinarith
  · have upper : criticalEndpointFraction*(d+1:ℝ)≤criticalEndpointFraction*d+1 := by nlinarith
    have raw := Nat.floor_mono upper
    rw [Nat.floor_add_one (mul_nonneg xp (by positivity))] at raw
    simpa only [criticalEndpoint,Nat.cast_add,Nat.cast_one] using raw

theorem sqrt_dyadic_bracket (h : Nat) :
    (Real.sqrt 2)^h≤(2:ℝ)^(h/2+1) ∧ (2:ℝ)^(h/2+1)≤2*(Real.sqrt 2)^h := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have sp : 1≤Real.sqrt 2 := by norm_num
  have su : Real.sqrt 2≤2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have cases : h%2=0 ∨ h%2=1 := by omega
  rcases cases with even|odd
  · have he : h=2*(h/2) := by omega
    have power : (Real.sqrt 2)^h=(2:ℝ)^(h/2) := by
      calc
        _ = (Real.sqrt 2)^(2*(h/2)) := congrArg ((Real.sqrt 2)^·) he
        _ = _ := by rw [pow_mul,sq]
    rw [power,pow_succ]
    constructor <;> nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤2) (h/2)]
  · have he : h=2*(h/2)+1 := by omega
    have power : (Real.sqrt 2)^h=(2:ℝ)^(h/2)*Real.sqrt 2 := by
      calc
        _ = (Real.sqrt 2)^(2*(h/2)+1) := congrArg ((Real.sqrt 2)^·) he
        _ = _ := by rw [pow_succ,pow_mul,sq]
    rw [power,pow_succ]
    have positive : 0≤(2:ℝ)^(h/2) := by positivity
    constructor <;> nlinarith

def criticalPaddingBudget (d : Nat) : Nat := 16*(d+2)*2^(criticalBallotLevel d/2+1)

theorem criticalPaddingBudget_pos (d : Nat) : 0<criticalPaddingBudget d := by
  unfold criticalPaddingBudget
  positivity

theorem criticalPaddingBudget_growth (d : Nat) :
    criticalPaddingBudget d<criticalPaddingBudget (d+1) ∧
      criticalPaddingBudget (d+1)≤4*criticalPaddingBudget d := by
  have ep := criticalEndpoint_succ d
  have low : criticalBallotLevel d≤criticalBallotLevel (d+1) := by unfold criticalBallotLevel; omega
  have high : criticalBallotLevel (d+1)/2+1≤(criticalBallotLevel d/2+1)+1 := by unfold criticalBallotLevel; omega
  have pl := Nat.pow_le_pow_right (by decide : 0<2) (show criticalBallotLevel d/2+1≤criticalBallotLevel (d+1)/2+1 by omega)
  have ph := Nat.pow_le_pow_right (by decide : 0<2) high
  rw [Nat.pow_succ 2 (criticalBallotLevel d/2+1)] at ph
  have pp : 0<2^(criticalBallotLevel d/2+1) := by positivity
  unfold criticalPaddingBudget
  constructor <;> nlinarith

theorem criticalPaddingBudget_core (d : Nat) :
    8*(size (criticalBallotStress d)+1)≤criticalPaddingBudget d := by
  have sizeBound := criticalBallotStress_size d
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel d)).1
  have realBound : (8*(size (criticalBallotStress d)+1):ℝ)≤(criticalPaddingBudget d:ℝ) := by
    unfold criticalPaddingBudget
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left bracket (by positivity : 0≤2*(d:ℝ)+4)]
  exact_mod_cast realBound

theorem criticalPaddingBudget_envelope (d : Nat) :
    (4*criticalPaddingBudget d:ℝ)≤64*criticalSizeEnvelope d := by
  have bracket := (sqrt_dyadic_bracket (criticalBallotLevel d)).2
  unfold criticalPaddingBudget criticalSizeEnvelope
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left bracket (by positivity : 0≤64*((d:ℝ)+2))]

theorem polynomial_below_half_power (d : Nat) (hd : 64≤d) :
    64*(d+2)≤2^(d/2) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      by_cases small : d≤65
      · have cases : d=64 ∨ d=65 := by omega
        rcases cases with rfl|rfl <;> norm_num
      · have prev := ih (d-2) (by omega) (by omega)
        have exp : d/2=(d-2)/2+1 := by omega
        rw [exp,Nat.pow_succ]
        omega

theorem criticalPaddingBudget_capacity (d : Nat) (hd : 64≤d) :
    criticalPaddingBudget (d+1)≤2^(criticalBallotLevel d+1) := by
  have growth := (criticalPaddingBudget_growth d).2
  have low : d≤criticalBallotLevel d := by unfold criticalBallotLevel; omega
  have hpoly := polynomial_below_half_power d hd
  have exponent : d/2≤criticalBallotLevel d-criticalBallotLevel d/2 := by omega
  have power := Nat.pow_le_pow_right (by decide : 0<2) exponent
  have coeff : 64*(d+2)≤2^(criticalBallotLevel d-criticalBallotLevel d/2) := hpoly.trans power
  have mul := Nat.mul_le_mul_right (2^(criticalBallotLevel d/2+1)) coeff
  rw [←Nat.pow_add,show criticalBallotLevel d-criticalBallotLevel d/2+(criticalBallotLevel d/2+1)=criticalBallotLevel d+1 by omega] at mul
  unfold criticalPaddingBudget at growth
  unfold criticalPaddingBudget
  nlinarith

theorem increasing_budget_band (B : Nat→Nat) (positive : ∀ d, 0<B d)
    (growth : ∀ d, B d<B (d+1)) (start slots : Nat) (hs : B start≤slots) :
    ∃ d, start≤d ∧ B d≤slots ∧ slots<B (d+1) := by
  induction slots with
  | zero => have := positive start; omega
  | succ slots ih =>
      by_cases prev : B start≤slots
      · obtain ⟨d,hd,lo,hi⟩ := ih prev
        by_cases fits : slots+1<B (d+1)
        · exact ⟨d,hd,by omega,fits⟩
        · exact ⟨d+1,by omega,by omega,by have := growth (d+1); omega⟩
      · exact ⟨start,by omega,by omega,by have := growth start; omega⟩

theorem critical_exact_padding (d slots : Nat) (hd : 64≤d)
    (lo : criticalPaddingBudget d≤slots) (hi : slots<criticalPaddingBudget (d+1)) :
    ∃ t, WAVL t ∧ size t+1=slots ∧ recipeLength (criticalBallotStress d)≤recipeLength t := by
  have core := criticalPaddingBudget_core d
  have cap := criticalPaddingBudget_capacity d hd
  have heightEq := criticalBallotStress_level d
  have minPower : 2^((level (criticalBallotStress d)-1)/2+1)≤
      2*2^(criticalBallotLevel d/2+1) := by
    rw [heightEq]
    have exp : (criticalBallotLevel d+2-1)/2+1≤(criticalBallotLevel d/2+1)+1 := by omega
    have p := Nat.pow_le_pow_right (by decide : 0<2) exp
    simpa only [Nat.pow_succ,Nat.mul_comm] using p
  have budgetLarge : 4*(2*2^(criticalBallotLevel d/2+1))≤criticalPaddingBudget d := by
    unfold criticalPaddingBudget
    have pp : 0<2^(criticalBallotLevel d/2+1) := by positivity
    nlinarith
  have lower : 2^((level (criticalBallotStress d)-1)/2+1)≤slots-(size (criticalBallotStress d)+1) := by omega
  have upper : slots-(size (criticalBallotStress d)+1)≤2^(level (criticalBallotStress d)-1) := by
    rw [heightEq,show criticalBallotLevel d+2-1=criticalBallotLevel d+1 by omega]
    omega
  exact pad_recipe_core (criticalBallotStress_wavl d (by omega)).1
    (by rw [heightEq]; omega) slots lower upper

end
end WAVLTree
