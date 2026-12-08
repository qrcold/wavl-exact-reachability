import WAVLTree.AVLCompletionLower
import WAVLTree.RankedSizeInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace WAVLTree

open Filter Topology

theorem completion_exact_size_fib_lower (n : Nat) (large : 64≤n) :
    ∃ t, WAVL t ∧ size t=n ∧ level t=2*(n+1).log2-2 ∧
      ∀ ops ev, ValidNoRotationRun .nil ops t ev →
        2*fibRank (2*(n+1).log2-2)≤ops.length+n+2 := by
  let d := (n+1).log2
  have hi : n+1<2^(d+1) := Nat.lt_log2_self
  have dlarge : 3≤d := by
    by_contra bad
    have exponent : d+1≤3 := by omega
    have bounded := Nat.pow_le_pow_right (by decide : 0<2) exponent
    have small : 2^3=8 := by decide
    omega
  have lo : 2^d≤n+1 := Nat.log2_self_le (by omega)
  have lower : 2^((2*d-2)/2+1)≤n+1 := by
    rw [show (2*d-2)/2+1=d by omega]
    exact lo
  have upper : n+1≤2^(2*d-2) := by
    have capacity := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤2*d-2 by omega)
    omega
  obtain ⟨t,rank,ordered,height,count⟩ := rankedSlots_interpolate (2*d-2) (n+1)
    (by omega) lower upper none none (by intro a b ha; cases ha)
  refine ⟨t,⟨rank,ordered⟩,by omega,height,?_⟩
  intro ops ev hr
  have run := run_length_add_size_ge_completion hr
  have threshold := minAVLSize_level_le_completion t
  have fibonacci := minAVLSize_add_one_eq_fibRank (2*d-2)
  rw [height] at threshold
  change 2*fibRank (2*d-2)≤_
  omega

noncomputable def completionGoldenRatio : ℝ := (1+Real.sqrt 5)/2

theorem completionGoldenRatio_bounds : 1<completionGoldenRatio ∧ completionGoldenRatio<2 := by
  have root := Real.sqrt_nonneg (5:ℝ)
  have square := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  unfold completionGoldenRatio
  constructor <;> nlinarith

theorem completionGoldenRatio_sq : completionGoldenRatio^2=completionGoldenRatio+1 := by
  have square := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  unfold completionGoldenRatio
  nlinarith

theorem completionGoldenRatio_pow_le_fibRank (h : Nat) :
    completionGoldenRatio^h≤(fibRank h:ℝ) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    cases h with
    | zero => norm_num [fibRank]
    | succ h =>
      cases h with
      | zero => simpa only [Nat.zero_add,pow_one,fibRank,Nat.cast_ofNat] using completionGoldenRatio_bounds.2.le
      | succ h =>
        have left := ih (h+1) (by omega)
        have right := ih h (by omega)
        have identity : completionGoldenRatio^(h+2)=completionGoldenRatio^(h+1)+completionGoldenRatio^h := by
          rw [pow_add,completionGoldenRatio_sq,pow_succ]
          ring
        change completionGoldenRatio^(h+2)≤(fibRank (h+2):ℝ)
        rw [fibRank,Nat.cast_add,identity]
        linarith

noncomputable def completionPowerExponent : ℝ := 2*Real.log completionGoldenRatio/Real.log 2

theorem completionPowerExponent_gt_one : 1<completionPowerExponent := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  have larger : (2:ℝ)<completionGoldenRatio^2 := by
    rw [completionGoldenRatio_sq]
    linarith [completionGoldenRatio_bounds.1]
  have logs := Real.log_lt_log (by norm_num : (0:ℝ)<2) larger
  rw [Real.log_pow] at logs
  have lp : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  unfold completionPowerExponent
  exact (lt_div_iff₀ lp).mpr (by norm_num at logs ⊢; linarith)

theorem completion_two_rpow : (2:ℝ)^completionPowerExponent=completionGoldenRatio^2 := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  have lp : Real.log (2:ℝ)≠0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  apply (Real.mul_log_eq_log_iff (by norm_num : (0:ℝ)<2) (by positivity : 0<completionGoldenRatio^2)).mp
  rw [completionPowerExponent,Real.log_pow]
  field_simp
  ring

theorem completion_dyadic_power_upper (N : Nat) :
    (N:ℝ)^completionPowerExponent≤completionGoldenRatio^(2*N.log2+2) := by
  have hi : N<2^(N.log2+1) := Nat.lt_log2_self
  have bound : (N:ℝ)≤(2:ℝ)^(N.log2+1) := by exact_mod_cast (Nat.le_of_lt hi)
  have nonnegative : 0≤completionPowerExponent := by linarith [completionPowerExponent_gt_one]
  have raised := Real.rpow_le_rpow (Nat.cast_nonneg N) bound nonnegative
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    mul_comm ((N.log2+1:Nat):ℝ) completionPowerExponent,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),completion_two_rpow,←pow_mul] at raised
  simpa only [Nat.mul_add,Nat.mul_one] using raised

noncomputable def completionPowerCoefficient : ℝ := 1/completionGoldenRatio^4

theorem completionPowerCoefficient_pos : 0<completionPowerCoefficient := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  unfold completionPowerCoefficient
  positivity

theorem completion_exact_size_power_prelower (n : Nat) (large : 64≤n) :
    ∃ t, WAVL t ∧ size t=n ∧ ∀ ops ev, ValidNoRotationRun .nil ops t ev →
      2*completionPowerCoefficient*(n+1:ℝ)^completionPowerExponent≤(ops.length:ℝ)+(n+1:ℝ)+1 := by
  obtain ⟨t,valid,count,height,lower⟩ := completion_exact_size_fib_lower n large
  refine ⟨t,valid,count,?_⟩
  intro ops ev hr
  let d := (n+1).log2
  have hi : n+1<2^(d+1) := Nat.lt_log2_self
  have dlarge : 1≤d := by
    by_contra bad
    have dz : d=0 := by omega
    rw [dz] at hi
    norm_num at hi
    omega
  have scale := completion_dyadic_power_upper (n+1)
  simp only [Nat.cast_add,Nat.cast_one] at scale
  change (n+1:ℝ)^completionPowerExponent≤completionGoldenRatio^(2*d+2) at scale
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  have power : completionGoldenRatio^(2*d+2)=completionGoldenRatio^(2*d-2)*completionGoldenRatio^4 := by
    rw [←pow_add]
    congr 1
    omega
  rw [power] at scale
  have cp := completionPowerCoefficient_pos
  have paid := mul_le_mul_of_nonneg_left scale (show 0≤2*completionPowerCoefficient by positivity)
  have cancellation : 2*completionPowerCoefficient*(completionGoldenRatio^(2*d-2)*completionGoldenRatio^4)=
      2*completionGoldenRatio^(2*d-2) := by
    unfold completionPowerCoefficient
    field_simp
  rw [cancellation] at paid
  have fibonacci := completionGoldenRatio_pow_le_fibRank (2*d-2)
  have actual := lower ops ev hr
  have actualR : 2*(fibRank (2*d-2):ℝ)≤(ops.length:ℝ)+n+2 := by exact_mod_cast actual
  nlinarith only [paid,fibonacci,actualR]

theorem completion_linear_absorbed_eventually :
    ∀ᶠ n : Nat in atTop, (n+1:ℝ)+1≤completionPowerCoefficient*(n+1:ℝ)^completionPowerExponent := by
  have cp := completionPowerCoefficient_pos
  have ep : 0<completionPowerExponent-1 := by linarith [completionPowerExponent_gt_one]
  have growth := (tendsto_rpow_atTop ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [growth.eventually_ge_atTop (2/completionPowerCoefficient)] with n bound
  have monotone := Real.rpow_le_rpow (Nat.cast_nonneg n)
    (show (n:ℝ)≤n+1 by linarith) ep.le
  have power : (n+1:ℝ)^completionPowerExponent=(n+1:ℝ)^(completionPowerExponent-1)*(n+1:ℝ) := by
    calc
      _ = (n+1:ℝ)^((completionPowerExponent-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by positivity : 0<(n+1:ℝ)),Real.rpow_one]
  have large := bound.trans monotone
  have paid := (div_le_iff₀ cp).mp large
  have multiplied := mul_le_mul_of_nonneg_right paid (by positivity : 0≤(n+1:ℝ))
  rw [power]
  nlinarith only [multiplied,show (1:ℝ)≤n+1 by norm_cast; omega]

theorem exact_size_completion_power_run_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧ ∀ ops ev, ValidNoRotationRun .nil ops t ev →
        c*(n+1:ℝ)^completionPowerExponent≤(ops.length:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 completion_linear_absorbed_eventually
  refine ⟨completionPowerCoefficient,completionPowerCoefficient_pos,max N 64,?_⟩
  intro n hn
  obtain ⟨t,valid,count,lower⟩ := completion_exact_size_power_prelower n (by omega)
  refine ⟨t,valid,count,?_⟩
  intro ops ev hr
  have prelower := lower ops ev hr
  have absorbed := hN n (by omega)
  nlinarith only [prelower,absorbed]

theorem exact_size_shortest_completion_power_lower :
    ∃ c : ℝ, 0<c ∧ ∃ N : Nat, ∀ n : Nat, N≤n →
      ∃ t, WAVL t ∧ size t=n ∧ c*(n+1:ℝ)^completionPowerExponent≤(shortestDistance t:ℝ) := by
  obtain ⟨c,hc,N,hN⟩ := exact_size_completion_power_run_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,count,lower⟩ := hN n hn
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained valid
  exact ⟨t,valid,count,by rw [←he]; exact lower ops ev hr⟩

end WAVLTree
