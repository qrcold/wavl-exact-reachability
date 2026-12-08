import WAVLTree.ReplayKernelMode
import WAVLTree.BinomialMassBounds

namespace WAVLTree
noncomputable section

def criticalBernoulliOdds : ℝ := criticalTheta/(1-criticalTheta)

theorem criticalBernoulliOdds_bounds : (1:ℝ)/10<criticalBernoulliOdds ∧ criticalBernoulliOdds<1/4 := by
  have th := criticalTheta_bounds
  have qp : 0<1-criticalTheta := by linarith
  unfold criticalBernoulliOdds
  constructor
  · exact (lt_div_iff₀ qp).mpr (by linarith)
  · exact (div_lt_iff₀ qp).mpr (by linarith)

theorem criticalBernoulliOdds_positive : 0<criticalBernoulliOdds := by
  linarith [criticalBernoulliOdds_bounds.1]

theorem criticalBinomialMass_odds (m n : Nat) :
    criticalBinomialMass m n=replayKernel criticalBernoulliOdds (m+n) m := by
  have th := criticalTheta_bounds
  have qp : 0<1-criticalTheta := by linarith
  rw [replayKernel_nat _ criticalBernoulliOdds_positive]
  have denominator : 1+criticalBernoulliOdds=(1-criticalTheta)⁻¹ := by
    unfold criticalBernoulliOdds
    field_simp
    <;> ring
  unfold criticalBinomialMass
  rw [denominator]
  unfold criticalBernoulliOdds
  rw [div_pow,inv_pow,pow_add]
  field_simp
  <;> ring

private theorem criticalBernoulli_mode_interior (N : Nat) (Np : 100≤N) :
    ∃ k : Nat, k≤N ∧
      (∀ i : Int,replayKernel criticalBernoulliOdds N i≤replayKernel criticalBernoulliOdds N k) ∧
      (N:ℝ)/20≤k ∧ (N:ℝ)/20≤((N-k:Nat):ℝ) ∧ 0<k ∧ 0<N-k := by
  obtain ⟨k,kn,positive,maximal⟩ := replayKernel_mode criticalBernoulliOdds criticalBernoulliOdds_positive N
  have sp := criticalBernoulliOdds_positive
  have sb := criticalBernoulliOdds_bounds
  have knR : (k:ℝ)≤N := by exact_mod_cast kn
  have NR : (100:ℝ)≤N := by exact_mod_cast Np
  have right := replayKernel_ratio criticalBernoulliOdds sp N k
  have next := maximal ((k+1:Nat):Int)
  have weighted := mul_le_mul_of_nonneg_right next (show 0≤(k+1:ℝ) by positivity)
  rw [right] at weighted
  have coefficient : criticalBernoulliOdds*((N-k:Nat):ℝ)≤(k+1:ℝ) := by
    exact (mul_le_mul_iff_left₀ positive).mp (by nlinarith only [weighted])
  rw [Nat.cast_sub kn] at coefficient
  have lowered := mul_le_mul_of_nonneg_right sb.1.le (sub_nonneg.mpr knR)
  have lower : (N:ℝ)/20≤k := by nlinarith only [coefficient,lowered,NR]
  have kp : 0<k := by
    have kr : (0:ℝ)<k := by linarith
    exact_mod_cast kr
  have left := replayKernel_ratio criticalBernoulliOdds sp N (k-1)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at left
  have previousCast : ((k-1:Nat):ℝ)+1=(k:ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1≤k)
  rw [previousCast] at left
  have prev := maximal ((k-1:Nat):Int)
  have cp : 0≤criticalBernoulliOdds*((N-(k-1):Nat):ℝ) := by positivity
  have prevWeighted := mul_le_mul_of_nonneg_left prev cp
  have leftCoefficient : (k:ℝ)≤criticalBernoulliOdds*((N-(k-1):Nat):ℝ) := by
    exact (mul_le_mul_iff_left₀ positive).mp (by nlinarith only [left,prevWeighted])
  have difference : N-(k-1)=N-k+1 := by omega
  rw [difference,Nat.cast_add,Nat.cast_sub kn,Nat.cast_one] at leftCoefficient
  have upper := mul_le_mul_of_nonneg_right sb.2.le (show 0≤(N:ℝ)-k+1 by linarith)
  have remaining : (N:ℝ)/20≤((N-k:Nat):ℝ) := by
    rw [Nat.cast_sub kn]
    nlinarith only [leftCoefficient,upper,NR]
  have np : 0<N-k := by
    have nr : (0:ℝ)<((N-k:Nat):ℝ) := by linarith
    exact_mod_cast nr
  exact ⟨k,kn,maximal,lower,remaining,kp,np⟩

def criticalBinomialGlobalConstant : ℝ := 10+criticalBinomialUpperConstant

theorem criticalBinomialGlobalConstant_positive : 0<criticalBinomialGlobalConstant := by
  unfold criticalBinomialGlobalConstant
  have h : 0<criticalBinomialUpperConstant := Real.exp_pos _
  positivity

/-- A uniform point-mass bound, including all endpoints, for the exact
critical prefix probability. It also controls the reverse orientation. -/
theorem criticalBinomialMass_sqrt_global (m n : Nat) :
    criticalBinomialMass m n*Real.sqrt (m+n:ℝ)≤criticalBinomialGlobalConstant := by
  let N := m+n
  have castN : (N:ℝ)=(m+n:ℝ) := by dsimp [N]; push_cast; rfl
  rw [←castN]
  have cp : 0<criticalBinomialUpperConstant := Real.exp_pos _
  by_cases large : 100≤N
  · obtain ⟨k,kn,maximal,lower,remaining,kp,np⟩ := criticalBernoulli_mode_interior N large
    have sum : k+(N-k)=N := by omega
    have sumR : (k:ℝ)+((N-k:Nat):ℝ)=(N:ℝ) := by exact_mod_cast sum
    have modeEq : criticalBinomialMass k (N-k)=replayKernel criticalBernoulliOdds N k := by
      rw [criticalBinomialMass_odds,sum]
    have mass := criticalBinomialMass_sqrt_upper k (N-k) kp np
      (by rw [sumR]; exact lower) (by rw [sumR]; exact remaining)
    rw [sumR,modeEq] at mass
    have bound := maximal (m:Int)
    rw [←criticalBinomialMass_odds m n] at bound
    have scaled := mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg (N:ℝ))
    unfold criticalBinomialGlobalConstant
    linarith
  · have small : (N:ℝ)<100 := by exact_mod_cast (lt_of_not_ge large)
    have root : Real.sqrt (N:ℝ)≤10 := by
      have square := Real.sq_sqrt (show 0≤(N:ℝ) by positivity)
      have sn := Real.sqrt_nonneg (N:ℝ)
      nlinarith only [square,sn,small]
    have bound := replayKernel_le_one criticalBernoulliOdds criticalBernoulliOdds_positive N (m:Int)
    rw [←criticalBinomialMass_odds m n] at bound
    have scaled := mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg (N:ℝ))
    unfold criticalBinomialGlobalConstant
    nlinarith only [scaled,root,cp]

end
end WAVLTree
