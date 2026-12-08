import WAVLTree.FullDistance

namespace WAVLTree.Full

open Filter Topology

/-- Pure rank-size interpolation followed by the newly proved FULL-run
capacity inequality. No restricted-run lower bound is transferred. -/
theorem exact_size_fibonacci_lower (n : Nat) (large : 64≤n) :
    ∃ t,WAVL t ∧ size t=n ∧ level t=2*(n+1).log2-2 ∧
      ∀ ops,Run .nil ops t → 2*fibRank (2*(n+1).log2-2)≤ops.length+n+2 := by
  let d:=(n+1).log2
  have hi : n+1<2^(d+1):=Nat.lt_log2_self
  have dlarge : 3≤d := by
    by_contra bad
    have exp : d+1≤3:=by omega
    have bound:=Nat.pow_le_pow_right (by decide : 0<2) exp
    have small : 2^3=8:=by decide
    omega
  have lo : 2^d≤n+1:=Nat.log2_self_le (by omega)
  have lower : 2^((2*d-2)/2+1)≤n+1:=by
    rw [show (2*d-2)/2+1=d by omega]
    exact lo
  have upper : n+1≤2^(2*d-2):=by
    have cap:=Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤2*d-2 by omega)
    omega
  obtain ⟨t,rank,ordered,height,count⟩:=rankedSlots_interpolate (2*d-2) (n+1)
    (by omega) lower upper none none (by intro a b h; cases h)
  refine ⟨t,⟨rank,ordered⟩,by omega,height,?_⟩
  intro ops run
  have history:=run.length_add_size_lower
  have threshold:=minAVLSize_level_le_completion t
  have fib:=minAVLSize_add_one_eq_fibRank (2*d-2)
  rw [height] at threshold
  change 2*fibRank (2*d-2)≤_
  omega

theorem exact_size_power_prelower (n : Nat) (large : 64≤n) :
    ∃ t,WAVL t ∧ size t=n ∧ ∀ ops,Run .nil ops t →
      2*completionPowerCoefficient*(n+1:ℝ)^completionPowerExponent≤(ops.length:ℝ)+(n+1:ℝ)+1 := by
  obtain ⟨t,valid,count,height,lower⟩:=exact_size_fibonacci_lower n large
  refine ⟨t,valid,count,?_⟩
  intro ops run
  let d:=(n+1).log2
  have hi : n+1<2^(d+1):=Nat.lt_log2_self
  have dl : 1≤d:=by
    by_contra bad
    have dz : d=0:=by omega
    rw [dz] at hi
    norm_num at hi
    omega
  have scale:=completion_dyadic_power_upper (n+1)
  simp only [Nat.cast_add,Nat.cast_one] at scale
  change (n+1:ℝ)^completionPowerExponent≤completionGoldenRatio^(2*d+2) at scale
  have gp : 0<completionGoldenRatio:=by linarith [completionGoldenRatio_bounds.1]
  have power : completionGoldenRatio^(2*d+2)=completionGoldenRatio^(2*d-2)*completionGoldenRatio^4:=by
    rw [←pow_add]
    congr 1
    omega
  rw [power] at scale
  have cp:=completionPowerCoefficient_pos
  have paid:=mul_le_mul_of_nonneg_left scale (show 0≤2*completionPowerCoefficient by positivity)
  have cancel : 2*completionPowerCoefficient*(completionGoldenRatio^(2*d-2)*completionGoldenRatio^4)=
      2*completionGoldenRatio^(2*d-2):=by
    unfold completionPowerCoefficient
    field_simp
  rw [cancel] at paid
  have fibonacci:=completionGoldenRatio_pow_le_fibRank (2*d-2)
  have actual:=lower ops run
  have cast : 2*(fibRank (2*d-2):ℝ)≤(ops.length:ℝ)+n+2:=by exact_mod_cast actual
  nlinarith only [paid,fibonacci,cast]

theorem exact_size_all_programs_lower :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      ∃ t,WAVL t ∧ size t=n ∧ ∀ ops,Run .nil ops t →
        c*(n+1:ℝ)^completionPowerExponent≤(ops.length:ℝ) := by
  obtain ⟨N,hN⟩:=eventually_atTop.1 completion_linear_absorbed_eventually
  refine ⟨completionPowerCoefficient,completionPowerCoefficient_pos,max N 64,?_⟩
  intro n hn
  obtain ⟨t,valid,count,lower⟩:=exact_size_power_prelower n (by omega)
  refine ⟨t,valid,count,?_⟩
  intro ops run
  have pre:=lower ops run
  have absorbed:=hN n (by omega)
  nlinarith only [pre,absorbed]

theorem worstDistance_lower :
    ∃ c : ℝ,0<c ∧ ∃ N : Nat,∀ n : Nat,N≤n →
      c*goldenDistanceScale n≤(worstDistance n:ℝ) := by
  obtain ⟨c,hc,N,lower⟩:=exact_size_all_programs_lower
  refine ⟨c,hc,N,?_⟩
  intro n hn
  obtain ⟨t,valid,count,bound⟩:=lower n hn
  obtain ⟨ops,run,len⟩:=distance_attained valid
  have actual:=bound ops run
  rw [len] at actual
  have worst:=distance_le_worst valid
  rw [count] at worst
  have cast : (distance t:ℝ)≤worstDistance n:=by exact_mod_cast worst
  exact actual.trans cast

end WAVLTree.Full
