import WAVLTree.BallotFrontierWeights

namespace WAVLTree
noncomputable section
open Finset

theorem criticalWords_prefix_fiber (n m : Nat) :
    (criticalPrefixes n 0).filter (fun w => w.count true=m)=criticalWords n m := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hp,hc⟩ := mem_filter.mp hw
    obtain ⟨hl,hg⟩ := (criticalPrefixes_mem n 0 (by norm_num) w).mp hp
    exact mem_filter.mpr ⟨(binaryWords_mem n m w).mpr ⟨hl,hc⟩,hg⟩
  · intro hw
    have hc := ((binaryWords_mem n m w).mp (mem_filter.mp hw).1).2
    exact mem_filter.mpr ⟨criticalWords_prefix_subset n m hw,hc⟩

theorem criticalPrefixes_count_partition (n r : Nat) (hi : criticalTheta*n<(r+1:ℝ)) :
    (criticalPrefixes n 0).card=∑ m∈range (r+1), (criticalWords n m).card := by
  classical
  have maps (w : List Bool) (hw : w∈criticalPrefixes n 0) : w.count true∈range (r+1) := by
    obtain ⟨hl,hg⟩ := (criticalPrefixes_mem n 0 (by norm_num) w).mp hw
    have last := hg n (by rw [hl]; simp)
    rw [show w.take n=w by rw [←hl,List.take_length],criticalBalance_count,hl] at last
    have bound : (w.count true:ℝ)<r+1 := by linarith
    have natBound : w.count true<r+1 := by exact_mod_cast bound
    exact mem_range.mpr natBound
  have sum := sum_fiberwise_of_maps_to maps (fun _ => (1:Nat))
  simp only [sum_const,nsmul_eq_mul,mul_one,criticalWords_prefix_fiber] at sum
  exact sum.symm

def criticalFrontierDensityConstant : ℝ :=
  8*criticalEndpointMassConstant/(1-criticalFrontierRatio)

theorem criticalFrontierDensityConstant_pos : 0<criticalFrontierDensityConstant := by
  have ratio := criticalFrontierRatio_bounds
  have gap : 0<1-criticalFrontierRatio := by linarith [ratio.2]
  have endpoint : 0<criticalEndpointMassConstant := by
    unfold criticalEndpointMassConstant criticalBinomialUpperConstant criticalBinomialLowerConstant
    positivity
  unfold criticalFrontierDensityConstant
  positivity

/-- Whole-frontier sparsity of the actual accepted target paths.
It includes every possible final credit, with their simultaneous budget. -/
theorem criticalPrefixes_density_upper (n : Nat) :
    ((criticalPrefixes n 0).card:ℝ)*n*Real.sqrt n≤
      criticalFrontierDensityConstant*(Real.sqrt 2)^n := by
  let r := ⌊criticalTheta*(n:ℝ)⌋₊
  have tp : 0<criticalTheta := by linarith [criticalTheta_bounds.1]
  have lo : (r:ℝ)≤criticalTheta*n := Nat.floor_le (mul_nonneg tp.le (by positivity))
  have hi : criticalTheta*n<(r+1:ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (criticalTheta*(n:ℝ))
  have partition := criticalPrefixes_count_partition n r hi
  have each (m : Nat) (hm : m∈range (r+1)) :=
    criticalWords_weighted_endpoint n m r (by have h:=mem_range.mp hm; omega) lo hi
  have total := sum_le_sum each
  rw [←sum_mul,←sum_mul,←Nat.cast_sum,←partition,←mul_sum] at total
  have reflection : (∑ m∈range (r+1),criticalFrontierRatio^(r-m))=
      ∑ m∈range (r+1),criticalFrontierRatio^m := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun m => criticalFrontierRatio^m) (r+1)
  rw [reflection] at total
  have ratio := criticalFrontierRatio_bounds
  have ratioPos := ratio.1
  have gap : 0<1-criticalFrontierRatio := by linarith
  have geom := geom_sum_mul criticalFrontierRatio (r+1)
  have power : 0≤criticalFrontierRatio^(r+1) := by positivity
  have bounded : (∑ m∈range (r+1),criticalFrontierRatio^m)≤1/(1-criticalFrontierRatio) := by
    apply (le_div_iff₀ gap).mpr
    nlinarith only [geom,power]
  have endpoint : 0<criticalEndpointMassConstant := by
    unfold criticalEndpointMassConstant criticalBinomialUpperConstant criticalBinomialLowerConstant
    positivity
  have scaled := mul_le_mul_of_nonneg_left bounded
    (show 0≤(8*criticalEndpointMassConstant)*(Real.sqrt 2)^n by positivity)
  calc
    _ ≤ (8*criticalEndpointMassConstant)*(Real.sqrt 2)^n*(1/(1-criticalFrontierRatio)) := total.trans scaled
    _ = _ := by unfold criticalFrontierDensityConstant; ring

/-- Actual minimal-rank filler slots at all accepted frontier positions.
This is a real target-space cost, not just a probability estimate. -/
theorem criticalPrefixes_fill_frontier (H n : Nat) (nH : n≤H) (lo hi : Option Rat) :
    ((criticalPrefixes n 0).card:ℝ)*(size (ballotFill (H-n) lo hi)+1:ℝ)*n*Real.sqrt n≤
      2*criticalFrontierDensityConstant*(Real.sqrt 2)^H := by
  have density := criticalPrefixes_density_upper n
  have fill := ballotFill_size_bound (H-n) lo hi
  have positive := criticalFrontierDensityConstant_pos
  have first := mul_le_mul_of_nonneg_left fill
    (show 0≤((criticalPrefixes n 0).card:ℝ)*n*Real.sqrt n by positivity)
  have second := mul_le_mul_of_nonneg_right density
    (show 0≤2*(Real.sqrt 2)^(H-n) by positivity)
  have identity : (Real.sqrt 2)^n*(Real.sqrt 2)^(H-n)=(Real.sqrt 2)^H := by
    rw [←pow_add,Nat.add_sub_of_le nH]
  have scaledIdentity : criticalFrontierDensityConstant*(Real.sqrt 2)^n*(2*(Real.sqrt 2)^(H-n))=
      2*criticalFrontierDensityConstant*(Real.sqrt 2)^H := by
    rw [show criticalFrontierDensityConstant*(Real.sqrt 2)^n*(2*(Real.sqrt 2)^(H-n))=
      2*criticalFrontierDensityConstant*((Real.sqrt 2)^n*(Real.sqrt 2)^(H-n)) by ring,identity]
  rw [scaledIdentity] at second
  nlinarith only [first,second]

end
end WAVLTree
