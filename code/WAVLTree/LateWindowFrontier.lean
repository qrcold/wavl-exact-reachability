import WAVLTree.LateWindowEndpointMass

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def lateWindowWords (e t : Nat) (A : ℝ) (m : Nat) : Finset (List Bool) :=
  (lateWindowPrefixes e (e+t) 0 A).filter (fun w => w.count true=m)

theorem criticalWord_rank_weight (w : List Bool) :
    centeredWordProbability criticalTheta w*(Real.sqrt 2)^w.length=
      criticalCreditWeight (centeredWordBalance criticalTheta w) := by
  have count := bool_count_total w
  have balance := centeredWordBalance_count criticalTheta w
  have weight := criticalCreditWeight_counts (w.count true) (w.count false)
  have countNat : w.count true+w.count false=w.length := by omega
  have countReal : (w.count true:ℝ)+(w.count false:ℝ)=w.length := by exact_mod_cast countNat
  rw [countReal,countNat] at weight
  rw [balance,weight,centeredWordProbability_counts]
  ring

theorem lateWindowEndpointMass_fiber (e t : Nat) (A : ℝ) (Ap : 0≤A) (m : Nat) :
    lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-m)=
      ∑ w∈lateWindowWords e t A m,centeredWordProbability criticalTheta w := by
  unfold lateWindowEndpointMass
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have sets : (centeredWordUniverse (e+t)).filter (fun w =>
      lateWindowWordFrom e 0 A w ∧ centeredWordBalance criticalTheta w=criticalTheta*(e+t:ℝ)-m)=
      lateWindowWords e t A m := by
    ext w
    simp only [mem_filter,centeredWordUniverse_mem,lateWindowWords,
      lateWindowPrefixes_mem e (e+t) 0 A (by norm_num) Ap]
    constructor
    · rintro ⟨len,good,endpoint⟩
      refine ⟨⟨len,good⟩,?_⟩
      rw [centeredWordBalance_count,len] at endpoint
      have : (w.count true:ℝ)=(m:ℝ) := by push_cast at endpoint; linarith only [endpoint]
      exact_mod_cast this
    · rintro ⟨⟨len,good⟩,count⟩
      exact ⟨len,good,by rw [centeredWordBalance_count,len,count]; push_cast; rfl⟩
  rw [sets]

/-- Exact conversion between the weighted two-barrier endpoint mass and
the actual number of source addresses with that endpoint. -/
theorem lateWindowWords_weight_identity (e t : Nat) (A : ℝ) (Ap : 0≤A) (m : Nat) :
    lateWindowEndpointMass e t A (criticalTheta*(e+t:ℝ)-m)*(Real.sqrt 2)^(e+t)*criticalCreditWeight A=
      ((lateWindowWords e t A m).card:ℝ)*criticalCreditWeight (criticalTheta*(e+t:ℝ)-m+A) := by
  rw [lateWindowEndpointMass_fiber e t A Ap m,sum_mul,sum_mul]
  have each (w : List Bool) (hw : w∈lateWindowWords e t A m) :
      centeredWordProbability criticalTheta w*(Real.sqrt 2)^(e+t)*criticalCreditWeight A=
        criticalCreditWeight (criticalTheta*(e+t:ℝ)-m+A) := by
    obtain ⟨accepted,count⟩ := mem_filter.mp hw
    have len := ((lateWindowPrefixes_mem e (e+t) 0 A (by norm_num) Ap w).mp accepted).1
    have balance := centeredWordBalance_count criticalTheta w
    rw [len,count] at balance
    rw [←len,criticalWord_rank_weight,←criticalCreditWeight_add,balance]
    push_cast
    rfl
  rw [sum_congr rfl each]
  simp only [sum_const,nsmul_eq_mul]

private theorem linear_le_eight_pow (j : Nat) : (j:ℝ)+2≤2*(8:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have jp : 0≤(j:ℝ) := by positivity
    rw [pow_succ]
    push_cast
    nlinarith only [ih,jp]

theorem lateWindowWords_weighted_endpoint (e t r m : Nat) (A : ℝ) (Ap : 0≤A) (mr : m≤r)
    (lo : (r:ℝ)≤criticalTheta*(e+t:ℝ)+A) (hi : criticalTheta*(e+t:ℝ)+A<(r+1:ℝ)) :
    ((lateWindowWords e t A m).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ)≤
      4*centeredBallotConstant criticalTheta*criticalCreditWeight A*(Real.sqrt 2)^(e+t)*criticalFrontierRatio^(r-m) := by
  let y := criticalTheta*(e+t:ℝ)-m
  let j := r-m
  have jEq : (j:ℝ)=(r:ℝ)-m := by dsimp [j]; exact Nat.cast_sub mr
  have relativeLo : (j:ℝ)≤y+A := by dsimp [y]; rw [jEq]; linarith only [lo]
  have relativeHi : y+A<(j:ℝ)+1 := by dsimp [y]; rw [jEq]; push_cast at hi; linarith only [hi]
  have relativePos : 0≤y+A := le_trans (Nat.cast_nonneg j) relativeLo
  have mass := lateWindowEndpointMass_linear e t A y Ap relativePos
  have identity := lateWindowWords_weight_identity e t A Ap m
  change lateWindowEndpointMass e t A y*(Real.sqrt 2)^(e+t)*criticalCreditWeight A=
      ((lateWindowWords e t A m).card:ℝ)*criticalCreditWeight (y+A) at identity
  have rootWeight : 0≤(Real.sqrt 2)^(e+t)*criticalCreditWeight A := by
    unfold criticalCreditWeight
    positivity
  have scaled := mul_le_mul_of_nonneg_right mass rootWeight
  have weightLower := criticalCreditWeight_lower_nat (y+A) j relativeLo
  have lower := mul_le_mul_of_nonneg_left weightLower
    (show 0≤((lateWindowWords e t A m).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ) by positivity)
  have idScaled := congrArg (fun z : ℝ => z*(e:ℝ)*Real.sqrt (e:ℝ)) identity
  have Cpos := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have improve := mul_le_mul_of_nonneg_left (le_of_lt relativeHi)
    (show 0≤2*centeredBallotConstant criticalTheta*((Real.sqrt 2)^(e+t)*criticalCreditWeight A) by positivity)
  have exponential := mul_le_mul_of_nonneg_left (linear_le_eight_pow j)
    (show 0≤2*centeredBallotConstant criticalTheta*((Real.sqrt 2)^(e+t)*criticalCreditWeight A) by positivity)
  have weighted : criticalCreditRatio^j*(((lateWindowWords e t A m).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ))≤
      4*centeredBallotConstant criticalTheta*criticalCreditWeight A*(Real.sqrt 2)^(e+t)*(8:ℝ)^j := by
    nlinarith only [scaled,lower,idScaled,improve,exponential]
  have rp : 0<criticalCreditRatio := by linarith [criticalCreditRatio_gt_eight]
  have divided : ((lateWindowWords e t A m).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ)≤
      (4*centeredBallotConstant criticalTheta*criticalCreditWeight A*(Real.sqrt 2)^(e+t)*(8:ℝ)^j)/criticalCreditRatio^j := by
    apply (le_div_iff₀ (pow_pos rp j)).mpr
    nlinarith only [weighted]
  calc
    _ ≤ _ := divided
    _ = _ := by dsimp [j]; rw [criticalFrontierRatio,div_pow]; ring

theorem lateWindowPrefixes_count_partition (e t r : Nat) (A : ℝ) (Ap : 0≤A)
    (hi : criticalTheta*(e+t:ℝ)+A<(r+1:ℝ)) :
    (lateWindowPrefixes e (e+t) 0 A).card=∑ m∈range (r+1),(lateWindowWords e t A m).card := by
  have maps (w : List Bool) (hw : w∈lateWindowPrefixes e (e+t) 0 A) : w.count true∈range (r+1) := by
    obtain ⟨len,good⟩ := (lateWindowPrefixes_mem e (e+t) 0 A (by norm_num) Ap w).mp hw
    have last := good.2 (w.drop e).length (by rfl)
    rw [List.take_length] at last
    have balance : centeredWordBalance criticalTheta (w.take e)+centeredWordBalance criticalTheta (w.drop e)=
        centeredWordBalance criticalTheta w := by rw [←centeredWordBalance_append,List.take_append_drop]
    rw [centeredWordBalance_count criticalTheta w,len] at balance
    have bound : (w.count true:ℝ)<r+1 := by push_cast at hi balance; linarith only [last,balance,hi]
    exact mem_range.mpr (by exact_mod_cast bound)
  have grouped := sum_fiberwise_of_maps_to maps (fun _ => (1:Nat))
  simp only [sum_const,nsmul_eq_mul,mul_one] at grouped
  exact grouped.symm

def lateWindowFrontierConstant : ℝ := 4*centeredBallotConstant criticalTheta/(1-criticalFrontierRatio)

theorem lateWindowPrefixes_density_upper (e t : Nat) (A : ℝ) (Ap : 0≤A) :
    ((lateWindowPrefixes e (e+t) 0 A).card:ℝ)*(e:ℝ)*Real.sqrt (e:ℝ)≤
      lateWindowFrontierConstant*criticalCreditWeight A*(Real.sqrt 2)^(e+t) := by
  let r := ⌊criticalTheta*(e+t:ℝ)+A⌋₊
  have tp : 0≤criticalTheta := by linarith [criticalTheta_bounds.1]
  have positive : 0≤criticalTheta*(e+t:ℝ)+A := by positivity
  have lo : (r:ℝ)≤criticalTheta*(e+t:ℝ)+A := Nat.floor_le positive
  have hi : criticalTheta*(e+t:ℝ)+A<(r+1:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (criticalTheta*(e+t:ℝ)+A)
  have partition := lateWindowPrefixes_count_partition e t r A Ap hi
  have each (m : Nat) (hm : m∈range (r+1)) :=
    lateWindowWords_weighted_endpoint e t r m A Ap (by have h:=mem_range.mp hm; omega) lo hi
  have total := sum_le_sum each
  rw [←sum_mul,←sum_mul,←Nat.cast_sum,←partition,←mul_sum] at total
  have reflection : (∑ m∈range (r+1),criticalFrontierRatio^(r-m))=
      ∑ m∈range (r+1),criticalFrontierRatio^m := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun m => criticalFrontierRatio^m) (r+1)
  rw [reflection] at total
  have ratio := criticalFrontierRatio_bounds
  have ratioPos := ratio.1
  have gap : 0<1-criticalFrontierRatio := by linarith [ratio.2]
  have geom := geom_sum_mul criticalFrontierRatio (r+1)
  have power : 0≤criticalFrontierRatio^(r+1) := by positivity
  have bounded : (∑ m∈range (r+1),criticalFrontierRatio^m)≤1/(1-criticalFrontierRatio) := by
    apply (le_div_iff₀ gap).mpr
    nlinarith only [geom,power]
  have Cpos := (centeredBallotConstant_positive (p:=criticalTheta) (Or.inl rfl)).le
  have scaled := mul_le_mul_of_nonneg_left bounded
    (show 0≤4*centeredBallotConstant criticalTheta*criticalCreditWeight A*(Real.sqrt 2)^(e+t) by
      unfold criticalCreditWeight; positivity)
  calc
    _ ≤ (4*centeredBallotConstant criticalTheta*criticalCreditWeight A*(Real.sqrt 2)^(e+t))*(1/(1-criticalFrontierRatio)) := total.trans scaled
    _ = _ := by unfold lateWindowFrontierConstant; ring

end
end WAVLTree
