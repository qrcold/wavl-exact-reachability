import WAVLTree.BallotPowerLower
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace WAVLTree
noncomputable section
open Filter Topology

def ballotLowerExponent : ℝ := Real.logb ballotSizeBase ballotLabelBase
def walkUpperExponent : ℝ := Real.logb 2 walkDyadicBase

theorem ballotSizeBase_gt_one : 1<ballotSizeBase := by norm_num [ballotSizeBase]
theorem ballotLabelBase_pos : 0<ballotLabelBase := by norm_num [ballotLabelBase]

theorem ballotLowerExponent_gt_two : 2<ballotLowerExponent := by
  apply (Real.lt_logb_iff_rpow_lt ballotSizeBase_gt_one ballotLabelBase_pos).mpr
  rw [show (2:ℝ)=((2:Nat):ℝ) by norm_num,Real.rpow_natCast]
  exact ballot_bases_separated

theorem ballotLowerExponent_lt_three : ballotLowerExponent<3 := by
  apply (Real.logb_lt_iff_lt_rpow ballotSizeBase_gt_one ballotLabelBase_pos).mpr
  rw [show (3:ℝ)=((3:Nat):ℝ) by norm_num,Real.rpow_natCast]
  norm_num [ballotSizeBase,ballotLabelBase]

theorem ballotLowerExponent_formula : ballotLowerExponent=
    (78*Real.log 3-88*Real.log 2)/(54*Real.log 3-68*Real.log 2) := by
  unfold ballotLowerExponent Real.logb ballotSizeBase ballotLabelBase
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num

theorem ballot_family_power_lower {g : ℝ} (hg : 0≤g) (hb : g<ballotLowerExponent)
    (C : ℝ) (hC : 0<C) :
    ∀ᶠ k : Nat in atTop, C*(size (ballotStress k)+1:ℝ)^g<recipeLength (ballotStress k) := by
  have growth : ballotSizeBase^g<ballotLabelBase :=
    (Real.lt_logb_iff_rpow_lt ballotSizeBase_gt_one ballotLabelBase_pos).mp hb
  exact ballotStress_power_lower hg (hb.trans ballotLowerExponent_lt_three).le growth C hC

theorem walkDyadicBase_gt_one : 1<walkDyadicBase := by
  have h : 1≤walkReplayRoot^2 := one_le_pow₀ walkReplayRoot_one_le
  unfold walkDyadicBase
  linarith

theorem walkUpperExponent_pos : 0<walkUpperExponent :=
  Real.logb_pos (by norm_num) walkDyadicBase_gt_one

theorem two_rpow_walkUpperExponent : (2:ℝ)^walkUpperExponent=walkDyadicBase :=
  Real.rpow_logb (by norm_num) (by norm_num) (by linarith [walkDyadicBase_gt_one])

theorem walkUpperExponent_formula : walkUpperExponent=(2/3:ℝ)*Real.logb 2 (35/4:ℝ) := by
  have basePos : 0<walkDyadicBase := lt_trans (by norm_num) walkDyadicBase_gt_one
  have eq := congrArg Real.log walkDyadicBase_cube
  have rational : (1225/16:ℝ)=(35/4:ℝ)^2 := by norm_num
  rw [rational,Real.log_pow,Real.log_pow] at eq
  unfold walkUpperExponent Real.logb
  have ln2 : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp
  linarith

/-- Uniform real-power upper bound for ALL legal targets of the old recipe. -/
theorem recipeLength_walk_real_upper {t : Tree} (ht : RankWAVL t) :
    (recipeLength t:ℝ)≤(17*walkDyadicBase)*(size t+1:ℝ)^walkUpperExponent := by
  let n := size t+1
  let d := n.log2+1
  have npos : n≠0 := by dsimp [n]; omega
  have hn : size t+1≤2^d := Nat.le_of_lt Nat.lt_log2_self
  have band : 2^d≤2*n := by
    have h := Nat.log2_self_le npos
    dsimp [d]
    rw [Nat.pow_succ]
    omega
  have base := recipeLength_walk_dyadic ht d hn
  have power : ((2:ℝ)^d)^walkUpperExponent=walkDyadicBase^d := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      mul_comm (d:ℝ) walkUpperExponent,Real.rpow_mul_natCast (by norm_num),
      two_rpow_walkUpperExponent]
  have br : (2:ℝ)^d≤2*(size t+1:ℝ) := by exact_mod_cast band
  have bound := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^d) br walkUpperExponent_pos.le
  rw [power,Real.mul_rpow (by norm_num) (by positivity),two_rpow_walkUpperExponent] at bound
  nlinarith

theorem LeftLiftConstruction.walk_real_upper {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (hc : LeftLiftConstruction target ops ev base costs) (ht : RankWAVL target) :
    (ops.length:ℝ)≤(17*walkDyadicBase)*(size target+1:ℝ)^walkUpperExponent := by
  rw [hc.exact_length]
  exact recipeLength_walk_real_upper ht

/-- The nonquadratic theorem has full genuine operation witnesses and the
existing legality/lifecycle/space witness, not only a static count model. -/
theorem ballot_actual_nonquadratic (C : ℝ) (hC : 0<C) :
    ∃ k ops ev base costs states, 0<k ∧ WAVL (ballotStress k) ∧
      LeftLiftConstruction (ballotStress k) ops ev base costs ∧
      OriginalSpaceWitness (ballotStress k) ops ev base costs states ∧
      C*(size (ballotStress k)+1:ℝ)^2<(ops.length:ℝ) := by
  obtain ⟨k,hk,large⟩ := ballotStress_exceeds_every_quadratic C hC
  have valid := ballotStress_wavl k hk
  obtain ⟨ops,ev,base,costs,states,hc,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨k,ops,ev,base,costs,states,hk,valid,hc,hw,by rwa [he]⟩

end
end WAVLTree
