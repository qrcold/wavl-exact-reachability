import WAVLTree.BallotSize
import WAVLTree.BinomialMeanBound

namespace WAVLTree

theorem ballotStress_recipe_original (k : Nat) (hk : 0<k) :
    2*(targetLabelParts
      (ballotTarget (35*k) (27*k) 0 none (some (freshAux none none))) 1 0).1≤
      recipeLength (ballotStress k) := by
  have valid := (ballotStress_wavl k hk).1
  have len := recipeLength_deletion_labels valid
  have root := restore_labels_target_partition (freshAux none none) (35*k+1)
    (ballotTarget (35*k) (27*k) 0 none (some (freshAux none none)))
    (ballotFill (35*k) (some (freshAux none none)) none)
  change restoreDeletionLabels (ballotStress k)=_ at root
  have root22 := ballotStress_root22 k
  simp only [ballotStress] at root22
  rw [ite_eq_left root22] at root
  omega

theorem ballotStress_recipe_binomial (k : Nat) (hk : 0<k) :
    2*((27*k).choose (3*k)*(24*k).choose (8*k))≤
      (27*k+1)*recipeLength (ballotStress k) := by
  have a := ballotCore_original_labels k hk none (some (freshAux none none))
  have b := Nat.mul_le_mul_left (27*k+1) (ballotStress_recipe_original k hk)
  nlinarith

theorem ballot_binomial_product_lower (k : Nat) (hk : 0<k) :
    3^(78*k)≤(27*k+1)*(24*k+1)*
      ((27*k).choose (3*k)*(24*k).choose (8*k))*2^(88*k) := by
  have a := binomial_scaled_mean_lower 3 24 k (by decide) hk
  have b := binomial_scaled_mean_lower 8 16 k (by decide) hk
  norm_num only [Nat.reduceAdd] at a b
  have m := Nat.mul_le_mul_left ((27*k+1)*(27*k).choose (3*k)*3^(3*k)) b
  have total : 27^(27*k)≤(27*k+1)*(24*k+1)*
      ((27*k).choose (3*k)*(24*k).choose (8*k))*3^(3*k)*(8^(8*k)*16^(16*k)) := by
    nlinarith
  have ex1 : 27^(27*k)=3^(78*k)*3^(3*k) := by
    rw [show (27:Nat)=3^3 by decide,←pow_mul,←pow_add]
    congr 1; omega
  have ex2 : 8^(8*k)*16^(16*k)=2^(88*k) := by
    rw [show (8:Nat)=2^3 by decide,show (16:Nat)=2^4 by decide,←pow_mul,←pow_mul,←pow_add]
    congr 1; omega
  rw [ex1,ex2] at total
  have scaled : 3^(78*k)*3^(3*k)≤
      ((27*k+1)*(24*k+1)*((27*k).choose (3*k)*(24*k).choose (8*k))*2^(88*k))*3^(3*k) := by
    nlinarith
  exact Nat.le_of_mul_le_mul_right scaled (by positivity)

/-- A lower bound for the length of the existing recipe, not a shortest
reachability-distance bound and not a machine-time bound. -/
theorem ballotStress_discrete_length (k : Nat) (hk : 0<k) :
    3^(78*k)≤(27*k+1)^2*(24*k+1)*recipeLength (ballotStress k)*2^(88*k) := by
  have lower := ballot_binomial_product_lower k hk
  have labels := ballotStress_recipe_binomial k hk
  have lo : (27*k).choose (3*k)*(24*k).choose (8*k)≤
      (27*k+1)*recipeLength (ballotStress k) := by omega
  have scaled := Nat.mul_le_mul_left ((27*k+1)*(24*k+1)*2^(88*k)) lo
  nlinarith

noncomputable section

theorem ballotStress_real_length (k : Nat) (hk : 0<k) :
    ballotLabelBase^k≤(27*k+1:ℝ)^2*(24*k+1:ℝ)*recipeLength (ballotStress k) := by
  have h := ballotStress_discrete_length k hk
  unfold ballotLabelBase
  rw [div_pow,←pow_mul,←pow_mul]
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^(88*k))).mpr
  exact_mod_cast h

theorem LeftLiftConstruction.ballotStress_length {k : Nat} (hk : 0<k)
    {ops : List Operation} {ev : List Event} {base : Tree} {costs : List Nat}
    (hc : LeftLiftConstruction (ballotStress k) ops ev base costs) :
    ballotLabelBase^k≤(27*k+1:ℝ)^2*(24*k+1:ℝ)*ops.length := by
  rw [hc.exact_length]
  exact ballotStress_real_length k hk

end
end WAVLTree
