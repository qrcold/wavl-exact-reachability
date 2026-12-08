import WAVLTree.ReplayLedgerEndpointIdentity

namespace WAVLTree
noncomputable section

theorem strictReplayEndpointMass_cutoff_local {t : Tree} (ht : RankWAVL t)
    (B n : Nat) (large : 2≤B) (later : B≤n) (C : StrictReplayCounts) (A y : ℝ) (W : Nat)
    (Ap : 0≤A) (small : A≤Real.sqrt (B/2:Nat)) (ending : 0≤y+A) :
    strictReplayEndpointMass t n C 0 A y W*((B:ℝ)*Real.sqrt (B:ℝ))≤
      4*strictReplayEndpointBudget C A y W*markedReplayRelativeBudget*Real.sqrt (rankSlotDensity t) := by
  let a := n/2
  let d := n-a
  have ap : 0<a := by dsimp [a]; omega
  have dp : 0<d := by dsimp [d,a]; omega
  have half : B≤2*d := by dsimp [d,a]; omega
  have ab : B/2≤a := Nat.div_le_div_right later
  have smalla : A≤Real.sqrt (a:ℝ) := small.trans (Real.sqrt_le_sqrt (by exact_mod_cast ab))
  have equality : a+d=n := by dsimp [d,a]; omega
  have localBound := strictReplayEndpointMass_joint_local ht a d ap dp C A y W Ap smalla ending
  rw [equality] at localBound
  have halfR : (B:ℝ)≤2*d := by exact_mod_cast half
  have rootB := Real.sq_sqrt (show 0≤(B:ℝ) by positivity)
  have rootd := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  have bp := Real.sqrt_nonneg (B:ℝ)
  have dpositive := Real.sqrt_nonneg (d:ℝ)
  have roots : Real.sqrt (B:ℝ)≤2*Real.sqrt (d:ℝ) := by
    nlinarith only [halfR,rootB,rootd,bp,dpositive]
  have scale : (B:ℝ)*Real.sqrt (B:ℝ)≤4*((d:ℝ)*Real.sqrt (d:ℝ)) := by
    have product := mul_le_mul halfR roots bp (by positivity : (0:ℝ)≤2*d)
    nlinarith only [product]
  have paid := mul_le_mul_of_nonneg_left scale (strictReplayEndpointMass_nonnegative t n C 0 A y W)
  nlinarith only [paid,localBound]

end
end WAVLTree
