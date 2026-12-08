import WAVLTree.CriticalBallotRates

namespace WAVLTree
noncomputable section
open Filter Topology

/-- Every smaller power is eventually exceeded by the same single legal
family. This is an endpoint-free statement; it does not erase log losses. -/
theorem criticalBallotStress_envelope_lower {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∀ᶠ d : Nat in atTop,
      C*(criticalSizeEnvelope d)^g<recipeLength (criticalBallotStress d) := by
  have inv : Tendsto (fun d : Nat => (d:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have constant : Tendsto (fun d : Nat => Real.log C/d) atTop (𝓝 (0:ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul (Real.log C)
  have gap := (criticalLogLengthEnvelope_rate.sub (criticalSizeEnvelope_rate.const_mul g)).sub constant
  have limitPos : 0<criticalPolynomialExponent*criticalSizeRate-g*criticalSizeRate-0 := by
    nlinarith [criticalSizeRate_pos]
  have positive := (tendsto_order.mp gap).1 0 limitPos
  filter_upwards [positive,criticalEndpointClasses_eventually,eventually_gt_atTop (0:Nat)] with d hd classes dpos
  have dp : (0:ℝ)<d := by exact_mod_cast dpos
  have gapForm : criticalLogLengthEnvelope d/(d:ℝ)-g*(Real.log (criticalSizeEnvelope d)/d)-Real.log C/d=
      (criticalLogLengthEnvelope d-g*Real.log (criticalSizeEnvelope d)-Real.log C)/d := by ring
  rw [gapForm] at hd
  have unscaled := (div_pos_iff_of_pos_right dp).mp hd
  have lower := criticalBallotStress_log_lower d classes.1 classes.2.1 classes.2.2
  change criticalLogLengthEnvelope d≤Real.log (recipeLength (criticalBallotStress d)) at lower
  have logFinal : Real.log (C*(criticalSizeEnvelope d)^g)<
      Real.log (recipeLength (criticalBallotStress d)) := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (criticalSizeEnvelope_pos d) g).ne',
      Real.log_rpow (criticalSizeEnvelope_pos d)]
    linarith
  have lengthEq := recipeLength_deletion_labels (criticalBallotStress_wavl d dpos).1
  have nonempty : 0<size (criticalBallotStress d) := by simp [criticalBallotStress,size]
  have lengthPos : (0:ℝ)<recipeLength (criticalBallotStress d) := by
    have hn : 0<recipeLength (criticalBallotStress d) := by omega
    exact_mod_cast hn
  exact (Real.log_lt_log_iff (mul_pos hC (Real.rpow_pos_of_pos (criticalSizeEnvelope_pos d) g)) lengthPos).mp logFinal

theorem criticalBallotStress_power_lower {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∀ᶠ d : Nat in atTop,
      C*(size (criticalBallotStress d)+1:ℝ)^g<recipeLength (criticalBallotStress d) := by
  filter_upwards [criticalBallotStress_envelope_lower hg hgc C hC] with d hd
  have sizeBound := criticalBallotStress_size d
  change (size (criticalBallotStress d)+1:ℝ)≤criticalSizeEnvelope d at sizeBound
  have raised := Real.rpow_le_rpow (by positivity) sizeBound hg
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left raised hC.le) hd

/-- The critical power is the exact infimum of uniform polynomial exponents
for the unchanged recipe. This does not assert a pure-power Theta law. -/
theorem no_uniform_power_below_critical {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) :
    ¬∃ C : ℝ, 0<C ∧ ∀ t : Tree, WAVL t →
      (recipeLength t:ℝ)≤C*(size t+1:ℝ)^g := by
  rintro ⟨C,hC,bound⟩
  obtain ⟨d,large,hd⟩ := ((criticalBallotStress_power_lower hg hgc C hC).and
    (eventually_gt_atTop (0:Nat))).exists
  have upper := bound _ (criticalBallotStress_wavl d hd)
  linarith

theorem critical_actual_power_lower {g : ℝ} (hg : 0≤g)
    (hgc : g<criticalPolynomialExponent) (C : ℝ) (hC : 0<C) :
    ∃ d ops ev base costs states, 0<d ∧ WAVL (criticalBallotStress d) ∧
      LeftLiftConstruction (criticalBallotStress d) ops ev base costs ∧
      OriginalSpaceWitness (criticalBallotStress d) ops ev base costs states ∧
      C*(size (criticalBallotStress d)+1:ℝ)^g<(ops.length:ℝ) := by
  obtain ⟨d,large,hd⟩ := ((criticalBallotStress_power_lower hg hgc C hC).and
    (eventually_gt_atTop (0:Nat))).exists
  have valid := criticalBallotStress_wavl d hd
  obtain ⟨ops,ev,base,costs,states,hc,hw,he⟩ := wavl_exact_recipe_length valid
  exact ⟨d,ops,ev,base,costs,states,hd,valid,hc,hw,by rwa [he]⟩

end
end WAVLTree
