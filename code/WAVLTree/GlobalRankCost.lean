import WAVLTree.GlobalReplaySource

namespace WAVLTree
noncomputable section

/-- The original target's NIL/rank density, not predecessor energy. -/
def rankSlotDensity (t : Tree) : ℝ := (size t+1:ℝ)/(Real.sqrt 2)^level t

theorem rankSlotDensity_positive (t : Tree) : 0<rankSlotDensity t := by
  unfold rankSlotDensity
  positivity

theorem rankSlotDensity_ge_one {t : Tree} (ht : RankWAVL t) : 1≤rankSlotDensity t := by
  have rank := rankWAVL_sqrt_slots ht
  unfold rankSlotDensity
  apply (le_div_iff₀ (by positivity : 0<(Real.sqrt 2)^level t)).mpr
  simpa only [one_mul] using rank

theorem rankSlotDensity_nil : rankSlotDensity .nil=1 := by simp [rankSlotDensity,size,level]

theorem rankSlotDensity_scaled (t : Tree) (H : Nat) (levelBound : level t≤H) :
    ((Real.sqrt 2)^(H-level t))⁻¹*rankSlotDensity t=(size t+1:ℝ)/(Real.sqrt 2)^H := by
  have root : Real.sqrt (2:ℝ)≠0 := by positivity
  have decompose : (Real.sqrt 2)^H=(Real.sqrt 2)^level t*(Real.sqrt 2)^(H-level t) := by
    rw [←pow_add,Nat.add_sub_of_le levelBound]
  unfold rankSlotDensity
  rw [decompose]
  field_simp

private theorem inverse_sqrt_two_squared : ((Real.sqrt (2:ℝ))^2)⁻¹=(1:ℝ)/2 := by
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Each tabulated cost equals the actual original rank-edge cost. -/
theorem actualReplayEdges_rank_costs (key : Rat) (rank : Nat) (l r : Tree)
    (ht : RankWAVL (.node key rank l r)) :
    (actualReplayEdges key rank l r).1.rankCost=((Real.sqrt 2)^(rank+1-level l))⁻¹ ∧
      (actualReplayEdges key rank l r).2.rankCost=((Real.sqrt 2)^(rank+1-level r))⁻¹ := by
  cases ht with
  | node hl hr el er guard =>
    by_cases h22 : is22 (.node key rank l r)
    · have ld : rank+1-level l=2 := by have h:=h22.1; omega
      have rd : rank+1-level r=2 := by have h:=h22.2; omega
      simp [actualReplayEdges,h22,ReplayEdgeKind.rankCost,ld,rd,inverse_sqrt_two_squared]
    · by_cases h11 : level l=rank ∧ level r=rank
      · have ld : rank+1-level l=1 := by omega
        have rd : rank+1-level r=1 := by omega
        simp [actualReplayEdges,h22,h11,ReplayEdgeKind.rankCost,ld,rd]
      · by_cases left : level l=rank
        · have right : level r+2=rank+1 := by unfold edge at er; omega
          have rn : level r≠rank := by omega
          have ld : rank+1-level l=1 := by omega
          have rd : rank+1-level r=2 := by omega
          simp [actualReplayEdges,h22,h11,left,rn,ReplayEdgeKind.rankCost,ld,rd,inverse_sqrt_two_squared]
        · have ld : rank+1-level l=2 := by unfold edge at el; omega
          have right : level r=rank := by
            by_contra bad
            have h : is22 (.node key rank l r) := by unfold is22 edge at *; constructor <;> omega
            contradiction
          have rd : rank+1-level r=1 := by omega
          simp [actualReplayEdges,h22,h11,left,ReplayEdgeKind.rankCost,ld,rd,inverse_sqrt_two_squared]

/-- Exact simultaneous child budget on the REAL original target. -/
theorem rankSlotDensity_join (key : Rat) (rank : Nat) (l r : Tree)
    (ht : RankWAVL (.node key rank l r)) :
    rankSlotDensity (.node key rank l r)=
      (actualReplayEdges key rank l r).1.rankCost*rankSlotDensity l+
      (actualReplayEdges key rank l r).2.rankCost*rankSlotDensity r := by
  have ll : level l≤rank+1 := by cases ht with | node hl hr el er guard => unfold edge at el; omega
  have rr : level r≤rank+1 := by cases ht with | node hl hr el er guard => unfold edge at er; omega
  have costs := actualReplayEdges_rank_costs key rank l r ht
  rw [costs.1,costs.2,rankSlotDensity_scaled l (rank+1) ll,rankSlotDensity_scaled r (rank+1) rr]
  unfold rankSlotDensity
  rw [show level (.node key rank l r)=rank+1 from rfl]
  simp only [size,Nat.cast_add,Nat.cast_one]
  ring

/-- The old critical walk potential is precisely a power of the same
rank/NIL density, so its existing theorem remains the continuation bound. -/
theorem criticalTargetMass_rankSlotDensity (t : Tree) :
    criticalTargetMass t=(rankSlotDensity t)^criticalDensityPower := criticalTargetMass_density t

end
end WAVLTree
