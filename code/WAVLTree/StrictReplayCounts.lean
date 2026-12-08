import WAVLTree.StrictReplayWordLegality

namespace WAVLTree
noncomputable section
open Finset

def StrictReplayCounts.credit (C : StrictReplayCounts) : ℝ :=
  ((C.one:ℝ)+2*C.two)*(criticalTheta-1)+(C.cover:ℝ)*criticalCoverCredit
def StrictReplayCounts.rankCharge (C : StrictReplayCounts) : Nat := C.one+2*C.two+C.cover

theorem StrictReplayCounts.credit_nonpositive (C : StrictReplayCounts) : C.credit≤0 := by
  have theta : criticalTheta-1≤0 := by linarith [criticalTheta_bounds.2]
  have cover := criticalCoverCredit_negative.le
  unfold credit
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) theta)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) cover)

theorem StrictReplayCounts.consume_components {C D : StrictReplayCounts} {edge : ReplayEdgeKind}
    (consumed : C.consume edge=some D) : D.one≤C.one ∧ D.two≤C.two ∧ D.cover≤C.cover := by
  cases edge <;> simp only [consume] at consumed
  · contradiction
  · split at consumed
    · contradiction
    · cases consumed; simp
  · split at consumed
    · contradiction
    · cases consumed; simp
  · split at consumed
    · contradiction
    · cases consumed; simp

theorem StrictReplayCounts.consume_credit {C D : StrictReplayCounts} {edge : ReplayEdgeKind}
    (consumed : C.consume edge=some D) : C.credit=edge.credit+D.credit := by
  cases edge with
  | eligibleLeft => simp [consume] at consumed
  | plainOne =>
    simp only [consume] at consumed
    split at consumed
    · contradiction
    · rename_i positive
      cases consumed
      have sub : ((C.one-1:Nat):ℝ)=(C.one:ℝ)-1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (show 1≤C.one by omega) : ((C.one-1:Nat):ℝ)=(C.one:ℝ)-(1:Nat))
      simp only [credit,ReplayEdgeKind.credit]
      rw [sub]
      ring
  | plainTwo =>
    simp only [consume] at consumed
    split at consumed
    · contradiction
    · rename_i positive
      cases consumed
      have sub : ((C.two-1:Nat):ℝ)=(C.two:ℝ)-1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (show 1≤C.two by omega) : ((C.two-1:Nat):ℝ)=(C.two:ℝ)-(1:Nat))
      simp only [credit,ReplayEdgeKind.credit]
      rw [sub]
      ring
  | coveredLeft =>
    simp only [consume] at consumed
    split at consumed
    · contradiction
    · rename_i positive
      cases consumed
      have sub : ((C.cover-1:Nat):ℝ)=(C.cover:ℝ)-1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (show 1≤C.cover by omega) : ((C.cover-1:Nat):ℝ)=(C.cover:ℝ)-(1:Nat))
      simp only [credit,ReplayEdgeKind.credit]
      rw [sub]
      ring

def StrictReplayCounts.below (C : StrictReplayCounts) : Finset StrictReplayCounts :=
  (((range (C.one+1)) ×ˢ (range (C.two+1))) ×ˢ (range (C.cover+1))).image
    (fun q => ⟨q.1.1,q.1.2,q.2⟩)

theorem StrictReplayCounts.below_mem (C D : StrictReplayCounts) :
    D∈C.below ↔D.one≤C.one ∧ D.two≤C.two ∧ D.cover≤C.cover := by
  constructor
  · intro member
    obtain ⟨⟨⟨a,b⟩,c⟩,mem,equal⟩ := mem_image.mp member
    obtain ⟨ab,cover⟩ := mem_product.mp mem
    obtain ⟨one,two⟩ := mem_product.mp ab
    rw [←equal]
    change a≤C.one ∧ b≤C.two ∧ c≤C.cover
    simp only [mem_range] at one two cover
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨one,two,cover⟩
    apply mem_image.mpr
    refine ⟨((D.one,D.two),D.cover),?_,?_⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simpa using Nat.lt_succ_of_le one),
        mem_range.mpr (by simpa using Nat.lt_succ_of_le two)⟩,
        mem_range.mpr (by simpa using Nat.lt_succ_of_le cover)⟩
    · cases D
      rfl

theorem StrictReplayCounts.self_mem_below (C : StrictReplayCounts) : C∈C.below :=
  (below_mem C C).mpr ⟨le_rfl,le_rfl,le_rfl⟩

theorem StrictReplayCounts.below_mono {C D : StrictReplayCounts}
    (one : D.one≤C.one) (two : D.two≤C.two) (cover : D.cover≤C.cover) : D.below⊆C.below := by
  intro F member
  obtain ⟨f1,f2,f3⟩ := (below_mem D F).mp member
  exact (below_mem C F).mpr ⟨f1.trans one,f2.trans two,f3.trans cover⟩

theorem StrictReplayCounts.below_card (C : StrictReplayCounts) :
    C.below.card≤(C.one+1)*(C.two+1)*(C.cover+1) := by
  have image := card_image_le (s:=((range (C.one+1)) ×ˢ (range (C.two+1))) ×ˢ (range (C.cover+1)))
    (f:=fun q : (Nat×Nat)×Nat => (⟨q.1.1,q.1.2,q.2⟩:StrictReplayCounts))
  simpa only [below,card_product,card_range] using image

end
end WAVLTree
