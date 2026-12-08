import WAVLTree.ReplayBandGrid
import Mathlib.Analysis.SpecificLimits.Normed

namespace WAVLTree
noncomputable section
open Finset

def replayGeometricSquare (r : ℝ) : ℝ := ∑' n : Nat,((n:ℝ)+1)^2*r^n

theorem replayGeometricSquare_summable (r : ℝ) (rp : 0≤r) (small : r<1) :
    Summable (fun n : Nat => ((n:ℝ)+1)^2*r^n) := by
  have norm : ‖r‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg rp] using small
  have square := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 2 norm
  have linear := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 norm
  have plain := summable_geometric_of_norm_lt_one norm
  apply ((square.add (Summable.mul_left 2 linear)).add plain).congr
  intro n
  ring

theorem replayGeometricSquare_partial (r : ℝ) (rp : 0≤r) (small : r<1) (S : Finset Nat) :
    (∑ n∈S,((n:ℝ)+1)^2*r^n)≤replayGeometricSquare r :=
  Summable.sum_le_tsum S (fun n hn => by positivity) (replayGeometricSquare_summable r rp small)

theorem replayGeometricSquare_positive (r : ℝ) (rp : 0≤r) (small : r<1) : 0<replayGeometricSquare r := by
  have finiteBound := replayGeometricSquare_partial r rp small {0}
  norm_num at finiteBound
  linarith only [finiteBound]

theorem replayGeometricSquare_cube (S : Finset Nat) (f : Nat→ℝ) :
    (∑ a∈S,∑ b∈S,∑ c∈S,f a*f b*f c)=(∑ a∈S,f a)^3 := by
  simp_rw [←mul_sum,←sum_mul]
  rw [←sum_mul_sum]
  ring

theorem StrictReplayCounts.total_product (C : StrictReplayCounts) :
    C.total+1≤(C.one+1)*(C.two+1)*(C.cover+1) := by
  unfold total
  nlinarith [Nat.zero_le (C.one*C.two),Nat.zero_le (C.one*C.cover),
    Nat.zero_le (C.two*C.cover),Nat.zero_le (C.one*C.two*C.cover)]

theorem strictReplayCounts_polynomial_budget (C : StrictReplayCounts) :
    (C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2)≤
      (criticalStrictCreditBound+2)*((C.one:ℝ)+1)^2*((C.two:ℝ)+1)^2*((C.cover:ℝ)+1)^2 := by
  let P : ℝ := ((C.one:ℝ)+1)*((C.two:ℝ)+1)*((C.cover:ℝ)+1)
  have card : (C.below.card:ℝ)≤P := by dsimp [P]; exact_mod_cast C.below_card
  have total : (C.total:ℝ)+1≤P := by dsimp [P]; exact_mod_cast C.total_product
  have D := critical_strict_credits_bounded.1.le
  have n : 0≤(C.total:ℝ) := by positivity
  have affine : criticalStrictCreditBound*C.total+2≤(criticalStrictCreditBound+2)*((C.total:ℝ)+1) := by
    nlinarith only [D,n]
  have bigger := mul_le_mul_of_nonneg_left total (show 0≤criticalStrictCreditBound+2 by linarith)
  have cost := affine.trans bigger
  have paid := mul_le_mul card cost (by positivity : 0≤criticalStrictCreditBound*C.total+2)
    (by dsimp [P]; positivity : 0≤P)
  dsimp [P] at paid
  nlinarith only [paid]

/-- Fixed strict-step geometric loss pays the number of exact count classes
and every polynomial factor left by the shared local path budget. -/
theorem strictReplayCounts_geometric_budget (r : ℝ) (rp : 0≤r) (small : r<1) (N : Nat) :
    (∑ C∈(replayAllCounts N).below,r^C.total*(C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2))≤
      (criticalStrictCreditBound+2)*(replayGeometricSquare r)^3 := by
  have pointwise (C : StrictReplayCounts) :
      r^C.total*(C.below.card:ℝ)*(criticalStrictCreditBound*C.total+2)≤
        (criticalStrictCreditBound+2)*
          ((((C.one:ℝ)+1)^2*r^C.one)*(((C.two:ℝ)+1)^2*r^C.two)*(((C.cover:ℝ)+1)^2*r^C.cover)) := by
    have paid := mul_le_mul_of_nonneg_left (strictReplayCounts_polynomial_budget C) (pow_nonneg rp C.total)
    simp only [StrictReplayCounts.total,pow_add] at paid ⊢
    nlinarith only [paid]
  have paid := sum_le_sum (s:=(replayAllCounts N).below) (fun C hC => pointwise C)
  have reindex :
      (∑ C∈(replayAllCounts N).below,
        ((((C.one:ℝ)+1)^2*r^C.one)*(((C.two:ℝ)+1)^2*r^C.two)*(((C.cover:ℝ)+1)^2*r^C.cover)))=
      (∑ a∈range (N+1),∑ b∈range (N+1),∑ c∈range (N+1),
        (((a:ℝ)+1)^2*r^a)*(((b:ℝ)+1)^2*r^b)*(((c:ℝ)+1)^2*r^c)) := by
    unfold StrictReplayCounts.below replayAllCounts
    rw [sum_image]
    · change (∑ x∈((range (N+1)) ×ˢ (range (N+1))) ×ˢ (range (N+1)),
        (((x.1.1:ℝ)+1)^2*r^x.1.1)*(((x.1.2:ℝ)+1)^2*r^x.1.2)*(((x.2:ℝ)+1)^2*r^x.2))=_
      rw [sum_product' ((range (N+1)) ×ˢ (range (N+1))) (range (N+1))
        (fun ab c => (((ab.1:ℝ)+1)^2*r^ab.1)*(((ab.2:ℝ)+1)^2*r^ab.2)*(((c:ℝ)+1)^2*r^c))]
      exact sum_product' (range (N+1)) (range (N+1))
        (fun a b => ∑ c∈range (N+1),(((a:ℝ)+1)^2*r^a)*(((b:ℝ)+1)^2*r^b)*(((c:ℝ)+1)^2*r^c))
    · rintro ⟨⟨a,b⟩,c⟩ hx ⟨⟨d,e⟩,f⟩ hy equal
      simp only [StrictReplayCounts.mk.injEq] at equal
      rcases equal with ⟨rfl,rfl,rfl⟩
      rfl
  rw [←mul_sum,reindex,replayGeometricSquare_cube] at paid
  have finiteBound := replayGeometricSquare_partial r rp small (range (N+1))
  have positive : 0≤∑ a∈range (N+1),((a:ℝ)+1)^2*r^a := sum_nonneg (fun a ha => by positivity)
  have cube := pow_le_pow_left₀ positive finiteBound 3
  have final := mul_le_mul_of_nonneg_left cube (show 0≤criticalStrictCreditBound+2 by linarith [critical_strict_credits_bounded.1])
  exact paid.trans final

end
end WAVLTree
