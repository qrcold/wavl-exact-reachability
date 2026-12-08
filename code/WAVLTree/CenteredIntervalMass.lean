import WAVLTree.CenteredWordUniverse

namespace WAVLTree
noncomputable section
open Finset

def criticalOrientation (p : ℝ) : Prop := p=criticalTheta ∨ p=1-criticalTheta

theorem criticalOrientation_bounds {p : ℝ} (hp : criticalOrientation p) : 0<p ∧ p<1 := by
  have h := criticalTheta_bounds
  rcases hp with rfl | rfl <;> constructor <;> linarith

theorem centeredBinomial_point_mass {p : ℝ} (hp : criticalOrientation p) (n k : Nat) :
    (n.choose k:ℝ)*p^k*(1-p)^(n-k)*Real.sqrt (n:ℝ)≤criticalBinomialGlobalConstant := by
  by_cases kn : k≤n
  · rcases hp with rfl | rfl
    · have sumN : k+(n-k)=n := by omega
      have sumR : (k:ℝ)+((n-k:Nat):ℝ)=(n:ℝ) := by exact_mod_cast sumN
      have bound := criticalBinomialMass_sqrt_global k (n-k)
      unfold criticalBinomialMass at bound
      rw [sumN,sumR] at bound
      exact bound
    · have sumN : (n-k)+k=n := by omega
      have sumR : ((n-k:Nat):ℝ)+(k:ℝ)=(n:ℝ) := by exact_mod_cast sumN
      have bound := criticalBinomialMass_sqrt_global (n-k) k
      unfold criticalBinomialMass at bound
      rw [sumN,sumR,Nat.choose_symm kn] at bound
      simpa only [sub_sub_cancel,mul_comm,mul_left_comm,mul_assoc] using bound
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact criticalBinomialGlobalConstant_positive.le

theorem nat_real_interval_card (n W : Nat) (a : ℝ) :
    ((range (n+1)).filter (fun k : Nat => a≤(k:ℝ) ∧ (k:ℝ)≤a+W)).card≤W+2 := by
  classical
  let S := (range (n+1)).filter (fun k : Nat => a≤(k:ℝ) ∧ (k:ℝ)≤a+W)
  let I := Finset.Icc ⌊a⌋ (⌊a⌋+(W:Int)+1)
  have inside : S.image (fun k : Nat => (k:Int))⊆I := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := (mem_filter.mp hk).2
    have lower := Int.floor_le a
    have upper := Int.lt_floor_add_one a
    have l : ((⌊a⌋:Int):ℝ)≤(k:ℝ) := by linarith
    have r : (k:ℝ)≤((⌊a⌋:Int):ℝ)+(W:ℝ)+1 := by linarith
    exact mem_Icc.mpr ⟨by exact_mod_cast l,by exact_mod_cast r⟩
  have injective : Function.Injective (fun k : Nat => (k:Int)) := by
    intro x y equal
    change (x:Int)=(y:Int) at equal
    exact_mod_cast equal
  have card := card_le_card inside
  rw [card_image_of_injective _ injective] at card
  have count : I.card=W+2 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  rw [count] at card
  exact card

/-- Any finite interval of endpoint counts contains only its actual
integer count classes. The bound includes both reversed orientations. -/
theorem centeredCountInterval_mass {p : ℝ} (hp : criticalOrientation p) (n W : Nat) (a : ℝ) :
    (∑ w∈(centeredWordUniverse n).filter (fun w => a≤(w.count true:ℝ) ∧ (w.count true:ℝ)≤a+W),
      centeredWordProbability p w)*Real.sqrt (n:ℝ)≤criticalBinomialGlobalConstant*(W+2) := by
  classical
  let property (k : Nat) := a≤(k:ℝ) ∧ (k:ℝ)≤a+W
  have grouped := centeredWordUniverse_count_sum p n (fun k => if property k then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at grouped
  rw [←sum_filter,←sum_filter] at grouped
  change (∑ w∈(centeredWordUniverse n).filter (fun w => property (w.count true)),centeredWordProbability p w)=
    ∑ k∈(range (n+1)).filter property,(n.choose k:ℝ)*p^k*(1-p)^(n-k) at grouped
  rw [grouped,sum_mul]
  have each := sum_le_sum (s:=(range (n+1)).filter property)
    (fun k _ => centeredBinomial_point_mass hp n k)
  simp only [sum_const,nsmul_eq_mul] at each
  have number := nat_real_interval_card n W a
  have numberR : (((range (n+1)).filter property).card:ℝ)≤W+2 := by exact_mod_cast number
  have scaled := mul_le_mul_of_nonneg_right numberR criticalBinomialGlobalConstant_positive.le
  nlinarith only [each,scaled]

end
end WAVLTree
