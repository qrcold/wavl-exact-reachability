import WAVLTree.CenteredIntervalMass

namespace WAVLTree
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

def centeredDualReverse (w : List Bool) : List Bool := w.reverse.map Bool.not

theorem centeredDualReverse_length (w : List Bool) : (centeredDualReverse w).length=w.length := by
  simp [centeredDualReverse]

theorem centeredDualReverse_involution (w : List Bool) : centeredDualReverse (centeredDualReverse w)=w := by
  simp [centeredDualReverse,List.map_reverse,List.map_map,Function.comp_def]

theorem centeredDualReverse_probability (p : ℝ) (w : List Bool) :
    centeredWordProbability (1-p) (centeredDualReverse w)=centeredWordProbability p w := by
  rw [centeredDualReverse,centeredWordProbability_dual,centeredWordProbability_reverse]

theorem centeredWordUniverse_dual_sum (p : ℝ) (n : Nat) (f : List Bool→ℝ) :
    (∑ w∈centeredWordUniverse n,centeredWordProbability p w*f (centeredDualReverse w))=
      ∑ w∈centeredWordUniverse n,centeredWordProbability (1-p) w*f w := by
  classical
  apply sum_bij (fun w _ => centeredDualReverse w)
  · intro w hw
    rw [centeredWordUniverse_mem,centeredDualReverse_length]
    exact (centeredWordUniverse_mem n w).mp hw
  · intro u hu v hv equal
    have h := congrArg centeredDualReverse equal
    simpa only [centeredDualReverse_involution] using h
  · intro w hw
    refine ⟨centeredDualReverse w,?_,centeredDualReverse_involution w⟩
    rw [centeredWordUniverse_mem,centeredDualReverse_length]
    exact (centeredWordUniverse_mem n w).mp hw
  · intro w hw
    rw [centeredDualReverse_probability]

theorem centeredWordUniverse_from_mass (p : ℝ) (hp : 0<p) (hp1 : p<1) (n : Nat) (b : ℝ) (bp : 0≤b) :
    (∑ w∈centeredWordUniverse n,centeredWordProbability p w*(if centeredWordFrom p b w then 1 else 0))=
      centeredSurvival p n b := by
  classical
  simp only [mul_ite,mul_one,mul_zero]
  rw [←sum_filter]
  have sets : (centeredWordUniverse n).filter (centeredWordFrom p b)=centeredWordPrefixes p n b := by
    ext w
    simp only [mem_filter,centeredWordUniverse_mem,centeredWordPrefixes_mem p hp n b bp]
  rw [sets,centeredWordPrefixes_mass p hp hp1 n b bp]

theorem centeredWordUniverse_three_split (p : ℝ) (a c d : Nat) (f : List Bool→ℝ) :
    (∑ w∈centeredWordUniverse (a+(c+d)),centeredWordProbability p w*f w)=
      ∑ u∈centeredWordUniverse a,centeredWordProbability p u*
        ∑ v∈centeredWordUniverse d,centeredWordProbability p v*
          ∑ z∈centeredWordUniverse c,centeredWordProbability p z*f (u++z++v) := by
  rw [centeredWordUniverse_weighted_split]
  apply sum_congr rfl
  intro u hu
  congr 1
  rw [centeredWordUniverse_weighted_split]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro z hz
  rw [List.append_assoc]
  ring

/-- Necessary first- and last-block legality and the exact middle count
interval, retaining the true starting and ending credits simultaneously. -/
theorem centeredThreeBlocks_conditions (p b y : ℝ) (W c : Nat) (u z v : List Bool)
    (zc : z.length=c) (good : centeredWordFrom p b (u++z++v))
    (ending : y≤b+centeredWordBalance p (u++z++v) ∧
      b+centeredWordBalance p (u++z++v)≤y+W) :
    centeredWordFrom p b u ∧ centeredWordFrom (1-p) (y+W) (centeredDualReverse v) ∧
      (b+centeredWordBalance p u+centeredWordBalance p v+p*c-y-W≤(z.count true:ℝ) ∧
       (z.count true:ℝ)≤b+centeredWordBalance p u+centeredWordBalance p v+p*c-y) := by
  have firstSplit := (centeredWordFrom_append p b u (z++v)).mp (by simpa only [List.append_assoc] using good)
  have lastSplit := (centeredWordFrom_append p (b+centeredWordBalance p u) z v).mp firstSplit.2
  have reverse := centeredWordFrom_reverse_dual p (b+centeredWordBalance p u+centeredWordBalance p z) v lastSplit.2
  have endpoint : b+centeredWordBalance p (u++z++v)=
      b+centeredWordBalance p u+centeredWordBalance p z+centeredWordBalance p v := by
    simp only [centeredWordBalance_append]
    ring
  have actualUpper : b+centeredWordBalance p u+centeredWordBalance p z+centeredWordBalance p v≤y+W := by
    rw [←endpoint]
    exact ending.2
  have reversed := centeredWordFrom_monotone (1-p) (centeredDualReverse v) actualUpper reverse
  refine ⟨firstSplit.1,reversed,?_⟩
  have balance := centeredWordBalance_count p z
  rw [zc] at balance
  rw [endpoint] at ending
  constructor <;> linarith only [ending.1,ending.2,balance]

end
end WAVLTree
