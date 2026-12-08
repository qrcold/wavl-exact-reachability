import WAVLTree.ReplayAntidiagonalInt

namespace WAVLTree
noncomputable section
open Finset

def replayBandLeftCount (C : StrictReplayCounts) (A : ℝ) (j d : Nat) : Nat :=
  ⌊(1-criticalTheta)*(d:ℝ)-C.credit-A+j⌋₊

def replayBandKernel (C : StrictReplayCounts) (A : ℝ) (j : Nat) (H : Int) (d : Nat) : ℝ :=
  replayKernel criticalTilt (replayBandLeftCount C A j d) (H-d-C.rankCharge)+
    replayKernel criticalTilt (replayBandLeftCount C A j d+1) (H-d-C.rankCharge)

theorem centeredWordBalance_left_count (w : List Bool) :
    centeredWordBalance criticalTheta w=(w.count false:ℝ)-(1-criticalTheta)*w.length := by
  have count : (w.count false:ℝ)+(w.count true:ℝ)=w.length := by exact_mod_cast bool_count_total w
  rw [centeredWordBalance_count]
  nlinarith only [count]

theorem replayBandLeftCount_covers (v : ReplaySourceData) (C : StrictReplayCounts) (A : ℝ) (j d : Nat)
    (counts : v.counts=C) (length : v.word.length=d)
    (lower : -A+j≤v.endCredit) (upper : v.endCredit≤-A+j+1) :
    v.word.count false=replayBandLeftCount C A j d ∨
      v.word.count false=replayBandLeftCount C A j d+1 := by
  let base : ℝ := (1-criticalTheta)*(d:ℝ)-C.credit-A+j
  have balance : v.endCredit=(v.word.count false:ℝ)-(1-criticalTheta)*d+C.credit := by
    rw [ReplaySourceData.endCredit,counts,centeredWordBalance_left_count,length]
  have low : base≤(v.word.count false:ℝ) := by dsimp [base]; linarith only [balance,lower]
  have hi : (v.word.count false:ℝ)≤base+1 := by dsimp [base]; linarith only [balance,upper]
  have floorLo : ⌊base⌋₊≤v.word.count false := Nat.floor_le_of_le low
  have floorHi := Nat.lt_floor_add_one base
  have countHi : (v.word.count false:ℝ)<(⌊base⌋₊:ℝ)+2 := by linarith only [hi,floorHi]
  have countNat : v.word.count false<⌊base⌋₊+2 := by exact_mod_cast countHi
  change v.word.count false=⌊base⌋₊ ∨v.word.count false=⌊base⌋₊+1
  omega

theorem replayBandKernel_dominates (v : ReplaySourceData) (C : StrictReplayCounts) (A : ℝ) (j d : Nat) (H : Int)
    (counts : v.counts=C) (length : v.word.length=d)
    (lower : -A+j≤v.endCredit) (upper : v.endCredit≤-A+j+1) :
    replayKernel criticalTilt (v.word.count false) (H-(v.word.length+v.counts.rankCharge:Nat))≤
      replayBandKernel C A j H d := by
  have cases := replayBandLeftCount_covers v C A j d counts length lower upper
  have index : H-(v.word.length+v.counts.rankCharge:Nat)=H-(d:Int)-(C.rankCharge:Int) := by
    rw [length,counts]
    push_cast
    ring
  rw [index]
  rcases cases with left | right
  · rw [left]
    unfold replayBandKernel
    linarith [replayKernel_nonneg criticalTilt criticalTilt_pos (replayBandLeftCount C A j d+1) (H-d-C.rankCharge)]
  · rw [right]
    unfold replayBandKernel
    linarith [replayKernel_nonneg criticalTilt criticalTilt_pos (replayBandLeftCount C A j d) (H-d-C.rankCharge)]

theorem replayBandKernel_nonnegative (C : StrictReplayCounts) (A : ℝ) (j d : Nat) (H : Int) :
    0≤replayBandKernel C A j H d :=
  add_nonneg (replayKernel_nonneg _ criticalTilt_pos _ _) (replayKernel_nonneg _ criticalTilt_pos _ _)

/-- All actual depths in one endpoint band share at most TWO kernel units.
This replaces summing an independent local maximum at every depth. -/
theorem replayBandKernel_sum (C : StrictReplayCounts) (A : ℝ) (j B N : Nat) (H : Int) :
    (∑ i∈range (N+1),replayBandKernel C A j H (B+i))≤2 := by
  have monotone (i : Nat) : replayBandLeftCount C A j (B+i)≤replayBandLeftCount C A j (B+(i+1)) := by
    apply Nat.floor_mono
    have q : 0≤1-criticalTheta := by linarith [criticalTheta_bounds.2]
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith only [q]
  have first := replayKernel_antidiagonal_int_sum criticalTilt criticalTilt_pos
    (fun i => replayBandLeftCount C A j (B+i)) (fun i => H-(B+i:Nat)-C.rankCharge) N
    (fun i hi => monotone i) (by intro i hi; push_cast; omega)
  have second := replayKernel_antidiagonal_int_sum criticalTilt criticalTilt_pos
    (fun i => replayBandLeftCount C A j (B+i)+1) (fun i => H-(B+i:Nat)-C.rankCharge) N
    (fun i hi => Nat.succ_le_succ (monotone i)) (by intro i hi; push_cast; omega)
  simp only [replayBandKernel,sum_add_distrib]
  linarith only [first,second]

end
end WAVLTree
