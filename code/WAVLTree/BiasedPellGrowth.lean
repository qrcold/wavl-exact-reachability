import WAVLTree.BiasedThresholdTargets

namespace WAVLTree

def biasedPell : Nat → Nat → Nat
  | 0, t => shiftBudget t
  | r+1, t => 4*biasedPell r (t+1)+biasedPell r t

def biasedCoeff : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 => let p := biasedCoeff r; (p.1+4*p.2,4*p.1+9*p.2)

theorem biasedPell_tail (r t : Nat) :
    biasedPell r (t+2) = 2*biasedPell r (t+1)+biasedPell r t := by
  induction r generalizing t with
  | zero => exact shiftBudget.eq_3 t
  | succ r ih =>
      have a := ih t
      have z := ih (t+1)
      simp only [biasedPell, Nat.add_assoc, Nat.reduceAdd] at *
      omega

theorem biasedPell_add (r s t : Nat) :
    biasedPell (r+s) t = (biasedCoeff r).1*biasedPell s t+
      (biasedCoeff r).2*biasedPell s (t+1) := by
  induction r generalizing t with
  | zero => simp [biasedCoeff]
  | succ r ih =>
      rw [show r+1+s = (r+s)+1 by omega, biasedPell, ih, ih,
        show t+1+1 = t+2 by omega, biasedPell_tail]
      simp only [biasedCoeff]; grind only

set_option maxRecDepth 4096 in
theorem biasedPell_block_gain (r t : Nat) :
    2^171*biasedPell r (t+402) ≤ biasedPell (r+200) t := by
  rw [Nat.add_comm r 200, biasedPell_add]
  rw [pell_sequence_shift (biasedPell r) (biasedPell_tail r) 402 t]
  have a : 2^171*(pellCoeff 402).1 ≤ (biasedCoeff 200).1 := by decide
  have b : 2^171*(pellCoeff 402).2 ≤ (biasedCoeff 200).2 := by decide
  have sum := Nat.add_le_add (Nat.mul_le_mul_right (biasedPell r t) a)
    (Nat.mul_le_mul_right (biasedPell r (t+1)) b)
  simpa only [Nat.mul_add, Nat.mul_assoc] using sum

theorem biasedPell_iterated_gain (m t : Nat) :
    2^(171*m)*shiftBudget (t+402*m) ≤ biasedPell (200*m) t := by
  induction m generalizing t with
  | zero => simp [biasedPell]
  | succ m ih =>
      have a := Nat.mul_le_mul_left (2^171) (ih (t+402))
      have block := biasedPell_block_gain (200*m) t
      rw [show t+402+402*m = t+402*(m+1) by omega] at a
      rw [show 200*m+200 = 200*(m+1) by omega] at block
      have power : 2^(171*(m+1)) = 2^171*2^(171*m) := by
        rw [show 171*(m+1) = 171+171*m by omega, Nat.pow_add]
      rw [power]
      exact Nat.le_trans (by simpa only [Nat.mul_assoc] using a) block

theorem biasedThreshold_energy_credit (r k j c : Nat) (lo hi : Option Rat) :
    biasedPell r (2*k+c+1) ≤
      2^(j+2*r)*targetEnergyProfile (biasedThreshold r k j lo hi) c 0 := by
  induction r generalizing j c lo hi with
  | zero =>
      rw [biasedThreshold, threshold_positive_profile]
      simpa only [biasedPell, Nat.mul_zero, Nat.add_zero] using thresholdEnergy_credit k j c
  | succ r ih =>
      have a := Nat.mul_le_mul_left 4 (ih j (c+1) lo (some (freshAux lo hi)))
      have z := ih (j+2) c (some (freshAux lo hi)) hi
      rw [biasedThreshold_profile_step, biasedPell]
      rw [show 2*k+c+1+1 = 2*k+(c+1)+1 by omega]
      have eq : 2^(j+2*(r+1)) = 4*2^(j+2*r) := by
        rw [show j+2*(r+1) = 2+(j+2*r) by omega, Nat.pow_add]
      have zz : 2^(j+2+2*r) = 4*2^(j+2*r) := by
        rw [show j+2+2*r = 2+(j+2*r) by omega, Nat.pow_add]
      rw [zz] at z
      rw [eq]
      clear ih
      grind only

theorem biasedThreshold_slots_upper (r k j : Nat) (lo hi : Option Rat) :
    3^(j+2*r)*(size (biasedThreshold r k j lo hi)+1) ≤
      3^(j+2*r)*2^(k+r+1)+2*4^k*10^r := by
  induction r generalizing j lo hi with
  | zero => simpa only [biasedThreshold, thresholdTree_size, Nat.mul_zero,
      Nat.add_zero, Nat.pow_zero, Nat.mul_one] using thresholdSlots_upper k j
  | succ r ih =>
      have a := Nat.mul_le_mul_left 9 (ih j lo (some (freshAux lo hi)))
      have z := ih (j+2) (some (freshAux lo hi)) hi
      have jp : 3^(j+2*(r+1)) = 9*3^(j+2*r) := by
        rw [show j+2*(r+1) = 2+(j+2*r) by omega, Nat.pow_add]
      have jz : 3^(j+2+2*r) = 9*3^(j+2*r) := by
        rw [show j+2+2*r = 2+(j+2*r) by omega, Nat.pow_add]
      rw [jz] at z
      simp only [biasedThreshold, size]
      rw [jp, show k+(r+1)+1 = (k+r+1)+1 by omega, Nat.pow_succ, Nat.pow_succ]
      clear ih
      simp only [Nat.pow_succ] at a z ⊢
      grind only

theorem biasedThreshold_slots_lower (r k j : Nat) (lo hi : Option Rat) :
    2^r ≤ size (biasedThreshold r k j lo hi)+1 := by
  induction r generalizing j lo hi with
  | zero => simp
  | succ r ih =>
      have a := ih j lo (some (freshAux lo hi))
      have z := ih (j+2) (some (freshAux lo hi)) hi
      simp only [biasedThreshold, size, Nat.pow_succ]
      omega

end WAVLTree
