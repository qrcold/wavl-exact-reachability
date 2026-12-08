import WAVLTree.SkewThresholdTargets

namespace WAVLTree

/-- The exact Pell transfer paid by a (1,1) context with one extra
threshold credit on the right. -/
def skewPell : Nat → Nat → Nat
  | 0, t => shiftBudget t
  | r+1, t => 3*skewPell r (t+1)+2*skewPell r t

theorem skewPell_tail (r t : Nat) :
    skewPell r (t+2) = 2*skewPell r (t+1)+skewPell r t := by
  induction r generalizing t with
  | zero => exact shiftBudget.eq_3 t
  | succ r ih =>
      have a := ih t
      have z := ih (t+1)
      simp only [skewPell, Nat.add_assoc, Nat.reduceAdd] at *
      omega

def skewCoeff : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 => let p := skewCoeff r; (2*p.1+3*p.2, 3*p.1+8*p.2)

def pellCoeff : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 => let p := pellCoeff r; (p.2,p.1+2*p.2)

theorem skewPell_add (r s t : Nat) :
    skewPell (r+s) t = (skewCoeff r).1*skewPell s t+
      (skewCoeff r).2*skewPell s (t+1) := by
  induction r generalizing t with
  | zero => simp [skewCoeff]
  | succ r ih =>
      rw [show r+1+s = (r+s)+1 by omega, skewPell, ih, ih,
        show t+1+1 = t+2 by omega, skewPell_tail]
      simp only [skewCoeff]; grind only

theorem pell_sequence_shift (f : Nat → Nat)
    (hf : ∀ t, f (t+2) = 2*f (t+1)+f t) (r t : Nat) :
    f (t+r) = (pellCoeff r).1*f t+(pellCoeff r).2*f (t+1) := by
  induction r generalizing t with
  | zero => simp [pellCoeff]
  | succ r ih =>
      rw [show t+(r+1) = (t+1)+r by omega, ih,
        show t+1+1 = t+2 by omega, hf]
      simp only [pellCoeff]; grind only

/-- An integer block with a strict gain; it is deliberately rounded
down from the exact transfer, not a fitted numerical exponent. -/
theorem skewPell_block_gain (r t : Nat) :
    12288*skewPell r (t+22) ≤ 80*skewPell (r+11) t := by
  rw [Nat.add_comm r 11, skewPell_add]
  rw [pell_sequence_shift (skewPell r) (skewPell_tail r) 22 t]
  have a : skewCoeff 11 = (6157949036,14866604079) := by decide
  have z : pellCoeff 22 = (38613965,93222358) := by decide
  rw [a,z]
  omega

theorem skewPell_iterated_gain (m t : Nat) :
    12288^m*shiftBudget (t+22*m) ≤ 80^m*skewPell (11*m) t := by
  induction m generalizing t with
  | zero => simp [skewPell]
  | succ m ih =>
      have a := Nat.mul_le_mul_left 12288 (ih (t+22))
      have z := Nat.mul_le_mul_left (80^m) (skewPell_block_gain (11*m) t)
      have e : t+22+22*m = t+22*(m+1) := by omega
      rw [e] at a
      have r : 11*m+11 = 11*(m+1) := by omega
      rw [r] at z
      simp only [Nat.pow_succ]
      grind only

theorem skewThreshold_energy_credit (r k j b d : Nat) (lo hi : Option Rat)
    (hd : d+r ≤ b) :
    skewPell r (2*k+b+1-d-r) ≤
      2^(j+r)*targetEnergyProfile (skewThreshold r k j b lo hi) 0 d := by
  induction r generalizing j d lo hi with
  | zero =>
      rw [skewThreshold, paddedThreshold_profile k j b d lo hi (by omega)]
      have credit := thresholdEnergy_credit k j (b-d)
      simpa only [skewPell, Nat.add_zero, Nat.sub_zero,
        show 2*k+b+1-d = 2*k+(b-d)+1 by omega] using credit
  | succ r ih =>
      have a := ih j d lo (some (freshAux lo hi)) (by omega)
      have z := ih (j+1) d (some (freshAux lo hi)) hi (by omega)
      have v := ih j (d+1) lo (some (freshAux lo hi)) (by omega)
      rw [skewThreshold_profile_step r k j b d lo hi (by omega), skewPell]
      have left : 2*k+b+1-d-(r+1)+1 = 2*k+b+1-d-r := by omega
      have cutEq : 2*k+b+1-d-(r+1) = 2*k+b+1-(d+1)-r := by omega
      rw [left, cutEq]
      have scaled := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 a) z)
        (Nat.mul_le_mul_left 2 v)
      rw [show j+1+r = (j+r)+1 by omega, Nat.pow_succ] at scaled
      rw [show j+(r+1) = (j+r)+1 by omega, Nat.pow_succ]
      grind only

theorem skewThreshold_slots_upper (r k j b : Nat) (lo hi : Option Rat) :
    3^(j+r)*(size (skewThreshold r k j b lo hi)+1) ≤
      3^(j+r)*2^(k+b+r+1)+2^(b+1)*4^(k+r) := by
  induction r generalizing j lo hi with
  | zero =>
      rw [skewThreshold, paddedThreshold_slots]
      have bound := Nat.mul_le_mul_left (2^b) (thresholdSlots_upper k j)
      simp only [Nat.add_zero, Nat.pow_succ, Nat.pow_add]
      simp only [Nat.pow_succ] at bound
      grind only
  | succ r ih =>
      have a := Nat.mul_le_mul_left 3 (ih j lo (some (freshAux lo hi)))
      have z := ih (j+1) (some (freshAux lo hi)) hi
      simp only [skewThreshold, size]
      have jr : j+1+r = (j+r)+1 := by omega
      have kb : k+b+(r+1)+1 = (k+b+r+1)+1 := by omega
      have kr : k+(r+1) = (k+r)+1 := by omega
      rw [jr, Nat.pow_succ] at z
      rw [show j+(r+1) = (j+r)+1 by omega, kb, kr,
        Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      clear ih
      simp only [Nat.pow_succ] at a z ⊢
      grind only

theorem skewThreshold_slots_lower (r k j b : Nat) (lo hi : Option Rat) :
    2^(b+r) ≤ size (skewThreshold r k j b lo hi)+1 := by
  induction r generalizing j lo hi with
  | zero =>
      rw [skewThreshold, paddedThreshold_slots, Nat.add_zero]
      have slots : 1 ≤ thresholdSlots k j := by
        rw [← thresholdTree_size k j none none]; omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^b) slots
  | succ r ih =>
      have a := ih j lo (some (freshAux lo hi))
      have z := ih (j+1) (some (freshAux lo hi)) hi
      simp only [skewThreshold, size]
      rw [show b+(r+1) = (b+r)+1 by omega, Nat.pow_succ]
      omega

end WAVLTree
