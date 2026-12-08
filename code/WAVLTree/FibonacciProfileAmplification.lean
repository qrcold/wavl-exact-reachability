import WAVLTree.ProfileTruncationError

namespace WAVLTree

def profileFib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | h+2 => profileFib (h+1)+profileFib h

def fibonacciTarget : Nat → Tree
  | 0 => .nil
  | 1 => .node 0 0 .nil .nil
  | h+2 => .node 0 (h+1) (fibonacciTarget (h+1)) (fibonacciTarget h)

theorem fibonacciTarget_level (h : Nat) : level (fibonacciTarget h) = h := by
  cases h with
  | zero => rfl
  | succ h => cases h <;> rfl

theorem fibonacciTarget_valid (h : Nat) : RankAVL (fibonacciTarget h) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => exact .nil
      | succ h =>
          cases h with
          | zero => exact .node .nil .nil (.inl rfl) (.inl rfl) (.inl rfl)
          | succ h =>
              apply RankAVL.node (ih (h+1) (by omega)) (ih h (by omega))
              · unfold edge; rw [fibonacciTarget_level]; exact .inl rfl
              · unfold edge; rw [fibonacciTarget_level]; exact .inr rfl
              · rw [fibonacciTarget_level]; exact .inl rfl

theorem fibonacciTarget_slots (h : Nat) : size (fibonacciTarget h)+1 = fibRank h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => rfl
      | succ h =>
          cases h with
          | zero => rfl
          | succ h =>
              have a := ih (h+1) (by omega)
              have b := ih h (by omega)
              change size (fibonacciTarget (h+1))+size (fibonacciTarget h)+1+1 = _
              rw [fibRank]; omega

theorem profileFib_shift (h : Nat) : profileFib (h+2) = fibRank h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => rfl
      | succ h =>
          cases h with
          | zero => rfl
          | succ h =>
              rw [profileFib, ih (h+1) (by omega), ih h (by omega)]; rfl

theorem profileFib_step (h : Nat) : profileFib h ≤ profileFib (h+1) := by
  cases h with
  | zero => decide
  | succ h => rw [profileFib]; omega

theorem profileFib_two_step (h : Nat) (hp : 0 < h) :
    2*profileFib h+profileFib (h-1) = profileFib (h+2) := by
  cases h with
  | zero => omega
  | succ h =>
      have e : profileFib (h+2) = profileFib (h+1)+profileFib h := rfl
      have f : profileFib (h+3) = profileFib (h+2)+profileFib (h+1) := rfl
      simp only [Nat.add_one_sub_one, Nat.add_assoc, Nat.reduceAdd]; omega

theorem fibonacciTarget_truncate (h : Nat) :
    RankShape (truncate (fibonacciTarget h)) (fibonacciTarget (h-1)) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => exact .nil
      | succ h =>
          cases h with
          | zero => exact .nil
          | succ h =>
              simp only [fibonacciTarget]
              rw [truncate_node_pos (by omega)]
              have a := ih (h+1) (by omega)
              have b := ih h (by omega)
              cases h with
              | zero => exact .node a b
              | succ h => exact .node a b

theorem fibonacciTarget_energy (h : Nat) :
    shiftEnergy (fibonacciTarget h) = 2*profileFib h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      cases h with
      | zero => simp [fibonacciTarget, profileFib, shiftEnergy_nil]
      | succ h =>
          cases h with
          | zero => exact shiftEnergy_leaf ..
          | succ h =>
              have a := ih (h+1) (by omega)
              have b := ih h (by omega)
              rw [fibonacciTarget, shiftEnergy_node_pos (by omega)]
              have no : ¬ (level (fibonacciTarget (h+1)) = h+1 ∧
                  level (fibonacciTarget h) = h+1) := by simp only [fibonacciTarget_level]; omega
              rw [ite_eq_right no, a, b, profileFib]; omega

theorem fibonacciTarget_cut_profile (h k : Nat) :
    targetEnergyProfile (fibonacciTarget h) 0 k = 2*profileFib (h-k) := by
  have base : structuralBase (fibonacciTarget h) = fibonacciTarget h :=
    structuralBase_no22 (rankAVL_no22 (fibonacciTarget_valid h))
  have shape : ∀ h k, RankShape (cut k (fibonacciTarget h)) (fibonacciTarget (h-k)) := by
    intro h k; induction k with
    | zero => exact .refl _
    | succ k ih =>
        have s := ih.truncate_shape.trans (fibonacciTarget_truncate (h-k))
        have eq : h-k-1 = h-(k+1) := by omega
        rwa [eq] at s
  simp only [targetEnergyProfile, cutEnergyProfile, raisedView_zero, base]
  exact (shape h k).shiftEnergy_eq.trans (fibonacciTarget_energy (h-k))

/-- The exact negative profile is amplified by Fibonacci's two-step
transfer, not a uniform Pell-rate decay. -/
theorem fibonacci_balanced_profile (h j k : Nat) (hj : j+k ≤ h) :
    targetEnergyProfile (balancedClones j (fibonacciTarget h)) 0 k =
      2*profileFib (h+2*j-k) := by
  induction j generalizing k with
  | zero => simpa only [balancedClones, Nat.mul_zero, Nat.add_zero] using fibonacciTarget_cut_profile h k
  | succ j ih =>
      rw [balancedClones_succ,
        balancedClone_profile_cut (balancedClones_valid (rankAVL_wavl (fibonacciTarget_valid h)) j)
          k (by rw [(balancedClones_scaling _ j).2.1, fibonacciTarget_level]; omega),
        ih k (by omega), ih (k+1) (by omega)]
      have a := profileFib_two_step (h+2*j-k) (by omega)
      have e : h+2*j-(k+1) = (h+2*j-k)-1 := by omega
      have f : h+2*(j+1)-k = (h+2*j-k)+2 := by omega
      rw [e, f]; omega

theorem fibonacci_context_energy (h : Nat) :
    baseEnergy (balancedClones h (fibonacciTarget h)) = 2*profileFib (3*h) := by
  rw [← targetEnergyProfile_base, fibonacci_balanced_profile h h 0 (by omega)]
  congr 2; omega

end WAVLTree
