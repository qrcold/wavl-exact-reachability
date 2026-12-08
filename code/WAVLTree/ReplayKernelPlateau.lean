import WAVLTree.ReplayKernelMode

namespace WAVLTree
noncomputable section
open Finset

/-- A mode has a square-root sized plateau. This is the elementary source
of a quantitative replay dispersion bound, without Stirling's formula. -/
theorem criticalReplay_plateau (n k m : Nat) (hm : 0<m) (kn : k+m≤n)
    (capacity : 3*m*(m+1)≤k)
    (modeLeft : (k:ℝ)≤criticalTilt*((n:ℝ)-k+1)) :
    ∀ r : Nat, r≤m → replayKernel criticalTilt n k/2≤replayKernel criticalTilt n (k+r) := by
  have sp := criticalTilt_pos
  have sb := criticalTilt_bounds
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  let u : ℝ := 1/(2*(m:ℝ))
  have up : 0<u := by dsimp [u]; positivity
  have mu : (m:ℝ)*u=1/2 := by dsimp [u]; field_simp
  have u1 : u≤1 := by
    dsimp [u]
    apply (div_le_one (by positivity : (0:ℝ)<2*m)).mpr
    have mr : (1:ℝ)≤m := by exact_mod_cast hm
    linarith
  have an : 0≤1-u := by linarith
  have step (r : Nat) (hr : r<m) :
      (1-u)*replayKernel criticalTilt n (k+r)≤replayKernel criticalTilt n (k+(r+1)) := by
    have rp : (0:ℝ)≤r := by positivity
    have rm : (r+1:ℝ)≤m := by exact_mod_cast hr
    have capR : (3:ℝ)*m*(m+1)≤k := by exact_mod_cast capacity
    have smallCoeff : 2*(1+criticalTilt)≤3 := by linarith
    have first := mul_le_mul_of_nonneg_left rm (by positivity : 0≤2*(m:ℝ)*(1+criticalTilt))
    have second := mul_le_mul_of_nonneg_right smallCoeff (sq_nonneg (m:ℝ))
    have product : 2*(m:ℝ)*(1+criticalTilt)*(r+1)≤3*(m:ℝ)^2 := by nlinarith
    have modeScaled := mul_le_mul_of_nonneg_left modeLeft (by positivity : 0≤2*(m:ℝ))
    have raw : (2*(m:ℝ)-1)*(k+r+1:ℝ)≤2*(m:ℝ)*criticalTilt*((n:ℝ)-k-r) := by
      nlinarith
    have cancel : 2*(m:ℝ)*(1-u)=2*(m:ℝ)-1 := by dsimp [u]; field_simp
    have coefficient : (1-u)*(k+r+1:ℝ)≤criticalTilt*((n:ℝ)-k-r) := by
      apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2*m by positivity)).mp
      calc
        (1-u)*(k+r+1:ℝ)*(2*(m:ℝ))=(2*(m:ℝ)*(1-u))*(k+r+1:ℝ) := by ring
        _ = (2*(m:ℝ)-1)*(k+r+1:ℝ) := by rw [cancel]
        _ ≤ 2*(m:ℝ)*criticalTilt*((n:ℝ)-k-r) := raw
        _ = criticalTilt*((n:ℝ)-k-r)*(2*(m:ℝ)) := by ring
    have pn : 0≤replayKernel criticalTilt n (k+r) := replayKernel_nonneg _ sp _ _
    have weighted := mul_le_mul_of_nonneg_right coefficient pn
    have ratio := replayKernel_ratio criticalTilt sp n (k+r)
    rw [Nat.cast_sub (show k+r≤n by omega)] at ratio
    simp only [Nat.cast_add,Nat.cast_one] at ratio
    simp only [add_assoc] at ratio weighted ⊢
    apply (mul_le_mul_iff_left₀ (show (0:ℝ)<k+r+1 by positivity)).mp
    nlinarith only [weighted,ratio]
  have inductionBound : ∀ r : Nat, r≤m →
      (1-(r:ℝ)*u)*replayKernel criticalTilt n k≤replayKernel criticalTilt n (k+r) := by
    intro r
    induction r with
    | zero => intro hr; simp
    | succ r ih =>
        intro hr
        have prev := ih (by omega)
        have advance := step r (by omega)
        have scaled := mul_le_mul_of_nonneg_left prev an
        have rp : (0:ℝ)≤r := by positivity
        have extra : 0≤(r:ℝ)*u^2 := mul_nonneg rp (sq_nonneg u)
        have bernoulli : 1-(r+1:ℝ)*u≤(1-u)*(1-(r:ℝ)*u) := by nlinarith
        have multiplied := mul_le_mul_of_nonneg_right bernoulli (replayKernel_nonneg _ sp n k)
        push_cast at ⊢
        nlinarith
  intro r hr
  have lower := inductionBound r hr
  have rm : (r:ℝ)≤m := by exact_mod_cast hr
  have bound := mul_le_mul_of_nonneg_right rm up.le
  have half : (1/2:ℝ)≤1-(r:ℝ)*u := by linarith
  have multiplied := mul_le_mul_of_nonneg_right half (replayKernel_nonneg _ sp n k)
  nlinarith

theorem criticalReplay_plateau_max (n k m : Nat) (hm : 0<m) (kn : k+m≤n)
    (capacity : 3*m*(m+1)≤k)
    (modeLeft : (k:ℝ)≤criticalTilt*((n:ℝ)-k+1)) :
    replayKernel criticalTilt n k≤2/(m+1:ℝ) := by
  have plateau := criticalReplay_plateau n k m hm kn capacity modeLeft
  have mass := replayKernel_finite_sum_le criticalTilt criticalTilt_pos n
    ((range (m+1)).image (fun r : Nat => ((k+r:Nat):Int)))
  rw [sum_image (by intro a ha b hb e; have h := Int.ofNat_inj.mp e; omega)] at mass
  simp only [Nat.cast_add] at mass
  have lower : (∑ _r∈range (m+1),replayKernel criticalTilt n k/2)≤
      ∑ r∈range (m+1),replayKernel criticalTilt n (k+r) := by
    apply sum_le_sum
    intro r hr
    exact plateau r (by simpa only [mem_range,Nat.lt_succ_iff] using hr)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at lower
  apply (le_div_iff₀ (show (0:ℝ)<m+1 by positivity)).mpr
  nlinarith

end
end WAVLTree
