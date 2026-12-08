import WAVLTree.ReplayKernelSmoothing

namespace WAVLTree
noncomputable section
open Filter Topology

/-- Binomial replay labels spread uniformly over endpoints. The proof uses
positive finite blocks and mass one, rather than an external normal limit. -/
theorem replayKernel_uniform_dispersion (s : ℝ) (hs : 0<s) (ε : ℝ) (hε : 0<ε) :
    ∃ N : Nat, ∀ n : Nat, N≤n → ∀ k : Int, replayKernel s n k<ε := by
  obtain ⟨m,small⟩ := exists_nat_one_div_lt (show 0<ε/2 by positivity)
  obtain ⟨μ,μpos,μsum,μmin⟩ := replayKernel_block_minimum s hs m
  let r := 1-(m+1:ℝ)*μ
  let a : ℝ := 1/(m+1:ℝ)
  have r0 : 0≤r := by dsimp [r]; linarith
  have r1 : r<1 := by dsimp [r]; nlinarith
  have ap : 0≤a := by dsimp [a]; positivity
  have equilibrium : μ+r*a=a := by
    dsimp [r,a]
    field_simp
    <;> ring
  have blocks : ∀ j n : Nat, j*m≤n → ∀ k : Int, replayKernel s n k≤a+r^j := by
    intro j
    induction j with
    | zero =>
        intro n hn k
        have h := replayKernel_le_one s hs n k
        simp only [pow_zero]
        linarith
    | succ j ih =>
        intro n hn k
        have nm : m≤n := by nlinarith
        have smaller : j*m≤n-m := by nlinarith [Nat.sub_add_cancel nm]
        have previous := ih (n-m) smaller
        have contraction := replayKernel_block_contraction s hs (n-m) m k μ (a+r^j) μpos.le μmin previous
        rw [Nat.sub_add_cancel nm] at contraction
        rw [pow_succ]
        nlinarith
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  obtain ⟨j,hj⟩ := ((tendsto_order.mp decay).2 (ε/2) (by positivity)).exists
  refine ⟨j*m,?_⟩
  intro n hn k
  have bound := blocks j n hn k
  dsimp [a] at bound
  linarith

/-- A uniform two-part coefficient bound. Small replay depths have a fixed
finite cost; all deeper replays gain an arbitrarily small common factor. -/
theorem choose_small_factor (s : ℝ) (hs : 0<s) (ε : ℝ) (hε : 0<ε) :
    ∃ B : Nat, ∀ m k : Nat,
      (m.choose k:ℝ)≤(2:ℝ)^B+ε*(s⁻¹)^k*(1+s)^m := by
  obtain ⟨B,large⟩ := replayKernel_uniform_dispersion s hs ε hε
  refine ⟨B,?_⟩
  intro m k
  by_cases hm : B≤m
  · have kernel := large m hm k
    rw [replayKernel_nat s hs] at kernel
    have den : 0<(1+s)^m := by positivity
    have weighted := (div_lt_iff₀ den).mp kernel
    have scale := mul_lt_mul_of_pos_right weighted (by positivity : 0<(s⁻¹)^k)
    have cancel : s^k*(s⁻¹)^k=1 := by rw [←mul_pow,mul_inv_cancel₀ hs.ne',one_pow]
    have unweighted : (m.choose k:ℝ)<ε*(s⁻¹)^k*(1+s)^m := by
      have lhs : ((m.choose k:ℝ)*s^k)*(s⁻¹)^k=(m.choose k:ℝ) := by rw [mul_assoc,cancel,mul_one]
      rw [lhs] at scale
      nlinarith
    linarith [show 0≤(2:ℝ)^B by positivity]
  · have bound : (m.choose k:ℝ)≤(2:ℝ)^B := by
      have h := Nat.choose_le_two_pow m k
      have power := Nat.pow_le_pow_right (by decide : 0<2) (show m≤B by omega)
      exact_mod_cast h.trans power
    have positive : 0≤ε*(s⁻¹)^k*(1+s)^m := by positivity
    linarith

end
end WAVLTree
