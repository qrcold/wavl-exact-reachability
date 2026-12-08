import WAVLTree.JointEnergyExtrema

namespace WAVLTree

/-- Division-free two-term Hölder inequality. -/
theorem holder_cube_cross (a b n m : Nat) :
    n^2*m^2*(a+b)^3 ≤ (n+m)^2*(m^2*a^3+n^2*b^3) := by
  rcases Nat.le_total (m*a) (n*b) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have eq : (n+m)^2*(m^2*a^3+n^2*b^3) =
        n^2*m^2*(a+b)^3+d*d*(m*(2*n+m)*a+n*(n+2*m)*b) := by
      grind only
    omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    have eq : (n+m)^2*(m^2*a^3+n^2*b^3) =
        n^2*m^2*(a+b)^3+d*d*(m*(2*n+m)*a+n*(n+2*m)*b) := by
      grind only
    omega

theorem scaled_holder_cube_nat {s a b n m A B : Nat}
    (hn : 0 < n) (hm : 0 < m)
    (ha : s*a^3 ≤ n^2*A) (hb : s*b^3 ≤ m^2*B) :
    s*(a+b)^3 ≤ (n+m)^2*(A+B) := by
  have h := Nat.mul_le_mul_left s (holder_cube_cross a b n m)
  have aa := Nat.mul_le_mul_left (m^2) ha
  have bb := Nat.mul_le_mul_left (n^2) hb
  have ss : s*(m^2*a^3+n^2*b^3) ≤ n^2*m^2*(A+B) := by grind only
  have bound := Nat.mul_le_mul_left ((n+m)^2) ss
  have result : (n^2*m^2)*(s*(a+b)^3) ≤
      (n^2*m^2)*((n+m)^2*(A+B)) := by grind only
  exact (Nat.mul_le_mul_left_iff (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos hm))).mp result

theorem cube_sum_weighted (a b : Nat) :
    225*(a+b)^3 ≤ 576*a^3+1600*b^3 := by
  have h := holder_cube_cross a b 5 3
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h
  grind only

def TargetCubeBound (n h v : Nat) : Prop := v^3 ≤ 16*n^2*5^h

theorem TargetCubeBound.mono {n h j v : Nat} (hv : TargetCubeBound n h v)
    (hj : h ≤ j) : TargetCubeBound n j v := by
  exact Nat.le_trans hv (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 5) hj))

theorem cube_join_two {n m j a b : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : TargetCubeBound n (j+1) a) (hb : TargetCubeBound m (j+1) b) :
    TargetCubeBound (n+m) (j+2) (a+b) := by
  unfold TargetCubeBound at *
  have aa : 1*a^3 ≤ n^2*(80*5^j) := by
    simp only [Nat.pow_succ] at ha
    grind only
  have bb : 1*b^3 ≤ m^2*(80*5^j) := by
    simp only [Nat.pow_succ] at hb
    grind only
  have h := scaled_holder_cube_nat hn hm aa bb
  simp only [Nat.pow_succ] at *
  grind only

theorem cube_join_balanced {n m j a b c : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : TargetCubeBound n (j+1) a) (hb : TargetCubeBound n j b)
    (hc : TargetCubeBound m (j+1) c) :
    TargetCubeBound (n+m) (j+2) (a+b+c) := by
  unfold TargetCubeBound at *
  have hh := cube_sum_weighted a b
  have aa : 225*(a+b)^3 ≤ n^2*(4480*16*5^j) := by
    have h1 := Nat.mul_le_mul_left 576 ha
    have h2 := Nat.mul_le_mul_left 1600 hb
    simp only [Nat.pow_succ] at *
    grind only
  have cc : 225*c^3 ≤ m^2*(1125*16*5^j) := by
    have h1 := Nat.mul_le_mul_left 225 hc
    simp only [Nat.pow_succ] at *
    grind only
  have h := scaled_holder_cube_nat hn hm aa cc
  simp only [Nat.pow_succ] at *
  grind only

theorem cube_join_lifted {n m j a b c : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : TargetCubeBound n j a) (hb : TargetCubeBound m j b)
    (hc : 2*c ≤ 5*a) :
    TargetCubeBound (n+m) (j+2) (c+b) := by
  unfold TargetCubeBound at *
  have hs := Nat.pow_le_pow_left hc 3
  have aa : 8*c^3 ≤ n^2*(125*16*5^j) := by
    have h1 := Nat.mul_le_mul_left 125 ha
    rw [Nat.mul_pow, Nat.mul_pow] at hs
    simp only [Nat.reducePow] at hs
    grind only
  have bb : 8*b^3 ≤ m^2*(8*16*5^j) := by
    have h1 := Nat.mul_le_mul_left 8 hb
    grind only
  have h := scaled_holder_cube_nat hn hm aa bb
  simp only [Nat.pow_succ] at *
  grind only

private theorem cube_small {b : Tree} (hb : RankAVL b) (n : Nat)
    (hn : 2 ≤ n) (hh : level b ≤ 2) : TargetCubeBound n (level b) (energyEnvelope b) := by
  have es := shiftEnergy_small hb
  have et := shiftEnergy_small (rankAVL_truncate_valid hb)
  have lt := truncate_level b
  unfold TargetCubeBound energyEnvelope
  by_cases h0 : level b = 0
  · have e := es.1 h0
    have t := et.1 (by omega)
    rw [e, t]; simp
  · by_cases h1 : level b = 1
    · have e := es.2.1 h1
      have t := et.1 (by omega)
      have ns := Nat.pow_le_pow_left hn 2
      rw [e, t, h1]; simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
      grind only
    · have h2 : level b = 2 := by omega
      have e := es.2.2 h2
      have t := et.2.1 (by omega)
      have v : 2*shiftEnergy b+shiftEnergy (truncate b) ≤ 10 := by omega
      have vs := Nat.pow_le_pow_left v 3
      have ns := Nat.pow_le_pow_left hn 2
      rw [h2]
      simp only [Nat.reducePow] at vs ns ⊢
      grind only

theorem baseEnergy_cut_cube {t : Tree} (ht : RankWAVL t) (k : Nat) :
    TargetCubeBound (size t + 1) (level t - k)
      (energyEnvelope (cut k (structuralBase t))) := by
  induction ht generalizing k with
  | nil =>
      have z : cut k (structuralBase .nil) = .nil := by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut, ih]; rfl
      simp [TargetCubeBound, z, energyEnvelope, shiftEnergy_nil, truncate, level]
  | @node key rank l r hl hr el er guard il ir =>
      have valid := cut_rankAVL k (structuralBase_rankAVL
        (RankWAVL.node (k := key) hl hr el er guard))
      have lev : level (cut k (structuralBase (.node key rank l r))) = rank+1-k := by
        rw [cut_level, structuralBase_level]; rfl
      change TargetCubeBound (size (.node key rank l r)+1) (rank+1-k) _
      by_cases small : rank+1-k ≤ 2
      · rw [← lev]
        exact cube_small valid _ (by simp only [size]; omega) (by omega)
      · have kp : k ≤ rank := by omega
        have pos : 2 ≤ rank-k := by omega
        let j := rank-k-1
        have htj : rank+1-k = j+2 := by dsimp [j]; omega
        have j1 : rank-k = j+1 := by dsimp [j]; omega
        have j0 : rank-(k+1) = j := by dsimp [j]; omega
        by_cases hc : is22 (.node key rank l r)
        · have dl := hc.1
          have dr := hc.2
          simp only [structuralBase, ite_eq_left hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank-k+1) (cut k (lift freshAux none none (structuralBase l))) := by
            unfold edge; rw [cut_level, lift_level, structuralBase_level]; left; omega
          have cer : edge (rank-k+1) (cut k (structuralBase r)) := by
            unfold edge; rw [cut_level, structuralBase_level]; right; omega
          rw [energyEnvelope_node cel cer pos]
          have nc : ¬ (level (cut k (lift freshAux none none (structuralBase l))) = rank-k ∧
              level (cut k (structuralBase r)) = rank-k) := by
            rw [cut_level, cut_level, lift_level, structuralBase_level, structuralBase_level]
            omega
          rw [ite_eq_right nc, Nat.add_zero]
          cases k with
          | zero =>
              have ln : structuralBase l ≠ .nil := by
                intro hh
                have lv := structuralBase_level l
                rw [hh] at lv
                have ng : level l = 0 := by simpa [level] using lv.symm
                have ll := level_zero_nil ng
                have rr : r = .nil := level_zero_nil (by omega)
                have gg := guard ll rr
                omega
              have a := il 0
              have b := ir 0
              have jl : level l = j := by dsimp [j]; omega
              have jr : level r = j := by dsimp [j]; omega
              simp only [cut, Nat.sub_zero] at a b ⊢
              rw [jl] at a
              rw [jr] at b
              have hh := cube_join_lifted (by omega) (by omega) a b
                (energyEnvelope_lift (structuralBase_rankAVL hl) ln)
              simp only [Nat.sub_zero] at htj
              rw [htj]
              simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          | succ k =>
              rw [cut_lift]
              have a := (il k).mono (show level l-k ≤ j+1 by dsimp [j]; omega)
              have b := (ir (k+1)).mono (show level r-(k+1) ≤ j+1 by dsimp [j]; omega)
              have hh := cube_join_two (by omega) (by omega) a b
              rw [htj]
              simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
        · simp only [structuralBase, ite_eq_right hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank-k+1) (cut k (structuralBase l)) := by
            unfold edge at el ⊢; rw [cut_level, structuralBase_level]; omega
          have cer : edge (rank-k+1) (cut k (structuralBase r)) := by
            unfold edge at er ⊢; rw [cut_level, structuralBase_level]; omega
          rw [energyEnvelope_node cel cer pos]
          by_cases hb : level (cut k (structuralBase l)) = rank-k ∧
              level (cut k (structuralBase r)) = rank-k
          · rw [ite_eq_left hb]
            have hll : level l = rank := by
              have hh := hb.1; rw [cut_level, structuralBase_level] at hh
              unfold edge at el; omega
            have hrr : level r = rank := by
              have hh := hb.2; rw [cut_level, structuralBase_level] at hh
              unfold edge at er; omega
            have a := il k
            have b := il (k+1)
            have c := ir k
            rw [hll, j1] at a
            rw [hll, j0] at b
            rw [hrr, j1] at c
            have hh := cube_join_balanced (by omega) (by omega) a b c
            rw [htj]
            have ce : truncate (cut k (structuralBase l)) = cut (k+1) (structuralBase l) := rfl
            rw [ce]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          · rw [ite_eq_right hb, Nat.add_zero]
            have a := (il k).mono (show level l-k ≤ j+1 by unfold edge at el; omega)
            have b := (ir k).mono (show level r-k ≤ j+1 by unfold edge at er; omega)
            have hh := cube_join_two (by omega) (by omega) a b
            rw [htj]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

end WAVLTree
