import WAVLTree.TargetEnergyCubic

namespace WAVLTree

/-- Rational rank factor 499/100, kept entirely division-free. -/
def RationalCubeBound (n h v : Nat) : Prop := 100^h*v^3 ≤ 16*n^2*499^h

theorem RationalCubeBound.mono {n h j v : Nat} (hv : RationalCubeBound n h v)
    (hj : h ≤ j) : RationalCubeBound n j v := by
  induction hj with
  | refl => exact hv
  | @step j hj ih =>
      unfold RationalCubeBound at *
      have m := Nat.mul_le_mul_left 499 ih
      simp only [Nat.pow_succ]; grind only

theorem rational_cube_join_two {n m j a b : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : RationalCubeBound n (j+1) a) (hb : RationalCubeBound m (j+1) b) :
    RationalCubeBound (n+m) (j+2) (a+b) := by
  unfold RationalCubeBound at *
  have aa : (100^j*100)*a^3 ≤ n^2*(16*499^j*499) := by
    simp only [Nat.pow_succ] at ha; grind only
  have bb : (100^j*100)*b^3 ≤ m^2*(16*499^j*499) := by
    simp only [Nat.pow_succ] at hb; grind only
  have h := scaled_holder_cube_nat hn hm aa bb
  have hh := Nat.mul_le_mul_left 100 h
  simp only [Nat.pow_succ]; grind only

theorem rational_cube_join_balanced {n m j a b c : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : RationalCubeBound n (j+1) a) (hb : RationalCubeBound n j b)
    (hc : RationalCubeBound m (j+1) c) :
    RationalCubeBound (n+m) (j+2) (a+b+c) := by
  unfold RationalCubeBound at *
  have hh := Nat.mul_le_mul_left (100^j*100) (cube_sum_weighted a b)
  have h1 := Nat.mul_le_mul_left 576 ha
  have h2 := Nat.mul_le_mul_left 160000 hb
  have h3 := Nat.mul_le_mul_left 225 hc
  have aa : (225*100^j*100)*(a+b)^3 ≤ n^2*(16*499^j*447424) := by
    simp only [Nat.pow_succ] at h1; grind only
  have cc : (225*100^j*100)*c^3 ≤ m^2*(16*499^j*112275) := by
    simp only [Nat.pow_succ] at h3; grind only
  have h := scaled_holder_cube_nat hn hm aa cc
  have mult := Nat.mul_le_mul_left 100 h
  simp only [Nat.pow_succ]; grind only

theorem rational_cube_join_lifted {n m j a b c : Nat} (hn : 0 < n) (hm : 0 < m)
    (ha : RationalCubeBound n j a) (hb : RationalCubeBound m j b)
    (hc : 2*c ≤ 5*a) : RationalCubeBound (n+m) (j+2) (c+b) := by
  unfold RationalCubeBound at *
  have hs := Nat.pow_le_pow_left hc 3
  rw [Nat.mul_pow, Nat.mul_pow] at hs
  simp only [Nat.reducePow] at hs
  have h1 := Nat.mul_le_mul_left 125 ha
  have h2 := Nat.mul_le_mul_left 8 hb
  have mult := Nat.mul_le_mul_left (100^j) hs
  have aa : (8*100^j)*c^3 ≤ n^2*(125*16*499^j) := by grind only
  have bb : (8*100^j)*b^3 ≤ m^2*(8*16*499^j) := by grind only
  have h := scaled_holder_cube_nat hn hm aa bb
  have hh := Nat.mul_le_mul_left 10000 h
  simp only [Nat.pow_succ]; grind only

private theorem rational_cube_small {b : Tree} (hb : RankAVL b) (n : Nat)
    (hn : 2 ≤ n) (hh : level b ≤ 2) : RationalCubeBound n (level b) (energyEnvelope b) := by
  have es := shiftEnergy_small hb
  have et := shiftEnergy_small (rankAVL_truncate_valid hb)
  have lt := truncate_level b
  unfold RationalCubeBound energyEnvelope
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

theorem baseEnergy_cut_rational_cube {t : Tree} (ht : RankWAVL t) (k : Nat) :
    RationalCubeBound (size t + 1) (level t - k)
      (energyEnvelope (cut k (structuralBase t))) := by
  induction ht generalizing k with
  | nil =>
      have z : cut k (structuralBase .nil) = .nil := by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut, ih]; rfl
      simp [RationalCubeBound, z, energyEnvelope, shiftEnergy_nil, truncate, level]
  | @node key rank l r hl hr el er guard il ir =>
      have valid := cut_rankAVL k (structuralBase_rankAVL
        (RankWAVL.node (k := key) hl hr el er guard))
      have lev : level (cut k (structuralBase (.node key rank l r))) = rank+1-k := by
        rw [cut_level, structuralBase_level]; rfl
      change RationalCubeBound (size (.node key rank l r)+1) (rank+1-k) _
      by_cases small : rank+1-k ≤ 2
      · rw [← lev]
        exact rational_cube_small valid _ (by simp only [size]; omega) (by omega)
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
              have hh := rational_cube_join_lifted (by omega) (by omega) a b
                (energyEnvelope_lift (structuralBase_rankAVL hl) ln)
              simp only [Nat.sub_zero] at htj
              rw [htj]
              simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          | succ k =>
              rw [cut_lift]
              have a := (il k).mono (show level l-k ≤ j+1 by dsimp [j]; omega)
              have b := (ir (k+1)).mono (show level r-(k+1) ≤ j+1 by dsimp [j]; omega)
              have hh := rational_cube_join_two (by omega) (by omega) a b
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
            have hh := rational_cube_join_balanced (by omega) (by omega) a b c
            rw [htj]
            have ce : truncate (cut k (structuralBase l)) = cut (k+1) (structuralBase l) := rfl
            rw [ce]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          · rw [ite_eq_right hb, Nat.add_zero]
            have a := (il k).mono (show level l-k ≤ j+1 by unfold edge at el; omega)
            have b := (ir k).mono (show level r-k ≤ j+1 by unfold edge at er; omega)
            have hh := rational_cube_join_two (by omega) (by omega) a b
            rw [htj]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

end WAVLTree
