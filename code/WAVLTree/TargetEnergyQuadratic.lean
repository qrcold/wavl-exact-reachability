import WAVLTree.EnergyProfileRegression

namespace WAVLTree

private theorem twice_product_le_squares (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have he : a*a+(a+d)*(a+d) = 2*a*(a+d)+d*d := by grind only
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have he : (b+d)*(b+d)+b*b = 2*(b+d)*b+d*d := by grind only
    omega

theorem scaled_cauchy_nat {s a b n m A B : Nat}
    (ha : s * a * a ≤ n * A) (hb : s * b * b ≤ m * B) :
    s * (a + b) * (a + b) ≤ (n + m) * (A + B) := by
  have hprod := Nat.mul_le_mul ha hb
  have hg := twice_product_le_squares (n * B) (m * A)
  have cross : (2*s*a*b)*(2*s*a*b) ≤ (n*B+m*A)*(n*B+m*A) := by
    calc
      _ = 4 * ((s*a*a)*(s*b*b)) := by grind only
      _ ≤ 4 * ((n*A)*(m*B)) := Nat.mul_le_mul_left 4 hprod
      _ ≤ _ := by grind only
  have hc := Nat.mul_self_le_mul_self_iff.mp cross
  calc
    _ = s*a*a + s*b*b + 2*s*a*b := by grind only
    _ ≤ n*A + m*B + (n*B+m*A) := by omega
    _ = _ := by grind only

private theorem square_sum_weighted (a b : Nat) :
    2 * (a+b) * (a+b) ≤ 3*a*a + 6*b*b := by
  have h := twice_product_le_squares a (2*b)
  grind only

def TargetSquareBound (n h v : Nat) : Prop :=
  5 ^ h * v * v ≤ 16 * n * 17 ^ h

theorem TargetSquareBound.mono {n h j v : Nat} (hv : TargetSquareBound n h v)
    (hj : h ≤ j) : TargetSquareBound n j v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold TargetSquareBound at *
  have p := Nat.pow_le_pow_left (by decide : 5 ≤ 17) d
  have a := Nat.mul_le_mul_left (5^d) hv
  have b := Nat.mul_le_mul_left (16*n*17^h) p
  simp only [Nat.pow_add]
  grind only

private theorem square_join_two {n m j a b : Nat}
    (ha : TargetSquareBound n (j+1) a) (hb : TargetSquareBound m (j+1) b) :
    TargetSquareBound (n+m) (j+2) (a+b) := by
  unfold TargetSquareBound at *
  have aa : 5^(j+2)*a*a ≤ n*(85*16*17^j) := by
    have h := Nat.mul_le_mul_left 5 ha
    simp only [Nat.pow_succ] at *
    grind only
  have bb : 5^(j+2)*b*b ≤ m*(85*16*17^j) := by
    have h := Nat.mul_le_mul_left 5 hb
    simp only [Nat.pow_succ] at *
    grind only
  have h := scaled_cauchy_nat aa bb
  simp only [Nat.pow_succ] at *
  grind only

private theorem square_join_balanced {n m j a b c : Nat}
    (ha : TargetSquareBound n (j+1) a) (hb : TargetSquareBound n j b)
    (hc : TargetSquareBound m (j+1) c) :
    TargetSquareBound (n+m) (j+2) (a+b+c) := by
  unfold TargetSquareBound at *
  have hh := square_sum_weighted a b
  have aa : (2*5^(j+2))*(a+b)*(a+b) ≤ n*(405*16*17^j) := by
    have h := Nat.mul_le_mul_left (5^(j+2)) hh
    have h1 := Nat.mul_le_mul_left 15 ha
    have h2 := Nat.mul_le_mul_left 150 hb
    simp only [Nat.pow_succ] at *
    grind only
  have cc : (2*5^(j+2))*c*c ≤ m*(170*16*17^j) := by
    have h := Nat.mul_le_mul_left 10 hc
    simp only [Nat.pow_succ] at *
    grind only
  have h := scaled_cauchy_nat aa cc
  simp only [Nat.pow_succ] at *
  grind only

private theorem square_join_lifted {n m j a b c : Nat}
    (ha : TargetSquareBound n j a) (hb : TargetSquareBound m j b)
    (hc : 2*c ≤ 5*a) :
    TargetSquareBound (n+m) (j+2) (c+b) := by
  unfold TargetSquareBound at *
  have hs := Nat.mul_self_le_mul_self hc
  have aa : (4*5^(j+2))*c*c ≤ n*(625*16*17^j) := by
    have h := Nat.mul_le_mul_left (5^(j+2)) hs
    have h1 := Nat.mul_le_mul_left 625 ha
    simp only [Nat.pow_succ] at *
    grind only
  have bb : (4*5^(j+2))*b*b ≤ m*(100*16*17^j) := by
    have h := Nat.mul_le_mul_left 100 hb
    simp only [Nat.pow_succ] at *
    grind only
  have h := scaled_cauchy_nat aa bb
  simp only [Nat.pow_succ] at *
  grind only

private theorem square_small {b : Tree} (hb : RankAVL b) (n : Nat)
    (hn : 2 ≤ n) (hh : level b ≤ 2) : TargetSquareBound n (level b) (energyEnvelope b) := by
  have es := shiftEnergy_small hb
  have et := shiftEnergy_small (rankAVL_truncate_valid hb)
  have lt := truncate_level b
  unfold TargetSquareBound energyEnvelope
  by_cases h0 : level b = 0
  · have e := es.1 h0
    have t := et.1 (by omega)
    rw [e, t]; simp
  · by_cases h1 : level b = 1
    · have e := es.2.1 h1
      have t := et.1 (by omega)
      rw [e, t, h1]; simp; omega
    · have h2 : level b = 2 := by omega
      have e := es.2.2 h2
      have t := et.2.1 (by omega)
      have v : 2 * shiftEnergy b + shiftEnergy (truncate b) ≤ 10 := by omega
      have vs := Nat.mul_self_le_mul_self v
      rw [h2]
      have sq := Nat.mul_le_mul_left 25 vs
      simp only [Nat.reducePow, Nat.reduceMul] at sq ⊢
      grind only

theorem baseEnergy_cut_square {t : Tree} (ht : RankWAVL t) (k : Nat) :
    TargetSquareBound (size t + 1) (level t - k)
      (energyEnvelope (cut k (structuralBase t))) := by
  induction ht generalizing k with
  | nil =>
      have z : cut k (structuralBase .nil) = .nil := by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut, ih]; rfl
      simp [TargetSquareBound, z, energyEnvelope, shiftEnergy_nil, truncate, level]
  | @node key rank l r hl hr el er guard il ir =>
      have valid := cut_rankAVL k (structuralBase_rankAVL
        (RankWAVL.node (k := key) hl hr el er guard))
      have lev : level (cut k (structuralBase (.node key rank l r))) = rank+1-k := by
        rw [cut_level, structuralBase_level]; rfl
      change TargetSquareBound (size (.node key rank l r)+1) (rank+1-k) _
      by_cases small : rank+1-k ≤ 2
      · rw [← lev]
        exact square_small valid _ (by simp only [size]; omega) (by omega)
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
              have hh := square_join_lifted a b
                (energyEnvelope_lift (structuralBase_rankAVL hl) ln)
              simp only [Nat.sub_zero] at htj
              rw [htj]
              simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          | succ k =>
              rw [cut_lift]
              have a := (il k).mono (show level l-k ≤ j+1 by dsimp [j]; omega)
              have b := (ir (k+1)).mono (show level r-(k+1) ≤ j+1 by dsimp [j]; omega)
              have hh := square_join_two a b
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
            have hh := square_join_balanced a b c
            rw [htj]
            have ce : truncate (cut k (structuralBase l)) = cut (k+1) (structuralBase l) := rfl
            rw [ce]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
          · rw [ite_eq_right hb, Nat.add_zero]
            have a := (il k).mono (show level l-k ≤ j+1 by unfold edge at el; omega)
            have b := (ir k).mono (show level r-k ≤ j+1 by unfold edge at er; omega)
            have hh := square_join_two a b
            rw [htj]
            simpa only [size, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

end WAVLTree
