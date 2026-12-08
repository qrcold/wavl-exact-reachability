import WAVLTree.QuadraticLengthReduction

namespace WAVLTree
noncomputable section

set_option maxHeartbeats 600000

/-- The rank factor four, combined with the *target* budget, would give
a quadratic length bound. This is a candidate certificate, not an axiom. -/
def QuadraticCubeBound (n h v : Nat) : Prop := v^3≤16*n^2*4^h

def QuadraticEnvelopeCertificate : Prop := ∀ t : Tree, RankWAVL t → ∀ k : Nat,
  QuadraticCubeBound (size t+1) (level t-k) (energyEnvelope (cut k (structuralBase t)))

/-- Required correlation of two adjacent coordinates of one real profile. -/
def BalancedProfileBudget : Prop := ∀ t : Tree, RankWAVL t → ∀ k : Nat,
  (energyEnvelope (cut k (structuralBase t))+
    energyEnvelope (cut (k+1) (structuralBase t)))^3 ≤
      48*(size t+1)^2*4^(level t-k)

/-- Required correlation of the lifted energy with its target budget. -/
def LiftedProfileBudget : Prop := ∀ t : Tree, RankWAVL t →
  (energyEnvelope (lift freshAux none none (structuralBase t)))^3 ≤
    240*(size t+1)^2*4^(level t)

theorem QuadraticCubeBound.mono {n h j v : Nat} (bound : QuadraticCubeBound n h v)
    (order : h≤j) : QuadraticCubeBound n j v :=
  Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<4) order))

theorem quadratic_cube_join_two {n m j a b : Nat} (hn : 0<n) (hm : 0<m)
    (ha : QuadraticCubeBound n (j+1) a) (hb : QuadraticCubeBound m (j+1) b) :
    QuadraticCubeBound (n+m) (j+2) (a+b) := by
  unfold QuadraticCubeBound at *
  have aa : 1*a^3≤n^2*(64*4^j) := by simp only [Nat.pow_succ] at ha; grind only
  have bb : 1*b^3≤m^2*(64*4^j) := by simp only [Nat.pow_succ] at hb; grind only
  have sum := scaled_holder_cube_nat hn hm aa bb
  simp only [Nat.pow_succ]
  grind only

theorem quadratic_cube_join_balanced_joint {n m j a b c : Nat} (hn : 0<n) (hm : 0<m)
    (joint : (a+b)^3≤48*n^2*4^(j+1)) (right : QuadraticCubeBound m (j+1) c) :
    QuadraticCubeBound (n+m) (j+2) (a+b+c) := by
  have aa : 1*(a+b)^3≤n^2*(192*4^j) := by simp only [Nat.pow_succ] at joint; grind only
  have cc : 1*c^3≤m^2*(64*4^j) := by
    unfold QuadraticCubeBound at right
    simp only [Nat.pow_succ] at right; grind only
  have sum := scaled_holder_cube_nat hn hm aa cc
  unfold QuadraticCubeBound
  simp only [Nat.pow_succ]
  grind only

theorem quadratic_cube_join_lifted_joint {n m j b c : Nat} (hn : 0<n) (hm : 0<m)
    (lifted : c^3≤240*n^2*4^j) (right : QuadraticCubeBound m j b) :
    QuadraticCubeBound (n+m) (j+2) (c+b) := by
  have aa : 1*c^3≤n^2*(240*4^j) := by grind only
  have bb : 1*b^3≤m^2*(16*4^j) := by unfold QuadraticCubeBound at right; grind only
  have sum := scaled_holder_cube_nat hn hm aa bb
  unfold QuadraticCubeBound
  simp only [Nat.pow_succ]
  grind only

/-- The independent scalar induction hypotheses used by the old balanced
join are insufficient after replacing 499/100 by four. -/
theorem independent_quadratic_balanced_join_false : ¬
    (∀ n m j a b c : Nat, 0<n → 0<m → QuadraticCubeBound n (j+1) a →
      QuadraticCubeBound n j b → QuadraticCubeBound m (j+1) c →
        QuadraticCubeBound (n+m) (j+2) (a+b+c)) := by
  intro closure
  have impossible := closure 1 1 3 16 10 16 (by decide) (by decide)
    (by norm_num [QuadraticCubeBound]) (by norm_num [QuadraticCubeBound]) (by norm_num [QuadraticCubeBound])
  norm_num [QuadraticCubeBound] at impossible

/-- This scalar counterexample is not a real target state: one NIL slot
forces the empty tree and hence level zero. -/
theorem scalar_counterexample_budget_unrealizable :
    ¬∃ t : Tree, RankWAVL t ∧ size t+1=1 ∧ level t=4 := by
  rintro ⟨t,_,budget,height⟩
  cases t with
  | nil => simp [level] at height
  | node key rank l r => simp only [size] at budget; omega

/-- Even rank-feasible budgets and the Pell coordinate caps do not repair
the independent scalar join. The numbers are not asserted to form one
realizable joint energy profile. -/
theorem rank_pell_independent_box_failure :
    QuadraticCubeBound 12 6 208 ∧ QuadraticCubeBound 12 5 132 ∧
    208≤2*shiftBudget 6+shiftBudget 5 ∧ 132≤2*shiftBudget 5+shiftBudget 4 ∧
    ¬QuadraticCubeBound 24 7 (208+132+208) := by
  norm_num [QuadraticCubeBound,shiftBudget]

theorem box_budget_rank_is_target_realizable : ∃ t : Tree,
    WAVL t ∧ size t+1=12 ∧ level t=6 := by
  let leaf : Tree := .node 0 0 .nil .nil
  have leafValid : RankWAVL leaf := .node .nil .nil (Or.inl rfl) (Or.inl rfl) (by intros; rfl)
  let seed : Tree := .node 0 1 leaf .nil
  have seedValid : RankWAVL seed := .node leafValid .nil (Or.inl rfl) (Or.inr rfl)
    (by intro impossible; change (Tree.node 0 0 Tree.nil Tree.nil)=Tree.nil at impossible; cases impossible)
  have seedPositive : 0<level seed := by decide
  have valid := shiftedClones_valid seedValid seedPositive 2
  obtain ⟨t,ops,ev,b,costs,states,shape,ht,hc,hw,length,energy,baseSize⟩ := rank_tree_exact_program valid
  have sizes := shiftedClones_scaling seed 2
  refine ⟨t,ht,?_,?_⟩
  · rw [←shape.size_eq,sizes.1]
    rfl
  · rw [←shape.level_eq,sizes.2.1]
    rfl

private theorem quadratic_cube_small {b : Tree} (hb : RankAVL b) (n : Nat)
    (hn : 2≤n) (hh : level b≤2) : QuadraticCubeBound n (level b) (energyEnvelope b) := by
  have es := shiftEnergy_small hb
  have et := shiftEnergy_small (rankAVL_truncate_valid hb)
  have lt := truncate_level b
  unfold QuadraticCubeBound energyEnvelope
  by_cases h0 : level b=0
  · have e := es.1 h0
    have t := et.1 (by omega)
    rw [e,t]; simp
  · by_cases h1 : level b=1
    · have e := es.2.1 h1
      have t := et.1 (by omega)
      have ns := Nat.pow_le_pow_left hn 2
      rw [e,t,h1]
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reducePow]
      grind only
    · have h2 : level b=2 := by omega
      have e := es.2.2 h2
      have t := et.2.1 (by omega)
      have v : 2*shiftEnergy b+shiftEnergy (truncate b)≤10 := by omega
      have vs := Nat.pow_le_pow_left v 3
      have ns := Nat.pow_le_pow_left hn 2
      rw [h2]
      simp only [Nat.reducePow] at vs ns ⊢
      grind only

/-- Exact reduction of the proposed rank-four induction to two joint,
target-realizable profile budgets. Neither budget is asserted here. -/
theorem profile_budgets_imply_quadratic_envelope
    (balanced : BalancedProfileBudget) (lifted : LiftedProfileBudget) :
    QuadraticEnvelopeCertificate := by
  intro t ht k
  induction ht generalizing k with
  | nil =>
      have z : cut k (structuralBase .nil)=.nil := by
        induction k with
        | zero => rfl
        | succ k ih => rw [cut,ih]; rfl
      simp [QuadraticCubeBound,z,energyEnvelope,shiftEnergy_nil,truncate,level]
  | @node key rank l r hl hr el er guard il ir =>
      have valid := cut_rankAVL k (structuralBase_rankAVL
        (RankWAVL.node (k := key) hl hr el er guard))
      have lev : level (cut k (structuralBase (.node key rank l r)))=rank+1-k := by
        rw [cut_level,structuralBase_level]; rfl
      change QuadraticCubeBound (size (.node key rank l r)+1) (rank+1-k) _
      by_cases small : rank+1-k≤2
      · rw [←lev]
        exact quadratic_cube_small valid _ (by simp only [size]; omega) (by omega)
      · have kp : k≤rank := by omega
        have pos : 2≤rank-k := by omega
        let j := rank-k-1
        have htj : rank+1-k=j+2 := by dsimp [j]; omega
        have j1 : rank-k=j+1 := by dsimp [j]; omega
        by_cases hc : is22 (.node key rank l r)
        · have dl := hc.1
          have dr := hc.2
          simp only [structuralBase,ite_eq_left hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank-k+1) (cut k (lift freshAux none none (structuralBase l))) := by
            unfold edge; rw [cut_level,lift_level,structuralBase_level]; left; omega
          have cer : edge (rank-k+1) (cut k (structuralBase r)) := by
            unfold edge; rw [cut_level,structuralBase_level]; right; omega
          rw [energyEnvelope_node cel cer pos]
          have nc : ¬(level (cut k (lift freshAux none none (structuralBase l)))=rank-k ∧
              level (cut k (structuralBase r))=rank-k) := by
            rw [cut_level,cut_level,lift_level,structuralBase_level,structuralBase_level]; omega
          rw [ite_eq_right nc,Nat.add_zero]
          cases k with
          | zero =>
              have a := lifted l hl
              have b := ir 0
              have jl : level l=j := by dsimp [j]; omega
              have jr : level r=j := by dsimp [j]; omega
              simp only [cut,Nat.sub_zero] at a b ⊢
              rw [jl] at a
              rw [jr] at b
              have bound := quadratic_cube_join_lifted_joint (by omega) (by omega) a b
              simp only [Nat.sub_zero] at htj
              rw [htj]
              simpa only [size,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
          | succ k =>
              rw [cut_lift]
              have a := (il k).mono (show level l-k≤j+1 by dsimp [j]; omega)
              have b := (ir (k+1)).mono (show level r-(k+1)≤j+1 by dsimp [j]; omega)
              have bound := quadratic_cube_join_two (by omega) (by omega) a b
              rw [htj]
              simpa only [size,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
        · simp only [structuralBase,ite_eq_right hc]
          rw [cut_node k rank key _ _ kp]
          have cel : edge (rank-k+1) (cut k (structuralBase l)) := by
            unfold edge at el ⊢; rw [cut_level,structuralBase_level]; omega
          have cer : edge (rank-k+1) (cut k (structuralBase r)) := by
            unfold edge at er ⊢; rw [cut_level,structuralBase_level]; omega
          rw [energyEnvelope_node cel cer pos]
          by_cases hb : level (cut k (structuralBase l))=rank-k ∧
              level (cut k (structuralBase r))=rank-k
          · rw [ite_eq_left hb]
            have hll : level l=rank := by
              have eq := hb.1; rw [cut_level,structuralBase_level] at eq
              unfold edge at el; omega
            have hrr : level r=rank := by
              have eq := hb.2; rw [cut_level,structuralBase_level] at eq
              unfold edge at er; omega
            have a := balanced l hl k
            have c := ir k
            rw [hll,j1] at a
            rw [hrr,j1] at c
            have bound := quadratic_cube_join_balanced_joint (by omega) (by omega) a c
            rw [htj]
            have ce : truncate (cut k (structuralBase l))=cut (k+1) (structuralBase l) := rfl
            rw [ce]
            simpa only [size,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
          · rw [ite_eq_right hb,Nat.add_zero]
            have a := (il k).mono (show level l-k≤j+1 by unfold edge at el; dsimp [j]; omega)
            have b := (ir k).mono (show level r-k≤j+1 by unfold edge at er; dsimp [j]; omega)
            have bound := quadratic_cube_join_two (by omega) (by omega) a b
            rw [htj]
            simpa only [size,Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

theorem quadratic_envelope_implies_energy_bound (certificate : QuadraticEnvelopeCertificate)
    {t : Tree} (ht : RankWAVL t) : baseEnergy t≤4*(size t+1)^2 := by
  have bound := certificate t ht 0
  simp only [cut,Nat.sub_zero] at bound
  have rank := rank_shift_power_size_bound ht
  have monotone := Nat.mul_le_mul_left (16*(size t+1)^2) rank
  have cube : (energyEnvelope (structuralBase t))^3≤(4*(size t+1)^2)^3 := by
    unfold QuadraticCubeBound at bound
    nlinarith [bound,monotone]
  have result := (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp cube
  unfold baseEnergy energyEnvelope at *
  omega

theorem profile_budgets_imply_original_quadratic_length
    (balanced : BalancedProfileBudget) (lifted : LiftedProfileBudget)
    {t : Tree} (ht : WAVL t) : recipeLength t≤17*(size t+1)^2 := by
  have energy := quadratic_envelope_implies_energy_bound
    (profile_budgets_imply_quadratic_envelope balanced lifted) ht.1
  have length := recipeLength_baseEnergy_bound ht.1
  nlinarith

end
end WAVLTree
