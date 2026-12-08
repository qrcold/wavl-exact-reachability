import WAVLTree.RankTokenLower
import WAVLTree.RankedSizeInterpolation
import WAVLTree.LengthEnergyExtremal

namespace WAVLTree

theorem RankShape.rankTokenPotential_eq {t u : Tree} (hs : RankShape t u) :
    rankTokenPotential t=rankTokenPotential u := by
  induction hs with
  | nil => rfl
  | @node k k' r l u l' u' hl hr il ir =>
    simp only [rankTokenPotential,hl.level_eq,hr.level_eq,il,ir]

/-- Pure target padding; the update relation and the shortest-distance definition are unchanged. -/
theorem pad_rankToken_core {core : Tree} (ht : RankWAVL core) (hp : 2≤level core)
    (slots : Nat) (lo : 2^((level core-1)/2+1)≤slots-(size core+1))
    (hi : slots-(size core+1)≤2^(level core-1)) :
    ∃ t, WAVL t ∧ size t+1=slots ∧ rankTokenPotential core≤rankTokenPotential t := by
  have positive : 0<slots-(size core+1) := by
    have p := Nat.pow_pos (n := (level core-1)/2+1) (by decide : 0<2)
    omega
  obtain ⟨r,hr,ordered,height,count⟩ :=
    rankedSlots_interpolate (level core-1) (slots-(size core+1)) (by omega) lo hi
      (some 0) none (by intro a z ha hz; cases hz)
  let l := orderedCopy core none (some 0)
  have shape : RankShape core l := orderedCopy_shape ..
  let t := Tree.node 0 (level core) l r
  have rank : RankWAVL t := by
    apply RankWAVL.node (shape.rankWAVL ht) hr
    · exact Or.inl (by rw [←shape.level_eq])
    · exact Or.inr (by rw [height]; omega)
    · intro ln _
      have bad : level l=0 := by rw [ln]; rfl
      rw [←shape.level_eq] at bad
      omega
  have order : Ordered none none t := ⟨by simp [keyWithin],
    orderedCopy_ordered core (by intro a z ha; cases ha),ordered⟩
  refine ⟨t,⟨rank,order⟩,?_,?_⟩
  · have lc := shape.size_eq
    change size l+size r+1+1=slots
    omega
  · rw [shape.rankTokenPotential_eq]
    change rankTokenPotential l≤rankTokenPotential (.node 0 (level core) l r)
    simp only [rankTokenPotential]
    omega

theorem rankToken_dyadic_band (slots : Nat) (large : 64≤slots) :
    ∃ h : Nat, 3≤h ∧ h+2=slots.log2 ∧ 4*2^h≤slots ∧ slots<8*2^h := by
  have upper : slots<2^(slots.log2+1) := Nat.lt_log2_self
  have logLarge : 5≤slots.log2 := by
    by_contra bad
    have exponent : slots.log2+1≤5 := by omega
    have bounded := Nat.pow_le_pow_right (by decide : 0<2) exponent
    have small : 2^5=32 := by decide
    omega
  let h := slots.log2-2
  have he : h+2=slots.log2 := by dsimp [h]; omega
  have lower := Nat.log2_self_le (show slots≠0 by omega)
  refine ⟨h,by dsimp [h]; omega,he,?_,?_⟩
  · rw [←he] at lower
    simp only [Nat.pow_succ] at lower
    omega
  · rw [←he] at upper
    simp only [Nat.pow_succ] at upper
    omega

theorem rankToken_exact_padding (h slots : Nat) (large : 3≤h)
    (lo : 4*2^h≤slots) (hi : slots<8*2^h) :
    ∃ t, WAVL t ∧ size t+1=slots ∧
      rankTokenPotential (rankTokenTarget h)≤rankTokenPotential t := by
  have height : level (rankTokenTarget h)=2*h+1 := rankTokenFamily_level h none none
  have count : size (rankTokenTarget h)+1=2^(h+1) := rankTokenFamily_slots h none none
  have exponential : 8≤2^h := by
    have power := Nat.pow_le_pow_right (by decide : 0<2) large
    exact power
  have capacity : 6*2^h≤2^(2*h) := by
    have paid := Nat.mul_le_mul_right (2^h) (show 6≤2^h by omega)
    have identity : 2^(2*h)=2^h*2^h := by
      rw [show 2*h=h+h by omega,Nat.pow_add]
    rw [identity]
    exact paid
  have lower : 2^((level (rankTokenTarget h)-1)/2+1)≤slots-(size (rankTokenTarget h)+1) := by
    rw [height,count,show (2*h+1-1)/2+1=h+1 by omega,Nat.pow_succ]
    omega
  have upper : slots-(size (rankTokenTarget h)+1)≤2^(level (rankTokenTarget h)-1) := by
    rw [height,count,show 2*h+1-1=2*h by omega,Nat.pow_succ]
    omega
  exact pad_rankToken_core (rankTokenTarget_wavl h).1 (by rw [height]; omega) slots lower upper

/-- One legal target at every exact large size forces a uniform n log2 n lower bound
for every standard no-rotation leaf-update run reaching that target. -/
theorem exact_size_rankToken_run_lower (n : Nat) (large : 64≤n) :
    ∃ t, WAVL t ∧ size t=n ∧ ∀ ops ev, ValidNoRotationRun .nil ops t ev →
      (n+1).log2*(n+1)≤16*ops.length := by
  obtain ⟨h,hlarge,he,lo,hi⟩ := rankToken_dyadic_band (n+1) (by omega)
  obtain ⟨t,valid,count,retained⟩ := rankToken_exact_padding h (n+1) hlarge lo hi
  refine ⟨t,valid,by omega,?_⟩
  intro ops ev hr
  have lower := run_length_ge_rankToken hr
  have core := rankTokenFamily_potential h none none
  change 2*rankTokenPotential (rankTokenTarget h)=h*2^h at core
  have paid := Nat.mul_le_mul_left 2 retained
  have work : h*2^h≤ops.length := by omega
  have band : h*(n+1)≤8*ops.length := by
    calc
      h*(n+1) ≤ h*(8*2^h) := Nat.mul_le_mul_left h (Nat.le_of_lt hi)
      _ = 8*(h*2^h) := by ac_rfl
      _ ≤ 8*ops.length := Nat.mul_le_mul_left 8 work
  have coefficient : h+2≤2*h := by omega
  have doubled := Nat.mul_le_mul_left 2 band
  have transfer := Nat.mul_le_mul_right (n+1) coefficient
  rw [he] at transfer
  calc
    (n+1).log2*(n+1) ≤ (2*h)*(n+1) := transfer
    _ = 2*(h*(n+1)) := by ac_rfl
    _ ≤ 2*(8*ops.length) := doubled
    _ = 16*ops.length := by omega

theorem exact_size_shortest_rankToken_lower (n : Nat) (large : 64≤n) :
    ∃ t, WAVL t ∧ size t=n ∧ (n+1).log2*(n+1)≤16*shortestDistance t := by
  obtain ⟨t,valid,count,lower⟩ := exact_size_rankToken_run_lower n large
  obtain ⟨ops,ev,hr,he⟩ := shortestDistance_attained valid
  exact ⟨t,valid,count,by rw [←he]; exact lower ops ev hr⟩

end WAVLTree
