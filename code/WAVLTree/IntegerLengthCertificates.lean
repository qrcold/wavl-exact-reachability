import WAVLTree.RealLengthLower

namespace WAVLTree
noncomputable section

/-- Parameters of the existing biased-threshold template, not a new construction. -/
structure BiasedCertificate where
  layers : Nat
  density : Nat
  pellShift : Nat
  payment : Nat
  budget : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- Finite sufficient conditions. No infinite-family conclusion is hidden in this predicate. -/
def ValidBiasedCertificate (c : BiasedCertificate) : Prop :=
  0<c.layers ∧ 0<c.density ∧ 0<c.budget ∧ c.payment≤2*c.layers ∧
  2^c.payment*(pellCoeff c.pellShift).1 ≤ (biasedCoeff c.layers).1 ∧
  2^c.payment*(pellCoeff c.pellShift).2 ≤ (biasedCoeff c.layers).2 ∧
  2^(c.density+c.layers) ≤ 3^c.budget ∧
  4^c.density*10^c.layers ≤ 3^(2*c.layers)*3^c.budget ∧
  3^c.budget ≤ 2^c.ceiling ∧
  c.ceiling < 2*(c.density+c.layers) ∧
  c.ceiling*3+4 ≤ 4*(c.density+c.layers)+2 ∧
  2*c.layers-c.payment < 2*c.density+c.pellShift

instance (c : BiasedCertificate) : Decidable (ValidBiasedCertificate c) :=
  by unfold ValidBiasedCertificate; infer_instance

def BiasedCertificate.gain (c : BiasedCertificate) : Nat := 2*c.density+c.pellShift
def BiasedCertificate.loss (c : BiasedCertificate) : Nat := 2*c.layers-c.payment
def BiasedCertificate.exponent (c : BiasedCertificate) : ℝ :=
  certificateExponent c.gain c.loss c.budget
def certificateTarget (c : BiasedCertificate) (m : Nat) : Tree :=
  biasedThreshold (c.layers*m) (c.density*m) 0 none none
def certificateCore (c : BiasedCertificate) (m : Nat) : Tree := shiftedClone (certificateTarget c m)

theorem certificateTarget_wavl (c : BiasedCertificate) (m : Nat) : WAVL (certificateTarget c m) := by
  refine ⟨biasedThreshold_rank ..,biasedThreshold_ordered _ _ _ ?_⟩
  intro a z ha; cases ha

theorem certificateTarget_level (c : BiasedCertificate) (m : Nat) :
    level (certificateTarget c m) = 2*(c.density+c.layers)*m+1 := by
  rw [certificateTarget, biasedThreshold_level]
  congr 1; ring

theorem certificateTarget_sizes_unbounded (c : BiasedCertificate) (valid : ValidBiasedCertificate c)
    (bound : Nat) : ∃ m, bound<size (certificateTarget c m) := by
  refine ⟨bound+1,?_⟩
  have slots := biasedThreshold_slots_lower (c.layers*(bound+1)) (c.density*(bound+1)) 0 none none
  have layers := valid.1
  have index : bound+1 ≤ c.layers*(bound+1) := by nlinarith
  have power := Nat.pow_le_pow_right (by decide : 0<2) index
  have strict := Nat.lt_two_pow_self (n := bound+1)
  change 2^(c.layers*(bound+1)) ≤ size (certificateTarget c (bound+1))+1 at slots
  omega

theorem certificate_block_gain (c : BiasedCertificate) (valid : ValidBiasedCertificate c) (r t : Nat) :
    2^c.payment*biasedPell r (t+c.pellShift) ≤ biasedPell (r+c.layers) t := by
  obtain ⟨_,_,_,_,a,b,_⟩ := valid
  rw [Nat.add_comm r c.layers, biasedPell_add,
    pell_sequence_shift (biasedPell r) (biasedPell_tail r) c.pellShift t]
  have total := Nat.add_le_add (Nat.mul_le_mul_right (biasedPell r t) a)
    (Nat.mul_le_mul_right (biasedPell r (t+1)) b)
  simpa only [Nat.mul_add, Nat.mul_assoc] using total

theorem certificate_iterated_gain (c : BiasedCertificate) (valid : ValidBiasedCertificate c) (m t : Nat) :
    2^(c.payment*m)*shiftBudget (t+c.pellShift*m) ≤ biasedPell (c.layers*m) t := by
  induction m generalizing t with
  | zero => simp [biasedPell]
  | succ m ih =>
    have a := Nat.mul_le_mul_left (2^c.payment) (ih (t+c.pellShift))
    have block := certificate_block_gain c valid (c.layers*m) t
    rw [show t+c.pellShift+c.pellShift*m = t+c.pellShift*(m+1) by ring] at a
    rw [show c.layers*m+c.layers = c.layers*(m+1) by ring] at block
    rw [show c.payment*(m+1) = c.payment+c.payment*m by ring, Nat.pow_add]
    exact Nat.le_trans (by simpa only [Nat.mul_assoc] using a) block

theorem certificateTarget_energy (c : BiasedCertificate) (valid : ValidBiasedCertificate c) (m : Nat) :
    shiftBudget (c.gain*m+1) ≤ 2^(c.loss*m)*baseEnergy (certificateTarget c m) := by
  have credit := biasedThreshold_energy_credit (c.layers*m) (c.density*m) 0 0 none none
  simp only [Nat.add_zero,Nat.zero_add,targetEnergyProfile_base] at credit
  have iter := certificate_iterated_gain c valid m (2*(c.density*m)+1)
  rw [show 2*(c.density*m)+1+c.pellShift*m = c.gain*m+1 by dsimp [BiasedCertificate.gain]; ring] at iter
  have joined := Nat.le_trans iter credit
  have pay := valid.2.2.2.1
  have power : 2^(2*(c.layers*m)) = 2^(c.payment*m)*2^(c.loss*m) := by
    rw [← Nat.pow_add]
    congr 1
    dsimp [BiasedCertificate.loss]
    have diff := Nat.sub_add_cancel pay
    nlinarith
  rw [power] at joined
  have result : 2^(c.payment*m)*shiftBudget (c.gain*m+1) ≤
      2^(c.payment*m)*(2^(c.loss*m)*baseEnergy (certificateTarget c m)) := by
    simpa only [certificateTarget,Nat.mul_assoc] using joined
  exact Nat.le_of_mul_le_mul_left result (Nat.pow_pos (by decide : 0<2))

theorem certificateTarget_slots (c : BiasedCertificate) (valid : ValidBiasedCertificate c) (m : Nat) :
    size (certificateTarget c m)+1 ≤ 4*3^(c.budget*m) := by
  obtain ⟨_,_,_,_,_,_,ha,hb,_⟩ := valid
  have first : 2^((c.density+c.layers)*m) ≤ 3^(c.budget*m) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left ha m
  have second : 4^(c.density*m)*10^(c.layers*m) ≤ 3^(2*(c.layers*m))*3^(c.budget*m) := by
    have h := Nat.pow_le_pow_left hb m
    simpa only [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc] using h
  have bound := biasedThreshold_slots_upper (c.layers*m) (c.density*m) 0 none none
  simp only [Nat.zero_add] at bound
  rw [show c.density*m+c.layers*m+1 = (c.density+c.layers)*m+1 by ring, Nat.pow_succ] at bound
  have scaled := Nat.mul_le_mul_left (3^(2*(c.layers*m))) first
  have total : 3^(2*(c.layers*m))*(size (certificateTarget c m)+1) ≤
      3^(2*(c.layers*m))*(4*3^(c.budget*m)) := by
    dsimp only [certificateTarget]
    nlinarith
  exact Nat.le_of_mul_le_mul_left total (Nat.pow_pos (by decide : 0<3))

theorem certificateCore_valid (c : BiasedCertificate) (m : Nat) : RankWAVL (certificateCore c m) :=
  shiftedClone_valid (certificateTarget_wavl c m).1 (by rw [certificateTarget_level]; omega)

theorem certificateCore_bounds (c : BiasedCertificate) (valid : ValidBiasedCertificate c) (m : Nat) :
    level (certificateCore c m) = 2*(c.density+c.layers)*m+3 ∧
    size (certificateCore c m)+1 ≤ 8*3^(c.budget*m) ∧
    shiftBudget (c.gain*m+1) ≤ 2^(c.loss*m)*recipeLength (certificateCore c m) := by
  have metadata := clone_slots_level (certificateTarget c m)
  have slots := certificateTarget_slots c valid m
  have energy := certificateTarget_energy c valid m
  have len := (clone_recipe_lengths (certificateTarget c m)).2
  have lift := target_profile_lift_ge (certificateTarget_wavl c m).1
  rw [targetEnergyProfile_base] at lift
  have exposed : baseEnergy (certificateTarget c m) ≤ recipeLength (certificateCore c m) := by
    dsimp only [certificateCore]; omega
  refine ⟨?_,?_,Nat.le_trans energy (Nat.mul_le_mul_left (2^(c.loss*m)) exposed)⟩
  · dsimp only [certificateCore]; rw [metadata.2.2.2,certificateTarget_level]
  · dsimp only [certificateCore]; omega

theorem certificate_exact_padding (c : BiasedCertificate) (valid : ValidBiasedCertificate c)
    (m slots : Nat) (hm : 2≤m) (lo : 16*3^(c.budget*m)≤slots)
    (hi : slots≤16*3^(c.budget*(m+1))) :
    ∃ t, WAVL t ∧ size t+1=slots ∧ shiftBudget (c.gain*m+1) ≤ 2^(c.loss*m)*recipeLength t := by
  obtain ⟨height,count,energy⟩ := certificateCore_bounds c valid m
  obtain ⟨_,_,_,_,_,_,lower,_,upper,gap,start,_⟩ := valid
  have pLo : 2^((c.density+c.layers)*m) ≤ 3^(c.budget*m) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left lower m
  have pHi : 3^(c.budget*(m+1)) ≤ 2^(c.ceiling*(m+1)) := by
    simpa only [Nat.pow_mul] using Nat.pow_le_pow_left upper (m+1)
  have lowerPad : 2^((level (certificateCore c m)-1)/2+1) ≤ slots-(size (certificateCore c m)+1) := by
    rw [height,show (2*(c.density+c.layers)*m+3-1)/2+1 = (c.density+c.layers)*m+2 by
      simp only [Nat.mul_assoc]; omega,
      Nat.pow_add]
    simp only [Nat.reducePow]
    omega
  have indices : c.ceiling*(m+1)+4 ≤ 2*(c.density+c.layers)*m+2 := by
    have growth := Nat.mul_le_mul_right (m-2) (Nat.le_of_lt gap)
    have decomp : m=m-2+2 := by omega
    nlinarith
  have upperPad : slots-(size (certificateCore c m)+1) ≤ 2^(level (certificateCore c m)-1) := by
    rw [height,show 2*(c.density+c.layers)*m+3-1=2*(c.density+c.layers)*m+2 by omega]
    have scaled := Nat.mul_le_mul_left 16 pHi
    have power : 16*2^(c.ceiling*(m+1)) = 2^(c.ceiling*(m+1)+4) := by
      rw [Nat.pow_add]; simp [Nat.mul_comm]
    rw [power] at scaled
    have mono := Nat.pow_le_pow_right (by decide : 0<2) indices
    omega
  obtain ⟨t,ht,countEq,len⟩ := pad_recipe_core (certificateCore_valid c m)
    (by rw [height]; omega) slots lowerPad upperPad
  exact ⟨t,ht,countEq,Nat.le_trans energy (Nat.mul_le_mul_left (2^(c.loss*m)) len)⟩

/-- The finite certificate generates witnesses for all large exact sizes in the unchanged recipe. -/
theorem certificate_integer_every_size (c : BiasedCertificate) (valid : ValidBiasedCertificate c)
    (n : Nat) (hn : 16*3^(2*c.budget)≤n+1) :
    ∃ m t ops ev base costs states, 2≤m ∧
      16*3^(c.budget*m)≤n+1 ∧ n+1≤16*3^(c.budget*(m+1)) ∧ WAVL t ∧ size t=n ∧
      LeftLiftConstruction t ops ev base costs ∧ OriginalSpaceWitness t ops ev base costs states ∧
      shiftBudget (c.gain*m+1) ≤ 2^(c.loss*m)*ops.length := by
  have qb := valid.2.2.1
  have base : 2≤3^c.budget := by
    have h := Nat.pow_le_pow_right (by decide : 0<3) qb
    exact Nat.le_trans (by decide : 2≤3) (by simpa using h)
  have start : 16*(3^c.budget)^2≤n+1 := by rw [← Nat.pow_mul]; simpa [Nat.mul_comm] using hn
  obtain ⟨m,hm,lo,hi⟩ := geometric_size_band (3^c.budget) 16 (n+1) base (by decide) start
  rw [← Nat.pow_mul] at lo hi
  obtain ⟨t,ht,count,credit⟩ := certificate_exact_padding c valid m (n+1) hm lo hi
  obtain ⟨ops,ev,base,costs,states,hc,hw,len⟩ := wavl_exact_recipe_length ht
  exact ⟨m,t,ops,ev,base,costs,states,hm,lo,hi,ht,by omega,hc,hw,by rwa [len]⟩

theorem certificate_real_every_size (c : BiasedCertificate) (valid : ValidBiasedCertificate c)
    (n : Nat) (hn : 16*3^(2*c.budget)≤n+1) :
    ∃ t ops ev base costs states, WAVL t ∧ size t=n ∧ LeftLiftConstruction t ops ev base costs ∧
      OriginalSpaceWitness t ops ev base costs states ∧
      ((16*(3 : ℝ)^c.budget)^c.exponent)⁻¹*(n+1 : ℝ)^c.exponent ≤ (ops.length : ℝ) := by
  obtain ⟨m,t,ops,ev,base,costs,states,_,_,hi,ht,count,hc,hw,credit⟩ :=
    certificate_integer_every_size c valid n hn
  obtain ⟨_,_,qb,_,_,_,_,_,_,_,_,positive⟩ := valid
  refine ⟨t,ops,ev,base,costs,states,ht,count,hc,hw,?_⟩
  simpa only [BiasedCertificate.exponent,BiasedCertificate.gain,BiasedCertificate.loss,Nat.cast_add,Nat.cast_one] using
    pell_credit_to_real_power positive qb hi credit

theorem valid_certificate_lower_bound (c : BiasedCertificate) (valid : ValidBiasedCertificate c) :
    RealLengthLowerBound c.exponent := by
  refine ⟨((16*(3 : ℝ)^c.budget)^c.exponent)⁻¹,?_,16*3^(2*c.budget)-1,?_⟩
  · exact inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  · intro n hn
    apply certificate_real_every_size c valid
    omega

end
end WAVLTree
