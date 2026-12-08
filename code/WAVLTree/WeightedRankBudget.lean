import WAVLTree.CompletionPowerLower

namespace WAVLTree

noncomputable def weightedRankRatio : ℝ := completionGoldenRatio/Real.sqrt 2
noncomputable def weightedRankConstant : ℝ := weightedRankRatio/(weightedRankRatio-1)

noncomputable def weightedRankMass : Tree→ℝ
  | .nil => 0
  | .node _ r l u => completionGoldenRatio^(r+1)+weightedRankMass l+weightedRankMass u

noncomputable def weightedRankVolume : Tree→ℝ
  | .nil => 0
  | .node k r l u => weightedRankMass (.node k r l u)+weightedRankVolume l+weightedRankVolume u

theorem weightedRankMass_nonneg (t : Tree) : 0≤weightedRankMass t := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  induction t with
  | nil => exact le_refl 0
  | node k r l u il ir => simp only [weightedRankMass]; positivity

theorem weightedRankVolume_nonneg (t : Tree) : 0≤weightedRankVolume t := by
  induction t with
  | nil => exact le_refl 0
  | node k r l u il ir =>
    have mass := weightedRankMass_nonneg (.node k r l u)
    simp only [weightedRankVolume]
    positivity

theorem weightedRankRatio_gt_one : 1<weightedRankRatio := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  have g2 := completionGoldenRatio_sq
  have root := Real.sqrt_nonneg (2:ℝ)
  have square := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have rp : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold weightedRankRatio
  apply (lt_div_iff₀ rp).mpr
  nlinarith [completionGoldenRatio_bounds.1]

theorem weightedRankConstant_pos : 0<weightedRankConstant := by
  have qp : 0<weightedRankRatio := by linarith [weightedRankRatio_gt_one]
  unfold weightedRankConstant
  exact div_pos qp (by linarith [weightedRankRatio_gt_one])

theorem weightedRankConstant_balance :
    weightedRankConstant*weightedRankRatio=weightedRankConstant+weightedRankRatio := by
  have nz : weightedRankRatio-1≠0 := by linarith [weightedRankRatio_gt_one]
  have identity : weightedRankConstant*(weightedRankRatio-1)=weightedRankRatio := by
    unfold weightedRankConstant
    exact div_mul_cancel₀ _ nz
  nlinarith only [identity]

/-- The density bound is proved directly from rank edges, without importing the old sharp chain. -/
theorem weightedRank_sqrt_slots {t : Tree} (valid : RankWAVL t) :
    (Real.sqrt 2)^level t≤(size t+1:ℝ) := by
  have root : 1≤Real.sqrt (2:ℝ) := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  induction valid with
  | nil => norm_num [level,size]
  | @node k r l u hl hr el er leaf il ir =>
    cases r with
    | zero =>
      have upper : Real.sqrt (2:ℝ)≤2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg (2:ℝ)]
      simp only [level,Nat.zero_add,pow_one,size,Nat.cast_add,Nat.cast_one]
      have lp : (0:ℝ)≤size l := by positivity
      have rp : (0:ℝ)≤size u := by positivity
      linarith
    | succ r =>
      have dl : r≤level l := by unfold edge at el; omega
      have dr : r≤level u := by unfold edge at er; omega
      have pl := pow_le_pow_right₀ root dl
      have pr := pow_le_pow_right₀ root dr
      change (Real.sqrt 2)^(r+2)≤_
      rw [pow_add,Real.sq_sqrt (by norm_num)]
      simp only [size,Nat.cast_add,Nat.cast_one]
      linarith only [il,ir,pl,pr]

theorem weightedRank_root_power {t : Tree} (valid : RankWAVL t) :
    completionGoldenRatio^level t≤(size t+1:ℝ)*weightedRankRatio^level t := by
  have rp : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have identity : completionGoldenRatio=Real.sqrt 2*weightedRankRatio := by
    unfold weightedRankRatio
    field_simp
  rw [identity,mul_pow]
  exact mul_le_mul_of_nonneg_right (weightedRank_sqrt_slots valid)
    (pow_nonneg (by linarith [weightedRankRatio_gt_one]) _)

private theorem weightedRank_mass_join (S₁ S₂ : ℝ) (r : Nat) :
    weightedRankConstant*(S₁+S₂)*weightedRankRatio^(r+1)=
      (S₁+S₂)*weightedRankRatio^(r+1)+
        weightedRankConstant*S₁*weightedRankRatio^r+weightedRankConstant*S₂*weightedRankRatio^r := by
  rw [pow_succ]
  calc
    _ = (S₁+S₂)*weightedRankRatio^r*(weightedRankConstant*weightedRankRatio) := by ring
    _ = (S₁+S₂)*weightedRankRatio^r*(weightedRankConstant+weightedRankRatio) := by rw [weightedRankConstant_balance]
    _ = _ := by ring

theorem weightedRankMass_level_bound {t : Tree} (valid : RankWAVL t) :
    weightedRankMass t≤weightedRankConstant*(size t+1:ℝ)*weightedRankRatio^level t := by
  have cp := weightedRankConstant_pos
  have qp := weightedRankRatio_gt_one
  induction valid with
  | nil => simp only [weightedRankMass,size,level,Nat.cast_zero,zero_add,pow_zero,mul_one]; positivity
  | @node k r l u hl hr el er leaf il ir =>
    have dl : level l≤r := by unfold edge at el; omega
    have dr : level u≤r := by unfold edge at er; omega
    have pl := pow_le_pow_right₀ qp.le dl
    have pr := pow_le_pow_right₀ qp.le dr
    have left := il.trans (mul_le_mul_of_nonneg_left pl (show 0≤weightedRankConstant*(size l+1:ℝ) by positivity))
    have right := ir.trans (mul_le_mul_of_nonneg_left pr (show 0≤weightedRankConstant*(size u+1:ℝ) by positivity))
    have root := weightedRank_root_power (RankWAVL.node (k:=k) hl hr el er leaf)
    have slots : (size l+1:ℝ)+(size u+1:ℝ)=(size (.node k r l u)+1:ℝ) := by
      simp only [size,Nat.cast_add,Nat.cast_one]
      ring
    have join := weightedRank_mass_join (size l+1:ℝ) (size u+1:ℝ) r
    rw [slots] at join
    simp only [weightedRankMass,level] at root ⊢
    linarith only [left,right,root,join]

private theorem weightedRank_volume_join (S₁ S₂ : ℝ) (r : Nat) :
    weightedRankConstant^2*(S₁+S₂)*weightedRankRatio^(r+1)=
      weightedRankConstant*(S₁+S₂)*weightedRankRatio^(r+1)+
        weightedRankConstant^2*S₁*weightedRankRatio^r+weightedRankConstant^2*S₂*weightedRankRatio^r := by
  have balance := congrArg (fun x : ℝ => weightedRankConstant*x) weightedRankConstant_balance
  have identity : weightedRankConstant^2*weightedRankRatio=
      weightedRankConstant^2+weightedRankConstant*weightedRankRatio := by nlinarith only [balance]
  rw [pow_succ]
  calc
    _ = (S₁+S₂)*weightedRankRatio^r*(weightedRankConstant^2*weightedRankRatio) := by ring
    _ = (S₁+S₂)*weightedRankRatio^r*(weightedRankConstant^2+weightedRankConstant*weightedRankRatio) := by rw [identity]
    _ = _ := by ring

theorem weightedRankVolume_level_bound {t : Tree} (valid : RankWAVL t) :
    weightedRankVolume t≤weightedRankConstant^2*(size t+1:ℝ)*weightedRankRatio^level t := by
  have cp := weightedRankConstant_pos
  have qp := weightedRankRatio_gt_one
  induction valid with
  | nil => simp only [weightedRankVolume,size,level,Nat.cast_zero,zero_add,pow_zero,mul_one]; positivity
  | @node k r l u hl hr el er leaf il ir =>
    have dl : level l≤r := by unfold edge at el; omega
    have dr : level u≤r := by unfold edge at er; omega
    have pl := pow_le_pow_right₀ qp.le dl
    have pr := pow_le_pow_right₀ qp.le dr
    have left := il.trans (mul_le_mul_of_nonneg_left pl (show 0≤weightedRankConstant^2*(size l+1:ℝ) by positivity))
    have right := ir.trans (mul_le_mul_of_nonneg_left pr (show 0≤weightedRankConstant^2*(size u+1:ℝ) by positivity))
    have mass := weightedRankMass_level_bound (RankWAVL.node (k:=k) hl hr el er leaf)
    have slots : (size l+1:ℝ)+(size u+1:ℝ)=(size (.node k r l u)+1:ℝ) := by
      simp only [size,Nat.cast_add,Nat.cast_one]
      ring
    have join := weightedRank_volume_join (size l+1:ℝ) (size u+1:ℝ) r
    rw [slots] at join
    simp only [weightedRankVolume,level] at mass ⊢
    linarith only [left,right,mass,join]

theorem weightedRank_sqrt_power :
    (Real.sqrt 2)^completionPowerExponent=completionGoldenRatio := by
  have gp : 0<completionGoldenRatio := by linarith [completionGoldenRatio_bounds.1]
  have rp : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have square : ((Real.sqrt 2)^completionPowerExponent)^2=completionGoldenRatio^2 := by
    rw [←Real.rpow_mul_natCast rp.le,mul_comm completionPowerExponent (↑(2:Nat):ℝ),
      Real.rpow_natCast_mul rp.le,Real.sq_sqrt (by norm_num),completion_two_rpow]
  nlinarith [Real.rpow_pos_of_pos rp completionPowerExponent]

theorem weightedRank_ratio_exponent :
    (Real.sqrt 2)^(completionPowerExponent-1)=weightedRankRatio := by
  have rp : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  unfold weightedRankRatio
  apply (eq_div_iff rp.ne').mpr
  calc
    _ = (Real.sqrt 2)^((completionPowerExponent-1)+1) := by rw [Real.rpow_add rp,Real.rpow_one]
    _ = (Real.sqrt 2)^completionPowerExponent := by congr 1; ring
    _ = completionGoldenRatio := weightedRank_sqrt_power

theorem weightedRank_ratio_density {t : Tree} (valid : RankWAVL t) :
    weightedRankRatio^level t≤(size t+1:ℝ)^(completionPowerExponent-1) := by
  have ep : 0≤completionPowerExponent-1 := by linarith [completionPowerExponent_gt_one]
  have density := weightedRank_sqrt_slots valid
  have raised := Real.rpow_le_rpow (by positivity : 0≤(Real.sqrt 2)^level t) density ep
  rw [←Real.rpow_natCast_mul (Real.sqrt_nonneg (2:ℝ)),
    mul_comm (level t:ℝ) (completionPowerExponent-1),
    Real.rpow_mul_natCast (Real.sqrt_nonneg (2:ℝ)),weightedRank_ratio_exponent] at raised
  exact raised

theorem weightedRankVolume_power_bound {t : Tree} (valid : RankWAVL t) :
    weightedRankVolume t≤weightedRankConstant^2*(size t+1:ℝ)^completionPowerExponent := by
  have levelBound := weightedRankVolume_level_bound valid
  have density := weightedRank_ratio_density valid
  have scaled := mul_le_mul_of_nonneg_left density
    (show 0≤weightedRankConstant^2*(size t+1:ℝ) by positivity)
  have power : (size t+1:ℝ)*(size t+1:ℝ)^(completionPowerExponent-1)=
      (size t+1:ℝ)^completionPowerExponent := by
    calc
      _ = (size t+1:ℝ)^(1:ℝ)*(size t+1:ℝ)^(completionPowerExponent-1) := by rw [Real.rpow_one]
      _ = (size t+1:ℝ)^(1+(completionPowerExponent-1)) := by
        rw [Real.rpow_add (by positivity : 0<(size t+1:ℝ))]
      _ = _ := by congr 1; ring
  have combined := levelBound.trans scaled
  rw [mul_assoc, power] at combined
  exact combined

end WAVLTree
