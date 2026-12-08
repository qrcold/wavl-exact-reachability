import WAVLTree.NILWeightedBound

namespace WAVLTree

/-- Analysis-only pruning of ORIGINAL target keys. At a (2,2) root the
left lift in the old base cancels its truncation, so the left target stays.
No new reachability program or update semantics are introduced. -/
def targetPrune : Tree → Tree
  | .nil => .nil
  | .node _ 0 _ _ => .nil
  | .node key (rank+1) l r => .node key rank
      (if is22 (.node key (rank+1) l r) then l else targetPrune l)
      (targetPrune r)

theorem targetPrune_level (t : Tree) : level (targetPrune t)=level t-1 := by
  cases t with
  | nil => rfl
  | node key rank l r => cases rank <;> rfl

theorem targetPrune_size_le (t : Tree) : size (targetPrune t)≤size t := by
  induction t with
  | nil => exact Nat.le_refl _
  | node key rank l r il ir =>
      cases rank with
      | zero => simp [targetPrune,size]
      | succ rank => simp only [targetPrune,size]; split <;> omega

theorem targetPrune_rankWAVL {t : Tree} (ht : RankWAVL t) :
    RankWAVL (targetPrune t) := by
  induction ht with
  | nil => exact .nil
  | @node key rank l r hl hr el er leaf il ir =>
      cases rank with
      | zero => exact .nil
      | succ rank =>
          by_cases h22 : is22 (.node key (rank+1) l r)
          · have lc : level l=rank := by have a := h22.1; omega
            have rc : level r=rank := by have a := h22.2; omega
            have pos : 0<rank := by
              by_contra h
              have z : rank=0 := by omega
              have ln : l=.nil := level_zero_nil (by omega)
              have rn : r=.nil := level_zero_nil (by omega)
              have bad := leaf ln rn
              omega
            simp only [targetPrune,ite_eq_left h22]
            apply RankWAVL.node hl ir
            · unfold edge; exact .inl (by omega)
            · unfold edge; rw [targetPrune_level,rc]; exact .inr (by omega)
            · intro ln rn; rw [ln,level] at lc; omega
          · simp only [targetPrune,ite_eq_right h22]
            apply RankWAVL.node il ir
            · unfold edge at el ⊢; rw [targetPrune_level]; omega
            · unfold edge at er ⊢; rw [targetPrune_level]; omega
            · intro ln rn
              have a := targetPrune_level l
              have b := targetPrune_level r
              rw [ln,level] at a
              rw [rn,level] at b
              unfold is22 at h22
              unfold edge at el er
              omega

theorem targetPrune_ordered {t : Tree} {lo hi : Option Rat} (ht : Ordered lo hi t) :
    Ordered lo hi (targetPrune t) := by
  induction t generalizing lo hi with
  | nil => trivial
  | node key rank l r il ir =>
      cases rank with
      | zero => trivial
      | succ rank =>
          simp only [targetPrune,Ordered]
          split
          · exact ⟨ht.1,ht.2.1,ir ht.2.2⟩
          · exact ⟨ht.1,il ht.2.1,ir ht.2.2⟩

theorem targetPrune_wavl {t : Tree} (ht : WAVL t) : WAVL (targetPrune t) :=
  ⟨targetPrune_rankWAVL ht.1,targetPrune_ordered ht.2⟩

/-- Exact semiconjugacy with the OLD static base, including its old keys. -/
theorem structuralBase_targetPrune {t : Tree} (ht : RankWAVL t) :
    structuralBase (targetPrune t)=truncate (structuralBase t) := by
  induction ht with
  | nil => rfl
  | @node key rank l r hl hr el er leaf il ir =>
      cases rank with
      | zero => rfl
      | succ rank =>
          by_cases h22 : is22 (.node key (rank+1) l r)
          · have lc : level l=rank := by have a := h22.1; omega
            have no22 : ¬is22 (.node key rank l (targetPrune r)) := by
              unfold is22
              omega
            simp only [targetPrune,ite_eq_left h22,structuralBase,ite_eq_right no22,
              truncate,truncate_lift_any,ir]
          · have no22 : ¬is22 (.node key rank (targetPrune l) (targetPrune r)) := by
              simp only [is22] at h22 ⊢
              rw [targetPrune_level,targetPrune_level]
              unfold edge at el er
              omega
            simp only [targetPrune,ite_eq_right h22,structuralBase,ite_eq_right no22,
              truncate,il,ir]

theorem targetPrune_size_lt {t : Tree} (ht : RankWAVL t) (hne : t≠.nil) :
    size (targetPrune t)<size t := by
  induction ht with
  | nil => contradiction
  | @node key rank l r hl hr el er leaf il ir =>
      cases rank with
      | zero => simp [targetPrune,size]
      | succ rank =>
          by_cases h22 : is22 (.node key (rank+1) l r)
          · have rn : r≠.nil := by
              intro eq
              have rc := h22.2
              rw [eq,level] at rc
              have lc := h22.1
              have ln : l=.nil := level_zero_nil (by omega)
              have bad := leaf ln eq
              omega
            have cut := ir rn
            simp only [targetPrune,ite_eq_left h22,size]
            omega
          · simp only [targetPrune,ite_eq_right h22,size]
            by_cases ln : l=.nil
            · have rn : r≠.nil := by intro eq; have bad := leaf ln eq; omega
              have cut := ir rn
              have keep := targetPrune_size_le l
              omega
            · have cut := il ln
              have keep := targetPrune_size_le r
              omega

def targetCuts : Nat → Tree → Tree
  | 0,t => t
  | k+1,t => targetPrune (targetCuts k t)

theorem targetCuts_rankWAVL (k : Nat) {t : Tree} (ht : RankWAVL t) :
    RankWAVL (targetCuts k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact targetPrune_rankWAVL ih

theorem targetCuts_wavl (k : Nat) {t : Tree} (ht : WAVL t) : WAVL (targetCuts k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact targetPrune_wavl ih

theorem targetCuts_level (k : Nat) (t : Tree) : level (targetCuts k t)=level t-k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [targetCuts,targetPrune_level,ih]; omega

theorem targetCuts_size_le (k : Nat) (t : Tree) : size (targetCuts k t)≤size t := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact (targetPrune_size_le _).trans ih

theorem structuralBase_targetCuts (k : Nat) {t : Tree} (ht : RankWAVL t) :
    structuralBase (targetCuts k t)=cut k (structuralBase t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [targetCuts,structuralBase_targetPrune (targetCuts_rankWAVL k ht),ih]
      rfl

theorem target_cut_count_exact (k : Nat) {t : Tree} (ht : RankWAVL t) :
    deletionPathCount (structuralBase (targetCuts k t)) 0 =
      deletionPathCount (cut k (structuralBase t)) 0 := by
  rw [structuralBase_targetCuts k ht]

end WAVLTree
