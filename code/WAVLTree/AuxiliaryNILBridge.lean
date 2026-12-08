import WAVLTree.AuxiliaryLifecycle

namespace WAVLTree

theorem OriginalProvenance.keys_subset {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) :
    ∀ key, key ∈ keys original → key ∈ keys expanded := by
  induction h with
  | nil => simp [keys]
  | same hl hr ihl ihr =>
      intro key hk
      simp only [keys, List.mem_cons, List.mem_append] at hk ⊢
      exact hk.elim Or.inl (fun hk => Or.inr (hk.elim (fun h => Or.inl (ihl key h))
        (fun h => Or.inr (ihr key h))))
  | marked h22 hl hr ihl ihr =>
      intro key hk
      simp only [keys, List.mem_cons, List.mem_append] at hk ⊢
      exact hk.elim Or.inl (fun hk => Or.inr (hk.elim (fun h => Or.inl (ihl key h))
        (fun h => Or.inr (ihr key h))))

theorem OriginalProvenance.ordered {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) {lo hi : Option Rat}
    (ho : Ordered lo hi expanded) : Ordered lo hi original := by
  induction h generalizing lo hi with
  | nil => trivial
  | same hl hr ihl ihr => exact ⟨ho.1, ihl ho.2.1, ihr ho.2.2⟩
  | marked h22 hl hr ihl ihr => exact ⟨ho.1, ihl ho.2.1, ihr ho.2.2⟩

/-! This sum visits each external NIL of the ORIGINAL skeleton once.
It counts actual gap nodes, not cover layers. -/
def originalGapMass : Tree → Tree → Nat
  | .nil, expanded => size expanded
  | .node _ _ l r, .node _ _ cl cr => originalGapMass l cl + originalGapMass r cr
  | .node _ _ _ _, .nil => 0

theorem OriginalProvenance.size_exact {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) :
    size expanded = size original + originalGapMass original expanded := by
  induction h <;> simp only [originalGapMass, size] at * <;> omega

theorem OriginalProvenance.original_live_exact {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) (ho : Ordered none none expanded) :
    origLiveCount original expanded = size original := by
  have hsub := h.keys_subset
  have hno := ordered_keys_nodup (h.ordered ho)
  have hne : ((keys expanded).filter (targetKey original)).Nodup :=
    (ordered_keys_nodup ho).filter (targetKey original)
  have hlo : (keys original).length ≤ ((keys expanded).filter (targetKey original)).length := by
    apply hno.length_le_of_subset
    intro key hk
    simp [List.mem_filter, targetKey, hsub key hk, hk]
  have hhi : ((keys expanded).filter (targetKey original)).length ≤ (keys original).length := by
    apply hne.length_le_of_subset
    intro key hk
    simpa [targetKey] using (List.mem_filter.mp hk).2
  change liveCountWhere (targetKey original) expanded = size original
  rw [liveCountWhere_filter, size_eq_keys_length]
  omega

theorem OriginalProvenance.aux_live_exact {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) (ho : Ordered none none expanded) :
    auxLiveCount original expanded = originalGapMass original expanded ∧
      auxLiveCount original expanded + size original = size expanded := by
  have hs := h.size_exact
  have ho' := h.original_live_exact ho
  have hp := liveCountWhere_partition (targetKey original) expanded
  change origLiveCount original expanded + auxLiveCount original expanded = size expanded at hp
  constructor <;> omega

theorem OriginalProvenance.aux_live_bound {original expanded : Tree}
    (h : OriginalProvenance 0 original expanded)
    (ht : RankWAVL original) (ho : Ordered none none expanded) :
    auxLiveCount original expanded ≤ externalNIL original * size original := by
  have hb := expanded_predecessor_size_by_original_nil ht h
  have he := (h.aux_live_exact ho).2
  omega

theorem At.keys_subset {focus root : Tree} {path : List Side} (h : At focus root path) :
    ∀ key, key ∈ keys focus → key ∈ keys root := by
  induction h with
  | here => exact fun _ hk => hk
  | left hc ih => intro key hk; simp [keys, ih key hk]
  | right hc ih => intro key hk; simp [keys, ih key hk]

private theorem ordered_left_right_disjoint {root : Rat} {l r : Tree}
    {lo hi : Option Rat} (hl : Ordered lo (some root) l)
    (hr : Ordered (some root) hi r) {key : Rat}
    (hkl : key ∈ keys l) (hkr : key ∈ keys r) : False :=
  (Rat.lt_iff_le_and_not_ge.mp (ordered_keys_below hl key hkl)).2
    (Rat.le_of_lt (ordered_keys_above hr key hkr))

theorem OriginalNILCover.gap_keys_auxiliary {c covers : Nat}
    {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path covers gap)
    {lo hi : Option Rat} (ho : Ordered lo hi expanded) :
    ∀ key, key ∈ keys gap → key ∉ keys original := by
  induction h generalizing lo hi with
  | nil => simp [keys]
  | sameLeft hc hr ih =>
      intro key hk horig
      have hin := hc.gap_at.keys_subset key hk
      simp only [keys, List.mem_cons, List.mem_append] at horig
      rcases horig with heq | hleft | hright
      · subst key
        exact (Rat.lt_iff_le_and_not_ge.mp (ordered_keys_below ho.2.1 _ hin)).2 Rat.le_refl
      · exact ih ho.2.1 key hk hleft
      · exact ordered_left_right_disjoint ho.2.1 ho.2.2 hin (hr.keys_subset key hright)
  | sameRight hl hc ih =>
      intro key hk horig
      have hin := hc.gap_at.keys_subset key hk
      simp only [keys, List.mem_cons, List.mem_append] at horig
      rcases horig with heq | hleft | hright
      · subst key
        exact (Rat.lt_iff_le_and_not_ge.mp (ordered_keys_above ho.2.2 _ hin)).2 Rat.le_refl
      · exact ordered_left_right_disjoint ho.2.1 ho.2.2 (hl.keys_subset key hleft) hin
      · exact ih ho.2.2 key hk hright
  | markedLeft h22 hc hr ih =>
      intro key hk horig
      have hin := hc.gap_at.keys_subset key hk
      simp only [keys, List.mem_cons, List.mem_append] at horig
      rcases horig with heq | hleft | hright
      · subst key
        exact (Rat.lt_iff_le_and_not_ge.mp (ordered_keys_below ho.2.1 _ hin)).2 Rat.le_refl
      · exact ih ho.2.1 key hk hleft
      · exact ordered_left_right_disjoint ho.2.1 ho.2.2 hin (hr.keys_subset key hright)
  | markedRight h22 hl hc ih =>
      intro key hk horig
      have hin := hc.gap_at.keys_subset key hk
      simp only [keys, List.mem_cons, List.mem_append] at horig
      rcases horig with heq | hleft | hright
      · subst key
        exact (Rat.lt_iff_le_and_not_ge.mp (ordered_keys_above ho.2.2 _ hin)).2 Rat.le_refl
      · exact ordered_left_right_disjoint ho.2.1 ho.2.2 (hl.keys_subset key hleft) hin
      · exact ih ho.2.2 key hk hright

theorem OriginalNILCover.gap_live_exact {c covers : Nat}
    {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path covers gap)
    (ho : Ordered none none expanded) :
    auxLiveCount original gap = size gap ∧ size gap + 1 = 2 ^ covers := by
  refine ⟨liveCountWhere_eq_size ?_, h.gap_lifts.size_add_one⟩
  intro key hk
  simp [targetKey, h.gap_keys_auxiliary ho key hk]

def OriginalNILKeyOwner (original pool : Tree) (key : Rat) (path : List Side) : Prop :=
  ∃ covers gap, OriginalNILCover 0 original pool path covers gap ∧ key ∈ keys gap

theorem OriginalProvenance.auxiliary_owner_exists {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) {key : Rat}
    (hk : key ∈ keys expanded) (hn : key ∉ keys original) :
    ∃ path covers gap, OriginalNILCover c original expanded path covers gap ∧ key ∈ keys gap := by
  induction h with
  | nil hg => exact ⟨[], _, _, .nil hg, hk⟩
  | same hl hr ihl ihr =>
      simp only [keys, List.mem_cons, List.mem_append] at hk hn
      rcases hk with heq | hk | hk
      · exact False.elim (hn (Or.inl heq))
      · obtain ⟨path, covers, gap, hc, hg⟩ := ihl hk (fun hx => hn (Or.inr (Or.inl hx)))
        exact ⟨.left :: path, covers, gap, .sameLeft hc hr, hg⟩
      · obtain ⟨path, covers, gap, hc, hg⟩ := ihr hk (fun hx => hn (Or.inr (Or.inr hx)))
        exact ⟨.right :: path, covers, gap, .sameRight hl hc, hg⟩
  | marked h22 hl hr ihl ihr =>
      simp only [keys, List.mem_cons, List.mem_append] at hk hn
      rcases hk with heq | hk | hk
      · exact False.elim (hn (Or.inl heq))
      · obtain ⟨path, covers, gap, hc, hg⟩ := ihl hk (fun hx => hn (Or.inr (Or.inl hx)))
        exact ⟨.left :: path, covers, gap, .markedLeft h22 hc hr, hg⟩
      · obtain ⟨path, covers, gap, hc, hg⟩ := ihr hk (fun hx => hn (Or.inr (Or.inr hx)))
        exact ⟨.right :: path, covers, gap, .markedRight h22 hl hc, hg⟩

/-! Dynamic states need only a pool inclusion. The original skeleton and
cover counts stay attached to the expanded pool, not to the changing state. -/
theorem dynamic_auxiliary_owner {original pool current : Tree}
    (hp : OriginalProvenance 0 original pool)
    (hs : ∀ key, key ∈ keys current → key ∈ keys pool)
    {key : Rat} (hk : key ∈ liveAuxKeys original current) :
    ∃ path, OriginalNILKeyOwner original pool key path := by
  have hm := (liveAuxKeys_mem original current key).mp hk
  obtain ⟨path, covers, gap, hc, hg⟩ := hp.auxiliary_owner_exists (hs key hm.1) hm.2
  exact ⟨path, covers, gap, hc, hg⟩

def originalGapMassWhere (p : Rat → Bool) : Tree → Tree → Nat
  | .nil, pool => liveCountWhere p pool
  | .node _ _ l r, .node _ _ cl cr =>
      originalGapMassWhere p l cl + originalGapMassWhere p r cr
  | .node _ _ _ _, .nil => 0

theorem OriginalProvenance.weighted_gap_sum {c : Nat} {original pool : Tree}
    (h : OriginalProvenance c original pool) (p : Rat → Bool) :
    liveCountWhere p pool = liveCountWhere p original + originalGapMassWhere p original pool := by
  induction h <;> simp only [originalGapMassWhere, liveCountWhere] at * <;> omega

theorem key_intersection_symmetric {first second : Tree}
    (hf : Ordered none none first) (hs : Ordered none none second) :
    liveCountWhere (targetKey first) second = liveCountWhere (targetKey second) first := by
  rw [liveCountWhere_filter, liveCountWhere_filter]
  have hnf : ((keys first).filter (targetKey second)).Nodup :=
    (ordered_keys_nodup hf).filter _
  have hns : ((keys second).filter (targetKey first)).Nodup :=
    (ordered_keys_nodup hs).filter _
  apply Nat.le_antisymm
  · apply hns.length_le_of_subset
    intro key hk
    simp only [List.mem_filter] at hk ⊢
    have hm : key ∈ keys first := by simpa [targetKey] using hk.2
    exact ⟨hm, by simpa [targetKey] using hk.1⟩
  · apply hnf.length_le_of_subset
    intro key hk
    simp only [List.mem_filter] at hk ⊢
    have hm : key ∈ keys second := by simpa [targetKey] using hk.2
    exact ⟨hm, by simpa [targetKey] using hk.1⟩

theorem OriginalProvenance.dynamic_gap_sum {c : Nat} {original pool current : Tree}
    (h : OriginalProvenance c original pool)
    (hp : Ordered none none pool) (hc : Ordered none none current)
    (hsub : ∀ key, key ∈ keys current → key ∈ keys pool) :
    auxLiveCount original current =
      originalGapMassWhere (targetKey current) original pool := by
  have hs := h.weighted_gap_sum (targetKey current)
  have hpool := key_intersection_symmetric hc hp
  have horig := key_intersection_symmetric hc (h.ordered hp)
  have hall : liveCountWhere (targetKey pool) current = size current := by
    apply liveCountWhere_eq_size
    intro key hk
    simp [targetKey, hsub key hk]
  have hpart := liveCountWhere_partition (targetKey original) current
  change origLiveCount original current + auxLiveCount original current = size current at hpart
  change liveCountWhere (targetKey current) original = origLiveCount original current at horig
  omega

theorem OriginalProvenance.dynamic_gap_bound {c : Nat} {original pool : Tree}
    (h : OriginalProvenance c original pool) (p : Rat → Bool) :
    originalGapMassWhere p original pool ≤ originalGapMass original pool := by
  induction h with
  | nil => exact liveCountWhere_le_size p _
  | same hl hr ihl ihr => simp only [originalGapMassWhere, originalGapMass]; omega
  | marked h22 hl hr ihl ihr => simp only [originalGapMassWhere, originalGapMass]; omega

theorem missing_original_key_no_provenance {c : Nat} {original current : Tree}
    {key : Rat} (hk : key ∈ keys original) (hm : key ∉ keys current) :
    ¬ OriginalProvenance c original current := by
  intro hp
  exact hm (hp.keys_subset key hk)

end WAVLTree
