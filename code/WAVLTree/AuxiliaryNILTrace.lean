import WAVLTree.AuxiliaryConstruction

namespace WAVLTree

theorem RunStates.dynamic_nil_invariant {original pool start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hp : OriginalProvenance 0 original pool) (ho : Ordered none none pool)
    (hstart : ∀ key, key ∈ keys start → key ∈ keys pool) (hops : OpsFrom pool ops) :
    ∀ current, current ∈ start :: states →
      (∀ key, key ∈ keys current → key ∈ keys pool) ∧
      auxLiveCount original current = originalGapMassWhere (targetKey current) original pool ∧
      auxLiveCount original current ≤ originalGapMass original pool ∧
      (∀ key, key ∈ liveAuxKeys original current →
        ∃ path, OriginalNILKeyOwner original pool key path) := by
  have hsub := h.keys_subset_original hstart hops
  have hvalid : WAVL start := by
    cases h with
    | nil ht => exact ht
    | cons hs _ => exact hs.beforeValid
  intro current hm
  have hc : WAVL current := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hvalid
    · exact h.all_valid current hm
  have hk : ∀ key, key ∈ keys current → key ∈ keys pool := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hstart
    · exact hsub.2 current hm
  have he := hp.dynamic_gap_sum ho hc.2 hk
  exact ⟨hk, he, by rw [he]; exact hp.dynamic_gap_bound _,
    fun key hm => dynamic_auxiliary_owner hp hk hm⟩

theorem OriginalNILCover.current_branch_bound {original pool gap current : Tree}
    {path : List Side} {covers : Nat}
    (h : OriginalNILCover 0 original pool path covers gap) (ht : RankWAVL original) :
    liveCountWhere (targetKey current) gap ≤ size original ∧
      liveCountWhere (targetKey current) gap + 1 ≤ 2 ^ covers := by
  have hb := liveCountWhere_le_size (targetKey current) gap
  have hs := coverCount_gap_linear h ht
  have he := h.gap_lifts.size_add_one
  constructor <;> omega

theorem OriginalNILCover.current_branch_keys_auxiliary {original pool gap current : Tree}
    {path : List Side} {covers : Nat}
    (h : OriginalNILCover 0 original pool path covers gap)
    (ho : Ordered none none pool) {key : Rat}
    (hg : key ∈ keys gap) (hc : key ∈ keys current) :
    key ∈ liveAuxKeys original current :=
  (liveAuxKeys_mem original current key).mpr ⟨hc, h.gap_keys_auxiliary ho key hg⟩

theorem At.ordered_focus {focus root : Tree} {path : List Side}
    (h : At focus root path) (ho : Ordered none none root) : Ordered none none focus := by
  induction h with
  | here => exact ho
  | left hs ih => exact ih (ordered_global_of_bounded ho.2.1)
  | right hs ih => exact ih (ordered_global_of_bounded ho.2.2)

theorem CountedConstruction.nil_branch_peaks {target base : Tree}
    {ops : List Operation} {ev : List Event} {costs : List Nat}
    (h : CountedConstruction target ops ev base costs) :
    ∃ states, RunStates .nil ops target ev states ∧
      ∀ path covers gap, OriginalNILCover 0 target base path covers gap →
        livePeakWhere (targetKey gap) .nil states = size gap := by
  obtain ⟨states, hs, hp, _⟩ := h.lifecycle_trace
  refine ⟨states, hs, ?_⟩
  intro path covers gap hc
  rw [hp]
  have ho := hc.gap_at.ordered_focus h.base_avl.2
  rw [key_intersection_symmetric ho h.base_avl.2]
  apply liveCountWhere_eq_size
  intro key hk
  simp [targetKey, hc.gap_at.keys_subset key hk]

end WAVLTree
