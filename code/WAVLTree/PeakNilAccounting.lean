import WAVLTree.PeakSize

/-! Ghost provenance for the original target. `inherited` counts lifts applied
at distinct original ancestors. `marked` records the predecessor replacement
at one original `(2,2)` node: only its original left child gains a cover.
Auxiliary nodes live exclusively in the `nil` case. -/

namespace WAVLTree

inductive OriginalProvenance : Nat → Tree → Tree → Prop where
  | nil {inherited : Nat} {expanded : Tree}
      (hgap : NestedLiftGap inherited expanded) :
      OriginalProvenance inherited .nil expanded
  | same {inherited rank : Nat} {key : Rat} {l r cl cr : Tree}
      (hl : OriginalProvenance inherited l cl)
      (hr : OriginalProvenance inherited r cr) :
      OriginalProvenance inherited (.node key rank l r)
        (.node key (rank + inherited) cl cr)
  | marked {inherited rank : Nat} {key : Rat} {l r cl cr : Tree}
      (h22 : is22 (.node key rank l r))
      (hl : OriginalProvenance (inherited + 1) l cl)
      (hr : OriginalProvenance inherited r cr) :
      OriginalProvenance inherited (.node key rank l r)
        (.node key (rank + inherited) cl cr)

theorem nestedLiftGap_level {k : Nat} {gap : Tree}
    (h : NestedLiftGap k gap) : level gap = k := by
  induction h with
  | zero => rfl
  | succ h aux lo hi ih =>
      rw [lift_level]
      omega

theorem NestedLiftGap.rankAVL {k : Nat} {gap : Tree}
    (h : NestedLiftGap k gap) : RankAVL gap := by
  induction h with
  | zero => exact RankAVL.nil
  | succ h aux lo hi ih => exact rankAVL_lift_valid aux lo hi ih

theorem NestedLiftGap.no22 {k : Nat} {gap : Tree}
    (h : NestedLiftGap k gap) : No22 gap := rankAVL_no22 h.rankAVL

theorem OriginalProvenance.level_shift {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded) :
    level expanded = level original + c := by
  cases h with
  | nil hgap => simpa [level] using nestedLiftGap_level hgap
  | same hl hr => change _ + 1 = (_ + 1) + _; omega
  | marked h22 hl hr => change _ + 1 = (_ + 1) + _; omega

theorem OriginalProvenance.root22_original {c : Nat}
    {original expanded : Tree}
    (hprov : OriginalProvenance c original expanded)
    (h22 : is22 expanded) : is22 original := by
  cases hprov with
  | nil hgap =>
      cases expanded with
      | nil => exact False.elim h22
      | node key rank l r => exact False.elim (hgap.no22.1 h22)
  | @same inherited rank key l r cl cr hl hr =>
      have hleft := hl.level_shift
      have hright := hr.level_shift
      change level cl + 2 = rank + c + 1 ∧
        level cr + 2 = rank + c + 1 at h22
      change level l + 2 = rank + 1 ∧ level r + 2 = rank + 1
      omega
  | @marked inherited rank key l r cl cr horiginal hl hr =>
      have hleft := hl.level_shift
      have hcurrent := h22.1
      have horiginal := horiginal.1
      change level cl + 2 = rank + c + 1 at hcurrent
      omega

theorem originalProvenance_refl (t : Tree) :
    OriginalProvenance 0 t t := by
  induction t with
  | nil => exact OriginalProvenance.nil (NestedLiftGap.zero)
  | node key rank l r ihl ihr =>
      simpa using OriginalProvenance.same ihl ihr

theorem OriginalProvenance.lift_cover {c : Nat} {original expanded : Tree}
    (h : OriginalProvenance c original expanded)
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    OriginalProvenance (c + 1) original (lift aux lo hi expanded) := by
  induction h generalizing lo hi with
  | nil hgap => exact OriginalProvenance.nil (NestedLiftGap.succ hgap aux lo hi)
  | @same inherited rank key l r cl cr hl hr ihl ihr =>
      simpa only [lift, Nat.add_assoc] using
        (OriginalProvenance.same (ihl lo (some key))
          (ihr (some key) hi))
  | @marked inherited rank key l r cl cr h22 hl hr ihl ihr =>
      simpa only [lift, Nat.add_assoc] using
        (OriginalProvenance.marked h22 (ihl lo (some key))
          (ihr (some key) hi))

theorem OriginalProvenance.mark_current22 {c rank : Nat}
    {original a b : Tree} {key : Rat}
    (hprov : OriginalProvenance c original (.node key rank a b))
    (h22 : is22 (.node key rank a b))
    (aux : Option Rat → Option Rat → Rat) (lo hi : Option Rat) :
    OriginalProvenance c original
      (.node key rank (lift aux lo hi a) b) := by
  cases hprov with
  | nil hgap => exact False.elim (hgap.no22.1 h22)
  | same hl hr =>
      exact OriginalProvenance.marked
        ((OriginalProvenance.same hl hr).root22_original h22)
        (hl.lift_cover aux lo hi) hr
  | marked horiginal hl hr =>
      have hleft := hl.level_shift
      have hcurrent := h22.1
      have horiginal := horiginal.1
      omega

/-! A cover belongs to one external NIL of the original tree. The `marked`
constructors are the only places where its count can increase. In particular,
nodes created inside `gap` never become ancestors in this relation. -/
inductive OriginalNILCover : Nat → Tree → Tree → List Side → Nat → Tree → Prop where
  | nil {c : Nat} {gap : Tree} (hgap : NestedLiftGap c gap) :
      OriginalNILCover c .nil gap [] c gap
  | sameLeft {c rank k : Nat} {key : Rat} {l r cl cr gap : Tree}
      {path : List Side}
      (hl : OriginalNILCover c l cl path k gap)
      (hr : OriginalProvenance c r cr) :
      OriginalNILCover c (.node key rank l r)
        (.node key (rank + c) cl cr) (.left :: path) k gap
  | sameRight {c rank k : Nat} {key : Rat} {l r cl cr gap : Tree}
      {path : List Side}
      (hl : OriginalProvenance c l cl)
      (hr : OriginalNILCover c r cr path k gap) :
      OriginalNILCover c (.node key rank l r)
        (.node key (rank + c) cl cr) (.right :: path) k gap
  | markedLeft {c rank k : Nat} {key : Rat} {l r cl cr gap : Tree}
      {path : List Side}
      (h22 : is22 (.node key rank l r))
      (hl : OriginalNILCover (c + 1) l cl path k gap)
      (hr : OriginalProvenance c r cr) :
      OriginalNILCover c (.node key rank l r)
        (.node key (rank + c) cl cr) (.left :: path) k gap
  | markedRight {c rank k : Nat} {key : Rat} {l r cl cr gap : Tree}
      {path : List Side}
      (h22 : is22 (.node key rank l r))
      (hl : OriginalProvenance (c + 1) l cl)
      (hr : OriginalNILCover c r cr path k gap) :
      OriginalNILCover c (.node key rank l r)
        (.node key (rank + c) cl cr) (.right :: path) k gap

def Original22Ancestor (original : Tree) (externalPath : List Side)
    (depth : Nat) : Prop :=
  ∃ stem suffix focus,
    externalPath = stem ++ suffix ∧
    stem.length = depth ∧
    At focus original stem ∧ is22 focus

theorem original22Ancestor_left {key : Rat} {rank : Nat}
    {l r : Tree} {path : List Side} {d : Nat}
    (h : Original22Ancestor l path d) :
    Original22Ancestor (.node key rank l r) (.left :: path) (d + 1) := by
  rcases h with ⟨stem, suffix, focus, hpath, hlen, hat, h22⟩
  refine ⟨.left :: stem, suffix, focus, ?_, ?_, At.left hat, h22⟩
  · simp [hpath]
  · simp [hlen]

theorem original22Ancestor_right {key : Rat} {rank : Nat}
    {l r : Tree} {path : List Side} {d : Nat}
    (h : Original22Ancestor r path d) :
    Original22Ancestor (.node key rank l r) (.right :: path) (d + 1) := by
  rcases h with ⟨stem, suffix, focus, hpath, hlen, hat, h22⟩
  refine ⟨.right :: stem, suffix, focus, ?_, ?_, At.right hat, h22⟩
  · simp [hpath]
  · simp [hlen]

private theorem nodup_succ_depths {depths : List Nat}
    (h : depths.Nodup) : (depths.map Nat.succ).Nodup := by
  exact List.Pairwise.map Nat.succ
    (fun a b hab heq => hab (Nat.succ.inj heq)) h

theorem OriginalNILCover.distinct_original22_ancestors
    {c k : Nat} {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path k gap) :
    ∃ markedDepths : List Nat,
      markedDepths.Nodup ∧
      markedDepths.length + c = k ∧
      (∀ d, d ∈ markedDepths → Original22Ancestor original path d) := by
  induction h with
  | nil hgap =>
      exact ⟨[], by simp, by simp, by intro d hmem; cases hmem⟩
  | @sameLeft c rank k key l r cl cr gap path hl hr ih =>
      rcases ih with ⟨depths, hnodup, hlen, hatt⟩
      refine ⟨depths.map Nat.succ, nodup_succ_depths hnodup, ?_, ?_⟩
      · simpa only [List.length_map] using hlen
      · intro d hmem
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨d0, hmem, rfl⟩
        exact original22Ancestor_left (hatt d0 hmem)
  | @sameRight c rank k key l r cl cr gap path hl hr ih =>
      rcases ih with ⟨depths, hnodup, hlen, hatt⟩
      refine ⟨depths.map Nat.succ, nodup_succ_depths hnodup, ?_, ?_⟩
      · simpa only [List.length_map] using hlen
      · intro d hmem
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨d0, hmem, rfl⟩
        exact original22Ancestor_right (hatt d0 hmem)
  | @markedLeft c rank k key l r cl cr gap path h22 hl hr ih =>
      rcases ih with ⟨depths, hnodup, hlen, hatt⟩
      refine ⟨0 :: depths.map Nat.succ, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨by simp, nodup_succ_depths hnodup⟩
      · simp only [List.length_cons, List.length_map]
        omega
      · intro d hmem
        simp only [List.mem_cons, List.mem_map] at hmem
        rcases hmem with rfl | ⟨d0, hd, rfl⟩
        · exact ⟨[], .left :: path, .node key rank l r,
            by simp, rfl, At.here, h22⟩
        · exact original22Ancestor_left (hatt d0 hd)
  | @markedRight c rank k key l r cl cr gap path h22 hl hr ih =>
      rcases ih with ⟨depths, hnodup, hlen, hatt⟩
      refine ⟨depths.map Nat.succ, nodup_succ_depths hnodup, ?_, ?_⟩
      · simpa only [List.length_map] using hlen
      · intro d hmem
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨d0, hmem, rfl⟩
        exact original22Ancestor_right (hatt d0 hmem)

theorem OriginalNILCover.original_path_count {c k : Nat}
    {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path k gap) :
    ∃ originals, OriginalExternal22 original path originals ∧
      k ≤ c + originals := by
  induction h with
  | nil hgap => exact ⟨0, OriginalExternal22.nil, by omega⟩
  | @sameLeft c rank k key l r cl cr gap path hl hr ih =>
      rcases ih with ⟨originals, hpath, hle⟩
      refine ⟨(if is22 (.node key rank l r) then 1 else 0) + originals,
        OriginalExternal22.left hpath, ?_⟩
      omega
  | @sameRight c rank k key l r cl cr gap path hl hr ih =>
      rcases ih with ⟨originals, hpath, hle⟩
      refine ⟨(if is22 (.node key rank l r) then 1 else 0) + originals,
        OriginalExternal22.right hpath, ?_⟩
      omega
  | @markedLeft c rank k key l r cl cr gap path h22 hl hr ih =>
      rcases ih with ⟨originals, hpath, hle⟩
      refine ⟨1 + originals, ?_, ?_⟩
      · simpa [h22] using
          (OriginalExternal22.left (key := key) (rank := rank) (r := r) hpath)
      · omega
  | @markedRight c rank k key l r cl cr gap path h22 hl hr ih =>
      rcases ih with ⟨originals, hpath, hle⟩
      refine ⟨1 + originals, ?_, ?_⟩
      · simpa [h22] using
          (OriginalExternal22.right (key := key) (rank := rank) (l := l) hpath)
      · omega

theorem original_nil_cover_rank_bound {original expanded gap : Tree}
    {path : List Side} {k : Nat}
    (hcover : OriginalNILCover 0 original expanded path k gap)
    (hvalid : RankWAVL original) :
    2 * k ≤ level original := by
  rcases hcover.original_path_count with ⟨originals, hpath, hcount⟩
  have hrank := original_external_22_rank_bound hpath hvalid
  omega

theorem original_nil_gap_linear {original expanded gap : Tree}
    {path : List Side} {k : Nat}
    (hcover : OriginalNILCover 0 original expanded path k gap)
    (hvalid : RankWAVL original)
    (hgap : NestedLiftGap k gap) :
    size gap ≤ size original := by
  have hrank := original_nil_cover_rank_bound hcover hvalid
  have hpow := rankWAVL_pow_size_bound k hvalid hrank
  have hsize := nested_lift_size_bound hgap
  omega

theorem OriginalNILCover.gap_lifts {c k : Nat}
    {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path k gap) :
    NestedLiftGap k gap := by
  induction h with
  | nil hgap => exact hgap
  | sameLeft hl hr ih => exact ih
  | sameRight hl hr ih => exact ih
  | markedLeft h22 hl hr ih => exact ih
  | markedRight h22 hl hr ih => exact ih

theorem OriginalNILCover.gap_at {c k : Nat}
    {original expanded gap : Tree} {path : List Side}
    (h : OriginalNILCover c original expanded path k gap) :
    At gap expanded path := by
  induction h with
  | nil hgap => exact At.here
  | sameLeft hl hr ih => exact At.left ih
  | sameRight hl hr ih => exact At.right ih
  | markedLeft h22 hl hr ih => exact At.left ih
  | markedRight h22 hl hr ih => exact At.right ih

theorem At.focus_unique {first second root : Tree}
    {path : List Side} (hfirst : At first root path)
    (hsecond : At second root path) : first = second := by
  induction hfirst with
  | here => cases hsecond; rfl
  | left hchild ih =>
      cases hsecond with
      | left hsecondChild => exact ih hsecondChild
  | right hchild ih =>
      cases hsecond with
      | right hsecondChild => exact ih hsecondChild

theorem OriginalProvenance.cover_of_external {c originals : Nat}
    {original expanded : Tree} {path : List Side}
    (hprov : OriginalProvenance c original expanded)
    (hexternal : OriginalExternal22 original path originals) :
    ∃ k gap, OriginalNILCover c original expanded path k gap := by
  induction hprov generalizing path originals with
  | nil hgap =>
      cases hexternal
      exact ⟨_, _, OriginalNILCover.nil hgap⟩
  | same hl hr ihl ihr =>
      cases hexternal with
      | left hchild =>
          rcases ihl hchild with ⟨k, gap, hcover⟩
          exact ⟨k, gap, OriginalNILCover.sameLeft hcover hr⟩
      | right hchild =>
          rcases ihr hchild with ⟨k, gap, hcover⟩
          exact ⟨k, gap, OriginalNILCover.sameRight hl hcover⟩
  | marked h22 hl hr ihl ihr =>
      cases hexternal with
      | left hchild =>
          rcases ihl hchild with ⟨k, gap, hcover⟩
          exact ⟨k, gap, OriginalNILCover.markedLeft h22 hcover hr⟩
      | right hchild =>
          rcases ihr hchild with ⟨k, gap, hcover⟩
          exact ⟨k, gap, OriginalNILCover.markedRight h22 hl hcover⟩

def coverCount (original expanded : Tree)
    (externalPath : List Side) (k : Nat) : Prop :=
  ∃ gap, OriginalNILCover 0 original expanded externalPath k gap

theorem coverCount_unique {original expanded : Tree}
    {path : List Side} {k₁ k₂ : Nat}
    (h₁ : coverCount original expanded path k₁)
    (h₂ : coverCount original expanded path k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨gap₁, hgap₁⟩
  rcases h₂ with ⟨gap₂, hgap₂⟩
  have hsame : gap₁ = gap₂ := hgap₁.gap_at.focus_unique hgap₂.gap_at
  have hl₁ := nestedLiftGap_level hgap₁.gap_lifts
  have hl₂ := nestedLiftGap_level hgap₂.gap_lifts
  rw [hsame] at hl₁
  omega

theorem coverCount_of_original_external {original expanded : Tree}
    {path : List Side} {originals : Nat}
    (hprov : OriginalProvenance 0 original expanded)
    (hexternal : OriginalExternal22 original path originals) :
    ∃ k, coverCount original expanded path k := by
  rcases hprov.cover_of_external hexternal with ⟨k, gap, hcover⟩
  exact ⟨k, gap, hcover⟩

theorem coverCount_distinct_original22_rank_bound
    {original expanded : Tree} {path : List Side} {k : Nat}
    (hcount : coverCount original expanded path k)
    (hvalid : RankWAVL original) :
    ∃ markedDepths : List Nat,
      markedDepths.Nodup ∧
      markedDepths.length = k ∧
      (∀ d, d ∈ markedDepths → Original22Ancestor original path d) ∧
      2 * k ≤ level original := by
  rcases hcount with ⟨gap, hcover⟩
  rcases hcover.distinct_original22_ancestors with
    ⟨depths, hnodup, hlen, hatt⟩
  refine ⟨depths, hnodup, by omega, hatt, ?_⟩
  exact original_nil_cover_rank_bound hcover hvalid

theorem coverCount_gap_linear {original expanded gap : Tree}
    {path : List Side} {k : Nat}
    (hcover : OriginalNILCover 0 original expanded path k gap)
    (hvalid : RankWAVL original) :
    size gap ≤ size original := by
  rcases coverCount_distinct_original22_rank_bound
      (show coverCount original expanded path k from ⟨gap, hcover⟩)
      hvalid with ⟨depths, hnodup, hlen, hatt, hrank⟩
  have hpow := rankWAVL_pow_size_bound k hvalid hrank
  have hsize := nested_lift_size_bound hcover.gap_lifts
  omega

/-! Structural sum of original-node contribution and the contributions
at each original external NIL. The gap bound is applied only at `nil`. -/
theorem OriginalProvenance.size_by_gaps {c budget : Nat}
    {original expanded : Tree}
    (hprov : OriginalProvenance c original expanded)
    (hgapBound : ∀ path k gap,
      OriginalNILCover c original expanded path k gap → size gap ≤ budget) :
    size expanded ≤ size original + externalNIL original * budget := by
  induction hprov with
  | nil hgap =>
      have hb := hgapBound [] _ _ (OriginalNILCover.nil hgap)
      simpa [size, externalNIL] using hb
  | same hl hr ihl ihr =>
      have bl := ihl (by
        intro path k gap hcover
        exact hgapBound (.left :: path) k gap
          (OriginalNILCover.sameLeft hcover hr))
      have br := ihr (by
        intro path k gap hcover
        exact hgapBound (.right :: path) k gap
          (OriginalNILCover.sameRight hl hcover))
      simp only [size, externalNIL, Nat.add_mul]
      omega
  | marked h22 hl hr ihl ihr =>
      have bl := ihl (by
        intro path k gap hcover
        exact hgapBound (.left :: path) k gap
          (OriginalNILCover.markedLeft h22 hcover hr))
      have br := ihr (by
        intro path k gap hcover
        exact hgapBound (.right :: path) k gap
          (OriginalNILCover.markedRight h22 hl hcover))
      simp only [size, externalNIL, Nat.add_mul]
      omega

theorem expanded_predecessor_size_by_original_nil
    {original expanded : Tree}
    (hvalid : RankWAVL original)
    (hprov : OriginalProvenance 0 original expanded) :
    size expanded ≤ size original +
      externalNIL original * size original := by
  apply hprov.size_by_gaps
  intro path k gap hcover
  exact coverCount_gap_linear hcover hvalid

theorem expanded_predecessor_quadratic_by_original_nil
    {original expanded : Tree}
    (hvalid : RankWAVL original)
    (hprov : OriginalProvenance 0 original expanded)
    (hpositive : 1 ≤ size original) :
    size expanded ≤ 3 * size original * size original := by
  have hsum := expanded_predecessor_size_by_original_nil hvalid hprov
  rw [externalNIL_eq_size_add_one] at hsum
  have htwo : size original + 1 ≤ 2 * size original := by omega
  have hmul := Nat.mul_le_mul_right (size original) htwo
  have hthree :
      size original + (size original + 1) * size original ≤
      3 * size original * size original := by
    have hsq : size original ≤ size original * size original := by
      simpa using (Nat.mul_le_mul_right (size original) hpositive)
    calc
      size original + (size original + 1) * size original ≤
          size original + 2 * size original * size original :=
        Nat.add_le_add_left hmul _
      _ ≤ size original * size original +
          2 * size original * size original :=
        Nat.add_le_add_right hsq _
      _ = 3 * size original * size original := by
        simp only [Nat.mul_assoc]
        omega
  exact Nat.le_trans hsum hthree

end WAVLTree
