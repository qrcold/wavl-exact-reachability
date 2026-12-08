import WAVLTree.Update

/-!
Depth ordered insertion for an exact AVL search tree.  `DepthFrontier target d current`
means that every target node above depth `d` is present, while nodes at depth
`d` may be present in any subset.  The ranks in `current` are the heights of
its present subtrees, so this relation includes the intermediate rank
assignment, not just its unranked BST shape.
-/

namespace WAVLTree

def height : Tree → Nat
  | .nil => 0
  | .node _ _ l r => max (height l) (height r) + 1

def heightNode (key : Rat) (l r : Tree) : Tree :=
  .node key (max (level l) (level r)) l r

inductive DepthFrontier : Tree → Nat → Tree → Prop where
  | nil (d : Nat) : DepthFrontier .nil d .nil
  | absent {k r l t} : DepthFrontier (.node k r l t) 0 .nil
  | present {k r l t} :
      DepthFrontier (.node k r l t) 0 (.node k 0 .nil .nil)
  | node {k r l t d l' t'}
      (hl : DepthFrontier l d l')
      (hr : DepthFrontier t d t') :
      DepthFrontier (.node k r l t) (d + 1) (heightNode k l' t')

inductive ShapePruned : Tree → Tree → Prop where
  | drop (target : Tree) : ShapePruned target .nil
  | node {k r rank l t l' t'}
      (hl : ShapePruned l l') (hr : ShapePruned t t') :
      ShapePruned (.node k r l t) (.node k rank l' t')

def keyAtPath : Tree → List Bool → Option Rat
  | .nil, _ => none
  | .node k _ _ _, [] => some k
  | .node _ _ l _, false :: path => keyAtPath l path
  | .node _ _ _ t, true :: path => keyAtPath t path

theorem ShapePruned.keyAtPath {target current : Tree}
    (h : ShapePruned target current) (path : List Bool) (key : Rat)
    (hkey : keyAtPath current path = some key) :
    keyAtPath target path = some key := by
  induction h generalizing path with
  | drop target => cases path <;> cases hkey
  | node hl hr ihl ihr =>
      cases path with
      | nil =>
          simp only [WAVLTree.keyAtPath] at hkey ⊢
          exact hkey
      | cons side rest =>
          cases side with
          | false => exact ihl rest hkey
          | true => exact ihr rest hkey

theorem DepthFrontier.shapePruned {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) : ShapePruned target current := by
  induction h with
  | nil => exact ShapePruned.drop .nil
  | absent => exact ShapePruned.drop _
  | present => exact ShapePruned.node (ShapePruned.drop _) (ShapePruned.drop _)
  | node hl hr ihl ihr => exact ShapePruned.node ihl ihr

theorem DepthFrontier.keyAtPath {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) (path : List Bool) (key : Rat)
    (hkey : WAVLTree.keyAtPath current path = some key) :
    WAVLTree.keyAtPath target path = some key :=
  h.shapePruned.keyAtPath path key hkey

theorem rankAVL_height_eq_level {t : Tree} (h : RankAVL t) :
    height t = level t := by
  induction h with
  | nil => rfl
  | @node k r l t hl hr el er one ihl ihr =>
      simp only [height, level]
      simp only [← ihl, ← ihr] at one el er
      unfold edge at el er
      rcases one with hone | hone <;>
        (simp only [Nat.max_def]; split <;> omega)

theorem rankAVL_height_children {k : Rat} {r : Nat} {l t : Tree}
    (h : RankAVL (.node k r l t)) :
    height l ≤ height t + 1 ∧ height t ≤ height l + 1 := by
  cases h with
  | node hl hr el er one =>
      rw [rankAVL_height_eq_level hl, rankAVL_height_eq_level hr]
      rcases el with el | el <;> rcases er with er | er <;> omega

theorem heightNode_level (k : Rat) (l t : Tree) :
    level (heightNode k l t) = max (level l) (level t) + 1 := rfl

theorem heightNode_height_eq_level {k : Rat} {l t : Tree}
    (hl : height l = level l) (ht : height t = level t) :
    height (heightNode k l t) = level (heightNode k l t) := by
  simp [height, heightNode, level, hl, ht]

private theorem max_min_succ (a b d : Nat) :
    max (min a d) (min b d) + 1 = min (max a b + 1) (d + 1) := by
  simp only [Nat.max_def, Nat.min_def]
  repeat (first | omega | split)

private theorem frontier_balance_num {a b x y d : Nat}
    (hxy : x ≤ y + 1 ∧ y ≤ x + 1)
    (ha : min x d ≤ a ∧ a ≤ min x (d + 1))
    (hb : min y d ≤ b ∧ b ≤ min y (d + 1)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  simp only [Nat.min_def] at ha hb
  split at ha <;> split at ha <;> split at hb <;> split at hb <;> omega

theorem DepthFrontier.height_bounds {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) (ht : RankAVL target) :
    min (height target) d ≤ height current ∧
      height current ≤ min (height target) (d + 1) := by
  induction h with
  | nil d => simp [height]
  | absent => simp [height]
  | present => simp [height]
  | @node k r l t d l' t' hleft hright ihl ihr =>
      cases ht with
      | node htl htr el er one =>
          have bl := ihl htl
          have br := ihr htr
          have maxLo := max_min_succ (height l) (height t) d
          have maxHi := max_min_succ (height l) (height t) (d + 1)
          simp only [height, heightNode] at *
          constructor
          · rw [← maxLo]
            apply Nat.add_le_add_right
            exact Nat.max_le.mpr ⟨
              Nat.le_trans bl.1 (Nat.le_max_left _ _),
              Nat.le_trans br.1 (Nat.le_max_right _ _)⟩
          · rw [← maxHi]
            apply Nat.add_le_add_right
            exact Nat.max_le.mpr ⟨
              Nat.le_trans bl.2 (Nat.le_max_left _ _),
              Nat.le_trans br.2 (Nat.le_max_right _ _)⟩

theorem DepthFrontier.height_eq_level {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) :
    height current = level current := by
  induction h with
  | nil => rfl
  | absent => rfl
  | present => rfl
  | node hl hr ihl ihr => exact heightNode_height_eq_level ihl ihr

private theorem heightNode_rankAVL {k : Rat} {l t : Tree}
    (hl : RankAVL l) (ht : RankAVL t)
    (hbalance : level l ≤ level t + 1 ∧ level t ≤ level l + 1) :
    RankAVL (heightNode k l t) := by
  apply RankAVL.node hl ht
  · unfold edge
    rcases hbalance with ⟨h₁, h₂⟩
    simp only [Nat.max_def]
    split <;> omega
  · unfold edge
    rcases hbalance with ⟨h₁, h₂⟩
    simp only [Nat.max_def]
    split <;> omega
  ·
    simp only [Nat.max_def]
    split <;> omega

theorem DepthFrontier.rankAVL {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) (ht : RankAVL target) :
    RankAVL current := by
  induction h with
  | nil => exact RankAVL.nil
  | absent => exact RankAVL.nil
  | present =>
      apply RankAVL.node RankAVL.nil RankAVL.nil
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
  | @node k r l t d l' t' hleft hright ihl ihr =>
      cases ht with
      | node htl htr el er one =>
          apply heightNode_rankAVL (ihl htl) (ihr htr)
          rw [← hleft.height_eq_level, ← hright.height_eq_level]
          exact frontier_balance_num
            (rankAVL_height_children (k := k) (RankAVL.node htl htr el er one))
            (hleft.height_bounds htl) (hright.height_bounds htr)

theorem DepthFrontier.ordered {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) {lo hi : Option Rat}
    (ht : Ordered lo hi target) : Ordered lo hi current := by
  induction h generalizing lo hi with
  | nil => trivial
  | absent => trivial
  | present => exact ⟨ht.1, trivial, trivial⟩
  | node hl hr ihl ihr =>
      exact ⟨ht.1, ihl ht.2.1, ihr ht.2.2⟩

theorem DepthFrontier.avl {target current : Tree} {d : Nat}
    (h : DepthFrontier target d current) (ht : AVL target) :
    AVL current := ⟨h.rankAVL ht.1, h.ordered ht.2⟩

/-! Exactly one target node on the open frontier is added.  Its ancestors
    are present and its prescribed child slot is NIL. -/
inductive FrontierInsert : Tree → Nat → Tree → Rat → Tree → Prop where
  | raw {k r l t} :
      FrontierInsert (.node k r l t) 0 .nil k (.node k 0 .nil .nil)
  | left {k r l t d l₀ l₁ t₀ key}
      (hchild : FrontierInsert l d l₀ key l₁)
      (hsibling : DepthFrontier t d t₀) :
      FrontierInsert (.node k r l t) (d + 1)
        (heightNode k l₀ t₀) key (heightNode k l₁ t₀)
  | right {k r l t d l₀ t₀ t₁ key}
      (hsibling : DepthFrontier l d l₀)
      (hchild : FrontierInsert t d t₀ key t₁) :
      FrontierInsert (.node k r l t) (d + 1)
        (heightNode k l₀ t₀) key (heightNode k l₀ t₁)

theorem FrontierInsert.frontiers {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after) :
    DepthFrontier target d before ∧ DepthFrontier target d after := by
  induction h with
  | raw => exact ⟨DepthFrontier.absent, DepthFrontier.present⟩
  | left hc hs ih => exact ⟨DepthFrontier.node ih.1 hs, DepthFrontier.node ih.2 hs⟩
  | right hs hc ih => exact ⟨DepthFrontier.node hs ih.1, DepthFrontier.node hs ih.2⟩

theorem FrontierInsert.key_mem_target {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after) :
    key ∈ keys target := by
  induction h with
  | raw => simp [keys]
  | left hc hs ih => simp [keys, ih]
  | right hs hc ih => simp [keys, ih]

theorem FrontierInsert.keys_after_iff {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after) :
    ∀ k, k ∈ keys after ↔ k = key ∨ k ∈ keys before := by
  induction h with
  | raw => intro k; simp [keys]
  | left hc hs ih =>
      intro key'
      simp only [heightNode, keys, List.mem_cons, List.mem_append]
      rw [ih key']
      simp only [or_assoc, or_left_comm]
  | right hs hc ih =>
      intro key'
      simp only [heightNode, keys, List.mem_cons, List.mem_append]
      rw [ih key']
      simp only [or_left_comm]

private theorem max_growth_left {a b c : Nat}
    (h : a ≤ c ∧ c ≤ a + 1) :
    max a b ≤ max c b ∧ max c b ≤ max a b + 1 := by
  simp only [Nat.max_def]
  split <;> split <;> omega

private theorem max_growth_right {a b c : Nat}
    (h : b ≤ c ∧ c ≤ b + 1) :
    max a b ≤ max a c ∧ max a c ≤ max a b + 1 := by
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem FrontierInsert.level_growth {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after) :
    level before ≤ level after ∧ level after ≤ level before + 1 := by
  induction h with
  | raw => simp [level]
  | left hc hs ih =>
      simp only [heightNode_level]
      exact ⟨Nat.add_le_add_right (max_growth_left ih).1 1,
        Nat.le_trans (Nat.add_le_add_right (max_growth_left ih).2 1) (by omega)⟩
  | right hs hc ih =>
      simp only [heightNode_level]
      exact ⟨Nat.add_le_add_right (max_growth_right ih).1 1,
        Nat.le_trans (Nat.add_le_add_right (max_growth_right ih).2 1) (by omega)⟩

private theorem branch_growth_left {a b c : Nat}
    (hgrowth : a ≤ c ∧ c ≤ a + 1)
    (hedge : b + 1 = max c b + 1 ∨ b + 2 = max c b + 1) :
    max a b = max c b ∨
      (max c b = max a b + 1 ∧ c = max a b + 1 ∧ b = max a b) := by
  simp only [Nat.max_def] at hedge ⊢
  split at hedge <;> split <;> omega

private theorem branch_growth_right {a b c : Nat}
    (hgrowth : b ≤ c ∧ c ≤ b + 1)
    (hedge : a + 1 = max a c + 1 ∨ a + 2 = max a c + 1) :
    max a b = max a c ∨
      (max a c = max a b + 1 ∧ c = max a b + 1 ∧ a = max a b) := by
  simp only [Nat.max_def] at hedge ⊢
  split at hedge <;> split <;> omega

/-! The branch proof is the reusable no-first-rotation lemma.  The
    `DepthFrontier` theorem supplies `hafter`; the arithmetic below shows
    that a rank increase can only have a 1-sibling, so the actual classifier
    selects Promotion. -/
theorem no_first_rotation_left {k : Rat} {l l' t : Tree}
    (hgrowth : level l ≤ level l' ∧ level l' ≤ level l + 1)
    (hafter : RankAVL (heightNode k l' t)) :
    (max (level l) (level t) = max (level l') (level t) ∧
      insertBranch (max (level l) (level t)) l' t = .stop) ∨
    (max (level l') (level t) = max (level l) (level t) + 1 ∧
      insertBranch (max (level l) (level t)) l' t = .promote) := by
  cases hafter with
  | node hl ht el er one =>
      rcases branch_growth_left hgrowth er with hsame | ⟨hrise, hzero, hsibling⟩
      · left
        refine ⟨hsame, ?_⟩
        have hstop : edge (max (level l) (level t) + 1) l' ∧
            edge (max (level l) (level t) + 1) t := by
          rw [hsame]
          exact ⟨el, er⟩
        simp [insertBranch, hstop]
      · right
        exact ⟨hrise, insertBranch_promote_left hzero (by omega)⟩

theorem no_first_rotation_right {k : Rat} {l t t' : Tree}
    (hgrowth : level t ≤ level t' ∧ level t' ≤ level t + 1)
    (hafter : RankAVL (heightNode k l t')) :
    (max (level l) (level t) = max (level l) (level t') ∧
      insertBranch (max (level l) (level t)) l t' = .stop) ∨
    (max (level l) (level t') = max (level l) (level t) + 1 ∧
      insertBranch (max (level l) (level t)) l t' = .promote) := by
  cases hafter with
  | node hl ht el er one =>
      rcases branch_growth_right hgrowth el with hsame | ⟨hrise, hzero, hsibling⟩
      · left
        refine ⟨hsame, ?_⟩
        have hstop : edge (max (level l) (level t) + 1) l ∧
            edge (max (level l) (level t) + 1) t' := by
          rw [hsame]
          exact ⟨el, er⟩
        simp [insertBranch, hstop]
      · right
        exact ⟨hrise, insertBranch_promote_right hzero (by omega)⟩

/-! Search follows the target's ordered keys.  The branch lemmas above
    ensure that every ancestor of the raw insertion chooses the real
    Stop/Promotion classifier branch. -/
theorem FrontierInsert.noRotationInsert {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after)
    (ht : AVL target) :
    ∃ ev, NoRotationInsert before key after ev := by
  induction h with
  | @raw k r l t => exact ⟨[.rawInsert k], NoRotationInsert.raw k⟩
  | @left root rank l t d l₀ l₁ t₀ key hc hs ih =>
      rcases ih (avl_left_valid ht) with ⟨ev, hchild⟩
      have hkey : key < root :=
        ordered_keys_below ht.2.2.1 key hc.key_mem_target
      have hafter : RankAVL (heightNode root l₁ t₀) :=
        (DepthFrontier.node hc.frontiers.2 hs).rankAVL ht.1
      rcases no_first_rotation_left hc.level_growth hafter with
        ⟨hsame, hbranch⟩ | ⟨hrise, hbranch⟩
      · refine ⟨ev ++ [.insertStop root], ?_⟩
        simpa only [heightNode, ← hsame] using
          (NoRotationInsert.leftStop hkey hchild hbranch)
      · refine ⟨ev ++ [.promote root], ?_⟩
        simpa only [heightNode, hrise] using
          (NoRotationInsert.leftPromote hkey hchild hbranch)
  | @right root rank l t d l₀ t₀ t₁ key hs hc ih =>
      rcases ih (avl_right_valid ht) with ⟨ev, hchild⟩
      have hkey : root < key :=
        ordered_keys_above ht.2.2.2 key hc.key_mem_target
      have hafter : RankAVL (heightNode root l₀ t₁) :=
        (DepthFrontier.node hs hc.frontiers.2).rankAVL ht.1
      rcases no_first_rotation_right hc.level_growth hafter with
        ⟨hsame, hbranch⟩ | ⟨hrise, hbranch⟩
      · refine ⟨ev ++ [.insertStop root], ?_⟩
        simpa only [heightNode, ← hsame] using
          (NoRotationInsert.rightStop hkey hchild hbranch)
      · refine ⟨ev ++ [.promote root], ?_⟩
        simpa only [heightNode, hrise] using
          (NoRotationInsert.rightPromote hkey hchild hbranch)

def depthPrefix : Tree → Nat → Tree
  | .nil, _ => .nil
  | .node _ _ _ _, 0 => .nil
  | .node k _ l t, d + 1 =>
      heightNode k (depthPrefix l d) (depthPrefix t d)

@[simp] theorem depthPrefix_zero (t : Tree) : depthPrefix t 0 = .nil := by
  cases t <;> rfl

theorem depthPrefix_empty_frontier (target : Tree) (d : Nat) :
    DepthFrontier target d (depthPrefix target d) := by
  induction d generalizing target with
  | zero =>
      cases target with
      | nil => exact DepthFrontier.nil 0
      | node => exact DepthFrontier.absent
  | succ d ih =>
      cases target with
      | nil => exact DepthFrontier.nil (d + 1)
      | node k r l t => exact DepthFrontier.node (ih l) (ih t)

theorem depthPrefix_full_frontier (target : Tree) (d : Nat) :
    DepthFrontier target d (depthPrefix target (d + 1)) := by
  induction d generalizing target with
  | zero =>
      cases target with
      | nil => exact DepthFrontier.nil 0
      | node k r l t =>
          simpa [depthPrefix, heightNode, level] using
            (DepthFrontier.present (k := k) (r := r) (l := l) (t := t))
  | succ d ih =>
      cases target with
      | nil => exact DepthFrontier.nil (d + 1)
      | node k r l t => exact DepthFrontier.node (ih l) (ih t)

inductive FrontierRun (target : Tree) (d : Nat) :
    Tree → List Rat → Tree → Prop where
  | nil {current : Tree} (h : DepthFrontier target d current) :
      FrontierRun target d current [] current
  | cons {before middle after key keys}
      (hstep : FrontierInsert target d before key middle)
      (hrest : FrontierRun target d middle keys after) :
      FrontierRun target d before (key :: keys) after

theorem FrontierRun.append {target : Tree} {d : Nat}
    {start middle finish : Tree} {keys₁ keys₂ : List Rat}
    (h₁ : FrontierRun target d start keys₁ middle)
    (h₂ : FrontierRun target d middle keys₂ finish) :
    FrontierRun target d start (keys₁ ++ keys₂) finish := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hstep hrest ih => exact FrontierRun.cons hstep (ih h₂)

theorem FrontierRun.last_frontier {target : Tree} {d : Nat}
    {start finish : Tree} {keys : List Rat}
    (h : FrontierRun target d start keys finish) :
    DepthFrontier target d finish := by
  induction h with
  | nil h => exact h
  | cons hstep hrest ih => exact ih

theorem FrontierRun.lift_left {k : Rat} {r d : Nat} {l t t₀ : Tree}
    {before after : Tree} {keys : List Rat}
    (h : FrontierRun l d before keys after)
    (hs : DepthFrontier t d t₀) :
    FrontierRun (.node k r l t) (d + 1)
      (heightNode k before t₀) keys (heightNode k after t₀) := by
  induction h with
  | nil hb => exact FrontierRun.nil (DepthFrontier.node hb hs)
  | cons hstep hrest ih => exact FrontierRun.cons (FrontierInsert.left hstep hs) ih

theorem FrontierRun.lift_right {k : Rat} {r d : Nat} {l t l₀ : Tree}
    {before after : Tree} {keys : List Rat}
    (hs : DepthFrontier l d l₀)
    (h : FrontierRun t d before keys after) :
    FrontierRun (.node k r l t) (d + 1)
      (heightNode k l₀ before) keys (heightNode k l₀ after) := by
  induction h with
  | nil hb => exact FrontierRun.nil (DepthFrontier.node hs hb)
  | cons hstep hrest ih => exact FrontierRun.cons (FrontierInsert.right hs hstep) ih

theorem DepthFrontier.fill {target before : Tree} {d : Nat}
    (h : DepthFrontier target d before) :
    ∃ keys, FrontierRun target d before keys (depthPrefix target (d + 1)) := by
  induction h with
  | nil d => exact ⟨[], FrontierRun.nil (DepthFrontier.nil d)⟩
  | @absent k r l t =>
      simpa [depthPrefix, heightNode, level] using
        (show ∃ keys, FrontierRun (.node k r l t) 0 .nil keys
          (.node k 0 .nil .nil) from
          ⟨[k], FrontierRun.cons FrontierInsert.raw
            (FrontierRun.nil DepthFrontier.present)⟩)
  | @present k r l t =>
      simpa [depthPrefix, heightNode, level] using
        (show ∃ keys, FrontierRun (.node k r l t) 0
          (.node k 0 .nil .nil) keys (.node k 0 .nil .nil) from
          ⟨[], FrontierRun.nil DepthFrontier.present⟩)
  | @node k r l t d l' t' hl hr ihl ihr =>
      rcases ihl with ⟨leftKeys, leftRun⟩
      rcases ihr with ⟨rightKeys, rightRun⟩
      refine ⟨leftKeys ++ rightKeys, ?_⟩
      exact (leftRun.lift_left hr).append
        (rightRun.lift_right (depthPrefix_full_frontier l d))

inductive TargetDepth : Tree → Rat → Nat → Prop where
  | root {k r l t} : TargetDepth (.node k r l t) k 0
  | left {k r l t key d} (h : TargetDepth l key d) :
      TargetDepth (.node k r l t) key (d + 1)
  | right {k r l t key d} (h : TargetDepth t key d) :
      TargetDepth (.node k r l t) key (d + 1)

theorem TargetDepth.mem_keys {target : Tree} {key : Rat} {d : Nat}
    (h : TargetDepth target key d) : key ∈ keys target := by
  induction h with
  | root => simp [keys]
  | left h ih => simp [keys, ih]
  | right h ih => simp [keys, ih]

theorem FrontierInsert.targetDepth {target before after : Tree}
    {d : Nat} {key : Rat} (h : FrontierInsert target d before key after) :
    TargetDepth target key d := by
  induction h with
  | raw => exact TargetDepth.root
  | left hc hs ih => exact TargetDepth.left ih
  | right hs hc ih => exact TargetDepth.right ih

theorem DepthFrontier.insert_missing {target current : Tree} {d : Nat}
    (hfrontier : DepthFrontier target d current)
    {key : Rat} (hdepth : TargetDepth target key d)
    (hmissing : key ∉ keys current) :
    ∃ after, FrontierInsert target d current key after := by
  induction hdepth generalizing current with
  | root =>
      cases hfrontier with
      | absent => exact ⟨_, FrontierInsert.raw⟩
      | present => simp [keys] at hmissing
  | @left root rank left right targetKey depth hchild ih =>
      cases hfrontier with
      | @node root rank left right depth l' t' hl hr =>
          have hleft : targetKey ∉ keys l' := by
            intro hmem
            exact hmissing (by simp [keys, heightNode, hmem])
          rcases ih hl hleft with ⟨afterChild, hstep⟩
          exact ⟨_, FrontierInsert.left hstep hr⟩
  | @right root rank left right targetKey depth hchild ih =>
      cases hfrontier with
      | @node root rank left right depth l' t' hl hr =>
          have hright : targetKey ∉ keys t' := by
            intro hmem
            exact hmissing (by simp [keys, heightNode, hmem])
          rcases ih hr hright with ⟨afterChild, hstep⟩
          exact ⟨_, FrontierInsert.right hl hstep⟩

theorem DepthFrontier.insert_any_missing {target current : Tree} {d : Nat}
    (hfrontier : DepthFrontier target d current) (ht : AVL target)
    {key : Rat} (hdepth : TargetDepth target key d)
    (hmissing : key ∉ keys current) :
    ∃ after ev, DepthFrontier target d after ∧
      NoRotationInsert current key after ev ∧ AVL after := by
  rcases hfrontier.insert_missing hdepth hmissing with ⟨after, hstep⟩
  rcases hstep.noRotationInsert ht with ⟨ev, hinsert⟩
  exact ⟨after, ev, hstep.frontiers.2, hinsert,
    hstep.frontiers.2.avl ht⟩

theorem FrontierRun.allTargetDepth {target : Tree} {d : Nat}
    {start finish : Tree} {keys : List Rat}
    (h : FrontierRun target d start keys finish) :
    ∀ key, key ∈ keys → TargetDepth target key d := by
  induction h with
  | nil => intro key hmem; cases hmem
  | @cons before middle after key keys hstep hrest ih =>
      intro k hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hstep.targetDepth
      · exact ih k hmem

theorem FrontierRun.allTargetKeys {target : Tree} {d : Nat}
    {start finish : Tree} {keys : List Rat}
    (h : FrontierRun target d start keys finish) :
    ∀ key, key ∈ keys → key ∈ WAVLTree.keys target := by
  induction h with
  | nil => intro key hmem; cases hmem
  | @cons before middle after key keys hstep hrest ih =>
      intro k hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hstep.key_mem_target
      · exact ih k hmem

theorem FrontierRun.keys_after_iff {target : Tree} {d : Nat}
    {start finish : Tree} {inserted : List Rat}
    (h : FrontierRun target d start inserted finish) :
    ∀ key, key ∈ keys finish ↔ key ∈ keys start ∨ key ∈ inserted := by
  induction h with
  | nil => intro key; simp
  | @cons before middle after key inserted hstep hrest ih =>
      intro k
      rw [ih k, hstep.keys_after_iff k]
      simp only [List.mem_cons]
      simp only [or_assoc, or_left_comm, or_comm]

private theorem avl_to_wavl {t : Tree} (h : AVL t) : WAVL t :=
  ⟨rankAVL_wavl h.1, h.2⟩

theorem FrontierRun.validNoRotationRun {target : Tree} {d : Nat}
    {start finish : Tree} {keys : List Rat}
    (h : FrontierRun target d start keys finish) (ht : AVL target) :
    ∃ ev, ValidNoRotationRun start (keys.map Operation.insert) finish ev := by
  induction h with
  | nil hf =>
      exact ⟨[], ValidNoRotationRun.nil (avl_to_wavl (hf.avl ht))⟩
  | @cons before middle after key keys hstep hrest ih =>
      rcases hstep.noRotationInsert ht with ⟨ev, hi⟩
      rcases ih with ⟨more, hr⟩
      refine ⟨ev ++ more, ValidNoRotationRun.cons ?_ hr⟩
      exact ⟨NoRotationStep.insert hi,
        avl_to_wavl (hstep.frontiers.1.avl ht),
        avl_to_wavl (hstep.frontiers.2.avl ht)⟩

inductive DepthOrderedKeys (target : Tree) : Nat → List Rat → Prop where
  | nil : DepthOrderedKeys target 0 []
  | next {d keys layer}
      (hprev : DepthOrderedKeys target d keys)
      (hlayer : ∀ key, key ∈ layer → TargetDepth target key d) :
      DepthOrderedKeys target (d + 1) (keys ++ layer)

theorem DepthOrderedKeys.allTargetKeys {target : Tree} {d : Nat}
    {keys : List Rat} (h : DepthOrderedKeys target d keys) :
    ∀ key, key ∈ keys → key ∈ WAVLTree.keys target := by
  induction h with
  | nil => intro key hmem; cases hmem
  | @next d keys layer hprev hlayer ih =>
      intro key hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih key hmem
      · exact (hlayer key hmem).mem_keys

theorem depth_order_trace {target : Tree} (ht : AVL target) (d : Nat) :
    ∃ inserted ev,
      DepthOrderedKeys target d inserted ∧
      ValidNoRotationRun .nil (inserted.map Operation.insert)
        (depthPrefix target d) ev ∧
      (∀ key, key ∈ inserted ↔ key ∈ keys (depthPrefix target d)) := by
  induction d with
  | zero =>
      refine ⟨[], [], DepthOrderedKeys.nil, ?_, ?_⟩
      · simpa using (ValidNoRotationRun.nil wavl_nil)
      · intro key; simp [keys]
  | succ d ih =>
      rcases ih with ⟨prior, priorEv, horder, hrun, hkeys⟩
      rcases (depthPrefix_empty_frontier target d).fill with
        ⟨layer, hlayer⟩
      rcases hlayer.validNoRotationRun ht with ⟨layerEv, hlayerRun⟩
      refine ⟨prior ++ layer, priorEv ++ layerEv,
        DepthOrderedKeys.next horder hlayer.allTargetDepth, ?_, ?_⟩
      · simpa [List.map_append] using hrun.append hlayerRun
      · intro key
        simp only [List.mem_append]
        rw [hkeys key]
        exact (hlayer.keys_after_iff key).symm

theorem depthPrefix_eq_of_height_le {target : Tree}
    (ht : RankAVL target) {d : Nat} (hd : height target ≤ d) :
    depthPrefix target d = target := by
  induction ht generalizing d with
  | nil => rfl
  | @node k r l t hl hr el er one ihl ihr =>
      cases d with
      | zero => simp [height] at hd
      | succ d =>
          have hroot : max (height l) (height t) ≤ d := by
            simp only [height] at hd
            omega
          have hleft : height l ≤ d :=
            Nat.le_trans (Nat.le_max_left _ _) hroot
          have hright : height t ≤ d :=
            Nat.le_trans (Nat.le_max_right _ _) hroot
          have hrank : max (level l) (level t) = r := by
            have heq := rankAVL_height_eq_level
              (RankAVL.node (k := k) hl hr el er one)
            simp only [height, level] at heq
            rw [rankAVL_height_eq_level hl, rankAVL_height_eq_level hr] at heq
            omega
          simp [depthPrefix, ihl hleft, ihr hright, heightNode, hrank]

theorem avl_reachable {target : Tree} (ht : AVL target) :
    ∃ inserted ev,
      DepthOrderedKeys target (height target) inserted ∧
      ValidNoRotationRun .nil (inserted.map Operation.insert) target ev ∧
      (∀ key, key ∈ inserted ↔ key ∈ keys target) := by
  rcases depth_order_trace ht (height target) with
    ⟨inserted, ev, horder, hrun, hkeys⟩
  rw [depthPrefix_eq_of_height_le ht.1 (Nat.le_refl _)] at hrun
  rw [depthPrefix_eq_of_height_le ht.1 (Nat.le_refl _)] at hkeys
  exact ⟨inserted, ev, horder, hrun, hkeys⟩

theorem AVLDepthOrderReachable {target : Tree} (ht : AVL target) :
    ∃ inserted ev,
      DepthOrderedKeys target (height target) inserted ∧
      ValidNoRotationRun .nil (inserted.map Operation.insert) target ev := by
  rcases avl_reachable ht with ⟨inserted, ev, horder, hrun, _⟩
  exact ⟨inserted, ev, horder, hrun⟩

end WAVLTree
