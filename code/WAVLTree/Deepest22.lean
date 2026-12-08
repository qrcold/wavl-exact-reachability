import WAVLTree.Predecessor

namespace WAVLTree

inductive Side where
  | left | right
  deriving DecidableEq, Repr

inductive At (focus : Tree) : Tree → List Side → Prop where
  | here : At focus focus []
  | left {key rank l r path} (h : At focus l path) :
      At focus (.node key rank l r) (.left :: path)
  | right {key rank l r path} (h : At focus r path) :
      At focus (.node key rank l r) (.right :: path)

theorem At.append {focus root path} (h : At focus root path)
    {desc suffix} (hdesc : At desc focus suffix) :
    At desc root (path ++ suffix) := by
  induction h with
  | here => simpa using hdesc
  | left h ih => simpa using At.left ih
  | right h ih => simpa using At.right ih

structure Deepest22 (t focus : Tree) (path : List Side) : Prop where
  focusAt : At focus t path
  root22 : is22 focus
  maximal : ∀ other otherPath, At other t otherPath →
    is22 other → otherPath.length ≤ path.length

theorem no22_of_no_at22 {t : Tree}
    (h : ∀ focus path, At focus t path → ¬ is22 focus) : No22 t := by
  induction t with
  | nil => trivial
  | node key rank l r ihl ihr =>
      refine ⟨?_, ?_, ?_⟩
      · exact h _ [] At.here
      · apply ihl
        intro focus path hat
        exact h focus (.left :: path) (At.left hat)
      · apply ihr
        intro focus path hat
        exact h focus (.right :: path) (At.right hat)

theorem deepest22_children_no22 {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {l r : Tree}
    (h : Deepest22 t (.node key rank l r) path) :
    No22 l ∧ No22 r := by
  constructor
  · apply no22_of_no_at22
    intro focus suffix hat h22
    have hglobal : At focus t (path ++ (.left :: suffix)) :=
      h.focusAt.append (At.left hat)
    have hmax := h.maximal focus _ hglobal h22
    simp at hmax
    omega
  · apply no22_of_no_at22
    intro focus suffix hat h22
    have hglobal : At focus t (path ++ (.right :: suffix)) :=
      h.focusAt.append (At.right hat)
    have hmax := h.maximal focus _ hglobal h22
    simp at hmax
    omega

theorem wavl_left_valid {key : Rat} {rank : Nat} {l r : Tree}
    (h : WAVL (.node key rank l r)) : WAVL l := by
  rcases h with ⟨hrank, hordered⟩
  cases hrank with
  | node hl hr el er leaf =>
      exact ⟨hl, ordered_remove_upper hordered.2.1⟩

theorem wavl_right_valid {key : Rat} {rank : Nat} {l r : Tree}
    (h : WAVL (.node key rank l r)) : WAVL r := by
  rcases h with ⟨hrank, hordered⟩
  cases hrank with
  | node hl hr el er leaf =>
      exact ⟨hr, ordered_remove_lower hordered.2.2⟩

theorem At.wavl {t focus : Tree} {path : List Side}
    (hat : At focus t path) (ht : WAVL t) : WAVL focus := by
  induction hat with
  | here => exact ht
  | left hat ih => exact ih (wavl_left_valid ht)
  | right hat ih => exact ih (wavl_right_valid ht)

theorem deepest22_children_avl {t : Tree} {path : List Side}
    {key : Rat} {rank : Nat} {l r : Tree}
    (ht : WAVL t)
    (h : Deepest22 t (.node key rank l r) path) :
    AVL l ∧ AVL r := by
  have hfocus := h.focusAt.wavl ht
  rcases deepest22_children_no22 h with ⟨hl, hr⟩
  exact ⟨avl_iff_wavl_no22.mpr ⟨wavl_left_valid hfocus, hl⟩,
    avl_iff_wavl_no22.mpr ⟨wavl_right_valid hfocus, hr⟩⟩

end WAVLTree
