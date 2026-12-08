import WAVLTree.FullRepairOrder

namespace WAVLTree.Full

/-- Successful standard bottom-up insertion. Repair is performed on
the actual changed child at every returning search frame. -/
inductive Insert : Tree → Rat → Tree → Prop where
  | raw (key : Rat) : Insert .nil key (.node key 0 .nil .nil)
  | left {key root r l l' u result} (search : key<root)
      (child : Insert l key l') (repair : InsertRepair root r l' u result) :
      Insert (.node root r l u) key result
  | right {key root r l u u' result} (search : root<key)
      (child : Insert u key u') (repair : InsertRepair root r l u' result) :
      Insert (.node root r l u) key result

/-- Delete the minimum item by ordinary unary-node splicing and all
standard bottom-up deletion repairs on its search path. -/
inductive ExtractMin : Tree → Rat → Tree → Prop where
  | here (key : Rat) (r : Nat) (u : Tree) : ExtractMin (.node key r .nil u) key u
  | left {root r l u key l' result} (child : ExtractMin l key l')
      (repair : DeleteRepair root r l' u result) :
      ExtractMin (.node root r l u) key result

def ExtractMax (before : Tree) (key : Rat) (after : Tree) : Prop :=
  ExtractMin (mirrorTree before) (-key) (mirrorTree after)

/-- Both predecessor and successor are permitted for a binary node.
The replacement key comes from an actual extremum extraction, whose
entire repair suffix is part of this same single deletion call. -/
inductive Delete : Tree → Rat → Tree → Prop where
  | spliceLeft (key : Rat) (r : Nat) (u : Tree) : Delete (.node key r .nil u) key u
  | spliceRight (key : Rat) (r : Nat) (l : Tree) : Delete (.node key r l .nil) key l
  | left {key root r l l' u result} (search : key<root)
      (child : Delete l key l') (repair : DeleteRepair root r l' u result) :
      Delete (.node root r l u) key result
  | right {key root r l u u' result} (search : root<key)
      (child : Delete u key u') (repair : DeleteRepair root r l u' result) :
      Delete (.node root r l u) key result
  | successor {key replacement r l u u' result} (leftNonempty : l≠.nil) (rightNonempty : u≠.nil)
      (extract : ExtractMin u replacement u') (repair : DeleteRepair replacement r l u' result) :
      Delete (.node key r l u) key result
  | predecessor {key replacement r l u l' result} (leftNonempty : l≠.nil) (rightNonempty : u≠.nil)
      (extract : ExtractMax l replacement l') (repair : DeleteRepair replacement r l' u result) :
      Delete (.node key r l u) key result

theorem Insert.size_change {before after key} (run : Insert before key after) :
    size after=size before+1 := by
  induction run with
  | raw key => rfl
  | left hk child repair ih => have h:=repair.size; simp only [size] at *; omega
  | right hk child repair ih => have h:=repair.size; simp only [size] at *; omega

theorem Insert.result_nonempty {before after key} (run : Insert before key after) : after≠.nil := by
  have count := run.size_change
  intro bad
  subst after
  simp only [size] at count
  omega

theorem Insert.level_bounds {before after key} (run : Insert before key after) :
    (level after=level before ∨ level after=level before+1) ∧
      (level after=level before+1 → rootOne after) := by
  cases run with
  | raw key => exact ⟨Or.inr rfl,fun _ => Or.inl rfl⟩
  | left hk child repair => exact repair.level_bounds
  | right hk child repair => exact repair.level_bounds

theorem ExtractMin.size_change {before after key} (run : ExtractMin before key after) :
    size after+1=size before := by
  induction run with
  | here key r u => simp [size]
  | left child repair ih => have h:=repair.size; simp only [size] at *; omega

theorem unary_level {key r u} (valid : RankWAVL (.node key r .nil u)) : level u+1=r+1 := by
  cases valid with
  | node hn hu en eu leaf =>
    have rp : r=0 ∨ r=1 := by unfold edge at en; simp only [level] at en; omega
    by_cases un : u=.nil
    · have rz:=leaf rfl un; simp [un,level,rz]
    · have positive : 0<level u := by cases u <;> simp_all [level]
      unfold edge at eu
      omega

theorem ExtractMin.level_bounds {before after key} (run : ExtractMin before key after)
    (valid : RankWAVL before) : level after=level before ∨ level after+1=level before := by
  cases run with
  | here key r u => exact Or.inr (unary_level valid)
  | left child repair => exact repair.level_bounds

theorem ExtractMax.size_change {before after key} (run : ExtractMax before key after) :
    size after+1=size before := by simpa using ExtractMin.size_change run

theorem ExtractMax.level_bounds {before after key} (run : ExtractMax before key after)
    (valid : RankWAVL before) : level after=level before ∨ level after+1=level before := by
  simpa [ExtractMax] using ExtractMin.level_bounds run valid.mirror

theorem Delete.size_change {before after key} (run : Delete before key after) :
    size after+1=size before := by
  induction run with
  | spliceLeft key r u => simp [size]
  | spliceRight key r l => simp [size]
  | left hk child repair ih => have h:=repair.size; simp only [size] at *; omega
  | right hk child repair ih => have h:=repair.size; simp only [size] at *; omega
  | successor ln un extract repair => have h:=repair.size; have c:=extract.size_change; simp only [size] at *; omega
  | predecessor ln un extract repair => have h:=repair.size; have c:=extract.size_change; simp only [size] at *; omega

theorem Delete.level_bounds {before after key} (run : Delete before key after)
    (valid : RankWAVL before) : level after=level before ∨ level after+1=level before := by
  cases run with
  | spliceLeft key r u => exact Or.inr (unary_level valid)
  | spliceRight key r l =>
    right
    change level after+1=r+1
    simpa only [mirrorTree_level] using unary_level valid.mirror
  | left hk child repair => exact repair.level_bounds
  | right hk child repair => exact repair.level_bounds
  | successor ln un extract repair => exact repair.level_bounds
  | predecessor ln un extract repair => exact repair.level_bounds

end WAVLTree.Full
