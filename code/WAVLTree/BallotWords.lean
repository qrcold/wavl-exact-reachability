import WAVLTree.BallotTargets
import Mathlib.Data.List.Rotate
import Mathlib.Data.Finset.Max

namespace WAVLTree

/-- The cyclic-minimum lemma; no probabilistic or asymptotic assumption. -/
theorem rotate_nonnegative_prefix (l : List Int) (hs : l.sum=0) :
    ∃ i≤l.length, ∀ j≤l.length, 0≤((l.rotate i).take j).sum := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image (Finset.range (l.length+1))
    (fun j => (l.take j).sum) (by exact ⟨0,by simp⟩)
  have il : i≤l.length := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
  refine ⟨i,il,?_⟩
  intro j jl
  rw [List.rotate_eq_drop_append_take il]
  by_cases ij : j≤l.length-i
  · rw [List.take_append_of_le_length (by simpa only [List.length_drop] using ij)]
    have minimum := hm (i+j) (by simp only [Finset.mem_range]; omega)
    have sum := congrArg (fun w : List Int => w.sum) (List.take_add (l:=l) (i:=i) (j:=j))
    rw [List.sum_append] at sum
    omega
  · have cut : j - (l.length - i) ≤ i := by omega
    rw [List.take_append,List.take_of_length_le (by simp only [List.length_drop]; omega),
      List.sum_append,List.length_drop,List.take_take,
      min_eq_left cut]
    have minimum := hm (j-(l.length-i)) (by simp only [Finset.mem_range]; omega)
    have sum := List.sum_take_add_sum_drop l i
    rw [hs] at sum
    omega

def ballotBalance (w : List Bool) : Int := (w.map (fun b => if b then (-8:Int) else 1)).sum

theorem ballotBalance_count (w : List Bool) :
    ballotBalance w=(w.length:Int)-9*(w.count true:Int) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ballotBalance,List.count_cons] at ih ⊢ <;> omega

def ballotGood (w : List Bool) : Prop :=
  ∀ j∈Finset.range (w.length+1), 0≤ballotBalance (w.take j)

instance (w : List Bool) : Decidable (ballotGood w) := inferInstanceAs
  (Decidable (∀ j∈Finset.range (w.length+1), 0≤ballotBalance (w.take j)))

theorem ballotGood_rotation {w : List Bool} {m : Nat}
    (hl : w.length=9*m) (hc : w.count true=m) :
    ∃ i≤w.length, ballotGood (w.rotate i) := by
  have zero : ballotBalance w=0 := by rw [ballotBalance_count,hl,hc]; push_cast; ring
  obtain ⟨i,hi,good⟩ := rotate_nonnegative_prefix
    (w.map (fun b : Bool => if b then (-8:Int) else 1)) zero
  simp only [List.length_map] at hi good
  refine ⟨i,hi,?_⟩
  intro j hj
  have bound : j≤w.length := by simpa only [List.length_rotate,Finset.mem_range,Nat.lt_succ_iff] using hj
  have h := good j bound
  simpa only [ballotBalance,List.map_rotate,List.map_take] using h

def binaryWords : Nat → Nat → Finset (List Bool)
  | 0,0 => {[]}
  | 0,_+1 => ∅
  | n+1,0 => (binaryWords n 0).image (false::·)
  | n+1,m+1 => (binaryWords n (m+1)).image (false::·) ∪
      (binaryWords n m).image (true::·)

theorem binaryWords_card (n m : Nat) : (binaryWords n m).card=n.choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [binaryWords]
  | succ n ih =>
      cases m with
      | zero => simp [binaryWords,Finset.card_image_of_injective,ih,List.cons_injective]
      | succ m =>
          have disj : Disjoint ((binaryWords n (m+1)).image (false::·))
              ((binaryWords n m).image (true::·)) := by
            apply Finset.disjoint_left.mpr
            intro w hw hw'
            obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hw
            obtain ⟨b,hb,e'⟩ := Finset.mem_image.mp hw'
            rw [←e] at e'
            cases e'
          rw [binaryWords,Finset.card_union_of_disjoint disj,
            Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
            Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),ih,ih]
          simpa only [Nat.succ_eq_add_one,Nat.add_comm] using (Nat.choose_succ_succ n m).symm

theorem binaryWords_mem (n m : Nat) (w : List Bool) :
    w∈binaryWords n m ↔ w.length=n ∧ w.count true=m := by
  induction n generalizing m w with
  | zero => cases m <;> cases w <;> simp [binaryWords]
  | succ n ih =>
      cases m <;> cases w with
      | nil => simp [binaryWords]
      | cons b w => cases b <;> simp [binaryWords,ih,List.count_cons,Nat.add_comm]

def ballotWords (n m : Nat) : Finset (List Bool) := (binaryWords n m).filter ballotGood

/-- Every balanced word has a good cyclic rotation, and each rotation is
injective. The factor is polynomial; no exact Catalan formula is needed. -/
theorem ballotWords_rotation_bound (m : Nat) :
    (9*m).choose m≤(9*m+1)*(ballotWords (9*m) m).card := by
  let all := binaryWords (9*m) m
  let good := ballotWords (9*m) m
  let fiber (i : Nat) := all.filter (fun w => ballotGood (w.rotate i))
  have cover : all⊆(Finset.range (9*m+1)).biUnion fiber := by
    intro w hw
    have props := (binaryWords_mem _ _ w).mp hw
    obtain ⟨i,hi,hgood⟩ := ballotGood_rotation props.1 props.2
    apply Finset.mem_biUnion.mpr
    refine ⟨i,by simp only [Finset.mem_range]; omega,?_⟩
    exact Finset.mem_filter.mpr ⟨hw,hgood⟩
  have each (i : Nat) : (fiber i).card≤good.card := by
    have sub : (fiber i).image (fun w => w.rotate i)⊆good := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ha,hg⟩ := Finset.mem_filter.mp hw
      have props := (binaryWords_mem _ _ w).mp ha
      apply Finset.mem_filter.mpr
      refine ⟨(binaryWords_mem _ _ _).mpr ⟨?_,?_⟩,hg⟩
      · simpa only [List.length_rotate] using props.1
      · exact ((w.rotate_perm i).count_eq true).trans props.2
    have card := Finset.card_le_card sub
    rwa [Finset.card_image_of_injective _ (List.rotate_injective i)] at card
  calc
    (9*m).choose m = all.card := (binaryWords_card _ _).symm
    _ ≤ ((Finset.range (9*m+1)).biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ i∈Finset.range (9*m+1), (fiber i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈Finset.range (9*m+1), good.card :=
      Finset.sum_le_sum (fun i _ => each i)
    _ = (9*m+1)*good.card := by simp

end WAVLTree
