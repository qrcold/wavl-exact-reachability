import WAVLTree.CenteredWordBridge

namespace WAVLTree
noncomputable section

def centeredWordFrom (p b : ℝ) (w : List Bool) : Prop :=
  ∀ j≤w.length,0≤b+centeredWordBalance p (w.take j)

theorem centeredWordBalance_append (p : ℝ) (u v : List Bool) :
    centeredWordBalance p (u++v)=centeredWordBalance p u+centeredWordBalance p v := by
  simp [centeredWordBalance,List.map_append,List.sum_append]

theorem centeredWordProbability_append (p : ℝ) (u v : List Bool) :
    centeredWordProbability p (u++v)=centeredWordProbability p u*centeredWordProbability p v := by
  simp [centeredWordProbability,List.map_append,List.prod_append]

theorem centeredWordBalance_reverse (p : ℝ) (w : List Bool) :
    centeredWordBalance p w.reverse=centeredWordBalance p w := by
  simp [centeredWordBalance,List.map_reverse,List.sum_reverse]

theorem centeredWordFrom_nil (p b : ℝ) : centeredWordFrom p b [] ↔0≤b := by
  simp [centeredWordFrom,centeredWordBalance]

theorem centeredWordFrom_monotone (p : ℝ) (u : List Bool) {b c : ℝ} (bc : b≤c)
    (hb : centeredWordFrom p b u) : centeredWordFrom p c u := by
  intro j hj
  have h := hb j hj
  linarith

theorem centeredWordFrom_append (p b : ℝ) (u v : List Bool) :
    centeredWordFrom p b (u++v) ↔centeredWordFrom p b u ∧
      centeredWordFrom p (b+centeredWordBalance p u) v := by
  constructor
  · intro good
    constructor
    · intro j hj
      have h := good j (by simp only [List.length_append]; omega)
      rw [List.take_append_of_le_length hj] at h
      exact h
    · intro j hj
      have h := good (u.length+j) (by simp only [List.length_append]; omega)
      rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
        centeredWordBalance_append] at h
      linarith
  · rintro ⟨first,last⟩ j hj
    by_cases early : j≤u.length
    · rw [List.take_append_of_le_length early]
      exact first j early
    · have h := last (j-u.length) (by simp only [List.length_append] at hj; omega)
      rw [List.take_append,List.take_of_length_le (by omega),centeredWordBalance_append]
      linarith

theorem centeredWordFrom_false (p b : ℝ) (w : List Bool) (bp : 0≤b) :
    centeredWordFrom p b (false::w) ↔centeredWordFrom p (b+p) w := by
  have singleton : centeredWordFrom p b [false] ↔0≤b ∧ 0≤b+p := by
    constructor
    · intro h
      have zero := h 0 (by simp)
      have one := h 1 (by simp)
      simpa [centeredWordBalance] using And.intro zero one
    · rintro ⟨lo,hi⟩ j hj
      have bound : j≤1 := by simpa only [List.length_cons,List.length_nil] using hj
      cases j with
      | zero => simpa [centeredWordBalance] using lo
      | succ j =>
        have : j=0 := by omega
        subst j
        simpa [centeredWordBalance] using hi
  have eq : false::w=[false]++w := rfl
  rw [eq,centeredWordFrom_append]
  simp only [centeredWordBalance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Bool.false_eq_true,ite_false,add_zero]
  constructor
  · exact fun h => h.2
  · intro h
    have initial := h 0 (by omega)
    simp only [List.take_zero,centeredWordBalance,List.map_nil,List.sum_nil,add_zero] at initial
    exact ⟨singleton.mpr ⟨bp,initial⟩,h⟩

theorem centeredWordFrom_true (p b : ℝ) (w : List Bool) (bp : 0≤b) :
    centeredWordFrom p b (true::w) ↔1-p≤b ∧ centeredWordFrom p (b-(1-p)) w := by
  have eq : true::w=[true]++w := rfl
  rw [eq,centeredWordFrom_append]
  have balance : centeredWordBalance p [true]=p-1 := by simp [centeredWordBalance]
  rw [balance,show b+(p-1)=b-(1-p) by ring]
  constructor
  · rintro ⟨first,last⟩
    have h := first 1 (by simp)
    simp only [List.take_one,List.head?_cons,Option.toList_some,centeredWordBalance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,add_zero] at h
    exact ⟨by linarith,last⟩
  · rintro ⟨spend,last⟩
    refine ⟨?_,last⟩
    intro j hj
    have bound : j≤1 := by simpa only [List.length_cons,List.length_nil] using hj
    cases j with
    | zero => simpa [centeredWordBalance] using bp
    | succ j =>
      have : j=0 := by omega
      subst j
      simp [centeredWordBalance]
      linarith

/-- Exact finite prefix legality, also for the reverse parameter. -/
theorem centeredWordPrefixes_mem (p : ℝ) (hp : 0<p) (n : Nat) (b : ℝ) (bp : 0≤b) (w : List Bool) :
    w∈centeredWordPrefixes p n b ↔w.length=n ∧ centeredWordFrom p b w := by
  induction n generalizing b w with
  | zero =>
    cases w with
    | nil => simp [centeredWordPrefixes,centeredWordFrom_nil,bp]
    | cons bit w => simp [centeredWordPrefixes]
  | succ n ih =>
    cases w with
    | nil => by_cases h : 1-p≤b <;> simp [centeredWordPrefixes,h,centeredWordFrom_nil]
    | cons bit w =>
      have leftp : 0≤b+p := by linarith
      cases bit <;> by_cases h : 1-p≤b
      · simp [centeredWordPrefixes,h,ih _ leftp,centeredWordFrom_false p b w bp]
      · simp [centeredWordPrefixes,h,ih _ leftp,centeredWordFrom_false p b w bp]
      · have rightp : 0≤b-(1-p) := by linarith
        simp [centeredWordPrefixes,h,ih _ rightp,centeredWordFrom_true p b w bp]
      · simp [centeredWordPrefixes,h,centeredWordFrom_true p b w bp]

/-- Reverse a legal segment and negate its increments: start at its exact
old endpoint. Boolean complementation preserves the actual word weight. -/
theorem centeredWordFrom_reverse_dual (p b : ℝ) (w : List Bool) (good : centeredWordFrom p b w) :
    centeredWordFrom (1-p) (b+centeredWordBalance p w) (w.reverse.map Bool.not) := by
  intro j hj
  have bound : j≤w.length := by simpa only [List.length_map,List.length_reverse] using hj
  have early := good (w.length-j) (by omega)
  have sum : centeredWordBalance p (w.take (w.length-j))+centeredWordBalance p (w.drop (w.length-j))=
      centeredWordBalance p w := by
    rw [←centeredWordBalance_append,List.take_append_drop]
  rw [←List.map_take,List.take_reverse,centeredWordBalance_dual,centeredWordBalance_reverse]
  linarith

theorem centeredWordFrom_critical (b : ℝ) (w : List Bool) :
    centeredWordFrom criticalTheta b w ↔criticalFrom b w := by
  constructor
  · intro h j hj
    have index : j≤w.length := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    have bound := h j index
    rw [centeredWordBalance_critical] at bound
    linarith
  · intro h j hj
    have bound := h j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)
    rw [centeredWordBalance_critical]
    linarith

end
end WAVLTree
