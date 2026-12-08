import WAVLTree.PeakNilAccounting

namespace WAVLTree

theorem size_eq_keys_length (t : Tree) : size t = (keys t).length := by
  induction t with
  | nil => rfl
  | node key rank l r ihl ihr =>
      simp only [size, keys, List.length_cons, List.length_append, ihl, ihr]

theorem NoRotationInsert.size_succ {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev) :
    size after = size before + 1 := by
  induction h with
  | raw => rfl
  | leftStop hkey hchild hbranch ih => simp only [size] at *; omega
  | leftPromote hkey hchild hbranch ih => simp only [size] at *; omega
  | rightStop hkey hchild hbranch ih => simp only [size] at *; omega
  | rightPromote hkey hchild hbranch ih => simp only [size] at *; omega

theorem NoRotationDelete.size_pred {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationDelete before key after ev) :
    size after + 1 = size before := by
  induction h with
  | raw => rfl
  | leftStop hkey hchild hbranch ih => simp only [size] at *; omega
  | leftDemote hkey hchild hbranch ih => simp only [size] at *; omega
  | leftSpecial hkey hchild hbranch ih => simp only [size] at *; omega
  | leftDoubleDemote hkey hchild hbranch ih => simp only [size] at *; omega
  | rightStop hkey hchild hbranch ih => simp only [size] at *; omega
  | rightDemote hkey hchild hbranch ih => simp only [size] at *; omega
  | rightSpecial hkey hchild hbranch ih => simp only [size] at *; omega
  | rightDoubleDemote hkey hchild hbranch ih => simp only [size] at *; omega

theorem NoRotationInsert.keys_after {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev) :
    ∀ x, x ∈ keys after → x ∈ keys before ∨ x = key := by
  induction h with
  | raw => simp [keys]
  | leftStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · rcases ih x hx with hold | heq
        · exact Or.inl (Or.inr (Or.inl hold))
        · exact Or.inr heq
      · exact Or.inl (Or.inr (Or.inr hx))
  | leftPromote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · rcases ih x hx with hold | heq
        · exact Or.inl (Or.inr (Or.inl hold))
        · exact Or.inr heq
      · exact Or.inl (Or.inr (Or.inr hx))
  | rightStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl hx))
      · rcases ih x hx with hold | heq
        · exact Or.inl (Or.inr (Or.inr hold))
        · exact Or.inr heq
  | rightPromote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl hx))
      · rcases ih x hx with hold | heq
        · exact Or.inl (Or.inr (Or.inr hold))
        · exact Or.inr heq

theorem NoRotationDelete.keys_after {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationDelete before key after ev) :
    ∀ x, x ∈ keys after → x ∈ keys before := by
  induction h with
  | raw => simp [keys]
  | leftStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | leftDemote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | leftSpecial hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | leftDoubleDemote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | rightStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))
  | rightDemote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))
  | rightSpecial hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))
  | rightDoubleDemote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))

theorem NoRotationInsert.keys_before {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev) :
    ∀ x, x ∈ keys before → x ∈ keys after := by
  induction h with
  | raw => simp [keys]
  | leftStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | leftPromote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx))
      · exact Or.inr (Or.inr hx)
  | rightStop hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))
  | rightPromote hkey hchild hbranch ih =>
      intro x hx
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx))

theorem NoRotationDelete.keys_before_except {before after : Tree}
    {key : Rat} {ev : List Event}
    (h : NoRotationDelete before key after ev) :
    ∀ x, x ∈ keys before → x ≠ key → x ∈ keys after := by
  induction h with
  | raw =>
      intro x hx hneq
      simp only [keys, List.mem_cons] at hx
      rcases hx with rfl | hfalse
      · exact False.elim (hneq rfl)
      · cases hfalse
  | leftStop hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx hneq))
      · exact Or.inr (Or.inr hx)
  | leftDemote hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx hneq))
      · exact Or.inr (Or.inr hx)
  | leftSpecial hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx hneq))
      · exact Or.inr (Or.inr hx)
  | leftDoubleDemote hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (ih x hx hneq))
      · exact Or.inr (Or.inr hx)
  | rightStop hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx hneq))
  | rightDemote hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx hneq))
  | rightSpecial hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx hneq))
  | rightDoubleDemote hkey hchild hbranch ih =>
      intro x hx hneq
      simp only [keys, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (ih x hx hneq))
def insertCount : List Operation → Nat
  | [] => 0
  | .insert _ :: ops => insertCount ops + 1
  | .delete _ :: ops => insertCount ops

def deleteCount : List Operation → Nat
  | [] => 0
  | .insert _ :: ops => deleteCount ops
  | .delete _ :: ops => deleteCount ops + 1

theorem RunStates.prefix_size_accounting {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) :
    size finish + deleteCount ops = size start + insertCount ops := by
  induction h with
  | nil => simp [insertCount, deleteCount]
  | cons hstep hrest ih =>
      cases hstep.step with
      | insert hinsert =>
          have hs := hinsert.size_succ
          simp only [insertCount, deleteCount]
          omega
      | delete hdelete =>
          have hs := hdelete.size_pred
          simp only [insertCount, deleteCount]
          omega

theorem ordered_keys_nodup {lo hi : Option Rat} {t : Tree}
    (h : Ordered lo hi t) : (keys t).Nodup := by
  induction t generalizing lo hi with
  | nil => simp [keys]
  | node root rank l r ihl ihr =>
      rcases h with ⟨hroot, hl, hr⟩
      have hnl := ihl hl
      have hnr := ihr hr
      simp only [keys, List.nodup_cons, List.nodup_append]
      constructor
      · intro hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · have hlt := ordered_keys_below hl root hmem
          exact (Rat.lt_iff_le_and_not_ge.mp hlt).2 Rat.le_refl
        · have hlt := ordered_keys_above hr root hmem
          exact (Rat.lt_iff_le_and_not_ge.mp hlt).2 Rat.le_refl
      · refine ⟨hnl, hnr, ?_⟩
        intro a ha b hb
        have hal := ordered_keys_below hl a ha
        have hbr := ordered_keys_above hr b hb
        intro heq
        subst b
        exact (Rat.lt_iff_le_and_not_ge.mp hal).2
          (Rat.le_trans (Rat.le_of_lt hbr) Rat.le_refl)

theorem NoRotationInsert.key_absent {before after : Tree} {key : Rat}
    {ev : List Event} (h : NoRotationInsert before key after ev)
    {lo hi : Option Rat} (hordered : Ordered lo hi before) :
    key ∉ keys before := by
  induction h generalizing lo hi with
  | raw => simp [keys]
  | leftStop hkey hchild hbranch ih =>
      intro hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hmem | hmem
      · exact (Rat.lt_iff_le_and_not_ge.mp hkey).2 Rat.le_refl
      · exact ih hordered.2.1 hmem
      · have hreverse := ordered_keys_above hordered.2.2 _ hmem
        exact (Rat.lt_iff_le_and_not_ge.mp hkey).2
          (Rat.le_of_lt hreverse)
  | leftPromote hkey hchild hbranch ih =>
      intro hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hmem | hmem
      · exact (Rat.lt_iff_le_and_not_ge.mp hkey).2 Rat.le_refl
      · exact ih hordered.2.1 hmem
      · have hreverse := ordered_keys_above hordered.2.2 _ hmem
        exact (Rat.lt_iff_le_and_not_ge.mp hkey).2
          (Rat.le_of_lt hreverse)
  | rightStop hkey hchild hbranch ih =>
      intro hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hmem | hmem
      · exact (Rat.lt_iff_le_and_not_ge.mp hkey).2 Rat.le_refl
      · have hreverse := ordered_keys_below hordered.2.1 _ hmem
        exact (Rat.lt_iff_le_and_not_ge.mp hkey).2
          (Rat.le_of_lt hreverse)
      · exact ih hordered.2.2 hmem
  | rightPromote hkey hchild hbranch ih =>
      intro hmem
      simp only [keys, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hmem | hmem
      · exact (Rat.lt_iff_le_and_not_ge.mp hkey).2 Rat.le_refl
      · have hreverse := ordered_keys_below hordered.2.1 _ hmem
        exact (Rat.lt_iff_le_and_not_ge.mp hkey).2
          (Rat.le_of_lt hreverse)
      · exact ih hordered.2.2 hmem

theorem RunStates.keys_subset_original {original start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hstart : ∀ key, key ∈ keys start → key ∈ keys original)
    (hops : OpsFrom original ops) :
    (∀ key, key ∈ keys finish → key ∈ keys original) ∧
    (∀ state, state ∈ states →
      ∀ key, key ∈ keys state → key ∈ keys original) := by
  induction h with
  | nil =>
      exact ⟨hstart, by intro state hmem; cases hmem⟩
  | @cons before middle after op more ev evmore states hstep hrest ih =>
      have hmid : ∀ key, key ∈ keys middle → key ∈ keys original := by
        intro key hmem
        cases hstep.step with
        | insert hinsert =>
            rcases hinsert.keys_after key hmem with hold | heq
            · exact hstart key hold
            · subst key
              exact hops (.insert _) (by simp)
        | delete hdelete =>
            exact hstart key (hdelete.keys_after key hmem)
      have htail : OpsFrom original more := by
        intro op' hmem
        exact hops op' (by simp [hmem])
      rcases ih hmid htail with ⟨hfinish, hstates⟩
      refine ⟨hfinish, ?_⟩
      intro state hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hmid
      · exact hstates state hmem

theorem RunStates.finish_valid {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) : WAVL finish := by
  induction h with
  | nil hvalid => exact hvalid
  | cons hstep hrest ih => exact ih

theorem ValidNoRotationStep.key_lost_is_deletion
    {before after : Tree} {op : Operation} {ev : List Event}
    (hstep : ValidNoRotationStep before op after ev) {key : Rat}
    (hbefore : key ∈ keys before) (hafter : key ∉ keys after) :
    op = .delete key := by
  cases op with
  | insert insertedKey =>
      cases hstep.step with
      | insert hinsert =>
          exact False.elim (hafter (hinsert.keys_before key hbefore))
  | delete deletedKey =>
      by_cases heq : key = deletedKey
      · subst key
        rfl
      · cases hstep.step with
        | delete hdelete =>
            have hpreserved := hdelete.keys_before_except key hbefore heq
            exact False.elim (hafter hpreserved)

theorem RunStates.missing_key_has_prior_delete {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states) {key : Rat}
    (hstart : key ∈ keys start) (hfinish : key ∉ keys finish) :
    (.delete key) ∈ ops := by
  induction h with
  | nil => exact False.elim (hfinish hstart)
  | @cons before middle after op more ev evmore states hstep hrest ih =>
      by_cases hmiddle : key ∈ keys middle
      · exact List.mem_cons_of_mem _ (ih hmiddle hfinish)
      · have hop := hstep.key_lost_is_deletion hstart hmiddle
        subst op
        simp

theorem RunStates.reinserted_key_was_deleted
    {start before after : Tree} {preOps allOps postOps : List Operation}
    {preEv stepEv : List Event} {preStates : List Tree} {key : Rat}
    (hops : OpsFrom start allOps)
    (hsplit : allOps = preOps ++ .insert key :: postOps)
    (hprefix : RunStates start preOps before preEv preStates)
    (hinsert : ValidNoRotationStep before (.insert key) after stepEv) :
    (.delete key) ∈ preOps := by
  have hinitial : key ∈ keys start := by
    apply hops (.insert key)
    rw [hsplit]
    simp
  have habsent : key ∉ keys before := by
    cases hinsert.step with
    | insert h => exact h.key_absent hinsert.beforeValid.2
  exact hprefix.missing_key_has_prior_delete hinitial habsent

theorem RunStates.prefix_reinsert_le_deleted {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hops : OpsFrom start ops) :
    insertCount ops ≤ deleteCount ops := by
  have hsubset := (h.keys_subset_original
    (original := start) (by intro key hmem; exact hmem) hops).1
  have hfinishValid : WAVL finish := h.finish_valid
  have hsize : size finish ≤ size start := by
    rw [size_eq_keys_length finish, size_eq_keys_length start]
    exact (ordered_keys_nodup hfinishValid.2).length_le_of_subset hsubset
  have haccount := h.prefix_size_accounting
  omega

theorem RunStates.prefix_balance_of_full_ops {start finish : Tree}
    {preOps allOps postOps : List Operation}
    {ev : List Event} {states : List Tree}
    (hprefix : RunStates start preOps finish ev states)
    (hops : OpsFrom start allOps)
    (hsplit : allOps = preOps ++ postOps) :
    insertCount preOps ≤ deleteCount preOps := by
  apply hprefix.prefix_reinsert_le_deleted
  intro op hmem
  apply hops op
  rw [hsplit]
  simp [hmem]

theorem RunStates.peak_le_start_of_opsFrom {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hops : OpsFrom start ops) :
    peakSize start states ≤ size start := by
  have hsub := h.keys_subset_original
    (original := start) (by intro key hmem; exact hmem) hops
  apply peakSize_le_of_bound (Nat.le_refl _)
  intro state hmem
  rw [size_eq_keys_length state, size_eq_keys_length start]
  exact (ordered_keys_nodup (h.all_valid state hmem).2).length_le_of_subset
    (hsub.2 state hmem)

theorem downSpec_local_peak {t : Tree} (hdown : DownSpec t) :
    ∃ ops ev states,
      RunStates t ops (truncate t) ev states ∧
      OpsFrom t ops ∧
      peakSize t states ≤ size t := by
  rcases hdown with ⟨ops, ev, hrun, hops, _⟩
  rcases hrun.toStates with ⟨states, hstates⟩
  exact ⟨ops, ev, states, hstates, hops,
    hstates.peak_le_start_of_opsFrom hops⟩

theorem liftDown_local_peak {a : Tree} (ha : RankAVL a)
    {lo hi : Option Rat} (hordered : Ordered lo hi a)
    (hinterval : ValidInterval lo hi) :
    ∃ ops ev states,
      RunStates (lift freshAux lo hi a) ops a ev states ∧
      OpsFrom (lift freshAux lo hi a) ops ∧
      peakSize (lift freshAux lo hi a) states ≤
        size (lift freshAux lo hi a) := by
  rcases liftDown_fresh_bounded ha hordered hinterval with
    ⟨ops, ev, hrun, hops, _, _⟩
  rcases hrun.toStates with ⟨states, hstates⟩
  exact ⟨ops, ev, states, hstates, hops,
    hstates.peak_le_start_of_opsFrom hops⟩

theorem RunStates.sequential_down_peak {start middle finish : Tree}
    {ops₁ ops₂ : List Operation} {ev₁ ev₂ : List Event}
    {states₁ states₂ : List Tree}
    (h₁ : RunStates start ops₁ middle ev₁ states₁)
    (h₂ : RunStates middle ops₂ finish ev₂ states₂)
    (hops₁ : OpsFrom start ops₁)
    (hops₂ : OpsFrom middle ops₂) :
    peakSize start (states₁ ++ states₂) ≤ size start := by
  rw [h₁.peak_append h₂]
  apply Nat.max_le.mpr
  constructor
  · exact h₁.peak_le_start_of_opsFrom hops₁
  · exact Nat.le_trans (h₂.peak_le_start_of_opsFrom hops₂)
      (Nat.le_trans h₁.endpoint_le_peak
        (h₁.peak_le_start_of_opsFrom hops₁))

theorem RunStates.insert_only_size_bound {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hops : ∀ op, op ∈ ops → ∃ key, op = .insert key) :
    size start ≤ size finish ∧
    ∀ state, state ∈ states → size state ≤ size finish := by
  induction h with
  | nil =>
      exact ⟨Nat.le_refl _, by intro state hmem; cases hmem⟩
  | @cons before middle after op more ev evmore states hstep hrest ih =>
      rcases hops op (by simp) with ⟨key, rfl⟩
      have htail : ∀ op, op ∈ more → ∃ key, op = .insert key := by
        intro op hmem
        exact hops op (by simp [hmem])
      rcases ih htail with ⟨hmidEnd, hstatesEnd⟩
      cases hstep.step with
      | insert hinsert =>
          have hsize := hinsert.size_succ
          constructor
          · omega
          · intro state hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hmidEnd
            · exact hstatesEnd state hmem

theorem RunStates.insert_only_peak_le_finish {start finish : Tree}
    {ops : List Operation} {ev : List Event} {states : List Tree}
    (h : RunStates start ops finish ev states)
    (hops : ∀ op, op ∈ ops → ∃ key, op = .insert key) :
    peakSize start states ≤ size finish := by
  rcases h.insert_only_size_bound hops with ⟨hstart, hstates⟩
  exact peakSize_le_of_bound hstart hstates
end WAVLTree
