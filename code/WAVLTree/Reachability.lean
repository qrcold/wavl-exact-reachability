import WAVLTree.Deepest22Predecessor
import WAVLTree.AVLDepthOrder

/-! The global reachability proof uses `count22` as its sole induction
parameter.  The only new combinatorial step is selecting a deepest `(2,2)`
node of a finite tree. -/

namespace WAVLTree

theorem At.no22 {focus t : Tree} {path : List Side}
    (hat : At focus t path) (hn : No22 t) : No22 focus := by
  induction hat with
  | here => exact hn
  | left hat ih => exact ih hn.2.1
  | right hat ih => exact ih hn.2.2

private theorem no22_root {t : Tree} (hn : No22 t) : ¬ is22 t := by
  cases t with
  | nil => simp [is22]
  | node => exact hn.1

theorem no22_at_of_count22_zero {t focus : Tree} {path : List Side}
    (hzero : count22 t = 0) (hat : At focus t path) :
    ¬ is22 focus :=
  no22_root (hat.no22 ((count22_eq_zero_iff_no22 t).mp hzero))

private theorem Deepest22.liftLeft {k : Rat} {rank : Nat}
    {l r q : Tree} {path : List Side}
    (hleft : Deepest22 l q path)
    (hother : ∀ other otherPath, At other r otherPath →
      is22 other → otherPath.length ≤ path.length) :
    Deepest22 (.node k rank l r) q (.left :: path) := by
  refine ⟨At.left hleft.focusAt, hleft.root22, ?_⟩
  intro other otherPath hat h22
  cases hat with
  | here => simp
  | left hsub =>
      simpa using Nat.succ_le_succ (hleft.maximal other _ hsub h22)
  | right hsub =>
      simpa using Nat.succ_le_succ (hother other _ hsub h22)

private theorem Deepest22.liftRight {k : Rat} {rank : Nat}
    {l r q : Tree} {path : List Side}
    (hright : Deepest22 r q path)
    (hother : ∀ other otherPath, At other l otherPath →
      is22 other → otherPath.length ≤ path.length) :
    Deepest22 (.node k rank l r) q (.right :: path) := by
  refine ⟨At.right hright.focusAt, hright.root22, ?_⟩
  intro other otherPath hat h22
  cases hat with
  | here => simp
  | left hsub =>
      simpa using Nat.succ_le_succ (hother other _ hsub h22)
  | right hsub =>
      simpa using Nat.succ_le_succ (hright.maximal other _ hsub h22)

theorem deepest22_exists_of_count_pos (t : Tree)
    (hcount : 0 < count22 t) :
    ∃ q path, Deepest22 t q path := by
  induction t with
  | nil => simp [count22] at hcount
  | node k rank l r ihl ihr =>
      by_cases hlzero : count22 l = 0
      · by_cases hrzero : count22 r = 0
        · have hroot : is22 (.node k rank l r) := by
            by_cases hh : is22 (.node k rank l r)
            · exact hh
            · have hz : count22 (.node k rank l r) = 0 := by
                change ¬(level l + 2 = rank + 1 ∧
                  level r + 2 = rank + 1) at hh
                change (if level l + 2 = rank + 1 ∧
                  level r + 2 = rank + 1 then 1 else 0) +
                  count22 l + count22 r = 0
                rw [ite_eq_right hh, hlzero, hrzero]
              omega
          refine ⟨.node k rank l r, [], ⟨At.here, hroot, ?_⟩⟩
          intro other otherPath hat h22
          cases hat with
          | here => simp
          | left hsub =>
              exact False.elim ((no22_at_of_count22_zero hlzero hsub) h22)
          | right hsub =>
              exact False.elim ((no22_at_of_count22_zero hrzero hsub) h22)
        · have hrpos : 0 < count22 r := by omega
          rcases ihr hrpos with ⟨q, path, hq⟩
          refine ⟨q, .right :: path, hq.liftRight ?_⟩
          intro other otherPath hat h22
          exact False.elim ((no22_at_of_count22_zero hlzero hat) h22)
      · have hlpos : 0 < count22 l := by omega
        rcases ihl hlpos with ⟨ql, pl, hql⟩
        by_cases hrzero : count22 r = 0
        · refine ⟨ql, .left :: pl, hql.liftLeft ?_⟩
          intro other otherPath hat h22
          exact False.elim ((no22_at_of_count22_zero hrzero hat) h22)
        · have hrpos : 0 < count22 r := by omega
          rcases ihr hrpos with ⟨qr, pr, hqr⟩
          by_cases hlen : pr.length ≤ pl.length
          · refine ⟨ql, .left :: pl, hql.liftLeft ?_⟩
            intro other otherPath hat h22
            exact Nat.le_trans (hqr.maximal other otherPath hat h22) hlen
          · refine ⟨qr, .right :: pr, hqr.liftRight ?_⟩
            intro other otherPath hat h22
            exact Nat.le_trans (hql.maximal other otherPath hat h22) (by omega)

/-! A `Reachable` witness contains an actual finite list of standard WAVL
updates.  The indexed endpoint is the exact key-labelled and rank-labelled
target tree; every intermediate state is WAVL-valid. -/
def Reachable (target : Tree) : Prop :=
  ∃ ops ev, ValidNoRotationRun .nil ops target ev

theorem wavl_reachable_count22 (n : Nat) :
    ∀ target, count22 target = n → WAVL target → Reachable target := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro target hcount hT
      by_cases hzero : n = 0
      · have htargetZero : count22 target = 0 := by omega
        have hAVL : AVL target :=
          avl_iff_wavl_no22.mpr
            ⟨hT, (count22_eq_zero_iff_no22 target).mp htargetZero⟩
        rcases avl_reachable hAVL with
          ⟨inserted, ev, horder, hrun, hkeys⟩
        exact ⟨inserted.map Operation.insert, ev, hrun⟩
      · have hpositive : 0 < count22 target := by omega
        rcases deepest22_exists_of_count_pos target hpositive with
          ⟨q, path, hdeepest⟩
        rcases deepest22_predecessor hT hdeepest with
          ⟨tminus, suffixOps, suffixEv, hminusValid,
            hminusCount, hsuffix, _, _⟩
        have hstrict : count22 tminus < n := by omega
        rcases ih (count22 tminus) hstrict tminus rfl hminusValid with
          ⟨prefixOps, prefixEv, hprefix⟩
        exact ⟨prefixOps ++ suffixOps, prefixEv ++ suffixEv,
          hprefix.append hsuffix⟩

theorem wavl_reachable {target : Tree} (hT : WAVL target) :
    Reachable target :=
  wavl_reachable_count22 (count22 target) target rfl hT

theorem wavl_reachable_trace {target : Tree} (hT : WAVL target) :
    ∃ ops ev, ValidNoRotationRun .nil ops target ev :=
  wavl_reachable hT

theorem wavl_reachable_exact_endpoint {target : Tree} (hT : WAVL target) :
    ∃ ops ev final,
      ValidNoRotationRun .nil ops final ev ∧
      final = target ∧ keys final = keys target := by
  rcases wavl_reachable hT with ⟨ops, ev, hrun⟩
  exact ⟨ops, ev, target, hrun, rfl, rfl⟩

theorem WAVLReachable {target : Tree} (hT : WAVL target) :
    Reachable target :=
  wavl_reachable hT

theorem wavl_no_rotation_reachable {target : Tree} (hT : WAVL target) :
    NoRotationReachable target := by
  rcases wavl_reachable hT with ⟨ops, ev, hrun⟩
  exact ⟨ops, ev, hrun.toNoRotationRun⟩

end WAVLTree
