module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Amit Hasan Arovi, Ruslan Nikolaev,
   "Fixing Non-blocking Data Structures for Better Compatibility with Memory Reclamation
   Schemes", arXiv:2504.06254, https://arxiv.org/abs/2504.06254, DOI:
   https://doi.org/10.1145/3774934.3786455. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06254.ScotHarrisDefs
import Mathlib.Data.List.Nodup

/-!
# SCOT for Harris' Linked List: Spine, Marked-Path, and Thread Invariants

Establishes the structural spine, key-ordering, marked-path survival (`main.tex:327`), and
per-thread invariant infrastructure used to prove memory safety, ABA-freedom, linearizability,
and lock-freedom for SCOT Harris' linked list (`arXiv:2504.06254`, §2.4 & §4.1–4.2).

## Main definitions

* `Papers.arxiv_2504_06254.RetireChain`, `Papers.arxiv_2504_06254.OwnsInsert`,
  `Papers.arxiv_2504_06254.NotInsertOwned`, `Papers.arxiv_2504_06254.ProtectedNode`,
  `Papers.arxiv_2504_06254.ThreadInv`, `Papers.arxiv_2504_06254.ScotInvData`,
  `Papers.arxiv_2504_06254.ScotInv`: global inductive invariant partitioning live nodes into
  the strictly key-sorted spine, exclusively owned `Insert` nodes, and post-unlink retirement
  chains while maintaining the conditional marked-path invariant protected by `Hp3`.

## Main results

* `Papers.arxiv_2504_06254.MarkedPath.preserve_excise`: core SCOT chain-survival lemma
  (`main.tex:327`): unlinking a marked segment after an unmarked anchor `u` preserves every
  marked path starting from any surviving spine node `prevNext`.
* `Papers.arxiv_2504_06254.ScotInvData.unmarked_mem_spine`: any live or retired non-`Insert`
  node with an unmarked `next` pointer must be `live` and on the reachable spine.
* `Papers.arxiv_2504_06254.threadInv_frame_other`: generic frame preservation lemma for
  unaffected threads across heap and spine transitions.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### Key Ordering and Spine Structural Lemmas -/

/-- `keyLt` is irreflexive. -/
theorem keyLt_irrefl {K : Type u} [LinearOrder K] (x : Option K) : ¬ keyLt x x := by
  cases x with
  | none => exact id
  | some k => exact lt_irrefl k

/-- `keyLt` is transitive. -/
theorem keyLt_trans {K : Type u} [LinearOrder K] {a b c : Option K}
    (hab : keyLt a b) (hbc : keyLt b c) : keyLt a c := by
  cases a with
  | none =>
    cases c with
    | none => cases b <;> exact hbc
    | some _ => trivial
  | some ka =>
    cases b with
    | none => exact False.elim hab
    | some kb =>
      cases c with
      | none => exact False.elim hbc
      | some kc => exact lt_trans hab hbc

/-- `keyLtVal` reflects `keyLt · (some k)`. -/
theorem keyLtVal_eq_true_iff {K : Type u} [LinearOrder K] (x : Option K) (k : K) :
    keyLtVal x k = true ↔ keyLt x (some k) := by
  cases x with
  | none => simp
  | some ck => simp

/-- Negation of `keyLt x (some k)` paired with `x ≠ some k` yields `keyLt (some k) x` when
`x = some ck`. -/
theorem keyLt_of_not_keyLt_of_ne {K : Type u} [LinearOrder K] {ck k : K}
    (hnot : ¬ keyLt (some ck) (some k)) (hne : some ck ≠ some k) :
    keyLt (some k) (some ck) := by
  simp only [keyLt_some_some] at hnot ⊢
  exact lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hne (congrArg some h.symm))

/-- Every node on a `ValidSpine` is `live`. -/
theorem ValidSpine.live_of_mem {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {spine : List ℕ} (hsp : ValidSpine heap ptr spine) {a : ℕ} (ha : a ∈ spine) :
    ∃ nd, (heap a).status = .live nd := by
  induction spine generalizing ptr with
  | nil => cases ha
  | cons hd rest ih =>
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hrest⟩ := hsp
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨nd, hnd⟩
      · exact ih hrest hmem

/-- Updating `heap` off `spine` preserves `ValidSpine`. -/
theorem ValidSpine.congr_heap {K : Type u} {heap₁ heap₂ : ℕ → HeapSlot K} {ptr : Option ℕ}
    {spine : List ℕ} (hsp : ValidSpine heap₁ ptr spine)
    (heq : ∀ a ∈ spine, (heap₂ a).status = (heap₁ a).status) :
    ValidSpine heap₂ ptr spine := by
  induction spine generalizing ptr with
  | nil =>
    cases ptr
    · trivial
    · exact False.elim hsp
  | cons hd rest ih =>
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hrest⟩ := hsp
      refine ⟨rfl, nd, (heq x List.mem_cons_self).trans hnd,
        ih hrest fun a ha => heq a (List.mem_cons_of_mem _ ha)⟩

/-- Updating `heap` without changing keys on `spine` preserves `SortedSpine`. -/
theorem SortedSpine.congr_keys {K : Type u} [LinearOrder K] {heap₁ heap₂ : ℕ → HeapSlot K}
    {spine : List ℕ} (hsort : SortedSpine heap₁ spine)
    (heq : ∀ a ∈ spine, (heap₂ a).keyOrNone = (heap₁ a).keyOrNone) :
    SortedSpine heap₂ spine := by
  match spine with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    obtain ⟨hab, hrest⟩ := hsort
    refine ⟨?_, SortedSpine.congr_keys hrest fun x hx => heq x (List.mem_cons_of_mem _ hx)⟩
    rw [heq a List.mem_cons_self, heq b (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact hab

/-- In a `SortedSpine`, the head key is strictly below every key in the tail. -/
theorem SortedSpine.keyLt_tail {K : Type u} [LinearOrder K] {heap : ℕ → HeapSlot K}
    {a : ℕ} {rest : List ℕ} (hsort : SortedSpine heap (a :: rest)) :
    ∀ b ∈ rest, keyLt (heap a).keyOrNone (heap b).keyOrNone := by
  induction rest generalizing a with
  | nil => intro _ hb; cases hb
  | cons c tl ih =>
    obtain ⟨hac, hrest⟩ := hsort
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hac
    · exact keyLt_trans hac (ih hrest b hmem)

/-- A `SortedSpine` has no duplicate addresses (`Nodup`). -/
theorem SortedSpine.nodup {K : Type u} [LinearOrder K] {heap : ℕ → HeapSlot K}
    {spine : List ℕ} (hsort : SortedSpine heap spine) : spine.Nodup := by
  induction spine with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    refine List.nodup_cons.mpr ⟨fun ha => keyLt_irrefl _ (SortedSpine.keyLt_tail hsort a ha), ?_⟩
    cases rest with
    | nil => exact List.nodup_nil
    | cons _ _ => exact ih hsort.2

/-- Appending two segments of a `SortedSpine` preserves `SortedSpine` on any sublist obtained by
excising a middle segment (`pref ++ [u] ++ seg ++ suf` → `pref ++ [u] ++ suf`). -/
theorem SortedSpine.excise {K : Type u} [LinearOrder K] {heap : ℕ → HeapSlot K}
    {pref seg suf : List ℕ} (hsort : SortedSpine heap (pref ++ seg ++ suf)) :
    SortedSpine heap (pref ++ suf) := by
  induction pref with
  | nil =>
    simp only [List.nil_append] at hsort ⊢
    induction seg with
    | nil => exact hsort
    | cons x xs ihs =>
      cases xs with
      | nil =>
        cases suf with
        | nil => trivial
        | cons _ _ => exact hsort.2
      | cons _ _ => exact ihs hsort.2
  | cons a tl ih =>
    simp only [List.cons_append] at hsort ⊢
    cases tl with
    | nil =>
      cases suf with
      | nil => trivial
      | cons b bs =>
        refine ⟨SortedSpine.keyLt_tail hsort b ?_, ?_⟩
        · simp
        · exact ih (by
            cases hseg : seg with
            | nil =>
              rw [hseg] at hsort
              exact hsort.2
            | cons _ _ =>
              rw [hseg] at hsort
              exact hsort.2)
    | cons b bs =>
      exact ⟨hsort.1, ih hsort.2⟩

/-- Splitting a `ValidSpine` at a member `u ∈ spine` exposes `u`'s successor `nd.next.addr`. -/
theorem ValidSpine.split_at {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {spine : List ℕ} (hsp : ValidSpine heap ptr spine) {u : ℕ} (hu : u ∈ spine) :
    ∃ pref suf nd,
      spine = pref ++ [u] ++ suf ∧
      (heap u).status = .live nd ∧
      ValidSpine heap nd.next.addr suf := by
  induction spine generalizing ptr with
  | nil => cases hu
  | cons hd rest ih =>
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hrest⟩ := hsp
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact ⟨[], rest, nd, rfl, hnd, hrest⟩
      · obtain ⟨pref, suf, ndu, heq, hndu, hsuf⟩ := ih hrest hmem
        exact ⟨x :: pref, suf, ndu, by simp [heq], hndu, hsuf⟩

/-- Replacing the `next` pointer of `u` (at `spine = pref ++ [u] ++ suf`) with `some newNode`
where `newNode` is `live` with `newNode.next = unmarked (nd.next.addr)` and `newNode ∉ spine`
yields `ValidSpine` on `pref ++ [u, newNode] ++ suf`. -/
theorem ValidSpine.insert_after {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {pref suf : List ℕ} {u newNode : ℕ} {nd_u nd_new : ListNode K}
    (hsp : ValidSpine heap ptr (pref ++ [u] ++ suf))
    (hnd_u : (heap u).status = .live nd_u)
    (hnd_new : (heap newNode).status = .live nd_new)
    (hnew_next : nd_new.next.addr = nd_u.next.addr)
    (hu_notin_pref : u ∉ pref) (hu_notin_suf : u ∉ suf)
    (hnew_notin : newNode ∉ pref ++ [u] ++ suf) :
    ValidSpine (Function.update heap u ((heap u).setNext (MarkedPtr.unmarked (some newNode))))
      ptr (pref ++ [u, newNode] ++ suf) := by
  induction pref generalizing ptr with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hsp ⊢
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hsuf⟩ := hsp
      have hnd_eq : nd = nd_u := by rw [hnd_u] at hnd; exact SlotStatus.live.inj hnd.symm
      subst hnd_eq
      have hne : newNode ≠ x := fun h => hnew_notin (by simp [h])
      refine ⟨rfl, { nd with next := MarkedPtr.unmarked (some newNode) }, ?_,
        rfl, nd_new, ?_, ?_⟩
      · rw [Function.update_self, HeapSlot.setNext_status_of_live hnd_u]
      · simp [Function.update_of_ne hne, hnd_new]
      · rw [hnew_next]
        exact hsuf.congr_heap fun a ha => by
          have hax : a ≠ x := fun h => by subst h; exact hu_notin_suf ha
          rw [Function.update_of_ne hax]
  | cons hd tl ih =>
    simp only [List.cons_append] at hsp ⊢
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hrest⟩ := hsp
      have hxu : x ≠ u := fun h => hu_notin_pref (by simp [h])
      refine ⟨rfl, nd, by simp [Function.update_of_ne hxu, hnd],
        ih hrest (fun h => hu_notin_pref (List.mem_cons_of_mem _ h))
          (fun h => hnew_notin (List.mem_cons_of_mem _ h))⟩

/-- Inserting `newNode` between `u` and `suf` in a `SortedSpine` preserves `SortedSpine` whenever
`u.key < newNode.key` and (if `suf = c :: _`) `newNode.key < c.key`. -/
theorem SortedSpine.insert_after {K : Type u} [LinearOrder K] {heap : ℕ → HeapSlot K}
    {pref suf : List ℕ} {u newNode : ℕ}
    (hsort : SortedSpine heap (pref ++ [u] ++ suf))
    (hleft : keyLt (heap u).keyOrNone (heap newNode).keyOrNone)
    (hright : ∀ c rest, suf = c :: rest → keyLt (heap newNode).keyOrNone (heap c).keyOrNone) :
    SortedSpine heap (pref ++ [u, newNode] ++ suf) := by
  induction pref with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hsort ⊢
    cases suf with
    | nil => exact ⟨hleft, trivial⟩
    | cons c rest =>
      exact ⟨hleft, hright c rest rfl, hsort.2⟩
  | cons a tl ih =>
    simp only [List.cons_append] at hsort ⊢
    cases tl with
    | nil =>
      exact ⟨hsort.1, ih hsort.2⟩
    | cons b bs =>
      exact ⟨hsort.1, ih hsort.2⟩

/-- Updating `u`'s next pointer from `seg`'s head to `tgt` (excising `seg`) preserves
`ValidSpine` on `pref ++ [u] ++ suf`. -/
theorem ValidSpine.excise_after {K : Type u} {heap : ℕ → HeapSlot K} {ptr tgt : Option ℕ}
    {pref seg suf : List ℕ} {u : ℕ} {nd_u : ListNode K}
    (hsp : ValidSpine heap ptr (pref ++ [u] ++ seg ++ suf))
    (hnd_u : (heap u).status = .live nd_u)
    (hsuf : ValidSpine heap tgt suf)
    (hu_notin_pref : u ∉ pref) (hu_notin_suf : u ∉ suf) :
    ValidSpine (Function.update heap u ((heap u).setNext (MarkedPtr.unmarked tgt)))
      ptr (pref ++ [u] ++ suf) := by
  induction pref generalizing ptr with
  | nil =>
    simp only [List.nil_append, List.cons_append] at hsp ⊢
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, _⟩ := hsp
      have hnd_eq : nd = nd_u := by rw [hnd_u] at hnd; exact SlotStatus.live.inj hnd.symm
      subst hnd_eq
      refine ⟨rfl, { nd with next := MarkedPtr.unmarked tgt }, ?_, ?_⟩
      · rw [Function.update_self, HeapSlot.setNext_status_of_live hnd_u]
      · exact hsuf.congr_heap fun a ha => by
          have hax : a ≠ x := fun h => by subst h; exact hu_notin_suf ha
          rw [Function.update_of_ne hax]
  | cons hd tl ih =>
    simp only [List.cons_append] at hsp ⊢
    cases ptr with
    | none => exact False.elim hsp
    | some x =>
      obtain ⟨rfl, nd, hnd, hrest⟩ := hsp
      have hxu : x ≠ u := fun h => hu_notin_pref (by simp [h])
      refine ⟨rfl, nd, by simp [Function.update_of_ne hxu, hnd],
        ih hrest (fun h => hu_notin_pref (List.mem_cons_of_mem _ h))⟩

/-! ### `MarkedPath` Decomposition and Preservation -/

/-- `RetireChain heap walk tgt nodes` asserts that `nodes` is the exact sequence of `live` marked
nodes reached by following `.next.addr` from `walk` up to (and excluding) `tgt`. -/
@[expose]
def RetireChain {K : Type u} (heap : ℕ → HeapSlot K) : ℕ → Option ℕ → List ℕ → Prop
  | _, _, [] => False
  | walk, tgt, [w] =>
    walk = w ∧ ∃ nd : ListNode K, (heap w).status = .live nd ∧ nd.next = MarkedPtr.mkMarked tgt
  | walk, tgt, w :: w' :: rest =>
    walk = w ∧ some w' ≠ tgt ∧
    (∃ nd : ListNode K, (heap w).status = .live nd ∧ nd.next = MarkedPtr.mkMarked (some w')) ∧
    RetireChain heap w' tgt (w' :: rest)

/-- Every node in a `RetireChain` is `live` and marked. -/
theorem RetireChain.mem_live_marked {K : Type u} {heap : ℕ → HeapSlot K} {walk : ℕ}
    {tgt : Option ℕ} {nodes : List ℕ} (hrc : RetireChain heap walk tgt nodes)
    {a : ℕ} (ha : a ∈ nodes) :
    ∃ nd, (heap a).status = .live nd ∧ nd.next.marked = true := by
  match nodes with
  | [] => cases ha
  | [w] =>
    obtain ⟨_, nd, hnd, hnext⟩ := hrc
    have haw : a = w := List.mem_singleton.mp ha
    subst haw
    exact ⟨nd, hnd, by rw [hnext]; rfl⟩
  | w :: w' :: rest =>
    obtain ⟨_, _, ⟨nd, hnd, hnext⟩, hrest⟩ := hrc
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨nd, hnd, by rw [hnext]; rfl⟩
    · exact RetireChain.mem_live_marked hrest hmem

/-- Updating `heap` off `nodes` preserves `RetireChain`. -/
theorem RetireChain.congr_heap {K : Type u} {heap₁ heap₂ : ℕ → HeapSlot K} {walk : ℕ}
    {tgt : Option ℕ} {nodes : List ℕ} (hrc : RetireChain heap₁ walk tgt nodes)
    (heq : ∀ a ∈ nodes, (heap₂ a).status = (heap₁ a).status) :
    RetireChain heap₂ walk tgt nodes := by
  match nodes with
  | [] => exact False.elim hrc
  | [w] =>
    obtain ⟨hw, nd, hnd, hnext⟩ := hrc
    exact ⟨hw, nd, (heq w List.mem_cons_self).trans hnd, hnext⟩
  | w :: w' :: rest =>
    obtain ⟨hw, hne, ⟨nd, hnd, hnext⟩, hrest⟩ := hrc
    exact ⟨hw, hne, ⟨nd, (heq w List.mem_cons_self).trans hnd, hnext⟩,
      RetireChain.congr_heap hrest fun a ha => heq a (List.mem_cons_of_mem _ ha)⟩

/-- Extending a `MarkedPath` on the right by a single marked `live` edge. -/
theorem MarkedPath.snoc {K : Type u} {heap : ℕ → HeapSlot K} {a b : ℕ} {tgt : Option ℕ}
    {nd : ListNode K} (hmp : MarkedPath heap a (some b))
    (hnd : (heap b).status = .live nd) (hnext : nd.next = MarkedPtr.mkMarked tgt) :
    MarkedPath heap a tgt := by
  generalize h : some b = mid at hmp
  induction hmp with
  | refl x =>
    cases h
    cases tgt with
    | none => exact MarkedPath.step_none hnd hnext
    | some c => exact MarkedPath.step_some hnd hnext (MarkedPath.refl c)
  | step_none _ _ => cases h
  | step_some h1 h2 _ ih =>
    exact MarkedPath.step_some h1 h2 (ih h)

/-- A `MarkedPath` starting at `a` inside a `ValidSpine` decomposes `spine` from `a` into a marked
prefix `seg` followed by `suf` starting at `tgt`. -/
theorem MarkedPath.split_validSpine {K : Type u} {heap : ℕ → HeapSlot K} {a : ℕ}
    {tgt : Option ℕ} {tail : List ℕ}
    (hmp : MarkedPath heap a tgt) (hsp : ValidSpine heap (some a) tail) (hnodup : tail.Nodup) :
    ∃ seg suf,
      tail = seg ++ suf ∧
      ValidSpine heap tgt suf ∧
      (∀ x ∈ seg, ∃ nd, (heap x).status = .live nd ∧ nd.next.marked = true) ∧
      (some a ≠ tgt → RetireChain heap a tgt seg) := by
  induction hmp generalizing tail with
  | refl x =>
    exact ⟨[], tail, rfl, hsp, fun _ hx => False.elim (List.not_mem_nil hx),
      fun h => False.elim (h rfl)⟩
  | @step_none x nd hnd hnext =>
    cases tail with
    | nil => exact False.elim hsp
    | cons hd rest =>
      obtain ⟨rfl, nd', hnd', hrest⟩ := hsp
      have heq : nd' = nd := SlotStatus.live.inj (hnd'.symm.trans hnd)
      subst heq
      rw [hnext] at hrest
      cases rest with
      | nil =>
        refine ⟨[x], [], by simp, trivial, ?_, fun _ => ⟨rfl, nd', hnd, hnext⟩⟩
        intro z hz
        rw [List.mem_singleton.mp hz]
        exact ⟨nd', hnd, by rw [hnext]; rfl⟩
      | cons _ _ => exact False.elim hrest
  | @step_some x b tgt nd hnd hnext hrest_mp ih =>
    cases tail with
    | nil => exact False.elim hsp
    | cons hd rest =>
      obtain ⟨rfl, nd', hnd', hrest_sp⟩ := hsp
      have heq : nd' = nd := SlotStatus.live.inj (hnd'.symm.trans hnd)
      subst heq
      rw [hnext] at hrest_sp
      obtain ⟨hnotin, hnd_rest⟩ := List.nodup_cons.mp hnodup
      obtain ⟨seg, suf, rfl, hsuf, hseg_m, hrc⟩ := ih hrest_sp hnd_rest
      refine ⟨x :: seg, suf, rfl, hsuf, ?_, fun _ => ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact ⟨nd', hnd, by rw [hnext]; rfl⟩
        · exact hseg_m z hmem
      · by_cases hbt : some b = tgt
        · subst hbt
          cases seg with
          | nil => exact ⟨rfl, nd', hnd, hnext⟩
          | cons s0 srest =>
            cases suf with
            | nil => exact False.elim hsuf
            | cons b0 brest =>
              obtain ⟨rfl, _, _, _⟩ := hsuf
              cases hrest_sp with
              | intro hb_eq _ =>
                subst hb_eq
                have hdup := List.nodup_append.mp hnd_rest
                exact False.elim (hdup.2.2 b List.mem_cons_self b List.mem_cons_self rfl)
        · have hrc_b := hrc hbt
          cases seg with
          | nil => exact False.elim hrc_b
          | cons s0 srest =>
            have hs0 : b = s0 := by
              cases srest with
              | nil => exact hrc_b.1
              | cons _ _ => exact hrc_b.1
            subst hs0
            exact ⟨rfl, hbt, ⟨nd', hnd, hnext⟩, hrc_b⟩

/-- Pointwise congruence for `MarkedPath`: if `heap₂` agrees with `heap₁` on all nodes traversed
by `hmp` (in fact, any modification preserving `live` marked edges along `ValidSpine`), then
`MarkedPath` is preserved. -/
theorem MarkedPath.congr_heap {K : Type u} {heap₁ heap₂ : ℕ → HeapSlot K} {a : ℕ}
    {tgt : Option ℕ} (hmp : MarkedPath heap₁ a tgt)
    (hpres : ∀ x nd, (heap₁ x).status = .live nd → nd.next.marked = true →
      (heap₂ x).status = .live nd) :
    MarkedPath heap₂ a tgt := by
  induction hmp with
  | refl x => exact MarkedPath.refl x
  | step_none hnd hnext =>
    exact MarkedPath.step_none (hpres _ _ hnd (by rw [hnext]; rfl)) hnext
  | step_some hnd hnext _ ih =>
    exact MarkedPath.step_some (hpres _ _ hnd (by rw [hnext]; rfl)) hnext ih

/-- **Core SCOT Chain-Survival Lemma (`main.tex:327`)**:
Suppose `spine = pref ++ [u] ++ seg ++ suf` is a `Nodup` `ValidSpine` where `u` is UNMARKED,
`heap₂` agrees with `heap₁` on all nodes outside `[u] ++ seg`, and `prevNext ∈ pref ++ [u] ++ suf`.
If `MarkedPath heap₁ prevNext tgt` holds, then **`MarkedPath heap₂ prevNext tgt`** still holds
(no marked path starting at `prevNext` can ever enter `seg` without first passing through the
unmarked node `u`, which is impossible!). -/
theorem MarkedPath.preserve_excise {K : Type u} {heap₁ heap₂ : ℕ → HeapSlot K}
    {pref seg suf : List ℕ} {u prevNext : ℕ} {tgt : Option ℕ} {nd_u : ListNode K}
    (hsp : ValidSpine heap₁ (some headAddr) (pref ++ [u] ++ seg ++ suf))
    (hnodup : (pref ++ [u] ++ seg ++ suf).Nodup)
    (hnd_u : (heap₁ u).status = .live nd_u)
    (hu_unmarked : nd_u.next.marked = false)
    (hprev : prevNext ∈ pref ++ [u] ++ suf)
    (hmp : MarkedPath heap₁ prevNext tgt)
    (hagree : ∀ x, x ∉ u :: seg → (heap₂ x).status = (heap₁ x).status) :
    MarkedPath heap₂ prevNext tgt := by
  -- Extract the tail of `spine` starting at `prevNext`.
  have hprev_in_sp : prevNext ∈ pref ++ [u] ++ seg ++ suf := by
    simp only [List.mem_append, List.mem_singleton] at hprev ⊢
    rcases hprev with (hp | rfl) | hs
    · exact Or.inl (Or.inl (Or.inl hp))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inr hs
  -- Prove by induction on `hpath` that no traversed marked edge starts in `u :: seg`.
  have hgo : ∀ {a : ℕ} {t : Option ℕ}, a ∈ pref ++ [u] ++ suf → MarkedPath heap₁ a t →
      MarkedPath heap₂ a t := by
    intro a t ha hpath
    induction hpath with
    | refl x => exact MarkedPath.refl x
    | @step_none x nd hnd hnext =>
      have hx_ne_u : x ≠ u := by
        rintro rfl
        have heq := SlotStatus.live.inj (hnd_u.symm.trans hnd)
        rw [heq, hnext] at hu_unmarked
        cases hu_unmarked
      have hx_not_seg : x ∉ seg := by
        intro hx_seg
        have hdisj := List.nodup_append.mp hnodup
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (hp | rfl) | hs
        · have hdisj2 := List.nodup_append.mp hdisj.1
          exact hdisj2.2.2 x (by simp [hp]) x hx_seg rfl
        · exact hx_ne_u rfl
        · exact hdisj.2.2 x (by simp [hx_seg]) x hs rfl
      have hx_ok : x ∉ u :: seg := by
        simp [hx_ne_u, hx_not_seg]
      exact MarkedPath.step_none ((hagree x hx_ok).trans hnd) hnext
    | @step_some x b t' nd hnd hnext hrest ih =>
      have hx_ne_u : x ≠ u := by
        rintro rfl
        have heq := SlotStatus.live.inj (hnd_u.symm.trans hnd)
        rw [heq, hnext] at hu_unmarked
        cases hu_unmarked
      have hx_not_seg : x ∉ seg := by
        intro hx_seg
        have hdisj := List.nodup_append.mp hnodup
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with (hp | rfl) | hs
        · have hdisj2 := List.nodup_append.mp hdisj.1
          exact hdisj2.2.2 x (by simp [hp]) x hx_seg rfl
        · exact hx_ne_u rfl
        · exact hdisj.2.2 x (by simp [hx_seg]) x hs rfl
      have hx_ok : x ∉ u :: seg := by
        simp [hx_ne_u, hx_not_seg]
      have hb_in : b ∈ pref ++ [u] ++ suf := by
        have hsucc : ∀ {l : List ℕ} {p : Option ℕ},
            ValidSpine heap₁ p l → x ∈ l →
            ∃ idx, l[idx]? = some x ∧ l[idx + 1]? = some b := by
          intro l p hl hxl
          induction l generalizing p with
          | nil => cases hxl
          | cons hd tl ihl =>
            cases p with
            | none => exact False.elim hl
            | some y =>
              obtain ⟨rfl, ndy, hndy, htl⟩ := hl
              rcases List.mem_cons.mp hxl with rfl | hmem
              · have heq := SlotStatus.live.inj (hndy.symm.trans hnd)
                subst heq
                rw [hnext] at htl
                cases tl with
                | nil => exact False.elim htl
                | cons b0 brest =>
                  obtain ⟨rfl, _⟩ := htl
                  exact ⟨0, rfl, rfl⟩
              · obtain ⟨idx, h1, h2⟩ := ihl htl hmem
                exact ⟨idx + 1, h1, h2⟩
        have hx_in_sp : x ∈ pref ++ [u] ++ seg ++ suf := by
          simp only [List.mem_append, List.mem_singleton] at ha ⊢
          rcases ha with (hp | rfl) | hs
          · exact Or.inl (Or.inl (Or.inl hp))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inr hs
        obtain ⟨idx, hidx_x, hidx_b⟩ := hsucc hsp hx_in_sp
        have hb_mem_sp : b ∈ pref ++ [u] ++ seg ++ suf := List.mem_of_getElem? hidx_b
        simp only [List.mem_append, List.mem_singleton] at hb_mem_sp ⊢
        rcases hb_mem_sp with ((hbp | rfl) | hb_seg) | hbs
        · exact Or.inl (Or.inl hbp)
        · exact Or.inl (Or.inr rfl)
        · exfalso
          have hidx_lt : idx < (pref ++ [u] ++ seg ++ suf).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx_x
            cases hidx_x
          have hb_lt : idx + 1 < (pref ++ [u] ++ seg ++ suf).length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hidx_b
            cases hidx_b
          have hget_b : (pref ++ [u] ++ seg ++ suf)[idx + 1] = b :=
            Option.some.inj ((List.getElem?_eq_getElem hb_lt).symm.trans hidx_b)
          have hget_x : (pref ++ [u] ++ seg ++ suf)[idx] = x :=
            Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans hidx_x)
          obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hb_seg
          have hpos_b :
              (pref ++ [u] ++ seg ++ suf)[pref.length + 1 + j]'(by simp; omega) = b := by
            simp only [List.append_assoc,
              List.getElem_append_right (by omega : pref.length ≤ pref.length + 1 + j)]
            have h1 : pref.length + 1 + j - pref.length = j + 1 := by omega
            simp only [h1, List.cons_append, List.nil_append, List.getElem_cons_succ,
              List.getElem_append_left hj_lt, hj_eq]
          have hidx_eq : idx + 1 = pref.length + 1 + j :=
            (List.Nodup.getElem_inj_iff hnodup).mp (hget_b.trans hpos_b.symm)
          have hx_in_useg : x ∈ u :: seg := by
            rw [← hget_x]
            have hidx_val : idx = pref.length + j := by omega
            have hx_eq : (pref ++ [u] ++ seg ++ suf)[idx] =
                ((u :: seg) ++ suf)[j]'(by simp; omega) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append, hidx_val,
                List.getElem_append_right (Nat.le_add_right pref.length j),
                Nat.add_sub_cancel_left]
            rw [hx_eq, List.getElem_append_left (by simp; omega)]
            exact List.getElem_mem _
          exact hx_ok hx_in_useg
        · exact Or.inr hbs
      exact MarkedPath.step_some ((hagree x hx_ok).trans hnd) hnext (ih hb_in)
  exact hgo hprev hmp

/-! ### Global Inductive Invariant `ScotInv` -/

/-- Exclusive ownership of an unlinked newly allocated `Insert` node `a` with key `k`. -/
@[expose]
def OwnsInsert {K : Type u} : ScotPhase K → ℕ → K → Prop
  | .findStart (.insert k a), x, key => x = a ∧ key = k
  | .findAtHead (.insert k a), x, key => x = a ∧ key = k
  | .findAtHeadVal (.insert k a) _, x, key => x = a ∧ key = k
  | .findProtectRead (.insert k a) _ _ _, x, key => x = a ∧ key = k
  | .findProtectVal (.insert k a) _ _ _ _, x, key => x = a ∧ key = k
  | .findScotCheck (.insert k a) _ _ _ _, x, key => x = a ∧ key = k
  | .findAfterLoop (.insert k a) _ _ _ _, x, key => x = a ∧ key = k
  | .findRetireLoop (.insert k a) _ _ _ _, x, key => x = a ∧ key = k
  | .insertCAS k a _ _, x, key => x = a ∧ key = k
  | _, _, _ => False

/-- Predicate asserting address `a` is not owned as an unlinked `Insert` node by any thread. -/
@[expose]
def NotInsertOwned {P K : Type u} (threads : P → ScotPhase K) (a : ℕ) : Prop :=
  ∀ q k, ¬ OwnsInsert (threads q) a k

/-- Predicate asserting address `a` is protected in thread `p`'s slot `slot`, is currently
`live` or `retired`, and is not an unlinked `Insert` node. -/
@[expose]
def ProtectedNode {P K : Type u} (s : ScotState P K) (p : P) (slot : ScotHpIdx) (a : ℕ) : Prop :=
  s.hp p slot = some a ∧ (s.heap a).IsLiveOrRetired ∧ NotInsertOwned s.threads a

/-- Per-thread control-phase invariant relating `s.threads p`, `s.hp p`, `retChains p`, and
`spine`. -/
@[expose]
def ThreadInv {P K : Type u} [LinearOrder K] (s : ScotState P K) (spine : List ℕ)
    (retChains : P → List ℕ) (p : P) : Prop :=
  match s.threads p with
  | .idle | .insertAlloc _ | .returning _ =>
    (∀ i, s.hp p i = none) ∧ retChains p = []
  | .findStart _ =>
    retChains p = []
  | .findAtHead _ =>
    s.hp p hp1 = some headAddr ∧ retChains p = []
  | .findAtHeadVal _ ptr =>
    s.hp p hp1 = some headAddr ∧ s.hp p hp0 = ptr.addr ∧ retChains p = []
  | .findProtectRead op prev prevNext curr =>
    ProtectedNode s p hp2 prev ∧
    ProtectedNode s p hp3 prevNext ∧
    ProtectedNode s p hp1 curr ∧
    keyLt (s.heap prev).keyOrNone (some op.key) ∧
    (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧
    retChains p = []
  | .findProtectVal op prev prevNext curr ptr =>
    ProtectedNode s p hp2 prev ∧
    ProtectedNode s p hp3 prevNext ∧
    ProtectedNode s p hp1 curr ∧
    s.hp p hp0 = ptr.addr ∧
    keyLt (s.heap prev).keyOrNone (some op.key) ∧
    (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧
    retChains p = []
  | .findScotCheck op prev prevNext curr ptr =>
    ProtectedNode s p hp2 prev ∧
    ProtectedNode s p hp3 prevNext ∧
    ProtectedNode s p hp1 curr ∧
    s.hp p hp0 = ptr.addr ∧
    ptr.marked = true ∧
    (s.heap curr).nextOrNull = ptr ∧
    keyLt (s.heap prev).keyOrNone (some op.key) ∧
    (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧
    retChains p = []
  | .findAfterLoop op prev prevNext curr nextPtr =>
    ProtectedNode s p hp2 prev ∧
    keyLt (s.heap prev).keyOrNone (some op.key) ∧
    (∀ c, curr = some c →
      ProtectedNode s p hp1 c ∧
      ¬ keyLt (s.heap c).keyOrNone (some op.key) ∧
      nextPtr.marked = false) ∧
    (prevNext = none → curr = none) ∧
    (∀ pn, prevNext = some pn →
      ProtectedNode s p hp3 pn ∧
      (pn ∈ spine → MarkedPath s.heap pn curr)) ∧
    retChains p = []
  | .findRetireLoop op prev curr nextPtr walk =>
    ProtectedNode s p hp2 prev ∧
    keyLt (s.heap prev).keyOrNone (some op.key) ∧
    (∀ c, curr = some c →
      ProtectedNode s p hp1 c ∧
      ¬ keyLt (s.heap c).keyOrNone (some op.key) ∧
      nextPtr.marked = false) ∧
    RetireChain s.heap walk curr (retChains p) ∧
    (retChains p).Nodup
  | .insertCAS k newNode prev curr =>
    ProtectedNode s p hp2 prev ∧
    keyLt (s.heap prev).keyOrNone (some k) ∧
    (∀ c, curr = some c →
      ProtectedNode s p hp1 c ∧
      keyLt (some k) (s.heap c).keyOrNone) ∧
    (s.heap newNode).status = .live ⟨some k, MarkedPtr.unmarked curr⟩ ∧
    retChains p = []
  | .deleteMark k prev curr nextPtr =>
    ProtectedNode s p hp2 prev ∧
    ProtectedNode s p hp1 curr ∧
    (s.heap curr).keyOrNone = some k ∧
    nextPtr.marked = false ∧
    retChains p = []
  | .deleteUnlink prev curr nextAddr =>
    ProtectedNode s p hp2 prev ∧
    ProtectedNode s p hp1 curr ∧
    (s.heap curr).nextOrNull = MarkedPtr.mkMarked nextAddr ∧
    retChains p = []

/-- Complete structural invariant witnessing `spine` and per-thread detached retirement chains
`retChains` for configuration `s`. -/
structure ScotInvData {P K : Type u} [LinearOrder K] (s : ScotState P K)
    (spine : List ℕ) (retChains : P → List ℕ) : Prop where
  /-- Sentinel `headAddr` is `live`, unmarked, with key `none`. -/
  head_live : ∃ nxt, (s.heap headAddr).status = .live ⟨none, MarkedPtr.unmarked nxt⟩
  /-- `spine` starts at `headAddr` and follows `.next.addr` through `live` nodes to `none`. -/
  valid_spine : ValidSpine s.heap (some headAddr) spine
  /-- Keys strictly increase along `spine`. -/
  sorted_spine : SortedSpine s.heap spine
  /-- Every non-sentinel node on `spine` has a real key `some k`. -/
  spine_keys_some : ∀ a ∈ spine, a ≠ headAddr → ∃ k, (s.heap a).keyOrNone = some k
  /-- Every `retired` node is marked (hence never unmarked!). -/
  retired_marked : ∀ a nd, (s.heap a).status = .retired nd → nd.next.marked = true
  /-- Every `live` node is on `spine`, owned by an `Insert` thread, or in some `retChains q`. -/
  live_partition : ∀ a nd, (s.heap a).status = .live nd →
    a ∈ spine ∨ (∃ q k, OwnsInsert (s.threads q) a k) ∨ (∃ q, a ∈ retChains q)
  /-- `OwnsInsert` nodes are `live` with the matching key, off `spine`, off all `retChains`,
  and uniquely owned. -/
  insert_live : ∀ p a k, OwnsInsert (s.threads p) a k →
    ∃ ptr, (s.heap a).status = .live ⟨some k, ptr⟩
  insert_not_spine : ∀ p a k, OwnsInsert (s.threads p) a k → a ∉ spine
  insert_not_ret : ∀ p q a k, OwnsInsert (s.threads p) a k → a ∉ retChains q
  insert_uniq : ∀ p q a k₁ k₂, OwnsInsert (s.threads p) a k₁ → OwnsInsert (s.threads q) a k₂ → p = q
  /-- `retChains` are disjoint from `spine` and pairwise disjoint across distinct threads. -/
  ret_not_spine : ∀ p a, a ∈ retChains p → a ∉ spine
  ret_disj : ∀ p q a, p ≠ q → a ∈ retChains p → a ∉ retChains q
  /-- Per-thread control invariant. -/
  thread_inv : ∀ p, ThreadInv s spine retChains p

/-- Global reachability invariant of `scotLTS`. -/
@[expose]
def ScotInv {P K : Type u} [LinearOrder K] (s : ScotState P K) : Prop :=
  ∃ spine retChains, ScotInvData s spine retChains

/-! ### Key Consequences of `ScotInvData` -/

/-- If `s.threads q` is not in `.findRetireLoop`, its detached retirement chain `retChains q` is
empty. -/
theorem ScotInvData.retChains_eq_nil_of_ne {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {q : P}
    (hne : ∀ op prev curr nextPtr walk, s.threads q ≠ .findRetireLoop op prev curr nextPtr walk) :
    retChains q = [] := by
  have htq := inv.thread_inv q
  dsimp only [ThreadInv] at htq
  cases hph : s.threads q with
  | findRetireLoop op prev curr nextPtr walk => exact False.elim (hne _ _ _ _ _ hph)
  | idle | insertAlloc _ | returning _ => rw [hph] at htq; exact htq.2
  | findStart _ => rw [hph] at htq; exact htq
  | findAtHead _ => rw [hph] at htq; exact htq.2
  | findAtHeadVal _ _ => rw [hph] at htq; exact htq.2.2
  | findProtectRead _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2.2
  | findProtectVal _ _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2.2.2
  | findScotCheck _ _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2.2.2.2.2
  | findAfterLoop _ _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2.2
  | insertCAS _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2
  | deleteMark _ _ _ _ => rw [hph] at htq; exact htq.2.2.2.2
  | deleteUnlink _ _ _ => rw [hph] at htq; exact htq.2.2.2

/-- **Unmarked-On-Spine Lemma**: Any `live` or `retired` node `a` that is not an unlinked `Insert`
node and has an unmarked `next` pointer MUST be `live` and on `spine`. -/
theorem ScotInvData.unmarked_mem_spine {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {a : ℕ}
    (hlr : (s.heap a).IsLiveOrRetired)
    (hnotins : NotInsertOwned s.threads a)
    (hunm : (s.heap a).nextOrNull.marked = false) :
    a ∈ spine ∧ ∃ nd, (s.heap a).status = .live nd ∧ nd.next.marked = false := by
  obtain ⟨nd, hlive | hret⟩ := hlr
  · have hnm : nd.next.marked = false := by
      rw [HeapSlot.nextOrNull_of_live hlive] at hunm; exact hunm
    rcases inv.live_partition a nd hlive with hsp | ⟨q, k, hins⟩ | ⟨q, hret_q⟩
    · exact ⟨hsp, nd, hlive, hnm⟩
    · exact False.elim (hnotins q k hins)
    · exfalso
      by_cases hfr : ∃ op prev curr nextPtr walk,
          s.threads q = .findRetireLoop op prev curr nextPtr walk
      · obtain ⟨op, prev, curr, nextPtr, walk, hph⟩ := hfr
        have htq := inv.thread_inv q
        dsimp only [ThreadInv] at htq
        rw [hph] at htq
        obtain ⟨nd', hnd', hm'⟩ := RetireChain.mem_live_marked htq.2.2.2.1 hret_q
        have heq := SlotStatus.live.inj (hlive.symm.trans hnd')
        rw [heq, hm'] at hnm
        cases hnm
      · push Not at hfr
        rw [inv.retChains_eq_nil_of_ne hfr] at hret_q
        cases hret_q
  · exfalso
    have hm := inv.retired_marked a nd hret
    rw [HeapSlot.nextOrNull_of_retired hret, hm] at hunm; cases hunm

/-- Sentinel `headAddr` is `ProtectedNode` whenever `s.hp p slot = some headAddr`. -/
theorem ScotInvData.head_protected {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {slot : ScotHpIdx}
    (hhp : s.hp p slot = some headAddr) :
    ProtectedNode s p slot headAddr := by
  obtain ⟨nxt, hhd⟩ := inv.head_live
  have hmem : headAddr ∈ spine := by
    cases spine with
    | nil => exact False.elim inv.valid_spine
    | cons a rest =>
      obtain ⟨rfl, _⟩ := inv.valid_spine
      exact List.mem_cons_self
  exact ⟨hhp, ⟨_, Or.inl hhd⟩, fun q k hins => inv.insert_not_spine q headAddr k hins hmem⟩

/-- Any node on `spine` is `ProtectedNode` whenever held in `s.hp p slot`. -/
theorem ScotInvData.spine_protected {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ}
    (inv : ScotInvData s spine retChains) {p : P} {slot : ScotHpIdx} {a : ℕ}
    (hhp : s.hp p slot = some a) (ha : a ∈ spine) :
    ProtectedNode s p slot a := by
  obtain ⟨nd, hlive⟩ := inv.valid_spine.live_of_mem ha
  exact ⟨hhp, ⟨nd, Or.inl hlive⟩, fun q k hins => inv.insert_not_spine q a k hins ha⟩

/-- If `a ∈ spine` and `(heap a).status = .live nd` with `nd.next.addr = some b`, then
`b ∈ spine`. -/
theorem ValidSpine.next_mem {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {spine : List ℕ} (hsp : ValidSpine heap ptr spine) {a b : ℕ} {nd : ListNode K}
    (ha : a ∈ spine) (hnd : (heap a).status = .live nd) (hnext : nd.next.addr = some b) :
    b ∈ spine := by
  obtain ⟨pref, suf, nd', rfl, hnd', hsuf⟩ := hsp.split_at ha
  have heq := SlotStatus.live.inj (hnd'.symm.trans hnd)
  subst heq
  rw [hnext] at hsuf
  cases suf with
  | nil => exact False.elim hsuf
  | cons b0 brest =>
    obtain ⟨rfl, _⟩ := hsuf
    simp

/-- If `pn ∈ spine` and `MarkedPath heap pn (some b)`, then `b ∈ spine`. -/
theorem MarkedPath.target_mem_spine {K : Type u} {heap : ℕ → HeapSlot K}
    {spine : List ℕ} (hsp : ValidSpine heap (some headAddr) spine) {pn b : ℕ}
    (hpn : pn ∈ spine) (hmp : MarkedPath heap pn (some b)) : b ∈ spine := by
  generalize h : some b = tgt at hmp
  induction hmp with
  | refl x => cases h; exact hpn
  | step_none _ _ => cases h
  | step_some hnd hnext _ ih =>
    exact ih (hsp.next_mem hpn hnd (by rw [hnext]; rfl)) h

/-- If `heap₂` agrees with `heap₁` on all nodes in `spine` (or on all marked nodes in `spine`),
every `MarkedPath` starting at `pn ∈ spine` is preserved. -/
theorem MarkedPath.congr_of_spine {K : Type u} {heap₁ heap₂ : ℕ → HeapSlot K}
    {spine : List ℕ} (hsp : ValidSpine heap₁ (some headAddr) spine) {pn : ℕ} {tgt : Option ℕ}
    (hpn : pn ∈ spine) (hmp : MarkedPath heap₁ pn tgt)
    (heq : ∀ x ∈ spine, ∀ nd, (heap₁ x).status = .live nd → nd.next.marked = true →
      (heap₂ x).status = .live nd) :
    MarkedPath heap₂ pn tgt := by
  induction hmp with
  | refl x => exact MarkedPath.refl x
  | step_none hnd hnext =>
    exact MarkedPath.step_none (heq _ hpn _ hnd (by rw [hnext]; rfl)) hnext
  | step_some hnd hnext _ ih =>
    exact MarkedPath.step_some (heq _ hpn _ hnd (by rw [hnext]; rfl)) hnext
      (ih (hsp.next_mem hpn hnd (by rw [hnext]; rfl)))

/-! ### Frame Lemmas for Updating `threads`, `hp`, and `heap` -/

/-- Updating `threads p` to a phase owning the same `Insert` node preserves `NotInsertOwned`. -/
theorem notInsertOwned_update_same {P K : Type u} [DecidableEq P]
    {threads : P → ScotPhase K} {p : P} {ph : ScotPhase K}
    (hiff : ∀ a k, OwnsInsert ph a k ↔ OwnsInsert (threads p) a k) (a : ℕ) :
    NotInsertOwned (Function.update threads p ph) a ↔ NotInsertOwned threads a := by
  constructor
  · intro h q k hq
    by_cases hqp : q = p
    · subst hqp
      exact h q k (by rw [Function.update_self]; exact (hiff a k).mpr hq)
    · exact h q k (by rw [Function.update_of_ne hqp]; exact hq)
  · intro h q k hq
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hq
      exact h q k ((hiff a k).mp hq)
    · rw [Function.update_of_ne hqp] at hq
      exact h q k hq

/-- Updating `threads p` to a phase owning no `Insert` node preserves `NotInsertOwned`. -/
theorem notInsertOwned_update_drop {P K : Type u} [DecidableEq P]
    {threads : P → ScotPhase K} {p : P} {ph : ScotPhase K}
    (hno : ∀ a k, ¬ OwnsInsert ph a k) {a : ℕ} (h : NotInsertOwned threads a) :
    NotInsertOwned (Function.update threads p ph) a := by
  intro q k hq
  by_cases hqp : q = p
  · subst hqp; rw [Function.update_self] at hq; exact hno a k hq
  · rw [Function.update_of_ne hqp] at hq; exact h q k hq

/-- If `threads p` is updated to a phase owning no `Insert` node, any remaining `OwnsInsert`
holder is `q ≠ p`. -/
theorem ownsInsert_update_mp {P K : Type u} [DecidableEq P]
    {threads : P → ScotPhase K} {p q : P} {ph : ScotPhase K} {a : ℕ} {k : K}
    (hno : ∀ x y, ¬ OwnsInsert ph x y)
    (hq : OwnsInsert (Function.update threads p ph q) a k) :
    q ≠ p ∧ OwnsInsert (threads q) a k := by
  by_cases hqp : q = p
  · subst hqp; rw [Function.update_self] at hq; exact False.elim (hno a k hq)
  · rw [Function.update_of_ne hqp] at hq; exact ⟨hqp, hq⟩

/-- Generic frame lemma preserving `ThreadInv` for any unaffected thread `q` across a heap,
spine, and thread-table update. -/
theorem threadInv_frame_other {P K : Type u} [LinearOrder K]
    {s s' : ScotState P K} {spine spine' : List ℕ} {retChains retChains' : P → List ℕ}
    {q : P} (htq : ThreadInv s spine retChains q)
    (hth : s'.threads q = s.threads q)
    (hhp : s'.hp q = s.hp q)
    (hrc : retChains' q = retChains q)
    (hni : ∀ a, NotInsertOwned s.threads a → NotInsertOwned s'.threads a)
    (hlr : ∀ a, (s.heap a).IsLiveOrRetired → NotInsertOwned s.threads a →
      (s'.heap a).IsLiveOrRetired ∧
      (s'.heap a).keyOrNone = (s.heap a).keyOrNone ∧
      ((s.heap a).nextOrNull.marked = true → (s'.heap a).nextOrNull = (s.heap a).nextOrNull))
    (hins_eq : ∀ k newNode, OwnsInsert (s.threads q) newNode k →
      (s'.heap newNode).status = (s.heap newNode).status)
    (hret_eq : ∀ a ∈ retChains q, (s'.heap a).status = (s.heap a).status)
    (hmp_pres : ∀ pn tgt, (s.heap pn).IsLiveOrRetired → NotInsertOwned s.threads pn →
      (pn ∈ spine → MarkedPath s.heap pn tgt) →
      (pn ∈ spine' → MarkedPath s'.heap pn tgt)) :
    ThreadInv s' spine' retChains' q := by
  have hprot : ∀ slot a, ProtectedNode s q slot a → ProtectedNode s' q slot a := by
    intro slot a ⟨h1, h2, h3⟩
    exact ⟨by rw [hhp]; exact h1, (hlr a h2 h3).1, hni a h3⟩
  have hkey : ∀ slot a, ProtectedNode s q slot a → (s'.heap a).keyOrNone = (s.heap a).keyOrNone :=
    fun _ a ⟨_, h2, h3⟩ => (hlr a h2 h3).2.1
  have hmk : ∀ slot a, ProtectedNode s q slot a →
      (s.heap a).nextOrNull.marked = true → (s'.heap a).nextOrNull = (s.heap a).nextOrNull :=
    fun _ a ⟨_, h2, h3⟩ => (hlr a h2 h3).2.2
  dsimp only [ThreadInv] at htq ⊢
  rw [hth]
  cases hph : s.threads q with
  | idle | insertAlloc _ | returning _ =>
    rw [hph] at htq
    exact ⟨fun i => by rw [hhp]; exact htq.1 i, hrc.trans htq.2⟩
  | findStart _ =>
    rw [hph] at htq; exact hrc.trans htq
  | findAtHead _ =>
    rw [hph] at htq; exact ⟨by rw [hhp]; exact htq.1, hrc.trans htq.2⟩
  | findAtHeadVal _ ptr =>
    rw [hph] at htq; exact ⟨by rw [hhp]; exact htq.1, by rw [hhp]; exact htq.2.1, hrc.trans htq.2.2⟩
  | findProtectRead op prev prevNext curr =>
    rw [hph] at htq
    obtain ⟨hp2, hp3, hp1, hlt, hmp, hr⟩ := htq
    refine ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, ?_,
      hmp_pres prevNext (some curr) hp3.2.1 hp3.2.2 hmp, hrc.trans hr⟩
    rw [hkey _ _ hp2]; exact hlt
  | findProtectVal op prev prevNext curr ptr =>
    rw [hph] at htq
    obtain ⟨hp2, hp3, hp1, hp0, hlt, hmp, hr⟩ := htq
    refine ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, by rw [hhp]; exact hp0, ?_,
      hmp_pres prevNext (some curr) hp3.2.1 hp3.2.2 hmp, hrc.trans hr⟩
    rw [hkey _ _ hp2]; exact hlt
  | findScotCheck op prev prevNext curr ptr =>
    rw [hph] at htq
    obtain ⟨hp2, hp3, hp1, hp0, hm, hnxt, hlt, hmp, hr⟩ := htq
    refine ⟨hprot _ _ hp2, hprot _ _ hp3, hprot _ _ hp1, by rw [hhp]; exact hp0, hm, ?_, ?_,
      hmp_pres prevNext (some curr) hp3.2.1 hp3.2.2 hmp, hrc.trans hr⟩
    · rw [hmk _ _ hp1 (by rw [hnxt]; exact hm)]; exact hnxt
    · rw [hkey _ _ hp2]; exact hlt
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [hph] at htq
    obtain ⟨hp2, hlt, hcurr, hnone, hsome, hr⟩ := htq
    refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_, hnone, ?_, hrc.trans hr⟩
    · intro c hc
      obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
      exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hnlt, hnm⟩
    · intro pn hpn
      obtain ⟨hp3, hmp⟩ := hsome pn hpn
      exact ⟨hprot _ _ hp3, hmp_pres pn curr hp3.2.1 hp3.2.2 hmp⟩
  | findRetireLoop op prev curr nextPtr walk =>
    rw [hph] at htq
    obtain ⟨hp2, hlt, hcurr, hchain, hnd⟩ := htq
    refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_, ?_, hrc ▸ hnd⟩
    · intro c hc
      obtain ⟨hp1, hnlt, hnm⟩ := hcurr c hc
      exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hnlt, hnm⟩
    · rw [hrc]
      exact hchain.congr_heap hret_eq
  | insertCAS k newNode prev curr =>
    rw [hph] at htq
    obtain ⟨hp2, hlt, hcurr, hnew, hr⟩ := htq
    refine ⟨hprot _ _ hp2, by rw [hkey _ _ hp2]; exact hlt, ?_, ?_, hrc.trans hr⟩
    · intro c hc
      obtain ⟨hp1, hltc⟩ := hcurr c hc
      exact ⟨hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hltc⟩
    · have hown : OwnsInsert (s.threads q) newNode k := by rw [hph]; exact ⟨rfl, rfl⟩
      rw [hins_eq k newNode hown]; exact hnew
  | deleteMark k prev curr nextPtr =>
    rw [hph] at htq
    obtain ⟨hp2, hp1, hck, hnm, hr⟩ := htq
    exact ⟨hprot _ _ hp2, hprot _ _ hp1, by rw [hkey _ _ hp1]; exact hck, hnm, hrc.trans hr⟩
  | deleteUnlink prev curr nextAddr =>
    rw [hph] at htq
    obtain ⟨hp2, hp1, hnxt, hr⟩ := htq
    refine ⟨hprot _ _ hp2, hprot _ _ hp1, ?_, hrc.trans hr⟩
    rw [hmk _ _ hp1 (by rw [hnxt]; rfl)]; exact hnxt

/-! ### Semantic Constructor API for `OwnsInsert` and `ThreadInv` -/

section InvAPI

@[simp] theorem ownsInsert_idle {K : Type u} (x : ℕ) (key : K) :
    ¬ OwnsInsert (.idle : ScotPhase K) x key := not_false
@[simp] theorem ownsInsert_insertAlloc {K : Type u} (k : K) (x : ℕ) (key : K) :
    ¬ OwnsInsert (.insertAlloc k) x key := not_false
@[simp] theorem ownsInsert_returning {K : Type u} (res : Bool) (x : ℕ) (key : K) :
    ¬ OwnsInsert (.returning res : ScotPhase K) x key := not_false
@[simp] theorem ownsInsert_deleteMark {K : Type u} (k : K) (prev curr : ℕ) (np : MarkedPtr)
    (x : ℕ) (key : K) : ¬ OwnsInsert (.deleteMark k prev curr np) x key := not_false
@[simp] theorem ownsInsert_deleteUnlink {K : Type u} (prev curr : ℕ) (na : Option ℕ)
    (x : ℕ) (key : K) : ¬ OwnsInsert (.deleteUnlink prev curr na : ScotPhase K) x key := not_false

theorem ownsInsert_insertCAS {K : Type u} (k : K) (a prev : ℕ) (curr : Option ℕ)
    (x : ℕ) (key : K) :
    OwnsInsert (.insertCAS k a prev curr) x key ↔ x = a ∧ key = k := Iff.rfl

theorem ownsInsert_findStart {K : Type u} (op : OpKind K) (x : ℕ) (key : K) :
    OwnsInsert (.findStart op) x key ↔ ∃ k a, op = .insert k a ∧ x = a ∧ key = k := by
  cases op <;> simp [OwnsInsert, eq_comm, and_comm]

theorem ownsInsert_findAtHead {K : Type u} (op : OpKind K) (x : ℕ) (key : K) :
    OwnsInsert (.findAtHead op) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findAtHeadVal {K : Type u} (op : OpKind K) (ptr : MarkedPtr) (x : ℕ) (key : K) :
    OwnsInsert (.findAtHeadVal op ptr) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findProtectRead {K : Type u} (op : OpKind K) (prev pn curr : ℕ)
    (x : ℕ) (key : K) :
    OwnsInsert (.findProtectRead op prev pn curr) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findProtectVal {K : Type u} (op : OpKind K) (prev pn curr : ℕ) (ptr : MarkedPtr)
    (x : ℕ) (key : K) :
    OwnsInsert (.findProtectVal op prev pn curr ptr) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findScotCheck {K : Type u} (op : OpKind K) (prev pn curr : ℕ) (ptr : MarkedPtr)
    (x : ℕ) (key : K) :
    OwnsInsert (.findScotCheck op prev pn curr ptr) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findAfterLoop {K : Type u} (op : OpKind K) (prev : ℕ) (pn curr : Option ℕ)
    (np : MarkedPtr) (x : ℕ) (key : K) :
    OwnsInsert (.findAfterLoop op prev pn curr np) x key ↔ OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findRetireLoop {K : Type u} (op : OpKind K) (prev : ℕ) (curr : Option ℕ)
    (np : MarkedPtr) (walk : ℕ) (x : ℕ) (key : K) :
    OwnsInsert (.findRetireLoop op prev curr np walk) x key ↔
      OwnsInsert (.findStart op) x key := by
  cases op <;> rfl

theorem ownsInsert_findStart_insert {K : Type u} (k : K) (a x : ℕ) (key : K) :
    OwnsInsert (.findStart (.insert k a)) x key ↔ x = a ∧ key = k := Iff.rfl

@[simp] theorem ownsInsert_findStart_search {K : Type u} (k : K) (x : ℕ) (key : K) :
    ¬ OwnsInsert (.findStart (.search k)) x key := not_false

@[simp] theorem ownsInsert_findStart_delete {K : Type u} (k : K) (x : ℕ) (key : K) :
    ¬ OwnsInsert (.findStart (.delete k)) x key := not_false

theorem threadInv_of_idle {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P}
    (h : s.threads p = .idle) :
    ThreadInv s spine retChains p ↔ (∀ i, s.hp p i = none) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_insertAlloc {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {k : K}
    (h : s.threads p = .insertAlloc k) :
    ThreadInv s spine retChains p ↔ (∀ i, s.hp p i = none) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_returning {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {res : Bool}
    (h : s.threads p = .returning res) :
    ThreadInv s spine retChains p ↔ (∀ i, s.hp p i = none) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findStart {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    (h : s.threads p = .findStart op) :
    ThreadInv s spine retChains p ↔ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findAtHead {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    (h : s.threads p = .findAtHead op) :
    ThreadInv s spine retChains p ↔ s.hp p hp1 = some headAddr ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findAtHeadVal {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {ptr : MarkedPtr} (h : s.threads p = .findAtHeadVal op ptr) :
    ThreadInv s spine retChains p ↔
      s.hp p hp1 = some headAddr ∧ s.hp p hp0 = ptr.addr ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findProtectRead {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} (h : s.threads p = .findProtectRead op prev prevNext curr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ ProtectedNode s p hp3 prevNext ∧
      ProtectedNode s p hp1 curr ∧ keyLt (s.heap prev).keyOrNone (some op.key) ∧
      (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findProtectVal {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findProtectVal op prev prevNext curr ptr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ ProtectedNode s p hp3 prevNext ∧
      ProtectedNode s p hp1 curr ∧ s.hp p hp0 = ptr.addr ∧
      keyLt (s.heap prev).keyOrNone (some op.key) ∧
      (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findScotCheck {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findScotCheck op prev prevNext curr ptr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ ProtectedNode s p hp3 prevNext ∧
      ProtectedNode s p hp1 curr ∧ s.hp p hp0 = ptr.addr ∧ ptr.marked = true ∧
      (s.heap curr).nextOrNull = ptr ∧ keyLt (s.heap prev).keyOrNone (some op.key) ∧
      (prevNext ∈ spine → MarkedPath s.heap prevNext (some curr)) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findAfterLoop {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {prev : ℕ} {prevNext curr : Option ℕ} {nextPtr : MarkedPtr}
    (h : s.threads p = .findAfterLoop op prev prevNext curr nextPtr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ keyLt (s.heap prev).keyOrNone (some op.key) ∧
      (∀ c, curr = some c → ProtectedNode s p hp1 c ∧
        ¬ keyLt (s.heap c).keyOrNone (some op.key) ∧ nextPtr.marked = false) ∧
      (prevNext = none → curr = none) ∧
      (∀ pn, prevNext = some pn → ProtectedNode s p hp3 pn ∧
        (pn ∈ spine → MarkedPath s.heap pn curr)) ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_findRetireLoop {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {op : OpKind K}
    {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr} {walk : ℕ}
    (h : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ keyLt (s.heap prev).keyOrNone (some op.key) ∧
      (∀ c, curr = some c → ProtectedNode s p hp1 c ∧
        ¬ keyLt (s.heap c).keyOrNone (some op.key) ∧ nextPtr.marked = false) ∧
      RetireChain s.heap walk curr (retChains p) ∧ (retChains p).Nodup := by
  simp [ThreadInv, h]

theorem threadInv_of_insertCAS {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {k : K}
    {newNode prev : ℕ} {curr : Option ℕ} (h : s.threads p = .insertCAS k newNode prev curr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ keyLt (s.heap prev).keyOrNone (some k) ∧
      (∀ c, curr = some c → ProtectedNode s p hp1 c ∧ keyLt (some k) (s.heap c).keyOrNone) ∧
      (s.heap newNode).status = .live ⟨some k, MarkedPtr.unmarked curr⟩ ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_deleteMark {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P} {k : K}
    {prev curr : ℕ} {nextPtr : MarkedPtr} (h : s.threads p = .deleteMark k prev curr nextPtr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ ProtectedNode s p hp1 curr ∧
      (s.heap curr).keyOrNone = some k ∧ nextPtr.marked = false ∧ retChains p = [] := by
  simp [ThreadInv, h]

theorem threadInv_of_deleteUnlink {P K : Type u} [LinearOrder K]
    {s : ScotState P K} {spine : List ℕ} {retChains : P → List ℕ} {p : P}
    {prev curr : ℕ} {nextAddr : Option ℕ} (h : s.threads p = .deleteUnlink prev curr nextAddr) :
    ThreadInv s spine retChains p ↔
      ProtectedNode s p hp2 prev ∧ ProtectedNode s p hp1 curr ∧
      (s.heap curr).nextOrNull = MarkedPtr.mkMarked nextAddr ∧ retChains p = [] := by
  simp [ThreadInv, h]

end InvAPI

end Papers.arxiv_2504_06254
