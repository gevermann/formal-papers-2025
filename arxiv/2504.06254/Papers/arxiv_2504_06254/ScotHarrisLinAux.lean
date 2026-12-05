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

public import Papers.arxiv_2504_06254.ScotHarrisSafety
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking
import Mathlib.Data.List.Nodup

/-!
# Linearizability Infrastructure for SCOT Harris' Linked List

Provides the abstract-set (`spineKeys`) lemmas, computable sequential set-call evaluation
(`execCalls`, `CallsValid`), no-op history splicing (`splice_pending_in_extension`), and
per-thread observation invariant (`ScotThreadLin`, `ScotLinInv`) used by
`Papers.arxiv_2504_06254.ScotHarrisLinearizability` to prove `scotHarris_isLinearizable`.

## Main definitions

* `Papers.arxiv_2504_06254.SetHist`, `Papers.arxiv_2504_06254.SetCall`: abbreviations for
  concurrent histories and completed calls over `SetOp K`.
* `Papers.arxiv_2504_06254.execCalls`, `Papers.arxiv_2504_06254.CallsValid`: sequential
  state-machine execution and validity for `setStep`.
* `Papers.arxiv_2504_06254.CallsBeforeInv`, `Papers.arxiv_2504_06254.ScotThreadLin`,
  `Papers.arxiv_2504_06254.ScotLinInv`: prophecy-free forward + no-op-splicing simulation
  invariant.

## Main results

* `Papers.arxiv_2504_06254.spineKeys_insert_node`,
  `Papers.arxiv_2504_06254.spineKeys_mark_node`,
  `Papers.arxiv_2504_06254.spineKeys_excise_marked`: exact effect of insertion, logical
  deletion, and marked-chain unlinking on `spineKeys`.
* `Papers.arxiv_2504_06254.splice_pending_in_extension`: splicing a no-op call at a past
  timestamp `j` preserves well-formedness, history equivalence, and real-time precedence `<_H`.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-- Concurrent history type specialized to single-object (`Unit`) ordered-set operations. -/
abbrev SetHist (P K : Type u) :=
  History P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)

/-- Completed operation call specialized to single-object (`Unit`) ordered-set operations. -/
abbrev SetCall (P K : Type u) :=
  OpCall P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)

/-! ### Spine Uniqueness and Abstract Set (`spineKeys`) Lemmas -/

/-- The reachable spine starting from `ptr` in `heap` is uniquely determined. -/
theorem ValidSpine.unique {K : Type u} {heap : ℕ → HeapSlot K} {ptr : Option ℕ}
    {sp₁ sp₂ : List ℕ} (h₁ : ValidSpine heap ptr sp₁) (h₂ : ValidSpine heap ptr sp₂) :
    sp₁ = sp₂ := by
  induction sp₁ generalizing ptr sp₂ with
  | nil =>
    cases ptr with
    | none =>
      cases sp₂ with
      | nil => rfl
      | cons _ _ => exact False.elim h₂
    | some _ => exact False.elim h₁
  | cons a rest₁ ih =>
    cases ptr with
    | none => exact False.elim h₁
    | some x =>
      cases sp₂ with
      | nil => exact False.elim h₂
      | cons b rest₂ =>
        obtain ⟨rfl, nd₁, hl₁, hr₁⟩ := h₁
        obtain ⟨rfl, nd₂, hl₂, hr₂⟩ := h₂
        have hnd : nd₁ = nd₂ := SlotStatus.live.inj (hl₁.symm.trans hl₂)
        subst hnd
        exact congrArg (x :: ·) (ih hr₁ hr₂)

/-- `spineKeys` depends only on the heap statuses of nodes in `spine`. -/
theorem spineKeys_congr {K : Type u} [DecidableEq K]
    {heap₁ heap₂ : ℕ → HeapSlot K} {spine : List ℕ}
    (heq : ∀ a ∈ spine, (heap₁ a).status = (heap₂ a).status) :
    spineKeys heap₁ spine = spineKeys heap₂ spine := by
  ext k
  simp only [mem_spineKeys_iff]
  constructor <;> rintro ⟨a, ha, nd, hs, hm, hk⟩
  · exact ⟨a, ha, nd, (heq a ha).symm.trans hs, hm, hk⟩
  · exact ⟨a, ha, nd, (heq a ha).trans hs, hm, hk⟩

/-- A spine containing only the sentinel head node represents the empty set. -/
theorem spineKeys_head_only {K : Type u} [DecidableEq K]
    {heap : ℕ → HeapSlot K} {nxt : Option ℕ}
    (hhd : (heap headAddr).status = .live ⟨none, MarkedPtr.unmarked nxt⟩) :
    spineKeys heap [headAddr] = ∅ := by
  ext k
  simp only [mem_spineKeys_iff, List.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨a, rfl, nd, hs, _, hk⟩
  have := SlotStatus.live.inj (hs.symm.trans hhd)
  subst this; cases hk

/-- Excising a segment of logically deleted (marked) nodes leaves `spineKeys` unchanged. -/
theorem spineKeys_excise_marked {K : Type u} [DecidableEq K]
    {heap : ℕ → HeapSlot K} {pref seg suf : List ℕ}
    (hseg : ∀ a ∈ seg, ∃ nd, (heap a).status = .live nd ∧ nd.next.marked = true) :
    spineKeys heap (pref ++ suf) = spineKeys heap (pref ++ seg ++ suf) := by
  ext k
  simp only [mem_spineKeys_iff, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, nd, hs, hm, hk⟩
    · exact ⟨a, Or.inl (Or.inl ha), nd, hs, hm, hk⟩
    · exact ⟨a, Or.inr ha, nd, hs, hm, hk⟩
  · rintro ⟨a, (ha | ha) | ha, nd, hs, hm, hk⟩
    · exact ⟨a, Or.inl ha, nd, hs, hm, hk⟩
    · obtain ⟨nd', hs', hm'⟩ := hseg a ha
      have := SlotStatus.live.inj (hs.symm.trans hs')
      subst this; rw [hm] at hm'; cases hm'
    · exact ⟨a, Or.inr ha, nd, hs, hm, hk⟩

/-- Strict key ordering around any pivot element `x` in a sorted spine `pref ++ [x] ++ suf`. -/
theorem sortedSpine_mem_keyLt_of_append {K : Type u} [LinearOrder K]
    {heap : ℕ → HeapSlot K} {pref suf : List ℕ} {x : ℕ}
    (hs : SortedSpine heap (pref ++ [x] ++ suf)) :
    (∀ a ∈ pref, keyLt (heap a).keyOrNone (heap x).keyOrNone) ∧
    (∀ b ∈ suf, keyLt (heap x).keyOrNone (heap b).keyOrNone) := by
  constructor
  · induction pref with
    | nil => intro _ h; cases h
    | cons h t ih =>
      simp only [List.cons_append] at hs
      have hlt_tail := hs.keyLt_tail
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact hlt_tail x (by simp)
      · exact ih (by
          cases t with
          | nil => exact hs.2
          | cons _ _ => exact hs.2) a ht
  · have hs_xsuf : SortedSpine heap (x :: suf) := by
      induction pref with
      | nil => simpa using hs
      | cons h t ih =>
        simp only [List.cons_append] at hs
        cases t with
        | nil => exact hs.2
        | cons _ _ => exact ih hs.2
    exact hs_xsuf.keyLt_tail

/-- Distinct addresses in a sorted spine carry distinct keys. -/
theorem sortedSpine_key_unique {K : Type u} [LinearOrder K]
    {heap : ℕ → HeapSlot K} {spine : List ℕ}
    (hs : SortedSpine heap spine) {a b : ℕ} (ha : a ∈ spine) (hb : b ∈ spine)
    (heq : (heap a).keyOrNone = (heap b).keyOrNone) : a = b := by
  induction spine with
  | nil => cases ha
  | cons h t ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (keyLt_irrefl _ (heq ▸ hs.keyLt_tail b hb'))
    · exact False.elim (keyLt_irrefl _ (heq.symm ▸ hs.keyLt_tail a ha'))
    · exact ih (by cases t with | nil => trivial | cons _ _ => exact hs.2) ha' hb'

private theorem keyOrNone_eq_of_status_eq {K : Type u} {s₁ s₂ : HeapSlot K}
    (h : s₁.status = s₂.status) : s₁.keyOrNone = s₂.keyOrNone := by
  cases s₁; cases s₂; cases h; rfl

/-- Trichotomy helper on `Option K` keys. -/
theorem keyLt_some_of_ne_not_lt {K : Type u} [LinearOrder K]
    {o : Option K} {k : K} (hnlt : ¬ keyLt o (some k)) (hne : o ≠ some k) :
    keyLt (some k) o := by
  cases o with
  | none => exact False.elim (hnlt trivial)
  | some k' =>
    simp only [keyLt_some_some] at hnlt ⊢
    rcases lt_trichotomy k k' with h | rfl | h
    · exact h
    · exact False.elim (hne rfl)
    · exact False.elim (hnlt h)

/-- If every node between `prev` (key `< k`) and `suf` (keys `> k`) is marked, then
`k ∉ spineKeys`. -/
theorem not_mem_spineKeys_between {K : Type u} [LinearOrder K]
    {heap : ℕ → HeapSlot K} {pref seg suf : List ℕ} {prev : ℕ} {k : K}
    (hsort : SortedSpine heap (pref ++ [prev] ++ seg ++ suf))
    (hlt_prev : keyLt (heap prev).keyOrNone (some k))
    (hseg : ∀ a ∈ seg, ∃ nd, (heap a).status = .live nd ∧ nd.next.marked = true)
    (hsuf : ∀ b ∈ suf, keyLt (some k) (heap b).keyOrNone) :
    k ∉ spineKeys heap (pref ++ [prev] ++ seg ++ suf) := by
  intro hmem
  obtain ⟨a, ha, nd, hlive, hnm, hkey⟩ := (mem_spineKeys_iff _ _ _).mp hmem
  have hak : (heap a).keyOrNone = some k := (HeapSlot.keyOrNone_of_live hlive).trans hkey
  have h1 := (sortedSpine_mem_keyLt_of_append
    (by simpa [List.append_assoc] using hsort :
      SortedSpine heap (pref ++ [prev] ++ (seg ++ suf)))).1
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha_p | rfl) | ha_s) | ha_suf
  · have hlt := keyLt_trans (h1 a ha_p) hlt_prev
    rw [hak] at hlt; exact keyLt_irrefl _ hlt
  · rw [hak] at hlt_prev; exact keyLt_irrefl _ hlt_prev
  · obtain ⟨nd', hlive', hmk'⟩ := hseg a ha_s
    have := SlotStatus.live.inj (hlive.symm.trans hlive')
    subst this; rw [hnm] at hmk'; cases hmk'
  · have hlt := hsuf a ha_suf
    rw [hak] at hlt; exact keyLt_irrefl _ hlt

/-- Inserting a fresh unmarked node `newNode` with key `some k` in sorted position updates
`spineKeys` by `insert k` and implies `k` was previously absent. -/
theorem spineKeys_insert_node {K : Type u} [LinearOrder K]
    {heap heap' : ℕ → HeapSlot K} {pref suf : List ℕ} {prev newNode : ℕ} {k : K}
    {nd_p nd_n : ListNode K}
    (hsort : SortedSpine heap' (pref ++ [prev, newNode] ++ suf))
    (hlive_p : (heap prev).status = .live nd_p)
    (hlive_p' : (heap' prev).status = .live { nd_p with next := MarkedPtr.unmarked (some newNode) })
    (hunm_p : nd_p.next.marked = false)
    (hlive_n : (heap' newNode).status = .live nd_n)
    (hkey_n : nd_n.key = some k)
    (hunm_n : nd_n.next.marked = false)
    (hagree : ∀ a ∈ pref ++ suf, (heap' a).status = (heap a).status) :
    k ∉ spineKeys heap (pref ++ [prev] ++ suf) ∧
      spineKeys heap' (pref ++ [prev, newNode] ++ suf) =
        insert k (spineKeys heap (pref ++ [prev] ++ suf)) := by
  have hlt_both := sortedSpine_mem_keyLt_of_append
    (by simpa [List.append_assoc] using hsort :
      SortedSpine heap' ((pref ++ [prev]) ++ [newNode] ++ suf))
  have hkn : (heap' newNode).keyOrNone = some k := (HeapSlot.keyOrNone_of_live hlive_n).trans hkey_n
  have hnot_in : k ∉ spineKeys heap (pref ++ [prev] ++ suf) := by
    intro hm
    obtain ⟨a, ha, nd, hl, _, hk⟩ := (mem_spineKeys_iff _ _ _).mp hm
    have hak : (heap a).keyOrNone = some k := (HeapSlot.keyOrNone_of_live hl).trans hk
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | hap) | ha
    · have hlt := hlt_both.1 a (by simp [ha])
      have hkeq : (heap' a).keyOrNone = (heap a).keyOrNone :=
        keyOrNone_eq_of_status_eq (hagree a (by simp [ha]))
      rw [hkn, hkeq, hak] at hlt
      exact keyLt_irrefl (some k) hlt
    · subst hap
      have hlt := hlt_both.1 a (by simp)
      have hkp : (heap' a).keyOrNone = (heap a).keyOrNone :=
        (HeapSlot.keyOrNone_of_live hlive_p').trans (HeapSlot.keyOrNone_of_live hlive_p).symm
      rw [hkn, hkp, hak] at hlt
      exact keyLt_irrefl (some k) hlt
    · have hlt := hlt_both.2 a ha
      have hkeq : (heap' a).keyOrNone = (heap a).keyOrNone :=
        keyOrNone_eq_of_status_eq (hagree a (by simp [ha]))
      rw [hkn, hkeq, hak] at hlt
      exact keyLt_irrefl (some k) hlt
  refine ⟨hnot_in, ?_⟩
  ext x
  simp only [Finset.mem_insert, mem_spineKeys_iff, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, (ha | hap | han) | ha, nd, hl, hnm, hk⟩
    · exact Or.inr ⟨a, Or.inl (Or.inl ha), nd, (hagree a (by simp [ha])).symm.trans hl, hnm, hk⟩
    · subst hap
      have := SlotStatus.live.inj (hl.symm.trans hlive_p')
      subst this
      exact Or.inr ⟨a, Or.inl (Or.inr rfl), nd_p, hlive_p, hunm_p, hk⟩
    · subst han
      have := SlotStatus.live.inj (hl.symm.trans hlive_n)
      subst this
      exact Or.inl (Option.some.inj (hk.symm.trans hkey_n))
    · exact Or.inr ⟨a, Or.inr ha, nd, (hagree a (by simp [ha])).symm.trans hl, hnm, hk⟩
  · rintro (rfl | ⟨a, (ha | hap) | ha, nd, hl, hnm, hk⟩)
    · exact ⟨newNode, Or.inl (Or.inr (Or.inr rfl)), nd_n, hlive_n, hunm_n, hkey_n⟩
    · exact ⟨a, Or.inl (Or.inl ha), nd, (hagree a (by simp [ha])).trans hl, hnm, hk⟩
    · subst hap
      have := SlotStatus.live.inj (hl.symm.trans hlive_p)
      subst this
      exact ⟨a, Or.inl (Or.inr (Or.inl rfl)),
        { nd with next := MarkedPtr.unmarked (some newNode) }, hlive_p', rfl, hk⟩
    · exact ⟨a, Or.inr ha, nd, (hagree a (by simp [ha])).trans hl, hnm, hk⟩

/-- Logically deleting (marking) an unmarked spine node with key `some k` erases `k` from
`spineKeys`. -/
theorem spineKeys_mark_node {K : Type u} [LinearOrder K]
    {heap : ℕ → HeapSlot K} {spine : List ℕ} {curr : ℕ} {k : K} {nd_c : ListNode K}
    {nextAddr : Option ℕ}
    (hsort : SortedSpine heap spine) (hcurr_sp : curr ∈ spine)
    (hlive_c : (heap curr).status = .live nd_c)
    (hkey_c : nd_c.key = some k) (hunm_c : nd_c.next.marked = false) :
    let heap' := Function.update heap curr ((heap curr).setNext (MarkedPtr.mkMarked nextAddr))
    k ∈ spineKeys heap spine ∧ spineKeys heap' spine = (spineKeys heap spine).erase k := by
  intro heap'
  have hmem : k ∈ spineKeys heap spine :=
    (mem_spineKeys_iff _ _ _).mpr ⟨curr, hcurr_sp, nd_c, hlive_c, hunm_c, hkey_c⟩
  refine ⟨hmem, ?_⟩
  ext x
  simp only [Finset.mem_erase, mem_spineKeys_iff]
  constructor
  · rintro ⟨a, ha, nd, hl, hnm, hk⟩
    by_cases hac : a = curr
    · subst a
      dsimp only [heap'] at hl
      rw [Function.update_self, HeapSlot.setNext_status_of_live hlive_c] at hl
      have := SlotStatus.live.inj hl
      subst this; cases hnm
    · simp only [heap', Function.update_of_ne hac] at hl
      have hxk : x ≠ k := by
        rintro rfl
        have hkeq : (heap a).keyOrNone = (heap curr).keyOrNone :=
          (HeapSlot.keyOrNone_of_live hl).trans
            ((hk.trans hkey_c.symm).trans (HeapSlot.keyOrNone_of_live hlive_c).symm)
        exact hac (sortedSpine_key_unique hsort ha hcurr_sp hkeq)
      exact ⟨hxk, a, ha, nd, hl, hnm, hk⟩
  · rintro ⟨hxk, a, ha, nd, hl, hnm, hk⟩
    have hac : a ≠ curr := by
      rintro rfl
      have := SlotStatus.live.inj (hl.symm.trans hlive_c)
      subst this
      exact hxk (Option.some.inj (hk.symm.trans hkey_c))
    exact ⟨a, ha, nd, by simp [heap', Function.update_of_ne hac, hl], hnm, hk⟩

/-! ### Computable Sequential Evaluation and No-Op Splicing -/

/-- State reached by executing a list of set calls sequentially from `S`. -/
@[expose]
def execCalls {P K : Type u} [DecidableEq K] :
    Finset K → List (SetCall P K) → Finset K
  | S, [] => S
  | S, c :: rest => execCalls (setStep S c.op).1 rest

/-- Every call in `cs` returns the response dictated by `setStep` starting from `S`. -/
@[expose]
def CallsValid {P K : Type u} [DecidableEq K] :
    Finset K → List (SetCall P K) → Prop
  | _, [] => True
  | S, c :: rest => c.res = (setStep S c.op).2 ∧ CallsValid (setStep S c.op).1 rest

/-- Sequential execution distributes over list append. -/
theorem execCalls_append {P K : Type u} [DecidableEq K]
    (S : Finset K) (cs₁ cs₂ : List (SetCall P K)) :
    execCalls S (cs₁ ++ cs₂) = execCalls (execCalls S cs₁) cs₂ := by
  induction cs₁ generalizing S with
  | nil => rfl
  | cons c rest ih => exact ih (setStep S c.op).1

/-- Call validity distributes over list append. -/
theorem callsValid_append {P K : Type u} [DecidableEq K]
    {S : Finset K} {cs₁ cs₂ : List (SetCall P K)} :
    CallsValid S (cs₁ ++ cs₂) ↔ CallsValid S cs₁ ∧ CallsValid (execCalls S cs₁) cs₂ := by
  induction cs₁ generalizing S with
  | nil => simp [CallsValid, execCalls]
  | cons c rest ih =>
    simp only [List.cons_append, CallsValid, execCalls, ih, and_assoc]

/-- Appending one valid call to `cs` preserves `CallsValid` and updates `execCalls`. -/
theorem callsValid_snoc {P K : Type u} [DecidableEq K]
    {S S' : Finset K} {cs : List (SetCall P K)} (p : P) (op : SetOp K) (res : Bool)
    (hv : CallsValid S cs) (hstep : setStep (execCalls S cs) op = (S', res)) :
    CallsValid S (cs ++ [⟨p, (), op, res⟩]) ∧ execCalls S (cs ++ [⟨p, (), op, res⟩]) = S' := by
  refine ⟨callsValid_append.mpr ⟨hv, by simp [CallsValid, hstep]⟩, ?_⟩
  simp [execCalls_append, execCalls, hstep]

/-- Any valid call list satisfies `SeqSpec.evalMachine` for `setStep`. -/
theorem callsValid_mem_allowed {P K : Type u} [DecidableEq K]
    {S : Finset K} {cs : List (SetCall P K)} (hv : CallsValid S cs) :
    SeqSpec.evalMachine () setStep S (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing S with
  | nil => trivial
  | cons c rest ih =>
    rcases c with ⟨p, ⟨⟩, op, res⟩
    exact ⟨rfl, rfl, rfl, hv.1.symm, ih hv.2⟩

/-- Splicing a no-op call `c` (one leaving the set unchanged at prefix `j`) into `cs` at index `j`
preserves `CallsValid`, the final set `execCalls`, and every prefix evaluation under the shifted
index `if j ≤ i then i + 1 else i`. -/
theorem splice_noop_eval {P K : Type u} [DecidableEq K]
    {S₀ : Finset K} {cs : List (SetCall P K)} {j : ℕ} (hj : j ≤ cs.length)
    (c : SetCall P K)
    (hv : CallsValid S₀ cs)
    (hnoop : setStep (execCalls S₀ (cs.take j)) c.op = (execCalls S₀ (cs.take j), c.res)) :
    let cs' := cs.take j ++ [c] ++ cs.drop j
    CallsValid S₀ cs' ∧
      execCalls S₀ cs' = execCalls S₀ cs ∧
      ∀ i ≤ cs.length,
        execCalls S₀ (cs'.take (if j ≤ i then i + 1 else i)) = execCalls S₀ (cs.take i) := by
  intro cs'
  have hsplit : cs.take j ++ cs.drop j = cs := List.take_append_drop j cs
  have hv_split :
      CallsValid S₀ (cs.take j) ∧ CallsValid (execCalls S₀ (cs.take j)) (cs.drop j) := by
    rw [← hsplit] at hv
    exact callsValid_append.mp hv
  have hv' : CallsValid S₀ cs' := by
    dsimp only [cs']
    rw [List.append_assoc, callsValid_append]
    refine ⟨hv_split.1, ?_⟩
    simp only [List.singleton_append, CallsValid, hnoop, true_and]
    exact hv_split.2
  have hexec' : execCalls S₀ cs' = execCalls S₀ cs := by
    dsimp only [cs']
    rw [List.append_assoc, execCalls_append]
    simp only [List.singleton_append, execCalls, hnoop]
    rw [← execCalls_append, hsplit]
  refine ⟨hv', hexec', fun i hi => ?_⟩
  have hlen_t : (cs.take j).length = j := List.length_take_of_le hj
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte]
    have htake : cs'.take (i + 1) = cs.take j ++ [c] ++ (cs.drop j).take (i - j) := by
      dsimp only [cs']
      rw [List.append_assoc, List.take_append, hlen_t]
      have h1 : (cs.take j).take (i + 1) = cs.take j :=
        List.take_of_length_le (by rw [hlen_t]; omega)
      rw [h1, show i + 1 - j = (i - j) + 1 by omega, List.singleton_append, List.take_succ_cons,
        List.append_assoc, List.singleton_append]
    rw [htake, List.append_assoc, execCalls_append]
    simp only [List.singleton_append, execCalls, hnoop]
    rw [← execCalls_append]
    have htake_orig : cs.take j ++ (cs.drop j).take (i - j) = cs.take i := by
      have h1 : (cs.take j).take i = cs.take j := List.take_of_length_le (by rw [hlen_t]; omega)
      conv_rhs => rw [← hsplit, List.take_append, hlen_t, h1]
    rw [htake_orig]
  · simp only [hji, ↓reduceIte]
    have htake : cs'.take i = cs.take i := by
      dsimp only [cs']
      rw [List.append_assoc, List.take_append_of_le_length (by rw [hlen_t]; omega), List.take_take,
        Nat.min_eq_left (by omega)]
    rw [htake]

/-! ### History Splicing Lemma (Real-Time Precedence + Equivalence) -/

/-- `CallsBeforeInv H S_calls p idx j` holds when `j ≤ S_calls.length` and every operation `e₀`
that completed in `H` strictly before `⟨p, idx⟩` was invoked in `H` has its response strictly
before position `2 * j` in `S_calls.flatMap OpCall.toEvents`. -/
@[expose]
def CallsBeforeInv {P K : Type u} [DecidableEq P]
    (H : SetHist P K) (S_calls : List (SetCall P K)) (p : P) (idx j : ℕ) : Prop :=
  j ≤ S_calls.length ∧
    ∀ e₀ : OpId P, History.prec H e₀ ⟨p, idx⟩ →
      ∃ rS < 2 * j, History.respPos (S_calls.flatMap OpCall.toEvents) e₀ = some rS

private theorem nthProcPos_splice {P K : Type u} [DecidableEq P]
    {A B : SetHist P K} {p q : P} {op : SetOp K} {res : Bool} {k pos : ℕ}
    (hBp_nil : History.procSubhistory B p = [])
    (hpos : History.nthProcPos q (A ++ B) k = some pos) :
    History.nthProcPos q (A ++ [.inv p () op, .resp p () res] ++ B) k =
      some (if pos < A.length then pos else pos + 2) := by
  let mid : SetHist P K := [.inv p () op, .resp p () res]
  by_cases hk : k < (History.procSubhistory A q).length
  · have hA : History.nthProcPos q A k = some pos := by
      rwa [History.nthProcPos_append_left B hk] at hpos
    have hlt : pos < A.length := (History.nthProcPos_lt_length hA).1
    rw [List.append_assoc, History.nthProcPos_append_left (mid ++ B) hk, hA]
    simp [hlt]
  · have hge : (History.procSubhistory A q).length ≤ k := Nat.le_of_not_lt hk
    rw [History.nthProcPos_append_right A B hge] at hpos
    obtain ⟨posB, hB, rfl⟩ := Option.map_eq_some_iff.mp hpos
    have hqp : q ≠ p := by
      rintro rfl
      have := (History.nthProcPos_isSome_iff q B _).mp (by rw [hB]; rfl)
      rw [hBp_nil, List.length_nil] at this; omega
    have hmid_q : History.procSubhistory mid q = [] := by
      simp [mid, Ne.symm hqp]
    have hlen_Am : (History.procSubhistory (A ++ mid) q).length =
        (History.procSubhistory A q).length := by
      simp [History.procSubhistory_append, hmid_q]
    rw [History.nthProcPos_append_right (A ++ mid) B (by omega), hlen_Am, hB]
    simp only [Option.map_some, List.length_append, mid, List.length_cons, List.length_nil]
    have hnot : ¬ (posB + A.length < A.length) := by omega
    simp only [hnot, ↓reduceIte]
    exact congrArg some (by omega)

/-- Splicing a pending unlinearized call `⟨p, (), op, res⟩` into `S_calls` at a past timestamp `j`
satisfying `CallsBeforeInv` preserves well-formedness of `H ++ R₁`, history equivalence of
`complete (H ++ R₁)` with `S_calls'`, real-time precedence `<_H`, and `CallsBeforeInv` for all
other pending threads under shifted timestamps. -/
theorem splice_pending_in_extension {P K : Type u} [DecidableEq P]
    {H R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : SetOp K} (res : Bool)
    {cs_p : List (SetCall P K)} {j : ℕ}
    (hR_resp : History.IsRespList R)
    (hwf' : History.WellFormed (H ++ R))
    (heqS : History.Equivalent (History.complete (H ++ R)) (S_calls.flatMap OpCall.toEvents))
    (hprecS : ∀ e₀ e₁, History.IsCompletedOp (H ++ R) e₀ →
      History.IsCompletedOp (H ++ R) e₁ →
      History.prec H e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)
    (hHp : History.procSubhistory H p = cs_p.flatMap OpCall.toEvents ++ [.inv p () op])
    (hRp_nil : History.procSubhistory R p = [])
    (hbefore : CallsBeforeInv H S_calls p cs_p.length j) :
    let R₁ := R ++ [.resp p () res]
    let S_calls' := S_calls.take j ++ [⟨p, (), op, res⟩] ++ S_calls.drop j
    History.IsRespList R₁ ∧
      History.WellFormed (H ++ R₁) ∧
      History.Equivalent (History.complete (H ++ R₁)) (S_calls'.flatMap OpCall.toEvents) ∧
      (∀ e₀ e₁, History.IsCompletedOp (H ++ R₁) e₀ →
        History.IsCompletedOp (H ++ R₁) e₁ →
        History.prec H e₀ e₁ → History.prec (S_calls'.flatMap OpCall.toEvents) e₀ e₁) ∧
      (∀ q idx i, CallsBeforeInv H S_calls q idx i →
        CallsBeforeInv H S_calls' q idx (if j ≤ i then i + 1 else i)) := by
  intro R₁ S_calls'
  have hj : j ≤ S_calls.length := hbefore.1
  let A := (S_calls.take j).flatMap OpCall.toEvents
  let B := (S_calls.drop j).flatMap OpCall.toEvents
  let mid : SetHist P K := [.inv p () op, .resp p () res]
  have hS_split : S_calls.flatMap OpCall.toEvents = A ++ B := by
    dsimp only [A, B]; rw [← List.flatMap_append, List.take_append_drop]
  have hS'_split : S_calls'.flatMap OpCall.toEvents = A ++ mid ++ B := by
    simp [S_calls', A, B, mid, OpCall.toEvents, List.flatMap_append, List.append_assoc]
  have hAlen : A.length = 2 * j := by
    dsimp only [A]; rw [History.length_flatMap_toEvents, List.length_take_of_le hj]
  have hSp_len : (History.procSubhistory (A ++ B) p).length = 2 * cs_p.length := by
    rw [← hS_split, ← heqS p, History.procSubhistory_complete, History.procSubhistory_append,
      hRp_nil, List.append_nil, hHp, History.complete_flatMap_append_inv,
      History.length_flatMap_toEvents]
  have hBp_nil : History.procSubhistory B p = [] := by
    by_contra hne
    have hlen_B : 0 < (History.procSubhistory B p).length := List.length_pos_of_ne_nil hne
    have hlen_AB : (History.procSubhistory A p).length + (History.procSubhistory B p).length =
        2 * cs_p.length := by
      simpa [History.procSubhistory_append] using hSp_len
    have hAp_ev : (History.procSubhistory A p).length % 2 = 0 := by
      dsimp only [A]
      rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
      omega
    have hBp_ev : (History.procSubhistory B p).length % 2 = 0 := by
      dsimp only [B]
      rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
      omega
    let m := (History.procSubhistory A p).length / 2
    have hm_lt : m < cs_p.length := by omega
    have hprec_m : History.prec H ⟨p, m⟩ ⟨p, cs_p.length⟩ := by
      have hlen_Hp : (History.procSubhistory H p).length = 2 * cs_p.length + 1 := by
        rw [hHp, List.length_append, History.length_flatMap_toEvents, List.length_singleton]
      obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p H (2 * m + 1)).mpr (by omega))
      obtain ⟨i₁, hi₁⟩ := Option.isSome_iff_exists.mp
        ((History.nthProcPos_isSome_iff p H (2 * cs_p.length)).mpr (by omega))
      exact ⟨r₀, i₁, hr₀, hi₁, History.nthProcPos_strictMono (by omega) hr₀ hi₁⟩
    obtain ⟨rS, hrS_lt, hrS_eq⟩ := hbefore.2 ⟨p, m⟩ hprec_m
    rw [hS_split, History.respPos] at hrS_eq
    dsimp only at hrS_eq
    rw [History.nthProcPos_append_right A B (by omega)] at hrS_eq
    obtain ⟨posB, _, hpos_eq⟩ := Option.map_eq_some_iff.mp hrS_eq
    omega
  have hR₁_resp : History.IsRespList R₁ := fun e hm =>
    (List.mem_append.mp hm).elim (hR_resp e) fun h => by rw [List.mem_singleton.mp h]; rfl
  have hpair_seq : History.IsSequential
      (cs_p.flatMap OpCall.toEvents ++ [.inv p () op, .resp p () res]) :=
    History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs_p)
      (by rw [History.length_flatMap_toEvents]; omega) p () op res
  have hwf_HR₁ : History.WellFormed (H ++ R₁) := fun q => by
    simp only [R₁, ← List.append_assoc, History.procSubhistory_append, History.procSubhistory_cons,
      Event.proc_resp, History.procSubhistory_nil]
    rcases eq_or_ne p q with rfl | hqp
    · simpa only [↓reduceIte, hRp_nil, List.append_nil, hHp, List.append_assoc, List.cons_append,
        List.nil_append] using hpair_seq
    · simpa only [hqp, ↓reduceIte, List.append_nil, ← History.procSubhistory_append] using hwf' q
  have heqS' :
      History.Equivalent (History.complete (H ++ R₁)) (S_calls'.flatMap OpCall.toEvents) := by
    intro q
    rw [hS'_split]
    simp only [R₁, mid, History.procSubhistory_complete, History.procSubhistory_append,
      History.procSubhistory_cons, Event.proc_inv, Event.proc_resp, History.procSubhistory_nil]
    rcases eq_or_ne p q with rfl | hqp
    · simp only [↓reduceIte, hRp_nil, List.nil_append, hHp, hBp_nil, List.append_nil]
      have hcomp_L : History.complete ((cs_p.flatMap OpCall.toEvents ++ [.inv p () op]) ++
          [.resp p () res]) = cs_p.flatMap OpCall.toEvents ++ [.inv p () op, .resp p () res] := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          History.complete_eq_self_of_isSequential_even hpair_seq (by
            rw [List.length_append, History.length_flatMap_toEvents]
            simp)
      have hAp : History.procSubhistory A p = cs_p.flatMap OpCall.toEvents := by
        have h1 := heqS p
        rw [hS_split, History.procSubhistory_append, hBp_nil, List.append_nil,
          History.procSubhistory_complete, History.procSubhistory_append, hRp_nil,
          List.append_nil, hHp, History.complete_flatMap_append_inv] at h1
        exact h1.symm
      rw [hcomp_L, hAp]
    · simp only [hqp, ↓reduceIte, List.append_nil, ← History.procSubhistory_append,
        ← hS_split, ← History.procSubhistory_complete]
      exact heqS q
  have hprecS' : ∀ e₀ e₁, History.IsCompletedOp (H ++ R₁) e₀ →
      History.IsCompletedOp (H ++ R₁) e₁ →
      History.prec H e₀ e₁ → History.prec (S_calls'.flatMap OpCall.toEvents) e₀ e₁ := by
    intro e₀ e₁ _ hc₁ hpr
    obtain ⟨r₀, i₁, hr₀_H, hi₁_H, hri⟩ := hpr
    have hc₀_HR : History.IsCompletedOp (H ++ R) e₀ := by
      have hlen_H : 2 * e₀.idx + 1 < (History.procSubhistory H e₀.proc).length :=
        (History.nthProcPos_isSome_iff e₀.proc H (2 * e₀.idx + 1)).mp
          (by rw [← History.respPos, hr₀_H]; rfl)
      rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, List.length_append]
      omega
    by_cases hc₁_HR : History.IsCompletedOp (H ++ R) e₁
    · obtain ⟨rS, iS, hrS, hiS, hltS⟩ := hprecS e₀ e₁ hc₀_HR hc₁_HR ⟨r₀, i₁, hr₀_H, hi₁_H, hri⟩
      rw [hS_split] at hrS hiS
      rw [hS'_split]
      refine ⟨if rS < A.length then rS else rS + 2, if iS < A.length then iS else iS + 2,
        nthProcPos_splice hBp_nil hrS, nthProcPos_splice hBp_nil hiS, ?_⟩
      split_ifs <;> omega
    · have he₁_p : e₁.proc = p := Decidable.byContradiction fun hne => hc₁_HR <| by
        simpa only [R₁, History.isCompletedOp_iff_lt_length, History.procSubhistory_append,
          History.procSubhistory_cons, Event.proc_resp, Ne.symm hne, ↓reduceIte,
          History.procSubhistory_nil, List.append_nil] using hc₁
      have he₁_idx : e₁.idx = cs_p.length := by
        have hlen₁ := (History.isCompletedOp_iff_lt_length _ e₁).mp hc₁
        have hlen₀ : ¬ (2 * e₁.idx + 1 < (History.procSubhistory (H ++ R) e₁.proc).length) :=
          fun h => hc₁_HR ((History.isCompletedOp_iff_lt_length _ e₁).mpr h)
        rw [he₁_p, History.procSubhistory_append, hRp_nil, List.append_nil, hHp,
          List.length_append, History.length_flatMap_toEvents, List.length_singleton] at hlen₀
        simp only [R₁, he₁_p, History.procSubhistory_append, hRp_nil, List.nil_append, hHp,
          History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil,
          List.length_append, History.length_flatMap_toEvents, List.length_cons,
          List.length_nil] at hlen₁
        omega
      have he₁_eq : e₁ = ⟨p, cs_p.length⟩ := OpId.ext he₁_p he₁_idx
      obtain ⟨rS, hrS_lt, hrS_eq⟩ := hbefore.2 e₀ (he₁_eq ▸ ⟨r₀, i₁, hr₀_H, hi₁_H, hri⟩)
      rw [hS_split] at hrS_eq
      have hrS' : History.respPos (S_calls'.flatMap OpCall.toEvents) e₀ = some rS := by
        rw [hS'_split, History.respPos]
        have h1 := nthProcPos_splice (op := op) (res := res) hBp_nil hrS_eq
        simpa [mid, hAlen, hrS_lt] using h1
      have hAp_len : (History.procSubhistory A p).length = 2 * cs_p.length := by
        simpa [History.procSubhistory_append, hBp_nil] using hSp_len
      have hiS' : History.invPos (S_calls'.flatMap OpCall.toEvents) e₁ = some (2 * j) := by
        rw [hS'_split, History.invPos, he₁_p, he₁_idx, List.append_assoc,
          History.nthProcPos_append_right A (mid ++ B) (by omega), hAp_len, Nat.sub_self]
        simp [mid, History.nthProcPos, List.nthFilterPos, hAlen]
      exact ⟨rS, 2 * j, hrS', hiS', hrS_lt⟩
  refine ⟨hR₁_resp, hwf_HR₁, heqS', hprecS', fun q idx i hbi => ?_⟩
  have hlen_S' : S_calls'.length = S_calls.length + 1 := by
    simp [S_calls', List.length_take_of_le hj, List.length_drop]; omega
  refine ⟨by have := hbi.1; split_ifs <;> omega, fun e₀ hpr => ?_⟩
  obtain ⟨rS, hrS_lt, hrS_eq⟩ := hbi.2 e₀ hpr
  rw [hS_split] at hrS_eq
  rw [hS'_split]
  refine ⟨if rS < A.length then rS else rS + 2, ?_, nthProcPos_splice hBp_nil hrS_eq⟩
  rw [hAlen]
  split_ifs <;> omega

/-! ### Per-Thread History & Observation Invariant (`ScotThreadLin`, `ScotLinInv`) -/

/-- Per-thread history matching and past-observation witness for `ScotPhase`. -/
@[expose]
def ScotThreadLin {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) (R : SetHist P K) (S_calls : List (SetCall P K)) (p : P) : Prop :=
  match s.threads p with
  | .idle =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K), History.procSubhistory s.history p = cs.flatMap OpCall.toEvents
  | .insertAlloc k =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () (.insert k)]
  | .findStart op | .findAtHead op | .findAtHeadVal op _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p =
          cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp]
  | .findProtectRead op _ _ curr | .findProtectVal op _ _ curr _ | .findScotCheck op _ _ curr _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p =
          cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
        ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
          (keyLt (some op.key) (s.heap curr).keyOrNone →
            op.key ∉ execCalls ∅ (S_calls.take j))
  | .findAfterLoop op _ _ curr _ | .findRetireLoop op _ curr _ _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p =
          cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
        ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
          (match curr with
           | some c =>
             if (s.heap c).keyOrNone = some op.key then
               op.key ∈ execCalls ∅ (S_calls.take j)
             else
               op.key ∉ execCalls ∅ (S_calls.take j)
           | none => op.key ∉ execCalls ∅ (S_calls.take j))
  | .insertCAS k _ _ _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () (.insert k)]
  | .deleteMark k _ _ _ =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (SetCall P K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () (.delete k)]
  | .deleteUnlink _ _ _ =>
    History.procSubhistory R p = [.resp p () true] ∧
      ∃ (cs : List (SetCall P K)) (op : SetOp K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op]
  | .returning res =>
    History.procSubhistory R p = [.resp p () res] ∧
      ∃ (cs : List (SetCall P K)) (op : SetOp K),
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op]

/-- Every state satisfying per-thread history matching has a well-formed extension
`s.history ++ R`. -/
theorem wellFormed_of_scotThreadLin {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)}
    (hm : ∀ p, ScotThreadLin s R S_calls p) :
    History.WellFormed (s.history ++ R) := by
  intro p
  rw [History.procSubhistory_append]
  have hp := hm p
  dsimp only [ScotThreadLin] at hp
  cases hph : s.threads p with
  | idle =>
    rw [hph] at hp; obtain ⟨hR, cs, hH⟩ := hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents cs
  | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ =>
    rw [hph] at hp; obtain ⟨hR, cs, hH⟩ := hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents_append_inv cs p () _
  | findProtectRead _ _ _ _ | findProtectVal _ _ _ _ _ | findScotCheck _ _ _ _ _
  | findAfterLoop _ _ _ _ _ | findRetireLoop _ _ _ _ _ =>
    rw [hph] at hp; obtain ⟨hR, cs, hH, _⟩ := hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents_append_inv cs p () _
  | deleteUnlink _ _ _ | returning _ =>
    rw [hph] at hp; obtain ⟨hR, cs, op, hH⟩ := hp
    rw [hR, hH]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
        (by rw [History.length_flatMap_toEvents]; omega) p () op _

/-- Global forward + no-op-splicing linearizability invariant for `scotLTS`. -/
structure ScotLinInv {P K : Type u} [DecidableEq P] [LinearOrder K]
    (s : ScotState P K) : Prop where
  /-- Valid linearizability witness `(R, S_calls)` synchronized with `ScotInv s`. -/
  exists_witness :
    ∃ (spine : List ℕ) (retChains : P → List ℕ) (R : SetHist P K) (S_calls : List (SetCall P K)),
      ScotInvData s spine retChains ∧
      CallsValid (∅ : Finset K) S_calls ∧
      execCalls (∅ : Finset K) S_calls = spineKeys s.heap spine ∧
      History.IsRespList R ∧
      (∀ p, ScotThreadLin s R S_calls p) ∧
      History.Equivalent (History.complete (s.history ++ R)) (S_calls.flatMap OpCall.toEvents) ∧
      (∀ e₀ e₁, History.IsCompletedOp (s.history ++ R) e₀ →
        History.IsCompletedOp (s.history ++ R) e₁ →
        History.prec s.history e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)

/-! ### Frame Helpers for `ScotThreadLin` and `CallsBeforeInv` -/

/-- Appending a call to the end of `S_calls` preserves `CallsBeforeInv`. -/
theorem callsBeforeInv_snoc {P K : Type u} [DecidableEq P]
    {H : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {idx j : ℕ}
    (c : SetCall P K) (hbi : CallsBeforeInv H S_calls p idx j) :
    CallsBeforeInv H (S_calls ++ [c]) p idx j := by
  refine ⟨by have := hbi.1; simp only [List.length_append, List.length_singleton]; omega,
    fun e₀ hpr => ?_⟩
  obtain ⟨rS, hrS_lt, hrS_eq⟩ := hbi.2 e₀ hpr
  have hlt_S :
      2 * e₀.idx + 1 <
        (History.procSubhistory (S_calls.flatMap OpCall.toEvents) e₀.proc).length :=
    (History.nthProcPos_isSome_iff e₀.proc _ _).mp (by rw [← History.respPos, hrS_eq]; rfl)
  refine ⟨rS, hrS_lt, ?_⟩
  rw [List.flatMap_append, History.respPos, History.nthProcPos_append_left _ hlt_S]
  exact hrS_eq

/-- Appending an event of another process `ev.proc ≠ p` to `H` preserves `CallsBeforeInv`
for `p`. -/
theorem callsBeforeInv_append_event_ne {P K : Type u} [DecidableEq P]
    {H : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {cs : List (SetCall P K)} {j : ℕ}
    {op : SetOp K} {ev : Event P (fun _ : Unit => SetOp K) (fun _ : Unit => Bool)}
    (hHp : History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () op])
    (hbi : CallsBeforeInv H S_calls p cs.length j) :
    CallsBeforeInv (H ++ [ev]) S_calls p cs.length j := by
  refine ⟨hbi.1, fun e₀ ⟨r₀, i₁, hr₀, hi₁, hri⟩ => ?_⟩
  have hlt_inv : 2 * cs.length < (History.procSubhistory H p).length := by
    rw [hHp, List.length_append, History.length_flatMap_toEvents, List.length_singleton]
    omega
  have hi₁_H : History.invPos H ⟨p, cs.length⟩ = some i₁ := by
    rwa [History.invPos, History.nthProcPos_append_left [ev] hlt_inv] at hi₁
  obtain ⟨hi₁_lt, _⟩ := History.nthProcPos_lt_length hi₁_H
  exact hbi.2 e₀ ⟨r₀, i₁, History.nthProcPos_of_append_lt hr₀ (by omega), hi₁_H, hri⟩

/-- Recording the current length `S_calls.length` always satisfies `CallsBeforeInv`. -/
theorem callsBeforeInv_at_end {P K : Type u} [DecidableEq P]
    {H R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {idx : ℕ}
    (hwf' : History.WellFormed (H ++ R))
    (heqS : History.Equivalent (History.complete (H ++ R)) (S_calls.flatMap OpCall.toEvents)) :
    CallsBeforeInv H S_calls p idx S_calls.length := by
  refine ⟨le_rfl, fun e₀ ⟨r₀, _, hr₀, _, _⟩ => ?_⟩
  have hc₀_HR : History.IsCompletedOp (H ++ R) e₀ := by
    have hlen_H : 2 * e₀.idx + 1 < (History.procSubhistory H e₀.proc).length :=
      (History.nthProcPos_isSome_iff e₀.proc H _).mp (by rw [← History.respPos, hr₀]; rfl)
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append, List.length_append]
    omega
  have hc₀_S : History.IsCompletedOp (S_calls.flatMap OpCall.toEvents) e₀ :=
    (heqS.isCompletedOp_iff e₀).mp ((History.isCompletedOp_complete_iff hwf' e₀).mpr hc₀_HR)
  obtain ⟨rS, hrS⟩ := Option.isSome_iff_exists.mp hc₀_S
  have hlt := (History.nthProcPos_lt_length hrS).1
  rw [History.length_flatMap_toEvents] at hlt
  exact ⟨rS, hlt, hrS⟩

/-- Framing `ScotThreadLin` for an unstepped thread `q` when `S_calls` is unchanged. -/
theorem scotThreadLin_frame_id {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s₁ s₂ : ScotState P K} {R₁ R₂ : SetHist P K} {S_calls : List (SetCall P K)} {q : P}
    (hth : s₂.threads q = s₁.threads q)
    (hHq : History.procSubhistory s₂.history q = History.procSubhistory s₁.history q)
    (hRq : History.procSubhistory R₂ q = History.procSubhistory R₁ q)
    (hbi : ∀ idx j,
      (∃ cs : List (SetCall P K), ∃ op,
        History.procSubhistory s₁.history q = cs.flatMap OpCall.toEvents ++ [.inv q () op] ∧
        idx = cs.length) →
      CallsBeforeInv s₁.history S_calls q idx j → CallsBeforeInv s₂.history S_calls q idx j)
    (hkey : ∀ a, (s₁.heap a).IsLiveOrRetired → (s₂.heap a).keyOrNone = (s₁.heap a).keyOrNone)
    {spine : List ℕ} {retChains : P → List ℕ} (inv : ScotInvData s₁ spine retChains)
    (hlin : ScotThreadLin s₁ R₁ S_calls q) :
    ScotThreadLin s₂ R₂ S_calls q := by
  have htq := inv.thread_inv q
  dsimp only [ScotThreadLin] at hlin ⊢
  rw [hth]
  cases hph : s₁.threads q with
  | idle | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ | deleteUnlink _ _ _ | returning _ =>
    rw [hph] at hlin; simpa only [hHq, hRq] using hlin
  | findProtectRead op prev prevNext curr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectRead hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hHq.trans hH, j, hbi cs.length j ⟨cs, op.toSetOp, hH, rfl⟩ hbij, ?_⟩
    rw [hkey curr htq.2.2.1.2.1]; exact hobs
  | findProtectVal op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectVal hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hHq.trans hH, j, hbi cs.length j ⟨cs, op.toSetOp, hH, rfl⟩ hbij, ?_⟩
    rw [hkey curr htq.2.2.1.2.1]; exact hobs
  | findScotCheck op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findScotCheck hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hHq.trans hH, j, hbi cs.length j ⟨cs, op.toSetOp, hH, rfl⟩ hbij, ?_⟩
    rw [hkey curr htq.2.2.1.2.1]; exact hobs
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [hph] at hlin; rw [threadInv_of_findAfterLoop hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hHq.trans hH, j, hbi cs.length j ⟨cs, op.toSetOp, hH, rfl⟩ hbij, ?_⟩
    cases curr with
    | none => exact hobs
    | some c => dsimp only at hobs ⊢; rw [hkey c (htq.2.2.1 c rfl).1.2.1]; exact hobs
  | findRetireLoop op prev curr nextPtr walk =>
    rw [hph] at hlin; rw [threadInv_of_findRetireLoop hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hHq.trans hH, j, hbi cs.length j ⟨cs, op.toSetOp, hH, rfl⟩ hbij, ?_⟩
    cases curr with
    | none => exact hobs
    | some c => dsimp only at hobs ⊢; rw [hkey c (htq.2.2.1 c rfl).1.2.1]; exact hobs

/-- Framing `ScotThreadLin` for an unstepped thread `q` when a call `c` is appended to `S_calls`. -/
theorem scotThreadLin_frame_snoc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s₁ s₂ : ScotState P K} {R₁ R₂ : SetHist P K} {S_calls : List (SetCall P K)} {q : P}
    (c : SetCall P K)
    (hth : s₂.threads q = s₁.threads q)
    (hHist : s₂.history = s₁.history)
    (hRq : History.procSubhistory R₂ q = History.procSubhistory R₁ q)
    (hkey : ∀ a, (s₁.heap a).IsLiveOrRetired → (s₂.heap a).keyOrNone = (s₁.heap a).keyOrNone)
    {spine : List ℕ} {retChains : P → List ℕ} (inv : ScotInvData s₁ spine retChains)
    (hlin : ScotThreadLin s₁ R₁ S_calls q) :
    ScotThreadLin s₂ R₂ (S_calls ++ [c]) q := by
  have htq := inv.thread_inv q
  dsimp only [ScotThreadLin] at hlin ⊢
  rw [hth, hHist]
  cases hph : s₁.threads q with
  | idle | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ | deleteUnlink _ _ _ | returning _ =>
    rw [hph] at hlin; simpa only [hRq] using hlin
  | findProtectRead op prev prevNext curr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectRead hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, j, callsBeforeInv_snoc c hbij, ?_⟩
    rw [List.take_append_of_le_length hbij.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findProtectVal op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectVal hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, j, callsBeforeInv_snoc c hbij, ?_⟩
    rw [List.take_append_of_le_length hbij.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findScotCheck op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findScotCheck hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, j, callsBeforeInv_snoc c hbij, ?_⟩
    rw [List.take_append_of_le_length hbij.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [hph] at hlin; rw [threadInv_of_findAfterLoop hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, j, callsBeforeInv_snoc c hbij, ?_⟩
    rw [List.take_append_of_le_length hbij.1]
    cases curr with
    | none => exact hobs
    | some c' => dsimp only at hobs ⊢; rw [hkey c' (htq.2.2.1 c' rfl).1.2.1]; exact hobs
  | findRetireLoop op prev curr nextPtr walk =>
    rw [hph] at hlin; rw [threadInv_of_findRetireLoop hph] at htq
    obtain ⟨hR, cs, hH, j, hbij, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, j, callsBeforeInv_snoc c hbij, ?_⟩
    rw [List.take_append_of_le_length hbij.1]
    cases curr with
    | none => exact hobs
    | some c' => dsimp only at hobs ⊢; rw [hkey c' (htq.2.2.1 c' rfl).1.2.1]; exact hobs

/-- Framing `ScotThreadLin` for an unstepped thread `q` when a no-op call `c` is spliced into
`S_calls` at index `j`. -/
theorem scotThreadLin_frame_splice {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s₁ s₂ : ScotState P K} {R₁ R₂ : SetHist P K} {S_calls : List (SetCall P K)} {q : P}
    {j : ℕ} (c : SetCall P K)
    (hth : s₂.threads q = s₁.threads q)
    (hHist : s₂.history = s₁.history)
    (hRq : History.procSubhistory R₂ q = History.procSubhistory R₁ q)
    (hkey : ∀ a, (s₁.heap a).IsLiveOrRetired → (s₂.heap a).keyOrNone = (s₁.heap a).keyOrNone)
    (hbi_sp : ∀ idx i, CallsBeforeInv s₁.history S_calls q idx i →
      CallsBeforeInv s₁.history (S_calls.take j ++ [c] ++ S_calls.drop j) q idx
        (if j ≤ i then i + 1 else i))
    (hexec_sp : ∀ i ≤ S_calls.length,
      execCalls (∅ : Finset K) ((S_calls.take j ++ [c] ++ S_calls.drop j).take
        (if j ≤ i then i + 1 else i)) = execCalls (∅ : Finset K) (S_calls.take i))
    {spine : List ℕ} {retChains : P → List ℕ} (inv : ScotInvData s₁ spine retChains)
    (hlin : ScotThreadLin s₁ R₁ S_calls q) :
    ScotThreadLin s₂ R₂ (S_calls.take j ++ [c] ++ S_calls.drop j) q := by
  have htq := inv.thread_inv q
  dsimp only [ScotThreadLin] at hlin ⊢
  rw [hth, hHist]
  cases hph : s₁.threads q with
  | idle | insertAlloc _ | findStart _ | findAtHead _ | findAtHeadVal _ _
  | insertCAS _ _ _ _ | deleteMark _ _ _ _ | deleteUnlink _ _ _ | returning _ =>
    rw [hph] at hlin; simpa only [hRq] using hlin
  | findProtectRead op prev prevNext curr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectRead hph] at htq
    obtain ⟨hR, cs, hH, i, hbii, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i, hbi_sp cs.length i hbii, ?_⟩
    rw [hexec_sp i hbii.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findProtectVal op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findProtectVal hph] at htq
    obtain ⟨hR, cs, hH, i, hbii, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i, hbi_sp cs.length i hbii, ?_⟩
    rw [hexec_sp i hbii.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findScotCheck op prev prevNext curr ptr =>
    rw [hph] at hlin; rw [threadInv_of_findScotCheck hph] at htq
    obtain ⟨hR, cs, hH, i, hbii, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i, hbi_sp cs.length i hbii, ?_⟩
    rw [hexec_sp i hbii.1, hkey curr htq.2.2.1.2.1]; exact hobs
  | findAfterLoop op prev prevNext curr nextPtr =>
    rw [hph] at hlin; rw [threadInv_of_findAfterLoop hph] at htq
    obtain ⟨hR, cs, hH, i, hbii, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i, hbi_sp cs.length i hbii, ?_⟩
    rw [hexec_sp i hbii.1]
    cases curr with
    | none => exact hobs
    | some c' => dsimp only at hobs ⊢; rw [hkey c' (htq.2.2.1 c' rfl).1.2.1]; exact hobs
  | findRetireLoop op prev curr nextPtr walk =>
    rw [hph] at hlin; rw [threadInv_of_findRetireLoop hph] at htq
    obtain ⟨hR, cs, hH, i, hbii, hobs⟩ := hlin
    refine ⟨hRq.trans hR, cs, hH, if j ≤ i then i + 1 else i, hbi_sp cs.length i hbii, ?_⟩
    rw [hexec_sp i hbii.1]
    cases curr with
    | none => exact hobs
    | some c' => dsimp only at hobs ⊢; rw [hkey c' (htq.2.2.1 c' rfl).1.2.1]; exact hobs

/-! ### Semantic Characterization Lemmas for `ScotThreadLin` -/

section ScotThreadLinAPI

theorem scotThreadLin_of_idle {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P}
    (h : s.threads p = .idle) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p = cs.flatMap OpCall.toEvents := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_insertAlloc {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {k : K}
    (h : s.threads p = .insertAlloc k) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () (.insert k)] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findStart {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    (h : s.threads p = .findStart op) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findAtHead {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    (h : s.threads p = .findAtHead op) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findAtHeadVal {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {ptr : MarkedPtr} (h : s.threads p = .findAtHeadVal op ptr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findProtectRead {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} (h : s.threads p = .findProtectRead op prev prevNext curr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
          ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
            (keyLt (some op.key) (s.heap curr).keyOrNone →
              op.key ∉ execCalls ∅ (S_calls.take j)) := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findProtectVal {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findProtectVal op prev prevNext curr ptr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
          ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
            (keyLt (some op.key) (s.heap curr).keyOrNone →
              op.key ∉ execCalls ∅ (S_calls.take j)) := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findScotCheck {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {prev prevNext curr : ℕ} {ptr : MarkedPtr}
    (h : s.threads p = .findScotCheck op prev prevNext curr ptr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
          ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
            (keyLt (some op.key) (s.heap curr).keyOrNone →
              op.key ∉ execCalls ∅ (S_calls.take j)) := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_findAfterLoop {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {prev : ℕ} {prevNext curr : Option ℕ} {nextPtr : MarkedPtr}
    (h : s.threads p = .findAfterLoop op prev prevNext curr nextPtr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
          ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
            (match (generalizing := false) curr with
             | some c =>
               if (s.heap c).keyOrNone = some op.key then
                 op.key ∈ execCalls ∅ (S_calls.take j)
               else
                 op.key ∉ execCalls ∅ (S_calls.take j)
             | none => op.key ∉ execCalls ∅ (S_calls.take j)) := by
  cases curr <;> simp [ScotThreadLin, h]

theorem scotThreadLin_of_findRetireLoop {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {op : OpKind K}
    {prev : ℕ} {curr : Option ℕ} {nextPtr : MarkedPtr} {walk : ℕ}
    (h : s.threads p = .findRetireLoop op prev curr nextPtr walk) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () op.toSetOp] ∧
          ∃ j, CallsBeforeInv s.history S_calls p cs.length j ∧
            (match (generalizing := false) curr with
             | some c =>
               if (s.heap c).keyOrNone = some op.key then
                 op.key ∈ execCalls ∅ (S_calls.take j)
               else
                 op.key ∉ execCalls ∅ (S_calls.take j)
             | none => op.key ∉ execCalls ∅ (S_calls.take j)) := by
  cases curr <;> simp [ScotThreadLin, h]

theorem scotThreadLin_of_insertCAS {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {k : K}
    {newNode prev : ℕ} {curr : Option ℕ} (h : s.threads p = .insertCAS k newNode prev curr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () (.insert k)] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_deleteMark {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {k : K}
    {prev curr : ℕ} {nextPtr : MarkedPtr} (h : s.threads p = .deleteMark k prev curr nextPtr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [] ∧
        ∃ cs : List (SetCall P K),
          History.procSubhistory s.history p =
            cs.flatMap OpCall.toEvents ++ [.inv p () (.delete k)] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_deleteUnlink {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P}
    {prev curr : ℕ} {nextAddr : Option ℕ} (h : s.threads p = .deleteUnlink prev curr nextAddr) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [.resp p () true] ∧
        ∃ (cs : List (SetCall P K)) (op : SetOp K),
          History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op] := by
  simp [ScotThreadLin, h]

theorem scotThreadLin_of_returning {P K : Type u} [DecidableEq P] [LinearOrder K]
    {s : ScotState P K} {R : SetHist P K} {S_calls : List (SetCall P K)} {p : P} {res : Bool}
    (h : s.threads p = .returning res) :
    ScotThreadLin s R S_calls p ↔
      History.procSubhistory R p = [.resp p () res] ∧
        ∃ (cs : List (SetCall P K)) (op : SetOp K),
          History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op] := by
  simp [ScotThreadLin, h]

end ScotThreadLinAPI

end Papers.arxiv_2504_06254
