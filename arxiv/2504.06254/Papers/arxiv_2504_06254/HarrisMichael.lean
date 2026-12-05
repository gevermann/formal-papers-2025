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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2504_06254.ScotHarrisDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Harris-Michael Linked List with Three Hazard Pointers

Formalizes Michael's modification of Harris' lock-free linked list (`arXiv:2504.06254`, §2.4,
`main.tex:197-201`; §4.2, `main.tex:334`), together with shared 3-hazard-pointer and live-spine
infrastructure reused by the comparative counterexamples in `UnsafeCounterexamples.lean`.

Whenever a traversal encounters a logically deleted (marked) node `curr`, Michael's algorithm
immediately attempts a single-node physical unlink `CAS(prev.next, unmarked (some curr), unmarked
nxtOpt)` rather than traversing past `curr` into a chain of marked nodes. Because every node
accessed during traversal is validated via an unmarked edge from `prev`, only 3 hazard pointers
per thread (`Hp0`–`Hp2`) are required (`main.tex:334`), guaranteeing full memory safety and a
`3 * |P|` bound on pinned retired nodes.

## Main definitions

* `Papers.arxiv_2504_06254.ThreeHpIdx`, `hmHp0`, `hmHp1`, `hmHp2`, `setHp3`, `clearHp3`:
  three-slot hazard pointer table operations.
* `Papers.arxiv_2504_06254.emptyListHeap`, `Papers.arxiv_2504_06254.LiveSpine`,
  `Papers.arxiv_2504_06254.MarkedChain`, `Papers.arxiv_2504_06254.retireChainHeap`:
  live-spine and marked-chain invariants shared across 3-HP linked-list variants.
* `Papers.arxiv_2504_06254.HmPhase`, `Papers.arxiv_2504_06254.HmState`,
  `Papers.arxiv_2504_06254.hmInit`, `Papers.arxiv_2504_06254.HmLabel`,
  `Papers.arxiv_2504_06254.hmStep`, `Papers.arxiv_2504_06254.harrisMichaelLTS`,
  `Papers.arxiv_2504_06254.HmDerefAddrs`: fine-grained concurrent operational semantics of the
  Harris-Michael linked list under adversarial SMR reclamation and ABA recycling.

## Main results

* `Papers.arxiv_2504_06254.harrisMichael_memory_safe`: every heap dereference in every reachable
  state of `harrisMichaelLTS` targets a `.live` or `.retired` slot (`HeapSlot.IsLiveOrRetired`),
  never `.freed` or `.unallocated`.
* `Papers.arxiv_2504_06254.harrisMichael_bounded_limbo`: at most `3 * Fintype.card P` retired
  nodes can be pinned from reclamation by hazard pointers at any time.
* `Papers.arxiv_2504_06254.harrisMichael_nonvacuity`: unconditional concrete 2-thread witness
  exercising insertion, logical marking, immediate single-node unlink + retirement, and SMR
  reclamation.
-/

public section

namespace Papers.arxiv_2504_06254

open Cslib

universe u

/-! ### Shared 3-Hazard-Pointer Indexing and Spine Infrastructure -/

/-- The three hazard pointer indices used by Michael's list, naive HP on Harris' list, and the
ablated SCOT variant without `Hp3` (`main.tex:334-335`). -/
abbrev ThreeHpIdx := Fin 3

/-- `Hp0 = 0`: protects `next`. -/
@[expose]
def hmHp0 : ThreeHpIdx := ⟨0, by omega⟩

/-- `Hp1 = 1`: protects `curr`. -/
@[expose]
def hmHp1 : ThreeHpIdx := ⟨1, by omega⟩

/-- `Hp2 = 2`: protects `prev`. -/
@[expose]
def hmHp2 : ThreeHpIdx := ⟨2, by omega⟩

theorem hmHp0_eq_zero : hmHp0 = 0 := rfl
theorem hmHp1_eq_one : hmHp1 = 1 := rfl
theorem hmHp2_eq_two : hmHp2 = 2 := rfl

@[simp] theorem hmHp0_ne_hmHp1 : hmHp0 ≠ hmHp1 := by decide
@[simp] theorem hmHp1_ne_hmHp0 : hmHp1 ≠ hmHp0 := by decide
@[simp] theorem hmHp0_ne_hmHp2 : hmHp0 ≠ hmHp2 := by decide
@[simp] theorem hmHp2_ne_hmHp0 : hmHp2 ≠ hmHp0 := by decide
@[simp] theorem hmHp1_ne_hmHp2 : hmHp1 ≠ hmHp2 := by decide
@[simp] theorem hmHp2_ne_hmHp1 : hmHp2 ≠ hmHp1 := by decide

/-- Update a single slot in a 3-HP table. -/
@[expose]
def setHp3 {P : Type u} [DecidableEq P] (hp : HpTable P 3) (p : P) (i : ThreeHpIdx)
    (a : Option ℕ) : HpTable P 3 :=
  Function.update hp p (Function.update (hp p) i a)

/-- Clear all three HP slots of thread `p`. -/
@[expose]
def clearHp3 {P : Type u} [DecidableEq P] (hp : HpTable P 3) (p : P) : HpTable P 3 :=
  Function.update hp p (fun _ => none)

/-- Updating slot `i` of thread `p` sets that slot to `a`. -/
@[simp] theorem setHp3_self_same {P : Type u} [DecidableEq P] (hp : HpTable P 3) (p : P)
    (i : ThreeHpIdx) (a : Option ℕ) :
    setHp3 hp p i a p i = a := by
  simp [setHp3]

/-- Updating slot `i` of thread `p` leaves distinct slot `j ≠ i` unchanged. -/
@[simp] theorem setHp3_ne_idx {P : Type u} [DecidableEq P] (hp : HpTable P 3) (p : P)
    {i j : ThreeHpIdx} (hij : j ≠ i) (a : Option ℕ) :
    setHp3 hp p i a p j = hp p j := by
  simp [setHp3, hij]

/-- Updating thread `p`'s 3-HP table leaves distinct thread `q ≠ p` unchanged. -/
@[simp] theorem setHp3_ne {P : Type u} [DecidableEq P] (hp : HpTable P 3) {p q : P}
    (h : q ≠ p) (i : ThreeHpIdx) (a : Option ℕ) :
    setHp3 hp p i a q = hp q := by
  simp [setHp3, h]

/-- Clearing thread `p`'s 3-HP slots yields `none` at every slot `i`. -/
@[simp] theorem clearHp3_self {P : Type u} [DecidableEq P] (hp : HpTable P 3) (p : P)
    (i : ThreeHpIdx) :
    clearHp3 hp p p i = none := by
  simp [clearHp3]

/-- Clearing thread `p`'s 3-HP slots leaves distinct thread `q ≠ p` unchanged. -/
@[simp] theorem clearHp3_ne {P : Type u} [DecidableEq P] (hp : HpTable P 3) {p q : P}
    (h : q ≠ p) :
    clearHp3 hp p q = hp q := by
  simp [clearHp3, h]

/-- Shared initial SMR heap containing only the live sentinel `Head` at `headAddr = 0`. -/
@[expose]
def emptyListHeap (K : Type u) : ℕ → HeapSlot K := fun a =>
  if a = headAddr then
    { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 }
  else
    { status := .unallocated, ver := 0 }

@[simp] theorem emptyListHeap_head (K : Type u) :
    emptyListHeap K headAddr = { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 } := by
  simp [emptyListHeap]

@[simp] theorem emptyListHeap_of_ne (K : Type u) {a : ℕ} (h : a ≠ headAddr) :
    emptyListHeap K a = { status := .unallocated, ver := 0 } := by
  simp [emptyListHeap, h]

/-- Move a `.live` heap slot into `.retired` while preserving its stored node and generation. -/
@[expose]
def retireSlot {K : Type u} (slot : HeapSlot K) : HeapSlot K :=
  match slot.status with
  | .live nd => { slot with status := .retired nd }
  | _ => slot

@[simp] theorem retireSlot_live {K : Type u} (nd : ListNode K) (v : ℕ) :
    retireSlot { status := .live nd, ver := v } = { status := .retired nd, ver := v } := rfl

@[simp] theorem retireSlot_retired {K : Type u} (nd : ListNode K) (v : ℕ) :
    retireSlot { status := .retired nd, ver := v } = { status := .retired nd, ver := v } := rfl

@[simp] theorem retireSlot_unallocated {K : Type u} (v : ℕ) :
    retireSlot (K := K) { status := .unallocated, ver := v } =
      { status := .unallocated, ver := v } := rfl

@[simp] theorem retireSlot_freed {K : Type u} (v : ℕ) :
    retireSlot (K := K) { status := .freed, ver := v } = { status := .freed, ver := v } := rfl

theorem retireSlot_status_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) : (retireSlot slot).status = .retired nd := by
  simp [retireSlot, h]

/-- Update the `next` pointer of a `.live` heap slot, leaving non-live slots unchanged. -/
@[expose]
def setLiveNext {K : Type u} (slot : HeapSlot K) (p : MarkedPtr) : HeapSlot K :=
  match slot.status with
  | .live nd => { slot with status := .live { nd with next := p } }
  | _ => slot

@[simp] theorem setLiveNext_live {K : Type u} (nd : ListNode K) (v : ℕ) (p : MarkedPtr) :
    setLiveNext { status := .live nd, ver := v } p =
      { status := .live { nd with next := p }, ver := v } := rfl

theorem setLiveNext_status_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) (p : MarkedPtr) :
    (setLiveNext slot p).status = .live { nd with next := p } := by
  simp [setLiveNext, h]

theorem setLiveNext_nextOrNull_of_live {K : Type u} {slot : HeapSlot K} {nd : ListNode K}
    (h : slot.status = .live nd) (p : MarkedPtr) :
    (setLiveNext slot p).nextOrNull = p :=
  HeapSlot.nextOrNull_of_live (setLiveNext_status_of_live h p)

/-- Update `heap` by retiring every address in `chain` (leaving `node` and `ver` unchanged). -/
@[expose]
def retireChainHeap {K : Type u} (heap : ℕ → HeapSlot K) (chain : List ℕ) : ℕ → HeapSlot K :=
  fun a => if a ∈ chain then retireSlot (heap a) else heap a

theorem retireChainHeap_of_mem {K : Type u} {heap : ℕ → HeapSlot K} {chain : List ℕ} {a : ℕ}
    (h : a ∈ chain) : retireChainHeap heap chain a = retireSlot (heap a) := by
  simp [retireChainHeap, h]

theorem retireChainHeap_of_not_mem {K : Type u} {heap : ℕ → HeapSlot K} {chain : List ℕ} {a : ℕ}
    (h : a ∉ chain) : retireChainHeap heap chain a = heap a := by
  simp [retireChainHeap, h]

/-- A live heap spine: a duplicate-free chain starting at `headAddr` whose vertices are exactly
the `.live` slots of `heap`, linked by `.nextOrNull.addr` and terminated by `none`. -/
structure LiveSpine {K : Type u} (heap : ℕ → HeapSlot K) (spine : List ℕ) : Prop where
  /-- The spine begins at sentinel `headAddr`. -/
  head_eq : spine.head? = some headAddr
  /-- All nodes on the spine have distinct addresses. -/
  nodup : spine.Nodup
  /-- The live slots of `heap` are exactly the spine vertices. -/
  live_iff : ∀ a, (heap a).IsLive ↔ a ∈ spine
  /-- Consecutive spine vertices are linked by `nextOrNull.addr`. -/
  step : ∀ i (hi : i + 1 < spine.length),
    (heap spine[i]).nextOrNull.addr = some spine[i + 1]
  /-- The final spine vertex points to `none`. -/
  tail_none : ∀ last, spine.getLast? = some last → (heap last).nextOrNull.addr = none

private theorem getElem_eq_of_idx_eq {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i] = l[j] := by
  subst h; rfl

/-- Every live node's non-null `nextOrNull.addr` targets another live node. -/
theorem LiveSpine.next_live {K : Type u} {heap : ℕ → HeapSlot K} {spine : List ℕ}
    (hs : LiveSpine heap spine) {a b : ℕ}
    (ha : (heap a).IsLive) (hnext : (heap a).nextOrNull.addr = some b) :
    (heap b).IsLive := by
  have hmem : a ∈ spine := (hs.live_iff a).mp ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  by_cases hlast : i + 1 < spine.length
  · have hstep := hs.step i hlast
    rw [hstep] at hnext
    injection hnext with hb
    rw [← hb]
    exact (hs.live_iff _).mpr (List.getElem_mem hlast)
  · have hi_last : i = spine.length - 1 := by omega
    have hne : spine ≠ [] := by intro h; simp [h] at hi
    have hgetLast : spine.getLast? = some spine[i] := by
      rw [List.getLast?_eq_getLast_of_ne_nil hne, List.getLast_eq_getElem]
      congr 1; exact getElem_eq_of_idx_eq spine _ _ hi_last.symm
    have hnone := hs.tail_none _ hgetLast
    rw [hnone] at hnext
    cases hnext

/-- A non-empty contiguous chain of marked live nodes `chain` connecting `first` to `destOpt`. -/
inductive MarkedChain {K : Type u} (heap : ℕ → HeapSlot K) :
    ℕ → List ℕ → Option ℕ → Prop where
  /-- Single marked live node `x` whose next pointer is `mkMarked dest`. -/
  | single (x : ℕ) (dest : Option ℕ) (nd : ListNode K)
      (hlive : (heap x).status = .live nd)
      (hnext : nd.next = MarkedPtr.mkMarked dest) :
      MarkedChain heap x [x] dest
  /-- Marked live node `x` followed by a further marked chain from `y` to `dest`. -/
  | cons (x y : ℕ) (xs : List ℕ) (dest : Option ℕ) (nd : ListNode K)
      (hlive : (heap x).status = .live nd)
      (hnext : nd.next = MarkedPtr.mkMarked (some y))
      (hrest : MarkedChain heap y xs dest) :
      MarkedChain heap x (x :: xs) dest

/-- When sentinel `headAddr` is unmarked, it cannot appear in any `MarkedChain`. -/
theorem MarkedChain.head_ne_mem {K : Type u} {heap : ℕ → HeapSlot K}
    (hhead : (heap headAddr).nextOrNull.marked = false)
    {x : ℕ} {chain : List ℕ} {dest : Option ℕ}
    (hc : MarkedChain heap x chain dest) : headAddr ∉ chain := by
  induction hc with
  | single x dest nd hlive hnext =>
    simp only [List.mem_singleton]
    rintro rfl
    rw [HeapSlot.nextOrNull_of_live hlive, hnext] at hhead; simp at hhead
  | cons x y xs dest nd hlive hnext _ ih =>
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ih⟩
    rintro rfl
    rw [HeapSlot.nextOrNull_of_live hlive, hnext] at hhead; simp at hhead

/-- Every node in a `MarkedChain` is live with a marked `next` pointer. -/
theorem MarkedChain.all_marked {K : Type u} {heap : ℕ → HeapSlot K}
    {x : ℕ} {chain : List ℕ} {dest : Option ℕ}
    (hc : MarkedChain heap x chain dest) :
    ∀ a ∈ chain, ∃ nd, (heap a).status = .live nd ∧ nd.next.marked = true := by
  induction hc with
  | single x dest nd hlive hnext =>
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨nd, hlive, by rw [hnext]; rfl⟩
  | cons x y xs dest nd hlive hnext _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨nd, hlive, by rw [hnext]; rfl⟩
    · exact ih a hmem

/-- A slot with `nextOrNull = MarkedPtr.unmarked (some b)` must be `.live` whenever every
`.retired` slot has a marked `next` pointer. -/
theorem status_live_of_unmarked_some {K : Type u} {heap : ℕ → HeapSlot K}
    (hret : ∀ a nd, (heap a).status = .retired nd → nd.next.marked = true)
    {a b : ℕ} (hnext : (heap a).nextOrNull = MarkedPtr.unmarked (some b)) :
    (heap a).IsLive := by
  cases hst : (heap a).status with
  | live nd => exact ⟨nd, hst⟩
  | unallocated =>
    rw [HeapSlot.nextOrNull_of_unallocated hst, MarkedPtr.null_eq_unmarked] at hnext
    simp at hnext
  | retired nd =>
    have hm := hret a nd hst
    rw [HeapSlot.nextOrNull_of_retired hst] at hnext
    rw [hnext] at hm
    simp at hm
  | freed =>
    rw [HeapSlot.nextOrNull_of_freed hst, MarkedPtr.null_eq_unmarked] at hnext
    simp at hnext

/-- Every live slot is live-or-retired. -/
theorem HeapSlot.IsLive.toLiveOrRetired {K : Type u} {slot : HeapSlot K}
    (h : slot.IsLive) : slot.IsLiveOrRetired :=
  let ⟨nd, hnd⟩ := h
  ⟨nd, Or.inl hnd⟩

/-- Retiring a live-or-retired slot keeps it live-or-retired. -/
theorem retireSlot_isLiveOrRetired {K : Type u} {slot : HeapSlot K}
    (h : slot.IsLiveOrRetired) : (retireSlot slot).IsLiveOrRetired := by
  rcases h with ⟨nd, hl | hr⟩
  · exact ⟨nd, Or.inr (by simp [retireSlot, hl])⟩
  · exact ⟨nd, Or.inr (by simp [retireSlot, hr])⟩

/-- Inserting a non-live node `addr` immediately after live `prev` preserves `LiveSpine`. -/
theorem liveSpine_insertAfter {K : Type u} {heap : ℕ → HeapSlot K} {sp : List ℕ}
    (hs : LiveSpine heap sp) {prev addr : ℕ} {k : K} {nxt : Option ℕ} {ndp : ListNode K}
    (hprev_live : (heap prev).status = .live ndp)
    (hprev_next : ndp.next = MarkedPtr.unmarked nxt)
    (haddr_nlive : ¬ (heap addr).IsLive) :
    let heap' : ℕ → HeapSlot K := fun a =>
      if a = addr then
        { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (heap addr).ver + 1 }
      else if a = prev then
        setLiveNext (heap prev) (MarkedPtr.unmarked (some addr))
      else heap a
    ∃ sp', LiveSpine heap' sp' := by
  intro heap'
  have hprev_isLive : (heap prev).IsLive := ⟨ndp, hprev_live⟩
  have hprev_mem : prev ∈ sp := (hs.live_iff prev).mp hprev_isLive
  have haddr_notmem : addr ∉ sp := fun h => haddr_nlive ((hs.live_iff addr).mpr h)
  obtain ⟨idx, hidx, hsp_idx⟩ := List.mem_iff_getElem.mp hprev_mem
  let sp' := sp.take (idx + 1) ++ [addr] ++ sp.drop (idx + 1)
  have hne_prev_addr : prev ≠ addr := fun h => haddr_nlive (h ▸ hprev_isLive)
  have htake_len : (sp.take (idx + 1)).length = idx + 1 := by rw [List.length_take]; omega
  have hlen' : sp'.length = sp.length + 1 := by
    simp only [sp', List.length_append, List.length_singleton, List.length_take, List.length_drop]
    omega
  have hget_lt : ∀ j (hj : j ≤ idx), sp'[j]'(by omega) = sp[j]'(by omega) := by
    intro j hj
    have hj1 : j < (sp.take (idx + 1) ++ [addr]).length := by simp [htake_len]; omega
    simp only [sp', List.getElem_append_left hj1]
    have hj2 : j < (sp.take (idx + 1)).length := by omega
    rw [List.getElem_append_left hj2, List.getElem_take]
  have hget_eq : sp'[idx + 1]'(by omega) = addr := by
    have hj1 : idx + 1 < (sp.take (idx + 1) ++ [addr]).length := by simp [htake_len]
    simp only [sp', List.getElem_append_left hj1]
    rw [List.getElem_append_right (by omega)]
    simp [htake_len]
  have hget_gt : ∀ j (hj : idx + 1 < j) (hjb : j < sp'.length),
      sp'[j]'hjb = sp[j - 1]'(by omega) := by
    intro j hj hjb
    have hj1 : (sp.take (idx + 1) ++ [addr]).length ≤ j := by simp [htake_len]; omega
    simp only [sp', List.getElem_append_right hj1, List.getElem_drop]
    congr 1; simp [htake_len]; omega
  refine ⟨sp', ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < sp'.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, hget_lt 0 (Nat.zero_le idx)]
    have hsp0 : 0 < sp.length := by omega
    have hh := hs.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsp0] at hh
    exact hh
  · have hsplit : sp = sp.take (idx + 1) ++ sp.drop (idx + 1) := (List.take_append_drop _ _).symm
    have hnd := hs.nodup
    rw [hsplit, List.nodup_append] at hnd
    rcases hnd with ⟨hnd1, hnd2, hdisj⟩
    have haddr_t : addr ∉ sp.take (idx + 1) := fun h => haddr_notmem (List.mem_of_mem_take h)
    have haddr_d : addr ∉ sp.drop (idx + 1) := fun h => haddr_notmem (List.mem_of_mem_drop h)
    simp only [sp', List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons,
      List.mem_cons]
    refine ⟨hnd1, ⟨haddr_d, hnd2⟩, fun a ha b hb => ?_⟩
    rcases hb with rfl | hb
    · exact fun heq => haddr_t (heq ▸ ha)
    · exact hdisj a ha b hb
  · intro a
    simp only [heap']
    split_ifs with ha_addr ha_prev
    · subst ha_addr; simp [HeapSlot.isLive_iff, sp']
    · subst ha_prev
      refine (iff_true_intro ?_).trans ?_
      · exact ⟨{ ndp with next := MarkedPtr.unmarked (some addr) },
          by simp [setLiveNext, hprev_live]⟩
      · simp only [true_iff, sp', List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        left; left
        rw [List.mem_iff_getElem]
        exact ⟨idx, by omega, by rw [List.getElem_take]; exact hsp_idx⟩
    · rw [hs.live_iff a]
      have hsplit : a ∈ sp ↔ a ∈ sp.take (idx + 1) ∨ a ∈ sp.drop (idx + 1) := by
        rw [← List.mem_append, List.take_append_drop]
      simp [sp', hsplit, ha_addr]
  · intro i hi
    by_cases hlt : i < idx
    · rw [hget_lt i (by omega), hget_lt (i + 1) (by omega)]
      have hne1 : sp[i] ≠ addr := fun h => haddr_notmem (h ▸ List.getElem_mem _)
      have hne2 : sp[i] ≠ prev := by
        intro h
        have heq : i = idx :=
          (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
        omega
      simp only [heap', hne1, hne2, ↓reduceIte]
      exact hs.step i (by omega)
    · by_cases heq : i = idx
      · subst heq
        rw [hget_lt i (le_refl i), hget_eq, hsp_idx]
        simp [heap', hne_prev_addr, setLiveNext_nextOrNull_of_live hprev_live]
      · by_cases heq2 : i = idx + 1
        · subst heq2
          rw [hget_eq, hget_gt (idx + 2) (by omega) hi]
          have hstep := hs.step idx (by omega)
          rw [hsp_idx, HeapSlot.nextOrNull_of_live hprev_live, hprev_next] at hstep
          simp only [MarkedPtr.unmarked_addr] at hstep
          simp only [heap', ↓reduceIte, HeapSlot.nextOrNull_live, MarkedPtr.unmarked_addr]
          exact hstep
        · have hgt : idx + 1 < i := by omega
          rw [hget_gt i hgt (by omega), hget_gt (i + 1) (by omega) hi]
          have hne1 : sp[i - 1]'(by omega) ≠ addr :=
            fun h => haddr_notmem (h ▸ List.getElem_mem _)
          have hne2 : sp[i - 1]'(by omega) ≠ prev := by
            intro h
            have heqi : i - 1 = idx :=
              (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
            omega
          simp only [heap', hne1, hne2, ↓reduceIte]
          have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
          simpa only [hsub] using hs.step (i - 1) (by omega)
  · intro last hlast
    have hne' : sp' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    rw [List.getLast?_eq_getLast_of_ne_nil hne', List.getLast_eq_getElem] at hlast
    injection hlast with hlast_eq
    by_cases htail : idx + 1 = sp.length
    · have hlen_eq : sp'.length - 1 = idx + 1 := by omega
      have hlast_addr : addr = last := by
        rw [← hlast_eq, ← hget_eq]; exact getElem_eq_of_idx_eq sp' _ _ hlen_eq.symm
      rw [← hlast_addr]
      simp only [heap', ↓reduceIte, HeapSlot.nextOrNull_live, MarkedPtr.unmarked_addr]
      have hsp_ne : sp ≠ [] := by intro h; rw [h] at hidx; simp at hidx
      have hlast_sp : sp.getLast? = some prev := by
        rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
        congr 1; exact (getElem_eq_of_idx_eq sp _ _ (by omega)).trans hsp_idx
      have hnone := hs.tail_none prev hlast_sp
      rwa [HeapSlot.nextOrNull_of_live hprev_live, hprev_next, MarkedPtr.unmarked_addr] at hnone
    · have hgt : idx + 1 < sp'.length - 1 := by omega
      rw [hget_gt (sp'.length - 1) hgt (by omega)] at hlast_eq
      rw [← hlast_eq]
      have hne1 : sp[sp'.length - 1 - 1]'(by omega) ≠ addr :=
        fun h => haddr_notmem (h ▸ List.getElem_mem _)
      have hne2 : sp[sp'.length - 1 - 1]'(by omega) ≠ prev := by
        intro h
        have heqi : sp'.length - 1 - 1 = idx :=
          (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
        omega
      simp only [heap', hne1, hne2, ↓reduceIte]
      have hsp_ne : sp ≠ [] := by intro h; rw [h] at hidx; simp at hidx
      have hlast_sp : sp.getLast? = some (sp[sp'.length - 1 - 1]'(by omega)) := by
        rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
        congr 1; exact getElem_eq_of_idx_eq sp _ _ (by omega)
      exact hs.tail_none _ hlast_sp

/-- Excising a `MarkedChain` starting immediately after live `prev` preserves `LiveSpine`. -/
theorem liveSpine_unlinkChain {K : Type u} {heap : ℕ → HeapSlot K} {sp : List ℕ}
    (hs : LiveSpine heap sp) {prev first : ℕ} {rest : List ℕ} {destOpt : Option ℕ}
    {ndp : ListNode K}
    (hprev_live : (heap prev).status = .live ndp)
    (hprev_next : ndp.next = MarkedPtr.unmarked (some first))
    (hchain : MarkedChain heap first (first :: rest) destOpt) :
    let heap' : ℕ → HeapSlot K := fun a =>
      if a = prev then setLiveNext (heap prev) (MarkedPtr.unmarked destOpt)
      else retireChainHeap heap (first :: rest) a
    ∃ sp', LiveSpine heap' sp' := by
  intro heap'
  have hchain_slice : ∀ x xs d (hc : MarkedChain heap x xs d) (k : ℕ)
      (hk : k < sp.length) (hx : sp[k] = x),
      ∃ hlen : k + xs.length ≤ sp.length,
        (∀ m (hm : m < xs.length), sp[k + m]'(by omega) = xs[m]) ∧
        ((∃ hlt : k + xs.length < sp.length, d = some (sp[k + xs.length]'hlt)) ∨
         (k + xs.length = sp.length ∧ d = none)) := by
    intro x xs d hc
    induction hc with
    | single x d nd hlive hnext =>
      intro k hk hx
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro m hm
        have hm0 : m = 0 := by simp at hm; omega
        subst hm0; simpa using hx
      · by_cases hlt : k + 1 < sp.length
        · left
          refine ⟨by simpa using hlt, ?_⟩
          have hst := hs.step k hlt
          rw [hx, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.mkMarked_addr] at hst
          exact hst
        · right
          refine ⟨by simp; omega, ?_⟩
          have hsp_ne : sp ≠ [] := by intro h; rw [h] at hk; simp at hk
          have hgl : sp.getLast? = some x := by
            rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
            congr 1; exact (getElem_eq_of_idx_eq sp _ _ (by omega)).trans hx
          have hnone := hs.tail_none x hgl
          rwa [HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.mkMarked_addr] at hnone
    | cons x y xs d nd hlive hnext hrest ih =>
      intro k hk hx
      have hlt : k + 1 < sp.length := by
        by_contra hge
        have hsp_ne : sp ≠ [] := by intro h; rw [h] at hk; simp at hk
        have hgl : sp.getLast? = some x := by
          rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
          congr 1; exact (getElem_eq_of_idx_eq sp _ _ (by omega)).trans hx
        have hnone := hs.tail_none x hgl
        rw [HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.mkMarked_addr] at hnone
        cases hnone
      have hy : sp[k + 1] = y := by
        have hst := hs.step k hlt
        rw [hx, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.mkMarked_addr] at hst
        injection hst with heq
        exact heq.symm
      obtain ⟨hlen_r, hget_r, hdest_r⟩ := ih (k + 1) hlt hy
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro m hm
        cases m with
        | zero => simpa using hx
        | succ m' =>
          have hidx_eq : k + (m' + 1) = (k + 1) + m' := by omega
          simpa only [hidx_eq, List.getElem_cons_succ] using hget_r m' (by simp at hm; omega)
      · rcases hdest_r with ⟨hlt', hd⟩ | ⟨heq', hd⟩
        · left
          refine ⟨by simp; omega, ?_⟩
          have hidx_eq : k + (x :: xs).length = (k + 1) + xs.length := by simp; omega
          simpa only [hidx_eq] using hd
        · right
          exact ⟨by simp; omega, hd⟩
  have hprev_mem : prev ∈ sp := (hs.live_iff prev).mp ⟨ndp, hprev_live⟩
  obtain ⟨idx, hidx, hsp_idx⟩ := List.mem_iff_getElem.mp hprev_mem
  have hidx1 : idx + 1 < sp.length := by
    by_contra hge
    have hsp_ne : sp ≠ [] := by intro h; rw [h] at hidx; simp at hidx
    have hgl : sp.getLast? = some prev := by
      rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
      congr 1; convert hsp_idx using 2; omega
    have hnone := hs.tail_none prev hgl
    rw [HeapSlot.nextOrNull_of_live hprev_live, hprev_next, MarkedPtr.unmarked_addr] at hnone
    cases hnone
  have hsp_first : sp[idx + 1] = first := by
    have hst := hs.step idx hidx1
    rw [hsp_idx, HeapSlot.nextOrNull_of_live hprev_live, hprev_next,
      MarkedPtr.unmarked_addr] at hst
    injection hst with heq
    exact heq.symm
  let chain := first :: rest
  obtain ⟨hlen_c, hget_c, hdest_c⟩ :=
    hchain_slice first chain destOpt hchain (idx + 1) hidx1 hsp_first
  let cLen := chain.length
  let sp' := sp.take (idx + 1) ++ sp.drop (idx + 1 + cLen)
  have htake_len : (sp.take (idx + 1)).length = idx + 1 := by rw [List.length_take]; omega
  have hlen' : sp'.length = sp.length - cLen := by
    simp only [sp', List.length_append, List.length_take, List.length_drop]; omega
  have hget_le : ∀ j (hj : j ≤ idx), sp'[j]'(by omega) = sp[j]'(by omega) := by
    intro j hj
    have hj1 : j < (sp.take (idx + 1)).length := by omega
    simp only [sp', List.getElem_append_left hj1, List.getElem_take]
  have hget_gt : ∀ j (hj : idx < j) (hjb : j < sp'.length),
      sp'[j]'hjb = sp[j + cLen]'(by omega) := by
    intro j hj hjb
    have hj1 : (sp.take (idx + 1)).length ≤ j := by omega
    simp only [sp', List.getElem_append_right hj1, List.getElem_drop]
    congr 1; omega
  have hmem_chain_iff : ∀ j (hj : j < sp.length),
      sp[j] ∈ chain ↔ idx + 1 ≤ j ∧ j < idx + 1 + cLen := by
    intro j hj
    constructor
    · intro hm
      obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hm
      have hsp_m := hget_c m hm_lt
      have heq_idx : j = idx + 1 + m :=
        (List.Nodup.getElem_inj_iff hs.nodup).mp (hm_eq.symm.trans hsp_m.symm)
      omega
    · rintro ⟨h1, h2⟩
      have hm_lt : j - (idx + 1) < cLen := by omega
      have hsp_m := hget_c (j - (idx + 1)) hm_lt
      have hsum : idx + 1 + (j - (idx + 1)) = j := by omega
      simp only [hsum] at hsp_m
      rw [hsp_m]
      exact List.getElem_mem hm_lt
  refine ⟨sp', ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < sp'.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, hget_le 0 (Nat.zero_le idx)]
    have hsp0 : 0 < sp.length := by omega
    have hh := hs.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hsp0] at hh
    exact hh
  · have hsub : sp'.Sublist sp := by
      have h1 : sp = sp.take (idx + 1) ++ sp.drop (idx + 1) := (List.take_append_drop _ _).symm
      have h2 : sp.drop (idx + 1) =
          (sp.drop (idx + 1)).take cLen ++ (sp.drop (idx + 1)).drop cLen :=
        (List.take_append_drop _ _).symm
      have h3 : (sp.drop (idx + 1)).drop cLen = sp.drop (idx + 1 + cLen) := by
        rw [List.drop_drop, Nat.add_comm]
      have hsub_drop : (sp.drop (idx + 1 + cLen)).Sublist (sp.drop (idx + 1)) := by
        rw [h2, h3]; exact List.sublist_append_right _ _
      conv_rhs => rw [h1]
      exact List.Sublist.append (List.Sublist.refl _) hsub_drop
    exact hs.nodup.sublist hsub
  · intro a
    simp only [heap']
    split_ifs with ha_prev
    · subst ha_prev
      refine (iff_true_intro ?_).trans ?_
      · exact ⟨{ ndp with next := MarkedPtr.unmarked destOpt },
          by simp [setLiveNext, hprev_live]⟩
      · simp only [true_iff, sp', List.mem_append]
        left
        rw [List.mem_iff_getElem]
        exact ⟨idx, by omega, by rw [List.getElem_take]; exact hsp_idx⟩
    · simp only [retireChainHeap]
      split_ifs with ha_ch
      · obtain ⟨nd, hnd, _⟩ := hchain.all_marked a ha_ch
        simp only [HeapSlot.isLive_iff, retireSlot_status_of_live hnd, reduceCtorEq, exists_false,
          false_iff]
        intro hmem'
        rcases List.mem_append.mp hmem' with h1 | h2
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h1
          rw [List.getElem_take] at hjeq
          have hj_sp : j < sp.length := by omega
          have hbound := (hmem_chain_iff j hj_sp).mp (hjeq ▸ ha_ch)
          omega
        · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h2
          rw [List.getElem_drop] at hjeq
          have hj_sp : idx + 1 + cLen + j < sp.length := by
            rw [List.length_drop] at hj; omega
          have hbound := (hmem_chain_iff (idx + 1 + cLen + j) hj_sp).mp (hjeq ▸ ha_ch)
          omega
      · rw [hs.live_iff a]
        constructor
        · intro hmem
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
          have hnb : ¬ (idx + 1 ≤ j ∧ j < idx + 1 + cLen) :=
            fun h => ha_ch ((hmem_chain_iff j hj).mpr h)
          simp only [sp', List.mem_append]
          by_cases hjle : j < idx + 1
          · left
            rw [List.mem_iff_getElem]
            exact ⟨j, by omega, by rw [List.getElem_take]⟩
          · right
            rw [List.mem_iff_getElem]
            refine ⟨j - (idx + 1 + cLen), by rw [List.length_drop]; omega, ?_⟩
            rw [List.getElem_drop]
            congr 1; omega
        · intro hmem'
          rcases List.mem_append.mp hmem' with h1 | h2
          · exact List.mem_of_mem_take h1
          · exact List.mem_of_mem_drop h2
  · intro i hi
    by_cases hlt : i < idx
    · rw [hget_le i (by omega), hget_le (i + 1) (by omega)]
      have hne_p : sp[i] ≠ prev := by
        intro h
        have heq : i = idx :=
          (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
        omega
      have hnc : sp[i] ∉ first :: rest := by
        change sp[i] ∉ chain; rw [hmem_chain_iff i (by omega)]; omega
      simp only [heap', hne_p, ↓reduceIte, retireChainHeap, hnc]
      exact hs.step i (by omega)
    · by_cases heq : i = idx
      · subst heq
        rw [hget_le i (le_refl i), hget_gt (i + 1) (by omega) hi, hsp_idx]
        simp only [heap', ↓reduceIte, setLiveNext_nextOrNull_of_live hprev_live,
          MarkedPtr.unmarked_addr]
        rcases hdest_c with ⟨_, hd⟩ | ⟨_, _⟩
        · exact hd
        · omega
      · have hgt : idx < i := by omega
        rw [hget_gt i hgt (by omega), hget_gt (i + 1) (by omega) hi]
        have hne_p : sp[i + cLen]'(by omega) ≠ prev := by
          intro h
          have heqi : i + cLen = idx :=
            (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
          omega
        have hnc : sp[i + cLen]'(by omega) ∉ first :: rest := by
          change sp[i + cLen]'(by omega) ∉ chain
          rw [hmem_chain_iff (i + cLen) (by omega)]; omega
        simp only [heap', hne_p, ↓reduceIte, retireChainHeap, hnc]
        have hsum : i + 1 + cLen = (i + cLen) + 1 := by omega
        simpa only [hsum] using hs.step (i + cLen) (by omega)
  · intro last hlast
    have hne' : sp' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'; omega
    rw [List.getLast?_eq_getLast_of_ne_nil hne', List.getLast_eq_getElem] at hlast
    injection hlast with hlast_eq
    by_cases htail : sp'.length - 1 = idx
    · have hlast_prev : prev = last := by
        rw [← hlast_eq, ← hsp_idx, ← hget_le idx (le_refl idx)]
        exact getElem_eq_of_idx_eq sp' _ _ htail.symm
      rw [← hlast_prev]
      simp only [heap', ↓reduceIte, setLiveNext_nextOrNull_of_live hprev_live,
        MarkedPtr.unmarked_addr]
      rcases hdest_c with ⟨_, _⟩ | ⟨_, hd⟩
      · omega
      · exact hd
    · have hgt : idx < sp'.length - 1 := by omega
      rw [hget_gt (sp'.length - 1) hgt (by omega)] at hlast_eq
      rw [← hlast_eq]
      have hne_p : sp[sp'.length - 1 + cLen]'(by omega) ≠ prev := by
        intro h
        have heqi : sp'.length - 1 + cLen = idx :=
          (List.Nodup.getElem_inj_iff hs.nodup).mp (h.trans hsp_idx.symm)
        omega
      have hnc : sp[sp'.length - 1 + cLen]'(by omega) ∉ first :: rest := by
        change sp[sp'.length - 1 + cLen]'(by omega) ∉ chain
        rw [hmem_chain_iff (sp'.length - 1 + cLen) (by omega)]; omega
      simp only [heap', hne_p, ↓reduceIte, retireChainHeap, hnc]
      have hsp_ne : sp ≠ [] := by intro h; rw [h] at hidx; simp at hidx
      have hlast_sp : sp.getLast? = some (sp[sp'.length - 1 + cLen]'(by omega)) := by
        rw [List.getLast?_eq_getLast_of_ne_nil hsp_ne, List.getLast_eq_getElem]
        congr 1; exact getElem_eq_of_idx_eq sp _ _ (by omega)
      exact hs.tail_none _ hlast_sp

/-! ### Harris-Michael Linked List Operational Semantics (`main.tex:197-201, 334`) -/

/-- Local traversal phase for Michael's modification of Harris' linked list (`main.tex:197-201`):
upon encountering any marked node `curr`, the thread immediately attempts single-node physical
removal (`tryUnlink`) rather than traversing to a second marked node. -/
inductive HmPhase (K : Type u) where
  /-- Thread is idle (holding no hazard pointers). -/
  | idle
  /-- Thread is at `curr` with unmarked predecessor `prev` (`hp2 = some prev`,
  `hp1 = some curr`). -/
  | atNode (key : K) (prev : ℕ) (curr : ℕ)
  /-- Thread read unmarked `curr.next = unmarked (some nxt)`, wrote `nxt` into `hp0`, and must
  validate `curr.next == unmarked (some nxt)`. -/
  | validate (key : K) (prev : ℕ) (curr : ℕ) (nxt : ℕ)
  /-- Thread detected marked `curr.next = mkMarked nxtOpt` and must immediately attempt
  single-node CAS `CAS(prev.next, unmarked (some curr), unmarked nxtOpt)`. -/
  | tryUnlink (key : K) (prev : ℕ) (curr : ℕ) (nxtOpt : Option ℕ)
  /-- After successfully unlinking `curr`, thread wrote `nxt` into `hp0` and must validate
  `prev.next == unmarked (some nxt)` (`main.tex:199` fn. 1). -/
  | validateAfterUnlink (key : K) (prev : ℕ) (nxt : ℕ)
  deriving DecidableEq

/-- Global state of the Harris-Michael linked list with 3 hazard pointers per thread. -/
@[ext]
structure HmState (P K : Type u) where
  /-- Explicit SMR heap with node retirement and ABA-permitting freeing. -/
  heap : ℕ → HeapSlot K
  /-- Three hazard pointer slots per thread (`Hp0`, `Hp1`, `Hp2`). -/
  hp : HpTable P 3
  /-- Per-thread traversal control state. -/
  threads : P → HmPhase K

/-- Initial state of `harrisMichaelLTS` (empty list with sentinel `Head = 0`). -/
def hmInit (P K : Type u) : HmState P K where
  heap := emptyListHeap K
  hp := fun _ _ => none
  threads := fun _ => .idle

/-- Transition labels of `harrisMichaelLTS`. -/
inductive HmLabel (P K : Type u) where
  /-- Thread `p` starts traversal for `key` at `Head`. -/
  | start (p : P) (key : K)
  /-- Thread `p` dereferences `curr` to read `curr.next`. -/
  | readNext (p : P)
  /-- Thread `p` validates `curr.next == unmarked (some nxt)`. -/
  | validateNext (p : P)
  /-- Thread `p` attempts immediate single-node physical unlink of marked `curr` from `prev`. -/
  | unlinkStep (p : P)
  /-- Thread `p` validates `prev.next == unmarked (some nxt)` after unlinking. -/
  | validateAfterUnlink (p : P)
  /-- Thread `p` completes traversal and releases its hazard pointers. -/
  | finish (p : P)
  /-- Atomic insertion of a fresh/recycled node `addr` with key `k` after unmarked live `prev`. -/
  | insertAfter (p : P) (prev addr : ℕ) (k : K)
  /-- Logical deletion: marks `addr.next` for live non-sentinel `addr`. -/
  | markNode (p : P) (addr : ℕ)
  /-- Adversarial SMR reclamation of an unprotected `.retired` slot `addr` to `.freed`. -/
  | reclaim (addr : ℕ)
  deriving DecidableEq

/-- Transition relation for the Harris-Michael linked list (`main.tex:197-201`). -/
inductive hmStep {P K : Type u} [DecidableEq P] :
    HmState P K → HmLabel P K → HmState P K → Prop where
  | start {s : HmState P K} {p : P} {key : K} (hidle : s.threads p = .idle) :
      hmStep s (.start p key)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr) }
  | readNext_unmarked {s : HmState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      (hth : s.threads p = .atNode key prev curr)
      (hnext : (s.heap curr).nextOrNull = MarkedPtr.unmarked (some nxt)) :
      hmStep s (.readNext p)
        { s with
          hp := setHp3 s.hp p hmHp0 (some nxt)
          threads := Function.update s.threads p (.validate key prev curr nxt) }
  | readNext_none {s : HmState P K} {p : P} {key : K} {prev curr : ℕ}
      (hth : s.threads p = .atNode key prev curr)
      (hnext : (s.heap curr).nextOrNull = MarkedPtr.unmarked none) :
      hmStep s (.readNext p)
        { s with
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | readNext_marked {s : HmState P K} {p : P} {key : K} {prev curr : ℕ} {nxtOpt : Option ℕ}
      (hth : s.threads p = .atNode key prev curr)
      (hnext : (s.heap curr).nextOrNull = MarkedPtr.mkMarked nxtOpt) :
      hmStep s (.readNext p)
        { s with threads := Function.update s.threads p (.tryUnlink key prev curr nxtOpt) }
  | validate_ok {s : HmState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      (hth : s.threads p = .validate key prev curr nxt)
      (hval : (s.heap curr).nextOrNull = MarkedPtr.unmarked (some nxt)) :
      hmStep s (.validateNext p)
        { s with
          hp := setHp3 (setHp3 s.hp p hmHp2 (some curr)) p hmHp1 (some nxt)
          threads := Function.update s.threads p (.atNode key curr nxt) }
  | validate_fail {s : HmState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      (hth : s.threads p = .validate key prev curr nxt)
      (hval : (s.heap curr).nextOrNull ≠ MarkedPtr.unmarked (some nxt)) :
      hmStep s (.validateNext p)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr) }
  | unlink_ok_some {s : HmState P K} {p : P} {key : K} {prev curr nxt : ℕ}
      (hth : s.threads p = .tryUnlink key prev curr (some nxt))
      (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr))
      (hmk : (s.heap curr).nextOrNull = MarkedPtr.mkMarked (some nxt)) :
      hmStep s (.unlinkStep p)
        { s with
          heap := fun a =>
            if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked (some nxt))
            else retireChainHeap s.heap [curr] a
          hp := setHp3 s.hp p hmHp0 (some nxt)
          threads := Function.update s.threads p (.validateAfterUnlink key prev nxt) }
  | unlink_ok_none {s : HmState P K} {p : P} {key : K} {prev curr : ℕ}
      (hth : s.threads p = .tryUnlink key prev curr none)
      (hcas : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some curr))
      (hmk : (s.heap curr).nextOrNull = MarkedPtr.mkMarked none) :
      hmStep s (.unlinkStep p)
        { s with
          heap := fun a =>
            if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked none)
            else retireChainHeap s.heap [curr] a
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | unlink_fail {s : HmState P K} {p : P} {key : K} {prev curr : ℕ} {nxtOpt : Option ℕ}
      (hth : s.threads p = .tryUnlink key prev curr nxtOpt)
      (hfail : (s.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some curr)) :
      hmStep s (.unlinkStep p)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr) }
  | valAfter_ok {s : HmState P K} {p : P} {key : K} {prev nxt : ℕ}
      (hth : s.threads p = .validateAfterUnlink key prev nxt)
      (hval : (s.heap prev).nextOrNull = MarkedPtr.unmarked (some nxt)) :
      hmStep s (.validateAfterUnlink p)
        { s with
          hp := setHp3 s.hp p hmHp1 (some nxt)
          threads := Function.update s.threads p (.atNode key prev nxt) }
  | valAfter_fail {s : HmState P K} {p : P} {key : K} {prev nxt : ℕ}
      (hth : s.threads p = .validateAfterUnlink key prev nxt)
      (hval : (s.heap prev).nextOrNull ≠ MarkedPtr.unmarked (some nxt)) :
      hmStep s (.validateAfterUnlink p)
        { s with
          hp := setHp3 (setHp3 (clearHp3 s.hp p) p hmHp1 (some headAddr)) p hmHp2 (some headAddr)
          threads := Function.update s.threads p (.atNode key headAddr headAddr) }
  | finish {s : HmState P K} {p : P} {key : K} {prev curr : ℕ}
      (hth : s.threads p = .atNode key prev curr) :
      hmStep s (.finish p)
        { s with
          hp := clearHp3 s.hp p
          threads := Function.update s.threads p .idle }
  | insertAfter {s : HmState P K} {p : P} {prev addr : ℕ} {k : K} {nxt : Option ℕ}
      {ndp : ListNode K}
      (hprev_live : (s.heap prev).status = .live ndp)
      (hprev_next : ndp.next = MarkedPtr.unmarked nxt)
      (hfree : (s.heap addr).status = .unallocated ∨ (s.heap addr).status = .freed)
      (hne : addr ≠ prev) :
      hmStep s (.insertAfter p prev addr k)
        { s with
          heap := fun a =>
            if a = addr then
              { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (s.heap addr).ver + 1 }
            else if a = prev then
              setLiveNext (s.heap prev) (MarkedPtr.unmarked (some addr))
            else s.heap a }
  | markNode {s : HmState P K} {p : P} {addr : ℕ} {nxt : Option ℕ} {nd : ListNode K}
      (hne : addr ≠ headAddr)
      (hlive : (s.heap addr).status = .live nd)
      (hnext : nd.next = MarkedPtr.unmarked nxt) :
      hmStep s (.markNode p addr)
        { s with
          heap := Function.update s.heap addr
            { s.heap addr with status := .live { nd with next := MarkedPtr.mkMarked nxt } } }
  | reclaim {s : HmState P K} {addr : ℕ} {nd : ListNode K}
      (hret : (s.heap addr).status = .retired nd)
      (hunprot : ¬ IsProtected s.hp addr) :
      hmStep s (.reclaim addr)
        { s with heap := Function.update s.heap addr { s.heap addr with status := .freed } }

/-- The labeled transition system for the Harris-Michael linked list with 3 HPs per thread. -/
def harrisMichaelLTS (P K : Type u) [DecidableEq P] :
    LTS (HmState P K) (HmLabel P K) where
  Tr := hmStep

/-- Heap addresses dereferenced by a transition of `harrisMichaelLTS`. -/
def HmDerefAddrs {P K : Type u} (s : HmState P K) : HmLabel P K → Set ℕ
  | .readNext p =>
      match s.threads p with
      | .atNode _ _ curr => {curr}
      | _ => ∅
  | .validateNext p =>
      match s.threads p with
      | .validate _ _ curr _ => {curr}
      | _ => ∅
  | .unlinkStep p =>
      match s.threads p with
      | .tryUnlink _ prev curr _ => {prev, curr}
      | _ => ∅
  | .validateAfterUnlink p =>
      match s.threads p with
      | .validateAfterUnlink _ prev _ => {prev}
      | _ => ∅
  | _ => ∅

private def HmThreadSafe {P K : Type u} (s : HmState P K) (p : P) : Prop :=
  match s.threads p with
  | .idle => True
  | .atNode _ prev curr =>
      s.hp p hmHp2 = some prev ∧ s.hp p hmHp1 = some curr ∧
      (s.heap prev).IsLiveOrRetired ∧ (s.heap curr).IsLiveOrRetired
  | .validate _ prev curr _ =>
      s.hp p hmHp2 = some prev ∧ s.hp p hmHp1 = some curr ∧
      (s.heap prev).IsLiveOrRetired ∧ (s.heap curr).IsLiveOrRetired
  | .tryUnlink _ prev curr _ =>
      s.hp p hmHp2 = some prev ∧ s.hp p hmHp1 = some curr ∧
      (s.heap prev).IsLiveOrRetired ∧ (s.heap curr).IsLiveOrRetired
  | .validateAfterUnlink _ prev _ =>
      s.hp p hmHp2 = some prev ∧ (s.heap prev).IsLiveOrRetired

private structure HmInv {P K : Type u} (s : HmState P K) : Prop where
  spine : ∃ sp, LiveSpine s.heap sp
  head_unmarked : (s.heap headAddr).nextOrNull.marked = false
  retired_marked : ∀ a nd, (s.heap a).status = .retired nd → nd.next.marked = true
  thread_safe : ∀ p, HmThreadSafe s p

private theorem hmInv_init (P K : Type u) : HmInv (hmInit P K) where
  spine := ⟨[headAddr], {
    head_eq := rfl
    nodup := List.nodup_singleton headAddr
    live_iff := fun a => by
      simp only [hmInit, emptyListHeap, HeapSlot.isLive_iff, List.mem_singleton]
      split_ifs with h <;> simp [h]
    step := fun i hi => by simp at hi
    tail_none := fun last hl => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      simp [hmInit]
  }⟩
  head_unmarked := by
    simp [hmInit]
  retired_marked a nd ha := by
    by_cases h : a = headAddr <;> simp [hmInit, emptyListHeap, h] at ha
  thread_safe p := by simp [HmThreadSafe, hmInit]

private theorem hmThreadSafe_mono_heap {P K : Type u} {s s' : HmState P K} {p : P}
    (h1 : s'.threads p = s.threads p) (h2 : s'.hp p = s.hp p)
    (hmono : ∀ a, (s.heap a).IsLiveOrRetired → (s'.heap a).IsLiveOrRetired)
    (hs : HmThreadSafe s p) : HmThreadSafe s' p := by
  unfold HmThreadSafe at hs ⊢
  rw [h1, h2]
  cases hth : s.threads p with
  | idle => trivial
  | atNode _ _ _ =>
    rw [hth] at hs; exact ⟨hs.1, hs.2.1, hmono _ hs.2.2.1, hmono _ hs.2.2.2⟩
  | validate _ _ _ _ =>
    rw [hth] at hs; exact ⟨hs.1, hs.2.1, hmono _ hs.2.2.1, hmono _ hs.2.2.2⟩
  | tryUnlink _ _ _ _ =>
    rw [hth] at hs; exact ⟨hs.1, hs.2.1, hmono _ hs.2.2.1, hmono _ hs.2.2.2⟩
  | validateAfterUnlink _ _ _ =>
    rw [hth] at hs; exact ⟨hs.1, hmono _ hs.2⟩

private theorem hmInv_step {P K : Type u} [DecidableEq P]
    {s s' : HmState P K} {lbl : HmLabel P K}
    (inv : HmInv s) (hstep : hmStep s lbl s') : HmInv s' := by
  rcases inv with ⟨⟨sp, hsp⟩, hhd_unm, hret_m, hts⟩
  have hhd_live : (s.heap headAddr).IsLive :=
    (hsp.live_iff headAddr).mpr (List.mem_of_head? hsp.head_eq)
  cases hstep with
  | start hidle =>
    rename_i p key
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe, setHp3, hmHp1, hmHp2, hhd_live.toLiveOrRetired]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, clearHp3, hqp]) (fun _ h => h) (hts q)
  | readNext_unmarked hth_p hnext =>
    rename_i p key prev curr nxt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hq := hts q
      simp only [HmThreadSafe, hth_p] at hq
      simp only [HmThreadSafe, Function.update_self]
      exact ⟨by rw [setHp3_ne_idx _ _ (by decide)]; exact hq.1,
        by rw [setHp3_ne_idx _ _ (by decide)]; exact hq.2.1, hq.2.2.1, hq.2.2.2⟩
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, hqp]) (fun _ h => h) (hts q)
  | readNext_none hth_p hnext =>
    rename_i p key prev curr
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [clearHp3, hqp]) (fun _ h => h) (hts q)
  | readNext_marked hth_p hnext =>
    rename_i p key prev curr nxtOpt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hq := hts q
      simp only [HmThreadSafe, hth_p] at hq
      simpa [HmThreadSafe] using hq
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _) rfl (fun _ h => h) (hts q)
  | validate_ok hth_p hval_eq =>
    rename_i p key prev curr nxt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hcurr_live : (s.heap curr).IsLive := status_live_of_unmarked_some hret_m hval_eq
      have hnxt_live : (s.heap nxt).IsLive :=
        hsp.next_live hcurr_live (by rw [hval_eq]; rfl)
      simp only [HmThreadSafe, Function.update_self]
      exact ⟨by simp [setHp3, hmHp1, hmHp2], by simp [setHp3], hcurr_live.toLiveOrRetired,
        hnxt_live.toLiveOrRetired⟩
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, hqp]) (fun _ h => h) (hts q)
  | validate_fail hth_p hfail =>
    rename_i p key prev curr nxt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe, setHp3, hmHp1, hmHp2, hhd_live.toLiveOrRetired]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, clearHp3, hqp]) (fun _ h => h) (hts q)
  | unlink_ok_some hth_p hcas hmk =>
    rename_i p key prev curr nxt
    obtain ⟨ndp, hprev_live⟩ := status_live_of_unmarked_some hret_m hcas
    have hprev_next : ndp.next = MarkedPtr.unmarked (some curr) := by
      rwa [HeapSlot.nextOrNull_of_live hprev_live] at hcas
    obtain ⟨ndc, hcurr_live⟩ := hsp.next_live ⟨ndp, hprev_live⟩ (by rw [hcas]; rfl)
    have hcurr_next : ndc.next = MarkedPtr.mkMarked (some nxt) := by
      rwa [HeapSlot.nextOrNull_of_live hcurr_live] at hmk
    have hch : MarkedChain s.heap curr [curr] (some nxt) :=
      MarkedChain.single curr (some nxt) ndc hcurr_live hcurr_next
    have hhd_nc : headAddr ∉ [curr] := hch.head_ne_mem hhd_unm
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked (some nxt))
         else retireChainHeap s.heap [curr] a).IsLiveOrRetired := by
      intro a ha
      split_ifs with hp
      · exact ⟨{ ndp with next := MarkedPtr.unmarked (some nxt) },
          Or.inl (by simp [setLiveNext, hprev_live])⟩
      · simp only [retireChainHeap]
        split_ifs
        · exact retireSlot_isLiveOrRetired ha
        · exact ha
    refine ⟨liveSpine_unlinkChain hsp hprev_live hprev_next hch, ?_, ?_, fun q => ?_⟩
    · dsimp only; split_ifs with hp
      · simp [setLiveNext_nextOrNull_of_live hprev_live]
      · simp only [retireChainHeap, hhd_nc, ↓reduceIte]; exact hhd_unm
    · intro a nd ha
      dsimp only at ha; split_ifs at ha with hp
      · simp [setLiveNext, hprev_live] at ha
      · simp only [retireChainHeap] at ha
        split_ifs at ha with hm
        · obtain ⟨nd', hnd', hm'⟩ := hch.all_marked a hm
          simp only [retireSlot, hnd', SlotStatus.retired.injEq] at ha
          exact ha ▸ hm'
        · exact hret_m a nd ha
    · by_cases hqp : q = p
      · subst hqp
        have hq := hts q
        simp only [HmThreadSafe, hth_p] at hq
        simp only [HmThreadSafe, Function.update_self]
        exact ⟨by rw [setHp3_ne_idx _ _ (by decide)]; exact hq.1,
          by simpa using hmono prev hq.2.2.1⟩
      · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
          (by funext i; simp [setHp3, hqp]) hmono (hts q)
  | unlink_ok_none hth_p hcas hmk =>
    rename_i p key prev curr
    obtain ⟨ndp, hprev_live⟩ := status_live_of_unmarked_some hret_m hcas
    have hprev_next : ndp.next = MarkedPtr.unmarked (some curr) := by
      rwa [HeapSlot.nextOrNull_of_live hprev_live] at hcas
    obtain ⟨ndc, hcurr_live⟩ := hsp.next_live ⟨ndp, hprev_live⟩ (by rw [hcas]; rfl)
    have hcurr_next : ndc.next = MarkedPtr.mkMarked none := by
      rwa [HeapSlot.nextOrNull_of_live hcurr_live] at hmk
    have hch : MarkedChain s.heap curr [curr] none :=
      MarkedChain.single curr none ndc hcurr_live hcurr_next
    have hhd_nc : headAddr ∉ [curr] := hch.head_ne_mem hhd_unm
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (if a = prev then setLiveNext (s.heap prev) (MarkedPtr.unmarked none)
         else retireChainHeap s.heap [curr] a).IsLiveOrRetired := by
      intro a ha
      split_ifs with hp
      · exact ⟨{ ndp with next := MarkedPtr.unmarked none },
          Or.inl (by simp [setLiveNext, hprev_live])⟩
      · simp only [retireChainHeap]
        split_ifs
        · exact retireSlot_isLiveOrRetired ha
        · exact ha
    refine ⟨liveSpine_unlinkChain hsp hprev_live hprev_next hch, ?_, ?_, fun q => ?_⟩
    · dsimp only; split_ifs with hp
      · simp [setLiveNext_nextOrNull_of_live hprev_live]
      · simp only [retireChainHeap, hhd_nc, ↓reduceIte]; exact hhd_unm
    · intro a nd ha
      dsimp only at ha; split_ifs at ha with hp
      · simp [setLiveNext, hprev_live] at ha
      · simp only [retireChainHeap] at ha
        split_ifs at ha with hm
        · obtain ⟨nd', hnd', hm'⟩ := hch.all_marked a hm
          simp only [retireSlot, hnd', SlotStatus.retired.injEq] at ha
          exact ha ▸ hm'
        · exact hret_m a nd ha
    · by_cases hqp : q = p
      · subst hqp; simp [HmThreadSafe]
      · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
          (by funext i; simp [clearHp3, hqp]) hmono (hts q)
  | unlink_fail hth_p hfail =>
    rename_i p key prev curr nxtOpt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe, setHp3, hmHp1, hmHp2, hhd_live.toLiveOrRetired]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, clearHp3, hqp]) (fun _ h => h) (hts q)
  | valAfter_ok hth_p hval_eq =>
    rename_i p key prev nxt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp
      have hq := hts q
      simp only [HmThreadSafe, hth_p] at hq
      have hprev_live : (s.heap prev).IsLive := status_live_of_unmarked_some hret_m hval_eq
      have hnxt_live : (s.heap nxt).IsLive :=
        hsp.next_live hprev_live (by rw [hval_eq]; rfl)
      simp only [HmThreadSafe, Function.update_self]
      exact ⟨by rw [setHp3_ne_idx _ _ (by decide)]; exact hq.1,
        by simp [setHp3], hprev_live.toLiveOrRetired, hnxt_live.toLiveOrRetired⟩
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, hqp]) (fun _ h => h) (hts q)
  | valAfter_fail hth_p hfail =>
    rename_i p key prev nxt
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe, setHp3, hmHp1, hmHp2, hhd_live.toLiveOrRetired]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [setHp3, clearHp3, hqp]) (fun _ h => h) (hts q)
  | finish hth_p =>
    rename_i p key prev curr
    refine ⟨⟨sp, hsp⟩, hhd_unm, hret_m, fun q => ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp [HmThreadSafe]
    · exact hmThreadSafe_mono_heap (Function.update_of_ne hqp _ _)
        (by funext i; simp [clearHp3, hqp]) (fun _ h => h) (hts q)
  | insertAfter hprev_live hprev_next hfree hne =>
    rename_i p prev addr k nxt ndp
    have haddr_nlive : ¬ (s.heap addr).IsLive := by
      rintro ⟨nd, hnd⟩
      rcases hfree with h | h <;> rw [h] at hnd <;> cases hnd
    have haddr_ne_hd : addr ≠ headAddr := fun h => haddr_nlive (h ▸ hhd_live)
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (if a = addr then
           { status := .live ⟨some k, MarkedPtr.unmarked nxt⟩, ver := (s.heap addr).ver + 1 }
         else if a = prev then
           setLiveNext (s.heap prev) (MarkedPtr.unmarked (some addr))
         else s.heap a).IsLiveOrRetired := by
      intro a ha
      split_ifs with h1 h2
      · exact ⟨⟨some k, MarkedPtr.unmarked nxt⟩, Or.inl rfl⟩
      · exact ⟨{ ndp with next := MarkedPtr.unmarked (some addr) },
          Or.inl (by simp [setLiveNext, hprev_live])⟩
      · exact ha
    refine ⟨liveSpine_insertAfter hsp hprev_live hprev_next haddr_nlive, ?_, ?_, fun q => ?_⟩
    · dsimp only; simp only [haddr_ne_hd.symm, ↓reduceIte]
      split_ifs with hp
      · simp [setLiveNext_nextOrNull_of_live hprev_live]
      · exact hhd_unm
    · intro a nd ha
      dsimp only at ha
      by_cases h1 : a = addr
      · simp [h1] at ha
      · by_cases h2 : a = prev
        · simp only [h2, hne.symm, ↓reduceIte, setLiveNext, hprev_live] at ha; cases ha
        · simp only [h1, h2, ↓reduceIte] at ha; exact hret_m a nd ha
    · exact hmThreadSafe_mono_heap (s := s) rfl rfl hmono (hts q)
  | markNode hne hlive hnext =>
    rename_i p addr nxt nd
    have hmono : ∀ a, (s.heap a).IsLiveOrRetired →
        (Function.update s.heap addr
            { s.heap addr with
              status := .live { nd with next := MarkedPtr.mkMarked nxt } } a).IsLiveOrRetired := by
      intro a ha
      by_cases h : a = addr
      · subst h; exact ⟨{ nd with next := MarkedPtr.mkMarked nxt }, Or.inl (by simp)⟩
      · simpa [Function.update_of_ne h] using ha
    refine ⟨⟨sp, {
      head_eq := hsp.head_eq
      nodup := hsp.nodup
      live_iff := fun a => by
        dsimp only
        by_cases ha : a = addr
        · subst ha
          have hmem : a ∈ sp := (hsp.live_iff a).mp ⟨nd, hlive⟩
          simp [Function.update_self, HeapSlot.isLive_iff, hmem]
        · simpa [Function.update_of_ne ha] using hsp.live_iff a
      step := fun i hi => by
        dsimp only
        by_cases ha : sp[i] = addr
        · rw [ha, Function.update_self]
          have hst := hsp.step i hi
          rw [ha, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.unmarked_addr] at hst
          rw [HeapSlot.nextOrNull_of_live rfl, MarkedPtr.mkMarked_addr]; exact hst
        · rw [Function.update_of_ne ha]; exact hsp.step i hi
      tail_none := fun last hl => by
        dsimp only
        by_cases ha : last = addr
        · rw [ha, Function.update_self]
          have htn := hsp.tail_none last hl
          rw [ha, HeapSlot.nextOrNull_of_live hlive, hnext, MarkedPtr.unmarked_addr] at htn
          rw [HeapSlot.nextOrNull_of_live rfl, MarkedPtr.mkMarked_addr]; exact htn
        · rw [Function.update_of_ne ha]; exact hsp.tail_none last hl
    }⟩, ?_, ?_, fun q => hmThreadSafe_mono_heap (s := s) rfl rfl hmono (hts q)⟩
    · dsimp only; rw [Function.update_of_ne hne.symm]; exact hhd_unm
    · intro a nd' ha
      dsimp only at ha
      by_cases h : a = addr
      · subst h; simp at ha
      · rw [Function.update_of_ne h] at ha; exact hret_m a nd' ha
  | reclaim hret hunprot =>
    rename_i addr nd
    have hne_hd : addr ≠ headAddr := fun h => by
      subst h
      rcases hhd_live with ⟨ndh, hndh⟩
      rw [hndh] at hret; cases hret
    refine ⟨⟨sp, {
      head_eq := hsp.head_eq
      nodup := hsp.nodup
      live_iff := fun a => by
        dsimp only
        by_cases ha : a = addr
        · subst ha
          simp only [Function.update_self, HeapSlot.isLive_iff, reduceCtorEq, exists_false,
            false_iff]
          intro hmem
          rcases (hsp.live_iff a).mpr hmem with ⟨ndl, hndl⟩
          rw [hndl] at hret; cases hret
        · simpa [Function.update_of_ne ha] using hsp.live_iff a
      step := fun i hi => by
        dsimp only
        have hne : sp[i] ≠ addr := fun h => by
          rcases (hsp.live_iff sp[i]).mpr (List.getElem_mem _) with ⟨ndl, hndl⟩
          rw [h, hret] at hndl; cases hndl
        rw [Function.update_of_ne hne]; exact hsp.step i hi
      tail_none := fun last hl => by
        dsimp only
        have hne : last ≠ addr := fun h => by
          rcases (hsp.live_iff last).mpr (List.mem_of_getLast? hl) with ⟨ndl, hndl⟩
          rw [h, hret] at hndl; cases hndl
        rw [Function.update_of_ne hne]; exact hsp.tail_none last hl
    }⟩, ?_, ?_, fun q => ?_⟩
    · dsimp only; rw [Function.update_of_ne hne_hd.symm]; exact hhd_unm
    · intro a nd' ha
      dsimp only at ha
      by_cases h : a = addr
      · subst h; simp at ha
      · rw [Function.update_of_ne h] at ha; exact hret_m a nd' ha
    · have hq := hts q
      unfold HmThreadSafe at hq ⊢
      cases hth : s.threads q with
      | idle => trivial
      | atNode _ prev curr =>
        rw [hth] at hq
        have h1 : prev ≠ addr := fun h => hunprot ⟨q, hmHp2, h ▸ hq.1⟩
        have h2 : curr ≠ addr := fun h => hunprot ⟨q, hmHp1, h ▸ hq.2.1⟩
        exact ⟨hq.1, hq.2.1, by simpa [Function.update_of_ne h1] using hq.2.2.1,
          by simpa [Function.update_of_ne h2] using hq.2.2.2⟩
      | validate _ prev curr _ =>
        rw [hth] at hq
        have h1 : prev ≠ addr := fun h => hunprot ⟨q, hmHp2, h ▸ hq.1⟩
        have h2 : curr ≠ addr := fun h => hunprot ⟨q, hmHp1, h ▸ hq.2.1⟩
        exact ⟨hq.1, hq.2.1, by simpa [Function.update_of_ne h1] using hq.2.2.1,
          by simpa [Function.update_of_ne h2] using hq.2.2.2⟩
      | tryUnlink _ prev curr _ =>
        rw [hth] at hq
        have h1 : prev ≠ addr := fun h => hunprot ⟨q, hmHp2, h ▸ hq.1⟩
        have h2 : curr ≠ addr := fun h => hunprot ⟨q, hmHp1, h ▸ hq.2.1⟩
        exact ⟨hq.1, hq.2.1, by simpa [Function.update_of_ne h1] using hq.2.2.1,
          by simpa [Function.update_of_ne h2] using hq.2.2.2⟩
      | validateAfterUnlink _ prev _ =>
        rw [hth] at hq
        have h1 : prev ≠ addr := fun h => hunprot ⟨q, hmHp2, h ▸ hq.1⟩
        exact ⟨hq.1, by simpa [Function.update_of_ne h1] using hq.2⟩

private theorem hmInv_mtr {P K : Type u} [DecidableEq P]
    {tr : List (HmLabel P K)} {s₀ s : HmState P K}
    (hreach : (harrisMichaelLTS P K).MTr s₀ tr s) (h0 : HmInv s₀) : HmInv s := by
  induction hreach with
  | refl => exact h0
  | stepL hstep _ ih => exact ih (hmInv_step h0 hstep)

private theorem hmInv_reachable {P K : Type u} [DecidableEq P]
    {tr : List (HmLabel P K)} {s : HmState P K}
    (hreach : (harrisMichaelLTS P K).MTr (hmInit P K) tr s) : HmInv s :=
  hmInv_mtr hreach (hmInv_init P K)

/-- **Harris-Michael memory safety** (`main.tex:197-201, 334`):
In every reachable state of `harrisMichaelLTS`, every heap address dereferenced by any transition
label is `.live` or `.retired` (`HeapSlot.IsLiveOrRetired`) — never `.freed` or `.unallocated` —
using only 3 hazard pointers per thread and immediate single-node unlinking. -/
theorem harrisMichael_memory_safe {P K : Type u} [DecidableEq P]
    {tr : List (HmLabel P K)} {s : HmState P K} {lbl : HmLabel P K}
    (hreach : (harrisMichaelLTS P K).MTr (hmInit P K) tr s)
    {addr : ℕ} (hderef : addr ∈ HmDerefAddrs s lbl) :
    (s.heap addr).IsLiveOrRetired := by
  have inv := hmInv_reachable hreach
  cases lbl with
  | readNext p =>
    have hq := inv.thread_safe p
    unfold HmThreadSafe at hq
    simp only [HmDerefAddrs] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2.2.2
    · exact False.elim hderef
    · exact False.elim hderef
    · exact False.elim hderef
  | validateNext p =>
    have hq := inv.thread_safe p
    unfold HmThreadSafe at hq
    simp only [HmDerefAddrs] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2.2.2
    · exact False.elim hderef
    · exact False.elim hderef
  | unlinkStep p =>
    have hq := inv.thread_safe p
    unfold HmThreadSafe at hq
    simp only [HmDerefAddrs] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · rcases hderef with rfl | rfl
      · exact hq.2.2.1
      · exact hq.2.2.2
    · exact False.elim hderef
  | validateAfterUnlink p =>
    have hq := inv.thread_safe p
    unfold HmThreadSafe at hq
    simp only [HmDerefAddrs] at hderef
    cases hth : s.threads p <;> rw [hth] at hq hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · exact False.elim hderef
    · rw [Set.mem_singleton_iff.mp hderef]; exact hq.2
  | start _ _ | finish _ | insertAfter _ _ _ _ | markNode _ _ | reclaim _ =>
    exact False.elim hderef

/-- **Harris-Michael bounded unreclaimed memory (3 HPs per thread)** (`main.tex:156, 334`):
In any state of `harrisMichaelLTS`, at most `3 * Fintype.card P` addresses are pinned by hazard
pointers; every retired node outside that finite set is immediately eligible for `.reclaim`. -/
theorem harrisMichael_bounded_limbo {P K : Type u} [DecidableEq P] [Fintype P]
    (s : HmState P K) :
    ∃ blocked : Finset ℕ, blocked.card ≤ 3 * Fintype.card P ∧
      ∀ a, (∃ nd, (s.heap a).status = .retired nd) → a ∉ blocked →
        ∃ s', (harrisMichaelLTS P K).Tr s (.reclaim a) s' := by
  refine ⟨protectedFinset s.hp, card_protectedFinset_le s.hp, fun a ⟨nd, hret⟩ hnot => ?_⟩
  exact ⟨_, hmStep.reclaim hret fun hprot => hnot ((mem_protectedFinset_iff s.hp a).2 hprot)⟩

/-- **Unconditional non-vacuity witness for `harrisMichaelLTS`**:
Demonstrates a concrete 2-thread execution inserting a node, logically marking it, immediately
unlinking and retiring it via `unlinkStep`, and reclaiming it to `.freed`. -/
theorem harrisMichael_nonvacuity :
    ∃ (tr : List (HmLabel (Fin 2) ℕ)) (s : HmState (Fin 2) ℕ),
      (harrisMichaelLTS (Fin 2) ℕ).MTr (hmInit (Fin 2) ℕ) tr s ∧
      (s.heap 1).status = .freed ∧
      (s.heap headAddr).IsLive := by
  let p0 : Fin 2 := 0
  let p1 : Fin 2 := 1
  let mkH (h0 h1 : HeapSlot ℕ) : ℕ → HeapSlot ℕ := fun a =>
    match a with
    | 0 => h0 | 1 => h1
    | _ => { status := .unallocated, ver := 0 }
  let mkHp (a0 a1 a2 : Option ℕ) : HpTable (Fin 2) 3 := fun p i =>
    if p = p0 then
      match i.val with | 0 => a0 | 1 => a1 | _ => a2
    else none
  let mkTh (t0 : HmPhase ℕ) : Fin 2 → HmPhase ℕ := fun p =>
    if p = p0 then t0 else .idle
  let h0_0 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.null⟩, ver := 1 }
  let h0_1 : HeapSlot ℕ := { status := .live ⟨none, MarkedPtr.unmarked (some 1)⟩, ver := 1 }
  let h1_u : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.null⟩, ver := 1 }
  let h1_m : HeapSlot ℕ := { status := .live ⟨some 10, MarkedPtr.mkMarked none⟩, ver := 1 }
  let h1_r : HeapSlot ℕ := { status := .retired ⟨some 10, MarkedPtr.mkMarked none⟩, ver := 1 }
  let h1_f : HeapSlot ℕ := { status := .freed, ver := 1 }
  let s0 : HmState (Fin 2) ℕ := hmInit (Fin 2) ℕ
  let s1 : HmState (Fin 2) ℕ := ⟨mkH h0_1 h1_u, mkHp none none none, mkTh .idle⟩
  let s2 : HmState (Fin 2) ℕ := ⟨mkH h0_1 h1_m, mkHp none none none, mkTh .idle⟩
  let s3 : HmState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m, mkHp none (some 0) (some 0), mkTh (.atNode 20 0 0)⟩
  let s4 : HmState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m, mkHp (some 1) (some 0) (some 0), mkTh (.validate 20 0 0 1)⟩
  let s5 : HmState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m, mkHp (some 1) (some 1) (some 0), mkTh (.atNode 20 0 1)⟩
  let s6 : HmState (Fin 2) ℕ :=
    ⟨mkH h0_1 h1_m, mkHp (some 1) (some 1) (some 0), mkTh (.tryUnlink 20 0 1 none)⟩
  let s7 : HmState (Fin 2) ℕ := ⟨mkH h0_0 h1_r, mkHp none none none, mkTh .idle⟩
  let s8 : HmState (Fin 2) ℕ := ⟨mkH h0_0 h1_f, mkHp none none none, mkTh .idle⟩
  have h1 : hmStep s0 (.insertAfter p1 0 1 10) s1 := by
    convert hmStep.insertAfter (s := s0) (p := p1) (prev := 0) (addr := 1) (k := 10)
      (nxt := none) (ndp := ⟨none, MarkedPtr.null⟩) rfl rfl (Or.inl rfl) (by decide) using 1
    refine HmState.ext ?_ ?_ ?_
    · funext a; rcases a with _ | _ | a <;>
        simp [s0, s1, hmInit, emptyListHeap, setLiveNext, mkH, h0_1, h1_u, headAddr_eq_zero,
          MarkedPtr.null_eq_unmarked]
    · funext a i; fin_cases i <;> simp [s0, s1, hmInit, mkHp]
    · funext a; simp [s0, s1, hmInit, mkTh]
  have h2 : hmStep s1 (.markNode p1 1) s2 := by
    convert hmStep.markNode (s := s1) (p := p1) (addr := 1) (nxt := none)
      (nd := ⟨some 10, MarkedPtr.null⟩) (by decide) rfl rfl using 1
    refine HmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | a <;>
      simp [s1, s2, mkH, h1_u, h1_m]
  have h3 : hmStep s2 (.start p0 20) s3 := by
    convert hmStep.start (s := s2) (p := p0) (key := 20) rfl using 1
    refine HmState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;>
        simp [s2, s3, mkHp, setHp3, clearHp3, p0, hmHp1, hmHp2, headAddr_eq_zero]
    · funext a; fin_cases a <;> simp [s2, s3, mkTh, p0, headAddr_eq_zero]
  have h4 : hmStep s3 (.readNext p0) s4 := by
    convert hmStep.readNext_unmarked (s := s3) (p := p0) (key := 20) (prev := 0) (curr := 0)
      (nxt := 1) rfl rfl using 1
    refine HmState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s3, s4, mkHp, setHp3, p0, hmHp0]
    · funext a; fin_cases a <;> simp [s3, s4, mkTh, p0]
  have h5 : hmStep s4 (.validateNext p0) s5 := by
    convert hmStep.validate_ok (s := s4) (p := p0) (key := 20) (prev := 0) (curr := 0)
      (nxt := 1) rfl rfl using 1
    refine HmState.ext rfl ?_ ?_
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s4, s5, mkHp, setHp3, p0, hmHp1, hmHp2]
    · funext a; fin_cases a <;> simp [s4, s5, mkTh, p0]
  have h6 : hmStep s5 (.readNext p0) s6 := by
    convert hmStep.readNext_marked (s := s5) (p := p0) (key := 20) (prev := 0) (curr := 1)
      (nxtOpt := none) rfl rfl using 1
    refine HmState.ext rfl rfl ?_
    funext a; fin_cases a <;> simp [s5, s6, mkTh, p0]
  have h7 : hmStep s6 (.unlinkStep p0) s7 := by
    convert hmStep.unlink_ok_none (s := s6) (p := p0) (key := 20) (prev := 0) (curr := 1)
      rfl rfl rfl using 1
    refine HmState.ext ?_ ?_ ?_
    · funext a; rcases a with _ | _ | a <;>
        simp [s6, s7, mkH, setLiveNext, retireChainHeap, retireSlot, h0_1, h0_0, h1_m, h1_r,
          MarkedPtr.null_eq_unmarked]
    · funext a i; fin_cases a <;> fin_cases i <;> simp [s6, s7, mkHp, clearHp3, p0]
    · funext a; fin_cases a <;> simp [s6, s7, mkTh, p0]
  have hunprot1 : ¬ IsProtected s7.hp 1 := by
    rintro ⟨q, i, hq⟩
    fin_cases q <;> fin_cases i <;> simp [s7, mkHp, p0] at hq
  have h8 : hmStep s7 (.reclaim 1) s8 := by
    convert hmStep.reclaim (s := s7) (addr := 1)
      (nd := ⟨some 10, MarkedPtr.mkMarked none⟩) rfl hunprot1 using 1
    refine HmState.ext ?_ rfl rfl
    funext a; rcases a with _ | _ | a <;> simp [s7, s8, mkH, h1_r, h1_f]
  exact ⟨_, s8,
    LTS.MTr.stepL h1 <| LTS.MTr.stepL h2 <| LTS.MTr.stepL h3 <| LTS.MTr.stepL h4 <|
      LTS.MTr.stepL h5 <| LTS.MTr.stepL h6 <| LTS.MTr.stepL h7 <| LTS.MTr.stepL h8 LTS.MTr.refl,
    rfl, ⟨⟨none, MarkedPtr.null⟩, rfl⟩⟩

end Papers.arxiv_2504_06254
