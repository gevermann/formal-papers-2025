module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.Types
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Multiset.Basic

/-!
# Lazy Mutable Linked Lists and Digital Asset Wallet ADT: Sections 1.8 and 1.9

This module formalizes the mutable linked list (`LList(A)`, `Node(A)`, `ANode(A)`, `nil`, `cons`,
`concat`) of `arXiv:2505.20848` §1.8 (`main.tex:970–1032`) and the digital-asset wallet abstract
data type (`IWallet(X)`, `Ans(X)`, `tokens_imp`, `len`, `newTokens`, `test`) of §1.9
(`main.tex:1033–1114`).

## Main definitions

- `Papers.arxiv_2505_20848.LListHeap`, `RepresentsLList`, `llistConcatLTS`,
  `llistConcatPaperLTS`: Mutable sentinel-terminated linked-list heap and `concat` LTSs.
- `Papers.arxiv_2505_20848.listLen`, `listLenLTS`: Linear length procedure solving the reader
  exercise at `main.tex:1086–1090, 1111`.
- `Papers.arxiv_2505_20848.WalletState`, `WalletAction`, `walletLTS`, `traceAdded`,
  `traceExtracted`: Behavioral LTS and observable token ledgers for `IWallet(X)`.

## Main results

- `Papers.arxiv_2505_20848.llist_concat_correct`, `llist_concat_lazy_head_step`: Repaired
  leak-free `LList.concat` concatenates in place, frees the replaced sentinel (`refCount = 0`),
  and makes $O(1)$ lazy head progress.
- `Papers.arxiv_2505_20848.llist_concat_without_drop_leaks`: Omitting `drop a` at
  `main.tex:1015` leaks the old sentinel cell (`refCount = 1`, unreachable).
- `Papers.arxiv_2505_20848.listLen_correct`, `listLenLTS_correct`: Exact linear length without
  duplicating or discarding elements.
- `Papers.arxiv_2505_20848.wallet_token_conservation`, `wallet_action_ledger`,
  `wallet_count_exact`, `wallet_get_none_iff_empty`, `wallet_no_double_spend`,
  `wallet_test_behavior`: Strict linear conservation of digital tokens.
-/

public section

namespace Papers.arxiv_2505_20848

universe u

open Cslib

/-! ### Section 1.8: Lazy Mutable Linked Lists `LList(A)` (`main.tex:970–1032`) -/

/-- One-step inductive unfolding of `LList(A)` (`main.tex:979–984`) yields a mutable cell storing an
affine `Node(A)`. -/
theorem llistTy_unfold (a : SessTy) :
    SessTy.unfoldMu (.state (.affine (.choice [
      ("Nil", .close),
      ("Next", .send (.affine (SessTy.shift 0 1 a)) (.tvar 0))
    ]))) =
    .state (.affine (.choice [
      ("Nil", .close),
      ("Next", .send (.affine (SessTy.substTy 0 (llistTy a) (SessTy.shift 0 1 a))) (llistTy a))
    ])) := by
  rfl

/-- Heap address of a mutable `LList(A)` cell (`main.tex:972–984`). -/
abbrev CellId := ℕ

/-- Node payload stored inside an `LList(A)` cell (`Node(A)`, `main.tex:980–984`). -/
inductive LNodeVal (α : Type u) : Type u where
  /-- `#Nil : close` tail sentinel node. -/
  | nil
  /-- `#Next : pair affine A; LList(A)` interior node pointing to successor cell `tail`. -/
  | next (val : α) (tail : CellId)
deriving DecidableEq, Repr

/-- Mutable memory cell storing an affine `Node(A)` with lock state and reference count. -/
@[ext]
structure LCell (α : Type u) : Type u where
  /-- `some v` when the cell is unlocked with payload `v`; `none` when taken (`take`). -/
  payload : Option (LNodeVal α)
  /-- Dynamic reference count (`0` means deallocated by `drop`). -/
  refCount : ℕ
deriving DecidableEq, Repr

/-- Heap mapping cell identifiers to allocated mutable `LList(A)` cells. -/
abbrev LListHeap (α : Type u) := CellId → Option (LCell α)

/-- Pointwise update of cell `p` in heap `h`. -/
@[expose] def LListHeap.set {α : Type u} (h : LListHeap α) (p : CellId) (c : LCell α) :
    LListHeap α :=
  Function.update h p (some c)

/-- Looking up the updated address returns the newly stored cell. -/
@[simp]
theorem LListHeap.set_self {α : Type u} (h : LListHeap α) (p : CellId) (c : LCell α) :
    (h.set p c) p = some c := by
  simp [LListHeap.set]

/-- Looking up a different address leaves the heap unchanged. -/
@[simp]
theorem LListHeap.set_of_ne {α : Type u} (h : LListHeap α) {p q : CellId} (c : LCell α)
    (hne : q ≠ p) : (h.set p c) q = h q := by
  simp [LListHeap.set, hne]

/-- Pointwise lookup after `LListHeap.set`. -/
theorem LListHeap.set_apply {α : Type u} (h : LListHeap α) (p q : CellId) (c : LCell α) :
    (h.set p c) q = if q = p then some c else h q :=
  Function.update_apply h p (some c) q

/-- `RepresentsLList h p xs addrs` asserts that starting from cell `p` in heap `h`, following
`#Next` pointers traverses an acyclic chain of unlocked singly-owned (`refCount = 1`) cells `addrs`
storing `xs` and ending at a `#Nil` sentinel cell (`main.tex:972–1001`). -/
inductive RepresentsLList {α : Type u} (h : LListHeap α) :
    CellId → List α → List CellId → Prop where
  /-- Tail sentinel `#Nil` cell at address `p` with `refCount = 1`. -/
  | nil {p : CellId} (hc : h p = some ⟨some .nil, 1⟩) :
      RepresentsLList h p [] [p]
  /-- `#Next` cell at `p` holding `(val, tail)` with `p ∉ rest` (acyclicity). -/
  | cons {p tail : CellId} {v : α} {xs : List α} {rest : List CellId}
      (hc : h p = some ⟨some (.next v tail), 1⟩)
      (hnotmem : p ∉ rest)
      (htail : RepresentsLList h tail xs rest) :
      RepresentsLList h p (v :: xs) (p :: rest)

/-- Every well-formed sentinel-terminated `LList` occupies at least one cell (its sentinel). -/
theorem RepresentsLList.addrs_ne_nil {α : Type u} {h : LListHeap α} {p : CellId}
    {xs : List α} {addrs : List CellId} (hr : RepresentsLList h p xs addrs) :
    addrs ≠ [] := by
  cases hr <;> simp

/-- Updating a heap cell outside `addrs` preserves `RepresentsLList`. -/
theorem RepresentsLList.set_of_notMem {α : Type u} {h : LListHeap α} {p q : CellId}
    {c : LCell α} {xs : List α} {addrs : List CellId}
    (hr : RepresentsLList h p xs addrs) (hq : q ∉ addrs) :
    RepresentsLList (h.set q c) p xs addrs := by
  induction hr with
  | @nil p' hc =>
    have hne : p' ≠ q := fun heq => hq (by simp [heq])
    exact .nil (by simp [LListHeap.set, Function.update_of_ne hne, hc])
  | @cons p' tail v xs' rest hc hnm _ ih =>
    have hne : p' ≠ q := fun heq => hq (by simp [heq])
    have hq' : q ∉ rest := fun hm => hq (List.mem_cons_of_mem _ hm)
    exact .cons (by simp [LListHeap.set, Function.update_of_ne hne, hc]) hnm (ih hq')

/-- Execution state of mutable in-place `concat<A>(a, b, ab)` (`main.tex:1012–1020`). -/
inductive LConcatState (α : Type u) : Type u where
  /-- Downward traversal following `#Next` pointers via `take`, pushing `(cell, val)` frames. -/
  | down (heap : LListHeap α) (cur b : CellId) (frames : List (CellId × α))
  /-- Upward reconstruction restoring each taken frame via `put cell (cons val res)`. -/
  | up (heap : LListHeap α) (res : CellId) (frames : List (CellId × α))
  /-- Terminated with resulting head cell `res` on heap `heap`. -/
  | done (heap : LListHeap α) (res : CellId)

/-- Observable micro-steps of mutable `LList.concat`. -/
inductive LConcatAction (α : Type u) : Type u where
  /-- `take cur(node)` on `#Next`, locking `cur` and recursing on `tail`. -/
  | takeNext (cell : CellId) (val : α)
  /-- `take cur(node)` on `#Nil`, putting `#Nil` back and dropping/retaining `cur`. -/
  | takeNil (cell : CellId)
  /-- `put cell (cons val res)` while unwinding recursion. -/
  | putCons (cell : CellId) (val : α)
  /-- `fwd a ab` / `fwd b ab` delivering the final `LList(A)` head pointer. -/
  | finish (res : CellId)
deriving DecidableEq, Repr

/-- Leak-free step relation of `LList.concat` (repairing `main.tex:1015` by executing
`wait node; put a(nil); drop a; fwd b ab` on `#Nil`). -/
inductive LConcatStep {α : Type u} :
    LConcatState α → LConcatAction α → LConcatState α → Prop where
  /-- `#Next`: `take cur(node); node -> val; recurse on tail`. -/
  | takeNext (h : LListHeap α) (cur tail b : CellId) (v : α) (rc : ℕ)
      (frames : List (CellId × α))
      (hc : h cur = some ⟨some (.next v tail), rc⟩) :
      LConcatStep (.down h cur b frames) (.takeNext cur v)
        (.down (h.set cur ⟨none, rc⟩) tail b ((cur, v) :: frames))
  /-- Repaired `#Nil`: `wait node; put cur(nil); drop cur; fwd b ab`. -/
  | takeNilDrop (h : LListHeap α) (cur b : CellId) (rc : ℕ) (frames : List (CellId × α))
      (hc : h cur = some ⟨some .nil, rc⟩) (hpos : rc ≥ 1) :
      LConcatStep (.down h cur b frames) (.takeNil cur)
        (.up (h.set cur ⟨some .nil, rc - 1⟩) b frames)
  /-- Unwinding: `put cell (cons val res)`. -/
  | putCons (h : LListHeap α) (cell res : CellId) (v : α) (rc : ℕ)
      (frames : List (CellId × α))
      (hc : h cell = some ⟨none, rc⟩) :
      LConcatStep (.up h res ((cell, v) :: frames)) (.putCons cell v)
        (.up (h.set cell ⟨some (.next v res), rc⟩) cell frames)
  /-- Returning the head cell `res`. -/
  | finish (h : LListHeap α) (res : CellId) :
      LConcatStep (.up h res []) (.finish res) (.done h res)

/-- Leak-free mutable `LList.concat` LTS. -/
@[expose] def llistConcatLTS (α : Type u) : LTS (LConcatState α) (LConcatAction α) where
  Tr := LConcatStep

/-- Source-verbatim step relation of `LList.concat` (`main.tex:1015`), where `#Nil` executes
`put a(n.nil<A>(n)); fwd b ab` without `drop a` (preserving `refCount`). -/
inductive LConcatPaperStep {α : Type u} :
    LConcatState α → LConcatAction α → LConcatState α → Prop where
  /-- `#Next`: `take cur(node); node -> val; recurse on tail`. -/
  | takeNext (h : LListHeap α) (cur tail b : CellId) (v : α) (rc : ℕ)
      (frames : List (CellId × α))
      (hc : h cur = some ⟨some (.next v tail), rc⟩) :
      LConcatPaperStep (.down h cur b frames) (.takeNext cur v)
        (.down (h.set cur ⟨none, rc⟩) tail b ((cur, v) :: frames))
  /-- Verbatim `main.tex:1015` `#Nil`: `put a(n.nil<A>(n)); fwd b ab` (omits `drop a`). -/
  | takeNilNoDrop (h : LListHeap α) (cur b : CellId) (rc : ℕ) (frames : List (CellId × α))
      (hc : h cur = some ⟨some .nil, rc⟩) :
      LConcatPaperStep (.down h cur b frames) (.takeNil cur)
        (.up (h.set cur ⟨some .nil, rc⟩) b frames)
  /-- Unwinding: `put cell (cons val res)`. -/
  | putCons (h : LListHeap α) (cell res : CellId) (v : α) (rc : ℕ)
      (frames : List (CellId × α))
      (hc : h cell = some ⟨none, rc⟩) :
      LConcatPaperStep (.up h res ((cell, v) :: frames)) (.putCons cell v)
        (.up (h.set cell ⟨some (.next v res), rc⟩) cell frames)
  /-- Returning the head cell `res`. -/
  | finish (h : LListHeap α) (res : CellId) :
      LConcatPaperStep (.up h res []) (.finish res) (.done h res)

/-- Source-verbatim `LList.concat` LTS matching `main.tex:1015`. -/
@[expose] def llistConcatPaperLTS (α : Type u) : LTS (LConcatState α) (LConcatAction α) where
  Tr := LConcatPaperStep

private theorem mtr_append {S L : Type*} {lts : LTS S L} {s₁ s₂ s₃ : S} {μs₁ μs₂ : List L}
    (h₁ : lts.MTr s₁ μs₁ s₂) (h₂ : lts.MTr s₂ μs₂ s₃) :
    lts.MTr s₁ (μs₁ ++ μs₂) s₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | stepL hstep _ ih => exact .stepL hstep (ih h₂)

private theorem llist_concat_aux {α : Type u} (xs : List α) {h : LListHeap α} {a b : CellId}
    {ys : List α} {addrsA addrsB : List CellId}
    (hA : RepresentsLList h a xs addrsA) (hB : RepresentsLList h b ys addrsB)
    (hdisj : addrsA.Disjoint addrsB) (frames : List (CellId × α)) :
    ∃ μs h' res,
      (llistConcatLTS α).MTr (.down h a b frames) μs (.up h' res frames) ∧
      μs.length = 2 * xs.length + 1 ∧
      RepresentsLList h' res (xs ++ ys) (addrsA.dropLast ++ addrsB) ∧
      h' (addrsA.getLast hA.addrs_ne_nil) = some ⟨some .nil, 0⟩ ∧
      (∀ q, q ∉ addrsA → h' q = h q) := by
  induction xs generalizing h a addrsA frames with
  | nil =>
    cases hA with
    | nil hc =>
      refine ⟨[.takeNil a], h.set a ⟨some .nil, 0⟩, b,
        .stepL (LConcatStep.takeNilDrop h a b 1 frames hc (Nat.le_refl 1)) .refl,
        rfl, ?_, ?_, ?_⟩
      · have hp_notB : a ∉ addrsB := fun hm => hdisj (by simp) hm
        simpa using hB.set_of_notMem hp_notB
      · simp [LListHeap.set]
      · intro q hq
        have hne : q ≠ a := fun heq => hq (by simp [heq])
        simp [LListHeap.set, Function.update_of_ne hne]
  | cons v xs' ih =>
    cases hA with
    | @cons _ tail _ _ rest hc hnm htail =>
      let h₁ := h.set a ⟨none, 1⟩
      have hp_notB : a ∉ addrsB := fun hm => hdisj (by simp) hm
      have hdisj' : rest.Disjoint addrsB := fun x hx => hdisj (List.mem_cons_of_mem _ hx)
      have htail₁ : RepresentsLList h₁ tail xs' rest := htail.set_of_notMem hnm
      have hB₁ : RepresentsLList h₁ b ys addrsB := hB.set_of_notMem hp_notB
      obtain ⟨μs₁, h₂, resTail, htr₁, hlen₁, hrep₂, hsent₂, hframe₂⟩ :=
        ih htail₁ hB₁ hdisj' ((a, v) :: frames)
      have hp_h₂ : h₂ a = some ⟨none, 1⟩ := by
        rw [hframe₂ a hnm]; simp [h₁, LListHeap.set]
      let h₃ := h₂.set a ⟨some (.next v resTail), 1⟩
      have hput : (llistConcatLTS α).Tr (.up h₂ resTail ((a, v) :: frames)) (.putCons a v)
          (.up h₃ a frames) := LConcatStep.putCons h₂ a resTail v 1 frames hp_h₂
      have htr_down : (llistConcatLTS α).MTr (.down h a b frames)
          (.takeNext a v :: (μs₁ ++ [.putCons a v])) (.up h₃ a frames) :=
        .stepL (LConcatStep.takeNext h a tail b v 1 frames hc)
          (mtr_append htr₁ (.stepL hput .refl))
      have hne_rest : rest ≠ [] := htail.addrs_ne_nil
      have hp_not_drop : a ∉ rest.dropLast ++ addrsB := by
        simp only [List.mem_append, not_or]
        exact ⟨fun hm => hnm (List.dropLast_subset rest hm), hp_notB⟩
      have hrep₃ : RepresentsLList h₃ a (v :: (xs' ++ ys)) (a :: (rest.dropLast ++ addrsB)) :=
        .cons (by simp [h₃, LListHeap.set]) hp_not_drop (hrep₂.set_of_notMem hp_not_drop)
      have hlast_eq : (a :: rest).getLast (by simp) = rest.getLast hne_rest :=
        List.getLast_cons hne_rest
      have hlast_ne_p : rest.getLast hne_rest ≠ a := fun heq =>
        hnm (heq ▸ List.getLast_mem hne_rest)
      have hdrop_eq : (a :: rest).dropLast = a :: rest.dropLast := by
        cases rest with
        | nil => exact absurd rfl hne_rest
        | cons r rs => rfl
      refine ⟨.takeNext a v :: (μs₁ ++ [.putCons a v]), h₃, a, htr_down, ?_, ?_, ?_, ?_⟩
      · simp [hlen₁]; omega
      · simpa [hdrop_eq] using hrep₃
      · rw [hlast_eq]; simp [h₃, LListHeap.set, Function.update_of_ne hlast_ne_p, hsent₂]
      · intro q hq
        have hqp : q ≠ a := fun heq => hq (by simp [heq])
        have hqr : q ∉ rest := fun hm => hq (List.mem_cons_of_mem _ hm)
        simp [h₃, LListHeap.set, Function.update_of_ne hqp, hframe₂ q hqr, h₁]

/-- §1.8 (`main.tex:1012–1032`): **Correctness and memory safety of repaired `LList.concat`**.
Given disjoint well-formed sentinel-terminated mutable lists `a` (`xs`) and `b` (`ys`), leak-free
`concat` terminates in `2 * xs.length + 2` steps, producing a well-formed list representing
`xs ++ ys`, deallocating the replaced sentinel of `a` (`refCount = 0`), and leaving all other cells
untouched. -/
theorem llist_concat_correct {α : Type u} {h : LListHeap α} {a b : CellId}
    {xs ys : List α} {addrsA addrsB : List CellId}
    (hA : RepresentsLList h a xs addrsA) (hB : RepresentsLList h b ys addrsB)
    (hdisj : addrsA.Disjoint addrsB) :
    ∃ μs h' res,
      (llistConcatLTS α).MTr (.down h a b []) μs (.done h' res) ∧
      μs.length = 2 * xs.length + 2 ∧
      RepresentsLList h' res (xs ++ ys) (addrsA.dropLast ++ addrsB) ∧
      h' (addrsA.getLast hA.addrs_ne_nil) = some ⟨some .nil, 0⟩ ∧
      (∀ q, q ∉ addrsA → h' q = h q) := by
  obtain ⟨μs, h', res, htr, hlen, hrep, hsent, hframe⟩ := llist_concat_aux xs hA hB hdisj []
  have hfin : (llistConcatLTS α).Tr (.up h' res []) (.finish res) (.done h' res) :=
    LConcatStep.finish h' res
  refine ⟨μs ++ [.finish res], h', res, mtr_append htr (.stepL hfin .refl),
    by simp [hlen], hrep, hsent, hframe⟩

/-- §1.8 (`main.tex:1030`): **Lazy $O(1)$ head step**. For any well-formed `LList(A)` `a`, the
first demand on `concat(a, b, ab)` completes in a single cell step (`takeNil` forwarding `b` when
`a` is empty, or `takeNext` exposing the first element `val` and thunking the tail). -/
theorem llist_concat_lazy_head_step {α : Type u} {h : LListHeap α} {a b : CellId}
    {xs : List α} {addrsA : List CellId} (hA : RepresentsLList h a xs addrsA) :
    ∃ act s', (llistConcatLTS α).Tr (.down h a b []) act s' := by
  cases hA with
  | nil hc => exact ⟨.takeNil a, _, LConcatStep.takeNilDrop h a b 1 [] hc (Nat.le_refl 1)⟩
  | cons hc _ _ => exact ⟨.takeNext a _, _, LConcatStep.takeNext h a _ b _ 1 [] hc⟩

private theorem llist_concat_paper_aux {α : Type u} (xs : List α) {h : LListHeap α}
    {a b : CellId} {ys : List α} {addrsA addrsB : List CellId}
    (hA : RepresentsLList h a xs addrsA) (hB : RepresentsLList h b ys addrsB)
    (hdisj : addrsA.Disjoint addrsB) (frames : List (CellId × α)) :
    ∃ μs h' res,
      (llistConcatPaperLTS α).MTr (.down h a b frames) μs (.up h' res frames) ∧
      RepresentsLList h' res (xs ++ ys) (addrsA.dropLast ++ addrsB) ∧
      h' (addrsA.getLast hA.addrs_ne_nil) = some ⟨some .nil, 1⟩ ∧
      addrsA.getLast hA.addrs_ne_nil ∉ addrsA.dropLast ++ addrsB ∧
      (∀ q, q ∉ addrsA → h' q = h q) := by
  induction xs generalizing h a addrsA frames with
  | nil =>
    cases hA with
    | nil hc =>
      have hp_notB : a ∉ addrsB := fun hm => hdisj (by simp) hm
      refine ⟨[.takeNil a], h.set a ⟨some .nil, 1⟩, b,
        .stepL (LConcatPaperStep.takeNilNoDrop h a b 1 frames hc) .refl,
        by simpa using hB.set_of_notMem hp_notB,
        by simp [LListHeap.set], by simpa using hp_notB, ?_⟩
      intro q hq
      have hne : q ≠ a := fun heq => hq (by simp [heq])
      simp [LListHeap.set, Function.update_of_ne hne]
  | cons v xs' ih =>
    cases hA with
    | @cons _ tail _ _ rest hc hnm htail =>
      let h₁ := h.set a ⟨none, 1⟩
      have hp_notB : a ∉ addrsB := fun hm => hdisj (by simp) hm
      have hdisj' : rest.Disjoint addrsB := fun x hx => hdisj (List.mem_cons_of_mem _ hx)
      have htail₁ : RepresentsLList h₁ tail xs' rest := htail.set_of_notMem hnm
      have hB₁ : RepresentsLList h₁ b ys addrsB := hB.set_of_notMem hp_notB
      obtain ⟨μs₁, h₂, resTail, htr₁, hrep₂, hsent₂, hnotmem₂, hframe₂⟩ :=
        ih htail₁ hB₁ hdisj' ((a, v) :: frames)
      have hp_h₂ : h₂ a = some ⟨none, 1⟩ := by
        rw [hframe₂ a hnm]; simp [h₁, LListHeap.set]
      let h₃ := h₂.set a ⟨some (.next v resTail), 1⟩
      have hput : (llistConcatPaperLTS α).Tr (.up h₂ resTail ((a, v) :: frames)) (.putCons a v)
          (.up h₃ a frames) := LConcatPaperStep.putCons h₂ a resTail v 1 frames hp_h₂
      have hne_rest : rest ≠ [] := htail.addrs_ne_nil
      have hp_not_drop : a ∉ rest.dropLast ++ addrsB := by
        simp only [List.mem_append, not_or]
        exact ⟨fun hm => hnm (List.dropLast_subset rest hm), hp_notB⟩
      have hlast_eq : (a :: rest).getLast (by simp) = rest.getLast hne_rest :=
        List.getLast_cons hne_rest
      have hlast_ne_p : rest.getLast hne_rest ≠ a := fun heq =>
        hnm (heq ▸ List.getLast_mem hne_rest)
      have hdrop_eq : (a :: rest).dropLast = a :: rest.dropLast := by
        cases rest with
        | nil => exact absurd rfl hne_rest
        | cons r rs => rfl
      refine ⟨.takeNext a v :: (μs₁ ++ [.putCons a v]), h₃, a,
        .stepL (LConcatPaperStep.takeNext h a tail b v 1 frames hc)
          (mtr_append htr₁ (.stepL hput .refl)),
        ?_, ?_, ?_, ?_⟩
      · simpa [hdrop_eq] using
          RepresentsLList.cons (by simp [LListHeap.set]) hp_not_drop
            (hrep₂.set_of_notMem hp_not_drop)
      · rw [hlast_eq]; simp [h₃, LListHeap.set, Function.update_of_ne hlast_ne_p, hsent₂]
      · rw [hlast_eq, hdrop_eq]
        simp only [List.cons_append, List.mem_cons, not_or]
        exact ⟨hlast_ne_p, hnotmem₂⟩
      · intro q hq
        have hqp : q ≠ a := fun heq => hq (by simp [heq])
        have hqr : q ∉ rest := fun hm => hq (List.mem_cons_of_mem _ hm)
        simp [h₃, LListHeap.set, Function.update_of_ne hqp, hframe₂ q hqr, h₁]

/-- §1.8 (`main.tex:1015`, Formalization Note): **Memory-leak counterexample for verbatim
`LList.concat`**. Because `main.tex:1015` writes `| #Nil: put a(n.nil<A>(n)); fwd b ab` without
`drop a`, the old sentinel cell `s := addrsA.getLast _` remains allocated with `refCount = 1 > 0`
despite being unreachable from the returned list `res`. -/
theorem llist_concat_without_drop_leaks {α : Type u} {h : LListHeap α} {a b : CellId}
    {xs ys : List α} {addrsA addrsB : List CellId}
    (hA : RepresentsLList h a xs addrsA) (hB : RepresentsLList h b ys addrsB)
    (hdisj : addrsA.Disjoint addrsB) :
    ∃ μs h' res,
      (llistConcatPaperLTS α).MTr (.down h a b []) μs (.done h' res) ∧
      RepresentsLList h' res (xs ++ ys) (addrsA.dropLast ++ addrsB) ∧
      let leaked := addrsA.getLast hA.addrs_ne_nil
      leaked ∉ addrsA.dropLast ++ addrsB ∧ h' leaked = some ⟨some .nil, 1⟩ := by
  obtain ⟨μs, h', res, htr, hrep, hsent, hnotmem, _⟩ := llist_concat_paper_aux xs hA hB hdisj []
  have hfin : (llistConcatPaperLTS α).Tr (.up h' res []) (.finish res) (.done h' res) :=
    LConcatPaperStep.finish h' res
  exact ⟨μs ++ [.finish res], h', res, mtr_append htr (.stepL hfin .refl),
    hrep, hnotmem, hsent⟩

/-- Non-vacuity witness for §1.8: concatenating `[1]` (cells `[0, 1]`) with `[2]` (cells `[2, 3]`)
both succeeds leak-free under `llistConcatLTS` (freeing sentinel `1`) and leaks cell `1` under
`llistConcatPaperLTS`. -/
theorem llist_concat_witness :
    let h0 : LListHeap ℤ := fun c => match c with
      | 0 => some ⟨some (.next 1 1), 1⟩
      | 1 => some ⟨some .nil, 1⟩
      | 2 => some ⟨some (.next 2 3), 1⟩
      | 3 => some ⟨some .nil, 1⟩
      | _ => none
    (∃ μs h' res, (llistConcatLTS ℤ).MTr (.down h0 0 2 []) μs (.done h' res) ∧
      RepresentsLList h' res [1, 2] [0, 2, 3] ∧ h' 1 = some ⟨some .nil, 0⟩) ∧
    (∃ μs h' res, (llistConcatPaperLTS ℤ).MTr (.down h0 0 2 []) μs (.done h' res) ∧
      RepresentsLList h' res [1, 2] [0, 2, 3] ∧ 1 ∉ ([0, 2, 3] : List CellId) ∧
      h' 1 = some ⟨some .nil, 1⟩) := by
  intro h0
  have hA : RepresentsLList h0 0 [1] [0, 1] :=
    .cons rfl (by decide) (.nil rfl)
  have hB : RepresentsLList h0 2 [2] [2, 3] :=
    .cons rfl (by decide) (.nil rfl)
  have hdisj : ([0, 1] : List CellId).Disjoint [2, 3] := by
    intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> cases h
  constructor
  · obtain ⟨μs, h', res, htr, _, hrep, hsent, _⟩ := llist_concat_correct hA hB hdisj
    exact ⟨μs, h', res, htr, hrep, hsent⟩
  · obtain ⟨μs, h', res, htr, hrep, hnm, hsent⟩ := llist_concat_without_drop_leaks hA hB hdisj
    exact ⟨μs, h', res, htr, hrep, hnm, hsent⟩

/-! ### Section 1.9: Digital Asset Wallet ADT `IWallet(X)` (`main.tex:1033–1114`) -/

/-- One-step co-inductive unfolding of `IWallet(X)` (`main.tex:1040–1054`). -/
theorem iWalletTy_unfold (x : SessTy) :
    SessTy.unfoldNu (.offer [
      ("Count", .send (.bang lintTy) (.tvar 0)),
      ("Add", .recv (SessTy.shift 0 1 x).dual (.tvar 0)),
      ("Get", .choice [
        ("Some", .send (SessTy.shift 0 1 x) (.tvar 0)),
        ("None", .close)
      ])
    ]) =
    .offer [
      ("Count", .send (.bang lintTy) (iWalletTy x)),
      ("Add", .recv (SessTy.substTy 0 (iWalletTy x) (SessTy.shift 0 1 x).dual) (iWalletTy x)),
      ("Get", .choice [
        ("Some", .send (SessTy.substTy 0 (iWalletTy x) (SessTy.shift 0 1 x)) (iWalletTy x)),
        ("None", .close)
      ])
    ] := by
  rfl

/-- §1.9 reader exercise (`main.tex:1086–1090, 1111`): linear `len<A>(a : ~List(A), ao : pair
List(A); !lint)` traversing and reconstructing `a` without copying or discarding any token. -/
@[expose] def listLen {α : Type u} : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let (xs', n) := listLen xs
    (x :: xs', n + 1)

/-- §1.9 (`main.tex:1111`): `listLen` returns the exact original linear list together with its
length, preserving every element linearly without duplication or loss. -/
theorem listLen_correct {α : Type u} (xs : List α) :
    listLen xs = (xs, xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listLen, ih]

/-- Session-level state of linear `len<A>(a, ao)` (`main.tex:1086–1090`). -/
inductive ListLenState (α : Type u) : Type u where
  /-- Deconstructing `a`, holding already-unpacked elements in `revPrefix` to reconstruct. -/
  | deconstruct (rest revPrefix : List α)
  /-- Reconstructing the output `List(A)` while carrying the counted length `n`. -/
  | reconstruct (revPrefix built : List α) (n : ℕ)
  /-- Completed `ao` output `(xs, n)`. -/
  | done (res : List α) (n : ℕ)
deriving DecidableEq, Repr

/-- Single linear session step of `len<A>`. -/
inductive ListLenStep {α : Type u} : ListLenState α → Unit → ListLenState α → Prop where
  /-- `#Cons: a -> x; recurse`. -/
  | pop (x : α) (rest revPrefix : List α) :
      ListLenStep (.deconstruct (x :: rest) revPrefix) () (.deconstruct rest (x :: revPrefix))
  /-- `#Nil: wait a; nil(r); begin reconstruction with length 0`. -/
  | hitNil (revPrefix : List α) :
      ListLenStep (.deconstruct [] revPrefix) () (.reconstruct revPrefix [] 0)
  /-- `cons(x, r, r'); increment length`. -/
  | push (x : α) (revPrefix built : List α) (n : ℕ) :
      ListLenStep (.reconstruct (x :: revPrefix) built n) ()
        (.reconstruct revPrefix (x :: built) (n + 1))
  /-- Emit `(built, n)` on `ao`. -/
  | finish (built : List α) (n : ℕ) :
      ListLenStep (.reconstruct [] built n) () (.done built n)

/-- Session LTS for the linear `len<A>` procedure (`main.tex:1086–1090, 1111`). -/
@[expose] def listLenLTS (α : Type u) : LTS (ListLenState α) Unit where
  Tr := ListLenStep

private theorem listLenLTS_deconstruct {α : Type u} (xs revPrefix : List α) :
    ∃ μs, (listLenLTS α).MTr (.deconstruct xs revPrefix) μs
      (.reconstruct (xs.reverse ++ revPrefix) [] 0) ∧ μs.length = xs.length + 1 := by
  induction xs generalizing revPrefix with
  | nil => exact ⟨[()], .stepL (ListLenStep.hitNil revPrefix) .refl, rfl⟩
  | cons x xs ih =>
    obtain ⟨μs, htr, hlen⟩ := ih (x :: revPrefix)
    refine ⟨() :: μs, .stepL (ListLenStep.pop x xs revPrefix) ?_, by simp [hlen]⟩
    simpa [List.reverse_cons, List.append_assoc] using htr

private theorem listLenLTS_reconstruct {α : Type u} (rev built : List α) (n : ℕ) :
    ∃ μs, (listLenLTS α).MTr (.reconstruct rev built n) μs
      (.done (rev.reverse ++ built) (n + rev.length)) ∧ μs.length = rev.length + 1 := by
  induction rev generalizing built n with
  | nil => exact ⟨[()], .stepL (ListLenStep.finish built n) .refl, rfl⟩
  | cons x rev ih =>
    obtain ⟨μs, htr, hlen⟩ := ih (x :: built) (n + 1)
    refine ⟨() :: μs, .stepL (ListLenStep.push x rev built n) ?_, by simp [hlen]⟩
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using htr

/-- §1.9 (`main.tex:1111`): `listLenLTS` terminates on every linear list `xs` in `2 * xs.length + 2`
steps, returning `(xs, xs.length)` verbatim without copying or discarding elements. -/
theorem listLenLTS_correct {α : Type u} (xs : List α) :
    ∃ μs, (listLenLTS α).MTr (.deconstruct xs []) μs (.done xs xs.length) ∧
      μs.length = 2 * xs.length + 2 := by
  obtain ⟨μs₁, htr₁, hlen₁⟩ := listLenLTS_deconstruct xs []
  obtain ⟨μs₂, htr₂, hlen₂⟩ := listLenLTS_reconstruct xs.reverse [] 0
  refine ⟨μs₁ ++ μs₂, mtr_append (by simpa using htr₁) (by simpa using htr₂), ?_⟩
  simp [hlen₁, hlen₂]; omega

/-- Runtime state of `tokens_imp<X>` (`main.tex:1064–1082`), tracking the encapsulated `List(X)`
together with ghost multisets of deposited and extracted tokens. -/
@[ext]
structure WalletState (α : Type u) : Type u where
  /-- Encapsulated linear representation `st : List(X)`. -/
  held : List α
  /-- Cumulative multiset of tokens deposited via `#Add`. -/
  deposited : Multiset α
  /-- Cumulative multiset of tokens withdrawn via `#Get -> #Some`. -/
  extracted : Multiset α
  /-- `true` after `#Get -> #None; close tm` disposes the empty wallet. -/
  closed : Bool

/-- Observable client-interface actions of `IWallet(X)` (`main.tex:1040–1054`). -/
inductive WalletAction (α : Type u) : Type u where
  /-- `#Count`: returns the current number of held tokens `n`. -/
  | count (n : ℕ)
  /-- `#Add`: deposits linear token `tok`. -/
  | add (tok : α)
  /-- `#Get` on non-empty wallet: returns `#Some tok`. -/
  | getSome (tok : α)
  /-- `#Get` on empty wallet: returns `#None` and closes the wallet. -/
  | getNone
deriving DecidableEq, Repr

/-- Initial empty wallet created by `newTokens` (`main.tex:1092–1095`). -/
@[expose] def newTokensInit (α : Type u) : WalletState α where
  held := []
  deposited := 0
  extracted := 0
  closed := false

/-- Single interface transition of `tokens_imp<X>` (`main.tex:1064–1082`). -/
inductive WalletStep {α : Type u} :
    WalletState α → WalletAction α → WalletState α → Prop where
  /-- `#Count`: calls linear `listLen`, reports `n`, and keeps the reconstructed list `ns`. -/
  | count (s : WalletState α) (hopen : s.closed = false) :
      WalletStep s (.count (listLen s.held).2) { s with held := (listLen s.held).1 }
  /-- `#Add`: receives `tok` and prepends it via `cons`. -/
  | add (s : WalletState α) (tok : α) (hopen : s.closed = false) :
      WalletStep s (.add tok)
        { s with held := tok :: s.held, deposited := tok ::ₘ s.deposited }
  /-- `#Get` (`#Cons`): extracts head token `tok` and sends `#Some tok`. -/
  | getSome (s : WalletState α) (tok : α) (rest : List α)
      (hopen : s.closed = false) (hheld : s.held = tok :: rest) :
      WalletStep s (.getSome tok)
        { s with held := rest, extracted := tok ::ₘ s.extracted }
  /-- `#Get` (`#Nil`): sends `#None` and closes the empty wallet. -/
  | getNone (s : WalletState α) (hopen : s.closed = false) (hempty : s.held = []) :
      WalletStep s .getNone { s with closed := true }

/-- Behavioral LTS of the digital-asset wallet ADT `IWallet(X)` (`main.tex:1033–1114`). -/
@[expose] def walletLTS (α : Type u) : LTS (WalletState α) (WalletAction α) where
  Tr := WalletStep

/-- Multiset of tokens deposited along an observable `IWallet(X)` action trace. -/
@[expose] def traceAdded {α : Type u} : List (WalletAction α) → Multiset α
  | [] => 0
  | .add tok :: rest => tok ::ₘ traceAdded rest
  | _ :: rest => traceAdded rest

/-- Multiset of tokens extracted along an observable `IWallet(X)` action trace. -/
@[expose] def traceExtracted {α : Type u} : List (WalletAction α) → Multiset α
  | [] => 0
  | .getSome tok :: rest => tok ::ₘ traceExtracted rest
  | _ :: rest => traceExtracted rest

/-- Structural token-conservation invariant for `walletLTS α`. -/
def WalletInv {α : Type u} (s : WalletState α) : Prop :=
  s.deposited = (s.held : Multiset α) + s.extracted ∧
  (s.closed = true → s.held = [])

/-- `WalletInv` is a single-step invariant of `walletLTS α`. -/
theorem wallet_inv_tr (α : Type u) : (walletLTS α).TrInv WalletInv := by
  intro s a s' hstep ⟨hcons, hcl⟩
  cases hstep with
  | count _ =>
    rw [listLen_correct]
    exact ⟨hcons, hcl⟩
  | add tok hopen =>
    refine ⟨?_, fun h => by simp [hopen] at h⟩
    dsimp only
    rw [hcons]
    exact (Multiset.cons_add tok (s.held : Multiset α) s.extracted).symm
  | getSome tok rest hopen hheld =>
    refine ⟨?_, fun h => by simp [hopen] at h⟩
    dsimp only
    rw [hheld] at hcons
    exact hcons.trans ((Multiset.cons_add tok (rest : Multiset α) s.extracted).trans
      (Multiset.add_cons tok (rest : Multiset α) s.extracted).symm)
  | getNone _ hempty =>
    exact ⟨hcons, fun _ => hempty⟩

/-- §1.9 (`main.tex:1112`): **Digital-asset conservation**. Across every reachable state from
`newTokens`, the multiset of deposited tokens equals the multiset of currently held tokens plus
extracted tokens; once closed via `#None`, all deposited tokens have been extracted with zero
duplication, forgery, erasure, or loss. -/
theorem wallet_token_conservation {α : Type u} (μs : List (WalletAction α)) (s : WalletState α)
    (hreach : (walletLTS α).MTr (newTokensInit α) μs s) :
    s.deposited = (s.held : Multiset α) + s.extracted ∧
    (s.closed = true → s.held = [] ∧ s.extracted = s.deposited) := by
  have hinv := (walletLTS α).mtrInv_of_trInv (wallet_inv_tr α) (newTokensInit α) μs s hreach
    ⟨by simp [newTokensInit], fun h => by simp [newTokensInit] at h⟩
  refine ⟨hinv.1, fun hc => ?_⟩
  have he := hinv.2 hc
  refine ⟨he, ?_⟩
  rw [hinv.1, he]
  simp

private theorem wallet_trace_balance_aux {α : Type u} {s₁ s₂ : WalletState α}
    {μs : List (WalletAction α)} (htr : (walletLTS α).MTr s₁ μs s₂) :
    s₂.deposited = s₁.deposited + traceAdded μs ∧
    s₂.extracted = s₁.extracted + traceExtracted μs := by
  induction htr with
  | refl => simp [traceAdded, traceExtracted]
  | stepL hstep _ ih =>
    rcases ih with ⟨hd, he⟩
    cases hstep with
    | count _ =>
      simpa [traceAdded, traceExtracted] using And.intro hd he
    | add tok _ =>
      refine ⟨?_, by simpa [traceExtracted] using he⟩
      simpa [traceAdded, Multiset.cons_add, Multiset.add_cons] using hd
    | getSome tok rest _ _ =>
      refine ⟨by simpa [traceAdded] using hd, ?_⟩
      simpa [traceExtracted, Multiset.cons_add, Multiset.add_cons] using he
    | getNone _ _ =>
      simpa [traceAdded, traceExtracted] using And.intro hd he

/-- §1.9 (`main.tex:1112`): **Observable trace ledger conservation**. Purely in terms of the
external `IWallet(X)` interaction trace `μs`, `traceAdded μs = (s.held : Multiset α) +
traceExtracted μs`, and if the wallet closes, `traceExtracted μs = traceAdded μs`. -/
theorem wallet_action_ledger {α : Type u} (μs : List (WalletAction α)) (s : WalletState α)
    (hreach : (walletLTS α).MTr (newTokensInit α) μs s) :
    traceAdded μs = (s.held : Multiset α) + traceExtracted μs ∧
    (s.closed = true → traceExtracted μs = traceAdded μs) := by
  obtain ⟨hcons, hcl⟩ := wallet_token_conservation μs s hreach
  obtain ⟨hd, he⟩ := wallet_trace_balance_aux hreach
  simp only [newTokensInit, Multiset.zero_add] at hd he
  rw [← hd, ← he]
  exact ⟨hcons, fun hc => (hcl hc).2⟩

/-- §1.9 (`main.tex:1067–1070`): `#Count` always returns the exact length of `s.held` without
mutating the wallet state. -/
theorem wallet_count_exact {α : Type u} {s s' : WalletState α} {n : ℕ}
    (htr : (walletLTS α).Tr s (.count n) s') :
    n = s.held.length ∧ s' = s := by
  cases htr with
  | count _ =>
    rw [listLen_correct]
    exact ⟨rfl, rfl⟩

/-- §1.9 (`main.tex:1059–1060`): `#Get` returns `#None` and closes the wallet if and only if the
wallet is open and empty. -/
theorem wallet_get_none_iff_empty {α : Type u} (s : WalletState α) :
    (∃ s', (walletLTS α).Tr s .getNone s') ↔ s.closed = false ∧ s.held = [] := by
  constructor
  · rintro ⟨s', htr⟩
    cases htr with
    | getNone hopen hempty => exact ⟨hopen, hempty⟩
  · rintro ⟨hopen, hempty⟩
    exact ⟨{ s with closed := true }, WalletStep.getNone s hopen hempty⟩

/-- §1.9 (`main.tex:1112`): **No double spending**. Along any trace from `newTokens`, no token
`tok` can be extracted more times than it was deposited (and extracting a uniquely deposited token
leaves zero copies in `s.held`). -/
theorem wallet_no_double_spend {α : Type u} [DecidableEq α] (μs : List (WalletAction α))
    (s : WalletState α) (hreach : (walletLTS α).MTr (newTokensInit α) μs s) (tok : α) :
    Multiset.count tok (traceExtracted μs) + s.held.count tok =
      Multiset.count tok (traceAdded μs) := by
  have hled := (wallet_action_ledger μs s hreach).1
  have hcnt := congrArg (Multiset.count tok) hled
  simp only [Multiset.count_add, Multiset.coe_count] at hcnt
  omega

/-- §1.9 (`main.tex:1097–1104`): Concrete client witness for `test(tk : IWallet(lstring))`:
depositing `"NFT@A36D54F89606A"` into `newTokens` and querying `#Count` yields balance `1` while
returning an open wallet holding `["NFT@A36D54F89606A"]`. -/
theorem wallet_test_behavior :
    ∃ s, (walletLTS String).MTr (newTokensInit String)
        [.add "NFT@A36D54F89606A", .count 1] s ∧
      s.held = ["NFT@A36D54F89606A"] ∧ s.closed = false := by
  refine ⟨⟨["NFT@A36D54F89606A"], {"NFT@A36D54F89606A"}, 0, false⟩, ?_, rfl, rfl⟩
  refine .stepL (WalletStep.add (newTokensInit String) "NFT@A36D54F89606A" rfl) ?_
  exact .stepL (WalletStep.count _ rfl) .refl

end Papers.arxiv_2505_20848
