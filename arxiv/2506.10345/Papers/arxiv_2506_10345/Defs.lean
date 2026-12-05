module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Data.Set.Finite.List

/-!
# Core Definitions for Skip Alignments on SBWF-Nets

This module collects the core data types, language definitions, projections, and parallel-swap
equivalence relations for sound block-structured workflow nets (SBWF-nets) and skip alignments
from `arXiv:2506.10345v1` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2506_10345.SBWFNet`, `Papers.arxiv_2506_10345.BlockAddr`,
  `Papers.arxiv_2506_10345.SBWFNet.blockAt`, `Papers.arxiv_2506_10345.SBWFNet.blocks`,
  `Papers.arxiv_2506_10345.SBWFNet.ltrans`, `Papers.arxiv_2506_10345.SBWFNet.strans`,
  `Papers.arxiv_2506_10345.SBWFNet.trans`, `Papers.arxiv_2506_10345.lcaAddr`,
  `Papers.arxiv_2506_10345.AreParallel`, `Papers.arxiv_2506_10345.AreParallelAt`.
* `Papers.arxiv_2506_10345.ModelStep`, `Papers.arxiv_2506_10345.syncCount`,
  `Papers.arxiv_2506_10345.IsInterleaving`, `Papers.arxiv_2506_10345.ExecLangAt`,
  `Papers.arxiv_2506_10345.ExecLang`, `Papers.arxiv_2506_10345.MixLangAt`,
  `Papers.arxiv_2506_10345.MixLang`, `Papers.arxiv_2506_10345.NoLoopSkipCycle`,
  `Papers.arxiv_2506_10345.SkipLangAt`, `Papers.arxiv_2506_10345.SkipLang`.
* `Papers.arxiv_2506_10345.Trace`, `Papers.arxiv_2506_10345.AlignMove`,
  `Papers.arxiv_2506_10345.SkipAlignMove`, `Papers.arxiv_2506_10345.logProj`,
  `Papers.arxiv_2506_10345.modelProj`, `Papers.arxiv_2506_10345.nonSkipProj`,
  `Papers.arxiv_2506_10345.alignLogProj`, `Papers.arxiv_2506_10345.alignModelProj`,
  `Papers.arxiv_2506_10345.IsAlignment`, `Papers.arxiv_2506_10345.IsMixAlignment`,
  `Papers.arxiv_2506_10345.IsSkipAlignment`, `Papers.arxiv_2506_10345.toMixAlignment`.
* `Papers.arxiv_2506_10345.SkipParallelSwapAt`, `Papers.arxiv_2506_10345.SkipParallelPermAt`,
  `Papers.arxiv_2506_10345.SkipParallelPerm`.

## Source correspondence
* `sections/proofs.tex` (Section 4 definitions).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2506_10345

/-! ### 1. SBWF-Nets and Block Tree Structure -/

/-- A sound block-structured workflow net (SBWF-net) over an activity alphabet `A`. -/
inductive SBWFNet (A : Type*) where
  | act (label : A) : SBWFNet A
  | tau : SBWFNet A
  | seq (left right : SBWFNet A) : SBWFNet A
  | xor (left right : SBWFNet A) : SBWFNet A
  | and (left right : SBWFNet A) : SBWFNet A
  | loop (body redo : SBWFNet A) : SBWFNet A
  deriving DecidableEq, Repr

/-- Block address in an SBWF-net (`false` selects `left`/`body`, `true` selects `right`/`redo`). -/
abbrev BlockAddr : Type := List Bool

variable {A : Type*}

/-- Sub-block lookup `N.blockAt p` at block address `p` in an SBWF-net `N`. -/
def SBWFNet.blockAt (N : SBWFNet A) (p : BlockAddr) : Option (SBWFNet A) :=
  match p with
  | [] => some N
  | b :: p =>
    match N, b with
    | .act _, _ | .tau, _ => none
    | .seq L _, false | .xor L _, false | .and L _, false | .loop L _, false => L.blockAt p
    | .seq _ R, true | .xor _ R, true | .and _ R, true | .loop _ R, true => R.blockAt p
termination_by structural p

/-- Root lookup `N.blockAt []` returns `some N`. -/
@[simp, grind =] theorem SBWFNet.blockAt_nil (N : SBWFNet A) : N.blockAt [] = some N := rfl

/-- Sub-block lookup along a concatenated address `p ++ q`. -/
theorem SBWFNet.blockAt_append (N : SBWFNet A) (p q : BlockAddr) :
    N.blockAt (p ++ q) = (N.blockAt p).bind (fun N' ↦ N'.blockAt q) := by
  induction p generalizing N with
  | nil => rfl
  | cons b p ih => cases N <;> cases b <;> first | rfl | exact ih _

/-- Pre-order list of all valid block addresses in an SBWF-net `N`. -/
def SBWFNet.blocks : SBWFNet A → List BlockAddr
  | .act _ | .tau => [[]]
  | .seq L R | .xor L R | .and L R | .loop L R =>
      [] :: (L.blocks.map (false :: ·) ++ R.blocks.map (true :: ·))

/-- An address `p` belongs to `N.blocks` if and only if `(N.blockAt p).isSome = true`. -/
@[simp, grind =] theorem SBWFNet.mem_blocks_iff (N : SBWFNet A) (p : BlockAddr) :
    p ∈ N.blocks ↔ (N.blockAt p).isSome = true := by
  induction N generalizing p with
  | act _ | tau => cases p <;> simp [blocks, blockAt]
  | seq _ _ ihL ihR | xor _ _ ihL ihR | and _ _ ihL ihR | loop _ _ ihL ihR =>
    cases p with
    | nil => simp [blocks, blockAt]
    | cons b _ => cases b <;> simp [blocks, blockAt, ihL, ihR]

/-- Visible transition leaves `N.ltrans` with their activity labels $\ell(t)$. -/
def SBWFNet.ltrans : SBWFNet A → List (BlockAddr × A)
  | .act a => [([], a)]
  | .tau => []
  | .seq L R | .xor L R | .and L R | .loop L R =>
      L.ltrans.map (fun x ↦ (false :: x.1, x.2)) ++ R.ltrans.map (fun x ↦ (true :: x.1, x.2))

/-- A pair `(p, a)` belongs to `N.ltrans` if and only if `N.blockAt p = some (.act a)`. -/
@[simp, grind =] theorem SBWFNet.mem_ltrans_iff (N : SBWFNet A) (p : BlockAddr) (a : A) :
    (p, a) ∈ N.ltrans ↔ N.blockAt p = some (.act a) := by
  induction N generalizing p with
  | act b =>
    cases p with
    | nil =>
      simp only [ltrans, List.mem_singleton, Prod.mk.injEq, true_and, blockAt,
        Option.some.injEq, act.injEq]
      exact ⟨Eq.symm, Eq.symm⟩
    | cons _ _ => simp [ltrans, blockAt]
  | tau => cases p <;> simp [ltrans, blockAt]
  | seq _ _ ihL ihR | xor _ _ ihL ihR | and _ _ ihL ihR | loop _ _ ihL ihR =>
    cases p with
    | nil => simp [ltrans, blockAt]
    | cons b _ => cases b <;> simp [ltrans, blockAt, ihL, ihR]

/-- Silent transition leaf addresses `N.strans` in `N`. -/
def SBWFNet.strans : SBWFNet A → List BlockAddr
  | .act _ => []
  | .tau => [[]]
  | .seq L R | .xor L R | .and L R | .loop L R =>
      L.strans.map (false :: ·) ++ R.strans.map (true :: ·)

/-- An address `p` belongs to `N.strans` if and only if `N.blockAt p = some .tau`. -/
@[simp, grind =] theorem SBWFNet.mem_strans_iff (N : SBWFNet A) (p : BlockAddr) :
    p ∈ N.strans ↔ N.blockAt p = some .tau := by
  induction N generalizing p with
  | act _ | tau => cases p <;> simp [strans, blockAt]
  | seq _ _ ihL ihR | xor _ _ ihL ihR | and _ _ ihL ihR | loop _ _ ihL ihR =>
    cases p with
    | nil => simp [strans, blockAt]
    | cons b _ => cases b <;> simp [strans, blockAt, ihL, ihR]

/-- All transition leaf addresses `N.trans` (visible followed by silent). -/
def SBWFNet.trans (N : SBWFNet A) : List BlockAddr := N.ltrans.map Prod.fst ++ N.strans

/-- Definitional expansion of `SBWFNet.trans`. -/
theorem SBWFNet.trans_def (N : SBWFNet A) : N.trans = N.ltrans.map Prod.fst ++ N.strans := rfl

/-- Lowest common ancestor `lcaAddr p₁ p₂` of two block addresses `p₁` and `p₂`. -/
def lcaAddr : BlockAddr → BlockAddr → BlockAddr
  | b₁ :: p₁, b₂ :: p₂ => if b₁ = b₂ then b₁ :: lcaAddr p₁ p₂ else []
  | _, _ => []

/-- `lcaAddr` with empty left address is `[]`. -/
@[simp, grind =] theorem lcaAddr_nil_left (p : BlockAddr) : lcaAddr [] p = [] := rfl

/-- `lcaAddr` with empty right address is `[]`. -/
@[simp, grind =] theorem lcaAddr_nil_right (p : BlockAddr) : lcaAddr p [] = [] := by
  cases p <;> rfl

/-- `lcaAddr` on matching head bits prepends the head bit. -/
@[simp, grind =] theorem lcaAddr_cons_same (b : Bool) (p₁ p₂ : BlockAddr) :
    lcaAddr (b :: p₁) (b :: p₂) = b :: lcaAddr p₁ p₂ := by simp [lcaAddr]

/-- `lcaAddr` on distinct head bits returns `[]`. -/
theorem lcaAddr_cons_ne {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (p₁ p₂ : BlockAddr) :
    lcaAddr (b₁ :: p₁) (b₂ :: p₂) = [] := by
  cases b₁ <;> cases b₂ <;> first | exact False.elim (hb rfl) | rfl

/-- `lcaAddr` is idempotent (`lcaAddr p p = p`). -/
@[simp, grind =] theorem lcaAddr_self (p : BlockAddr) : lcaAddr p p = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [ih]

/-- `lcaAddr` is symmetric. -/
theorem lcaAddr_comm (p₁ p₂ : BlockAddr) : lcaAddr p₁ p₂ = lcaAddr p₂ p₁ := by
  induction p₁ generalizing p₂ with
  | nil => simp
  | cons b₁ p₁ ih =>
    cases p₂ with
    | nil => simp
    | cons b₂ p₂ =>
      simp only [lcaAddr]
      by_cases h : b₁ = b₂
      exacts [h ▸ by simp [ih p₂], by simp [h, Ne.symm h]]

/-- `lcaAddr` distributes over a common prefix `pref`. -/
@[simp, grind =] theorem lcaAddr_append_same (pref p₁ p₂ : BlockAddr) :
    lcaAddr (pref ++ p₁) (pref ++ p₂) = pref ++ lcaAddr p₁ p₂ := by
  induction pref with | nil => rfl | cons _ _ ih => simp [ih]

/-- Two block addresses `p₁` and `p₂` are parallel in an SBWF-net `N` (`AreParallel N p₁ p₂`). -/
def AreParallel (N : SBWFNet A) (p₁ p₂ : BlockAddr) : Prop :=
  ¬(p₁ <+: p₂) ∧ ¬(p₂ <+: p₁) ∧ ∃ L R, N.blockAt (lcaAddr p₁ p₂) = some (.and L R)

/-- Definitional expansion of `AreParallel`. -/
theorem areParallel_def (N : SBWFNet A) (p₁ p₂ : BlockAddr) :
    AreParallel N p₁ p₂ =
      (¬(p₁ <+: p₂) ∧ ¬(p₂ <+: p₁) ∧ ∃ L R, N.blockAt (lcaAddr p₁ p₂) = some (.and L R)) := rfl

/-- Characterization of `AreParallel`. -/
@[simp, grind =] theorem areParallel_iff {N : SBWFNet A} {p₁ p₂ : BlockAddr} :
    AreParallel N p₁ p₂ ↔
      ¬(p₁ <+: p₂) ∧ ¬(p₂ <+: p₁) ∧ ∃ L R, N.blockAt (lcaAddr p₁ p₂) = some (.and L R) := Iff.rfl

/-- `AreParallel N` is symmetric. -/
theorem AreParallel.symm {N : SBWFNet A} {p₁ p₂ : BlockAddr} (h : AreParallel N p₁ p₂) :
    AreParallel N p₂ p₁ := ⟨h.2.1, h.1, lcaAddr_comm p₁ p₂ ▸ h.2.2⟩

/-- Parallel block addresses are distinct. -/
theorem AreParallel.ne {N : SBWFNet A} {p₁ p₂ : BlockAddr} (h : AreParallel N p₁ p₂) :
    p₁ ≠ p₂ := fun hEq ↦ h.1 (hEq ▸ List.prefix_rfl)

/-- Relative parallel-branch relation `AreParallelAt N pref p₁ p₂` for addresses `p₁, p₂` inside the
subtree `N` rooted at `pref`. -/
def AreParallelAt (N : SBWFNet A) (pref p₁ p₂ : BlockAddr) : Prop :=
  ∃ q₁ q₂, p₁ = pref ++ q₁ ∧ p₂ = pref ++ q₂ ∧ AreParallel N q₁ q₂

/-- Definitional expansion of `AreParallelAt`. -/
theorem areParallelAt_def (N : SBWFNet A) (pref p₁ p₂ : BlockAddr) :
    AreParallelAt N pref p₁ p₂ =
      (∃ q₁ q₂, p₁ = pref ++ q₁ ∧ p₂ = pref ++ q₂ ∧ AreParallel N q₁ q₂) := rfl

/-- At root prefix `[]`, `AreParallelAt N [] p₁ p₂` is equivalent to `AreParallel N p₁ p₂`. -/
@[simp, grind =] theorem areParallelAt_nil_iff {N : SBWFNet A} {p₁ p₂ : BlockAddr} :
    AreParallelAt N [] p₁ p₂ ↔ AreParallel N p₁ p₂ := by simp [AreParallelAt]

/-- `AreParallelAt N pref` is symmetric. -/
theorem AreParallelAt.symm {N : SBWFNet A} {pref p₁ p₂ : BlockAddr}
    (h : AreParallelAt N pref p₁ p₂) : AreParallelAt N pref p₂ p₁ := by
  rcases h with ⟨q₁, q₂, h1, h2, hpar⟩
  exact ⟨q₂, q₁, h2, h1, hpar.symm⟩

/-- Lifting `AreParallelAt` from a child subtree `N'` at `[b]` to its parent `N`. -/
theorem AreParallelAt.lift_child {N N' : SBWFNet A} {b : Bool} (hN : N.blockAt [b] = some N')
    {pref p₁ p₂ : BlockAddr} (h : AreParallelAt N' (pref ++ [b]) p₁ p₂) :
    AreParallelAt N pref p₁ p₂ := by
  rcases h with ⟨q₁, q₂, h1, h2, np₁, np₂, L, R, hblk⟩
  refine ⟨b :: q₁, b :: q₂, by simpa [List.append_assoc] using h1,
    by simpa [List.append_assoc] using h2, ?_, ?_, L, R, ?_⟩
  · intro hp; exact np₁ (List.cons_prefix_cons.mp hp).2
  · intro hp; exact np₂ (List.cons_prefix_cons.mp hp).2
  · rw [lcaAddr_cons_same]
    have := N.blockAt_append [b] (lcaAddr q₁ q₂)
    simpa [hN, hblk] using this

/-- Any two addresses in opposite branches of an `.and` block are parallel. -/
theorem areParallelAt_and_branches (N₁ N₂ : SBWFNet A) (pref p₁ p₂ : BlockAddr)
    (h₁ : pref ++ [false] <+: p₁) (h₂ : pref ++ [true] <+: p₂) :
    AreParallelAt (.and N₁ N₂) pref p₁ p₂ := by
  rcases h₁ with ⟨r₁, rfl⟩
  rcases h₂ with ⟨r₂, rfl⟩
  refine ⟨false :: r₁, true :: r₂, by simp [List.append_assoc], by simp [List.append_assoc],
    by simp, by simp, N₁, N₂, ?_⟩
  simp [lcaAddr_cons_ne Bool.false_ne_true]

/-! ### 2. Model Steps, Interleavings, Executions, Mix Language, and Skip Language -/

/-- A model step in an execution or skip execution of an SBWF-net `N`. -/
inductive ModelStep (A : Type*) where
  | sync (addr : BlockAddr) (label : A) : ModelStep A
  | skip (addr : BlockAddr) : ModelStep A
  deriving DecidableEq, Repr

/-- The block address of a `ModelStep`. -/
@[simp, grind =] def ModelStep.addr : ModelStep A → BlockAddr
  | .sync p _ | .skip p => p

/-- Boolean test whether a `ModelStep` is a visible synchronous transition step. -/
def ModelStep.isSync : ModelStep A → Bool
  | .sync _ _ => true
  | .skip _ => false

/-- `ModelStep.isSync` on `.sync` is `true`. -/
@[simp, grind =] theorem ModelStep.isSync_sync (p : BlockAddr) (a : A) :
    (ModelStep.sync p a).isSync = true := rfl

/-- `ModelStep.isSync` on `.skip` is `false`. -/
@[simp, grind =] theorem ModelStep.isSync_skip (p : BlockAddr) :
    (ModelStep.skip (A := A) p).isSync = false := rfl

/-- Number of synchronous steps in a model step sequence `u`. -/
def syncCount (u : List (ModelStep A)) : ℕ := u.countP ModelStep.isSync

/-- Definitional expansion of `syncCount`. -/
theorem syncCount_def (u : List (ModelStep A)) : syncCount u = u.countP ModelStep.isSync := rfl

/-- `syncCount` of `[]` is `0`. -/
@[simp, grind =] theorem syncCount_nil : syncCount (A := A) [] = 0 := rfl

/-- `syncCount` of `[.skip p]` is `0`. -/
@[simp, grind =] theorem syncCount_singleton_skip (p : BlockAddr) :
    syncCount (A := A) [.skip p] = 0 := rfl

/-- `syncCount` of `[.sync p a]` is `1`. -/
@[simp, grind =] theorem syncCount_singleton_sync (p : BlockAddr) (a : A) :
    syncCount [.sync p a] = 1 := rfl

/-- `syncCount` distributes over list append. -/
@[simp, grind =] theorem syncCount_append (u v : List (ModelStep A)) :
    syncCount (u ++ v) = syncCount u + syncCount v := List.countP_append

/-- `syncCount` equals the length of `u.filter ModelStep.isSync`. -/
theorem syncCount_eq_length_filter (u : List (ModelStep A)) :
    syncCount u = (u.filter ModelStep.isSync).length := by
  rw [syncCount_def, List.countP_eq_length_filter]

/-- `IsInterleaving u₁ u₂ w` holds when `w` is an order-preserving shuffle of `u₁` and `u₂`. -/
inductive IsInterleaving {α : Type*} : List α → List α → List α → Prop where
  | nil : IsInterleaving [] [] []
  | left (x : α) {u₁ u₂ w : List α} : IsInterleaving u₁ u₂ w → IsInterleaving (x :: u₁) u₂ (x :: w)
  | right (y : α) {u₁ u₂ w : List α} : IsInterleaving u₁ u₂ w → IsInterleaving u₁ (y :: u₂) (y :: w)

/-- Every list interleaves with `[]` on the left. -/
theorem IsInterleaving.nil_left {α : Type*} (u : List α) : IsInterleaving [] u u := by
  induction u with | nil => exact .nil | cons y _ ih => exact .right y ih

/-- Every list interleaves with `[]` on the right. -/
theorem IsInterleaving.nil_right {α : Type*} (u : List α) : IsInterleaving u [] u := by
  induction u with | nil => exact .nil | cons x _ ih => exact .left x ih

/-- Interleaving with `[]` on the left forces equality. -/
@[simp, grind =] theorem isInterleaving_nil_left_iff {α : Type*} {u w : List α} :
    IsInterleaving [] u w ↔ w = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .nil_left u⟩
  induction u generalizing w with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | right _ h' => rw [ih h']

/-- Interleaving with `[]` on the right forces equality. -/
@[simp, grind =] theorem isInterleaving_nil_right_iff {α : Type*} {u w : List α} :
    IsInterleaving u [] w ↔ w = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .nil_right u⟩
  induction u generalizing w with
  | nil => cases h; rfl
  | cons _ _ ih => cases h with | left _ h' => rw [ih h']

/-- Symmetry of `IsInterleaving` in its first two arguments. -/
theorem IsInterleaving.symm {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w) :
    IsInterleaving u₂ u₁ w := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right y _ ih => exact .left y ih

/-- The length of an interleaving equals the sum of the lengths of its components. -/
theorem IsInterleaving.length_eq {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w) :
    w.length = u₁.length + u₂.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp [ih, Nat.add_right_comm]
  | right _ _ ih => simp [ih, Nat.add_assoc]

/-- Elements of an interleaving belong to one of the two interleaved lists. -/
theorem IsInterleaving.mem_iff {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w)
    (x : α) : x ∈ w ↔ x ∈ u₁ ∨ x ∈ u₂ := by
  induction h with
  | nil => simp
  | left _ _ ih => simp [ih, or_assoc]
  | right _ _ ih => simp only [List.mem_cons, ih]; tauto

/-- `List.countP` is additive across any interleaving. -/
theorem IsInterleaving.countP_eq {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w)
    (p : α → Bool) : w.countP p = u₁.countP p + u₂.countP p := by
  induction h with
  | nil => rfl
  | left _ _ ih | right _ _ ih => simp only [List.countP_cons, ih]; omega

/-- `syncCount` is additive across any interleaving. -/
theorem IsInterleaving.syncCount_eq {u₁ u₂ w : List (ModelStep A)}
    (h : IsInterleaving u₁ u₂ w) : syncCount w = syncCount u₁ + syncCount u₂ :=
  h.countP_eq ModelStep.isSync

/-- Filtering an interleaving by a predicate that holds on `u₁` and fails on `u₂` recovers `u₁`. -/
theorem IsInterleaving.filter_left {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w)
    (p : α → Bool) (h₁ : ∀ x ∈ u₁, p x = true) (h₂ : ∀ y ∈ u₂, p y = false) :
    w.filter p = u₁ := by
  induction h with
  | nil => rfl
  | left x _ ih =>
    simp only [List.filter_cons, h₁ x List.mem_cons_self, ↓reduceIte]
    exact congrArg (x :: ·) (ih (fun a ha ↦ h₁ a (List.mem_cons_of_mem x ha)) h₂)
  | right y _ ih =>
    simp only [List.filter_cons, h₂ y List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih h₁ (fun b hb ↦ h₂ b (List.mem_cons_of_mem y hb))

/-- Filtering an interleaving by a predicate that fails on `u₁` and holds on `u₂` recovers `u₂`. -/
theorem IsInterleaving.filter_right {α : Type*} {u₁ u₂ w : List α} (h : IsInterleaving u₁ u₂ w)
    (p : α → Bool) (h₁ : ∀ x ∈ u₁, p x = false) (h₂ : ∀ y ∈ u₂, p y = true) :
    w.filter p = u₂ :=
  h.symm.filter_left p h₂ h₁

/-- Standard leaf-level execution language `ExecLangAt N pref` of an SBWF-net `N` at `pref`. -/
def ExecLangAt : SBWFNet A → BlockAddr → Set (List (ModelStep A))
  | .act a, pref => { [.sync pref a], [.skip pref] }
  | .tau, pref => { [.skip pref] }
  | .seq N₁ N₂, pref =>
      { w | ∃ u₁ ∈ ExecLangAt N₁ (pref ++ [false]),
            ∃ u₂ ∈ ExecLangAt N₂ (pref ++ [true]), w = u₁ ++ u₂ }
  | .xor N₁ N₂, pref => ExecLangAt N₁ (pref ++ [false]) ∪ ExecLangAt N₂ (pref ++ [true])
  | .and N₁ N₂, pref =>
      { w | ∃ u₁ ∈ ExecLangAt N₁ (pref ++ [false]),
            ∃ u₂ ∈ ExecLangAt N₂ (pref ++ [true]), IsInterleaving u₁ u₂ w }
  | .loop N₁ N₂, pref =>
      { w | ∃ u₀ ∈ ExecLangAt N₁ (pref ++ [false]),
            ∃ pairs : List (List (ModelStep A) × List (ModelStep A)),
              (∀ p ∈ pairs, p.1 ∈ ExecLangAt N₂ (pref ++ [true]) ∧
                p.2 ∈ ExecLangAt N₁ (pref ++ [false])) ∧
              w = u₀ ++ pairs.flatMap (fun p ↦ p.1 ++ p.2) }

/-- Standard leaf-level execution language `ExecLang N` of an SBWF-net `N`. -/
def ExecLang (N : SBWFNet A) : Set (List (ModelStep A)) := ExecLangAt N []

/-- Definitional expansion of `ExecLang`. -/
theorem execLang_def (N : SBWFNet A) : ExecLang N = ExecLangAt N [] := rfl

/-- Mix execution language `MixLangAt N pref` of an SBWF-net `N` rooted at address `pref`. -/
def MixLangAt : SBWFNet A → BlockAddr → Set (List (ModelStep A))
  | .act a, pref => { [.sync pref a], [.skip pref] }
  | .tau, pref => { [.skip pref] }
  | .seq N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₁ ∈ MixLangAt N₁ (pref ++ [false]),
        ∃ u₂ ∈ MixLangAt N₂ (pref ++ [true]), w = u₁ ++ u₂ }
  | .xor N₁ N₂, pref =>
      { [.skip pref] } ∪ MixLangAt N₁ (pref ++ [false]) ∪ MixLangAt N₂ (pref ++ [true])
  | .and N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₁ ∈ MixLangAt N₁ (pref ++ [false]),
        ∃ u₂ ∈ MixLangAt N₂ (pref ++ [true]), IsInterleaving u₁ u₂ w }
  | .loop N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₀ ∈ MixLangAt N₁ (pref ++ [false]),
        ∃ pairs : List (List (ModelStep A) × List (ModelStep A)),
          (∀ p ∈ pairs, p.1 ∈ MixLangAt N₂ (pref ++ [true]) ∧
            p.2 ∈ MixLangAt N₁ (pref ++ [false])) ∧
          w = u₀ ++ pairs.flatMap (fun p ↦ p.1 ++ p.2) }

/-- Mix execution language `MixLang N` of an SBWF-net `N`. -/
def MixLang (N : SBWFNet A) : Set (List (ModelStep A)) := MixLangAt N []

/-- Definitional expansion of `MixLang`. -/
theorem mixLang_def (N : SBWFNet A) : MixLang N = MixLangAt N [] := rfl

/-- Single-step skip `[.skip pref]` always belongs to `MixLangAt N pref`. -/
theorem skip_mem_mixLangAt (N : SBWFNet A) (pref : BlockAddr) :
    [.skip pref] ∈ MixLangAt N pref := by cases N <;> simp [MixLangAt]

/-- Predicate `NoLoopSkipCycle bodyAddr redoAddr u₀ pairs` ruling out consecutive child skips (C1
and C2) in a loop block execution. -/
@[simp, grind =] def NoLoopSkipCycle (bodyAddr redoAddr : BlockAddr) :
    List (ModelStep A) → List (List (ModelStep A) × List (ModelStep A)) → Prop
  | _, [] => True
  | uPrev, (v, uNext) :: rest =>
      ¬(uPrev = [.skip bodyAddr] ∧ v = [.skip redoAddr]) ∧
      ¬(v = [.skip redoAddr] ∧ uNext = [.skip bodyAddr]) ∧
      NoLoopSkipCycle bodyAddr redoAddr uNext rest

/-- Under `NoLoopSkipCycle`, no redo-body pair `(v, u') ∈ pairs` consists of two child skips. -/
theorem not_both_skip_of_noLoopSkipCycle {bodyAddr redoAddr : BlockAddr}
    {u₀ : List (ModelStep A)} {pairs : List (List (ModelStep A) × List (ModelStep A))}
    (h : NoLoopSkipCycle bodyAddr redoAddr u₀ pairs) :
    ∀ p ∈ pairs, ¬(p.1 = [.skip redoAddr] ∧ p.2 = [.skip bodyAddr]) := by
  induction pairs generalizing u₀ with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨v, uNext⟩; rcases h with ⟨_, h2, hrest⟩
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq'; exacts [h2, ih hrest q hq']

/-- Skip language `SkipLangAt N pref` ($\mathcal{S}(N)$ rooted at address `pref`). -/
def SkipLangAt : SBWFNet A → BlockAddr → Set (List (ModelStep A))
  | .act a, pref => { [.sync pref a], [.skip pref] }
  | .tau, pref => { [.skip pref] }
  | .seq N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₁ ∈ SkipLangAt N₁ (pref ++ [false]),
        ∃ u₂ ∈ SkipLangAt N₂ (pref ++ [true]),
          ¬(u₁ = [.skip (pref ++ [false])] ∧ u₂ = [.skip (pref ++ [true])]) ∧ w = u₁ ++ u₂ }
  | .xor N₁ N₂, pref =>
      { [.skip pref] } ∪
      { u ∈ SkipLangAt N₁ (pref ++ [false]) | u ≠ [.skip (pref ++ [false])] } ∪
      { u ∈ SkipLangAt N₂ (pref ++ [true]) | u ≠ [.skip (pref ++ [true])] }
  | .and N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₁ ∈ SkipLangAt N₁ (pref ++ [false]),
        ∃ u₂ ∈ SkipLangAt N₂ (pref ++ [true]),
          ¬(u₁ = [.skip (pref ++ [false])] ∧ u₂ = [.skip (pref ++ [true])]) ∧
          IsInterleaving u₁ u₂ w }
  | .loop N₁ N₂, pref =>
      { [.skip pref] } ∪ { w | ∃ u₀ ∈ SkipLangAt N₁ (pref ++ [false]),
        ∃ pairs : List (List (ModelStep A) × List (ModelStep A)),
          (∀ p ∈ pairs, p.1 ∈ SkipLangAt N₂ (pref ++ [true]) ∧
            p.2 ∈ SkipLangAt N₁ (pref ++ [false])) ∧
          NoLoopSkipCycle (pref ++ [false]) (pref ++ [true]) u₀ pairs ∧
          ¬(pairs = [] ∧ u₀ = [.skip (pref ++ [false])]) ∧
          w = u₀ ++ pairs.flatMap (fun p ↦ p.1 ++ p.2) }

/-- Skip language `SkipLang N` ($\mathcal{S}(N)$) of an SBWF-net `N`. -/
def SkipLang (N : SBWFNet A) : Set (List (ModelStep A)) := SkipLangAt N []

/-- Definitional expansion of `SkipLang`. -/
theorem skipLang_def (N : SBWFNet A) : SkipLang N = SkipLangAt N [] := rfl

/-- Single-step skip `[.skip pref]` always belongs to `SkipLangAt N pref`. -/
theorem skip_mem_skipLangAt (N : SBWFNet A) (pref : BlockAddr) :
    [.skip pref] ∈ SkipLangAt N pref := by cases N <;> simp [SkipLangAt]

/-- `ExecLangAt N pref` is contained in `MixLangAt N pref`. -/
theorem execLangAt_subset_mixLangAt (N : SBWFNet A) (pref : BlockAddr) :
    ExecLangAt N pref ⊆ MixLangAt N pref := by
  induction N generalizing pref with
  | act _ | tau => exact Set.Subset.rfl
  | seq _ _ ih₁ ih₂ =>
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩; exact Or.inr ⟨u₁, ih₁ _ hu₁, u₂, ih₂ _ hu₂, rfl⟩
  | xor _ _ ih₁ ih₂ =>
    rintro _ (hw | hw); exacts [Or.inl (Or.inr (ih₁ _ hw)), Or.inr (ih₂ _ hw)]
  | and _ _ ih₁ ih₂ =>
    rintro _ ⟨u₁, hu₁, u₂, hu₂, hw⟩; exact Or.inr ⟨u₁, ih₁ _ hu₁, u₂, ih₂ _ hu₂, hw⟩
  | loop _ _ ih₁ ih₂ =>
    rintro _ ⟨u₀, hu₀, pairs, hpairs, rfl⟩
    exact Or.inr ⟨u₀, ih₁ _ hu₀, pairs,
      fun p hp ↦ ⟨ih₂ _ (hpairs p hp).1, ih₁ _ (hpairs p hp).2⟩, rfl⟩

/-- `ExecLang N` is contained in `MixLang N`. -/
theorem execLang_subset_mixLang (N : SBWFNet A) : ExecLang N ⊆ MixLang N :=
  execLangAt_subset_mixLangAt N []

/-- `SkipLangAt N pref` is contained in `MixLangAt N pref`. -/
theorem skipLangAt_subset_mixLangAt (N : SBWFNet A) (pref : BlockAddr) :
    SkipLangAt N pref ⊆ MixLangAt N pref := by
  induction N generalizing pref with
  | act _ | tau => exact Set.Subset.rfl
  | seq _ _ ih₁ ih₂ =>
    rintro _ (hw | ⟨u₁, hu₁, u₂, hu₂, _, rfl⟩)
    exacts [Or.inl hw, Or.inr ⟨u₁, ih₁ _ hu₁, u₂, ih₂ _ hu₂, rfl⟩]
  | xor _ _ ih₁ ih₂ =>
    rintro _ ((hw | ⟨hw, _⟩) | ⟨hw, _⟩)
    exacts [Or.inl (Or.inl hw), Or.inl (Or.inr (ih₁ _ hw)), Or.inr (ih₂ _ hw)]
  | and _ _ ih₁ ih₂ =>
    rintro _ (hw | ⟨u₁, hu₁, u₂, hu₂, _, hw⟩)
    exacts [Or.inl hw, Or.inr ⟨u₁, ih₁ _ hu₁, u₂, ih₂ _ hu₂, hw⟩]
  | loop _ _ ih₁ ih₂ =>
    rintro _ (hw | ⟨u₀, hu₀, pairs, hpairs, _, _, rfl⟩)
    exacts [Or.inl hw, Or.inr ⟨u₀, ih₁ _ hu₀, pairs,
      fun p hp ↦ ⟨ih₂ _ (hpairs p hp).1, ih₁ _ (hpairs p hp).2⟩, rfl⟩]

/-- `SkipLang N` is contained in `MixLang N`. -/
theorem skipLang_subset_mixLang (N : SBWFNet A) : SkipLang N ⊆ MixLang N :=
  skipLangAt_subset_mixLangAt N []

/-- Every execution in `MixLangAt N pref` is non-empty (`1 ≤ u.length`). -/
theorem one_le_length_of_mem_mixLangAt {N : SBWFNet A} {pref : BlockAddr}
    {u : List (ModelStep A)} (hu : u ∈ MixLangAt N pref) : 1 ≤ u.length := by
  induction N generalizing pref u with
  | act _ => rcases hu with rfl | rfl <;> simp
  | tau => rcases hu with rfl; simp
  | seq _ _ ih₁ _ | loop _ _ ih₁ _ =>
    rcases hu with rfl | ⟨_, hu₁, _, _, rfl⟩; exacts [by simp, by have := ih₁ hu₁; simp; omega]
  | xor _ _ ih₁ ih₂ =>
    rcases hu with (rfl | hu₁) | hu₂; exacts [by simp, ih₁ hu₁, ih₂ hu₂]
  | and _ _ ih₁ _ =>
    rcases hu with rfl | ⟨_, hu₁, _, _, hw⟩
    exacts [by simp, by have := ih₁ hu₁; have := hw.length_eq; omega]

/-- Every execution in `SkipLangAt N pref` is non-empty (`1 ≤ u.length`). -/
theorem one_le_length_of_mem_skipLangAt {N : SBWFNet A} {pref : BlockAddr}
    {u : List (ModelStep A)} (hu : u ∈ SkipLangAt N pref) : 1 ≤ u.length :=
  one_le_length_of_mem_mixLangAt (skipLangAt_subset_mixLangAt N pref hu)

/-- Every model step `m` occurring in `u ∈ MixLangAt N pref` has valid block address `pref ++ q`. -/
theorem step_valid_of_mem_mixLangAt {N : SBWFNet A} {pref : BlockAddr} {u : List (ModelStep A)}
    (hu : u ∈ MixLangAt N pref) {m : ModelStep A} (hm : m ∈ u) :
    ∃ q, m.addr = pref ++ q ∧ (N.blockAt q).isSome = true := by
  induction N generalizing pref u with
  | act _ =>
    rcases hu with rfl | rfl <;> simp only [List.mem_singleton] at hm <;> subst hm <;>
      exact ⟨[], by simp, by simp⟩
  | tau =>
    rcases hu with rfl; simp only [List.mem_singleton] at hm; subst hm
    exact ⟨[], by simp, by simp⟩
  | seq _ _ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    · simp only [List.mem_singleton] at hm; subst hm; exact ⟨[], by simp, by simp⟩
    · rcases List.mem_append.mp hm with hm₁ | hm₂
      · rcases ih₁ hu₁ hm₁ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases ih₂ hu₂ hm₂ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | xor _ _ ih₁ ih₂ =>
    rcases hu with (rfl | hu₁) | hu₂
    · simp only [List.mem_singleton] at hm; subst hm; exact ⟨[], by simp, by simp⟩
    · rcases ih₁ hu₁ hm with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
    · rcases ih₂ hu₂ hm with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | and _ _ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₁, hu₁, u₂, hu₂, hw⟩
    · simp only [List.mem_singleton] at hm; subst hm; exact ⟨[], by simp, by simp⟩
    · rcases (hw.mem_iff m).mp hm with hm₁ | hm₂
      · rcases ih₁ hu₁ hm₁ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases ih₂ hu₂ hm₂ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
  | loop _ _ ih₁ ih₂ =>
    rcases hu with rfl | ⟨u₀, hu₀, pairs, hpairs, rfl⟩
    · simp only [List.mem_singleton] at hm; subst hm; exact ⟨[], by simp, by simp⟩
    · rcases List.mem_append.mp hm with hm₀ | hmp
      · rcases ih₁ hu₀ hm₀ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩
      · rcases List.mem_flatMap.mp hmp with ⟨p, hp, hmp'⟩
        rcases List.mem_append.mp hmp' with hm₁ | hm₂
        · rcases ih₂ (hpairs p hp).1 hm₁ with ⟨q, h1, h2⟩; exact ⟨true :: q, by simpa using h1, h2⟩
        · rcases ih₁ (hpairs p hp).2 hm₂ with ⟨q, h1, h2⟩; exact ⟨false :: q, by simpa using h1, h2⟩

/-- Every step in `u ∈ MixLangAt N pref` has `pref <+: m.addr`. -/
theorem prefix_addr_of_mem_mixLangAt {N : SBWFNet A} {pref : BlockAddr} {u : List (ModelStep A)}
    (hu : u ∈ MixLangAt N pref) {m : ModelStep A} (hm : m ∈ u) : pref <+: m.addr := by
  rcases step_valid_of_mem_mixLangAt hu hm with ⟨q, haddr, _⟩; exact ⟨q, haddr.symm⟩

/-- Every step in `u ∈ MixLang N` has `m.addr ∈ N.blocks`. -/
theorem addr_mem_blocks_of_mem_mixLang {N : SBWFNet A} {u : List (ModelStep A)}
    (hu : u ∈ MixLang N) {m : ModelStep A} (hm : m ∈ u) : m.addr ∈ N.blocks := by
  rcases step_valid_of_mem_mixLangAt hu hm with ⟨q, haddr, hsome⟩
  rw [List.nil_append] at haddr; rw [haddr, N.mem_blocks_iff]; exact hsome

/-- Every step in `u ∈ SkipLang N` has `m.addr ∈ N.blocks`. -/
theorem addr_mem_blocks_of_mem_skipLang {N : SBWFNet A} {u : List (ModelStep A)}
    (hu : u ∈ SkipLang N) {m : ModelStep A} (hm : m ∈ u) : m.addr ∈ N.blocks :=
  addr_mem_blocks_of_mem_mixLang (skipLang_subset_mixLang N hu) hm

/-! ### 3. Traces, Alignments, Mix Alignments, Skip Alignments, and Skip-Parallel Swaps -/

/-- A trace over an activity alphabet `A` is a finite sequence of activities. -/
abbrev Trace (A : Type*) : Type _ := List A

/-- A move in a standard alignment $\gamma$ (`log`, `sync`, `model`). -/
inductive AlignMove (A : Type*) where
  | log (e : A) : AlignMove A
  | sync (e : A) (addr : BlockAddr) : AlignMove A
  | model (addr : BlockAddr) : AlignMove A
  deriving DecidableEq, Repr

/-- A move in a mix alignment $\gamma'$ or skip alignment $\delta$ (`log`, `sync`, `skip`). -/
inductive SkipAlignMove (A : Type*) where
  | log (e : A) : SkipAlignMove A
  | sync (e : A) (addr : BlockAddr) : SkipAlignMove A
  | skip (addr : BlockAddr) : SkipAlignMove A
  deriving DecidableEq, Repr

/-- Boolean test whether a `SkipAlignMove` is a skip move. -/
def SkipAlignMove.isSkip : SkipAlignMove A → Bool
  | .skip _ => true
  | _ => false

/-- `SkipAlignMove.isSkip` on `.log e` is `false`. -/
@[simp, grind =] theorem SkipAlignMove.isSkip_log (e : A) :
    (SkipAlignMove.log e).isSkip = false := rfl

/-- `SkipAlignMove.isSkip` on `.sync e p` is `false`. -/
@[simp, grind =] theorem SkipAlignMove.isSkip_sync (e : A) (p : BlockAddr) :
    (SkipAlignMove.sync e p).isSkip = false := rfl

/-- `SkipAlignMove.isSkip` on `.skip p` is `true`. -/
@[simp, grind =] theorem SkipAlignMove.isSkip_skip (p : BlockAddr) :
    (SkipAlignMove.skip (A := A) p).isSkip = true := rfl

/-- Log projection of a mix or skip alignment $\delta$. -/
@[simp, grind =] def logProj : List (SkipAlignMove A) → Trace A
  | [] => []
  | .log e :: rest | .sync e _ :: rest => e :: logProj rest
  | .skip _ :: rest => logProj rest

/-- `logProj` distributes over list append. -/
@[simp, grind =] theorem logProj_append (δ₁ δ₂ : List (SkipAlignMove A)) :
    logProj (δ₁ ++ δ₂) = logProj δ₁ ++ logProj δ₂ := by
  induction δ₁ with | nil => rfl | cons m _ ih => cases m <;> simp [ih]

/-- Model projection of a mix or skip alignment $\delta$. -/
@[simp, grind =] def modelProj : List (SkipAlignMove A) → List (ModelStep A)
  | [] => []
  | .log _ :: rest => modelProj rest
  | .sync e addr :: rest => .sync addr e :: modelProj rest
  | .skip addr :: rest => .skip addr :: modelProj rest

/-- `modelProj` distributes over list append. -/
@[simp, grind =] theorem modelProj_append (δ₁ δ₂ : List (SkipAlignMove A)) :
    modelProj (δ₁ ++ δ₂) = modelProj δ₁ ++ modelProj δ₂ := by
  induction δ₁ with | nil => rfl | cons m _ ih => cases m <;> simp [ih]

/-- Non-skip projection `nonSkipProj δ` retaining only `.log` and `.sync` moves in order. -/
def nonSkipProj (δ : List (SkipAlignMove A)) : List (SkipAlignMove A) := δ.filter (!·.isSkip)

/-- Definitional expansion of `nonSkipProj`. -/
theorem nonSkipProj_def (δ : List (SkipAlignMove A)) :
    nonSkipProj δ = δ.filter (!·.isSkip) := rfl

/-- `nonSkipProj` of `[]` is `[]`. -/
@[simp, grind =] theorem nonSkipProj_nil : nonSkipProj (A := A) [] = [] := rfl

/-- `nonSkipProj` on `.log e :: rest`. -/
@[simp, grind =] theorem nonSkipProj_cons_log (e : A) (rest : List (SkipAlignMove A)) :
    nonSkipProj (.log e :: rest) = .log e :: nonSkipProj rest := rfl

/-- `nonSkipProj` on `.sync e addr :: rest`. -/
@[simp, grind =] theorem nonSkipProj_cons_sync (e : A) (addr : BlockAddr)
    (rest : List (SkipAlignMove A)) :
    nonSkipProj (.sync e addr :: rest) = .sync e addr :: nonSkipProj rest := rfl

/-- `nonSkipProj` on `.skip addr :: rest`. -/
@[simp, grind =] theorem nonSkipProj_cons_skip (addr : BlockAddr) (rest : List (SkipAlignMove A)) :
    nonSkipProj (.skip addr :: rest) = nonSkipProj rest := rfl

/-- `nonSkipProj` distributes over list append. -/
@[simp, grind =] theorem nonSkipProj_append (δ₁ δ₂ : List (SkipAlignMove A)) :
    nonSkipProj (δ₁ ++ δ₂) = nonSkipProj δ₁ ++ nonSkipProj δ₂ := by simp [nonSkipProj]

/-- `logProj (nonSkipProj δ)` equals `logProj δ`. -/
@[simp, grind =] theorem logProj_nonSkipProj (δ : List (SkipAlignMove A)) :
    logProj (nonSkipProj δ) = logProj δ := by
  induction δ with | nil => rfl | cons m _ ih => cases m <;> simp [ih]

/-- Equality of `nonSkipProj` implies equality of `logProj`. -/
theorem logProj_eq_of_nonSkipProj_eq {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : nonSkipProj δ₁ = nonSkipProj δ₂) : logProj δ₁ = logProj δ₂ := by
  rw [← logProj_nonSkipProj δ₁, h, logProj_nonSkipProj δ₂]

/-- `modelProj (nonSkipProj δ)` equals the synchronous steps of `modelProj δ`. -/
@[simp, grind =] theorem modelProj_nonSkipProj (δ : List (SkipAlignMove A)) :
    modelProj (nonSkipProj δ) = (modelProj δ).filter ModelStep.isSync := by
  induction δ with
  | nil => rfl
  | cons m _ ih =>
    cases m <;> simp only [nonSkipProj_cons_log, nonSkipProj_cons_sync, nonSkipProj_cons_skip,
      modelProj, List.filter_cons, ModelStep.isSync_sync, ModelStep.isSync_skip,
      Bool.false_eq_true, ↓reduceIte, ih]

/-- Log projection of a standard alignment $\gamma$. -/
@[simp, grind =] def alignLogProj : List (AlignMove A) → Trace A
  | [] => []
  | .log e :: rest | .sync e _ :: rest => e :: alignLogProj rest
  | .model _ :: rest => alignLogProj rest

/-- Model projection of a standard alignment $\gamma$. -/
@[simp, grind =] def alignModelProj : List (AlignMove A) → List (ModelStep A)
  | [] => []
  | .log _ :: rest => alignModelProj rest
  | .sync e addr :: rest => .sync addr e :: alignModelProj rest
  | .model addr :: rest => .skip addr :: alignModelProj rest

/-- $\gamma$ is an alignment for trace $\sigma$ on SBWF-net $N$. -/
def IsAlignment (N : SBWFNet A) (σ : Trace A) (γ : List (AlignMove A)) : Prop :=
  alignLogProj γ = σ ∧ alignModelProj γ ∈ ExecLang N

/-- Definitional expansion of `IsAlignment`. -/
theorem isAlignment_def (N : SBWFNet A) (σ : Trace A) (γ : List (AlignMove A)) :
    IsAlignment N σ γ = (alignLogProj γ = σ ∧ alignModelProj γ ∈ ExecLang N) := rfl

/-- Characterization of `IsAlignment`. -/
@[simp, grind =] theorem isAlignment_iff {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)} :
    IsAlignment N σ γ ↔ alignLogProj γ = σ ∧ alignModelProj γ ∈ ExecLang N := Iff.rfl

/-- $\gamma'$ is a mix alignment for trace $\sigma$ on SBWF-net $N$. -/
def IsMixAlignment (N : SBWFNet A) (σ : Trace A) (γ' : List (SkipAlignMove A)) : Prop :=
  logProj γ' = σ ∧ modelProj γ' ∈ MixLang N

/-- Definitional expansion of `IsMixAlignment`. -/
theorem isMixAlignment_def (N : SBWFNet A) (σ : Trace A) (γ' : List (SkipAlignMove A)) :
    IsMixAlignment N σ γ' = (logProj γ' = σ ∧ modelProj γ' ∈ MixLang N) := rfl

/-- Characterization of `IsMixAlignment`. -/
@[simp, grind =] theorem isMixAlignment_iff {N : SBWFNet A} {σ : Trace A}
    {γ' : List (SkipAlignMove A)} :
    IsMixAlignment N σ γ' ↔ logProj γ' = σ ∧ modelProj γ' ∈ MixLang N := Iff.rfl

/-- $\delta$ is a skip alignment for trace $\sigma$ on SBWF-net $N$. -/
def IsSkipAlignment (N : SBWFNet A) (σ : Trace A) (δ : List (SkipAlignMove A)) : Prop :=
  logProj δ = σ ∧ modelProj δ ∈ SkipLang N

/-- Definitional expansion of `IsSkipAlignment`. -/
theorem isSkipAlignment_def (N : SBWFNet A) (σ : Trace A) (δ : List (SkipAlignMove A)) :
    IsSkipAlignment N σ δ = (logProj δ = σ ∧ modelProj δ ∈ SkipLang N) := rfl

/-- Characterization of `IsSkipAlignment`. -/
@[simp, grind =] theorem isSkipAlignment_iff {N : SBWFNet A} {σ : Trace A}
    {δ : List (SkipAlignMove A)} :
    IsSkipAlignment N σ δ ↔ logProj δ = σ ∧ modelProj δ ∈ SkipLang N := Iff.rfl

/-- Every skip alignment is a mix alignment. -/
theorem IsSkipAlignment.isMixAlignment {N : SBWFNet A} {σ : Trace A} {δ : List (SkipAlignMove A)}
    (h : IsSkipAlignment N σ δ) : IsMixAlignment N σ δ := ⟨h.1, skipLang_subset_mixLang N h.2⟩

/-- Convert a standard alignment move to a mix alignment move. -/
@[simp, grind =] def AlignMove.toSkipAlignMove : AlignMove A → SkipAlignMove A
  | .log e => .log e
  | .sync e addr => .sync e addr
  | .model addr => .skip addr

/-- Convert a standard alignment $\gamma$ into the mix alignment $\gamma'$. -/
def toMixAlignment (γ : List (AlignMove A)) : List (SkipAlignMove A) :=
  γ.map AlignMove.toSkipAlignMove

/-- Definitional expansion of `toMixAlignment`. -/
theorem toMixAlignment_def (γ : List (AlignMove A)) :
    toMixAlignment γ = γ.map AlignMove.toSkipAlignMove := rfl

/-- `logProj (toMixAlignment γ)` equals `alignLogProj γ`. -/
@[simp, grind =] theorem logProj_toMixAlignment (γ : List (AlignMove A)) :
    logProj (toMixAlignment γ) = alignLogProj γ := by
  induction γ with | nil => rfl | cons m _ ih => cases m <;> simpa [toMixAlignment] using ih

/-- `modelProj (toMixAlignment γ)` equals `alignModelProj γ`. -/
@[simp, grind =] theorem modelProj_toMixAlignment (γ : List (AlignMove A)) :
    modelProj (toMixAlignment γ) = alignModelProj γ := by
  induction γ with | nil => rfl | cons m _ ih => cases m <;> simpa [toMixAlignment] using ih

/-- Replacing all model moves in an alignment $\gamma$ with skip moves produces a mix alignment. -/
theorem isMixAlignment_toMixAlignment {N : SBWFNet A} {σ : Trace A} {γ : List (AlignMove A)}
    (h : IsAlignment N σ γ) : IsMixAlignment N σ (toMixAlignment γ) :=
  ⟨by simp [h.1], execLang_subset_mixLang N (by simp [h.2])⟩

/-- Single adjacent parallel swap `SkipParallelSwapAt N pref` on model step sequences where at
least one of the two swapped steps is a `.skip` step (so synchronous step order is preserved). -/
inductive SkipParallelSwapAt (N : SBWFNet A) (pref : BlockAddr) :
    List (ModelStep A) → List (ModelStep A) → Prop where
  | swap (pre suf : List (ModelStep A)) (m₁ m₂ : ModelStep A) :
      AreParallelAt N pref m₁.addr m₂.addr →
      (m₁.isSync = false ∨ m₂.isSync = false) →
      SkipParallelSwapAt N pref (pre ++ [m₁, m₂] ++ suf) (pre ++ [m₂, m₁] ++ suf)

/-- Reflexive-transitive closure `SkipParallelPermAt N pref` of adjacent parallel skip swaps. -/
def SkipParallelPermAt (N : SBWFNet A) (pref : BlockAddr) :
    List (ModelStep A) → List (ModelStep A) → Prop :=
  Relation.ReflTransGen (SkipParallelSwapAt N pref)

/-- Definitional expansion of `SkipParallelPermAt`. -/
theorem skipParallelPermAt_def (N : SBWFNet A) (pref : BlockAddr) :
    SkipParallelPermAt N pref = Relation.ReflTransGen (SkipParallelSwapAt N pref) := rfl

/-- Root-level `SkipParallelPerm N` on model step sequences. -/
def SkipParallelPerm (N : SBWFNet A) : List (ModelStep A) → List (ModelStep A) → Prop :=
  SkipParallelPermAt N []

/-- Definitional expansion of `SkipParallelPerm`. -/
theorem skipParallelPerm_def (N : SBWFNet A) :
    SkipParallelPerm N = SkipParallelPermAt N [] := rfl

/-- `SkipParallelSwapAt` is symmetric. -/
theorem SkipParallelSwapAt.symm {N : SBWFNet A} {pref : BlockAddr} {u₁ u₂ : List (ModelStep A)}
    (h : SkipParallelSwapAt N pref u₁ u₂) : SkipParallelSwapAt N pref u₂ u₁ := by
  cases h with
  | swap pre suf m₁ m₂ hpar hns => exact .swap pre suf m₂ m₁ hpar.symm hns.symm

/-- `SkipParallelPermAt` is reflexive. -/
theorem SkipParallelPermAt.refl {N : SBWFNet A} {pref : BlockAddr} (u : List (ModelStep A)) :
    SkipParallelPermAt N pref u u := Relation.ReflTransGen.refl

/-- `SkipParallelPermAt` is symmetric. -/
theorem SkipParallelPermAt.symm {N : SBWFNet A} {pref : BlockAddr} {u₁ u₂ : List (ModelStep A)}
    (h : SkipParallelPermAt N pref u₁ u₂) : SkipParallelPermAt N pref u₂ u₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- `SkipParallelPermAt` is transitive. -/
theorem SkipParallelPermAt.trans {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ u₃ : List (ModelStep A)}
    (h₁₂ : SkipParallelPermAt N pref u₁ u₂) (h₂₃ : SkipParallelPermAt N pref u₂ u₃) :
    SkipParallelPermAt N pref u₁ u₃ := Relation.ReflTransGen.trans h₁₂ h₂₃

/-- `SkipParallelSwapAt` is closed under left list append. -/
theorem SkipParallelSwapAt.append_left {N : SBWFNet A} {pref : BlockAddr} (p : List (ModelStep A))
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelSwapAt N pref u₁ u₂) :
    SkipParallelSwapAt N pref (p ++ u₁) (p ++ u₂) := by
  cases h with
  | swap pre suf m₁ m₂ hpar hns =>
    simpa [List.append_assoc] using SkipParallelSwapAt.swap (p ++ pre) suf m₁ m₂ hpar hns

/-- `SkipParallelSwapAt` is closed under right list append. -/
theorem SkipParallelSwapAt.append_right {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelSwapAt N pref u₁ u₂) (s : List (ModelStep A)) :
    SkipParallelSwapAt N pref (u₁ ++ s) (u₂ ++ s) := by
  cases h with
  | swap pre suf m₁ m₂ hpar hns =>
    simpa [List.append_assoc] using SkipParallelSwapAt.swap pre (suf ++ s) m₁ m₂ hpar hns

/-- `SkipParallelPermAt` is closed under left list append. -/
theorem SkipParallelPermAt.append_left {N : SBWFNet A} {pref : BlockAddr} (p : List (ModelStep A))
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelPermAt N pref u₁ u₂) :
    SkipParallelPermAt N pref (p ++ u₁) (p ++ u₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left p)

/-- `SkipParallelPermAt` is closed under right list append. -/
theorem SkipParallelPermAt.append_right {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelPermAt N pref u₁ u₂) (s : List (ModelStep A)) :
    SkipParallelPermAt N pref (u₁ ++ s) (u₂ ++ s) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right s)

/-- `SkipParallelPermAt` is closed under congruence of list append. -/
theorem SkipParallelPermAt.append {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ v₁ v₂ : List (ModelStep A)}
    (hu : SkipParallelPermAt N pref u₁ u₂) (hv : SkipParallelPermAt N pref v₁ v₂) :
    SkipParallelPermAt N pref (u₁ ++ v₁) (u₂ ++ v₂) :=
  (hu.append_right v₁).trans (hv.append_left u₂)

/-- Lifting `SkipParallelPermAt` from a child subtree `N'` at `[b]` to its parent `N`. -/
theorem SkipParallelPermAt.lift_child {N N' : SBWFNet A} {b : Bool} (hN : N.blockAt [b] = some N')
    {pref : BlockAddr} {u₁ u₂ : List (ModelStep A)}
    (h : SkipParallelPermAt N' (pref ++ [b]) u₁ u₂) :
    SkipParallelPermAt N pref u₁ u₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    cases hstep with
    | swap pre suf m₁ m₂ hpar hns =>
      exact ih.tail (.swap pre suf m₁ m₂ (hpar.lift_child hN) hns)

/-- `SkipParallelSwapAt` preserves the synchronous-step subsequence `filter ModelStep.isSync`. -/
theorem SkipParallelSwapAt.filter_isSync_eq {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelSwapAt N pref u₁ u₂) :
    u₁.filter ModelStep.isSync = u₂.filter ModelStep.isSync := by
  cases h with
  | swap pre suf m₁ m₂ _ hns =>
    simp only [List.filter_append, List.filter_cons, List.filter_nil]
    rcases hns with h1 | h2
    · cases m₂.isSync <;> simp [h1]
    · cases m₁.isSync <;> simp [h2]

/-- `SkipParallelPermAt` preserves the synchronous-step subsequence `filter ModelStep.isSync`. -/
theorem SkipParallelPermAt.filter_isSync_eq {N : SBWFNet A} {pref : BlockAddr}
    {u₁ u₂ : List (ModelStep A)} (h : SkipParallelPermAt N pref u₁ u₂) :
    u₁.filter ModelStep.isSync = u₂.filter ModelStep.isSync := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.filter_isSync_eq

end Papers.arxiv_2506_10345

end
