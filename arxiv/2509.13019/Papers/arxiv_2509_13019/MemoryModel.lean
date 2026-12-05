module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fort, David Nowak, Vlad Rusu,
   "Pleasant Imperative Program Proofs with GallinaC", arXiv:2509.13019,
   https://arxiv.org/abs/2509.13019, DOI: https://doi.org/10.4204/EPTCS.427.2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2509_13019.ProgramMonad

import Mathlib.Data.Set.Finite.Range

/-!
# GallinaC Memory Model: Store, Provenance Heap, and Primitive Commands

Formalization of Section 3 (`sec:lang`, `main.tex:250-329`) of
Frédéric Fort, David Nowak, and Vlad Rusu, *Pleasant Imperative Program Proofs with GallinaC*
(`arXiv:2509.13019`, DOI `10.4204/EPTCS.427.2`).

## Main definitions

- `BlockId`, `Loc`, `Ptr`, `ptrShiftFw`, `Val`: runtime values (unit, booleans, 64-bit unsigned
  integers, and pointers carrying an allocation provenance `BlockId` and word offset, plus `null`).
- `Store`, `Heap`, `State`: program state consisting of a mutable variable store (`var` variables,
  distinct from immutable `do`-bound temporaries) and a finite provenance-tagged heap with both
  cell ownership (`cells`) and block-allocation tokens (`blocks`) enabling frame-safe deallocation.
- `Heap.disjoint`, `Heap.union`, `Heap.Partition`: separation-algebra heap partitioning used by
  Section 4's shallow separation logic (`fig:seplog/shallow`).
- `readVar`, `writeVar`, `varBind`, `alloc`, `readPtr`, `writePtr`, `free`: primitive imperative
  commands in `Program State`.

## Main results

- Heap partitioning algebra (`Heap.Partition.comm`, `Heap.Partition.assoc_left`,
  `Heap.Partition.assoc_right`, `Heap.Partition.empty_left`, `Heap.Partition.empty_right`,
  `Heap.Partition.cancel_left`).
- Provenance safety theorems: `readPtr_null_eq_fail`, `writePtr_null_eq_fail`,
  `readPtr_out_of_provenance_fails`, `readPtr_after_free_fails`, `free_twice_fails`, and
  `free_nonzero_offset_fails`.
-/

public section

namespace Papers.arxiv_2509_13019

/-- Allocation provenance identifier for a heap memory region (`main.tex:319-326`). -/
public abbrev BlockId := ℕ

/-- Provenance-tagged heap cell address `(block, wordOffset)`. -/
public abbrev Loc := BlockId × ℕ

/-- A GallinaC pointer: either the sentinel `NULL` or a provenance-tagged address `(block, offset)`
(`main.tex:259, 319-326`). -/
public inductive Ptr where
  /-- Null sentinel pointer `NULL`. -/
  | null
  /-- Address with allocation provenance `block` and word offset `offset`. -/
  | addr (block : BlockId) (offset : ℕ)
  deriving DecidableEq, Repr

/-- Forward pointer shift preserving provenance (`e_ptr_shift_fw`, `main.tex:159, 548`). -/
@[expose]
public def ptrShiftFw : Ptr → ℕ → Option Ptr
  | .null, _ => none
  | .addr b off, k => some (.addr b (off + k))

/-- Shifting `NULL` forward always yields `none`. -/
@[simp]
theorem ptrShiftFw_null (k : ℕ) : ptrShiftFw Ptr.null k = none := rfl

/-- Shifting an address `(b, off)` forward by `k` yields `(b, off + k)`. -/
@[simp]
theorem ptrShiftFw_addr (b off k : ℕ) :
    ptrShiftFw (Ptr.addr b off) k = some (Ptr.addr b (off + k)) := rfl

/-- GallinaC runtime values: unit `tt`, booleans, fixed-width 64-bit unsigned integers, and
provenance-tagged pointers (`main.tex:254-261, 297-301`). -/
public inductive Val where
  /-- Unit value `tt`. -/
  | unit
  /-- Boolean value. -/
  | bool (b : Bool)
  /-- Fixed-width 64-bit unsigned integer. -/
  | uint (n : BitVec 64)
  /-- Pointer value (possibly `Ptr.null`). -/
  | ptr (p : Ptr)
  deriving DecidableEq, Repr

/-- Mutable variable store mapping variable names to their live values (`main.tex:308-316`). -/
public abbrev Store := String → Option Val

namespace Store

/-- Empty variable store with no declared `var` variables. -/
@[expose]
public def empty : Store := fun _ ↦ none

/-- Update variable `v` in store `σ` to optional value `val`. -/
@[expose]
public def update (σ : Store) (v : String) (val : Option Val) : Store :=
  fun w ↦ if w = v then val else σ w

/-- Set variable `v` in store `σ` to `some val`. -/
@[expose]
public def set (σ : Store) (v : String) (val : Val) : Store :=
  σ.update v (some val)

@[simp]
theorem update_same (σ : Store) (v : String) (val : Option Val) :
    σ.update v val v = val := by
  simp [update]

@[simp]
theorem update_ne (σ : Store) {v w : String} (h : w ≠ v) (val : Option Val) :
    σ.update v val w = σ w := by
  simp [update, h]

@[simp]
theorem set_same (σ : Store) (v : String) (val : Val) :
    σ.set v val v = some val := by
  simp [set]

@[simp]
theorem set_ne (σ : Store) {v w : String} (h : w ≠ v) (val : Val) :
    σ.set v val w = σ w := by
  simp [set, h]

@[simp]
theorem update_update_same (σ : Store) (v : String) (val₁ val₂ : Option Val) :
    (σ.update v val₁).update v val₂ = σ.update v val₂ := by
  funext w
  by_cases h : w = v <;> simp [update, h]

/-- Pointwise characterization of `Store.update`. -/
theorem update_eq (σ : Store) (v w : String) (val : Option Val) :
    σ.update v val w = if w = v then val else σ w := rfl

/-- Updating `v` with its existing value leaves the store unchanged. -/
@[simp]
theorem update_self (σ : Store) (v : String) :
    σ.update v (σ v) = σ := by
  funext w
  by_cases h : w = v <;> simp [update, h]

/-- Restoring `v` to its prior value after a temporary update recovers the original store. -/
theorem update_restore (σ : Store) (v : String) (val : Option Val) :
    (σ.update v val).update v (σ v) = σ := by
  simp

end Store

/-- Provenance-tagged heap with finite cell support and finite block-allocation tokens
(`main.tex:318-328`). Splitting `cells` allows field-level separation (e.g. separating the `val`
and `next` words of a 2-word linked-list node), while `blocks` tracks full-block deallocation
authority so `free` is frame-safe. -/
@[ext]
public structure Heap where
  /-- Live provenance-tagged cells `(block, offset) ↦ val`. -/
  cells : Loc → Option Val
  /-- Allocation size tokens `block ↦ size` granting authority to `free` block `block`. -/
  blocks : BlockId → Option ℕ
  /-- Finiteness of the allocated cell domain. -/
  cells_finite : {ℓ : Loc | cells ℓ ≠ none}.Finite
  /-- Finiteness of the allocated block-token domain. -/
  blocks_finite : {b : BlockId | blocks b ≠ none}.Finite

namespace Heap

/-- Empty heap containing no cells and no block tokens. -/
public def empty : Heap where
  cells := fun _ ↦ none
  blocks := fun _ ↦ none
  cells_finite := by simp
  blocks_finite := by simp

@[simp]
theorem empty_cells (ℓ : Loc) : Heap.empty.cells ℓ = none := by rfl

@[simp]
theorem empty_blocks (b : BlockId) : Heap.empty.blocks b = none := by rfl

/-- Singleton heap owning a single cell `ℓ ↦ v` and no block tokens. -/
public def singletonCell (ℓ : Loc) (v : Val) : Heap where
  cells := fun ℓ' ↦ if ℓ' = ℓ then some v else none
  blocks := fun _ ↦ none
  cells_finite := by
    refine (Set.finite_singleton ℓ).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hx
    exact hx.1
  blocks_finite := by simp

@[simp]
theorem singletonCell_cells_same (ℓ : Loc) (v : Val) :
    (singletonCell ℓ v).cells ℓ = some v := by
  simp [singletonCell]

@[simp]
theorem singletonCell_cells_ne {ℓ ℓ' : Loc} (h : ℓ' ≠ ℓ) (v : Val) :
    (singletonCell ℓ v).cells ℓ' = none := by
  simp [singletonCell, h]

@[simp]
theorem singletonCell_blocks (ℓ : Loc) (v : Val) (b : BlockId) :
    (singletonCell ℓ v).blocks b = none := by rfl

/-- Singleton heap owning only the deallocation token `b ↦ n` and no cells. -/
public def singletonBlockToken (b : BlockId) (n : ℕ) : Heap where
  cells := fun _ ↦ none
  blocks := fun b' ↦ if b' = b then some n else none
  cells_finite := by simp
  blocks_finite := by
    refine (Set.finite_singleton b).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hx
    exact hx.1

@[simp]
theorem singletonBlockToken_cells (b : BlockId) (n : ℕ) (ℓ : Loc) :
    (singletonBlockToken b n).cells ℓ = none := by rfl

@[simp]
theorem singletonBlockToken_blocks_same (b : BlockId) (n : ℕ) :
    (singletonBlockToken b n).blocks b = some n := by
  simp [singletonBlockToken]

@[simp]
theorem singletonBlockToken_blocks_ne {b b' : BlockId} (h : b' ≠ b) (n : ℕ) :
    (singletonBlockToken b n).blocks b' = none := by
  simp [singletonBlockToken, h]

/-- Heap fragment corresponding to a freshly allocated block `b` of `n` words initialized to
`init`, together with its block token `b ↦ n`. -/
public def allocBlock (b : BlockId) (n : ℕ) (init : Val) : Heap where
  cells := fun ℓ ↦ if ℓ.1 = b ∧ ℓ.2 < n then some init else none
  blocks := fun b' ↦ if b' = b then some n else none
  cells_finite := by
    refine ((Set.finite_lt_nat n).image (fun k ↦ (b, k))).subset ?_
    intro ℓ hℓ
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hℓ
    rcases ℓ with ⟨b', k⟩
    rcases hℓ.1 with ⟨rfl, hk⟩
    exact ⟨k, hk, rfl⟩
  blocks_finite := by
    refine (Set.finite_singleton b).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hx
    exact hx.1

@[simp]
theorem allocBlock_cells (b : BlockId) (n : ℕ) (init : Val) (ℓ : Loc) :
    (allocBlock b n init).cells ℓ = if ℓ.1 = b ∧ ℓ.2 < n then some init else none := by rfl

@[simp]
theorem allocBlock_blocks (b : BlockId) (n : ℕ) (init : Val) (b' : BlockId) :
    (allocBlock b n init).blocks b' = if b' = b then some n else none := by rfl

/-- Disjointness of two heaps across both cells and block tokens. -/
public def disjoint (h₁ h₂ : Heap) : Prop :=
  (∀ ℓ, h₁.cells ℓ = none ∨ h₂.cells ℓ = none) ∧
  (∀ b, h₁.blocks b = none ∨ h₂.blocks b = none)

theorem disjoint_iff {h₁ h₂ : Heap} :
    h₁.disjoint h₂ ↔
      (∀ ℓ, h₁.cells ℓ = none ∨ h₂.cells ℓ = none) ∧
      (∀ b, h₁.blocks b = none ∨ h₂.blocks b = none) := Iff.rfl

theorem disjoint_symm {h₁ h₂ : Heap} (h : h₁.disjoint h₂) : h₂.disjoint h₁ :=
  ⟨fun ℓ ↦ (h.1 ℓ).symm, fun b ↦ (h.2 b).symm⟩

theorem disjoint_empty_left (h : Heap) : Heap.empty.disjoint h :=
  ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩

theorem disjoint_empty_right (h : Heap) : h.disjoint Heap.empty :=
  ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl⟩

/-- Left-biased union of two heaps (coincides with disjoint union when `h₁.disjoint h₂`). -/
public def union (h₁ h₂ : Heap) : Heap where
  cells := fun ℓ ↦ (h₁.cells ℓ).or (h₂.cells ℓ)
  blocks := fun b ↦ (h₁.blocks b).or (h₂.blocks b)
  cells_finite := by
    refine (h₁.cells_finite.union h₂.cells_finite).subset ?_
    intro ℓ hℓ
    simp only [Set.mem_ofPred_eq, ne_eq] at hℓ
    cases h1 : h₁.cells ℓ with
    | some v => exact Or.inl (by simp [h1])
    | none =>
      cases h2 : h₂.cells ℓ with
      | some v => exact Or.inr (by simp [h2])
      | none => simp [h1, h2] at hℓ
  blocks_finite := by
    refine (h₁.blocks_finite.union h₂.blocks_finite).subset ?_
    intro b hb
    simp only [Set.mem_ofPred_eq, ne_eq] at hb
    cases h1 : h₁.blocks b with
    | some n => exact Or.inl (by simp [h1])
    | none =>
      cases h2 : h₂.blocks b with
      | some n => exact Or.inr (by simp [h2])
      | none => simp [h1, h2] at hb

@[simp]
theorem union_cells (h₁ h₂ : Heap) (ℓ : Loc) :
    (h₁.union h₂).cells ℓ = (h₁.cells ℓ).or (h₂.cells ℓ) := by rfl

@[simp]
theorem union_blocks (h₁ h₂ : Heap) (b : BlockId) :
    (h₁.union h₂).blocks b = (h₁.blocks b).or (h₂.blocks b) := by rfl

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  apply Heap.ext <;> funext x <;> simp

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext <;> funext x <;> simp

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext ℓ
    simp only [union_cells]
    cases h₁.cells ℓ <;> simp
  · funext b
    simp only [union_blocks]
    cases h₁.blocks b <;> simp

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext ℓ
    simp only [union_cells]
    rcases hd.1 ℓ with h1 | h2
    · simp [h1]
    · simp [h2]
  · funext b
    simp only [union_blocks]
    rcases hd.2 b with h1 | h2
    · simp [h1]
    · simp [h2]

/-- Heap partitioning predicate `Partition h h₁ h₂` (`fig:seplog/shallow`, `main.tex:352`):
`h₁` and `h₂` are disjoint and their union is `h`. -/
public def Partition (h h₁ h₂ : Heap) : Prop :=
  h₁.disjoint h₂ ∧ h = h₁.union h₂

namespace Partition

theorem eq_union {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂) : h = h₁.union h₂ := hp.2

theorem is_disjoint {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂) : h₁.disjoint h₂ := hp.1

theorem of_disjoint {h₁ h₂ : Heap} (hd : h₁.disjoint h₂) : Partition (h₁.union h₂) h₁ h₂ :=
  ⟨hd, rfl⟩

theorem comm {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂) : Partition h h₂ h₁ :=
  ⟨disjoint_symm hp.1, hp.2.trans (union_comm_of_disjoint hp.1)⟩

theorem empty_left (h : Heap) : Partition h Heap.empty h :=
  ⟨disjoint_empty_left h, (union_empty_left h).symm⟩

theorem empty_right (h : Heap) : Partition h h Heap.empty :=
  ⟨disjoint_empty_right h, (union_empty_right h).symm⟩

theorem assoc_left {h h₁₂ h₁ h₂ h₃ : Heap}
    (hp₁ : Partition h h₁₂ h₃) (hp₂ : Partition h₁₂ h₁ h₂) :
    ∃ h₂₃, Partition h h₁ h₂₃ ∧ Partition h₂₃ h₂ h₃ := by
  have hd23 : h₂.disjoint h₃ := by
    refine ⟨fun ℓ ↦ ?_, fun b ↦ ?_⟩
    · rcases hp₁.1.1 ℓ with h12 | h3
      · rw [hp₂.2, union_cells] at h12
        cases h2c : h₂.cells ℓ with
        | none => exact Or.inl rfl
        | some v =>
          cases h1c : h₁.cells ℓ <;> simp [h1c, h2c] at h12
      · exact Or.inr h3
    · rcases hp₁.1.2 b with h12 | h3
      · rw [hp₂.2, union_blocks] at h12
        cases h2b : h₂.blocks b with
        | none => exact Or.inl rfl
        | some n =>
          cases h1b : h₁.blocks b <;> simp [h1b, h2b] at h12
      · exact Or.inr h3
  refine ⟨h₂.union h₃, ⟨⟨fun ℓ ↦ ?_, fun b ↦ ?_⟩, ?_⟩, ⟨hd23, rfl⟩⟩
  · cases h1c : h₁.cells ℓ with
    | none => exact Or.inl rfl
    | some v =>
      have h2c : h₂.cells ℓ = none := by
        rcases hp₂.1.1 ℓ with h1' | h2'
        · simp [h1c] at h1'
        · exact h2'
      have h3c : h₃.cells ℓ = none := by
        rcases hp₁.1.1 ℓ with h12 | h3'
        · rw [hp₂.2, union_cells, h1c] at h12
          simp at h12
        · exact h3'
      exact Or.inr (by simp [h2c, h3c])
  · cases h1b : h₁.blocks b with
    | none => exact Or.inl rfl
    | some n =>
      have h2b : h₂.blocks b = none := by
        rcases hp₂.1.2 b with h1' | h2'
        · simp [h1b] at h1'
        · exact h2'
      have h3b : h₃.blocks b = none := by
        rcases hp₁.1.2 b with h12 | h3'
        · rw [hp₂.2, union_blocks, h1b] at h12
          simp at h12
        · exact h3'
      exact Or.inr (by simp [h2b, h3b])
  · rw [hp₁.2, hp₂.2, union_assoc]

theorem assoc_right {h h₂₃ h₁ h₂ h₃ : Heap}
    (hp₁ : Partition h h₁ h₂₃) (hp₂ : Partition h₂₃ h₂ h₃) :
    ∃ h₁₂, Partition h h₁₂ h₃ ∧ Partition h₁₂ h₁ h₂ := by
  obtain ⟨h₂₁, hp1', hp2'⟩ := assoc_left hp₁.comm hp₂.comm
  exact ⟨h₂₁, hp1'.comm, hp2'.comm⟩

theorem cancel_left {h h₁ h₂ h₂' : Heap}
    (hp : Partition h h₁ h₂) (hp' : Partition h h₁ h₂') : h₂ = h₂' := by
  apply Heap.ext
  · funext ℓ
    have hEq : (h₁.union h₂).cells ℓ = (h₁.union h₂').cells ℓ := by
      rw [← hp.2, ← hp'.2]
    simp only [union_cells] at hEq
    cases h1c : h₁.cells ℓ with
    | none => simpa [h1c] using hEq
    | some v =>
      have h2c : h₂.cells ℓ = none := by
        rcases hp.1.1 ℓ with h1' | h2'
        · simp [h1c] at h1'
        · exact h2'
      have h2c' : h₂'.cells ℓ = none := by
        rcases hp'.1.1 ℓ with h1' | h2'
        · simp [h1c] at h1'
        · exact h2'
      rw [h2c, h2c']
  · funext b
    have hEq : (h₁.union h₂).blocks b = (h₁.union h₂').blocks b := by
      rw [← hp.2, ← hp'.2]
    simp only [union_blocks] at hEq
    cases h1b : h₁.blocks b with
    | none => simpa [h1b] using hEq
    | some n =>
      have h2b : h₂.blocks b = none := by
        rcases hp.1.2 b with h1' | h2'
        · simp [h1b] at h1'
        · exact h2'
      have h2b' : h₂'.blocks b = none := by
        rcases hp'.1.2 b with h1' | h2'
        · simp [h1b] at h1'
        · exact h2'
      rw [h2b, h2b']

theorem cells_left_some {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂) {ℓ : Loc} {v : Val}
    (hv : h₁.cells ℓ = some v) : h.cells ℓ = some v := by
  rw [hp.2, union_cells, hv]
  rfl

theorem blocks_left_some {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂) {b : BlockId} {n : ℕ}
    (hn : h₁.blocks b = some n) : h.blocks b = some n := by
  rw [hp.2, union_blocks, hn]
  rfl

end Partition

/-- Overwrite cell `ℓ` in heap `h` with value `v`. -/
public def writeCell (h : Heap) (ℓ : Loc) (v : Val) : Heap where
  cells := fun ℓ' ↦ if ℓ' = ℓ then some v else h.cells ℓ'
  blocks := h.blocks
  cells_finite := by
    refine (h.cells_finite.union (Set.finite_singleton ℓ)).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_cases hEq : x = ℓ
    · exact Or.inr hEq
    · exact Or.inl (by simpa [hEq] using hx)
  blocks_finite := h.blocks_finite

@[simp]
theorem writeCell_cells_same (h : Heap) (ℓ : Loc) (v : Val) :
    (h.writeCell ℓ v).cells ℓ = some v := by
  simp [writeCell]

@[simp]
theorem writeCell_cells_ne (h : Heap) {ℓ ℓ' : Loc} (hne : ℓ' ≠ ℓ) (v : Val) :
    (h.writeCell ℓ v).cells ℓ' = h.cells ℓ' := by
  simp [writeCell, hne]

@[simp]
theorem writeCell_blocks (h : Heap) (ℓ : Loc) (v : Val) (b : BlockId) :
    (h.writeCell ℓ v).blocks b = h.blocks b := by rfl

theorem writeCell_partition {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂)
    {ℓ : Loc} {v₀ : Val} (hown : h₁.cells ℓ = some v₀) (v : Val) :
    Partition (h.writeCell ℓ v) (h₁.writeCell ℓ v) h₂ := by
  have h2none : h₂.cells ℓ = none := by
    rcases hp.1.1 ℓ with h1 | h2
    · simp [hown] at h1
    · exact h2
  refine ⟨⟨fun ℓ' ↦ ?_, hp.1.2⟩, ?_⟩
  · by_cases hEq : ℓ' = ℓ
    · subst hEq
      exact Or.inr h2none
    · simpa [writeCell, hEq] using hp.1.1 ℓ'
  · apply Heap.ext
    · funext ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        simp [writeCell]
      · simp [writeCell, hEq, hp.2]
    · funext b
      simp [writeCell, hp.2]

/-- Remove block `b`'s allocation token and its `n` cells `(b, 0), ..., (b, n - 1)`. -/
public def freeBlock (h : Heap) (b : BlockId) (n : ℕ) : Heap where
  cells := fun ℓ ↦ if ℓ.1 = b ∧ ℓ.2 < n then none else h.cells ℓ
  blocks := fun b' ↦ if b' = b then none else h.blocks b'
  cells_finite := by
    refine h.cells_finite.subset ?_
    intro ℓ hℓ
    simp only [Set.mem_ofPred_eq, ne_eq] at hℓ ⊢
    by_cases hcond : ℓ.1 = b ∧ ℓ.2 < n
    · simp [hcond] at hℓ
    · simpa [hcond] using hℓ
  blocks_finite := by
    refine h.blocks_finite.subset ?_
    intro b' hb'
    simp only [Set.mem_ofPred_eq, ne_eq] at hb' ⊢
    by_cases hEq : b' = b
    · simp [hEq] at hb'
    · simpa [hEq] using hb'

@[simp]
theorem freeBlock_cells (h : Heap) (b : BlockId) (n : ℕ) (ℓ : Loc) :
    (h.freeBlock b n).cells ℓ = if ℓ.1 = b ∧ ℓ.2 < n then none else h.cells ℓ := by rfl

@[simp]
theorem freeBlock_blocks (h : Heap) (b : BlockId) (n : ℕ) (b' : BlockId) :
    (h.freeBlock b n).blocks b' = if b' = b then none else h.blocks b' := by rfl

theorem freeBlock_partition {h h₁ h₂ : Heap} (hp : Partition h h₁ h₂)
    {b : BlockId} {n : ℕ} (htok : h₁.blocks b = some n)
    (hcells : ∀ k < n, h₁.cells (b, k) ≠ none) :
    Partition (h.freeBlock b n) (h₁.freeBlock b n) h₂ := by
  have h2tok : h₂.blocks b = none := by
    rcases hp.1.2 b with h1 | h2
    · simp [htok] at h1
    · exact h2
  have h2cells : ∀ k < n, h₂.cells (b, k) = none := by
    intro k hk
    rcases hp.1.1 (b, k) with h1 | h2
    · exact False.elim (hcells k hk h1)
    · exact h2
  refine ⟨⟨fun ℓ ↦ ?_, fun b' ↦ ?_⟩, ?_⟩
  · by_cases hcond : ℓ.1 = b ∧ ℓ.2 < n
    · exact Or.inl (by simp [freeBlock, hcond])
    · simpa [freeBlock, hcond] using hp.1.1 ℓ
  · by_cases hEq : b' = b
    · subst hEq
      exact Or.inl (by simp [freeBlock])
    · simpa [freeBlock, hEq] using hp.1.2 b'
  · apply Heap.ext
    · funext ℓ
      by_cases hcond : ℓ.1 = b ∧ ℓ.2 < n
      · rcases ℓ with ⟨b', k⟩
        simp only at hcond
        rcases hcond with ⟨rfl, hk⟩
        simp [freeBlock, hk, h2cells k hk]
      · simp [freeBlock, hcond, hp.2]
    · funext b'
      by_cases hEq : b' = b
      · subst hEq
        simp [freeBlock, h2tok]
      · simp [freeBlock, hEq, hp.2]

/-- Every finite heap has an unused provenance identifier `b`. -/
theorem exists_freshBlock (h : Heap) :
    ∃ b : BlockId, (∀ off, h.cells (b, off) = none) ∧ h.blocks b = none := by
  have hfin : ((Prod.fst '' {ℓ : Loc | h.cells ℓ ≠ none}) ∪
      {b : BlockId | h.blocks b ≠ none}).Finite :=
    (h.cells_finite.image Prod.fst).union h.blocks_finite
  have hinf : (Set.univ : Set BlockId).Infinite := Set.infinite_univ
  obtain ⟨b, _, hb⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨b, fun off ↦ ?_, ?_⟩
  · by_contra hne
    exact hb (Or.inl ⟨(b, off), hne, rfl⟩)
  · by_contra hne
    exact hb (Or.inr hne)

/-- Canonical fresh provenance block identifier for heap `h`. -/
public noncomputable def freshBlock (h : Heap) : BlockId := by
  classical
  exact Nat.find h.exists_freshBlock

theorem freshBlock_cells (h : Heap) (off : ℕ) :
    h.cells (h.freshBlock, off) = none := by
  classical
  exact (Nat.find_spec h.exists_freshBlock).1 off

theorem freshBlock_blocks (h : Heap) :
    h.blocks h.freshBlock = none := by
  classical
  exact (Nat.find_spec h.exists_freshBlock).2

theorem disjoint_allocBlock_fresh (h : Heap) (n : ℕ) (init : Val) :
    h.disjoint (allocBlock h.freshBlock n init) := by
  refine ⟨fun ℓ ↦ ?_, fun b ↦ ?_⟩
  · by_cases hcond : ℓ.1 = h.freshBlock ∧ ℓ.2 < n
    · rcases ℓ with ⟨b, off⟩
      simp only at hcond
      rw [hcond.1]
      exact Or.inl (h.freshBlock_cells off)
    · exact Or.inr (by simp [allocBlock, hcond])
  · by_cases hEq : b = h.freshBlock
    · subst hEq
      exact Or.inl h.freshBlock_blocks
    · exact Or.inr (by simp [allocBlock, hEq])

end Heap

/-- Complete GallinaC program state pairing a mutable variable store and a provenance-tagged heap
(`fig:seplog/shallow`, `main.tex:350-359`). -/
@[ext]
public structure State where
  /-- Mutable variable store. -/
  store : Store
  /-- Provenance-tagged heap. -/
  heap : Heap

namespace State

/-- Empty initial state with empty store and empty heap. -/
public def empty : State := ⟨Store.empty, Heap.empty⟩

end State

/-- Read mutable variable `v` from the store (`read_var v`, `main.tex:276`). Fails if `v` is not
allocated in the store. -/
@[expose]
public def readVar (v : String) : Program State Val :=
  fun s ↦
    match s.store v with
    | none => Part.some Option.none
    | some val => Part.some (Option.some (val, s))

/-- Write `val` to mutable variable `v` in the store (`write_var v e`, `main.tex:277`). Fails if
`v` is not allocated in the store. -/
@[expose]
public def writeVar (v : String) (val : Val) : Program State Unit :=
  fun s ↦
    match s.store v with
    | none => Part.some Option.none
    | some _ => Part.some (Option.some ((), { s with store := s.store.set v val }))

/-- Declare a scoped mutable store variable `v` initialized by `init`, run `body`, and restore
the outer binding of `v` upon return (`var v <- init; body`, `main.tex:275, 308-311`). -/
@[expose]
public def varBind {A : Type*} (v : String)
    (init : Program State Val) (body : Program State A) : Program State A :=
  bind init fun initVal s ↦
    let old := s.store v
    let s₁ : State := { s with store := s.store.set v initVal }
    (body s₁).bind fun r ↦
      match r with
      | Option.none => Part.some Option.none
      | Option.some (a, s₂) =>
        Part.some (Option.some (a, { s₂ with store := s₂.store.update v old }))

/-- Allocate a fresh provenance block of `n` words initialized to `init`, returning its base
pointer (`alloc n e`, `main.tex:278, 318-323`). -/
public noncomputable def alloc (n : ℕ) (init : Val) : Program State Ptr :=
  fun s ↦
    let b := s.heap.freshBlock
    let h' := s.heap.union (Heap.allocBlock b n init)
    Part.some (Option.some (Ptr.addr b 0, { s with heap := h' }))

/-- Evaluating `alloc n init` on state `s` returns the fresh block base pointer and extended
state. -/
theorem alloc_eq (n : ℕ) (init : Val) (s : State) :
    alloc n init s = Part.some (Option.some (Ptr.addr s.heap.freshBlock 0,
      { s with heap := s.heap.union (Heap.allocBlock s.heap.freshBlock n init) })) := by rfl

/-- Read the heap cell addressed by provenance-tagged pointer `p` (`read_ptr e`, `main.tex:279`).
Fails on `Ptr.null` or out-of-provenance / unallocated addresses. -/
@[expose]
public def readPtr (p : Ptr) : Program State Val :=
  fun s ↦
    match p with
    | .null => Part.some Option.none
    | .addr b off =>
      match s.heap.cells (b, off) with
      | none => Part.some Option.none
      | some v => Part.some (Option.some (v, s))

/-- Write `v` to the heap cell addressed by provenance-tagged pointer `p`
(`write_ptr e1 e2`, `main.tex:280`). Fails on `Ptr.null` or out-of-provenance / unallocated
addresses. -/
@[expose]
public def writePtr (p : Ptr) (v : Val) : Program State Unit :=
  fun s ↦
    match p with
    | .null => Part.some Option.none
    | .addr b off =>
      match s.heap.cells (b, off) with
      | none => Part.some Option.none
      | some _ =>
        Part.some (Option.some ((), { s with heap := s.heap.writeCell (b, off) v }))

/-- Deallocate the heap block referenced by base pointer `p` (`free e`, `main.tex:281`). Succeeds
iff `p = Ptr.addr b 0`, block token `b ↦ n` is present, and all `n` cells of block `b` are live. -/
@[expose]
public def free (p : Ptr) : Program State Unit :=
  fun s ↦
    match p with
    | .null => Part.some Option.none
    | .addr b off =>
      if off = 0 then
        match s.heap.blocks b with
        | none => Part.some Option.none
        | some n =>
          if (List.range n).all (fun k ↦ (s.heap.cells (b, k)).isSome) then
            Part.some (Option.some ((), { s with heap := s.heap.freeBlock b n }))
          else
            Part.some Option.none
      else
        Part.some Option.none

/-- Evaluating `readVar v` on state `s`. -/
theorem readVar_eval (v : String) (s : State) :
    readVar v s =
      match s.store v with
      | none => Part.some Option.none
      | some val => Part.some (Option.some (val, s)) := rfl

/-- Evaluating `writeVar v val` on state `s`. -/
theorem writeVar_eval (v : String) (val : Val) (s : State) :
    writeVar v val s =
      match s.store v with
      | none => Part.some Option.none
      | some _ => Part.some (Option.some ((), { s with store := s.store.set v val })) := rfl

/-- Evaluating `varBind v init body` as a monadic bind restoring the outer store binding. -/
theorem varBind_eval {A : Type*} (v : String)
    (init : Program State Val) (body : Program State A) (s : State) :
    varBind v init body s =
      bind init (fun initVal s₀ ↦
        let old := s₀.store v
        let s₁ : State := { s₀ with store := s₀.store.set v initVal }
        (body s₁).bind fun r ↦
          match r with
          | Option.none => Part.some Option.none
          | Option.some (a, s₂) =>
            Part.some (Option.some (a, { s₂ with store := s₂.store.update v old }))) s := rfl

/-- Evaluating `readPtr p` on state `s`. -/
theorem readPtr_eval (p : Ptr) (s : State) :
    readPtr p s =
      match p with
      | .null => Part.some Option.none
      | .addr b off =>
        match s.heap.cells (b, off) with
        | none => Part.some Option.none
        | some v => Part.some (Option.some (v, s)) := rfl

/-- Evaluating `writePtr p v` on state `s`. -/
theorem writePtr_eval (p : Ptr) (v : Val) (s : State) :
    writePtr p v s =
      match p with
      | .null => Part.some Option.none
      | .addr b off =>
        match s.heap.cells (b, off) with
        | none => Part.some Option.none
        | some _ =>
          Part.some (Option.some ((), { s with heap := s.heap.writeCell (b, off) v })) := rfl

/-- Evaluating `free p` on state `s`. -/
theorem free_eval (p : Ptr) (s : State) :
    free p s =
      match p with
      | .null => Part.some Option.none
      | .addr b off =>
        if off = 0 then
          match s.heap.blocks b with
          | none => Part.some Option.none
          | some n =>
            if (List.range n).all (fun k ↦ (s.heap.cells (b, k)).isSome) then
              Part.some (Option.some ((), { s with heap := s.heap.freeBlock b n }))
            else
              Part.some Option.none
        else
          Part.some Option.none := rfl

/-- Reading `NULL` always fails. -/
@[simp]
theorem readPtr_null_eq_fail : readPtr Ptr.null = fail := rfl

/-- Writing `NULL` always fails. -/
@[simp]
theorem writePtr_null_eq_fail (v : Val) : writePtr Ptr.null v = fail := rfl

/-- Freeing `NULL` always fails. -/
@[simp]
theorem free_null_eq_fail : free Ptr.null = fail := rfl

/-- Freeing an interior pointer (nonzero offset) always fails. -/
theorem free_nonzero_offset_fails (b : BlockId) (k : ℕ) (s : State) :
    free (Ptr.addr b (k + 1)) s = Part.some Option.none := by
  simp [free]

/-- Provenance safety (`main.tex:319-326`): allocating a block of size `n` and accessing at offset
`n` (out of provenance bounds) always fails, regardless of any other allocated blocks in `s`. -/
theorem readPtr_out_of_provenance_fails (n : ℕ) (init : Val) (s : State) :
    bind (alloc n init) (fun p ↦
      match ptrShiftFw p n with
      | none => fail
      | some p' => readPtr p') s = Part.some Option.none := by
  simp [bind_eval, alloc, ptrShiftFw, readPtr, s.heap.freshBlock_cells]

/-- Use-after-free safety: allocating a block of positive size, freeing it, and reading its base
pointer always fails. -/
theorem readPtr_after_free_fails (n : ℕ) (hn : 0 < n) (init : Val) (s : State) :
    bind (alloc n init) (fun p ↦ seq (free p) (readPtr p)) s = Part.some Option.none := by
  simp [bind_eval, seq_eq_bind, alloc, free, readPtr, s.heap.freshBlock_blocks,
    s.heap.freshBlock_cells, hn]

/-- Double-free safety: freeing an already-freed block always fails. -/
theorem free_twice_fails (n : ℕ) (init : Val) (s : State) :
    bind (alloc n init) (fun p ↦ seq (free p) (free p)) s = Part.some Option.none := by
  simp [bind_eval, seq_eq_bind, alloc, free, s.heap.freshBlock_blocks, s.heap.freshBlock_cells]

end Papers.arxiv_2509_13019
