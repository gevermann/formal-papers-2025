module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Jordy Aaldering, Bernard
   van Gastel, Sven-Bodo Scholz, "VQhull: a Fast Planar Quickhull", arXiv:2510.09417,
   https://arxiv.org/abs/2510.09417. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Vectorized Sequential Subset Extraction (`arXiv:2510.09417`, Section 3.1, Algorithm 2)

This module formalizes the vectorized in-place subset extraction algorithm (`Algorithm 2`,
`main.tex:239-347`) from Koopman, Aaldering, van Gastel, and Scholz,
*VQhull: a Fast Planar Quickhull* (`arXiv:2510.09417`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_09417.vcompressMask`, `Papers.arxiv_2510_09417.vcompress`:
  vectorized register compression (`vcompresspd`, Figure 2 `\label{fig:compress}`).
* `Papers.arxiv_2510_09417.sliceList`, `Papers.arxiv_2510_09417.writeSlice`:
  contiguous subarray slicing and in-place slice updates on `Fin n → α`.
* `Papers.arxiv_2510_09417.SubsetExtraction`: operational configuration of Algorithm 2
  (`arr`, `wl`, `rl`, `rr`, `wr`, `bufL`, `bufR`).
* `Papers.arxiv_2510_09417.subsetExtract`: full execution of Algorithm 2 (initialization,
  invariant-preserving `while` loop, and buffer epilogue).
* `Papers.arxiv_2510_09417.ExtractionInvariant`: the four loop invariants of `main.tex:286-291`
  together with exact multiset conservation and the repaired gap-sum inequality
  `(r_l - w_l) + (w_r - r_r) ≥ 2d`.

## Main results

* `Papers.arxiv_2510_09417.ExtractionInvariant.assertion3`:
  `2d ≤ (r_l - w_l) + (w_r - r_r)` implies `d ≤ max (r_l - w_l) (w_r - r_r)` (Assertion 3).
* `Papers.arxiv_2510_09417.subsetExtract_correct`: end-to-end correctness of Algorithm 2
  (`wl ≤ wr ≤ n`, `P[0, w_l) ⊆ S₁`, `P[w_r, n) ⊆ S₂`, and exact multiset equality of
  `P[0, w_l)` with `S₁` and `P[w_r, n)` with `S₂`).
* `Papers.arxiv_2510_09417.counterexample_source_gap_sum_and_min`: concrete counterexample
  (`d = 2, n = 8`) showing that the literal prose expressions `(r_l - w_l) + (r_r - w_l) ≥ 2d`
  and `min (r_l - w_l) (w_r - r_r) ≥ d` in `main.tex:324-327` fail during an execution of
  Algorithm 2, whereas the repaired invariant `(r_l - w_l) + (w_r - r_r) ≥ 2d` and
  `max (r_l - w_l) (w_r - r_r) ≥ d` hold throughout.
* `Papers.arxiv_2510_09417.counterexample_subsetExtract_not_full_perm`: concrete witness showing
  that discarding elements overwrites array slots (`main.tex:232-233, 443`), so the resulting array
  is a permutation on `S₁` and `S₂` rather than a full permutation of `P` (`main.tex:296`).
-/

public section

namespace Papers.arxiv_2510_09417

/-! ### Vectorized Compression Primitive (`vcompresspd`, Figure 2) -/

/-- Compress elements of a length-`d` vector register according to a bitmask `mask : Fin d → Bool`,
preserving their relative order (modeling `vcompresspd`, `main.tex:246-280`). -/
def vcompressMask {α : Type*} {d : ℕ} (reg : Fin d → α) (mask : Fin d → Bool) : List α :=
  (List.finRange d).filterMap fun i ↦ if mask i then some (reg i) else none

/-- Extract the elements of a length-`d` vector register satisfying predicate `p`. -/
def vcompress {α : Type*} {d : ℕ} (reg : Fin d → α) (p : α → Bool) : List α :=
  vcompressMask reg (fun i ↦ p (reg i))

/-- `vcompress reg p` coincides with filtering `List.ofFn reg` by `p`. -/
theorem vcompress_eq_filter {α : Type*} {d : ℕ} (reg : Fin d → α) (p : α → Bool) :
    vcompress reg p = (List.ofFn reg).filter p := by
  have hmap : List.ofFn reg = (List.finRange d).map reg := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  unfold vcompress vcompressMask
  rw [hmap, List.filter_map]
  induction List.finRange d with
  | nil => rfl
  | cons i is ih =>
    simp only [List.filterMap_cons, List.filter_cons, Function.comp_apply]
    by_cases hp : p (reg i) = true <;> simp [hp, ih]

/-- Every element output by `vcompress reg p` satisfies `p`. -/
theorem mem_vcompress {α : Type*} {d : ℕ} {reg : Fin d → α} {p : α → Bool} {x : α}
    (hx : x ∈ vcompress reg p) : p x = true := by
  rw [vcompress_eq_filter, List.mem_filter] at hx
  exact hx.2

/-- Length of `vcompressMask reg mask` is at most the vector width `d`. -/
theorem vcompressMask_length_le {α : Type*} {d : ℕ} (reg : Fin d → α) (mask : Fin d → Bool) :
    (vcompressMask reg mask).length ≤ d := by
  unfold vcompressMask
  calc ((List.finRange d).filterMap _).length
      ≤ (List.finRange d).length := List.length_filterMap_le _ _
    _ = d := List.length_finRange

/-- Length of `vcompress reg p` is at most the vector width `d`. -/
theorem vcompress_length_le {α : Type*} {d : ℕ} (reg : Fin d → α) (p : α → Bool) :
    (vcompress reg p).length ≤ d :=
  vcompressMask_length_le reg _

private theorem list_filter_length_add_le {α : Type*} (l : List α) (p₁ p₂ : α → Bool)
    (hdisj : ∀ x, ¬ (p₁ x = true ∧ p₂ x = true)) :
    (l.filter p₁).length + (l.filter p₂).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    cases h1 : p₁ a <;> cases h2 : p₂ a
    · simp; omega
    · simp; omega
    · simp; omega
    · exfalso; exact hdisj a ⟨h1, h2⟩

/-- For disjoint predicates `p₁, p₂`, the two compressed outputs from one length-`d` register have
combined length at most `d` (`main.tex:324-325`). -/
theorem vcompress_length_add_le {α : Type*} {d : ℕ} (reg : Fin d → α) (p₁ p₂ : α → Bool)
    (hdisj : ∀ x, ¬ (p₁ x = true ∧ p₂ x = true)) :
    (vcompress reg p₁).length + (vcompress reg p₂).length ≤ d := by
  rw [vcompress_eq_filter, vcompress_eq_filter]
  calc ((List.ofFn reg).filter p₁).length + ((List.ofFn reg).filter p₂).length
      ≤ (List.ofFn reg).length := list_filter_length_add_le _ p₁ p₂ hdisj
    _ = d := List.length_ofFn

/-! ### Contiguous Subarray Slicing and In-Place Updates -/

/-- Extract the contiguous slice `arr[lo, hi)` (clamped to `n`) as a `List`. -/
def sliceList {α : Type*} {n : ℕ} (arr : Fin n → α) (lo hi : ℕ) : List α :=
  List.ofFn fun k : Fin (min hi n - lo) ↦ arr ⟨lo + k.val, by omega⟩

/-- Length of `sliceList arr lo hi` when `lo ≤ hi ≤ n`. -/
@[simp]
theorem sliceList_length {α : Type*} {n : ℕ} (arr : Fin n → α) {lo hi : ℕ}
    (hhi : hi ≤ n) : (sliceList arr lo hi).length = hi - lo := by
  unfold sliceList
  simp [Nat.min_eq_left hhi]

/-- Empty slice when `hi ≤ lo`. -/
theorem sliceList_eq_nil {α : Type*} {n : ℕ} (arr : Fin n → α) {lo hi : ℕ}
    (h : hi ≤ lo) : sliceList arr lo hi = [] := by
  unfold sliceList
  apply List.eq_nil_of_length_eq_zero
  simp only [List.length_ofFn]
  omega

/-- Full array slice `arr[0, n)` equals `List.ofFn arr`. -/
theorem sliceList_full {α : Type*} {n : ℕ} (arr : Fin n → α) :
    sliceList arr 0 n = List.ofFn arr := by
  apply List.ext_getElem
  · simp [sliceList]
  · intro i h1 h2
    simp [sliceList]

/-- Element lookup in `sliceList`. -/
theorem sliceList_getElem {α : Type*} {n : ℕ} (arr : Fin n → α) {lo hi : ℕ}
    (hhi : hi ≤ n) (i : ℕ) (hi' : i < (sliceList arr lo hi).length) :
    (sliceList arr lo hi)[i] = arr ⟨lo + i, by
      rw [sliceList_length arr hhi] at hi'; omega⟩ := by
  simp [sliceList]

/-- Membership in `sliceList arr lo hi` corresponds to an index in `[lo, hi)`. -/
theorem mem_sliceList_iff {α : Type*} {n : ℕ} {arr : Fin n → α} {lo hi : ℕ}
    (hhi : hi ≤ n) {x : α} :
    x ∈ sliceList arr lo hi ↔ ∃ i : Fin n, lo ≤ i.val ∧ i.val < hi ∧ arr i = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [sliceList_getElem arr hhi k hk]
    rw [sliceList_length arr hhi] at hk
    refine ⟨⟨lo + k, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
  · rintro ⟨i, hlo, hhi', rfl⟩
    refine ⟨i.val - lo, ?_, ?_⟩
    · rw [sliceList_length arr hhi]; omega
    · rw [sliceList_getElem arr hhi]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Concatenation of adjacent slices: `arr[a, b) ++ arr[b, c) = arr[a, c)`. -/
theorem sliceList_append {α : Type*} {n : ℕ} (arr : Fin n → α) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n) :
    sliceList arr a b ++ sliceList arr b c = sliceList arr a c := by
  have hb : b ≤ n := hbc.trans hc
  apply List.ext_getElem
  · simp only [List.length_append, sliceList_length arr hb, sliceList_length arr hc]
    omega
  · intro i h1 h2
    rw [sliceList_getElem arr hc i h2]
    by_cases hlt : i < (sliceList arr a b).length
    · rw [List.getElem_append_left hlt, sliceList_getElem arr hb i hlt]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), sliceList_getElem arr hc]
      simp only [sliceList_length arr hb] at hlt ⊢
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Congruence of `sliceList` when two arrays agree on `[lo, hi)`. -/
theorem sliceList_congr {α : Type*} {n : ℕ} {arr₁ arr₂ : Fin n → α} {lo hi : ℕ}
    (hhi : hi ≤ n) (h : ∀ i : Fin n, lo ≤ i.val → i.val < hi → arr₁ i = arr₂ i) :
    sliceList arr₁ lo hi = sliceList arr₂ lo hi := by
  apply List.ext_getElem
  · simp [sliceList_length _ hhi]
  · intro i h1 h2
    rw [sliceList_getElem arr₁ hhi i h1, sliceList_getElem arr₂ hhi i h2]
    rw [sliceList_length arr₁ hhi] at h1
    exact h ⟨lo + i, by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- In-place contiguous write of `xs` into `arr` starting at index `start`. -/
def writeSlice {α : Type*} {n : ℕ} (arr : Fin n → α) (start : ℕ) (xs : List α) : Fin n → α :=
  fun i ↦
    if h : start ≤ i.val ∧ i.val < start + xs.length then
      xs[i.val - start]'(by omega)
    else
      arr i

/-- Reading back the exact slice written by `writeSlice` returns `xs`. -/
theorem sliceList_writeSlice_eq {α : Type*} {n : ℕ} (arr : Fin n → α) (start : ℕ) (xs : List α)
    (hbound : start + xs.length ≤ n) :
    sliceList (writeSlice arr start xs) start (start + xs.length) = xs := by
  apply List.ext_getElem
  · rw [sliceList_length _ hbound]; omega
  · intro i h1 h2
    rw [sliceList_getElem _ hbound i h1]
    unfold writeSlice
    have hcond : start ≤ start + i ∧ start + i < start + xs.length := by omega
    simp [hcond]

/-- `writeSlice` leaves every index outside `[start, start + xs.length)` unchanged. -/
theorem writeSlice_of_not_mem {α : Type*} {n : ℕ} (arr : Fin n → α) (start : ℕ) (xs : List α)
    (i : Fin n) (hi : i.val < start ∨ start + xs.length ≤ i.val) :
    writeSlice arr start xs i = arr i := by
  unfold writeSlice
  have hnot : ¬ (start ≤ i.val ∧ i.val < start + xs.length) := by omega
  simp [hnot]

/-- `writeSlice` leaves any disjoint slice `[lo, hi)` unchanged. -/
theorem sliceList_writeSlice_disjoint {α : Type*} {n : ℕ} (arr : Fin n → α)
    (start : ℕ) (xs : List α) {lo hi : ℕ} (hhi : hi ≤ n)
    (hdisj : hi ≤ start ∨ start + xs.length ≤ lo) :
    sliceList (writeSlice arr start xs) lo hi = sliceList arr lo hi := by
  apply sliceList_congr hhi
  intro i hlo hlt
  apply writeSlice_of_not_mem
  omega

/-- Load a length-`d` vector register from `arr[pos, pos + d)`. -/
def loadReg {α : Type*} {n d : ℕ} (arr : Fin n → α) (pos : ℕ) (h : pos + d ≤ n) : Fin d → α :=
  fun k ↦ arr ⟨pos + k.val, by omega⟩

/-- Converting `loadReg arr pos h` to a list equals `sliceList arr pos (pos + d)`. -/
theorem ofFn_loadReg {α : Type*} {n d : ℕ} (arr : Fin n → α) (pos : ℕ) (h : pos + d ≤ n) :
    List.ofFn (loadReg arr pos h) = sliceList arr pos (pos + d) := by
  apply List.ext_getElem
  · simp [sliceList_length arr h]
  · intro i h1 h2
    rw [List.getElem_ofFn, sliceList_getElem arr h i h2]
    rfl

/-! ### Algorithm 2 Operational Semantics (`main.tex:293-315`) -/

/-- Operational configuration of Algorithm 2 (`main.tex:293-315`) on an array of length `n` with
vector register width `d`. -/
@[ext]
structure SubsetExtraction (α : Type*) (n d : ℕ) where
  /-- Current array contents `P[0..n)`. -/
  arr : Fin n → α
  /-- Left write pointer `w_l`. -/
  wl : ℕ
  /-- Left read pointer `r_l`. -/
  rl : ℕ
  /-- Right read pointer `r_r`. -/
  rr : ℕ
  /-- Right write pointer `w_r`. -/
  wr : ℕ
  /-- Left boundary buffer `bufL = P₀[0, d)`. -/
  bufL : Fin d → α
  /-- Right boundary buffer `bufR = P₀[n - d, n)`. -/
  bufR : Fin d → α

/-- Initialization (lines 1–2 of Algorithm 2, `main.tex:298-299`). -/
def initExtraction {α : Type*} {n : ℕ} (P₀ : Fin n → α) (d : ℕ) (hn : 2 * d ≤ n) :
    SubsetExtraction α n d where
  arr := P₀
  wl := 0
  rl := d
  rr := n - d
  wr := n
  bufL := loadReg P₀ 0 (by omega)
  bufR := loadReg P₀ (n - d) (by omega)

/-- Compress one register `reg` into the left (`S₁`) and right (`S₂`) output regions
(lines 9–10 of Algorithm 2, `main.tex:308-309`). -/
def writeReg {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (arr : Fin n → α) (wl wr : ℕ) (reg : Fin d → α) : (Fin n → α) × ℕ × ℕ :=
  let xs₁ := vcompress reg inS₁
  let xs₂ := vcompress reg inS₂
  let arr₁ := writeSlice arr wl xs₁
  let wl' := wl + xs₁.length
  let wr' := wr - xs₂.length
  let arr₂ := writeSlice arr₁ wr' xs₂
  (arr₂, wl', wr')

/-- One iteration of the `while r_l < r_r` loop of Algorithm 2 (`main.tex:300-310`).
Notice line 301's condition `w_l - r_l ≥ r_r - w_r` is evaluated in `ℤ`, matching
`r_l - w_l ≤ w_r - r_r` (reading from the side whose read–write gap is smallest). -/
def extractStep {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (st : SubsetExtraction α n d) : SubsetExtraction α n d :=
  if h : st.rl + d ≤ st.rr ∧ st.rr ≤ n then
    if (st.wl : ℤ) - (st.rl : ℤ) ≥ (st.rr : ℤ) - (st.wr : ℤ) then
      let reg : Fin d → α := loadReg st.arr st.rl (by omega)
      let res := writeReg inS₁ inS₂ st.arr st.wl st.wr reg
      { st with arr := res.1, wl := res.2.1, rl := st.rl + d, wr := res.2.2 }
    else
      let rr' := st.rr - d
      let reg : Fin d → α := loadReg st.arr rr' (by omega)
      let res := writeReg inS₁ inS₂ st.arr st.wl st.wr reg
      { st with arr := res.1, wl := res.2.1, rr := rr', wr := res.2.2 }
  else
    st

/-- Iterate `extractStep` a fixed number `fuel` of times. -/
def extractLoopFuel {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool) :
    ℕ → SubsetExtraction α n d → SubsetExtraction α n d
  | 0, st => st
  | k + 1, st => extractLoopFuel inS₁ inS₂ k (extractStep inS₁ inS₂ st)

/-- The `while r_l < r_r` loop of Algorithm 2 (`main.tex:300-310`), executing
`(r_r - r_l) / d` iterations (one per length-`d` unclassified block). -/
def extractLoop {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (st : SubsetExtraction α n d) : SubsetExtraction α n d :=
  extractLoopFuel inS₁ inS₂ ((st.rr - st.rl) / d) st

/-- Final epilogue (line 11 of Algorithm 2, `main.tex:311`): extract `S₁` and `S₂` from
`bufL` and `bufR` into the remaining gap `[w_l, w_r)`. -/
def extractFinish {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (st : SubsetExtraction α n d) : (Fin n → α) × ℕ × ℕ :=
  let res₁ := writeReg inS₁ inS₂ st.arr st.wl st.wr st.bufL
  writeReg inS₁ inS₂ res₁.1 res₁.2.1 res₁.2.2 st.bufR

/-- Full execution of Algorithm 2 (`main.tex:293-315`) on input array `P₀ : Fin n → α`. -/
def subsetExtract {α : Type*} {n : ℕ} (inS₁ inS₂ : α → Bool) (P₀ : Fin n → α)
    (d : ℕ) (hn : 2 * d ≤ n) : (Fin n → α) × ℕ × ℕ :=
  extractFinish inS₁ inS₂ (extractLoop inS₁ inS₂ (initExtraction P₀ d hn))

/-! ### Loop Invariant and Soundness Proof (`main.tex:284-328`) -/

/-- Complete loop invariant for Algorithm 2 (`main.tex:286-291, 317-328`), capturing Assertions 1–4,
pointer alignment, no-overwrite of unclassified slots, exact multiset conservation of `S₁` and `S₂`,
and the repaired gap-sum inequality `(r_l - w_l) + (w_r - r_r) ≥ 2d`. -/
structure ExtractionInvariant {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (P₀ : Fin n → α) (st : SubsetExtraction α n d) : Prop where
  /-- Pointer ordering `0 ≤ w_l ≤ r_l ≤ r_r ≤ w_r ≤ n`. -/
  wl_le_rl : st.wl ≤ st.rl
  /-- Pointer ordering `r_l ≤ r_r`. -/
  rl_le_rr : st.rl ≤ st.rr
  /-- Pointer ordering `r_r ≤ w_r`. -/
  rr_le_wr : st.rr ≤ st.wr
  /-- Pointer ordering `w_r ≤ n`. -/
  wr_le_n : st.wr ≤ n
  /-- Block alignment of `r_l`. -/
  dvd_rl : d ∣ st.rl
  /-- Block alignment of `r_r`. -/
  dvd_rr : d ∣ st.rr
  /-- Repaired gap-sum invariant: `(r_l - w_l) + (w_r - r_r) ≥ 2d` (`main.tex:324`). -/
  gap_sum : 2 * d ≤ (st.rl - st.wl) + (st.wr - st.rr)
  /-- Assertion 1 (`main.tex:287`): `P[0, w_l) ⊆ S₁`. -/
  left_mem : ∀ i : Fin n, i.val < st.wl → inS₁ (st.arr i) = true
  /-- Assertion 2 (`main.tex:288`): `P[w_r, n) ⊆ S₂`. -/
  right_mem : ∀ i : Fin n, st.wr ≤ i.val → inS₂ (st.arr i) = true
  /-- Unclassified region `[r_l, r_r)` is never overwritten (`main.tex:290, 319-322`). -/
  unclassified_eq : ∀ i : Fin n, st.rl ≤ i.val → i.val < st.rr → st.arr i = P₀ i
  /-- Exact `S₁` multiset conservation across output `[0, w_l)`, unclassified `[r_l, r_r)`,
  and edge buffers `bufL`, `bufR`. -/
  multiset_S₁ :
    (sliceList st.arr 0 st.wl : Multiset α) +
      ((sliceList st.arr st.rl st.rr).filter inS₁ : Multiset α) +
      ((vcompress st.bufL inS₁ : Multiset α) + (vcompress st.bufR inS₁ : Multiset α)) =
      ((List.ofFn P₀).filter inS₁ : Multiset α)
  /-- Exact `S₂` multiset conservation across output `[w_r, n)`, unclassified `[r_l, r_r)`,
  and edge buffers `bufL`, `bufR`. -/
  multiset_S₂ :
    (sliceList st.arr st.wr n : Multiset α) +
      ((sliceList st.arr st.rl st.rr).filter inS₂ : Multiset α) +
      ((vcompress st.bufL inS₂ : Multiset α) + (vcompress st.bufR inS₂ : Multiset α)) =
      ((List.ofFn P₀).filter inS₂ : Multiset α)

/-- Assertion 3 (`main.tex:289`): from `(r_l - w_l) + (w_r - r_r) ≥ 2d`, the **maximum** of the
two gaps is at least `d`, i.e., `r_l - w_l ≥ d ∨ w_r - r_r ≥ d`. -/
theorem ExtractionInvariant.assertion3 {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    {P₀ : Fin n → α} {st : SubsetExtraction α n d}
    (hinv : ExtractionInvariant inS₁ inS₂ P₀ st) :
    d ≤ st.rl - st.wl ∨ d ≤ st.wr - st.rr := by
  have := hinv.gap_sum
  omega

/-- Equivalent maximum form of Assertion 3: `d ≤ max (r_l - w_l) (w_r - r_r)`. -/
theorem ExtractionInvariant.max_gap_ge {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    {P₀ : Fin n → α} {st : SubsetExtraction α n d}
    (hinv : ExtractionInvariant inS₁ inS₂ P₀ st) :
    d ≤ max (st.rl - st.wl) (st.wr - st.rr) := by
  have := hinv.gap_sum
  omega

private theorem ms_init {α : Type*} (a b c : Multiset α) :
    0 + b + (a + c) = a + b + c := by
  rw [Multiset.zero_add, ← Multiset.add_assoc, Multiset.add_comm b a]

private theorem ms_step_l1 {α : Type*} (a b c d : Multiset α) :
    a + b + c + d = a + (b + c) + d := by
  rw [Multiset.add_assoc a b c]

private theorem ms_step_l2 {α : Type*} (a b c d : Multiset α) :
    b + a + c + d = a + (b + c) + d := by
  rw [Multiset.add_comm b a, Multiset.add_assoc a b c]

private theorem ms_step_r1 {α : Type*} (a b c d : Multiset α) :
    a + b + c + d = a + (c + b) + d := by
  rw [Multiset.add_assoc a b c, Multiset.add_comm b c]

private theorem ms_step_r2 {α : Type*} (a b c d : Multiset α) :
    b + a + c + d = a + (c + b) + d := by
  rw [Multiset.add_comm b a, Multiset.add_assoc a b c, Multiset.add_comm b c]

private theorem ms_fin_r {α : Type*} (a b c : Multiset α) :
    c + (b + a) = a + (b + c) := by
  rw [Multiset.add_comm b a, ← Multiset.add_assoc, Multiset.add_comm c a, Multiset.add_assoc,
    Multiset.add_comm c b]

/-- Initialization establishes `ExtractionInvariant` whenever `2d ≤ n` and `d ∣ n`. -/
theorem initExtraction_invariant {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (P₀ : Fin n → α) (hn : 2 * d ≤ n) (hdvd : d ∣ n) :
    ExtractionInvariant inS₁ inS₂ P₀ (initExtraction P₀ d hn) := by
  have hdvd_sub : d ∣ n - d := Nat.dvd_sub hdvd (dvd_refl d)
  have hsplit : List.ofFn P₀ =
      sliceList P₀ 0 d ++ sliceList P₀ d (n - d) ++ sliceList P₀ (n - d) n := by
    rw [sliceList_append P₀ 0 d (n - d) (by omega) (by omega) (by omega),
      sliceList_append P₀ 0 (n - d) n (by omega) (by omega) le_rfl, sliceList_full]
  have hbufL : List.ofFn (loadReg (d := d) P₀ 0 (by omega)) = sliceList P₀ 0 d := by
    simpa using ofFn_loadReg (d := d) P₀ 0 (by omega)
  have hbufR : List.ofFn (loadReg (d := d) P₀ (n - d) (by omega)) = sliceList P₀ (n - d) n := by
    have hnd : n - d + d = n := by omega
    simpa [hnd] using ofFn_loadReg (d := d) P₀ (n - d) (by omega)
  refine
    { wl_le_rl := by simp [initExtraction]
      rl_le_rr := by simp [initExtraction]; omega
      rr_le_wr := by simp [initExtraction]
      wr_le_n := le_rfl
      dvd_rl := dvd_refl d
      dvd_rr := hdvd_sub
      gap_sum := by simp [initExtraction]; omega
      left_mem := fun i hi ↦ by simp [initExtraction] at hi
      right_mem := fun i hi ↦ by simp [initExtraction] at hi; omega
      unclassified_eq := fun _ _ _ ↦ rfl
      multiset_S₁ := ?_
      multiset_S₂ := ?_ }
  · simp only [initExtraction, sliceList_eq_nil _ le_rfl, vcompress_eq_filter, hbufL, hbufR]
    rw [hsplit, List.filter_append, List.filter_append]
    simp only [Multiset.coe_nil, ← Multiset.coe_add]
    exact ms_init _ _ _
  · simp only [initExtraction, sliceList_eq_nil _ le_rfl, vcompress_eq_filter, hbufL, hbufR]
    rw [hsplit, List.filter_append, List.filter_append]
    simp only [Multiset.coe_nil, ← Multiset.coe_add]
    exact ms_init _ _ _

private theorem writeReg_spec {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (arr : Fin n → α) {wl wr : ℕ} (reg : Fin d → α)
    (hwr : wr ≤ n) (hgap : wl + d ≤ wr)
    (hleft : ∀ i : Fin n, i.val < wl → inS₁ (arr i) = true)
    (hright : ∀ i : Fin n, wr ≤ i.val → inS₂ (arr i) = true) :
    let res := writeReg inS₁ inS₂ arr wl wr reg
    res.2.1 = wl + (vcompress reg inS₁).length ∧
    res.2.2 = wr - (vcompress reg inS₂).length ∧
    res.2.1 ≤ res.2.2 ∧
    res.2.2 ≤ n ∧
    (∀ i : Fin n, i.val < res.2.1 → inS₁ (res.1 i) = true) ∧
    (∀ i : Fin n, res.2.2 ≤ i.val → inS₂ (res.1 i) = true) ∧
    (∀ i : Fin n, res.2.1 ≤ i.val → i.val < res.2.2 → res.1 i = arr i) ∧
    sliceList res.1 0 res.2.1 = sliceList arr 0 wl ++ vcompress reg inS₁ ∧
    sliceList res.1 res.2.2 n = vcompress reg inS₂ ++ sliceList arr wr n := by
  set xs₁ := vcompress reg inS₁
  set xs₂ := vcompress reg inS₂
  have hsum : xs₁.length + xs₂.length ≤ d := vcompress_length_add_le reg inS₁ inS₂ hdisj
  have hwl' : wl + xs₁.length ≤ wr - xs₂.length := by omega
  have hwr_le : wr - xs₂.length ≤ n := by omega
  have hxs₁_n : wl + xs₁.length ≤ n := by omega
  have hxs₂_wr : wr - xs₂.length + xs₂.length = wr := by omega
  set arr₁ := writeSlice arr wl xs₁
  set arr₂ := writeSlice arr₁ (wr - xs₂.length) xs₂
  have harr₂_left : sliceList arr₂ 0 (wl + xs₁.length) = sliceList arr 0 wl ++ xs₁ := by
    rw [← sliceList_append arr₂ 0 wl (wl + xs₁.length) (Nat.zero_le wl) (Nat.le_add_right wl _)
      hxs₁_n]
    have h1 : sliceList arr₂ 0 wl = sliceList arr₁ 0 wl :=
      sliceList_writeSlice_disjoint arr₁ _ xs₂ (by omega) (Or.inl (by omega))
    have h1' : sliceList arr₁ 0 wl = sliceList arr 0 wl :=
      sliceList_writeSlice_disjoint arr _ xs₁ (by omega) (Or.inl le_rfl)
    have h2 : sliceList arr₂ wl (wl + xs₁.length) = sliceList arr₁ wl (wl + xs₁.length) :=
      sliceList_writeSlice_disjoint arr₁ _ xs₂ hxs₁_n (Or.inl hwl')
    have h2' : sliceList arr₁ wl (wl + xs₁.length) = xs₁ :=
      sliceList_writeSlice_eq arr wl xs₁ hxs₁_n
    rw [h1, h1', h2, h2']
  have harr₂_right : sliceList arr₂ (wr - xs₂.length) n = xs₂ ++ sliceList arr wr n := by
    rw [← sliceList_append arr₂ (wr - xs₂.length) wr n (Nat.sub_le wr _) hwr le_rfl]
    have h1 : sliceList arr₂ (wr - xs₂.length) wr = xs₂ := by
      have h := sliceList_writeSlice_eq arr₁ (wr - xs₂.length) xs₂ (by omega)
      simpa [hxs₂_wr] using h
    have h2 : sliceList arr₂ wr n = sliceList arr₁ wr n :=
      sliceList_writeSlice_disjoint arr₁ _ xs₂ le_rfl (Or.inr (by omega))
    have h2' : sliceList arr₁ wr n = sliceList arr wr n :=
      sliceList_writeSlice_disjoint arr _ xs₁ le_rfl (Or.inr (by omega))
    rw [h1, h2, h2']
  refine ⟨rfl, rfl, hwl', hwr_le, ?_, ?_, ?_, harr₂_left, harr₂_right⟩
  · intro i hi
    change inS₁ (arr₂ i) = true
    have hmem : arr₂ i ∈ sliceList arr₂ 0 (wl + xs₁.length) :=
      (mem_sliceList_iff hxs₁_n).mpr ⟨i, Nat.zero_le _, hi, rfl⟩
    rw [harr₂_left, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · rcases (mem_sliceList_iff (by omega)).mp hmem with ⟨j, _, hjlt, hjeq⟩
      exact hjeq ▸ hleft j hjlt
    · exact mem_vcompress hmem
  · intro i hi
    change inS₂ (arr₂ i) = true
    have hmem : arr₂ i ∈ sliceList arr₂ (wr - xs₂.length) n :=
      (mem_sliceList_iff le_rfl).mpr ⟨i, hi, i.isLt, rfl⟩
    rw [harr₂_right, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact mem_vcompress hmem
    · rcases (mem_sliceList_iff le_rfl).mp hmem with ⟨j, hjge, _, hjeq⟩
      exact hjeq ▸ hright j hjge
  · intro i hlo hhi
    change writeSlice arr₁ (wr - xs₂.length) xs₂ i = arr i
    rw [writeSlice_of_not_mem arr₁ (wr - xs₂.length) xs₂ i (Or.inl hhi),
      show arr₁ i = writeSlice arr wl xs₁ i from rfl,
      writeSlice_of_not_mem arr wl xs₁ i (Or.inr hlo)]

/-- Each iteration of Algorithm 2 preserves `ExtractionInvariant` (`main.tex:317-328`). -/
theorem extractStep_invariant {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    {P₀ : Fin n → α} {st : SubsetExtraction α n d}
    (hinv : ExtractionInvariant inS₁ inS₂ P₀ st) :
    ExtractionInvariant inS₁ inS₂ P₀ (extractStep inS₁ inS₂ st) := by
  unfold extractStep
  split_ifs with hcond hside
  · have hwl_le_rl := hinv.wl_le_rl
    have hrl_le_rr := hinv.rl_le_rr
    have hrr_le_wr := hinv.rr_le_wr
    have hwr_le_n := hinv.wr_le_n
    have hgap_sum := hinv.gap_sum
    have hleft_le_right : st.rl - st.wl ≤ st.wr - st.rr := by omega
    have hright_ge : d ≤ st.wr - st.rr := by omega
    set reg : Fin d → α := loadReg st.arr st.rl (by omega)
    have hspec := writeReg_spec hdisj st.arr reg hwr_le_n (by omega) hinv.left_mem hinv.right_mem
    rcases hspec with ⟨hwl', hwr', hwl'_le_wr', hwr'_le_n, hleft', hright', hmid', hsliceL, hsliceR⟩
    have hxs_sum := vcompress_length_add_le reg inS₁ inS₂ hdisj
    have hxs₁_le := vcompress_length_le reg inS₁
    have hxs₂_le := vcompress_length_le reg inS₂
    set res := writeReg inS₁ inS₂ st.arr st.wl st.wr reg
    have hrl'_ge_wl' : res.2.1 ≤ st.rl + d := by omega
    have hrr_le_wr' : st.rr ≤ res.2.2 := by omega
    have huncl : ∀ i : Fin n, st.rl + d ≤ i.val → i.val < st.rr → res.1 i = P₀ i := by
      intro i hlo hhi
      rw [hmid' i (by omega) (by omega)]
      exact hinv.unclassified_eq i (by omega) hhi
    have hslice_uncl : sliceList res.1 (st.rl + d) st.rr = sliceList st.arr (st.rl + d) st.rr := by
      apply sliceList_congr hcond.2
      intro i hlo hhi
      exact hmid' i (by omega) (by omega)
    have hsplit : sliceList st.arr st.rl st.rr =
        List.ofFn reg ++ sliceList st.arr (st.rl + d) st.rr := by
      rw [ofFn_loadReg, sliceList_append st.arr st.rl (st.rl + d) st.rr
        (Nat.le_add_right _ _) hcond.1 hcond.2]
    refine
      { wl_le_rl := hrl'_ge_wl'
        rl_le_rr := hcond.1
        rr_le_wr := hrr_le_wr'
        wr_le_n := hwr'_le_n
        dvd_rl := Nat.dvd_add hinv.dvd_rl (dvd_refl d)
        dvd_rr := hinv.dvd_rr
        gap_sum := by change 2 * d ≤ (st.rl + d - res.2.1) + (res.2.2 - st.rr); omega
        left_mem := hleft'
        right_mem := hright'
        unclassified_eq := huncl
        multiset_S₁ := ?_
        multiset_S₂ := ?_ }
    · dsimp only
      rw [hsliceL, hslice_uncl, vcompress_eq_filter]
      have h1 := hinv.multiset_S₁
      rw [hsplit, List.filter_append] at h1
      simp only [← Multiset.coe_add] at h1 ⊢
      rw [← h1]
      exact ms_step_l1 _ _ _ _
    · dsimp only
      rw [hsliceR, hslice_uncl, vcompress_eq_filter]
      have h2 := hinv.multiset_S₂
      rw [hsplit, List.filter_append] at h2
      simp only [← Multiset.coe_add] at h2 ⊢
      rw [← h2]
      exact ms_step_l2 _ _ _ _
  · have hwl_le_rl := hinv.wl_le_rl
    have hrl_le_rr := hinv.rl_le_rr
    have hrr_le_wr := hinv.rr_le_wr
    have hwr_le_n := hinv.wr_le_n
    have hgap_sum := hinv.gap_sum
    have hright_lt_left : st.wr - st.rr < st.rl - st.wl := by omega
    have hleft_ge : d ≤ st.rl - st.wl := by omega
    set rr' := st.rr - d
    set reg : Fin d → α := loadReg st.arr rr' (by omega)
    have hspec := writeReg_spec hdisj st.arr reg hwr_le_n (by omega) hinv.left_mem hinv.right_mem
    rcases hspec with ⟨hwl', hwr', hwl'_le_wr', hwr'_le_n, hleft', hright', hmid', hsliceL, hsliceR⟩
    have hxs_sum := vcompress_length_add_le reg inS₁ inS₂ hdisj
    have hxs₁_le := vcompress_length_le reg inS₁
    have hxs₂_le := vcompress_length_le reg inS₂
    set res := writeReg inS₁ inS₂ st.arr st.wl st.wr reg
    have hwl'_le_rl : res.2.1 ≤ st.rl := by omega
    have hrr'_le_wr' : rr' ≤ res.2.2 := by omega
    have hrl_le_rr' : st.rl ≤ rr' := by omega
    have huncl : ∀ i : Fin n, st.rl ≤ i.val → i.val < rr' → res.1 i = P₀ i := by
      intro i hlo hhi
      rw [hmid' i (by omega) (by omega)]
      exact hinv.unclassified_eq i hlo (by omega)
    have hslice_uncl : sliceList res.1 st.rl rr' = sliceList st.arr st.rl rr' := by
      apply sliceList_congr (by omega)
      intro i hlo hhi
      exact hmid' i (by omega) (by omega)
    have hsplit : sliceList st.arr st.rl st.rr =
        sliceList st.arr st.rl rr' ++ List.ofFn reg := by
      have hrr_eq : rr' + d = st.rr := by omega
      rw [ofFn_loadReg, hrr_eq, sliceList_append st.arr st.rl rr' st.rr
        hrl_le_rr' (by omega) hcond.2]
    refine
      { wl_le_rl := hwl'_le_rl
        rl_le_rr := hrl_le_rr'
        rr_le_wr := hrr'_le_wr'
        wr_le_n := hwr'_le_n
        dvd_rl := hinv.dvd_rl
        dvd_rr := Nat.dvd_sub hinv.dvd_rr (dvd_refl d)
        gap_sum := by change 2 * d ≤ (st.rl - res.2.1) + (res.2.2 - rr'); omega
        left_mem := hleft'
        right_mem := hright'
        unclassified_eq := huncl
        multiset_S₁ := ?_
        multiset_S₂ := ?_ }
    · dsimp only
      rw [hsliceL, hslice_uncl, vcompress_eq_filter]
      have h1 := hinv.multiset_S₁
      rw [hsplit, List.filter_append] at h1
      simp only [← Multiset.coe_add] at h1 ⊢
      rw [← h1]
      exact ms_step_r1 _ _ _ _
    · dsimp only
      rw [hsliceR, hslice_uncl, vcompress_eq_filter]
      have h2 := hinv.multiset_S₂
      rw [hsplit, List.filter_append] at h2
      simp only [← Multiset.coe_add] at h2 ⊢
      rw [← h2]
      exact ms_step_r2 _ _ _ _
  · exact hinv

private theorem extractStep_span_eq {α : Type*} {n d : ℕ} (inS₁ inS₂ : α → Bool)
    (st : SubsetExtraction α n d) (h : st.rl + d ≤ st.rr ∧ st.rr ≤ n) :
    (extractStep inS₁ inS₂ st).rr - (extractStep inS₁ inS₂ st).rl = st.rr - st.rl - d := by
  unfold extractStep
  split_ifs
  · dsimp only; omega
  · dsimp only; omega

private theorem extractLoopFuel_spec {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (hd : 0 < d) {P₀ : Fin n → α} :
    ∀ (k : ℕ) (st : SubsetExtraction α n d),
      ExtractionInvariant inS₁ inS₂ P₀ st →
      st.rr - st.rl = k * d →
      let st' := extractLoopFuel inS₁ inS₂ k st
      ExtractionInvariant inS₁ inS₂ P₀ st' ∧ st'.rl = st'.rr
  | 0, st, hinv, hspan => by
    refine ⟨hinv, ?_⟩
    change st.rl = st.rr
    have := hinv.rl_le_rr
    omega
  | k + 1, st, hinv, hspan => by
    have hcond : st.rl + d ≤ st.rr ∧ st.rr ≤ n := by
      have := hinv.rl_le_rr
      have := hinv.rr_le_wr
      have := hinv.wr_le_n
      have hk : d ≤ (k + 1) * d := by nlinarith
      omega
    have hstep_inv := extractStep_invariant hdisj hinv
    have hstep_span : (extractStep inS₁ inS₂ st).rr - (extractStep inS₁ inS₂ st).rl = k * d := by
      rw [extractStep_span_eq inS₁ inS₂ st hcond, hspan]
      have : (k + 1) * d = k * d + d := Nat.succ_mul k d
      omega
    exact extractLoopFuel_spec hdisj hd k (extractStep inS₁ inS₂ st) hstep_inv hstep_span

/-- The `while` loop of Algorithm 2 preserves `ExtractionInvariant` and terminates with
`r_l = r_r` (no unclassified elements remain outside `bufL`, `bufR`). -/
theorem extractLoop_spec {α : Type*} {n d : ℕ} {inS₁ inS₂ : α → Bool}
    (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (hd : 0 < d) {P₀ : Fin n → α} (st : SubsetExtraction α n d)
    (hinv : ExtractionInvariant inS₁ inS₂ P₀ st) :
    let st' := extractLoop inS₁ inS₂ st
    ExtractionInvariant inS₁ inS₂ P₀ st' ∧ st'.rl = st'.rr := by
  have hdvd : d ∣ st.rr - st.rl := Nat.dvd_sub hinv.dvd_rr hinv.dvd_rl
  have hspan : st.rr - st.rl = ((st.rr - st.rl) / d) * d := (Nat.div_mul_cancel hdvd).symm
  exact extractLoopFuel_spec hdisj hd ((st.rr - st.rl) / d) st hinv hspan

/-- End-to-end correctness of Algorithm 2 (`alg:subset`, `main.tex:293-315`): for any array
`P₀ : Fin n → α`, vector width `d > 0` with `2d ≤ n` and `d ∣ n`, and disjoint predicates
`inS₁, inS₂`, `subsetExtract` produces `(arr', w_l, w_r)` such that:
1. `w_l ≤ w_r ≤ n`,
2. every element in `arr'[0, w_l)` satisfies `inS₁`,
3. every element in `arr'[w_r, n)` satisfies `inS₂`,
4. `arr'[0, w_l)` equals `S₁ = filter inS₁ P₀` as a multiset, and
5. `arr'[w_r, n)` equals `S₂ = filter inS₂ P₀` as a multiset. -/
theorem subsetExtract_correct {α : Type*} {n : ℕ} {inS₁ inS₂ : α → Bool}
    (hdisj : ∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true))
    (P₀ : Fin n → α) (d : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (hdvd : d ∣ n) :
    let res := subsetExtract inS₁ inS₂ P₀ d hn
    res.2.1 ≤ res.2.2 ∧
    res.2.2 ≤ n ∧
    (∀ i : Fin n, i.val < res.2.1 → inS₁ (res.1 i) = true) ∧
    (∀ i : Fin n, res.2.2 ≤ i.val → inS₂ (res.1 i) = true) ∧
    (sliceList res.1 0 res.2.1 : Multiset α) = ((List.ofFn P₀).filter inS₁ : Multiset α) ∧
    (sliceList res.1 res.2.2 n : Multiset α) = ((List.ofFn P₀).filter inS₂ : Multiset α) := by
  have hinit := initExtraction_invariant inS₁ inS₂ P₀ hn hdvd
  have ⟨hloop, hrl_eq⟩ := extractLoop_spec hdisj hd (initExtraction P₀ d hn) hinit
  set st := extractLoop inS₁ inS₂ (initExtraction P₀ d hn)
  have hgap : st.wl + 2 * d ≤ st.wr := by
    have := hloop.gap_sum
    have := hloop.wl_le_rl
    have := hloop.rr_le_wr
    omega
  have hspec₁ := writeReg_spec hdisj st.arr st.bufL hloop.wr_le_n (by omega)
    hloop.left_mem hloop.right_mem
  rcases hspec₁ with ⟨hwl₁, hwr₁, _, hwr₁_le, hleft₁, hright₁, _, hsliceL₁, hsliceR₁⟩
  set res₁ := writeReg inS₁ inS₂ st.arr st.wl st.wr st.bufL
  have hsumL := vcompress_length_add_le st.bufL inS₁ inS₂ hdisj
  have hgap₁ : res₁.2.1 + d ≤ res₁.2.2 := by omega
  have hspec₂ := writeReg_spec hdisj res₁.1 st.bufR hwr₁_le hgap₁ hleft₁ hright₁
  rcases hspec₂ with ⟨_, _, hwl₂_le, hwr₂_le, hleft₂, hright₂, _, hsliceL₂, hsliceR₂⟩
  have hnil : sliceList st.arr st.rl st.rr = [] := sliceList_eq_nil _ (le_of_eq hrl_eq.symm)
  refine ⟨hwl₂_le, hwr₂_le, hleft₂, hright₂, ?_, ?_⟩
  · change (sliceList (writeReg inS₁ inS₂ res₁.1 res₁.2.1 res₁.2.2 st.bufR).1 0
      (writeReg inS₁ inS₂ res₁.1 res₁.2.1 res₁.2.2 st.bufR).2.1 : Multiset α) = _
    rw [hsliceL₂, hsliceL₁]
    have h1 := hloop.multiset_S₁
    rw [hnil, List.filter_nil] at h1
    simp only [Multiset.coe_nil, ← Multiset.coe_add] at h1 ⊢
    rw [Multiset.add_zero] at h1
    rw [← h1, Multiset.add_assoc]
  · change (sliceList (writeReg inS₁ inS₂ res₁.1 res₁.2.1 res₁.2.2 st.bufR).1
      (writeReg inS₁ inS₂ res₁.1 res₁.2.1 res₁.2.2 st.bufR).2.2 n : Multiset α) = _
    rw [hsliceR₂, hsliceR₁]
    have h2 := hloop.multiset_S₂
    rw [hnil, List.filter_nil] at h2
    simp only [Multiset.coe_nil, ← Multiset.coe_add] at h2 ⊢
    rw [Multiset.add_zero] at h2
    rw [← h2]
    exact ms_fin_r _ _ _

/-! ### Formalization Note Counterexamples (`main.tex:296, 323-327`) -/

/-- Counterexample to the literal prose expressions in `main.tex:323-327`: during an actual
execution of Algorithm 2 with `d = 2`, `n = 8`, and disjoint predicates on `Fin 3`, after two
iterations `w_l = 3, r_l = 4, r_r = 4, w_r = 7`, so:
1. `(r_l - w_l) + (r_r - w_l) = 2 < 4 = 2d` (failing the literal sum in `main.tex:324`),
2. `min (r_l - w_l) (r_r - w_l) = 1 < 2 = d` (failing the literal minimum in `main.tex:327`),
3. `min (r_l - w_l) (w_r - r_r) = 1 < 2 = d` (failing `min` even with `w_r - r_r`),
while the repaired invariant `(r_l - w_l) + (w_r - r_r) = 4 ≥ 2d` and
`max (r_l - w_l) (w_r - r_r) = 3 ≥ d` hold. -/
theorem counterexample_source_gap_sum_and_min :
    ∃ (P₀ : Fin 8 → Fin 3) (inS₁ inS₂ : Fin 3 → Bool),
      (∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true)) ∧
      let st₀ := initExtraction P₀ 2 (by decide)
      let st₂ := extractStep inS₁ inS₂ (extractStep inS₁ inS₂ st₀)
      (st₂.rl - st₂.wl) + (st₂.rr - st₂.wl) < 2 * 2 ∧
      min (st₂.rl - st₂.wl) (st₂.rr - st₂.wl) < 2 ∧
      min (st₂.rl - st₂.wl) (st₂.wr - st₂.rr) < 2 ∧
      2 * 2 ≤ (st₂.rl - st₂.wl) + (st₂.wr - st₂.rr) ∧
      2 ≤ max (st₂.rl - st₂.wl) (st₂.wr - st₂.rr) := by
  let P₀ : Fin 8 → Fin 3 := ![0, 0, 1, 2, 1, 1, 0, 0]
  let inS₁ : Fin 3 → Bool := fun x ↦ x == 1
  let inS₂ : Fin 3 → Bool := fun x ↦ x == 2
  refine ⟨P₀, inS₁, inS₂, by decide, ?_⟩
  decide

/-- Counterexample showing that Algorithm 2's output array is not in general a full permutation of
the input `P₀` (`main.tex:296`), because discarded elements in `P \ (S₁ ∪ S₂)` are overwritten
(`main.tex:232-233, 443`) while `P[0, w_l)` and `P[w_r, n)` faithfully hold `S₁` and `S₂`. -/
theorem counterexample_subsetExtract_not_full_perm :
    ∃ (P₀ : Fin 4 → Fin 3) (inS₁ inS₂ : Fin 3 → Bool),
      (∀ x, ¬ (inS₁ x = true ∧ inS₂ x = true)) ∧
      let res := subsetExtract inS₁ inS₂ P₀ 2 (by decide)
      ¬ (List.ofFn res.1).Perm (List.ofFn P₀) := by
  let P₀ : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let inS₁ : Fin 3 → Bool := fun x ↦ x == 1
  let inS₂ : Fin 3 → Bool := fun x ↦ x == 2
  refine ⟨P₀, inS₁, inS₂, by decide, ?_⟩
  dsimp only
  intro hperm
  have hcount := hperm.count_eq (0 : Fin 3)
  have hne : (List.ofFn (subsetExtract inS₁ inS₂ P₀ 2 (by decide)).1).count (0 : Fin 3) ≠
      (List.ofFn P₀).count (0 : Fin 3) := by decide
  exact hne hcount

/-- Non-degenerate concrete witness of `subsetExtract_correct` on an 8-element array with `d = 2`,
containing elements in `S₁`, `S₂`, and discarded elements. -/
theorem subsetExtract_nonvacuity_witness :
    let P₀ : Fin 8 → Fin 3 := ![1, 0, 2, 1, 0, 2, 1, 0]
    let inS₁ : Fin 3 → Bool := fun x ↦ x == 1
    let inS₂ : Fin 3 → Bool := fun x ↦ x == 2
    let res := subsetExtract inS₁ inS₂ P₀ 2 (by decide)
    res.2.1 = 3 ∧ res.2.2 = 6 ∧
    sliceList res.1 0 res.2.1 = [1, 1, 1] ∧
    sliceList res.1 res.2.2 8 = [2, 2] := by
  decide

end Papers.arxiv_2510_09417
