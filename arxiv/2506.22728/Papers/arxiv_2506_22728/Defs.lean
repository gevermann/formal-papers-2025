module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Umezaki, Hiroki Shibata, Dominik
   Köppl, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, "Counting Distinct (Non-)Crossing
   Substrings in Optimal Time", arXiv:2506.22728, https://arxiv.org/abs/2506.22728. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Infix
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Counting Distinct (Non-)Crossing Substrings

This module defines the stringology primitives of Section 2 (`sec:preliminaries`) and Section 3 of
Umezaki, Shibata, Köppl, Nakashima, Inenaga, and Bannai, *"Counting Distinct (Non-)Crossing
Substrings in Optimal Time"* (`arXiv:2506.22728`), using 1-based positions `1 ≤ i ≤ j ≤ w.length`
on `w : List α` matching the source paper's notation verbatim while reusing
`Cslib.Algorithms.Lean.KMP.IsPeriod` for word periodicity.

## Main definitions

* `slice`: 1-based substring `w[i..j]` (empty when `i > j`).
* `nonemptySubstr`: the `Finset` of non-empty substrings `Substr(w)` of `w`.
* `occ`, `cocc`, `ncocc`: starting positions of occurrences, crossing occurrences, and
  non-crossing occurrences of a substring `s` in `w` with respect to position `k`.
* `crossingSet` (`C(w, k)`), `nonCrossingSet` (`N(w, k)`), `crossingCount` (`CC(w, k)`),
  `nonCrossingCount` (`NN(w, k)`), `crossingMultisetCard` (`M(w, k) = k(n - k + 1)`),
  `dupCount` (`D(w, k)`).
* `IsPeriod` (reusing `Cslib.Algorithms.Lean.KMP.IsPeriod`), `IsSmallestPeriod`, `IsPeriodic`,
  `IsSquareFree`, `Run`, `IsRun`, `runs` (`Runs(w)`), `runsCrossing` (`Runs(w, k)`).
* `lpnf` (`LPnF_w[i]`), `lnf` (`LNF_w[i]`), `lpnfTable`, `lnfTable`.

## Main results

* `nonCrossingSet_eq_union`: `N(w, k) = Substr(w[1..k-1]) ∪ Substr(w[k+1..n])`.
* `crossingCount_add_dupCount`: `CC(w, k) + D(w, k) = k * (w.length - k + 1)`.
* `dupCount_eq_sum_cocc_sub_one`: `D(w, k) = ∑ x ∈ C(w, k), (|cocc_k(x, w)| - 1)`.
* Alphabet-isomorphism invariance of `crossingCount`, `nonCrossingCount`, `runs`, `lpnf`, and `lnf`.
-/

public section

namespace Papers.arxiv_2506_22728

open Finset

/-! ### 1-based string slicing and occurrences -/

/-- The 1-based substring `w[i..j]` of `w`, equal to `[]` whenever `i > j` or `i = 0`. -/
def slice {α : Type*} (w : List α) (i j : ℕ) : List α :=
  if 1 ≤ i ∧ i ≤ j then (w.drop (i - 1)).take (j + 1 - i) else []

theorem slice_of_gt {α : Type*} (w : List α) {i j : ℕ} (h : j < i) :
    slice w i j = [] := by
  unfold slice
  split_ifs with hcond
  · omega
  · rfl

theorem slice_zero_left {α : Type*} (w : List α) (j : ℕ) :
    slice w 0 j = [] := by
  unfold slice
  split_ifs with h
  · omega
  · rfl

theorem slice_eq_take_drop {α : Type*} (w : List α) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    slice w i j = (w.drop (i - 1)).take (j + 1 - i) := by
  unfold slice
  simp only [hi, hij, and_self, ↓reduceIte]

theorem slice_one_eq_take {α : Type*} (w : List α) (j : ℕ) :
    slice w 1 j = w.take j := by
  by_cases hj : 1 ≤ j
  · rw [slice_eq_take_drop w le_rfl hj]
    simp only [Nat.sub_self, List.drop_zero, Nat.add_sub_cancel]
  · have hj0 : j = 0 := by omega
    subst hj0
    rw [slice_of_gt w Nat.zero_lt_one, List.take_zero]

theorem slice_length_eq_drop {α : Type*} (w : List α) {i : ℕ} (hi : 1 ≤ i) :
    slice w i w.length = w.drop (i - 1) := by
  by_cases hil : i ≤ w.length
  · rw [slice_eq_take_drop w hi hil, List.take_of_length_le]
    simp only [List.length_drop]
    omega
  · rw [slice_of_gt w (by omega), List.drop_eq_nil_of_le (by omega)]

theorem length_slice {α : Type*} (w : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length) :
    (slice w i j).length = j + 1 - i := by
  rw [slice_eq_take_drop w hi hij, List.length_take, List.length_drop]
  omega

theorem slice_ne_nil {α : Type*} (w : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length) :
    slice w i j ≠ [] := by
  intro h
  have hlen := length_slice w hi hij hj
  rw [h, List.length_nil] at hlen
  omega

theorem getElem_slice {α : Type*} (w : List α) {i j t : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length) (ht : t < (slice w i j).length) :
    (slice w i j)[t]'ht = w[i - 1 + t]'(by rw [length_slice w hi hij hj] at ht; omega) := by
  have hlen : t < j + 1 - i := by rwa [length_slice w hi hij hj] at ht
  simp only [slice_eq_take_drop w hi hij, List.getElem_take, List.getElem_drop]

theorem slice_eq_iff {α : Type*} (w : List α) {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hij₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ w.length)
    (hi₂ : 1 ≤ i₂) (hij₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ w.length) :
    slice w i₁ j₁ = slice w i₂ j₂ ↔
      j₁ + 1 - i₁ = j₂ + 1 - i₂ ∧
      ∀ (t : ℕ) (h1 : t < j₁ + 1 - i₁) (h2 : t < j₂ + 1 - i₂),
        w[i₁ - 1 + t]'(by omega) = w[i₂ - 1 + t]'(by omega) := by
  rw [List.ext_getElem_iff]
  constructor
  · rintro ⟨hlen, hget⟩
    rw [length_slice w hi₁ hij₁ hj₁, length_slice w hi₂ hij₂ hj₂] at hlen
    refine ⟨hlen, fun t h1 h2 => ?_⟩
    have h1' : t < (slice w i₁ j₁).length := by rwa [length_slice w hi₁ hij₁ hj₁]
    have h2' : t < (slice w i₂ j₂).length := by rwa [length_slice w hi₂ hij₂ hj₂]
    have hg := hget t h1' h2'
    rwa [getElem_slice w hi₁ hij₁ hj₁ h1', getElem_slice w hi₂ hij₂ hj₂ h2'] at hg
  · rintro ⟨hlen, hget⟩
    refine ⟨by rw [length_slice w hi₁ hij₁ hj₁, length_slice w hi₂ hij₂ hj₂]; exact hlen,
      fun t h1 h2 => ?_⟩
    rw [getElem_slice w hi₁ hij₁ hj₁ h1, getElem_slice w hi₂ hij₂ hj₂ h2]
    exact hget t (by rwa [length_slice w hi₁ hij₁ hj₁] at h1)
      (by rwa [length_slice w hi₂ hij₂ hj₂] at h2)

theorem slice_map {α β : Type*} (f : α → β) (w : List α) (i j : ℕ) :
    slice (w.map f) i j = (slice w i j).map f := by
  unfold slice
  split_ifs
  · rw [List.map_take, List.map_drop]
  · rfl

theorem slice_reverse {α : Type*} (w : List α) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length) :
    slice w.reverse i j = (slice w (w.length + 1 - j) (w.length + 1 - i)).reverse := by
  have h1 : 1 ≤ w.length + 1 - j := by omega
  have h2 : w.length + 1 - j ≤ w.length + 1 - i := by omega
  have h3 : w.length + 1 - i ≤ w.length := by omega
  refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
  · rw [length_slice w.reverse hi hij (by simpa using hj), List.length_reverse,
      length_slice w h1 h2 h3]
    omega
  · rw [getElem_slice w.reverse hi hij (by simpa using hj) ht₁, List.getElem_reverse,
      List.getElem_reverse, getElem_slice w h1 h2 h3]
    congr 1
    rw [length_slice w.reverse hi hij (by simpa using hj)] at ht₁
    rw [length_slice w h1 h2 h3]
    omega

theorem slice_slice {α : Type*} (w : List α) {i j a b : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ j + 1 - i) :
    slice (slice w i j) a b = slice w (i + a - 1) (i + b - 1) := by
  have hi' : 1 ≤ i + a - 1 := by omega
  have hij' : i + a - 1 ≤ i + b - 1 := by omega
  have hj' : i + b - 1 ≤ w.length := by omega
  have hb' : b ≤ (slice w i j).length := by rwa [length_slice w hi hij hj]
  refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
  · rw [length_slice (slice w i j) ha hab hb', length_slice w hi' hij' hj']
    omega
  · rw [getElem_slice (slice w i j) ha hab hb' ht₁,
      getElem_slice w hi hij hj, getElem_slice w hi' hij' hj' ht₂]
    congr 1
    omega

theorem slice_isInfix {α : Type*} (w : List α) (i j : ℕ) :
    slice w i j <:+: w := by
  unfold slice
  split_ifs
  · exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  · exact List.nil_prefix.isInfix

theorem slice_singleton {α : Type*} (w : List α) {i : ℕ} (hi : 1 ≤ i) (hil : i ≤ w.length) :
    slice w i i = [w[i - 1]'(by omega)] := by
  refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
  · rw [length_slice w hi le_rfl hil, List.length_singleton]
    omega
  · rw [length_slice w hi le_rfl hil] at ht₁
    have ht0 : t = 0 := by omega
    subst ht0
    rw [getElem_slice w hi le_rfl hil (by rw [length_slice w hi le_rfl hil]; omega)]
    simp only [Nat.add_zero, List.getElem_cons_zero]

/-- All 1-based closed intervals `(i, j)` in `w` (`1 ≤ i ≤ j ≤ w.length`). -/
def allIntervals (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun p => p.1 ≤ p.2

theorem mem_allIntervals {n : ℕ} {p : ℕ × ℕ} :
    p ∈ allIntervals n ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  simp only [allIntervals, mem_filter, mem_product, mem_Icc]
  omega

/-- The `Finset` of all non-empty substrings `Substr(w)` of `w` (`main.tex:268, 299`). -/
def nonemptySubstr {α : Type*} [DecidableEq α] (w : List α) : Finset (List α) :=
  (allIntervals w.length).image fun p => slice w p.1 p.2

theorem mem_nonemptySubstr_iff {α : Type*} [DecidableEq α] {w s : List α} :
    s ∈ nonemptySubstr w ↔ ∃ i j, 1 ≤ i ∧ i ≤ j ∧ j ≤ w.length ∧ slice w i j = s := by
  simp only [nonemptySubstr, mem_image, Prod.exists, mem_allIntervals]
  constructor
  · rintro ⟨i, j, ⟨hi, hij, hj⟩, rfl⟩
    exact ⟨i, j, hi, hij, hj, rfl⟩
  · rintro ⟨i, j, hi, hij, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hij, hj⟩, rfl⟩

theorem mem_nonemptySubstr_iff_infix {α : Type*} [DecidableEq α] {w s : List α} :
    s ∈ nonemptySubstr w ↔ s ≠ [] ∧ s <:+: w := by
  rw [mem_nonemptySubstr_iff]
  constructor
  · rintro ⟨i, j, hi, hij, hj, rfl⟩
    exact ⟨slice_ne_nil w hi hij hj, slice_isInfix w i j⟩
  · rintro ⟨hs, ⟨u, v, huv⟩⟩
    have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
    refine ⟨u.length + 1, u.length + s.length, by omega, by omega, ?_, ?_⟩
    · rw [← huv, List.length_append, List.length_append]
      omega
    · rw [slice_eq_take_drop w (by omega) (by omega), ← huv]
      have hlen : u.length + s.length + 1 - (u.length + 1) = s.length := by omega
      rw [Nat.add_sub_cancel, hlen, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

theorem nonemptySubstr_nil {α : Type*} [DecidableEq α] :
    nonemptySubstr ([] : List α) = ∅ := by
  ext s
  simp only [mem_nonemptySubstr_iff, List.length_nil, notMem_empty, iff_false, not_exists]
  intro i j ⟨hi, hij, hj, _⟩
  omega

theorem mem_nonemptySubstr_of_subinterval {α : Type*} [DecidableEq α] {w s : List α}
    {i j : ℕ} (hs : s ∈ nonemptySubstr (slice w i j)) : s ∈ nonemptySubstr w := by
  rw [mem_nonemptySubstr_iff_infix] at hs ⊢
  exact ⟨hs.1, hs.2.trans (slice_isInfix w i j)⟩

theorem nonemptySubstr_reverse {α : Type*} [DecidableEq α] (w : List α) :
    nonemptySubstr w.reverse = (nonemptySubstr w).image List.reverse := by
  ext s
  simp only [mem_image, mem_nonemptySubstr_iff_infix]
  constructor
  · rintro ⟨hs, hinf⟩
    refine ⟨s.reverse, ⟨by simpa using hs, ?_⟩, List.reverse_reverse s⟩
    have h := List.reverse_infix.mpr hinf
    rwa [List.reverse_reverse] at h
  · rintro ⟨t, ⟨ht, hinf⟩, rfl⟩
    exact ⟨by simpa using ht, List.reverse_infix.mpr hinf⟩

theorem nonemptySubstr_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : List α) :
    nonemptySubstr (w.map f) = (nonemptySubstr w).image (List.map f) := by
  ext s
  simp only [mem_nonemptySubstr_iff, mem_image, List.length_map]
  constructor
  · rintro ⟨i, j, hi, hij, hj, rfl⟩
    exact ⟨slice w i j, ⟨i, j, hi, hij, hj, rfl⟩, (slice_map f w i j).symm⟩
  · rintro ⟨t, ⟨i, j, hi, hij, hj, rfl⟩, rfl⟩
    exact ⟨i, j, hi, hij, hj, slice_map f w i j⟩

/-- The set `occ(s, w)` of 1-based starting positions of occurrences of a non-empty string `s` in
`w` (`main.tex:288`). -/
def occ {α : Type*} [DecidableEq α] (s w : List α) : Finset ℕ :=
  if s = [] then ∅
  else (Finset.Icc 1 w.length).filter fun i =>
    i + s.length - 1 ≤ w.length ∧ slice w i (i + s.length - 1) = s

theorem mem_occ_iff {α : Type*} [DecidableEq α] {s w : List α} {i : ℕ} :
    i ∈ occ s w ↔ s ≠ [] ∧ 1 ≤ i ∧ i + s.length - 1 ≤ w.length ∧
      slice w i (i + s.length - 1) = s := by
  unfold occ
  split_ifs with hs
  · simp only [hs, notMem_empty, ne_eq, not_true_eq_false, false_and]
  · simp only [mem_filter, mem_Icc, hs, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨hi, _⟩, hle, heq⟩
      exact ⟨hi, hle, heq⟩
    · rintro ⟨hi, hle, heq⟩
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
      exact ⟨⟨hi, by omega⟩, hle, heq⟩

/-- The set `cocc_k(s, w)` of occurrences of `s` in `w` crossing position `k` (`main.tex:292`). -/
def cocc {α : Type*} [DecidableEq α] (k : ℕ) (s w : List α) : Finset ℕ :=
  (occ s w).filter fun i => i ≤ k ∧ k ≤ i + s.length - 1

theorem mem_cocc_iff {α : Type*} [DecidableEq α] {k : ℕ} {s w : List α} {i : ℕ} :
    i ∈ cocc k s w ↔ i ∈ occ s w ∧ i ≤ k ∧ k ≤ i + s.length - 1 := by
  simp only [cocc, mem_filter]

/-- The set `ncocc_k(s, w)` of occurrences of `s` in `w` not crossing position `k`
(`main.tex:293`). -/
def ncocc {α : Type*} [DecidableEq α] (k : ℕ) (s w : List α) : Finset ℕ :=
  (occ s w).filter fun i => i + s.length - 1 < k ∨ k < i

theorem mem_ncocc_iff {α : Type*} [DecidableEq α] {k : ℕ} {s w : List α} {i : ℕ} :
    i ∈ ncocc k s w ↔ i ∈ occ s w ∧ (i + s.length - 1 < k ∨ k < i) := by
  simp only [ncocc, mem_filter]

/-! ### Crossing and non-crossing substring sets and counts -/

/-- The set `C(w, k)` of distinct non-empty substrings having a crossing occurrence at `k`
(`main.tex:298`). -/
def crossingSet {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset (List α) :=
  (nonemptySubstr w).filter fun s => (cocc k s w).Nonempty

/-- The set `N(w, k)` of distinct non-empty substrings having a non-crossing occurrence at `k`
(`main.tex:299`). -/
def nonCrossingSet {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset (List α) :=
  (nonemptySubstr w).filter fun s => (ncocc k s w).Nonempty

/-- The count `CC(w, k) = |C(w, k)|` of distinct substrings crossing position `k`
(`main.tex:307`). -/
def crossingCount {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  (crossingSet w k).card

theorem crossingCount_eq_card {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    crossingCount w k = (crossingSet w k).card := by
  unfold crossingCount; rfl

/-- The count `NN(w, k) = |N(w, k)|` of distinct substrings not crossing position `k`
(`main.tex:307`). -/
def nonCrossingCount {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  (nonCrossingSet w k).card

theorem nonCrossingCount_eq_card {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    nonCrossingCount w k = (nonCrossingSet w k).card := by
  unfold nonCrossingCount; rfl

/-- All 1-based intervals `(i, j)` in `w` containing position `k` (`1 ≤ i ≤ k ≤ j ≤ n`), modeling
the multiset `U(w, k)` of crossing substring occurrences (`main.tex:419-422`). -/
def crossingIntervals (n k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 k) ×ˢ (Finset.Icc k n)

theorem mem_crossingIntervals {n k : ℕ} {p : ℕ × ℕ} :
    p ∈ crossingIntervals n k ↔ 1 ≤ p.1 ∧ p.1 ≤ k ∧ k ≤ p.2 ∧ p.2 ≤ n := by
  simp only [crossingIntervals, mem_product, mem_Icc, and_assoc]

/-- The size `M(w, k) = |U(w, k)| = k * (|w| - k + 1)` (`main.tex:421, 1091`). -/
def crossingMultisetCard (n k : ℕ) : ℕ :=
  k * (n - k + 1)

theorem crossingMultisetCard_eq (n k : ℕ) :
    crossingMultisetCard n k = k * (n - k + 1) := by
  unfold crossingMultisetCard; rfl

theorem card_crossingIntervals {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (crossingIntervals n k).card = crossingMultisetCard n k := by
  simp only [crossingIntervals, crossingMultisetCard, card_product, Nat.card_Icc]
  have h1 : k + 1 - 1 = k := by omega
  have h2 : n + 1 - k = n - k + 1 := by omega
  rw [h1, h2]

/-- The number `D(w, k) = ∑_{x ∈ C(w, k)} (|cocc_k(x, w)| - 1)` of duplicate crossing occurrences
at position `k` (`main.tex:425-427`). -/
def dupCount {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : ℕ :=
  ∑ x ∈ crossingSet w k, ((cocc k x w).card - 1)

theorem dupCount_eq_sum {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    dupCount w k = ∑ x ∈ crossingSet w k, ((cocc k x w).card - 1) := by
  unfold dupCount; rfl

theorem mem_crossingSet_iff {α : Type*} [DecidableEq α] {w s : List α} {k : ℕ} :
    s ∈ crossingSet w k ↔ (cocc k s w).Nonempty := by
  simp only [crossingSet, mem_filter, and_iff_right_iff_imp]
  rintro ⟨i, hi⟩
  rw [mem_cocc_iff, mem_occ_iff] at hi
  rcases hi with ⟨⟨hs, hi1, hle, heq⟩, _, _⟩
  have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
  exact mem_nonemptySubstr_iff.mpr ⟨i, i + s.length - 1, hi1, by omega, hle, heq⟩

theorem mem_crossingSet_iff_exists_interval {α : Type*} [DecidableEq α] {w s : List α} {k : ℕ} :
    s ∈ crossingSet w k ↔ ∃ i j, (i, j) ∈ crossingIntervals w.length k ∧ slice w i j = s := by
  rw [mem_crossingSet_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_cocc_iff, mem_occ_iff] at hi
    rcases hi with ⟨⟨hs, hi1, hle, heq⟩, hik, hkj⟩
    exact ⟨i, i + s.length - 1, mem_crossingIntervals.mpr ⟨hi1, hik, hkj, hle⟩, heq⟩
  · rintro ⟨i, j, hij, rfl⟩
    rw [mem_crossingIntervals] at hij
    rcases hij with ⟨hi1, hik, hkj, hj⟩
    have hij' : i ≤ j := hik.trans hkj
    have hlen := length_slice w hi1 hij' hj
    refine ⟨i, mem_cocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w hi1 hij' hj, hi1, ?_, ?_⟩,
      hik, ?_⟩⟩
    · rw [hlen]; omega
    · have : i + (slice w i j).length - 1 = j := by rw [hlen]; omega
      rw [this]
    · rw [hlen]; omega

theorem crossingSet_eq_image_crossingIntervals {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    crossingSet w k = (crossingIntervals w.length k).image fun p => slice w p.1 p.2 := by
  ext s
  simp only [mem_crossingSet_iff_exists_interval, mem_image, Prod.exists]

theorem mem_nonCrossingSet_iff {α : Type*} [DecidableEq α] {w s : List α} {k : ℕ} :
    s ∈ nonCrossingSet w k ↔ (ncocc k s w).Nonempty := by
  simp only [nonCrossingSet, mem_filter, and_iff_right_iff_imp]
  rintro ⟨i, hi⟩
  rw [mem_ncocc_iff, mem_occ_iff] at hi
  rcases hi with ⟨⟨hs, hi1, hle, heq⟩, _⟩
  have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
  exact mem_nonemptySubstr_iff.mpr ⟨i, i + s.length - 1, hi1, by omega, hle, heq⟩

/-- Characterization `N(w, k) = Substr(w[1..k-1]) ∪ Substr(w[k+1..|w|])` (`main.tex:299`). -/
theorem nonCrossingSet_eq_union {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    nonCrossingSet w k =
      nonemptySubstr (slice w 1 (k - 1)) ∪ nonemptySubstr (slice w (k + 1) w.length) := by
  ext s
  rw [mem_nonCrossingSet_iff, mem_union, mem_nonemptySubstr_iff, mem_nonemptySubstr_iff]
  constructor
  · rintro ⟨i, hi⟩
    rw [mem_ncocc_iff, mem_occ_iff] at hi
    rcases hi with ⟨⟨hs, hi1, hle, heq⟩, hlt | hgt⟩
    · left
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
      have hk2 : 1 ≤ k - 1 := by omega
      have hlenL : (slice w 1 (k - 1)).length = k - 1 := by
        rw [length_slice w le_rfl hk2 (by omega)]; omega
      refine ⟨i, i + s.length - 1, hi1, by omega, by omega, ?_⟩
      rw [slice_slice w le_rfl hk2 (by omega) hi1 (by omega) (by omega)]
      simpa only [Nat.add_sub_cancel_left] using heq
    · right
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
      have hkR : k + 1 ≤ w.length := by omega
      have hlenR : (slice w (k + 1) w.length).length = w.length - k := by
        rw [length_slice w (by omega) hkR le_rfl]; omega
      refine ⟨i - k, i + s.length - 1 - k, by omega, by omega, by omega, ?_⟩
      rw [slice_slice w (by omega) hkR le_rfl (by omega) (by omega) (by omega)]
      have h1 : k + 1 + (i - k) - 1 = i := by omega
      have h2 : k + 1 + (i + s.length - 1 - k) - 1 = i + s.length - 1 := by omega
      rw [h1, h2]
      exact heq
  · rintro (⟨a, b, ha, hab, hb, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩)
    · have hk2 : 1 ≤ k - 1 := by
        by_contra h
        rw [slice_of_gt w (by omega), List.length_nil] at hb
        omega
      have hlenL : (slice w 1 (k - 1)).length = k - 1 := by
        rw [length_slice w le_rfl hk2 (by omega)]; omega
      have hb' : b ≤ k - 1 := by omega
      have hss : slice (slice w 1 (k - 1)) a b = slice w a b := by
        rw [slice_slice w le_rfl hk2 (by omega) ha hab (by omega)]
        simp only [Nat.add_sub_cancel_left]
      rw [hss]
      have hlen := length_slice w ha hab (by omega)
      refine ⟨a, mem_ncocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w ha hab (by omega), ha,
        by rw [hlen]; omega, ?_⟩, Or.inl (by rw [hlen]; omega)⟩⟩
      have : a + (slice w a b).length - 1 = b := by rw [hlen]; omega
      rw [this]
    · have hkR : k + 1 ≤ w.length := by
        by_contra h
        rw [slice_of_gt w (by omega), List.length_nil] at hb
        omega
      have hlenR : (slice w (k + 1) w.length).length = w.length - k := by
        rw [length_slice w (by omega) hkR le_rfl]; omega
      have hb' : b ≤ w.length - k := by omega
      have hss : slice (slice w (k + 1) w.length) a b = slice w (k + a) (k + b) := by
        rw [slice_slice w (by omega) hkR le_rfl ha hab (by omega)]
        have h1 : k + 1 + a - 1 = k + a := by omega
        have h2 : k + 1 + b - 1 = k + b := by omega
        rw [h1, h2]
      rw [hss]
      have hka1 : 1 ≤ k + a := by omega
      have hkab : k + a ≤ k + b := by omega
      have hkb : k + b ≤ w.length := by omega
      have hlen := length_slice w hka1 hkab hkb
      refine ⟨k + a, mem_ncocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w hka1 hkab hkb, hka1,
        by rw [hlen]; omega, ?_⟩, Or.inr (by omega : k < k + a)⟩⟩
      have hka : k + a + (slice w (k + a) (k + b)).length - 1 = k + b := by rw [hlen]; omega
      rw [hka]

/-- Fiber of `slice w · ·` over a crossing substring `x` equals `cocc k x w` in cardinality. -/
theorem card_filter_crossingIntervals_eq_card_cocc {α : Type*} [DecidableEq α]
    (w : List α) (k : ℕ) (x : List α) :
    ((crossingIntervals w.length k).filter fun p => slice w p.1 p.2 = x).card =
      (cocc k x w).card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    rw [mem_filter, mem_crossingIntervals] at hp
    rcases hp with ⟨⟨hi1, hik, hkj, hj⟩, rfl⟩
    have hij : i ≤ j := hik.trans hkj
    have hlen := length_slice w hi1 hij hj
    refine mem_cocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w hi1 hij hj, hi1,
      by rw [hlen]; omega, ?_⟩, hik, by rw [hlen]; omega⟩
    have : i + (slice w i j).length - 1 = j := by rw [hlen]; omega
    rw [this]
  · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hEq
    dsimp only at hEq
    subst hEq
    rw [mem_filter, mem_crossingIntervals] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hi1, hik, hkj₁, hj₁⟩, hs₁⟩
    rcases hp₂ with ⟨⟨_, _, hkj₂, hj₂⟩, hs₂⟩
    have hlen₁ := length_slice w hi1 (hik.trans hkj₁) hj₁
    have hlen₂ := length_slice w hi1 (hik.trans hkj₂) hj₂
    rw [hs₁] at hlen₁
    rw [hs₂] at hlen₂
    have hj : j₁ = j₂ := by omega
    subst hj
    rfl
  · intro i hi
    rw [mem_cocc_iff, mem_occ_iff] at hi
    rcases hi with ⟨⟨hs, hi1, hle, heq⟩, hik, hkj⟩
    exact ⟨(i, i + x.length - 1),
      mem_filter.mpr ⟨mem_crossingIntervals.mpr ⟨hi1, hik, hkj, hle⟩, heq⟩, rfl⟩

/-- The fundamental identity `CC(w, k) + D(w, k) = k * (|w| - k + 1)` (`main.tex:425`). -/
theorem crossingCount_add_dupCount {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    crossingCount w k + dupCount w k = crossingMultisetCard w.length k := by
  have hsum :
      ∑ x ∈ crossingSet w k, (cocc k x w).card = (crossingIntervals w.length k).card := by
    rw [crossingSet_eq_image_crossingIntervals]
    have hpart := Finset.card_eq_sum_card_image (f := fun p : ℕ × ℕ => slice w p.1 p.2)
      (crossingIntervals w.length k)
    rw [hpart]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (card_filter_crossingIntervals_eq_card_cocc w k x).symm
  rw [← card_crossingIntervals hk1 hkn, ← hsum, crossingCount, dupCount]
  have h1 : (crossingSet w k).card = ∑ _x ∈ crossingSet w k, 1 := Finset.card_eq_sum_ones _
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hpos : 1 ≤ (cocc k x w).card := Finset.card_pos.mpr (mem_crossingSet_iff.mp hx)
  omega

/-- Direct expression `CC(w, k) = k * (|w| - k + 1) - D(w, k)` (`main.tex:425`). -/
theorem crossingCount_eq_sub_dupCount {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    crossingCount w k = crossingMultisetCard w.length k - dupCount w k := by
  have h := crossingCount_add_dupCount w hk1 hkn
  omega

theorem crossingCount_le_crossingMultisetCard {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    crossingCount w k ≤ crossingMultisetCard w.length k := by
  have h := crossingCount_add_dupCount w hk1 hkn
  omega

theorem crossingCount_eq_crossingMultisetCard_iff {α : Type*} [DecidableEq α] (w : List α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ w.length) :
    crossingCount w k = crossingMultisetCard w.length k ↔ dupCount w k = 0 := by
  have h := crossingCount_add_dupCount w hk1 hkn
  omega

theorem dupCount_eq_zero_iff {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    dupCount w k = 0 ↔ ∀ x ∈ crossingSet w k, (cocc k x w).card = 1 := by
  unfold dupCount
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h x hx => ?_, fun h x hx => by rw [h x hx]; rfl⟩
  have h1 : 1 ≤ (cocc k x w).card := Finset.card_pos.mpr (mem_crossingSet_iff.mp hx)
  have h0 := h x hx
  omega

/-! ### Periodicity, square-freeness, and runs -/

/-- A string `s` has period `p` (`1 ≤ p ≤ |s|`) if `s[i] = s[i + p]` for all valid `i`
(`main.tex:311-312`), built directly on `Cslib.Algorithms.Lean.KMP.IsPeriod`. -/
structure HasPeriod {α : Type*} (s : List α) (p : ℕ) : Prop where
  /-- Period is positive. -/
  pos : 1 ≤ p
  /-- Period is at most the string length. -/
  le_length : p ≤ s.length
  /-- Characters at distance `p` agree throughout `s`. -/
  isPeriod : Cslib.Algorithms.Lean.KMP.IsPeriod s p

theorem hasPeriod_iff {α : Type*} {s : List α} {p : ℕ} :
    HasPeriod s p ↔
      1 ≤ p ∧ p ≤ s.length ∧ ∀ (i : ℕ) (h : i + p < s.length), s[i]'(by omega) = s[i + p]'h :=
  ⟨fun h => ⟨h.pos, h.le_length, h.isPeriod⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

instance instDecidableHasPeriod {α : Type*} [DecidableEq α] (s : List α) (p : ℕ) :
    Decidable (HasPeriod s p) := by
  refine decidable_of_iff (1 ≤ p ∧ p ≤ s.length ∧
    ∀ i : Fin s.length, (h : i.1 + p < s.length) → s[i.1] = s[i.1 + p]'h) ?_
  constructor
  · rintro ⟨hp1, hpl, h⟩
    exact ⟨hp1, hpl, fun i hi => h ⟨i, by omega⟩ hi⟩
  · intro h
    exact ⟨h.pos, h.le_length, fun i hi => h.isPeriod i.1 hi⟩

theorem hasPeriod_self {α : Type*} {s : List α} (hs : 1 ≤ s.length) :
    HasPeriod s s.length :=
  ⟨hs, le_rfl, fun _ h => by omega⟩

theorem HasPeriod.mul {α : Type*} {s : List α} {p k : ℕ}
    (hp : HasPeriod s p) (hk : 1 ≤ k) (hkp : k * p ≤ s.length) :
    HasPeriod s (k * p) := by
  refine ⟨by nlinarith [hp.pos], hkp, fun i hi => ?_⟩
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simpa only [Nat.zero_add, Nat.one_mul] using hp.isPeriod i (by simpa using hi)
    · have hm1 : 1 ≤ m := by omega
      have h1 : s[i]'(by omega) = s[i + m * p]'(by nlinarith) :=
        ih hm1 (by nlinarith) (by nlinarith)
      have h2 : s[i + m * p]'(by nlinarith) = s[i + m * p + p]'(by nlinarith) :=
        hp.isPeriod (i + m * p) (by nlinarith)
      rw [h1, h2]
      congr 1
      ring

theorem HasPeriod.slice_sub {α : Type*} {w : List α} {i j a b p : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ w.length)
    (ha : i ≤ a) (hab : a ≤ b) (hb : b ≤ j)
    (hp : HasPeriod (slice w i j) p) (hplen : p ≤ b + 1 - a) :
    HasPeriod (slice w a b) p := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : b ≤ w.length := by omega
  refine ⟨hp.pos, by rw [length_slice w ha1 hab hb1]; exact hplen, fun t ht => ?_⟩
  rw [length_slice w ha1 hab hb1] at ht
  rw [getElem_slice w ha1 hab hb1 (by rw [length_slice w ha1 hab hb1]; omega),
    getElem_slice w ha1 hab hb1 (by rw [length_slice w ha1 hab hb1]; omega)]
  have ht' : (a - i + t) + p < (slice w i j).length := by
    rw [length_slice w hi hij hj]; omega
  have hper := hp.isPeriod (a - i + t) ht'
  rw [getElem_slice w hi hij hj, getElem_slice w hi hij hj] at hper
  convert hper using 2 <;> omega

/-- `p` is the smallest period of `s` (`main.tex:314`). -/
structure IsSmallestPeriod {α : Type*} (s : List α) (p : ℕ) : Prop where
  /-- `p` is a period of `s`. -/
  hasPeriod : HasPeriod s p
  /-- Every period of `s` is at least `p`. -/
  min : ∀ q, HasPeriod s q → p ≤ q

theorem isSmallestPeriod_iff {α : Type*} {s : List α} {p : ℕ} :
    IsSmallestPeriod s p ↔ HasPeriod s p ∧ ∀ q, HasPeriod s q → p ≤ q :=
  ⟨fun h => ⟨h.hasPeriod, h.min⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

instance instDecidableIsSmallestPeriod {α : Type*} [DecidableEq α] (s : List α) (p : ℕ) :
    Decidable (IsSmallestPeriod s p) :=
  decidable_of_iff (HasPeriod s p ∧ ∀ q : Fin (s.length + 1), HasPeriod s q.1 → p ≤ q.1)
    ⟨fun ⟨hp, hmin⟩ => ⟨hp, fun q hq => hmin ⟨q, by have := hq.le_length; omega⟩ hq⟩,
     fun h => ⟨h.hasPeriod, fun q hq => h.min q.1 hq⟩⟩

theorem exists_isSmallestPeriod {α : Type*} {s : List α} (hs : 1 ≤ s.length) :
    ∃ p, IsSmallestPeriod s p := by
  classical
  have hex : ∃ p, HasPeriod s p := ⟨s.length, hasPeriod_self hs⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun q hq => Nat.find_min' hex hq⟩

theorem IsSmallestPeriod.unique {α : Type*} {s : List α} {p q : ℕ}
    (hp : IsSmallestPeriod s p) (hq : IsSmallestPeriod s q) : p = q :=
  le_antisymm (hp.min q hq.hasPeriod) (hq.min p hp.hasPeriod)

/-- A non-empty string `s` is periodic iff it has a period `p ≤ |s| / 2` (exponent `≥ 2`,
`main.tex:315-317`). -/
@[expose] def IsPeriodic {α : Type*} (s : List α) : Prop :=
  ∃ p, HasPeriod s p ∧ 2 * p ≤ s.length

/-- A string `w` is square-free iff it contains no non-empty substring `x ++ x`
(`main.tex:318`). -/
@[expose] def IsSquareFree {α : Type*} (w : List α) : Prop :=
  ∀ x : List α, x ≠ [] → ¬ (x ++ x <:+: w)

theorem isSquareFree_iff_no_periodic_slice {α : Type*} {w : List α} :
    IsSquareFree w ↔
      ∀ i p, 1 ≤ i → 1 ≤ p → i + 2 * p - 1 ≤ w.length →
        slice w i (i + p - 1) ≠ slice w (i + p) (i + 2 * p - 1) := by
  constructor
  · intro hsf i p hi hp hle heq
    have hne : slice w i (i + p - 1) ≠ [] := slice_ne_nil w hi (by omega) (by omega)
    apply hsf (slice w i (i + p - 1)) hne
    have hcat : slice w i (i + p - 1) ++ slice w (i + p) (i + 2 * p - 1) =
        slice w i (i + 2 * p - 1) := by
      refine List.ext_getElem ?_ fun t ht₁ ht₂ => ?_
      · rw [List.length_append, length_slice w hi (by omega) (by omega),
          length_slice w (by omega) (by omega) hle, length_slice w hi (by omega) hle]
        omega
      · rw [getElem_slice w hi (by omega) hle ht₂]
        rw [List.getElem_append]
        split_ifs with hlt
        · rw [getElem_slice w hi (by omega) (by omega) hlt]
        · rw [getElem_slice w (by omega) (by omega) hle]
          congr 1
          rw [length_slice w hi (by omega) (by omega)] at hlt ⊢
          omega
    rw [← heq] at hcat
    rw [hcat]
    exact slice_isInfix w i (i + 2 * p - 1)
  · rintro h x hx ⟨u, v, huv⟩
    have hxl : 1 ≤ x.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hx).ne'
    have hle : u.length + 1 + 2 * x.length - 1 ≤ w.length := by
      rw [← huv, List.length_append, List.length_append, List.length_append]
      omega
    apply h (u.length + 1) x.length (by omega) hxl hle
    have h1 : slice w (u.length + 1) (u.length + 1 + x.length - 1) = x := by
      rw [slice_eq_take_drop w (by omega) (by omega), ← huv]
      have hlen : u.length + 1 + x.length - 1 + 1 - (u.length + 1) = x.length := by omega
      rw [Nat.add_sub_cancel, hlen, List.append_assoc, List.drop_left' rfl, List.append_assoc,
        List.take_left' rfl]
    have h2 : slice w (u.length + 1 + x.length) (u.length + 1 + 2 * x.length - 1) = x := by
      rw [slice_eq_take_drop w (by omega) (by omega), ← huv]
      have hdrop : u.length + 1 + x.length - 1 = (u ++ x).length := by
        rw [List.length_append]; omega
      have hlen : u.length + 1 + 2 * x.length - 1 + 1 - (u.length + 1 + x.length) = x.length := by
        omega
      rw [hdrop, hlen, show u ++ (x ++ x) ++ v = (u ++ x) ++ (x ++ v) by simp [List.append_assoc],
        List.drop_left' rfl, List.take_left' rfl]
    rw [h1, h2]

/-- A run triple `⟨i, j, p⟩` (`main.tex:330-331`). -/
@[ext]
structure Run where
  /-- 1-based starting position `i`. -/
  i : ℕ
  /-- 1-based ending position `j`. -/
  j : ℕ
  /-- Smallest period `p`. -/
  p : ℕ
  deriving DecidableEq, Repr

/-- `r = ⟨i, j, p⟩` is a run (maximal repetition) in `w` (`main.tex:320-332`). -/
structure IsRun {α : Type*} (w : List α) (r : Run) : Prop where
  /-- Start position is at least `1`. -/
  i_pos : 1 ≤ r.i
  /-- Start position is at most end position. -/
  i_le_j : r.i ≤ r.j
  /-- End position is at most `|w|`. -/
  j_le_length : r.j ≤ w.length
  /-- Exponent is at least `2`: `2 * p ≤ j - i + 1`. -/
  two_mul_p_le : 2 * r.p ≤ r.j + 1 - r.i
  /-- `r.p` is the smallest period of `w[i..j]`. -/
  smallestPeriod : IsSmallestPeriod (slice w r.i r.j) r.p
  /-- Left maximality: `i = 1` or `w[i-1] ≠ w[i+p-1]`. -/
  left_max : r.i = 1 ∨ ∀ (h1 : r.i - 2 < w.length) (h2 : r.i - 2 + r.p < w.length),
    w[r.i - 2]'h1 ≠ w[r.i - 2 + r.p]'h2
  /-- Right maximality: `j = |w|` or `w[j+1] ≠ w[j-p+1]`. -/
  right_max : r.j = w.length ∨ ∀ (h1 : r.j < w.length) (h2 : r.j - r.p < w.length),
    w[r.j]'h1 ≠ w[r.j - r.p]'h2

theorem IsRun.hasPeriod {α : Type*} {w : List α} {r : Run} (hr : IsRun w r) :
    HasPeriod (slice w r.i r.j) r.p :=
  hr.smallestPeriod.hasPeriod

theorem IsRun.period_pos {α : Type*} {w : List α} {r : Run} (hr : IsRun w r) :
    1 ≤ r.p :=
  hr.hasPeriod.pos

theorem IsRun.left_maximal {α : Type*} {w : List α} {r : Run} (hr : IsRun w r)
    (hi : 1 < r.i) :
    w[r.i - 2]'(by have := hr.i_le_j; have := hr.j_le_length; omega) ≠
      w[r.i - 2 + r.p]'(by
        have := hr.i_le_j; have := hr.j_le_length; have := hr.two_mul_p_le; omega) := by
  rcases hr.left_max with h | h
  · omega
  · exact h _ _

theorem IsRun.right_maximal {α : Type*} {w : List α} {r : Run} (hr : IsRun w r)
    (hj : r.j < w.length) :
    w[r.j]'hj ≠ w[r.j - r.p]'(by have := hr.j_le_length; omega) := by
  rcases hr.right_max with h | h
  · omega
  · exact h _ _

theorem IsRun.period_eq_at {α : Type*} {w : List α} {r : Run} (hr : IsRun w r)
    {t : ℕ} (ht1 : r.i ≤ t) (ht2 : t + r.p ≤ r.j) :
    w[t - 1]'(by have := hr.i_pos; have := hr.j_le_length; omega) =
      w[t - 1 + r.p]'(by have := hr.i_pos; have := hr.j_le_length; omega) := by
  have h1 := hr.i_pos
  have h2 := hr.i_le_j
  have h3 := hr.j_le_length
  have hlen : t - r.i + r.p < (slice w r.i r.j).length := by
    rw [length_slice w h1 h2 h3]; omega
  have hper := hr.hasPeriod.isPeriod (t - r.i) hlen
  rw [getElem_slice w h1 h2 h3, getElem_slice w h1 h2 h3] at hper
  convert hper using 2 <;> omega

theorem isRun_iff {α : Type*} {w : List α} {r : Run} :
    IsRun w r ↔
      1 ≤ r.i ∧ r.i ≤ r.j ∧ r.j ≤ w.length ∧
      2 * r.p ≤ r.j + 1 - r.i ∧
      IsSmallestPeriod (slice w r.i r.j) r.p ∧
      (r.i = 1 ∨ ∀ (h1 : r.i - 2 < w.length) (h2 : r.i - 2 + r.p < w.length),
        w[r.i - 2]'h1 ≠ w[r.i - 2 + r.p]'h2) ∧
      (r.j = w.length ∨ ∀ (h1 : r.j < w.length) (h2 : r.j - r.p < w.length),
        w[r.j]'h1 ≠ w[r.j - r.p]'h2) :=
  ⟨fun h => ⟨h.i_pos, h.i_le_j, h.j_le_length, h.two_mul_p_le, h.smallestPeriod,
      h.left_max, h.right_max⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

instance instDecidableIsRun {α : Type*} [DecidableEq α] (w : List α) (r : Run) :
    Decidable (IsRun w r) :=
  decidable_of_iff _ isRun_iff.symm

/-- The finite set `Runs(w)` of all runs in `w` (`main.tex:332`). -/
def runs {α : Type*} [DecidableEq α] (w : List α) : Finset Run :=
  (((Finset.Icc 1 w.length) ×ˢ (Finset.Icc 1 w.length)) ×ˢ (Finset.Icc 1 w.length)).image
    (fun t => ⟨t.1.1, t.1.2, t.2⟩) |>.filter (IsRun w)

theorem mem_runs_iff {α : Type*} [DecidableEq α] {w : List α} {r : Run} :
    r ∈ runs w ↔ IsRun w r := by
  simp only [runs, mem_filter, mem_image, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro hr
  refine ⟨((r.i, r.j), r.p), ⟨⟨⟨hr.i_pos, hr.i_le_j.trans hr.j_le_length⟩,
    ⟨hr.i_pos.trans hr.i_le_j, hr.j_le_length⟩⟩, ⟨hr.period_pos, ?_⟩⟩, rfl⟩
  have := hr.two_mul_p_le
  have := hr.j_le_length
  omega

/-- The set `Runs(w, k)` of runs in `w` crossing position `k` (`main.tex:462`). -/
def runsCrossing {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) : Finset Run :=
  (runs w).filter fun r => r.i ≤ k ∧ k ≤ r.j

theorem mem_runsCrossing_iff {α : Type*} [DecidableEq α] {w : List α} {k : ℕ} {r : Run} :
    r ∈ runsCrossing w k ↔ IsRun w r ∧ r.i ≤ k ∧ k ≤ r.j := by
  simp only [runsCrossing, mem_filter, mem_runs_iff]

/-! ### Longest previous non-overlapping factor (LPnF) and longest next factor (LNF) -/

/-- `LPnF_w[i]`: length of the longest prefix of `w[i..n]` that occurs in `w[1..i-1]`
(`main.tex:383-385`), for 1-based `1 ≤ i ≤ w.length` (`0` out of range). -/
def lpnf {α : Type*} [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i ≤ w.length then
    ((Finset.range (w.length + 2 - i)).filter fun ℓ =>
      ℓ = 0 ∨ slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w 1 (i - 1))).max'
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  else 0

/-- `LNF_w[i]`: length of the longest prefix of `w[i..n]` that occurs in `w[i+1..n]`
(`main.tex:386-387`), for 1-based `1 ≤ i ≤ w.length` (`0` out of range). -/
def lnf {α : Type*} [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  if hi : 1 ≤ i ∧ i ≤ w.length then
    ((Finset.range (w.length + 2 - i)).filter fun ℓ =>
      ℓ = 0 ∨ slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w (i + 1) w.length)).max'
        ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  else 0

theorem lpnf_le {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : 1 ≤ i) (hil : i ≤ w.length) :
    lpnf w i ≤ w.length + 1 - i := by
  unfold lpnf
  simp only [hi, hil, and_self, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (w.length + 2 - i)).filter fun ℓ =>
      ℓ = 0 ∨ slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w 1 (i - 1)))
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  rw [mem_filter, mem_range] at hmem
  omega

theorem lnf_le {α : Type*} [DecidableEq α] (w : List α) {i : ℕ}
    (hi : 1 ≤ i) (hil : i ≤ w.length) :
    lnf w i ≤ w.length + 1 - i := by
  unfold lnf
  simp only [hi, hil, and_self, ↓reduceDIte]
  have hmem := Finset.max'_mem
    ((Finset.range (w.length + 2 - i)).filter fun ℓ =>
      ℓ = 0 ∨ slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w (i + 1) w.length))
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  rw [mem_filter, mem_range] at hmem
  omega

theorem slice_mem_prefix_iff_le_lpnf {α : Type*} [DecidableEq α] (w : List α) {i ℓ : ℕ}
    (hi : 1 ≤ i) (hil : i ≤ w.length) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ w.length + 1 - i) :
    slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w 1 (i - 1)) ↔ ℓ ≤ lpnf w i := by
  unfold lpnf
  simp only [hi, hil, and_self, ↓reduceDIte]
  set S := (Finset.range (w.length + 2 - i)).filter fun m =>
    m = 0 ∨ slice w i (i + m - 1) ∈ nonemptySubstr (slice w 1 (i - 1))
  have hne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  change _ ↔ ℓ ≤ S.max' hne
  constructor
  · intro hmem
    exact Finset.le_max' S ℓ (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr hmem⟩)
  · intro hle
    have hmax := Finset.max'_mem S hne
    rw [mem_filter, mem_range] at hmax
    have hm_lt : S.max' hne < w.length + 2 - i := hmax.1
    rcases hmax.2 with h0 | hmem
    · omega
    · rw [mem_nonemptySubstr_iff_infix] at hmem ⊢
      refine ⟨slice_ne_nil w hi (by omega) (by omega), ?_⟩
      have hpref : slice w i (i + ℓ - 1) <+: slice w i (i + S.max' hne - 1) := by
        rw [slice_eq_take_drop w hi (by omega), slice_eq_take_drop w hi (by omega)]
        have hsub : i + ℓ - 1 + 1 - i ≤ i + S.max' hne - 1 + 1 - i := by omega
        have heq : (w.drop (i - 1)).take (i + ℓ - 1 + 1 - i) =
            ((w.drop (i - 1)).take (i + S.max' hne - 1 + 1 - i)).take (i + ℓ - 1 + 1 - i) := by
          rw [List.take_take, Nat.min_eq_left hsub]
        rw [heq]
        exact List.take_prefix _ _
      exact hpref.isInfix.trans hmem.2

theorem slice_mem_suffix_iff_le_lnf {α : Type*} [DecidableEq α] (w : List α) {i ℓ : ℕ}
    (hi : 1 ≤ i) (hil : i ≤ w.length) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ w.length + 1 - i) :
    slice w i (i + ℓ - 1) ∈ nonemptySubstr (slice w (i + 1) w.length) ↔ ℓ ≤ lnf w i := by
  unfold lnf
  simp only [hi, hil, and_self, ↓reduceDIte]
  set S := (Finset.range (w.length + 2 - i)).filter fun m =>
    m = 0 ∨ slice w i (i + m - 1) ∈ nonemptySubstr (slice w (i + 1) w.length)
  have hne : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl rfl⟩⟩
  change _ ↔ ℓ ≤ S.max' hne
  constructor
  · intro hmem
    exact Finset.le_max' S ℓ (mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr hmem⟩)
  · intro hle
    have hmax := Finset.max'_mem S hne
    rw [mem_filter, mem_range] at hmax
    have hm_lt : S.max' hne < w.length + 2 - i := hmax.1
    rcases hmax.2 with h0 | hmem
    · omega
    · rw [mem_nonemptySubstr_iff_infix] at hmem ⊢
      refine ⟨slice_ne_nil w hi (by omega) (by omega), ?_⟩
      have hpref : slice w i (i + ℓ - 1) <+: slice w i (i + S.max' hne - 1) := by
        rw [slice_eq_take_drop w hi (by omega), slice_eq_take_drop w hi (by omega)]
        have hsub : i + ℓ - 1 + 1 - i ≤ i + S.max' hne - 1 + 1 - i := by omega
        have heq : (w.drop (i - 1)).take (i + ℓ - 1 + 1 - i) =
            ((w.drop (i - 1)).take (i + S.max' hne - 1 + 1 - i)).take (i + ℓ - 1 + 1 - i) := by
          rw [List.take_take, Nat.min_eq_left hsub]
        rw [heq]
        exact List.take_prefix _ _
      exact hpref.isInfix.trans hmem.2

/-- The table `[LPnF_w[1], ..., LPnF_w[n]]` (`main.tex:383`). -/
def lpnfTable {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  (List.range w.length).map fun idx => lpnf w (idx + 1)

/-- The table `[LNF_w[1], ..., LNF_w[n]]` (`main.tex:386`). -/
def lnfTable {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  (List.range w.length).map fun idx => lnf w (idx + 1)

@[simp]
theorem length_lpnfTable {α : Type*} [DecidableEq α] (w : List α) :
    (lpnfTable w).length = w.length := by
  simp only [lpnfTable, List.length_map, List.length_range]

@[simp]
theorem length_lnfTable {α : Type*} [DecidableEq α] (w : List α) :
    (lnfTable w).length = w.length := by
  simp only [lnfTable, List.length_map, List.length_range]

theorem getElem_lpnfTable {α : Type*} [DecidableEq α] (w : List α) {idx : ℕ}
    (h : idx < (lpnfTable w).length) :
    (lpnfTable w)[idx]'h = lpnf w (idx + 1) := by
  simp only [lpnfTable, List.getElem_map, List.getElem_range]

theorem getElem_lnfTable {α : Type*} [DecidableEq α] (w : List α) {idx : ℕ}
    (h : idx < (lnfTable w).length) :
    (lnfTable w)[idx]'h = lnf w (idx + 1) := by
  simp only [lnfTable, List.getElem_map, List.getElem_range]

/-! ### Invariance under injective alphabet renaming -/

theorem occ_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (s w : List α) :
    occ (s.map f) (w.map f) = occ s w := by
  ext i
  simp only [mem_occ_iff, List.length_map, ne_eq, List.map_eq_nil_iff, slice_map,
    (List.map_injective_iff.mpr hf).eq_iff]

theorem cocc_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (k : ℕ) (s w : List α) :
    cocc k (s.map f) (w.map f) = cocc k s w := by
  ext i
  simp only [mem_cocc_iff, occ_map_of_injective hf, List.length_map]

theorem ncocc_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (k : ℕ) (s w : List α) :
    ncocc k (s.map f) (w.map f) = ncocc k s w := by
  ext i
  simp only [mem_ncocc_iff, occ_map_of_injective hf, List.length_map]

theorem crossingSet_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : List α) (k : ℕ) :
    crossingSet (w.map f) k = (crossingSet w k).image (List.map f) := by
  ext t
  simp only [mem_image, crossingSet_eq_image_crossingIntervals, List.length_map,
    Prod.exists]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨slice w i j, ⟨i, j, hij, rfl⟩, (slice_map f w i j).symm⟩
  · rintro ⟨s, ⟨i, j, hij, rfl⟩, rfl⟩
    exact ⟨i, j, hij, slice_map f w i j⟩

theorem crossingCount_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (k : ℕ) :
    crossingCount (w.map f) k = crossingCount w k := by
  unfold crossingCount
  rw [crossingSet_map f, Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf)]

theorem nonCrossingSet_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (k : ℕ) :
    nonCrossingSet (w.map f) k = (nonCrossingSet w k).image (List.map f) := by
  ext t
  simp only [nonCrossingSet, nonemptySubstr_map, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hnc⟩
    rw [ncocc_map_of_injective hf] at hnc
    exact ⟨s, ⟨hs, hnc⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hnc⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rwa [ncocc_map_of_injective hf]

theorem nonCrossingCount_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (k : ℕ) :
    nonCrossingCount (w.map f) k = nonCrossingCount w k := by
  unfold nonCrossingCount
  rw [nonCrossingSet_map_of_injective hf,
    Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf)]

/-- Two strings of equal length with identical pairwise equality relations have identical
`crossingCount` and `nonCrossingCount`. -/
theorem slice_eq_iff_of_eq_rel {α β : Type*} {w₁ : List α} {w₂ : List β}
    (hlen : w₁.length = w₂.length)
    (hrel : ∀ (i j : ℕ) (hi : i < w₁.length) (hj : j < w₁.length),
      w₁[i]'hi = w₁[j]'hj ↔ w₂[i]'(hlen ▸ hi) = w₂[j]'(hlen ▸ hj))
    {i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hij₁ : i₁ ≤ j₁) (hj₁ : j₁ ≤ w₁.length)
    (hi₂ : 1 ≤ i₂) (hij₂ : i₂ ≤ j₂) (hj₂ : j₂ ≤ w₁.length) :
    slice w₁ i₁ j₁ = slice w₁ i₂ j₂ ↔ slice w₂ i₁ j₁ = slice w₂ i₂ j₂ := by
  rw [slice_eq_iff w₁ hi₁ hij₁ hj₁ hi₂ hij₂ hj₂,
    slice_eq_iff w₂ hi₁ hij₁ (hlen ▸ hj₁) hi₂ hij₂ (hlen ▸ hj₂)]
  refine and_congr_right fun _ => forall₃_congr fun t h1 h2 => ?_
  exact hrel (i₁ - 1 + t) (i₂ - 1 + t) (by omega) (by omega)

theorem nonCrossingCount_eq_of_eq_rel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w₁ : List α} {w₂ : List β} (hlen : w₁.length = w₂.length)
    (hrel : ∀ (i j : ℕ) (hi : i < w₁.length) (hj : j < w₁.length),
      w₁[i]'hi = w₁[j]'hj ↔ w₂[i]'(hlen ▸ hi) = w₂[j]'(hlen ▸ hj))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ w₁.length) :
    nonCrossingCount w₁ k = nonCrossingCount w₂ k := by
  unfold nonCrossingCount
  rw [nonCrossingSet_eq_union w₁ hk1 hkn, nonCrossingSet_eq_union w₂ hk1 (hlen ▸ hkn)]
  set S : Finset (ℕ × ℕ) :=
    (allIntervals w₁.length).filter fun p => p.2 < k ∨ k < p.1
  have h1 : nonemptySubstr (slice w₁ 1 (k - 1)) ∪ nonemptySubstr (slice w₁ (k + 1) w₁.length) =
      S.image fun p => slice w₁ p.1 p.2 := by
    rw [← nonCrossingSet_eq_union w₁ hk1 hkn]
    ext s
    simp only [mem_nonCrossingSet_iff, mem_image, Prod.exists, S, mem_filter, mem_allIntervals]
    constructor
    · rintro ⟨i, hi⟩
      rw [mem_ncocc_iff, mem_occ_iff] at hi
      rcases hi with ⟨⟨hs, hi1, hle, heq⟩, hnc⟩
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
      exact ⟨i, i + s.length - 1, ⟨⟨hi1, by omega, hle⟩, hnc⟩, heq⟩
    · rintro ⟨i, j, ⟨⟨hi1, hij, hj⟩, hnc⟩, rfl⟩
      have hlen' := length_slice w₁ hi1 hij hj
      refine ⟨i, mem_ncocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w₁ hi1 hij hj, hi1,
        by rw [hlen']; omega, ?_⟩, by rw [hlen']; omega⟩⟩
      have : i + (slice w₁ i j).length - 1 = j := by rw [hlen']; omega
      rw [this]
  have h2 : nonemptySubstr (slice w₂ 1 (k - 1)) ∪ nonemptySubstr (slice w₂ (k + 1) w₂.length) =
      S.image fun p => slice w₂ p.1 p.2 := by
    rw [← nonCrossingSet_eq_union w₂ hk1 (hlen ▸ hkn)]
    ext s
    simp only [mem_nonCrossingSet_iff, mem_image, Prod.exists, S, mem_filter, mem_allIntervals]
    constructor
    · rintro ⟨i, hi⟩
      rw [mem_ncocc_iff, mem_occ_iff] at hi
      rcases hi with ⟨⟨hs, hi1, hle, heq⟩, hnc⟩
      have hsl : 1 ≤ s.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hs).ne'
      exact ⟨i, i + s.length - 1, ⟨⟨hi1, by omega, by omega⟩, hnc⟩, heq⟩
    · rintro ⟨i, j, ⟨⟨hi1, hij, hj⟩, hnc⟩, rfl⟩
      have hlen' := length_slice w₂ hi1 hij (hlen ▸ hj)
      refine ⟨i, mem_ncocc_iff.mpr ⟨mem_occ_iff.mpr ⟨slice_ne_nil w₂ hi1 hij (hlen ▸ hj), hi1,
        by rw [hlen']; omega, ?_⟩, by rw [hlen']; omega⟩⟩
      have : i + (slice w₂ i j).length - 1 = j := by rw [hlen']; omega
      rw [this]
  rw [h1, h2]
  have hcard : ∀ (T : Finset (ℕ × ℕ)), T ⊆ S →
      (T.image fun p => slice w₁ p.1 p.2).card = (T.image fun p => slice w₂ p.1 p.2).card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [image_empty, card_empty]
    | insert a T _ ih =>
      intro hsub
      have haS : a ∈ S := hsub (mem_insert_self a T)
      have hTS : T ⊆ S := (subset_insert a T).trans hsub
      have hmem_iff :
          (slice w₁ a.1 a.2 ∈ T.image fun p => slice w₁ p.1 p.2) ↔
          (slice w₂ a.1 a.2 ∈ T.image fun p => slice w₂ p.1 p.2) := by
        simp only [mem_image]
        refine exists_congr fun b => and_congr_right fun hbT => ?_
        have haI := (mem_filter.mp haS).1
        have hbI := (mem_filter.mp (hTS hbT)).1
        rw [mem_allIntervals] at haI hbI
        exact slice_eq_iff_of_eq_rel hlen hrel hbI.1 hbI.2.1 hbI.2.2 haI.1 haI.2.1 haI.2.2
      rw [image_insert, image_insert, Finset.card_insert_eq_ite, Finset.card_insert_eq_ite,
        ih hTS]
      by_cases hm1 : slice w₁ a.1 a.2 ∈ T.image fun p => slice w₁ p.1 p.2
      · have hm2 := hmem_iff.mp hm1
        simp only [hm1, hm2, ↓reduceIte]
      · have hm2 : slice w₂ a.1 a.2 ∉ T.image fun p => slice w₂ p.1 p.2 := mt hmem_iff.mpr hm1
        simp only [hm1, hm2, ↓reduceIte]
  exact hcard S Subset.rfl

theorem crossingCount_eq_of_eq_rel {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w₁ : List α} {w₂ : List β} (hlen : w₁.length = w₂.length)
    (hrel : ∀ (i j : ℕ) (hi : i < w₁.length) (hj : j < w₁.length),
      w₁[i]'hi = w₁[j]'hj ↔ w₂[i]'(hlen ▸ hi) = w₂[j]'(hlen ▸ hj))
    (k : ℕ) :
    crossingCount w₁ k = crossingCount w₂ k := by
  unfold crossingCount
  rw [crossingSet_eq_image_crossingIntervals, crossingSet_eq_image_crossingIntervals, ← hlen]
  set S := crossingIntervals w₁.length k
  have hcard : ∀ (T : Finset (ℕ × ℕ)), T ⊆ S →
      (T.image fun p => slice w₁ p.1 p.2).card = (T.image fun p => slice w₂ p.1 p.2).card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [image_empty, card_empty]
    | insert a T _ ih =>
      intro hsub
      have haS : a ∈ S := hsub (mem_insert_self a T)
      have hTS : T ⊆ S := (subset_insert a T).trans hsub
      have hmem_iff :
          (slice w₁ a.1 a.2 ∈ T.image fun p => slice w₁ p.1 p.2) ↔
          (slice w₂ a.1 a.2 ∈ T.image fun p => slice w₂ p.1 p.2) := by
        simp only [mem_image]
        refine exists_congr fun b => and_congr_right fun hbT => ?_
        have haI := mem_crossingIntervals.mp haS
        have hbI := mem_crossingIntervals.mp (hTS hbT)
        exact slice_eq_iff_of_eq_rel hlen hrel
          hbI.1 (hbI.2.1.trans hbI.2.2.1) hbI.2.2.2
          haI.1 (haI.2.1.trans haI.2.2.1) haI.2.2.2
      rw [image_insert, image_insert, Finset.card_insert_eq_ite, Finset.card_insert_eq_ite,
        ih hTS]
      by_cases hm1 : slice w₁ a.1 a.2 ∈ T.image fun p => slice w₁ p.1 p.2
      · have hm2 := hmem_iff.mp hm1
        simp only [hm1, hm2, ↓reduceIte]
      · have hm2 : slice w₂ a.1 a.2 ∉ T.image fun p => slice w₂ p.1 p.2 := mt hmem_iff.mpr hm1
        simp only [hm1, hm2, ↓reduceIte]
  exact hcard S Subset.rfl

theorem isRun_iff_of_eq_rel {α β : Type*} {w₁ : List α} {w₂ : List β}
    (hlen : w₁.length = w₂.length)
    (hrel : ∀ (i j : ℕ) (hi : i < w₁.length) (hj : j < w₁.length),
      w₁[i]'hi = w₁[j]'hj ↔ w₂[i]'(hlen ▸ hi) = w₂[j]'(hlen ▸ hj))
    (r : Run) :
    IsRun w₁ r ↔ IsRun w₂ r := by
  have hper : ∀ (hi : 1 ≤ r.i) (hij : r.i ≤ r.j) (hj : r.j ≤ w₁.length) (q : ℕ),
      HasPeriod (slice w₁ r.i r.j) q ↔ HasPeriod (slice w₂ r.i r.j) q := by
    intro hi hij hj q
    simp only [hasPeriod_iff, length_slice w₁ hi hij hj, length_slice w₂ hi hij (hlen ▸ hj)]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun t ht => ?_
    rw [getElem_slice w₁ hi hij hj (by rw [length_slice w₁ hi hij hj]; omega),
      getElem_slice w₁ hi hij hj (by rw [length_slice w₁ hi hij hj]; omega),
      getElem_slice w₂ hi hij (hlen ▸ hj) (by rw [length_slice w₂ hi hij (hlen ▸ hj)]; omega),
      getElem_slice w₂ hi hij (hlen ▸ hj) (by rw [length_slice w₂ hi hij (hlen ▸ hj)]; omega)]
    exact hrel _ _ _ _
  constructor
  · intro hr
    refine ⟨hr.i_pos, hr.i_le_j, hlen ▸ hr.j_le_length, hr.two_mul_p_le,
      ⟨(hper hr.i_pos hr.i_le_j hr.j_le_length r.p).mp hr.hasPeriod, fun q hq =>
        hr.smallestPeriod.min q ((hper hr.i_pos hr.i_le_j hr.j_le_length q).mpr hq)⟩, ?_, ?_⟩
    · rcases hr.left_max with hL | hL
      · exact Or.inl hL
      · exact Or.inr fun h1 h2 heq => hL (hlen ▸ h1) (hlen ▸ h2) ((hrel _ _ _ _).mpr heq)
    · rcases hr.right_max with hR | hR
      · exact Or.inl (hlen ▸ hR)
      · exact Or.inr fun h1 h2 heq => hR (hlen ▸ h1) (hlen ▸ h2) ((hrel _ _ _ _).mpr heq)
  · intro hr
    have hj₁ : r.j ≤ w₁.length := hlen ▸ hr.j_le_length
    refine ⟨hr.i_pos, hr.i_le_j, hj₁, hr.two_mul_p_le,
      ⟨(hper hr.i_pos hr.i_le_j hj₁ r.p).mpr hr.hasPeriod, fun q hq =>
        hr.smallestPeriod.min q ((hper hr.i_pos hr.i_le_j hj₁ q).mp hq)⟩, ?_, ?_⟩
    · rcases hr.left_max with hL | hL
      · exact Or.inl hL
      · exact Or.inr fun h1 h2 heq => hL (hlen ▸ h1) (hlen ▸ h2) ((hrel _ _ _ _).mp heq)
    · rcases hr.right_max with hR | hR
      · exact Or.inl (hlen ▸ hR)
      · exact Or.inr fun h1 h2 heq => hR (hlen ▸ h1) (hlen ▸ h2) ((hrel _ _ _ _).mp heq)

end Papers.arxiv_2506_22728
