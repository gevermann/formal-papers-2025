module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Papers.arxiv_2505_06201.SpectralNulls

import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Section 5.1: Error Detection, Algorithm 1, Theorem 12 Repair, and Theorem 13

This module formalizes Section 5.1 of `arXiv:2505.06201v1`, including:

1. Error detection via the common zero set `commonZeroSet`
   (`evalArray_received_eq_evalArray_error_on_commonZeroSet`,
   `error_detected_iff_not_mem_commonZeroSet`).
2. Theorem 12, Remark 4, and Algorithm 1, with
   sharp row/column codeword-vanishing and weight-`≤ 1` per-row/column repairs (`algo1RowErrs`,
   `algo1ColErrs`, `algo1ErrorSet`, `algo1RowErrsAt`, `algo1ColErrsAt`, `algo1ErrorSetAt`,
   `rowPoly_aeval_add_eq_error`, `colPoly_aeval_add_eq_error`, `supp_subset_algo1ErrorSet`,
   `algo1ErrorSet_eq_singleton`, `algo1ErrorSetAt_eq_singleton`).
3. Theorem 13: error-detection and unique error-correction capability
   (`detectable_of_hammingWeight_lt_minDist`, `unique_correct_of_two_mul_add_one_le_minDist`,
   `existsUnique_decoded_of_le_half_minDistSubOne`).

## Main declarations

* `Papers.arxiv_2505_06201.evalArray_received_eq_evalArray_error_on_commonZeroSet`,
  `Papers.arxiv_2505_06201.error_detected_iff_not_mem_commonZeroSet`.
* `Papers.arxiv_2505_06201.algo1RowErrs`, `Papers.arxiv_2505_06201.algo1ColErrs`,
  `Papers.arxiv_2505_06201.algo1ErrorSet`, `Papers.arxiv_2505_06201.algo1RowErrsAt`,
  `Papers.arxiv_2505_06201.algo1ColErrsAt`, `Papers.arxiv_2505_06201.algo1ErrorSetAt`,
  `Papers.arxiv_2505_06201.rowPoly_aeval_add_eq_error`,
  `Papers.arxiv_2505_06201.colPoly_aeval_add_eq_error`,
  `Papers.arxiv_2505_06201.algo1ErrorSet_eq_empty_iff`,
  `Papers.arxiv_2505_06201.supp_subset_algo1ErrorSet`,
  `Papers.arxiv_2505_06201.algo1ErrorSet_eq_singleton`,
  `Papers.arxiv_2505_06201.algo1ErrorSetAt_eq_singleton`.
* `Papers.arxiv_2505_06201.detectable_of_hammingWeight_lt_minDist`,
  `Papers.arxiv_2505_06201.unique_correct_of_two_mul_add_one_le_minDist`,
  `Papers.arxiv_2505_06201.existsUnique_decoded_of_le_half_minDistSubOne`.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix

/-! ### Common Helpers for Evaluation and Weights -/

section PrivateHelpers

private lemma aeval_codewordToPoly_eq {R E : Type*} [CommSemiring R] [CommSemiring E]
    [Algebra R E] {n : ℕ} (v : Fin n → R) (z : E) :
    Polynomial.aeval z (TauCeti.codewordToPoly v) =
      ∑ i : Fin n, algebraMap R E (v i) * z ^ (i : ℕ) := by
  change Polynomial.aeval z (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = _
  simp only [map_sum, Polynomial.aeval_monomial]

private lemma aeval_rowPoly_eq {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (i : Fin M) (b : E) :
    Polynomial.aeval b (rowPoly r i) =
      ∑ j : Fin N, algebraMap F E (r i j) * b ^ (j : ℕ) := by
  rw [rowPoly_apply]
  exact aeval_codewordToPoly_eq (r i) b

private lemma aeval_colPoly_eq {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (j : Fin N) (a : E) :
    Polynomial.aeval a (colPoly r j) =
      ∑ i : Fin M, algebraMap F E (r i j) * a ^ (i : ℕ) := by
  rw [colPoly_apply]
  exact aeval_codewordToPoly_eq (fun i ↦ r i j) a

private lemma evalArray_eq_sum_rowPoly {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (a b : E) :
    evalArray r a b = ∑ i : Fin M, Polynomial.aeval b (rowPoly r i) * a ^ (i : ℕ) := by
  rw [evalArray_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_rowPoly_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma evalArray_eq_sum_colPoly {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (a b : E) :
    evalArray r a b = ∑ j : Fin N, Polynomial.aeval a (colPoly r j) * b ^ (j : ℕ) := by
  rw [evalArray_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [aeval_colPoly_eq, Finset.sum_mul]

private lemma ortho_sum_1D {E : Type*} [Field E] {L : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ L) (hL : (L : E) ≠ 0) (a b : Fin L) :
    (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      if a = b then (L : E) else 0 := by
  have hL0 : L ≠ 0 := by rintro rfl; exact hL (by simp)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hL0
  let r : E := ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹
  have hsum : (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      ∑ k ∈ Finset.range L, r ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [r, mul_pow, inv_pow]
  rw [hsum]
  split_ifs with hab
  · subst hab
    simp [r, mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
  · have hr1 : r ≠ 1 := by
      intro hr
      apply hab
      apply Fin.ext
      refine hζ.pow_inj a.isLt b.isLt ?_
      rwa [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at hr
    have hrL : r ^ L = 1 := by
      simp only [r, mul_pow, inv_pow]
      rw [← pow_mul, mul_comm (a : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        ← pow_mul, mul_comm (b : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hmul : (∑ k ∈ Finset.range L, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrL, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

private lemma arrayHammingWeight_sub_eq_hammingDist {F : Type*} [Ring F] [DecidableEq F]
    {M N : ℕ} (r c : Matrix (Fin M) (Fin N) F) :
    arrayHammingWeight (r - c) =
      hammingDist (matrixFlattenLinearEquiv F M N r) (matrixFlattenLinearEquiv F M N c) := by
  rw [arrayHammingWeight_eq_hammingNorm_flatten, hammingNorm, hammingDist]
  congr 1
  ext p
  simp [sub_ne_zero]

private lemma rowPoly_add_eq {F : Type*} [CommSemiring F] {M N : ℕ}
    (c e : Matrix (Fin M) (Fin N) F) (i : Fin M) :
    rowPoly (c + e) i = rowPoly c i + rowPoly e i := by
  rw [rowPoly_apply, rowPoly_apply, rowPoly_apply]
  exact TauCeti.codewordToPoly.map_add (c i) (e i)

private lemma colPoly_add_eq {F : Type*} [CommSemiring F] {M N : ℕ}
    (c e : Matrix (Fin M) (Fin N) F) (j : Fin N) :
    colPoly (c + e) j = colPoly c j + colPoly e j := by
  rw [colPoly_apply, colPoly_apply, colPoly_apply]
  exact TauCeti.codewordToPoly.map_add (fun i ↦ c i j) (fun i ↦ e i j)

private lemma rowPoly_aeval_ne_zero_of_row_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e)
    {i : Fin M} {b : E} (hb : b ≠ 0) (hc_row : Polynomial.aeval b (rowPoly c i) = 0)
    (hw : hammingNorm (e i) ≤ 1) {j₀ : Fin N} (hj₀ : e i j₀ ≠ 0) :
    Polynomial.aeval b (rowPoly r i) ≠ 0 := by
  have huniq : ∀ j : Fin N, j ≠ j₀ → e i j = 0 := by
    intro j hj
    by_contra hne
    have hsub : ({j, j₀} : Finset (Fin N)) ⊆ Finset.univ.filter (fun k ↦ e i k ≠ 0) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      rcases hk with rfl | rfl <;> exact ⟨Finset.mem_univ _, ‹_›⟩
    have hle : 2 ≤ hammingNorm (e i) := by
      rw [hammingNorm, ← Finset.card_pair hj]
      exact Finset.card_le_card hsub
    omega
  rw [hr, rowPoly_add_eq, map_add, hc_row, zero_add, aeval_rowPoly_eq, Finset.sum_eq_single j₀]
  · exact mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hj₀) (pow_ne_zero _ hb)
  · intro j _ hj
    rw [huniq j hj, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma colPoly_aeval_ne_zero_of_col_zero {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e)
    {j : Fin N} {a : E} (ha : a ≠ 0) (hc_col : Polynomial.aeval a (colPoly c j) = 0)
    (hw : hammingNorm (fun i ↦ e i j) ≤ 1) {i₀ : Fin M} (hi₀ : e i₀ j ≠ 0) :
    Polynomial.aeval a (colPoly r j) ≠ 0 := by
  have huniq : ∀ i : Fin M, i ≠ i₀ → e i j = 0 := by
    intro i hi
    by_contra hne
    have hsub : ({i, i₀} : Finset (Fin M)) ⊆ Finset.univ.filter (fun k ↦ e k j ≠ 0) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      rcases hk with rfl | rfl <;> exact ⟨Finset.mem_univ _, ‹_›⟩
    have hle : 2 ≤ hammingNorm (fun i ↦ e i j) := by
      rw [hammingNorm, ← Finset.card_pair hi]
      exact Finset.card_le_card hsub
    omega
  rw [hr, colPoly_add_eq, map_add, hc_col, zero_add, aeval_colPoly_eq, Finset.sum_eq_single i₀]
  · exact mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hi₀) (pow_ne_zero _ ha)
  · intro i _ hi
    rw [huniq i hi, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i₀) h

end PrivateHelpers

/-! ### 1. Error Detection via `commonZeroSet` (Section 5.1) -/

section ErrorDetection

/-- On the common zero set `commonZeroSet E μ₁ μ₂ C`, evaluating the received array `r = c + e`
with `c ∈ C` agrees with evaluating the error array `e`. -/
theorem evalArray_received_eq_evalArray_error_on_commonZeroSet {F E : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N}
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C) {p : E × E}
    (hp : p ∈ commonZeroSet E μ₁ μ₂ C) :
    evalArray r p.1 p.2 = evalArray e p.1 p.2 := by
  rw [hr, evalArray_add, (mem_commonZeroSet_iff.mp hp).2 c hc, zero_add]

/-- Error detection via the common zero set (Section 5.1): for `r = c + e` with `c ∈ C` in a 2-D
`(μ₁, μ₂)`-constacyclic code `C`, `r` fails to vanish on `commonZeroSet E (μ₁ : F) (μ₂ : F) C` if
and only if `r ∉ C`, which holds if and only if `e ∉ C`. -/
theorem error_detected_iff_not_mem_commonZeroSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C) :
    ((∃ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray r p.1 p.2 ≠ 0) ↔ r ∉ C) ∧
      (r ∉ C ↔ e ∉ C) := by
  have hdet : (∃ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray r p.1 p.2 ≠ 0) ↔ r ∉ C := by
    rw [← not_iff_not]
    push Not
    exact (mem_constacyclicCode2D_iff_forall_commonZeroSet hγ hβ hζ₁ hζ₂ hM hN hC r).symm
  have hmem : r ∉ C ↔ e ∉ C := by
    rw [hr]
    exact not_congr (C.add_mem_iff_right hc)
  exact ⟨hdet, hmem⟩

end ErrorDetection

/-! ### 2. Algorithm 1, Theorem 12 Disproof, and Sharp Row/Column Repairs -/

section Algorithm1AndTheorem12

/-- Step 3 of Algorithm 1: row indices `i` for which some `(a, b) ∈ V_c` gives
`r_i(b) ≠ 0`. -/
noncomputable def algo1RowErrs {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦
    ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.2 (rowPoly r i) ≠ 0

theorem algo1RowErrs_def {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) :
    algo1RowErrs E μ₁ μ₂ C r = by
      classical
      exact Finset.univ.filter fun i : Fin M ↦
        ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.2 (rowPoly r i) ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_algo1RowErrs_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {r : Matrix (Fin M) (Fin N) F}
    {i : Fin M} :
    i ∈ algo1RowErrs E μ₁ μ₂ C r ↔
      ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.2 (rowPoly r i) ≠ 0 := by
  classical
  rw [algo1RowErrs_def]
  simp

/-- Step 5 of Algorithm 1: column indices `j` for which some `(a, b) ∈ V_c`
gives `r_j(a) ≠ 0`. -/
noncomputable def algo1ColErrs {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦
    ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.1 (colPoly r j) ≠ 0

theorem algo1ColErrs_def {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) :
    algo1ColErrs E μ₁ μ₂ C r = by
      classical
      exact Finset.univ.filter fun j : Fin N ↦
        ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.1 (colPoly r j) ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_algo1ColErrs_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {r : Matrix (Fin M) (Fin N) F}
    {j : Fin N} :
    j ∈ algo1ColErrs E μ₁ μ₂ C r ↔
      ∃ p ∈ commonZeroSet E μ₁ μ₂ C, Polynomial.aeval p.1 (colPoly r j) ≠ 0 := by
  classical
  rw [algo1ColErrs_def]
  simp

/-- Output of Algorithm 1: `∅` when `r` vanishes on `commonZeroSet`, and
`algo1RowErrs ×ˢ algo1ColErrs` otherwise. -/
noncomputable def algo1ErrorSet {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) : Finset (Fin M × Fin N) := by
  classical
  exact if ∀ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 = 0 then ∅
    else algo1RowErrs E μ₁ μ₂ C r ×ˢ algo1ColErrs E μ₁ μ₂ C r

theorem algo1ErrorSet_def {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) :
    algo1ErrorSet E μ₁ μ₂ C r = by
      classical
      exact if ∀ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 = 0 then ∅
        else algo1RowErrs E μ₁ μ₂ C r ×ˢ algo1ColErrs E μ₁ μ₂ C r := by
  rfl

/-- Row indices flagged by Algorithm 1 at a fixed point `p = (a, b)` via `r_i(b) ≠ 0`. -/
noncomputable def algo1RowErrsAt {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (b : E) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i : Fin M ↦ Polynomial.aeval b (rowPoly r i) ≠ 0

theorem algo1RowErrsAt_def {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (b : E) :
    algo1RowErrsAt r b = by
      classical
      exact Finset.univ.filter fun i : Fin M ↦ Polynomial.aeval b (rowPoly r i) ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_algo1RowErrsAt_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {r : Matrix (Fin M) (Fin N) F} {b : E} {i : Fin M} :
    i ∈ algo1RowErrsAt r b ↔ Polynomial.aeval b (rowPoly r i) ≠ 0 := by
  classical
  rw [algo1RowErrsAt_def]
  simp

/-- Column indices flagged by Algorithm 1 at a fixed point `p = (a, b)` via `r_j(a) ≠ 0`. -/
noncomputable def algo1ColErrsAt {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (a : E) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun j : Fin N ↦ Polynomial.aeval a (colPoly r j) ≠ 0

theorem algo1ColErrsAt_def {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (r : Matrix (Fin M) (Fin N) F) (a : E) :
    algo1ColErrsAt r a = by
      classical
      exact Finset.univ.filter fun j : Fin N ↦ Polynomial.aeval a (colPoly r j) ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_algo1ColErrsAt_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {r : Matrix (Fin M) (Fin N) F} {a : E} {j : Fin N} :
    j ∈ algo1ColErrsAt r a ↔ Polynomial.aeval a (colPoly r j) ≠ 0 := by
  classical
  rw [algo1ColErrsAt_def]
  simp

/-- Algorithm 1 evaluated at a designated point `p = (a, b) ∈ V_c`: `∅` when `r` vanishes on
`commonZeroSet`, and `algo1RowErrsAt r p.2 ×ˢ algo1ColErrsAt r p.1` otherwise. -/
noncomputable def algo1ErrorSetAt {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) (p : E × E) : Finset (Fin M × Fin N) := by
  classical
  exact if ∀ q ∈ commonZeroSet E μ₁ μ₂ C, evalArray r q.1 q.2 = 0 then ∅
    else algo1RowErrsAt r p.2 ×ˢ algo1ColErrsAt r p.1

theorem algo1ErrorSetAt_def {F : Type*} (E : Type*) [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N)
    (r : Matrix (Fin M) (Fin N) F) (p : E × E) :
    algo1ErrorSetAt E μ₁ μ₂ C r p = by
      classical
      exact if ∀ q ∈ commonZeroSet E μ₁ μ₂ C, evalArray r q.1 q.2 = 0 then ∅
        else algo1RowErrsAt r p.2 ×ˢ algo1ColErrsAt r p.1 := by
  rfl

/-- Algorithm 1 returns `∅` if and only if `r` vanishes on `commonZeroSet E μ₁ μ₂ C`. -/
theorem algo1ErrorSet_eq_empty_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N) (r : Matrix (Fin M) (Fin N) F) :
    algo1ErrorSet E μ₁ μ₂ C r = ∅ ↔
      ∀ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 = 0 := by
  classical
  rw [algo1ErrorSet_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · constructor
    · intro hprod
      exfalso
      push Not at h
      obtain ⟨p, hp, hne⟩ := h
      have hrow : ∃ i : Fin M, Polynomial.aeval p.2 (rowPoly r i) ≠ 0 := by
        by_contra! hall
        apply hne
        rw [evalArray_eq_sum_rowPoly]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, zero_mul]
      have hcol : ∃ j : Fin N, Polynomial.aeval p.1 (colPoly r j) ≠ 0 := by
        by_contra! hall
        apply hne
        rw [evalArray_eq_sum_colPoly]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_mul]
      obtain ⟨i, hi⟩ := hrow
      obtain ⟨j, hj⟩ := hcol
      have hij : (i, j) ∈ algo1RowErrs E μ₁ μ₂ C r ×ˢ algo1ColErrs E μ₁ μ₂ C r :=
        Finset.mem_product.mpr ⟨mem_algo1RowErrs_iff.mpr ⟨p, hp, hi⟩,
          mem_algo1ColErrs_iff.mpr ⟨p, hp, hj⟩⟩
      rw [hprod] at hij
      exact Finset.notMem_empty _ hij
    · intro h'
      exact absurd h' h

/-- Under Theorem 9's assumptions, Algorithm 1 outputs `∅` if and only if `r ∈ C`. -/
theorem algo1ErrorSet_eq_empty_iff_mem_code {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    (r : Matrix (Fin M) (Fin N) F) :
    algo1ErrorSet E (μ₁ : F) (μ₂ : F) C r = ∅ ↔ r ∈ C := by
  rw [algo1ErrorSet_eq_empty_iff]
  exact (mem_constacyclicCode2D_iff_forall_commonZeroSet hγ hβ hζ₁ hζ₂ hM hN hC r).symm

/-- Sufficient condition for row codeword vanishing: if `(γ * ζ₁ ^ θ, b) ∈ commonZeroSet` for all
`θ : Fin M`, then `rowPoly c i` vanishes at `b` for every `c ∈ C` and `i : Fin M`. -/
theorem rowPoly_aeval_eq_zero_of_forall_commonZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {γ ζ₁ : E}
    (hγ : γ ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hM : (M : E) ≠ 0)
    {C : TwoDimLinearCode F M N} {b : E}
    (hb : ∀ θ : Fin M, (γ * ζ₁ ^ (θ : ℕ), b) ∈ commonZeroSet E μ₁ μ₂ C)
    {c : Matrix (Fin M) (Fin N) F} (hc : c ∈ C) (i₀ : Fin M) :
    Polynomial.aeval b (rowPoly c i₀) = 0 := by
  have hsum_zero : ∀ θ : Fin M,
      ∑ i : Fin M, Polynomial.aeval b (rowPoly c i) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) = 0 := by
    intro θ
    rw [← evalArray_eq_sum_rowPoly]
    exact (mem_commonZeroSet_iff.mp (hb θ)).2 c hc
  have hweighted : (∑ θ : Fin M,
      (∑ i : Fin M, Polynomial.aeval b (rowPoly c i) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ)) *
        ((γ * ζ₁ ^ (θ : ℕ)) ^ (i₀ : ℕ))⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    rw [hsum_zero θ, zero_mul]
  have hsimp : (∑ θ : Fin M,
      (∑ i : Fin M, Polynomial.aeval b (rowPoly c i) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ)) *
        ((γ * ζ₁ ^ (θ : ℕ)) ^ (i₀ : ℕ))⁻¹) =
      Polynomial.aeval b (rowPoly c i₀) * (M : E) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin M,
        (∑ θ : Fin M, Polynomial.aeval b (rowPoly c i) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) *
            ((γ * ζ₁ ^ (θ : ℕ)) ^ (i₀ : ℕ))⁻¹) =
          Polynomial.aeval b (rowPoly c i) * (γ ^ (i : ℕ) * (γ ^ (i₀ : ℕ))⁻¹) *
            (∑ θ : Fin M, (ζ₁ ^ (i : ℕ)) ^ (θ : ℕ) * ((ζ₁ ^ (i₀ : ℕ)) ^ (θ : ℕ))⁻¹) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      simp only [mul_pow, mul_inv, pow_right_comm _ _ (θ : ℕ)]
      ring
    simp_rw [hterm, ortho_sum_1D hζ₁ hM]
    simp [mul_inv_cancel₀ (pow_ne_zero _ hγ)]
  rw [hsimp, mul_eq_zero] at hweighted
  exact hweighted.resolve_right hM

/-- Sufficient condition for column codeword vanishing: if `(a, β * ζ₂ ^ φ) ∈ commonZeroSet` for
all `φ : Fin N`, then `colPoly c j` vanishes at `a` for every `c ∈ C` and `j : Fin N`. -/
theorem colPoly_aeval_eq_zero_of_forall_commonZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {β ζ₂ : E}
    (hβ : β ≠ 0) (hζ₂ : IsPrimitiveRoot ζ₂ N) (hN : (N : E) ≠ 0)
    {C : TwoDimLinearCode F M N} {a : E}
    (ha : ∀ φ : Fin N, (a, β * ζ₂ ^ (φ : ℕ)) ∈ commonZeroSet E μ₁ μ₂ C)
    {c : Matrix (Fin M) (Fin N) F} (hc : c ∈ C) (j₀ : Fin N) :
    Polynomial.aeval a (colPoly c j₀) = 0 := by
  have hsum_zero : ∀ φ : Fin N,
      ∑ j : Fin N, Polynomial.aeval a (colPoly c j) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) = 0 := by
    intro φ
    rw [← evalArray_eq_sum_colPoly]
    exact (mem_commonZeroSet_iff.mp (ha φ)).2 c hc
  have hweighted : (∑ φ : Fin N,
      (∑ j : Fin N, Polynomial.aeval a (colPoly c j) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ)) *
        ((β * ζ₂ ^ (φ : ℕ)) ^ (j₀ : ℕ))⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [hsum_zero φ, zero_mul]
  have hsimp : (∑ φ : Fin N,
      (∑ j : Fin N, Polynomial.aeval a (colPoly c j) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ)) *
        ((β * ζ₂ ^ (φ : ℕ)) ^ (j₀ : ℕ))⁻¹) =
      Polynomial.aeval a (colPoly c j₀) * (N : E) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin N,
        (∑ φ : Fin N, Polynomial.aeval a (colPoly c j) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) *
            ((β * ζ₂ ^ (φ : ℕ)) ^ (j₀ : ℕ))⁻¹) =
          Polynomial.aeval a (colPoly c j) * (β ^ (j : ℕ) * (β ^ (j₀ : ℕ))⁻¹) *
            (∑ φ : Fin N, (ζ₂ ^ (j : ℕ)) ^ (φ : ℕ) * ((ζ₂ ^ (j₀ : ℕ)) ^ (φ : ℕ))⁻¹) := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp only [mul_pow, mul_inv, pow_right_comm _ _ (φ : ℕ)]
      ring
    simp_rw [hterm, ortho_sum_1D hζ₂ hN]
    simp [mul_inv_cancel₀ (pow_ne_zero _ hβ)]
  rw [hsimp, mul_eq_zero] at hweighted
  exact hweighted.resolve_right hN

/-- Sharp row-syndrome identity (repairing Theorem 12(1)): when `rowPoly c i` vanishes at `b`,
evaluating `rowPoly (c + e) i` at `b` equals evaluating `rowPoly e i` at `b`. -/
theorem rowPoly_aeval_add_eq_error {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {C : TwoDimLinearCode F M N} {c e : Matrix (Fin M) (Fin N) F} (hc : c ∈ C)
    {i : Fin M} {b : E} (hrow : ∀ c' ∈ C, Polynomial.aeval b (rowPoly c' i) = 0) :
    Polynomial.aeval b (rowPoly (c + e) i) = Polynomial.aeval b (rowPoly e i) := by
  rw [rowPoly_add_eq, map_add, hrow c hc, zero_add]

/-- Sharp column-syndrome identity (repairing Theorem 12(2)): when `colPoly c j` vanishes at `a`,
evaluating `colPoly (c + e) j` at `a` equals evaluating `colPoly e j` at `a`. -/
theorem colPoly_aeval_add_eq_error {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {C : TwoDimLinearCode F M N} {c e : Matrix (Fin M) (Fin N) F} (hc : c ∈ C)
    {j : Fin N} {a : E} (hcol : ∀ c' ∈ C, Polynomial.aeval a (colPoly c' j) = 0) :
    Polynomial.aeval a (colPoly (c + e) j) = Polynomial.aeval a (colPoly e j) := by
  rw [colPoly_add_eq, map_add, hcol c hc, zero_add]

/-- Under row codeword vanishing, `r_i(b) ≠ 0` implies there is an error in row `i`. -/
theorem exists_row_error_of_rowPoly_aeval_ne_zero {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} {C : TwoDimLinearCode F M N} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C) {i : Fin M} {b : E}
    (hrow : ∀ c' ∈ C, Polynomial.aeval b (rowPoly c' i) = 0)
    (hne : Polynomial.aeval b (rowPoly r i) ≠ 0) :
    ∃ j : Fin N, e i j ≠ 0 := by
  rw [hr, rowPoly_aeval_add_eq_error hc hrow, aeval_rowPoly_eq] at hne
  by_contra! hall
  apply hne
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, map_zero, zero_mul]

/-- Under column codeword vanishing, `r_j(a) ≠ 0` implies there is an error in column `j`. -/
theorem exists_col_error_of_colPoly_aeval_ne_zero {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} {C : TwoDimLinearCode F M N} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C) {j : Fin N} {a : E}
    (hcol : ∀ c' ∈ C, Polynomial.aeval a (colPoly c' j) = 0)
    (hne : Polynomial.aeval a (colPoly r j) ≠ 0) :
    ∃ i : Fin M, e i j ≠ 0 := by
  rw [hr, colPoly_aeval_add_eq_error hc hcol, aeval_colPoly_eq] at hne
  by_contra! hall
  apply hne
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hall i, map_zero, zero_mul]

/-- Sharp Theorem 12(1) equivalence: when `rowPoly c i` vanishes at `b ≠ 0` for all `c ∈ C` and
row `i` of `e` has Hamming weight `≤ 1`, `r_i(b) ≠ 0` if and only if row `i` has an error. -/
theorem rowPoly_aeval_ne_zero_iff_of_hammingNorm_le_one {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} {C : TwoDimLinearCode F M N}
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C) {i : Fin M} {b : E}
    (hb : b ≠ 0) (hrow : ∀ c' ∈ C, Polynomial.aeval b (rowPoly c' i) = 0)
    (hw : hammingNorm (e i) ≤ 1) :
    Polynomial.aeval b (rowPoly r i) ≠ 0 ↔ ∃ j : Fin N, e i j ≠ 0 := by
  refine ⟨exists_row_error_of_rowPoly_aeval_ne_zero hr hc hrow, ?_⟩
  rintro ⟨j₀, hj₀⟩
  exact rowPoly_aeval_ne_zero_of_row_zero hr hb (hrow c hc) hw hj₀

/-- Sharp Theorem 12(2) equivalence: when `colPoly c j` vanishes at `a ≠ 0` for all `c ∈ C` and
column `j` of `e` has Hamming weight `≤ 1`, `r_j(a) ≠ 0` if and only if column `j` has an error. -/
theorem colPoly_aeval_ne_zero_iff_of_hammingNorm_le_one {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} {C : TwoDimLinearCode F M N}
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C) {j : Fin N} {a : E}
    (ha : a ≠ 0) (hcol : ∀ c' ∈ C, Polynomial.aeval a (colPoly c' j) = 0)
    (hw : hammingNorm (fun i ↦ e i j) ≤ 1) :
    Polynomial.aeval a (colPoly r j) ≠ 0 ↔ ∃ i : Fin M, e i j ≠ 0 := by
  refine ⟨exists_col_error_of_colPoly_aeval_ne_zero hr hc hcol, ?_⟩
  rintro ⟨i₀, hi₀⟩
  exact colPoly_aeval_ne_zero_of_col_zero hr ha (hcol c hc) hw hi₀

/-- Support inclusion for Algorithm 1: when row and column evaluations of `c` vanish on
`commonZeroSet`, every row/column of `e` has weight `≤ 1`, coordinates in `commonZeroSet` are
nonzero, and `r` is detected on `commonZeroSet`, every error coordinate lies in `algo1ErrorSet`. -/
theorem supp_subset_algo1ErrorSet {F E : Type*} [Field F] [DecidableEq F] [Field E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e)
    (hc_row : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, ∀ i : Fin M, Polynomial.aeval p.2 (rowPoly c i) = 0)
    (hc_col : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, ∀ j : Fin N, Polynomial.aeval p.1 (colPoly c j) = 0)
    (hrow_wt : ∀ i : Fin M, hammingNorm (e i) ≤ 1)
    (hcol_wt : ∀ j : Fin N, hammingNorm (fun i ↦ e i j) ≤ 1)
    (hp_nz : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hdet : ∃ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 ≠ 0) :
    ∀ p : Fin M × Fin N, e p.1 p.2 ≠ 0 → p ∈ algo1ErrorSet E μ₁ μ₂ C r := by
  classical
  obtain ⟨p₀, hp₀, hne₀⟩ := hdet
  have hnot : ¬ ∀ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 = 0 := by
    push Not; exact ⟨p₀, hp₀, hne₀⟩
  rw [algo1ErrorSet_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  rintro ⟨i₀, j₀⟩ heij
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · rw [mem_algo1RowErrs_iff]
    exact ⟨p₀, hp₀, rowPoly_aeval_ne_zero_of_row_zero hr (hp_nz p₀ hp₀).2
      (hc_row p₀ hp₀ i₀) (hrow_wt i₀) heij⟩
  · rw [mem_algo1ColErrs_iff]
    exact ⟨p₀, hp₀, colPoly_aeval_ne_zero_of_col_zero hr (hp_nz p₀ hp₀).1
      (hc_col p₀ hp₀ j₀) (hcol_wt j₀) heij⟩

/-- Exact singleton recovery for Algorithm 1 on a single error `e = Matrix.single i₀ j₀ val`: when
row/column evaluations of `c` vanish on `commonZeroSet`, root coordinates are nonzero, and `r` is
detected on `commonZeroSet`, `algo1ErrorSet E μ₁ μ₂ C r = {(i₀, j₀)}`. -/
theorem algo1ErrorSet_eq_singleton {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {r c e : Matrix (Fin M) (Fin N) F}
    {i₀ : Fin M} {j₀ : Fin N} {val : F} (hval : val ≠ 0)
    (he : e = Matrix.single i₀ j₀ val) (hr : r = c + e)
    (hc_row : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, ∀ i : Fin M, Polynomial.aeval p.2 (rowPoly c i) = 0)
    (hc_col : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, ∀ j : Fin N, Polynomial.aeval p.1 (colPoly c j) = 0)
    (hp_nz : ∀ p ∈ commonZeroSet E μ₁ μ₂ C, p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hdet : ∃ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 ≠ 0) :
    algo1ErrorSet E μ₁ μ₂ C r = {(i₀, j₀)} := by
  classical
  have hrow_wt : ∀ i : Fin M, hammingNorm (e i) ≤ 1 := by
    intro i
    rw [hammingNorm]
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    rw [Finset.mem_filter] at hj₁ hj₂
    have h1 : j₁ = j₀ := by
      by_contra hne
      apply hj₁.2
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hne)]
    have h2 : j₂ = j₀ := by
      by_contra hne
      apply hj₂.2
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hne)]
    exact h1.trans h2.symm
  have hcol_wt : ∀ j : Fin N, hammingNorm (fun i ↦ e i j) ≤ 1 := by
    intro j
    rw [hammingNorm]
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    rw [Finset.mem_filter] at hi₁ hi₂
    have h1 : i₁ = i₀ := by
      by_contra hne
      apply hi₁.2
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hne)]
    have h2 : i₂ = i₀ := by
      by_contra hne
      apply hi₂.2
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hne)]
    exact h1.trans h2.symm
  have he0 : e i₀ j₀ ≠ 0 := by
    rw [he, Matrix.single_apply]
    simp only [true_and, ↓reduceIte]
    exact hval
  ext ⟨i, j⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hij
    obtain ⟨p₀, hp₀, hne₀⟩ := hdet
    have hnot : ¬ ∀ p ∈ commonZeroSet E μ₁ μ₂ C, evalArray r p.1 p.2 = 0 := by
      push Not; exact ⟨p₀, hp₀, hne₀⟩
    rw [algo1ErrorSet_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      Finset.mem_product, mem_algo1RowErrs_iff, mem_algo1ColErrs_iff] at hij
    rcases hij with ⟨⟨pr, hpr, hrow⟩, ⟨pc, hpc, hcol⟩⟩
    have hi : i = i₀ := by
      rw [hr, rowPoly_add_eq, map_add, hc_row pr hpr i, zero_add, aeval_rowPoly_eq] at hrow
      by_contra hne
      apply hrow
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hne),
        map_zero, zero_mul]
    have hj : j = j₀ := by
      rw [hr, colPoly_add_eq, map_add, hc_col pc hpc j, zero_add, aeval_colPoly_eq] at hcol
      by_contra hne
      apply hcol
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hne),
        map_zero, zero_mul]
    exact Prod.ext hi hj
  · rintro ⟨rfl, rfl⟩
    exact supp_subset_algo1ErrorSet hr hc_row hc_col hrow_wt hcol_wt hp_nz hdet (i₀, j₀) he0

/-- Exact singleton recovery for Algorithm 1 at a fixed point `p = (a, b)` where row and column
evaluations of `c` vanish, `p.1 ≠ 0`, `p.2 ≠ 0`, and `r` is detected on `commonZeroSet`. -/
theorem algo1ErrorSetAt_eq_singleton {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N}
    {r c e : Matrix (Fin M) (Fin N) F} {i₀ : Fin M} {j₀ : Fin N} {val : F} (hval : val ≠ 0)
    (he : e = Matrix.single i₀ j₀ val) (hr : r = c + e) {p : E × E}
    (hp_nz : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hc_row : ∀ i : Fin M, Polynomial.aeval p.2 (rowPoly c i) = 0)
    (hc_col : ∀ j : Fin N, Polynomial.aeval p.1 (colPoly c j) = 0)
    (hdet : ∃ q ∈ commonZeroSet E μ₁ μ₂ C, evalArray r q.1 q.2 ≠ 0) :
    algo1ErrorSetAt E μ₁ μ₂ C r p = {(i₀, j₀)} := by
  classical
  have hnot : ¬ ∀ q ∈ commonZeroSet E μ₁ μ₂ C, evalArray r q.1 q.2 = 0 := by
    push Not; exact hdet
  rw [algo1ErrorSetAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hrow_eq : algo1RowErrsAt r p.2 = {i₀} := by
    ext i
    rw [mem_algo1RowErrsAt_iff, Finset.mem_singleton]
    rw [hr, rowPoly_add_eq, map_add, hc_row i, zero_add, aeval_rowPoly_eq]
    by_cases hi : i = i₀
    · subst hi
      rw [Finset.sum_eq_single j₀]
      · rw [he, Matrix.single_apply]
        simp [mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hval) (pow_ne_zero _ hp_nz.2)]
      · intro j _ hj
        rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hj),
          map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · have h0 : (∑ j : Fin N, algebraMap F E (e i j) * p.2 ^ (j : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hi),
          map_zero, zero_mul]
      simp [h0, hi]
  have hcol_eq : algo1ColErrsAt r p.1 = {j₀} := by
    ext j
    rw [mem_algo1ColErrsAt_iff, Finset.mem_singleton]
    rw [hr, colPoly_add_eq, map_add, hc_col j, zero_add, aeval_colPoly_eq]
    by_cases hj : j = j₀
    · subst hj
      rw [Finset.sum_eq_single i₀]
      · rw [he, Matrix.single_apply]
        simp [mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hval) (pow_ne_zero _ hp_nz.1)]
      · intro i _ hi
        rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1.symm hi),
          map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have h0 : (∑ i : Fin M, algebraMap F E (e i j) * p.1 ^ (i : ℕ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [he, Matrix.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.2.symm hj),
          map_zero, zero_mul]
      simp [h0, hj]
  rw [hrow_eq, hcol_eq, Finset.singleton_product_singleton]

end Algorithm1AndTheorem12

/-! ### 3. Theorem 13: Error Detection and Correction Capability -/

section Theorem13

/-- Theorem 13 (`\label{DetectCorrect}`, error detection): any nonzero error array `e` with
`arrayHammingWeight e ≤ minDist2D C - 1` produces `c + e ∉ C` for every codeword `c ∈ C`. -/
theorem detectable_of_hammingWeight_lt_minDist {F : Type*} [Ring F] [DecidableEq F] {M N : ℕ}
    {C : TwoDimLinearCode F M N} {c e : Matrix (Fin M) (Fin N) F} (hc : c ∈ C)
    (hw_pos : 0 < arrayHammingWeight e) (hw_le : arrayHammingWeight e ≤ minDist2D C - 1) :
    c + e ∉ C := by
  intro hmem
  have he_mem : e ∈ C := by
    have hsub := C.sub_mem hmem hc
    simpa using hsub
  have he_ne : e ≠ 0 := by
    rw [arrayHammingWeight_eq_hammingNorm_flatten, hammingNorm_pos_iff] at hw_pos
    intro h0
    apply hw_pos
    rw [h0, map_zero]
  have hflat_mem : matrixFlattenLinearEquiv F M N e ∈ twoDimCodeToLinearCode F M N C :=
    (mem_twoDimCodeToLinearCode_iff C e).mpr he_mem
  have hflat_ne : matrixFlattenLinearEquiv F M N e ≠ 0 := by
    intro h0
    apply he_ne
    exact (matrixFlattenLinearEquiv F M N).injective (h0.trans (map_zero _).symm)
  have hle_min : minDist2D C ≤ arrayHammingWeight e := by
    rw [minDist2D_def, arrayHammingWeight_eq_hammingNorm_flatten]
    exact Set.hammingMinDist_le_hammingNorm (twoDimCodeToLinearCode F M N C).zero_mem
      hflat_mem hflat_ne
  omega

/-- Theorem 13 (`\label{DetectCorrect}`, unique ball decoding): if `2 * t + 1 ≤ minDist2D C`,
every received array `r` is within Hamming distance `t` of at most one codeword in `C`. -/
theorem unique_correct_of_two_mul_add_one_le_minDist {F : Type*} [Ring F] [Finite F]
    [DecidableEq F] {M N : ℕ} {C : TwoDimLinearCode F M N} {t : ℕ}
    (hd : 2 * t + 1 ≤ minDist2D C) {r c₁ c₂ : Matrix (Fin M) (Fin N) F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hr₁ : arrayHammingWeight (r - c₁) ≤ t) (hr₂ : arrayHammingWeight (r - c₂) ≤ t) :
    c₁ = c₂ := by
  let _ := Fintype.ofFinite F
  have hd' : 2 * t + 1 ≤
      Set.hammingMinDist (twoDimCodeToLinearCode F M N C : Set (Fin M × Fin N → F)) := by
    rwa [← minDist2D_def]
  have hb₁ : matrixFlattenLinearEquiv F M N r ∈
      TauCeti.hammingBall (matrixFlattenLinearEquiv F M N c₁) t := by
    rw [TauCeti.mem_hammingBall, hammingDist_comm, ← arrayHammingWeight_sub_eq_hammingDist]
    exact hr₁
  have hb₂ : matrixFlattenLinearEquiv F M N r ∈
      TauCeti.hammingBall (matrixFlattenLinearEquiv F M N c₂) t := by
    rw [TauCeti.mem_hammingBall, hammingDist_comm, ← arrayHammingWeight_sub_eq_hammingDist]
    exact hr₂
  have hflat : matrixFlattenLinearEquiv F M N c₁ = matrixFlattenLinearEquiv F M N c₂ :=
    TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist hd'
      ((mem_twoDimCodeToLinearCode_iff C c₁).mpr hc₁)
      ((mem_twoDimCodeToLinearCode_iff C c₂).mpr hc₂) hb₁ hb₂
  exact (matrixFlattenLinearEquiv F M N).injective hflat

/-- Theorem 13 (`\label{DetectCorrect}`, unique correction up to `⌊(d_min - 1) / 2⌋`): when
`r = c + e` with `c ∈ C` and `arrayHammingWeight e ≤ (minDist2D C - 1) / 2`, `c` is the unique
codeword within distance `(minDist2D C - 1) / 2` of `r`. -/
theorem existsUnique_decoded_of_le_half_minDistSubOne {F : Type*} [Ring F] [Finite F]
    [DecidableEq F] {M N : ℕ} {C : TwoDimLinearCode F M N} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he : arrayHammingWeight e ≤ (minDist2D C - 1) / 2) :
    ∃! c' : Matrix (Fin M) (Fin N) F,
      c' ∈ C ∧ arrayHammingWeight (r - c') ≤ (minDist2D C - 1) / 2 := by
  have hrc : r - c = e := by rw [hr, add_sub_cancel_left]
  refine ⟨c, ⟨hc, by rwa [hrc]⟩, fun c' ⟨hc', hrc'⟩ ↦ ?_⟩
  by_cases hCbot : C = ⊥
  · subst hCbot
    rw [Submodule.mem_bot] at hc hc'
    exact hc'.trans hc.symm
  · have hCodeNe : twoDimCodeToLinearCode F M N C ≠ ⊥ := by
      intro hbot
      apply hCbot
      exact (twoDimCodeToLinearCode F M N).injective (hbot.trans (map_bot _).symm)
    have hpos : 0 < minDist2D C := by
      rw [minDist2D_def, Set.hammingMinDist_pos_iff]
      obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hCodeNe
      exact ⟨0, (twoDimCodeToLinearCode F M N C).zero_mem, v, hv_mem, hv_ne.symm⟩
    have hd : 2 * ((minDist2D C - 1) / 2) + 1 ≤ minDist2D C := by omega
    exact (unique_correct_of_two_mul_add_one_le_minDist hd hc hc' (by rwa [hrc]) hrc').symm

end Theorem13

end Papers.arxiv_2505_06201
end
