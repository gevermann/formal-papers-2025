module

/- Source paper attribution (adapted work):
   Adapted from: A. David Christopher, "The Number of Parts in the (Distinct) Partitions with
   Parts from a Set", arXiv:2509.22618 (v1), https://arxiv.org/abs/2509.22618 (published in
   Integers, Vol. 21 (2021), #A41).
   Copyright (c) 2025 A. David Christopher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv-2509.22618/README.md.
-/

public import Papers.arxiv_2509_22618.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Papers.arxiv_2509_22618.FormalSeries

/-!
# Convolution, Inversion, Derivative, Recurrence, and Carlitz Identities for Part Counts

This module extracts all coefficient-level theorems, corollaries, and notes of Section 2 of
A. David Christopher's *The Number of Parts in the (Distinct) Partitions with Parts from a Set*
(`arXiv:2509.22618v1`) from the formal power series generating-function engine in
`Papers.«arxiv-2509.22618».FormalSeries`.

## Main declarations

* Positive-complement count equivalences:
  `Papers.«arxiv-2509.22618».evenDistinctCount_Ioi_zero_sdiff`,
  `Papers.«arxiv-2509.22618».oddDistinctCount_Ioi_zero_sdiff`,
  `Papers.«arxiv-2509.22618».evenRestrictedCount_Ioi_zero_sdiff`,
  `Papers.«arxiv-2509.22618».oddRestrictedCount_Ioi_zero_sdiff`.
* Subsection 2.1 (direct convolutions and Hamming weight):
  `Papers.«arxiv-2509.22618».numParts_eq_sum_restrictedCount_tau`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_eq_sum_distinctCount_tauSigned`,
  `Papers.«arxiv-2509.22618».numParts_univ_eq_sum_card_partition_tau`,
  `Papers.«arxiv-2509.22618».numParts_Ioi_zero_eq_sum_card_partition_tau`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_univ_eq_sum_card_distincts_tauSigned`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_Ioi_zero_eq_sum_card_distincts_tauSigned`,
  `Papers.«arxiv-2509.22618».numParts_primePartSet_eq_sum_cardDistinctFactors`,
  `Papers.«arxiv-2509.22618».numParts_primePowPartSet_eq_sum_padicValNat`,
  `Papers.«arxiv-2509.22618».popcount_eq_pred_add_one_sub_padicValNat`,
  `Papers.«arxiv-2509.22618».popcount_add_padicValNat_eq_pred_add_one`,
  `Papers.«arxiv-2509.22618».popcount_add_padicValNat_factorial`,
  `Papers.«arxiv-2509.22618».popcount_eq_padicValRat_two_pow_div_factorial`.
* Subsection 2.2 (inversion identities):
  `Papers.«arxiv-2509.22618».sum_numParts_mul_signedDistinctCount`,
  `Papers.«arxiv-2509.22618».sum_numPartsDistinct_mul_signedRestrictedCount`,
  `Papers.«arxiv-2509.22618».sum_numParts_univ_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_numParts_Ioi_zero_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_univ_mul_oddDistincts`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_Ioi_zero_mul_oddDistincts`,
  `Papers.«arxiv-2509.22618».sum_numParts_primePartSet_mul_signedDistinctCount`,
  `Papers.«arxiv-2509.22618».sum_numParts_primePowPartSet_mul_signedDistinctCount`,
  `Papers.«arxiv-2509.22618».sum_numParts_binaryPartSet_mul_negOnePow_popcount`.
* Subsection 2.3 (products with Euler's pentagonal and odd-distinct series):
  `Papers.«arxiv-2509.22618».sum_numParts_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_numParts_mul_pentagonalCoeff_Ioi_zero_sdiff`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_mul_oddDistincts`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_mul_oddDistincts_Ioi_zero_sdiff`.
* Subsection 2.4 (logarithmic differentiation):
  `Papers.«arxiv-2509.22618».mul_card_partition_eq_sum_sigma`,
  `Papers.«arxiv-2509.22618».mul_card_partition_eq_sum_Icc_sigma`,
  `Papers.«arxiv-2509.22618».eq_sigma_counterexample`,
  `Papers.«arxiv-2509.22618».eq_sigma_counterexample_forall`,
  `Papers.«arxiv-2509.22618».mul_numParts_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numParts_univ_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numParts_Ioi_zero_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_univ_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_Ioi_zero_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numParts_binaryPartSet_eq_sum`.
* Subsection 2.5 (recurrence identities over `A`):
  `Papers.«arxiv-2509.22618».numParts_eq_add_restrictedCount_add_sdiff`,
  `Papers.«arxiv-2509.22618».numParts_sub_numParts_sub_eq`,
  `Papers.«arxiv-2509.22618».numParts_eq_sdiff_of_lt`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_sub_mul`.
* Non-vacuity evaluations:
  `Papers.«arxiv-2509.22618».numParts_pair_two_three_six`,
  `Papers.«arxiv-2509.22618».numParts_binaryPartSet_four`,
  `Papers.«arxiv-2509.22618».numParts_primePartSet_five`,
  `Papers.«arxiv-2509.22618».carlitzBinaryCount_four`.
* Subsection 2.6 (interplay with Carlitz compositions):
  `Papers.«arxiv-2509.22618».carlitzCount_eq_sum_tauSignedOn`,
  `Papers.«arxiv-2509.22618».sum_carlitzCount_mul_distinctCount_sub`,
  `Papers.«arxiv-2509.22618».carlitzBinaryCount_eq_sum_one_sub_padicValNat`,
  `Papers.«arxiv-2509.22618».sum_carlitzBinaryCount_mul_one_sub_popcount`.

## Source correspondence

Source file: `manuscript-new.tex`:

* Section 2.1, Theorem 1(b) & 1(d) (Eqs. (10), (12), lines 147--158):
  `Papers.«arxiv-2509.22618».numParts_eq_sum_restrictedCount_tau`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_eq_sum_distinctCount_tauSigned`.
* Section 2.1, Corollary 1(a) & 1(b) (lines 205--219):
  `Papers.«arxiv-2509.22618».numParts_univ_eq_sum_card_partition_tau`,
  `Papers.«arxiv-2509.22618».numParts_Ioi_zero_eq_sum_card_partition_tau`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_univ_eq_sum_card_distincts_tauSigned`,
  `Papers.«arxiv-2509.22618».numPartsDistinct_Ioi_zero_eq_sum_card_distincts_tauSigned`.
* Section 2.1, Corollary 2 (lines 221--227):
  `Papers.«arxiv-2509.22618».numParts_primePartSet_eq_sum_cardDistinctFactors`. Note that the
  paper denotes the number of distinct prime divisors by `\Omega(m)` (since `\omega` is used for
  pentagonal coefficients), which corresponds to `ArithmeticFunction.cardDistinctFactors m`.
* Section 2.1, Corollary 3 (lines 229--234):
  `Papers.«arxiv-2509.22618».numParts_primePowPartSet_eq_sum_padicValNat`.
* Section 2.1, Corollary 4 (Eq. (17), lines 236--241):
  `Papers.«arxiv-2509.22618».popcount_eq_pred_add_one_sub_padicValNat`,
  `Papers.«arxiv-2509.22618».popcount_add_padicValNat_eq_pred_add_one`.
* Section 2.1, Note 1 (lines 250--252):
  `Papers.«arxiv-2509.22618».popcount_add_padicValNat_factorial`,
  `Papers.«arxiv-2509.22618».popcount_eq_padicValRat_two_pow_div_factorial`.
* Section 2.2, Theorem 2(a) & 2(b) (Eqs. (18)--(19), lines 255--267):
  `Papers.«arxiv-2509.22618».sum_numParts_mul_signedDistinctCount`,
  `Papers.«arxiv-2509.22618».sum_numPartsDistinct_mul_signedRestrictedCount`.
* Section 2.2, Corollary 5(a) & 5(b) (Eqs. (22)--(23), lines 289--302):
  `Papers.«arxiv-2509.22618».sum_numParts_univ_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_numParts_Ioi_zero_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_univ_mul_oddDistincts`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_Ioi_zero_mul_oddDistincts`.
* Section 2.2, Corollary 6 (lines 317--322):
  `Papers.«arxiv-2509.22618».sum_numParts_primePartSet_mul_signedDistinctCount`.
* Section 2.2, Corollary 7 (Eq. (26), lines 324--329):
  `Papers.«arxiv-2509.22618».sum_numParts_primePowPartSet_mul_signedDistinctCount`.
* Section 2.2, Corollary 8 (lines 331--336):
  `Papers.«arxiv-2509.22618».sum_numParts_binaryPartSet_mul_negOnePow_popcount`.
* Section 2.3, Theorem 3(a) & 3(b) (Eqs. (28)--(29), lines 339--351):
  `Papers.«arxiv-2509.22618».sum_numParts_mul_pentagonalCoeff`,
  `Papers.«arxiv-2509.22618».sum_numParts_mul_pentagonalCoeff_Ioi_zero_sdiff`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_mul_oddDistincts`,
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_mul_oddDistincts_Ioi_zero_sdiff`.
* Section 2.4, Eq. (31) (lines 372--374):
  `Papers.«arxiv-2509.22618».mul_card_partition_eq_sum_sigma`,
  `Papers.«arxiv-2509.22618».mul_card_partition_eq_sum_Icc_sigma`,
  `Papers.«arxiv-2509.22618».eq_sigma_counterexample`,
  `Papers.«arxiv-2509.22618».eq_sigma_counterexample_forall`.
* Section 2.4, Theorem 4(a) & 4(b) (Eqs. (32)--(33), lines 376--388):
  `Papers.«arxiv-2509.22618».mul_numParts_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_eq_sum`.
* Section 2.4, Corollary 9(a)--9(c) (lines 426--442):
  `Papers.«arxiv-2509.22618».mul_numParts_univ_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numParts_Ioi_zero_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_univ_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numPartsDistinct_Ioi_zero_eq_sum`,
  `Papers.«arxiv-2509.22618».mul_numParts_binaryPartSet_eq_sum`.
* Section 2.5, Theorem 5 (Eq. (37), lines 445--451):
  `Papers.«arxiv-2509.22618».numParts_eq_add_restrictedCount_add_sdiff`,
  `Papers.«arxiv-2509.22618».numParts_sub_numParts_sub_eq`,
  `Papers.«arxiv-2509.22618».numParts_eq_sdiff_of_lt`.
* Section 2.5, Theorem 6 (lines 465--470):
  `Papers.«arxiv-2509.22618».sum_alternating_numPartsDistinct_sub_mul`.
* Section 2.6, Theorem 7(a) & 7(b) (Eqs. (40)--(41), lines 480--493):
  `Papers.«arxiv-2509.22618».carlitzCount_eq_sum_tauSignedOn`,
  `Papers.«arxiv-2509.22618».sum_carlitzCount_mul_distinctCount_sub`.
* Section 2.6, Corollary 10(a) & 10(b) (lines 519--532):
  `Papers.«arxiv-2509.22618».carlitzBinaryCount_eq_sum_one_sub_padicValNat`,
  `Papers.«arxiv-2509.22618».sum_carlitzBinaryCount_mul_one_sub_popcount`.

## Formalization Notes

In Section 2.4, Eq. (31) (line 373 of `manuscript-new.tex`), the classical divisor-sum
recurrence for $p(n)$ is printed with swapped arguments as
$n p(n) = \sum_{k=0}^{n-1} \sigma(k) p(n - k)$, which fails already at $n = 2$
(`Papers.«arxiv-2509.22618».eq_sigma_counterexample`) and fails for some $n \ge 1$ (specifically
across $n = 2, 3$) for any real value assigned to $\sigma(0)$
(`Papers.«arxiv-2509.22618».eq_sigma_counterexample_forall`). The corrected recurrence is
$n p(n) = \sum_{k=0}^{n-1} \sigma(n - k) p(k)$
(`Papers.«arxiv-2509.22618».mul_card_partition_eq_sum_sigma`).
-/

@[expose] public section

namespace Papers.arxiv_2509_22618

open Nat.Partition Composition
open scoped BigOperators PowerSeries Finset

/-! ### Private coefficient-extraction helpers -/

private lemma coeff_mul_eq_sum_range_succ (f g : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma coeff_mul_eq_sum_range_of_coeff_zero_right {f g : ℤ⟦X⟧}
    (hg0 : PowerSeries.coeff 0 g = 0) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range n, PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [coeff_mul_eq_sum_range_succ, Finset.sum_range_succ, Nat.sub_self, hg0, mul_zero, add_zero]

private lemma range_succ_eq_insert_zero_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma coeff_mul_eq_sum_Icc_of_coeff_zero_left {f g : ℤ⟦X⟧}
    (hf0 : PowerSeries.coeff 0 f = 0) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.Icc 1 n, PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [coeff_mul_eq_sum_range_succ, range_succ_eq_insert_zero_Icc, Finset.sum_insert (by simp),
    hf0, zero_mul, zero_add]

private lemma coeff_mul_eq_sum_Icc_pred_of_coeff_zero_both {f g : ℤ⟦X⟧}
    (hf0 : PowerSeries.coeff 0 f = 0) (hg0 : PowerSeries.coeff 0 g = 0) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.Icc 1 (n - 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [coeff_mul_eq_sum_Icc_of_coeff_zero_left hf0]
  cases n with
  | zero => simp
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, hg0, mul_zero, zero_add, Nat.add_sub_cancel]

private lemma coeff_X_mul_derivative (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) =
      (n : ℤ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma coeff_altPowSeries_mul {s : ℕ} (hs0 : 0 < s) (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (altPowSeries s * f) =
      ∑ j ∈ Finset.range (n / s + 1), (-1 : ℤ) ^ j * PowerSeries.coeff (n - j * s) f := by
  rw [coeff_mul_eq_sum_range_succ]
  have hterm :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (altPowSeries s) * PowerSeries.coeff (n - k) f =
        ∑ k ∈ (Finset.range (n + 1)).filter (s ∣ ·),
          (-1 : ℤ) ^ (k / s) * PowerSeries.coeff (n - k) f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_altPowSeries, ite_eq_right hs0.ne']
    split_ifs <;> simp
  rw [hterm]
  symm
  refine Finset.sum_bij (fun j _ ↦ j * s) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
    (fun k hk ↦ ?_) (fun j _ ↦ ?_)
  · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hs0] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_left s j⟩
  · exact Nat.eq_of_mul_eq_mul_right hs0 hEq
  · rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k / s, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Nat.div_mul_cancel hk.2⟩
  · rw [Nat.mul_div_cancel j hs0]

private lemma coeff_X_pow_mul_altPowSeries_mul {s : ℕ} (hs0 : 0 < s) (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ s * altPowSeries s * f) =
      ∑ j ∈ Finset.Icc 1 (n / s), (-1 : ℤ) ^ (j - 1) * PowerSeries.coeff (n - j * s) f := by
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  by_cases hsn : s ≤ n
  · rw [ite_eq_left hsn, coeff_altPowSeries_mul hs0 f (n - s)]
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
      (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc, Nat.div_eq_sub_div hs0 hsn]
      omega
    · omega
    · rw [Finset.mem_Icc, Nat.div_eq_sub_div hs0 hsn] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · rw [Nat.add_sub_cancel, Nat.sub_sub, add_mul, one_mul, add_comm s]
  · rw [ite_eq_right hsn, Nat.div_eq_of_lt (Nat.lt_of_not_ge hsn)]
    simp

private lemma Ioi_zero_sdiff_eq_compl_sdiff_zero (A : Set ℕ) : Set.Ioi 0 \ A = Aᶜ \ {0} := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx0, hxA⟩ ↦ ⟨hxA, by omega⟩, fun ⟨hxA, hx0⟩ ↦ ⟨by omega, hxA⟩⟩

/-- Complementing inside positive integers agrees with full complement on `evenDistinctCount`. -/
@[simp, grind =]
theorem evenDistinctCount_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    evenDistinctCount (Set.Ioi 0 \ A) n = evenDistinctCount Aᶜ n := by
  rw [Ioi_zero_sdiff_eq_compl_sdiff_zero, evenDistinctCount_diff_zero]

/-- Complementing inside positive integers agrees with full complement on `oddDistinctCount`. -/
@[simp, grind =]
theorem oddDistinctCount_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    oddDistinctCount (Set.Ioi 0 \ A) n = oddDistinctCount Aᶜ n := by
  rw [Ioi_zero_sdiff_eq_compl_sdiff_zero, oddDistinctCount_diff_zero]

/-- Complementing inside positive integers agrees with full complement on `evenRestrictedCount`. -/
@[simp, grind =]
theorem evenRestrictedCount_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    evenRestrictedCount (Set.Ioi 0 \ A) n = evenRestrictedCount Aᶜ n := by
  rw [Ioi_zero_sdiff_eq_compl_sdiff_zero, evenRestrictedCount_diff_zero]

/-- Complementing inside positive integers agrees with full complement on `oddRestrictedCount`. -/
@[simp, grind =]
theorem oddRestrictedCount_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    oddRestrictedCount (Set.Ioi 0 \ A) n = oddRestrictedCount Aᶜ n := by
  rw [Ioi_zero_sdiff_eq_compl_sdiff_zero, oddRestrictedCount_diff_zero]

/-! ### Subsection 2.1: Direct Applications -/

/-- Convolution identity expressing the total number of parts in `A`-restricted partitions of `n`
in terms of `restrictedCount A` and `tauOn A`. -/
theorem numParts_eq_sum_restrictedCount_tau (A : Set ℕ) (n : ℕ) :
    numParts A n = ∑ k ∈ Finset.range n, restrictedCount A k * tauOn A (n - k) := by
  have hc := congrArg (PowerSeries.coeff n) (numPartsSeries_eq_restrictedSeries_mul_tauSeries A)
  rw [coeff_numPartsSeries, coeff_mul_eq_sum_range_of_coeff_zero_right (by simp)] at hc
  simp only [coeff_restrictedSeries, coeff_tauSeries] at hc
  exact_mod_cast hc

/-- Convolution identity expressing the total number of parts in `A`-restricted distinct partitions
of `n` in terms of `distinctCount A` and `tauSignedOn A`. -/
theorem numPartsDistinct_eq_sum_distinctCount_tauSigned (A : Set ℕ) (n : ℕ) :
    (numPartsDistinct A n : ℤ) =
      ∑ k ∈ Finset.range n, (distinctCount A k : ℤ) * tauSignedOn A (n - k) := by
  have hc := congrArg (PowerSeries.coeff n)
    (numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries A)
  rw [coeff_numPartsDistinctSeries, coeff_mul_eq_sum_range_of_coeff_zero_right (by simp)] at hc
  simpa only [coeff_distinctSeries, coeff_tauSignedSeries] using hc

/-- Unrestricted partition convolution identity:
$N^p(n) = \sum_{k=0}^{n-1} p(k)\,\tau(n - k)$. -/
theorem numParts_univ_eq_sum_card_partition_tau (n : ℕ) :
    numParts Set.univ n =
      ∑ k ∈ Finset.range n,
        Fintype.card (Nat.Partition k) * ArithmeticFunction.sigma 0 (n - k) := by
  simpa using numParts_eq_sum_restrictedCount_tau Set.univ n

/-- Positive-integer partition convolution identity:
$N_{\mathbb{N}_+}^p(n) = \sum_{k=0}^{n-1} p(k)\,\tau(n - k)$. -/
theorem numParts_Ioi_zero_eq_sum_card_partition_tau (n : ℕ) :
    numParts (Set.Ioi 0) n =
      ∑ k ∈ Finset.range n,
        Fintype.card (Nat.Partition k) * ArithmeticFunction.sigma 0 (n - k) := by
  simpa [restrictedCount_Ioi_zero] using numParts_eq_sum_restrictedCount_tau (Set.Ioi 0) n

/-- Unrestricted distinct-partition convolution identity:
$N^q(n) = \sum_{k=0}^{n-1} q(k)\,\tau^s(n - k)$. -/
theorem numPartsDistinct_univ_eq_sum_card_distincts_tauSigned (n : ℕ) :
    (numPartsDistinct Set.univ n : ℤ) =
      ∑ k ∈ Finset.range n, (#(Nat.Partition.distincts k) : ℤ) * tauSignedOn Set.univ (n - k) := by
  simpa using numPartsDistinct_eq_sum_distinctCount_tauSigned Set.univ n

/-- Positive-integer distinct-partition convolution identity:
$N_{\mathbb{N}_+}^q(n) = \sum_{k=0}^{n-1} q(k)\,\tau_{\mathbb{N}_+}^s(n - k)$. -/
theorem numPartsDistinct_Ioi_zero_eq_sum_card_distincts_tauSigned (n : ℕ) :
    (numPartsDistinct (Set.Ioi 0) n : ℤ) =
      ∑ k ∈ Finset.range n,
        (#(Nat.Partition.distincts k) : ℤ) * tauSignedOn (Set.Ioi 0) (n - k) := by
  simpa using numPartsDistinct_eq_sum_distinctCount_tauSigned (Set.Ioi 0) n

/-- Prime-part convolution identity expressing `numParts primePartSet n` via the number of
distinct prime divisors `ArithmeticFunction.cardDistinctFactors`. -/
theorem numParts_primePartSet_eq_sum_cardDistinctFactors (n : ℕ) :
    numParts primePartSet n =
      ∑ k ∈ Finset.range n,
        restrictedCount primePartSet k * ArithmeticFunction.cardDistinctFactors (n - k) := by
  simpa [tauOn_primePartSet] using numParts_eq_sum_restrictedCount_tau primePartSet n

/-- Prime-power convolution identity expressing `numParts (primePowPartSet p) n` via the
`p`-adic valuation `padicValNat p`. -/
theorem numParts_primePowPartSet_eq_sum_padicValNat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    numParts (primePowPartSet p) n =
      ∑ k ∈ Finset.range n,
        restrictedCount (primePowPartSet p) k * (padicValNat p (n - k) + 1) := by
  rw [numParts_eq_sum_restrictedCount_tau]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [tauOn_primePowPartSet hp (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]

private lemma popcount_eq_sum_range_one_sub_padicValNat (m : ℕ) :
    (m.popcount : ℤ) = ∑ j ∈ Finset.range m, (1 - (padicValNat 2 (j + 1) : ℤ)) := by
  have h := numPartsDistinct_eq_sum_distinctCount_tauSigned binaryPartSet m
  rw [numPartsDistinct_binaryPartSet] at h
  rw [h]
  have hrew :
      ∑ k ∈ Finset.range m,
          (distinctCount binaryPartSet k : ℤ) * tauSignedOn binaryPartSet (m - k) =
        ∑ k ∈ Finset.range m, (1 - (padicValNat 2 (m - k) : ℤ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [distinctCount_binaryPartSet, Nat.cast_one, one_mul,
      tauSignedOn_binaryPartSet (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
  rw [hrew]
  refine Finset.sum_bij (fun k _ ↦ m - 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hk ⊢; omega
  · rw [Finset.mem_range] at hk₁ hk₂; omega
  · rw [Finset.mem_range] at hj
    exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hk
    rw [show m - 1 - k + 1 = m - k by omega]

/-- Recurrence relation for the binary Hamming weight function:
$h(n) = h(n - 1) + 1 - \vartheta_2(n)$ for all $n \ge 1$. -/
theorem popcount_eq_pred_add_one_sub_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    (n.popcount : ℤ) = ((n - 1).popcount : ℤ) + 1 - (padicValNat 2 n : ℤ) := by
  have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  conv_lhs => rw [hsplit]
  rw [popcount_eq_sum_range_one_sub_padicValNat, Finset.sum_range_succ,
    ← popcount_eq_sum_range_one_sub_padicValNat, ← hsplit]
  ring

/-- Natural-number form of the binary Hamming weight recurrence:
`n.popcount + padicValNat 2 n = (n - 1).popcount + 1` for all `1 ≤ n`. -/
theorem popcount_add_padicValNat_eq_pred_add_one {n : ℕ} (hn : 1 ≤ n) :
    n.popcount + padicValNat 2 n = (n - 1).popcount + 1 := by
  have h := popcount_eq_pred_add_one_sub_padicValNat hn
  omega

/-- Legendre's `2`-adic factorial identity: `n.popcount + padicValNat 2 n.factorial = n`. -/
theorem popcount_add_padicValNat_factorial (n : ℕ) :
    n.popcount + padicValNat 2 n.factorial = n := by
  rw [Nat.padicValNat_def, add_comm]
  exact Nat.multiplicity_two_factorial_add_popcount n

/-- Expression of the binary Hamming weight as a `2`-adic rational valuation:
$h(n) = \vartheta_2(2^n / n!)$. -/
theorem popcount_eq_padicValRat_two_pow_div_factorial (n : ℕ) :
    (n.popcount : ℤ) = padicValRat 2 ((2 : ℚ) ^ n / (n.factorial : ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2pow : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [padicValRat.div h2pow hfac, padicValRat.pow, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.self (by norm_num), mul_one, padicValRat.of_nat, ← Nat.padicValNat_def]
  have hleg := popcount_add_padicValNat_factorial n
  omega

/-! ### Subsection 2.2: Inversion -/

/-- Inversion identity for `numParts A`:
$\sum_{k=1}^{n} N_A^p(k)\,(q_A^e(n - k) - q_A^o(n - k)) = \tau_A(n)$. -/
theorem sum_numParts_mul_signedDistinctCount (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (numParts A k : ℤ) *
        ((evenDistinctCount A (n - k) : ℤ) - (oddDistinctCount A (n - k) : ℤ)) =
      (tauOn A n : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) (numPartsSeries_mul_signedDistinctSeries A)
  rw [coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp)] at hc
  simpa only [coeff_numPartsSeries, coeff_signedDistinctSeries, coeff_tauSeries] using hc

/-- Inversion identity for `numPartsDistinct A`:
$\sum_{k=1}^{n} N_A^q(k)\,(p_A^e(n - k) - p_A^o(n - k)) = \tau_A^s(n)$. -/
theorem sum_numPartsDistinct_mul_signedRestrictedCount (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (numPartsDistinct A k : ℤ) *
        ((evenRestrictedCount A (n - k) : ℤ) - (oddRestrictedCount A (n - k) : ℤ)) =
      tauSignedOn A n := by
  have hc := congrArg (PowerSeries.coeff n)
    (numPartsDistinctSeries_mul_signedRestrictedSeries A)
  rw [coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp)] at hc
  simpa only [coeff_numPartsDistinctSeries, coeff_signedRestrictedSeries,
    coeff_tauSignedSeries] using hc

/-- Euler-type pentagonal recurrence for unrestricted `numParts`:
$\sum_{k=1}^{n} N^p(k)\,\omega(n - k) = \tau(n)$. -/
theorem sum_numParts_univ_mul_pentagonalCoeff (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (numParts Set.univ k : ℤ) * pentagonalCoeff (n - k) =
      (ArithmeticFunction.sigma 0 n : ℤ) := by
  simpa [evenDistinctCount_sub_oddDistinctCount_univ] using
    sum_numParts_mul_signedDistinctCount Set.univ n

/-- Euler-type pentagonal recurrence for `numParts (Set.Ioi 0)`:
$\sum_{k=1}^{n} N_{\mathbb{N}_+}^p(k)\,\omega(n - k) = \tau(n)$. -/
theorem sum_numParts_Ioi_zero_mul_pentagonalCoeff (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (numParts (Set.Ioi 0) k : ℤ) * pentagonalCoeff (n - k) =
      (ArithmeticFunction.sigma 0 n : ℤ) := by
  simpa using sum_numParts_univ_mul_pentagonalCoeff n

/-- Odd-distinct inversion identity for unrestricted `numPartsDistinct`:
$\sum_{k=1}^{n} (-1)^{n-k} N^q(k)\,o(n - k) = \tau^s(n)$. -/
theorem sum_alternating_numPartsDistinct_univ_mul_oddDistincts (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (n - k) * (numPartsDistinct Set.univ k : ℤ) *
        (#(Nat.Partition.oddDistincts (n - k)) : ℤ) =
      tauSignedOn Set.univ n := by
  have h := sum_numPartsDistinct_mul_signedRestrictedCount Set.univ n
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evenRestrictedCount_sub_oddRestrictedCount_univ]
  ring

/-- Odd-distinct inversion identity for `numPartsDistinct (Set.Ioi 0)`:
$\sum_{k=1}^{n} (-1)^{n-k} N_{\mathbb{N}_+}^q(k)\,o(n - k) = \tau_{\mathbb{N}_+}^s(n)$. -/
theorem sum_alternating_numPartsDistinct_Ioi_zero_mul_oddDistincts (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (n - k) * (numPartsDistinct (Set.Ioi 0) k : ℤ) *
        (#(Nat.Partition.oddDistincts (n - k)) : ℤ) =
      tauSignedOn (Set.Ioi 0) n := by
  simpa using sum_alternating_numPartsDistinct_univ_mul_oddDistincts n

/-- Inversion identity for prime partitions recovering
`ArithmeticFunction.cardDistinctFactors n`. -/
theorem sum_numParts_primePartSet_mul_signedDistinctCount (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (numParts primePartSet k : ℤ) *
        ((evenDistinctCount primePartSet (n - k) : ℤ) -
          (oddDistinctCount primePartSet (n - k) : ℤ)) =
      (ArithmeticFunction.cardDistinctFactors n : ℤ) := by
  simpa [tauOn_primePartSet] using sum_numParts_mul_signedDistinctCount primePartSet n

/-- Inversion identity for `p`-power partitions recovering `padicValNat p n + 1` for prime `p`
and `1 ≤ n`. -/
theorem sum_numParts_primePowPartSet_mul_signedDistinctCount {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
      (numParts (primePowPartSet p) k : ℤ) *
        ((evenDistinctCount (primePowPartSet p) (n - k) : ℤ) -
          (oddDistinctCount (primePowPartSet p) (n - k) : ℤ)) =
      (padicValNat p n : ℤ) + 1 := by
  simpa [tauOn_primePowPartSet hp hn] using
    sum_numParts_mul_signedDistinctCount (primePowPartSet p) n

/-- Inversion identity relating binary-partition part counts, Thue--Morse signs
`(-1) ^ (n - k).popcount`, and the `2`-adic valuation `padicValNat 2 n + 1` for `1 ≤ n`. -/
theorem sum_numParts_binaryPartSet_mul_negOnePow_popcount {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (numParts binaryPartSet k : ℤ) * (-1 : ℤ) ^ (n - k).popcount =
      (padicValNat 2 n : ℤ) + 1 := by
  simpa [← binaryPartSet_eq_primePowPartSet_two,
    evenDistinctCount_sub_oddDistinctCount_binaryPartSet] using
    sum_numParts_primePowPartSet_mul_signedDistinctCount Nat.prime_two hn

/-! ### Subsection 2.3: Product with $\prod (1 - x^n)$ and $\prod (1 + x^n)^{-1}$ -/

/-- Euler-type pentagonal recurrence for `numParts A` with complementary signed distinct
partition counts:
$\sum_{k=1}^{n} N_A^p(k)\,\omega(n - k) =
\sum_{k=1}^{n} \tau_A(k)\,(q_{A^c}^e(n - k) - q_{A^c}^o(n - k))$. -/
theorem sum_numParts_mul_pentagonalCoeff (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (numParts A k : ℤ) * pentagonalCoeff (n - k) =
      ∑ k ∈ Finset.Icc 1 n,
        (tauOn A k : ℤ) *
          ((evenDistinctCount Aᶜ (n - k) : ℤ) - (oddDistinctCount Aᶜ (n - k) : ℤ)) := by
  have hc := congrArg (PowerSeries.coeff n) (numPartsSeries_mul_pentagonalSeries A)
  rw [coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp),
    coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp)] at hc
  simpa only [coeff_numPartsSeries, coeff_tauSeries, coeff_signedDistinctSeries,
    ← pentagonalCoeff_def] using hc

/-- Euler-type pentagonal recurrence for `numParts A` with complementary signed distinct
partition counts on $\mathbb{N}_+ \setminus A$:
$\sum_{k=1}^{n} N_A^p(k)\,\omega(n - k) =
\sum_{k=1}^{n} \tau_A(k)\,(q_{\mathbb{N}_+ \setminus A}^e(n - k) -
q_{\mathbb{N}_+ \setminus A}^o(n - k))$. -/
theorem sum_numParts_mul_pentagonalCoeff_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (numParts A k : ℤ) * pentagonalCoeff (n - k) =
      ∑ k ∈ Finset.Icc 1 n,
        (tauOn A k : ℤ) *
          ((evenDistinctCount (Set.Ioi 0 \ A) (n - k) : ℤ) -
            (oddDistinctCount (Set.Ioi 0 \ A) (n - k) : ℤ)) := by
  simpa using sum_numParts_mul_pentagonalCoeff A n

/-- Odd-distinct product recurrence for `numPartsDistinct A` with complementary signed restricted
partition counts:
$\sum_{k=1}^{n} (-1)^{n-k} N_A^q(k)\,o(n - k) =
\sum_{k=1}^{n} \tau_A^s(k)\,(p_{A^c}^e(n - k) - p_{A^c}^o(n - k))$. -/
theorem sum_alternating_numPartsDistinct_mul_oddDistincts (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (n - k) * (numPartsDistinct A k : ℤ) *
        (#(Nat.Partition.oddDistincts (n - k)) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        tauSignedOn A k *
          ((evenRestrictedCount Aᶜ (n - k) : ℤ) - (oddRestrictedCount Aᶜ (n - k) : ℤ)) := by
  have hc := congrArg (PowerSeries.coeff n)
    (numPartsDistinctSeries_mul_signedRestrictedSeries_univ A)
  rw [coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp),
    coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp)] at hc
  simp only [coeff_numPartsDistinctSeries, coeff_signedRestrictedSeries,
    coeff_tauSignedSeries] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [evenRestrictedCount_sub_oddRestrictedCount_univ]
  ring

/-- Odd-distinct product recurrence for `numPartsDistinct A` with complementary signed restricted
partition counts on $\mathbb{N}_+ \setminus A$:
$\sum_{k=1}^{n} (-1)^{n-k} N_A^q(k)\,o(n - k) =
\sum_{k=1}^{n} \tau_A^s(k)\,(p_{\mathbb{N}_+ \setminus A}^e(n - k) -
p_{\mathbb{N}_+ \setminus A}^o(n - k))$. -/
theorem sum_alternating_numPartsDistinct_mul_oddDistincts_Ioi_zero_sdiff (A : Set ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (n - k) * (numPartsDistinct A k : ℤ) *
        (#(Nat.Partition.oddDistincts (n - k)) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n,
        tauSignedOn A k *
          ((evenRestrictedCount (Set.Ioi 0 \ A) (n - k) : ℤ) -
            (oddRestrictedCount (Set.Ioi 0 \ A) (n - k) : ℤ)) := by
  simpa using sum_alternating_numPartsDistinct_mul_oddDistincts A n

/-! ### Subsection 2.4: Logarithmic Differentiation -/

/-- Classical divisor-sum recurrence for unrestricted partitions:
$n\,p(n) = \sum_{k=0}^{n-1} \sigma(n - k)\,p(k)$. -/
theorem mul_card_partition_eq_sum_sigma (n : ℕ) :
    n * Fintype.card (Nat.Partition n) =
      ∑ k ∈ Finset.range n,
        ArithmeticFunction.sigma 1 (n - k) * Fintype.card (Nat.Partition k) := by
  have hc := congrArg (PowerSeries.coeff n) (X_mul_derivative_restrictedSeries Set.univ)
  rw [coeff_X_mul_derivative, coeff_restrictedSeries,
    coeff_mul_eq_sum_range_of_coeff_zero_right (by simp)] at hc
  simp only [coeff_restrictedSeries, coeff_sigmaSeries, restrictedCount_univ, sigmaOn_univ] at hc
  have hc' :
      ((n * Fintype.card (Nat.Partition n) : ℕ) : ℤ) =
        ((∑ k ∈ Finset.range n,
          ArithmeticFunction.sigma 1 (n - k) * Fintype.card (Nat.Partition k) : ℕ) : ℤ) := by
    push_cast
    rw [hc]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  exact_mod_cast hc'

/-- Equivalent `Icc 1 n` form of the classical partition divisor-sum recurrence:
$n\,p(n) = \sum_{k=1}^{n} \sigma(k)\,p(n - k)$. -/
theorem mul_card_partition_eq_sum_Icc_sigma (n : ℕ) :
    n * Fintype.card (Nat.Partition n) =
      ∑ k ∈ Finset.Icc 1 n,
        ArithmeticFunction.sigma 1 k * Fintype.card (Nat.Partition (n - k)) := by
  rw [mul_card_partition_eq_sum_sigma]
  refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_range] at hk₁ hk₂; omega
  · rw [Finset.mem_Icc] at hm; exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hk; rw [show n - (n - k) = k by omega]

/-- Counterexample refuting the subscript-swapped relation
$n p(n) = \sum_{k=0}^{n-1} \sigma(k) p(n - k)$ at $n = 2$. -/
theorem eq_sigma_counterexample :
    2 * Fintype.card (Nat.Partition 2) ≠
      ∑ k ∈ Finset.range 2,
        ArithmeticFunction.sigma 1 k * Fintype.card (Nat.Partition (2 - k)) := by
  have hp0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have hsig0 : ArithmeticFunction.sigma 1 0 = 0 := by simp
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by simp
  have hsig2 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hd]; norm_num
  have hp1 : Fintype.card (Nat.Partition 1) = 1 := by
    have h := mul_card_partition_eq_sum_sigma 1
    rw [Finset.sum_range_one, one_mul, hsig1, hp0, mul_one] at h
    exact h
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := mul_card_partition_eq_sum_sigma 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsig2, hsig1, hp0, hp1] at h
    omega
  rw [Finset.sum_range_succ, Finset.sum_range_one, hp2, hp1, hsig0, hsig1]
  decide

/-- Regardless of what real value `σ₀` is assigned to $\sigma(0)$, the printed subscript-swapped
relation $n p(n) = \sum_{k=0}^{n-1} \sigma(k) p(n - k)$ cannot hold for all $1 \le n$
(specifically, its $n = 2$ and $n = 3$ instances are inconsistent). -/
theorem eq_sigma_counterexample_forall :
    ∀ σ₀ : ℝ,
      ¬ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * (Fintype.card (Nat.Partition n) : ℝ) =
          ∑ k ∈ Finset.range n,
            (if k = 0 then σ₀ else (ArithmeticFunction.sigma 1 k : ℝ)) *
              (Fintype.card (Nat.Partition (n - k)) : ℝ) := by
  have hp0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by simp
  have hsig2 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hd]; norm_num
  have hsig3 : ArithmeticFunction.sigma 1 3 = 4 := by
    rw [ArithmeticFunction.sigma_one_apply]
    have hd : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hd]; norm_num
  have hp1 : Fintype.card (Nat.Partition 1) = 1 := by
    have h := mul_card_partition_eq_sum_sigma 1
    rw [Finset.sum_range_one, one_mul, hsig1, hp0, mul_one] at h; exact h
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := mul_card_partition_eq_sum_sigma 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, hsig2, hsig1, hp0, hp1] at h; omega
  have hp3 : Fintype.card (Nat.Partition 3) = 3 := by
    have h := mul_card_partition_eq_sum_sigma 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hsig3, hsig2, hsig1, hp0, hp1, hp2] at h; omega
  intro σ₀ h
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one, hp2, hp1, hsig1] at h2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hp3, hp2, hp1, hsig1, hsig2] at h3
  norm_num at h2 h3
  linarith

/-- Logarithmic-differentiation recurrence for `numParts A`:
$n\,N_A^p(n) = \sum_{k=1}^{n-1} N_A^p(k)\,\sigma_A(n - k) +
\sum_{t=1}^{n} t\,\tau_A(t)\,p_A(n - t)$. -/
theorem mul_numParts_eq_sum (A : Set ℕ) (n : ℕ) :
    n * numParts A n =
      (∑ k ∈ Finset.Icc 1 (n - 1), numParts A k * sigmaOn A (n - k)) +
        ∑ t ∈ Finset.Icc 1 n, t * tauOn A t * restrictedCount A (n - t) := by
  have hc := congrArg (PowerSeries.coeff n) (X_mul_derivative_numPartsSeries A)
  rw [map_add, coeff_X_mul_derivative, coeff_numPartsSeries,
    coeff_mul_eq_sum_Icc_pred_of_coeff_zero_both (by simp) (by simp),
    coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp [coeff_X_mul_derivative])] at hc
  simp only [coeff_numPartsSeries, coeff_sigmaSeries, coeff_X_mul_derivative, coeff_tauSeries,
    coeff_restrictedSeries] at hc
  exact_mod_cast hc

/-- Logarithmic-differentiation recurrence for `numPartsDistinct A`:
$n\,N_A^q(n) = \sum_{k=1}^{n-1} N_A^q(k)\,\sigma_A^s(n - k) +
\sum_{t=1}^{n} t\,\tau_A^s(t)\,q_A(n - t)$. -/
theorem mul_numPartsDistinct_eq_sum (A : Set ℕ) (n : ℕ) :
    (n : ℤ) * (numPartsDistinct A n : ℤ) =
      (∑ k ∈ Finset.Icc 1 (n - 1), (numPartsDistinct A k : ℤ) * sigmaSignedOn A (n - k)) +
        ∑ t ∈ Finset.Icc 1 n, (t : ℤ) * tauSignedOn A t * (distinctCount A (n - t) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) (X_mul_derivative_numPartsDistinctSeries A)
  rw [map_add, coeff_X_mul_derivative, coeff_numPartsDistinctSeries,
    coeff_mul_eq_sum_Icc_pred_of_coeff_zero_both (by simp) (by simp),
    coeff_mul_eq_sum_Icc_of_coeff_zero_left (by simp [coeff_X_mul_derivative])] at hc
  simpa only [coeff_numPartsDistinctSeries, coeff_sigmaSignedSeries, coeff_X_mul_derivative,
    coeff_tauSignedSeries, coeff_distinctSeries] using hc

/-- Logarithmic-differentiation recurrence for unrestricted `numParts`. -/
theorem mul_numParts_univ_eq_sum (n : ℕ) :
    n * numParts Set.univ n =
      (∑ k ∈ Finset.Icc 1 (n - 1), numParts Set.univ k * ArithmeticFunction.sigma 1 (n - k)) +
        ∑ t ∈ Finset.Icc 1 n,
          t * ArithmeticFunction.sigma 0 t * Fintype.card (Nat.Partition (n - t)) := by
  simpa [restrictedCount_univ] using mul_numParts_eq_sum Set.univ n

/-- Logarithmic-differentiation recurrence for `numParts (Set.Ioi 0)`. -/
theorem mul_numParts_Ioi_zero_eq_sum (n : ℕ) :
    n * numParts (Set.Ioi 0) n =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        numParts (Set.Ioi 0) k * ArithmeticFunction.sigma 1 (n - k)) +
        ∑ t ∈ Finset.Icc 1 n,
          t * ArithmeticFunction.sigma 0 t * Fintype.card (Nat.Partition (n - t)) := by
  simpa using mul_numParts_univ_eq_sum n

/-- Logarithmic-differentiation recurrence for unrestricted `numPartsDistinct`. -/
theorem mul_numPartsDistinct_univ_eq_sum (n : ℕ) :
    (n : ℤ) * (numPartsDistinct Set.univ n : ℤ) =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (numPartsDistinct Set.univ k : ℤ) * sigmaSignedOn Set.univ (n - k)) +
        ∑ t ∈ Finset.Icc 1 n,
          (t : ℤ) * tauSignedOn Set.univ t * (#(Nat.Partition.distincts (n - t)) : ℤ) := by
  simpa using mul_numPartsDistinct_eq_sum Set.univ n

/-- Logarithmic-differentiation recurrence for `numPartsDistinct (Set.Ioi 0)`. -/
theorem mul_numPartsDistinct_Ioi_zero_eq_sum (n : ℕ) :
    (n : ℤ) * (numPartsDistinct (Set.Ioi 0) n : ℤ) =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (numPartsDistinct (Set.Ioi 0) k : ℤ) * sigmaSignedOn (Set.Ioi 0) (n - k)) +
        ∑ t ∈ Finset.Icc 1 n,
          (t : ℤ) * tauSignedOn (Set.Ioi 0) t * (#(Nat.Partition.distincts (n - t)) : ℤ) := by
  simpa using mul_numPartsDistinct_univ_eq_sum n

/-- Logarithmic-differentiation recurrence for binary partitions `numParts binaryPartSet`. -/
theorem mul_numParts_binaryPartSet_eq_sum (n : ℕ) :
    n * numParts binaryPartSet n =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        numParts binaryPartSet k * (2 ^ (padicValNat 2 (n - k) + 1) - 1)) +
        ∑ t ∈ Finset.Icc 1 n,
          t * (padicValNat 2 t + 1) * restrictedCount binaryPartSet (n - t) := by
  rw [mul_numParts_eq_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : 0 < n - k := by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      omega
    rw [sigmaOn_binaryPartSet hkn]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : 0 < t := (Finset.mem_Icc.mp ht).1
    rw [binaryPartSet_eq_primePowPartSet_two, tauOn_primePowPartSet Nat.prime_two ht0,
      ← binaryPartSet_eq_primePowPartSet_two]

/-! ### Subsection 2.5: Recurrence Identities over `A` -/

/-- Natural-number recurrence over `A`: for `s ∈ A` with `0 < s` and `s ≤ n`,
$N_A^p(n) = N_A^p(n - s) + p_A(n - s) + N_{A \setminus \{s\}}^p(n)$. -/
theorem numParts_eq_add_restrictedCount_add_sdiff {A : Set ℕ} {s n : ℕ}
    (hs : s ∈ A) (hs0 : 0 < s) (hsn : s ≤ n) :
    numParts A n = numParts A (n - s) + restrictedCount A (n - s) + numParts (A \ {s}) n := by
  have hc := congrArg (PowerSeries.coeff n) (numPartsSeries_mul_one_sub_X_pow hs hs0)
  rw [mul_sub, mul_one, mul_comm (numPartsSeries A) (PowerSeries.X ^ s), map_sub, map_add,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left hsn, ite_eq_left hsn]
    at hc
  simp only [coeff_numPartsSeries, coeff_restrictedSeries] at hc
  omega

/-- Integer difference recurrence over `A`: for `s ∈ A` with `0 < s` and `s ≤ n`,
$N_A^p(n) - N_A^p(n - s) = p_A(n - s) + N_{A \setminus \{s\}}^p(n)$. -/
theorem numParts_sub_numParts_sub_eq {A : Set ℕ} {s n : ℕ}
    (hs : s ∈ A) (hs0 : 0 < s) (hsn : s ≤ n) :
    (numParts A n : ℤ) - (numParts A (n - s) : ℤ) =
      (restrictedCount A (n - s) : ℤ) + (numParts (A \ {s}) n : ℤ) := by
  have h := numParts_eq_add_restrictedCount_add_sdiff hs hs0 hsn
  omega

/-- Deleting an allowed part `s > n` leaves `numParts A n` unchanged. -/
theorem numParts_eq_sdiff_of_lt {A : Set ℕ} {s n : ℕ}
    (hs : s ∈ A) (hs0 : 0 < s) (hns : n < s) :
    numParts A n = numParts (A \ {s}) n := by
  have hc := congrArg (PowerSeries.coeff n) (numPartsSeries_mul_one_sub_X_pow hs hs0)
  have hnot : ¬ s ≤ n := Nat.not_le_of_gt hns
  rw [mul_sub, mul_one, mul_comm (numPartsSeries A) (PowerSeries.X ^ s), map_sub, map_add,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right hnot,
    ite_eq_right hnot] at hc
  simp only [coeff_numPartsSeries, sub_zero, zero_add] at hc
  exact_mod_cast hc

/-- Alternating recurrence over `A` for `numPartsDistinct`: for `s ∈ A` with `0 < s`,
$\sum_{j=0}^{\lfloor n/s \rfloor} (-1)^j N_A^q(n - js) =
N_{A \setminus \{s\}}^q(n) + \sum_{j=1}^{\lfloor n/s \rfloor} (-1)^{j-1}
q_{A \setminus \{s\}}(n - js)$. -/
theorem sum_alternating_numPartsDistinct_sub_mul {A : Set ℕ} {s : ℕ}
    (hs : s ∈ A) (hs0 : 0 < s) (n : ℕ) :
    (∑ j ∈ Finset.range (n / s + 1),
      (-1 : ℤ) ^ j * (numPartsDistinct A (n - j * s) : ℤ)) =
      (numPartsDistinct (A \ {s}) n : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n / s),
          (-1 : ℤ) ^ (j - 1) * (distinctCount (A \ {s}) (n - j * s) : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n) (altPowSeries_mul_numPartsDistinctSeries hs hs0)
  rw [map_add, coeff_altPowSeries_mul hs0, coeff_X_pow_mul_altPowSeries_mul hs0] at hc
  simpa only [coeff_numPartsDistinctSeries, coeff_distinctSeries] using hc

/-! ### Non-vacuity evaluations on concrete sets -/

private lemma restrictedCount_pair_two_three_rec (n : ℕ) (h3 : 3 ≤ n) :
    restrictedCount ({2, 3} : Set ℕ) n =
      restrictedCount ({2, 3} : Set ℕ) (n - 3) + restrictedCount ({2} : Set ℕ) n := by
  have hmem : (3 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp
  have hsdiff : ({2, 3} : Set ℕ) \ {3} = {2} := by ext x; simp
  have hc := congrArg (PowerSeries.coeff n)
    (restrictedSeries_mul_one_sub_X_pow hmem (by decide : 0 < 3))
  rw [mul_sub, mul_one, mul_comm (restrictedSeries _) (PowerSeries.X ^ 3), map_sub,
    PowerSeries.coeff_X_pow_mul', ite_eq_left h3, hsdiff] at hc
  simp only [coeff_restrictedSeries] at hc
  omega

/-- Concrete non-vacuity evaluation on $A = \{2, 3\}$ at $n = 6$: $N_{\{2, 3\}}^p(6) = 5$
(from $3 + 3$ and $2 + 2 + 2$). -/
theorem numParts_pair_two_three_six : numParts ({2, 3} : Set ℕ) 6 = 5 := by
  have hmem : (3 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp
  have hsdiff : ({2, 3} : Set ℕ) \ {3} = {2} := by ext x; simp
  have hrec6 := numParts_eq_add_restrictedCount_add_sdiff hmem (by decide) (by decide : 3 ≤ 6)
  have hrec3 := numParts_eq_add_restrictedCount_add_sdiff hmem (by decide) (by decide : 3 ≤ 3)
  have hp3 := restrictedCount_pair_two_three_rec 3 (by decide)
  rw [hsdiff] at hrec6 hrec3
  have hn2_6 : numParts ({2} : Set ℕ) 6 = 3 := by
    rw [numParts_singleton (by decide)]; decide
  have hn2_3 : numParts ({2} : Set ℕ) 3 = 0 := by
    rw [numParts_singleton (by decide)]; decide
  have hp2_3 : restrictedCount ({2} : Set ℕ) 3 = 0 := by
    rw [restrictedCount_singleton (by decide)]; decide
  simp [hn2_6, hn2_3, hp2_3] at hrec6 hrec3 hp3
  omega

/-- Concrete non-vacuity evaluation on `binaryPartSet` at $n = 4$:
$N_{\mathrm{bin}}^p(4) = 10$ (from $4$, $2+2$, $2+1+1$, $1+1+1+1$). -/
theorem numParts_binaryPartSet_four : numParts binaryPartSet 4 = 10 := by
  have hv1 : padicValNat 2 1 = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv2 : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv3 : padicValNat 2 3 = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv4 : padicValNat 2 4 = 2 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hp0 : (0 : ℕ).popcount = 0 := Nat.popcount_zero
  have hp1 : (1 : ℕ).popcount = 1 := Nat.popcount_one
  have hp2 : (2 : ℕ).popcount = 1 := by simpa using Nat.popcount_two_pow 1
  have hp3 : (3 : ℕ).popcount = 2 := by simpa using Nat.popcount_two_pow_sub_one 2
  have h1 := sum_numParts_binaryPartSet_mul_negOnePow_popcount (n := 1) (by decide)
  have h2 := sum_numParts_binaryPartSet_mul_negOnePow_popcount (n := 2) (by decide)
  have h3 := sum_numParts_binaryPartSet_mul_negOnePow_popcount (n := 3) (by decide)
  have h4 := sum_numParts_binaryPartSet_mul_negOnePow_popcount (n := 4) (by decide)
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc1] at h1; rw [hIcc2] at h2; rw [hIcc3] at h3; rw [hIcc4] at h4
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.sub_self, Nat.reduceSub,
    hp0, hp1, hp2, hp3, hv1, hv2, hv3, hv4] at h1 h2 h3 h4
  omega

/-- Concrete non-vacuity evaluation on `primePartSet` at $n = 5$:
$N_{\mathbb{P}}^p(5) = 3$ (from $5$ and $3 + 2$). -/
theorem numParts_primePartSet_five : numParts primePartSet 5 = 3 := by
  have heq : ∀ n ≤ 5, restrictedFinset primePartSet n = restrictedFinset ({2, 3, 5} : Set ℕ) n := by
    intro n hn
    ext p
    simp only [mem_restrictedFinset, mem_primePartSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hp a ha ↦ ?_, fun hp a ha ↦ ?_⟩
    · have hle : a ≤ 5 := (p.le_of_mem_parts ha).trans hn
      have hpr : a.Prime := hp a ha
      interval_cases a
      · exact absurd hpr (by decide)
      · exact absurd hpr (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hpr (by decide)
      · exact Or.inr (Or.inr rfl)
    · rcases hp a ha with rfl | rfl | rfl <;> decide
  have hnp : ∀ n ≤ 5, numParts primePartSet n = numParts ({2, 3, 5} : Set ℕ) n := fun n hn ↦ by
    rw [numParts_def, numParts_def, heq n hn]
  rw [hnp 5 le_rfl]
  have hmem5 : (5 : ℕ) ∈ ({2, 3, 5} : Set ℕ) := by simp
  have hsdiff5 : ({2, 3, 5} : Set ℕ) \ {5} = {2, 3} := by ext x; simp; omega
  have hrec5 := numParts_eq_add_restrictedCount_add_sdiff hmem5 (by decide) (by decide : 5 ≤ 5)
  rw [hsdiff5] at hrec5
  have hmem3 : (3 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp
  have hsdiff3 : ({2, 3} : Set ℕ) \ {3} = {2} := by ext x; simp
  have hrec23_5 := numParts_eq_add_restrictedCount_add_sdiff hmem3 (by decide) (by decide : 3 ≤ 5)
  rw [hsdiff3] at hrec23_5
  have hrec23_2 := numParts_eq_sdiff_of_lt hmem3 (by decide) (by decide : 2 < 3)
  rw [hsdiff3] at hrec23_2
  have hp23_2 : restrictedCount ({2, 3} : Set ℕ) 2 = restrictedCount ({2} : Set ℕ) 2 := by
    have hc := congrArg (PowerSeries.coeff 2)
      (restrictedSeries_mul_one_sub_X_pow hmem3 (by decide : 0 < 3))
    rw [mul_sub, mul_one, mul_comm (restrictedSeries _) (PowerSeries.X ^ 3), map_sub,
      PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide : ¬ 3 ≤ 2), hsdiff3] at hc
    simp only [coeff_restrictedSeries, sub_zero] at hc
    exact_mod_cast hc
  have hn2_5 : numParts ({2} : Set ℕ) 5 = 0 := by rw [numParts_singleton (by decide)]; decide
  have hn2_2 : numParts ({2} : Set ℕ) 2 = 1 := by rw [numParts_singleton (by decide)]; decide
  have hp2_2 : restrictedCount ({2} : Set ℕ) 2 = 1 := by
    rw [restrictedCount_singleton (by decide)]; decide
  simp [hn2_5, hn2_2, hp2_2, hp23_2] at hrec5 hrec23_5 hrec23_2
  omega

/-! ### Subsection 2.6: Interplay with Carlitz Compositions -/

/-- Recurrence for `A`-restricted Carlitz compositions via `tauSignedOn A`:
$cl_A(n) = \sum_{k=0}^{n-1} cl_A(k)\,\tau_A^s(n - k)$ for $n \ge 1$. -/
theorem carlitzCount_eq_sum_tauSignedOn (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (carlitzCount A n : ℤ) =
      ∑ k ∈ Finset.range n, (carlitzCount A k : ℤ) * tauSignedOn A (n - k) := by
  have hc := congrArg (PowerSeries.coeff n) (carlitzSeries_mul_one_sub_tauSignedSeries A)
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega),
    coeff_carlitzSeries, coeff_mul_eq_sum_range_of_coeff_zero_right (by simp)] at hc
  simp only [coeff_carlitzSeries, coeff_tauSignedSeries] at hc
  omega

/-- Convolution interplay between Carlitz compositions, distinct partitions, and total part counts
in distinct partitions:
$\sum_{k=0}^{n} cl_A(k)\,q_A(n - k) - \sum_{t=0}^{n-1} cl_A(t)\,N_A^q(n - t) = q_A(n)$. -/
theorem sum_carlitzCount_mul_distinctCount_sub (A : Set ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (carlitzCount A k : ℤ) * (distinctCount A (n - k) : ℤ)) -
      (∑ t ∈ Finset.range n,
        (carlitzCount A t : ℤ) * (numPartsDistinct A (n - t) : ℤ)) =
      (distinctCount A n : ℤ) := by
  have hc := congrArg (PowerSeries.coeff n)
    (carlitzSeries_mul_distinctSeries_sub_numPartsDistinctSeries A)
  rw [mul_sub, map_sub, coeff_mul_eq_sum_range_succ,
    coeff_mul_eq_sum_range_of_coeff_zero_right (by simp)] at hc
  simpa only [coeff_carlitzSeries, coeff_distinctSeries, coeff_numPartsDistinctSeries] using hc

/-- Recurrence for Carlitz-binary compositions via the `2`-adic valuation:
$cl_b(n) = \sum_{k=0}^{n-1} cl_b(k)\,(1 - \vartheta_2(n - k))$ for $n \ge 1$. -/
theorem carlitzBinaryCount_eq_sum_one_sub_padicValNat {n : ℕ} (hn : 1 ≤ n) :
    (carlitzBinaryCount n : ℤ) =
      ∑ k ∈ Finset.range n, (carlitzBinaryCount k : ℤ) * (1 - (padicValNat 2 (n - k) : ℤ)) := by
  have h := carlitzCount_eq_sum_tauSignedOn binaryPartSet hn
  rw [← carlitzBinaryCount_def] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← carlitzBinaryCount_def,
    tauSignedOn_binaryPartSet (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]

/-- Convolution identity linking Carlitz-binary compositions and the binary Hamming weight:
$\sum_{k=0}^{n} cl_b(k)\,(1 - h(n - k)) = 1$. -/
theorem sum_carlitzBinaryCount_mul_one_sub_popcount (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (carlitzBinaryCount k : ℤ) * (1 - ((n - k).popcount : ℤ)) = 1 := by
  have h := sum_carlitzCount_mul_distinctCount_sub binaryPartSet n
  simp only [← carlitzBinaryCount_def, distinctCount_binaryPartSet,
    numPartsDistinct_binaryPartSet, Nat.cast_one] at h
  have hshift :
      ∑ t ∈ Finset.range n, (carlitzBinaryCount t : ℤ) * ((n - t).popcount : ℤ) =
        ∑ t ∈ Finset.range (n + 1), (carlitzBinaryCount t : ℤ) * ((n - t).popcount : ℤ) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.popcount_zero, Nat.cast_zero, mul_zero, add_zero]
  rw [hshift, ← Finset.sum_sub_distrib] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Concrete non-vacuity evaluation of Carlitz-binary compositions at $n = 4$:
$cl_b(4) = 2$ (namely $(4)$ and $(1, 2, 1)$). -/
theorem carlitzBinaryCount_four : carlitzBinaryCount 4 = 2 := by
  have hv1 : padicValNat 2 1 = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv2 : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv3 : padicValNat 2 3 = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hv4 : padicValNat 2 4 = 2 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have h1 := carlitzBinaryCount_eq_sum_one_sub_padicValNat (n := 1) (by decide)
  have h2 := carlitzBinaryCount_eq_sum_one_sub_padicValNat (n := 2) (by decide)
  have h3 := carlitzBinaryCount_eq_sum_one_sub_padicValNat (n := 3) (by decide)
  have h4 := carlitzBinaryCount_eq_sum_one_sub_padicValNat (n := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    carlitzBinaryCount_zero, hv1, hv2, hv3, hv4] at h1 h2 h3 h4
  omega

end Papers.arxiv_2509_22618
