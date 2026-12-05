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
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Formal Power Series Generating-Function Engine

This module builds the formal power series generating-function engine in `ℤ⟦X⟧` underlying
Sections 1--2 of A. David Christopher's *The Number of Parts in the (Distinct) Partitions with
Parts from a Set* (`arXiv:2509.22618v1`). All identities are proved algebraically in `ℤ⟦X⟧`
using `Nat.Partition.hasProd_genFun`, `PowerSeries.WithPiTopology.hasProd_one_sub_X_pow`, and
`PowerSeries.derivative`.

## Main declarations

* Partition and divisor generating series: `Papers.«arxiv-2509.22618».restrictedSeries`,
  `Papers.«arxiv-2509.22618».distinctSeries`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries`,
  `Papers.«arxiv-2509.22618».numPartsSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries`,
  `Papers.«arxiv-2509.22618».tauSeries`, `Papers.«arxiv-2509.22618».tauSignedSeries`,
  `Papers.«arxiv-2509.22618».sigmaSeries`, `Papers.«arxiv-2509.22618».sigmaSignedSeries`,
  `Papers.«arxiv-2509.22618».partCountSeries`,
  `Papers.«arxiv-2509.22618».partCountDistinctSeries`,
  `Papers.«arxiv-2509.22618».altPowSeries`.
* Reciprocity and infinite products:
  `Papers.«arxiv-2509.22618».restrictedSeries_mul_signedDistinctSeries`,
  `Papers.«arxiv-2509.22618».distinctSeries_mul_signedRestrictedSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries_univ_eq_pentagonalSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries_Ioi_zero_eq_pentagonalSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries_mul_compl`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries_mul_compl`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries_univ_eq_alternatingOddDistincts`,
  `Papers.«arxiv-2509.22618».evenRestrictedCount_sub_oddRestrictedCount_univ`,
  `Papers.«arxiv-2509.22618».evenDistinctCount_sub_oddDistinctCount_univ`,
  `Papers.«arxiv-2509.22618».restrictedSeries_mul_one_sub_X_pow`,
  `Papers.«arxiv-2509.22618».distinctSeries_eq_one_add_X_pow_mul`.
* Generating function identities for `N_A^p` and `N_A^q`:
  `Papers.«arxiv-2509.22618».numPartsSeries_eq_restrictedSeries_mul_tauSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries`,
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_signedDistinctSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_mul_signedRestrictedSeries`,
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_pentagonalSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_mul_signedRestrictedSeries_univ`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_restrictedSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_distinctSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_numPartsSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_numPartsDistinctSeries`,
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_one_sub_X_pow`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_eq_one_add_X_pow_mul`,
  `Papers.«arxiv-2509.22618».altPowSeries_mul_numPartsDistinctSeries`.
* Carlitz composition generating series: `Papers.«arxiv-2509.22618».carlitzSeries`,
  `Papers.«arxiv-2509.22618».carlitzFirstSeries`,
  `Papers.«arxiv-2509.22618».one_add_X_pow_mul_carlitzFirstSeries`,
  `Papers.«arxiv-2509.22618».carlitzSeries_mul_one_sub_tauSignedSeries`,
  `Papers.«arxiv-2509.22618».carlitzSeries_mul_distinctSeries_sub_numPartsDistinctSeries`.

## Source correspondence

Source file: `manuscript-new.tex`:

* Section 1, Eqs. (1)--(8) (lines 91--135):
  `Papers.«arxiv-2509.22618».restrictedSeries`, `Papers.«arxiv-2509.22618».distinctSeries`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries`, `Papers.«arxiv-2509.22618».tauSeries`,
  `Papers.«arxiv-2509.22618».tauSignedSeries`, `Papers.«arxiv-2509.22618».sigmaSeries`,
  `Papers.«arxiv-2509.22618».sigmaSignedSeries`,
  `Papers.«arxiv-2509.22618».restrictedSeries_mul_signedDistinctSeries`,
  `Papers.«arxiv-2509.22618».distinctSeries_mul_signedRestrictedSeries`.
* Section 2.1, Theorem 1 (lines 140--203):
  `Papers.«arxiv-2509.22618».partCountSeries`,
  `Papers.«arxiv-2509.22618».partCountDistinctSeries`,
  `Papers.«arxiv-2509.22618».numPartsSeries_eq_restrictedSeries_mul_tauSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries`.
* Section 2.2, Theorem 2 and Eq. (24) (lines 255--315):
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_signedDistinctSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_mul_signedRestrictedSeries`,
  `Papers.«arxiv-2509.22618».signedDistinctSeries_univ_eq_pentagonalSeries`,
  `Papers.«arxiv-2509.22618».evenDistinctCount_sub_oddDistinctCount_univ`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries_univ_eq_alternatingOddDistincts`,
  `Papers.«arxiv-2509.22618».evenRestrictedCount_sub_oddRestrictedCount_univ`.
* Section 2.3, Theorem 3 and Eq. (30) (lines 339--369):
  `Papers.«arxiv-2509.22618».signedDistinctSeries_mul_compl`,
  `Papers.«arxiv-2509.22618».signedRestrictedSeries_mul_compl`,
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_pentagonalSeries`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_mul_signedRestrictedSeries_univ`.
* Section 2.4, Theorem 4 and Eq. (31) (lines 370--425):
  `Papers.«arxiv-2509.22618».X_mul_derivative_restrictedSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_distinctSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_numPartsSeries`,
  `Papers.«arxiv-2509.22618».X_mul_derivative_numPartsDistinctSeries`.
* Section 2.5, Theorem 5 (lines 443--477):
  `Papers.«arxiv-2509.22618».restrictedSeries_mul_one_sub_X_pow`,
  `Papers.«arxiv-2509.22618».distinctSeries_eq_one_add_X_pow_mul`,
  `Papers.«arxiv-2509.22618».numPartsSeries_mul_one_sub_X_pow`,
  `Papers.«arxiv-2509.22618».numPartsDistinctSeries_eq_one_add_X_pow_mul`,
  `Papers.«arxiv-2509.22618».altPowSeries_mul_numPartsDistinctSeries`.
* Section 2.6, Theorem 7 and Eq. (42) (lines 480--518):
  `Papers.«arxiv-2509.22618».carlitzSeries`, `Papers.«arxiv-2509.22618».carlitzFirstSeries`,
  `Papers.«arxiv-2509.22618».one_add_X_pow_mul_carlitzFirstSeries`,
  `Papers.«arxiv-2509.22618».carlitzSeries_mul_one_sub_tauSignedSeries`,
  `Papers.«arxiv-2509.22618».carlitzSeries_mul_distinctSeries_sub_numPartsDistinctSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_22618

open Nat.Partition Composition
open scoped BigOperators PowerSeries PowerSeries.WithPiTopology Finset

/-! ### Formal power series definitions -/

/-- Formal generating series $\sum_{n=0}^{\infty} p_A(n) X^n$ of `A`-restricted partitions. -/
noncomputable def restrictedSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (restrictedCount A n : ℤ)

theorem restrictedSeries_def (A : Set ℕ) :
    restrictedSeries A = PowerSeries.mk fun n ↦ (restrictedCount A n : ℤ) := rfl

@[simp, grind =] theorem coeff_restrictedSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (restrictedSeries A) = (restrictedCount A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_restrictedSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (restrictedSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_restrictedSeries]; simp

@[simp, grind =] theorem restrictedSeries_diff_zero (A : Set ℕ) :
    restrictedSeries (A \ {0}) = restrictedSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} q_A(n) X^n$ of `A`-restricted distinct
partitions. -/
noncomputable def distinctSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctCount A n : ℤ)

theorem distinctSeries_def (A : Set ℕ) :
    distinctSeries A = PowerSeries.mk fun n ↦ (distinctCount A n : ℤ) := rfl

@[simp, grind =] theorem coeff_distinctSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (distinctSeries A) = (distinctCount A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_distinctSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (distinctSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_distinctSeries]; simp

@[simp, grind =] theorem distinctSeries_diff_zero (A : Set ℕ) :
    distinctSeries (A \ {0}) = distinctSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} (p_A^e(n) - p_A^o(n)) X^n$. -/
noncomputable def signedRestrictedSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenRestrictedCount A n : ℤ) - (oddRestrictedCount A n : ℤ)

theorem signedRestrictedSeries_def (A : Set ℕ) :
    signedRestrictedSeries A =
      PowerSeries.mk fun n ↦ (evenRestrictedCount A n : ℤ) - (oddRestrictedCount A n : ℤ) := rfl

@[simp, grind =] theorem coeff_signedRestrictedSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (signedRestrictedSeries A) =
      (evenRestrictedCount A n : ℤ) - (oddRestrictedCount A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_signedRestrictedSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (signedRestrictedSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedRestrictedSeries]; simp

@[simp, grind =] theorem signedRestrictedSeries_diff_zero (A : Set ℕ) :
    signedRestrictedSeries (A \ {0}) = signedRestrictedSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} (q_A^e(n) - q_A^o(n)) X^n$. -/
noncomputable def signedDistinctSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenDistinctCount A n : ℤ) - (oddDistinctCount A n : ℤ)

theorem signedDistinctSeries_def (A : Set ℕ) :
    signedDistinctSeries A =
      PowerSeries.mk fun n ↦ (evenDistinctCount A n : ℤ) - (oddDistinctCount A n : ℤ) := rfl

@[simp, grind =] theorem coeff_signedDistinctSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (signedDistinctSeries A) =
      (evenDistinctCount A n : ℤ) - (oddDistinctCount A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_signedDistinctSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (signedDistinctSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedDistinctSeries]; simp

@[simp, grind =] theorem signedDistinctSeries_diff_zero (A : Set ℕ) :
    signedDistinctSeries (A \ {0}) = signedDistinctSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} N_A^p(n) X^n$ of total part counts in
`A`-restricted partitions. -/
noncomputable def numPartsSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (numParts A n : ℤ)

theorem numPartsSeries_def (A : Set ℕ) :
    numPartsSeries A = PowerSeries.mk fun n ↦ (numParts A n : ℤ) := rfl

@[simp, grind =] theorem coeff_numPartsSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (numPartsSeries A) = (numParts A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_numPartsSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (numPartsSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_numPartsSeries]; simp

@[simp, grind =] theorem numPartsSeries_diff_zero (A : Set ℕ) :
    numPartsSeries (A \ {0}) = numPartsSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} N_A^q(n) X^n$ of total part counts in
`A`-restricted distinct partitions. -/
noncomputable def numPartsDistinctSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (numPartsDistinct A n : ℤ)

theorem numPartsDistinctSeries_def (A : Set ℕ) :
    numPartsDistinctSeries A = PowerSeries.mk fun n ↦ (numPartsDistinct A n : ℤ) := rfl

@[simp, grind =] theorem coeff_numPartsDistinctSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (numPartsDistinctSeries A) = (numPartsDistinct A n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_numPartsDistinctSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (numPartsDistinctSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_numPartsDistinctSeries]; simp

@[simp, grind =] theorem numPartsDistinctSeries_diff_zero (A : Set ℕ) :
    numPartsDistinctSeries (A \ {0}) = numPartsDistinctSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} \tau_A(n) X^n$ of the `A`-restricted divisor
count. -/
noncomputable def tauSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (tauOn A n : ℤ)

theorem tauSeries_def (A : Set ℕ) :
    tauSeries A = PowerSeries.mk fun n ↦ (tauOn A n : ℤ) := rfl

@[simp, grind =] theorem coeff_tauSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (tauSeries A) = (tauOn A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_tauSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (tauSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_tauSeries]; simp

@[simp, grind =] theorem tauSeries_diff_zero (A : Set ℕ) :
    tauSeries (A \ {0}) = tauSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} \tau_A^s(n) X^n$ of the signed `A`-restricted
divisor count. -/
noncomputable def tauSignedSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ tauSignedOn A n

theorem tauSignedSeries_def (A : Set ℕ) :
    tauSignedSeries A = PowerSeries.mk fun n ↦ tauSignedOn A n := rfl

@[simp, grind =] theorem coeff_tauSignedSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (tauSignedSeries A) = tauSignedOn A n := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_tauSignedSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (tauSignedSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_tauSignedSeries]; simp

@[simp, grind =] theorem tauSignedSeries_diff_zero (A : Set ℕ) :
    tauSignedSeries (A \ {0}) = tauSignedSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} \sigma_A(n) X^n$ of the `A`-restricted divisor
sum. -/
noncomputable def sigmaSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sigmaOn A n : ℤ)

theorem sigmaSeries_def (A : Set ℕ) :
    sigmaSeries A = PowerSeries.mk fun n ↦ (sigmaOn A n : ℤ) := rfl

@[simp, grind =] theorem coeff_sigmaSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (sigmaSeries A) = (sigmaOn A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_sigmaSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (sigmaSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sigmaSeries]; simp

@[simp, grind =] theorem sigmaSeries_diff_zero (A : Set ℕ) :
    sigmaSeries (A \ {0}) = sigmaSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} \sigma_A^s(n) X^n$ of the signed `A`-restricted
divisor sum. -/
noncomputable def sigmaSignedSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ sigmaSignedOn A n

theorem sigmaSignedSeries_def (A : Set ℕ) :
    sigmaSignedSeries A = PowerSeries.mk fun n ↦ sigmaSignedOn A n := rfl

@[simp, grind =] theorem coeff_sigmaSignedSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (sigmaSignedSeries A) = sigmaSignedOn A n := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_sigmaSignedSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (sigmaSignedSeries A) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_sigmaSignedSeries]; simp

@[simp, grind =] theorem sigmaSignedSeries_diff_zero (A : Set ℕ) :
    sigmaSignedSeries (A \ {0}) = sigmaSignedSeries A := by ext n; simp

/-- Formal generating series $\sum_{n=0}^{\infty} N_b^p(n) X^n$ of occurrences of part `b` in
`A`-restricted partitions. -/
noncomputable def partCountSeries (A : Set ℕ) (b : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partCount A b n : ℤ)

theorem partCountSeries_def (A : Set ℕ) (b : ℕ) :
    partCountSeries A b = PowerSeries.mk fun n ↦ (partCount A b n : ℤ) := rfl

@[simp, grind =] theorem coeff_partCountSeries (A : Set ℕ) (b n : ℕ) :
    PowerSeries.coeff n (partCountSeries A b) = (partCount A b n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_partCountSeries (A : Set ℕ) (b : ℕ) :
    PowerSeries.constantCoeff (partCountSeries A b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partCountSeries]; simp

/-- Formal generating series $\sum_{n=0}^{\infty} N_b^q(n) X^n$ of occurrences of part `b` in
`A`-restricted distinct partitions. -/
noncomputable def partCountDistinctSeries (A : Set ℕ) (b : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (partCountDistinct A b n : ℤ)

theorem partCountDistinctSeries_def (A : Set ℕ) (b : ℕ) :
    partCountDistinctSeries A b = PowerSeries.mk fun n ↦ (partCountDistinct A b n : ℤ) := rfl

@[simp, grind =] theorem coeff_partCountDistinctSeries (A : Set ℕ) (b n : ℕ) :
    PowerSeries.coeff n (partCountDistinctSeries A b) = (partCountDistinct A b n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_partCountDistinctSeries (A : Set ℕ) (b : ℕ) :
    PowerSeries.constantCoeff (partCountDistinctSeries A b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_partCountDistinctSeries]; simp

/-- The alternating geometric power series $\sum_{k=0}^{\infty} (-1)^k X^{ks} = (1 + X^s)^{-1}$
for `0 < s` (and `1` when `s = 0`). -/
noncomputable def altPowSeries (s : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if s = 0 then (if n = 0 then 1 else 0)
    else if s ∣ n then (-1 : ℤ) ^ (n / s) else 0

theorem altPowSeries_def (s : ℕ) :
    altPowSeries s =
      PowerSeries.mk fun n ↦
        if s = 0 then (if n = 0 then 1 else 0)
        else if s ∣ n then (-1 : ℤ) ^ (n / s) else 0 := rfl

@[simp, grind =] theorem coeff_altPowSeries (s n : ℕ) :
    PowerSeries.coeff n (altPowSeries s) =
      if s = 0 then (if n = 0 then 1 else 0)
      else if s ∣ n then (-1 : ℤ) ^ (n / s) else 0 := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_altPowSeries (s : ℕ) :
    PowerSeries.constantCoeff (altPowSeries s) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_altPowSeries]
  by_cases hs : s = 0 <;> simp [hs]

/-- For `0 < s`, `(1 + X^s) * altPowSeries s = 1` in `ℤ⟦X⟧`. -/
theorem one_add_X_pow_mul_altPowSeries {s : ℕ} (hs0 : 0 < s) :
    (1 + PowerSeries.X ^ s) * altPowSeries s = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    coeff_altPowSeries, ite_eq_right hs0.ne']
  by_cases hsn : s ≤ n
  · rw [ite_eq_left hsn, coeff_altPowSeries, ite_eq_right hs0.ne', ite_eq_right (by omega : n ≠ 0)]
    by_cases hdvd : s ∣ n
    · have hdvd' : s ∣ n - s := (Nat.dvd_sub_iff_left hsn (dvd_refl s)).mpr hdvd
      rw [ite_eq_left hdvd, ite_eq_left hdvd', Nat.div_eq_sub_div hs0 hsn, pow_succ]; ring
    · have hdvd' : ¬ s ∣ n - s := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hsn (dvd_refl s)).mp h)
      rw [ite_eq_right hdvd, ite_eq_right hdvd', add_zero]
  · rw [ite_eq_right hsn, add_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hndvd : ¬ s ∣ n := fun h ↦ hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hn0, hndvd]

/-- Commuted inverse identity `altPowSeries s * (1 + X^s) = 1` for `0 < s`. -/
theorem altPowSeries_mul_one_add_X_pow {s : ℕ} (hs0 : 0 < s) :
    altPowSeries s * (1 + PowerSeries.X ^ s) = 1 := by
  rw [mul_comm, one_add_X_pow_mul_altPowSeries hs0]

/-! ### Private algebraic and `Nat.Partition.genFun` helpers -/

private lemma coeff_mul_one_sub_X_pow (f : ℤ⟦X⟧) (s n : ℕ) :
    PowerSeries.coeff n (f * (1 - PowerSeries.X ^ s)) =
      PowerSeries.coeff n f - if s ≤ n then PowerSeries.coeff (n - s) f else 0 := by
  rw [mul_sub, mul_one, mul_comm f (PowerSeries.X ^ s), map_sub, PowerSeries.coeff_X_pow_mul']

private lemma coeff_one_add_X_pow_mul (f : ℤ⟦X⟧) (s n : ℕ) :
    PowerSeries.coeff n ((1 + PowerSeries.X ^ s) * f) =
      PowerSeries.coeff n f + if s ≤ n then PowerSeries.coeff (n - s) f else 0 := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul']

private lemma Icc_one_succ_eq (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert 1 ((Finset.Icc 1 m).image (· + 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  refine ⟨fun hk ↦ ?_, by rintro (rfl | ⟨j, ⟨hj1, hjm⟩, rfl⟩) <;> omega⟩
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_one_div_succ {b n : ℕ} (hb0 : 0 < b) (hbn : b ≤ n) (F : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 (n / b), F k = F 1 + ∑ k ∈ Finset.Icc 1 ((n - b) / b), F (k + 1) := by
  rw [Nat.div_eq_sub_div hb0 hbn, Icc_one_succ_eq, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma sum_Icc_div_eq_convolution (A : Set ℕ) [DecidablePred (· ∈ A)]
    (w : ℕ → ℕ → ℤ) (g : ℕ → ℤ) (n : ℕ) :
    ∑ b ∈ Finset.Icc 1 n,
        (if b ∈ A then ∑ k ∈ Finset.Icc 1 (n / b), w b k * g (n - k * b) else 0) =
      ∑ m ∈ Finset.Icc 1 n,
        g (n - m) * ∑ b ∈ m.divisors, (if b ∈ A then w b (m / b) else 0) := by
  have h1 :
      ∑ b ∈ Finset.Icc 1 n,
          (if b ∈ A then ∑ k ∈ Finset.Icc 1 (n / b), w b k * g (n - k * b) else 0) =
        ∑ b ∈ Finset.Icc 1 n,
          ∑ m ∈ Finset.Icc 1 n,
            if b ∈ A ∧ b ∣ m then w b (m / b) * g (n - m) else 0 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
    by_cases hbA : b ∈ A
    · rw [ite_eq_left hbA]; symm; rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m / b) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
        (fun k hk ↦ ?_) (fun m hm ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2.2) hb0, Nat.div_le_div_right hm.1.2⟩
      · rw [Finset.mem_filter] at hm₁ hm₂
        rw [← Nat.div_mul_cancel hm₁.2.2, ← Nat.div_mul_cancel hm₂.2.2, hEq]
      · rw [Finset.mem_Icc] at hk
        refine ⟨k * b, ?_, Nat.mul_div_cancel k hb0⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hk.1 hb0, (Nat.le_div_iff_mul_le hb0).mp hk.2⟩, hbA, dvd_mul_left b k⟩
      · rw [Finset.mem_filter] at hm; rw [Nat.div_mul_cancel hm.2.2]
    · rw [ite_eq_right hbA]; symm
      exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right (fun h ↦ hbA h.1)
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  rw [Finset.mul_sum]
  have hsub : m.divisors ⊆ Finset.Icc 1 n := fun b hb ↦
    Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hb, (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_divisors hb)).trans hmn⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    by_cases hbA : b ∈ A <;> simp [hbA, Nat.dvd_of_mem_divisors hb, mul_comm]
  · intro b _ hbnot
    have hndvd : ¬ b ∣ m := fun hdvd ↦ hbnot (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩)
    simp [hndvd]

private lemma sum_range_succ_mul_eq_Icc (g h : ℕ → ℤ) (hh0 : h 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), g k * h (n - k) =
      ∑ m ∈ Finset.Icc 1 n, g (n - m) * h m := by
  rw [Finset.sum_range_succ, Nat.sub_self, hh0, mul_zero, add_zero]
  refine Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    (fun m hm ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · rw [Finset.mem_range] at hk₁ hk₂; omega
  · rw [Finset.mem_Icc] at hm; exact ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hk; rw [show n - (n - k) = k by omega]

private lemma coeff_eq_sum_of_mul_one_sub_X_pow {f g : ℤ⟦X⟧} {b : ℕ} (hb0 : 0 < b)
    (hrec : f * (1 - PowerSeries.X ^ b) = PowerSeries.X ^ b * g) (n : ℕ) :
    PowerSeries.coeff n f = ∑ k ∈ Finset.Icc 1 (n / b), PowerSeries.coeff (n - k * b) g := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hrec
    rw [coeff_mul_one_sub_X_pow, PowerSeries.coeff_X_pow_mul'] at hc
    by_cases hbn : b ≤ n
    · rw [ite_eq_left hbn, ite_eq_left hbn] at hc
      have ih' := ih (n - b) (Nat.sub_lt (lt_of_lt_of_le hb0 hbn) hb0)
      rw [sum_Icc_one_div_succ hb0 hbn, one_mul]
      have hshift :
          ∑ k ∈ Finset.Icc 1 ((n - b) / b), PowerSeries.coeff (n - (k + 1) * b) g =
            ∑ k ∈ Finset.Icc 1 ((n - b) / b), PowerSeries.coeff (n - b - k * b) g :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_sub, add_mul, one_mul, add_comm]
      rw [hshift, ← ih']; linarith
    · rw [ite_eq_right hbn, ite_eq_right hbn, sub_zero] at hc
      simp [hc, Nat.div_eq_of_lt (Nat.lt_of_not_ge hbn)]

private lemma coeff_eq_alt_sum_of_one_add_X_pow_mul {f g : ℤ⟦X⟧} {b : ℕ} (hb0 : 0 < b)
    (hrec : (1 + PowerSeries.X ^ b) * f = PowerSeries.X ^ b * g) (n : ℕ) :
    PowerSeries.coeff n f =
      ∑ k ∈ Finset.Icc 1 (n / b), (-1 : ℤ) ^ (k - 1) * PowerSeries.coeff (n - k * b) g := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hrec
    rw [coeff_one_add_X_pow_mul, PowerSeries.coeff_X_pow_mul'] at hc
    by_cases hbn : b ≤ n
    · rw [ite_eq_left hbn, ite_eq_left hbn] at hc
      have ih' := ih (n - b) (Nat.sub_lt (lt_of_lt_of_le hb0 hbn) hb0)
      rw [sum_Icc_one_div_succ hb0 hbn, one_mul]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
      have hshift :
          ∑ k ∈ Finset.Icc 1 ((n - b) / b), (-1 : ℤ) ^ k * PowerSeries.coeff (n - (k + 1) * b) g =
            -(∑ k ∈ Finset.Icc 1 ((n - b) / b),
              (-1 : ℤ) ^ (k - 1) * PowerSeries.coeff (n - b - k * b) g) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsub : n - b - k * b = n - (k + 1) * b := by
          rw [Nat.sub_sub, add_mul, one_mul, add_comm]
        have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1, pow_succ]
          ring
        rw [hsub, hpow]; ring
      rw [hshift, ← ih']; linarith
    · rw [ite_eq_right hbn, ite_eq_right hbn, add_zero] at hc
      simp [hc, Nat.div_eq_of_lt (Nat.lt_of_not_ge hbn)]

private lemma prod_finsupp_neg_one_pow {n : ℕ} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun _ c ↦ (-1 : ℤ) ^ c) = (-1 : ℤ) ^ p.parts.card := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]

private lemma prod_finsupp_indicator (A : Set ℕ) [DecidablePred (· ∈ A)] {n : ℕ}
    (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun i _ ↦ if i ∈ A then (1 : ℤ) else 0) =
      if ∀ a ∈ p.parts, a ∈ A then 1 else 0 := by
  rw [Finsupp.prod, Multiset.toFinsupp_support, Finset.prod_boole]
  congr 1; simp [Multiset.mem_toFinset]

private lemma prod_finsupp_indicator_distinct (A : Set ℕ) [DecidablePred (· ∈ A)] {n : ℕ}
    (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun i c ↦ if i ∈ A ∧ c = 1 then (1 : ℤ) else 0) =
      if (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.Nodup then 1 else 0 := by
  rw [Finsupp.prod, Multiset.toFinsupp_support, Finset.prod_boole]
  congr 1; apply propext
  simp only [Multiset.mem_toFinset, Multiset.toFinsupp_apply]
  refine ⟨fun h ↦ ⟨fun a ha ↦ (h a ha).1, Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_⟩,
    fun ⟨hA, hnd⟩ a ha ↦ ⟨hA a ha, Multiset.count_eq_one_of_mem hnd ha⟩⟩
  by_cases ha : a ∈ p.parts
  · exact le_of_eq (h a ha).2
  · simp [Multiset.count_eq_zero.mpr ha]

private lemma prod_finsupp_signed_restricted (A : Set ℕ) [DecidablePred (· ∈ A)] {n : ℕ}
    (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun i c ↦ if i ∈ A then (-1 : ℤ) ^ c else 0) =
      if ∀ a ∈ p.parts, a ∈ A then (-1 : ℤ) ^ p.parts.card else 0 := by
  by_cases hA : ∀ a ∈ p.parts, a ∈ A
  · rw [ite_eq_left hA, ← prod_finsupp_neg_one_pow p, Finsupp.prod, Finsupp.prod,
      Multiset.toFinsupp_support]
    exact Finset.prod_congr rfl fun a ha ↦ ite_eq_left (hA a (Multiset.mem_toFinset.mp ha))
  · rw [ite_eq_right hA]; push Not at hA; rcases hA with ⟨a, hap, haA⟩
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hap) (ite_eq_right haA)

private lemma prod_finsupp_signed_distinct (A : Set ℕ) [DecidablePred (· ∈ A)] {n : ℕ}
    (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun i c ↦ if i ∈ A ∧ c = 1 then (-1 : ℤ) else 0) =
      if (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.Nodup then (-1 : ℤ) ^ p.parts.card else 0 := by
  by_cases h : (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.Nodup
  · rw [ite_eq_left h, ← prod_finsupp_neg_one_pow p, Finsupp.prod, Finsupp.prod,
      Multiset.toFinsupp_support]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have hap : a ∈ p.parts := Multiset.mem_toFinset.mp ha
    have hcnt : p.parts.toFinsupp a = 1 := by
      rw [Multiset.toFinsupp_apply]; exact Multiset.count_eq_one_of_mem h.2 hap
    rw [hcnt, ite_eq_left ⟨h.1 a hap, rfl⟩, pow_one]
  · rw [ite_eq_right h, Finsupp.prod, Multiset.toFinsupp_support]
    by_cases hA : ∀ a ∈ p.parts, a ∈ A
    · have hnotnd : ¬ p.parts.Nodup := fun hnd ↦ h ⟨hA, hnd⟩
      rw [Multiset.nodup_iff_count_le_one] at hnotnd; push Not at hnotnd
      rcases hnotnd with ⟨a, hgt⟩
      have hap : a ∈ p.parts := Multiset.count_pos.mp (by omega)
      refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hap) ?_
      have hne : p.parts.toFinsupp a ≠ 1 := by rw [Multiset.toFinsupp_apply]; omega
      exact ite_eq_right (fun hc ↦ hne hc.2)
    · push Not at hA; rcases hA with ⟨a, hap, haA⟩
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hap) (ite_eq_right (fun hc ↦ haA hc.1))

private lemma hasProd_restrictedSeries (A : Set ℕ) [DecidablePred (· ∈ A)] :
    HasProd (fun i : ℕ ↦
        if i + 1 ∈ A then ∑' j : ℕ, (PowerSeries.X ^ (i + 1) : ℤ⟦X⟧) ^ j else 1)
      (restrictedSeries A) := by
  have hgf : restrictedSeries A = genFun (fun i _ ↦ if i ∈ A then (1 : ℤ) else 0) := by
    ext n; rw [coeff_restrictedSeries, coeff_genFun, ← card_restrictedFinset,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    simp_rw [prod_finsupp_indicator A, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Nat.cast_one]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp
  rw [hgf]
  convert hasProd_genFun (fun i _ ↦ if i ∈ A then (1 : ℤ) else 0) using 1
  ext1 i; split_ifs with hi
  · have hsum : Summable (fun j : ℕ ↦ (PowerSeries.X ^ (i + 1) : ℤ⟦X⟧) ^ j) :=
      PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
    rw [hsum.tsum_eq_zero_add, pow_zero]
    refine congrArg (1 + ·) (tsum_congr fun j ↦ ?_)
    rw [PowerSeries.smul_eq_C_mul, map_one, one_mul, pow_mul]
  · simp [PowerSeries.smul_eq_C_mul]

private lemma hasProd_distinctSeries (A : Set ℕ) [DecidablePred (· ∈ A)] :
    HasProd (fun i : ℕ ↦ if i + 1 ∈ A then (1 : ℤ⟦X⟧) + PowerSeries.X ^ (i + 1) else 1)
      (distinctSeries A) := by
  have hgf : distinctSeries A = genFun (fun i c ↦ if i ∈ A ∧ c = 1 then (1 : ℤ) else 0) := by
    ext n; rw [coeff_distinctSeries, coeff_genFun, distinctCount_def, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    simp_rw [prod_finsupp_indicator_distinct A, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Nat.cast_one]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp
  rw [hgf]
  convert hasProd_genFun (fun i c ↦ if i ∈ A ∧ c = 1 then (1 : ℤ) else 0) using 1
  ext1 i; split_ifs with hi
  · congr 1; rw [tsum_eq_single 0]
    · simp [hi, PowerSeries.smul_eq_C_mul]
    · intro j hj; simp [hj, PowerSeries.smul_eq_C_mul]
  · simp [hi, PowerSeries.smul_eq_C_mul]

private lemma hasProd_signedRestrictedSeries (A : Set ℕ) [DecidablePred (· ∈ A)] :
    HasProd (fun i : ℕ ↦
        if i + 1 ∈ A then ∑' j : ℕ, (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j else 1)
      (signedRestrictedSeries A) := by
  have hgf : signedRestrictedSeries A = genFun (fun i c ↦ if i ∈ A then (-1 : ℤ) ^ c else 0) := by
    ext n; rw [coeff_signedRestrictedSeries, evenRestrictedCount_sub_oddRestrictedCount_eq_sum,
      coeff_genFun]
    simp_rw [prod_finsupp_signed_restricted A, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp
  rw [hgf]
  convert hasProd_genFun (fun i c ↦ if i ∈ A then (-1 : ℤ) ^ c else 0) using 1
  ext1 i; split_ifs with hi
  · have hsum : Summable (fun j : ℕ ↦ (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j) :=
      PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
    rw [hsum.tsum_eq_zero_add, pow_zero]
    refine congrArg (1 + ·) (tsum_congr fun j ↦ ?_)
    rw [neg_pow, pow_mul, PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one]
  · simp [PowerSeries.smul_eq_C_mul]

private lemma hasProd_signedDistinctSeries (A : Set ℕ) [DecidablePred (· ∈ A)] :
    HasProd (fun i : ℕ ↦ if i + 1 ∈ A then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1)
      (signedDistinctSeries A) := by
  have hgf :
      signedDistinctSeries A = genFun (fun i c ↦ if i ∈ A ∧ c = 1 then (-1 : ℤ) else 0) := by
    ext n; rw [coeff_signedDistinctSeries, evenDistinctCount_sub_oddDistinctCount_eq_sum,
      coeff_genFun]
    simp_rw [prod_finsupp_signed_distinct A, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext p; simp
  rw [hgf]
  convert hasProd_genFun (fun i c ↦ if i ∈ A ∧ c = 1 then (-1 : ℤ) else 0) using 1
  ext1 i; split_ifs with hi
  · rw [sub_eq_add_neg]; congr 1; rw [tsum_eq_single 0]
    · simp [hi, PowerSeries.smul_eq_C_mul]
    · intro j hj; simp [hj, PowerSeries.smul_eq_C_mul]
  · simp [hi, PowerSeries.smul_eq_C_mul]

/-! ### Formal infinite product and reciprocity identities -/

/-- Reciprocity between `A`-restricted partitions and signed distinct `A`-restricted partitions:
`restrictedSeries A * signedDistinctSeries A = 1`. -/
theorem restrictedSeries_mul_signedDistinctSeries (A : Set ℕ) :
    restrictedSeries A * signedDistinctSeries A = 1 := by
  classical
  have hmul := (hasProd_restrictedSeries A).mul (hasProd_signedDistinctSeries A)
  have h1 : (fun i : ℕ ↦
      (if i + 1 ∈ A then ∑' j : ℕ, (PowerSeries.X ^ (i + 1) : ℤ⟦X⟧) ^ j else 1) *
      (if i + 1 ∈ A then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1)) = fun _ ↦ (1 : ℤ⟦X⟧) := by
    ext1 i; split_ifs with hi
    · exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · rw [one_mul]
  rw [h1] at hmul; exact hmul.unique hasProd_one

/-- Reciprocity between `A`-restricted distinct partitions and signed `A`-restricted partitions:
`distinctSeries A * signedRestrictedSeries A = 1`. -/
theorem distinctSeries_mul_signedRestrictedSeries (A : Set ℕ) :
    distinctSeries A * signedRestrictedSeries A = 1 := by
  classical
  have hmul := (hasProd_distinctSeries A).mul (hasProd_signedRestrictedSeries A)
  have h1 : (fun i : ℕ ↦
      (if i + 1 ∈ A then (1 : ℤ⟦X⟧) + PowerSeries.X ^ (i + 1) else 1) *
      (if i + 1 ∈ A then ∑' j : ℕ, (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j else 1)) =
      fun _ ↦ (1 : ℤ⟦X⟧) := by
    ext1 i; split_ifs with hi
    · have h := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero
        (f := -(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) (by simp)
      simpa [sub_neg_eq_add] using h
    · rw [one_mul]
  rw [h1] at hmul; exact hmul.unique hasProd_one

/-- Euler's pentagonal number theorem for `signedDistinctSeries Set.univ`:
$\sum_{n=0}^{\infty} (q^e(n) - q^o(n)) X^n = \prod_{k=1}^{\infty} (1 - X^k)$. -/
theorem signedDistinctSeries_univ_eq_pentagonalSeries :
    signedDistinctSeries Set.univ = PowerSeries.pentagonalSeries ℤ := by
  classical
  have h := hasProd_signedDistinctSeries Set.univ
  simp only [Set.mem_univ, ↓reduceIte] at h
  exact h.unique (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)

/-- Euler's pentagonal number theorem for `signedDistinctSeries (Set.Ioi 0)`. -/
theorem signedDistinctSeries_Ioi_zero_eq_pentagonalSeries :
    signedDistinctSeries (Set.Ioi 0) = PowerSeries.pentagonalSeries ℤ := by
  rw [← signedDistinctSeries_univ_eq_pentagonalSeries]; ext n; simp

/-- Complementary factorization of Euler's pentagonal series:
`signedDistinctSeries A * signedDistinctSeries Aᶜ = PowerSeries.pentagonalSeries ℤ`. -/
theorem signedDistinctSeries_mul_compl (A : Set ℕ) :
    signedDistinctSeries A * signedDistinctSeries Aᶜ = PowerSeries.pentagonalSeries ℤ := by
  classical
  have hmul := (hasProd_signedDistinctSeries A).mul (hasProd_signedDistinctSeries Aᶜ)
  have h1 : (fun i : ℕ ↦
      (if i + 1 ∈ A then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1) *
      (if i + 1 ∈ Aᶜ then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1)) =
      fun i : ℕ ↦ (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) := by
    ext1 i; by_cases hi : i + 1 ∈ A <;> simp [hi]
  rw [h1] at hmul; exact hmul.unique (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)

/-- Complementary factorization of `signedRestrictedSeries`:
`signedRestrictedSeries A * signedRestrictedSeries Aᶜ = signedRestrictedSeries Set.univ`. -/
theorem signedRestrictedSeries_mul_compl (A : Set ℕ) :
    signedRestrictedSeries A * signedRestrictedSeries Aᶜ = signedRestrictedSeries Set.univ := by
  classical
  have hmul := (hasProd_signedRestrictedSeries A).mul (hasProd_signedRestrictedSeries Aᶜ)
  have h1 : (fun i : ℕ ↦
      (if i + 1 ∈ A then ∑' j : ℕ, (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j else 1) *
      (if i + 1 ∈ Aᶜ then ∑' j : ℕ, (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j else 1)) =
      fun i : ℕ ↦
        if i + 1 ∈ (Set.univ : Set ℕ) then
          ∑' j : ℕ, (-(PowerSeries.X ^ (i + 1) : ℤ⟦X⟧)) ^ j
        else 1 := by
    ext1 i; by_cases hi : i + 1 ∈ A <;> simp [hi]
  rw [h1] at hmul; exact hmul.unique (hasProd_signedRestrictedSeries Set.univ)

private lemma neg_one_pow_card_eq_of_odd_multiset (s : Multiset ℕ) (hodd : ∀ a ∈ s, Odd a) :
    (-1 : ℤ) ^ s.card = (-1 : ℤ) ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Odd a := hodd a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, Odd b := fun b hb ↦ hodd b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, Multiset.sum_cons, pow_succ, pow_add, ih hs, ha.neg_one_pow, mul_comm]

private lemma hasProd_signedOddDistincts :
    HasProd (fun i : ℕ ↦
        if Odd (i + 1) then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1)
      (PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ)) := by
  have hsd := hasProd_signedDistinctSeries {k : ℕ | Odd k}
  convert hsd using 1
  ext m
  rw [PowerSeries.coeff_mk, coeff_signedDistinctSeries,
    evenDistinctCount_sub_oddDistinctCount_eq_sum]
  have hset : distinctFinset {k : ℕ | Odd k} m = Nat.Partition.oddDistincts m := by
    ext p; simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.distincts,
      Nat.Partition.restricted, Nat.not_even_iff_odd]
  rw [hset]
  calc
    (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ)
      = ∑ _p ∈ Nat.Partition.oddDistincts m, (-1 : ℤ) ^ m := by simp [mul_comm]
    _ = ∑ p ∈ Nat.Partition.oddDistincts m, (-1 : ℤ) ^ p.parts.card := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hodd : ∀ a ∈ p.parts, Odd a := fun a ha ↦ by
          have hp_odds : p ∈ Nat.Partition.odds m := (Finset.mem_inter.mp hp).1
          rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter] at hp_odds
          exact Nat.not_even_iff_odd.mp (hp_odds.2 a ha)
        simpa [p.parts_sum] using (neg_one_pow_card_eq_of_odd_multiset p.parts hodd).symm

/-- Euler's partition theorem in signed form:
$\sum_{m=0}^{\infty} (p^e(m) - p^o(m)) X^m = \sum_{m=0}^{\infty} (-1)^m o(m) X^m$, where $o(m)$ is
the number of odd distinct partitions of `m`. -/
theorem signedRestrictedSeries_univ_eq_alternatingOddDistincts :
    signedRestrictedSeries Set.univ =
      PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ) := by
  classical
  have hmul_rhs :
      distinctSeries Set.univ *
        (PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ)) = 1 := by
    have hodd_prod :
        distinctSeries Set.univ = PowerSeries.mk fun m ↦ (#(Nat.Partition.odds m) : ℤ) := by
      ext m
      rw [coeff_distinctSeries, PowerSeries.coeff_mk, distinctCount_univ,
        Nat.Partition.card_odds_eq_card_distincts]
    have hodd_hasProd :
        HasProd (fun i : ℕ ↦
            if ¬ Even (i + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1)
          (distinctSeries Set.univ) := by
      rw [hodd_prod]; exact Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (¬ Even ·)
    have hmul := hodd_hasProd.mul hasProd_signedOddDistincts
    have h1 : (fun i : ℕ ↦
        (if ¬ Even (i + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) *
        (if Odd (i + 1) then (1 : ℤ⟦X⟧) - PowerSeries.X ^ (i + 1) else 1)) =
        fun _ ↦ (1 : ℤ⟦X⟧) := by
      ext1 i; by_cases h : Odd (i + 1)
      · have hne : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr h
        simp only [hne, h, ↓reduceIte]; simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      · have he : Even (i + 1) := by simpa [Nat.not_even_iff_odd] using h
        simp [he, h]
    rw [h1] at hmul; exact hmul.unique hasProd_one
  calc
    signedRestrictedSeries Set.univ
      = 1 * signedRestrictedSeries Set.univ := (one_mul _).symm
    _ = (distinctSeries Set.univ *
          (PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ))) *
          signedRestrictedSeries Set.univ := by rw [hmul_rhs]
    _ = (distinctSeries Set.univ * signedRestrictedSeries Set.univ) *
          (PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ)) := by ring
    _ = PowerSeries.mk fun m ↦ (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ) := by
        rw [distinctSeries_mul_signedRestrictedSeries, one_mul]

/-- Coefficient extraction of `signedRestrictedSeries_univ_eq_alternatingOddDistincts`:
$p^e(m) - p^o(m) = (-1)^m o(m)$. -/
theorem evenRestrictedCount_sub_oddRestrictedCount_univ (m : ℕ) :
    (evenRestrictedCount Set.univ m : ℤ) - (oddRestrictedCount Set.univ m : ℤ) =
      (-1 : ℤ) ^ m * (#(Nat.Partition.oddDistincts m) : ℤ) := by
  simpa using congrArg (PowerSeries.coeff m) signedRestrictedSeries_univ_eq_alternatingOddDistincts

/-- Coefficient extraction of Euler's pentagonal number theorem:
$q^e(m) - q^o(m) = \omega(m)$. -/
theorem evenDistinctCount_sub_oddDistinctCount_univ (m : ℕ) :
    (evenDistinctCount Set.univ m : ℤ) - (oddDistinctCount Set.univ m : ℤ) =
      pentagonalCoeff m := by
  rw [pentagonalCoeff_def]
  simpa using congrArg (PowerSeries.coeff m) signedDistinctSeries_univ_eq_pentagonalSeries

/-- Single-element deletion identity for `restrictedSeries`: for `s ∈ A` with `0 < s`,
`restrictedSeries A * (1 - X^s) = restrictedSeries (A \ {s})`. -/
theorem restrictedSeries_mul_one_sub_X_pow {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    restrictedSeries A * (1 - PowerSeries.X ^ s) = restrictedSeries (A \ {s}) := by
  have hdisj : Disjoint ((A \ {s}) \ {0}) (({s} : Set ℕ) \ {0}) := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, hxs⟩, _⟩ ⟨hx, _⟩; exact hxs hx
  have hunion : (A \ {s}) ∪ {s} = A := Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hs)
  have hconv : restrictedSeries A = restrictedSeries (A \ {s}) * restrictedSeries {s} := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_restrictedSeries]
    have hcount := restrictedCount_union_eq_sum hdisj n; rw [hunion] at hcount
    rw [hcount, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Nat.cast_mul _ _
  have hsing : restrictedSeries {s} * (1 - PowerSeries.X ^ s) = 1 := by
    ext n
    rw [coeff_mul_one_sub_X_pow, PowerSeries.coeff_one, coeff_restrictedSeries,
      restrictedCount_singleton (Nat.succ_le_of_lt hs0) n]
    by_cases hsn : s ≤ n
    · rw [ite_eq_left hsn, coeff_restrictedSeries,
        restrictedCount_singleton (Nat.succ_le_of_lt hs0) (n - s), ite_eq_right (by omega : n ≠ 0)]
      by_cases hdvd : s ∣ n
      · simp [hdvd, (Nat.dvd_sub_iff_left hsn (dvd_refl s)).mpr hdvd]
      · have hdvd' : ¬ s ∣ n - s := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hsn (dvd_refl s)).mp h)
        simp [hdvd, hdvd']
    · rw [ite_eq_right hsn, sub_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hndvd : ¬ s ∣ n := fun h ↦ hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
        simp [hn0, hndvd]
  calc
    restrictedSeries A * (1 - PowerSeries.X ^ s)
      = restrictedSeries (A \ {s}) * (restrictedSeries {s} * (1 - PowerSeries.X ^ s)) := by
        rw [hconv, mul_assoc]
    _ = restrictedSeries (A \ {s}) := by rw [hsing, mul_one]

/-- Single-element deletion identity for `distinctSeries`: for `s ∈ A` with `0 < s`,
`distinctSeries A = (1 + X^s) * distinctSeries (A \ {s})`. -/
theorem distinctSeries_eq_one_add_X_pow_mul {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    distinctSeries A = (1 + PowerSeries.X ^ s) * distinctSeries (A \ {s}) := by
  ext n
  rw [coeff_distinctSeries, coeff_one_add_X_pow_mul, coeff_distinctSeries]
  have hsplit :
      ((distinctFinset A n).filter fun p ↦ s ∉ p.parts).card +
        ((distinctFinset A n).filter fun p ↦ s ∈ p.parts).card = (distinctFinset A n).card := by
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hno :
      (distinctFinset A n).filter (fun p ↦ s ∉ p.parts) = distinctFinset (A \ {s}) n := by
    ext p
    simp only [Finset.mem_filter, mem_distinctFinset, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hpA, hpnd⟩, hnot⟩ ↦ ⟨fun a ha ↦ ⟨hpA a ha, fun heq ↦ hnot (heq ▸ ha)⟩, hpnd⟩,
      fun ⟨hpA, hpnd⟩ ↦ ⟨⟨fun a ha ↦ (hpA a ha).1, hpnd⟩, fun hmem ↦ (hpA s hmem).2 rfl⟩⟩
  have hyes :
      ((distinctFinset A n).filter fun p ↦ s ∈ p.parts).card = partCountDistinct A s n := by
    rw [partCountDistinct_def]
    calc
      ((distinctFinset A n).filter fun p ↦ s ∈ p.parts).card
        = ∑ p ∈ distinctFinset A n, if s ∈ p.parts then 1 else 0 := by simp
      _ = ∑ p ∈ distinctFinset A n, p.parts.count s :=
          Finset.sum_congr rfl fun p hp ↦ by
            by_cases hsp : s ∈ p.parts
            · simp [hsp, Multiset.count_eq_one_of_mem (mem_distinctFinset.mp hp).2 hsp]
            · simp [hsp]
  rw [distinctCount_def, ← hsplit, hno, hyes, ← distinctCount_def,
    partCountDistinct_eq_distinctCount_sdiff hs hs0 n]
  split_ifs with hsn
  · rw [coeff_distinctSeries]; push_cast; rfl
  · simp

/-! ### Formal generating function identities for `N_A^p` and `N_A^q` -/

private lemma partCountSeries_mul_one_sub_X_pow_eq {A : Set ℕ} {b : ℕ} (hb : b ∈ A) (hb0 : 0 < b) :
    partCountSeries A b * (1 - PowerSeries.X ^ b) =
      PowerSeries.X ^ b * restrictedSeries A := by
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n (partCountSeries A b * (1 - PowerSeries.X ^ b)) =
        ∑ k ∈ Finset.Icc 1 (n / b), (restrictedCount (A \ {b}) (n - k * b) : ℤ) := by
    intro n
    rw [coeff_mul_one_sub_X_pow, coeff_partCountSeries,
      partCount_eq_sum_restrictedCount_sdiff hb hb0 n, Nat.cast_sum]
    by_cases hbn : b ≤ n
    · rw [ite_eq_left hbn, coeff_partCountSeries,
        partCount_eq_sum_restrictedCount_sdiff hb hb0 (n - b), Nat.cast_sum,
        sum_Icc_one_div_succ hb0 hbn, sum_Icc_one_div_succ hb0 hbn, one_mul, one_mul]
      have hdiff :
          (∑ k ∈ Finset.Icc 1 ((n - b) / b),
              (((k + 1) * restrictedCount (A \ {b}) (n - (k + 1) * b) : ℕ) : ℤ)) -
            (∑ k ∈ Finset.Icc 1 ((n - b) / b),
              ((k * restrictedCount (A \ {b}) (n - b - k * b) : ℕ) : ℤ)) =
            ∑ k ∈ Finset.Icc 1 ((n - b) / b),
              (restrictedCount (A \ {b}) (n - (k + 1) * b) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show n - b - k * b = n - (k + 1) * b by rw [Nat.sub_sub, add_mul, one_mul, add_comm]]
        push_cast; ring
      linarith
    · rw [ite_eq_right hbn, sub_zero]; simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge hbn)]
  have hstep :
      partCountSeries A b * (1 - PowerSeries.X ^ b) ^ 2 =
        PowerSeries.X ^ b * restrictedSeries (A \ {b}) := by
    ext n
    rw [sq, ← mul_assoc, coeff_mul_one_sub_X_pow, hcoeff n, PowerSeries.coeff_X_pow_mul']
    by_cases hbn : b ≤ n
    · rw [ite_eq_left hbn, hcoeff (n - b), ite_eq_left hbn, coeff_restrictedSeries,
        sum_Icc_one_div_succ hb0 hbn, one_mul]
      have hshift :
          ∑ k ∈ Finset.Icc 1 ((n - b) / b), (restrictedCount (A \ {b}) (n - b - k * b) : ℤ) =
            ∑ k ∈ Finset.Icc 1 ((n - b) / b), (restrictedCount (A \ {b}) (n - (k + 1) * b) : ℤ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_sub, add_mul, one_mul, add_comm]
      rw [hshift]; ring
    · rw [ite_eq_right hbn, ite_eq_right hbn, sub_zero]
      simp [Nat.div_eq_of_lt (Nat.lt_of_not_ge hbn)]
  have h1sub_ne : (1 - PowerSeries.X ^ b : ℤ⟦X⟧) ≠ 0 := by
    intro h0; have h := congrArg PowerSeries.constantCoeff h0; simp [hb0.ne'] at h
  apply mul_right_cancel₀ h1sub_ne
  calc
    partCountSeries A b * (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ b)
      = partCountSeries A b * (1 - PowerSeries.X ^ b) ^ 2 := by rw [sq, mul_assoc]
    _ = PowerSeries.X ^ b * restrictedSeries (A \ {b}) := hstep
    _ = PowerSeries.X ^ b * (restrictedSeries A * (1 - PowerSeries.X ^ b)) := by
        rw [restrictedSeries_mul_one_sub_X_pow hb hb0]
    _ = PowerSeries.X ^ b * restrictedSeries A * (1 - PowerSeries.X ^ b) := by rw [mul_assoc]

private lemma coeff_partCountSeries_eq_sum {A : Set ℕ} {b : ℕ} (hb : b ∈ A) (hb0 : 0 < b)
    (n : ℕ) :
    (partCount A b n : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n / b), (restrictedCount A (n - k * b) : ℤ) := by
  simpa using coeff_eq_sum_of_mul_one_sub_X_pow hb0 (partCountSeries_mul_one_sub_X_pow_eq hb hb0) n

/-- Formal generating function of `N_A^p`:
$\sum_{n=0}^{\infty} N_A^p(n) X^n = \left(\sum_{n=0}^{\infty} p_A(n) X^n\right)
\left(\sum_{n=0}^{\infty} \tau_A(n) X^n\right)$. -/
theorem numPartsSeries_eq_restrictedSeries_mul_tauSeries (A : Set ℕ) :
    numPartsSeries A = restrictedSeries A * tauSeries A := by
  classical
  ext n
  rw [coeff_numPartsSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_restrictedSeries, coeff_tauSeries]
  rw [sum_range_succ_mul_eq_Icc (fun k ↦ (restrictedCount A k : ℤ)) (fun m ↦ (tauOn A m : ℤ))
    (by simp), ← sum_partCount_eq_numParts A n, Nat.cast_sum]
  have hlhs :
      ∑ b ∈ Finset.Icc 1 n, (partCount A b n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n,
          if b ∈ A then ∑ k ∈ Finset.Icc 1 (n / b), (1 : ℤ) * (restrictedCount A (n - k * b) : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with hbA
    · simpa [one_mul] using coeff_partCountSeries_eq_sum hbA (Finset.mem_Icc.mp hb).1 n
    · simp [partCount_eq_zero_of_notMem hbA n]
  rw [hlhs, sum_Icc_div_eq_convolution A (fun _ _ ↦ 1) (fun k ↦ (restrictedCount A k : ℤ)) n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tauOn_def, Nat.cast_sum]
  exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by by_cases hbA : b ∈ A <;> simp [hbA])

private lemma partCountDistinctSeries_mul_one_add_X_pow_eq {A : Set ℕ} {b : ℕ} (hb : b ∈ A)
    (hb0 : 0 < b) :
    (1 + PowerSeries.X ^ b) * partCountDistinctSeries A b =
      PowerSeries.X ^ b * distinctSeries A := by
  have hstep : partCountDistinctSeries A b = PowerSeries.X ^ b * distinctSeries (A \ {b}) := by
    ext n
    rw [coeff_partCountDistinctSeries, PowerSeries.coeff_X_pow_mul',
      partCountDistinct_eq_distinctCount_sdiff hb hb0 n]
    split_ifs <;> simp
  rw [hstep, ← mul_assoc, mul_comm (1 + PowerSeries.X ^ b) (PowerSeries.X ^ b), mul_assoc,
    ← distinctSeries_eq_one_add_X_pow_mul hb hb0]

private lemma coeff_partCountDistinctSeries_eq_sum {A : Set ℕ} {b : ℕ} (hb : b ∈ A) (hb0 : 0 < b)
    (n : ℕ) :
    (partCountDistinct A b n : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n / b), (-1 : ℤ) ^ (k - 1) * (distinctCount A (n - k * b) : ℤ) := by
  simpa using coeff_eq_alt_sum_of_one_add_X_pow_mul hb0
    (partCountDistinctSeries_mul_one_add_X_pow_eq hb hb0) n

/-- Formal generating function of `N_A^q`:
$\sum_{n=0}^{\infty} N_A^q(n) X^n = \left(\sum_{n=0}^{\infty} q_A(n) X^n\right)
\left(\sum_{n=0}^{\infty} \tau_A^s(n) X^n\right)$. -/
theorem numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries (A : Set ℕ) :
    numPartsDistinctSeries A = distinctSeries A * tauSignedSeries A := by
  classical
  ext n
  rw [coeff_numPartsDistinctSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_distinctSeries, coeff_tauSignedSeries]
  rw [sum_range_succ_mul_eq_Icc (fun k ↦ (distinctCount A k : ℤ)) (tauSignedOn A) (by simp),
    ← sum_partCountDistinct_eq_numPartsDistinct A n, Nat.cast_sum]
  have hlhs :
      ∑ b ∈ Finset.Icc 1 n, (partCountDistinct A b n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n,
          if b ∈ A then
            ∑ k ∈ Finset.Icc 1 (n / b), (-1 : ℤ) ^ (k - 1) * (distinctCount A (n - k * b) : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with hbA
    · exact coeff_partCountDistinctSeries_eq_sum hbA (Finset.mem_Icc.mp hb).1 n
    · simp [partCountDistinct_eq_zero_of_notMem hbA n]
  rw [hlhs, sum_Icc_div_eq_convolution A (fun _ k ↦ (-1 : ℤ) ^ (k - 1))
    (fun k ↦ (distinctCount A k : ℤ)) n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tauSignedOn_def]

/-- Inversion identity for `numPartsSeries`:
`numPartsSeries A * signedDistinctSeries A = tauSeries A`. -/
theorem numPartsSeries_mul_signedDistinctSeries (A : Set ℕ) :
    numPartsSeries A * signedDistinctSeries A = tauSeries A := by
  calc
    numPartsSeries A * signedDistinctSeries A
      = (restrictedSeries A * tauSeries A) * signedDistinctSeries A := by
        rw [numPartsSeries_eq_restrictedSeries_mul_tauSeries]
    _ = (restrictedSeries A * signedDistinctSeries A) * tauSeries A := by ring
    _ = tauSeries A := by rw [restrictedSeries_mul_signedDistinctSeries, one_mul]

/-- Inversion identity for `numPartsDistinctSeries`:
`numPartsDistinctSeries A * signedRestrictedSeries A = tauSignedSeries A`. -/
theorem numPartsDistinctSeries_mul_signedRestrictedSeries (A : Set ℕ) :
    numPartsDistinctSeries A * signedRestrictedSeries A = tauSignedSeries A := by
  calc
    numPartsDistinctSeries A * signedRestrictedSeries A
      = (distinctSeries A * tauSignedSeries A) * signedRestrictedSeries A := by
        rw [numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries]
    _ = (distinctSeries A * signedRestrictedSeries A) * tauSignedSeries A := by ring
    _ = tauSignedSeries A := by rw [distinctSeries_mul_signedRestrictedSeries, one_mul]

/-- Euler-type product identity for `numPartsSeries`:
`numPartsSeries A * PowerSeries.pentagonalSeries ℤ = tauSeries A * signedDistinctSeries Aᶜ`. -/
theorem numPartsSeries_mul_pentagonalSeries (A : Set ℕ) :
    numPartsSeries A * PowerSeries.pentagonalSeries ℤ =
      tauSeries A * signedDistinctSeries Aᶜ := by
  calc
    numPartsSeries A * PowerSeries.pentagonalSeries ℤ
      = numPartsSeries A * (signedDistinctSeries A * signedDistinctSeries Aᶜ) := by
        rw [signedDistinctSeries_mul_compl]
    _ = (numPartsSeries A * signedDistinctSeries A) * signedDistinctSeries Aᶜ := by rw [mul_assoc]
    _ = tauSeries A * signedDistinctSeries Aᶜ := by rw [numPartsSeries_mul_signedDistinctSeries]

/-- Product identity for `numPartsDistinctSeries` with `signedRestrictedSeries Set.univ`:
`numPartsDistinctSeries A * signedRestrictedSeries Set.univ =`
`tauSignedSeries A * signedRestrictedSeries Aᶜ`. -/
theorem numPartsDistinctSeries_mul_signedRestrictedSeries_univ (A : Set ℕ) :
    numPartsDistinctSeries A * signedRestrictedSeries Set.univ =
      tauSignedSeries A * signedRestrictedSeries Aᶜ := by
  calc
    numPartsDistinctSeries A * signedRestrictedSeries Set.univ
      = numPartsDistinctSeries A * (signedRestrictedSeries A * signedRestrictedSeries Aᶜ) := by
        rw [signedRestrictedSeries_mul_compl]
    _ = (numPartsDistinctSeries A * signedRestrictedSeries A) * signedRestrictedSeries Aᶜ := by
        rw [mul_assoc]
    _ = tauSignedSeries A * signedRestrictedSeries Aᶜ := by
        rw [numPartsDistinctSeries_mul_signedRestrictedSeries]

/-! ### Logarithmic differentiation in `ℤ⟦X⟧` -/

private lemma coeff_X_mul_derivative (f : ℤ⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative f) =
      (n : ℤ) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma sum_Icc_mul_count_parts {n : ℕ} (p : Nat.Partition n) :
    ∑ b ∈ Finset.Icc 1 n, b * p.parts.count b = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun b hb ↦ by
    rw [Multiset.mem_toFinset] at hb
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hb, p.le_of_mem_parts hb⟩
  calc
    ∑ b ∈ Finset.Icc 1 n, b * p.parts.count b
      = ∑ b ∈ p.parts.toFinset, b * p.parts.count b := by
        symm; refine Finset.sum_subset hsub fun b _ hb ↦ ?_
        rw [Multiset.mem_toFinset] at hb; simp [Multiset.count_eq_zero.mpr hb]
    _ = ∑ b ∈ p.parts.toFinset, p.parts.count b * b := Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

private lemma mul_card_eq_sum_weighted_count {n : ℕ} (S : Finset (Nat.Partition n)) :
    n * S.card = ∑ b ∈ Finset.Icc 1 n, b * ∑ p ∈ S, p.parts.count b := by
  calc
    n * S.card = ∑ _p ∈ S, n := by simp [mul_comm]
    _ = ∑ p ∈ S, ∑ b ∈ Finset.Icc 1 n, b * p.parts.count b :=
        Finset.sum_congr rfl fun p _ ↦ (sum_Icc_mul_count_parts p).symm
    _ = ∑ b ∈ Finset.Icc 1 n, ∑ p ∈ S, b * p.parts.count b := Finset.sum_comm
    _ = ∑ b ∈ Finset.Icc 1 n, b * ∑ p ∈ S, p.parts.count b :=
        Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

/-- Logarithmic derivative of `restrictedSeries A`:
$X \frac{d}{dX} p_A(X) = p_A(X) \sigma_A(X)$. -/
theorem X_mul_derivative_restrictedSeries (A : Set ℕ) :
    PowerSeries.X * PowerSeries.derivative (restrictedSeries A) =
      restrictedSeries A * sigmaSeries A := by
  classical
  ext n
  rw [coeff_X_mul_derivative, coeff_restrictedSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_restrictedSeries, coeff_sigmaSeries]
  rw [sum_range_succ_mul_eq_Icc (fun k ↦ (restrictedCount A k : ℤ)) (fun m ↦ (sigmaOn A m : ℤ))
    (by simp)]
  have hsum_parts :
      (n : ℤ) * (restrictedCount A n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n, (b : ℤ) * (partCount A b n : ℤ) := by
    rw [← card_restrictedFinset]
    simpa [partCount_def] using congrArg (Nat.cast (R := ℤ))
      (mul_card_eq_sum_weighted_count (restrictedFinset A n))
  rw [hsum_parts]
  have hlhs :
      ∑ b ∈ Finset.Icc 1 n, (b : ℤ) * (partCount A b n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n,
          if b ∈ A then
            ∑ k ∈ Finset.Icc 1 (n / b), (b : ℤ) * (restrictedCount A (n - k * b) : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with hbA
    · rw [coeff_partCountSeries_eq_sum hbA (Finset.mem_Icc.mp hb).1 n, Finset.mul_sum]
    · simp [partCount_eq_zero_of_notMem hbA n]
  rw [hlhs, sum_Icc_div_eq_convolution A (fun b _ ↦ (b : ℤ)) (fun k ↦ (restrictedCount A k : ℤ)) n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sigmaOn_def, Nat.cast_sum]
  exact congrArg _ (Finset.sum_congr rfl fun b _ ↦ by by_cases hbA : b ∈ A <;> simp [hbA])

/-- Logarithmic derivative of `distinctSeries A`:
$X \frac{d}{dX} q_A(X) = q_A(X) \sigma_A^s(X)$. -/
theorem X_mul_derivative_distinctSeries (A : Set ℕ) :
    PowerSeries.X * PowerSeries.derivative (distinctSeries A) =
      distinctSeries A * sigmaSignedSeries A := by
  classical
  ext n
  rw [coeff_X_mul_derivative, coeff_distinctSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_distinctSeries, coeff_sigmaSignedSeries]
  rw [sum_range_succ_mul_eq_Icc (fun k ↦ (distinctCount A k : ℤ)) (sigmaSignedOn A) (by simp)]
  have hsum_parts :
      (n : ℤ) * (distinctCount A n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n, (b : ℤ) * (partCountDistinct A b n : ℤ) := by
    rw [distinctCount_def]
    simpa [partCountDistinct_def] using congrArg (Nat.cast (R := ℤ))
      (mul_card_eq_sum_weighted_count (distinctFinset A n))
  rw [hsum_parts]
  have hlhs :
      ∑ b ∈ Finset.Icc 1 n, (b : ℤ) * (partCountDistinct A b n : ℤ) =
        ∑ b ∈ Finset.Icc 1 n,
          if b ∈ A then
            ∑ k ∈ Finset.Icc 1 (n / b),
              ((-1 : ℤ) ^ (k - 1) * (b : ℤ)) * (distinctCount A (n - k * b) : ℤ)
          else 0 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    split_ifs with hbA
    · rw [coeff_partCountDistinctSeries_eq_sum hbA (Finset.mem_Icc.mp hb).1 n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [partCountDistinct_eq_zero_of_notMem hbA n]
  rw [hlhs, sum_Icc_div_eq_convolution A (fun b k ↦ (-1 : ℤ) ^ (k - 1) * (b : ℤ))
    (fun k ↦ (distinctCount A k : ℤ)) n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sigmaSignedOn_def]

/-- Formal derivative identity for `numPartsSeries A`:
$X (N_A^p)'(X) = N_A^p(X) \sigma_A(X) + X \tau_A'(X) p_A(X)$. -/
theorem X_mul_derivative_numPartsSeries (A : Set ℕ) :
    PowerSeries.X * PowerSeries.derivative (numPartsSeries A) =
      numPartsSeries A * sigmaSeries A +
        PowerSeries.X * PowerSeries.derivative (tauSeries A) * restrictedSeries A := by
  rw [numPartsSeries_eq_restrictedSeries_mul_tauSeries, Derivation.leibniz]
  simp only [smul_eq_mul]
  calc
    PowerSeries.X *
        (restrictedSeries A * PowerSeries.derivative (tauSeries A) +
          tauSeries A * PowerSeries.derivative (restrictedSeries A))
      = (PowerSeries.X * PowerSeries.derivative (restrictedSeries A)) * tauSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSeries A) * restrictedSeries A := by ring
    _ = (restrictedSeries A * sigmaSeries A) * tauSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSeries A) * restrictedSeries A := by
        rw [X_mul_derivative_restrictedSeries]
    _ = restrictedSeries A * tauSeries A * sigmaSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSeries A) * restrictedSeries A := by ring

/-- Formal derivative identity for `numPartsDistinctSeries A`:
$X (N_A^q)'(X) = N_A^q(X) \sigma_A^s(X) + X (\tau_A^s)'(X) q_A(X)$. -/
theorem X_mul_derivative_numPartsDistinctSeries (A : Set ℕ) :
    PowerSeries.X * PowerSeries.derivative (numPartsDistinctSeries A) =
      numPartsDistinctSeries A * sigmaSignedSeries A +
        PowerSeries.X * PowerSeries.derivative (tauSignedSeries A) * distinctSeries A := by
  rw [numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries, Derivation.leibniz]
  simp only [smul_eq_mul]
  calc
    PowerSeries.X *
        (distinctSeries A * PowerSeries.derivative (tauSignedSeries A) +
          tauSignedSeries A * PowerSeries.derivative (distinctSeries A))
      = (PowerSeries.X * PowerSeries.derivative (distinctSeries A)) * tauSignedSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSignedSeries A) * distinctSeries A := by ring
    _ = (distinctSeries A * sigmaSignedSeries A) * tauSignedSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSignedSeries A) * distinctSeries A := by
        rw [X_mul_derivative_distinctSeries]
    _ = distinctSeries A * tauSignedSeries A * sigmaSignedSeries A +
          PowerSeries.X * PowerSeries.derivative (tauSignedSeries A) * distinctSeries A := by ring

/-! ### Recurrence identities over `A` -/

private lemma sum_divisors_sdiff_singleton {A : Set ℕ} {s : ℕ} [DecidablePred (· ∈ A)]
    (hs : s ∈ A) (f : ℕ → ℤ) (n : ℕ) :
    ∑ a ∈ n.divisors, (if a ∈ A then f a else 0) =
      (∑ a ∈ n.divisors, (if a ∈ A \ {s} then f a else 0)) +
        if s ∣ n ∧ n ≠ 0 then f s else 0 := by
  by_cases hmem : s ∈ n.divisors
  · have hdvd : s ∣ n ∧ n ≠ 0 := Nat.mem_divisors.mp hmem
    rw [ite_eq_left hdvd, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    simp only [hs, ↓reduceIte, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
      zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ s := (Finset.mem_erase.mp ha).1
    simp [hne]
  · rw [ite_eq_right (fun h ↦ hmem (Nat.mem_divisors.mpr h)), add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ s := fun heq ↦ hmem (heq ▸ ha)
    simp [hne]

private lemma tauSeries_sdiff_singleton {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    tauSeries A = tauSeries (A \ {s}) + PowerSeries.X ^ s * restrictedSeries {s} := by
  classical
  ext n
  rw [map_add, coeff_tauSeries, coeff_tauSeries, PowerSeries.coeff_X_pow_mul', tauOn_def, tauOn_def,
    Nat.cast_sum, Nat.cast_sum]
  have h1 :
      ∑ a ∈ n.divisors, ((@ite ℕ (a ∈ A) (Classical.propDecidable _) 1 0 : ℕ) : ℤ) =
        ∑ a ∈ n.divisors, (if a ∈ A then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]
  have h2 :
      ∑ a ∈ n.divisors, ((@ite ℕ (a ∈ A \ {s}) (Classical.propDecidable _) 1 0 : ℕ) : ℤ) =
        ∑ a ∈ n.divisors, (if a ∈ A \ {s} then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A \ {s} <;> simp [ha]
  rw [h1, h2, sum_divisors_sdiff_singleton hs (fun _ ↦ 1) n]
  congr 1
  by_cases hsn : s ≤ n
  · rw [ite_eq_left hsn, coeff_restrictedSeries,
      restrictedCount_singleton (Nat.succ_le_of_lt hs0) (n - s)]
    have hn0 : n ≠ 0 := by omega
    by_cases hdvd : s ∣ n
    · simp [hdvd, (Nat.dvd_sub_iff_left hsn (dvd_refl s)).mpr hdvd, hn0]
    · have hdvd' : ¬ s ∣ n - s := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hsn (dvd_refl s)).mp h)
      simp [hdvd, hdvd']
  · rw [ite_eq_right hsn]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hndvd : ¬ s ∣ n := fun h ↦ hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndvd]

private lemma tauSignedSeries_sdiff_singleton {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    tauSignedSeries A = tauSignedSeries (A \ {s}) + PowerSeries.X ^ s * altPowSeries s := by
  classical
  ext n
  rw [map_add, coeff_tauSignedSeries, coeff_tauSignedSeries, PowerSeries.coeff_X_pow_mul',
    tauSignedOn_def, tauSignedOn_def]
  have h1 :
      ∑ a ∈ n.divisors, @ite ℤ (a ∈ A) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1)) 0 =
        ∑ a ∈ n.divisors, (if a ∈ A then (-1 : ℤ) ^ (n / a - 1) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]
  have h2 :
      ∑ a ∈ n.divisors,
          @ite ℤ (a ∈ A \ {s}) (Classical.propDecidable _) ((-1 : ℤ) ^ (n / a - 1)) 0 =
        ∑ a ∈ n.divisors, (if a ∈ A \ {s} then (-1 : ℤ) ^ (n / a - 1) else 0) :=
    Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A \ {s} <;> simp [ha]
  rw [h1, h2, sum_divisors_sdiff_singleton hs (fun a ↦ (-1 : ℤ) ^ (n / a - 1)) n]
  congr 1
  by_cases hsn : s ≤ n
  · rw [ite_eq_left hsn, coeff_altPowSeries, ite_eq_right hs0.ne']
    have hn0 : n ≠ 0 := by omega
    by_cases hdvd : s ∣ n
    · have hdvd' : s ∣ n - s := (Nat.dvd_sub_iff_left hsn (dvd_refl s)).mpr hdvd
      rw [ite_eq_left hdvd', ite_eq_left ⟨hdvd, hn0⟩, Nat.div_eq_sub_div hs0 hsn,
        Nat.add_sub_cancel]
    · have hdvd' : ¬ s ∣ n - s := fun h ↦ hdvd ((Nat.dvd_sub_iff_left hsn (dvd_refl s)).mp h)
      simp [hdvd, hdvd']
  · rw [ite_eq_right hsn]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hndvd : ¬ s ∣ n := fun h ↦ hsn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hndvd]

private lemma restrictedSeries_sdiff_mul_singleton {A : Set ℕ} {s : ℕ} (hs : s ∈ A)
    (hs0 : 0 < s) :
    restrictedSeries (A \ {s}) * restrictedSeries {s} = restrictedSeries A := by
  have h1sub_ne : (1 - PowerSeries.X ^ s : ℤ⟦X⟧) ≠ 0 := by
    intro h0; have h := congrArg PowerSeries.constantCoeff h0; simp [hs0.ne'] at h
  apply mul_right_cancel₀ h1sub_ne
  rw [restrictedSeries_mul_one_sub_X_pow hs hs0, mul_assoc]
  have hsing : restrictedSeries {s} * (1 - PowerSeries.X ^ s) = 1 := by
    have h := restrictedSeries_mul_one_sub_X_pow (A := {s}) (Set.mem_singleton s) hs0
    simpa [sdiff_self, restrictedSeries_def] using h.trans (by ext n; simp [PowerSeries.coeff_one])
  rw [hsing, mul_one]

/-- Single-element recurrence over `A` for `numPartsSeries`: for `s ∈ A` with `0 < s`,
`numPartsSeries A * (1 - X^s) = X^s * restrictedSeries A + numPartsSeries (A \ {s})`. -/
theorem numPartsSeries_mul_one_sub_X_pow {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    numPartsSeries A * (1 - PowerSeries.X ^ s) =
      PowerSeries.X ^ s * restrictedSeries A + numPartsSeries (A \ {s}) := by
  calc
    numPartsSeries A * (1 - PowerSeries.X ^ s)
      = restrictedSeries A * tauSeries A * (1 - PowerSeries.X ^ s) := by
        rw [numPartsSeries_eq_restrictedSeries_mul_tauSeries]
    _ = restrictedSeries A * (1 - PowerSeries.X ^ s) * tauSeries A := by ring
    _ = restrictedSeries (A \ {s}) *
          (tauSeries (A \ {s}) + PowerSeries.X ^ s * restrictedSeries {s}) := by
        rw [restrictedSeries_mul_one_sub_X_pow hs hs0, tauSeries_sdiff_singleton hs hs0]
    _ = PowerSeries.X ^ s * (restrictedSeries (A \ {s}) * restrictedSeries {s}) +
          restrictedSeries (A \ {s}) * tauSeries (A \ {s}) := by ring
    _ = PowerSeries.X ^ s * restrictedSeries A + numPartsSeries (A \ {s}) := by
        rw [restrictedSeries_sdiff_mul_singleton hs hs0,
          ← numPartsSeries_eq_restrictedSeries_mul_tauSeries]

/-- Single-element recurrence over `A` for `numPartsDistinctSeries`: for `s ∈ A` with `0 < s`,
`numPartsDistinctSeries A =`
`(1 + X^s) * numPartsDistinctSeries (A \ {s}) + X^s * distinctSeries (A \ {s})`. -/
theorem numPartsDistinctSeries_eq_one_add_X_pow_mul {A : Set ℕ} {s : ℕ} (hs : s ∈ A)
    (hs0 : 0 < s) :
    numPartsDistinctSeries A =
      (1 + PowerSeries.X ^ s) * numPartsDistinctSeries (A \ {s}) +
        PowerSeries.X ^ s * distinctSeries (A \ {s}) := by
  calc
    numPartsDistinctSeries A
      = distinctSeries A * tauSignedSeries A :=
        numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries A
    _ = (1 + PowerSeries.X ^ s) * distinctSeries (A \ {s}) *
          (tauSignedSeries (A \ {s}) + PowerSeries.X ^ s * altPowSeries s) := by
        rw [distinctSeries_eq_one_add_X_pow_mul hs hs0, tauSignedSeries_sdiff_singleton hs hs0]
    _ = (1 + PowerSeries.X ^ s) * (distinctSeries (A \ {s}) * tauSignedSeries (A \ {s})) +
          PowerSeries.X ^ s * ((1 + PowerSeries.X ^ s) * altPowSeries s) *
            distinctSeries (A \ {s}) := by ring
    _ = (1 + PowerSeries.X ^ s) * numPartsDistinctSeries (A \ {s}) +
          PowerSeries.X ^ s * distinctSeries (A \ {s}) := by
        rw [← numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries,
          one_add_X_pow_mul_altPowSeries hs0, mul_one]

/-- Divided form of the single-element recurrence over `A` for `numPartsDistinctSeries`:
`altPowSeries s * numPartsDistinctSeries A =`
`numPartsDistinctSeries (A \ {s}) + X^s * altPowSeries s * distinctSeries (A \ {s})`. -/
theorem altPowSeries_mul_numPartsDistinctSeries {A : Set ℕ} {s : ℕ} (hs : s ∈ A) (hs0 : 0 < s) :
    altPowSeries s * numPartsDistinctSeries A =
      numPartsDistinctSeries (A \ {s}) +
        PowerSeries.X ^ s * altPowSeries s * distinctSeries (A \ {s}) := by
  rw [numPartsDistinctSeries_eq_one_add_X_pow_mul hs hs0, mul_add]
  calc
    altPowSeries s * ((1 + PowerSeries.X ^ s) * numPartsDistinctSeries (A \ {s})) +
        altPowSeries s * (PowerSeries.X ^ s * distinctSeries (A \ {s}))
      = (altPowSeries s * (1 + PowerSeries.X ^ s)) * numPartsDistinctSeries (A \ {s}) +
          PowerSeries.X ^ s * altPowSeries s * distinctSeries (A \ {s}) := by ring
    _ = numPartsDistinctSeries (A \ {s}) +
          PowerSeries.X ^ s * altPowSeries s * distinctSeries (A \ {s}) := by
        rw [altPowSeries_mul_one_add_X_pow hs0, one_mul]

/-! ### Carlitz composition generating series -/

/-- Formal generating series $\sum_{n=0}^{\infty} cl_A(n) X^n$ of `A`-restricted Carlitz
compositions. -/
noncomputable def carlitzSeries (A : Set ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (carlitzCount A n : ℤ)

theorem carlitzSeries_def (A : Set ℕ) :
    carlitzSeries A = PowerSeries.mk fun n ↦ (carlitzCount A n : ℤ) := rfl

@[simp, grind =] theorem coeff_carlitzSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (carlitzSeries A) = (carlitzCount A n : ℤ) := PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_carlitzSeries (A : Set ℕ) :
    PowerSeries.constantCoeff (carlitzSeries A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_carlitzSeries]; simp

@[simp, grind =] theorem carlitzSeries_diff_zero (A : Set ℕ) :
    carlitzSeries (A \ {0}) = carlitzSeries A := by ext n; simp

/-- Formal generating series of `A`-restricted Carlitz compositions starting with part `a`. -/
noncomputable def carlitzFirstSeries (A : Set ℕ) (a : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (carlitzFirstCount A a n : ℤ)

theorem carlitzFirstSeries_def (A : Set ℕ) (a : ℕ) :
    carlitzFirstSeries A a = PowerSeries.mk fun n ↦ (carlitzFirstCount A a n : ℤ) := rfl

@[simp, grind =] theorem coeff_carlitzFirstSeries (A : Set ℕ) (a n : ℕ) :
    PowerSeries.coeff n (carlitzFirstSeries A a) = (carlitzFirstCount A a n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_carlitzFirstSeries (A : Set ℕ) (a : ℕ) :
    PowerSeries.constantCoeff (carlitzFirstSeries A a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_carlitzFirstSeries]; simp

/-- Fundamental Carlitz first-part generating-series identity: for `a ∈ A` with `0 < a`,
`(1 + X^a) * carlitzFirstSeries A a = X^a * carlitzSeries A`. -/
theorem one_add_X_pow_mul_carlitzFirstSeries {A : Set ℕ} {a : ℕ} (ha : a ∈ A) (ha0 : 0 < a) :
    (1 + PowerSeries.X ^ a) * carlitzFirstSeries A a = PowerSeries.X ^ a * carlitzSeries A := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    coeff_carlitzFirstSeries]
  by_cases han : a ≤ n
  · rw [ite_eq_left han, ite_eq_left han, coeff_carlitzFirstSeries, coeff_carlitzSeries]
    exact_mod_cast carlitzFirstCount_add_self ha ha0 han
  · rw [ite_eq_right han, ite_eq_right han, add_zero]
    simp [carlitzFirstCount_eq_zero_of_lt A (Nat.lt_of_not_ge han)]

/-- Heubach--Mansour formal generating-function identity for Carlitz compositions:
`carlitzSeries A * (1 - tauSignedSeries A) = 1`. -/
theorem carlitzSeries_mul_one_sub_tauSignedSeries (A : Set ℕ) :
    carlitzSeries A * (1 - tauSignedSeries A) = 1 := by
  classical
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, coeff_carlitzSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_carlitzSeries, coeff_tauSignedSeries]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ite_eq_right hn0]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    suffices h :
        (carlitzCount A n : ℤ) =
          ∑ k ∈ Finset.range (n + 1),
            (carlitzCount A k : ℤ) * tauSignedOn A (n - k) by linarith
    rw [sum_range_succ_mul_eq_Icc (fun k ↦ (carlitzCount A k : ℤ)) (tauSignedOn A) (by simp),
      ← sum_carlitzFirstCount_eq_carlitzCount A hn1, Nat.cast_sum]
    have hlhs :
        ∑ a ∈ Finset.Icc 1 n, (carlitzFirstCount A a n : ℤ) =
          ∑ a ∈ Finset.Icc 1 n,
            if a ∈ A then
              ∑ k ∈ Finset.Icc 1 (n / a), (-1 : ℤ) ^ (k - 1) * (carlitzCount A (n - k * a) : ℤ)
            else 0 := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
      split_ifs with haA
      · simpa using coeff_eq_alt_sum_of_one_add_X_pow_mul ha0
          (one_add_X_pow_mul_carlitzFirstSeries haA ha0) n
      · simp [carlitzFirstCount_eq_zero_of_notMem haA n]
    rw [hlhs, sum_Icc_div_eq_convolution A (fun _ k ↦ (-1 : ℤ) ^ (k - 1))
      (fun k ↦ (carlitzCount A k : ℤ)) n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [tauSignedOn_def]

/-- Interplay between Carlitz compositions and distinct-partition part counts:
`carlitzSeries A * (distinctSeries A - numPartsDistinctSeries A) = distinctSeries A`. -/
theorem carlitzSeries_mul_distinctSeries_sub_numPartsDistinctSeries (A : Set ℕ) :
    carlitzSeries A * (distinctSeries A - numPartsDistinctSeries A) = distinctSeries A := by
  calc
    carlitzSeries A * (distinctSeries A - numPartsDistinctSeries A)
      = carlitzSeries A * (distinctSeries A - distinctSeries A * tauSignedSeries A) := by
        rw [numPartsDistinctSeries_eq_distinctSeries_mul_tauSignedSeries]
    _ = (carlitzSeries A * (1 - tauSignedSeries A)) * distinctSeries A := by ring
    _ = distinctSeries A := by
        rw [carlitzSeries_mul_one_sub_tauSignedSeries, one_mul]

end Papers.arxiv_2509_22618
