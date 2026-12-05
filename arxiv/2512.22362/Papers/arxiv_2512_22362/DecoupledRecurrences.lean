module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_22362.CoupledRecurrences

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Decoupled Recurrence Relations and Characteristic Root Expansions

This module formalizes Section 2.2 (`\label{erpbd}`–`\label{err222}`) and the unified recurrence
and Binet proofs of Section 2.3 (`\label{errsunified}`, lines 548–592) of Pablo Serra's paper
*On the Number of Words of Length $N$ over a Three-Letter Alphabet* (`arXiv:2512.22362v3`).

Starting from the coupled first-order system `countA_succ`–`countD_succ`, we derive all
intermediate elimination identities (`\label{erpbd}`–`\label{erpab2}`, line 353,
and `\label{esinb2}`), the decoupled geometric recurrence `countD (n + 2) = 27 * countD (n +
1)`, and the shared third-order recurrence for `countA`, `countB`, and `countC`, while retaining
the auxiliary order-4
recurrence `countC_order_four_recurrence` and factorization `charPolyC_factor`.

We then instantiate `LinearRecurrence ℂ` (`abcRecurrence`) for the shifted sequences
`n ↦ (countα (n + 1) : ℂ)` (`\label{errsunified}`, Section 2.3, lines 548–592), define the
exponential-sum operator `binetSeq`, prove existence and uniqueness of Binet coefficients
(`existsUnique_binetCoeff_abc`), and derive the Binet root expansions (`countA_binet`–
`countD_binet`) in terms of the characteristic roots `x₁ = 27`, `x₂ = 3 * √3 * I`, and
`x₃ = -3 * √3 * I` (Section 2.3, lines 561–564).

## Main declarations

* `Papers.arxiv_2512_22362.countD_eq_elim_countB_countA`,
  `Papers.arxiv_2512_22362.countC_eq_elim_countA_countB`,
  `Papers.arxiv_2512_22362.elim_countA_countB_countC_one`,
  `Papers.arxiv_2512_22362.elim_countA_countB_one`,
  `Papers.arxiv_2512_22362.elim_countA_countB_countC_two`,
  `Papers.arxiv_2512_22362.elim_countA_countB_two`:
  elimination identities (`\label{erpbd}`–`\label{erpab2}`).
* `Papers.arxiv_2512_22362.countA_recurrence`,
  `Papers.arxiv_2512_22362.countB_recurrence`,
  `countC_recurrence`: decoupled order-3 recurrences `\label{errsa}`, `\label{err222}` for `n ≥
  1` (i.e., evaluating `countα (n + 3)` for `n ≥ 1`).
* `Papers.arxiv_2512_22362.countD_sub_three_mul_countC`,
  `Papers.arxiv_2512_22362.elim_countC_countD_one`,
  `Papers.arxiv_2512_22362.elim_countC_countD_two`,
  `Papers.arxiv_2512_22362.countD_recurrence`,
  `Papers.arxiv_2512_22362.countC_order_four_recurrence`,
  `Papers.arxiv_2512_22362.charPolyC_factor`:
  elimination of `C_C` and `C_D` (`SERRA-three_letters_alphabet.tex`, line 353) and auxiliary
  order-4 identities.
* `Papers.arxiv_2512_22362.abcRecurrence`, `Papers.arxiv_2512_22362.charPolyABC`,
  `Papers.arxiv_2512_22362.rootX₁`, `Papers.arxiv_2512_22362.rootX₂`,
  `Papers.arxiv_2512_22362.rootX₃`, `Papers.arxiv_2512_22362.rootsABC`,
  `Papers.arxiv_2512_22362.rootsABC_injective`,
  `Papers.arxiv_2512_22362.charPoly_abcRecurrence_eq_prod`: canonical `LinearRecurrence ℂ` for
  $x^3 - 27(x^2 - x + 27)$, its characteristic roots, and linear factorization (Section 2.3).
* `Papers.arxiv_2512_22362.binetSeq`, `Papers.arxiv_2512_22362.binetSeq_def`,
  `Papers.arxiv_2512_22362.binetSeq_apply`,
  `Papers.arxiv_2512_22362.countA_shift_isSolution`–
  `Papers.arxiv_2512_22362.countC_shift_isSolution`,
  `Papers.arxiv_2512_22362.existsUnique_binetCoeff_abc`,
  `Papers.arxiv_2512_22362.countA_binet`–`Papers.arxiv_2512_22362.countD_binet`:
  Binet root expansions and coefficient uniqueness (Section 2.3, lines 548–592) for all `n ≥ 1`.

## Source correspondence

* Section 2.2 (`\label{erpbd}`–`\label{erpab2}`, lines 299–338):
  `Papers.arxiv_2512_22362.countD_eq_elim_countB_countA`–`elim_countA_countB_two`.
* Section 2.2 (`\label{errsa}`, lines 339–378):
  `Papers.arxiv_2512_22362.countA_recurrence`, `countB_recurrence`, `countC_recurrence`.
* Section 2.2 (line 353, lines 351–378):
  `Papers.arxiv_2512_22362.countD_sub_three_mul_countC`, `elim_countC_countD_one`,
  `elim_countC_countD_two`, `countD_recurrence`, `countC_order_four_recurrence`,
  `charPolyC_factor`.
* Section 2.3 (`\label{errsunified}`, lines 548–592):
  `Papers.arxiv_2512_22362.rootX₁`, `Papers.arxiv_2512_22362.rootX₁_def`,
  `Papers.arxiv_2512_22362.rootX₂`, `Papers.arxiv_2512_22362.rootX₂_def`,
  `Papers.arxiv_2512_22362.rootX₃`, `Papers.arxiv_2512_22362.rootX₃_def`,
  `rootsABC`, `abcRecurrence`, `charPoly_abcRecurrence_eq_prod`, `binetSeq`,
  `countA_shift_isSolution`–`countC_shift_isSolution`, `existsUnique_binetCoeff_abc`,
  `countA_binet`–`countD_binet`.
-/

namespace Papers.arxiv_2512_22362

open Polynomial

public section

/-! ### Elimination identities for `countA`, `countB`, `countC`, `countD` -/

/-- Rational elimination of `C_D`: for all `n : ℕ`,
`(countD n : ℚ) = (countB (n + 1) - 3 * countB n - 6 * countA n) / 3`. -/
theorem countD_eq_elim_countB_countA (n : ℕ) :
    (countD n : ℚ) = ((countB (n + 1) : ℚ) - 3 * countB n - 6 * countA n) / 3 := by
  have hB : (countB (n + 1) : ℚ) = 3 * countB n + 6 * countA n + 3 * countD n := by
    exact_mod_cast countB_succ n
  linarith

/-- Rational elimination of `C_C`: for all `n : ℕ`,
`(countC n : ℚ) = (-6 * countA (n + 1) + 54 * countA n - 21 * countB (n + 1) + countB (n + 2))
/ 54`. -/
theorem countC_eq_elim_countA_countB (n : ℕ) :
    (countC n : ℚ) =
      (-6 * (countA (n + 1) : ℚ) + 54 * countA n - 21 * countB (n + 1) + countB (n + 2)) / 54 := by
  have hA : (countA (n + 1) : ℚ) = 3 * countA n + 6 * countC n + 3 * countD n := by
    exact_mod_cast countA_succ n
  have hB0 : (countB (n + 1) : ℚ) = 3 * countB n + 6 * countA n + 3 * countD n := by
    exact_mod_cast countB_succ n
  have hB1 : (countB (n + 2) : ℚ) =
      3 * countB (n + 1) + 6 * countA (n + 1) + 3 * countD (n + 1) := by
    exact_mod_cast countB_succ (n + 1)
  have hD1 : (countD (n + 1) : ℚ) =
      18 * (countD n + countA n + countB n + countC n) := by
    exact_mod_cast countD_succ n
  linarith

/-- Eliminating `C_D` from `\label{erpb}` and `\label{erpc}`:
`6 C_A(n) - C_B(n+1) - 3 C_B(n) + C_C(n+1) - 3 C_C(n) = 0`. -/
theorem elim_countA_countB_countC_one (n : ℕ) :
    6 * (countA n : ℤ) - countB (n + 1) - 3 * countB n + countC (n + 1) - 3 * countC n = 0 := by
  have hB : (countB (n + 1) : ℤ) = 3 * countB n + 6 * countA n + 3 * countD n := by
    exact_mod_cast countB_succ n
  have hC : (countC (n + 1) : ℤ) = 3 * countC n + 6 * countB n + 3 * countD n := by
    exact_mod_cast countC_succ n
  linarith

/-- First coupled equation for `C_A` and `C_B`:
`6 C_A(n+2) - 72 C_A(n+1) - 162 C_A(n) - C_B(n+3) + 24 C_B(n+2) - 9 C_B(n+1) + 162 C_B(n) = 0`. -/
theorem elim_countA_countB_one (n : ℕ) :
    6 * (countA (n + 2) : ℤ) - 72 * countA (n + 1) - 162 * countA n -
      countB (n + 3) + 24 * countB (n + 2) - 9 * countB (n + 1) + 162 * countB n = 0 := by
  have h0 : (countC n : ℚ) =
      (-6 * (countA (n + 1) : ℚ) + 54 * countA n - 21 * countB (n + 1) + countB (n + 2)) / 54 :=
    countC_eq_elim_countA_countB n
  have h1 : (countC (n + 1) : ℚ) =
      (-6 * (countA (n + 2) : ℚ) + 54 * countA (n + 1) - 21 * countB (n + 2) +
        countB (n + 3)) / 54 :=
    countC_eq_elim_countA_countB (n + 1)
  have hrel :
      6 * (countA n : ℚ) - countB (n + 1) - 3 * countB n + countC (n + 1) - 3 * countC n = 0 := by
    exact_mod_cast elim_countA_countB_countC_one n
  have hq :
      6 * (countA (n + 2) : ℚ) - 72 * countA (n + 1) - 162 * countA n -
        countB (n + 3) + 24 * countB (n + 2) - 9 * countB (n + 1) + 162 * countB n = 0 := by
    linarith
  exact_mod_cast hq

/-- Eliminating `C_D` from `\label{erpa}` and `\label{erpb}`:
`C_A(n+1) + 3 C_A(n) - C_B(n+1) + 3 C_B(n) - 6 C_C(n) = 0`. -/
theorem elim_countA_countB_countC_two (n : ℕ) :
    (countA (n + 1) : ℤ) + 3 * countA n - countB (n + 1) + 3 * countB n - 6 * countC n = 0 := by
  have hA : (countA (n + 1) : ℤ) = 3 * countA n + 6 * countC n + 3 * countD n := by
    exact_mod_cast countA_succ n
  have hB : (countB (n + 1) : ℤ) = 3 * countB n + 6 * countA n + 3 * countD n := by
    exact_mod_cast countB_succ n
  linarith

/-- Second coupled equation for `C_A` and `C_B`:
`15 C_A(n+1) - 27 C_A(n) - C_B(n+2) + 12 C_B(n+1) + 27 C_B(n) = 0`. -/
theorem elim_countA_countB_two (n : ℕ) :
    15 * (countA (n + 1) : ℤ) - 27 * countA n - countB (n + 2) +
      12 * countB (n + 1) + 27 * countB n = 0 := by
  have hC : (countC n : ℚ) =
      (-6 * (countA (n + 1) : ℚ) + 54 * countA n - 21 * countB (n + 1) + countB (n + 2)) / 54 :=
    countC_eq_elim_countA_countB n
  have hrel : (countA (n + 1) : ℚ) + 3 * countA n - countB (n + 1) +
      3 * countB n - 6 * countC n = 0 := by
    exact_mod_cast elim_countA_countB_countC_two n
  have hq : 15 * (countA (n + 1) : ℚ) - 27 * countA n - countB (n + 2) +
      12 * countB (n + 1) + 27 * countB n = 0 := by
    linarith
  exact_mod_cast hq

/-! ### Decoupled recurrences for `countA`, `countB`, `countC`, `countD` -/

/-- Eliminating `C_B` from `\label{erpc}` and `\label{erpd}` (Section 2.2, line 353):
`C_D(n+1) - 3 C_C(n+1) = 9 (2 C_A(n) + C_C(n) + C_D(n))`. -/
theorem countD_sub_three_mul_countC (n : ℕ) :
    (countD (n + 1) : ℤ) - 3 * countC (n + 1) = 9 * (2 * countA n + countC n + countD n) := by
  have hC : (countC (n + 1) : ℤ) = 3 * countC n + 6 * countB n + 3 * countD n := by
    exact_mod_cast countC_succ n
  have hD : (countD (n + 1) : ℤ) = 18 * (countD n + countA n + countB n + countC n) := by
    exact_mod_cast countD_succ n
  linarith

/-- First elimination equation for `C_C` and `C_D`: for all `n : ℕ`,
`3 C_C(n+2) + 81 C_C(n) - C_D(n+2) + 12 C_D(n+1) + 27 C_D(n) = 0`. -/
theorem elim_countC_countD_one (n : ℕ) :
    3 * (countC (n + 2) : ℤ) + 81 * countC n - countD (n + 2) +
      12 * countD (n + 1) + 27 * countD n = 0 := by
  have hA : (countA (n + 1) : ℤ) = 3 * countA n + 6 * countC n + 3 * countD n := by
    exact_mod_cast countA_succ n
  have hdc0 : (countD (n + 1) : ℤ) - 3 * countC (n + 1) =
      9 * (2 * countA n + countC n + countD n) :=
    countD_sub_three_mul_countC n
  have hdc1 : (countD (n + 2) : ℤ) - 3 * countC (n + 2) =
      9 * (2 * countA (n + 1) + countC (n + 1) + countD (n + 1)) :=
    countD_sub_three_mul_countC (n + 1)
  linarith

/-- Second elimination equation for `C_C` and `C_D`: for all `n : ℕ`,
`C_C(n+2) + 27 C_C(n) - 5 C_D(n+1) + 9 C_D(n) = 0`. -/
theorem elim_countC_countD_two (n : ℕ) :
    (countC (n + 2) : ℤ) + 27 * countC n - 5 * countD (n + 1) + 9 * countD n = 0 := by
  have hB : (countB (n + 1) : ℤ) = 3 * countB n + 6 * countA n + 3 * countD n := by
    exact_mod_cast countB_succ n
  have hD : (countD (n + 1) : ℤ) = 18 * (countD n + countA n + countB n + countC n) := by
    exact_mod_cast countD_succ n
  have hC0 : (countC (n + 1) : ℤ) = 3 * countC n + 6 * countB n + 3 * countD n := by
    exact_mod_cast countC_succ n
  have hC1 : (countC (n + 2) : ℤ) =
      3 * countC (n + 1) + 6 * countB (n + 1) + 3 * countD (n + 1) := by
    exact_mod_cast countC_succ (n + 1)
  linarith

/-- Decoupled first-order recurrence for `C_D`:
`countD (n + 2) = 27 * countD (n + 1)` for all `n : ℕ` (equivalently
`countD k = 27 * countD (k - 1)` for all `k ≥ 2`), obtained directly from
`elim_countC_countD_one` and `elim_countC_countD_two`. -/
theorem countD_recurrence (n : ℕ) : countD (n + 2) = 27 * countD (n + 1) := by
  have h1 := elim_countC_countD_one n
  have h2 := elim_countC_countD_two n
  have hz : (countD (n + 2) : ℤ) = 27 * countD (n + 1) := by linarith
  exact_mod_cast hz

/-- Auxiliary order-4 decoupled recurrence for `C_C` derived from `\label{esinb2}` and
`\label{erpdf2}`, valid for `n ≥ 1`:
`countC (n + 4) = 26 * countC (n + 3) + 702 * countC (n + 1) + 729 * countC n`. -/
theorem countC_order_four_recurrence {n : ℕ} (hn : 1 ≤ n) :
    countC (n + 4) = 26 * countC (n + 3) + 702 * countC (n + 1) + 729 * countC n := by
  have he1 := elim_countC_countD_two n
  have he2 := elim_countC_countD_two (n + 1)
  have he3 := elim_countC_countD_two (n + 2)
  have hD1 : (countD (n + 1) : ℤ) = 27 * countD n := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    exact_mod_cast countD_recurrence m
  have hD2 : (countD (n + 2) : ℤ) = 27 * countD (n + 1) := by
    exact_mod_cast countD_recurrence n
  have hD3 : (countD (n + 3) : ℤ) = 27 * countD (n + 2) := by
    exact_mod_cast countD_recurrence (n + 1)
  have hz : (countC (n + 4) : ℤ) =
      26 * countC (n + 3) + 702 * countC (n + 1) + 729 * countC n := by
    linarith
  exact_mod_cast hz

/-- Auxiliary characteristic polynomial factorization:
$X^4 - 26 X^3 - 702 X - 729 = (X + 1)(X^3 - 27(X^2 - X + 27))$ over any commutative ring. -/
theorem charPolyC_factor (R : Type*) [CommRing R] :
    (Polynomial.X ^ 4 - 26 * Polynomial.X ^ 3 - 702 * Polynomial.X - 729 : R[X]) =
      (Polynomial.X + 1) * (Polynomial.X ^ 3 - 27 * (Polynomial.X ^ 2 - Polynomial.X + 27)) := by
  ring

/-- Decoupled third-order recurrence for `C_C`, derived directly from
`elim_countC_countD_two` and `countD_recurrence` for all
`n ≥ 1`: `countC (n + 3) = 27 * (countC (n + 2) - countC (n + 1) + 27 * countC n)`.
(Cast to `ℤ` avoids truncated natural-number subtraction.) -/
theorem countC_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (countC (n + 3) : ℤ) = 27 * ((countC (n + 2) : ℤ) - countC (n + 1) + 27 * countC n) := by
  have he0 := elim_countC_countD_two n
  have he1 := elim_countC_countD_two (n + 1)
  have hD1 : (countD (n + 1) : ℤ) = 27 * countD n := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    exact_mod_cast countD_recurrence m
  have hD2 : (countD (n + 2) : ℤ) = 27 * countD (n + 1) := by
    exact_mod_cast countD_recurrence n
  linarith

/-- Symmetry identity for `n ≥ 1`: `countD n = 2 * (countA n + countB n + countC n)`. -/
theorem countD_eq_two_mul_sum {n : ℕ} (hn : 1 ≤ n) :
    countD n = 2 * (countA n + countB n + countC n) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hD := countD_succ m
  have hD' : countD (m + 1) = 18 * (countA m + countB m + countC m + countD m) := by omega
  have htot := countA_add_countB_add_countC_add_countD m
  have htot1 := countA_add_countB_add_countC_add_countD (m + 1)
  have hpow : 3 ^ (3 * (m + 1)) = 27 * 3 ^ (3 * m) := by
    rw [show 3 * (m + 1) = 3 * m + 3 by omega, pow_add]
    ring
  rw [htot] at hD'
  rw [hpow, ← htot] at htot1
  omega

private lemma coupled_order3_step {A₁ A₂ A₃ A₄ B₁ B₂ C₁ C₂ C₃ D₁ D₂ D₃ : ℤ}
    (hD1 : D₁ = 2 * (A₁ + B₁ + C₁)) (hD2 : D₂ = 27 * D₁) (hD3 : D₃ = 27 * D₂)
    (hA2 : A₂ = 3 * A₁ + 6 * C₁ + 3 * D₁) (hB2 : B₂ = 3 * B₁ + 6 * A₁ + 3 * D₁)
    (hC2 : C₂ = 3 * C₁ + 6 * B₁ + 3 * D₁) (hA3 : A₃ = 3 * A₂ + 6 * C₂ + 3 * D₂)
    (hC3 : C₃ = 3 * C₂ + 6 * B₂ + 3 * D₂) (hA4 : A₄ = 3 * A₃ + 6 * C₃ + 3 * D₃) :
    A₄ = 27 * (A₃ - A₂ + 27 * A₁) := by
  linarith

private lemma coupled_order3_step_B {A₁ A₂ A₃ B₁ B₂ B₃ B₄ C₁ C₂ D₁ D₂ D₃ : ℤ}
    (hD1 : D₁ = 2 * (A₁ + B₁ + C₁)) (hD2 : D₂ = 27 * D₁) (hD3 : D₃ = 27 * D₂)
    (hA2 : A₂ = 3 * A₁ + 6 * C₁ + 3 * D₁) (hB2 : B₂ = 3 * B₁ + 6 * A₁ + 3 * D₁)
    (hC2 : C₂ = 3 * C₁ + 6 * B₁ + 3 * D₁) (hA3 : A₃ = 3 * A₂ + 6 * C₂ + 3 * D₂)
    (hB3 : B₃ = 3 * B₂ + 6 * A₂ + 3 * D₂) (hB4 : B₄ = 3 * B₃ + 6 * A₃ + 3 * D₃) :
    B₄ = 27 * (B₃ - B₂ + 27 * B₁) := by
  linarith

/-- Decoupled third-order recurrence for `C_A`, valid for all `n ≥ 1`:
`countA (n + 3) = 27 * (countA (n + 2) - countA (n + 1) + 27 * countA n)`. -/
theorem countA_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (countA (n + 3) : ℤ) = 27 * ((countA (n + 2) : ℤ) - countA (n + 1) + 27 * countA n) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hD1 : (countD (m + 1) : ℤ) = 2 * (countA (m + 1) + countB (m + 1) + countC (m + 1)) := by
    exact_mod_cast countD_eq_two_mul_sum hn
  have hD2 : (countD (m + 2) : ℤ) = 27 * countD (m + 1) := by
    exact_mod_cast countD_recurrence m
  have hD3 : (countD (m + 3) : ℤ) = 27 * countD (m + 2) := by
    exact_mod_cast countD_recurrence (m + 1)
  have hA2 : (countA (m + 2) : ℤ) =
      3 * countA (m + 1) + 6 * countC (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countA_succ (m + 1)
  have hB2 : (countB (m + 2) : ℤ) =
      3 * countB (m + 1) + 6 * countA (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countB_succ (m + 1)
  have hC2 : (countC (m + 2) : ℤ) =
      3 * countC (m + 1) + 6 * countB (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countC_succ (m + 1)
  have hA3 : (countA (m + 3) : ℤ) =
      3 * countA (m + 2) + 6 * countC (m + 2) + 3 * countD (m + 2) := by
    exact_mod_cast countA_succ (m + 2)
  have hC3 : (countC (m + 3) : ℤ) =
      3 * countC (m + 2) + 6 * countB (m + 2) + 3 * countD (m + 2) := by
    exact_mod_cast countC_succ (m + 2)
  have hA4 : (countA (m + 4) : ℤ) =
      3 * countA (m + 3) + 6 * countC (m + 3) + 3 * countD (m + 3) := by
    exact_mod_cast countA_succ (m + 3)
  exact coupled_order3_step hD1 hD2 hD3 hA2 hB2 hC2 hA3 hC3 hA4

/-- Decoupled third-order recurrence for `C_B`, valid for all `n ≥ 1`:
`countB (n + 3) = 27 * (countB (n + 2) - countB (n + 1) + 27 * countB n)`. -/
theorem countB_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (countB (n + 3) : ℤ) = 27 * ((countB (n + 2) : ℤ) - countB (n + 1) + 27 * countB n) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hD1 : (countD (m + 1) : ℤ) = 2 * (countA (m + 1) + countB (m + 1) + countC (m + 1)) := by
    exact_mod_cast countD_eq_two_mul_sum hn
  have hD2 : (countD (m + 2) : ℤ) = 27 * countD (m + 1) := by
    exact_mod_cast countD_recurrence m
  have hD3 : (countD (m + 3) : ℤ) = 27 * countD (m + 2) := by
    exact_mod_cast countD_recurrence (m + 1)
  have hA2 : (countA (m + 2) : ℤ) =
      3 * countA (m + 1) + 6 * countC (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countA_succ (m + 1)
  have hB2 : (countB (m + 2) : ℤ) =
      3 * countB (m + 1) + 6 * countA (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countB_succ (m + 1)
  have hC2 : (countC (m + 2) : ℤ) =
      3 * countC (m + 1) + 6 * countB (m + 1) + 3 * countD (m + 1) := by
    exact_mod_cast countC_succ (m + 1)
  have hA3 : (countA (m + 3) : ℤ) =
      3 * countA (m + 2) + 6 * countC (m + 2) + 3 * countD (m + 2) := by
    exact_mod_cast countA_succ (m + 2)
  have hB3 : (countB (m + 3) : ℤ) =
      3 * countB (m + 2) + 6 * countA (m + 2) + 3 * countD (m + 2) := by
    exact_mod_cast countB_succ (m + 2)
  have hB4 : (countB (m + 4) : ℤ) =
      3 * countB (m + 3) + 6 * countA (m + 3) + 3 * countD (m + 3) := by
    exact_mod_cast countB_succ (m + 3)
  exact coupled_order3_step_B hD1 hD2 hD3 hA2 hB2 hC2 hA3 hB3 hB4

/-! ### Characteristic polynomial and Binet root expansions
(Section 2.3, lines 548–592) -/

/-- Characteristic polynomial $X^3 - 27(X^2 - X + 27)$ of the decoupled recurrences for
$C_A, C_B, C_C$. -/
noncomputable def charPolyABC : ℂ[X] :=
  X ^ 3 - 27 * (X ^ 2 - X + 27)

/-- Unfolding formula for `charPolyABC`. -/
theorem charPolyABC_def :
    charPolyABC = X ^ 3 - 27 * (X ^ 2 - X + 27) := by
  rfl

/-- Canonical third-order `LinearRecurrence ℂ` corresponding to $X^3 - 27(X^2 - X + 27)$:
`u (n + 3) = 729 * u n - 27 * u (n + 1) + 27 * u (n + 2)`. -/
noncomputable def abcRecurrence : LinearRecurrence ℂ :=
  ⟨3, ![729, -27, 27]⟩

/-- Unfolding formula for `abcRecurrence`. -/
theorem abcRecurrence_def :
    abcRecurrence = ⟨3, ![729, -27, 27]⟩ := by
  rfl

/-- The order of `abcRecurrence` is `3`. -/
@[simp, grind =]
theorem abcRecurrence_order : abcRecurrence.order = 3 := by
  rfl

private lemma fin3_vec_apply {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 0 = a ∧
    (![a, b, c] : Fin 3 → α) 1 = b ∧
    (![a, b, c] : Fin 3 → α) 2 = c :=
  ⟨rfl, rfl, rfl⟩

/-- The characteristic polynomial of `abcRecurrence` is `charPolyABC`. -/
@[simp, grind =]
theorem charPoly_abcRecurrence : abcRecurrence.charPoly = charPolyABC := by
  rw [abcRecurrence_def, LinearRecurrence.charPoly, charPolyABC_def, Fin.sum_univ_three]
  change Polynomial.monomial 3 1 -
      (Polynomial.monomial 0 ((![729, -27, 27] : Fin 3 → ℂ) 0) +
       Polynomial.monomial 1 ((![729, -27, 27] : Fin 3 → ℂ) 1) +
       Polynomial.monomial 2 ((![729, -27, 27] : Fin 3 → ℂ) 2)) =
    X ^ 3 - 27 * (X ^ 2 - X + 27)
  obtain ⟨h0, h1, h2⟩ := fin3_vec_apply (729 : ℂ) (-27) 27
  rw [h0, h1, h2]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, pow_zero,
    mul_one, pow_one, map_ofNat, map_neg]
  ring

/-- First characteristic root `x₁ = 27` of `charPolyABC` (Section 2.3, lines 561–564). -/
noncomputable def rootX₁ : ℂ := 27
/-- Second characteristic root `x₂ = 3√3 i` of `charPolyABC` (Section 2.3, lines 561–564). -/
noncomputable def rootX₂ : ℂ := 3 * (Real.sqrt 3 : ℂ) * Complex.I
/-- Third characteristic root `x₃ = -3√3 i` of `charPolyABC` (Section 2.3, lines 561–564). -/
noncomputable def rootX₃ : ℂ := -(3 * (Real.sqrt 3 : ℂ) * Complex.I)

/-- Unfolding formula `x₁ = 27` for `rootX₁` (Section 2.3, lines 561–564). -/
theorem rootX₁_def : rootX₁ = 27 := by rfl

/-- Unfolding formula `x₂ = 3√3 i` for `rootX₂` (Section 2.3, lines 561–564). -/
theorem rootX₂_def : rootX₂ = 3 * (Real.sqrt 3 : ℂ) * Complex.I := by rfl

/-- Unfolding formula `x₃ = -3√3 i` for `rootX₃` (Section 2.3, lines 561–564). -/
theorem rootX₃_def : rootX₃ = -(3 * (Real.sqrt 3 : ℂ) * Complex.I) := by rfl

private lemma sqrt_three_sq_complex : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

@[simp, grind =]
theorem rootX₂_sq : rootX₂ ^ 2 = -27 := by
  rw [rootX₂_def]
  calc (3 * (Real.sqrt 3 : ℂ) * Complex.I) ^ 2
      = 9 * ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = 9 * 3 * (-1) := by rw [sqrt_three_sq_complex, Complex.I_sq]
    _ = -27 := by norm_num

@[simp, grind =]
theorem rootX₃_sq : rootX₃ ^ 2 = -27 := by
  rw [rootX₃_def, neg_sq, ← rootX₂_def, rootX₂_sq]

private lemma rootX₂_ne_zero : rootX₂ ≠ 0 := by
  intro h
  have hsq : rootX₂ ^ 2 = 0 := by rw [h]; norm_num
  rw [rootX₂_sq] at hsq
  norm_num at hsq

/-- Tuple `![rootX₁, rootX₂, rootX₃]` of the three characteristic roots of `charPolyABC`. -/
noncomputable def rootsABC : Fin 3 → ℂ := ![rootX₁, rootX₂, rootX₃]

/-- Unfolding formula for `rootsABC`. -/
theorem rootsABC_def : rootsABC = ![rootX₁, rootX₂, rootX₃] := by rfl

/-- The three characteristic roots `rootX₁, rootX₂, rootX₃` are pairwise distinct. -/
theorem rootsABC_injective : Function.Injective rootsABC := by
  have h12 : rootX₁ ≠ rootX₂ := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [rootX₁_def, rootX₂_sq] at hsq
    norm_num at hsq
  have h13 : rootX₁ ≠ rootX₃ := by
    intro h
    have hsq := congrArg (· ^ 2) h
    rw [rootX₁_def, rootX₃_sq] at hsq
    norm_num at hsq
  have h23 : rootX₂ ≠ rootX₃ := by
    intro h
    rw [rootX₂_def, rootX₃_def] at h
    have him := congrArg Complex.im h
    have him2 : (3 * (Real.sqrt 3 : ℂ) * Complex.I).im = 3 * Real.sqrt 3 := by
      simp [Complex.mul_im]
    have him3 : (-(3 * (Real.sqrt 3 : ℂ) * Complex.I)).im = -(3 * Real.sqrt 3) := by
      simp [Complex.mul_im]
    rw [him2, him3] at him
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h12
  · exact absurd hij h13
  · exact absurd hij.symm h12
  · rfl
  · exact absurd hij h23
  · exact absurd hij.symm h13
  · exact absurd hij.symm h23
  · rfl

/-- Linear factorization of `abcRecurrence.charPoly = charPolyABC` over `ℂ`:
`charPolyABC = ∏ j : Fin 3, (X - C (rootsABC j))`. -/
theorem charPoly_abcRecurrence_eq_prod :
    abcRecurrence.charPoly = ∏ j : Fin 3, (X - C (rootsABC j)) := by
  rw [charPoly_abcRecurrence, charPolyABC_def, rootsABC_def, Fin.prod_univ_three]
  obtain ⟨h0, h1, h2⟩ := fin3_vec_apply rootX₁ rootX₂ rootX₃
  rw [h0, h1, h2]
  have h23 : (X - C rootX₂) * (X - C rootX₃) = X ^ 2 + 27 := by
    rw [rootX₂_def, rootX₃_def, map_neg]
    calc (X - C (3 * (Real.sqrt 3 : ℂ) * Complex.I)) *
          (X - -(C (3 * (Real.sqrt 3 : ℂ) * Complex.I)))
        = X ^ 2 - (C (3 * (Real.sqrt 3 : ℂ) * Complex.I)) ^ 2 := by ring
      _ = X ^ 2 - C ((3 * (Real.sqrt 3 : ℂ) * Complex.I) ^ 2) := by rw [← map_pow]
      _ = X ^ 2 - C (-27 : ℂ) := by rw [← rootX₂_def, rootX₂_sq]
      _ = X ^ 2 + 27 := by rw [map_neg, map_ofNat]; ring
  calc X ^ 3 - 27 * (X ^ 2 - X + 27)
      = (X - C 27) * (X ^ 2 + 27) := by rw [map_ofNat]; ring
    _ = (X - C rootX₁) * ((X - C rootX₂) * (X - C rootX₃)) := by rw [rootX₁_def, h23]
    _ = (X - C rootX₁) * (X - C rootX₂) * (X - C rootX₃) := by ring

private lemma shift_isSolution_of_order3 {u : ℕ → ℕ}
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (u (n + 3) : ℤ) = 27 * ((u (n + 2) : ℤ) - u (n + 1) + 27 * u n)) :
    abcRecurrence.IsSolution (fun n ↦ (u (n + 1) : ℂ)) := by
  intro n
  change (u (n + 3 + 1) : ℂ) = ∑ i : Fin 3, (![729, -27, 27] : Fin 3 → ℂ) i * u (n + i + 1)
  rw [Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := fin3_vec_apply (729 : ℂ) (-27) 27
  rw [h0, h1, h2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero]
  have hr : (u (n + 4) : ℂ) =
      27 * ((u (n + 3) : ℂ) - u (n + 2) + 27 * u (n + 1)) := by
    exact_mod_cast hrec (n + 1) (by omega)
  rw [show n + 3 + 1 = n + 4 by omega, show n + 1 + 1 = n + 2 by omega,
    show n + 2 + 1 = n + 3 by omega, hr]
  ring

/-- The shifted sequence `n ↦ (countA (n + 1) : ℂ)` solves `abcRecurrence`. -/
theorem countA_shift_isSolution : abcRecurrence.IsSolution (fun n ↦ (countA (n + 1) : ℂ)) :=
  shift_isSolution_of_order3 (fun _ hn ↦ countA_recurrence hn)

/-- The shifted sequence `n ↦ (countB (n + 1) : ℂ)` solves `abcRecurrence`. -/
theorem countB_shift_isSolution : abcRecurrence.IsSolution (fun n ↦ (countB (n + 1) : ℂ)) :=
  shift_isSolution_of_order3 (fun _ hn ↦ countB_recurrence hn)

/-- The shifted sequence `n ↦ (countC (n + 1) : ℂ)` solves `abcRecurrence`. -/
theorem countC_shift_isSolution : abcRecurrence.IsSolution (fun n ↦ (countC (n + 1) : ℂ)) :=
  shift_isSolution_of_order3 (fun _ hn ↦ countC_recurrence hn)

/-- Exponential-sum (Binet) sequence `n ↦ ∑ j, A j * lam j ^ n` determined by coefficients
`A : Fin k → R` and characteristic roots `lam : Fin k → R`. -/
def binetSeq {k : ℕ} {R : Type*} [CommSemiring R] (A lam : Fin k → R) (n : ℕ) : R :=
  ∑ j : Fin k, A j * lam j ^ n

/-- Defining formula for `binetSeq`. -/
theorem binetSeq_def {k : ℕ} {R : Type*} [CommSemiring R] (A lam : Fin k → R) :
    binetSeq A lam = fun n ↦ ∑ j : Fin k, A j * lam j ^ n := by
  rfl

/-- Evaluation of `binetSeq` at `n : ℕ`. -/
@[simp, grind =]
theorem binetSeq_apply {k : ℕ} {R : Type*} [CommSemiring R] (A lam : Fin k → R) (n : ℕ) :
    binetSeq A lam n = ∑ j : Fin k, A j * lam j ^ n := by
  rfl

private lemma isSolution_binetSeq {k : ℕ} {R : Type*} [CommRing R] {E : LinearRecurrence R}
    {A lam : Fin k → R} (hroots : ∀ j : Fin k, E.charPoly.IsRoot (lam j)) :
    E.IsSolution (binetSeq A lam) := by
  intro n
  have hgeom : ∀ j : Fin k,
      lam j ^ (n + E.order) = ∑ i : Fin E.order, E.coeffs i * lam j ^ (n + i) := by
    intro j
    have hr := hroots j
    rw [LinearRecurrence.charPoly, Polynomial.IsRoot.def, Polynomial.eval] at hr
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_monomial, Polynomial.eval₂_finsetSum,
      RingHom.id_apply, one_mul, sub_eq_zero] at hr
    rw [pow_add, hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add]
    ring
  simp only [binetSeq_apply, hgeom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma abc_roots_isRoot : ∀ j : Fin 3, abcRecurrence.charPoly.IsRoot (rootsABC j) := by
  intro j
  rw [Polynomial.IsRoot.def, charPoly_abcRecurrence_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma binet_eq_of_init {c₀ c₁ c₂ : ℂ} {u : ℕ → ℕ}
    (hu : abcRecurrence.IsSolution (fun n ↦ (u (n + 1) : ℂ)))
    (h1 : (u 1 : ℂ) = c₀ * rootX₁ + c₁ * rootX₂ + c₂ * rootX₃)
    (h2 : (u 2 : ℂ) = c₀ * rootX₁ ^ 2 + c₁ * rootX₂ ^ 2 + c₂ * rootX₃ ^ 2)
    (h3 : (u 3 : ℂ) = c₀ * rootX₁ ^ 3 + c₁ * rootX₂ ^ 3 + c₂ * rootX₃ ^ 3) :
    ∀ {n : ℕ}, 1 ≤ n →
      (u n : ℂ) = c₀ * rootX₁ ^ n + c₁ * rootX₂ ^ n + c₂ * rootX₃ ^ n := by
  let A : Fin 3 → ℂ := ![c₀ * rootX₁, c₁ * rootX₂, c₂ * rootX₃]
  have hsol : abcRecurrence.IsSolution (binetSeq A rootsABC) :=
    isSolution_binetSeq abc_roots_isRoot
  have heq := (abcRecurrence.eq_iff_eqOn_range_order (fun n ↦ (u (n + 1) : ℂ))
    (binetSeq A rootsABC) hu hsol).mpr
  obtain ⟨ha0, ha1, ha2⟩ := fin3_vec_apply (c₀ * rootX₁) (c₁ * rootX₂) (c₂ * rootX₃)
  obtain ⟨hr0, hr1, hr2⟩ := fin3_vec_apply rootX₁ rootX₂ rootX₃
  have hinit : ∀ m ∈ Finset.range abcRecurrence.order,
      (u (m + 1) : ℂ) = binetSeq A rootsABC m := by
    intro m hm
    rw [abcRecurrence_order, Finset.mem_range] at hm
    rw [binetSeq_apply, Fin.sum_univ_three]
    change (u (m + 1) : ℂ) = A 0 * rootsABC 0 ^ m + A 1 * rootsABC 1 ^ m +
      A 2 * rootsABC 2 ^ m
    dsimp only [A, rootsABC]
    rw [ha0, ha1, ha2, hr0, hr1, hr2]
    interval_cases m
    · rw [pow_zero, pow_zero, pow_zero, mul_one, mul_one, mul_one]; exact h1
    · rw [pow_one, pow_one, pow_one, h2]; ring
    · rw [h3]; ring
  have hall := congrFun (heq hinit)
  intro n hn
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  have hm := hall m
  rw [binetSeq_apply, Fin.sum_univ_three] at hm
  change (u (m + 1) : ℂ) = A 0 * rootsABC 0 ^ m + A 1 * rootsABC 1 ^ m +
    A 2 * rootsABC 2 ^ m at hm
  dsimp only [A, rootsABC] at hm
  rw [ha0, ha1, ha2, hr0, hr1, hr2] at hm
  rw [hm]
  ring

private lemma rootX₂_cube : rootX₂ ^ 3 = -27 * rootX₂ := by
  rw [pow_succ', rootX₂_sq, mul_comm]

private lemma rootX₃_cube : rootX₃ ^ 3 = -27 * rootX₃ := by
  rw [pow_succ', rootX₃_sq, mul_comm]

/-- Binet root expansion for `C_A` (Section 2.3, lines 566–572, recovering `\label{ecAt}`),
valid for all `n ≥ 1`: `C_A(n) = (1/9) x₁^n + (1/3) x₂^n + (1/3) x₃^n`. -/
theorem countA_binet {n : ℕ} (hn : 1 ≤ n) :
    (countA n : ℂ) = (1 / 9 : ℂ) * rootX₁ ^ n + (1 / 3 : ℂ) * rootX₂ ^ n +
      (1 / 3 : ℂ) * rootX₃ ^ n := by
  refine binet_eq_of_init countA_shift_isSolution ?_ ?_ ?_ hn
  · rw [countA_one, rootX₁_def, rootX₂_def, rootX₃_def]
    push_cast
    ring
  · rw [countA_two, rootX₁_def, rootX₂_sq, rootX₃_sq]
    norm_num
  · rw [countA_three, rootX₁_def, rootX₂_cube, rootX₃_cube, rootX₂_def, rootX₃_def]
    push_cast
    ring

/-- Binet root expansion for `C_B` (Section 2.3, lines 566–572, recovering `\label{ecBt}`),
valid for all `n ≥ 1`: `C_B(n) = (1/9) x₁^n - ((1 + i√3)/6) x₂^n - ((1 - i√3)/6) x₃^n`. -/
theorem countB_binet {n : ℕ} (hn : 1 ≤ n) :
    (countB n : ℂ) = (1 / 9 : ℂ) * rootX₁ ^ n -
      ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₂ ^ n -
      ((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₃ ^ n := by
  have h := binet_eq_of_init (c₀ := 1 / 9)
    (c₁ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    countB_shift_isSolution ?_ ?_ ?_ hn
  · rw [h]; ring
  · rw [countB_one, rootX₁_def, rootX₂_def, rootX₃_def]
    push_cast
    calc (6 : ℂ) = 3 - (Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) ^ 2) := by
          rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num
      _ = _ := by ring
  · rw [countB_two, rootX₁_def, rootX₂_sq, rootX₃_sq]
    push_cast
    ring
  · rw [countB_three, rootX₁_def, rootX₂_cube, rootX₃_cube, rootX₂_def, rootX₃_def]
    push_cast
    calc (2106 : ℂ) = 2187 + 27 * (Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) ^ 2) := by
          rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num
      _ = _ := by ring

/-- Binet root expansion for `C_C` (Section 2.3, lines 566–572, recovering `\label{ecCt}`),
valid for all `n ≥ 1`: `C_C(n) = (1/9) x₁^n - ((1 - i√3)/6) x₂^n - ((1 + i√3)/6) x₃^n`. -/
theorem countC_binet {n : ℕ} (hn : 1 ≤ n) :
    (countC n : ℂ) = (1 / 9 : ℂ) * rootX₁ ^ n -
      ((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₂ ^ n -
      ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6) * rootX₃ ^ n := by
  have h := binet_eq_of_init (c₀ := 1 / 9)
    (c₁ := -((1 - Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    (c₂ := -((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 6))
    countC_shift_isSolution ?_ ?_ ?_ hn
  · rw [h]; ring
  · rw [countC_one, rootX₁_def, rootX₂_def, rootX₃_def]
    push_cast
    calc (0 : ℂ) = 3 + (Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) ^ 2) := by
          rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num
      _ = _ := by ring
  · rw [countC_two, rootX₁_def, rootX₂_sq, rootX₃_sq]
    push_cast
    ring
  · rw [countC_three, rootX₁_def, rootX₂_cube, rootX₃_cube, rootX₂_def, rootX₃_def]
    push_cast
    calc (2268 : ℂ) = 2187 - 27 * (Complex.I ^ 2) * ((Real.sqrt 3 : ℂ) ^ 2) := by
          rw [Complex.I_sq, sqrt_three_sq_complex]; norm_num
      _ = _ := by ring

/-- Existence and uniqueness of the Binet coefficients for any solution of `abcRecurrence`
(Section 2.3, lines 566–572). -/
theorem existsUnique_binetCoeff_abc {u : ℕ → ℕ}
    (hu : abcRecurrence.IsSolution (fun n ↦ (u (n + 1) : ℂ))) :
    ∃! A : Fin 3 → ℂ,
      ∀ n : ℕ, (u (n + 1) : ℂ) = binetSeq A rootsABC n := by
  let y₀ : ℂ := (u 1 : ℂ)
  let y₁ : ℂ := (u 2 : ℂ)
  let y₂ : ℂ := (u 3 : ℂ)
  let c₀ : ℂ := (27 * y₀ + y₂) / 756
  let s : ℂ := (729 * y₀ - y₂) / 756
  let d : ℂ := (y₁ - 27 * c₀) / rootX₂
  let A₀ : Fin 3 → ℂ := ![c₀, (s + d) / 2, (s - d) / 2]
  have hx₂ : rootX₂ ≠ 0 := rootX₂_ne_zero
  have hx₃ : rootX₃ = -rootX₂ := by rw [rootX₃_def, rootX₂_def]
  have hsol : abcRecurrence.IsSolution (binetSeq A₀ rootsABC) :=
    isSolution_binetSeq abc_roots_isRoot
  refine ⟨A₀, fun n ↦ ?_, fun A hA ↦ ?_⟩
  · have hinit : ∀ m ∈ Finset.range abcRecurrence.order,
        (u (m + 1) : ℂ) = binetSeq A₀ rootsABC m := by
      intro m hm
      rw [abcRecurrence_order, Finset.mem_range] at hm
      rw [binetSeq_apply, Fin.sum_univ_three]
      obtain ⟨ha0, ha1, ha2⟩ := fin3_vec_apply c₀ ((s + d) / 2) ((s - d) / 2)
      obtain ⟨hr0, hr1, hr2⟩ := fin3_vec_apply rootX₁ rootX₂ rootX₃
      change (u (m + 1) : ℂ) = A₀ 0 * rootsABC 0 ^ m + A₀ 1 * rootsABC 1 ^ m +
        A₀ 2 * rootsABC 2 ^ m
      dsimp only [A₀, rootsABC]
      rw [ha0, ha1, ha2, hr0, hr1, hr2]
      interval_cases m
      · simp only [pow_zero, mul_one]
        dsimp only [c₀, s, y₀, y₂]
        ring
      · simp only [pow_one]
        rw [rootX₁_def, hx₃]
        dsimp only [d, c₀, s, y₀, y₁, y₂]
        field_simp [hx₂]
        ring
      · rw [rootX₁_def, rootX₂_sq, rootX₃_sq]
        dsimp only [c₀, s, y₀, y₂]
        ring
    exact congrFun ((abcRecurrence.eq_iff_eqOn_range_order (fun n ↦ (u (n + 1) : ℂ))
      (binetSeq A₀ rootsABC) hu hsol).mpr hinit) n
  · have h0 := hA 0
    have h1 := hA 1
    have h2 := hA 2
    rw [binetSeq_apply, Fin.sum_univ_three] at h0 h1 h2
    obtain ⟨hr0, hr1, hr2⟩ := fin3_vec_apply rootX₁ rootX₂ rootX₃
    change (u 1 : ℂ) = A 0 * rootsABC 0 ^ 0 + A 1 * rootsABC 1 ^ 0 + A 2 * rootsABC 2 ^ 0 at h0
    change (u 2 : ℂ) = A 0 * rootsABC 0 ^ 1 + A 1 * rootsABC 1 ^ 1 + A 2 * rootsABC 2 ^ 1 at h1
    change (u 3 : ℂ) = A 0 * rootsABC 0 ^ 2 + A 1 * rootsABC 1 ^ 2 + A 2 * rootsABC 2 ^ 2 at h2
    dsimp only [rootsABC] at h0 h1 h2
    rw [hr0, hr1, hr2] at h0 h1 h2
    simp only [pow_zero, pow_one, mul_one] at h0 h1
    rw [rootX₁_def, hx₃] at h1
    rw [rootX₁_def, rootX₂_sq, rootX₃_sq] at h2
    have hA0 : A 0 = c₀ := by
      have hlin : 756 * (A 0 - c₀) = 0 := by
        dsimp only [c₀, y₀, y₂]
        linear_combination -(27 * h0 + h2)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (by norm_num))
    have hc0s : c₀ + s = y₀ := by
      dsimp only [c₀, s]
      ring
    have hsum12 : A 1 + A 2 = s := by
      linear_combination h0.symm - hA0 - hc0s
    have hmuld : rootX₂ * d = y₁ - 27 * c₀ := by
      dsimp only [d]
      exact mul_div_cancel₀ _ hx₂
    have hdiff12 : A 1 - A 2 = d := by
      have hlin : rootX₂ * ((A 1 - A 2) - d) = 0 := by
        linear_combination h1.symm - 27 * hA0 - hmuld
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hx₂)
    have hA1 : A 1 = (s + d) / 2 := by
      linear_combination (hsum12 + hdiff12) / 2
    have hA2 : A 2 = (s - d) / 2 := by
      linear_combination (hsum12 - hdiff12) / 2
    ext i
    fin_cases i
    · exact hA0
    · exact hA1
    · exact hA2

/-- Binet / geometric closed form for `C_D` (Section 2.3, lines 574–586, recovering `\label{ecDt}`),
valid for all `n ≥ 1`: `C_D(n) = (2/3) x₁^n = (2/3) * 27^n`. -/
theorem countD_binet {n : ℕ} (hn : 1 ≤ n) :
    (countD n : ℂ) = (2 / 3 : ℂ) * rootX₁ ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  induction m with
  | zero =>
    rw [zero_add, countD_one, rootX₁_def]
    norm_num
  | succ k ih =>
    have hrec : (countD (k + 2) : ℂ) = 27 * countD (k + 1) := by
      exact_mod_cast countD_recurrence k
    rw [show k + 1 + 1 = k + 2 by omega, hrec, ih (by omega), rootX₁_def, pow_succ']
    ring

end

end Papers.arxiv_2512_22362
