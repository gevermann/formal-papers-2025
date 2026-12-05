module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.FourTangleSpectral
public import Papers.arxiv_2508_10410.FourTangleRecurrenceSolver
public import Papers.arxiv_2508_10410.CelticClosedForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed Forms for $a_1^{(n)}, \dots, a_{14}^{(n)}$ and
  Derivation of $\langle \mathit{CK}_4^{2n} \rangle$

Formalization of the closed-form state coefficients (`main.tex:649-690`), the closed form of
$\langle \overline{G_n} \rangle$ (`main.tex:742-743`), and the algebraic derivation of
Theorem 3.4 from Theorem 4.5 (`\label{eq:NTCK}`,
`main.tex:760-779`) of Franck Ramaharo, *The bracket polynomial of the Celtic link shadow
$CK_4^{2n}$* (`arXiv:2508.10410`), incorporating the sharp repairs for the four typographical
errors in the published display formulas (see `Papers/arxiv_2508_10410/Errata.lean` and
`README.md#formalization-notes`).

## Main results

* `Papers.arxiv_2508_10410.fundamentalCoeff_repaired_closedForms`: repaired closed-form
  formulas for all 14 state coefficients $a_1^{(n)}, \dots, a_{14}^{(n)}$ (`main.tex:649-690`).
* `Papers.arxiv_2508_10410.shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul`:
  repaired closed-form expression for $\langle \overline{G_n} \rangle$ (`main.tex:742-743`).
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_closedForm_from_tangleClosure`: algebraic
  derivation of Theorem 3.4 from Theorem 4.5
  (`\label{eq:NTCK}`, `main.tex:760-779`).

## Formalization Notes
* `main.tex:656`, `658`: constant term in $a_6^{(n)}, a_7^{(n)}$ corrected from `- 4` to `- 4 * r`.
* `main.tex:664`: constant term in $a_9^{(n)}$ corrected from `- 4 * q * x ^ 2` to
  `- 4 * q * r * x ^ 2`.
* `main.tex:687`: eigenvalue $\lambda_4$ corrected from `(p + q) / 2` to `(p - q) / 2`.
* `main.tex:743`: base of the second power in $\langle \overline{G_n} \rangle$ corrected from
  `(p + q) / 2` to `(p - q) / 2`.
-/

public section

namespace Papers.arxiv_2508_10410

open Polynomial Matrix

section ClosedFormsAndDerivation

private theorem fundamentalCoeff_closedForm_coord1 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 1) =
      (x + 1) ^ n * (2 * r * x ^ 2 - 4 * r) + (x + 2 - r) ^ n * ((r + 1) * x ^ 2 + 2 * x) +
        (x + 2 + r) ^ n * ((r - 1) * x ^ 2 - 2 * x) - 4 * r * x ^ 2 + 4 * r := by
  have hs := solve_rec6_r_coord x r q hr hq 1 (4 * r * x * (x ^ 2 - 2)) (-4 * r * x ^ 2 + 4 * r)
    (2 * r * x ^ 2 - 4 * r) ((r + 1) * x ^ 2 + 2 * x) ((r - 1) * x ^ 2 - 2 * x) n
    _ _ _ _ _ _ (stepEval_1 x)
    (by ring) (by ring) (by ring) (by ring_nf) (by ring_nf) (by ring_nf)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord2 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 2) =
      2 * x * ((x + 2 - r) ^ n * ((r + 1) * x + 2) +
        (x + 2 + r) ^ n * ((r - 1) * x - 2) - 2 * r * x) := by
  have hs := solve_rec6_r_coord x r q hr hq 2 (4 * r * x * (x ^ 2 - 2)) (-4 * r * x ^ 2) 0
    (2 * x * ((r + 1) * x + 2)) (2 * x * ((r - 1) * x - 2)) n
    _ _ _ _ _ _ (stepEval_2 x)
    (by ring) (by ring) (by ring) (by ring_nf) (by ring_nf) (by ring_nf)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord4 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 4) =
      x * ((x + 2 - r) ^ n * (-2 * x ^ 2 - 2 * x + 2 - 2 * r) +
        (x + 2 + r) ^ n * (2 * x ^ 2 + 2 * x - 2 - 2 * r) + 4 * r) := by
  have hs := solve_rec6_r_coord x r q hr hq 4 (4 * r * x * (x ^ 2 - 2)) (4 * r * x) 0
    (x * (-2 * x ^ 2 - 2 * x + 2 - 2 * r)) (x * (2 * x ^ 2 + 2 * x - 2 - 2 * r)) n
    _ _ _ _ _ _ (stepEval_4 x)
    (by ring) (by ring) (by ring) (by ring_nf) (by ring_nf) (by ring_nf)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord5 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) *
        Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 5) =
      x * ((x + 2 - r) ^ n * (-2 * x ^ 3 - (2 * r + 2) * x ^ 2 + 2 * x + 2 + 2 * r) +
        (x + 2 + r) ^ n * (2 * x ^ 3 + (2 - 2 * r) * x ^ 2 - 2 * x - 2 + 2 * r) +
        4 * r * x ^ 2 - 4 * r) := by
  have hs := solve_rec6_r_coord x r q hr hq 5
    (4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1)) (x * (4 * r * x ^ 2 - 4 * r)) 0
    (x * (-2 * x ^ 3 - (2 * r + 2) * x ^ 2 + 2 * x + 2 + 2 * r))
    (x * (2 * x ^ 3 + (2 - 2 * r) * x ^ 2 - 2 * x - 2 + 2 * r)) n
    _ _ _ _ _ _ (stepEval_5 x)
    (by ring) (by ring)
    (by ring_nf)
    (by ring_nf)
    (by ring_nf)
    (by ring_nf)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord8_succ {R : Type*} [CommRing R]
    [Invertible (2 : R)] (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat (n + 1)).coeff 8) =
      (x + 2 - r) ^ (n + 1) * q *
        (4 * x ^ 4 + 4 * x ^ 3 + (4 * r - 8) * x ^ 2 - 4 * x + 4 - 4 * r) +
      (x + 2 + r) ^ (n + 1) * q *
        (-4 * x ^ 4 - 4 * x ^ 3 + (4 * r + 8) * x ^ 2 + 4 * x - 4 - 4 * r) +
      ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ (n + 1) * r *
        (-4 * x ^ 5 - 10 * x ^ 4 + 4 * x ^ 3 + 24 * x ^ 2 + 8 * x - 8 + q * (-2 * x ^ 2 + 4)) +
      ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ (n + 1) * r *
        (4 * x ^ 5 + 10 * x ^ 4 - 4 * x ^ 3 - 24 * x ^ 2 - 8 * x + 8 + q * (-2 * x ^ 2 + 4)) -
      4 * q * r * x ^ 2 := by
  have hs := solve_rec6_rq_coord_succ x r q hr hq 8
    (4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q) (-4 * q * r * x ^ 2)
    (q * (4 * x ^ 4 + 4 * x ^ 3 + (4 * r - 8) * x ^ 2 - 4 * x + 4 - 4 * r))
    (q * (-4 * x ^ 4 - 4 * x ^ 3 + (4 * r + 8) * x ^ 2 + 4 * x - 4 - 4 * r))
    (r * (-4 * x ^ 5 - 10 * x ^ 4 + 4 * x ^ 3 + 24 * x ^ 2 + 8 * x - 8 + q * (-2 * x ^ 2 + 4)))
    (r * (4 * x ^ 5 + 10 * x ^ 4 - 4 * x ^ 3 - 24 * x ^ 2 - 8 * x + 8 + q * (-2 * x ^ 2 + 4))) n
    _ _ _ _ _ _ (stepEval_8 x)
    (by ring) (by ring) (by ring)
    (by rw [rec6Step4Rhs_def]; ring)
    (by rw [rec6Step5Rhs_def]; ring)
    (by rw [rec6Step6Rhs_def]; ring)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord8 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 8) =
      (x + 2 - r) ^ n * q * (4 * x ^ 4 + 4 * x ^ 3 + (4 * r - 8) * x ^ 2 - 4 * x + 4 - 4 * r) +
      (x + 2 + r) ^ n * q * (-4 * x ^ 4 - 4 * x ^ 3 + (4 * r + 8) * x ^ 2 + 4 * x - 4 - 4 * r) +
      ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n * r *
        (-4 * x ^ 5 - 10 * x ^ 4 + 4 * x ^ 3 + 24 * x ^ 2 + 8 * x - 8 + q * (-2 * x ^ 2 + 4)) +
      ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n * r *
        (4 * x ^ 5 + 10 * x ^ 4 - 4 * x ^ 3 - 24 * x ^ 2 - 8 * x + 8 + q * (-2 * x ^ 2 + 4)) -
      4 * q * r * x ^ 2 := by
  cases n with
  | zero =>
    have h0 : (fundamentalTangle.iterConcat 0).coeff 8 = fundamentalInitVec14 8 :=
      congrFun fundamentalTangle_iterConcat_bracketVec_zero 8
    rw [h0, (stepEval_8 x).1]
    simp only [mul_zero, pow_zero, one_mul]
    ring
  | succ n =>
    exact fundamentalCoeff_closedForm_coord8_succ x r q hr hq n

private theorem fundamentalCoeff_closedForm_coord9 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 9) =
      2 * ((x + 2 - r) ^ n * q * ((-r - 1) * x ^ 3 - 2 * x ^ 2 + (r + 1) * x + 2) +
        (x + 2 + r) ^ n * q * ((1 - r) * x ^ 3 + 2 * x ^ 2 + (r - 1) * x - 2) +
        ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n * r *
          (x ^ 5 + 2 * x ^ 4 + q * x ^ 3 - 2 * x ^ 2 - (2 * q + 4) * x - 4) +
        ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n * r *
          (-x ^ 5 - 2 * x ^ 4 + q * x ^ 3 + 2 * x ^ 2 + (4 - 2 * q) * x + 4) +
        2 * q * r * x) := by
  have hs := solve_rec6_rq_coord x r q hr hq 9
    (4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q) (4 * q * r * x)
    (2 * q * ((-r - 1) * x ^ 3 - 2 * x ^ 2 + (r + 1) * x + 2))
    (2 * q * ((1 - r) * x ^ 3 + 2 * x ^ 2 + (r - 1) * x - 2))
    (2 * r * (x ^ 5 + 2 * x ^ 4 + q * x ^ 3 - 2 * x ^ 2 - (2 * q + 4) * x - 4))
    (2 * r * (-x ^ 5 - 2 * x ^ 4 + q * x ^ 3 + 2 * x ^ 2 + (4 - 2 * q) * x + 4)) n
    _ _ _ _ _ _ (stepEval_9 x)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord10_succ {R : Type*} [CommRing R]
    [Invertible (2 : R)] (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat (n + 1)).coeff 10) =
      (x + 2 - r) ^ (n + 1) * q * ((-4 * r - 4) * x ^ 3 - 8 * x ^ 2 + (4 * r + 4) * x + 8) +
      (x + 2 + r) ^ (n + 1) * q * ((4 - 4 * r) * x ^ 3 + 8 * x ^ 2 + (4 * r - 4) * x - 8) +
      ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ (n + 1) * r *
        (-2 * x ^ 5 + 12 * x ^ 3 + 8 * x ^ 2 - 16 * x - 16 + q * (2 * x ^ 3 - 4 * x)) +
      ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ (n + 1) * r *
        (2 * x ^ 5 - 12 * x ^ 3 - 8 * x ^ 2 + 16 * x + 16 + q * (2 * x ^ 3 - 4 * x)) +
      4 * q * r * x ^ 3 := by
  have hs := solve_rec6_rq_coord_succ x r q hr hq 10
    (4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q) (4 * q * r * x ^ 3)
    (q * ((-4 * r - 4) * x ^ 3 - 8 * x ^ 2 + (4 * r + 4) * x + 8))
    (q * ((4 - 4 * r) * x ^ 3 + 8 * x ^ 2 + (4 * r - 4) * x - 8))
    (r * (-2 * x ^ 5 + 12 * x ^ 3 + 8 * x ^ 2 - 16 * x - 16 + q * (2 * x ^ 3 - 4 * x)))
    (r * (2 * x ^ 5 - 12 * x ^ 3 - 8 * x ^ 2 + 16 * x + 16 + q * (2 * x ^ 3 - 4 * x))) n
    _ _ _ _ _ _ (stepEval_10 x)
    (by ring) (by ring) (by ring)
    (by rw [rec6Step4Rhs_def]; ring)
    (by rw [rec6Step5Rhs_def]; ring)
    (by rw [rec6Step6Rhs_def]; ring)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord10 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 10) =
      (x + 2 - r) ^ n * q * ((-4 * r - 4) * x ^ 3 - 8 * x ^ 2 + (4 * r + 4) * x + 8) +
      (x + 2 + r) ^ n * q * ((4 - 4 * r) * x ^ 3 + 8 * x ^ 2 + (4 * r - 4) * x - 8) +
      ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n * r *
        (-2 * x ^ 5 + 12 * x ^ 3 + 8 * x ^ 2 - 16 * x - 16 + q * (2 * x ^ 3 - 4 * x)) +
      ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n * r *
        (2 * x ^ 5 - 12 * x ^ 3 - 8 * x ^ 2 + 16 * x + 16 + q * (2 * x ^ 3 - 4 * x)) +
      4 * q * r * x ^ 3 := by
  cases n with
  | zero =>
    have h0 : (fundamentalTangle.iterConcat 0).coeff 10 = fundamentalInitVec14 10 :=
      congrFun fundamentalTangle_iterConcat_bracketVec_zero 10
    rw [h0, (stepEval_10 x).1]
    simp only [mul_zero, pow_zero, one_mul]
    ring
  | succ n =>
    exact fundamentalCoeff_closedForm_coord10_succ x r q hr hq n

private theorem fundamentalCoeff_closedForm_coord11 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q *
        Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 11) =
      2 * ((x + 2 - r) ^ n * q * (2 * x ^ 3 + (2 * r + 2) * x ^ 2 - 2 * x - 2 - 2 * r) +
        (x + 2 + r) ^ n * q * (-2 * x ^ 3 + (2 * r - 2) * x ^ 2 + 2 * x + 2 - 2 * r) +
        ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n * r *
          (-x ^ 4 - 4 * x ^ 3 - q * x ^ 2 + 8 * x + 4 + 2 * q) +
        ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n * r *
          (x ^ 4 + 4 * x ^ 3 - q * x ^ 2 - 8 * x - 4 + 2 * q) -
        2 * q * r * x ^ 2) := by
  have hs := solve_rec6_rq_coord x r q hr hq 11
    (4 * r * x * (x ^ 2 - 2) * (x ^ 2 - 1) * q) (-4 * q * r * x ^ 2)
    (2 * q * (2 * x ^ 3 + (2 * r + 2) * x ^ 2 - 2 * x - 2 - 2 * r))
    (2 * q * (-2 * x ^ 3 + (2 * r - 2) * x ^ 2 + 2 * x + 2 - 2 * r))
    (2 * r * (-x ^ 4 - 4 * x ^ 3 - q * x ^ 2 + 8 * x + 4 + 2 * q))
    (2 * r * (x ^ 4 + 4 * x ^ 3 - q * x ^ 2 - 8 * x - 4 + 2 * q)) n
    _ _ _ _ _ _ (stepEval_11 x)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [hs]; ring

private theorem fundamentalCoeff_closedForm_coord12 {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    4 * r * x * (x ^ 2 - 2) * Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff 12) =
      (x + 1) ^ n * (-2 * r * x ^ 2 + 4 * r) + (x + 2 - r) ^ n * ((r + 1) * x ^ 2 + 2 * x) +
        (x + 2 + r) ^ n * ((r - 1) * x ^ 2 - 2 * x) - 4 * r := by
  have hs := solve_rec6_r_coord x r q hr hq 12 (4 * r * x * (x ^ 2 - 2)) (-4 * r)
    (-2 * r * x ^ 2 + 4 * r) ((r + 1) * x ^ 2 + 2 * x) ((r - 1) * x ^ 2 - 2 * x) n
    _ _ _ _ _ _ (stepEval_12 x)
    (by ring) (by ring)
    (by ring_nf)
    (by ring_nf)
    (by ring_nf)
    (by ring_nf)
  rw [hs]; ring

/-- Repaired closed-form formulas for the 14 state coefficients $a_1^{(n)}, \dots, a_{14}^{(n)}$
(`main.tex:649-690`), stated in denominator-cleared form with $D = 4 r x (x^2 - 2)$ over any
commutative ring `R` with `2` invertible, $r^2 = 2x + 3$, and
$q^2 = x^4 + 4x^3 + 12x^2 + 20x + 12$. -/
theorem fundamentalCoeff_repaired_closedForms {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x r q : R) (hr : r ^ 2 = 2 * x + 3)
    (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    let l1 := x + 1
    let l2 := x + 2 - r
    let l3 := x + 2 + r
    let l4 := (p - q) * ⅟2
    let l5 := (p + q) * ⅟2
    let D := 4 * r * x * (x ^ 2 - 2)
    let a : Fin 14 → R := fun i ↦ Polynomial.aeval x ((fundamentalTangle.iterConcat n).coeff i)
    a 0 = 1 ∧
    D * a 1 = l1 ^ n * (2 * r * x ^ 2 - 4 * r) + l2 ^ n * ((r + 1) * x ^ 2 + 2 * x) +
      l3 ^ n * ((r - 1) * x ^ 2 - 2 * x) - 4 * r * x ^ 2 + 4 * r ∧
    D * a 2 = 2 * x * (l2 ^ n * ((r + 1) * x + 2) + l3 ^ n * ((r - 1) * x - 2) - 2 * r * x) ∧
    a 3 = a 1 ∧
    D * a 4 = x * (l2 ^ n * (-2 * x ^ 2 - 2 * x + 2 - 2 * r) +
      l3 ^ n * (2 * x ^ 2 + 2 * x - 2 - 2 * r) + 4 * r) ∧
    D * (x ^ 2 - 1) * a 5 = x * (l2 ^ n * (-2 * x ^ 3 - (2 * r + 2) * x ^ 2 + 2 * x + 2 + 2 * r) +
      l3 ^ n * (2 * x ^ 3 + (2 - 2 * r) * x ^ 2 - 2 * x - 2 + 2 * r) + 4 * r * x ^ 2 - 4 * r) ∧
    a 6 = a 5 ∧
    a 7 = a 4 ∧
    D * (x ^ 2 - 1) * q * a 8 =
      l2 ^ n * q * (4 * x ^ 4 + 4 * x ^ 3 + (4 * r - 8) * x ^ 2 - 4 * x + 4 - 4 * r) +
      l3 ^ n * q * (-4 * x ^ 4 - 4 * x ^ 3 + (4 * r + 8) * x ^ 2 + 4 * x - 4 - 4 * r) +
      l4 ^ n * r * (-4 * x ^ 5 - 10 * x ^ 4 + 4 * x ^ 3 + 24 * x ^ 2 + 8 * x - 8 +
        q * (-2 * x ^ 2 + 4)) +
      l5 ^ n * r * (4 * x ^ 5 + 10 * x ^ 4 - 4 * x ^ 3 - 24 * x ^ 2 - 8 * x + 8 +
        q * (-2 * x ^ 2 + 4)) -
      4 * q * r * x ^ 2 ∧
    D * (x ^ 2 - 1) * q * a 9 =
      2 * (l2 ^ n * q * ((-r - 1) * x ^ 3 - 2 * x ^ 2 + (r + 1) * x + 2) +
        l3 ^ n * q * ((1 - r) * x ^ 3 + 2 * x ^ 2 + (r - 1) * x - 2) +
        l4 ^ n * r * (x ^ 5 + 2 * x ^ 4 + q * x ^ 3 - 2 * x ^ 2 - (2 * q + 4) * x - 4) +
        l5 ^ n * r * (-x ^ 5 - 2 * x ^ 4 + q * x ^ 3 + 2 * x ^ 2 + (4 - 2 * q) * x + 4) +
        2 * q * r * x) ∧
    D * (x ^ 2 - 1) * q * a 10 =
      l2 ^ n * q * ((-4 * r - 4) * x ^ 3 - 8 * x ^ 2 + (4 * r + 4) * x + 8) +
      l3 ^ n * q * ((4 - 4 * r) * x ^ 3 + 8 * x ^ 2 + (4 * r - 4) * x - 8) +
      l4 ^ n * r * (-2 * x ^ 5 + 12 * x ^ 3 + 8 * x ^ 2 - 16 * x - 16 + q * (2 * x ^ 3 - 4 * x)) +
      l5 ^ n * r * (2 * x ^ 5 - 12 * x ^ 3 - 8 * x ^ 2 + 16 * x + 16 + q * (2 * x ^ 3 - 4 * x)) +
      4 * q * r * x ^ 3 ∧
    D * (x ^ 2 - 1) * q * a 11 =
      2 * (l2 ^ n * q * (2 * x ^ 3 + (2 * r + 2) * x ^ 2 - 2 * x - 2 - 2 * r) +
        l3 ^ n * q * (-2 * x ^ 3 + (2 * r - 2) * x ^ 2 + 2 * x + 2 - 2 * r) +
        l4 ^ n * r * (-x ^ 4 - 4 * x ^ 3 - q * x ^ 2 + 8 * x + 4 + 2 * q) +
        l5 ^ n * r * (x ^ 4 + 4 * x ^ 3 - q * x ^ 2 - 8 * x - 4 + 2 * q) -
        2 * q * r * x ^ 2) ∧
    D * a 12 = l1 ^ n * (-2 * r * x ^ 2 + 4 * r) + l2 ^ n * ((r + 1) * x ^ 2 + 2 * x) +
      l3 ^ n * ((r - 1) * x ^ 2 - 2 * x) - 4 * r ∧
    a 13 = a 12 := by
  intro p l1 l2 l3 l4 l5 D a
  rcases fundamentalCoeff_symmetries n with ⟨hs0, hs3, hs6, hs7, hs13⟩
  have h1 : a 0 = 1 := by dsimp only [a]; rw [hs0]; simp
  have h4 : a 3 = a 1 := by dsimp only [a]; rw [hs3]
  have h7 : a 6 = a 5 := by dsimp only [a]; rw [hs6]
  have h8 : a 7 = a 4 := by dsimp only [a]; rw [hs7]
  have h14 : a 13 = a 12 := by dsimp only [a]; rw [hs13]
  exact ⟨h1,
    fundamentalCoeff_closedForm_coord1 x r q hr hq n,
    fundamentalCoeff_closedForm_coord2 x r q hr hq n,
    h4,
    fundamentalCoeff_closedForm_coord4 x r q hr hq n,
    fundamentalCoeff_closedForm_coord5 x r q hr hq n,
    h7, h8,
    fundamentalCoeff_closedForm_coord8 x r q hr hq n,
    fundamentalCoeff_closedForm_coord9 x r q hr hq n,
    fundamentalCoeff_closedForm_coord10 x r q hr hq n,
    fundamentalCoeff_closedForm_coord11 x r q hr hq n,
    fundamentalCoeff_closedForm_coord12 x r q hr hq n,
    h14⟩

/-- Repaired closed form for $\langle \overline{G_n} \rangle$ (`main.tex:742-743`):
$$2q \langle \overline{G_n} \rangle = x \left( \left(\frac{p + q}{2}\right)^n
(x^3 + 2x^2 + (q + 2)x + 2) - \left(\frac{p - q}{2}\right)^n
(x^3 + 2x^2 - (q - 2)x + 2) \right)$$
for all $n \ge 0$ (including $n = 0$, where
$\langle \overline{G_0} \rangle = \langle \overline{g_1} \rangle = x^2$). -/
theorem shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul
    {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    2 * q * Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat n).closure) =
      x *
        (((p + q) * ⅟2) ^ n * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
          ((p - q) * ⅟2) ^ n * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by
  intro p
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hpair : ∀ k,
      2 * q * Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat k).closure) =
        x * (((p + q) * ⅟2) ^ k * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
          ((p - q) * ⅟2) ^ k * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) ∧
      2 * q * Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat (k + 1)).closure) =
        x * (((p + q) * ⅟2) ^ (k + 1) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
          ((p - q) * ⅟2) ^ (k + 1) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by
    intro k
    induction k with
    | zero =>
      have hG0 : shadowBracket (fundamentalTangle.iterConcat 0).closure = Polynomial.X ^ 2 := by
        rw [shadowBracket_fundamentalTangle_iterConcat_closure,
          fundamentalTangle_iterConcat_bracketVec_zero,
          closureWeightVec14_def, fundamentalInitVec14_def]
        simp only [dotProduct,
          Fin.sum_univ_succ, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.default_eq_zero,
          Finset.univ_unique, Finset.sum_singleton]
        ring
      have hG1 : shadowBracket (fundamentalTangle.iterConcat 1).closure =
          Polynomial.X * (Polynomial.X + 1) ^ 3 := by
        rw [shadowBracket_fundamentalTangle_iterConcat_closure,
          fundamentalTangle_iterConcat_bracketVec_succ,
          fundamentalTangle_iterConcat_bracketVec_zero, statesMatrix14_def,
          closureWeightVec14_def, fundamentalInitVec14_def]
        simp only [dotProduct,
          Matrix.mulVec, Fin.sum_univ_succ, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.default_eq_zero,
          Finset.univ_unique, Finset.sum_singleton]
        ring
      refine ⟨?_, ?_⟩
      · rw [hG0]
        simp only [map_pow, Polynomial.aeval_X, pow_zero]
        ring
      · rw [hG1]
        simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one, Nat.zero_add, pow_one]
        calc
          2 * q * (x * (x + 1) ^ 3) = (2 * q * (x * (x + 1) ^ 3)) * (2 * ⅟2) := by rw [h22, mul_one]
          _ = x * ((p + q) * ⅟2 * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
                (p - q) * ⅟2 * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by dsimp only [p]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := shadowBracket_fundamentalTangle_iterConcat_closure_rec2 k
      rw [hrec]
      simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, map_ofNat, map_one]
      have hl5 : ((p + q) * ⅟2) ^ 2 = (x + 2) ^ 2 * ((p + q) * ⅟2) - (x + 1) ^ 3 := by
        calc
          ((p + q) * ⅟2) ^ 2 = (p ^ 2 + 2 * p * q + q ^ 2) * ⅟2 * ⅟2 := by ring
          _ = (2 * ((x + 2) ^ 2 * (p + q) - 2 * (x + 1) ^ 3)) * ⅟2 * ⅟2 := by
                dsimp only [p]; rw [hq]; ring
          _ = ((x + 2) ^ 2 * (p + q) - 2 * (x + 1) ^ 3) * (2 * ⅟2) * ⅟2 := by ring
          _ = ((x + 2) ^ 2 * (p + q) - 2 * (x + 1) ^ 3) * ⅟2 := by rw [h22, mul_one]
          _ = (x + 2) ^ 2 * ((p + q) * ⅟2) - (x + 1) ^ 3 * (2 * ⅟2) := by ring
          _ = (x + 2) ^ 2 * ((p + q) * ⅟2) - (x + 1) ^ 3 := by rw [h22, mul_one]
      have hl4 : ((p - q) * ⅟2) ^ 2 = (x + 2) ^ 2 * ((p - q) * ⅟2) - (x + 1) ^ 3 := by
        calc
          ((p - q) * ⅟2) ^ 2 = (p ^ 2 - 2 * p * q + q ^ 2) * ⅟2 * ⅟2 := by ring
          _ = (2 * ((x + 2) ^ 2 * (p - q) - 2 * (x + 1) ^ 3)) * ⅟2 * ⅟2 := by
                dsimp only [p]; rw [hq]; ring
          _ = ((x + 2) ^ 2 * (p - q) - 2 * (x + 1) ^ 3) * (2 * ⅟2) * ⅟2 := by ring
          _ = ((x + 2) ^ 2 * (p - q) - 2 * (x + 1) ^ 3) * ⅟2 := by rw [h22, mul_one]
          _ = (x + 2) ^ 2 * ((p - q) * ⅟2) - (x + 1) ^ 3 * (2 * ⅟2) := by ring
          _ = (x + 2) ^ 2 * ((p - q) * ⅟2) - (x + 1) ^ 3 := by rw [h22, mul_one]
      calc
        2 * q * ((x + 2) ^ 2 *
            Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat (k + 1)).closure) -
            (x + 1) ^ 3 *
            Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat k).closure))
          = (x + 2) ^ 2 *
              (2 * q *
                Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat (k + 1)).closure)) -
            (x + 1) ^ 3 *
              (2 * q *
                Polynomial.aeval x (shadowBracket (fundamentalTangle.iterConcat k).closure)) := by
              ring
        _ = (x + 2) ^ 2 * (x * (((p + q) * ⅟2) ^ (k + 1) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
              ((p - q) * ⅟2) ^ (k + 1) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2))) -
            (x + 1) ^ 3 * (x * (((p + q) * ⅟2) ^ k * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
              ((p - q) * ⅟2) ^ k * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2))) := by
              rw [ih.1, ih.2]
        _ = x * ((((p + q) * ⅟2) ^ k * ((x + 2) ^ 2 * ((p + q) * ⅟2) - (x + 1) ^ 3)) *
              (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
            (((p - q) * ⅟2) ^ k * ((x + 2) ^ 2 * ((p - q) * ⅟2) - (x + 1) ^ 3)) *
              (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by ring
        _ = x * (((p + q) * ⅟2) ^ (k + 2) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) -
              ((p - q) * ⅟2) ^ (k + 2) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)) := by
              rw [← hl5, ← hl4]; ring
  exact (hpair n).1

/-- Algebraic derivation of Theorem 3.4 (`\label{eq:Celticclosedform}`, `main.tex:760-779`)
from Theorem 4.5 (`\label{eq:NTCK}`,
$\langle \overline{G_{n+1}} \rangle = (x + 1)^2 \langle \mathit{CK}_4^{2(n+1)} \rangle$)
and the closed form of $\langle \overline{G_{n+1}} \rangle$. -/
theorem shadowBracket_celticShadow_closedForm_from_tangleClosure
    {R : Type*} [CommRing R] [Invertible (2 : R)]
    (x q : R) (hq : q ^ 2 = x ^ 4 + 4 * x ^ 3 + 12 * x ^ 2 + 20 * x + 12) (n : ℕ) :
    let p := x ^ 2 + 4 * x + 4
    (x + 1) ^ 2 * (2 * q * Polynomial.aeval x (shadowBracket (celticShadow n))) =
      (x + 1) ^ 2 * ((x ^ 2 + x) *
        ((x ^ 2 + 2 * x + 4 + q) * ((p + q) * ⅟2) ^ n -
          (x ^ 2 + 2 * x + 4 - q) * ((p - q) * ⅟2) ^ n)) := by
  intro p
  have h22 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have hbridge := congrArg (Polynomial.aeval x)
    (shadowBracket_fundamentalTangle_iterConcat_closure_eq_celtic n)
  simp only [map_mul, map_pow, map_add, Polynomial.aeval_X, map_one] at hbridge
  have hG := shadowBracket_fundamentalTangle_iterConcat_closure_closedForm_mul x q hq (n + 1)
  dsimp only [p] at hG ⊢
  have hfac_plus : ((x ^ 2 + 4 * x + 4 + q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2) =
      (x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 + q) := by
    calc
      ((x ^ 2 + 4 * x + 4 + q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2)
        = (x ^ 5 + 6 * x ^ 4 + (2 * q + 14) * x ^ 3 + (6 * q + 18) * x ^ 2 +
            (q ^ 2 + 6 * q + 16) * x + 8 + 2 * q) * ⅟2 := by ring
      _ = ((x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 + q)) * (2 * ⅟2) := by rw [hq]; ring
      _ = (x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 + q) := by rw [h22, mul_one]
  have hfac_minus : ((x ^ 2 + 4 * x + 4 - q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2) =
      (x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 - q) := by
    calc
      ((x ^ 2 + 4 * x + 4 - q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2)
        = (x ^ 5 + 6 * x ^ 4 + (14 - 2 * q) * x ^ 3 + (18 - 6 * q) * x ^ 2 +
            (q ^ 2 - 6 * q + 16) * x + 8 - 2 * q) * ⅟2 := by ring
      _ = ((x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 - q)) * (2 * ⅟2) := by rw [hq]; ring
      _ = (x + 1) ^ 3 * (x ^ 2 + 2 * x + 4 - q) := by rw [h22, mul_one]
  calc
    (x + 1) ^ 2 * (2 * q * Polynomial.aeval x (shadowBracket (celticShadow n)))
      = 2 * q * ((x + 1) ^ 2 * Polynomial.aeval x (shadowBracket (celticShadow n))) := by ring
    _ = 2 * q * Polynomial.aeval x
          (shadowBracket (fundamentalTangle.iterConcat (n + 1)).closure) := by
        rw [← hbridge]
    _ = x * (((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n *
          (((x ^ 2 + 4 * x + 4 + q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 + (q + 2) * x + 2)) -
        ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n *
          (((x ^ 2 + 4 * x + 4 - q) * ⅟2) * (x ^ 3 + 2 * x ^ 2 - (q - 2) * x + 2))) := by
        rw [hG]; ring
    _ = (x + 1) ^ 2 * ((x ^ 2 + x) *
          ((x ^ 2 + 2 * x + 4 + q) * ((x ^ 2 + 4 * x + 4 + q) * ⅟2) ^ n -
            (x ^ 2 + 2 * x + 4 - q) * ((x ^ 2 + 4 * x + 4 - q) * ⅟2) ^ n)) := by
        rw [hfac_plus, hfac_minus]; ring

end ClosedFormsAndDerivation

end Papers.arxiv_2508_10410
