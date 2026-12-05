module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Andrej Dujella and László Szalay, "Four squares from three numbers", arXiv:2506.14013
   (2025-06-16), https://arxiv.org/abs/2506.14013. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.Field.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parametric Polynomial Family and Algebraic Square Identities (`arXiv:2506.14013`)

This module formalizes the bivariate polynomial family $(a, r, b, c)$ in $(x, y)$ from Section 2
of Andrej Dujella and László Szalay, *Four squares from three numbers* (`arXiv:2506.14013`),
together with its integer-valued specializations for all integer solutions of
$x^2 - 4xy + y^2 = 1$, the product factorization of $abc$, the square identity for $abc + 1$,
the smaller-triple family $r_{\mathrm{small}} = A_n^2 R_{n-1} - A_{n-1} - 2$, and the positivity
and strict ordering $1 < a < b < c$ in the regime $0 \le y$ and $3y < x$.

## Main declarations

- **Polynomial formulas over $\mathbb{Q}$**: `Papers.arxiv_2506_14013.fourSqARat`,
  `fourSqRRat`, `fourSqBRat`, `fourSqCRat`, `fourSqKRat`, `fourSqRSmallRat`, `fourSqBSmallRat`,
  `fourSqCSmallRat`, `fourSqKSmallRat` (with `_def` lemmas).
- **Algebraic identities modulo $x^2 - 4xy + y^2 = 1$**: `fourSqARat_eq_sq_add_four`,
  `fourSqRRat_eq_sequence_form`, `fourSqCRat_eq_add_add_two_mul`, `fourSqARat_mul_BRat_add_one`,
  `fourSqARat_mul_CRat_add_one`, `fourSqBRat_mul_CRat_add_one`,
  `fourSqARat_mul_BRat_mul_CRat_eq`, `fourSqARat_mul_BRat_mul_CRat_add_one_eq_sq`,
  `fourSqRSmallRat_eq_sub`, `fourSqRSmallRat_eq_sequence_form`,
  `fourSqARat_mul_BSmallRat_add_one`,
  `fourSqARat_mul_BSmallRat_mul_CSmallRat_add_one_eq_sq`.
- **Integer-valued family on $x^2 - 4xy + y^2 = 1$**: `Papers.arxiv_2506_14013.fourSqPolyA`,
  `fourSqPolyR`, `fourSqPolyB`, `fourSqPolyC`, `fourSqPolyK`, rational compatibility lemmas,
  square-completion identities in $\mathbb{Z}$, and strict inequalities `1 < a < b < c` when
  $0 \le y$ and $3y < x$.

## Source correspondence

* `four-squares.tex`, Section 2:
  * Lines 162–170 (polynomial expressions for $a, r, b, c$ from $x^2 - 4xy + y^2 = 1$):
    `fourSqARat`, `fourSqRRat`, `fourSqBRat`, `fourSqCRat`,
    `fourSqARat_eq_sq_add_four`, `fourSqRRat_eq_sequence_form`,
    `fourSqCRat_eq_add_add_two_mul`, `fourSqARat_mul_BRat_add_one`,
    `fourSqARat_mul_CRat_add_one`, `fourSqBRat_mul_CRat_add_one`.
  * Lines 173–181 (factorization of $abc$ and square identity for $abc + 1$):
    `fourSqARat_mul_BRat_mul_CRat_eq`, `fourSqARat_mul_BRat_mul_CRat_add_one_eq_sq`,
    `fourSqPolyA_mul_B_mul_C_add_one`.
  * Line 146 (smaller triples $r = A_n^2 R_{n-1} - A_{n-1} - 2$): `fourSqRSmallRat`,
    `fourSqBSmallRat`, `fourSqCSmallRat`, `fourSqKSmallRat`, `fourSqRSmallRat_eq_sub`,
    `fourSqRSmallRat_eq_sequence_form`, `fourSqARat_mul_BSmallRat_add_one`,
    `fourSqARat_mul_BSmallRat_mul_CSmallRat_add_one_eq_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14013

/-! ### Rational polynomial definitions -/

/-- The rational polynomial $a(x, y) = 5x^2 - 12xy + 8y^2$. -/
def fourSqARat (x y : ℚ) : ℚ :=
  5 * x ^ 2 - 12 * x * y + 8 * y ^ 2

/-- Defining formula for `fourSqARat`. -/
theorem fourSqARat_def (x y : ℚ) :
    fourSqARat x y = 5 * x ^ 2 - 12 * x * y + 8 * y ^ 2 := rfl

/-- The rational polynomial
$r(x, y) = \frac{17}{2} x^3 - \frac{33}{2} x^2 y - \frac{5}{2} x^2 + 14 x y^2 + 6 x y -
7 y^3 - 4 y^2$. -/
def fourSqRRat (x y : ℚ) : ℚ :=
  (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y - (5 / 2) * x ^ 2 +
    14 * x * y ^ 2 + 6 * x * y - 7 * y ^ 3 - 4 * y ^ 2

/-- Defining formula for `fourSqRRat`. -/
theorem fourSqRRat_def (x y : ℚ) :
    fourSqRRat x y = (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y - (5 / 2) * x ^ 2 +
      14 * x * y ^ 2 + 6 * x * y - 7 * y ^ 3 - 4 * y ^ 2 := rfl

/-- The rational polynomial
$b(x, y) = \frac{31}{2} x^4 - \frac{55}{2} x^3 y + \frac{75}{2} x^2 y^2 - 25 x y^3 + 8 y^4 -
\frac{17}{2} x^3 + \frac{33}{2} x^2 y - 14 x y^2 + 7 y^3$. -/
def fourSqBRat (x y : ℚ) : ℚ :=
  (31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
    25 * x * y ^ 3 + 8 * y ^ 4 - (17 / 2) * x ^ 3 + (33 / 2) * x ^ 2 * y -
    14 * x * y ^ 2 + 7 * y ^ 3

/-- Defining formula for `fourSqBRat`. -/
theorem fourSqBRat_def (x y : ℚ) :
    fourSqBRat x y = (31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
      25 * x * y ^ 3 + 8 * y ^ 4 - (17 / 2) * x ^ 3 + (33 / 2) * x ^ 2 * y -
      14 * x * y ^ 2 + 7 * y ^ 3 := rfl

/-- The rational polynomial
$c(x, y) = \frac{31}{2} x^4 - \frac{55}{2} x^3 y + \frac{75}{2} x^2 y^2 - 25 x y^3 + 8 y^4 +
\frac{17}{2} x^3 - \frac{33}{2} x^2 y + 14 x y^2 - 7 y^3$. -/
def fourSqCRat (x y : ℚ) : ℚ :=
  (31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
    25 * x * y ^ 3 + 8 * y ^ 4 + (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y +
    14 * x * y ^ 2 - 7 * y ^ 3

/-- Defining formula for `fourSqCRat`. -/
theorem fourSqCRat_def (x y : ℚ) :
    fourSqCRat x y = (31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
      25 * x * y ^ 3 + 8 * y ^ 4 + (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y +
      14 * x * y ^ 2 - 7 * y ^ 3 := rfl

/-- The square-root polynomial
$K(x, y) = \frac{1}{2}(22 y^5 - 24 x y^4 - 8 x^2 y^3 + 84 x^3 y^2 - 119 x^4 y + 58 x^5)$
satisfying $a b c + 1 = K^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
def fourSqKRat (x y : ℚ) : ℚ :=
  (1 / 2) * (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
    119 * x ^ 4 * y + 58 * x ^ 5)

/-- Defining formula for `fourSqKRat`. -/
theorem fourSqKRat_def (x y : ℚ) :
    fourSqKRat x y = (1 / 2) * (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 +
      84 * x ^ 3 * y ^ 2 - 119 * x ^ 4 * y + 58 * x ^ 5) := rfl

/-! ### Algebraic identities modulo $x^2 - 4xy + y^2 = 1$ -/

/-- Relation $a(x, y) = (x + 2y)^2 + 4$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_eq_sq_add_four {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y = (x + 2 * y) ^ 2 + 4 := by
  rw [fourSqARat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  calc 5 * x ^ 2 - 12 * x * y + 8 * y ^ 2
    _ = (x + 2 * y) ^ 2 + 4 + 4 * (x ^ 2 - 4 * x * y + y ^ 2 - 1) := by ring
    _ = (x + 2 * y) ^ 2 + 4 := by rw [h0]; ring

/-- Relation $r(x, y) = (x + 2y)^2 \cdot \frac{5x - 3y - 1}{2} + (6x - y - 2)(x^2 - 4xy + y^2)$
when $x^2 - 4xy + y^2 = 1$, matching $A_n^2 R_n + A_{n+1} - 2$. -/
theorem fourSqRRat_eq_sequence_form {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqRRat x y = (x + 2 * y) ^ 2 * ((5 * x - 3 * y - 1) / 2) + (6 * x - y) - 2 := by
  rw [fourSqRRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  calc (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y - (5 / 2) * x ^ 2 +
        14 * x * y ^ 2 + 6 * x * y - 7 * y ^ 3 - 4 * y ^ 2
    _ = (x + 2 * y) ^ 2 * ((5 * x - 3 * y - 1) / 2) + (6 * x - y) - 2 +
          (6 * x - y - 2) * (x ^ 2 - 4 * x * y + y ^ 2 - 1) := by ring
    _ = (x + 2 * y) ^ 2 * ((5 * x - 3 * y - 1) / 2) + (6 * x - y) - 2 := by rw [h0]; ring

/-- Regularity relation $c(x, y) = a(x, y) + b(x, y) + 2 r(x, y)$ (identically in $x, y$). -/
theorem fourSqCRat_eq_add_add_two_mul (x y : ℚ) :
    fourSqCRat x y = fourSqARat x y + fourSqBRat x y + 2 * fourSqRRat x y := by
  rw [fourSqCRat_def, fourSqARat_def, fourSqBRat_def, fourSqRRat_def]
  ring

/-- Pairwise square completion $a b + 1 = r^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_BRat_add_one {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqBRat x y + 1 = fourSqRRat x y ^ 2 := by
  rw [fourSqARat_def, fourSqBRat_def, fourSqRRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  have hdiff :
      (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        ((31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
          25 * x * y ^ 3 + 8 * y ^ 4 - (17 / 2) * x ^ 3 + (33 / 2) * x ^ 2 * y -
          14 * x * y ^ 2 + 7 * y ^ 3) + 1 -
        ((17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y - (5 / 2) * x ^ 2 +
          14 * x * y ^ 2 + 6 * x * y - 7 * y ^ 3 - 4 * y ^ 2) ^ 2 =
      (x ^ 2 - 4 * x * y + y ^ 2 - 1) *
        ((21 / 4) * x ^ 4 - 22 * x ^ 3 * y + 38 * x ^ 2 * y ^ 2 - 40 * x * y ^ 3 +
          15 * y ^ 4 - x ^ 2 + 4 * x * y - y ^ 2 - 1) := by ring
  rw [h0, zero_mul] at hdiff
  linarith

/-- Pairwise square completion $a c + 1 = (a + r)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_CRat_add_one {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqCRat x y + 1 = (fourSqARat x y + fourSqRRat x y) ^ 2 := by
  rw [fourSqCRat_eq_add_add_two_mul]
  have hab := fourSqARat_mul_BRat_add_one h
  linarith [show fourSqARat x y * (fourSqARat x y + fourSqBRat x y + 2 * fourSqRRat x y) + 1 =
      (fourSqARat x y * fourSqBRat x y + 1) + fourSqARat x y ^ 2 +
        2 * fourSqARat x y * fourSqRRat x y by ring]

/-- Pairwise square completion $b c + 1 = (b + r)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqBRat_mul_CRat_add_one {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqBRat x y * fourSqCRat x y + 1 = (fourSqBRat x y + fourSqRRat x y) ^ 2 := by
  rw [fourSqCRat_eq_add_add_two_mul]
  have hab := fourSqARat_mul_BRat_add_one h
  linarith [show fourSqBRat x y * (fourSqARat x y + fourSqBRat x y + 2 * fourSqRRat x y) + 1 =
      (fourSqARat x y * fourSqBRat x y + 1) + fourSqBRat x y ^ 2 +
        2 * fourSqBRat x y * fourSqRRat x y by ring]

/-- Homogeneous factorization of $a b c$ modulo $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_BRat_mul_CRat_eq {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqBRat x y * fourSqCRat x y =
      (1 / 4) * (3 * y + 8 * x) * (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        (2 * y ^ 3 - 2 * x * y ^ 2 - 2 * x ^ 2 * y + 3 * x ^ 3) *
        (10 * y ^ 4 - 22 * x * y ^ 3 + 50 * x ^ 2 * y ^ 2 - 39 * x ^ 3 * y + 28 * x ^ 4) := by
  rw [fourSqARat_def, fourSqBRat_def, fourSqCRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  have hdiff :
      (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        ((31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
          25 * x * y ^ 3 + 8 * y ^ 4 - (17 / 2) * x ^ 3 + (33 / 2) * x ^ 2 * y -
          14 * x * y ^ 2 + 7 * y ^ 3) *
        ((31 / 2) * x ^ 4 - (55 / 2) * x ^ 3 * y + (75 / 2) * x ^ 2 * y ^ 2 -
          25 * x * y ^ 3 + 8 * y ^ 4 + (17 / 2) * x ^ 3 - (33 / 2) * x ^ 2 * y +
          14 * x * y ^ 2 - 7 * y ^ 3) -
      (1 / 4) * (3 * y + 8 * x) * (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        (2 * y ^ 3 - 2 * x * y ^ 2 - 2 * x ^ 2 * y + 3 * x ^ 3) *
        (10 * y ^ 4 - 22 * x * y ^ 3 + 50 * x ^ 2 * y ^ 2 - 39 * x ^ 3 * y + 28 * x ^ 4) =
      (x ^ 2 - 4 * x * y + y ^ 2 - 1) *
        ((1445 / 4) * x ^ 8 - (4539 / 2) * x ^ 7 * y + (25981 / 4) * x ^ 6 * y ^ 2 -
          11272 * x ^ 5 * y ^ 3 + 13189 * x ^ 4 * y ^ 4 - 10752 * x ^ 3 * y ^ 5 +
          6013 * x ^ 2 * y ^ 6 - 2156 * x * y ^ 7 + 392 * y ^ 8) := by ring
  rw [h0, zero_mul] at hdiff
  linarith

/-- Fourth square identity $a b c + 1 = K(x, y)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_BRat_mul_CRat_add_one_eq_sq {x y : ℚ}
    (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqBRat x y * fourSqCRat x y + 1 = fourSqKRat x y ^ 2 := by
  rw [fourSqARat_mul_BRat_mul_CRat_eq h, fourSqKRat_def]
  have h5 : (x ^ 2 - 4 * x * y + y ^ 2) ^ 5 = 1 := by rw [h, one_pow]
  have hid :
      (1 / 4 : ℚ) * (3 * y + 8 * x) * (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        (2 * y ^ 3 - 2 * x * y ^ 2 - 2 * x ^ 2 * y + 3 * x ^ 3) *
        (10 * y ^ 4 - 22 * x * y ^ 3 + 50 * x ^ 2 * y ^ 2 - 39 * x ^ 3 * y + 28 * x ^ 4) +
        (x ^ 2 - 4 * x * y + y ^ 2) ^ 5 =
      ((1 / 2) * (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
        119 * x ^ 4 * y + 58 * x ^ 5)) ^ 2 := by ring
  linarith

/-! ### Smaller-triple polynomial family (`r = A_n^2 R_{n-1} - A_{n-1} - 2`) -/

/-- Smaller-triple parameter
$r_{\mathrm{small}}(x, y) = \frac{7}{2} x^3 - \frac{29}{2} x^2 y + 30 x y^2 - 23 y^3 -
\frac{5}{2} x^2 + 6 x y - 4 y^2$. -/
def fourSqRSmallRat (x y : ℚ) : ℚ :=
  (7 / 2) * x ^ 3 - (29 / 2) * x ^ 2 * y + 30 * x * y ^ 2 - 23 * y ^ 3 -
    (5 / 2) * x ^ 2 + 6 * x * y - 4 * y ^ 2

/-- Defining formula for `fourSqRSmallRat`. -/
theorem fourSqRSmallRat_def (x y : ℚ) :
    fourSqRSmallRat x y = (7 / 2) * x ^ 3 - (29 / 2) * x ^ 2 * y + 30 * x * y ^ 2 - 23 * y ^ 3 -
      (5 / 2) * x ^ 2 + 6 * x * y - 4 * y ^ 2 := rfl

/-- Exact shift relation $r_{\mathrm{small}}(x, y) = r(x, y) - a(x, y)(x + 2y)$. -/
theorem fourSqRSmallRat_eq_sub (x y : ℚ) :
    fourSqRSmallRat x y = fourSqRRat x y - fourSqARat x y * (x + 2 * y) := by
  rw [fourSqRSmallRat_def, fourSqRRat_def, fourSqARat_def]
  ring

/-- Sequence form $r_{\mathrm{small}}(x, y) = (x + 2y)^2 \cdot \frac{3x - 7y - 1}{2} -
(9y - 2x) - 2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqRSmallRat_eq_sequence_form {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqRSmallRat x y =
      (x + 2 * y) ^ 2 * ((3 * x - 7 * y - 1) / 2) - (9 * y - 2 * x) - 2 := by
  rw [fourSqRSmallRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  calc (7 / 2) * x ^ 3 - (29 / 2) * x ^ 2 * y + 30 * x * y ^ 2 - 23 * y ^ 3 -
        (5 / 2) * x ^ 2 + 6 * x * y - 4 * y ^ 2
    _ = (x + 2 * y) ^ 2 * ((3 * x - 7 * y - 1) / 2) - (9 * y - 2 * x) - 2 -
          (9 * y - 2 * x + 2) * (x ^ 2 - 4 * x * y + y ^ 2 - 1) := by ring
    _ = (x + 2 * y) ^ 2 * ((3 * x - 7 * y - 1) / 2) - (9 * y - 2 * x) - 2 := by rw [h0]; ring

/-- Second coordinate $b_{\mathrm{small}}(x, y)$ of the smaller-triple family. -/
def fourSqBSmallRat (x y : ℚ) : ℚ :=
  (7 / 2) * x ^ 4 - (41 / 2) * x ^ 3 * y + (111 / 2) * x ^ 2 * y ^ 2 - 83 * x * y ^ 3 +
    68 * y ^ 4 - (7 / 2) * x ^ 3 + (29 / 2) * x ^ 2 * y - 30 * x * y ^ 2 + 23 * y ^ 3

/-- Defining formula for `fourSqBSmallRat`. -/
theorem fourSqBSmallRat_def (x y : ℚ) :
    fourSqBSmallRat x y = (7 / 2) * x ^ 4 - (41 / 2) * x ^ 3 * y + (111 / 2) * x ^ 2 * y ^ 2 -
      83 * x * y ^ 3 + 68 * y ^ 4 - (7 / 2) * x ^ 3 + (29 / 2) * x ^ 2 * y -
      30 * x * y ^ 2 + 23 * y ^ 3 := rfl

/-- Third coordinate $c_{\mathrm{small}}(x, y) = a + b_{\mathrm{small}} + 2 r_{\mathrm{small}}$
of the smaller-triple family. -/
def fourSqCSmallRat (x y : ℚ) : ℚ :=
  fourSqARat x y + fourSqBSmallRat x y + 2 * fourSqRSmallRat x y

/-- Defining formula for `fourSqCSmallRat`. -/
theorem fourSqCSmallRat_def (x y : ℚ) :
    fourSqCSmallRat x y = fourSqARat x y + fourSqBSmallRat x y + 2 * fourSqRSmallRat x y := rfl

/-- Square-root polynomial $K_{\mathrm{small}}(x, y)$ for
$a b_{\mathrm{small}} c_{\mathrm{small}} + 1$. -/
def fourSqKSmallRat (x y : ℚ) : ℚ :=
  (1 / 2) * (2 * x ^ 5 + 15 * x ^ 4 * y - 124 * x ^ 3 * y ^ 2 + 408 * x ^ 2 * y ^ 3 -
    616 * x * y ^ 4 + 362 * y ^ 5)

/-- Defining formula for `fourSqKSmallRat`. -/
theorem fourSqKSmallRat_def (x y : ℚ) :
    fourSqKSmallRat x y = (1 / 2) * (2 * x ^ 5 + 15 * x ^ 4 * y - 124 * x ^ 3 * y ^ 2 +
      408 * x ^ 2 * y ^ 3 - 616 * x * y ^ 4 + 362 * y ^ 5) := rfl

/-- Pairwise square completion $a b_{\mathrm{small}} + 1 = r_{\mathrm{small}}^2$ whenever
$x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_BSmallRat_add_one {x y : ℚ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqBSmallRat x y + 1 = fourSqRSmallRat x y ^ 2 := by
  rw [fourSqARat_def, fourSqBSmallRat_def, fourSqRSmallRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  have hdiff :
      (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        ((7 / 2) * x ^ 4 - (41 / 2) * x ^ 3 * y + (111 / 2) * x ^ 2 * y ^ 2 - 83 * x * y ^ 3 +
          68 * y ^ 4 - (7 / 2) * x ^ 3 + (29 / 2) * x ^ 2 * y - 30 * x * y ^ 2 + 23 * y ^ 3) + 1 -
        ((7 / 2) * x ^ 3 - (29 / 2) * x ^ 2 * y + 30 * x * y ^ 2 - 23 * y ^ 3 -
          (5 / 2) * x ^ 2 + 6 * x * y - 4 * y ^ 2) ^ 2 =
      (x ^ 2 - 4 * x * y + y ^ 2 - 1) *
        ((21 / 4) * x ^ 4 - 22 * x ^ 3 * y + 38 * x ^ 2 * y ^ 2 - 40 * x * y ^ 3 + 15 * y ^ 4 -
          x ^ 2 + 4 * x * y - y ^ 2 - 1) := by ring
  rw [h0, zero_mul] at hdiff
  linarith

/-- Fourth square identity $a b_{\mathrm{small}} c_{\mathrm{small}} + 1 = K_{\mathrm{small}}^2$
whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqARat_mul_BSmallRat_mul_CSmallRat_add_one_eq_sq {x y : ℚ}
    (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqARat x y * fourSqBSmallRat x y * fourSqCSmallRat x y + 1 = fourSqKSmallRat x y ^ 2 := by
  rw [fourSqCSmallRat_def, fourSqARat_def, fourSqBSmallRat_def, fourSqRSmallRat_def,
    fourSqKSmallRat_def]
  have h0 : x ^ 2 - 4 * x * y + y ^ 2 - 1 = 0 := sub_eq_zero.mpr h
  have hdiff :
      (5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) *
        ((7 / 2) * x ^ 4 - (41 / 2) * x ^ 3 * y + (111 / 2) * x ^ 2 * y ^ 2 - 83 * x * y ^ 3 +
          68 * y ^ 4 - (7 / 2) * x ^ 3 + (29 / 2) * x ^ 2 * y - 30 * x * y ^ 2 + 23 * y ^ 3) *
        ((5 * x ^ 2 - 12 * x * y + 8 * y ^ 2) +
          ((7 / 2) * x ^ 4 - (41 / 2) * x ^ 3 * y + (111 / 2) * x ^ 2 * y ^ 2 - 83 * x * y ^ 3 +
            68 * y ^ 4 - (7 / 2) * x ^ 3 + (29 / 2) * x ^ 2 * y - 30 * x * y ^ 2 + 23 * y ^ 3) +
          2 * ((7 / 2) * x ^ 3 - (29 / 2) * x ^ 2 * y + 30 * x * y ^ 2 - 23 * y ^ 3 -
            (5 / 2) * x ^ 2 + 6 * x * y - 4 * y ^ 2)) + 1 -
        ((1 / 2) * (2 * x ^ 5 + 15 * x ^ 4 * y - 124 * x ^ 3 * y ^ 2 + 408 * x ^ 2 * y ^ 3 -
          616 * x * y ^ 4 + 362 * y ^ 5)) ^ 2 =
      (x ^ 2 - 4 * x * y + y ^ 2 - 1) *
        ((241 / 4) * x ^ 8 - (1277 / 2) * x ^ 7 * y + (13269 / 4) * x ^ 6 * y ^ 2 -
          10706 * x ^ 5 * y ^ 3 + 23115 * x ^ 4 * y ^ 4 - 33648 * x ^ 3 * y ^ 5 +
          31641 * x ^ 2 * y ^ 6 - 17372 * x * y ^ 7 + 4231 * y ^ 8 -
          x ^ 6 + 12 * x ^ 5 * y - 51 * x ^ 4 * y ^ 2 + 88 * x ^ 3 * y ^ 3 -
          51 * x ^ 2 * y ^ 4 + 12 * x * y ^ 5 - y ^ 6 -
          x ^ 4 + 8 * x ^ 3 * y - 18 * x ^ 2 * y ^ 2 + 8 * x * y ^ 3 - y ^ 4 -
          x ^ 2 + 4 * x * y - y ^ 2 - 1) := by ring
  rw [h0, zero_mul] at hdiff
  linarith

/-! ### Integer realizations on $x^2 - 4xy + y^2 = 1$ -/

private lemma parity_sum_of_hom {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    (x + y) % 2 = 1 := by
  have hmod : (x ^ 2 - 4 * x * y + y ^ 2) % 2 = 1 % 2 := by rw [h]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hx, hy] at hmod ⊢

/-- Integer polynomial $a(x, y) = 5x^2 - 12xy + 8y^2$. -/
def fourSqPolyA (x y : ℤ) : ℤ :=
  5 * x ^ 2 - 12 * x * y + 8 * y ^ 2

/-- Defining formula for `fourSqPolyA`. -/
theorem fourSqPolyA_def (x y : ℤ) :
    fourSqPolyA x y = 5 * x ^ 2 - 12 * x * y + 8 * y ^ 2 := rfl

/-- Integer value of $r(x, y)$ obtained by dividing
$17 x^3 - 33 x^2 y - 5 x^2 + 28 x y^2 + 12 x y - 14 y^3 - 8 y^2$ by $2$. -/
def fourSqPolyR (x y : ℤ) : ℤ :=
  (17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
    14 * y ^ 3 - 8 * y ^ 2) / 2

/-- Defining formula for `fourSqPolyR`. -/
theorem fourSqPolyR_def (x y : ℤ) :
    fourSqPolyR x y =
      (17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
        14 * y ^ 3 - 8 * y ^ 2) / 2 := rfl

/-- Integer value of $b(x, y)$ obtained by dividing the doubled polynomial by $2$. -/
def fourSqPolyB (x y : ℤ) : ℤ :=
  (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 -
    17 * x ^ 3 + 33 * x ^ 2 * y - 28 * x * y ^ 2 + 14 * y ^ 3) / 2

/-- Defining formula for `fourSqPolyB`. -/
theorem fourSqPolyB_def (x y : ℤ) :
    fourSqPolyB x y =
      (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 -
        17 * x ^ 3 + 33 * x ^ 2 * y - 28 * x * y ^ 2 + 14 * y ^ 3) / 2 := rfl

/-- Integer value of $c(x, y)$ obtained by dividing the doubled polynomial by $2$. -/
def fourSqPolyC (x y : ℤ) : ℤ :=
  (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 +
    17 * x ^ 3 - 33 * x ^ 2 * y + 28 * x * y ^ 2 - 14 * y ^ 3) / 2

/-- Defining formula for `fourSqPolyC`. -/
theorem fourSqPolyC_def (x y : ℤ) :
    fourSqPolyC x y =
      (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 +
        17 * x ^ 3 - 33 * x ^ 2 * y + 28 * x * y ^ 2 - 14 * y ^ 3) / 2 := rfl

/-- Integer value of $K(x, y)$ obtained by dividing
$22 y^5 - 24 x y^4 - 8 x^2 y^3 + 84 x^3 y^2 - 119 x^4 y + 58 x^5$ by $2$. -/
def fourSqPolyK (x y : ℤ) : ℤ :=
  (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
    119 * x ^ 4 * y + 58 * x ^ 5) / 2

/-- Defining formula for `fourSqPolyK`. -/
theorem fourSqPolyK_def (x y : ℤ) :
    fourSqPolyK x y =
      (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
        119 * x ^ 4 * y + 58 * x ^ 5) / 2 := rfl

private lemma two_dvd_of_hom_parity {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) (f : ℤ → ℤ → ℤ)
    (hf : ∀ a b : ℤ, (a + b) % 2 = 1 → f a b % 2 = 0) : 2 ∣ f x y :=
  Int.dvd_of_emod_eq_zero (hf x y (parity_sum_of_hom h))

private lemma two_dvd_fourSqPolyR_num {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    2 ∣ (17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
      14 * y ^ 3 - 8 * y ^ 2) := by
  refine two_dvd_of_hom_parity h
    (fun a b ↦ 17 * a ^ 3 - 33 * a ^ 2 * b - 5 * a ^ 2 + 28 * a * b ^ 2 + 12 * a * b -
      14 * b ^ 3 - 8 * b ^ 2) fun a b hs ↦ ?_
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, ha, hb] at hs ⊢

private lemma two_dvd_fourSqPolyB_num {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    2 ∣ (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 -
      17 * x ^ 3 + 33 * x ^ 2 * y - 28 * x * y ^ 2 + 14 * y ^ 3) := by
  refine two_dvd_of_hom_parity h
    (fun a b ↦ 31 * a ^ 4 - 55 * a ^ 3 * b + 75 * a ^ 2 * b ^ 2 - 50 * a * b ^ 3 + 16 * b ^ 4 -
      17 * a ^ 3 + 33 * a ^ 2 * b - 28 * a * b ^ 2 + 14 * b ^ 3) fun a b hs ↦ ?_
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, ha, hb] at hs ⊢

private lemma two_dvd_fourSqPolyC_num {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    2 ∣ (31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 +
      17 * x ^ 3 - 33 * x ^ 2 * y + 28 * x * y ^ 2 - 14 * y ^ 3) := by
  refine two_dvd_of_hom_parity h
    (fun a b ↦ 31 * a ^ 4 - 55 * a ^ 3 * b + 75 * a ^ 2 * b ^ 2 - 50 * a * b ^ 3 + 16 * b ^ 4 +
      17 * a ^ 3 - 33 * a ^ 2 * b + 28 * a * b ^ 2 - 14 * b ^ 3) fun a b hs ↦ ?_
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, ha, hb] at hs ⊢

private lemma two_dvd_fourSqPolyK_num {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    2 ∣ (22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
      119 * x ^ 4 * y + 58 * x ^ 5) := by
  refine two_dvd_of_hom_parity h
    (fun a b ↦ 22 * b ^ 5 - 24 * a * b ^ 4 - 8 * a ^ 2 * b ^ 3 + 84 * a ^ 3 * b ^ 2 -
      119 * a ^ 4 * b + 58 * a ^ 5) fun a b hs ↦ ?_
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_succ, ha, hb] at hs ⊢

/-- Rational cast of `fourSqPolyA` matches `fourSqARat`. -/
@[simp]
theorem coe_fourSqPolyA (x y : ℤ) :
    (fourSqPolyA x y : ℚ) = fourSqARat x y := by
  rw [fourSqPolyA_def, fourSqARat_def]
  push_cast
  ring

/-- Rational cast of `fourSqPolyR` matches `fourSqRRat` whenever $x^2 - 4xy + y^2 = 1$. -/
theorem coe_fourSqPolyR {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    (fourSqPolyR x y : ℚ) = fourSqRRat x y := by
  have h2 : 2 * fourSqPolyR x y =
      17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
        14 * y ^ 3 - 8 * y ^ 2 := Int.mul_ediv_cancel' (two_dvd_fourSqPolyR_num h)
  have h2q : (2 : ℚ) * (fourSqPolyR x y : ℚ) =
      17 * (x : ℚ) ^ 3 - 33 * (x : ℚ) ^ 2 * y - 5 * (x : ℚ) ^ 2 +
        28 * (x : ℚ) * y ^ 2 + 12 * (x : ℚ) * y - 14 * (y : ℚ) ^ 3 - 8 * (y : ℚ) ^ 2 := by
    exact_mod_cast h2
  rw [fourSqRRat_def]
  linarith

/-- Rational cast of `fourSqPolyB` matches `fourSqBRat` whenever $x^2 - 4xy + y^2 = 1$. -/
theorem coe_fourSqPolyB {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    (fourSqPolyB x y : ℚ) = fourSqBRat x y := by
  have h2 : 2 * fourSqPolyB x y =
      31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 -
        17 * x ^ 3 + 33 * x ^ 2 * y - 28 * x * y ^ 2 + 14 * y ^ 3 :=
    Int.mul_ediv_cancel' (two_dvd_fourSqPolyB_num h)
  have h2q : (2 : ℚ) * (fourSqPolyB x y : ℚ) =
      31 * (x : ℚ) ^ 4 - 55 * (x : ℚ) ^ 3 * y + 75 * (x : ℚ) ^ 2 * y ^ 2 -
        50 * (x : ℚ) * y ^ 3 + 16 * (y : ℚ) ^ 4 - 17 * (x : ℚ) ^ 3 +
        33 * (x : ℚ) ^ 2 * y - 28 * (x : ℚ) * y ^ 2 + 14 * (y : ℚ) ^ 3 := by
    exact_mod_cast h2
  rw [fourSqBRat_def]
  linarith

/-- Rational cast of `fourSqPolyC` matches `fourSqCRat` whenever $x^2 - 4xy + y^2 = 1$. -/
theorem coe_fourSqPolyC {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    (fourSqPolyC x y : ℚ) = fourSqCRat x y := by
  have h2 : 2 * fourSqPolyC x y =
      31 * x ^ 4 - 55 * x ^ 3 * y + 75 * x ^ 2 * y ^ 2 - 50 * x * y ^ 3 + 16 * y ^ 4 +
        17 * x ^ 3 - 33 * x ^ 2 * y + 28 * x * y ^ 2 - 14 * y ^ 3 :=
    Int.mul_ediv_cancel' (two_dvd_fourSqPolyC_num h)
  have h2q : (2 : ℚ) * (fourSqPolyC x y : ℚ) =
      31 * (x : ℚ) ^ 4 - 55 * (x : ℚ) ^ 3 * y + 75 * (x : ℚ) ^ 2 * y ^ 2 -
        50 * (x : ℚ) * y ^ 3 + 16 * (y : ℚ) ^ 4 + 17 * (x : ℚ) ^ 3 -
        33 * (x : ℚ) ^ 2 * y + 28 * (x : ℚ) * y ^ 2 - 14 * (y : ℚ) ^ 3 := by
    exact_mod_cast h2
  rw [fourSqCRat_def]
  linarith

/-- Rational cast of `fourSqPolyK` matches `fourSqKRat` whenever $x^2 - 4xy + y^2 = 1$. -/
theorem coe_fourSqPolyK {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    (fourSqPolyK x y : ℚ) = fourSqKRat x y := by
  have h2 : 2 * fourSqPolyK x y =
      22 * y ^ 5 - 24 * x * y ^ 4 - 8 * x ^ 2 * y ^ 3 + 84 * x ^ 3 * y ^ 2 -
        119 * x ^ 4 * y + 58 * x ^ 5 :=
    Int.mul_ediv_cancel' (two_dvd_fourSqPolyK_num h)
  have h2q : (2 : ℚ) * (fourSqPolyK x y : ℚ) =
      22 * (y : ℚ) ^ 5 - 24 * (x : ℚ) * y ^ 4 - 8 * (x : ℚ) ^ 2 * y ^ 3 +
        84 * (x : ℚ) ^ 3 * y ^ 2 - 119 * (x : ℚ) ^ 4 * y + 58 * (x : ℚ) ^ 5 := by
    exact_mod_cast h2
  rw [fourSqKRat_def]
  linarith

/-- Regularity $c = a + b + 2r$ in $\mathbb{Z}$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqPolyC_eq_add_add_two_mul {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqPolyC x y = fourSqPolyA x y + fourSqPolyB x y + 2 * fourSqPolyR x y := by
  have hq : (fourSqPolyC x y : ℚ) =
      (fourSqPolyA x y + fourSqPolyB x y + 2 * fourSqPolyR x y : ℤ) := by
    push_cast
    rw [coe_fourSqPolyC h, coe_fourSqPolyA, coe_fourSqPolyB h, coe_fourSqPolyR h]
    exact fourSqCRat_eq_add_add_two_mul x y
  exact_mod_cast hq

/-- Integer square identity $a b + 1 = r^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqPolyA_mul_B_add_one {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqPolyA x y * fourSqPolyB x y + 1 = fourSqPolyR x y ^ 2 := by
  have hq : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast h
  have hid := fourSqARat_mul_BRat_add_one hq
  rw [← coe_fourSqPolyA, ← coe_fourSqPolyB h, ← coe_fourSqPolyR h] at hid
  exact_mod_cast hid

/-- Integer square identity $a c + 1 = (a + r)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqPolyA_mul_C_add_one {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqPolyA x y * fourSqPolyC x y + 1 = (fourSqPolyA x y + fourSqPolyR x y) ^ 2 := by
  have hq : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast h
  have hid := fourSqARat_mul_CRat_add_one hq
  rw [← coe_fourSqPolyA, ← coe_fourSqPolyC h, ← coe_fourSqPolyR h] at hid
  exact_mod_cast hid

/-- Integer square identity $b c + 1 = (b + r)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqPolyB_mul_C_add_one {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqPolyB x y * fourSqPolyC x y + 1 = (fourSqPolyB x y + fourSqPolyR x y) ^ 2 := by
  have hq : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast h
  have hid := fourSqBRat_mul_CRat_add_one hq
  rw [← coe_fourSqPolyB h, ← coe_fourSqPolyC h, ← coe_fourSqPolyR h] at hid
  exact_mod_cast hid

/-- Integer square identity $a b c + 1 = K(x, y)^2$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem fourSqPolyA_mul_B_mul_C_add_one {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    fourSqPolyA x y * fourSqPolyB x y * fourSqPolyC x y + 1 = fourSqPolyK x y ^ 2 := by
  have hq : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast h
  have hid := fourSqARat_mul_BRat_mul_CRat_add_one_eq_sq hq
  rw [← coe_fourSqPolyA, ← coe_fourSqPolyB h, ← coe_fourSqPolyC h, ← coe_fourSqPolyK h] at hid
  exact_mod_cast hid

/-- Lower bound $4 < a(x, y)$ whenever $x^2 - 4xy + y^2 = 1$. -/
theorem four_lt_fourSqPolyA {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1) :
    4 < fourSqPolyA x y := by
  have hq : (x : ℚ) ^ 2 - 4 * x * y + y ^ 2 = 1 := by exact_mod_cast h
  have ha := fourSqARat_eq_sq_add_four hq
  rw [← coe_fourSqPolyA] at ha
  have haZ : fourSqPolyA x y = (x + 2 * y) ^ 2 + 4 := by exact_mod_cast ha
  have hne : x + 2 * y ≠ 0 := by
    intro h0
    have hx : x = -2 * y := by linarith
    rw [hx] at h
    have hsq : 13 * y ^ 2 = 1 := by linarith
    have hy0 : y ^ 2 = 0 ∨ 1 ≤ y ^ 2 := by
      rcases eq_or_ne y 0 with rfl | hyn
      · left; ring
      · right; nlinarith
    omega
  nlinarith [sq_pos_iff.mpr hne]

/-- Positivity and strict inequalities $1 < a < b < c$ and $0 < r$ whenever
$x^2 - 4xy + y^2 = 1$, $0 \le y$, and $3y < x$. -/
theorem one_lt_fourSqPoly_ordered {x y : ℤ} (h : x ^ 2 - 4 * x * y + y ^ 2 = 1)
    (hy : 0 ≤ y) (hxy : 3 * y < x) :
    1 < fourSqPolyA x y ∧ fourSqPolyA x y < fourSqPolyB x y ∧
      fourSqPolyB x y < fourSqPolyC x y ∧ 0 < fourSqPolyR x y := by
  have ha4 : 4 < fourSqPolyA x y := four_lt_fourSqPolyA h
  have ha1 : 1 < fourSqPolyA x y := by omega
  have hr2 : 2 * fourSqPolyR x y =
      17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
        14 * y ^ 3 - 8 * y ^ 2 := Int.mul_ediv_cancel' (two_dvd_fourSqPolyR_num h)
  have hr_pos : 0 < fourSqPolyR x y := by
    have h3 : 0 < 17 * x ^ 3 - 33 * x ^ 2 * y - 5 * x ^ 2 + 28 * x * y ^ 2 + 12 * x * y -
        14 * y ^ 3 - 8 * y ^ 2 := by
      have hm1 : 0 ≤ (x - 3 * y - 1) * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
      have hm2 : 0 ≤ (x - 3 * y) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
      have hm3 : 0 ≤ (x - 3 * y) * x * y :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) hy
      nlinarith
    omega
  have hc_eq : fourSqPolyC x y = fourSqPolyA x y + fourSqPolyB x y + 2 * fourSqPolyR x y :=
    fourSqPolyC_eq_add_add_two_mul h
  have hbc : fourSqPolyB x y < fourSqPolyC x y := by omega
  have hab : fourSqPolyA x y < fourSqPolyB x y := by
    have hab1 : fourSqPolyA x y * fourSqPolyB x y + 1 = fourSqPolyR x y ^ 2 :=
      fourSqPolyA_mul_B_add_one h
    have ha_lt_r : fourSqPolyA x y < fourSqPolyR x y := by
      have hdiff2 : 2 * (fourSqPolyR x y - fourSqPolyA x y) =
          17 * x ^ 3 - 33 * x ^ 2 * y - 15 * x ^ 2 + 28 * x * y ^ 2 + 36 * x * y -
            14 * y ^ 3 - 24 * y ^ 2 := by
        rw [mul_sub, hr2, fourSqPolyA_def]; ring
      have hpos : 0 < 17 * x ^ 3 - 33 * x ^ 2 * y - 15 * x ^ 2 + 28 * x * y ^ 2 + 36 * x * y -
          14 * y ^ 3 - 24 * y ^ 2 := by
        have hm1 : 0 ≤ (x - 3 * y - 1) * x ^ 2 := mul_nonneg (by omega) (sq_nonneg x)
        have hm2 : 0 ≤ (x - 3 * y - 1) * y ^ 2 := mul_nonneg (by omega) (sq_nonneg y)
        nlinarith
      omega
    nlinarith
  exact ⟨ha1, hab, hbc, hr_pos⟩

end Papers.arxiv_2506_14013
