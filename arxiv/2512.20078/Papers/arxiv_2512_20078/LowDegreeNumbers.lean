module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hyunseok Lee,
   Kyo-Shin Hwang, "Degenerate Euler- Seidel Method for degenerate Bernoulli, Euler, and
   Genocchi polynomials", arXiv:2512.20078 (v1), https://arxiv.org/abs/2512.20078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20078.DegeneratePolynomials

/-!
# Explicit Low-Degree Formulas for Degenerate Bernoulli, Euler, and Genocchi Numbers

This module formalizes the explicit polynomial evaluations in $\lambda$ for the low-degree
degenerate Bernoulli numbers $\beta_{0,\lambda},\dots,\beta_{5,\lambda}$, degenerate Euler
numbers $\mathcal{E}_{0,\lambda},\dots,\mathcal{E}_{6,\lambda}$, and degenerate Genocchi numbers
$\mathcal{G}_{1,\lambda},\dots,\mathcal{G}_{7,\lambda}$ over any commutative
$\mathbb{Q}$-algebra $R$.

## Main declarations

- `Papers.arxiv_2512_20078.degenerateBernoulliNum_zero`,
  `Papers.arxiv_2512_20078.degenerateBernoulliNum_one`,
  `Papers.arxiv_2512_20078.degenerateBernoulliNum_two`: 1-line recalls of
  `Bernoulli.degenerateBernoulliNum_{zero,one,two}` for
  $\beta_{0,\lambda}, \beta_{1,\lambda}, \beta_{2,\lambda}$
- `Papers.arxiv_2512_20078.degenerateBernoulliNum_three`,
  `Papers.arxiv_2512_20078.degenerateBernoulliNum_four`,
  `Papers.arxiv_2512_20078.degenerateBernoulliNum_five`: explicit evaluations of
  $\beta_{3,\lambda}, \beta_{4,\lambda}, \beta_{5,\lambda}$
- `Papers.arxiv_2512_20078.degenerateEulerNumber_zero`,
  `Papers.arxiv_2512_20078.degenerateEulerNumber_one`,
  `Papers.arxiv_2512_20078.degenerateEulerNumber_two`: 1-line recalls of
  `Bernoulli.degenerateEulerNumber_{zero,one,two}` for
  $\mathcal{E}_{0,\lambda}, \mathcal{E}_{1,\lambda}, \mathcal{E}_{2,\lambda}$
- `Papers.arxiv_2512_20078.degenerateEulerNumber_three` through
  `Papers.arxiv_2512_20078.degenerateEulerNumber_six`: explicit evaluations of
  $\mathcal{E}_{3,\lambda}, \dots, \mathcal{E}_{6,\lambda}$
- `Papers.arxiv_2512_20078.degenerateGenocchiNum_one` through
  `Papers.arxiv_2512_20078.degenerateGenocchiNum_seven`: explicit evaluations of
  $\mathcal{G}_{1,\lambda}, \dots, \mathcal{G}_{7,\lambda}$

## Source correspondence

Source: `arXiv:2512.20078`
(`No.12_Degenerate_Euler-Seidel_matheod_for_degnerate_Bernoulli_and_Euler_polynomials.tex`,
`arXiv:2512.20078v1`):
- Equation `\eqref{18}`: `degenerateBernoulliNum_zero` through `degenerateBernoulliNum_five`
- Equation `\eqref{21}`: `degenerateEulerNumber_zero` through `degenerateEulerNumber_six`
- Equation `\eqref{24}`: `degenerateGenocchiNum_one` through `degenerateGenocchiNum_seven`

## Formalization notes

- Equation `\eqref{18}` prints $\beta_{3,\lambda} = -\frac{1}{4} + \frac{1}{4}\lambda^3$ without
  the factor $\lambda$ on $-\frac{1}{4}$; expanding `\eqref{17}` gives
  $\beta_{3,\lambda} = -\frac{1}{4}\lambda + \frac{1}{4}\lambda^3$, proved in
  `degenerateBernoulliNum_three`. In addition, `degenerateBernoulliNum_one` and
  `degenerateBernoulliNum_two` recall the factored forms $\frac{1}{2}(\lambda - 1)$ and
  $\frac{1}{6}(1 - \lambda^2)$ matching `\eqref{18}` up to ring equivalence.
- Equation `\eqref{21}` prints differing $\lambda^{\ge 2}$ coefficients for
  $\mathcal{E}_{3,\lambda},\dots,\mathcal{E}_{6,\lambda}$; the exact polynomial identities
  following from `\eqref{20}` are proved in `degenerateEulerNumber_three` through
  `degenerateEulerNumber_six`.
- Equation `\eqref{24}` propagates those $\lambda^{\ge 2}$ coefficient adjustments from
  `\eqref{21}` to $\mathcal{G}_{4,\lambda},\dots,\mathcal{G}_{7,\lambda}$; the exact polynomial
  identities following from `\eqref{23}` are proved in `degenerateGenocchiNum_four` through
  `degenerateGenocchiNum_seven`.
-/

public section

namespace Papers.arxiv_2512_20078

open Finset Polynomial

/-! ### Explicit low-degree formulas for degenerate Bernoulli, Euler, and Genocchi numbers -/

section LowDegreeFormulas

private lemma poly_degenerateBernoulliNum_three :
    Bernoulli.degenerateBernoulliNum (Polynomial.X : ℚ[X]) 3 =
      Polynomial.C (-1 / 4) * Polynomial.X + Polynomial.C (1 / 4) * Polynomial.X ^ 3 := by
  rw [Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ]
  have hc0 : (((3 + 1).choose 0 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 1 / 4 := by
    have : (3 + 1 : ℕ).choose 0 = 1 := by decide
    rw [this]; norm_num
  have hc1 : (((3 + 1).choose 1 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 1 := by
    have : (3 + 1 : ℕ).choose 1 = 4 := by decide
    rw [this]; norm_num
  have hc2 : (((3 + 1).choose 2 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) + 1) = 3 / 2 := by
    have : (3 + 1 : ℕ).choose 2 = 6 := by decide
    rw [this]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_sub,
    show (3 + 1 - 0 : ℕ) = 4 by rfl, show (3 + 1 - 1 : ℕ) = 3 by rfl,
    show (3 + 1 - 2 : ℕ) = 2 by rfl,
    Bernoulli.degenerateBernoulli_zero, Bernoulli.degenerateBernoulli_one,
    ← Bernoulli.degenerateBernoulliNum_def (n := 2), Bernoulli.degenerateBernoulliNum_two,
    hc0, hc1, hc2]
  rw [show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_1]
  ring_nf
  ext k
  rcases k with _ | _ | _ | _ | k <;>
    simp [-map_mul, -map_pow, ← map_mul Polynomial.C] <;> norm_num

private lemma poly_degenerateBernoulliNum_four :
    Bernoulli.degenerateBernoulliNum (Polynomial.X : ℚ[X]) 4 =
      Polynomial.C (-1 / 30) + Polynomial.C (2 / 3) * Polynomial.X ^ 2 +
        Polynomial.C (-19 / 30) * Polynomial.X ^ 4 := by
  rw [Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ]
  have hc0 : (((4 + 1).choose 0 : ℕ) : ℚ) / (((4 : ℕ) : ℚ) + 1) = 1 / 5 := by
    have : (4 + 1 : ℕ).choose 0 = 1 := by decide
    rw [this]; norm_num
  have hc1 : (((4 + 1).choose 1 : ℕ) : ℚ) / (((4 : ℕ) : ℚ) + 1) = 1 := by
    have : (4 + 1 : ℕ).choose 1 = 5 := by decide
    rw [this]; norm_num
  have hc2 : (((4 + 1).choose 2 : ℕ) : ℚ) / (((4 : ℕ) : ℚ) + 1) = 2 := by
    have : (4 + 1 : ℕ).choose 2 = 10 := by decide
    rw [this]; norm_num
  have hc3 : (((4 + 1).choose 3 : ℕ) : ℚ) / (((4 : ℕ) : ℚ) + 1) = 2 := by
    have : (4 + 1 : ℕ).choose 3 = 10 := by decide
    rw [this]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_sub,
    show (4 + 1 - 0 : ℕ) = 5 by rfl, show (4 + 1 - 1 : ℕ) = 4 by rfl,
    show (4 + 1 - 2 : ℕ) = 3 by rfl, show (4 + 1 - 3 : ℕ) = 2 by rfl,
    Bernoulli.degenerateBernoulli_zero, Bernoulli.degenerateBernoulli_one,
    ← Bernoulli.degenerateBernoulliNum_def (n := 2), Bernoulli.degenerateBernoulliNum_two,
    ← Bernoulli.degenerateBernoulliNum_def (n := 3),
    hc0, hc1, hc2, hc3]
  rw [show (5 : ℕ) = 4 + 1 by rfl, degenerateDescFactorial_succ,
    show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    poly_degenerateBernoulliNum_three]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_1]
  ring_nf
  ext k
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp [-map_mul, -map_pow, ← map_mul Polynomial.C] <;> norm_num

private lemma poly_degenerateBernoulliNum_five :
    Bernoulli.degenerateBernoulliNum (Polynomial.X : ℚ[X]) 5 =
      Polynomial.C (1 / 4) * Polynomial.X + Polynomial.C (-5 / 2) * Polynomial.X ^ 3 +
        Polynomial.C (9 / 4) * Polynomial.X ^ 5 := by
  rw [Bernoulli.degenerateBernoulliNum_def, Bernoulli.degenerateBernoulli_eq_sub_sum,
    degenerateDescFactorial_zero_arg_succ]
  have hc0 : (((5 + 1).choose 0 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 1 / 6 := by
    have : (5 + 1 : ℕ).choose 0 = 1 := by decide
    rw [this]; norm_num
  have hc1 : (((5 + 1).choose 1 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 1 := by
    have : (5 + 1 : ℕ).choose 1 = 6 := by decide
    rw [this]; norm_num
  have hc2 : (((5 + 1).choose 2 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 5 / 2 := by
    have : (5 + 1 : ℕ).choose 2 = 15 := by decide
    rw [this]; norm_num
  have hc3 : (((5 + 1).choose 3 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 10 / 3 := by
    have : (5 + 1 : ℕ).choose 3 = 20 := by decide
    rw [this]; norm_num
  have hc4 : (((5 + 1).choose 4 : ℕ) : ℚ) / (((5 : ℕ) : ℚ) + 1) = 5 / 2 := by
    have : (5 + 1 : ℕ).choose 4 = 15 := by decide
    rw [this]; norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_sub,
    show (5 + 1 - 0 : ℕ) = 6 by rfl, show (5 + 1 - 1 : ℕ) = 5 by rfl,
    show (5 + 1 - 2 : ℕ) = 4 by rfl, show (5 + 1 - 3 : ℕ) = 3 by rfl,
    show (5 + 1 - 4 : ℕ) = 2 by rfl,
    Bernoulli.degenerateBernoulli_zero, Bernoulli.degenerateBernoulli_one,
    ← Bernoulli.degenerateBernoulliNum_def (n := 2), Bernoulli.degenerateBernoulliNum_two,
    ← Bernoulli.degenerateBernoulliNum_def (n := 3),
    ← Bernoulli.degenerateBernoulliNum_def (n := 4),
    hc0, hc1, hc2, hc3, hc4]
  rw [show (6 : ℕ) = 5 + 1 by rfl, degenerateDescFactorial_succ,
    show (5 : ℕ) = 4 + 1 by rfl, degenerateDescFactorial_succ,
    show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    poly_degenerateBernoulliNum_three, poly_degenerateBernoulliNum_four]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_1]
  ring_nf
  ext k
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp [-map_mul, -map_pow, ← map_mul Polynomial.C] <;> norm_num

private lemma poly_degenerateEulerNumber_three :
    Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) 3 =
      Polynomial.C (1 / 4) - Polynomial.X ^ 2 := by
  rw [degenerateEulerNumber_eq_sub_sum]
  have hc2 : (3 : ℕ).choose 2 = 3 := by decide
  simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, hc2,
    show (3 - 0 : ℕ) = 3 by rfl, show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl,
    degenerateDescFactorial_one, Bernoulli.degenerateEulerNumber_zero,
    Bernoulli.degenerateEulerNumber_one, Bernoulli.degenerateEulerNumber_two]
  rw [show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_1]
  ring_nf
  simp only [← Polynomial.C_ofNat, ← Polynomial.C_pow]
  ext k
  rcases k with _ | _ | _ | k <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_mul_C,
      Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

private lemma poly_degenerateEulerNumber_four :
    Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) 4 =
      Polynomial.C (-3 / 2) * Polynomial.X + 3 * Polynomial.X ^ 3 := by
  rw [degenerateEulerNumber_eq_sub_sum]
  have hc2 : (4 : ℕ).choose 2 = 6 := by decide
  have hc3 : (4 : ℕ).choose 3 = 4 := by decide
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.choose_zero_right, Nat.choose_one_right, hc2, hc3,
    show (4 - 0 : ℕ) = 4 by rfl, show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
    show (4 - 3 : ℕ) = 1 by rfl, degenerateDescFactorial_one,
    Bernoulli.degenerateEulerNumber_zero, Bernoulli.degenerateEulerNumber_one,
    Bernoulli.degenerateEulerNumber_two]
  rw [show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    poly_degenerateEulerNumber_three]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_ofNat, ← Polynomial.C_1]
  ring_nf
  simp only [← Polynomial.C_ofNat, ← Polynomial.C_pow]
  ext k
  rcases k with _ | _ | _ | _ | k <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_X, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

private lemma poly_degenerateEulerNumber_five :
    Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) 5 =
      Polynomial.C (-1 / 2) + Polynomial.C (35 / 4) * Polynomial.X ^ 2 - 12 * Polynomial.X ^ 4 := by
  rw [degenerateEulerNumber_eq_sub_sum]
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hc3 : (5 : ℕ).choose 3 = 10 := by decide
  have hc4 : (5 : ℕ).choose 4 = 5 := by decide
  simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, hc2, hc3, hc4,
    show (5 - 0 : ℕ) = 5 by rfl, show (5 - 1 : ℕ) = 4 by rfl, show (5 - 2 : ℕ) = 3 by rfl,
    show (5 - 3 : ℕ) = 2 by rfl, show (5 - 4 : ℕ) = 1 by rfl, degenerateDescFactorial_one,
    Bernoulli.degenerateEulerNumber_zero, Bernoulli.degenerateEulerNumber_one,
    Bernoulli.degenerateEulerNumber_two]
  rw [show (5 : ℕ) = 4 + 1 by rfl, degenerateDescFactorial_succ,
    show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    poly_degenerateEulerNumber_three, poly_degenerateEulerNumber_four]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_ofNat, ← Polynomial.C_1]
  ring_nf
  simp only [← Polynomial.C_ofNat, ← Polynomial.C_pow]
  ext k
  rcases k with _ | _ | _ | _ | _ | k <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

private lemma poly_degenerateEulerNumber_six :
    Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) 6 =
      Polynomial.C (15 / 2) * Polynomial.X + Polynomial.C (-225 / 4) * Polynomial.X ^ 3 +
        60 * Polynomial.X ^ 5 := by
  rw [degenerateEulerNumber_eq_sub_sum]
  have hc2 : (6 : ℕ).choose 2 = 15 := by decide
  have hc3 : (6 : ℕ).choose 3 = 20 := by decide
  have hc4 : (6 : ℕ).choose 4 = 15 := by decide
  have hc5 : (6 : ℕ).choose 5 = 6 := by decide
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.choose_zero_right, Nat.choose_one_right, hc2, hc3, hc4, hc5,
    show (6 - 0 : ℕ) = 6 by rfl, show (6 - 1 : ℕ) = 5 by rfl, show (6 - 2 : ℕ) = 4 by rfl,
    show (6 - 3 : ℕ) = 3 by rfl, show (6 - 4 : ℕ) = 2 by rfl, show (6 - 5 : ℕ) = 1 by rfl,
    degenerateDescFactorial_one, Bernoulli.degenerateEulerNumber_zero,
    Bernoulli.degenerateEulerNumber_one, Bernoulli.degenerateEulerNumber_two]
  rw [show (6 : ℕ) = 5 + 1 by rfl, degenerateDescFactorial_succ,
    show (5 : ℕ) = 4 + 1 by rfl, degenerateDescFactorial_succ,
    show (4 : ℕ) = 3 + 1 by rfl, degenerateDescFactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, degenerateDescFactorial_succ, degenerateDescFactorial_two,
    poly_degenerateEulerNumber_three, poly_degenerateEulerNumber_four,
    poly_degenerateEulerNumber_five]
  simp only [Polynomial.algebraMap_eq, ← Polynomial.C_ofNat, ← Polynomial.C_1]
  ring_nf
  simp only [← Polynomial.C_ofNat, ← Polynomial.C_pow]
  ext k
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.coeff_X, Nat.reduceEqDiff, ↓reduceIte] <;>
    norm_num

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Zeroth degenerate Bernoulli number: $\beta_{0,\lambda} = 1$. -/
theorem degenerateBernoulliNum_zero (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 0 = 1 :=
  Bernoulli.degenerateBernoulliNum_zero lam

/-- First degenerate Bernoulli number: $\beta_{1,\lambda} = \frac{1}{2}(\lambda - 1)$. -/
theorem degenerateBernoulliNum_one (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 1 = algebraMap ℚ R (1 / 2) * (lam - 1) :=
  Bernoulli.degenerateBernoulliNum_one lam

/-- Second degenerate Bernoulli number: $\beta_{2,\lambda} = \frac{1}{6}(1 - \lambda^2)$. -/
theorem degenerateBernoulliNum_two (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 2 = algebraMap ℚ R (1 / 6) * (1 - lam ^ 2) :=
  Bernoulli.degenerateBernoulliNum_two lam

/-- Third degenerate Bernoulli number: $\beta_{3,\lambda} = -\frac{1}{4}\lambda +
\frac{1}{4}\lambda^3$. -/
theorem degenerateBernoulliNum_three (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 3 =
      algebraMap ℚ R (-1 / 4) * lam + algebraMap ℚ R (1 / 4) * lam ^ 3 := by
  have h := congr_arg (Polynomial.aeval lam) poly_degenerateBernoulliNum_three
  rw [← RingHom.coe_coe, RingHom.map_degenerateBernoulliNum, RingHom.coe_coe] at h
  simpa only [Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow] using h

/-- Fourth degenerate Bernoulli number: $\beta_{4,\lambda} = -\frac{1}{30} +
\frac{2}{3}\lambda^2 - \frac{19}{30}\lambda^4$. -/
theorem degenerateBernoulliNum_four (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 4 =
      algebraMap ℚ R (-1 / 30) + algebraMap ℚ R (2 / 3) * lam ^ 2 +
        algebraMap ℚ R (-19 / 30) * lam ^ 4 := by
  have h := congr_arg (Polynomial.aeval lam) poly_degenerateBernoulliNum_four
  rw [← RingHom.coe_coe, RingHom.map_degenerateBernoulliNum, RingHom.coe_coe] at h
  simpa only [Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow] using h

/-- Fifth degenerate Bernoulli number: $\beta_{5,\lambda} = \frac{1}{4}\lambda -
\frac{5}{2}\lambda^3 + \frac{9}{4}\lambda^5$. -/
theorem degenerateBernoulliNum_five (lam : R) :
    Bernoulli.degenerateBernoulliNum lam 5 =
      algebraMap ℚ R (1 / 4) * lam + algebraMap ℚ R (-5 / 2) * lam ^ 3 +
        algebraMap ℚ R (9 / 4) * lam ^ 5 := by
  have h := congr_arg (Polynomial.aeval lam) poly_degenerateBernoulliNum_five
  rw [← RingHom.coe_coe, RingHom.map_degenerateBernoulliNum, RingHom.coe_coe] at h
  simpa only [Polynomial.aeval_X, Polynomial.aeval_C, map_add, map_mul, map_pow] using h

/-- Zeroth degenerate Euler number: $\mathcal{E}_{0,\lambda} = 1$. -/
theorem degenerateEulerNumber_zero (lam : R) :
    Bernoulli.degenerateEulerNumber lam 0 = 1 :=
  Bernoulli.degenerateEulerNumber_zero lam

/-- First degenerate Euler number: $\mathcal{E}_{1,\lambda} = -\frac{1}{2}$. -/
theorem degenerateEulerNumber_one (lam : R) :
    Bernoulli.degenerateEulerNumber lam 1 = algebraMap ℚ R (-1 / 2) :=
  Bernoulli.degenerateEulerNumber_one lam

/-- Second degenerate Euler number: $\mathcal{E}_{2,\lambda} = \frac{1}{2}\lambda$. -/
theorem degenerateEulerNumber_two (lam : R) :
    Bernoulli.degenerateEulerNumber lam 2 = algebraMap ℚ R (1 / 2) * lam :=
  Bernoulli.degenerateEulerNumber_two lam

/-- Third degenerate Euler number: $\mathcal{E}_{3,\lambda} = \frac{1}{4} - \lambda^2$. -/
theorem degenerateEulerNumber_three (lam : R) :
    Bernoulli.degenerateEulerNumber lam 3 = algebraMap ℚ R (1 / 4) - lam ^ 2 := by
  have h := congr_arg (Polynomial.aeval lam).toRingHom poly_degenerateEulerNumber_three
  rw [Bernoulli.map_degenerateEulerNumber] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Polynomial.aeval_C,
    map_sub, map_pow] using h

/-- Fourth degenerate Euler number: $\mathcal{E}_{4,\lambda} = -\frac{3}{2}\lambda + 3\lambda^3$. -/
theorem degenerateEulerNumber_four (lam : R) :
    Bernoulli.degenerateEulerNumber lam 4 = algebraMap ℚ R (-3 / 2) * lam + 3 * lam ^ 3 := by
  have h := congr_arg (Polynomial.aeval lam).toRingHom poly_degenerateEulerNumber_four
  rw [Bernoulli.map_degenerateEulerNumber] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Polynomial.aeval_C,
    map_add, map_mul, map_pow, map_ofNat] using h

/-- Fifth degenerate Euler number: $\mathcal{E}_{5,\lambda} = -\frac{1}{2} +
\frac{35}{4}\lambda^2 - 12\lambda^4$. -/
theorem degenerateEulerNumber_five (lam : R) :
    Bernoulli.degenerateEulerNumber lam 5 =
      algebraMap ℚ R (-1 / 2) + algebraMap ℚ R (35 / 4) * lam ^ 2 - 12 * lam ^ 4 := by
  have h := congr_arg (Polynomial.aeval lam).toRingHom poly_degenerateEulerNumber_five
  rw [Bernoulli.map_degenerateEulerNumber] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Polynomial.aeval_C,
    map_add, map_sub, map_mul, map_pow, map_ofNat] using h

/-- Sixth degenerate Euler number: $\mathcal{E}_{6,\lambda} = \frac{15}{2}\lambda -
\frac{225}{4}\lambda^3 + 60\lambda^5$. -/
theorem degenerateEulerNumber_six (lam : R) :
    Bernoulli.degenerateEulerNumber lam 6 =
      algebraMap ℚ R (15 / 2) * lam + algebraMap ℚ R (-225 / 4) * lam ^ 3 + 60 * lam ^ 5 := by
  have h := congr_arg (Polynomial.aeval lam).toRingHom poly_degenerateEulerNumber_six
  rw [Bernoulli.map_degenerateEulerNumber] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Polynomial.aeval_C,
    map_add, map_mul, map_pow, map_ofNat] using h

/-- First degenerate Genocchi number: $\mathcal{G}_{1,\lambda} = 1$. -/
theorem degenerateGenocchiNum_one (lam : R) : degenerateGenocchiNum lam 1 = 1 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber,
    Bernoulli.degenerateEulerNumber_zero]
  norm_num

/-- Second degenerate Genocchi number: $\mathcal{G}_{2,\lambda} = -1$. -/
theorem degenerateGenocchiNum_two (lam : R) : degenerateGenocchiNum lam 2 = -1 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber,
    Bernoulli.degenerateEulerNumber_one, Nat.cast_one, one_add_one_eq_two,
    ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_one (algebraMap ℚ R), ← map_neg]
  congr 1
  norm_num

/-- Third degenerate Genocchi number: $\mathcal{G}_{3,\lambda} = \frac{3}{2}\lambda$. -/
theorem degenerateGenocchiNum_three (lam : R) :
    degenerateGenocchiNum lam 3 = algebraMap ℚ R (3 / 2) * lam := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber,
    Bernoulli.degenerateEulerNumber_two, ← mul_assoc]
  have h3 : ((2 : ℕ) : R) + 1 = algebraMap ℚ R 3 := by rw [map_ofNat]; norm_num
  rw [h3, ← map_mul]
  congr 2
  norm_num

/-- Fourth degenerate Genocchi number: $\mathcal{G}_{4,\lambda} = 1 - 4\lambda^2$. -/
theorem degenerateGenocchiNum_four (lam : R) :
    degenerateGenocchiNum lam 4 = 1 - 4 * lam ^ 2 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber, degenerateEulerNumber_three]
  have h4 : ((3 : ℕ) : R) + 1 = algebraMap ℚ R 4 := by rw [map_ofNat]; norm_num
  have h41 : algebraMap ℚ R 4 * algebraMap ℚ R (1 / 4) = 1 := by
    rw [← map_mul, ← map_one (algebraMap ℚ R)]; congr 1; norm_num
  have h4' : algebraMap ℚ R 4 = (4 : R) := map_ofNat (algebraMap ℚ R) 4
  rw [mul_sub, h4, h41, h4']

/-- Fifth degenerate Genocchi number: $\mathcal{G}_{5,\lambda} = -\frac{15}{2}\lambda +
15\lambda^3$. -/
theorem degenerateGenocchiNum_five (lam : R) :
    degenerateGenocchiNum lam 5 = algebraMap ℚ R (-15 / 2) * lam + 15 * lam ^ 3 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber, degenerateEulerNumber_four]
  have h5 : ((4 : ℕ) : R) + 1 = algebraMap ℚ R 5 := by rw [map_ofNat]; norm_num
  have h5a : algebraMap ℚ R 5 * algebraMap ℚ R (-3 / 2) = algebraMap ℚ R (-15 / 2) := by
    rw [← map_mul]; congr 1; norm_num
  have h5' : algebraMap ℚ R 5 = (5 : R) := map_ofNat (algebraMap ℚ R) 5
  rw [mul_add, ← mul_assoc, h5, h5a, h5']
  ring

/-- Sixth degenerate Genocchi number: $\mathcal{G}_{6,\lambda} = -3 + \frac{105}{2}\lambda^2 -
72\lambda^4$. -/
theorem degenerateGenocchiNum_six (lam : R) :
    degenerateGenocchiNum lam 6 =
      -3 + algebraMap ℚ R (105 / 2) * lam ^ 2 - 72 * lam ^ 4 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber, degenerateEulerNumber_five]
  have h6 : ((5 : ℕ) : R) + 1 = algebraMap ℚ R 6 := by rw [map_ofNat]; norm_num
  have h6a : algebraMap ℚ R 6 * algebraMap ℚ R (-1 / 2) = -3 := by
    have h3 : algebraMap ℚ R 3 = (3 : R) := map_ofNat (algebraMap ℚ R) 3
    rw [← map_mul, ← h3, ← map_neg]; congr 1; norm_num
  have h6b : algebraMap ℚ R 6 * algebraMap ℚ R (35 / 4) = algebraMap ℚ R (105 / 2) := by
    rw [← map_mul]; congr 1; norm_num
  have h6' : algebraMap ℚ R 6 = (6 : R) := map_ofNat (algebraMap ℚ R) 6
  rw [mul_sub, mul_add, ← mul_assoc, h6, h6a, h6b, h6']
  ring

/-- Seventh degenerate Genocchi number: $\mathcal{G}_{7,\lambda} = \frac{105}{2}\lambda -
\frac{1575}{4}\lambda^3 + 420\lambda^5$. -/
theorem degenerateGenocchiNum_seven (lam : R) :
    degenerateGenocchiNum lam 7 =
      algebraMap ℚ R (105 / 2) * lam + algebraMap ℚ R (-1575 / 4) * lam ^ 3 + 420 * lam ^ 5 := by
  rw [degenerateGenocchiNum_succ_eq_mul_degenerateEulerNumber, degenerateEulerNumber_six]
  have h7 : ((6 : ℕ) : R) + 1 = algebraMap ℚ R 7 := by rw [map_ofNat]; norm_num
  have h7a : algebraMap ℚ R 7 * algebraMap ℚ R (15 / 2) = algebraMap ℚ R (105 / 2) := by
    rw [← map_mul]; congr 1; norm_num
  have h7b : algebraMap ℚ R 7 * algebraMap ℚ R (-225 / 4) = algebraMap ℚ R (-1575 / 4) := by
    rw [← map_mul]; congr 1; norm_num
  have h7' : algebraMap ℚ R 7 = (7 : R) := map_ofNat (algebraMap ℚ R) 7
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, h7, h7a, h7b, h7']
  ring

end LowDegreeFormulas

end Papers.arxiv_2512_20078
