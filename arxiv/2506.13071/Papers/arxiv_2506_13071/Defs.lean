module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriel Barretto, Zachary Lubberts,
   "Limiting distributions of ratios of Binomial random variables", arXiv:2506.13071,
   https://arxiv.org/abs/2506.13071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Algebraic Identities for Binomial Ratios

Core definitions, Taylor expansion components, algebraic identities, discrete Kullback--Leibler
divergence, and measurability lemmas for ratios of independent Binomial random variables,
following Barretto and Lubberts (*Limiting distributions of ratios of Binomial random variables*,
`arXiv:2506.13071`).

## Main declarations

- `Papers.arxiv_2506_13071.binomialRatioFun`, `Papers.arxiv_2506_13071.binomialRatioFun_def`,
  `Papers.arxiv_2506_13071.binomialRatioFun_pos`,
  `Papers.arxiv_2506_13071.binomialRatioFun_nonneg`,
  `Papers.arxiv_2506_13071.binomialRatioFun_eq_rpow_mul_rpow`: deterministic ratio
  `x ^ s / (x + y) ^ r`, positivity/nonnegativity, and negative-exponent product identity.
- `Papers.arxiv_2506_13071.binomialRatio`, `Papers.arxiv_2506_13071.binomialRatio_def`,
  `Papers.arxiv_2506_13071.binomialRatio_nonneg`,
  `Papers.arxiv_2506_13071.binomialRatioLiteral`,
  `Papers.arxiv_2506_13071.binomialRatioLiteral_def`: ratio random variables `X ^ s / (X + Y) ^ r`
  and the exponent-transposed expression `X ^ r / (X + Y) ^ s`.
- `Papers.arxiv_2506_13071.binomialRatioGrad`, `Papers.arxiv_2506_13071.binomialRatioGrad_def`,
  `Papers.arxiv_2506_13071.binomialRatioGrad_apply_zero`,
  `Papers.arxiv_2506_13071.binomialRatioGrad_apply_one`,
  `Papers.arxiv_2506_13071.binomialRatioHessian`,
  `Papers.arxiv_2506_13071.binomialRatioHessian_def`,
  `Papers.arxiv_2506_13071.isSymm_binomialRatioHessian`,
  `Papers.arxiv_2506_13071.isHermitian_binomialRatioHessian`: first- and second-order partial
  derivatives (gradient in `EuclideanSpace ℝ (Fin 2)` and symmetric `2 × 2` Hessian matrix).
- `Papers.arxiv_2506_13071.binomialRatioLinear`,
  `Papers.arxiv_2506_13071.binomialRatioLinear_def`,
  `Papers.arxiv_2506_13071.binomialRatioLinear_eq`,
  `Papers.arxiv_2506_13071.binomialRatioLinear_eq_coeffs`,
  `Papers.arxiv_2506_13071.binomialRatioLinear_eq_standardized`,
  `Papers.arxiv_2506_13071.binomialRatioRemainder`,
  `Papers.arxiv_2506_13071.binomialRatioRemainder_def`,
  `Papers.arxiv_2506_13071.binomialRatioFun_eq_add_linear_add_remainder`: first-order Taylor
  linearization around `(n * p, m * p)`, standardized normal form, and remainder identity.
- `Papers.arxiv_2506_13071.discreteKLDiv`, `Papers.arxiv_2506_13071.discreteKLDiv_def`,
  `Papers.arxiv_2506_13071.discreteKLDiv_nonneg`: discrete Kullback--Leibler divergence and
  Gibbs' nonnegativity inequality.
- `Papers.arxiv_2506_13071.measurable_binomialRatioFun`,
  `Papers.arxiv_2506_13071.measurable_binomialRatio`,
  `Papers.arxiv_2506_13071.aemeasurable_binomialRatio`,
  `Papers.arxiv_2506_13071.measurable_binomialRatioLiteral`,
  `Papers.arxiv_2506_13071.aemeasurable_binomialRatioLiteral`,
  `Papers.arxiv_2506_13071.measurable_binomialRatioLinear`,
  `Papers.arxiv_2506_13071.measurable_binomialRatioRemainder`: Borel measurability and
  almost-everywhere measurability lemmas.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 2: `binomialRatioFun`, `binomialRatio`,
    `binomialRatioGrad`, `binomialRatioHessian`, `binomialRatioLinear`,
    `binomialRatioLinear_eq_standardized`, `binomialRatioRemainder`,
    `binomialRatioFun_eq_add_linear_add_remainder`.
  - Section 2: `binomialRatioLiteral` (literal exponent-transposed display
    `X ^ r / (X + Y) ^ s`).
  - Section 3: `discreteKLDiv`, `discreteKLDiv_nonneg`.

## Formalization Notes

- In `main.tex`, the displayed formula writes
  `R = X ^ r / (X + Y) ^ s` whereas the surrounding text and conclusions use `X ^ s / (X + Y) ^ r`;
  both `binomialRatio` and `binomialRatioLiteral` are provided here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_13071

/-- Deterministic ratio function `f(s, r, x, y) = x ^ s / (x + y) ^ r` on real arguments. -/
def binomialRatioFun (s r x y : ℝ) : ℝ :=
  x ^ s / (x + y) ^ r

@[simp]
theorem binomialRatioFun_def (s r x y : ℝ) :
    binomialRatioFun s r x y = x ^ s / (x + y) ^ r :=
  rfl

/-- Positivity of `binomialRatioFun s r x y` when `0 < x` and `0 ≤ y`. -/
theorem binomialRatioFun_pos {s r x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    0 < binomialRatioFun s r x y := by
  rw [binomialRatioFun_def]
  exact div_pos (Real.rpow_pos_of_pos hx s) (Real.rpow_pos_of_pos (by linarith) r)

/-- Nonnegativity of `binomialRatioFun s r x y` when `0 ≤ x` and `0 ≤ y`. -/
theorem binomialRatioFun_nonneg {s r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ binomialRatioFun s r x y := by
  rw [binomialRatioFun_def]
  exact div_nonneg (Real.rpow_nonneg hx s) (Real.rpow_nonneg (by linarith) r)

/-- Product-of-powers identity `x ^ s * (x + y) ^ (-r)` when `0 < x + y`. -/
theorem binomialRatioFun_eq_rpow_mul_rpow {s r x y : ℝ} (hxy : 0 < x + y) :
    binomialRatioFun s r x y = x ^ s * (x + y) ^ (-r) := by
  rw [binomialRatioFun_def, Real.rpow_neg hxy.le, div_eq_mul_inv]

/-- Ratio random variable `X ^ s / (X + Y) ^ r` for natural-valued random variables `X` and `Y`. -/
def binomialRatio {Ω : Type*} (s r : ℝ) (X Y : Ω → ℕ) (ω : Ω) : ℝ :=
  binomialRatioFun s r (X ω : ℝ) (Y ω : ℝ)

@[simp]
theorem binomialRatio_def {Ω : Type*} (s r : ℝ) (X Y : Ω → ℕ) (ω : Ω) :
    binomialRatio s r X Y ω = binomialRatioFun s r (X ω : ℝ) (Y ω : ℝ) :=
  rfl

/-- Nonnegativity of `binomialRatio s r X Y ω` for every sample point `ω`. -/
theorem binomialRatio_nonneg {Ω : Type*} (s r : ℝ) (X Y : Ω → ℕ) (ω : Ω) :
    0 ≤ binomialRatio s r X Y ω := by
  rw [binomialRatio_def]
  exact binomialRatioFun_nonneg (Nat.cast_nonneg (X ω)) (Nat.cast_nonneg (Y ω))

/-- Exponent-transposed ratio `X ^ r / (X + Y) ^ s` from the main theorem display. -/
def binomialRatioLiteral {Ω : Type*} (r s : ℝ) (X Y : Ω → ℕ) (ω : Ω) : ℝ :=
  binomialRatioFun r s (X ω : ℝ) (Y ω : ℝ)

@[simp]
theorem binomialRatioLiteral_def {Ω : Type*} (r s : ℝ) (X Y : Ω → ℕ) (ω : Ω) :
    binomialRatioLiteral r s X Y ω = binomialRatioFun r s (X ω : ℝ) (Y ω : ℝ) :=
  rfl

/-- Gradient vector `∇ f(x, y)` of `f(x, y) = x ^ s / (x + y) ^ r` in `EuclideanSpace ℝ (Fin 2)`. -/
def binomialRatioGrad (s r x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![s * x ^ (s - 1) / (x + y) ^ r - r * x ^ s / (x + y) ^ (r + 1),
      -r * x ^ s / (x + y) ^ (r + 1)]

/-- Definitional unfolding of `binomialRatioGrad`. -/
theorem binomialRatioGrad_def (s r x y : ℝ) :
    binomialRatioGrad s r x y =
      WithLp.toLp 2
        ![s * x ^ (s - 1) / (x + y) ^ r - r * x ^ s / (x + y) ^ (r + 1),
          -r * x ^ s / (x + y) ^ (r + 1)] :=
  rfl

@[simp, grind =]
theorem binomialRatioGrad_apply_zero (s r x y : ℝ) :
    binomialRatioGrad s r x y 0 =
      s * x ^ (s - 1) / (x + y) ^ r - r * x ^ s / (x + y) ^ (r + 1) := by
  simp [binomialRatioGrad_def]

@[simp, grind =]
theorem binomialRatioGrad_apply_one (s r x y : ℝ) :
    binomialRatioGrad s r x y 1 = -r * x ^ s / (x + y) ^ (r + 1) := by
  simp [binomialRatioGrad_def]

/-- Hessian matrix `∇² f(x, y)` of `f(x, y) = x ^ s / (x + y) ^ r` as a `2 × 2` real matrix. -/
def binomialRatioHessian (s r x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 =>
      x ^ (s - 2) / (x + y) ^ (r + 2) *
        (s * (s - 1) * (x + y) ^ 2 - 2 * r * s * x * (x + y) + r * (r + 1) * x ^ 2)
    | 0, 1 =>
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y))
    | 1, 0 =>
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y))
    | 1, 1 =>
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2)

/-- Definitional unfolding of `binomialRatioHessian`. -/
theorem binomialRatioHessian_def (s r x y : ℝ) :
    binomialRatioHessian s r x y =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 =>
          x ^ (s - 2) / (x + y) ^ (r + 2) *
            (s * (s - 1) * (x + y) ^ 2 - 2 * r * s * x * (x + y) + r * (r + 1) * x ^ 2)
        | 0, 1 =>
          x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y))
        | 1, 0 =>
          x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y))
        | 1, 1 =>
          x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2) :=
  rfl

@[simp, grind =]
theorem binomialRatioHessian_zero_zero (s r x y : ℝ) :
    binomialRatioHessian s r x y 0 0 =
      x ^ (s - 2) / (x + y) ^ (r + 2) *
        (s * (s - 1) * (x + y) ^ 2 - 2 * r * s * x * (x + y) + r * (r + 1) * x ^ 2) :=
  rfl

@[simp, grind =]
theorem binomialRatioHessian_zero_one (s r x y : ℝ) :
    binomialRatioHessian s r x y 0 1 =
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y)) :=
  rfl

@[simp, grind =]
theorem binomialRatioHessian_one_zero (s r x y : ℝ) :
    binomialRatioHessian s r x y 1 0 =
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2 - r * s * x * (x + y)) :=
  rfl

@[simp, grind =]
theorem binomialRatioHessian_one_one (s r x y : ℝ) :
    binomialRatioHessian s r x y 1 1 =
      x ^ (s - 2) / (x + y) ^ (r + 2) * (r * (r + 1) * x ^ 2) :=
  rfl

/-- Symmetry of the Hessian matrix `binomialRatioHessian s r x y`. -/
theorem isSymm_binomialRatioHessian (s r x y : ℝ) :
    (binomialRatioHessian s r x y).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Hermitian property of the real Hessian matrix `binomialRatioHessian s r x y`. -/
theorem isHermitian_binomialRatioHessian (s r x y : ℝ) :
    (binomialRatioHessian s r x y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_binomialRatioHessian s r x y)

/-- First-order Taylor linear term `⟨∇ f(n * p, m * p), (x - n * p, y - m * p)⟩`. -/
def binomialRatioLinear (s r : ℝ) (n m : ℕ) (p x y : ℝ) : ℝ :=
  inner ℝ (binomialRatioGrad s r ((n : ℝ) * p) ((m : ℝ) * p))
    (WithLp.toLp 2 ![x - (n : ℝ) * p, y - (m : ℝ) * p])

/-- Definitional unfolding of `binomialRatioLinear`. -/
theorem binomialRatioLinear_def (s r : ℝ) (n m : ℕ) (p x y : ℝ) :
    binomialRatioLinear s r n m p x y =
      inner ℝ (binomialRatioGrad s r ((n : ℝ) * p) ((m : ℝ) * p))
        (WithLp.toLp 2 ![x - (n : ℝ) * p, y - (m : ℝ) * p]) :=
  rfl

/-- Coordinate expansion of the first-order Taylor linear term `binomialRatioLinear`. -/
theorem binomialRatioLinear_eq (s r : ℝ) (n m : ℕ) (p x y : ℝ) :
    binomialRatioLinear s r n m p x y =
      (s * ((n : ℝ) * p) ^ (s - 1) / ((n : ℝ) * p + (m : ℝ) * p) ^ r -
        r * ((n : ℝ) * p) ^ s / ((n : ℝ) * p + (m : ℝ) * p) ^ (r + 1)) * (x - (n : ℝ) * p) +
      (-r * ((n : ℝ) * p) ^ s / ((n : ℝ) * p + (m : ℝ) * p) ^ (r + 1)) * (y - (m : ℝ) * p) := by
  rw [binomialRatioLinear_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

/-- Factored coefficient representation of `binomialRatioLinear` for `n ≥ 1`, `m ≥ 1`, `p ≠ 0`. -/
theorem binomialRatioLinear_eq_coeffs (s r : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p : ℝ} (hp : p ≠ 0) (x y : ℝ) :
    binomialRatioLinear s r n m p x y =
      ((n : ℝ) * p) ^ s / (((n : ℝ) + m) * p) ^ (r + 1) *
        ((s * ((n : ℝ) + m) / n - r) * (x - n * p) - r * (y - m * p)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hnm_ne : (n : ℝ) + m ≠ 0 := by positivity
  have hnp : (n : ℝ) * p ≠ 0 := mul_ne_zero hn_ne hp
  have hnmp : ((n : ℝ) + m) * p ≠ 0 := mul_ne_zero hnm_ne hp
  have hsum : (n : ℝ) * p + (m : ℝ) * p = ((n : ℝ) + m) * p := by ring
  rw [binomialRatioLinear_eq, hsum, Real.rpow_sub_one hnp s, Real.rpow_add_one hnmp r]
  field_simp [hn_ne, hp, hnm_ne]
  ring

/-- Standardized linear form of `binomialRatioLinear` for `n ≥ 1`, `m ≥ 1`, and `0 < p < 1`. -/
theorem binomialRatioLinear_eq_standardized (s r : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (x y : ℝ) :
    binomialRatioLinear s r n m p x y =
      ((n : ℝ) * p) ^ s / (((n : ℝ) + m) * p) ^ (r + 1) *
        ((s * ((n : ℝ) + m) / n - r) * Real.sqrt ((n : ℝ) * p * (1 - p)) *
          ((x - n * p) / Real.sqrt ((n : ℝ) * p * (1 - p))) -
         r * Real.sqrt ((m : ℝ) * p * (1 - p)) *
          ((y - m * p) / Real.sqrt ((m : ℝ) * p * (1 - p)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hsn : Real.sqrt ((n : ℝ) * p * (1 - p)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  have hsm : Real.sqrt ((m : ℝ) * p * (1 - p)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by positivity)
  rw [binomialRatioLinear_eq_coeffs s r hn hm hp₀.ne' x y]
  field_simp [hsn, hsm]

/-- First-order Taylor remainder `f(x, y) - f(n * p, m * p) - binomialRatioLinear s r n m p x y`. -/
def binomialRatioRemainder (s r : ℝ) (n m : ℕ) (p x y : ℝ) : ℝ :=
  binomialRatioFun s r x y -
    binomialRatioFun s r ((n : ℝ) * p) ((m : ℝ) * p) -
    binomialRatioLinear s r n m p x y

/-- Definitional unfolding of `binomialRatioRemainder`. -/
theorem binomialRatioRemainder_def (s r : ℝ) (n m : ℕ) (p x y : ℝ) :
    binomialRatioRemainder s r n m p x y =
      binomialRatioFun s r x y -
        binomialRatioFun s r ((n : ℝ) * p) ((m : ℝ) * p) -
        binomialRatioLinear s r n m p x y :=
  rfl

/-- Exact Taylor decomposition of `binomialRatioFun s r x y` into value, linear term, and
remainder around `(n * p, m * p)`. -/
theorem binomialRatioFun_eq_add_linear_add_remainder (s r : ℝ) (n m : ℕ) (p x y : ℝ) :
    binomialRatioFun s r x y =
      binomialRatioFun s r ((n : ℝ) * p) ((m : ℝ) * p) +
        binomialRatioLinear s r n m p x y +
        binomialRatioRemainder s r n m p x y := by
  rw [binomialRatioRemainder_def]
  ring

/-- Discrete Kullback--Leibler divergence `∑ x ∈ S, A x * (log (A x) - log (B x))`. -/
def discreteKLDiv {α : Type*} (S : Finset α) (A B : α → ℝ) : ℝ :=
  ∑ x ∈ S, A x * (Real.log (A x) - Real.log (B x))

/-- Definitional unfolding of `discreteKLDiv`. -/
theorem discreteKLDiv_def {α : Type*} (S : Finset α) (A B : α → ℝ) :
    discreteKLDiv S A B = ∑ x ∈ S, A x * (Real.log (A x) - Real.log (B x)) :=
  rfl

/-- Gibbs' inequality: the discrete Kullback--Leibler divergence between two nonnegative
distributions on `S` summing to `1` is nonnegative whenever `A x ≠ 0 → B x ≠ 0` on `S`. -/
theorem discreteKLDiv_nonneg {α : Type*} (S : Finset α) (A B : α → ℝ)
    (hA_nonneg : ∀ x ∈ S, 0 ≤ A x) (hB_nonneg : ∀ x ∈ S, 0 ≤ B x)
    (hA_sum : ∑ x ∈ S, A x = 1) (hB_sum : ∑ x ∈ S, B x = 1)
    (hAB : ∀ x ∈ S, A x ≠ 0 → B x ≠ 0) :
    0 ≤ discreteKLDiv S A B := by
  rw [discreteKLDiv_def]
  have hterm : ∀ x ∈ S, A x - B x ≤ A x * (Real.log (A x) - Real.log (B x)) := by
    intro x hx
    by_cases hAx : A x = 0
    · simp [hAx, hB_nonneg x hx]
    · have hAx_pos : 0 < A x := lt_of_le_of_ne (hA_nonneg x hx) (Ne.symm hAx)
      have hBx_pos : 0 < B x := lt_of_le_of_ne (hB_nonneg x hx) (Ne.symm (hAB x hx hAx))
      have hlog : Real.log (B x) - Real.log (A x) ≤ B x / A x - 1 := by
        rw [← Real.log_div hBx_pos.ne' hAx_pos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hBx_pos hAx_pos)
      have hmul : A x * (Real.log (B x) - Real.log (A x)) ≤ A x * (B x / A x - 1) :=
        mul_le_mul_of_nonneg_left hlog hAx_pos.le
      have hdiv : A x * (B x / A x - 1) = B x - A x := by
        field_simp [hAx]
      linarith
  have hsum : ∑ x ∈ S, (A x - B x) ≤ ∑ x ∈ S, A x * (Real.log (A x) - Real.log (B x)) :=
    Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hA_sum, hB_sum, sub_self] at hsum
  exact hsum

/-- Joint Borel measurability of `binomialRatioFun s r` on `ℝ × ℝ`. -/
theorem measurable_binomialRatioFun (s r : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ binomialRatioFun s r q.1 q.2) := by
  simp only [binomialRatioFun_def]
  exact (measurable_fst.pow_const s).div ((measurable_fst.add measurable_snd).pow_const r)

/-- Borel measurability of `binomialRatio s r X Y` for measurable natural-valued `X` and `Y`. -/
@[fun_prop]
theorem measurable_binomialRatio {Ω : Type*} [MeasurableSpace Ω] (s r : ℝ)
    {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (binomialRatio s r X Y) :=
  (measurable_binomialRatioFun s r).comp
    ((measurable_from_top.comp hX).prodMk (measurable_from_top.comp hY))

/-- Almost-everywhere measurability of `binomialRatio s r X Y`. -/
@[fun_prop]
theorem aemeasurable_binomialRatio {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (s r : ℝ) {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    AEMeasurable (binomialRatio s r X Y) μ :=
  (measurable_binomialRatioFun s r).comp_aemeasurable
    ((measurable_from_top.comp_aemeasurable hX).prodMk
      (measurable_from_top.comp_aemeasurable hY))

/-- Borel measurability of `binomialRatioLiteral r s X Y`. -/
@[fun_prop]
theorem measurable_binomialRatioLiteral {Ω : Type*} [MeasurableSpace Ω] (r s : ℝ)
    {X Y : Ω → ℕ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (binomialRatioLiteral r s X Y) :=
  measurable_binomialRatio r s hX hY

/-- Almost-everywhere measurability of `binomialRatioLiteral r s X Y`. -/
@[fun_prop]
theorem aemeasurable_binomialRatioLiteral {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (r s : ℝ) {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    AEMeasurable (binomialRatioLiteral r s X Y) μ :=
  aemeasurable_binomialRatio r s hX hY

/-- Joint Borel measurability of `binomialRatioLinear s r n m p` on `ℝ × ℝ`. -/
theorem measurable_binomialRatioLinear (s r : ℝ) (n m : ℕ) (p : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ binomialRatioLinear s r n m p q.1 q.2) := by
  simp only [binomialRatioLinear_eq]
  exact (measurable_const.mul (measurable_fst.sub measurable_const)).add
    (measurable_const.mul (measurable_snd.sub measurable_const))

/-- Joint Borel measurability of `binomialRatioRemainder s r n m p` on `ℝ × ℝ`. -/
theorem measurable_binomialRatioRemainder (s r : ℝ) (n m : ℕ) (p : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ binomialRatioRemainder s r n m p q.1 q.2) := by
  simp only [binomialRatioRemainder_def]
  exact ((measurable_binomialRatioFun s r).sub measurable_const).sub
    (measurable_binomialRatioLinear s r n m p)

end Papers.arxiv_2506_13071
