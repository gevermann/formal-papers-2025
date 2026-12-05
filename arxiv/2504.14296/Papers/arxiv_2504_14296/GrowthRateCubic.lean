module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, "Analysis of Discrete Stochastic Population Models with Normal Distribution",
arXiv:2504.14296 (v1), https://arxiv.org/abs/2504.14296. Original paper copyright (c) 2025 Haiyan
Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_14296/README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Cubic Growth-Rate Equation, Positive Root Multiplicity, and Variance Feasibility

This module formalizes the cubic polynomial governing the uniform structural growth rate `r` in the
normal-distribution stochastic logistic model, its critical points, inflection point, concavity and
convexity regimes, the sufficient condition for the existence of a negative root and two distinct
positive roots, the complementary regime with zero positive roots, the sharp criterion comparing the
smaller positive root against the inflection point, the variance-positivity (`σ ^ 2 > 0`)
feasibility threshold `r > α / (1 - μ)`, and concrete rational parameter benchmarks from Haiyan
Wang, *Analysis of Discrete Stochastic Population Models with Normal Distribution*
(`arXiv:2504.14296v1`).

## Main declarations

- **Auxiliary cubic and coefficients**:
  - `Papers.arxiv_2504_14296.growthCubicAux`,
    `Papers.arxiv_2504_14296.strictAnti_growthCubicAux`,
    `Papers.arxiv_2504_14296.growthCubicAux_pos`: the factor
    `g(μ) = -2 * μ ^ 3 + 4 * μ ^ 2 - 3 * μ + 1` and its strict decrease and positivity for
    `μ < 1`.
  - `Papers.arxiv_2504_14296.growthCubicLead`, `Papers.arxiv_2504_14296.growthCubicQuad`,
    `Papers.arxiv_2504_14296.growthCubicLin`, `Papers.arxiv_2504_14296.growthCubicConst`, and
    their sign lemmas.
- **Polynomial, derivatives, critical points, and inflection point**:
  - `Papers.arxiv_2504_14296.growthCubicPoly`, `Papers.arxiv_2504_14296.growthCubic`,
    `Papers.arxiv_2504_14296.eval_growthCubicPoly`,
    `Papers.arxiv_2504_14296.natDegree_growthCubicPoly`,
    `Papers.arxiv_2504_14296.derivative_growthCubicPoly`,
    `Papers.arxiv_2504_14296.deriv_growthCubic`, `Papers.arxiv_2504_14296.deriv2_growthCubic`.
  - `Papers.arxiv_2504_14296.growthCubicDerivDisc`,
    `Papers.arxiv_2504_14296.growthCubicCritMinus`, `Papers.arxiv_2504_14296.growthCubicCritPlus`,
    `Papers.arxiv_2504_14296.growthCubicInflection`,
    `Papers.arxiv_2504_14296.strictConcaveOn_growthCubic_Iic_inflection`,
    `Papers.arxiv_2504_14296.strictConvexOn_growthCubic_Ici_inflection`,
    `Papers.arxiv_2504_14296.growthCubic_critMinus_pos`.
- **Positive-root criteria and inflection-point ordering**:
  - `Papers.arxiv_2504_14296.exists_neg_and_two_pos_roots_growthCubic`,
    `Papers.arxiv_2504_14296.ncard_pos_roots_growthCubic_eq_two`,
    `countP_pos_roots_growthCubicPoly_eq_two`: existence of one negative root
    and exactly two positive roots when `Δ > 0` and `p(r_+) < 0`.
  - `Papers.arxiv_2504_14296.growthCubic_pos_of_nonneg_of_critPlus_pos`,
    `Papers.arxiv_2504_14296.pos_roots_growthCubic_eq_empty_of_critPlus_pos`: positivity of `p(r)`
    on `[0, ∞)` when `Δ > 0` and `0 < p(r_+)`.
  - `Papers.arxiv_2504_14296.inflection_lt_root_iff_growthCubic_inflection_pos`,
    `Papers.arxiv_2504_14296.counterexample_inflection_order`: sharp necessary and sufficient
    condition `r_i < r_2 ↔ 0 < p(r_i)` and explicit valid parameter witness where `r_2 < r_i`.
- **Variance-positivity feasibility and numerical parameter benchmarks**:
  - `Papers.arxiv_2504_14296.growthCubic_eval_div_one_sub`,
    `Papers.arxiv_2504_14296.inflection_lt_div_one_sub`,
    `Papers.arxiv_2504_14296.exists_two_feasible_roots_growthCubic`,
    `Papers.arxiv_2504_14296.ncard_feasible_roots_growthCubic_eq_two`,
    `Papers.arxiv_2504_14296.growthCubic_pos_of_critPlus_le_div_one_sub`.
  - `Papers.arxiv_2504_14296.growthCubic_benchmark_two_pos_roots`,
    `Papers.arxiv_2504_14296.growthCubic_benchmark_no_pos_roots`,
    `Papers.arxiv_2504_14296.growthCubic_benchmark_two_feasible_roots`.

## Source correspondence

- `nomal4-18.tex` (`arXiv:2504.14296v1`):
  - Section 3 (`\label{mathpro}`, `\label{poly1}`, ll. 191–205, cubic polynomial and coefficients):
    `growthCubicAux`, `growthCubicLead`, `growthCubicQuad`, `growthCubicLin`, `growthCubicConst`,
    `growthCubicPoly`, `growthCubic`, `eval_growthCubicPoly`.
  - Section 3 (`\label{thm2}`, ll. 206–248, two-positive-root theorem, derivative discriminant,
    critical points, inflection point, and local monotonicity/concavity):
    `strictAnti_growthCubicAux`, `growthCubicAux_pos`, `growthCubicLead_pos`,
    `growthCubicDerivDisc`, `growthCubicCritMinus`, `growthCubicCritPlus`,
    `growthCubicInflection`, `strictConcaveOn_growthCubic_Iic_inflection`,
    `strictConvexOn_growthCubic_Ici_inflection`, `growthCubic_critMinus_pos`,
    `exists_neg_and_two_pos_roots_growthCubic`, `ncard_pos_roots_growthCubic_eq_two`,
    `countP_pos_roots_growthCubicPoly_eq_two`.
  - Section 3 (`\label{fig:main10}` and `\label{fig:main11}`, ll. 250–273, two-positive-root and
    no-positive-root numerical examples): `growthCubic_pos_of_nonneg_of_critPlus_pos`,
    `pos_roots_growthCubic_eq_empty_of_critPlus_pos`, `growthCubic_benchmark_two_pos_roots`,
    `growthCubic_benchmark_no_pos_roots`.
  - Section 4 (ll. 274–362, two feasible growth-rate branches in the `σ ^ 2 > 0` regime):
    `growthCubic_eval_div_one_sub`, `inflection_lt_div_one_sub`,
    `exists_two_feasible_roots_growthCubic`, `ncard_feasible_roots_growthCubic_eq_two`,
    `growthCubic_pos_of_critPlus_le_div_one_sub`,
    `feasible_roots_growthCubic_eq_empty_of_critPlus_le_div_one_sub`,
    `growthCubic_benchmark_two_feasible_roots`.
-/

@[expose] public section

open Polynomial
open scoped Real

namespace Papers.arxiv_2504_14296

/-! ### 1. Auxiliary Cubic and Polynomial Coefficients -/

/-- Auxiliary cubic `g(μ) = -2 * μ ^ 3 + 4 * μ ^ 2 - 3 * μ + 1` factoring the leading coefficient
of the uniform structural growth-rate polynomial as `v * μ * g(μ)`. -/
def growthCubicAux (μ : ℝ) : ℝ :=
  -2 * μ ^ 3 + 4 * μ ^ 2 - 3 * μ + 1

/-- Unfolding identity for `growthCubicAux`. -/
theorem growthCubicAux_def (μ : ℝ) :
    growthCubicAux μ = -2 * μ ^ 3 + 4 * μ ^ 2 - 3 * μ + 1 :=
  rfl

@[simp, grind =]
theorem growthCubicAux_zero : growthCubicAux 0 = 1 := by
  norm_num [growthCubicAux]

@[simp, grind =]
theorem growthCubicAux_one : growthCubicAux 1 = 0 := by
  norm_num [growthCubicAux]

/-- Factorization `g(μ) = (1 - μ) * (2 * μ ^ 2 - 2 * μ + 1)` of `growthCubicAux`. -/
theorem growthCubicAux_eq_mul (μ : ℝ) :
    growthCubicAux μ = (1 - μ) * (2 * μ ^ 2 - 2 * μ + 1) := by
  rw [growthCubicAux]
  ring

/-- `growthCubicAux` has derivative `-6 * μ ^ 2 + 8 * μ - 3` at every `μ : ℝ`. -/
theorem hasDerivAt_growthCubicAux (μ : ℝ) :
    HasDerivAt growthCubicAux (-6 * μ ^ 2 + 8 * μ - 3) μ := by
  have hfn : growthCubicAux = fun x ↦ -2 * x ^ 3 + 4 * x ^ 2 - 3 * x + 1 := rfl
  rw [hfn]
  have h3 : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 3) (-2 * (3 * μ ^ 2)) μ := by
    simpa using (hasDerivAt_pow 3 μ).const_mul (-2)
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (4 * (2 * μ)) μ := by
    simpa using (hasDerivAt_pow 2 μ).const_mul 4
  have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 μ := by
    simpa using (hasDerivAt_id' μ).const_mul 3
  convert ((h3.fun_add h2).fun_sub h1).fun_add (hasDerivAt_const μ 1) using 1
  ring

/-- Explicit derivative `deriv growthCubicAux μ = -6 * μ ^ 2 + 8 * μ - 3`. -/
theorem deriv_growthCubicAux (μ : ℝ) :
    deriv growthCubicAux μ = -6 * μ ^ 2 + 8 * μ - 3 :=
  (hasDerivAt_growthCubicAux μ).deriv

/-- The derivative of `growthCubicAux` is strictly negative at every real number. -/
theorem deriv_growthCubicAux_neg (μ : ℝ) : deriv growthCubicAux μ < 0 := by
  rw [deriv_growthCubicAux]
  nlinarith [sq_nonneg (3 * μ - 2)]

/-- `growthCubicAux` is strictly decreasing on `ℝ`. -/
theorem strictAnti_growthCubicAux : StrictAnti growthCubicAux :=
  strictAnti_of_deriv_neg deriv_growthCubicAux_neg

/-- `growthCubicAux μ` is strictly positive whenever `μ < 1`. -/
theorem growthCubicAux_pos {μ : ℝ} (hμ : μ < 1) : 0 < growthCubicAux μ := by
  rw [← growthCubicAux_one]
  exact strictAnti_growthCubicAux hμ

/-- Leading cubic coefficient `a = v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ)` of the growth-rate
polynomial. -/
def growthCubicLead (v μ : ℝ) : ℝ :=
  v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ)

/-- Unfolding identity for `growthCubicLead`. -/
theorem growthCubicLead_def (v μ : ℝ) :
    growthCubicLead v μ = v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) :=
  rfl

/-- Factorization `growthCubicLead v μ = v * μ * growthCubicAux μ`. -/
theorem growthCubicLead_eq_mul_aux (v μ : ℝ) :
    growthCubicLead v μ = v * μ * growthCubicAux μ := by
  rw [growthCubicLead, growthCubicAux]
  ring

/-- The leading coefficient `growthCubicLead v μ` is strictly positive for `0 < v` and
`0 < μ < 1`. -/
theorem growthCubicLead_pos {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < growthCubicLead v μ := by
  rw [growthCubicLead_eq_mul_aux]
  exact mul_pos (mul_pos hv hμ0) (growthCubicAux_pos hμ1)

/-- Quadratic coefficient `b = -v * α * μ` of the growth-rate polynomial. -/
def growthCubicQuad (v α μ : ℝ) : ℝ :=
  -v * α * μ

/-- Unfolding identity for `growthCubicQuad`. -/
theorem growthCubicQuad_def (v α μ : ℝ) : growthCubicQuad v α μ = -v * α * μ :=
  rfl

/-- The quadratic coefficient `growthCubicQuad v α μ` is strictly negative for `0 < v`, `0 < α`,
and `0 < μ`. -/
theorem growthCubicQuad_neg {v α μ : ℝ} (hv : 0 < v) (hα : 0 < α) (hμ0 : 0 < μ) :
    growthCubicQuad v α μ < 0 := by
  rw [growthCubicQuad]
  nlinarith [mul_pos hv (mul_pos hα hμ0)]

/-- Linear coefficient `c = v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2` of the
growth-rate polynomial. -/
def growthCubicLin (v α β μ : ℝ) : ℝ :=
  v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2

/-- Unfolding identity for `growthCubicLin`. -/
theorem growthCubicLin_def (v α β μ : ℝ) :
    growthCubicLin v α β μ = v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2 :=
  rfl

/-- Constant coefficient `d = β * α * μ` of the growth-rate polynomial. -/
def growthCubicConst (α β μ : ℝ) : ℝ :=
  β * α * μ

/-- Unfolding identity for `growthCubicConst`. -/
theorem growthCubicConst_def (α β μ : ℝ) : growthCubicConst α β μ = β * α * μ :=
  rfl

/-- The constant coefficient `growthCubicConst α β μ` is strictly positive for `0 < β`, `0 < α`,
and `0 < μ`. -/
theorem growthCubicConst_pos {α β μ : ℝ} (hβ : 0 < β) (hα : 0 < α) (hμ0 : 0 < μ) :
    0 < growthCubicConst α β μ := by
  rw [growthCubicConst]
  positivity

/-! ### 2. Growth-Rate Cubic Polynomial, Derivatives, Critical Points, and Inflection Point -/

/-- The cubic polynomial `a * X ^ 3 + b * X ^ 2 + c * X + d` in `ℝ[X]` governing the uniform
structural growth rate. -/
noncomputable def growthCubicPoly (v α β μ : ℝ) : ℝ[X] :=
  C (growthCubicLead v μ) * X ^ 3 + C (growthCubicQuad v α μ) * X ^ 2 +
    C (growthCubicLin v α β μ) * X + C (growthCubicConst α β μ)

/-- Unfolding identity for `growthCubicPoly`. -/
theorem growthCubicPoly_def (v α β μ : ℝ) :
    growthCubicPoly v α β μ =
      C (growthCubicLead v μ) * X ^ 3 + C (growthCubicQuad v α μ) * X ^ 2 +
        C (growthCubicLin v α β μ) * X + C (growthCubicConst α β μ) :=
  rfl

/-- Scalar evaluation function `p(r)` of the uniform structural growth-rate cubic polynomial. -/
def growthCubic (v α β μ r : ℝ) : ℝ :=
  v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
    (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ

/-- Unfolding identity for `growthCubic`. -/
theorem growthCubic_def (v α β μ r : ℝ) :
    growthCubic v α β μ r =
      v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
        (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ :=
  rfl

/-- Coefficient expansion `a * r ^ 3 + b * r ^ 2 + c * r + d` of `growthCubic`. -/
theorem growthCubic_eq_coeff (v α β μ r : ℝ) :
    growthCubic v α β μ r =
      growthCubicLead v μ * r ^ 3 + growthCubicQuad v α μ * r ^ 2 +
        growthCubicLin v α β μ * r + growthCubicConst α β μ := by
  rw [growthCubic_def, growthCubicLead_def, growthCubicQuad_def, growthCubicLin_def,
    growthCubicConst_def]
  ring

@[simp, grind =]
theorem eval_growthCubicPoly (v α β μ r : ℝ) :
    (growthCubicPoly v α β μ).eval r = growthCubic v α β μ r := by
  simp [growthCubicPoly_def, growthCubic_eq_coeff]

@[simp, grind =]
theorem growthCubic_zero (v α β μ : ℝ) : growthCubic v α β μ 0 = β * α * μ := by
  rw [growthCubic_def]
  ring

/-- For `0 < v` and `0 < μ < 1`, `growthCubicPoly v α β μ` has exact degree `3`. -/
theorem natDegree_growthCubicPoly {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (α β : ℝ) : (growthCubicPoly v α β μ).natDegree = 3 := by
  have ha : growthCubicLead v μ ≠ 0 := (growthCubicLead_pos hv hμ0 hμ1).ne'
  have h3 : (C (growthCubicLead v μ) * X ^ 3).natDegree = 3 := by
    rw [natDegree_C_mul_X_pow 3 _ ha]
  have h2 : (C (growthCubicQuad v α μ) * X ^ 2).natDegree ≤ 2 := by
    calc (C (growthCubicQuad v α μ) * X ^ 2).natDegree
        ≤ (C (growthCubicQuad v α μ)).natDegree + (X ^ 2).natDegree := natDegree_mul_le
      _ ≤ 0 + 2 := by rw [natDegree_C, natDegree_X_pow]
      _ = 2 := rfl
  have h1 : (C (growthCubicLin v α β μ) * X).natDegree ≤ 1 := by
    calc (C (growthCubicLin v α β μ) * X).natDegree
        ≤ (C (growthCubicLin v α β μ)).natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by rw [natDegree_C, natDegree_X]
      _ = 1 := rfl
  have h0 : (C (growthCubicConst α β μ)).natDegree ≤ 1 := by rw [natDegree_C]; omega
  have hlt : (C (growthCubicQuad v α μ) * X ^ 2 + (C (growthCubicLin v α β μ) * X +
      C (growthCubicConst α β μ))).natDegree < 3 := by
    have h10 := (natDegree_add_le _ _).trans (max_le h1 h0)
    have h210 := (natDegree_add_le _ _).trans (max_le h2 (h10.trans (by decide)))
    omega
  rw [growthCubicPoly_def, add_assoc, add_assoc,
    natDegree_add_eq_left_of_natDegree_lt (hlt.trans_eq h3.symm), h3]

/-- For `0 < v` and `0 < μ < 1`, `growthCubicPoly v α β μ` is nonzero. -/
theorem growthCubicPoly_ne_zero {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1) (α β : ℝ) :
    growthCubicPoly v α β μ ≠ 0 := by
  intro h
  have hdeg := natDegree_growthCubicPoly hv hμ0 hμ1 α β
  rw [h, natDegree_zero] at hdeg
  omega

/-- Algebraic derivative `3 * a * X ^ 2 + 2 * b * X + c` of `growthCubicPoly`. -/
theorem derivative_growthCubicPoly (v α β μ : ℝ) :
    Polynomial.derivative (growthCubicPoly v α β μ) =
      C (3 * growthCubicLead v μ) * X ^ 2 + C (2 * growthCubicQuad v α μ) * X +
        C (growthCubicLin v α β μ) := by
  rw [growthCubicPoly_def]
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    derivative_X, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

/-- `growthCubic v α β μ` has derivative `3 * a * r ^ 2 + 2 * b * r + c` at every `r : ℝ`. -/
theorem hasDerivAt_growthCubic (v α β μ r : ℝ) :
    HasDerivAt (growthCubic v α β μ)
      (3 * growthCubicLead v μ * r ^ 2 + 2 * growthCubicQuad v α μ * r +
        growthCubicLin v α β μ) r := by
  have hpoly := (growthCubicPoly v α β μ).hasDerivAt r
  simpa only [eval_growthCubicPoly, derivative_growthCubicPoly, eval_add, eval_mul, eval_C,
    eval_pow, eval_X] using hpoly

/-- First derivative `p'(r) = 3 * a * r ^ 2 + 2 * b * r + c` of `growthCubic`. -/
theorem deriv_growthCubic (v α β μ r : ℝ) :
    deriv (growthCubic v α β μ) r =
      3 * growthCubicLead v μ * r ^ 2 + 2 * growthCubicQuad v α μ * r +
        growthCubicLin v α β μ :=
  (hasDerivAt_growthCubic v α β μ r).deriv

/-- `deriv (growthCubic v α β μ)` has derivative `6 * a * r + 2 * b` at every `r : ℝ`. -/
theorem hasDerivAt_deriv_growthCubic (v α β μ r : ℝ) :
    HasDerivAt (deriv (growthCubic v α β μ))
      (6 * growthCubicLead v μ * r + 2 * growthCubicQuad v α μ) r := by
  have hfun : deriv (growthCubic v α β μ) = fun x ↦
      3 * growthCubicLead v μ * x ^ 2 + 2 * growthCubicQuad v α μ * x +
        growthCubicLin v α β μ := by
    ext x
    exact deriv_growthCubic v α β μ x
  rw [hfun]
  have h1 : HasDerivAt (fun x ↦ 3 * growthCubicLead v μ * x ^ 2)
      (3 * growthCubicLead v μ * (2 * r)) r := by
    simpa [mul_assoc] using (hasDerivAt_pow 2 r).const_mul (3 * growthCubicLead v μ)
  have h2 : HasDerivAt (fun x ↦ 2 * growthCubicQuad v α μ * x)
      (2 * growthCubicQuad v α μ) r := by
    simpa using (hasDerivAt_id' r).const_mul (2 * growthCubicQuad v α μ)
  convert (h1.fun_add h2).fun_add (hasDerivAt_const r (growthCubicLin v α β μ)) using 1
  ring

/-- Second derivative `p''(r) = 6 * a * r + 2 * b` of `growthCubic`. -/
theorem deriv2_growthCubic (v α β μ r : ℝ) :
    deriv (deriv (growthCubic v α β μ)) r =
      6 * growthCubicLead v μ * r + 2 * growthCubicQuad v α μ :=
  (hasDerivAt_deriv_growthCubic v α β μ r).deriv

/-- Discriminant `Δ = 4 * v ^ 2 * α ^ 2 * μ ^ 2 - 12 * a * c` of the quadratic derivative
`p'(r)`. -/
def growthCubicDerivDisc (v α β μ : ℝ) : ℝ :=
  4 * v ^ 2 * α ^ 2 * μ ^ 2 - 12 * growthCubicLead v μ * growthCubicLin v α β μ

/-- Unfolding identity for `growthCubicDerivDisc`. -/
theorem growthCubicDerivDisc_def (v α β μ : ℝ) :
    growthCubicDerivDisc v α β μ =
      4 * v ^ 2 * α ^ 2 * μ ^ 2 - 12 * growthCubicLead v μ * growthCubicLin v α β μ :=
  rfl

/-- Representation `Δ = (2 * b) ^ 2 - 4 * (3 * a) * c` of `growthCubicDerivDisc`. -/
theorem growthCubicDerivDisc_eq_sq_sub (v α β μ : ℝ) :
    growthCubicDerivDisc v α β μ =
      (2 * growthCubicQuad v α μ) ^ 2 - 4 * (3 * growthCubicLead v μ) * growthCubicLin v α β μ := by
  rw [growthCubicDerivDisc_def, growthCubicQuad_def]
  ring

/-- Smaller critical point `r_- = (2 * v * α * μ - √Δ) / (6 * a)` of `growthCubic`. -/
noncomputable def growthCubicCritMinus (v α β μ : ℝ) : ℝ :=
  (2 * v * α * μ - √(growthCubicDerivDisc v α β μ)) / (6 * growthCubicLead v μ)

/-- Unfolding identity for `growthCubicCritMinus`. -/
theorem growthCubicCritMinus_def (v α β μ : ℝ) :
    growthCubicCritMinus v α β μ =
      (2 * v * α * μ - √(growthCubicDerivDisc v α β μ)) / (6 * growthCubicLead v μ) :=
  rfl

/-- Larger critical point `r_+ = (2 * v * α * μ + √Δ) / (6 * a)` of `growthCubic`. -/
noncomputable def growthCubicCritPlus (v α β μ : ℝ) : ℝ :=
  (2 * v * α * μ + √(growthCubicDerivDisc v α β μ)) / (6 * growthCubicLead v μ)

/-- Unfolding identity for `growthCubicCritPlus`. -/
theorem growthCubicCritPlus_def (v α β μ : ℝ) :
    growthCubicCritPlus v α β μ =
      (2 * v * α * μ + √(growthCubicDerivDisc v α β μ)) / (6 * growthCubicLead v μ) :=
  rfl

/-- Inflection point `r_i = v * α * μ / (3 * a)` of `growthCubic`. -/
noncomputable def growthCubicInflection (v α μ : ℝ) : ℝ :=
  v * α * μ / (3 * growthCubicLead v μ)

/-- Unfolding identity for `growthCubicInflection`. -/
theorem growthCubicInflection_def (v α μ : ℝ) :
    growthCubicInflection v α μ = v * α * μ / (3 * growthCubicLead v μ) :=
  rfl

/-- The inflection point `growthCubicInflection v α μ` is strictly positive for `0 < v`, `0 < α`,
and `0 < μ < 1`. -/
theorem growthCubicInflection_pos {v α μ : ℝ} (hv : 0 < v) (hα : 0 < α) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) : 0 < growthCubicInflection v α μ := by
  rw [growthCubicInflection_def]
  have ha := growthCubicLead_pos hv hμ0 hμ1
  positivity

/-- The second derivative of `growthCubic` vanishes at `growthCubicInflection v α μ`. -/
theorem deriv2_growthCubic_inflection {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (α β : ℝ) :
    deriv (deriv (growthCubic v α β μ)) (growthCubicInflection v α μ) = 0 := by
  have ha : growthCubicLead v μ ≠ 0 := (growthCubicLead_pos hv hμ0 hμ1).ne'
  rw [deriv2_growthCubic, growthCubicInflection_def, growthCubicQuad_def]
  field_simp [ha]
  ring

/-- For `0 < v` and `0 < μ < 1`, the second derivative of `growthCubic` is strictly negative at `r`
if and only if `r < growthCubicInflection v α μ`. -/
theorem deriv2_growthCubic_neg_iff {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (α β r : ℝ) :
    deriv (deriv (growthCubic v α β μ)) r < 0 ↔ r < growthCubicInflection v α μ := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  rw [deriv2_growthCubic, growthCubicInflection_def, growthCubicQuad_def,
    lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- For `0 < v` and `0 < μ < 1`, the second derivative of `growthCubic` is strictly positive at `r`
if and only if `growthCubicInflection v α μ < r`. -/
theorem deriv2_growthCubic_pos_iff {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (α β r : ℝ) :
    0 < deriv (deriv (growthCubic v α β μ)) r ↔ growthCubicInflection v α μ < r := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  rw [deriv2_growthCubic, growthCubicInflection_def, growthCubicQuad_def,
    div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- `growthCubic v α β μ` is strictly concave on `(-∞, growthCubicInflection v α μ]`. -/
theorem strictConcaveOn_growthCubic_Iic_inflection {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) :
    StrictConcaveOn ℝ (Set.Iic (growthCubicInflection v α μ)) (growthCubic v α β μ) := by
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  refine strictConcaveOn_of_deriv2_neg (convex_Iic _) hcont.continuousOn fun r hr ↦ ?_
  rw [interior_Iic] at hr
  exact (deriv2_growthCubic_neg_iff hv hμ0 hμ1 α β r).mpr hr

/-- `growthCubic v α β μ` is strictly convex on `[growthCubicInflection v α μ, ∞)`. -/
theorem strictConvexOn_growthCubic_Ici_inflection {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) :
    StrictConvexOn ℝ (Set.Ici (growthCubicInflection v α μ)) (growthCubic v α β μ) := by
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  refine strictConvexOn_of_deriv2_pos (convex_Ici _) hcont.continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  exact (deriv2_growthCubic_pos_iff hv hμ0 hμ1 α β r).mpr hr

/-- When `Δ > 0`, the smaller critical point lies strictly below the inflection point:
`r_- < r_i`. -/
theorem growthCubicCritMinus_lt_inflection {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 < growthCubicDerivDisc v α β μ) :
    growthCubicCritMinus v α β μ < growthCubicInflection v α μ := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hsqrt : 0 < √(growthCubicDerivDisc v α β μ) := Real.sqrt_pos.mpr hΔ
  rw [growthCubicCritMinus_def, growthCubicInflection_def,
    show v * α * μ / (3 * growthCubicLead v μ) =
      2 * v * α * μ / (6 * growthCubicLead v μ) by field_simp [ha.ne']; ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- When `Δ > 0`, the inflection point lies strictly below the larger critical point:
`r_i < r_+`. -/
theorem inflection_lt_growthCubicCritPlus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 < growthCubicDerivDisc v α β μ) :
    growthCubicInflection v α μ < growthCubicCritPlus v α β μ := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hsqrt : 0 < √(growthCubicDerivDisc v α β μ) := Real.sqrt_pos.mpr hΔ
  rw [growthCubicInflection_def, growthCubicCritPlus_def,
    show v * α * μ / (3 * growthCubicLead v μ) =
      2 * v * α * μ / (6 * growthCubicLead v μ) by field_simp [ha.ne']; ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- When `Δ > 0`, `growthCubicCritMinus v α β μ < growthCubicCritPlus v α β μ`. -/
theorem growthCubicCritMinus_lt_critPlus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 < growthCubicDerivDisc v α β μ) :
    growthCubicCritMinus v α β μ < growthCubicCritPlus v α β μ :=
  (growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ).trans
    (inflection_lt_growthCubicCritPlus hv hμ0 hμ1 hΔ)

/-- When `Δ > 0`, `0 < v`, `0 < α`, and `0 < μ < 1`, the larger critical point `r_+` is strictly
positive. -/
theorem growthCubicCritPlus_pos {v α β μ : ℝ} (hv : 0 < v) (hα : 0 < α) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ) :
    0 < growthCubicCritPlus v α β μ :=
  (growthCubicInflection_pos hv hα hμ0 hμ1).trans
    (inflection_lt_growthCubicCritPlus hv hμ0 hμ1 hΔ)

/-- Factorization `p'(r) = 3 * a * (r - r_-) * (r - r_+)` when `0 ≤ Δ`. -/
theorem deriv_growthCubic_eq_mul_sub_crit {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) (r : ℝ) :
    deriv (growthCubic v α β μ) r =
      3 * growthCubicLead v μ * (r - growthCubicCritMinus v α β μ) *
        (r - growthCubicCritPlus v α β μ) := by
  have ha : growthCubicLead v μ ≠ 0 := (growthCubicLead_pos hv hμ0 hμ1).ne'
  have hsq : √(growthCubicDerivDisc v α β μ) ^ 2 = growthCubicDerivDisc v α β μ :=
    Real.sq_sqrt hΔ
  rw [deriv_growthCubic, growthCubicCritMinus_def, growthCubicCritPlus_def, growthCubicQuad_def]
  field_simp [ha]
  ring_nf
  rw [hsq, growthCubicDerivDisc_def]
  ring

/-- `growthCubicCritMinus` is a critical point of `growthCubic` when `0 ≤ Δ`. -/
theorem deriv_growthCubic_critMinus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) :
    deriv (growthCubic v α β μ) (growthCubicCritMinus v α β μ) = 0 := by
  rw [deriv_growthCubic_eq_mul_sub_crit hv hμ0 hμ1 hΔ]
  ring

/-- `growthCubicCritPlus` is a critical point of `growthCubic` when `0 ≤ Δ`. -/
theorem deriv_growthCubic_critPlus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) :
    deriv (growthCubic v α β μ) (growthCubicCritPlus v α β μ) = 0 := by
  rw [deriv_growthCubic_eq_mul_sub_crit hv hμ0 hμ1 hΔ]
  ring

private lemma growthCubicCritMinus_le_critPlus {v μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) :
    growthCubicCritMinus v α β μ ≤ growthCubicCritPlus v α β μ := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hsqrt : 0 ≤ √(growthCubicDerivDisc v α β μ) := Real.sqrt_nonneg _
  rw [growthCubicCritMinus_def, growthCubicCritPlus_def]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `growthCubic v α β μ` is strictly increasing on `(-∞, growthCubicCritMinus v α β μ]`. -/
theorem strictMonoOn_growthCubic_Iic_critMinus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) :
    StrictMonoOn (growthCubic v α β μ) (Set.Iic (growthCubicCritMinus v α β μ)) := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hle := growthCubicCritMinus_le_critPlus hv hμ0 hμ1 α β
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn fun r hr ↦ ?_
  rw [interior_Iic] at hr
  rw [deriv_growthCubic_eq_mul_sub_crit hv hμ0 hμ1 hΔ]
  have h1 : r - growthCubicCritMinus v α β μ < 0 := sub_neg.mpr hr
  have h2 : r - growthCubicCritPlus v α β μ < 0 := sub_neg.mpr (hr.trans_le hle)
  have h12 : 0 < (r - growthCubicCritMinus v α β μ) * (r - growthCubicCritPlus v α β μ) :=
    mul_pos_of_neg_of_neg h1 h2
  linarith [mul_pos (show 0 < 3 * growthCubicLead v μ by positivity) h12]

/-- `growthCubic v α β μ` is strictly decreasing on
`[growthCubicCritMinus v α β μ, growthCubicCritPlus v α β μ]`. -/
theorem strictAntiOn_growthCubic_Icc_crit {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) :
    StrictAntiOn (growthCubic v α β μ)
      (Set.Icc (growthCubicCritMinus v α β μ) (growthCubicCritPlus v α β μ)) := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [deriv_growthCubic_eq_mul_sub_crit hv hμ0 hμ1 hΔ]
  have h1 : 0 < r - growthCubicCritMinus v α β μ := sub_pos.mpr hr.1
  have h2 : r - growthCubicCritPlus v α β μ < 0 := sub_neg.mpr hr.2
  have h12 : (r - growthCubicCritMinus v α β μ) * (r - growthCubicCritPlus v α β μ) < 0 :=
    mul_neg_of_pos_of_neg h1 h2
  nlinarith

/-- `growthCubic v α β μ` is strictly increasing on `[growthCubicCritPlus v α β μ, ∞)`. -/
theorem strictMonoOn_growthCubic_Ici_critPlus {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hΔ : 0 ≤ growthCubicDerivDisc v α β μ) :
    StrictMonoOn (growthCubic v α β μ) (Set.Ici (growthCubicCritPlus v α β μ)) := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hle := growthCubicCritMinus_le_critPlus hv hμ0 hμ1 α β
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun r hr ↦ ?_
  rw [interior_Ici] at hr
  rw [deriv_growthCubic_eq_mul_sub_crit hv hμ0 hμ1 hΔ]
  have h1 : 0 < r - growthCubicCritMinus v α β μ := sub_pos.mpr (hle.trans_lt hr)
  have h2 : 0 < r - growthCubicCritPlus v α β μ := sub_pos.mpr hr
  positivity

/-- At the local maximum `r_-`, `growthCubic v α β μ r_-` is strictly positive whenever
`0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, and `0 < Δ`. -/
theorem growthCubic_critMinus_pos {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β) (hα : 0 < α)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ) :
    0 < growthCubic v α β μ (growthCubicCritMinus v α β μ) := by
  have hp0 : 0 < growthCubic v α β μ 0 := by
    rw [growthCubic_zero]
    positivity
  have hrp : 0 < growthCubicCritPlus v α β μ := growthCubicCritPlus_pos hv hα hμ0 hμ1 hΔ
  rcases le_or_gt 0 (growthCubicCritMinus v α β μ) with hrm | hrm
  · have hmono := strictMonoOn_growthCubic_Iic_critMinus hv hμ0 hμ1 hΔ.le
    exact hp0.trans_le (hmono.monotoneOn hrm le_rfl hrm)
  · have hanti := strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le
    have hlt := hanti ⟨le_rfl, (growthCubicCritMinus_lt_critPlus hv hμ0 hμ1 hΔ).le⟩
      ⟨hrm.le, hrp.le⟩ hrm
    exact hp0.trans hlt

/-! ### 3. Exact Two-Positive-Root Criterion and No-Positive-Root Companion -/

private lemma exists_lt_and_growthCubic_neg {v α β μ : ℝ} (hv : 0 < v) (hα : 0 < α)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (B : ℝ) :
    ∃ r < B, growthCubic v α β μ r < 0 := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have hb : growthCubicQuad v α μ < 0 := growthCubicQuad_neg hv hα hμ0
  let c := growthCubicLin v α β μ
  let d := growthCubicConst α β μ
  let t : ℝ := max 1 (max (1 - B) ((|c| + |d| + 1) / growthCubicLead v μ))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htB : 1 - B ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hta : (|c| + |d| + 1) / growthCubicLead v μ ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨-t, by linarith, ?_⟩
  rw [growthCubic_eq_coeff]
  have hmul : |c| + |d| + 1 ≤ growthCubicLead v μ * t := by
    linarith [(div_le_iff₀ ha).mp hta]
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have habs_c : -|c| * t ≤ c * t := mul_le_mul_of_nonneg_right (neg_abs_le c) (by linarith)
  have habs_d : d ≤ |d| := le_abs_self d
  have hquad : growthCubicQuad v α μ * (-t) ^ 2 ≤ 0 := by nlinarith
  have hcub : (|c| + |d| + 1) * t ^ 2 ≤ growthCubicLead v μ * t ^ 3 := by
    have : (|c| + |d| + 1) * t ^ 2 ≤ (growthCubicLead v μ * t) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hmul (sq_nonneg t)
    linarith [show (growthCubicLead v μ * t) * t ^ 2 = growthCubicLead v μ * t ^ 3 by ring]
  have hlin_bd : |c| * t + |d| + 1 ≤ (|c| + |d| + 1) * t ^ 2 := by
    nlinarith [abs_nonneg c, abs_nonneg d]
  have hneg_cub : growthCubicLead v μ * (-t) ^ 3 = -(growthCubicLead v μ * t ^ 3) := by ring
  have hneg_lin : growthCubicLin v α β μ * (-t) = -(c * t) := by ring
  rw [hneg_cub, hneg_lin]
  linarith

private lemma exists_gt_and_growthCubic_pos {v α β μ : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (B : ℝ) :
    ∃ r > B, 0 < growthCubic v α β μ r := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  let b := growthCubicQuad v α μ
  let c := growthCubicLin v α β μ
  let d := growthCubicConst α β μ
  let t : ℝ := max 1 (max (B + 1) ((|b| + |c| + |d| + 1) / growthCubicLead v μ))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htB : B + 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hta : (|b| + |c| + |d| + 1) / growthCubicLead v μ ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨t, by linarith, ?_⟩
  rw [growthCubic_eq_coeff]
  have hmul : |b| + |c| + |d| + 1 ≤ growthCubicLead v μ * t := by
    linarith [(div_le_iff₀ ha).mp hta]
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have habs_b : -|b| * t ^ 2 ≤ b * t ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_abs_le b) (sq_nonneg t)
  have habs_c : -|c| * t ≤ c * t := mul_le_mul_of_nonneg_right (neg_abs_le c) (by linarith)
  have habs_d : -|d| ≤ d := neg_abs_le d
  have hcub : (|b| + |c| + |d| + 1) * t ^ 2 ≤ growthCubicLead v μ * t ^ 3 := by
    have : (|b| + |c| + |d| + 1) * t ^ 2 ≤ (growthCubicLead v μ * t) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hmul (sq_nonneg t)
    linarith [show (growthCubicLead v μ * t) * t ^ 2 = growthCubicLead v μ * t ^ 3 by ring]
  have hbd : |b| * t ^ 2 + |c| * t + |d| + 1 ≤ (|b| + |c| + |d| + 1) * t ^ 2 := by
    nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
  linarith

private lemma quad_zero_of_three_roots {B C₁ D₀ r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (h1 : B * r₁ ^ 2 + C₁ * r₁ + D₀ = 0) (h2 : B * r₂ ^ 2 + C₁ * r₂ + D₀ = 0)
    (h3 : B * r₃ ^ 2 + C₁ * r₃ + D₀ = 0) :
    B = 0 ∧ C₁ = 0 ∧ D₀ = 0 := by
  have hd12 : B * (r₁ + r₂) + C₁ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12.ne)
    linear_combination h1 - h2
  have hd23 : B * (r₂ + r₃) + C₁ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23.ne)
    linear_combination h2 - h3
  have hB : B = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (h12.trans h23).ne)
    linear_combination hd12 - hd23
  have hC₁ : C₁ = 0 := by linear_combination hd12 - (r₁ + r₂) * hB
  have hD₀ : D₀ = 0 := by linear_combination h1 - r₁ ^ 2 * hB - r₁ * hC₁
  exact ⟨hB, hC₁, hD₀⟩

private lemma growthCubicPoly_eq_mul_factors {v α β μ r₁ r₂ r₃ : ℝ} (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (hr₁ : growthCubic v α β μ r₁ = 0) (hr₂ : growthCubic v α β μ r₂ = 0)
    (hr₃ : growthCubic v α β μ r₃ = 0) :
    growthCubicPoly v α β μ =
      C (growthCubicLead v μ) * (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  let a := growthCubicLead v μ
  let b := growthCubicQuad v α μ
  let c := growthCubicLin v α β μ
  let d := growthCubicConst α β μ
  let B := b + a * (r₁ + r₂ + r₃)
  let C₁ := c - a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)
  let D₀ := d + a * r₁ * r₂ * r₃
  have hid (r : ℝ) : growthCubic v α β μ r - a * (r - r₁) * (r - r₂) * (r - r₃) =
      B * r ^ 2 + C₁ * r + D₀ := by
    rw [growthCubic_eq_coeff]
    dsimp [a, b, c, d, B, C₁, D₀]
    ring
  have hq1 : B * r₁ ^ 2 + C₁ * r₁ + D₀ = 0 := by
    have := hid r₁; rw [hr₁] at this; linear_combination -this
  have hq2 : B * r₂ ^ 2 + C₁ * r₂ + D₀ = 0 := by
    have := hid r₂; rw [hr₂] at this; linear_combination -this
  have hq3 : B * r₃ ^ 2 + C₁ * r₃ + D₀ = 0 := by
    have := hid r₃; rw [hr₃] at this; linear_combination -this
  obtain ⟨hB, hC₁, hD₀⟩ := quad_zero_of_three_roots h12 h23 hq1 hq2 hq3
  have hb_eq : growthCubicQuad v α μ = -a * (r₁ + r₂ + r₃) := by linear_combination hB
  have hc_eq : growthCubicLin v α β μ = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by
    linear_combination hC₁
  have hd_eq : growthCubicConst α β μ = -a * r₁ * r₂ * r₃ := by linear_combination hD₀
  rw [growthCubicPoly_def, hb_eq, hc_eq, hd_eq]
  simp only [map_neg, map_mul, map_add]
  ring

/-- When `0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and `p(r_+) < 0`, the cubic `p(r)` has
three distinct real roots `r₁ < 0 < r₂ < r_+ < r₃` with `r₁ < r_- < r₂`, factoring both the root
multiset of `growthCubicPoly` and the zero set of `growthCubic`. -/
theorem exists_neg_and_two_pos_roots_growthCubic {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0) :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ < 0 ∧ r₁ < growthCubicCritMinus v α β μ ∧
        0 < r₂ ∧ growthCubicCritMinus v α β μ < r₂ ∧
        r₂ < growthCubicCritPlus v α β μ ∧ growthCubicCritPlus v α β μ < r₃ ∧
        (growthCubicPoly v α β μ).roots = {r₁, r₂, r₃} ∧
        {r : ℝ | growthCubic v α β μ r = 0} = {r₁, r₂, r₃} := by
  have ha : growthCubicLead v μ ≠ 0 := (growthCubicLead_pos hv hμ0 hμ1).ne'
  have hcont : Continuous (growthCubic v α β μ) :=
    Differentiable.continuous fun r ↦ (hasDerivAt_growthCubic v α β μ r).differentiableAt
  have hp0 : 0 < growthCubic v α β μ 0 := by rw [growthCubic_zero]; positivity
  have hpm : 0 < growthCubic v α β μ (growthCubicCritMinus v α β μ) :=
    growthCubic_critMinus_pos hv hβ hα hμ0 hμ1 hΔ
  -- 1. Negative root r₁ < min 0 r_-
  let m₁ := min (0 : ℝ) (growthCubicCritMinus v α β μ)
  have hpm₁ : 0 < growthCubic v α β μ m₁ := by
    dsimp only [m₁]
    rcases min_cases (0 : ℝ) (growthCubicCritMinus v α β μ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨L, hL, hpL⟩ := exists_lt_and_growthCubic_neg hv hα hμ0 hμ1 m₁
  obtain ⟨r₁, hr₁_mem, hr₁⟩ := intermediate_value_Icc hL.le hcont.continuousOn
    ⟨hpL.le, hpm₁.le⟩
  have hr₁_lt : r₁ < m₁ := hr₁_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hr₁; linarith
  have hr₁_neg : r₁ < 0 := hr₁_lt.trans_le (min_le_left _ _)
  have hr₁_crit : r₁ < growthCubicCritMinus v α β μ := hr₁_lt.trans_le (min_le_right _ _)
  -- 2. Smaller positive root r₂ ∈ (max 0 r_-, r_+)
  let m₂ := max (0 : ℝ) (growthCubicCritMinus v α β μ)
  have hm₂_lt : m₂ < growthCubicCritPlus v α β μ :=
    max_lt (growthCubicCritPlus_pos hv hα hμ0 hμ1 hΔ)
      (growthCubicCritMinus_lt_critPlus hv hμ0 hμ1 hΔ)
  have hpm₂ : 0 < growthCubic v α β μ m₂ := by
    dsimp only [m₂]
    rcases max_cases (0 : ℝ) (growthCubicCritMinus v α β μ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rwa [h]
  obtain ⟨r₂, hr₂_mem, hr₂⟩ := intermediate_value_Icc' hm₂_lt.le hcont.continuousOn
    ⟨hp.le, hpm₂.le⟩
  have hm₂_lt_r₂ : m₂ < r₂ := hr₂_mem.1.lt_of_ne fun heq ↦ by rw [← heq] at hr₂; linarith
  have hr₂_lt_rp : r₂ < growthCubicCritPlus v α β μ :=
    hr₂_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hr₂; linarith
  have hr₂_pos : 0 < r₂ := (le_max_left _ _).trans_lt hm₂_lt_r₂
  have hr₂_crit : growthCubicCritMinus v α β μ < r₂ := (le_max_right _ _).trans_lt hm₂_lt_r₂
  -- 3. Larger positive root r₃ > r_+
  obtain ⟨U, hU, hpU⟩ := exists_gt_and_growthCubic_pos hv hμ0 hμ1 (growthCubicCritPlus v α β μ)
  obtain ⟨r₃, hr₃_mem, hr₃⟩ := intermediate_value_Icc hU.le hcont.continuousOn
    ⟨hp.le, hpU.le⟩
  have hr₃_gt : growthCubicCritPlus v α β μ < r₃ :=
    hr₃_mem.1.lt_of_ne fun heq ↦ by rw [← heq] at hr₃; linarith
  -- 4. Factorization, multiset roots, and root set
  have h12 : r₁ < r₂ := hr₁_neg.trans hr₂_pos
  have h23 : r₂ < r₃ := hr₂_lt_rp.trans hr₃_gt
  have hfac := growthCubicPoly_eq_mul_factors h12 h23 hr₁ hr₂ hr₃
  have hroots : (growthCubicPoly v α β μ).roots = {r₁, r₂, r₃} := by
    have hn1 : X - C r₁ ≠ 0 := X_sub_C_ne_zero r₁
    have hn2 : X - C r₂ ≠ 0 := X_sub_C_ne_zero r₂
    have hn3 : X - C r₃ ≠ 0 := X_sub_C_ne_zero r₃
    have hca : C (growthCubicLead v μ) ≠ 0 := C_ne_zero.mpr ha
    rw [hfac, roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hca hn1) hn2) hn3),
      roots_mul (mul_ne_zero (mul_ne_zero hca hn1) hn2), roots_mul (mul_ne_zero hca hn1),
      roots_C, zero_add, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    ext x
    simp
  have hset : {r : ℝ | growthCubic v α β μ r = 0} = {r₁, r₂, r₃} := by
    ext r
    rw [Set.mem_ofPred_eq, ← eval_growthCubicPoly, hfac]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero, ha, false_or,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  exact ⟨r₁, r₂, r₃, hr₁_neg, hr₁_crit, hr₂_pos, hr₂_crit, hr₂_lt_rp, hr₃_gt, hroots, hset⟩

/-- When `0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and `p(r_+) < 0`, the equation
`growthCubic v α β μ r = 0` has a finite set of positive real solutions of cardinality `2`. -/
theorem ncard_pos_roots_growthCubic_eq_two {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0) :
    {r : ℝ | 0 < r ∧ growthCubic v α β μ r = 0}.Finite ∧
      {r : ℝ | 0 < r ∧ growthCubic v α β μ r = 0}.ncard = 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁, -, hr₂, -, hr₂_rp, hr₃_rp, -, hset⟩ :=
    exists_neg_and_two_pos_roots_growthCubic hv hβ hα hμ0 hμ1 hΔ hp
  have hr₃ : 0 < r₃ := hr₂.trans (hr₂_rp.trans hr₃_rp)
  have hpos_set : {r : ℝ | 0 < r ∧ growthCubic v α β μ r = 0} = {r₂, r₃} := by
    ext r
    have hmem : growthCubic v α β μ r = 0 ↔ r = r₁ ∨ r = r₂ ∨ r = r₃ := by
      simpa [Set.ext_iff] using congr_arg (r ∈ ·) hset
    simp only [Set.mem_ofPred_eq, hmem, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, rfl | rfl | rfl⟩
      · linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hr₂, Or.inr (Or.inl rfl)⟩
      · exact ⟨hr₃, Or.inr (Or.inr rfl)⟩
  rw [hpos_set]
  exact ⟨Set.toFinite {r₂, r₃}, Set.ncard_pair (hr₂_rp.trans hr₃_rp).ne⟩

/-- Multiset root-count formulation: when `0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and
`p(r_+) < 0`, `growthCubicPoly v α β μ` has exactly `2` positive real roots counted with
multiplicity. -/
theorem countP_pos_roots_growthCubicPoly_eq_two {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0) :
    (growthCubicPoly v α β μ).roots.countP (0 < ·) = 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁, -, hr₂, -, hr₂_rp, hr₃_rp, hroots, -⟩ :=
    exists_neg_and_two_pos_roots_growthCubic hv hβ hα hμ0 hμ1 hΔ hp
  have hr₃ : 0 < r₃ := hr₂.trans (hr₂_rp.trans hr₃_rp)
  rw [hroots, show ({r₁, r₂, r₃} : Multiset ℝ) = r₁ ::ₘ r₂ ::ₘ r₃ ::ₘ 0 from rfl,
    Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
  simp [not_lt.mpr hr₁.le, hr₂, hr₃]

/-- Complementary no-positive-root regime: if `0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and
`0 < p(r_+)`, then `growthCubic v α β μ r > 0` for all `r ≥ 0`. -/
theorem growthCubic_pos_of_nonneg_of_critPlus_pos {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : 0 < growthCubic v α β μ (growthCubicCritPlus v α β μ)) {r : ℝ} (hr : 0 ≤ r) :
    0 < growthCubic v α β μ r := by
  rcases le_or_gt (growthCubicCritPlus v α β μ) r with hrp | hrp
  · exact hp.trans_le
      ((strictMonoOn_growthCubic_Ici_critPlus hv hμ0 hμ1 hΔ.le).monotoneOn le_rfl hrp hrp)
  · rcases le_or_gt (growthCubicCritMinus v α β μ) r with hrm | hrm
    · exact hp.trans_le
        ((strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le).antitoneOn
          ⟨hrm, hrp.le⟩ ⟨(growthCubicCritMinus_lt_critPlus hv hμ0 hμ1 hΔ).le, le_rfl⟩ hrp.le)
    · have hp0 : 0 < growthCubic v α β μ 0 := by rw [growthCubic_zero]; positivity
      exact hp0.trans_le
        ((strictMonoOn_growthCubic_Iic_critMinus hv hμ0 hμ1 hΔ.le).monotoneOn
          (hr.trans hrm.le) hrm.le hr)

/-- When `0 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and `0 < p(r_+)`, the cubic `p(r)` has no
positive real roots. -/
theorem pos_roots_growthCubic_eq_empty_of_critPlus_pos {v α β μ : ℝ} (hv : 0 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : 0 < growthCubic v α β μ (growthCubicCritPlus v α β μ)) :
    {r : ℝ | 0 < r ∧ growthCubic v α β μ r = 0} = ∅ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr
  exact (growthCubic_pos_of_nonneg_of_critPlus_pos hv hβ hα hμ0 hμ1 hΔ hp hr.le).ne'

/-! ### 4. Sharp Inflection-Point Ordering Criterion and Counterexample -/

/-- For any root `r₂ ∈ (0, r_+)` of `growthCubic v α β μ`, the inflection point lies strictly below
`r₂` (`growthCubicInflection v α μ < r₂`) if and only if
`0 < growthCubic v α β μ (growthCubicInflection v α μ)`. -/
theorem inflection_lt_root_iff_growthCubic_inflection_pos {v α β μ : ℝ} (hv : 0 < v)
    (hβ : 0 < β) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 < growthCubicDerivDisc v α β μ) {r₂ : ℝ}
    (hr₂_mem : r₂ ∈ Set.Ioo 0 (growthCubicCritPlus v α β μ))
    (hr₂ : growthCubic v α β μ r₂ = 0) :
    growthCubicInflection v α μ < r₂ ↔
      0 < growthCubic v α β μ (growthCubicInflection v α μ) := by
  have hrm_lt_r₂ : growthCubicCritMinus v α β μ < r₂ := by
    by_contra! hle
    have hp0 : 0 < growthCubic v α β μ 0 := by rw [growthCubic_zero]; positivity
    have hle0 : (0 : ℝ) ≤ growthCubicCritMinus v α β μ := hr₂_mem.1.le.trans hle
    have hlt := (strictMonoOn_growthCubic_Iic_critMinus hv hμ0 hμ1 hΔ.le) hle0 hle hr₂_mem.1
    linarith
  have hri_mem : growthCubicInflection v α μ ∈
      Set.Icc (growthCubicCritMinus v α β μ) (growthCubicCritPlus v α β μ) :=
    ⟨(growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ).le,
      (inflection_lt_growthCubicCritPlus hv hμ0 hμ1 hΔ).le⟩
  have hr₂_ic : r₂ ∈ Set.Icc (growthCubicCritMinus v α β μ) (growthCubicCritPlus v α β μ) :=
    ⟨hrm_lt_r₂.le, hr₂_mem.2.le⟩
  have hanti := strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le
  constructor
  · intro hlt
    have := hanti hri_mem hr₂_ic hlt
    linarith
  · intro hpos
    by_contra! hle
    have := hanti.antitoneOn hr₂_ic hri_mem hle
    linarith

/-- Concrete valid parameter witness (`v = 3 / 2`, `β = 1 / 2`, `α = 2`, `μ = 1 / 20`) satisfying
`1 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, and `p(r_+) < 0`, for which `p(r_i) < 0` and the
smaller positive root `r₂ ∈ (0, r_+)` satisfies `r_- < r₂ < r_i` rather than `r_i < r₂`. -/
theorem counterexample_inflection_order :
    (1 : ℝ) < 3 / 2 ∧
      0 < growthCubicDerivDisc (3 / 2) 2 (1 / 2) (1 / 20) ∧
      growthCubic (3 / 2) 2 (1 / 2) (1 / 20)
        (growthCubicInflection (3 / 2) 2 (1 / 20)) < 0 ∧
      growthCubic (3 / 2) 2 (1 / 2) (1 / 20)
        (growthCubicCritPlus (3 / 2) 2 (1 / 2) (1 / 20)) < 0 ∧
      ∃ r₁ r₂ r₃ : ℝ,
        r₁ < 0 ∧ 0 < growthCubicCritMinus (3 / 2) 2 (1 / 2) (1 / 20) ∧
          growthCubicCritMinus (3 / 2) 2 (1 / 2) (1 / 20) < r₂ ∧
          r₂ < growthCubicInflection (3 / 2) 2 (1 / 20) ∧
          growthCubicInflection (3 / 2) 2 (1 / 20) <
            growthCubicCritPlus (3 / 2) 2 (1 / 2) (1 / 20) ∧
          growthCubicCritPlus (3 / 2) 2 (1 / 2) (1 / 20) < r₃ ∧
          {r : ℝ | growthCubic (3 / 2) 2 (1 / 2) (1 / 20) r = 0} = {r₁, r₂, r₃} := by
  have hv : (0 : ℝ) < 3 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  have hμ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hμ1 : (1 / 20 : ℝ) < 1 := by norm_num
  have hΔ : 0 < growthCubicDerivDisc (3 / 2) 2 (1 / 2) (1 / 20) := by
    norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def]
  have hpri : growthCubic (3 / 2) 2 (1 / 2) (1 / 20)
      (growthCubicInflection (3 / 2) 2 (1 / 20)) < 0 := by
    norm_num [growthCubic_def, growthCubicInflection_def, growthCubicLead_def]
  have hri_lt_rp := inflection_lt_growthCubicCritPlus hv hμ0 hμ1 hΔ
  have hrm_lt_ri := growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ
  have hprp : growthCubic (3 / 2) 2 (1 / 2) (1 / 20)
      (growthCubicCritPlus (3 / 2) 2 (1 / 2) (1 / 20)) < 0 := by
    have hlt := (strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le)
      ⟨hrm_lt_ri.le, hri_lt_rp.le⟩ ⟨(hrm_lt_ri.trans hri_lt_rp).le, le_rfl⟩ hri_lt_rp
    linarith
  have hrm_pos : 0 < growthCubicCritMinus (3 / 2) 2 (1 / 2) (1 / 20) := by
    have ha : 0 < 6 * growthCubicLead (3 / 2) (1 / 20) := by
      norm_num [growthCubicLead_def]
    have hsq : growthCubicDerivDisc (3 / 2) 2 (1 / 2) (1 / 20) <
        (2 * (3 / 2 : ℝ) * 2 * (1 / 20)) ^ 2 := by
      norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def]
    have hsqrt : √(growthCubicDerivDisc (3 / 2) 2 (1 / 2) (1 / 20)) <
        2 * (3 / 2 : ℝ) * 2 * (1 / 20) := by
      have := Real.sqrt_lt_sqrt hΔ.le hsq
      rwa [Real.sqrt_sq (by norm_num)] at this
    rw [growthCubicCritMinus_def]
    exact div_pos (by linarith) ha
  obtain ⟨r₁, r₂, r₃, hr₁, -, hr₂_pos, hr₂_crit, hr₂_rp, hr₃_rp, -, hset⟩ :=
    exists_neg_and_two_pos_roots_growthCubic hv hβ hα hμ0 hμ1 hΔ hprp
  have hr₂_zero : growthCubic (3 / 2) 2 (1 / 2) (1 / 20) r₂ = 0 := by
    have : r₂ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  have hr₂_lt_ri : r₂ < growthCubicInflection (3 / 2) 2 (1 / 20) := by
    by_contra! hle
    have hpos := (inflection_lt_root_iff_growthCubic_inflection_pos hv hβ hα hμ0 hμ1 hΔ
      ⟨hr₂_pos, hr₂_rp⟩ hr₂_zero).mp
    rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · linarith [hpos hlt]
  exact ⟨by norm_num, hΔ, hpri, hprp, r₁, r₂, r₃, hr₁, hrm_pos, hr₂_crit, hr₂_lt_ri, hri_lt_rp,
    hr₃_rp, hset⟩

/-! ### 5. Variance-Positivity Feasibility (`σ ^ 2 > 0`) and Concrete Parameter Benchmarks -/

/-- At the zero-variance threshold `r = α / (1 - μ)` (for `μ ≠ 1`), the cubic evaluates to
`(v - 1) * α ^ 3 * μ ^ 2 / (1 - μ)`. -/
theorem growthCubic_eval_div_one_sub (v α β : ℝ) {μ : ℝ} (hμ : μ ≠ 1) :
    growthCubic v α β μ (α / (1 - μ)) = (v - 1) * α ^ 3 * μ ^ 2 / (1 - μ) := by
  have h1 : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ.symm
  rw [growthCubic_def]
  field_simp [h1]
  ring

/-- For `0 < v`, `0 < α`, and `0 < μ < 1`, the inflection point `growthCubicInflection v α μ` lies
strictly below the zero-variance threshold `α / (1 - μ)`. -/
theorem inflection_lt_div_one_sub {v α μ : ℝ} (hv : 0 < v) (hα : 0 < α) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    growthCubicInflection v α μ < α / (1 - μ) := by
  have ha : 0 < growthCubicLead v μ := growthCubicLead_pos hv hμ0 hμ1
  have h1 : 0 < 1 - μ := sub_pos.mpr hμ1
  rw [growthCubicInflection_def, div_lt_div_iff₀ (by positivity) h1, growthCubicLead_eq_mul_aux,
    growthCubicAux_eq_mul]
  have hquad : 1 < 3 * (2 * μ ^ 2 - 2 * μ + 1) := by nlinarith [sq_nonneg (2 * μ - 1)]
  have hpos : 0 < v * α * μ * (1 - μ) := by positivity
  nlinarith [mul_lt_mul_of_pos_left hquad hpos]

/-- In the nondegenerate perturbation regime `1 < v` with `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`,
`p(r_+) < 0`, and `α / (1 - μ) < r_+`, both positive roots `r₂ < r₃` of `growthCubic` lie strictly
above the zero-variance threshold `α / (1 - μ)` (so `σ ^ 2 = μ - μ ^ 2 - α * μ / r > 0` holds on
both branches, and `r_i < r₂` holds unconditionally). -/
theorem exists_two_feasible_roots_growthCubic {v α β μ : ℝ} (hv1 : 1 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0)
    (hfeas : α / (1 - μ) < growthCubicCritPlus v α β μ) :
    ∃ r₁ r₂ r₃ : ℝ,
      r₁ < 0 ∧ growthCubicInflection v α μ < r₂ ∧
        α / (1 - μ) < r₂ ∧ r₂ < growthCubicCritPlus v α β μ ∧
        growthCubicCritPlus v α β μ < r₃ ∧
        (growthCubicPoly v α β μ).roots = {r₁, r₂, r₃} ∧
        {r : ℝ | growthCubic v α β μ r = 0} = {r₁, r₂, r₃} := by
  have hv : 0 < v := zero_lt_one.trans hv1
  obtain ⟨r₁, r₂, r₃, hr₁, -, -, hr₂_crit, hr₂_rp, hr₃_rp, hroots, hset⟩ :=
    exists_neg_and_two_pos_roots_growthCubic hv hβ hα hμ0 hμ1 hΔ hp
  have hri_lt_div := inflection_lt_div_one_sub hv hα hμ0 hμ1
  have hrm_lt_div := (growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ).trans hri_lt_div
  have hp_div : 0 < growthCubic v α β μ (α / (1 - μ)) := by
    rw [growthCubic_eval_div_one_sub v α β hμ1.ne]
    have hv_sub : 0 < v - 1 := sub_pos.mpr hv1
    have h1_sub : 0 < 1 - μ := sub_pos.mpr hμ1
    positivity
  have hr₂_zero : growthCubic v α β μ r₂ = 0 := by
    have : r₂ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  have hanti := strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le
  have hdiv_lt_r₂ : α / (1 - μ) < r₂ := by
    by_contra! hle
    have := hanti.antitoneOn ⟨hr₂_crit.le, hr₂_rp.le⟩ ⟨hrm_lt_div.le, hfeas.le⟩ hle
    linarith
  exact ⟨r₁, r₂, r₃, hr₁, hri_lt_div.trans hdiv_lt_r₂, hdiv_lt_r₂, hr₂_rp, hr₃_rp, hroots, hset⟩

/-- When `1 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`, `p(r_+) < 0`, and
`α / (1 - μ) < r_+`, the set of variance-feasible growth rates
`{r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0}` is finite of cardinality `2`. -/
theorem ncard_feasible_roots_growthCubic_eq_two {v α β μ : ℝ} (hv1 : 1 < v) (hβ : 0 < β)
    (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0)
    (hfeas : α / (1 - μ) < growthCubicCritPlus v α β μ) :
    {r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0}.Finite ∧
      {r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0}.ncard = 2 := by
  obtain ⟨r₁, r₂, r₃, hr₁, -, hr₂_div, hr₂_rp, hr₃_rp, -, hset⟩ :=
    exists_two_feasible_roots_growthCubic hv1 hβ hα hμ0 hμ1 hΔ hp hfeas
  have hdiv_pos : 0 < α / (1 - μ) := div_pos hα (sub_pos.mpr hμ1)
  have hr₃_div : α / (1 - μ) < r₃ := hr₂_div.trans (hr₂_rp.trans hr₃_rp)
  have hfeas_set : {r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0} = {r₂, r₃} := by
    ext r
    have hmem : growthCubic v α β μ r = 0 ↔ r = r₁ ∨ r = r₂ ∨ r = r₃ := by
      simpa [Set.ext_iff] using congr_arg (r ∈ ·) hset
    simp only [Set.mem_ofPred_eq, hmem, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hr, rfl | rfl | rfl⟩
      · linarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hr₂_div, Or.inr (Or.inl rfl)⟩
      · exact ⟨hr₃_div, Or.inr (Or.inr rfl)⟩
  rw [hfeas_set]
  exact ⟨Set.toFinite {r₂, r₃}, Set.ncard_pair (hr₂_rp.trans hr₃_rp).ne⟩

/-- Conversely, if `1 < v`, `0 < α`, `0 < μ < 1`, `0 ≤ Δ`, and `r_+ ≤ α / (1 - μ)`, then
`growthCubic v α β μ r > 0` for all `r ≥ α / (1 - μ)`, so no variance-feasible root exists above
`α / (1 - μ)`. -/
theorem growthCubic_pos_of_critPlus_le_div_one_sub {v α β μ : ℝ} (hv1 : 1 < v) (hα : 0 < α)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hΔ : 0 ≤ growthCubicDerivDisc v α β μ)
    (hcrit : growthCubicCritPlus v α β μ ≤ α / (1 - μ)) {r : ℝ} (hr : α / (1 - μ) ≤ r) :
    0 < growthCubic v α β μ r := by
  have hv : 0 < v := zero_lt_one.trans hv1
  have hp_div : 0 < growthCubic v α β μ (α / (1 - μ)) := by
    rw [growthCubic_eval_div_one_sub v α β hμ1.ne]
    have hv_sub : 0 < v - 1 := sub_pos.mpr hv1
    have h1_sub : 0 < 1 - μ := sub_pos.mpr hμ1
    positivity
  exact hp_div.trans_le
    ((strictMonoOn_growthCubic_Ici_critPlus hv hμ0 hμ1 hΔ).monotoneOn hcrit (hcrit.trans hr) hr)

/-- When `1 < v`, `0 < α`, `0 < μ < 1`, `0 ≤ Δ`, and `r_+ ≤ α / (1 - μ)`, the set of
variance-feasible roots `{r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0}` is empty. -/
theorem feasible_roots_growthCubic_eq_empty_of_critPlus_le_div_one_sub {v α β μ : ℝ}
    (hv1 : 1 < v) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 ≤ growthCubicDerivDisc v α β μ)
    (hcrit : growthCubicCritPlus v α β μ ≤ α / (1 - μ)) :
    {r : ℝ | α / (1 - μ) < r ∧ growthCubic v α β μ r = 0} = ∅ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr
  exact (growthCubic_pos_of_critPlus_le_div_one_sub hv1 hα hμ0 hμ1 hΔ hcrit hr.le).ne'

private lemma lt_growthCubicCritPlus_of_sq_lt {v α β μ q : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1)
    (hsq : (6 * growthCubicLead v μ * q - 2 * v * α * μ) ^ 2 < growthCubicDerivDisc v α β μ) :
    q < growthCubicCritPlus v α β μ := by
  have ha : 0 < 6 * growthCubicLead v μ := by
    linarith [growthCubicLead_pos hv hμ0 hμ1]
  have hsqrt : |6 * growthCubicLead v μ * q - 2 * v * α * μ| <
      √(growthCubicDerivDisc v α β μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hle := le_abs_self (6 * growthCubicLead v μ * q - 2 * v * α * μ)
  rw [growthCubicCritPlus_def, lt_div_iff₀ ha]
  linarith

private lemma growthCubicCritPlus_lt_of_lt_sq {v α β μ q : ℝ} (hv : 0 < v) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hΔ : 0 ≤ growthCubicDerivDisc v α β μ)
    (hnonneg : 0 ≤ 6 * growthCubicLead v μ * q - 2 * v * α * μ)
    (hsq : growthCubicDerivDisc v α β μ < (6 * growthCubicLead v μ * q - 2 * v * α * μ) ^ 2) :
    growthCubicCritPlus v α β μ < q := by
  have ha : 0 < 6 * growthCubicLead v μ := by
    linarith [growthCubicLead_pos hv hμ0 hμ1]
  have hsqrt : √(growthCubicDerivDisc v α β μ) <
      6 * growthCubicLead v μ * q - 2 * v * α * μ := by
    have := Real.sqrt_lt_sqrt hΔ hsq
    rwa [Real.sqrt_sq hnonneg] at this
  rw [growthCubicCritPlus_def, div_lt_iff₀ ha]
  linarith

/-- Concrete benchmark (`μ = 1 / 20`, `v = 3 / 2`, `β = 6 / 5`, `α = 2`): `Δ > 0` and `p(r_+) < 0`,
yielding one negative root and two distinct positive roots of `growthCubic`, while
`r_+ < α / (1 - μ)` so no root exceeds the zero-variance threshold. -/
theorem growthCubic_benchmark_two_pos_roots :
    0 < growthCubicDerivDisc (3 / 2) 2 (6 / 5) (1 / 20) ∧
      growthCubic (3 / 2) 2 (6 / 5) (1 / 20)
        (growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 20)) < 0 ∧
      growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 20) < (2 : ℝ) / (1 - 1 / 20) ∧
      {r : ℝ | 0 < r ∧ growthCubic (3 / 2) 2 (6 / 5) (1 / 20) r = 0}.Finite ∧
      {r : ℝ | 0 < r ∧ growthCubic (3 / 2) 2 (6 / 5) (1 / 20) r = 0}.ncard = 2 := by
  have hv : (0 : ℝ) < 3 / 2 := by norm_num
  have hβ : (0 : ℝ) < 6 / 5 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  have hμ0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hμ1 : (1 / 20 : ℝ) < 1 := by norm_num
  have hΔ : 0 < growthCubicDerivDisc (3 / 2) 2 (6 / 5) (1 / 20) := by
    norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def]
  have hq_lt_rp : (8 / 5 : ℝ) < growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 20) :=
    lt_growthCubicCritPlus_of_sq_lt hv hμ0 hμ1 (by
      norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def])
  have hrm_lt_q : growthCubicCritMinus (3 / 2) 2 (6 / 5) (1 / 20) < 8 / 5 :=
    (growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ).trans_le (by
      norm_num [growthCubicInflection_def, growthCubicLead_def])
  have hpq : growthCubic (3 / 2) 2 (6 / 5) (1 / 20) (8 / 5) < 0 := by
    norm_num [growthCubic_def]
  have hprp : growthCubic (3 / 2) 2 (6 / 5) (1 / 20)
      (growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 20)) < 0 := by
    have hlt := (strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le)
      ⟨hrm_lt_q.le, hq_lt_rp.le⟩ ⟨(hrm_lt_q.trans hq_lt_rp).le, le_rfl⟩ hq_lt_rp
    linarith
  have hrp_lt_div : growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 20) < (2 : ℝ) / (1 - 1 / 20) :=
    growthCubicCritPlus_lt_of_lt_sq hv hμ0 hμ1 hΔ.le
      (by norm_num [growthCubicLead_def])
      (by norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def])
  obtain ⟨hfin, hcard⟩ := ncard_pos_roots_growthCubic_eq_two hv hβ hα hμ0 hμ1 hΔ hprp
  exact ⟨hΔ, hprp, hrp_lt_div, hfin, hcard⟩

/-- Concrete benchmark (`μ = 1 / 2`, `v = 3 / 2`, `β = 6 / 5`, `α = 2`): `Δ > 0` holds, while
`0 < p(r_+)`, so `growthCubic` is strictly positive on `[0, ∞)` and has no positive real roots. -/
theorem growthCubic_benchmark_no_pos_roots :
    0 < growthCubicDerivDisc (3 / 2) 2 (6 / 5) (1 / 2) ∧
      (19 / 5 : ℝ) < growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2) ∧
      growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2) < 4 ∧
      0 < growthCubic (3 / 2) 2 (6 / 5) (1 / 2)
        (growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2)) ∧
      (∀ r : ℝ, 0 ≤ r → 0 < growthCubic (3 / 2) 2 (6 / 5) (1 / 2) r) ∧
      {r : ℝ | 0 < r ∧ growthCubic (3 / 2) 2 (6 / 5) (1 / 2) r = 0} = ∅ := by
  have hv : (0 : ℝ) < 3 / 2 := by norm_num
  have hβ : (0 : ℝ) < 6 / 5 := by norm_num
  have hα : (0 : ℝ) < 2 := by norm_num
  have hμ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hΔ : 0 < growthCubicDerivDisc (3 / 2) 2 (6 / 5) (1 / 2) := by
    norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def]
  have hlo : (19 / 5 : ℝ) < growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2) :=
    lt_growthCubicCritPlus_of_sq_lt hv hμ0 hμ1 (by
      norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def])
  have hhi : growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2) < 4 :=
    growthCubicCritPlus_lt_of_lt_sq hv hμ0 hμ1 hΔ.le
      (by norm_num [growthCubicLead_def])
      (by norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def])
  let rp := growthCubicCritPlus (3 / 2) 2 (6 / 5) (1 / 2)
  have hderiv : deriv (growthCubic (3 / 2) 2 (6 / 5) (1 / 2)) rp = 0 :=
    deriv_growthCubic_critPlus hv hμ0 hμ1 hΔ.le
  have hrem : growthCubic (3 / 2) 2 (6 / 5) (1 / 2) rp =
      (rp / 3 - 8 / 9) * deriv (growthCubic (3 / 2) 2 (6 / 5) (1 / 2)) rp -
        8 / 15 * rp + 182 / 45 := by
    rw [growthCubic_def, deriv_growthCubic, growthCubicLead_def, growthCubicQuad_def,
      growthCubicLin_def]
    ring
  have hprp : 0 < growthCubic (3 / 2) 2 (6 / 5) (1 / 2) rp := by
    rw [hrem, hderiv]
    linarith [hhi]
  exact ⟨hΔ, hlo, hhi, hprp,
    fun r hr ↦ growthCubic_pos_of_nonneg_of_critPlus_pos hv hβ hα hμ0 hμ1 hΔ hprp hr,
    pos_roots_growthCubic_eq_empty_of_critPlus_pos hv hβ hα hμ0 hμ1 hΔ hprp⟩

/-- Concrete two-branch feasible benchmark (`μ = 1 / 10`, `v = 6 / 5`, `β = 1`, `α = 1 / 2`):
`1 < v`, `0 < Δ`, `p(r_+) < 0`, and `α / (1 - μ) < r_+`, yielding two distinct variance-feasible
positive uniform structural growth rates `α / (1 - μ) < r₂ < r_+ < r₃`. -/
theorem growthCubic_benchmark_two_feasible_roots :
    0 < growthCubicDerivDisc (6 / 5) (1 / 2) 1 (1 / 10) ∧
      growthCubic (6 / 5) (1 / 2) 1 (1 / 10)
        (growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10)) < 0 ∧
      (1 / 2 : ℝ) / (1 - 1 / 10) < growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10) ∧
      ∃ r₂ r₃ : ℝ,
        (1 / 2 : ℝ) / (1 - 1 / 10) < r₂ ∧
          r₂ < growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10) ∧
          growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10) < r₃ ∧
          growthCubic (6 / 5) (1 / 2) 1 (1 / 10) r₂ = 0 ∧
          growthCubic (6 / 5) (1 / 2) 1 (1 / 10) r₃ = 0 := by
  have hv1 : (1 : ℝ) < 6 / 5 := by norm_num
  have hv : (0 : ℝ) < 6 / 5 := by norm_num
  have hβ : (0 : ℝ) < 1 := by norm_num
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hμ0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hμ1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hΔ : 0 < growthCubicDerivDisc (6 / 5) (1 / 2) 1 (1 / 10) := by
    norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def]
  have hq_lt_rp : (4 / 5 : ℝ) < growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10) :=
    lt_growthCubicCritPlus_of_sq_lt hv hμ0 hμ1 (by
      norm_num [growthCubicDerivDisc_def, growthCubicLead_def, growthCubicLin_def])
  have hdiv_lt_q : (1 / 2 : ℝ) / (1 - 1 / 10) < 4 / 5 := by norm_num
  have hfeas : (1 / 2 : ℝ) / (1 - 1 / 10) < growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10) :=
    hdiv_lt_q.trans hq_lt_rp
  have hrm_lt_q : growthCubicCritMinus (6 / 5) (1 / 2) 1 (1 / 10) < 4 / 5 :=
    (growthCubicCritMinus_lt_inflection hv hμ0 hμ1 hΔ).trans
      ((inflection_lt_div_one_sub hv hα hμ0 hμ1).trans hdiv_lt_q)
  have hpq : growthCubic (6 / 5) (1 / 2) 1 (1 / 10) (4 / 5) < 0 := by
    norm_num [growthCubic_def]
  have hprp : growthCubic (6 / 5) (1 / 2) 1 (1 / 10)
      (growthCubicCritPlus (6 / 5) (1 / 2) 1 (1 / 10)) < 0 := by
    have hlt := (strictAntiOn_growthCubic_Icc_crit hv hμ0 hμ1 hΔ.le)
      ⟨hrm_lt_q.le, hq_lt_rp.le⟩ ⟨(hrm_lt_q.trans hq_lt_rp).le, le_rfl⟩ hq_lt_rp
    linarith
  obtain ⟨r₁, r₂, r₃, -, -, hr₂_div, hr₂_rp, hr₃_rp, -, hset⟩ :=
    exists_two_feasible_roots_growthCubic hv1 hβ hα hμ0 hμ1 hΔ hprp hfeas
  have hr₂_zero : growthCubic (6 / 5) (1 / 2) 1 (1 / 10) r₂ = 0 := by
    have : r₂ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  have hr₃_zero : growthCubic (6 / 5) (1 / 2) 1 (1 / 10) r₃ = 0 := by
    have : r₃ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  exact ⟨hΔ, hprp, hfeas, r₂, r₃, hr₂_div, hr₂_rp, hr₃_rp, hr₂_zero, hr₃_zero⟩

end Papers.arxiv_2504_14296
