module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Papers.arxiv_2510_02965.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Elastic-Net Regularized Least Squares (Section V.A)

This module formalizes the Elastic-Net regularized linear least-squares composite optimization
problem from Section V.A (`\label{linear_regression}`, `\eqref{mse}`, lines 522–536) of Dosti,
Vorobyov, and Charalambous (`arXiv:2510.02965`) on `EuclideanSpace ℝ (Fin n)` in Lean with
standard Lean axioms.

Given a design matrix with rows `A : Fin m → EuclideanSpace ℝ (Fin n)`, response vector
`b : Fin m → ℝ`, $\ell_2$ penalty `τ₁ ≥ 0`, and $\ell_1$ penalty `τ₂ ≥ 0`, the Elastic-Net
objective is
`F(x) = (1 / 2) ∑ i, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) ‖x‖ ^ 2 + τ₂ ∑ j, |x j|`.
We split `F` into the smooth `τ₁`-strongly convex quadratic term `elasticNetSmooth` and the
nonsmooth convex coordinatewise $\ell_1$ regularizer `l1Regularizer`, verify global gradient
Lipschitz smoothness, establish genuine non-differentiability of `l1Regularizer n` at `0` for all
`n ≥ 1`, identify the proximal operator and composite gradient step with coordinatewise
soft-thresholding, derive coordinatewise KKT optimality and unique global minimization for `τ₁ > 0`,
establish spectral smoothness and strong convexity bounds for diagonal design matrices, and prove
exact smoothness, strong convexity, unique global optimality, and non-differentiability at the
minimizer `(9 / 11, 0)` for a concrete 2D diagonal benchmark instance with an active sparse kink.

## Main declarations

* `Papers.«arxiv-2510.02965».elasticNetSmooth`, `Papers.«arxiv-2510.02965».elasticNetGrad`,
  `Papers.«arxiv-2510.02965».l1Regularizer`, `Papers.«arxiv-2510.02965».elasticNetObjective`:
  smooth $\ell_2$-regularized least-squares loss, its exact gradient, coordinatewise $\ell_1$
  regularizer (`Optimization.weightedL1 1`), and Elastic-Net composite objective (`_def`/`_eq`).
* `Papers.«arxiv-2510.02965».hasFDerivAt_elasticNetSmooth`,
  `Papers.«arxiv-2510.02965».hasLipschitzGrad_elasticNetSmooth`,
  `Papers.«arxiv-2510.02965».strongConvexOn_elasticNetSmooth`,
  `Papers.«arxiv-2510.02965».convexOn_elasticNetSmooth`: Fréchet differentiability, global
  Lipschitz gradient bound `(∑ i, ‖A i‖ ^ 2) + τ₁`, convexity, and `τ₁`-strong convexity.
* `Papers.«arxiv-2510.02965».convexOn_l1Regularizer`,
  `Papers.«arxiv-2510.02965».continuous_l1Regularizer`,
  `Papers.«arxiv-2510.02965».lowerSemicontinuous_l1Regularizer`,
  `Papers.«arxiv-2510.02965».not_differentiableAt_l1Regularizer_zero`,
  `Papers.«arxiv-2510.02965».proxMap_l1Regularizer`,
  `Papers.«arxiv-2510.02965».proxMap_l1Regularizer_apply`,
  `Papers.«arxiv-2510.02965».compositeGradMap_elasticNet_apply`: regularity, non-differentiability
  at `0` for `0 < n`, and proximal/proximal-gradient soft-thresholding identifications.
* `Papers.«arxiv-2510.02965».strongConvexOn_elasticNetObjective`,
  `Papers.«arxiv-2510.02965».existsUnique_isMinOn_elasticNetObjective`,
  `Papers.«arxiv-2510.02965».isMinOn_elasticNetObjective_iff_kkt`: strong convexity, existence and
  uniqueness of the global minimizer for `0 < τ₁`, and exact coordinatewise KKT characterization.
* `Papers.«arxiv-2510.02965».diagDesignMatrix`,
  `Papers.«arxiv-2510.02965».hasLipschitzGrad_diagDesignMatrix`,
  `Papers.«arxiv-2510.02965».strongConvexOn_diagDesignMatrix`: spectral smoothness and strong
  convexity bounds for diagonal least-squares design matrices.
* `Papers.«arxiv-2510.02965».benchmarkA`, `Papers.«arxiv-2510.02965».benchmarkB`,
  `Papers.«arxiv-2510.02965».benchmarkOpt`,
  `Papers.«arxiv-2510.02965».hasLipschitzGrad_benchmarkSmooth`,
  `Papers.«arxiv-2510.02965».hasLipschitzGrad_benchmarkSmooth_spectral`,
  `Papers.«arxiv-2510.02965».strongConvexOn_benchmarkSmooth`,
  `Papers.«arxiv-2510.02965».isMinOn_benchmarkOpt`,
  `Papers.«arxiv-2510.02965».eq_benchmarkOpt_of_isMinOn`,
  `Papers.«arxiv-2510.02965».not_differentiableAt_benchmarkObjective_opt`: concrete 2D diagonal
  benchmark instance with Frobenius smoothness `111 / 100`, spectral smoothness `11 / 10`, strong
  convexity `1 / 10`, unique global minimizer `(9 / 11, 0)`, and non-differentiability at the
  kink `benchmarkOpt 1 = 0`.

## Source correspondence

Read against Section V.A (`\label{linear_regression}`, lines 522–536) of
`SFGMCompositeObjective.tex` (`arXiv:2510.02965`):

* `\eqref{mse}` (lines 525–533): `elasticNetSmooth`, `elasticNetGrad`, `l1Regularizer`,
  `elasticNetObjective`, `hasFDerivAt_elasticNetSmooth`, `hasLipschitzGrad_elasticNetSmooth`,
  `strongConvexOn_elasticNetSmooth`, `convexOn_l1Regularizer`, `lowerSemicontinuous_l1Regularizer`,
  `not_differentiableAt_l1Regularizer_zero`, `proxMap_l1Regularizer_apply`,
  `strongConvexOn_elasticNetObjective`, `existsUnique_isMinOn_elasticNetObjective`,
  `isMinOn_elasticNetObjective_iff_kkt`.
* Synthetic diagonal least-squares design (line 535): `diagDesignMatrix`,
  `hasLipschitzGrad_diagDesignMatrix`, `strongConvexOn_diagDesignMatrix`, `benchmarkA`,
  `benchmarkB`, `benchmarkOpt`, `hasLipschitzGrad_benchmarkSmooth`,
  `hasLipschitzGrad_benchmarkSmooth_spectral`, `strongConvexOn_benchmarkSmooth`,
  `isMinOn_benchmarkOpt`, `eq_benchmarkOpt_of_isMinOn`,
  `not_differentiableAt_benchmarkObjective_opt`.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2510_02965

/-! ### 1. Elastic-Net composite objective and gradient -/

/-- Smooth $\ell_2$-regularized linear least-squares objective
`f(x) = (1 / 2) ∑ i, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) ‖x‖ ^ 2`. -/
def elasticNetSmooth {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) * ‖x‖ ^ 2

/-- Definitional formula for `elasticNetSmooth`. -/
theorem elasticNetSmooth_def {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elasticNetSmooth A b τ₁ x =
      (1 / 2) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) * ‖x‖ ^ 2 := rfl

/-- When `0 ≤ τ₁`, `elasticNetSmooth A b τ₁ x` is nonnegative everywhere. -/
theorem elasticNetSmooth_nonneg {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ elasticNetSmooth A b τ₁ x := by
  rw [elasticNetSmooth_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ (τ₁ / 2) * ‖x‖ ^ 2 :=
    mul_nonneg (div_nonneg hτ₁ (by norm_num)) (sq_nonneg _)
  exact add_nonneg h1 h2

/-- Exact Euclidean gradient of `elasticNetSmooth`:
`∇f(x) = ∑ i, (⟪A i, x⟫_ℝ - b i) • A i + τ₁ • x`. -/
def elasticNetGrad {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) • A i + τ₁ • x

/-- Definitional formula for `elasticNetGrad`. -/
theorem elasticNetGrad_def {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elasticNetGrad A b τ₁ x = ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) • A i + τ₁ • x := rfl

/-- Coordinatewise $\ell_1$ regularizer `g(x) = ∑ j, |x j|` defined via
`Optimization.weightedL1 1`. -/
def l1Regularizer (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.weightedL1 1 x

/-- Definitional formula for `l1Regularizer`. -/
theorem l1Regularizer_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Regularizer n x = Optimization.weightedL1 1 x := rfl

/-- Coordinate sum formula `l1Regularizer n x = ∑ j : Fin n, |x j|`. -/
theorem l1Regularizer_eq_sum_abs (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Regularizer n x = ∑ j : Fin n, |x j| := by
  rw [l1Regularizer_def, Optimization.weightedL1_def, one_mul]

/-- Evaluating `l1Regularizer n` at `0` gives `0`. -/
@[simp, grind =]
theorem l1Regularizer_zero (n : ℕ) : l1Regularizer n 0 = 0 := by
  rw [l1Regularizer_def, Optimization.weightedL1_zero]

/-- `l1Regularizer n` is even in its argument. -/
@[simp, grind =]
theorem l1Regularizer_neg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Regularizer n (-x) = l1Regularizer n x := by
  rw [l1Regularizer_def, l1Regularizer_def, Optimization.weightedL1_neg]

/-- `l1Regularizer n x` is nonnegative for every `x`. -/
theorem l1Regularizer_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ l1Regularizer n x := by
  rw [l1Regularizer_def]
  exact Optimization.weightedL1_nonneg zero_le_one x

/-- Full Elastic-Net composite objective
`F(x) = elasticNetSmooth A b τ₁ x + τ₂ * l1Regularizer n x`. -/
def elasticNetObjective {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ τ₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  compositeObjective (elasticNetSmooth A b τ₁) (l1Regularizer n) τ₂ x

/-- Definitional formula for `elasticNetObjective`. -/
theorem elasticNetObjective_def {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ τ₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elasticNetObjective A b τ₁ τ₂ x =
      compositeObjective (elasticNetSmooth A b τ₁) (l1Regularizer n) τ₂ x := rfl

/-- Expanded Elastic-Net objective formula:
`(1 / 2) ∑ i, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) ‖x‖ ^ 2 + τ₂ ∑ j, |x j|`. -/
theorem elasticNetObjective_eq {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (τ₁ τ₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elasticNetObjective A b τ₁ τ₂ x =
      (1 / 2) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2 + (τ₁ / 2) * ‖x‖ ^ 2 +
        τ₂ * ∑ j : Fin n, |x j| := by
  rw [elasticNetObjective_def, compositeObjective_def, elasticNetSmooth_def,
    l1Regularizer_eq_sum_abs]

/-- When `τ₂ = 0`, `elasticNetObjective A b τ₁ 0` reduces to `elasticNetSmooth A b τ₁`. -/
@[simp, grind =]
theorem elasticNetObjective_zero_tau₂ {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    elasticNetObjective A b τ₁ 0 x = elasticNetSmooth A b τ₁ x := by
  rw [elasticNetObjective_def, compositeObjective_zero_tau]

/-- When `0 ≤ τ₁` and `0 ≤ τ₂`, `elasticNetObjective A b τ₁ τ₂ x` is nonnegative. -/
theorem elasticNetObjective_nonneg {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ elasticNetObjective A b τ₁ τ₂ x := by
  rw [elasticNetObjective_def, compositeObjective_def]
  exact add_nonneg (elasticNetSmooth_nonneg A b hτ₁ x)
    (mul_nonneg hτ₂ (l1Regularizer_nonneg n x))

/-! ### 2. Smoothness, strong convexity, nonsmoothness, and proximal soft-thresholding -/

/-- Exact Fréchet derivative of `elasticNetSmooth A b τ₁` at every point `x`. -/
theorem hasFDerivAt_elasticNetSmooth {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (τ₁ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (elasticNetSmooth A b τ₁) (innerSL ℝ (elasticNetGrad A b τ₁ x)) x := by
  have hterm : ∀ i : Fin m, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (⟪A i, y⟫_ℝ - b i) ^ 2)
      ((2 * (⟪A i, x⟫_ℝ - b i)) • innerSL ℝ (A i)) x := fun i ↦ by
    refine (((innerSL ℝ (A i)).hasFDerivAt.sub_const (b i)).pow 2).congr_fderiv ?_
    ext v
    simp [nsmul_eq_mul, smul_eq_mul]
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) ^ 2)
      (∑ i : Fin m, (2 * (⟪A i, x⟫_ℝ - b i)) • innerSL ℝ (A i)) x := by
    convert HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦ hterm i using 1
    ext y
    simp
  have hquad1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) ^ 2)
      ((1 / 2 : ℝ) • ∑ i : Fin m, (2 * (⟪A i, x⟫_ℝ - b i)) • innerSL ℝ (A i)) x := by
    have hmul := (hasFDerivAt_const (1 / 2 : ℝ) x).mul hsum
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have hquad2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (τ₁ / 2) * ‖y‖ ^ 2)
      ((τ₁ / 2) • (2 • innerSL ℝ x)) x := by
    have hmul := (hasFDerivAt_const (τ₁ / 2) x).mul (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
  have htot : HasFDerivAt (elasticNetSmooth A b τ₁)
      ((1 / 2 : ℝ) • ∑ i : Fin m, (2 * (⟪A i, x⟫_ℝ - b i)) • innerSL ℝ (A i) +
        (τ₁ / 2) • (2 • innerSL ℝ x)) x := by
    rw [show elasticNetSmooth A b τ₁ =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) ^ 2) +
        fun y : EuclideanSpace ℝ (Fin n) ↦ (τ₁ / 2) * ‖y‖ ^ 2 from
      funext (elasticNetSmooth_def A b τ₁)]
    exact hquad1.add hquad2
  refine htot.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, elasticNetGrad_def,
    inner_add_left, sum_inner, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
  have hlin : (∑ i : Fin m, 1 / 2 * (2 * (⟪A i, x⟫_ℝ - b i) * ⟪A i, v⟫_ℝ)) =
      ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) * ⟪A i, v⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlin]
  ring

/-- Global Lipschitz smoothness of `elasticNetSmooth A b τ₁` with parameter
`(∑ i : Fin m, ‖A i‖ ^ 2) + τ₁` whenever `0 ≤ τ₁`. -/
theorem hasLipschitzGrad_elasticNetSmooth {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) :
    TauCeti.HasLipschitzGrad ((∑ i : Fin m, ‖A i‖ ^ 2) + τ₁)
      (elasticNetSmooth A b τ₁) (elasticNetGrad A b τ₁) := by
  refine TauCeti.hasLipschitzGrad_iff.2
    ⟨add_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (‖A i‖)) hτ₁,
      hasFDerivAt_elasticNetSmooth A b τ₁, fun x y ↦ ?_⟩
  have hdiff : elasticNetGrad A b τ₁ x - elasticNetGrad A b τ₁ y =
      ∑ i : Fin m, ⟪A i, x - y⟫_ℝ • A i + τ₁ • (x - y) := by
    simp only [elasticNetGrad_def]
    have hsum : (∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) • A i) -
        ∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) • A i =
        ∑ i : Fin m, ⟪A i, x - y⟫_ℝ • A i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul, inner_sub_right]
      congr 1
      ring
    rw [show (∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) • A i + τ₁ • x) -
        (∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) • A i + τ₁ • y) =
        ((∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) • A i) -
          ∑ i : Fin m, (⟪A i, y⟫_ℝ - b i) • A i) + (τ₁ • x - τ₁ • y) by abel,
      hsum, smul_sub]
  rw [hdiff]
  have hterm : ∀ i : Fin m, ‖⟪A i, x - y⟫_ℝ • A i‖ ≤ ‖A i‖ ^ 2 * ‖x - y‖ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪A i, x - y⟫_ℝ| * ‖A i‖
        ≤ (‖A i‖ * ‖x - y‖) * ‖A i‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (A i) (x - y)) (norm_nonneg _)
      _ = ‖A i‖ ^ 2 * ‖x - y‖ := by ring
  calc ‖∑ i : Fin m, ⟪A i, x - y⟫_ℝ • A i + τ₁ • (x - y)‖
      ≤ ‖∑ i : Fin m, ⟪A i, x - y⟫_ℝ • A i‖ + ‖τ₁ • (x - y)‖ := norm_add_le _ _
    _ ≤ (∑ i : Fin m, ‖⟪A i, x - y⟫_ℝ • A i‖) + τ₁ * ‖x - y‖ := by
        gcongr
        · exact norm_sum_le _ _
        · rw [norm_smul, Real.norm_of_nonneg hτ₁]
    _ ≤ (∑ i : Fin m, ‖A i‖ ^ 2 * ‖x - y‖) + τ₁ * ‖x - y‖ := by
        gcongr with i _
        exact hterm i
    _ = ((∑ i : Fin m, ‖A i‖ ^ 2) + τ₁) * ‖x - y‖ := by
        rw [← Finset.sum_mul, add_mul]

private lemma convexOn_leastSquares {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hlin : ⟪A i, a • x + c • y⟫_ℝ - b i =
      a * (⟪A i, x⟫_ℝ - b i) + c * (⟪A i, y⟫_ℝ - b i) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hb : b i = (a + c) * b i := by rw [hac, one_mul]
    linarith
  rw [hlin]
  have ha_eq : a = 1 - c := eq_sub_of_add_eq hac
  have hnn : 0 ≤ a * c * ((⟪A i, x⟫_ℝ - b i) - (⟪A i, y⟫_ℝ - b i)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
  have hid : a * ((1 / 2 : ℝ) * (⟪A i, x⟫_ℝ - b i) ^ 2) +
      c * ((1 / 2 : ℝ) * (⟪A i, y⟫_ℝ - b i) ^ 2) -
      (1 / 2 : ℝ) * (a * (⟪A i, x⟫_ℝ - b i) + c * (⟪A i, y⟫_ℝ - b i)) ^ 2 =
      (1 / 2 : ℝ) * (a * c * ((⟪A i, x⟫_ℝ - b i) - (⟪A i, y⟫_ℝ - b i)) ^ 2) := by
    rw [ha_eq]
    ring
  linarith

/-- `elasticNetSmooth A b τ₁` is `τ₁`-strongly convex on `Set.univ` whenever `0 ≤ τ₁`. -/
theorem strongConvexOn_elasticNetSmooth {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) :
    StrongConvexOn Set.univ τ₁ (elasticNetSmooth A b τ₁) := by
  let fQuad : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (⟪A i, x⟫_ℝ - b i) ^ 2
  let gNorm : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hfQuad : StrongConvexOn Set.univ 0 fQuad :=
    strongConvexOn_zero.2 (convexOn_leastSquares A b)
  have hgNorm_eq : gNorm = transferredSmooth 0 1 1 (0 : EuclideanSpace ℝ (Fin n)) := by
    ext x
    simp only [gNorm, transferredSmooth_def, Pi.zero_apply, sub_zero, zero_add, mul_one,
      one_div]
  have hgNorm : StrongConvexOn Set.univ 1 gNorm := by
    rw [hgNorm_eq]
    simpa using strongConvexOn_transferredSmooth (n := n) (f := 0) (μ_f := 0) (τ := 1) (μ_g := 1)
      (strongConvexOn_zero.2 (convexOn_const 0 convex_univ)) 0
  have hcomp_eq : elasticNetSmooth A b τ₁ = compositeObjective fQuad gNorm τ₁ := by
    ext x
    simp only [elasticNetSmooth_def, compositeObjective_def, fQuad, gNorm]
    ring
  rw [hcomp_eq]
  simpa using strongConvexOn_compositeObjective hfQuad hgNorm hτ₁

/-- `elasticNetSmooth A b τ₁` is convex on `Set.univ` whenever `0 ≤ τ₁`. -/
theorem convexOn_elasticNetSmooth {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ : ℝ} (hτ₁ : 0 ≤ τ₁) :
    ConvexOn ℝ Set.univ (elasticNetSmooth A b τ₁) :=
  (strongConvexOn_elasticNetSmooth A b hτ₁).convexOn fun r ↦
    mul_nonneg (div_nonneg hτ₁ (by norm_num)) (sq_nonneg r)

/-- Global convexity of `l1Regularizer n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Regularizer (n : ℕ) : ConvexOn ℝ Set.univ (l1Regularizer n) := by
  rw [show l1Regularizer n = Optimization.weightedL1 1 from funext (l1Regularizer_def n)]
  exact Optimization.convexOn_weightedL1 zero_le_one

/-- Global continuity of `l1Regularizer n` on `EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop]
theorem continuous_l1Regularizer (n : ℕ) : Continuous (l1Regularizer n) := by
  rw [show l1Regularizer n = Optimization.weightedL1 1 from funext (l1Regularizer_def n)]
  exact Optimization.continuous_weightedL1 1

/-- Lower semicontinuity of `l1Regularizer n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuous_l1Regularizer (n : ℕ) : LowerSemicontinuous (l1Regularizer n) :=
  (continuous_l1Regularizer n).lowerSemicontinuous

/-- In every positive dimension `0 < n`, `l1Regularizer n` is genuinely non-differentiable at
`0`. -/
theorem not_differentiableAt_l1Regularizer_zero {n : ℕ} (hn : 0 < n) :
    ¬ DifferentiableAt ℝ (l1Regularizer n) 0 := by
  intro hdiff
  let j₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ 1
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • e₀
  have hγ : DifferentiableAt ℝ γ 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const e₀).differentiableAt
  have hdiff0 : DifferentiableAt ℝ (l1Regularizer n) (γ 0) := by
    simpa [γ] using hdiff
  have hcomp : DifferentiableAt ℝ (l1Regularizer n ∘ γ) 0 := hdiff0.comp (0 : ℝ) hγ
  have hfun : l1Regularizer n ∘ γ = (abs : ℝ → ℝ) := by
    ext t
    rw [Function.comp_apply, l1Regularizer_eq_sum_abs]
    rw [Finset.sum_eq_single j₀]
    · simp [γ, e₀]
    · intro j _ hj
      simp [γ, e₀, hj]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  rw [hfun] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Vector proximal map of `l1Regularizer n` for `0 < τ` is coordinatewise soft thresholding. -/
theorem proxMap_l1Regularizer (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    proxMap (l1Regularizer n) τ x = EuclideanSpace.softThreshold τ x := by
  have hτ_nn : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.2 hτ
  have hcoe : (τ.toNNReal : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ (l1Regularizer n z : EReal)) =
      fun z ↦ (Optimization.weightedL1 1 z : EReal) := by
    ext z
    rw [l1Regularizer_def]
  rw [proxMap_def, hfun, Optimization.proximalMap_weightedL1 zero_le_one hτ_nn x, hcoe, mul_one]

/-- Coordinatewise proximal formula for `l1Regularizer n`: for `0 < τ` and `j : Fin n`,
`(proxMap (l1Regularizer n) τ x) j = Real.softThreshold τ (x j)`. -/
theorem proxMap_l1Regularizer_apply (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (proxMap (l1Regularizer n) τ x) j = Real.softThreshold τ (x j) := by
  rw [proxMap_l1Regularizer n hτ x, EuclideanSpace.softThreshold_apply]

/-- Coordinatewise formula for the Elastic-Net composite gradient mapping step `T_L(y)` when
`0 < τ₂` and `0 < L`: `(T_L(y)) j = Real.softThreshold (τ₂ / L) (y j - (1 / L) * (∇f(y)) j)`. -/
theorem compositeGradMap_elasticNet_apply {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (τ₁ : ℝ) {τ₂ L : ℝ} (hτ₂ : 0 < τ₂) (hL : 0 < L)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (compositeGradMap (elasticNetGrad A b τ₁) (l1Regularizer n) τ₂ L y) j =
      Real.softThreshold (τ₂ / L) (y j - (1 / L) * (elasticNetGrad A b τ₁ y) j) := by
  rw [compositeGradMap_eq_proxMap (elasticNetGrad A b τ₁) (convexOn_l1Regularizer n) hτ₂ hL y,
    proxMap_l1Regularizer_apply n (div_pos hτ₂ hL)]
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Global `τ₁`-strong convexity of `elasticNetObjective A b τ₁ τ₂` when `0 ≤ τ₁` and
`0 ≤ τ₂`. -/
theorem strongConvexOn_elasticNetObjective {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    StrongConvexOn Set.univ τ₁ (elasticNetObjective A b τ₁ τ₂) := by
  rw [show elasticNetObjective A b τ₁ τ₂ =
    compositeObjective (elasticNetSmooth A b τ₁) (l1Regularizer n) τ₂ from
      funext (elasticNetObjective_def A b τ₁ τ₂)]
  have h := strongConvexOn_compositeObjective (strongConvexOn_elasticNetSmooth A b hτ₁)
    (strongConvexOn_zero.2 (convexOn_l1Regularizer n)) hτ₂
  simpa only [mul_zero, add_zero] using h

/-- Global convexity of `elasticNetObjective A b τ₁ τ₂` when `0 ≤ τ₁` and `0 ≤ τ₂`. -/
theorem convexOn_elasticNetObjective {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    ConvexOn ℝ Set.univ (elasticNetObjective A b τ₁ τ₂) :=
  (strongConvexOn_elasticNetObjective A b hτ₁ hτ₂).convexOn fun r ↦
    mul_nonneg (div_nonneg hτ₁ (by norm_num)) (sq_nonneg r)

/-- Existence and uniqueness of the global minimizer of `elasticNetObjective A b τ₁ τ₂` whenever
`0 < τ₁` and `0 ≤ τ₂`. -/
theorem existsUnique_isMinOn_elasticNetObjective {m n : ℕ}
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 ≤ τ₂) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (elasticNetObjective A b τ₁ τ₂) Set.univ xStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hτ₁
    (strongConvexOn_elasticNetObjective A b hτ₁.le hτ₂)

/-- Coordinatewise KKT characterization of global minimizers for the Elastic-Net composite
objective when `0 ≤ τ₁` and `0 ≤ τ₂`. -/
theorem isMinOn_elasticNetObjective_iff_kkt {m n : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (elasticNetObjective A b τ₁ τ₂) Set.univ xStar ↔
      (∀ j : Fin n, |(elasticNetGrad A b τ₁ xStar) j| ≤ τ₂) ∧
        (∀ j : Fin n, 0 < xStar j → (elasticNetGrad A b τ₁ xStar) j = -τ₂) ∧
        (∀ j : Fin n, xStar j < 0 → (elasticNetGrad A b τ₁ xStar) j = τ₂) := by
  constructor
  · intro hmin
    rw [isMinOn_univ_iff] at hmin
    have hL := hasLipschitzGrad_elasticNetSmooth A b hτ₁
    set L : ℝ := (∑ i : Fin m, ‖A i‖ ^ 2) + τ₁
    set M : ℝ := max (L / 2) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hLM : L / 2 ≤ M := le_max_left _ _
    have hpert : ∀ (j : Fin n) (t : ℝ),
        0 ≤ t * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * t ^ 2 +
          τ₂ * (|xStar j + t| - |xStar j|) := fun j t ↦ by
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have hmin_t := hmin (xStar + t • ej)
      rw [elasticNetObjective_def, compositeObjective_def, elasticNetObjective_def,
        compositeObjective_def, l1Regularizer_eq_sum_abs, l1Regularizer_eq_sum_abs] at hmin_t
      have hup := hL.apply_le_add_inner_add_div_norm_sq xStar (xStar + t • ej)
      rw [add_sub_cancel_left] at hup
      have hinner : ⟪elasticNetGrad A b τ₁ xStar, t • ej⟫_ℝ =
          t * (elasticNetGrad A b τ₁ xStar) j := by
        rw [inner_smul_right]
        simp [ej, EuclideanSpace.inner_single_right, conj_trivial]
      have hnorm : ‖t • ej‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp [ej, PiLp.norm_single]
      have hdiff_l1 : ∑ k : Fin n, |(xStar + t • ej) k| - ∑ k : Fin n, |xStar k| =
          |xStar j + t| - |xStar j| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hkj
          simp [ej, hkj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hinner, hnorm] at hup
      have hl1_eq : τ₂ * ∑ k : Fin n, |(xStar + t • ej) k| - τ₂ * ∑ k : Fin n, |xStar k| =
          τ₂ * (|xStar j + t| - |xStar j|) := by
        rw [← mul_sub, hdiff_l1]
      linarith
    have hupper : ∀ j : Fin n, |(elasticNetGrad A b τ₁ xStar) j| ≤ τ₂ := fun j ↦ by
      rw [abs_le]
      have hneg_le : -(elasticNetGrad A b τ₁ xStar) j ≤ τ₂ := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε : ℝ := δ / M
        have hε : 0 < ε := div_pos hδ hM_pos
        have hp := hpert j ε
        have habs : |xStar j + ε| - |xStar j| ≤ ε := by
          linarith [abs_add_le (xStar j) ε, abs_of_pos hε]
        have hmul : τ₂ * (|xStar j + ε| - |xStar j|) ≤ τ₂ * ε :=
          mul_le_mul_of_nonneg_left habs hτ₂
        have hdiv : 0 ≤ (ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε ^ 2 + τ₂ * ε) / ε :=
          div_nonneg (by linarith) hε.le
        have heq : (ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε ^ 2 + τ₂ * ε) / ε =
            (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε + τ₂ := by
          field_simp [hε.ne']
        rw [heq] at hdiv
        have hMδ : (L / 2) * ε ≤ δ := by
          calc (L / 2) * ε ≤ M * (δ / M) := mul_le_mul_of_nonneg_right hLM hε.le
            _ = δ := mul_div_cancel₀ δ hM_pos.ne'
        linarith
      have hpos_le : (elasticNetGrad A b τ₁ xStar) j ≤ τ₂ := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε : ℝ := δ / M
        have hε : 0 < ε := div_pos hδ hM_pos
        have hp := hpert j (-ε)
        have habs : |xStar j + -ε| - |xStar j| ≤ ε := by
          linarith [abs_add_le (xStar j) (-ε), abs_neg ε, abs_of_pos hε]
        have hmul : τ₂ * (|xStar j + -ε| - |xStar j|) ≤ τ₂ * ε :=
          mul_le_mul_of_nonneg_left habs hτ₂
        have hdiv : 0 ≤
            (-ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * (-ε) ^ 2 + τ₂ * ε) / ε :=
          div_nonneg (by linarith) hε.le
        have heq : (-ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * (-ε) ^ 2 + τ₂ * ε) / ε =
            -(elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε + τ₂ := by
          field_simp [hε.ne']
        rw [heq] at hdiv
        have hMδ : (L / 2) * ε ≤ δ := by
          calc (L / 2) * ε ≤ M * (δ / M) := mul_le_mul_of_nonneg_right hLM hε.le
            _ = δ := mul_div_cancel₀ δ hM_pos.ne'
        linarith
      exact ⟨by linarith, hpos_le⟩
    refine ⟨hupper, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hle : (elasticNetGrad A b τ₁ xStar) j ≤ -τ₂ := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε : ℝ := min (xStar j) (δ / M)
        have hε : 0 < ε := lt_min hj (div_pos hδ hM_pos)
        have hp := hpert j (-ε)
        have hsub_le : ε ≤ xStar j := min_le_left _ _
        rw [abs_of_nonneg (by linarith : 0 ≤ xStar j + -ε), abs_of_pos hj] at hp
        have hdiv : 0 ≤
            (-ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * (-ε) ^ 2 +
              τ₂ * (xStar j + -ε - xStar j)) / ε :=
          div_nonneg hp hε.le
        have heq : (-ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * (-ε) ^ 2 +
            τ₂ * (xStar j + -ε - xStar j)) / ε =
            -(elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε - τ₂ := by
          rw [show xStar j + -ε - xStar j = -ε by ring]
          field_simp [hε.ne']
          ring
        rw [heq] at hdiv
        have hMδ : (L / 2) * ε ≤ δ := by
          calc (L / 2) * ε ≤ M * (δ / M) := mul_le_mul hLM (min_le_right _ _) hε.le hM_pos.le
            _ = δ := mul_div_cancel₀ δ hM_pos.ne'
        linarith
      exact le_antisymm hle (abs_le.mp (hupper j)).1
    · have hge : τ₂ ≤ (elasticNetGrad A b τ₁ xStar) j := by
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        let ε : ℝ := min (-xStar j) (δ / M)
        have hε : 0 < ε := lt_min (neg_pos.mpr hj) (div_pos hδ hM_pos)
        have hp := hpert j ε
        have hsub_le : ε ≤ -xStar j := min_le_left _ _
        rw [abs_of_nonpos (by linarith : xStar j + ε ≤ 0), abs_of_neg hj] at hp
        have hdiv : 0 ≤
            (ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε ^ 2 +
              τ₂ * (-(xStar j + ε) - -xStar j)) / ε :=
          div_nonneg hp hε.le
        have heq : (ε * (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε ^ 2 +
            τ₂ * (-(xStar j + ε) - -xStar j)) / ε =
            (elasticNetGrad A b τ₁ xStar) j + (L / 2) * ε - τ₂ := by
          rw [show -(xStar j + ε) - -xStar j = -ε by ring]
          field_simp [hε.ne']
          ring
        rw [heq] at hdiv
        have hMδ : (L / 2) * ε ≤ δ := by
          calc (L / 2) * ε ≤ M * (δ / M) := mul_le_mul hLM (min_le_right _ _) hε.le hM_pos.le
            _ = δ := mul_div_cancel₀ δ hM_pos.ne'
        linarith
      exact le_antisymm (abs_le.mp (hupper j)).2 hge
  · rintro ⟨habs, hpos, hneg⟩
    rw [isMinOn_univ_iff]
    intro z
    rw [elasticNetObjective_def, compositeObjective_def, elasticNetObjective_def,
      compositeObjective_def, l1Regularizer_eq_sum_abs, l1Regularizer_eq_sum_abs]
    have htan := (convexOn_elasticNetSmooth A b hτ₁).add_inner_le_of_hasFDerivAt
      (hasFDerivAt_elasticNetSmooth A b τ₁ xStar) z
    have hinner : ⟪elasticNetGrad A b τ₁ xStar, z - xStar⟫_ℝ =
        ∑ j : Fin n, (elasticNetGrad A b τ₁ xStar) j * (z j - xStar j) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
      ring
    have hl1_gap : τ₂ * ∑ j : Fin n, |xStar j| ≤
        τ₂ * ∑ j : Fin n, |z j| +
          ∑ j : Fin n, (elasticNetGrad A b τ₁ xStar) j * (z j - xStar j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hz_bd : -((elasticNetGrad A b τ₁ xStar) j * z j) ≤ τ₂ * |z j| := by
        have h1 : -((elasticNetGrad A b τ₁ xStar) j * z j) ≤
            |(elasticNetGrad A b τ₁ xStar) j * z j| := neg_le_abs _
        rw [abs_mul] at h1
        have h2 : |(elasticNetGrad A b τ₁ xStar) j| * |z j| ≤ τ₂ * |z j| :=
          mul_le_mul_of_nonneg_right (habs j) (abs_nonneg (z j))
        exact h1.trans h2
      have hx_eq : (elasticNetGrad A b τ₁ xStar) j * xStar j = -(τ₂ * |xStar j|) := by
        rcases lt_trichotomy (xStar j) 0 with hxj | hxj | hxj
        · rw [hneg j hxj, abs_of_neg hxj]
          ring
        · simp [hxj]
        · rw [hpos j hxj, abs_of_pos hxj]
          ring
      linarith [show (elasticNetGrad A b τ₁ xStar) j * (z j - xStar j) =
        (elasticNetGrad A b τ₁ xStar) j * z j - (elasticNetGrad A b τ₁ xStar) j * xStar j by ring]
    linarith

/-! ### 3. Diagonal design matrices and spectral bounds (Section V.A) -/

/-- Diagonal design matrix `diagDesignMatrix d` in `ℝ^(m × m)` whose `i`-th row is `d i • e_i`. -/
def diagDesignMatrix {m : ℕ} (d : Fin m → ℝ) : Fin m → EuclideanSpace ℝ (Fin m) :=
  fun i ↦ EuclideanSpace.single i (d i)

/-- Definitional formula for `diagDesignMatrix`. -/
theorem diagDesignMatrix_def {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    diagDesignMatrix d i = EuclideanSpace.single i (d i) := rfl

/-- Explicit diagonal least-squares formula for `elasticNetSmooth (diagDesignMatrix d) b τ₁`. -/
theorem elasticNetSmooth_diagDesignMatrix {m : ℕ} (d b : Fin m → ℝ) (τ₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    elasticNetSmooth (diagDesignMatrix d) b τ₁ x =
      (1 / 2) * ∑ i : Fin m, (d i * x i - b i) ^ 2 + (τ₁ / 2) * ‖x‖ ^ 2 := by
  rw [elasticNetSmooth_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diagDesignMatrix_def, EuclideanSpace.inner_single_left, conj_trivial]

/-- Coordinate evaluation of `elasticNetGrad (diagDesignMatrix d) b τ₁ x`. -/
theorem elasticNetGrad_diagDesignMatrix_apply {m : ℕ} (d b : Fin m → ℝ) (τ₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (elasticNetGrad (diagDesignMatrix d) b τ₁ x) j =
      d j * (d j * x j - b j) + τ₁ * x j := by
  simp only [elasticNetGrad_def, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, diagDesignMatrix_def]
  have hsum : (∑ i : Fin m, (⟪EuclideanSpace.single i (d i), x⟫_ℝ - b i) •
      EuclideanSpace.single i (d i)) j = d j * (d j * x j - b j) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_eq_same,
        EuclideanSpace.inner_single_left, conj_trivial]
      ring
    · intro i _ hij
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_eq_of_ne 2 hij.symm, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  change (∑ i : Fin m, (⟪EuclideanSpace.single i (d i), x⟫_ℝ - b i) •
      EuclideanSpace.single i (d i)) j + τ₁ * x j = _
  rw [hsum]

/-- Sharp spectral smoothness bound for diagonal least squares: if `0 ≤ τ₁`, `0 ≤ M`, and
`d i ^ 2 ≤ M` for all `i`, then `elasticNetSmooth (diagDesignMatrix d) b τ₁` is `(M + τ₁)`-smooth,
independent of the ambient dimension `m`. -/
theorem hasLipschitzGrad_diagDesignMatrix {m : ℕ} (d b : Fin m → ℝ) {τ₁ M : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hM : 0 ≤ M) (hd : ∀ i : Fin m, d i ^ 2 ≤ M) :
    TauCeti.HasLipschitzGrad (M + τ₁)
      (elasticNetSmooth (diagDesignMatrix d) b τ₁) (elasticNetGrad (diagDesignMatrix d) b τ₁) := by
  refine TauCeti.hasLipschitzGrad_iff.2
    ⟨add_nonneg hM hτ₁, hasFDerivAt_elasticNetSmooth (diagDesignMatrix d) b τ₁, fun x y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hM hτ₁) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
    elasticNetGrad_diagDesignMatrix_apply, elasticNetGrad_diagDesignMatrix_apply]
  have hdiff : (d j * (d j * x j - b j) + τ₁ * x j) - (d j * (d j * y j - b j) + τ₁ * y j) =
      (d j ^ 2 + τ₁) * (x j - y j) := by ring
  rw [hdiff, mul_pow]
  have hsq : (d j ^ 2 + τ₁) ^ 2 ≤ (M + τ₁) ^ 2 := by
    have hnn : 0 ≤ d j ^ 2 + τ₁ := add_nonneg (sq_nonneg _) hτ₁
    nlinarith [hd j]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Spectral strong convexity bound for diagonal least squares: if `μ ≤ d i ^ 2` for all `i`,
then `elasticNetSmooth (diagDesignMatrix d) b τ₁` is `(μ + τ₁)`-strongly convex. -/
theorem strongConvexOn_diagDesignMatrix {m : ℕ} (d b : Fin m → ℝ) (τ₁ : ℝ) {μ : ℝ}
    (hd : ∀ i : Fin m, μ ≤ d i ^ 2) :
    StrongConvexOn Set.univ (μ + τ₁) (elasticNetSmooth (diagDesignMatrix d) b τ₁) := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin m),
      HasGradientAt (elasticNetSmooth (diagDesignMatrix d) b τ₁)
        (elasticNetGrad (diagDesignMatrix d) b τ₁ x) x := fun x ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hasFDerivAt_elasticNetSmooth (diagDesignMatrix d) b τ₁ x)
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun x _ ↦ hgrad x)]
  intro x _ y _
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub,
    Pi.sub_apply, elasticNetGrad_diagDesignMatrix_apply, elasticNetGrad_diagDesignMatrix_apply]
  have hdiff : (d j * (d j * y j - b j) + τ₁ * y j) - (d j * (d j * x j - b j) + τ₁ * x j) =
      (d j ^ 2 + τ₁) * (y j - x j) := by ring
  rw [hdiff]
  have hid : (y j - x j) * ((d j ^ 2 + τ₁) * (y j - x j)) =
      (d j ^ 2 + τ₁) * (y j - x j) ^ 2 := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (hd j) τ₁) (sq_nonneg _)

/-! ### 4. Concrete 2D diagonal benchmark instance with active sparse kink -/

/-- Concrete 2D diagonal design matrix `A = diag(1, 1 / 10)` modeling the synthetic diagonal
least-squares setup. -/
def benchmarkA : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 (1 / 10)

/-- Row `0` of `benchmarkA` is `e₀`. -/
@[simp, grind =]
theorem benchmarkA_zero : benchmarkA 0 = EuclideanSpace.single 0 1 := rfl

/-- Row `1` of `benchmarkA` is `(1 / 10) • e₁`. -/
@[simp, grind =]
theorem benchmarkA_one : benchmarkA 1 = EuclideanSpace.single 1 (1 / 10) := rfl

/-- `benchmarkA` coincides with `diagDesignMatrix ![1, 1 / 10]`. -/
theorem benchmarkA_eq_diagDesignMatrix :
    benchmarkA = diagDesignMatrix ![1, 1 / 10] := by
  ext i j
  fin_cases i <;> simp [diagDesignMatrix_def]

/-- Concrete 2D target vector `b = (1, 1 / 2)` for the synthetic benchmark. -/
def benchmarkB : Fin 2 → ℝ
  | 0 => 1
  | 1 => 1 / 2

/-- Entry `0` of `benchmarkB` is `1`. -/
@[simp, grind =]
theorem benchmarkB_zero : benchmarkB 0 = 1 := rfl

/-- Entry `1` of `benchmarkB` is `1 / 2`. -/
@[simp, grind =]
theorem benchmarkB_one : benchmarkB 1 = 1 / 2 := rfl

/-- Unique global minimizer `x* = (9 / 11, 0)` of the 2D benchmark Elastic-Net problem with
`τ₁ = τ₂ = 1 / 10`. -/
def benchmarkOpt : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (9 / 11)

/-- Definitional formula for `benchmarkOpt`. -/
theorem benchmarkOpt_def :
    benchmarkOpt = EuclideanSpace.single 0 (9 / 11) := rfl

/-- Coordinate `0` of `benchmarkOpt` equals `9 / 11`. -/
@[simp, grind =]
theorem benchmarkOpt_apply_zero : benchmarkOpt 0 = 9 / 11 := by
  rw [benchmarkOpt_def, PiLp.single_eq_same]

/-- Coordinate `1` of `benchmarkOpt` vanishes (`0`), placing `benchmarkOpt` on the $\ell_1$ kink. -/
@[simp, grind =]
theorem benchmarkOpt_apply_one : benchmarkOpt 1 = 0 := by
  rw [benchmarkOpt_def, PiLp.single_eq_of_ne 2 (by decide : (1 : Fin 2) ≠ 0)]

/-- Exact Frobenius Lipschitz smoothness parameter `111 / 100 = 1 ^ 2 + (1 / 10) ^ 2 + 1 / 10`
for `elasticNetSmooth benchmarkA benchmarkB (1 / 10)`. -/
theorem hasLipschitzGrad_benchmarkSmooth :
    TauCeti.HasLipschitzGrad (111 / 100)
      (elasticNetSmooth benchmarkA benchmarkB (1 / 10))
      (elasticNetGrad benchmarkA benchmarkB (1 / 10)) := by
  have h := hasLipschitzGrad_elasticNetSmooth benchmarkA benchmarkB (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hsum : (∑ i : Fin 2, ‖benchmarkA i‖ ^ 2) + 1 / 10 = (111 / 100 : ℝ) := by
    rw [Fin.sum_univ_two, benchmarkA_zero, benchmarkA_one, PiLp.norm_single, PiLp.norm_single]
    norm_num
  rwa [hsum] at h

/-- Sharp spectral Lipschitz smoothness parameter `11 / 10 = 1 ^ 2 + 1 / 10` for
`elasticNetSmooth benchmarkA benchmarkB (1 / 10)`. -/
theorem hasLipschitzGrad_benchmarkSmooth_spectral :
    TauCeti.HasLipschitzGrad (11 / 10)
      (elasticNetSmooth benchmarkA benchmarkB (1 / 10))
      (elasticNetGrad benchmarkA benchmarkB (1 / 10)) := by
  have hd : ∀ i : Fin 2, (![(1 : ℝ), 1 / 10] i) ^ 2 ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num
  have h := hasLipschitzGrad_diagDesignMatrix ![1, 1 / 10] benchmarkB
    (by norm_num : (0 : ℝ) ≤ 1 / 10) zero_le_one hd
  rw [← benchmarkA_eq_diagDesignMatrix] at h
  have hconst : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
  rwa [hconst] at h

/-- `elasticNetSmooth benchmarkA benchmarkB (1 / 10)` is `(1 / 10)`-strongly convex on `Set.univ`.
-/
theorem strongConvexOn_benchmarkSmooth :
    StrongConvexOn Set.univ (1 / 10) (elasticNetSmooth benchmarkA benchmarkB (1 / 10)) :=
  strongConvexOn_elasticNetSmooth benchmarkA benchmarkB (by norm_num : (0 : ℝ) ≤ 1 / 10)

/-- Expanded coordinate expression of the 2D benchmark Elastic-Net objective at `τ₁ = τ₂ = 1 / 10`.
-/
theorem elasticNetObjective_benchmark_eq (x : EuclideanSpace ℝ (Fin 2)) :
    elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10) x =
      ((1 / 2) * (x 0 - 1) ^ 2 + (1 / 20) * x 0 ^ 2 + (1 / 10) * |x 0|) +
        ((1 / 2) * (1 / 10 * x 1 - 1 / 2) ^ 2 + (1 / 20) * x 1 ^ 2 + (1 / 10) * |x 1|) := by
  rw [elasticNetObjective_eq, Fin.sum_univ_two, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, benchmarkA_zero, benchmarkA_one, benchmarkB_zero, benchmarkB_one,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, conj_trivial, conj_trivial]
  ring

/-- Global optimality of `benchmarkOpt = (9 / 11, 0)` for the 2D benchmark Elastic-Net objective
with `τ₁ = τ₂ = 1 / 10`. -/
theorem isMinOn_benchmarkOpt :
    IsMinOn (elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10))
      Set.univ benchmarkOpt := by
  rw [isMinOn_univ_iff]
  intro x
  rw [elasticNetObjective_benchmark_eq benchmarkOpt, elasticNetObjective_benchmark_eq x,
    benchmarkOpt_apply_zero, benchmarkOpt_apply_one]
  have h0 : (1 / 2 : ℝ) * (9 / 11 - 1) ^ 2 + (1 / 20) * (9 / 11) ^ 2 + (1 / 10) * |9 / 11| ≤
      (1 / 2) * (x 0 - 1) ^ 2 + (1 / 20) * x 0 ^ 2 + (1 / 10) * |x 0| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 11)]
    nlinarith [le_abs_self (x 0), sq_nonneg (x 0 - 9 / 11)]
  have h1 : (1 / 2 : ℝ) * (1 / 10 * 0 - 1 / 2) ^ 2 + (1 / 20) * 0 ^ 2 + (1 / 10) * |0| ≤
      (1 / 2) * (1 / 10 * x 1 - 1 / 2) ^ 2 + (1 / 20) * x 1 ^ 2 + (1 / 10) * |x 1| := by
    rw [abs_zero]
    nlinarith [le_abs_self (x 1), abs_nonneg (x 1), sq_nonneg (x 1)]
  linarith

/-- Uniqueness of `benchmarkOpt` as the global minimizer of the 2D benchmark Elastic-Net objective.
-/
theorem eq_benchmarkOpt_of_isMinOn {x : EuclideanSpace ℝ (Fin 2)}
    (hx : IsMinOn (elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10)) Set.univ x) :
    x = benchmarkOpt := by
  obtain ⟨xStar, _, hxStar⟩ := existsUnique_isMinOn_elasticNetObjective benchmarkA benchmarkB
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10)
  exact (hxStar x hx).trans (hxStar benchmarkOpt isMinOn_benchmarkOpt).symm

/-- Exact global minimum value `113 / 440` of the 2D benchmark Elastic-Net objective at
`benchmarkOpt`. -/
theorem benchmarkObjective_opt_val :
    elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10) benchmarkOpt = 113 / 440 := by
  rw [elasticNetObjective_benchmark_eq, benchmarkOpt_apply_zero, benchmarkOpt_apply_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 11), abs_zero]
  norm_num

/-- Genuine non-smoothness at the optimum: the 2D benchmark composite objective is not Fréchet
differentiable at its unique global minimizer `benchmarkOpt = (9 / 11, 0)`. -/
theorem not_differentiableAt_benchmarkObjective_opt :
    ¬ DifferentiableAt ℝ
      (elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10)) benchmarkOpt := by
  intro hdiff
  have hsmooth : DifferentiableAt ℝ (elasticNetSmooth benchmarkA benchmarkB (1 / 10))
      benchmarkOpt :=
    (hasFDerivAt_elasticNetSmooth benchmarkA benchmarkB (1 / 10) benchmarkOpt).differentiableAt
  have hscaled : DifferentiableAt ℝ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 10 : ℝ) * l1Regularizer 2 x) benchmarkOpt := by
    convert hdiff.fun_sub hsmooth using 1
    ext x
    rw [elasticNetObjective_def, compositeObjective_def]
    ring
  have hl1 : DifferentiableAt ℝ (l1Regularizer 2) benchmarkOpt := by
    convert hscaled.const_mul (10 : ℝ) using 1
    ext x
    ring
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ benchmarkOpt + t • e₁
  have hγ : DifferentiableAt ℝ γ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add benchmarkOpt).differentiableAt
  have hl1γ : DifferentiableAt ℝ (l1Regularizer 2) (γ 0) := by
    simpa [γ] using hl1
  have hcomp : DifferentiableAt ℝ (l1Regularizer 2 ∘ γ) 0 := hl1γ.comp (0 : ℝ) hγ
  have hconst : DifferentiableAt ℝ (fun t : ℝ ↦ (l1Regularizer 2 ∘ γ) t - 9 / 11) 0 :=
    hcomp.fun_sub (differentiableAt_const (9 / 11 : ℝ))
  have habs : (fun t : ℝ ↦ (l1Regularizer 2 ∘ γ) t - 9 / 11) = (abs : ℝ → ℝ) := by
    ext t
    rw [Function.comp_apply, l1Regularizer_eq_sum_abs, Fin.sum_univ_two]
    have h0 : (γ t) 0 = 9 / 11 := by
      simp [γ, e₁]
    have h1 : (γ t) 1 = t := by
      simp [γ, e₁]
    rw [h0, h1, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 11)]
    ring
  rw [habs] at hconst
  exact not_differentiableAt_abs_zero hconst

end Papers.arxiv_2510_02965

end
