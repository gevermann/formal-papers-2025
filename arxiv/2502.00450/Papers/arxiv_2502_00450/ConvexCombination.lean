module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Xin Liu, "Confidence
   intervals for intentionally biased estimators", arXiv:2502.00450 (v1),
   https://arxiv.org/abs/2502.00450v1, DOI: https://doi.org/10.1080/07474938.2024.2312288.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00450.Setup
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Confidence Intervals for Intentionally Biased Estimators: Convex Combinations and Simulation DGP

This module formalizes Section 6 (shortest confidence interval $\mathrm{CI}_6$ based on a convex
combination of the unbiased and intentionally biased estimators under bivariate normality),
Appendix A Lemma 8 (closed-form coverage probability $\mathrm{CP}_{w, \rho}(t, z)$ of the weighted
estimator), Section 7 (conditional quantile slope of the simulation data-generating process and
safety-adjusted correlation), and a joint intended-domain inhabitation witness from David M. Kaplan
and Xin Liu, *"Confidence intervals for intentionally biased estimators"* (`arXiv:2502.00450v1`),
proved under standard Lean axioms.

## Main declarations

- `jointMeanVec`, `jointCovMatrix`, `posSemidef_jointCovMatrix`, `jointGaussianLaw`: bivariate
  Gaussian sampling model for $(\hat\theta_1, \hat\theta_2)$ with correlation $\rho \in [-1, 1]$.
- `convexWeightVec`, `convexEst`, `convexVar`, `convexSe`,
  `map_convexEst_jointGaussianLaw`, `hasLaw_convexEst_of_hasLaw_jointGaussianLaw`,
  `hasLaw_fst_of_hasLaw_jointGaussianLaw`, `hasLaw_snd_of_hasLaw_jointGaussianLaw`,
  `mseParam_convexEst_le`, `exists_mseParam_convexEst_gt_of_outside_Icc`: convex combination
  estimator $\hat\theta_{3w} = (1 - w)\hat\theta_1 + w\hat\theta_2$, its exact Gaussian law
  $\mathcal{N}(\theta + w b_2, s_{3w}^2)$, marginal specializations, and MSE dominance on
  $w \in [0, 1]$.
- `convexSeRatio`, `cpWeighted`, `coverageProbFormula_convexEst_equalMse`,
  `measureReal_mem_ciSymmetric_convexEst_equalMse`,
  `coverageProbFormula_convexEst_eq_cpWeighted_arccos`: normalized standard error ratio
  $s_{3w} / s_1$ and weighted equal-MSE coverage probability $\mathrm{CP}_{w, \rho}(t, z)$.
- `calibratedCritValWeighted`, `tildeZWeighted`, `ci6Weighted`,
  `continuousOn_calibratedCritValWeighted`, `exists_isLeast_tildeZWeighted`, `optimalWeight`,
  `ci6`: weighted calibrated critical value $\tilde{z}_{w, 1 - \alpha / 2}$, continuity and
  compactness existence of the length-minimizing weight $w^* \in [0, 1]$, and $\mathrm{CI}_6$.
- `measureReal_mem_ci6Weighted_ge_of_lowerMse`, `measureReal_mem_ci6_ge_of_lowerMse`,
  `volume_real_ci6_le_volume_real_ci5`, `volume_real_ci6_lt_volume_real_ci5_of_eq_se`,
  `counterexample_neg_one_corr_degenerate_convexEst`,
  `counterexample_neg_one_corr_no_min_on_regular_weights`: coverage guarantee $\ge 1 - \alpha$,
  length optimality of $\mathrm{CI}_6$ relative to $\mathrm{CI}_5$ on $\rho \in (-1, 1]$, and
  exact $\rho = -1$ boundary counterexamples.
- `hasLaw_dgpCond`, `dgpCondQuantile`, `dgpCondQuantile_eq`, `hasDerivAt_dgpCondQuantile`,
  `deriv_dgpCondQuantile`, `safeCorr`, `ci6Safe`, `intended_domain_joint_nonvacuity`: Section 7
  simulation DGP conditional $\tau$-quantile slope identity and concrete bivariate Gaussian
  non-vacuity witness.

## Source correspondence

`Kaplan_Liu_2024_CI_AM_arXiv.tex` (`arXiv:2502.00450v1`):
- `\label{sec:lincom}`, `\label{eqn:theta3-hat-dist}`
  (Section 6, lines 942–993, and Appendix A, lines 1356–1365): `jointMeanVec`, `jointCovMatrix`,
  `posSemidef_jointCovMatrix`, `jointGaussianLaw`, `convexWeightVec`, `convexEst`, `convexVar`,
  `convexSe`, `map_convexEst_jointGaussianLaw`, `hasLaw_convexEst_of_hasLaw_jointGaussianLaw`,
  `mseParam_convexEst_le`, `exists_mseParam_convexEst_gt_of_outside_Icc`.
- `\label{eqn:CP-w}`, `\label{res:CP-w-rho}` (Section 6, lines 995–1007, and Appendix A, Lemma 8,
  lines 1348–1395): `convexSeRatio`, `cpWeighted`, `coverageProbFormula_convexEst_equalMse`,
  `measureReal_mem_ciSymmetric_convexEst_equalMse`,
  `measureReal_mem_ciSymmetric_convexEst_equalMse_of_cos_pos`,
  `coverageProbFormula_convexEst_eq_cpWeighted_arccos`,
  `counterexample_neg_one_corr_degenerate_convexEst`.
- `\label{eqn:tilde-z-w}`, `\label{res:CI6}` (Section 6, Theorem 6,
  lines 1008–1041): `calibratedCritValWeighted`, `tildeZWeighted`, `ci6Weighted`,
  `continuousOn_calibratedCritValWeighted`, `exists_isLeast_tildeZWeighted`, `optimalWeight`,
  `ci6`, `measureReal_mem_ci6Weighted_ge_of_lowerMse`, `measureReal_mem_ci6_ge_of_lowerMse`,
  `volume_real_ci6_le_volume_real_ci5`, `volume_real_ci6_lt_volume_real_ci5_of_eq_se`,
  `counterexample_neg_one_corr_no_min_on_regular_weights`.
- `\label{sec:sim}`, `\label{eqn:DGP}` (Section 7, lines 1049–1079): `hasLaw_dgpCond`,
  `dgpCondQuantile`, `dgpCondQuantile_eq`, `hasDerivAt_dgpCondQuantile`, `deriv_dgpCondQuantile`,
  `safeCorr`, `ci6Safe`, `intended_domain_joint_nonvacuity`.

## Formalization Notes

See `README.md#formalization-notes` for the $\rho = -1$ boundary note on Lemma 8 and Theorem 6:
at $\rho = -1$ and
$w_0 = s_1 / (s_1 + s_2) \in [1/2, 1)$, the convex combination estimator $\hat\theta_{3w_0}$ has
zero variance, so the denominator of `\label{eqn:CP-w}` vanishes, `\label{eqn:tilde-z-w}` has no
real solution for $\alpha \in (0, 1)$, and the infimum of $\tilde{z}_{w, 1 - \alpha / 2}$ over
regular weights is unattained at $s_1 = s_2 = 1$
(`counterexample_neg_one_corr_degenerate_convexEst`,
`counterexample_neg_one_corr_no_min_on_regular_weights`). Lemma 8 holds under the sharp condition
`0 < convexSeRatio w ρ t`, and Theorem 6 holds for all $\rho \in (-1, 1]$ with $0 < s_2 \le s_1$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal MatrixOrder InnerProductSpace

namespace Papers.arxiv_2502_00450

/-! ### Part 1: Bivariate Gaussian Sampling Model and Convex Combination Estimator -/

/-- The mean vector $(\theta, \theta + b_2)^\top \in \mathbb{R}^2$ of the joint estimator pair
$(\hat\theta_1, \hat\theta_2)$. -/
def jointMeanVec (θ b₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then θ else θ + b₂)

/-- Defining formula for `jointMeanVec`. -/
theorem jointMeanVec_def (θ b₂ : ℝ) :
    jointMeanVec θ b₂ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then θ else θ + b₂) := by rfl

/-- First coordinate of `jointMeanVec`: $(\theta, \theta + b_2)_0 = \theta$. -/
@[simp, grind =]
theorem jointMeanVec_zero (θ b₂ : ℝ) : jointMeanVec θ b₂ 0 = θ := by simp [jointMeanVec]

/-- Second coordinate of `jointMeanVec`: $(\theta, \theta + b_2)_1 = \theta + b_2$. -/
@[simp, grind =]
theorem jointMeanVec_one (θ b₂ : ℝ) : jointMeanVec θ b₂ 1 = θ + b₂ := by simp [jointMeanVec]

/-- The $2 \times 2$ covariance matrix
$\begin{pmatrix} s_1^2 & \rho s_1 s_2 \\ \rho s_1 s_2 & s_2^2 \end{pmatrix}$ of
$(\hat\theta_1, \hat\theta_2)$ with standard errors $s_1, s_2$ and correlation $\rho$. -/
def jointCovMatrix (s₁ s₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then s₁ ^ 2 else ρ * s₁ * s₂)
    else (if j = 0 then ρ * s₁ * s₂ else s₂ ^ 2))

/-- Defining formula for `jointCovMatrix`. -/
theorem jointCovMatrix_def (s₁ s₂ ρ : ℝ) :
    jointCovMatrix s₁ s₂ ρ =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then s₁ ^ 2 else ρ * s₁ * s₂)
        else (if j = 0 then ρ * s₁ * s₂ else s₂ ^ 2)) := by rfl

/-- The $(0, 0)$ entry of `jointCovMatrix` is $s_1^2$. -/
@[simp, grind =]
theorem jointCovMatrix_zero_zero (s₁ s₂ ρ : ℝ) : jointCovMatrix s₁ s₂ ρ 0 0 = s₁ ^ 2 := by
  simp [jointCovMatrix]

/-- The $(0, 1)$ entry of `jointCovMatrix` is $\rho s_1 s_2$. -/
@[simp, grind =]
theorem jointCovMatrix_zero_one (s₁ s₂ ρ : ℝ) : jointCovMatrix s₁ s₂ ρ 0 1 = ρ * s₁ * s₂ := by
  simp [jointCovMatrix]

/-- The $(1, 0)$ entry of `jointCovMatrix` is $\rho s_1 s_2$. -/
@[simp, grind =]
theorem jointCovMatrix_one_zero (s₁ s₂ ρ : ℝ) : jointCovMatrix s₁ s₂ ρ 1 0 = ρ * s₁ * s₂ := by
  simp [jointCovMatrix]

/-- The $(1, 1)$ entry of `jointCovMatrix` is $s_2^2$. -/
@[simp, grind =]
theorem jointCovMatrix_one_one (s₁ s₂ ρ : ℝ) : jointCovMatrix s₁ s₂ ρ 1 1 = s₂ ^ 2 := by
  simp [jointCovMatrix]

/-- The covariance matrix `jointCovMatrix s₁ s₂ ρ` is symmetric. -/
theorem isSymm_jointCovMatrix (s₁ s₂ ρ : ℝ) : (jointCovMatrix s₁ s₂ ρ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jointCovMatrix]

/-- The real covariance matrix `jointCovMatrix s₁ s₂ ρ` is Hermitian. -/
theorem isHermitian_jointCovMatrix (s₁ s₂ ρ : ℝ) : (jointCovMatrix s₁ s₂ ρ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jointCovMatrix]

/-- For every correlation $\rho \in [-1, 1]$ and real $s_1, s_2$, the covariance matrix
`jointCovMatrix s₁ s₂ ρ` is positive semidefinite. -/
theorem posSemidef_jointCovMatrix {s₁ s₂ ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) :
    (jointCovMatrix s₁ s₂ ρ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_jointCovMatrix s₁ s₂ ρ) fun x ↦ ?_
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hq : star x ⬝ᵥ (jointCovMatrix s₁ s₂ ρ).mulVec x =
      (x 0 * s₁ + ρ * x 1 * s₂) ^ 2 + (1 - ρ ^ 2) * (x 1 * s₂) ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      star_trivial, jointCovMatrix_zero_zero, jointCovMatrix_zero_one, jointCovMatrix_one_zero,
      jointCovMatrix_one_one]
    ring
  rw [hq]; positivity

/-- The bivariate Gaussian distribution of $(\hat\theta_1, \hat\theta_2)$ on
$\mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$ with mean $(\theta, \theta + b_2)$ and
covariance matrix `jointCovMatrix s₁ s₂ ρ`. -/
def jointGaussianLaw (θ b₂ s₁ s₂ ρ : ℝ) : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian (jointMeanVec θ b₂) (jointCovMatrix s₁ s₂ ρ)

/-- Defining formula for `jointGaussianLaw`. -/
theorem jointGaussianLaw_def (θ b₂ s₁ s₂ ρ : ℝ) :
    jointGaussianLaw θ b₂ s₁ s₂ ρ =
      ProbabilityTheory.multivariateGaussian (jointMeanVec θ b₂) (jointCovMatrix s₁ s₂ ρ) := by
  rfl

/-- Every bivariate Gaussian law `jointGaussianLaw θ b₂ s₁ s₂ ρ` is a probability measure. -/
instance instIsProbabilityMeasureJointGaussianLaw (θ b₂ s₁ s₂ ρ : ℝ) :
    IsProbabilityMeasure (jointGaussianLaw θ b₂ s₁ s₂ ρ) := by
  rw [jointGaussianLaw_def]; infer_instance

/-- The weight vector $(1 - w, w)^\top \in \mathbb{R}^2$ for a convex combination with weight
$w$. -/
def convexWeightVec (w : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 - w else w)

/-- Defining formula for `convexWeightVec`. -/
theorem convexWeightVec_def (w : ℝ) :
    convexWeightVec w = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 - w else w) := by rfl

/-- First coordinate of `convexWeightVec`: $(1 - w, w)_0 = 1 - w$. -/
@[simp, grind =]
theorem convexWeightVec_zero (w : ℝ) : convexWeightVec w 0 = 1 - w := by simp [convexWeightVec]

/-- Second coordinate of `convexWeightVec`: $(1 - w, w)_1 = w$. -/
@[simp, grind =]
theorem convexWeightVec_one (w : ℝ) : convexWeightVec w 1 = w := by simp [convexWeightVec]

/-- The convex combination estimator $\hat\theta_{3w} = (1 - w)\hat\theta_1 + w\hat\theta_2$. -/
def convexEst (w θHat₁ θHat₂ : ℝ) : ℝ := (1 - w) * θHat₁ + w * θHat₂

/-- Defining formula for `convexEst`. -/
theorem convexEst_def (w θHat₁ θHat₂ : ℝ) :
    convexEst w θHat₁ θHat₂ = (1 - w) * θHat₁ + w * θHat₂ := by rfl

/-- At weight $w = 0$, the convex combination estimator recovers $\hat\theta_1$. -/
@[simp, grind =]
theorem convexEst_zero (θHat₁ θHat₂ : ℝ) : convexEst 0 θHat₁ θHat₂ = θHat₁ := by simp [convexEst]

/-- At weight $w = 1$, the convex combination estimator recovers $\hat\theta_2$. -/
@[simp, grind =]
theorem convexEst_one (θHat₁ θHat₂ : ℝ) : convexEst 1 θHat₁ θHat₂ = θHat₂ := by simp [convexEst]

/-- The Euclidean inner product against `convexWeightVec w` evaluates `convexEst w`. -/
theorem inner_convexWeightVec_eq (w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪convexWeightVec w, x⟫_ℝ = convexEst w (x 0) (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Pi.star_apply, star_trivial, convexWeightVec_zero, convexWeightVec_one, convexEst_def]
  ring

/-- The variance $s_{3w}^2 = (1 - w)^2 s_1^2 + w^2 s_2^2 + 2 \rho w (1 - w) s_1 s_2$ of the convex
combination estimator $\hat\theta_{3w}$. -/
def convexVar (w ρ s₁ s₂ : ℝ) : ℝ :=
  (1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * s₂ ^ 2 + 2 * ρ * w * (1 - w) * s₁ * s₂

/-- Defining formula for `convexVar`. -/
theorem convexVar_def (w ρ s₁ s₂ : ℝ) :
    convexVar w ρ s₁ s₂ =
      (1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * s₂ ^ 2 + 2 * ρ * w * (1 - w) * s₁ * s₂ := by rfl

/-- At weight $w = 0$, `convexVar 0 ρ s₁ s₂` equals $s_1^2$. -/
@[simp, grind =]
theorem convexVar_zero (ρ s₁ s₂ : ℝ) : convexVar 0 ρ s₁ s₂ = s₁ ^ 2 := by simp [convexVar]

/-- At weight $w = 1$, `convexVar 1 ρ s₁ s₂` equals $s_2^2$. -/
@[simp, grind =]
theorem convexVar_one (ρ s₁ s₂ : ℝ) : convexVar 1 ρ s₁ s₂ = s₂ ^ 2 := by simp [convexVar]

/-- Sum-of-squares decomposition of `convexVar`:
$s_{3w}^2 = ((1 - w) s_1 + \rho w s_2)^2 + (1 - \rho^2) (w s_2)^2$. -/
theorem convexVar_eq_add_sq (w ρ s₁ s₂ : ℝ) :
    convexVar w ρ s₁ s₂ = ((1 - w) * s₁ + ρ * w * s₂) ^ 2 + (1 - ρ ^ 2) * (w * s₂) ^ 2 := by
  rw [convexVar_def]; ring

/-- For $\rho \in [-1, 1]$, `convexVar w ρ s₁ s₂` is nonnegative for all
$w, s_1, s_2 \in \mathbb{R}$. -/
theorem convexVar_nonneg {w ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) :
    0 ≤ convexVar w ρ s₁ s₂ := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [convexVar_eq_add_sq]; positivity

/-- For $|\rho| < 1$ and $s_1 > 0, s_2 > 0$, `convexVar w ρ s₁ s₂` is strictly positive for every
real weight $w \in \mathbb{R}$. -/
theorem convexVar_pos_of_lt_one {w ρ s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hρ : -1 < ρ) (hρ₁ : ρ < 1) :
    0 < convexVar w ρ s₁ s₂ := by
  by_cases hw : w = 0
  · subst hw; rw [convexVar_zero]; positivity
  · rw [convexVar_eq_add_sq]
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
    have h2 : 0 < (w * s₂) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hw hs₂.ne')
    linarith [sq_nonneg ((1 - w) * s₁ + ρ * w * s₂), mul_pos h1 h2]

/-- For $w \in [0, 1]$, $\rho \in (-1, 1]$, and $s_1 > 0, s_2 > 0$, `convexVar w ρ s₁ s₂` is
strictly positive. -/
theorem convexVar_pos {w ρ s₁ s₂ : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) :
    0 < convexVar w ρ s₁ s₂ := by
  rcases lt_or_eq_of_le hρ₁ with hlt | rfl
  · exact convexVar_pos_of_lt_one hs₁ hs₂ hρ hlt
  · rw [convexVar_eq_add_sq]
    have hlin : 0 < (1 - w) * s₁ + 1 * w * s₂ := by
      rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
      · linarith
      · have h1 : 0 ≤ (1 - w) * s₁ := mul_nonneg (by linarith [hw.2]) hs₁.le
        have h2 : 0 < 1 * w * s₂ := by positivity
        linarith
    linarith [sq_pos_of_pos hlin]

/-- The standard error $s_{3w} = \sqrt{s_{3w}^2}$ of the convex combination estimator
$\hat\theta_{3w}$. -/
def convexSe (w ρ s₁ s₂ : ℝ) : ℝ := Real.sqrt (convexVar w ρ s₁ s₂)

/-- Defining formula for `convexSe`. -/
theorem convexSe_def (w ρ s₁ s₂ : ℝ) :
    convexSe w ρ s₁ s₂ = Real.sqrt (convexVar w ρ s₁ s₂) := by rfl

/-- The standard error `convexSe w ρ s₁ s₂` is always nonnegative. -/
theorem convexSe_nonneg (w ρ s₁ s₂ : ℝ) : 0 ≤ convexSe w ρ s₁ s₂ := Real.sqrt_nonneg _

/-- For $\rho \in [-1, 1]$, the square of `convexSe w ρ s₁ s₂` equals `convexVar w ρ s₁ s₂`. -/
theorem convexSe_sq {w ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) :
    (convexSe w ρ s₁ s₂) ^ 2 = convexVar w ρ s₁ s₂ :=
  Real.sq_sqrt (convexVar_nonneg hρ)

/-- At weight $w = 0$ with $s_1 \ge 0$, `convexSe 0 ρ s₁ s₂` equals $s_1$. -/
@[simp, grind =]
theorem convexSe_zero {ρ s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) : convexSe 0 ρ s₁ s₂ = s₁ := by
  rw [convexSe_def, convexVar_zero, Real.sqrt_sq hs₁]

/-- At weight $w = 1$ with $s_2 \ge 0$, `convexSe 1 ρ s₁ s₂` equals $s_2$. -/
@[simp, grind =]
theorem convexSe_one {ρ s₁ s₂ : ℝ} (hs₂ : 0 ≤ s₂) : convexSe 1 ρ s₁ s₂ = s₂ := by
  rw [convexSe_def, convexVar_one, Real.sqrt_sq hs₂]

/-- For $w \in [0, 1]$, $\rho \in (-1, 1]$, and $s_1 > 0, s_2 > 0$, `convexSe w ρ s₁ s₂` is
strictly positive. -/
theorem convexSe_pos {w ρ s₁ s₂ : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) :
    0 < convexSe w ρ s₁ s₂ :=
  Real.sqrt_pos.mpr (convexVar_pos hw hs₁ hs₂ hρ hρ₁)

/-- Directional mean of `jointMeanVec θ b₂` along `convexWeightVec w`:
$\langle (1 - w, w), (\theta, \theta + b_2) \rangle = \theta + w b_2$. -/
theorem inner_jointMeanVec (w θ b₂ : ℝ) :
    ⟪convexWeightVec w, jointMeanVec θ b₂⟫_ℝ = θ + w * b₂ := by
  rw [inner_convexWeightVec_eq, jointMeanVec_zero, jointMeanVec_one, convexEst_def]; ring

/-- Quadratic form of `jointCovMatrix s₁ s₂ ρ` evaluated at `convexWeightVec w`:
$\langle (1 - w, w), \Sigma (1 - w, w) \rangle = s_{3w}^2$. -/
theorem inner_jointCovMatrix (w s₁ s₂ ρ : ℝ) :
    ⟪convexWeightVec w, (jointCovMatrix s₁ s₂ ρ).toEuclideanLin (convexWeightVec w)⟫_ℝ =
      convexVar w ρ s₁ s₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, star_trivial,
    convexWeightVec_zero, convexWeightVec_one, jointCovMatrix_zero_zero, jointCovMatrix_zero_one,
    jointCovMatrix_one_zero, jointCovMatrix_one_one, convexVar_def]
  ring

/-- Under the bivariate Gaussian distribution `jointGaussianLaw θ b₂ s₁ s₂ ρ` with
$\rho \in [-1, 1]$, the pushforward law of the convex combination
$x \mapsto (1 - w) x_0 + w x_1$ is $\mathcal{N}(\theta + w b_2, s_{3w}^2)$. -/
theorem map_convexEst_jointGaussianLaw {θ b₂ s₁ s₂ ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (-1) 1) (w : ℝ) :
    (jointGaussianLaw θ b₂ s₁ s₂ ρ).map (fun x ↦ convexEst w (x 0) (x 1)) =
      gaussianLaw (θ + w * b₂) (convexSe w ρ s₁ s₂) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ convexEst w (x 0) (x 1)) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪convexWeightVec w, x⟫_ℝ) := by
    ext x; exact (inner_convexWeightVec_eq w x).symm
  rw [hfun, jointGaussianLaw_def,
    TauCeti.Probability.map_inner_multivariateGaussian (jointMeanVec θ b₂) (convexWeightVec w)
      (posSemidef_jointCovMatrix hρ),
    inner_jointMeanVec, inner_jointCovMatrix, gaussianLaw_def]
  congr 1; ext
  rw [Real.coe_toNNReal _ (convexVar_nonneg hρ)]
  exact (convexSe_sq hρ).symm

/-- If $X = (\hat\theta_1, \hat\theta_2)$ has law `jointGaussianLaw θ b₂ s₁ s₂ ρ` under $P$ with
$\rho \in [-1, 1]$, then the convex combination $\hat\theta_{3w} = (1 - w)\hat\theta_1 +
w\hat\theta_2$ has law `gaussianLaw (θ + w * b₂) (convexSe w ρ s₁ s₂)`. -/
theorem hasLaw_convexEst_of_hasLaw_jointGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ b₂ s₁ s₂ ρ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hρ : ρ ∈ Set.Icc (-1) 1) (w : ℝ) :
    ProbabilityTheory.HasLaw (fun ω ↦ convexEst w (X ω 0) (X ω 1))
      (gaussianLaw (θ + w * b₂) (convexSe w ρ s₁ s₂)) P := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ convexEst w (x 0) (x 1)) := by
    simp_rw [← inner_convexWeightVec_eq]
    fun_prop
  have hY : ProbabilityTheory.HasLaw (fun x : EuclideanSpace ℝ (Fin 2) ↦ convexEst w (x 0) (x 1))
      (gaussianLaw (θ + w * b₂) (convexSe w ρ s₁ s₂)) (jointGaussianLaw θ b₂ s₁ s₂ ρ) :=
    ⟨hmeas.aemeasurable, map_convexEst_jointGaussianLaw hρ w⟩
  exact hY.fun_comp hX

/-- Marginal law of the first coordinate $\hat\theta_1$: if $X$ has law
`jointGaussianLaw θ b₂ s₁ s₂ ρ` with $\rho \in [-1, 1]$ and $s_1 \ge 0$, then
$X_0 \sim \mathcal{N}(\theta, s_1^2)$. -/
theorem hasLaw_fst_of_hasLaw_jointGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ b₂ s₁ s₂ ρ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hρ : ρ ∈ Set.Icc (-1) 1) (hs₁ : 0 ≤ s₁) :
    ProbabilityTheory.HasLaw (fun ω ↦ X ω 0) (gaussianLaw θ s₁) P := by
  simpa [convexSe_zero hs₁] using hasLaw_convexEst_of_hasLaw_jointGaussianLaw hX hρ 0

/-- Marginal law of the second coordinate $\hat\theta_2$: if $X$ has law
`jointGaussianLaw θ b₂ s₁ s₂ ρ` with $\rho \in [-1, 1]$ and $s_2 \ge 0$, then
$X_1 \sim \mathcal{N}(\theta + b_2, s_2^2)$. -/
theorem hasLaw_snd_of_hasLaw_jointGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ b₂ s₁ s₂ ρ : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hρ : ρ ∈ Set.Icc (-1) 1) (hs₂ : 0 ≤ s₂) :
    ProbabilityTheory.HasLaw (fun ω ↦ X ω 1) (gaussianLaw (θ + b₂) s₂) P := by
  simpa [convexSe_one hs₂] using hasLaw_convexEst_of_hasLaw_jointGaussianLaw hX hρ 1

/-- For any convex weight $w \in [0, 1]$, correlation $\rho \le 1$, nonnegative standard errors
$s_1, s_2 \ge 0$, and lower-MSE condition $b_2^2 + s_2^2 \le s_1^2$, the parametric MSE of the
convex combination estimator $\hat\theta_{3w}$ never exceeds $s_1^2$. -/
theorem mseParam_convexEst_le {w ρ s₁ b₂ s₂ : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hρ : ρ ≤ 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) :
    mseParam (w * b₂) (convexSe w ρ s₁ s₂) ≤ s₁ ^ 2 := by
  rw [mseParam_def, convexSe_def]
  have hs₂_le : s₂ ≤ s₁ := by nlinarith [sq_nonneg b₂]
  have hw0 : 0 ≤ w := hw.1
  have h1w : 0 ≤ 1 - w := by linarith [hw.2]
  by_cases hvar : 0 ≤ convexVar w ρ s₁ s₂
  · rw [Real.sq_sqrt hvar, convexVar_def]
    have hcross : 2 * ρ * w * (1 - w) * s₁ * s₂ ≤ 2 * w * (1 - w) * s₁ ^ 2 := by
      have hprod : 0 ≤ 2 * w * (1 - w) * s₁ := by positivity
      calc
        2 * ρ * w * (1 - w) * s₁ * s₂ = (2 * w * (1 - w) * s₁) * (ρ * s₂) := by ring
        _ ≤ (2 * w * (1 - w) * s₁) * (1 * s₁) := by
          refine mul_le_mul_of_nonneg_left ?_ hprod
          nlinarith
        _ = 2 * w * (1 - w) * s₁ ^ 2 := by ring
    have hquad : w ^ 2 * (b₂ ^ 2 + s₂ ^ 2) ≤ w ^ 2 * s₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hmse (sq_nonneg w)
    calc
      (w * b₂) ^ 2 + ((1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * s₂ ^ 2 + 2 * ρ * w * (1 - w) * s₁ * s₂) =
          (1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * (b₂ ^ 2 + s₂ ^ 2) +
            2 * ρ * w * (1 - w) * s₁ * s₂ := by ring
      _ ≤ (1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * s₁ ^ 2 + 2 * w * (1 - w) * s₁ ^ 2 := by linarith
      _ = ((1 - w) + w) ^ 2 * s₁ ^ 2 := by ring
      _ = s₁ ^ 2 := by ring
  · push Not at hvar
    rw [Real.sqrt_eq_zero_of_nonpos hvar.le]
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have hb_sq : b₂ ^ 2 ≤ s₁ ^ 2 := by linarith [sq_nonneg s₂]
    nlinarith [sq_nonneg b₂]

/-- Whenever the weight $w$ lies outside $[0, 1]$ ($w > 1$ or $w < 0$), there exist valid
parameters $(s_1, b_2, s_2, \rho)$ satisfying $0 < s_2 \le s_1$, $b_2^2 + s_2^2 \le s_1^2$, and
$\rho \in [-1, 1]$ for which the MSE of $\hat\theta_{3w}$ strictly exceeds $s_1^2$. -/
theorem exists_mseParam_convexEst_gt_of_outside_Icc {w : ℝ} (hw : w < 0 ∨ 1 < w) :
    ∃ (s₁ b₂ s₂ ρ : ℝ), 0 < s₂ ∧ s₂ ≤ s₁ ∧ b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2 ∧
      ρ ∈ Set.Icc (-1) 1 ∧ s₁ ^ 2 < mseParam (w * b₂) (convexSe w ρ s₁ s₂) := by
  refine ⟨1, 0, 1, 0, one_pos, le_refl 1, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [mseParam_def, convexSe_sq ⟨by norm_num, by norm_num⟩, convexVar_def]
  rcases hw with hlt | hgt
  · nlinarith [sq_pos_of_neg hlt]
  · have h1 : 0 < w - 1 := by linarith
    nlinarith [sq_pos_of_pos h1]

/-! ### Part 2: Weighted Coverage Probability and Equal-MSE Reduction -/

/-- The normalized standard error ratio
$s_{3w} / s_1 = \sqrt{(1 - w)^2 + w^2 \cos^2 t + 2 \rho w (1 - w) \cos t}$. -/
def convexSeRatio (w ρ t : ℝ) : ℝ :=
  Real.sqrt ((1 - w) ^ 2 + w ^ 2 * (Real.cos t) ^ 2 + 2 * ρ * w * (1 - w) * Real.cos t)

/-- Defining formula for `convexSeRatio`. -/
theorem convexSeRatio_def (w ρ t : ℝ) :
    convexSeRatio w ρ t =
      Real.sqrt
        ((1 - w) ^ 2 + w ^ 2 * (Real.cos t) ^ 2 + 2 * ρ * w * (1 - w) * Real.cos t) := by rfl

/-- Identification of `convexSeRatio w ρ t` with `convexSe w ρ 1 (Real.cos t)`. -/
theorem convexSeRatio_eq_convexSe (w ρ t : ℝ) :
    convexSeRatio w ρ t = convexSe w ρ 1 (Real.cos t) := by
  rw [convexSeRatio_def, convexSe_def, convexVar_def]; congr 1; ring

/-- Evenness of `convexSeRatio` in the angle parameter $t$. -/
@[simp, grind =]
theorem convexSeRatio_neg (w ρ t : ℝ) : convexSeRatio w ρ (-t) = convexSeRatio w ρ t := by
  rw [convexSeRatio_def, convexSeRatio_def, Real.cos_neg]

/-- At weight $w = 0$, the standard error ratio `convexSeRatio 0 ρ t` equals $1$. -/
@[simp, grind =]
theorem convexSeRatio_zero (ρ t : ℝ) : convexSeRatio 0 ρ t = 1 := by
  rw [convexSeRatio_eq_convexSe, convexSe_zero zero_le_one]

/-- At weight $w = 1$ with $\cos t \ge 0$, `convexSeRatio 1 ρ t` equals $\cos t$. -/
theorem convexSeRatio_one_of_cos_nonneg {ρ t : ℝ} (ht : 0 ≤ Real.cos t) :
    convexSeRatio 1 ρ t = Real.cos t := by
  rw [convexSeRatio_eq_convexSe, convexSe_one ht]

/-- Under $s_2 = s_1 \cos t$ ($s_1 \ge 0$), $s_{3w} = s_1 \mathrm{convexSeRatio}(w, \rho, t)$. -/
theorem convexSe_equalMse {w ρ s₁ t : ℝ} (hs₁ : 0 ≤ s₁) :
    convexSe w ρ s₁ (equalMseSe s₁ t) = s₁ * convexSeRatio w ρ t := by
  rw [convexSe_def, equalMseSe_def, convexVar_def, convexSeRatio_def,
    show (1 - w) ^ 2 * s₁ ^ 2 + w ^ 2 * (s₁ * Real.cos t) ^ 2 +
      2 * ρ * w * (1 - w) * s₁ * (s₁ * Real.cos t) =
      s₁ ^ 2 * ((1 - w) ^ 2 + w ^ 2 * (Real.cos t) ^ 2 +
        2 * ρ * w * (1 - w) * Real.cos t) by ring,
    Real.sqrt_mul (sq_nonneg s₁), Real.sqrt_sq hs₁]

/-- For $w \in [0, 1]$, $\rho \in (-1, 1]$, and $\cos t > 0$, `convexSeRatio w ρ t` is strictly
positive. -/
theorem convexSeRatio_pos {w ρ t : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (ht : 0 < Real.cos t) :
    0 < convexSeRatio w ρ t := by
  rw [convexSeRatio_eq_convexSe]; exact convexSe_pos hw one_pos ht hρ hρ₁

/-- For $|\rho| < 1$ and $\cos t > 0$, `convexSeRatio w ρ t` is strictly positive for all
$w \in \mathbb{R}$. -/
theorem convexSeRatio_pos_of_lt_one {w ρ t : ℝ}
    (hρ : -1 < ρ) (hρ₁ : ρ < 1) (ht : 0 < Real.cos t) :
    0 < convexSeRatio w ρ t := by
  rw [convexSeRatio_eq_convexSe, convexSe_def]
  exact Real.sqrt_pos.mpr (convexVar_pos_of_lt_one one_pos ht hρ hρ₁)

/-- The weighted equal-MSE coverage probability function
$\mathrm{CP}_{w, \rho}(t, z) = \Phi((z - w \sin t) / r) - \Phi((-z - w \sin t) / r)$, where
$r = \mathrm{convexSeRatio}(w, \rho, t)$. -/
def cpWeighted (w ρ t z : ℝ) : ℝ :=
  stdNormalCdf ((z - w * Real.sin t) / convexSeRatio w ρ t) -
    stdNormalCdf ((-z - w * Real.sin t) / convexSeRatio w ρ t)

/-- Defining formula for `cpWeighted`. -/
theorem cpWeighted_def (w ρ t z : ℝ) :
    cpWeighted w ρ t z =
      stdNormalCdf ((z - w * Real.sin t) / convexSeRatio w ρ t) -
        stdNormalCdf ((-z - w * Real.sin t) / convexSeRatio w ρ t) := by rfl

/-- Evenness of $\mathrm{CP}_{w, \rho}(t, z)$ in the angle parameter $t$. -/
@[simp, grind =]
theorem cpWeighted_neg (w ρ t z : ℝ) : cpWeighted w ρ (-t) z = cpWeighted w ρ t z := by
  rw [cpWeighted_def, cpWeighted_def, Real.sin_neg, convexSeRatio_neg,
    show (z - w * -Real.sin t) / convexSeRatio w ρ t =
      z / convexSeRatio w ρ t - -(w * Real.sin t / convexSeRatio w ρ t) by ring,
    show (-z - w * -Real.sin t) / convexSeRatio w ρ t =
      -(z / convexSeRatio w ρ t) - -(w * Real.sin t / convexSeRatio w ρ t) by ring,
    show (z - w * Real.sin t) / convexSeRatio w ρ t =
      z / convexSeRatio w ρ t - (w * Real.sin t / convexSeRatio w ρ t) by ring,
    show (-z - w * Real.sin t) / convexSeRatio w ρ t =
      -(z / convexSeRatio w ρ t) - (w * Real.sin t / convexSeRatio w ρ t) by ring,
    stdNormalCdf_sub_neg_even (w * Real.sin t / convexSeRatio w ρ t) (z / convexSeRatio w ρ t)]

/-- At weight $w = 0$, $\mathrm{CP}_{0, \rho}(t, z) = 2\Phi(z) - 1$. -/
theorem cpWeighted_zero_weight (ρ t z : ℝ) : cpWeighted 0 ρ t z = 2 * stdNormalCdf z - 1 := by
  rw [cpWeighted_def, convexSeRatio_zero, zero_mul, sub_zero, sub_zero, div_one, div_one,
    stdNormalCdf_neg]
  ring

/-- At weight $w = 1$ with $\cos t > 0$, $\mathrm{CP}_{1, \rho}(t, z) = \mathrm{CP}(t, z)$. -/
theorem cpWeighted_one_weight {ρ t z : ℝ} (ht : 0 < Real.cos t) :
    cpWeighted 1 ρ t z = cp t z := by
  rw [cpWeighted_def, convexSeRatio_one_of_cos_nonneg ht.le, one_mul, cp_eq_div]

/-- At critical value $z = 0$, $\mathrm{CP}_{w, \rho}(t, 0) = 0$. -/
@[simp, grind =]
theorem cpWeighted_zero_crit (w ρ t : ℝ) : cpWeighted w ρ t 0 = 0 := by simp [cpWeighted]

/-- At zero angle ($t = 0$), $\mathrm{CP}_{w, \rho}(0, z) = 2\Phi(z / r) - 1$. -/
theorem cpWeighted_zero_angle (w ρ z : ℝ) :
    cpWeighted w ρ 0 z = 2 * stdNormalCdf (z / convexSeRatio w ρ 0) - 1 := by
  rw [cpWeighted_def, Real.sin_zero, mul_zero, sub_zero, sub_zero, neg_div, stdNormalCdf_neg]; ring

/-- Analytic reduction for the coverage probability of $\hat\theta_{3w} \pm s_1 z$ under the
equal-MSE parameterization $(b_2, s_2) = (s_1 \sin t, s_1 \cos t)$ with $s_1 > 0$. -/
theorem coverageProbFormula_convexEst_equalMse {w ρ s₁ t z : ℝ}
    (hs₁ : 0 < s₁) (hse : 0 < convexSeRatio w ρ t) :
    coverageProbFormula s₁ (w * equalMseBias s₁ t) (convexSe w ρ s₁ (equalMseSe s₁ t)) z =
      cpWeighted w ρ t z := by
  rw [coverageProbFormula_def, equalMseBias_def, convexSe_equalMse hs₁.le, cpWeighted_def,
    show (z * s₁ - w * (s₁ * Real.sin t)) / (s₁ * convexSeRatio w ρ t) =
      (z - w * Real.sin t) / convexSeRatio w ρ t by field_simp [hs₁.ne', hse.ne'],
    show (-z * s₁ - w * (s₁ * Real.sin t)) / (s₁ * convexSeRatio w ρ t) =
      (-z - w * Real.sin t) / convexSeRatio w ρ t by field_simp [hs₁.ne', hse.ne']]

/-- Measure-theoretic coverage probability of $\hat\theta_{3w} \pm s_1 z$ under bivariate Gaussian
sampling with equal-MSE parameters $(b_2, s_2) = (s_1 \sin t, s_1 \cos t)$. -/
theorem measureReal_mem_ciSymmetric_convexEst_equalMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ w ρ s₁ t z : ℝ}
    (hX : ProbabilityTheory.HasLaw X
      (jointGaussianLaw θ (equalMseBias s₁ t) s₁ (equalMseSe s₁ t) ρ) P)
    (hρ : ρ ∈ Set.Icc (-1) 1) (hs₁ : 0 < s₁) (hz : 0 ≤ z) (hse : 0 < convexSeRatio w ρ t) :
    P.real {ω | θ ∈ ciSymmetric (convexEst w (X ω 0) (X ω 1)) s₁ z} = cpWeighted w ρ t z := by
  have hlaw := hasLaw_convexEst_of_hasLaw_jointGaussianLaw hX hρ w
  have hse_pos : 0 < convexSe w ρ s₁ (equalMseSe s₁ t) := by
    rw [convexSe_equalMse hs₁.le]; exact mul_pos hs₁ hse
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hlaw hs₁.le hse_pos hz,
    coverageProbFormula_convexEst_equalMse hs₁ hse]

/-- Measure-theoretic coverage probability of $\hat\theta_{3w} \pm s_1 z$ under bivariate Gaussian
sampling with equal-MSE parameters for $w \in [0, 1]$, $\rho \in (-1, 1]$, and $\cos t > 0$. -/
theorem measureReal_mem_ciSymmetric_convexEst_equalMse_of_cos_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ w ρ s₁ t z : ℝ}
    (hX : ProbabilityTheory.HasLaw X
      (jointGaussianLaw θ (equalMseBias s₁ t) s₁ (equalMseSe s₁ t) ρ) P)
    (hw : w ∈ Set.Icc 0 1) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1)
    (hs₁ : 0 < s₁) (ht : 0 < Real.cos t) (hz : 0 ≤ z) :
    P.real {ω | θ ∈ ciSymmetric (convexEst w (X ω 0) (X ω 1)) s₁ z} = cpWeighted w ρ t z :=
  measureReal_mem_ciSymmetric_convexEst_equalMse hX ⟨hρ.le, hρ₁⟩ hs₁ hz
    (convexSeRatio_pos hw hρ hρ₁ ht)

/-- For any $(b_2, s_2)$ satisfying $b_2^2 + s_2^2 = s_1^2$ with $s_1 > 0, s_2 > 0$, and
$s_{3w} > 0$, the coverage probability formula for $\hat\theta_{3w} \pm s_1 z$ equals
$\mathrm{CP}_{w, \rho}(\arccos(s_2 / s_1), z)$. -/
theorem coverageProbFormula_convexEst_eq_cpWeighted_arccos {w ρ s₁ b₂ s₂ z : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2)
    (hse : 0 < convexSe w ρ s₁ s₂) :
    coverageProbFormula s₁ (w * b₂) (convexSe w ρ s₁ s₂) z =
      cpWeighted w ρ (Real.arccos (s₂ / s₁)) z := by
  set t : ℝ := Real.arccos (s₂ / s₁)
  have hs₂_le : s₂ ≤ s₁ := by nlinarith [sq_nonneg b₂]
  have hcos : Real.cos t = s₂ / s₁ :=
    Real.cos_arccos (by linarith [div_pos hs₂ hs₁]) ((div_le_iff₀ hs₁).mpr (by linarith))
  have hse_eq : equalMseSe s₁ t = s₂ := by rw [equalMseSe_def, hcos, mul_div_cancel₀ _ hs₁.ne']
  have hratio_pos : 0 < convexSeRatio w ρ t := by
    have h1 : s₁ * convexSeRatio w ρ t = convexSe w ρ s₁ s₂ := by
      rw [← convexSe_equalMse hs₁.le, hse_eq]
    nlinarith
  have hbias_sq : (equalMseBias s₁ t) ^ 2 = b₂ ^ 2 := by
    have h1 := mseParam_equalMse s₁ t; rw [mseParam_def, hse_eq] at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbias_sq.symm with rfl | rfl
  · rw [← hse_eq, coverageProbFormula_convexEst_equalMse hs₁ hratio_pos]
  · rw [show w * -equalMseBias s₁ t = -(w * equalMseBias s₁ t) by ring,
      coverageProbFormula_neg_bias, ← hse_eq,
      coverageProbFormula_convexEst_equalMse hs₁ hratio_pos]

/-! ### Part 3: Weighted Calibrated Critical Value, Optimal Weight, and CI₆ -/

/-- Derivative of $z \mapsto \mathrm{CP}_{w, \rho}(t, z)$ with respect to the critical value $z$. -/
theorem hasDerivAt_cpWeighted_z (w ρ t z : ℝ) :
    HasDerivAt (cpWeighted w ρ t)
      ((convexSeRatio w ρ t)⁻¹ *
        (stdNormalPdf ((z - w * Real.sin t) / convexSeRatio w ρ t) +
          stdNormalPdf ((-z - w * Real.sin t) / convexSeRatio w ρ t))) z := by
  let r : ℝ := convexSeRatio w ρ t
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - w * Real.sin t) / r) r⁻¹ z := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id z).sub_const (w * Real.sin t)).div_const r
  have h2 : HasDerivAt (fun u : ℝ ↦ (-u - w * Real.sin t) / r) (-r⁻¹) z := by
    have hneg : HasDerivAt (fun u : ℝ ↦ -u - w * Real.sin t) (-1) z :=
      (hasDerivAt_neg z).sub_const (w * Real.sin t)
    simpa [div_eq_mul_inv] using hneg.div_const r
  have hd1 := (hasDerivAt_stdNormalCdf ((z - w * Real.sin t) / r)).comp z h1
  have hd2 := (hasDerivAt_stdNormalCdf ((-z - w * Real.sin t) / r)).comp z h2
  exact (hd1.sub hd2).congr_deriv (by ring)

/-- Whenever `convexSeRatio w ρ t > 0`, $z \mapsto \mathrm{CP}_{w, \rho}(t, z)$ is strictly
increasing on $\mathbb{R}$. -/
theorem strictMono_cpWeighted_z {w ρ t : ℝ} (hse : 0 < convexSeRatio w ρ t) :
    StrictMono (cpWeighted w ρ t) := by
  refine strictMono_of_hasDerivAt_pos (fun z ↦ hasDerivAt_cpWeighted_z w ρ t z) fun z ↦ ?_
  have hpos1 := stdNormalPdf_pos ((z - w * Real.sin t) / convexSeRatio w ρ t)
  have hpos2 := stdNormalPdf_pos ((-z - w * Real.sin t) / convexSeRatio w ρ t)
  positivity

/-- Continuity of $z \mapsto \mathrm{CP}_{w, \rho}(t, z)$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_cpWeighted_z (w ρ t : ℝ) : Continuous (cpWeighted w ρ t) :=
  Differentiable.continuous fun z ↦ (hasDerivAt_cpWeighted_z w ρ t z).differentiableAt

/-- As $z \to +\infty$ with `convexSeRatio w ρ t > 0`, $\mathrm{CP}_{w, \rho}(t, z) \to 1$. -/
theorem tendsto_cpWeighted_atTop {w ρ t : ℝ} (hse : 0 < convexSeRatio w ρ t) :
    Tendsto (cpWeighted w ρ t) atTop (𝓝 1) := by
  have hinv : 0 < (convexSeRatio w ρ t)⁻¹ := inv_pos.mpr hse
  have hlin1 : Tendsto (fun z : ℝ ↦ (z - w * Real.sin t) / convexSeRatio w ρ t) atTop atTop := by
    have h := Tendsto.atTop_add (Tendsto.atTop_mul_const hinv tendsto_id)
      (tendsto_const_nhds (x := -(w * Real.sin t / convexSeRatio w ρ t)))
    exact h.congr fun z ↦ by dsimp only [id]; ring
  have hpos2 : Tendsto (fun z : ℝ ↦ (z + w * Real.sin t) / convexSeRatio w ρ t) atTop atTop := by
    have h := Tendsto.atTop_add (Tendsto.atTop_mul_const hinv tendsto_id)
      (tendsto_const_nhds (x := w * Real.sin t / convexSeRatio w ρ t))
    exact h.congr fun z ↦ by dsimp only [id]; ring
  have hlin2 : Tendsto (fun z : ℝ ↦ (-z - w * Real.sin t) / convexSeRatio w ρ t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hpos2).congr fun z ↦ by dsimp only [Function.comp_apply]; ring
  have hlim := (tendsto_stdNormalCdf_atTop.comp hlin1).sub (tendsto_stdNormalCdf_atBot.comp hlin2)
  rwa [sub_zero] at hlim

/-- Whenever `convexSeRatio w ρ t > 0` and $c \in (0, 1)$, there exists a unique positive critical
value $z > 0$ solving $\mathrm{CP}_{w, \rho}(t, z) = c$. -/
theorem existsUnique_cpWeighted_eq {w ρ t c : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, 0 < z ∧ cpWeighted w ρ t z = c := by
  have hlim := (tendsto_cpWeighted_atTop hse).eventually (eventually_gt_nhds hc.2)
  rw [eventually_atTop] at hlim
  obtain ⟨M₀, hM₀⟩ := hlim
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hcpM : c < cpWeighted w ρ t M := hM₀ M (le_max_left M₀ 1)
  have hmem : c ∈ Set.Icc (cpWeighted w ρ t 0) (cpWeighted w ρ t M) := by
    rw [cpWeighted_zero_crit]; exact ⟨hc.1.le, hcpM.le⟩
  obtain ⟨z, hz_mem, hcpz⟩ :=
    intermediate_value_Icc hM_pos.le (continuous_cpWeighted_z w ρ t).continuousOn hmem
  have hz_pos : 0 < z := by
    rcases eq_or_lt_of_le hz_mem.1 with rfl | hpos
    · rw [cpWeighted_zero_crit] at hcpz; exact False.elim (hc.1.ne hcpz)
    · exact hpos
  exact ⟨z, ⟨hz_pos, hcpz⟩,
    fun y ⟨_, hcpy⟩ ↦ (strictMono_cpWeighted_z hse).injective (hcpy.trans hcpz.symm)⟩

/-- The weighted bias-bound calibrated critical value solving $\mathrm{CP}_{w, \rho}(t, z) = c$ for
`convexSeRatio w ρ t > 0` and $c \in (0, 1)$, totalized to $0$ outside that domain. -/
def calibratedCritValWeighted (w ρ t c : ℝ) : ℝ :=
  if h : 0 < convexSeRatio w ρ t ∧ c ∈ Set.Ioo 0 1 then
    Classical.choose (existsUnique_cpWeighted_eq h.1 h.2).exists
  else 0

/-- Defining formula for `calibratedCritValWeighted`. -/
theorem calibratedCritValWeighted_def (w ρ t c : ℝ) :
    calibratedCritValWeighted w ρ t c =
      if h : 0 < convexSeRatio w ρ t ∧ c ∈ Set.Ioo 0 1 then
        Classical.choose (existsUnique_cpWeighted_eq h.1 h.2).exists
      else 0 := by rfl

/-- For `convexSeRatio w ρ t > 0` and $c \in (0, 1)$, `calibratedCritValWeighted w ρ t c > 0`. -/
theorem calibratedCritValWeighted_pos {w ρ t c : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    0 < calibratedCritValWeighted w ρ t c := by
  simp only [calibratedCritValWeighted, hse, hc, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_cpWeighted_eq hse hc).exists).1

/-- Whenever `convexSeRatio w ρ t > 0` and $c \in (0, 1)$, `calibratedCritValWeighted w ρ t c`
solves $\mathrm{CP}_{w, \rho}(t, \mathrm{calibratedCritValWeighted}(w, \rho, t, c)) = c$. -/
@[simp, grind =]
theorem cpWeighted_calibratedCritValWeighted {w ρ t c : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    cpWeighted w ρ t (calibratedCritValWeighted w ρ t c) = c := by
  simp only [calibratedCritValWeighted, hse, hc, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_cpWeighted_eq hse hc).exists).2

/-- Uniqueness characterization of `calibratedCritValWeighted w ρ t c`. -/
theorem calibratedCritValWeighted_eq_iff {w ρ t c z : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    calibratedCritValWeighted w ρ t c = z ↔ cpWeighted w ρ t z = c :=
  ⟨by rintro rfl; exact cpWeighted_calibratedCritValWeighted hse hc,
    fun hz ↦ (strictMono_cpWeighted_z hse).injective
      ((cpWeighted_calibratedCritValWeighted hse hc).trans hz.symm)⟩

/-- Strict upper comparison for `calibratedCritValWeighted`. -/
theorem calibratedCritValWeighted_lt_iff {w ρ t c z : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    calibratedCritValWeighted w ρ t c < z ↔ c < cpWeighted w ρ t z := by
  rw [← (strictMono_cpWeighted_z hse).lt_iff_lt, cpWeighted_calibratedCritValWeighted hse hc]

/-- Weak lower comparison for `calibratedCritValWeighted`. -/
theorem le_calibratedCritValWeighted_iff {w ρ t c z : ℝ}
    (hse : 0 < convexSeRatio w ρ t) (hc : c ∈ Set.Ioo 0 1) :
    z ≤ calibratedCritValWeighted w ρ t c ↔ cpWeighted w ρ t z ≤ c := by
  rw [← (strictMono_cpWeighted_z hse).le_iff_le, cpWeighted_calibratedCritValWeighted hse hc]

/-- At weight $w = 0$ and confidence level $1 - \alpha$ with $\alpha \in (0, 1)$,
`calibratedCritValWeighted 0 ρ t (1 - α)` equals $z_{1 - \alpha / 2}$. -/
@[simp, grind =]
theorem calibratedCritValWeighted_zero_weight {ρ t α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    calibratedCritValWeighted 0 ρ t (1 - α) = critVal α := by
  have hse : 0 < convexSeRatio 0 ρ t := by rw [convexSeRatio_zero]; exact one_pos
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [calibratedCritValWeighted_eq_iff hse hc, cpWeighted_zero_weight, stdNormalCdf_critVal hα]
  ring

/-- At weight $w = 1$ with $\cos t > 0$ and $c \in (0, 1)$, `calibratedCritValWeighted 1 ρ t c`
coincides with `calibratedCritVal t c`. -/
@[simp, grind =]
theorem calibratedCritValWeighted_one_weight {ρ t c : ℝ}
    (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    calibratedCritValWeighted 1 ρ t c = calibratedCritVal t c := by
  have hse : 0 < convexSeRatio 1 ρ t := by rw [convexSeRatio_one_of_cos_nonneg ht.le]; exact ht
  rw [calibratedCritValWeighted_eq_iff hse hc, cpWeighted_one_weight ht, cp_calibratedCritVal ht hc]

/-- At angle $t = 0$, the weighted calibrated critical value for confidence level $1 - \alpha$
factors as $\mathrm{convexSeRatio}(w, \rho, 0) \cdot z_{1 - \alpha / 2}$. -/
theorem calibratedCritValWeighted_zero_angle {w ρ α : ℝ}
    (hse : 0 < convexSeRatio w ρ 0) (hα : α ∈ Set.Ioo 0 1) :
    calibratedCritValWeighted w ρ 0 (1 - α) = convexSeRatio w ρ 0 * critVal α := by
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [calibratedCritValWeighted_eq_iff hse hc, cpWeighted_zero_angle,
    mul_div_cancel_left₀ _ hse.ne', stdNormalCdf_critVal hα]
  ring

/-- The weighted calibrated critical value
$\tilde{z}_{w, 1 - \alpha / 2} = \mathrm{calibratedCritValWeighted}(w, \rho, \arccos(s_2 / s_1),
1 - \alpha)$. -/
def tildeZWeighted (w ρ s₁ s₂ α : ℝ) : ℝ :=
  calibratedCritValWeighted w ρ (Real.arccos (s₂ / s₁)) (1 - α)

/-- Defining formula for `tildeZWeighted`. -/
theorem tildeZWeighted_def (w ρ s₁ s₂ α : ℝ) :
    tildeZWeighted w ρ s₁ s₂ α =
      calibratedCritValWeighted w ρ (Real.arccos (s₂ / s₁)) (1 - α) := by rfl

/-- At weight $w = 0$ with $\alpha \in (0, 1)$, $\tilde{z}_{0, 1 - \alpha / 2} =
z_{1 - \alpha / 2}$. -/
@[simp, grind =]
theorem tildeZWeighted_zero_weight {ρ s₁ s₂ α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted 0 ρ s₁ s₂ α = critVal α :=
  calibratedCritValWeighted_zero_weight hα

private lemma cos_arccos_div_pos {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) :
    0 < Real.cos (Real.arccos (s₂ / s₁)) := by
  have hs₁_pos : 0 < s₁ := hs₂.trans_le hs₁
  rw [Real.cos_arccos (by linarith [div_pos hs₂ hs₁_pos]) ((div_le_iff₀ hs₁_pos).mpr (by linarith))]
  exact div_pos hs₂ hs₁_pos

/-- At weight $w = 1$ with $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$,
$\tilde{z}_{1, 1 - \alpha / 2} = \tilde{z}_{1 - \alpha / 2}(s_1, s_2)$. -/
@[simp, grind =]
theorem tildeZWeighted_one_weight {ρ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted 1 ρ s₁ s₂ α = tildeZ s₁ s₂ α := by
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [tildeZWeighted_def, tildeZ_def,
    calibratedCritValWeighted_one_weight (cos_arccos_div_pos hs₂ hs₁) hc]

/-- For $w \in [0, 1]$, $\rho \in (-1, 1]$, $0 < s_2 \le s_1$, and $\alpha \in (0, 1)$,
`tildeZWeighted w ρ s₁ s₂ α` is strictly positive. -/
theorem tildeZWeighted_pos {w ρ s₁ s₂ α : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1)
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    0 < tildeZWeighted w ρ s₁ s₂ α := by
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  exact calibratedCritValWeighted_pos
    (convexSeRatio_pos hw hρ hρ₁ (cos_arccos_div_pos hs₂ hs₁)) hc

/-- The confidence interval $\hat\theta_{3w} \pm s_1 \tilde{z}_{w, 1 - \alpha / 2}$ centered at the
convex combination estimator $\hat\theta_{3w}$ with fixed weight $w$. -/
def ci6Weighted (w θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) : Set ℝ :=
  ciSymmetric (convexEst w θHat₁ θHat₂) s₁ (tildeZWeighted w ρ s₁ s₂ α)

/-- Defining formula for `ci6Weighted`. -/
theorem ci6Weighted_def (w θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) :
    ci6Weighted w θHat₁ θHat₂ ρ s₁ s₂ α =
      ciSymmetric (convexEst w θHat₁ θHat₂) s₁ (tildeZWeighted w ρ s₁ s₂ α) := by rfl

/-- At weight $w = 1$ with $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$, `ci6Weighted 1` coincides
with $\mathrm{CI}_5$. -/
@[simp, grind =]
theorem ci6Weighted_one_weight {θHat₁ θHat₂ ρ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hα : α ∈ Set.Ioo 0 1) :
    ci6Weighted 1 θHat₁ θHat₂ ρ s₁ s₂ α = ci5 θHat₂ s₁ s₂ α := by
  rw [ci6Weighted_def, convexEst_one, tildeZWeighted_one_weight hs₂ hs₁ hα, ci5_def]

/-- Continuity of $w \mapsto \mathrm{CP}_{w, \rho}(t, z)$ on $[0, 1]$ for $\rho \in (-1, 1]$ and
$\cos t > 0$. -/
theorem continuousOn_cpWeighted_w {ρ t : ℝ}
    (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (ht : 0 < Real.cos t) (z : ℝ) :
    ContinuousOn (fun w ↦ cpWeighted w ρ t z) (Set.Icc 0 1) := by
  have hse_cont : Continuous (fun w : ℝ ↦ convexSeRatio w ρ t) := by
    unfold convexSeRatio; fun_prop
  have hse_ne : ∀ w ∈ Set.Icc (0 : ℝ) 1, convexSeRatio w ρ t ≠ 0 :=
    fun w hw ↦ (convexSeRatio_pos hw hρ hρ₁ ht).ne'
  exact (continuous_stdNormalCdf.comp_continuousOn
    ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div
      hse_cont.continuousOn hse_ne)).sub
    (continuous_stdNormalCdf.comp_continuousOn
      ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).div
        hse_cont.continuousOn hse_ne))

/-- For fixed $\rho \in (-1, 1]$, $t$ with $\cos t > 0$, and $c \in (0, 1)$, the weighted
calibrated critical value $w \mapsto \mathrm{calibratedCritValWeighted}(w, \rho, t, c)$ is
continuous on $[0, 1]$. -/
theorem continuousOn_calibratedCritValWeighted {ρ t c : ℝ}
    (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (ht : 0 < Real.cos t) (hc : c ∈ Set.Ioo 0 1) :
    ContinuousOn (fun w ↦ calibratedCritValWeighted w ρ t c) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  set z₀ : ℝ := calibratedCritValWeighted w₀ ρ t c
  have hse₀ : 0 < convexSeRatio w₀ ρ t := convexSeRatio_pos hw₀ hρ hρ₁ ht
  have hz₀_pos : 0 < z₀ := calibratedCritValWeighted_pos hse₀ hc
  have hcp₀ : cpWeighted w₀ ρ t z₀ = c := cpWeighted_calibratedCritValWeighted hse₀ hc
  set zL : ℝ := max 0 (z₀ - ε / 2)
  set zU : ℝ := z₀ + ε / 2
  have hzL_lt : zL < z₀ := max_lt hz₀_pos (by linarith)
  have hzU_gt : z₀ < zU := by change z₀ < z₀ + ε / 2; linarith
  have hcpL : cpWeighted w₀ ρ t zL < c := by
    rw [← hcp₀]; exact strictMono_cpWeighted_z hse₀ hzL_lt
  have hcpU : c < cpWeighted w₀ ρ t zU := by
    rw [← hcp₀]; exact strictMono_cpWeighted_z hse₀ hzU_gt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp
    (continuousOn_cpWeighted_w hρ hρ₁ ht zL) w₀ hw₀ (c - cpWeighted w₀ ρ t zL) (sub_pos.mpr hcpL)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp
    (continuousOn_cpWeighted_w hρ hρ₁ ht zU) w₀ hw₀ (cpWeighted w₀ ρ t zU - c) (sub_pos.mpr hcpU)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hw hdist ↦ ?_⟩
  have hse : 0 < convexSeRatio w ρ t := convexSeRatio_pos hw hρ hρ₁ ht
  have hL := hδ₁ w hw (lt_of_lt_of_le hdist (min_le_left δ₁ δ₂))
  have hU := hδ₂ w hw (lt_of_lt_of_le hdist (min_le_right δ₁ δ₂))
  rw [Real.dist_eq, abs_lt] at hL hU ⊢
  have hzL_le : zL ≤ calibratedCritValWeighted w ρ t c :=
    (le_calibratedCritValWeighted_iff hse hc).mpr (by linarith)
  have hzU_lt : calibratedCritValWeighted w ρ t c < z₀ + ε / 2 :=
    (calibratedCritValWeighted_lt_iff hse hc).mpr (by linarith)
  have hz₀_sub : z₀ - ε / 2 ≤ zL := le_max_right 0 (z₀ - ε / 2)
  constructor <;> linarith

/-- Existence of a length-minimizing weight $w^* \in [0, 1]$ solving
$w^* \in \mathrm{argmin}_{0 \le w \le 1} \tilde{z}_{w, 1 - \alpha / 2}$ for $0 < s_2 \le s_1$,
$\rho \in (-1, 1]$, and $\alpha \in (0, 1)$. -/
theorem exists_isLeast_tildeZWeighted {ρ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    ∃ wStar ∈ Set.Icc (0 : ℝ) 1,
      ∀ w ∈ Set.Icc (0 : ℝ) 1, tildeZWeighted wStar ρ s₁ s₂ α ≤ tildeZWeighted w ρ s₁ s₂ α := by
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcont : ContinuousOn (fun w ↦ tildeZWeighted w ρ s₁ s₂ α) (Set.Icc 0 1) :=
    continuousOn_calibratedCritValWeighted hρ hρ₁ (cos_arccos_div_pos hs₂ hs₁) hc
  obtain ⟨wStar, hwStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont
  exact ⟨wStar, hwStar, isMinOn_iff.mp hmin⟩

/-- The length-minimizing convex combination weight
$w^* \in \mathrm{argmin}_{0 \le w \le 1} \tilde{z}_{w, 1 - \alpha / 2}$, defaulting to $1$
outside the regular parameter domain $0 < s_2 \le s_1$, $\rho \in (-1, 1]$, $\alpha \in (0, 1)$. -/
def optimalWeight (ρ s₁ s₂ α : ℝ) : ℝ :=
  if h : 0 < s₂ ∧ s₂ ≤ s₁ ∧ -1 < ρ ∧ ρ ≤ 1 ∧ α ∈ Set.Ioo 0 1 then
    Classical.choose (exists_isLeast_tildeZWeighted h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 1

/-- The optimal weight `optimalWeight ρ s₁ s₂ α` always belongs to $[0, 1]$. -/
theorem optimalWeight_mem_Icc (ρ s₁ s₂ α : ℝ) :
    optimalWeight ρ s₁ s₂ α ∈ Set.Icc 0 1 := by
  unfold optimalWeight
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_isLeast_tildeZWeighted h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).1
  · exact ⟨zero_le_one, le_refl 1⟩

/-- For every $w \in [0, 1]$ and regular parameters $0 < s_2 \le s_1$, $\rho \in (-1, 1]$, and
$\alpha \in (0, 1)$, the optimal weight achieves a critical value no larger than at $w$. -/
theorem tildeZWeighted_optimalWeight_le {w ρ s₁ s₂ α : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁)
    (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted (optimalWeight ρ s₁ s₂ α) ρ s₁ s₂ α ≤ tildeZWeighted w ρ s₁ s₂ α := by
  have h : 0 < s₂ ∧ s₂ ≤ s₁ ∧ -1 < ρ ∧ ρ ≤ 1 ∧ α ∈ Set.Ioo 0 1 := ⟨hs₂, hs₁, hρ, hρ₁, hα⟩
  rw [optimalWeight, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (exists_isLeast_tildeZWeighted hs₂ hs₁ hρ hρ₁ hα)).2 w hw

/-- For $0 < s_2 \le s_1$, $\rho \in (-1, 1]$, and $\alpha \in (0, 1)$, the calibrated critical
value at `optimalWeight ρ s₁ s₂ α` never exceeds $\tilde{z}_{1 - \alpha / 2}(s_1, s_2)$. -/
theorem tildeZWeighted_optimalWeight_le_tildeZ {ρ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted (optimalWeight ρ s₁ s₂ α) ρ s₁ s₂ α ≤ tildeZ s₁ s₂ α := by
  rw [← tildeZWeighted_one_weight (ρ := ρ) hs₂ hs₁ hα]
  exact tildeZWeighted_optimalWeight_le ⟨zero_le_one, le_refl 1⟩ hs₂ hs₁ hρ hρ₁ hα

/-- The shortest convex-combination confidence interval
$\mathrm{CI}_6 = \hat\theta_{3w^*} \pm s_1 \tilde{z}_{w^*, 1 - \alpha / 2}$ evaluated at
$w^* = \mathrm{optimalWeight}(\rho, s_1, s_2, \alpha)$. -/
def ci6 (θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) : Set ℝ :=
  ci6Weighted (optimalWeight ρ s₁ s₂ α) θHat₁ θHat₂ ρ s₁ s₂ α

/-- Defining formula for `ci6`. -/
theorem ci6_def (θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) :
    ci6 θHat₁ θHat₂ ρ s₁ s₂ α =
      ci6Weighted (optimalWeight ρ s₁ s₂ α) θHat₁ θHat₂ ρ s₁ s₂ α := by rfl

/-- Under equal MSE ($b_2^2 + s_2^2 = s_1^2$) and joint Gaussian sampling with $w \in [0, 1]$,
$\rho \in (-1, 1]$, $0 < s_2 \le s_1$, and $\alpha \in (0, 1)$, `ci6Weighted w` achieves exact
nominal coverage probability $1 - \alpha$. -/
theorem measureReal_mem_ci6Weighted_of_equalMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ w ρ s₁ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hw : w ∈ Set.Icc 0 1) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1)
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci6Weighted w (X ω 0) (X ω 1) ρ s₁ s₂ α} = 1 - α := by
  have hs₁_pos : 0 < s₁ := hs₂.trans_le hs₁
  have hlaw := hasLaw_convexEst_of_hasLaw_jointGaussianLaw hX ⟨hρ.le, hρ₁⟩ w
  have hse_pos : 0 < convexSe w ρ s₁ s₂ := convexSe_pos hw hs₁_pos hs₂ hρ hρ₁
  have hz_pos : 0 < tildeZWeighted w ρ s₁ s₂ α := tildeZWeighted_pos hw hρ hρ₁ hs₂ hs₁ hα
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  simp_rw [ci6Weighted_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hlaw hs₁_pos.le hse_pos hz_pos.le,
    coverageProbFormula_convexEst_eq_cpWeighted_arccos hs₁_pos hs₂ hmse hse_pos,
    tildeZWeighted_def,
    cpWeighted_calibratedCritValWeighted
      (convexSeRatio_pos hw hρ hρ₁ (cos_arccos_div_pos hs₂ hs₁)) hc]

/-- Under lower or equal MSE ($b_2^2 + s_2^2 \le s_1^2$) and joint Gaussian sampling with
$w \in [0, 1]$, $\rho \in (-1, 1]$, $0 < s_2 \le s_1$, and $\alpha \in (0, 1)$, `ci6Weighted w`
has coverage probability at least $1 - \alpha$. -/
theorem measureReal_mem_ci6Weighted_ge_of_lowerMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ w ρ s₁ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hw : w ∈ Set.Icc 0 1) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1)
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ P.real {ω | θ ∈ ci6Weighted w (X ω 0) (X ω 1) ρ s₁ s₂ α} := by
  have hs₁_pos : 0 < s₁ := hs₂.trans_le hs₁
  have hlaw := hasLaw_convexEst_of_hasLaw_jointGaussianLaw hX ⟨hρ.le, hρ₁⟩ w
  have hse_pos : 0 < convexSe w ρ s₁ s₂ := convexSe_pos hw hs₁_pos hs₂ hρ hρ₁
  have hz_pos : 0 < tildeZWeighted w ρ s₁ s₂ α := tildeZWeighted_pos hw hρ hρ₁ hs₂ hs₁ hα
  set bB : ℝ := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
  have hsub_nonneg : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by linarith [sq_nonneg b₂]
  have hmse_B : bB ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by rw [Real.sq_sqrt hsub_nonneg]; ring
  have hb_le : |w * b₂| ≤ |w * bB| := by
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w)
    rw [← sq_le_sq, Real.sq_sqrt hsub_nonneg]; linarith
  have hc : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  simp_rw [ci6Weighted_def]
  rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw hlaw hs₁_pos.le hse_pos hz_pos.le]
  calc
    1 - α = cpWeighted w ρ (Real.arccos (s₂ / s₁)) (tildeZWeighted w ρ s₁ s₂ α) := by
      rw [tildeZWeighted_def,
        cpWeighted_calibratedCritValWeighted
          (convexSeRatio_pos hw hρ hρ₁ (cos_arccos_div_pos hs₂ hs₁)) hc]
    _ = coverageProbFormula s₁ (w * bB) (convexSe w ρ s₁ s₂) (tildeZWeighted w ρ s₁ s₂ α) :=
      (coverageProbFormula_convexEst_eq_cpWeighted_arccos hs₁_pos hs₂ hmse_B hse_pos).symm
    _ ≤ coverageProbFormula s₁ (w * b₂) (convexSe w ρ s₁ s₂) (tildeZWeighted w ρ s₁ s₂ α) :=
      coverageProbFormula_le_of_abs_le hs₁_pos.le hse_pos hz_pos.le hb_le

/-- Under equal MSE ($b_2^2 + s_2^2 = s_1^2$) and joint Gaussian sampling with $\rho \in (-1, 1]$,
$0 < s_2 \le s_1$, and $\alpha \in (0, 1)$, $\mathrm{CI}_6$ achieves exact nominal coverage
probability $1 - \alpha$. -/
theorem measureReal_mem_ci6_of_equalMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ ρ s₁ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁)
    (hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    P.real {ω | θ ∈ ci6 (X ω 0) (X ω 1) ρ s₁ s₂ α} = 1 - α :=
  measureReal_mem_ci6Weighted_of_equalMse hX (optimalWeight_mem_Icc ρ s₁ s₂ α)
    hρ hρ₁ hs₂ hs₁ hmse hα

/-- Coverage guarantee for $\mathrm{CI}_6$: under lower or equal MSE ($b_2^2 + s_2^2 \le s_1^2$)
and joint Gaussian sampling with $\rho \in (-1, 1]$, $0 < s_2 \le s_1$, and $\alpha \in (0, 1)$,
the coverage probability of $\mathrm{CI}_6$ is at least $1 - \alpha$. -/
theorem measureReal_mem_ci6_ge_of_lowerMse {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin 2)} {θ ρ s₁ b₂ s₂ α : ℝ}
    (hX : ProbabilityTheory.HasLaw X (jointGaussianLaw θ b₂ s₁ s₂ ρ) P)
    (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁)
    (hmse : b₂ ^ 2 + s₂ ^ 2 ≤ s₁ ^ 2) (hα : α ∈ Set.Ioo 0 1) :
    1 - α ≤ P.real {ω | θ ∈ ci6 (X ω 0) (X ω 1) ρ s₁ s₂ α} :=
  measureReal_mem_ci6Weighted_ge_of_lowerMse hX (optimalWeight_mem_Icc ρ s₁ s₂ α)
    hρ hρ₁ hs₂ hs₁ hmse hα

/-- Length optimality of $\mathrm{CI}_6$ relative to $\mathrm{CI}_5$: for $0 < s_2 \le s_1$,
$\rho \in (-1, 1]$, and $\alpha \in (0, 1)$, the Lebesgue length of $\mathrm{CI}_6$ never exceeds
that of $\mathrm{CI}_5$. -/
theorem volume_real_ci6_le_volume_real_ci5 {θHat₁ θHat₂ ρ s₁ s₂ α : ℝ}
    (hs₂ : 0 < s₂) (hs₁ : s₂ ≤ s₁) (hρ : -1 < ρ) (hρ₁ : ρ ≤ 1) (hα : α ∈ Set.Ioo 0 1) :
    MeasureTheory.volume.real (ci6 θHat₁ θHat₂ ρ s₁ s₂ α) ≤
      MeasureTheory.volume.real (ci5 θHat₂ s₁ s₂ α) := by
  have hs₁_pos : 0 < s₁ := hs₂.trans_le hs₁
  have hz6 : 0 ≤ tildeZWeighted (optimalWeight ρ s₁ s₂ α) ρ s₁ s₂ α :=
    (tildeZWeighted_pos (optimalWeight_mem_Icc ρ s₁ s₂ α) hρ hρ₁ hs₂ hs₁ hα).le
  have hle : tildeZWeighted (optimalWeight ρ s₁ s₂ α) ρ s₁ s₂ α ≤ tildeZ s₁ s₂ α :=
    tildeZWeighted_optimalWeight_le_tildeZ hs₂ hs₁ hρ hρ₁ hα
  have hz5 : 0 ≤ tildeZ s₁ s₂ α := hz6.trans hle
  rw [ci6_def, ci6Weighted_def, ci5_def, volume_real_ciSymmetric hs₁_pos.le hz6,
    volume_real_ciSymmetric hs₁_pos.le hz5]
  nlinarith

/-- Closed form of `tildeZWeighted` when $s_2 = s_1 > 0$: for $\rho \in (-1, 1)$,
$w \in \mathbb{R}$, and $\alpha \in (0, 1)$,
$\tilde{z}_{w, 1 - \alpha / 2}(s_1, s_1) = \sqrt{(1 - w)^2 + w^2 + 2 \rho w (1 - w)} \cdot
z_{1 - \alpha / 2}$. -/
theorem tildeZWeighted_self_se {w ρ s₁ α : ℝ}
    (hs₁ : 0 < s₁) (hρ : -1 < ρ) (hρ₁ : ρ < 1) (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted w ρ s₁ s₁ α =
      Real.sqrt ((1 - w) ^ 2 + w ^ 2 + 2 * ρ * w * (1 - w)) * critVal α := by
  have hse : 0 < convexSeRatio w ρ 0 :=
    convexSeRatio_pos_of_lt_one hρ hρ₁ (by rw [Real.cos_zero]; exact one_pos)
  rw [tildeZWeighted_def, div_self hs₁.ne', Real.arccos_one,
    calibratedCritValWeighted_zero_angle hse hα, convexSeRatio_def, Real.cos_zero]
  congr 2; ring

/-- At $s_2 = s_1 > 0$, $\rho \in (-1, 1)$, and $\alpha \in (0, 1)$, the equal-weight convex
combination $w = 1 / 2$ yields critical value strictly smaller than $\tilde{z}_{1 - \alpha / 2}$. -/
theorem tildeZWeighted_half_lt_tildeZ_self_se {ρ s₁ α : ℝ}
    (hs₁ : 0 < s₁) (hρ : -1 < ρ) (hρ₁ : ρ < 1) (hα : α ∈ Set.Ioo 0 1) :
    tildeZWeighted (1 / 2) ρ s₁ s₁ α < tildeZ s₁ s₁ α := by
  rw [tildeZWeighted_self_se hs₁ hρ hρ₁ hα, tildeZ_def, div_self hs₁.ne', Real.arccos_one,
    calibratedCritVal_zero hα,
    show (1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 + 2 * ρ * (1 / 2) * (1 - 1 / 2) =
      (1 + ρ) / 2 by ring]
  have hsqrt_lt : Real.sqrt ((1 + ρ) / 2) < 1 :=
    calc
      Real.sqrt ((1 + ρ) / 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  exact mul_lt_of_lt_one_left (critVal_pos hα) hsqrt_lt

/-- When $s_2 = s_1 > 0$ and $\rho \in (-1, 1)$ with $\alpha \in (0, 1)$, $\mathrm{CI}_6$ is
strictly shorter than $\mathrm{CI}_5$. -/
theorem volume_real_ci6_lt_volume_real_ci5_of_eq_se {θHat₁ θHat₂ ρ s₁ α : ℝ}
    (hs₁ : 0 < s₁) (hρ : -1 < ρ) (hρ₁ : ρ < 1) (hα : α ∈ Set.Ioo 0 1) :
    MeasureTheory.volume.real (ci6 θHat₁ θHat₂ ρ s₁ s₁ α) <
      MeasureTheory.volume.real (ci5 θHat₂ s₁ s₁ α) := by
  have hz6 : 0 ≤ tildeZWeighted (optimalWeight ρ s₁ s₁ α) ρ s₁ s₁ α :=
    (tildeZWeighted_pos (optimalWeight_mem_Icc ρ s₁ s₁ α) hρ hρ₁.le hs₁ (le_refl s₁) hα).le
  have hle := tildeZWeighted_optimalWeight_le (w := 1 / 2) ⟨by norm_num, by norm_num⟩
    hs₁ (le_refl s₁) hρ hρ₁.le hα
  have hlt : tildeZWeighted (optimalWeight ρ s₁ s₁ α) ρ s₁ s₁ α < tildeZ s₁ s₁ α :=
    hle.trans_lt (tildeZWeighted_half_lt_tildeZ_self_se hs₁ hρ hρ₁ hα)
  have hz5 : 0 ≤ tildeZ s₁ s₁ α := hz6.trans hlt.le
  rw [ci6_def, ci6Weighted_def, ci5_def, volume_real_ciSymmetric hs₁.le hz6,
    volume_real_ciSymmetric hs₁.le hz5]
  nlinarith

/-- Boundary counterexample at $\rho = -1$ (avoiding any division-by-zero totalization): for any
positive standard errors $0 < s_2 \le s_1$ and equal-MSE bias $b_2 = \sqrt{s_1^2 - s_2^2}$, the
bivariate Gaussian model with $\rho = -1$ satisfies $b_2^2 + s_2^2 = s_1^2$ and has positive
semidefinite covariance, yet at the convex weight $w_0 = s_1 / (s_1 + s_2) \in [0, 1]$ the
denominator `convexSeRatio w₀ (-1) (arccos(s₂/s₁))` vanishes, the convex combination
$\hat\theta_{3w_0}$ collapses to a Dirac mass at $\theta + w_0 b_2$, and its true coverage
probability takes values only in $\{0, 1\}$, so no real critical value $z$ satisfies
$P(\theta \in \hat\theta_{3w_0} \pm s_1 z) = 1 - \alpha$ for any $\alpha \in (0, 1)$. -/
theorem counterexample_neg_one_corr_degenerate_convexEst {θ s₁ s₂ : ℝ}
    (hs₂ : 0 < s₂) (hle : s₂ ≤ s₁) :
    let b₂ : ℝ := Real.sqrt (s₁ ^ 2 - s₂ ^ 2)
    let w₀ : ℝ := s₁ / (s₁ + s₂)
    let P := jointGaussianLaw θ b₂ s₁ s₂ (-1)
    b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2 ∧
    (jointCovMatrix s₁ s₂ (-1)).PosSemidef ∧
    w₀ ∈ Set.Icc (0 : ℝ) 1 ∧
    convexSeRatio w₀ (-1) (Real.arccos (s₂ / s₁)) = 0 ∧
    ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ convexEst w₀ (ω 0) (ω 1))
      (gaussianLaw (θ + w₀ * b₂) 0) P ∧
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ,
      P.real {ω | θ ∈ ciSymmetric (convexEst w₀ (ω 0) (ω 1)) s₁ z} ≠ 1 - α := by
  intro b₂ w₀ P
  have hs₁ : 0 < s₁ := hs₂.trans_le hle
  have hsub : 0 ≤ s₁ ^ 2 - s₂ ^ 2 := by
    have : s₂ * s₂ ≤ s₁ * s₁ := mul_self_le_mul_self hs₂.le hle
    linarith
  have hmse : b₂ ^ 2 + s₂ ^ 2 = s₁ ^ 2 := by
    dsimp only [b₂]; rw [Real.sq_sqrt hsub]; ring
  have hsum : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  have hρ : (-1 : ℝ) ∈ Set.Icc (-1) 1 := ⟨le_rfl, by norm_num⟩
  have hpsd : (jointCovMatrix s₁ s₂ (-1)).PosSemidef := posSemidef_jointCovMatrix hρ
  have hw₀ : w₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs₁.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have hvar0 : convexVar w₀ (-1) s₁ s₂ = 0 := by
    rw [convexVar_eq_add_sq]
    have hlin : (1 - w₀) * s₁ + -1 * w₀ * s₂ = 0 := by
      dsimp only [w₀]; field_simp [hsum.ne']; ring
    rw [hlin]; ring
  have hse0 : convexSe w₀ (-1) s₁ s₂ = 0 := by rw [convexSe_def, hvar0, Real.sqrt_zero]
  have hcos : Real.cos (Real.arccos (s₂ / s₁)) = s₂ / s₁ :=
    Real.cos_arccos (by linarith [div_pos hs₂ hs₁]) ((div_le_one hs₁).mpr hle)
  have hratio0 : convexSeRatio w₀ (-1) (Real.arccos (s₂ / s₁)) = 0 := by
    have h1 : equalMseSe s₁ (Real.arccos (s₂ / s₁)) = s₂ := by
      rw [equalMseSe_def, hcos, mul_div_cancel₀ _ hs₁.ne']
    have h2 : s₁ * convexSeRatio w₀ (-1) (Real.arccos (s₂ / s₁)) = 0 := by
      rw [← convexSe_equalMse hs₁.le, h1, hse0]
    exact (mul_eq_zero.mp h2).resolve_left hs₁.ne'
  have hlaw : ProbabilityTheory.HasLaw
      (fun ω : EuclideanSpace ℝ (Fin 2) ↦ convexEst w₀ (ω 0) (ω 1))
      (gaussianLaw (θ + w₀ * b₂) 0) P := by
    have h := hasLaw_convexEst_of_hasLaw_jointGaussianLaw
      (HasLaw.id : ProbabilityTheory.HasLaw id P P) hρ w₀
    rwa [hse0] at h
  have hno_sol : ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ,
      P.real {ω | θ ∈ ciSymmetric (convexEst w₀ (ω 0) (ω 1)) s₁ z} ≠ 1 - α := by
    intro α hα z
    rw [measureReal_mem_ciSymmetric_of_hasLaw_gaussianLaw_zero_se hlaw]
    split_ifs <;> linarith [hα.1, hα.2]
  exact ⟨hmse, hpsd, hw₀, hratio0, hlaw, hno_sol⟩

/-- Boundary counterexample at $\rho = -1$ for weight minimization: at $s_1 = s_2 = 1$ and
$\rho = -1$, for every non-degenerate convex weight $w \in [0, 1] \setminus \{1/2\}$ and every
$\alpha \in (0, 1)$, the calibrated critical value equals $|1 - 2w|\,z_{1 - \alpha / 2} > 0$, so
its infimum $0$ over $[0, 1] \setminus \{1/2\}$ is not attained by any regular weight. -/
theorem counterexample_neg_one_corr_no_min_on_regular_weights {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    (∀ w ∈ Set.Icc (0 : ℝ) 1, w ≠ 1 / 2 →
      0 < convexSeRatio w (-1) 0 ∧
      tildeZWeighted w (-1) 1 1 α = |1 - 2 * w| * critVal α) ∧
    (∀ w ∈ Set.Icc (0 : ℝ) 1, w ≠ 1 / 2 →
      ∃ w' ∈ Set.Icc (0 : ℝ) 1, w' ≠ 1 / 2 ∧
        tildeZWeighted w' (-1) 1 1 α < tildeZWeighted w (-1) 1 1 α) := by
  have hratio : ∀ w : ℝ, convexSeRatio w (-1) 0 = |1 - 2 * w| := by
    intro w
    rw [convexSeRatio_def, Real.cos_zero,
      show (1 - w) ^ 2 + w ^ 2 * 1 ^ 2 + 2 * -1 * w * (1 - w) * 1 = (1 - 2 * w) ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  have hformula : ∀ w ∈ Set.Icc (0 : ℝ) 1, w ≠ 1 / 2 →
      0 < convexSeRatio w (-1) 0 ∧
      tildeZWeighted w (-1) 1 1 α = |1 - 2 * w| * critVal α := by
    intro w _ hw
    have hne : 1 - 2 * w ≠ 0 := by intro h; apply hw; linarith
    have hpos : 0 < convexSeRatio w (-1) 0 := by rw [hratio]; exact abs_pos.mpr hne
    refine ⟨hpos, ?_⟩
    rw [tildeZWeighted_def, div_one, Real.arccos_one,
      calibratedCritValWeighted_zero_angle hpos hα, hratio]
  refine ⟨hformula, fun w hw hne ↦ ?_⟩
  set w' : ℝ := (w + 1 / 2) / 2
  have hw' : w' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp only [w']; linarith [hw.1], by dsimp only [w']; linarith [hw.2]⟩
  have hne' : w' ≠ 1 / 2 := by intro h; apply hne; dsimp only [w'] at h; linarith
  refine ⟨w', hw', hne', ?_⟩
  rw [(hformula w' hw' hne').2, (hformula w hw hne).2]
  have habs_lt : |1 - 2 * w'| < |1 - 2 * w| := by
    have h1 : 1 - 2 * w' = (1 - 2 * w) / 2 := by dsimp only [w']; ring
    have hpos : 0 < |1 - 2 * w| := abs_pos.mpr fun h ↦ hne (by linarith)
    rw [h1, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  exact mul_lt_mul_of_pos_right habs_lt (critVal_pos hα)

/-! ### Part 4: Section 7 Simulation DGP Quantile Slope and Joint Non-Vacuity Witness -/

/-- Conditional law of the linear-Gaussian simulation data-generating process
$Y = \beta_0 + \theta X + U$ given $X = x$: when $U \sim \mathcal{N}(0, 1)$, the random variable
$\beta_0 + \theta x + U$ has law $\mathcal{N}(\beta_0 + \theta x, 1)$. -/
theorem hasLaw_dgpCond {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {U : Ω → ℝ} (hU : ProbabilityTheory.HasLaw U (gaussianLaw 0 1) P) (β₀ θ x : ℝ) :
    ProbabilityTheory.HasLaw (fun ω ↦ β₀ + θ * x + U ω) (gaussianLaw (β₀ + θ * x) 1) P := by
  rw [gaussianLaw_def] at hU ⊢
  have hsub := ProbabilityTheory.gaussianReal_sub_const hU (-(β₀ + θ * x))
  have hfun : (fun ω ↦ U ω - -(β₀ + θ * x)) = (fun ω ↦ β₀ + θ * x + U ω) := by
    funext ω; ring
  have hmean : (0 : ℝ) - -(β₀ + θ * x) = β₀ + θ * x := by ring
  rwa [hfun, hmean] at hsub

/-- The conditional $\tau$-quantile function of $Y = \beta_0 + \theta X + U$ given $X = x$ under
$U \sim \mathcal{N}(0, 1)$, i.e., the $\tau$-quantile of $\mathcal{N}(\beta_0 + \theta x, 1)$. -/
def dgpCondQuantile (β₀ θ x τ : ℝ) : ℝ := (gaussianLaw (β₀ + θ * x) 1).quantile τ

/-- Defining formula for `dgpCondQuantile`. -/
theorem dgpCondQuantile_def (β₀ θ x τ : ℝ) :
    dgpCondQuantile β₀ θ x τ = (gaussianLaw (β₀ + θ * x) 1).quantile τ := by rfl

/-- For every quantile level $\tau \in (0, 1)$, the conditional $\tau$-quantile of the simulation
DGP is $\beta_0 + \theta x + z_\tau$. -/
theorem dgpCondQuantile_eq {β₀ θ x τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    dgpCondQuantile β₀ θ x τ = β₀ + θ * x + stdNormalQuantile τ := by
  rw [dgpCondQuantile_def, gaussianLaw_def,
    TauCeti.Probability.quantile_gaussianReal_eq_add_mul (β₀ + θ * x) ⟨1 ^ 2, sq_nonneg 1⟩ hτ,
    stdNormalQuantile_def]
  change β₀ + θ * x + Real.sqrt (1 ^ 2) * (gaussianReal 0 1).quantile τ =
    β₀ + θ * x + (gaussianReal 0 1).quantile τ
  rw [Real.sqrt_sq zero_le_one, one_mul]

/-- For every quantile level $\tau \in (0, 1)$, the conditional $\tau$-quantile function
$x \mapsto Q_\tau(Y \mid X = x)$ has derivative $\theta$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_dgpCondQuantile {β₀ θ x τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    HasDerivAt (fun u ↦ dgpCondQuantile β₀ θ u τ) θ x := by
  have hfun : (fun u ↦ dgpCondQuantile β₀ θ u τ) =
      (fun u ↦ β₀ + θ * u + stdNormalQuantile τ) := by ext u; exact dgpCondQuantile_eq hτ
  rw [hfun]
  simpa using (((hasDerivAt_id x).const_mul θ).const_add β₀).add_const (stdNormalQuantile τ)

/-- The slope of the conditional $\tau$-quantile function of the simulation DGP with respect to $x$
equals $\theta$ for all $\tau \in (0, 1)$. -/
theorem deriv_dgpCondQuantile {β₀ θ x τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    deriv (fun u ↦ dgpCondQuantile β₀ θ u τ) x = θ :=
  (hasDerivAt_dgpCondQuantile hτ).deriv

/-- The safety-adjusted correlation $(1 + \rho) / 2$ used in $\mathrm{CI}_6^s$. -/
def safeCorr (ρ : ℝ) : ℝ := (1 + ρ) / 2

/-- Defining formula for `safeCorr`. -/
theorem safeCorr_def (ρ : ℝ) : safeCorr ρ = (1 + ρ) / 2 := by rfl

/-- For $\rho \in [-1, 1]$, the safety-adjusted correlation $(1 + \rho) / 2$ lies in
$[0, 1] \subset (-1, 1]$. -/
theorem safeCorr_mem_Icc {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) :
    safeCorr ρ ∈ Set.Icc 0 1 ∧ -1 < safeCorr ρ := by
  rw [safeCorr_def, Set.mem_Icc]
  exact ⟨⟨by linarith [hρ.1], by linarith [hρ.2]⟩, by linarith [hρ.1]⟩

/-- For $\rho \in [-1, 1)$ ($\rho \ge -1$ and $\rho < 1$), `safeCorr ρ` lies in $[0, 1)$. -/
theorem safeCorr_mem_Ico {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) (hρ₁ : ρ < 1) :
    safeCorr ρ ∈ Set.Ico 0 1 ∧ -1 < safeCorr ρ := by
  rw [safeCorr_def, Set.mem_Ico]
  exact ⟨⟨by linarith [hρ.1], by linarith⟩, by linarith [hρ.1]⟩

/-- The safety-adjusted confidence interval $\mathrm{CI}_6^s$ obtained by evaluating $\mathrm{CI}_6$
at the conservative correlation $(1 + \rho) / 2$. -/
def ci6Safe (θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) : Set ℝ :=
  ci6 θHat₁ θHat₂ (safeCorr ρ) s₁ s₂ α

/-- Defining formula for `ci6Safe`. -/
theorem ci6Safe_def (θHat₁ θHat₂ ρ s₁ s₂ α : ℝ) :
    ci6Safe θHat₁ θHat₂ ρ s₁ s₂ α = ci6 θHat₁ θHat₂ (safeCorr ρ) s₁ s₂ α := by rfl

/-- Concrete intended-domain joint non-vacuity witness: on the bivariate Gaussian probability space
$P = \mathrm{jointGaussianLaw}(2, 1/2, 1, 1/2, 1/2)$ with true parameter $\theta = 2$, bias
$b_2 = 1/2$, standard errors $s_1 = 1$, $s_2 = 1/2$, correlation $\rho = 1/2$, and significance
level $\alpha = 1/20$, the canonical coordinate estimators $\hat\theta_1(\omega) = \omega_0$ and
$\hat\theta_2(\omega) = \omega_1$ simultaneously satisfy the joint and marginal Gaussian laws,
strict MSE reduction $\mathrm{MSE}(\hat\theta_2) = 1/2 < 1 = \mathrm{MSE}(\hat\theta_1)$, exact
$0.95$ coverage of $\mathrm{CI}_1$, coverage $\ge 0.95$ of $\mathrm{CI}_5$ and $\mathrm{CI}_6$, and
$\mathrm{length}(\mathrm{CI}_6) \le \mathrm{length}(\mathrm{CI}_5)$. -/
theorem intended_domain_joint_nonvacuity :
    let P := jointGaussianLaw 2 (1 / 2) 1 (1 / 2) (1 / 2)
    ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (jointGaussianLaw 2 (1 / 2) 1 (1 / 2) (1 / 2)) P ∧
    ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0) (gaussianLaw 2 1) P ∧
    ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1)
      (gaussianLaw (2 + 1 / 2) (1 / 2)) P ∧
    estimatorMse P (fun ω ↦ ω 0) 2 = 1 ∧
    estimatorMse P (fun ω ↦ ω 1) 2 = 1 / 2 ∧
    P.real {ω | (2 : ℝ) ∈ ci1 (ω 0) 1 (1 / 20)} = 19 / 20 ∧
    (19 / 20 : ℝ) ≤ P.real {ω | (2 : ℝ) ∈ ci5 (ω 1) 1 (1 / 2) (1 / 20)} ∧
    (19 / 20 : ℝ) ≤ P.real {ω | (2 : ℝ) ∈ ci6 (ω 0) (ω 1) (1 / 2) 1 (1 / 2) (1 / 20)} ∧
    (∀ ω : EuclideanSpace ℝ (Fin 2),
      MeasureTheory.volume.real (ci6 (ω 0) (ω 1) (1 / 2) 1 (1 / 2) (1 / 20)) ≤
        MeasureTheory.volume.real (ci5 (ω 1) 1 (1 / 2) (1 / 20))) := by
  intro P
  have hX : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (jointGaussianLaw 2 (1 / 2) 1 (1 / 2) (1 / 2)) P := HasLaw.id
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have h₁ : ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0)
      (gaussianLaw 2 1) P := hasLaw_fst_of_hasLaw_jointGaussianLaw hX hρ zero_le_one
  have h₁' : ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 0)
      (gaussianLaw (2 + 0) 1) P := by simpa using h₁
  have h₂ : ProbabilityTheory.HasLaw (fun ω : EuclideanSpace ℝ (Fin 2) ↦ ω 1)
      (gaussianLaw (2 + 1 / 2) (1 / 2)) P :=
    hasLaw_snd_of_hasLaw_jointGaussianLaw hX hρ (by norm_num)
  have hmse₁ : estimatorMse P (fun ω ↦ ω 0) 2 = 1 := by
    rw [estimatorMse_of_hasLaw_gaussianLaw h₁', mseParam_def]; norm_num
  have hmse₂ : estimatorMse P (fun ω ↦ ω 1) 2 = 1 / 2 := by
    rw [estimatorMse_of_hasLaw_gaussianLaw h₂, mseParam_def]; norm_num
  have hα : (1 / 20 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hci₁ : P.real {ω | (2 : ℝ) ∈ ci1 (ω 0) 1 (1 / 20)} = 19 / 20 := by
    rw [measureReal_mem_ci1_of_hasLaw_gaussianLaw h₁ one_pos hα]; norm_num
  have hci₅ : (19 / 20 : ℝ) ≤ P.real {ω | (2 : ℝ) ∈ ci5 (ω 1) 1 (1 / 2) (1 / 20)} := by
    have hge := measureReal_mem_ci6Weighted_ge_of_lowerMse hX (w := 1) ⟨zero_le_one, le_refl 1⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα
    dsimp only [id] at hge
    simp_rw [ci6Weighted_one_weight (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hα] at hge
    linarith
  have hci₆ : (19 / 20 : ℝ) ≤
      P.real {ω | (2 : ℝ) ∈ ci6 (ω 0) (ω 1) (1 / 2) 1 (1 / 2) (1 / 20)} := by
    have hge := measureReal_mem_ci6_ge_of_lowerMse hX (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hα
    dsimp only [id] at hge; linarith
  refine ⟨hX, h₁, h₂, hmse₁, hmse₂, hci₁, hci₅, hci₆, fun ω ↦ ?_⟩
  exact volume_real_ci6_le_volume_real_ci5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hα

end Papers.arxiv_2502_00450

end
