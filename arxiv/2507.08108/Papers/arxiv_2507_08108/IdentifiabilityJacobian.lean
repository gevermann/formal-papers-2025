module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TauCeti.Analysis.Matrix.EuclideanLin
public import «Papers».arxiv_2507_08108.IdentifiabilityFisher

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Auxiliary-Map Jacobians, Local Invertibility, and Boundary Concentration (`arXiv:2507.08108v1`)

This module formalizes the expectation calculus of `mallowsMeasure`, the cross-covariance and
Jacobian matrices of the auxiliary expectation map $\boldsymbol{f}_\alpha$, local diffeomorphism and
local zero-identifiability properties at the true parameter $\theta_0 = (\alpha_0, \beta_0)$, the
rescaled negative log-likelihood gradient maps, and concentration of $\boldsymbol{f}_\alpha$ as
$\beta \to +\infty$ under standard Lean axioms:

1. **Expectation calculus and auxiliary-map Jacobian**: `hasStrictFDerivAt_integral_mallowsMeasure`,
   `mallowsAuxCrossCov`, `mallowsAuxJacobian`, `hasStrictFDerivAt_mallowsAuxMap`, and determinant
   identities `det_mallowsAuxJacobian`, `mul_sq_det_mallowsAuxCrossCov_diag`,
   `det_mallowsAuxJacobian_diag`, `det_mallowsAuxJacobian_diag_neg`.
2. **Diagonal local diffeomorphism, negative-gradient bridge, and `HasIdentifiableZero`**:
   `mallowsAuxDiagHomeomorph`, `mallowsEmpiricalNegGrad`, `mallowsPopNegGrad`,
   `hasStrictFDerivAt_mallowsPopScore_self`, `hasStrictFDerivAt_mallowsPopNegGrad_self`,
   `exists_open_unique_zero_mallowsPopScore`,
   `hasIdentifiableZero_mallowsPopScore_of_compact_subset`,
   `exists_closedBall_hasIdentifiableZero_mallowsPopScore`, and
   `hasIdentifiableZero_mallowsPopScore_three` (global for $n = 3$ on arbitrary compact subsets of
   $(0, \infty)^2$).
3. **Repaired high-dispersion concentration ($\beta_m \to +\infty$)**:
   `tendsto_mallowsAuxMap_zero_of_tendsto_beta_atTop` for arbitrary positive exponents
   $\alpha_m > 0$ (without any uniform positive lower bound on $\alpha_m$).

## Main declarations

* `Papers.arxiv_2507_08108.hasStrictFDerivAt_integral_mallowsMeasure`,
  `Papers.arxiv_2507_08108.mallowsAuxCrossCov`,
  `Papers.arxiv_2507_08108.mallowsAuxJacobian`,
  `Papers.arxiv_2507_08108.hasStrictFDerivAt_mallowsAuxMap`,
  `Papers.arxiv_2507_08108.det_mallowsAuxJacobian`,
  `Papers.arxiv_2507_08108.det_mallowsAuxJacobian_diag`.
* `Papers.arxiv_2507_08108.mallowsAuxDiagHomeomorph`,
  `Papers.arxiv_2507_08108.mallowsEmpiricalNegGrad`,
  `Papers.arxiv_2507_08108.mallowsPopNegGrad`,
  `Papers.arxiv_2507_08108.hasStrictFDerivAt_mallowsPopScore_self`,
  `Papers.arxiv_2507_08108.hasStrictFDerivAt_mallowsPopNegGrad_self`,
  `Papers.arxiv_2507_08108.exists_closedBall_hasIdentifiableZero_mallowsPopScore`,
  `Papers.arxiv_2507_08108.hasIdentifiableZero_mallowsPopScore_three`.
* `Papers.arxiv_2507_08108.tendsto_mallowsAuxMap_zero_of_tendsto_beta_atTop`.

## Source correspondence

Corresponds to `arXiv:2507_08108v1`:

* `text/appendix.tex` (`\label{lem:local_invertibility}`, lines 489–521): Jacobian calculation for
  $\boldsymbol{f}_\alpha$ and diagonal positive-definite invertibility at $(\alpha_0, \beta_0) =
  (\alpha, \beta)$.
* `text/appendix.tex` (`\label{lem:properness}`, lines 580–611): $\beta_m \to +\infty$
  concentration of $\boldsymbol{f}_\alpha(\alpha_m, \beta_m) \to 0$.
* `text/appendix.tex` (lines 673–690): Fisher information derivative $-\nabla^2 \ell(\theta_0) =
  \mathcal{I}_{\alpha_0, \beta_0}$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix RealInnerProductSpace Topology
open Filter Finset MeasureTheory ProbabilityTheory Set WithLp

/-! ### 1. Expectation Calculus and Auxiliary-Map Jacobian -/

/-- Assemble a `2 × 2` Euclidean strict Fréchet derivative from coordinate `HasStrictFDerivAt`
derivations. -/
theorem hasStrictFDerivAt_mallowsParam_matrix {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : HasStrictFDerivAt f₀ (a₀₀ • mallowsProj 0 + a₀₁ • mallowsProj 1) θ)
    (hf₁ : HasStrictFDerivAt f₁ (a₁₀ • mallowsProj 0 + a₁₁ • mallowsProj 1) θ) :
    HasStrictFDerivAt (fun x ↦ mallowsParam (f₀ x) (f₁ x))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![a₀₀, a₀₁], ![a₁₀, a₁₁]])) θ := by
  have hfn : (fun x ↦ mallowsParam (f₀ x) (f₁ x)) =
      fun x ↦ f₀ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        f₁ x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun x ↦ mallowsParam_eq_smul_single (f₀ x) (f₁ x)
  rw [hfn]
  have hsum := (hf₀.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hf₁.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  refine hsum.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.single, mul_comm]

/-- Exponential-family strict Fréchet derivative of a single-permutation normalized probability
weight `x ↦ mallowsWeight (x 0) (x 1) π 1 / mallowsPartition n (x 0) (x 1) 1` at `θ`
(`0 < θ 0`). -/
private lemma hasStrictFDerivAt_mallowsProb (n : ℕ) (π : Equiv.Perm (Fin n))
    {θ : EuclideanSpace ℝ (Fin 2)} (hα : 0 < θ 0) :
    HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        mallowsWeight (x 0) (x 1) π 1 / mallowsPartition n (x 0) (x 1) 1)
      (((mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
          (-θ 1 * (mallowsDerivDist (θ 0) π 1 -
            ∫ τ, mallowsDerivDist (θ 0) τ 1 ∂mallowsMeasure n (θ 0) (θ 1) 1))) • mallowsProj 0 +
      ((mallowsWeight (θ 0) (θ 1) π 1 / mallowsPartition n (θ 0) (θ 1) 1) *
          (-(mallowsDist (θ 0) π 1 -
            ∫ τ, mallowsDist (θ 0) τ 1 ∂mallowsMeasure n (θ 0) (θ 1) 1))) • mallowsProj 1) θ := by
  have hd := hasStrictFDerivAt_comp_mallowsProj_zero (hasStrictDerivAt_mallowsDist hα π 1)
  have hlogp := (((-mallowsProj 1).hasStrictFDerivAt).mul hd).sub
    (hasStrictFDerivAt_log_mallowsPartition n hα 1)
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      mallowsWeight (x 0) (x 1) π 1 / mallowsPartition n (x 0) (x 1) 1) =
      fun x ↦ Real.exp (-x 1 * mallowsDist (x 0) π 1 -
        Real.log (mallowsPartition n (x 0) (x 1) 1)) := by
    ext x
    rw [Real.exp_sub, Real.exp_log (mallowsPartition_pos n (x 0) (x 1) 1), mallowsWeight_def]
  rw [hfn]
  refine hlogp.exp.congr_fderiv ?_
  ext v
  simp only [Pi.sub_apply, Pi.mul_apply, add_apply, sub_apply, smul_apply, neg_apply,
    mallowsProj_apply, smul_eq_mul, Real.exp_sub,
    Real.exp_log (mallowsPartition_pos n (θ 0) (θ 1) 1), ← mallowsWeight_def]
  ring

private lemma sum_prob_cov_eq {n : ℕ} (p g h : Equiv.Perm (Fin n) → ℝ) :
    (∑ π, p π * (g π * h π)) - (∑ π, p π * g π) * (∑ τ, p τ * h τ) =
      ∑ π, p π * g π * (h π - ∑ τ, p τ * h τ) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_left_inj.mpr (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Strict Fréchet derivative of a fixed-observable Mallows expectation
`x ↦ ∫ π, g π ∂mallowsMeasure n (x 0) (x 1) 1` at any `θ` with `0 < θ 0`. -/
theorem hasStrictFDerivAt_integral_mallowsMeasure (n : ℕ) (g : Equiv.Perm (Fin n) → ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hα : 0 < θ 0) :
    HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ π, g π ∂mallowsMeasure n (x 0) (x 1) 1)
      ((-θ 1 * ProbabilityTheory.covariance g (fun π ↦ mallowsDerivDist (θ 0) π 1)
          (mallowsMeasure n (θ 0) (θ 1) 1)) • mallowsProj 0 +
      (-ProbabilityTheory.covariance g (fun π ↦ mallowsDist (θ 0) π 1)
          (mallowsMeasure n (θ 0) (θ 1) 1)) • mallowsProj 1) θ := by
  have hsum := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ (hasStrictFDerivAt_mallowsProb n π hα).const_mul (g π)
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ π, g π ∂mallowsMeasure n (x 0) (x 1) 1) =
      fun x ↦ ∑ π : Equiv.Perm (Fin n),
        g π * (mallowsWeight (x 0) (x 1) π 1 / mallowsPartition n (x 0) (x 1) 1) := by
    ext x
    rw [integral_mallowsMeasure]
    exact Finset.sum_congr rfl fun π _ ↦ mul_comm _ _
  rw [hfn]
  refine hsum.congr_fderiv ?_
  ext v
  rw [covariance_perm_eq_sub, covariance_perm_eq_sub]
  simp only [add_apply, smul_apply, sum_apply, mallowsProj_apply, smul_eq_mul,
    integral_mallowsMeasure]
  rw [sum_prob_cov_eq, sum_prob_cov_eq, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cross-covariance matrix $\mathrm{Cov}_{\alpha_0, \beta_0}(\boldsymbol{a}_1, \boldsymbol{a}_2)$
of $\boldsymbol{a}_1 = (d_{\alpha_0}, \dot{d}_{\alpha_0})$ and
$\boldsymbol{a}_2 = (d_\alpha, \dot{d}_\alpha)$ under `mallowsMeasure n α₀ β₀ 1`. -/
noncomputable def mallowsAuxCrossCov (n : ℕ) (α α₀ β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
          (fun π ↦ mallowsDist α π 1) (mallowsMeasure n α₀ β₀ 1),
        ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
          (fun π ↦ mallowsDerivDist α π 1) (mallowsMeasure n α₀ β₀ 1)],
      ![ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist α π 1) (mallowsMeasure n α₀ β₀ 1),
        ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDerivDist α π 1) (mallowsMeasure n α₀ β₀ 1)]]

/-- Definitional unfolding of `mallowsAuxCrossCov`. -/
theorem mallowsAuxCrossCov_def (n : ℕ) (α α₀ β₀ : ℝ) :
    mallowsAuxCrossCov n α α₀ β₀ =
      Matrix.of
        ![![ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
              (fun π ↦ mallowsDist α π 1) (mallowsMeasure n α₀ β₀ 1),
            ProbabilityTheory.covariance (fun π ↦ mallowsDist α₀ π 1)
              (fun π ↦ mallowsDerivDist α π 1) (mallowsMeasure n α₀ β₀ 1)],
          ![ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDist α π 1) (mallowsMeasure n α₀ β₀ 1),
            ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
              (fun π ↦ mallowsDerivDist α π 1) (mallowsMeasure n α₀ β₀ 1)]] :=
  rfl

/-- Jacobian matrix $\boldsymbol{J}\boldsymbol{f}_\alpha(\alpha_0, \beta_0)$ of `mallowsAuxMap n α`
with respect to $(\alpha_0, \beta_0)$. -/
noncomputable def mallowsAuxJacobian (n : ℕ) (α α₀ β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDist α π 1)
          (fun π ↦ mallowsDerivDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
        -ProbabilityTheory.covariance (fun π ↦ mallowsDist α π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)],
      ![-β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α π 1)
          (fun π ↦ mallowsDerivDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
        -ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)]]

/-- Definitional unfolding of `mallowsAuxJacobian`. -/
theorem mallowsAuxJacobian_def (n : ℕ) (α α₀ β₀ : ℝ) :
    mallowsAuxJacobian n α α₀ β₀ =
      Matrix.of
        ![![-β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDist α π 1)
              (fun π ↦ mallowsDerivDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
            -ProbabilityTheory.covariance (fun π ↦ mallowsDist α π 1)
              (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)],
          ![-β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α π 1)
              (fun π ↦ mallowsDerivDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1),
            -ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α π 1)
              (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)]] :=
  rfl

/-- Strict Fréchet derivative of `mallowsAuxMap n α` at any `θ` with `0 < θ 0`. -/
theorem hasStrictFDerivAt_mallowsAuxMap (n : ℕ) (α : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < θ 0) :
    HasStrictFDerivAt (mallowsAuxMap n α)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (mallowsAuxJacobian n α (θ 0) (θ 1))) θ :=
  hasStrictFDerivAt_mallowsParam_matrix
    (hasStrictFDerivAt_integral_mallowsMeasure n (fun π ↦ mallowsDist α π 1) hα₀)
    (hasStrictFDerivAt_integral_mallowsMeasure n (fun π ↦ mallowsDerivDist α π 1) hα₀)

/-- Exact determinant factorization
`det (mallowsAuxJacobian n α α₀ β₀) = -β₀ * det (mallowsAuxCrossCov n α α₀ β₀)`. -/
theorem det_mallowsAuxJacobian (n : ℕ) (α α₀ β₀ : ℝ) :
    (mallowsAuxJacobian n α α₀ β₀).det = -β₀ * (mallowsAuxCrossCov n α α₀ β₀).det := by
  rw [mallowsAuxJacobian_def, mallowsAuxCrossCov_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [ProbabilityTheory.covariance_comm (fun π ↦ mallowsDist α π 1),
    ProbabilityTheory.covariance_comm (fun π ↦ mallowsDist α π 1),
    ProbabilityTheory.covariance_comm (fun π ↦ mallowsDerivDist α π 1),
    ProbabilityTheory.covariance_comm (fun π ↦ mallowsDerivDist α π 1)]
  ring

/-- Diagonal cross-covariance determinant identity:
`β ^ 2 * det (mallowsAuxCrossCov n α α β) = det (mallowsFisherMatrix n α β)`. -/
theorem mul_sq_det_mallowsAuxCrossCov_diag (n : ℕ) (α β : ℝ) :
    β ^ 2 * (mallowsAuxCrossCov n α α β).det = (mallowsFisherMatrix n α β).det := by
  rw [mallowsAuxCrossCov_def, mallowsFisherMatrix_def, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ProbabilityTheory.covariance_self (Measurable.of_discrete).aemeasurable]
  rw [ProbabilityTheory.covariance_comm (fun π ↦ mallowsDist α π 1)]
  ring

/-- Diagonal Jacobian determinant identity: for `β ≠ 0`,
`det (mallowsAuxJacobian n α α β) = -β⁻¹ * det (mallowsFisherMatrix n α β)`. -/
theorem det_mallowsAuxJacobian_diag (n : ℕ) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (mallowsAuxJacobian n α α β).det = -β⁻¹ * (mallowsFisherMatrix n α β).det := by
  rw [det_mallowsAuxJacobian, ← mul_sq_det_mallowsAuxCrossCov_diag]
  field_simp [hβ]

/-- For $n \ge 3$, $\alpha > 0$, $\beta > 0$, `(mallowsAuxJacobian n α α β).det < 0` (in particular
nonzero, with magnitude $\beta^{-1} \det \mathcal{I}_{\alpha, \beta} > 0$). -/
theorem det_mallowsAuxJacobian_diag_neg {n : ℕ} (hn : 3 ≤ n) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : (mallowsAuxJacobian n α α β).det < 0 := by
  rw [det_mallowsAuxJacobian_diag n α hβ.ne']
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hβ))
    (posDef_mallowsFisherMatrix hn hα hβ).det_pos

/-- Nonsingularity of `mallowsAuxJacobian n α α β` for $n \ge 3$, $\alpha > 0$, $\beta > 0$. -/
theorem det_mallowsAuxJacobian_diag_ne_zero {n : ℕ} (hn : 3 ≤ n) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : (mallowsAuxJacobian n α α β).det ≠ 0 :=
  (det_mallowsAuxJacobian_diag_neg hn hα hβ).ne

/-! ### 2. Diagonal Local Diffeomorphism, Negative Gradients, and Local Zero-Identifiability -/

/-- Invertible-CLE form of `hasStrictFDerivAt_mallowsAuxMap` at the diagonal parameter
`mallowsParam α β` ($n \ge 3$, $\alpha > 0$, $\beta > 0$). -/
theorem hasStrictFDerivAt_mallowsAuxMap_diag_cle {n : ℕ} (hn : 3 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    HasStrictFDerivAt (mallowsAuxMap n α)
      (((mallowsAuxJacobian n α α β).toEuclideanCLE
        (det_mallowsAuxJacobian_diag_ne_zero hn hα hβ)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (mallowsParam α β) := by
  rw [Matrix.coe_toEuclideanCLE]
  exact hasStrictFDerivAt_mallowsAuxMap n α (θ := mallowsParam α β) hα

/-- Local homeomorphism chart of `mallowsAuxMap n α` around the diagonal parameter
`mallowsParam α β` ($n \ge 3$, $\alpha > 0$, $\beta > 0$) via the inverse function theorem. -/
noncomputable def mallowsAuxDiagHomeomorph {n : ℕ} (hn : 3 ≤ n) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  (hasStrictFDerivAt_mallowsAuxMap_diag_cle hn hα hβ).toOpenPartialHomeomorph (mallowsAuxMap n α)

@[simp]
theorem mallowsAuxDiagHomeomorph_apply {n : ℕ} (hn : 3 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsAuxDiagHomeomorph hn hα hβ θ = mallowsAuxMap n α θ :=
  congrFun (hasStrictFDerivAt_mallowsAuxMap_diag_cle hn hα hβ).toOpenPartialHomeomorph_coe θ

/-- `mallowsParam α β` belongs to the source of `mallowsAuxDiagHomeomorph hn hα hβ`, on which
`mallowsAuxMap n α` is injective. -/
theorem mem_mallowsAuxDiagHomeomorph_source {n : ℕ} (hn : 3 ≤ n) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) :
    mallowsParam α β ∈ (mallowsAuxDiagHomeomorph hn hα hβ).source ∧
      InjOn (mallowsAuxMap n α) (mallowsAuxDiagHomeomorph hn hα hβ).source := by
  refine ⟨(hasStrictFDerivAt_mallowsAuxMap_diag_cle hn hα hβ).mem_toOpenPartialHomeomorph_source,
    ?_⟩
  have hcoe : (mallowsAuxDiagHomeomorph hn hα hβ :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = mallowsAuxMap n α :=
    funext (mallowsAuxDiagHomeomorph_apply hn hα hβ)
  simpa only [hcoe] using (mallowsAuxDiagHomeomorph hn hα hβ).injOn

/-- Empirical negative log-likelihood gradient vector
$-\nabla \mathcal{L}_m(\theta; \sigma) =
(-\theta_1 \Psi_m(\theta; \sigma)_1, -\Psi_m(\theta; \sigma)_0) \in \mathbb{R}^2$. -/
noncomputable def mallowsEmpiricalNegGrad (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mallowsParam (-θ 1 * mallowsEmpiricalScore n m πs σ θ 1) (-mallowsEmpiricalScore n m πs σ θ 0)

/-- Definitional unfolding of `mallowsEmpiricalNegGrad`. -/
theorem mallowsEmpiricalNegGrad_def (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalNegGrad n m πs σ θ =
      mallowsParam (-θ 1 * mallowsEmpiricalScore n m πs σ θ 1)
        (-mallowsEmpiricalScore n m πs σ θ 0) :=
  rfl

@[simp]
theorem mallowsEmpiricalNegGrad_zero (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalNegGrad n m πs σ θ 0 = -θ 1 * mallowsEmpiricalScore n m πs σ θ 1 :=
  rfl

@[simp]
theorem mallowsEmpiricalNegGrad_one (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalNegGrad n m πs σ θ 1 = -mallowsEmpiricalScore n m πs σ θ 0 :=
  rfl

/-- Population negative log-likelihood gradient vector
$-\nabla \ell(\theta) = (-\theta_1 \Psi(\theta)_1, -\Psi(\theta)_0) \in \mathbb{R}^2$. -/
noncomputable def mallowsPopNegGrad (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mallowsParam (-θ 1 * mallowsPopScore n α₀ β₀ θ 1) (-mallowsPopScore n α₀ β₀ θ 0)

/-- Definitional unfolding of `mallowsPopNegGrad`. -/
theorem mallowsPopNegGrad_def (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopNegGrad n α₀ β₀ θ =
      mallowsParam (-θ 1 * mallowsPopScore n α₀ β₀ θ 1) (-mallowsPopScore n α₀ β₀ θ 0) :=
  rfl

@[simp, grind =]
theorem mallowsPopNegGrad_self (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsPopNegGrad n α₀ β₀ (mallowsParam α₀ β₀) = 0 := by
  simp [mallowsPopNegGrad_def]

/-- On `mallowsParamSpace`, `mallowsEmpiricalNegGrad` vanishes if and only if
`mallowsEmpiricalScore` vanishes. -/
theorem mallowsEmpiricalNegGrad_eq_zero_iff (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ mallowsParamSpace) :
    mallowsEmpiricalNegGrad n m πs σ θ = 0 ↔ mallowsEmpiricalScore n m πs σ θ = 0 := by
  rw [mallowsEmpiricalNegGrad_def, ← mallowsParam_zero_zero, mallowsParam_inj,
    neg_mul, neg_eq_zero, mul_eq_zero, neg_eq_zero]
  refine ⟨fun ⟨h1, h0⟩ ↦ ?_, fun hs ↦ ⟨Or.inr ?_, ?_⟩⟩
  · ext i
    fin_cases i
    · exact h0
    · exact h1.resolve_left hθ.2.ne'
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs

/-- Strict Fréchet derivative of a parameter-dependent observable difference
`x ↦ (∫ π, F (x 0) π ∂mallowsMeasure n (x 0) (x 1) 1) - (∫ π, F (x 0) π ∂mallowsMeasure n α₀ β₀ 1)`
at `mallowsParam α₀ β₀` (`0 < α₀`). -/
private lemma hasStrictFDerivAt_score_coord (n : ℕ) {α₀ : ℝ} (β₀ : ℝ) (hα₀ : 0 < α₀)
    (F F' : ℝ → Equiv.Perm (Fin n) → ℝ)
    (hF : ∀ π, HasStrictDerivAt (fun a ↦ F a π) (F' α₀ π) α₀) :
    HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (∫ π, F (x 0) π ∂mallowsMeasure n (x 0) (x 1) 1) -
          ∫ π, F (x 0) π ∂mallowsMeasure n α₀ β₀ 1)
      ((-β₀ * ProbabilityTheory.covariance (F α₀) (fun π ↦ mallowsDerivDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 0 +
      (-ProbabilityTheory.covariance (F α₀) (fun π ↦ mallowsDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 1)
      (mallowsParam α₀ β₀) := by
  let θ₀ := mallowsParam α₀ β₀
  have hterm1 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ (hasStrictFDerivAt_mallowsProb n π (θ := θ₀) hα₀).mul
      (hasStrictFDerivAt_comp_mallowsProj_zero (θ := θ₀) (hF π))
  have hterm2 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero (θ := θ₀) (hF π)).const_mul
      (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1)
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (∫ π, F (x 0) π ∂mallowsMeasure n (x 0) (x 1) 1) -
        ∫ π, F (x 0) π ∂mallowsMeasure n α₀ β₀ 1) =
      fun x ↦ (∑ π : Equiv.Perm (Fin n),
        (mallowsWeight (x 0) (x 1) π 1 / mallowsPartition n (x 0) (x 1) 1) * F (x 0) π) -
        ∑ π : Equiv.Perm (Fin n),
          (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) * F (x 0) π := by
    ext x
    rw [integral_mallowsMeasure, integral_mallowsMeasure]
  rw [hfn]
  refine (hterm1.sub hterm2).congr_fderiv ?_
  ext v
  rw [covariance_perm_eq_sub, covariance_perm_eq_sub]
  simp only [θ₀, mallowsParam_zero, mallowsParam_one, add_apply, sub_apply, smul_apply,
    sum_apply, mallowsProj_apply, smul_eq_mul, integral_mallowsMeasure]
  rw [sum_prob_cov_eq, sum_prob_cov_eq, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Strict Fréchet derivative of `mallowsPopScore n α₀ β₀` at the true parameter
`mallowsParam α₀ β₀` (`0 < α₀`): the parameter-varying observable derivatives cancel identically,
leaving `mallowsAuxJacobian n α₀ α₀ β₀`. -/
theorem hasStrictFDerivAt_mallowsPopScore_self (n : ℕ) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) :
    HasStrictFDerivAt (mallowsPopScore n α₀ β₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (mallowsAuxJacobian n α₀ α₀ β₀))
      (mallowsParam α₀ β₀) := by
  have hfn_eta : mallowsPopScore n α₀ β₀ =
      fun x ↦ mallowsParam
        ((∫ π, mallowsDist (x 0) π 1 ∂mallowsMeasure n (x 0) (x 1) 1) -
          ∫ π, mallowsDist (x 0) π 1 ∂mallowsMeasure n α₀ β₀ 1)
        ((∫ π, mallowsDerivDist (x 0) π 1 ∂mallowsMeasure n (x 0) (x 1) 1) -
          ∫ π, mallowsDerivDist (x 0) π 1 ∂mallowsMeasure n α₀ β₀ 1) :=
    funext fun x ↦ (mallowsParam_eta (mallowsPopScore n α₀ β₀ x)).symm
  rw [hfn_eta]
  exact hasStrictFDerivAt_mallowsParam_matrix
    (hasStrictFDerivAt_score_coord n β₀ hα₀
      (fun a π ↦ mallowsDist a π 1) (fun a π ↦ mallowsDerivDist a π 1)
      fun π ↦ hasStrictDerivAt_mallowsDist hα₀ π 1)
    (hasStrictFDerivAt_score_coord n β₀ hα₀
      (fun a π ↦ mallowsDerivDist a π 1) (fun a π ↦ mallowsSecondDerivDist a π 1)
      fun π ↦ hasStrictDerivAt_mallowsDerivDist α₀ π 1)

/-- **Bartlett Hessian–information identity**: at `θ₀ = mallowsParam α₀ β₀` (`0 < α₀`), the strict
Fréchet derivative of `mallowsPopNegGrad n α₀ β₀` equals `mallowsFisherMatrix n α₀ β₀`. -/
theorem hasStrictFDerivAt_mallowsPopNegGrad_self (n : ℕ) {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) :
    HasStrictFDerivAt (mallowsPopNegGrad n α₀ β₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (mallowsFisherMatrix n α₀ β₀))
      (mallowsParam α₀ β₀) := by
  let θ₀ := mallowsParam α₀ β₀
  have hscore := hasStrictFDerivAt_mallowsPopScore_self n (β₀ := β₀) hα₀
  have hs0 : HasStrictFDerivAt (fun x ↦ mallowsPopScore n α₀ β₀ x 0)
      ((mallowsProj 0).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (mallowsAuxJacobian n α₀ α₀ β₀))) θ₀ :=
    (mallowsProj 0).hasStrictFDerivAt.comp θ₀ hscore
  have hs1 : HasStrictFDerivAt (fun x ↦ mallowsPopScore n α₀ β₀ x 1)
      ((mallowsProj 1).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (mallowsAuxJacobian n α₀ α₀ β₀))) θ₀ :=
    (mallowsProj 1).hasStrictFDerivAt.comp θ₀ hscore
  have hg₀ : HasStrictFDerivAt (fun x ↦ -x 1 * mallowsPopScore n α₀ β₀ x 1)
      ((β₀ ^ 2 * ProbabilityTheory.variance (fun π ↦ mallowsDerivDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 0 +
      (β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 1) θ₀ := by
    refine (((-mallowsProj 1).hasStrictFDerivAt).mul hs1).congr_fderiv ?_
    ext v
    have h0 : mallowsPopScore n α₀ β₀ θ₀ 1 = 0 := by simp [θ₀]
    simp only [h0, θ₀, mallowsParam_one, mallowsAuxJacobian_def, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mallowsProj_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
      ProbabilityTheory.covariance_self (Measurable.of_discrete).aemeasurable]
    ring
  have hg₁ : HasStrictFDerivAt (fun x ↦ -mallowsPopScore n α₀ β₀ x 0)
      ((β₀ * ProbabilityTheory.covariance (fun π ↦ mallowsDerivDist α₀ π 1)
          (fun π ↦ mallowsDist α₀ π 1) (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 0 +
      (ProbabilityTheory.variance (fun π ↦ mallowsDist α₀ π 1)
          (mallowsMeasure n α₀ β₀ 1)) • mallowsProj 1) θ₀ := by
    refine hs0.neg.congr_fderiv ?_
    ext v
    rw [ProbabilityTheory.covariance_comm (fun π ↦ mallowsDerivDist α₀ π 1)]
    simp only [mallowsAuxJacobian_def, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mallowsProj_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
      ProbabilityTheory.covariance_self (Measurable.of_discrete).aemeasurable]
    ring
  exact hasStrictFDerivAt_mallowsParam_matrix hg₀ hg₁

/-- Continuity of `mallowsPopScore n α₀ β₀` on `mallowsParamSpace`. -/
theorem continuousOn_mallowsPopScore (n : ℕ) (α₀ β₀ : ℝ) :
    ContinuousOn (mallowsPopScore n α₀ β₀) mallowsParamSpace := by
  intro x hx
  have hs0 : ContinuousAt (fun y ↦ mallowsPopScore n α₀ β₀ y 0) x := by
    have h1 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun π _ ↦ (hasStrictFDerivAt_mallowsProb n π hx.1).mul
        (hasStrictFDerivAt_comp_mallowsProj_zero (hasStrictDerivAt_mallowsDist hx.1 π 1))
    have h2 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun π _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero
        (hasStrictDerivAt_mallowsDist hx.1 π 1)).const_mul
          (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1)
    have hfn : (fun y ↦ mallowsPopScore n α₀ β₀ y 0) =
        fun y ↦ (∑ π : Equiv.Perm (Fin n),
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦
            mallowsWeight (z 0) (z 1) π 1 / mallowsPartition n (z 0) (z 1) 1) *
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ mallowsDist (z 0) π 1)) y) -
          ∑ π : Equiv.Perm (Fin n),
            (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) * mallowsDist (y 0) π 1 := by
      ext y
      simp [mallowsPopScore_zero, integral_mallowsMeasure]
    rw [hfn]
    exact (h1.sub h2).continuousAt
  have hs1 : ContinuousAt (fun y ↦ mallowsPopScore n α₀ β₀ y 1) x := by
    have h1 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun π _ ↦ (hasStrictFDerivAt_mallowsProb n π hx.1).mul
        (hasStrictFDerivAt_comp_mallowsProj_zero (hasStrictDerivAt_mallowsDerivDist (x 0) π 1))
    have h2 := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      fun π _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero
        (hasStrictDerivAt_mallowsDerivDist (x 0) π 1)).const_mul
          (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1)
    have hfn : (fun y ↦ mallowsPopScore n α₀ β₀ y 1) =
        fun y ↦ (∑ π : Equiv.Perm (Fin n),
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦
            mallowsWeight (z 0) (z 1) π 1 / mallowsPartition n (z 0) (z 1) 1) *
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ mallowsDerivDist (z 0) π 1)) y) -
          ∑ π : Equiv.Perm (Fin n),
            (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) *
              mallowsDerivDist (y 0) π 1 := by
      ext y
      simp [mallowsPopScore_one, integral_mallowsMeasure]
    rw [hfn]
    exact (h1.sub h2).continuousAt
  have hfn_eta : mallowsPopScore n α₀ β₀ =
      fun y ↦ mallowsPopScore n α₀ β₀ y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        mallowsPopScore n α₀ β₀ y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun y ↦ (mallowsParam_eta (mallowsPopScore n α₀ β₀ y)).symm.trans
      (mallowsParam_eq_smul_single _ _)
  rw [hfn_eta]
  exact ((hs0.smul continuousAt_const).add (hs1.smul continuousAt_const)).continuousWithinAt

/-- **Local diffeomorphism and isolated zero of `mallowsPopScore`**: for $n \ge 3$, $\alpha_0 > 0$,
$\beta_0 > 0$, there exists an open neighborhood $U \subseteq (0, \infty)^2$ of
$\theta_0 = (\alpha_0, \beta_0)$ on which `mallowsPopScore n α₀ β₀` is injective and has $\theta_0$
as its unique zero. -/
theorem exists_open_unique_zero_mallowsPopScore {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ U ⊆ mallowsParamSpace ∧ mallowsParam α₀ β₀ ∈ U ∧
        InjOn (mallowsPopScore n α₀ β₀) U ∧
        ∀ θ ∈ U, mallowsPopScore n α₀ β₀ θ = 0 ↔ θ = mallowsParam α₀ β₀ := by
  have hderiv : HasStrictFDerivAt (mallowsPopScore n α₀ β₀)
      (((mallowsAuxJacobian n α₀ α₀ β₀).toEuclideanCLE
        (det_mallowsAuxJacobian_diag_ne_zero hn hα₀ hβ₀)) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (mallowsParam α₀ β₀) := by
    rw [Matrix.coe_toEuclideanCLE]
    exact hasStrictFDerivAt_mallowsPopScore_self n hα₀
  let e := hderiv.toOpenPartialHomeomorph (mallowsPopScore n α₀ β₀)
  have hcoe : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      mallowsPopScore n α₀ β₀ := hderiv.toOpenPartialHomeomorph_coe
  have hinj : InjOn (mallowsPopScore n α₀ β₀) e.source := hcoe ▸ e.injOn
  refine ⟨e.source ∩ mallowsParamSpace, e.open_source.inter isOpen_mallowsParamSpace,
    inter_subset_right, ⟨hderiv.mem_toOpenPartialHomeomorph_source, hα₀, hβ₀⟩,
    hinj.mono inter_subset_left, fun θ hθ ↦ ⟨fun h0 ↦ ?_, fun heq ↦ by simp [heq]⟩⟩
  exact hinj hθ.1 hderiv.mem_toOpenPartialHomeomorph_source
    (h0.trans (mallowsPopScore_self n α₀ β₀).symm)

/-- On every compact subset $K \subseteq (0, \infty)^2$ on which $\theta_0 = (\alpha_0, \beta_0)$
is the unique zero of `mallowsPopScore n α₀ β₀`, the restricted population score satisfies
`ProbabilityTheory.HasIdentifiableZero`. -/
theorem hasIdentifiableZero_mallowsPopScore_of_compact_subset (n : ℕ) {α₀ β₀ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ K)
    (huniq : ∀ θ ∈ K, mallowsPopScore n α₀ β₀ θ = 0 → θ = mallowsParam α₀ β₀) :
    ProbabilityTheory.HasIdentifiableZero
      (K.domRestrict (mallowsPopScore n α₀ β₀)) ⟨mallowsParam α₀ β₀, hθ₀⟩ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (K.domRestrict (mallowsPopScore n α₀ β₀)) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((continuousOn_mallowsPopScore n α₀ β₀).mono hK_sub)
  exact ProbabilityTheory.hasIdentifiableZero_of_compact hcont (mallowsPopScore_self n α₀ β₀)
    fun θ hne h0 ↦ hne (Subtype.ext (huniq θ.1 θ.2 h0))

/-- For all $n \ge 3$, $\alpha_0 > 0$, $\beta_0 > 0$, there exists $r_0 > 0$ such that
`Metric.closedBall (mallowsParam α₀ β₀) r₀ ⊆ mallowsParamSpace` and `mallowsPopScore n α₀ β₀`
satisfies `ProbabilityTheory.HasIdentifiableZero` on that closed ball. -/
theorem exists_closedBall_hasIdentifiableZero_mallowsPopScore {n : ℕ} (hn : 3 ≤ n) {α₀ β₀ : ℝ}
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    ∃ (r₀ : ℝ) (hr₀ : 0 < r₀),
      Metric.closedBall (mallowsParam α₀ β₀) r₀ ⊆ mallowsParamSpace ∧
        ProbabilityTheory.HasIdentifiableZero
          ((Metric.closedBall (mallowsParam α₀ β₀) r₀).domRestrict (mallowsPopScore n α₀ β₀))
          ⟨mallowsParam α₀ β₀, Metric.mem_closedBall_self hr₀.le⟩ := by
  obtain ⟨U, hU_open, hU_sub, hθ₀_U, _, hU_zero⟩ :=
    exists_open_unique_zero_mallowsPopScore hn hα₀ hβ₀
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (mallowsParam α₀ β₀) hθ₀_U
  let r₀ : ℝ := ε / 2
  have hr₀_pos : 0 < r₀ := half_pos hε_pos
  have hcball_U : Metric.closedBall (mallowsParam α₀ β₀) r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball
  exact ⟨r₀, hr₀_pos, hcball_U.trans hU_sub,
    hasIdentifiableZero_mallowsPopScore_of_compact_subset n
      (isCompact_closedBall (mallowsParam α₀ β₀) r₀) (hcball_U.trans hU_sub)
      (Metric.mem_closedBall_self hr₀_pos.le) fun θ hθ h0 ↦ (hU_zero θ (hcball_U hθ)).mp h0⟩

/-- **Global `HasIdentifiableZero` for $n = 3$**: for $\alpha_0 > 0, \beta_0 > 0$, on every compact
subset $K \subseteq (0, \infty)^2$ containing $\theta_0 = (\alpha_0, \beta_0)$,
`mallowsPopScore 3 α₀ β₀` satisfies `ProbabilityTheory.HasIdentifiableZero`. -/
theorem hasIdentifiableZero_mallowsPopScore_three {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hK_sub : K ⊆ mallowsParamSpace)
    (hθ₀ : mallowsParam α₀ β₀ ∈ K) :
    ProbabilityTheory.HasIdentifiableZero
      (K.domRestrict (mallowsPopScore 3 α₀ β₀)) ⟨mallowsParam α₀ β₀, hθ₀⟩ :=
  hasIdentifiableZero_mallowsPopScore_of_compact_subset 3 hK hK_sub hθ₀
    fun _ hθ h0 ↦ (mallowsPopScore_eq_zero_iff_three hα₀ hβ₀ (hK_sub hθ)).mp h0

/-! ### 3. Repaired High-Dispersion Concentration ($\beta_m \to +\infty$) -/

/-- **Concentration as $\beta_m \to +\infty$**: for any $n$, any fixed
$\alpha > 0$, and any parameter sequence $\theta_m$ with eventually $\theta_{m, 0} > 0$ (requiring
no uniform positive lower bound on $\theta_{m, 0}$) and $\theta_{m, 1} \to +\infty$,
`mallowsAuxMap n α (θ m) → 0`. -/
theorem tendsto_mallowsAuxMap_zero_of_tendsto_beta_atTop (n : ℕ) {α : ℝ} (hα : 0 < α)
    {θ : ℕ → EuclideanSpace ℝ (Fin 2)} (hα_pos : ∀ᶠ m in atTop, 0 < θ m 0)
    (hβ_top : Tendsto (fun m ↦ θ m 1) atTop atTop) :
    Tendsto (fun m ↦ mallowsAuxMap n α (θ m)) atTop (𝓝 0) := by
  have htwo_top : Tendsto (fun m ↦ 2 * θ m 1) atTop atTop :=
    Tendsto.const_mul_atTop zero_lt_two hβ_top
  have hexp_zero : Tendsto (fun m ↦ Real.exp (-2 * θ m 1)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp htwo_top).congr fun m ↦ (neg_mul 2 (θ m 1)).symm)
  have hbound : ∀ {g : Equiv.Perm (Fin n) → ℝ}, (∀ π, 0 ≤ g π) → g 1 = 0 →
      Tendsto (fun m ↦ ∫ π, g π ∂mallowsMeasure n (θ m 0) (θ m 1) 1) atTop (𝓝 0) := by
    intro g hg_nn hg1
    refine squeeze_zero' (Eventually.of_forall fun m ↦ integral_nonneg hg_nn) ?_
      (by simpa only [mul_zero] using hexp_zero.const_mul (∑ π : Equiv.Perm (Fin n), g π))
    filter_upwards [hα_pos, hβ_top.eventually (eventually_ge_atTop 0)] with m hmα hmβ
    rw [integral_mallowsMeasure]
    have hZ_ge : 1 ≤ mallowsPartition n (θ m 0) (θ m 1) 1 := by
      have h1 : (1 : ℝ) = mallowsWeight (n := n) (θ m 0) (θ m 1) 1 1 := by
        simp [mallowsWeight_def, mallowsDist_self hmα]
      rw [h1, mallowsPartition_def]
      exact Finset.single_le_sum (fun π _ ↦ mallowsWeight_nonneg _ _ π 1) (Finset.mem_univ 1)
    have hterm : ∀ π : Equiv.Perm (Fin n),
        (mallowsWeight (θ m 0) (θ m 1) π 1 / mallowsPartition n (θ m 0) (θ m 1) 1) * g π ≤
          g π * Real.exp (-2 * θ m 1) := by
      intro π
      by_cases hπ : π = 1
      · subst hπ
        simp [hg1]
      · have hd2 : 2 ≤ mallowsDist (θ m 0) π 1 := two_le_mallowsDist_of_ne hmα.le hπ
        have hw_le : mallowsWeight (θ m 0) (θ m 1) π 1 ≤ Real.exp (-2 * θ m 1) := by
          rw [mallowsWeight_def]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hdiv_le : mallowsWeight (θ m 0) (θ m 1) π 1 / mallowsPartition n (θ m 0) (θ m 1) 1 ≤
            Real.exp (-2 * θ m 1) :=
          (div_le_self (mallowsWeight_nonneg _ _ π 1) hZ_ge).trans hw_le
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdiv_le (hg_nn π)
    exact (Finset.sum_le_sum fun π _ ↦ hterm π).trans_eq (Finset.sum_mul _ _ _).symm
  have ht0 : Tendsto (fun m ↦ mallowsAuxMap n α (θ m) 0) atTop (𝓝 0) :=
    hbound (fun π ↦ mallowsDist_nonneg α π 1) (mallowsDist_self hα 1)
  have ht1 : Tendsto (fun m ↦ mallowsAuxMap n α (θ m) 1) atTop (𝓝 0) :=
    hbound (fun π ↦ mallowsDerivDist_nonneg α π 1) (mallowsDerivDist_self α 1)
  have hfn : (fun m ↦ mallowsAuxMap n α (θ m)) =
      fun m ↦ mallowsAuxMap n α (θ m) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        mallowsAuxMap n α (θ m) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun m ↦ mallowsParam_eq_smul_single _ _
  rw [hfn]
  simpa using (ht0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (ht1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

end Papers.arxiv_2507_08108

end
