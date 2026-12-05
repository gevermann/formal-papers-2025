module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Henneking, Sreeram Venkat, Omar
   Ghattas, "Goal-Oriented Real-Time Bayesian Inference for Linear Autonomous Dynamical Systems
   With Application to Digital Twins for Tsunami Early Warning", arXiv:2501.14911,
   https://arxiv.org/abs/2501.14911, DOI: https://doi.org/10.1016/j.jcp.2026.114682. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Bayesian Inverse Problems and Goal-Oriented Inference

Formalization of the finite-dimensional linear Gaussian Bayesian inverse problem and goal-oriented
Bayesian inference from `2_background.tex` (lines 134–241).

## Main declarations

* **MAP estimation & posterior Hessian (`\label{eq:mmap-problem}`, `\label{eq:Hessian}`)**:
  `Papers.arxiv_2501_14911.bayesianHessian`, `Papers.arxiv_2501_14911.posteriorCov`,
  `Papers.arxiv_2501_14911.negLogPosterior`, `Papers.arxiv_2501_14911.mapPoint`,
  `Papers.arxiv_2501_14911.posDef_bayesianHessian`, `Papers.arxiv_2501_14911.posDef_posteriorCov`,
  `Papers.arxiv_2501_14911.bayesianHessian_mulVec_mapPoint`,
  `Papers.arxiv_2501_14911.negLogPosterior_eq_min_add_quad`,
  `Papers.arxiv_2501_14911.negLogPosterior_mapPoint_le`,
  `Papers.arxiv_2501_14911.eq_mapPoint_of_negLogPosterior_le`.
* **Gaussian density Bayes rule**:
  `Papers.arxiv_2501_14911.multivariateGaussianPDFReal_likelihood_mul_prior`.
* **Measure-theoretic Bayesian conditioning**:
  `Papers.arxiv_2501_14911.posDef_linearGaussianJointCov`,
  `Papers.arxiv_2501_14911.hasLaw_pair_linearGaussian`,
  `Papers.arxiv_2501_14911.gaussianCondMean_linearGaussian_eq_mapPoint`,
  `Papers.arxiv_2501_14911.gaussianCondCov_linearGaussian_eq_posteriorCov`,
  `Papers.arxiv_2501_14911.condDistrib_linearGaussian`.
* **Goal-oriented Bayesian inference (`\label{eq:qoi-posterior}`)**:
  `Papers.arxiv_2501_14911.qoiPriorMean`, `Papers.arxiv_2501_14911.qoiPriorCov`,
  `Papers.arxiv_2501_14911.qoiMapPoint`, `Papers.arxiv_2501_14911.qoiPostCov`,
  `Papers.arxiv_2501_14911.map_qoi_priorGaussian`,
  `Papers.arxiv_2501_14911.map_qoi_posteriorGaussian`,
  `Papers.arxiv_2501_14911.condDistrib_qoi_linearGaussian`.
* **Non-vacuity witnesses**: `Papers.arxiv_2501_14911.bayesianInverse_fin2_witness`,
  `Papers.arxiv_2501_14911.bayesianInverse_fin2_condDistrib_witness`.

## Source correspondence

Corresponds to `JCP-tsunami-paper.tex` (arXiv:2501.14911), Section 2:
* `\label{eq:mmap-problem}`: `Papers.arxiv_2501_14911.mapPoint`,
  `Papers.arxiv_2501_14911.bayesianHessian_mulVec_mapPoint`,
  `Papers.arxiv_2501_14911.negLogPosterior_mapPoint_le`,
  `Papers.arxiv_2501_14911.eq_mapPoint_of_negLogPosterior_le`.
* `\label{eq:Hessian}`: `Papers.arxiv_2501_14911.bayesianHessian`,
  `Papers.arxiv_2501_14911.posteriorCov`,
  `Papers.arxiv_2501_14911.posDef_bayesianHessian`, `Papers.arxiv_2501_14911.posDef_posteriorCov`.
* `\label{eq:qoi-posterior}`: `Papers.arxiv_2501_14911.qoiPriorMean`,
  `Papers.arxiv_2501_14911.qoiPriorCov`,
  `Papers.arxiv_2501_14911.qoiMapPoint`, `Papers.arxiv_2501_14911.qoiPostCov`,
  `Papers.arxiv_2501_14911.map_qoi_priorGaussian`,
  `Papers.arxiv_2501_14911.map_qoi_posteriorGaussian`,
  `Papers.arxiv_2501_14911.condDistrib_qoi_linearGaussian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2501_14911

/-! ### 1. Hessian, posterior covariance, negative log-posterior, and MAP point -/

section MAPEstimator

variable {ιm ιd : Type*} [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- The Hessian `Fᵀ * Γnoise⁻¹ * F + Γprior⁻¹` of the negative log-posterior. -/
noncomputable def bayesianHessian (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : Matrix ιm ιm ℝ := Fᵀ * Γnoise⁻¹ * F + Γprior⁻¹

/-- Definitional equation for `Papers.arxiv_2501_14911.bayesianHessian`. -/
theorem bayesianHessian_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : bayesianHessian F Γprior Γnoise = Fᵀ * Γnoise⁻¹ * F + Γprior⁻¹ :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2501_14911.bayesianHessian`. -/
@[simp, grind =]
theorem bayesianHessian_apply (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (i j : ιm) :
    bayesianHessian F Γprior Γnoise i j = (Fᵀ * Γnoise⁻¹ * F) i j + Γprior⁻¹ i j := rfl

/-- The posterior covariance `(bayesianHessian F Γprior Γnoise)⁻¹`. -/
noncomputable def posteriorCov (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : Matrix ιm ιm ℝ := (bayesianHessian F Γprior Γnoise)⁻¹

/-- Definitional equation for `Papers.arxiv_2501_14911.posteriorCov`. -/
theorem posteriorCov_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) :
    posteriorCov F Γprior Γnoise = (bayesianHessian F Γprior Γnoise)⁻¹ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2501_14911.posteriorCov`. -/
@[simp, grind =]
theorem posteriorCov_apply (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (i j : ιm) :
    posteriorCov F Γprior Γnoise i j = (bayesianHessian F Γprior Γnoise)⁻¹ i j := rfl

/-- The negative log-posterior objective
`(1 / 2) ‖F m - dobs‖_{Γnoise⁻¹}² + (1 / 2) ‖m - mprior‖_{Γprior⁻¹}²`. -/
noncomputable def negLogPosterior (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) (m : ιm → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (F *ᵥ m - dobs) (Γnoise⁻¹ *ᵥ (F *ᵥ m - dobs)) +
    (1 / 2 : ℝ) * dotProduct (m - mprior) (Γprior⁻¹ *ᵥ (m - mprior))

/-- Definitional equation for `Papers.arxiv_2501_14911.negLogPosterior`. -/
theorem negLogPosterior_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    negLogPosterior F Γprior Γnoise mprior dobs = fun m ↦
      (1 / 2 : ℝ) * dotProduct (F *ᵥ m - dobs) (Γnoise⁻¹ *ᵥ (F *ᵥ m - dobs)) +
        (1 / 2 : ℝ) * dotProduct (m - mprior) (Γprior⁻¹ *ᵥ (m - mprior)) := rfl

/-- Evaluation of `Papers.arxiv_2501_14911.negLogPosterior` at `m`. -/
@[simp, grind =]
theorem negLogPosterior_apply (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) (m : ιm → ℝ) :
    negLogPosterior F Γprior Γnoise mprior dobs m =
      (2 : ℝ)⁻¹ * dotProduct (F *ᵥ m - dobs) (Γnoise⁻¹ *ᵥ (F *ᵥ m - dobs)) +
        (2 : ℝ)⁻¹ * dotProduct (m - mprior) (Γprior⁻¹ *ᵥ (m - mprior)) := by
  simp [negLogPosterior_def]

/-- The maximum a posteriori (MAP) estimator
`posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior)`. -/
noncomputable def mapPoint (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) : ιm → ℝ :=
  posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior)

/-- Definitional equation for `Papers.arxiv_2501_14911.mapPoint`. -/
theorem mapPoint_def (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    mapPoint F Γprior Γnoise mprior dobs =
      posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2501_14911.mapPoint`. -/
@[simp, grind =]
theorem mapPoint_apply (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) (i : ιm) :
    mapPoint F Γprior Γnoise mprior dobs i =
      (posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior)) i := rfl

/-- When `Γprior` and `Γnoise` are positive definite, `bayesianHessian` is positive definite. -/
theorem posDef_bayesianHessian (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (bayesianHessian F Γprior Γnoise).PosDef := by
  rw [bayesianHessian_def, add_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial F]
  exact hΓp.inv.add_conjTranspose_mul_posSemidef_mul hΓn.inv.posSemidef F

/-- When `Γprior` and `Γnoise` are positive definite, `bayesianHessian` is a unit. -/
theorem isUnit_bayesianHessian (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    IsUnit (bayesianHessian F Γprior Γnoise) := (posDef_bayesianHessian F hΓp hΓn).isUnit

/-- When `Γprior` and `Γnoise` are positive definite, `posteriorCov` is positive definite. -/
theorem posDef_posteriorCov (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (posteriorCov F Γprior Γnoise).PosDef := (posDef_bayesianHessian F hΓp hΓn).inv

/-- When `Γprior` and `Γnoise` are positive definite, `posteriorCov` is a unit. -/
theorem isUnit_posteriorCov (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    IsUnit (posteriorCov F Γprior Γnoise) := (posDef_posteriorCov F hΓp hΓn).isUnit

/-- Linear system solved by `mapPoint`:
`bayesianHessian F Γprior Γnoise *ᵥ mapPoint ... = (Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior`. -/
theorem bayesianHessian_mulVec_mapPoint (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    bayesianHessian F Γprior Γnoise *ᵥ mapPoint F Γprior Γnoise mprior dobs =
      (Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bayesianHessian F hΓp hΓn)
  rw [mapPoint_def, posteriorCov_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (u v : n → ℝ) : dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [dotProduct_comm u, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt]

private lemma quadForm_add_eq {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (x y : n → ℝ) :
    dotProduct (x + y) (A *ᵥ (x + y)) =
      dotProduct x (A *ᵥ x) + 2 * dotProduct y (A *ᵥ x) + dotProduct y (A *ᵥ y) := by
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_symm hA x y]; ring

private lemma quadForm_sub_eq {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (x y : n → ℝ) :
    dotProduct (x - y) (A *ᵥ (x - y)) =
      dotProduct x (A *ᵥ x) - 2 * dotProduct y (A *ᵥ x) + dotProduct y (A *ᵥ y) := by
  simpa [sub_eq_add_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct] using
    quadForm_add_eq hA x (-y)

private lemma dotProduct_mulVec_left_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma quadForm_bayesianHessian_eq (F : Matrix ιd ιm ℝ)
    (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) (δ : ιm → ℝ) :
    dotProduct (F *ᵥ δ) (Γnoise⁻¹ *ᵥ (F *ᵥ δ)) + dotProduct δ (Γprior⁻¹ *ᵥ δ) =
      dotProduct δ (bayesianHessian F Γprior Γnoise *ᵥ δ) := by
  rw [dotProduct_mulVec_left_transpose]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  rw [← dotProduct_add, ← Matrix.add_mulVec, ← bayesianHessian_def]

/-- Exact completion of squares for the negative log-posterior around the MAP estimator. -/
theorem negLogPosterior_eq_min_add_quad (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) (m : ιm → ℝ) :
    negLogPosterior F Γprior Γnoise mprior dobs m =
      negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) +
        (1 / 2 : ℝ) * dotProduct (m - mapPoint F Γprior Γnoise mprior dobs)
          (bayesianHessian F Γprior Γnoise *ᵥ (m - mapPoint F Γprior Γnoise mprior dobs)) := by
  set mMap := mapPoint F Γprior Γnoise mprior dobs; set δ := m - mMap
  have hm : m = mMap + δ := (add_sub_cancel mMap m).symm
  have hF : F *ᵥ m - dobs = (F *ᵥ mMap - dobs) + F *ᵥ δ := by rw [hm, Matrix.mulVec_add]; ring_nf
  have hP : m - mprior = (mMap - mprior) + δ := by rw [hm]; ring_nf
  have hGrad : Fᵀ *ᵥ (Γnoise⁻¹ *ᵥ (F *ᵥ mMap - dobs)) + Γprior⁻¹ *ᵥ (mMap - mprior) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hH := bayesianHessian_mulVec_mapPoint F hΓp hΓn mprior dobs
    rw [bayesianHessian_def, Matrix.add_mulVec] at hH
    have hDiff : (Fᵀ * Γnoise⁻¹ * F) *ᵥ mMap - (Fᵀ * Γnoise⁻¹) *ᵥ dobs +
        (Γprior⁻¹ *ᵥ mMap - Γprior⁻¹ *ᵥ mprior) =
        ((Fᵀ * Γnoise⁻¹ * F) *ᵥ mMap + Γprior⁻¹ *ᵥ mMap) -
          ((Fᵀ * Γnoise⁻¹) *ᵥ dobs + Γprior⁻¹ *ᵥ mprior) := by abel
    rw [hDiff, sub_eq_zero]; exact hH
  have hCross : dotProduct (F *ᵥ δ) (Γnoise⁻¹ *ᵥ (F *ᵥ mMap - dobs)) +
      dotProduct δ (Γprior⁻¹ *ᵥ (mMap - mprior)) = 0 := by
    rw [dotProduct_mulVec_left_transpose, ← dotProduct_add, hGrad, dotProduct_zero]
  rw [negLogPosterior_def]; dsimp only
  rw [hF, hP, quadForm_add_eq hΓn.inv.isHermitian, quadForm_add_eq hΓp.inv.isHermitian]
  linarith [hCross, quadForm_bayesianHessian_eq F Γprior Γnoise δ]

/-- The MAP estimator `mapPoint` minimizes `negLogPosterior` globally. -/
theorem negLogPosterior_mapPoint_le (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) (m : ιm → ℝ) :
    negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) ≤
      negLogPosterior F Γprior Γnoise mprior dobs m := by
  rw [negLogPosterior_eq_min_add_quad F hΓp hΓn mprior dobs m]
  have hquad : 0 ≤ dotProduct (m - mapPoint F Γprior Γnoise mprior dobs)
      (bayesianHessian F Γprior Γnoise *ᵥ (m - mapPoint F Γprior Γnoise mprior dobs)) := by
    simpa [star_trivial] using
      (posDef_bayesianHessian F hΓp hΓn).posSemidef.dotProduct_mulVec_nonneg
        (m - mapPoint F Γprior Γnoise mprior dobs)
  linarith

/-- The MAP estimator is a global minimizer of `negLogPosterior` on `Set.univ`. -/
theorem isMinOn_negLogPosterior_mapPoint (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    IsMinOn (negLogPosterior F Γprior Γnoise mprior dobs) Set.univ
      (mapPoint F Γprior Γnoise mprior dobs) :=
  fun m _ ↦ negLogPosterior_mapPoint_le F hΓp hΓn mprior dobs m

/-- Strict uniqueness of the global minimizer of `negLogPosterior`. -/
theorem eq_mapPoint_of_negLogPosterior_le (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) {m : ιm → ℝ}
    (hm : negLogPosterior F Γprior Γnoise mprior dobs m ≤
      negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs)) :
    m = mapPoint F Γprior Γnoise mprior dobs := by
  rw [negLogPosterior_eq_min_add_quad F hΓp hΓn mprior dobs m] at hm
  by_contra hne
  have hpos : 0 < dotProduct (m - mapPoint F Γprior Γnoise mprior dobs)
      (bayesianHessian F Γprior Γnoise *ᵥ (m - mapPoint F Γprior Γnoise mprior dobs)) := by
    simpa [star_trivial] using
      (posDef_bayesianHessian F hΓp hΓn).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Any parameter vector distinct from `mapPoint` strictly increases `negLogPosterior`. -/
theorem negLogPosterior_mapPoint_lt_of_ne (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) {m : ιm → ℝ}
    (hne : m ≠ mapPoint F Γprior Γnoise mprior dobs) :
    negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) <
      negLogPosterior F Γprior Γnoise mprior dobs m :=
  lt_of_not_ge fun hle ↦ hne (eq_mapPoint_of_negLogPosterior_le F hΓp hΓn mprior dobs hle)

end MAPEstimator

/-! ### 2. Bayes' theorem for Gaussian densities -/

section GaussianDensityBayes

variable {ιm ιd : Type*} [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

omit [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd] in
/-- The marginal data covariance `Γnoise + F * Γprior * Fᵀ` is positive definite. -/
theorem posDef_dataMarginalCov [Finite ιd] (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (Γnoise + F * Γprior * Fᵀ).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial F]
  exact hΓn.add_mul_posSemidef_mul_conjTranspose hΓp.posSemidef F

/-- Determinant factorization:
`(Γnoise + F * Γprior * Fᵀ).det * (posteriorCov F Γprior Γnoise).det = Γnoise.det * Γprior.det`. -/
theorem det_dataMarginalCov_mul_posteriorCov (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (Γnoise + F * Γprior * Fᵀ).det * (posteriorCov F Γprior Γnoise).det =
      Γnoise.det * Γprior.det := by
  have hdetM : (Γnoise + F * Γprior * Fᵀ).det =
      Γnoise.det * Γprior.det * (bayesianHessian F Γprior Γnoise).det := by
    rw [Matrix.det_add_mul_mul_eq_mul_det F Fᵀ hΓn.isUnit hΓp.isUnit, bayesianHessian_def, add_comm]
  have hHdet := (posDef_bayesianHessian F hΓp hΓn).det_pos.ne'
  rw [hdetM, posteriorCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_assoc,
    mul_inv_cancel₀ hHdet, mul_one]

/-- The minimum value of `negLogPosterior` equals the Mahalanobis quadratic form of the
innovation `dobs - F *ᵥ mprior` against `Γnoise + F * Γprior * Fᵀ`. -/
theorem negLogPosterior_mapPoint_eq (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ}
    {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) =
      (1 / 2 : ℝ) * dotProduct (dobs - F *ᵥ mprior)
        ((Γnoise + F * Γprior * Fᵀ)⁻¹ *ᵥ (dobs - F *ᵥ mprior)) := by
  set mMap := mapPoint F Γprior Γnoise mprior dobs
  set δ := mMap - mprior
  set r := dobs - F *ᵥ mprior
  have hHδ : bayesianHessian F Γprior Γnoise *ᵥ δ = (Fᵀ * Γnoise⁻¹) *ᵥ r := by
    rw [Matrix.mulVec_sub, bayesianHessian_mulVec_mapPoint F hΓp hΓn mprior dobs,
      bayesianHessian_def, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel
  have hδ : δ = posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ r) := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_bayesianHessian F hΓp hΓn)
    rw [← hHδ, posteriorCov_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  have hFm : F *ᵥ mMap - dobs = F *ᵥ δ - r := by simp only [δ, r, Matrix.mulVec_sub]; abel
  have hCross : dotProduct r (Γnoise⁻¹ *ᵥ (F *ᵥ δ)) =
      dotProduct δ (bayesianHessian F Γprior Γnoise *ᵥ δ) := by
    rw [← dotProduct_mulVec_symm hΓn.inv.isHermitian, dotProduct_mulVec_left_transpose,
      Matrix.mulVec_mulVec, ← hHδ,
      dotProduct_mulVec_symm (posDef_bayesianHessian F hΓp hΓn).isHermitian]
  have hWoodbury : (Γnoise + F * Γprior * Fᵀ)⁻¹ =
      Γnoise⁻¹ - Γnoise⁻¹ * F * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, add_comm, posteriorCov_def,
      bayesianHessian_def, Matrix.mul_assoc] using Matrix.PosDef.woodbury_inv_eq_sub' hΓn hΓp F
  have hSubTerm : dotProduct δ (bayesianHessian F Γprior Γnoise *ᵥ δ) =
      dotProduct r ((Γnoise⁻¹ * F * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ r) := by
    nth_rw 1 [hδ]; rw [hHδ]
    have hΓnt : (Γnoise⁻¹)ᵀ = Γnoise⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hΓn.inv.isHermitian.eq
    have hPostt : (posteriorCov F Γprior Γnoise)ᵀ = posteriorCov F Γprior Γnoise := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posDef_posteriorCov F hΓp hΓn).isHermitian.eq
    rw [dotProduct_mulVec_left_transpose, hPostt,
      dotProduct_mulVec_left_transpose (Fᵀ * Γnoise⁻¹), Matrix.transpose_mul,
      Matrix.transpose_transpose, hΓnt]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [negLogPosterior_def]; dsimp only
  rw [hFm, quadForm_sub_eq hΓn.inv.isHermitian (F *ᵥ δ) r]
  have hRHS : dotProduct r (Γnoise⁻¹ *ᵥ r) -
        dotProduct r ((Γnoise⁻¹ * F * posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ r) =
      dotProduct r ((Γnoise + F * Γprior * Fᵀ)⁻¹ *ᵥ r) := by
    rw [hWoodbury, Matrix.sub_mulVec, dotProduct_sub]
  linarith [hCross, quadForm_bayesianHessian_eq F Γprior Γnoise δ, hSubTerm, hRHS]

private lemma inner_euclidean_matrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x - y, A.toEuclideanLin (x - y)⟫ = dotProduct (x.ofLp - y.ofLp) (A *ᵥ (x.ofLp - y.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_sub]

/-- **Bayes' theorem for finite-dimensional Gaussian densities**: the product of the Gaussian
likelihood density at `dobs` and the Gaussian prior density at `m` equals the marginal data
density at `dobs` (independent of `m`) times the Gaussian posterior density at `m`. -/
theorem multivariateGaussianPDFReal_likelihood_mul_prior (F : Matrix ιd ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef)
    (hΓn : Γnoise.PosDef) (mprior : EuclideanSpace ℝ ιm) (dobs : EuclideanSpace ℝ ιd)
    (m : EuclideanSpace ℝ ιm) :
    multivariateGaussianPDFReal (WithLp.toLp 2 (F *ᵥ m.ofLp)) Γnoise dobs *
        multivariateGaussianPDFReal mprior Γprior m =
      multivariateGaussianPDFReal (F.toEuclideanLin mprior) (Γnoise + F * Γprior * Fᵀ) dobs *
        multivariateGaussianPDFReal (WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior.ofLp dobs.ofLp))
          (posteriorCov F Γprior Γnoise) m := by
  have hMpd := posDef_dataMarginalCov F hΓp hΓn; have hPpd := posDef_posteriorCov F hΓp hΓn
  have hdetProd : (Γnoise + F * Γprior * Fᵀ).det ^ (-(1 : ℝ) / 2) *
        (posteriorCov F Γprior Γnoise).det ^ (-(1 : ℝ) / 2) =
      Γnoise.det ^ (-(1 : ℝ) / 2) * Γprior.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hMpd.det_pos.le hPpd.det_pos.le,
      det_dataMarginalCov_mul_posteriorCov F hΓp hΓn, Real.mul_rpow hΓn.det_pos.le hΓp.det_pos.le]
  have hHinv : (posteriorCov F Γprior Γnoise)⁻¹ = bayesianHessian F Γprior Γnoise := by
    have : Invertible (bayesianHessian F Γprior Γnoise) :=
      (isUnit_bayesianHessian F hΓp hΓn).invertible
    rw [posteriorCov_def, Matrix.inv_inv_of_invertible]
  have hExpL : -⟪dobs - WithLp.toLp 2 (F *ᵥ m.ofLp),
          Γnoise⁻¹.toEuclideanLin (dobs - WithLp.toLp 2 (F *ᵥ m.ofLp))⟫ / 2 +
        -⟪m - mprior, Γprior⁻¹.toEuclideanLin (m - mprior)⟫ / 2 =
      -negLogPosterior F Γprior Γnoise mprior.ofLp dobs.ofLp m.ofLp := by
    rw [inner_euclidean_matrix_eq, inner_euclidean_matrix_eq]
    have hneg : dobs.ofLp - (WithLp.toLp 2 (F *ᵥ m.ofLp)).ofLp = -(F *ᵥ m.ofLp - dobs.ofLp) := by
      simp
    rw [hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, negLogPosterior_def]
    dsimp only; ring
  have hExpR : -⟪dobs - F.toEuclideanLin mprior,
          (Γnoise + F * Γprior * Fᵀ)⁻¹.toEuclideanLin (dobs - F.toEuclideanLin mprior)⟫ / 2 +
        -⟪m - WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior.ofLp dobs.ofLp),
          (posteriorCov F Γprior Γnoise)⁻¹.toEuclideanLin
            (m - WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior.ofLp dobs.ofLp))⟫ / 2 =
      -negLogPosterior F Γprior Γnoise mprior.ofLp dobs.ofLp m.ofLp := by
    rw [inner_euclidean_matrix_eq, inner_euclidean_matrix_eq, hHinv,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_toLp]
    linarith [negLogPosterior_mapPoint_eq F hΓp hΓn mprior.ofLp dobs.ofLp,
      negLogPosterior_eq_min_add_quad F hΓp hΓn mprior.ofLp dobs.ofLp m.ofLp]
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  calc
    (2 * π) ^ (-(Fintype.card ιd : ℝ) / 2) * Γnoise.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪dobs - WithLp.toLp 2 (F *ᵥ m.ofLp),
          Γnoise⁻¹.toEuclideanLin (dobs - WithLp.toLp 2 (F *ᵥ m.ofLp))⟫ / 2) *
        ((2 * π) ^ (-(Fintype.card ιm : ℝ) / 2) * Γprior.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪m - mprior, Γprior⁻¹.toEuclideanLin (m - mprior)⟫ / 2))
        = (2 * π) ^ (-(Fintype.card ιd : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ιm : ℝ) / 2) *
            (Γnoise.det ^ (-(1 : ℝ) / 2) * Γprior.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-negLogPosterior F Γprior Γnoise mprior.ofLp dobs.ofLp m.ofLp) := by
          rw [← hExpL, Real.exp_add]; ring
    _ = (2 * π) ^ (-(Fintype.card ιd : ℝ) / 2) * (2 * π) ^ (-(Fintype.card ιm : ℝ) / 2) *
            ((Γnoise + F * Γprior * Fᵀ).det ^ (-(1 : ℝ) / 2) *
              (posteriorCov F Γprior Γnoise).det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-negLogPosterior F Γprior Γnoise mprior.ofLp dobs.ofLp m.ofLp) := by
          rw [hdetProd]
    _ = _ := by rw [← hExpR, Real.exp_add]; ring

end GaussianDensityBayes

/-! ### 3. Measure-theoretic Bayesian conditioning via joint Gaussian and Woodbury -/

section BayesianConditioning

private lemma posSemidef_fromBlocks_diag {ιm ιd : Type*} [Finite ιm] [Finite ιd]
    {A : Matrix ιm ιm ℝ} {D : Matrix ιd ιd ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix ιm ιd ℝ) (0 : Matrix ιd ιm ℝ) D).PosSemidef := by
  have := Fintype.ofFinite ιm; have := Fintype.ofFinite ιd
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hD.isHermitian) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, Function.star_sumElim, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_diag {ιm ιd : Type*} [Finite ιm] [Finite ιd]
    {A : Matrix ιm ιm ℝ} {D : Matrix ιd ιd ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A (0 : Matrix ιm ιd ℝ) (0 : Matrix ιd ιm ℝ) D).PosDef := by
  have := Fintype.ofFinite ιm; have := Fintype.ofFinite ιd
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hA.isHermitian.fromBlocks Matrix.conjTranspose_zero hD.isHermitian) fun x hx ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, Function.star_sumElim, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hL := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hR := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  by_cases hxL : x ∘ Sum.inl = 0
  · have hxR : x ∘ Sum.inr ≠ 0 := fun h0 ↦ hx (funext fun k ↦ match k with
      | Sum.inl i => congrFun hxL i | Sum.inr j => congrFun h0 j)
    linarith [hD.dotProduct_mulVec_pos hxR]
  · linarith [hA.dotProduct_mulVec_pos hxL]

private lemma linearGaussianJointCov_eq_conj {ιm ιd : Type*} [Fintype ιm] [Fintype ιd]
    [DecidableEq ιm] [DecidableEq ιd]
    (F : Matrix ιd ιm ℝ) (Γprior : Matrix ιm ιm ℝ) (Γnoise : Matrix ιd ιd ℝ) :
    Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ) =
      Matrix.fromBlocks (1 : Matrix ιm ιm ℝ) 0 F (1 : Matrix ιd ιd ℝ) *
        Matrix.fromBlocks Γprior 0 0 Γnoise *
        star (Matrix.fromBlocks (1 : Matrix ιm ιm ℝ) 0 F (1 : Matrix ιd ιd ℝ)) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  congr 1; rw [add_comm]

/-- The joint covariance matrix of `(m, F m + ν)` is positive definite. -/
theorem posDef_linearGaussianJointCov {ιm ιd : Type*} [Fintype ιm] [Finite ιd]
    (F : Matrix ιd ιm ℝ) {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef) :
    (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)).PosDef := by
  classical
  have := Fintype.ofFinite ιd
  have hUnit : IsUnit (Matrix.fromBlocks (1 : Matrix ιm ιm ℝ) 0 F (1 : Matrix ιd ιd ℝ)) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩
  rw [linearGaussianJointCov_eq_conj]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnit).mpr (posDef_fromBlocks_diag hΓp hΓn)

variable {ιm ιd : Type*} [Fintype ιm] [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- Joint Gaussian law of `(mRV, F mRV + νRV)` when `mRV ~ N(mprior, Γprior)` and
`νRV ~ N(0, Γnoise)` are independent. -/
theorem hasLaw_pair_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : Matrix ιd ιm ℝ) (mprior : EuclideanSpace ℝ ιm)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosSemidef) (hΓn : Γnoise.PosSemidef)
    {mRV : Ω → EuclideanSpace ℝ ιm} {νRV : Ω → EuclideanSpace ℝ ιd}
    (hm : HasLaw mRV (multivariateGaussian mprior Γprior) P)
    (hν : HasLaw νRV (multivariateGaussian 0 Γnoise) P) (hindep : IndepFun mRV νRV P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (mRV ω, F.toEuclideanLin (mRV ω) + νRV ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (mprior, F.toEuclideanLin mprior))
        (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ))) P := by
  have hDiagPSD := posSemidef_fromBlocks_diag hΓp hΓn
  let m0 := EuclideanSpace.sumEquivProd.symm (mprior, (0 : EuclideanSpace ℝ ιd))
  let S0 := Matrix.fromBlocks Γprior (0 : Matrix ιm ιd ℝ) (0 : Matrix ιd ιm ℝ) Γnoise
  let μ0 := multivariateGaussian m0 S0
  have hFst : HasLaw (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (multivariateGaussian mprior Γprior) μ0 := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp := map_comp_multivariateGaussian m0 hDiagPSD Sum.inl
    rw [show (WithLp.toLp 2 fun k ↦ m0.ofLp (Sum.inl k)) = mprior from by ext; rfl,
      show S0.submatrix Sum.inl Sum.inl = Γprior from rfl] at hcomp; exact hcomp
  have hSnd : HasLaw (fun x ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 Γnoise) μ0 := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp := map_comp_multivariateGaussian m0 hDiagPSD Sum.inr
    rw [show (WithLp.toLp 2 fun k ↦ m0.ofLp (Sum.inr k)) = 0 from by ext; rfl,
      show S0.submatrix Sum.inr Sum.inr = Γnoise from rfl] at hcomp; exact hcomp
  have hIndep0 := (indepFun_sumEquivProd_multivariateGaussian_iff m0 hDiagPSD).2 rfl
  have : IsProbabilityMeasure P := hm.isProbabilityMeasure
  have hPair0 : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (mRV ω, νRV ω)) μ0 P := by
    refine ⟨by fun_prop, ?_⟩
    have hMapSymm :
        (μ0.map EuclideanSpace.sumEquivProd).map EuclideanSpace.sumEquivProd.symm = μ0 := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; simp
    rw [← hMapSymm, (hIndep0.hasLaw_prod hFst hSnd).map_eq, ← (hindep.hasLaw_prod hm hν).map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]; rfl
  let L : Matrix (ιm ⊕ ιd) (ιm ⊕ ιd) ℝ := Matrix.fromBlocks 1 0 F 1
  have hLapply (a : EuclideanSpace ℝ ιm) (b : EuclideanSpace ℝ ιd) :
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (a, b)) =
        EuclideanSpace.sumEquivProd.symm (a, F.toEuclideanLin a + b) := by
    have hinl : (EuclideanSpace.sumEquivProd.symm (a, b)).ofLp ∘ Sum.inl = a.ofLp := rfl
    have hinr : (EuclideanSpace.sumEquivProd.symm (a, b)).ofLp ∘ Sum.inr = b.ofLp := rfl
    ext k; rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.fromBlocks_mulVec]
    cases k with
    | inl i =>
      rw [Sum.elim_inl, Pi.add_apply, hinl, hinr, Matrix.one_mulVec, Matrix.zero_mulVec,
        Pi.zero_apply, add_zero]; rfl
    | inr j => rw [Sum.elim_inr, Pi.add_apply, hinl, hinr, Matrix.one_mulVec]; rfl
  have hCov : L * S0 * L.transpose =
      Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ) := by
    simpa only [L, S0, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (linearGaussianJointCov_eq_conj F Γprior Γnoise).symm
  have hAff := map_affine_multivariateGaussian m0 hDiagPSD L 0
  have hm0 : L.toEuclideanLin m0 + 0 =
      EuclideanSpace.sumEquivProd.symm (mprior, F.toEuclideanLin mprior) := by
    rw [add_zero]; exact (hLapply mprior 0).trans (by simp)
  have hLfun : (fun x ↦ L.toEuclideanLin x + 0) = L.toEuclideanLin := funext fun _ ↦ add_zero _
  rw [hLfun, hm0, hCov] at hAff
  have hLlaw : HasLaw (fun x ↦ L.toEuclideanLin x)
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (mprior, F.toEuclideanLin mprior))
        (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)))
      μ0 := ⟨by fun_prop, hAff⟩
  convert hLlaw.comp hPair0 using 1; funext ω; exact (hLapply (mRV ω) (νRV ω)).symm

/-- The Gaussian conditional covariance equals `posteriorCov`, via `PosDef.woodbury_inv_eq_sub`. -/
theorem gaussianCondCov_linearGaussian_eq_posteriorCov (F : Matrix ιd ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef)
    (hΓn : Γnoise.PosDef) :
    (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior)
        (Γnoise + F * Γprior * Fᵀ)).gaussianCondCov = posteriorCov F Γprior Γnoise := by
  set S := Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)
  have h11 : S.submatrix Sum.inl Sum.inl = Γprior := rfl
  have h12 : S.submatrix Sum.inl Sum.inr = Γprior * Fᵀ := rfl
  have h21 : S.submatrix Sum.inr Sum.inl = F * Γprior := rfl
  have h22 : S.submatrix Sum.inr Sum.inr = Γnoise + F * Γprior * Fᵀ := rfl
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := h22 ▸ posDef_dataMarginalCov F hΓp hΓn
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, h11, h12, h21, h22]
  have hW := Matrix.PosDef.woodbury_inv_eq_sub hΓp.inv hΓn.inv F
  have : Invertible Γprior := hΓp.isUnit.invertible
  have : Invertible Γnoise := hΓn.isUnit.invertible
  simp only [Matrix.inv_inv_of_invertible, Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  rw [posteriorCov_def, bayesianHessian_def, add_comm (Fᵀ * Γnoise⁻¹ * F) Γprior⁻¹, hW]
  simp only [Matrix.mul_assoc]

/-- The Gaussian conditional mean equals `mapPoint`, via `Matrix.woodbury_inv_mul_eq`. -/
theorem gaussianCondMean_linearGaussian_eq_mapPoint (F : Matrix ιd ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef)
    (hΓn : Γnoise.PosDef) (mprior : EuclideanSpace ℝ ιm) (dobs : EuclideanSpace ℝ ιd) :
    (EuclideanSpace.sumEquivProd.symm (mprior, F.toEuclideanLin mprior)).gaussianCondMean
        (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)) dobs =
      WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior.ofLp dobs.ofLp) := by
  set S := Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)
  have hM := posDef_dataMarginalCov F hΓp hΓn
  have hS₁₁ : S.submatrix Sum.inl Sum.inl = Γprior := rfl
  have hS₁₂ : S.submatrix Sum.inl Sum.inr = Γprior * Fᵀ := rfl
  have hS₂₁ : S.submatrix Sum.inr Sum.inl = F * Γprior := rfl
  have hS₂₂eq : S.submatrix Sum.inr Sum.inr = Γnoise + F * Γprior * Fᵀ := rfl
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := by rwa [hS₂₂eq]
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂]
  have : Invertible Γprior := hΓp.isUnit.invertible
  have : Invertible Γnoise := hΓn.isUnit.invertible
  have hPush := Matrix.woodbury_inv_mul_eq (A₁ := Γprior⁻¹) (A₂ := Fᵀ) (A₃ := Γnoise⁻¹)
    (A₄ := F) hΓp.inv.isUnit hΓn.inv.isUnit (by simpa using hM.isUnit)
  simp only [Matrix.inv_inv_of_invertible] at hPush
  have hK : (Γprior * Fᵀ) * (Γnoise + F * Γprior * Fᵀ)⁻¹ =
      posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ := by
    have hPush' := congrArg (· * Γnoise⁻¹) hPush
    simp only [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one] at hPush'
    rw [posteriorCov_def, bayesianHessian_def, add_comm (Fᵀ * Γnoise⁻¹ * F) Γprior⁻¹]
    simpa only [Matrix.mul_assoc] using hPush'.symm
  have hPriorCoeff : 1 - posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ * F =
      posteriorCov F Γprior Γnoise * Γprior⁻¹ := by
    have hCov := gaussianCondCov_linearGaussian_eq_posteriorCov F hΓp hΓn
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂] at hCov
    have hCov' := congrArg (· * Γprior⁻¹) hCov
    rw [hS₁₁, hS₁₂, hS₂₁, hS₂₂eq] at hCov'
    simp only [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.mul_one] at hCov'
    have hK' : Γprior * (Fᵀ * (Γnoise + F * (Γprior * Fᵀ))⁻¹) =
        posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ := by simpa only [Matrix.mul_assoc] using hK
    rw [← hK']; simpa only [Matrix.mul_assoc] using hCov'
  ext i; rw [hS₁₂, hS₂₂eq, hK]
  simp only [WithLp.ofLp_add, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_sub,
    EuclideanSpace.sumEquivProd, mapPoint_def]
  have hVec : mprior.ofLp + (posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ
        (dobs.ofLp - F *ᵥ mprior.ofLp) =
      posteriorCov F Γprior Γnoise *ᵥ ((Fᵀ * Γnoise⁻¹) *ᵥ dobs.ofLp + Γprior⁻¹ *ᵥ mprior.ofLp) := by
    rw [Matrix.mulVec_sub]; simp only [Matrix.mulVec_mulVec]
    calc mprior.ofLp + ((posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ dobs.ofLp -
          (posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ * F) *ᵥ mprior.ofLp)
        = (1 - posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹ * F) *ᵥ mprior.ofLp +
            (posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ dobs.ofLp := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      _ = (posteriorCov F Γprior Γnoise * Γprior⁻¹) *ᵥ mprior.ofLp +
            (posteriorCov F Γprior Γnoise * Fᵀ * Γnoise⁻¹) *ᵥ dobs.ofLp := by rw [hPriorCoeff]
      _ = posteriorCov F Γprior Γnoise *ᵥ
            ((Fᵀ * Γnoise⁻¹) *ᵥ dobs.ofLp + Γprior⁻¹ *ᵥ mprior.ofLp) := by
          rw [Matrix.mulVec_add]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel
  exact congrFun hVec i

/-- **Regular conditional distribution of the linear-Gaussian Bayesian inverse problem**:
for independent `mRV ~ N(mprior, Γprior)` and `νRV ~ N(0, Γnoise)` and `dRV = F mRV + νRV`,
the regular conditional law of `mRV` given `dRV` agrees almost surely with
`dobs ↦ N(mapPoint F Γprior Γnoise mprior dobs, posteriorCov F Γprior Γnoise)`. -/
theorem condDistrib_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (F : Matrix ιd ιm ℝ) (mprior : EuclideanSpace ℝ ιm)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    {mRV : Ω → EuclideanSpace ℝ ιm} {νRV : Ω → EuclideanSpace ℝ ιd}
    (hm : HasLaw mRV (multivariateGaussian mprior Γprior) P)
    (hν : HasLaw νRV (multivariateGaussian 0 Γnoise) P) (hindep : IndepFun mRV νRV P) :
    condDistrib mRV (fun ω ↦ F.toEuclideanLin (mRV ω) + νRV ω) P =ᵐ[
        P.map (fun ω ↦ F.toEuclideanLin (mRV ω) + νRV ω)]
      fun dobs ↦ multivariateGaussian
        (WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior.ofLp dobs.ofLp))
        (posteriorCov F Γprior Γnoise) := by
  have hJoint := hasLaw_pair_linearGaussian F mprior hΓp.posSemidef hΓn.posSemidef hm hν hindep
  have hCond := condDistrib_multivariateGaussian
    (fun ω ↦ EuclideanSpace.sumEquivProd.symm (mRV ω, F.toEuclideanLin (mRV ω) + νRV ω))
    (EuclideanSpace.sumEquivProd.symm (mprior, F.toEuclideanLin mprior))
    hJoint (posDef_linearGaussianJointCov F hΓp hΓn).posSemidef
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hCond
  filter_upwards [hCond] with dobs hdobs
  rw [hdobs, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_linearGaussian_eq_mapPoint F hΓp hΓn mprior dobs,
    gaussianCondCov_linearGaussian_eq_posteriorCov F hΓp hΓn]

end BayesianConditioning

/-! ### 4. Goal-oriented prior and posterior push-forward -/

section GoalOrientedInference

section QoIDefs

variable {ιm ιd ιq : Type*} [Fintype ιm]

/-- Prior mean `Fq *ᵥ mprior` of the goal-oriented quantity of interest (QoI). -/
def qoiPriorMean (Fq : Matrix ιq ιm ℝ) (mprior : ιm → ℝ) : ιq → ℝ := Fq *ᵥ mprior

/-- Definitional equation for `Papers.arxiv_2501_14911.qoiPriorMean`. -/
theorem qoiPriorMean_def (Fq : Matrix ιq ιm ℝ) (mprior : ιm → ℝ) :
    qoiPriorMean Fq mprior = Fq *ᵥ mprior := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2501_14911.qoiPriorMean`. -/
@[simp, grind =]
theorem qoiPriorMean_apply (Fq : Matrix ιq ιm ℝ) (mprior : ιm → ℝ) (i : ιq) :
    qoiPriorMean Fq mprior i = (Fq *ᵥ mprior) i := rfl

/-- Prior covariance `Fq * Γprior * Fqᵀ` of the goal-oriented QoI. -/
def qoiPriorCov (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ) : Matrix ιq ιq ℝ :=
  Fq * Γprior * Fqᵀ

/-- Definitional equation for `Papers.arxiv_2501_14911.qoiPriorCov`. -/
theorem qoiPriorCov_def (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ) :
    qoiPriorCov Fq Γprior = Fq * Γprior * Fqᵀ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2501_14911.qoiPriorCov`. -/
@[simp, grind =]
theorem qoiPriorCov_apply (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ) (i j : ιq) :
    qoiPriorCov Fq Γprior i j = (Fq * Γprior * Fqᵀ) i j := rfl

variable [Fintype ιd] [DecidableEq ιm] [DecidableEq ιd]

/-- Posterior MAP mean `Fq *ᵥ mapPoint F Γprior Γnoise mprior dobs` of the goal-oriented QoI. -/
noncomputable def qoiMapPoint (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) : ιq → ℝ :=
  Fq *ᵥ mapPoint F Γprior Γnoise mprior dobs

/-- Definitional equation for `Papers.arxiv_2501_14911.qoiMapPoint`. -/
theorem qoiMapPoint_def (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    qoiMapPoint F Fq Γprior Γnoise mprior dobs = Fq *ᵥ mapPoint F Γprior Γnoise mprior dobs := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2501_14911.qoiMapPoint`. -/
@[simp, grind =]
theorem qoiMapPoint_apply (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (mprior : ιm → ℝ) (dobs : ιd → ℝ) (i : ιq) :
    qoiMapPoint F Fq Γprior Γnoise mprior dobs i = (Fq *ᵥ mapPoint F Γprior Γnoise mprior dobs) i :=
  rfl

/-- Posterior covariance `Fq * posteriorCov F Γprior Γnoise * Fqᵀ` of the goal-oriented QoI. -/
noncomputable def qoiPostCov (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) : Matrix ιq ιq ℝ := Fq * posteriorCov F Γprior Γnoise * Fqᵀ

/-- Definitional equation for `Papers.arxiv_2501_14911.qoiPostCov`. -/
theorem qoiPostCov_def (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) :
    qoiPostCov F Fq Γprior Γnoise = Fq * posteriorCov F Γprior Γnoise * Fqᵀ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2501_14911.qoiPostCov`. -/
@[simp, grind =]
theorem qoiPostCov_apply (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ) (Γprior : Matrix ιm ιm ℝ)
    (Γnoise : Matrix ιd ιd ℝ) (i j : ιq) :
    qoiPostCov F Fq Γprior Γnoise i j = (Fq * posteriorCov F Γprior Γnoise * Fqᵀ) i j := rfl

end QoIDefs

variable {ιm ιd ιq : Type*} [Fintype ιm] [Fintype ιd] [Fintype ιq]
  [DecidableEq ιm] [DecidableEq ιd] [DecidableEq ιq]

/-- Push-forward of the prior Gaussian parameter distribution under `Fq.toEuclideanLin`. -/
theorem map_qoi_priorGaussian (Fq : Matrix ιq ιm ℝ) (mprior : EuclideanSpace ℝ ιm)
    {Γprior : Matrix ιm ιm ℝ} (hΓp : Γprior.PosSemidef) :
    (multivariateGaussian mprior Γprior).map Fq.toEuclideanLin =
      multivariateGaussian (WithLp.toLp 2 (qoiPriorMean Fq mprior.ofLp))
        (qoiPriorCov Fq Γprior) := by
  have hfun : (fun x : EuclideanSpace ℝ ιm ↦ Fq.toEuclideanLin x + 0) = Fq.toEuclideanLin :=
    funext fun _ ↦ add_zero _
  have h := map_affine_multivariateGaussian mprior hΓp Fq 0
  rw [hfun] at h
  simpa only [add_zero, Matrix.toLpLin_apply, qoiPriorMean_def, qoiPriorCov_def] using h

/-- Push-forward of the posterior Gaussian parameter distribution under `Fq.toEuclideanLin`. -/
theorem map_qoi_posteriorGaussian (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ} (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    (mprior : ιm → ℝ) (dobs : ιd → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior dobs))
        (posteriorCov F Γprior Γnoise)).map Fq.toEuclideanLin =
      multivariateGaussian (WithLp.toLp 2 (qoiMapPoint F Fq Γprior Γnoise mprior dobs))
        (qoiPostCov F Fq Γprior Γnoise) := by
  have hfun : (fun x : EuclideanSpace ℝ ιm ↦ Fq.toEuclideanLin x + 0) = Fq.toEuclideanLin :=
    funext fun _ ↦ add_zero _
  have h := map_affine_multivariateGaussian (WithLp.toLp 2 (mapPoint F Γprior Γnoise mprior dobs))
    (posDef_posteriorCov F hΓp hΓn).posSemidef Fq 0
  rw [hfun] at h
  simpa only [add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp, qoiMapPoint_def,
    qoiPostCov_def] using h

/-- **Goal-oriented Bayesian posterior distribution**: the regular conditional law of
`Fq.toEuclideanLin ∘ mRV` given `dRV` agrees almost surely with
`dobs ↦ N(qoiMapPoint F Fq Γprior Γnoise mprior dobs, qoiPostCov F Fq Γprior Γnoise)`. -/
theorem condDistrib_qoi_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (F : Matrix ιd ιm ℝ) (Fq : Matrix ιq ιm ℝ)
    (mprior : EuclideanSpace ℝ ιm) {Γprior : Matrix ιm ιm ℝ} {Γnoise : Matrix ιd ιd ℝ}
    (hΓp : Γprior.PosDef) (hΓn : Γnoise.PosDef)
    {mRV : Ω → EuclideanSpace ℝ ιm} {νRV : Ω → EuclideanSpace ℝ ιd}
    (hm : HasLaw mRV (multivariateGaussian mprior Γprior) P)
    (hν : HasLaw νRV (multivariateGaussian 0 Γnoise) P) (hindep : IndepFun mRV νRV P) :
    condDistrib (Fq.toEuclideanLin ∘ mRV) (fun ω ↦ F.toEuclideanLin (mRV ω) + νRV ω) P =ᵐ[
        P.map (fun ω ↦ F.toEuclideanLin (mRV ω) + νRV ω)]
      fun dobs ↦ multivariateGaussian
        (WithLp.toLp 2 (qoiMapPoint F Fq Γprior Γnoise mprior.ofLp dobs.ofLp))
        (qoiPostCov F Fq Γprior Γnoise) := by
  have hFqMeas : Measurable Fq.toEuclideanLin :=
    Fq.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hFMeas : Measurable F.toEuclideanLin :=
    F.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hdMeas : AEMeasurable (fun ω ↦ F.toEuclideanLin (mRV ω) + νRV ω) P :=
    (hFMeas.comp_aemeasurable hm.aemeasurable).add hν.aemeasurable
  have hComp := ProbabilityTheory.condDistrib_comp (μ := P) hdMeas hm.aemeasurable hFqMeas
  filter_upwards [hComp, condDistrib_linearGaussian F mprior hΓp hΓn hm hν hindep] with dobs h1 h2
  rw [h1, Kernel.map_apply _ hFqMeas, h2,
    map_qoi_posteriorGaussian F Fq hΓp hΓn mprior.ofLp dobs.ofLp]

end GoalOrientedInference

/-! ### 5. Non-vacuity witness -/

section Witnesses

/-- Concrete non-degenerate `Fin 2` parameter / `Fin 1` observation / `Fin 1` QoI witness
verifying `Γprior.PosDef`, `Γnoise.PosDef`, nonzero `F`, `Fq`, `mprior`, `dobs`, exact values
of `bayesianHessian`, `posteriorCov`, `mapPoint`, `qoiMapPoint`, `qoiPostCov`, joint-covariance
positive definiteness, and global strict optimality of `negLogPosterior`. -/
theorem bayesianInverse_fin2_witness :
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let Fq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2
    let Γprior : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Γnoise : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let mprior : Fin 2 → ℝ := ![1, 0]
    let dobs : Fin 1 → ℝ := ![3]
    F ≠ 0 ∧ Fq ≠ 0 ∧ mprior ≠ 0 ∧ dobs ≠ 0 ∧ Γprior.PosDef ∧ Γnoise.PosDef ∧
      (Matrix.fromBlocks Γprior (Γprior * Fᵀ) (F * Γprior) (Γnoise + F * Γprior * Fᵀ)).PosDef ∧
      bayesianHessian F Γprior Γnoise =
        Matrix.of (fun | 0, 0 => (1 : ℝ) | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 3 / 2) ∧
      posteriorCov F Γprior Γnoise =
        Matrix.of (fun
          | 0, 0 => (6 : ℝ) / 5 | 0, 1 => -(2 / 5) | 1, 0 => -(2 / 5) | 1, 1 => 4 / 5) ∧
      mapPoint F Γprior Γnoise mprior dobs = ![9 / 5, 2 / 5] ∧
      qoiMapPoint F Fq Γprior Γnoise mprior dobs = ![13 / 5] ∧
      qoiPostCov F Fq Γprior Γnoise = Matrix.of (fun _ _ ↦ (14 : ℝ) / 5) ∧
      IsMinOn (negLogPosterior F Γprior Γnoise mprior dobs) Set.univ
        (mapPoint F Γprior Γnoise mprior dobs) ∧
      (∀ m : Fin 2 → ℝ, negLogPosterior F Γprior Γnoise mprior dobs m ≤
          negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) →
        m = mapPoint F Γprior Γnoise mprior dobs) ∧
      negLogPosterior F Γprior Γnoise mprior dobs (mapPoint F Γprior Γnoise mprior dobs) <
        negLogPosterior F Γprior Γnoise mprior dobs 0 := by
  let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let Fq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2
  let Γprior : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let Γnoise : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  let mprior : Fin 2 → ℝ := ![1, 0]; let dobs : Fin 1 → ℝ := ![3]
  have hFne : F ≠ 0 := fun h0 ↦ by have h := congrFun₂ h0 0 0; norm_num [F] at h
  have hFqne : Fq ≠ 0 := fun h0 ↦ by have h := congrFun₂ h0 0 0; norm_num [Fq] at h
  have hmpne : mprior ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; norm_num [mprior] at h
  have hdne : dobs ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; norm_num [dobs] at h
  have hΓp : Γprior.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓn : Γnoise.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hΓpInv : Γprior⁻¹ = Matrix.diagonal ![1 / 2, 1] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γprior]
  have hΓnInv : Γnoise⁻¹ = Matrix.diagonal ![1 / 2] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [Γnoise]
  have hHess : bayesianHessian F Γprior Γnoise =
      Matrix.of (fun | 0, 0 => (1 : ℝ) | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 3 / 2) := by
    rw [bayesianHessian_def, hΓpInv, hΓnInv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply] <;> norm_num
  have hPost : posteriorCov F Γprior Γnoise = Matrix.of (fun
      | 0, 0 => (6 : ℝ) / 5 | 0, 1 => -(2 / 5) | 1, 0 => -(2 / 5) | 1, 1 => 4 / 5) := by
    rw [posteriorCov_def, hHess]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hMap : mapPoint F Γprior Γnoise mprior dobs = ![9 / 5, 2 / 5] := by
    rw [mapPoint_def, hPost, hΓpInv, hΓnInv]
    ext i; fin_cases i <;>
      simp [F, mprior, dobs, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hQoIMap : qoiMapPoint F Fq Γprior Γnoise mprior dobs = ![13 / 5] := by
    rw [qoiMapPoint_def, hMap]; ext i; fin_cases i
    simp [Fq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hQoICov : qoiPostCov F Fq Γprior Γnoise = Matrix.of (fun _ _ ↦ (14 : ℝ) / 5) := by
    rw [qoiPostCov_def, hPost]; ext i j; fin_cases i; fin_cases j
    simp [Fq, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hLt := negLogPosterior_mapPoint_lt_of_ne F hΓp hΓn mprior dobs (m := 0) fun h0 ↦ by
    have h := congrFun h0 0; rw [hMap] at h; norm_num at h
  refine ⟨hFne, hFqne, hmpne, hdne, hΓp, hΓn, posDef_linearGaussianJointCov F hΓp hΓn, hHess,
    hPost, hMap, hQoIMap, hQoICov, isMinOn_negLogPosterior_mapPoint F hΓp hΓn mprior dobs,
    fun m hm ↦ eq_mapPoint_of_negLogPosterior_le F hΓp hΓn mprior dobs hm, hLt⟩

/-- Non-vacuous product probability-space witness confirming that `condDistrib_linearGaussian`
and `condDistrib_qoi_linearGaussian` are inhabited on genuine `Fin 2` / `Fin 1` Gaussian laws. -/
theorem bayesianInverse_fin2_condDistrib_witness :
    let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let Fq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => 2
    let Γprior : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let Γnoise : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
    let mprior : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let P := (multivariateGaussian mprior Γprior).prod (multivariateGaussian 0 Γnoise)
    condDistrib (Fq.toEuclideanLin ∘ Prod.fst)
        (fun ω ↦ F.toEuclideanLin ω.1 + ω.2) P =ᵐ[P.map fun ω ↦ F.toEuclideanLin ω.1 + ω.2]
      fun dobs ↦ multivariateGaussian
        (WithLp.toLp 2 (qoiMapPoint F Fq Γprior Γnoise mprior.ofLp dobs.ofLp))
        (qoiPostCov F Fq Γprior Γnoise) := by
  intro F Fq Γprior Γnoise mprior P
  have hΓp : Γprior.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΓn : Γnoise.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hm : HasLaw Prod.fst (multivariateGaussian mprior Γprior) P := ⟨by fun_prop, by simp [P]⟩
  have hν : HasLaw Prod.snd (multivariateGaussian 0 Γnoise) P := ⟨by fun_prop, by simp [P]⟩
  exact condDistrib_qoi_linearGaussian F Fq mprior hΓp hΓn hm hν
    ((indepFun_iff_hasLaw_prodMk_prod hm hν).mpr HasLaw.id)

end Witnesses

end Papers.arxiv_2501_14911
