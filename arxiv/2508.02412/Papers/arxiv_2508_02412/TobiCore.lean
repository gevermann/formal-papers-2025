module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.MixtureMoments
public import Papers.arxiv_2508_02412.RankOneKronecker
public import Papers.arxiv_2508_02412.EigenvectorLinearization

import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Third-Order Blind Identification (TOBI) Foundations

This module formalizes the algebraic, Fisher-consistency, and affine-equivariance foundations of
Section 5 (Third-Order Blind Identification, TOBI) of Una Radojičić, Klaus Nordhausen, and Joni
Virta, *Unsupervised linear discrimination using skewness*, `arXiv:2508.02412v1`.

## Main declarations

* `thirdMomentSliceMatrix`, `sampleThirdMomentSliceMatrix`, `tobiMatrix`, `sampleTobiMatrix`,
  `tobiPopEstimator`, `tobiSampleEstimator`: population and sample third-order slice matrices,
  TOBI matrices, and TOBI estimators.
* `tobiMatrix_eq_sum_sq`, `sampleTobiMatrix_eq_sum_sq`: Loperfido's sum-of-squares decomposition.
* `thirdMomentSliceMatrix_whitened_eq`, `thirdMomentSliceMatrix_whitened_mulVec`,
  `thirdMomentSliceMatrix_whitened_quad`: standardized mixture slice identities.
* `tobiPopEstimator_fisherConsistent`: Fisher consistency of population TOBI.
* `tobiSampleEstimator_affineEquivariant_of_simple`, `tobiPopEstimator_affineEquivariant`,
  `tobiSampleEstimator_affineEquivariant_ae`: finite-sample, population, and almost-sure affine
  equivariance of TOBI.

## Source correspondence

Formalizes Section 5 and `\label{lemma:JADE_Tk}` of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory Real WithLp ProbabilityTheory
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise NNReal RealInnerProductSpace

/-! ### 1. Third-Order Slice Matrices, TOBI Matrices, and Loperfido's Identity -/

section TobiDefinitions

/-- Population third-order slice matrix
$\mathbf{T}_k(\mu) := \int \mathbf{x}\mathbf{x}^\top \mathbf{e}_k \mathbf{x}^\top \, d\mu$. -/
@[expose] noncomputable def thirdMomentSliceMatrix {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) (k : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  ∫ x, Matrix.vecMulVec x.ofLp x.ofLp *
    Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp x.ofLp ∂μ

theorem thirdMomentSliceMatrix_def {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) (k : Fin p) :
    thirdMomentSliceMatrix μ k =
      ∫ x, Matrix.vecMulVec x.ofLp x.ofLp *
        Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp x.ofLp ∂μ := rfl

private lemma slice_integrand_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (k i j : Fin p) :
    (Matrix.vecMulVec x.ofLp x.ofLp *
      Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp x.ofLp) i j =
      x.ofLp i * x.ofLp k * x.ofLp j := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp [mul_assoc]
  · intro r _ hr; simp [hr]
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp, grind =]
theorem thirdMomentSliceMatrix_apply {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : ∀ i k j : Fin p, Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      x.ofLp i * x.ofLp k * x.ofLp j) μ) (k i j : Fin p) :
    thirdMomentSliceMatrix μ k i j = ∫ x, x.ofLp i * x.ofLp k * x.ofLp j ∂μ := by
  have hF : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec x.ofLp x.ofLp *
        Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp x.ofLp) μ :=
    integrable_matrix_iff.mpr fun r s ↦ by
      simpa only [slice_integrand_apply] using hint r k s
  rw [thirdMomentSliceMatrix_def, integral_matrix_apply hF i j]
  exact integral_congr_ae (.of_forall fun x ↦ slice_integrand_apply x k i j)

/-- Symmetry of `thirdMomentSliceMatrix μ k`. -/
theorem isSymm_thirdMomentSliceMatrix {p : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin p))) (k : Fin p) :
    (thirdMomentSliceMatrix μ k).IsSymm := by
  by_cases hF : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec x.ofLp x.ofLp *
        Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp x.ofLp) μ
  · rw [Matrix.IsSymm.ext_iff]; intro i j
    rw [thirdMomentSliceMatrix_def, integral_matrix_apply hF j i, integral_matrix_apply hF i j]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [slice_integrand_apply, slice_integrand_apply]; ring
  · rw [thirdMomentSliceMatrix_def, integral_undef hF]; exact Matrix.isSymm_zero

/-- Empirical third-order slice matrix
$\hat{\mathbf{T}}_k(\mathbf{x}) := n^{-1} \sum_{i=1}^n \mathbf{x}_i \mathbf{x}_i^\top
\mathbf{e}_k \mathbf{x}_i^\top$. -/
@[expose] noncomputable def sampleThirdMomentSliceMatrix {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin p) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp *
    Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp (x i).ofLp

theorem sampleThirdMomentSliceMatrix_def {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    sampleThirdMomentSliceMatrix x k =
      (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (x i).ofLp (x i).ofLp *
        Matrix.vecMulVec (EuclideanSpace.single k (1 : ℝ)).ofLp (x i).ofLp := rfl

@[simp, grind =]
theorem sampleThirdMomentSliceMatrix_apply {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (k r s : Fin p) :
    sampleThirdMomentSliceMatrix x k r s =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).ofLp r * (x i).ofLp k * (x i).ofLp s := by
  simp only [sampleThirdMomentSliceMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
    slice_integrand_apply, smul_eq_mul]

/-- Symmetry of `sampleThirdMomentSliceMatrix x k`. -/
theorem isSymm_sampleThirdMomentSliceMatrix {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    (sampleThirdMomentSliceMatrix x k).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro r s
  simp only [sampleThirdMomentSliceMatrix_apply]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Population TOBI matrix
$\mathbf{T}(\mu) := [\mathrm{E}\{(\mathbf{x} \otimes \mathbf{x})\mathbf{x}^\top\}]^\top
[\mathrm{E}\{(\mathbf{x} \otimes \mathbf{x})\mathbf{x}^\top\}]$. -/
@[expose] noncomputable def tobiMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    Matrix (Fin p) (Fin p) ℝ :=
  let M : Matrix (Fin p × Fin p) (Fin p) ℝ :=
    ∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x.ofLp kl.1 * x.ofLp kl.2) x.ofLp ∂μ
  Mᵀ * M

theorem tobiMatrix_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    tobiMatrix μ =
      (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x.ofLp kl.1 * x.ofLp kl.2) x.ofLp ∂μ)ᵀ *
        (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x.ofLp kl.1 * x.ofLp kl.2) x.ofLp ∂μ) :=
  rfl

theorem isSymm_tobiMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    (tobiMatrix μ).IsSymm := by
  rw [Matrix.IsSymm, tobiMatrix_def, transpose_mul, transpose_transpose]

theorem posSemidef_tobiMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    (tobiMatrix μ).PosSemidef := by
  rw [tobiMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Empirical TOBI matrix
$\hat{\mathbf{T}}(\mathbf{x}) :=
[n^{-1}\sum_{i=1}^n (\mathbf{x}_i \otimes \mathbf{x}_i)\mathbf{x}_i^\top]^\top
[n^{-1}\sum_{i=1}^n (\mathbf{x}_i \otimes \mathbf{x}_i)\mathbf{x}_i^\top]$. -/
@[expose] noncomputable def sampleTobiMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  let M : Matrix (Fin p × Fin p) (Fin p) ℝ :=
    (n : ℝ)⁻¹ • ∑ i : Fin n,
      Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ (x i).ofLp kl.1 * (x i).ofLp kl.2) (x i).ofLp
  Mᵀ * M

theorem sampleTobiMatrix_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleTobiMatrix x =
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ (x i).ofLp kl.1 * (x i).ofLp kl.2) (x i).ofLp)ᵀ *
      ((n : ℝ)⁻¹ • ∑ i : Fin n,
        Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ (x i).ofLp kl.1 * (x i).ofLp kl.2) (x i).ofLp) :=
  rfl

theorem isSymm_sampleTobiMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleTobiMatrix x).IsSymm := by
  rw [Matrix.IsSymm, sampleTobiMatrix_def, transpose_mul, transpose_transpose]

theorem posSemidef_sampleTobiMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleTobiMatrix x).PosSemidef := by
  rw [sampleTobiMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Loperfido's sum-of-squares identity (`\label{lem:loperfido}`, population)**:
$\mathbf{T}(\mu) = \sum_{k=1}^p \mathbf{T}_k(\mu)^2$. -/
theorem tobiMatrix_eq_sum_sq {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : ∀ i k j : Fin p, Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      x.ofLp i * x.ofLp k * x.ofLp j) μ) :
    tobiMatrix μ = ∑ k : Fin p, (thirdMomentSliceMatrix μ k) ^ 2 := by
  have hM_int : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x.ofLp kl.1 * x.ofLp kl.2) x.ofLp) μ :=
    integrable_matrix_iff.mpr fun kl r ↦ by
      simpa only [Matrix.vecMulVec_apply] using hint kl.1 kl.2 r
  ext i j
  rw [tobiMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, integral_matrix_apply hM_int (l, k) i,
    integral_matrix_apply hM_int (l, k) j, thirdMomentSliceMatrix_apply hint k i l,
    thirdMomentSliceMatrix_apply hint k l j]
  congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Matrix.vecMulVec_apply]; ring

/-- **Loperfido's sum-of-squares identity (`\label{lem:loperfido}`, empirical)**:
$\hat{\mathbf{T}}(\mathbf{x}) = \sum_{k=1}^p \hat{\mathbf{T}}_k(\mathbf{x})^2$. -/
theorem sampleTobiMatrix_eq_sum_sq {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleTobiMatrix x = ∑ k : Fin p, (sampleThirdMomentSliceMatrix x k) ^ 2 := by
  ext i j
  rw [sampleTobiMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    sampleThirdMomentSliceMatrix_apply, smul_eq_mul]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Population standardized (whitened) distribution
$\mathbf{x}_w = \mathbf{C}_2(\mu)^{-1/2} (\mathbf{x} - \mathrm{E}[\mathbf{x}])$. -/
@[expose] noncomputable def whitenMeasure {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  μ.map (fun x ↦ (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin (x - popMeanVec μ))

theorem whitenMeasure_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    whitenMeasure μ =
      μ.map (fun x ↦ (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin (x - popMeanVec μ)) := rfl

/-- Sample standardized (whitened) observations
$\hat{\mathbf{x}}_{w,i} =
\hat{\mathbf{C}}_2(\mathbf{x})^{-1/2} (\mathbf{x}_i - \bar{\mathbf{x}})$. -/
@[expose] noncomputable def whitenSample {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    Fin n → EuclideanSpace ℝ (Fin p) :=
  fun i ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x)

theorem whitenSample_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    whitenSample x =
      fun i ↦ (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin (x i - sampleMeanVec x) := rfl

/-- Population TOBI estimator
$\boldsymbol{\theta}_{\mathrm{L}}(\mu) = \mathbf{C}_2(\mu)^{-1/2} \mathbf{u}(\mu)$. -/
@[expose] noncomputable def tobiPopEstimator {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
    (measurableLeadingEigenvector (tobiMatrix (whitenMeasure μ)))

theorem tobiPopEstimator_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    tobiPopEstimator μ = (posDefInvSqrt (popCovMatrix μ)).toEuclideanLin
      (measurableLeadingEigenvector (tobiMatrix (whitenMeasure μ))) := rfl

/-- Sample TOBI estimator
$\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{x}) = \hat{\mathbf{C}}_2(\mathbf{x})^{-1/2}
\hat{\mathbf{u}}(\mathbf{x})$. -/
@[expose] noncomputable def tobiSampleEstimator {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
    (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample x)))

theorem tobiSampleEstimator_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    tobiSampleEstimator x = (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin
      (measurableLeadingEigenvector (sampleTobiMatrix (whitenSample x))) := rfl

end TobiDefinitions

/-! ### 2. Standardized Mixture Slices (`lemma:JADE_Tk`) and TOBI Fisher Consistency -/

section TobiFisherConsistency

private lemma dotProduct_ofLp_eq_inner_local {p : ℕ} (x y : EuclideanSpace ℝ (Fin p)) :
    x.ofLp ⬝ᵥ y.ofLp = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_local {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [dotProduct_ofLp_eq_inner_local, real_inner_self_eq_norm_sq]

private lemma integrable_triple_gaussianLocationMixture {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) (a b c : Fin p) :
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y.ofLp a * y.ofLp b * y.ofLp c)
      (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) := by
  have hcomp (μ : EuclideanSpace ℝ (Fin p)) :
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y.ofLp a * y.ofLp b * y.ofLp c)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S
      (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c) fun y ↦ by simp
  exact integrable_gaussianLocationMixture α₁ α₂ (hcomp μ₁) (hcomp μ₂)

private lemma triple_toEuclideanLin_apply {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (r s t : Fin p) :
    (A.toEuclideanLin y).ofLp r * (A.toEuclideanLin y).ofLp s * (A.toEuclideanLin y).ofLp t =
      ∑ a, ∑ b, ∑ c, (A r a * A s b * A t c) * (y.ofLp a * y.ofLp b * y.ofLp c) := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

private lemma integral_triple_toEuclideanLin {p : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : ∀ a b c : Fin p, Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      y.ofLp a * y.ofLp b * y.ofLp c) μ)
    (A : Matrix (Fin p) (Fin p) ℝ) (r s t : Fin p) :
    ∫ y : EuclideanSpace ℝ (Fin p),
        (A.toEuclideanLin y).ofLp r * (A.toEuclideanLin y).ofLp s *
          (A.toEuclideanLin y).ofLp t ∂μ =
      ∑ a, ∑ b, ∑ c, (A r a * A s b * A t c) *
        ∫ y : EuclideanSpace ℝ (Fin p), y.ofLp a * y.ofLp b * y.ofLp c ∂μ := by
  simp_rw [triple_toEuclideanLin_apply]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ ((hint a b c).const_mul _)]
  simp_rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
    ((hint _ b c).const_mul _),
    integral_finsetSum _ fun c _ ↦ ((hint _ _ c).const_mul _), integral_const_mul]

private lemma integrable_triple_linear_map {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))}
    (hint : ∀ a b c : Fin p, Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      y.ofLp a * y.ofLp b * y.ofLp c) μ)
    (A : Matrix (Fin p) (Fin p) ℝ) (r s t : Fin p) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ z.ofLp r * z.ofLp s * z.ofLp t)
      (μ.map (fun y ↦ A.toEuclideanLin y)) := by
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).mpr ?_
  dsimp only [Function.comp_def]
  simp_rw [triple_toEuclideanLin_apply]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ ((hint a b c).const_mul _)

private lemma integral_triple_centered_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (a b c : Fin p) :
    ∫ y : EuclideanSpace ℝ (Fin p), y.ofLp a * y.ofLp b * y.ofLp c
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * (h.ofLp a * h.ofLp b * h.ofLp c) := by
  let μ_c := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hF : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec y.ofLp (fun kl : Fin p × Fin p ↦ y.ofLp kl.1 * y.ofLp kl.2)) μ_c :=
    integrable_matrix_iff.mpr fun r kl ↦ by
      simpa only [Matrix.vecMulVec_apply, mul_assoc] using
        integrable_triple_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S r kl.1 kl.2
  have hcov := congrFun (congrFun (cov_x_kronecker hα₁ hα₂ hsum h hS) a) (b, c)
  rw [integral_matrix_apply hF a (b, c)] at hcov
  simpa only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hcov

/-- Closed-form third-order slice matrix $\mathbf{T}_k(\mathbf{x}_w)$ for the whitened
two-component Gaussian location mixture. -/
theorem thirdMomentSliceMatrix_whitenMeasure_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
    let w := (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin (μ₂ - μ₁)
    ∀ k : Fin p,
      thirdMomentSliceMatrix (whitenMeasure μ_mix) k =
        (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * w k) • Matrix.vecMulVec w.ofLp w.ofLp := by
  intro μ_mix w k
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  let h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  let A : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt (popCovMatrix μ_mix)
  let μ_c := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hint_c := integrable_triple_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hmap_w : whitenMeasure μ_mix = μ_c.map (fun y ↦ A.toEuclideanLin y) := by
    rw [whitenMeasure_def,
      show μ_mix.map (fun x ↦ A.toEuclideanLin (x - popMeanVec μ_mix)) =
        (μ_mix.map (fun x ↦ x - popMeanVec μ_mix)).map (fun y ↦ A.toEuclideanLin y) from
        (Measure.map_map (by fun_prop) (by fun_prop)).symm]
    dsimp only [μ_mix, μ_c, h]
    rw [map_sub_popMeanVec_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS.posSemidef]
  have hint_w : ∀ r s t : Fin p, Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      z.ofLp r * z.ofLp s * z.ofLp t) (whitenMeasure μ_mix) := by
    rw [hmap_w]; exact integrable_triple_linear_map hint_c A
  ext i j
  rw [thirdMomentSliceMatrix_apply hint_w k i j, hmap_w, integral_map (by fun_prop) (by fun_prop),
    integral_triple_toEuclideanLin hint_c]
  simp_rw [integral_triple_centered_gaussianLocationMixture hα₁ hα₂ hsum h hS.posSemidef]
  simp only [w, A, h, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

private lemma standardized_whiten_vec {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p)) :
    let μ_std := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let τ := ‖m‖ ^ 2
    let Δ := (1 + mixtureBeta α₁ α₂ * τ) ^ (-(1 : ℝ) / 2)
    (posDefInvSqrt (popCovMatrix μ_std)).toEuclideanLin (α₁ • m - (-α₂ • m)) = Δ • m := by
  intro μ_std τ Δ
  have hdiff : α₁ • m - (-α₂ • m) = m := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linear_combination m i * hsum
  have hβ : 0 ≤ mixtureBeta α₁ α₂ := mul_nonneg hα₁ hα₂
  have h1β : 0 < 1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2 := by positivity
  have hΔ : (Real.sqrt (1 + mixtureBeta α₁ α₂ * ‖m‖ ^ 2))⁻¹ = Δ := by
    dsimp only [Δ, τ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1β.le]; congr 1; ring
  rw [hdiff, cov_x hα₁ hα₂ hsum m Matrix.PosSemidef.one]
  ext i
  simpa only [Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hΔ] using
    congrFun (posDefInvSqrt_mulVec_self m hβ) i

/-- **Standardized mixture third-order slice identity (`\label{lemma:JADE_Tk}`, part 1)**:
$\mathbf{T}_k(\mathbf{x}_w) = \beta \gamma \Delta^3 (\mathbf{e}_k^\top \mathbf{m})
\mathbf{m}\mathbf{m}^\top$. -/
theorem thirdMomentSliceMatrix_whitened_eq {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (m : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    let μ_std := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (1 + β * τ) ^ (-(1 : ℝ) / 2)
    thirdMomentSliceMatrix (whitenMeasure μ_std) k =
      (β * γ * Δ ^ 3 * m k) • Matrix.vecMulVec m.ofLp m.ofLp := by
  intro μ_std β γ τ Δ
  have hw := standardized_whiten_vec hα₁ hα₂ hsum m
  have hsl := thirdMomentSliceMatrix_whitenMeasure_gaussianLocationMixture hα₁ hα₂ hsum
    (-α₂ • m) (α₁ • m) Matrix.PosDef.one k
  dsimp only at hw hsl; rw [hsl, hw]; ext i j
  simp only [PiLp.smul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; ring

/-- **Standardized mixture third-order slice action (`\label{lemma:JADE_Tk}`, part 2)**:
$\mathbf{T}_k(\mathbf{x}_w) \mathbf{u} = \beta \gamma \Delta^3 \tau^{1/2}
(\mathbf{e}_k^\top \mathbf{m}) \mathbf{m}$ for $\mathbf{u} = \tau^{-1/2} \mathbf{m}$. -/
theorem thirdMomentSliceMatrix_whitened_mulVec {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (k : Fin p) :
    let τ := ‖m‖ ^ 2
    let u := τ ^ (-(1 : ℝ) / 2) • m
    let Δ := (1 + mixtureBeta α₁ α₂ * τ) ^ (-(1 : ℝ) / 2)
    thirdMomentSliceMatrix (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
        k *ᵥ u.ofLp =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k) • m.ofLp := by
  intro τ u Δ
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  rw [thirdMomentSliceMatrix_whitened_eq hα₁ hα₂ hsum m k]
  have hdot : m.ofLp ⬝ᵥ u.ofLp = τ ^ ((1 : ℝ) / 2) := by
    dsimp only [u]; rw [WithLp.ofLp_smul, dotProduct_smul, dotProduct_ofLp_self_local, smul_eq_mul]
    change τ ^ (-(1 : ℝ) / 2) * τ = τ ^ ((1 : ℝ) / 2)
    nth_rw 2 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; congr 1; norm_num
  rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot, op_smul_eq_smul, smul_smul]; congr 1; ring

/-- **Standardized mixture third-order slice quadratic form (`\label{lemma:JADE_Tk}`, part 3)**:
$\mathbf{u}^\top \mathbf{T}_k(\mathbf{x}_w) \mathbf{u} = \beta \gamma \Delta^3 \tau
(\mathbf{e}_k^\top \mathbf{m})$. -/
theorem thirdMomentSliceMatrix_whitened_quad {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) (k : Fin p) :
    let τ := ‖m‖ ^ 2
    let u := τ ^ (-(1 : ℝ) / 2) • m
    let Δ := (1 + mixtureBeta α₁ α₂ * τ) ^ (-(1 : ℝ) / 2)
    u.ofLp ⬝ᵥ
      (thirdMomentSliceMatrix (whitenMeasure (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1))
        k *ᵥ u.ofLp) =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 * τ * m k := by
  intro τ u Δ
  have hτ : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  rw [thirdMomentSliceMatrix_whitened_mulVec hα₁ hα₂ hsum hm k, dotProduct_smul, smul_eq_mul]
  have hdot : u.ofLp ⬝ᵥ m.ofLp = τ ^ ((1 : ℝ) / 2) := by
    dsimp only [u]; rw [WithLp.ofLp_smul, smul_dotProduct, dotProduct_ofLp_self_local, smul_eq_mul]
    change τ ^ (-(1 : ℝ) / 2) * τ = τ ^ ((1 : ℝ) / 2)
    nth_rw 2 [← Real.rpow_one τ]; rw [← Real.rpow_add hτ]; congr 1; norm_num
  have hrpow : τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2) = τ := by rw [← Real.rpow_add hτ]; norm_num
  rw [hdot]
  calc (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 * τ ^ ((1 : ℝ) / 2) * m k) *
        τ ^ ((1 : ℝ) / 2)
      = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 *
          (τ ^ ((1 : ℝ) / 2) * τ ^ ((1 : ℝ) / 2)) * m k := by ring
    _ = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * Δ ^ 3 * τ * m k := by rw [hrpow]

private lemma whiten_scale_simplify {τ β : ℝ} (hτ : 0 < τ) (h1βτ : 0 < 1 + β * τ) :
    (Real.sqrt (τ / (1 + β * τ)))⁻¹ * (1 + β * τ)⁻¹ = (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) := by
  have hprod : 0 < τ * (1 + β * τ) := mul_pos hτ h1βτ
  have h1 : 1 + β * τ = Real.sqrt (1 + β * τ) * Real.sqrt (1 + β * τ) :=
    (Real.mul_self_sqrt h1βτ.le).symm
  have hsq_ne : Real.sqrt (1 + β * τ) ≠ 0 := (Real.sqrt_pos.mpr h1βτ).ne'
  calc (Real.sqrt (τ / (1 + β * τ)))⁻¹ * (1 + β * τ)⁻¹
      = (Real.sqrt (1 + β * τ) / Real.sqrt τ) *
          (Real.sqrt (1 + β * τ) * Real.sqrt (1 + β * τ))⁻¹ := by
        rw [Real.sqrt_div hτ.le, inv_div]; nth_rw 2 [h1]
    _ = (Real.sqrt τ * Real.sqrt (1 + β * τ))⁻¹ := by
        rw [mul_inv, div_eq_mul_inv]
        calc (Real.sqrt (1 + β * τ) * (Real.sqrt τ)⁻¹) *
              ((Real.sqrt (1 + β * τ))⁻¹ * (Real.sqrt (1 + β * τ))⁻¹)
            = (Real.sqrt (1 + β * τ) * (Real.sqrt (1 + β * τ))⁻¹) *
                ((Real.sqrt τ)⁻¹ * (Real.sqrt (1 + β * τ))⁻¹) := by ring
          _ = (Real.sqrt τ * Real.sqrt (1 + β * τ))⁻¹ := by
              rw [mul_inv_cancel₀ hsq_ne, one_mul, mul_inv]
    _ = (Real.sqrt (τ * (1 + β * τ)))⁻¹ := by rw [← Real.sqrt_mul hτ.le]
    _ = (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod.le]; congr 1; ring

theorem tobi_whitenMeasure_rankOne_params {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
    let h := μ₂ - μ₁
    let w := (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin h
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := mahalanobisTau h S
    ‖w‖ ^ 2 = τ / (1 + β * τ) ∧
      ‖‖w‖⁻¹ • w‖ = 1 ∧
      0 < β ^ 2 * γ ^ 2 * ‖w‖ ^ 6 ∧
      (posDefInvSqrt (popCovMatrix μ_mix)).toEuclideanLin (‖w‖⁻¹ • w) =
        (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) • discriminantDir h S ∧
      tobiMatrix (whitenMeasure μ_mix) =
        (β ^ 2 * γ ^ 2 * ‖w‖ ^ 6) •
          Matrix.vecMulVec (‖w‖⁻¹ • w).ofLp (‖w‖⁻¹ • w).ofLp := by
  intro μ_mix h w β γ τ
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ : 0 < γ := mixtureGamma_pos hα
  have hτ : 0 < τ := mahalanobisTau_pos hh hS
  have h1βτ : 0 < 1 + β * τ := one_add_mixtureBeta_mul_mahalanobisTau_pos hα₂ hα hh hS
  have hcov : popCovMatrix μ_mix = S + β • Matrix.vecMulVec h.ofLp h.ofLp :=
    popCovMatrix_gaussianLocationMixture hα₁ hα₂.le hsum μ₁ μ₂ hS.posSemidef
  have hC₂_pd : (popCovMatrix μ_mix).PosDef :=
    hcov ▸ posDef_add_smul_vecMulVec_self hS h hβ.le
  let A : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt (popCovMatrix μ_mix)
  have hA_symm : A.IsSymm := hC₂_pd.isSymm_posDefInvSqrt
  have hAA : A * A = (popCovMatrix μ_mix)⁻¹ := hC₂_pd.posDefInvSqrt_mul_self
  have hw_dot : w.ofLp ⬝ᵥ w.ofLp = τ / (1 + β * τ) := by
    calc w.ofLp ⬝ᵥ w.ofLp = (A *ᵥ h.ofLp) ⬝ᵥ (A *ᵥ h.ofLp) := rfl
      _ = h.ofLp ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ h.ofLp)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = h.ofLp ⬝ᵥ ((popCovMatrix μ_mix)⁻¹ *ᵥ h.ofLp) := by
          rw [hA_symm.eq, Matrix.mulVec_mulVec, hAA]
      _ = τ / (1 + β * τ) := by
          rw [hcov]; exact posDef_dotProduct_inv_add_smul_vecMulVec_mulVec_self hS h hβ.le
  have hw_norm_sq : ‖w‖ ^ 2 = τ / (1 + β * τ) := by rw [← hw_dot, dotProduct_ofLp_self_local]
  have hw_norm : ‖w‖ = Real.sqrt (τ / (1 + β * τ)) := by
    rw [← hw_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, norm_zero, sq, zero_mul] at hw_norm_sq; linarith [div_pos hτ h1βτ]
  have hu₀_norm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hψ : 0 < β ^ 2 * γ ^ 2 * ‖w‖ ^ 6 := by
    have : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne; positivity
  have hAw : A.toEuclideanLin w = (1 + β * τ)⁻¹ • discriminantDir h S := by
    ext i
    have hmul : A *ᵥ (A *ᵥ h.ofLp) = (1 + β * τ)⁻¹ • (S⁻¹ *ᵥ h.ofLp) := by
      rw [Matrix.mulVec_mulVec, hAA, hcov]
      exact posDef_inv_add_smul_vecMulVec_mulVec_self hS h hβ.le
    simpa only [w, Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      discriminantDir_apply] using congrFun hmul i
  have hAu₀ : A.toEuclideanLin (‖w‖⁻¹ • w) =
      (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) • discriminantDir h S := by
    rw [map_smul, hAw, smul_smul, hw_norm, whiten_scale_simplify hτ h1βτ]
  have hmap_w : whitenMeasure μ_mix =
      (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S).map (fun y ↦ A.toEuclideanLin y) := by
    have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂.le hsum μ₁ μ₂ S
    rw [whitenMeasure_def, ← map_sub_popMeanVec_gaussianLocationMixture hα₁ hα₂.le hsum μ₁ μ₂
      hS.posSemidef, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hint_w : ∀ r s t : Fin p, Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      z.ofLp r * z.ofLp s * z.ofLp t) (whitenMeasure μ_mix) := by
    rw [hmap_w]; exact integrable_triple_linear_map
      (integrable_triple_gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) A
  have hT_eq : tobiMatrix (whitenMeasure μ_mix) =
      (β ^ 2 * γ ^ 2 * ‖w‖ ^ 6) • Matrix.vecMulVec (‖w‖⁻¹ • w).ofLp (‖w‖⁻¹ • w).ofLp := by
    rw [tobiMatrix_eq_sum_sq hint_w]
    have hsl := thirdMomentSliceMatrix_whitenMeasure_gaussianLocationMixture hα₁ hα₂.le hsum
      μ₁ μ₂ hS
    dsimp only at hsl
    ext i j; rw [Matrix.sum_apply]
    have hterm (k : Fin p) : ((thirdMomentSliceMatrix (whitenMeasure μ_mix) k) ^ 2) i j =
        (β ^ 2 * γ ^ 2 * (w.ofLp ⬝ᵥ w.ofLp) * (w.ofLp i * w.ofLp j)) * (w k ^ 2) := by
      rw [hsl k, sq, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
        smul_smul, smul_smul, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      dsimp only [w, β, γ]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_w : ∑ k : Fin p, w k ^ 2 = ‖w‖ ^ 2 := by
      rw [hw_norm_sq, ← hw_dot, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ sq (w k)
    rw [hsum_w]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
    have hpow : ‖w‖ ^ 6 * (‖w‖⁻¹ * ‖w‖⁻¹) = ‖w‖ ^ 2 * ‖w‖ ^ 2 := by
      calc ‖w‖ ^ 6 * (‖w‖⁻¹ * ‖w‖⁻¹)
          = ‖w‖ ^ 4 * ((‖w‖ * ‖w‖⁻¹) * (‖w‖ * ‖w‖⁻¹)) := by ring
        _ = ‖w‖ ^ 2 * ‖w‖ ^ 2 := by
          rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]; ring
    calc β ^ 2 * γ ^ 2 * (w.ofLp ⬝ᵥ w.ofLp) * (w.ofLp i * w.ofLp j) * ‖w‖ ^ 2
        = β ^ 2 * γ ^ 2 * (‖w‖ ^ 2 * ‖w‖ ^ 2) * (w.ofLp i * w.ofLp j) := by
          rw [dotProduct_ofLp_self_local]; ring
      _ = β ^ 2 * γ ^ 2 * ‖w‖ ^ 6 * (‖w‖⁻¹ * w.ofLp i * (‖w‖⁻¹ * w.ofLp j)) := by
          rw [← hpow]; ring
  exact ⟨hw_norm_sq, hu₀_norm, hψ, hAu₀, hT_eq⟩

/-- **Fisher consistency of population TOBI**:
$\boldsymbol{\theta}_{\mathrm{L}}(\mu_{\mathrm{mix}}) =
s \{\tau(1 + \beta\tau)\}^{-1/2}\boldsymbol{\theta}$
for some sign $s \in \{-1, 1\}$. -/
theorem tobiPopEstimator_fisherConsistent {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
    let β := mixtureBeta α₁ α₂
    let τ := mahalanobisTau (μ₂ - μ₁) S
    ∃ s ∈ ({-1, 1} : Set ℝ),
      tobiPopEstimator μ_mix =
        s • (τ * (1 + β * τ)) ^ (-(1 : ℝ) / 2) • discriminantDir (μ₂ - μ₁) S := by
  intro μ_mix β τ
  have : NeZero p := ⟨by rintro rfl; exact hμ (Subsingleton.elim _ _)⟩
  obtain ⟨_, hu₀_norm, hψ, hAu₀, hT_eq⟩ := tobi_whitenMeasure_rankOne_params hα₂ hα hsum hμ hS
  dsimp only at hu₀_norm hψ hAu₀ hT_eq
  have heig : IsLeadingUnitEigenvector (tobiMatrix (whitenMeasure μ_mix))
      (measurableLeadingEigenvector (tobiMatrix (whitenMeasure μ_mix))) :=
    isLeadingUnitEigenvector_measurableLeadingEigenvector _
  dsimp only [μ_mix] at *
  rw [hT_eq] at heig
  rcases (isLeadingUnitEigenvector_smul_vecMulVec_iff hψ hu₀_norm).mp heig with hpos | hneg
  · refine ⟨1, by simp, ?_⟩; rw [tobiPopEstimator_def, hT_eq, hpos, hAu₀, one_smul]
  · refine ⟨-1, by simp, ?_⟩; rw [tobiPopEstimator_def, hT_eq, hneg, map_neg, hAu₀, neg_one_smul]

end TobiFisherConsistency

/-! ### 3. Affine Equivariance of Sample and Population TOBI -/

section TobiAffineEquivariance

/-- Predicate stating that a matrix `M : Matrix (Fin p) (Fin p) ℝ` has a unique leading unit
eigenvector up to sign (`±1`). -/
def HasSimpleLeadingEigenvector {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ u₁ u₂ : EuclideanSpace ℝ (Fin p),
    IsLeadingUnitEigenvector M u₁ → IsLeadingUnitEigenvector M u₂ → u₁ = u₂ ∨ u₁ = -u₂

theorem hasSimpleLeadingEigenvector_def {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    HasSimpleLeadingEigenvector M ↔
      ∀ u₁ u₂ : EuclideanSpace ℝ (Fin p),
        IsLeadingUnitEigenvector M u₁ → IsLeadingUnitEigenvector M u₂ → u₁ = u₂ ∨ u₁ = -u₂ :=
  Iff.rfl

@[simp, grind =]
theorem hasSimpleLeadingEigenvector_iff {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    HasSimpleLeadingEigenvector M ↔
      ∀ u₁ u₂ : EuclideanSpace ℝ (Fin p),
        IsLeadingUnitEigenvector M u₁ → IsLeadingUnitEigenvector M u₂ → u₁ = u₂ ∨ u₁ = -u₂ :=
  Iff.rfl

/-- Any symmetric matrix `M : Matrix (Fin p) (Fin p) ℝ` whose characteristic polynomial is
separable (distinct eigenvalues) has a simple leading eigenvector. -/
theorem hasSimpleLeadingEigenvector_of_separable_charpoly {p : ℕ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) (hsep : M.charpoly.Separable) :
    HasSimpleLeadingEigenvector M := by
  intro u₁ u₂ hu₁ hu₂
  have hherm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [hherm.charpoly_eq] at hsep
  have hinj : Function.Injective hherm.eigenvalues :=
    (Polynomial.separable_prod_X_sub_C_iff).mp hsep
  obtain ⟨hn₁, heig₁, hmax₁⟩ := (isLeadingUnitEigenvector_iff_eigenvector_of_isSymm hM u₁).mp hu₁
  obtain ⟨hn₂, heig₂, hmax₂⟩ := (isLeadingUnitEigenvector_iff_eigenvector_of_isSymm hM u₂).mp hu₂
  have hlam : u₁.ofLp ⬝ᵥ (M.mulVec u₁.ofLp) = u₂.ofLp ⬝ᵥ (M.mulVec u₂.ofLp) :=
    le_antisymm (hmax₂ u₁ hn₁) (hmax₁ u₂ hn₂)
  set lam := u₂.ofLp ⬝ᵥ (M.mulVec u₂.ofLp)
  have heig₁' : M.mulVec u₁.ofLp = lam • u₁.ofLp := by rwa [hlam] at heig₁
  let b := hherm.eigenvectorBasis
  have hcoord (v : EuclideanSpace ℝ (Fin p)) (hv : M.mulVec v.ofLp = lam • v.ofLp) (i : Fin p) :
      hherm.eigenvalues i * ⟪b i, v⟫ = lam * ⟪b i, v⟫ := by
    have hb_eig : M.mulVec (b i).ofLp = hherm.eigenvalues i • (b i).ofLp := by
      simpa [b] using hherm.mulVec_eigenvectorBasis i
    calc hherm.eigenvalues i * ⟪b i, v⟫
        = (hherm.eigenvalues i • (b i).ofLp) ⬝ᵥ v.ofLp := by
          rw [smul_dotProduct, dotProduct_ofLp_eq_inner_local, smul_eq_mul]
      _ = (M.mulVec (b i).ofLp) ⬝ᵥ v.ofLp := by rw [hb_eig]
      _ = (b i).ofLp ⬝ᵥ (M.mulVec v.ofLp) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq,
            dotProduct_comm]
      _ = lam * ⟪b i, v⟫ := by
          rw [hv, dotProduct_smul, dotProduct_ofLp_eq_inner_local, smul_eq_mul]
  have hu₂_ne : u₂ ≠ 0 := by intro h0; simp [h0] at hn₂
  have hex : ∃ i₀ : Fin p, hherm.eigenvalues i₀ = lam := by
    by_contra! hall
    have hzero : ∀ i : Fin p, ⟪b i, u₂⟫ = 0 := fun i ↦
      mul_left_cancel₀ (sub_ne_zero.mpr (hall i)) (by linear_combination hcoord u₂ heig₂ i)
    have hrepr := b.sum_repr u₂
    simp_rw [b.repr_apply_apply, hzero, zero_smul, Finset.sum_const_zero] at hrepr
    exact hu₂_ne hrepr.symm
  obtain ⟨i₀, hi₀⟩ := hex
  have hvanish (v : EuclideanSpace ℝ (Fin p)) (hv : M.mulVec v.ofLp = lam • v.ofLp)
      (i : Fin p) (hi : i ≠ i₀) : ⟪b i, v⟫ = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr fun hEq ↦ hi (hinj (hEq.trans hi₀.symm)))
      (by linear_combination hcoord v hv i)
  have hu₁_eq : u₁ = ⟪b i₀, u₁⟫ • b i₀ := by
    conv_lhs => rw [← b.sum_repr u₁]
    rw [Finset.sum_eq_single i₀]
    · simp [b.repr_apply_apply]
    · intro i _ hi; simp [b.repr_apply_apply, hvanish u₁ heig₁' i hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hu₂_eq : u₂ = ⟪b i₀, u₂⟫ • b i₀ := by
    conv_lhs => rw [← b.sum_repr u₂]
    rw [Finset.sum_eq_single i₀]
    · simp [b.repr_apply_apply]
    · intro i _ hi; simp [b.repr_apply_apply, hvanish u₂ heig₂ i hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hb_norm : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
  have hc₁_sq : ⟪b i₀, u₁⟫ ^ 2 = 1 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖) hu₁_eq
    rw [hn₁, norm_smul, hb_norm, mul_one, Real.norm_eq_abs] at h1
    calc ⟪b i₀, u₁⟫ ^ 2 = |⟪b i₀, u₁⟫| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [← h1, one_pow]
  have hc₂_sq : ⟪b i₀, u₂⟫ ^ 2 = 1 := by
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖) hu₂_eq
    rw [hn₂, norm_smul, hb_norm, mul_one, Real.norm_eq_abs] at h2
    calc ⟪b i₀, u₂⟫ ^ 2 = |⟪b i₀, u₂⟫| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [← h2, one_pow]
  rcases sq_eq_one_iff.mp hc₁_sq with h1 | h1 <;> rcases sq_eq_one_iff.mp hc₂_sq with h2 | h2
  · left; rw [hu₁_eq, hu₂_eq, h1, h2]
  · right; rw [hu₁_eq, hu₂_eq, h1, h2]; simp
  · right; rw [hu₁_eq, hu₂_eq, h1, h2]; simp
  · left; rw [hu₁_eq, hu₂_eq, h1, h2]

private lemma isUnit_transpose_matrix {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) :
    IsUnit Aᵀ :=
  (Matrix.isUnit_iff_isUnit_det Aᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det A).mp hA)

/-- Affine transformation law for the inverse symmetric square root (`\eqref{eq:inverse_root_ae}`):
there exists an orthogonal matrix `V` with
`(Aᵀ * C * A)^{-1/2} = V * C^{-1/2} * (A⁻¹)ᵀ` and `(Aᵀ * C * A)^{-1/2} * V = A⁻¹ * C^{-1/2}`. -/
theorem posDefInvSqrt_conj_affine {p : ℕ} {C A : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) (hA : IsUnit A) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      posDefInvSqrt (Aᵀ * C * A) = V * posDefInvSqrt C * (A⁻¹)ᵀ ∧
        posDefInvSqrt (Aᵀ * C * A) * V = A⁻¹ * posDefInvSqrt C := by
  have hAt : IsUnit Aᵀ := isUnit_transpose_matrix hA
  have hC'_pd : (Aᵀ * C * A).PosDef := by
    have hform : Aᵀ * C * A = Aᵀ * C * star Aᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    rw [hform]; exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hAt (x := C)).mpr hC
  let Wx := posDefInvSqrt C
  let Wy := posDefInvSqrt (Aᵀ * C * A)
  let V := Wy * Aᵀ * covSqrt C
  have hWx_symm : Wx.IsSymm := hC.isSymm_posDefInvSqrt
  have hWy_symm : Wy.IsSymm := hC'_pd.isSymm_posDefInvSqrt
  have hCsqrt_symm : (covSqrt C).IsSymm := isSymm_covSqrt C
  have hC'_inv : (Aᵀ * C * A)⁻¹ = A⁻¹ * C⁻¹ * (Aᵀ)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hVtV : Vᵀ * V = 1 := by
    calc Vᵀ * V = (covSqrt C)ᵀ * A * (Wyᵀ * Wy) * Aᵀ * covSqrt C := by
          simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = covSqrt C * A * (Wy * Wy) * Aᵀ * covSqrt C := by rw [hCsqrt_symm.eq, hWy_symm.eq]
      _ = covSqrt C * (A * A⁻¹) * C⁻¹ * ((Aᵀ)⁻¹ * Aᵀ) * covSqrt C := by
          rw [hC'_pd.posDefInvSqrt_mul_self, hC'_inv]; simp only [Matrix.mul_assoc]
      _ = covSqrt C * (Wx * Wx) * covSqrt C := by
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA),
            Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aᵀ).mp hAt),
            Matrix.mul_one, Matrix.mul_one, hC.posDefInvSqrt_mul_self]
      _ = (covSqrt C * Wx) * (Wx * covSqrt C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC.covSqrt_mul_posDefInvSqrt, hC.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
  have hWy_eq : Wy = V * Wx * (A⁻¹)ᵀ := by
    calc Wy = Wy * (Aᵀ * (Aᵀ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det Aᵀ).mp hAt), Matrix.mul_one]
      _ = Wy * Aᵀ * (covSqrt C * Wx) * (A⁻¹)ᵀ := by
          rw [hC.covSqrt_mul_posDefInvSqrt, Matrix.mul_one, Matrix.transpose_nonsing_inv]
          simp only [Matrix.mul_assoc]
      _ = V * Wx * (A⁻¹)ᵀ := by simp only [V, Matrix.mul_assoc]
  have hWyV : Wy * V = A⁻¹ * Wx := by
    calc Wy * V = Wyᵀ * V := by rw [hWy_symm.eq]
      _ = (V * Wx * (A⁻¹)ᵀ)ᵀ * V := by rw [hWy_eq]
      _ = A⁻¹ * Wxᵀ * (Vᵀ * V) := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = A⁻¹ * Wx := by rw [hWx_symm.eq, hVtV, Matrix.mul_one]
  exact ⟨V, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hVtV, hWy_eq, hWyV⟩

private lemma norm_orthogonal_transpose_toEuclideanLin {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖Vᵀ.toEuclideanLin v‖ = ‖v‖ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hsq : ‖Vᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← dotProduct_ofLp_self_local, ← dotProduct_ofLp_self_local]
    change (Vᵀ *ᵥ v.ofLp) ⬝ᵥ (Vᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma toEuclideanLin_orthogonal_cancel {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Vᵀ.toEuclideanLin (V.toEuclideanLin v) = v ∧ V.toEuclideanLin (Vᵀ.toEuclideanLin v) = v := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  refine ⟨?_, ?_⟩ <;> ext i
  · change (Vᵀ *ᵥ (V *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  · change (V *ᵥ (Vᵀ *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]

private lemma isLeadingUnitEigenvector_orthogonal_conj_iff {p : ℕ}
    {M V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    IsLeadingUnitEigenvector (V * M * Vᵀ) u ↔
      IsLeadingUnitEigenvector M (Vᵀ.toEuclideanLin u) := by
  have hquad (v : EuclideanSpace ℝ (Fin p)) :
      v.ofLp ⬝ᵥ ((V * M * Vᵀ).mulVec v.ofLp) =
        (Vᵀ.toEuclideanLin v).ofLp ⬝ᵥ (M.mulVec (Vᵀ.toEuclideanLin v).ofLp) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    change v.ofLp ⬝ᵥ ((V * (M * Vᵀ)) *ᵥ v.ofLp) = (Vᵀ *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ (Vᵀ *ᵥ v.ofLp))
    conv_lhs =>
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec]
  rw [isLeadingUnitEigenvector_iff, isLeadingUnitEigenvector_iff]
  constructor
  · rintro ⟨hu, hmax⟩
    refine ⟨(norm_orthogonal_transpose_toEuclideanLin hV u).trans hu, fun w hw ↦ ?_⟩
    have hw_orth : ‖V.toEuclideanLin w‖ = 1 := by
      rw [← norm_orthogonal_transpose_toEuclideanLin hV (V.toEuclideanLin w),
        (toEuclideanLin_orthogonal_cancel hV w).1, hw]
    have hmax' := hmax (V.toEuclideanLin w) hw_orth
    rw [hquad, hquad, (toEuclideanLin_orthogonal_cancel hV w).1] at hmax'; exact hmax'
  · rintro ⟨hu, hmax⟩
    refine ⟨(norm_orthogonal_transpose_toEuclideanLin hV u).symm.trans hu, fun w hw ↦ ?_⟩
    rw [hquad w, hquad u]; exact hmax (Vᵀ.toEuclideanLin w)
      ((norm_orthogonal_transpose_toEuclideanLin hV w).trans hw)

private lemma estimator_affine_of_conj {p : ℕ} [NeZero p]
    {Wx Wy A V Tx Ty : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hWyV : Wy * V = A⁻¹ * Wx)
    (hTy : Ty = V * Tx * Vᵀ) (hsimple : HasSimpleLeadingEigenvector Tx) :
    ∃ s ∈ ({-1, 1} : Set ℝ),
      Wy.toEuclideanLin (measurableLeadingEigenvector Ty) =
        s • A⁻¹.toEuclideanLin (Wx.toEuclideanLin (measurableLeadingEigenvector Tx)) := by
  let ux := measurableLeadingEigenvector Tx
  let uy := measurableLeadingEigenvector Ty
  have huy_eig : IsLeadingUnitEigenvector (V * Tx * Vᵀ) uy :=
    hTy ▸ isLeadingUnitEigenvector_measurableLeadingEigenvector Ty
  have hor := hsimple (Vᵀ.toEuclideanLin uy) ux
    ((isLeadingUnitEigenvector_orthogonal_conj_iff hV uy).mp huy_eig)
    (isLeadingUnitEigenvector_measurableLeadingEigenvector Tx)
  have hmul_id : Wy.toEuclideanLin (V.toEuclideanLin ux) =
      A⁻¹.toEuclideanLin (Wx.toEuclideanLin ux) := by
    ext r; change (Wy *ᵥ (V *ᵥ ux.ofLp)) r = (A⁻¹ *ᵥ (Wx *ᵥ ux.ofLp)) r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWyV]
  rcases hor with hpos | hneg
  · have huy_eq : uy = V.toEuclideanLin ux := by
      rw [← (toEuclideanLin_orthogonal_cancel hV uy).2, hpos]
    exact ⟨1, by simp, by change Wy.toEuclideanLin uy = _; rw [huy_eq, hmul_id, one_smul]⟩
  · have huy_eq : uy = -(V.toEuclideanLin ux) := by
      rw [← (toEuclideanLin_orthogonal_cancel hV uy).2, hneg, map_neg]
    exact ⟨-1, by simp, by
      change Wy.toEuclideanLin uy = _; rw [huy_eq, map_neg, hmul_id, neg_one_smul]⟩

private lemma sum_sq_orthogonal_conj {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (T : Fin p → Matrix (Fin p) (Fin p) ℝ) :
    ∑ k : Fin p, (V * (∑ a : Fin p, V k a • T a) * Vᵀ) ^ 2 =
      V * (∑ a : Fin p, T a ^ 2) * Vᵀ := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have hV_delta (a b : Fin p) : ∑ k : Fin p, V k a * V k b = if a = b then 1 else 0 := by
    have hm := congrFun (congrFun hVtV a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hm
  simp_rw [sq]
  have hsq_term (k : Fin p) :
      (V * (∑ a : Fin p, V k a • T a) * Vᵀ) * (V * (∑ b : Fin p, V k b • T b) * Vᵀ) =
        V * (∑ a : Fin p, ∑ b : Fin p, (V k a * V k b) • (T a * T b)) * Vᵀ := by
    calc (V * (∑ a, V k a • T a) * Vᵀ) * (V * (∑ b, V k b • T b) * Vᵀ)
        = V * ((∑ a, V k a • T a) * (Vᵀ * V) * (∑ b, V k b • T b)) * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (∑ a, ∑ b, (V k a * V k b) • (T a * T b)) * Vᵀ := by
          rw [hVtV, Matrix.mul_one, Finset.sum_mul]
          congr 2; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp_rw [hsq_term]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2; ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (f := fun b ↦ ∑ k : Fin p, V k a * V k b * (T a * T b) r s) a]
  · rw [← Finset.sum_mul, hV_delta a a, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  · intro b _ hba
    rw [← Finset.sum_mul, hV_delta a b, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hba),
      zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sampleThirdMomentSliceMatrix_orthogonal {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) (V : Matrix (Fin p) (Fin p) ℝ) (k : Fin p) :
    sampleThirdMomentSliceMatrix (fun i ↦ V.toEuclideanLin (z i)) k =
      V * (∑ a : Fin p, V k a • sampleThirdMomentSliceMatrix z a) * Vᵀ := by
  ext r s
  simp only [sampleThirdMomentSliceMatrix_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.transpose_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sampleTobiMatrix_orthogonal {p n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin p)) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    sampleTobiMatrix (fun i ↦ V.toEuclideanLin (z i)) = V * sampleTobiMatrix z * Vᵀ := by
  rw [sampleTobiMatrix_eq_sum_sq, sampleTobiMatrix_eq_sum_sq]
  simp_rw [sampleThirdMomentSliceMatrix_orthogonal]
  exact sum_sq_orthogonal_conj hV _

/-- Affine transformation law for sample-whitened observations. -/
theorem whitenSample_affine {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) {A V : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (hWy_eq : posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) =
      V * posDefInvSqrt (sampleCovMatrix x) * (A⁻¹)ᵀ)
    (b : EuclideanSpace ℝ (Fin p)) :
    whitenSample (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) =
      fun i ↦ V.toEuclideanLin (whitenSample x i) := by
  ext i r
  have hmean := sampleMeanVec_affine hn x Aᵀ b
  have hsub : (Aᵀ.toEuclideanLin (x i) + b) -
      sampleMeanVec (fun j ↦ Aᵀ.toEuclideanLin (x j) + b) =
      Aᵀ.toEuclideanLin (x i - sampleMeanVec x) := by
    rw [hmean, add_sub_add_right_eq_sub, ← map_sub]
  dsimp only [whitenSample]; rw [hsub, sampleCovMatrix_affine]
  have hAt : IsUnit Aᵀ := isUnit_transpose_matrix hA
  have hmat : posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) * Aᵀ =
      V * posDefInvSqrt (sampleCovMatrix x) := by
    rw [hWy_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aᵀ).mp hAt), Matrix.mul_one]
  change (posDefInvSqrt (Aᵀ * sampleCovMatrix x * A) *ᵥ (Aᵀ *ᵥ (x i - sampleMeanVec x).ofLp)) r =
    (V *ᵥ (posDefInvSqrt (sampleCovMatrix x) *ᵥ (x i - sampleMeanVec x).ofLp)) r
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

private lemma posDef_sampleCovMatrix_ne_zero {p n : ℕ} [NeZero p]
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hC : (sampleCovMatrix x).PosDef) : 0 < n := by
  by_contra! h0; have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0; subst hn0
  have h0mat : sampleCovMatrix x = 0 := by simp [sampleCovMatrix_def]
  have hdet := hC.det_pos
  rw [h0mat, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

/-- **Deterministic affine equivariance of sample TOBI**:
for any invertible `A : Matrix (Fin p) (Fin p) ℝ` and shift `b`, whenever `sampleCovMatrix x` is
positive definite and `sampleTobiMatrix (whitenSample x)` has a simple leading eigenvalue,
$$\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{A}^\top \mathbf{x}_i + \mathbf{b}) =
s \mathbf{A}^{-1} \hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{x}_i)$$
for some sign $s \in \{-1, 1\}$. -/
theorem tobiSampleEstimator_affineEquivariant_of_simple {p n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (hC : (sampleCovMatrix x).PosDef)
    (hsimple : HasSimpleLeadingEigenvector (sampleTobiMatrix (whitenSample x)))
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin p)) :
    ∃ s ∈ ({-1, 1} : Set ℝ),
      tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) =
        s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) := by
  by_cases hp : p = 0
  · subst hp; refine ⟨1, by simp, Subsingleton.elim _ _⟩
  have : NeZero p := ⟨hp⟩
  obtain ⟨V, hV_orth, hWy_eq, hWyV⟩ := posDefInvSqrt_conj_affine hC hA
  have hwhiten := whitenSample_affine (posDef_sampleCovMatrix_ne_zero hC) x hA hWy_eq b
  have hT_y : sampleTobiMatrix (whitenSample (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)) =
      V * sampleTobiMatrix (whitenSample x) * Vᵀ := by
    rw [hwhiten]; exact sampleTobiMatrix_orthogonal (whitenSample x) hV_orth
  rw [tobiSampleEstimator_def, tobiSampleEstimator_def, sampleCovMatrix_affine]
  exact estimator_affine_of_conj hV_orth hWyV hT_y hsimple

/-- **Population affine equivariance of TOBI (`\label{lem:tobi_ae}`, Section 5 remark)**:
for any invertible `A : Matrix (Fin p) (Fin p) ℝ`, shift `b`, and distribution `μ` with finite
third moments, positive-definite covariance, and simple leading eigenvector of
`tobiMatrix (whitenMeasure μ)`,
$$\boldsymbol{\theta}_{\mathrm{L}}(\mu_{\mathbf{A}^\top \mathbf{x} + \mathbf{b}}) =
s \mathbf{A}^{-1} \boldsymbol{\theta}_{\mathrm{L}}(\mu)$$
for some sign $s \in \{-1, 1\}$. -/
theorem tobiPopEstimator_affineEquivariant {p : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hint3 : ∀ i k j : Fin p, Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      z.ofLp i * z.ofLp k * z.ofLp j) (whitenMeasure μ))
    (hC : (popCovMatrix μ).PosDef)
    (hsimple : HasSimpleLeadingEigenvector (tobiMatrix (whitenMeasure μ)))
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A)
    (b : EuclideanSpace ℝ (Fin p)) :
    ∃ s ∈ ({-1, 1} : Set ℝ),
      tobiPopEstimator (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) =
        s • A⁻¹.toEuclideanLin (tobiPopEstimator μ) := by
  by_cases hp : p = 0
  · subst hp; refine ⟨1, by simp, Subsingleton.elim _ _⟩
  have : NeZero p := ⟨hp⟩
  let μy := μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)
  have hCy : popCovMatrix μy = Aᵀ * popCovMatrix μ * A := popCovMatrix_map_affine μ hμ A b
  obtain ⟨V, hV_orth, hWy_eq, hWyV⟩ := posDefInvSqrt_conj_affine hC hA
  have hwhiten : whitenMeasure μy = (whitenMeasure μ).map (fun z ↦ V.toEuclideanLin z) := by
    rw [whitenMeasure_def, whitenMeasure_def,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x r
    have hmean := popMeanVec_map_affine μ (hμ.integrable one_le_two) Aᵀ b
    have hsub : Aᵀ.toEuclideanLin x + b - popMeanVec μy =
        Aᵀ.toEuclideanLin (x - popMeanVec μ) := by
      dsimp only [μy]; rw [hmean, add_sub_add_right_eq_sub, ← map_sub]
    dsimp only [Function.comp_apply]; rw [hsub, hCy]
    have hAt : IsUnit Aᵀ := isUnit_transpose_matrix hA
    have hmat : posDefInvSqrt (Aᵀ * popCovMatrix μ * A) * Aᵀ =
        V * posDefInvSqrt (popCovMatrix μ) := by
      rw [hWy_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aᵀ).mp hAt), Matrix.mul_one]
    change (posDefInvSqrt (Aᵀ * popCovMatrix μ * A) *ᵥ (Aᵀ *ᵥ (x - popMeanVec μ).ofLp)) r =
      (V *ᵥ (posDefInvSqrt (popCovMatrix μ) *ᵥ (x - popMeanVec μ).ofLp)) r
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
  have hint3V : ∀ i k j : Fin p, Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      z.ofLp i * z.ofLp k * z.ofLp j) (whitenMeasure μy) := by
    rw [hwhiten]; exact integrable_triple_linear_map hint3 V
  have hslice (k : Fin p) : thirdMomentSliceMatrix (whitenMeasure μy) k =
      V * (∑ a : Fin p, V k a • thirdMomentSliceMatrix (whitenMeasure μ) a) * Vᵀ := by
    ext r s
    rw [thirdMomentSliceMatrix_apply hint3V k r s, hwhiten,
      integral_map (by fun_prop) (by fun_prop), integral_triple_toEuclideanLin hint3]
    simp_rw [← thirdMomentSliceMatrix_apply hint3]
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hT_y : tobiMatrix (whitenMeasure μy) = V * tobiMatrix (whitenMeasure μ) * Vᵀ := by
    rw [tobiMatrix_eq_sum_sq hint3V, tobiMatrix_eq_sum_sq hint3]
    simp_rw [hslice]; exact sum_sq_orthogonal_conj hV_orth _
  rw [tobiPopEstimator_def, tobiPopEstimator_def, hCy]
  exact estimator_affine_of_conj hV_orth hWyV hT_y hsimple

end TobiAffineEquivariance

end Papers.arxiv_2508_02412
