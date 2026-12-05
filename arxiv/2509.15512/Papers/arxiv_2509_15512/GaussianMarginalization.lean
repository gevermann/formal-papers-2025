module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Calvetti, N. Hyvönen, V. Kolehmainen, E.
   Somersalo, "Spotlight Inversion by Orthogonal Projections", arXiv:2509.15512v2,
   https://arxiv.org/abs/2509.15512v2, DOI: https://doi.org/10.1137/25m1807150. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15512.BayesianLinearModel
public import Papers.arxiv_2509_15512.GaussianConditioning
public import TauCeti.Probability.Distributions.Gaussian.Density

import Papers.arxiv_2509_15512.ForwardSpotlight
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Pointwise Gaussian Density Marginalization and Bayes' Rule on the Spotlight

Formalization of the Schur-complement Gaussian density factorization, pointwise Bayes' rule,
Theorem 3.1 equivalence between nuisance lumping/conditioning and Lebesgue marginalization of the
full posterior density, and concrete realization and sharpness witnesses from Section 3.1 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 287–403).

The algebraic Bayesian linear model parameters and completion-of-squares identities live in
`Papers.«arxiv-2509.15512».BayesianLinearModel`, while joint Gaussian covariances, stochastic
laws, and regular conditional distributions (`condDistrib`) live in
`Papers.«arxiv-2509.15512».GaussianConditioning`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Pointwise Lebesgue density marginalization and Bayes' rule**:
  - `integrable_multivariateGaussianPDFReal`, `integral_multivariateGaussianPDFReal`,
    `multivariateGaussianPDFReal_sumEquivProd_symm_eq_mul`,
    `integrable_multivariateGaussianPDFReal_sumEquivProd_snd`,
    `integral_multivariateGaussianPDFReal_sumEquivProd_snd`:
    Schur-complement density factorization and blockwise Lebesgue integration of nondegenerate
    multivariate Gaussian densities.
  - `bayesian_posterior_pdfReal_eq`, `spotlight_full_posterior_pdfReal_eq`,
    `spotlight_conditioning_pdfReal_eq`, `integrable_spotlight_bayesRatio_snd`,
    `spotlight_conditioning_eq_marginalization`:
    pointwise Bayes density ratio for the full posterior, conditioning density ratio of
    `(X₁, B)`, nuisance integrability, and Theorem 3.1 equivalence of lumping/conditioning with
    Lebesgue marginalization over the nuisance variable `x₂`.
- **Canonical realization and concrete witnesses**:
  - `exists_bayesianSpotlight_realization`, `spotlightMarginal_correlated_fin_witness`,
    `not_posDef_spotlightMarginalCov_zero_witness`:
    canonical stochastic realization on the product space, correlated `Fin 1 ⊕ Fin 1` posterior
    witness, and zero-covariance non-positive-definiteness sharpness witness.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Section 3.1, lines 299–310: `exists_bayesianSpotlight_realization`.
  - Section 3.1, lines 312–341 (`\label{eq:marginalX1}`, Theorem 3.1):
    `integrable_spotlight_bayesRatio_snd`, `spotlight_conditioning_eq_marginalization`.
  - Section 3.1, lines 344–373: `spotlight_conditioning_pdfReal_eq`.
  - Section 3.1, lines 375–401: `bayesian_posterior_pdfReal_eq`,
    `spotlight_full_posterior_pdfReal_eq`,
    `integral_multivariateGaussianPDFReal_sumEquivProd_snd`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real TauCeti.Probability
open ProbabilityTheory (multivariateGaussian condDistrib HasLaw IndepFun)
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

/-! ### 1. Pointwise Lebesgue Density Marginalization and Bayes' Rule (Theorem 3.1) -/

section DensityMarginalization

/-- Any nondegenerate multivariate Gaussian density `multivariateGaussianPDFReal μ S` is Lebesgue
integrable on `EuclideanSpace ℝ ι`. -/
theorem integrable_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal μ S) volume := by
  have hdens := multivariateGaussian_eq_withDensity hS μ
  rw [multivariateGaussianPDF_def] at hdens
  exact integrable_of_eq_withDensity hdens
    ((measurable_multivariateGaussianPDFReal μ S).aemeasurable (μ := volume))
    (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S))

/-- Any nondegenerate multivariate Gaussian density integrates to `1` over
`EuclideanSpace ℝ ι`. -/
theorem integral_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal μ S x = 1 := by
  have hmeas : AEMeasurable (multivariateGaussianPDFReal μ S) volume :=
    (measurable_multivariateGaussianPDFReal μ S).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal μ S :=
    Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ S)
  have h1 : ∫ _x, (1 : ℝ) ∂(multivariateGaussian μ S) = 1 := by simp
  rw [multivariateGaussian_eq_withDensity hS μ, multivariateGaussianPDF_def,
    integral_withDensity_ofReal hmeas hnn] at h1
  simpa using h1

private lemma toEuclideanLin_fromBlocks_apply {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (M₁₁ : Matrix ι ι' ℝ) (M₁₂ : Matrix ι κ' ℝ) (M₂₁ : Matrix κ ι' ℝ) (M₂₂ : Matrix κ κ' ℝ)
    (u : EuclideanSpace ℝ ι') (v : EuclideanSpace ℝ κ') :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v)) =
      EuclideanSpace.sumEquivProd.symm
        (M₁₁.toEuclideanLin u + M₁₂.toEuclideanLin v,
          M₂₁.toEuclideanLin u + M₂₂.toEuclideanLin v) := by
  ext (i | j)
  · change ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inl i) =
      (M₁₁.toEuclideanLin u + M₁₂.toEuclideanLin v).ofLp i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · change ((Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin
        (EuclideanSpace.sumEquivProd.symm (u, v))).ofLp (Sum.inr j) =
      (M₂₁.toEuclideanLin u + M₂₂.toEuclideanLin v).ofLp j
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_inv_quadratic_eq_add_schur {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    let S₁₁ := S.submatrix Sum.inl Sum.inl; let S₁₂ := S.submatrix Sum.inl Sum.inr
    let S₂₁ := S.submatrix Sum.inr Sum.inl; let S₂₂ := S.submatrix Sum.inr Sum.inr
    let S_cond := S₂₂ - S₂₁ * S₁₁⁻¹ * S₁₂
    ⟪EuclideanSpace.sumEquivProd.symm (u, v),
        S⁻¹.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))⟫ =
      ⟪u, S₁₁⁻¹.toEuclideanLin u⟫ +
        ⟪v - (S₂₁ * S₁₁⁻¹).toEuclideanLin u,
          S_cond⁻¹.toEuclideanLin (v - (S₂₁ * S₁₁⁻¹).toEuclideanLin u)⟫ := by
  intro S₁₁ S₁₂ S₂₁ S₂₂ S_cond
  have hS₁₁ : S₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (i | i) (j | j) <;> rfl
  have hS₂₁ : S₂₁ = S₁₂ᵀ := by
    ext i j; simpa [S₂₁, S₁₂, Matrix.transpose_apply] using
      (hS.isHermitian.apply (Sum.inr i) (Sum.inl j)).symm
  let _ : Invertible S := hS.isUnit.invertible
  let _ : Invertible S₁₁ := hS₁₁.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) :=
    Invertible.copy ‹Invertible S› _ hblocks
  let _ : Invertible (S₂₂ - S₂₁ * ⅟S₁₁ * S₁₂) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible S₁₁ S₁₂ S₂₁ S₂₂
  have hinv_blocks : S⁻¹ =
      Matrix.fromBlocks (S₁₁⁻¹ + S₁₁⁻¹ * S₁₂ * S_cond⁻¹ * S₂₁ * S₁₁⁻¹)
        (-(S₁₁⁻¹ * S₁₂ * S_cond⁻¹)) (-(S_cond⁻¹ * S₂₁ * S₁₁⁻¹)) S_cond⁻¹ := by
    rw [← hblocks, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    simp only [S_cond, Matrix.invOf_eq_nonsing_inv]
  set K := S₂₁ * S₁₁⁻¹
  have hKT : Kᵀ = S₁₁⁻¹ * S₁₂ := by
    have hS₁₁_symm : (S₁₁⁻¹)ᵀ = S₁₁⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hS₁₁.inv.isHermitian.eq]
    rw [Matrix.transpose_mul, hS₁₁_symm, hS₂₁, Matrix.transpose_transpose]
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 0 (-K) 1
  have hfactor : S⁻¹ = Tᵀ * Matrix.fromBlocks S₁₁⁻¹ 0 0 S_cond⁻¹ * T := by
    rw [hinv_blocks]
    simp only [T, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, hKT, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]; rfl
  rw [hfactor, ← Matrix.conjTranspose_eq_transpose_of_trivial T,
    ← Matrix.inner_toEuclideanLin_toEuclideanLin T (Matrix.fromBlocks S₁₁⁻¹ 0 0 S_cond⁻¹)]
  have hTu : T.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v)) =
      EuclideanSpace.sumEquivProd.symm (u, v - K.toEuclideanLin u) := by
    rw [toEuclideanLin_fromBlocks_apply]; simp [sub_eq_add_neg, add_comm]
  rw [hTu, toEuclideanLin_fromBlocks_apply]; simp [PiLp.inner_apply]

/-- **Gaussian joint-to-marginal-times-conditional density factorization** (via Schur complement):
for a positive-definite block covariance `S` on `ι ⊕ κ`, the joint density at `(x₁, x₂)` factors
pointwise as the marginal density of `x₁` times the conditional density of `x₂ | x₁`. -/
theorem multivariateGaussianPDFReal_sumEquivProd_symm_eq_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef)
    (x₁ : EuclideanSpace ℝ ι) (x₂ : EuclideanSpace ℝ κ) :
    let μ₁ := (EuclideanSpace.sumEquivProd μ).1; let μ₂ := (EuclideanSpace.sumEquivProd μ).2
    let S₁₁ := S.submatrix Sum.inl Sum.inl; let S₁₂ := S.submatrix Sum.inl Sum.inr
    let S₂₁ := S.submatrix Sum.inr Sum.inl; let S₂₂ := S.submatrix Sum.inr Sum.inr
    let S_cond := S₂₂ - S₂₁ * S₁₁⁻¹ * S₁₂
    multivariateGaussianPDFReal μ S (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      multivariateGaussianPDFReal μ₁ S₁₁ x₁ *
        multivariateGaussianPDFReal (μ₂ + (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁)) S_cond x₂ := by
  intro μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂ S_cond
  have hS₁₁ : S₁₁.PosDef := hS.submatrix Sum.inl_injective
  have hblocks : Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ = S := by ext (i | i) (j | j) <;> rfl
  let _ : Invertible S₁₁ := hS₁₁.isUnit.invertible
  have hdet : S.det = S₁₁.det * S_cond.det := by
    rw [← hblocks, Matrix.det_fromBlocks₁₁]; simp [S_cond, Matrix.invOf_eq_nonsing_inv]
  have hS_cond_det_pos : 0 < S_cond.det :=
    pos_of_mul_pos_right (hdet ▸ hS.det_pos) hS₁₁.det_pos.le
  have hdiff : EuclideanSpace.sumEquivProd.symm (x₁, x₂) - μ =
      EuclideanSpace.sumEquivProd.symm (x₁ - μ₁, x₂ - μ₂) := by
    rw [← EuclideanSpace.sumEquivProd.symm_apply_apply μ, ← map_sub]; rfl
  have hsub_eq : x₂ - (μ₂ + (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁)) =
      (x₂ - μ₂) - (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁) := by abel
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [hdiff, fromBlocks_inv_quadratic_eq_add_schur hS (x₁ - μ₁) (x₂ - μ₂), hsub_eq, hdet,
    Real.mul_rpow hS₁₁.det_pos.le hS_cond_det_pos.le,
    show -(Fintype.card (ι ⊕ κ) : ℝ) / 2 =
      (-(Fintype.card ι : ℝ) / 2) + (-(Fintype.card κ : ℝ) / 2) by
      rw [Fintype.card_sum, Nat.cast_add]; ring,
    Real.rpow_add (by positivity : (0 : ℝ) < 2 * π),
    show -(⟪x₁ - μ₁, S₁₁⁻¹.toEuclideanLin (x₁ - μ₁)⟫ +
        ⟪x₂ - μ₂ - (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁),
          S_cond⁻¹.toEuclideanLin (x₂ - μ₂ - (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁))⟫) / 2 =
      -⟪x₁ - μ₁, S₁₁⁻¹.toEuclideanLin (x₁ - μ₁)⟫ / 2 +
        -⟪x₂ - μ₂ - (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁),
          S_cond⁻¹.toEuclideanLin
            (x₂ - μ₂ - (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁))⟫ / 2 by ring,
    Real.exp_add]
  ring

private lemma posDef_schur_complement₁₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (S.submatrix Sum.inr Sum.inr -
      S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹ *
        S.submatrix Sum.inl Sum.inr).PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  have hswap : (S.submatrix (Equiv.sumComm κ ι) (Equiv.sumComm κ ι)).PosDef :=
    hS.submatrix (Equiv.sumComm κ ι).injective
  have hcond := hswap.gaussianCondCov
  rw [Matrix.gaussianCondCov_of_posDef (hswap.submatrix Sum.inr_injective)] at hcond
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using hcond

/-- For each fixed first block `x₁`, the section `x₂ ↦ multivariateGaussianPDFReal μ S (x₁, x₂)`
is Lebesgue integrable on `EuclideanSpace ℝ κ`. -/
theorem integrable_multivariateGaussianPDFReal_sumEquivProd_snd
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef)
    (x₁ : EuclideanSpace ℝ ι) :
    Integrable (fun x₂ : EuclideanSpace ℝ κ ↦
      multivariateGaussianPDFReal μ S (EuclideanSpace.sumEquivProd.symm (x₁, x₂))) volume := by
  simp_rw [multivariateGaussianPDFReal_sumEquivProd_symm_eq_mul μ hS x₁]
  exact (integrable_multivariateGaussianPDFReal _ (posDef_schur_complement₁₁ hS)).const_mul _

/-- **Gaussian marginalization identity**: integrating out the second block `x₂` of a joint
nondegenerate multivariate Gaussian density recovers the marginal Gaussian density of the first
block `x₁` with mean `(EuclideanSpace.sumEquivProd μ).1` and covariance
`S.submatrix Sum.inl Sum.inl`. -/
theorem integral_multivariateGaussianPDFReal_sumEquivProd_snd
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef)
    (x₁ : EuclideanSpace ℝ ι) :
    ∫ x₂ : EuclideanSpace ℝ κ,
        multivariateGaussianPDFReal μ S (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) =
      multivariateGaussianPDFReal
        (EuclideanSpace.sumEquivProd μ).1 (S.submatrix Sum.inl Sum.inl) x₁ := by
  simp_rw [multivariateGaussianPDFReal_sumEquivProd_symm_eq_mul μ hS x₁]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal _ (posDef_schur_complement₁₁ hS), mul_one]

/-- **Pointwise Bayes' rule for the whitened Gaussian linear inverse model**:
for `hC : C.PosDef`, the Bayes density ratio `(π_X(x) * π_{B|X}(b | x)) / π_B(b)` equals the
posterior Gaussian density `N(x | bayesianPostMean A C b, bayesianPostCov A C)` at every
`(x, b)`. -/
theorem bayesian_posterior_pdfReal_eq
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {C : Matrix n n ℝ} (hC : C.PosDef)
    (x : EuclideanSpace ℝ n) (b : EuclideanSpace ℝ m) :
    (multivariateGaussianPDFReal 0 C x * multivariateGaussianPDFReal (A.toEuclideanLin x) 1 b) /
      multivariateGaussianPDFReal 0 (bayesianObsCov A C) b =
    multivariateGaussianPDFReal (bayesianPostMean A C b) (bayesianPostCov A C) x := by
  have hM_pos : (bayesianObsCov A C).PosDef := posDef_bayesianObsCov A hC.posSemidef
  have hD_pos : (bayesianPostCov A C).PosDef := posDef_bayesianPostCov A hC
  rw [div_eq_iff (multivariateGaussianPDFReal_pos hM_pos.det_pos 0 b).ne',
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hdet : (bayesianPostCov A C).det ^ (-(1 : ℝ) / 2) *
      (bayesianObsCov A C).det ^ (-(1 : ℝ) / 2) = C.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hD_pos.det_pos.le hM_pos.det_pos.le,
      det_bayesianPostCov_mul_det_bayesianObsCov A hC]
  have hexp :
      exp (-⟪x, C⁻¹.toEuclideanLin x⟫ / 2) * exp (-‖b - A.toEuclideanLin x‖ ^ 2 / 2) =
        exp (-⟪x - bayesianPostMean A C b,
            (bayesianPostCov A C)⁻¹.toEuclideanLin (x - bayesianPostMean A C b)⟫ / 2) *
          exp (-⟪b, (bayesianObsCov A C)⁻¹.toEuclideanLin b⟫ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hsq := bayesian_logPosterior_completion_of_square A hC x b
    congr 1; linarith
  calc _ = (2 * π) ^ (-(Fintype.card n : ℝ) / 2) * (2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
          C.det ^ (-(1 : ℝ) / 2) *
          (exp (-⟪x, C⁻¹.toEuclideanLin x⟫ / 2) * exp (-‖b - A.toEuclideanLin x‖ ^ 2 / 2)) := by
        ring
    _ = (2 * π) ^ (-(Fintype.card n : ℝ) / 2) * (2 * π) ^ (-(Fintype.card m : ℝ) / 2) *
          ((bayesianPostCov A C).det ^ (-(1 : ℝ) / 2) *
            (bayesianObsCov A C).det ^ (-(1 : ℝ) / 2)) *
          (exp (-⟪x - bayesianPostMean A C b,
              (bayesianPostCov A C)⁻¹.toEuclideanLin (x - bayesianPostMean A C b)⟫ / 2) *
            exp (-⟪b, (bayesianObsCov A C)⁻¹.toEuclideanLin b⟫ / 2)) := by rw [hdet, hexp]
    _ = _ := by ring

/-- **Full partitioned Bayes posterior density identity**:
for `A = [A₁, A₂]` and `hC : C.PosDef`, the Bayes density ratio at `((x₁, x₂), b)` equals the
full joint posterior Gaussian density `N((x₁, x₂) | μ, D)`. -/
theorem spotlight_full_posterior_pdfReal_eq
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef)
    (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) (b : EuclideanSpace ℝ m) :
    (multivariateGaussianPDFReal 0 C (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
        multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
      multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b =
    multivariateGaussianPDFReal (bayesianPostMean (Matrix.fromCols A₁ A₂) C b)
      (bayesianPostCov (Matrix.fromCols A₁ A₂) C)
      (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) := by
  have h := bayesian_posterior_pdfReal_eq (Matrix.fromCols A₁ A₂) hC
    (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) b
  rwa [fromCols_toEuclideanLin_sumEquivProd_symm] at h

/-- **Conditioning approach pointwise density formula**:
the ratio `π_{X₁, B}(x₁, b) / π_B(b)` obtained from the joint Gaussian density of `Z = (X₁, B)`
equals `N(x₁ | spotlightMarginalMean A₁ A₂ C b, spotlightMarginalCov A₁ A₂ C)`. -/
theorem spotlight_conditioning_pdfReal_eq
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef)
    (x₁ : EuclideanSpace ℝ n₁) (b : EuclideanSpace ℝ m) :
    multivariateGaussianPDFReal 0 (bayesianMarginalJointCov A₁ A₂ C)
        (EuclideanSpace.sumEquivProd.symm (x₁, b)) /
      multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b =
    multivariateGaussianPDFReal
      (spotlightMarginalMean A₁ A₂ C b) (spotlightMarginalCov A₁ A₂ C) x₁ := by
  classical
  let S := bayesianMarginalJointCov A₁ A₂ C
  let S_swap : Matrix (m ⊕ n₁) (m ⊕ n₁) ℝ :=
    S.submatrix (Equiv.sumComm m n₁) (Equiv.sumComm m n₁)
  have hS_swap_pos : S_swap.PosDef :=
    (posDef_bayesianMarginalJointCov A₁ A₂ hC).submatrix (Equiv.sumComm m n₁).injective
  have hden_ne : multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b ≠ 0 :=
    (multivariateGaussianPDFReal_pos
      (posDef_bayesianObsCov (Matrix.fromCols A₁ A₂) hC.posSemidef).det_pos 0 b).ne'
  have hpdf_swap :
      multivariateGaussianPDFReal 0 S (EuclideanSpace.sumEquivProd.symm (x₁, b)) =
        multivariateGaussianPDFReal 0 S_swap (EuclideanSpace.sumEquivProd.symm (b, x₁)) := by
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only; simp only [sub_zero]
    have hcard : Fintype.card (n₁ ⊕ m) = Fintype.card (m ⊕ n₁) := by
      rw [Fintype.card_sum, Fintype.card_sum, add_comm]
    have hdet : S_swap.det = S.det := Matrix.det_submatrix_equiv_self (Equiv.sumComm m n₁) S
    have hquad :
        ⟪EuclideanSpace.sumEquivProd.symm (x₁, b),
            S⁻¹.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (x₁, b))⟫ =
          ⟪EuclideanSpace.sumEquivProd.symm (b, x₁),
            S_swap⁻¹.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (b, x₁))⟫ := by
      rw [Matrix.inv_submatrix_equiv S (Equiv.sumComm m n₁) (Equiv.sumComm m n₁)]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.submatrix_apply,
        Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
      have h1 : ∀ i : n₁, (EuclideanSpace.sumEquivProd.symm (x₁, b)).ofLp (Sum.inl i) = x₁ i :=
        fun _ ↦ rfl
      have h2 : ∀ j : m, (EuclideanSpace.sumEquivProd.symm (x₁, b)).ofLp (Sum.inr j) = b j :=
        fun _ ↦ rfl
      have h3 : ∀ j : m, (EuclideanSpace.sumEquivProd.symm (b, x₁)).ofLp (Sum.inl j) = b j :=
        fun _ ↦ rfl
      have h4 : ∀ i : n₁, (EuclideanSpace.sumEquivProd.symm (b, x₁)).ofLp (Sum.inr i) = x₁ i :=
        fun _ ↦ rfl
      simp only [h1, h2, h3, h4]
      rw [add_comm]
      congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring)
    rw [hcard, hdet, hquad]
  have hfac := multivariateGaussianPDFReal_sumEquivProd_symm_eq_mul 0 hS_swap_pos b x₁
  dsimp only at hfac
  have h11 : S_swap.submatrix Sum.inl Sum.inl = bayesianObsCov (Matrix.fromCols A₁ A₂) C := rfl
  have h21 : S_swap.submatrix Sum.inr Sum.inl =
      C.submatrix Sum.inl Sum.inl * A₁ᵀ + C.submatrix Sum.inl Sum.inr * A₂ᵀ := rfl
  have h12 : S_swap.submatrix Sum.inl Sum.inr =
      A₁ * C.submatrix Sum.inl Sum.inl + A₂ * C.submatrix Sum.inr Sum.inl := rfl
  have h22 : S_swap.submatrix Sum.inr Sum.inr = C.submatrix Sum.inl Sum.inl := rfl
  have hmean :
      (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (m ⊕ n₁))).2 +
        (S_swap.submatrix Sum.inr Sum.inl * (S_swap.submatrix Sum.inl Sum.inl)⁻¹).toEuclideanLin
          (b - (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (m ⊕ n₁))).1) =
        spotlightMarginalMean A₁ A₂ C b := by rw [h11, h21]; simp [spotlightMarginalMean_def]
  have hcov :
      S_swap.submatrix Sum.inr Sum.inr -
        S_swap.submatrix Sum.inr Sum.inl * (S_swap.submatrix Sum.inl Sum.inl)⁻¹ *
          S_swap.submatrix Sum.inl Sum.inr = spotlightMarginalCov A₁ A₂ C := by
    rw [h11, h12, h21, h22, spotlightMarginalCov_def]
  rw [hpdf_swap, hfac, hmean, hcov, h11,
    show (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (m ⊕ n₁))).1 = 0 from rfl,
    mul_div_cancel_left₀ _ hden_ne]

/-- For each fixed `(x₁, b)`, the full Bayes posterior density ratio is integrable in the nuisance
variable `x₂ : EuclideanSpace ℝ n₂`. -/
theorem integrable_spotlight_bayesRatio_snd
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef)
    (x₁ : EuclideanSpace ℝ n₁) (b : EuclideanSpace ℝ m) :
    Integrable (fun x₂ : EuclideanSpace ℝ n₂ ↦
      (multivariateGaussianPDFReal 0 C (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b) volume := by
  simp_rw [spotlight_full_posterior_pdfReal_eq A₁ A₂ hC x₁ _ b]
  exact integrable_multivariateGaussianPDFReal_sumEquivProd_snd _
    (posDef_bayesianPostCov (Matrix.fromCols A₁ A₂) hC) x₁

/-- **Equivalence of lumping/conditioning and marginalization**:
for a positive-definite prior covariance `C` and partitioned forward operator `A = [A₁, A₂]`,
the pointwise conditional density of `X₁ | B = b` obtained by lumping/conditioning `Z = (X₁, B)`
equals the Lebesgue integral over `x₂` of the full Bayes posterior density
`π_{X₁,X₂ | B}(x₁, x₂ | b)`, and both coincide with `N(x₁ | μ₁, D₁)` with
`μ₁ = spotlightMarginalMean A₁ A₂ C b` and `D₁ = spotlightMarginalCov A₁ A₂ C`. -/
theorem spotlight_conditioning_eq_marginalization
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} (hC : C.PosDef)
    (x₁ : EuclideanSpace ℝ n₁) (b : EuclideanSpace ℝ m) :
    multivariateGaussianPDFReal 0 (bayesianMarginalJointCov A₁ A₂ C)
        (EuclideanSpace.sumEquivProd.symm (x₁, b)) /
      multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b =
    ∫ x₂ : EuclideanSpace ℝ n₂,
      (multivariateGaussianPDFReal 0 C (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b ∧
    ∫ x₂ : EuclideanSpace ℝ n₂,
      (multivariateGaussianPDFReal 0 C (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b =
    multivariateGaussianPDFReal
      (spotlightMarginalMean A₁ A₂ C b) (spotlightMarginalCov A₁ A₂ C) x₁ := by
  have hcond := spotlight_conditioning_pdfReal_eq A₁ A₂ hC x₁ b
  have hmarg :
      ∫ x₂ : EuclideanSpace ℝ n₂,
        (multivariateGaussianPDFReal 0 C (EuclideanSpace.sumEquivProd.symm (x₁, x₂)) *
            multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
          multivariateGaussianPDFReal 0 (bayesianObsCov (Matrix.fromCols A₁ A₂) C) b =
      multivariateGaussianPDFReal
        (spotlightMarginalMean A₁ A₂ C b) (spotlightMarginalCov A₁ A₂ C) x₁ := by
    simp_rw [spotlight_full_posterior_pdfReal_eq A₁ A₂ hC x₁ _ b]
    rw [integral_multivariateGaussianPDFReal_sumEquivProd_snd _
      (posDef_bayesianPostCov (Matrix.fromCols A₁ A₂) hC) x₁,
      fst_sumEquivProd_bayesianPostMean_fromCols, submatrix_bayesianPostCov_fromCols_inl]
  exact ⟨hcond.trans hmarg.symm, hmarg⟩

end DensityMarginalization

/-! ### 2. Canonical Realization and Concrete Witnesses -/

section Witnesses

/-- **Canonical stochastic realization (non-vacuity witness)**:
for any finite index types `m, n₁, n₂` and any prior covariance `C` (in particular, any
positive-semidefinite covariance matrix), there exists a probability measure `P` on the product
space `Ω = EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m` and independent random vectors
`X ~ N(0, C)` and `E ~ N(0, I)` satisfying the stochastic hypotheses of the Bayesian linear
model. -/
theorem exists_bayesianSpotlight_realization
    {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m] [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (C : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ) :
    ∃ (P : Measure (EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m))
      (X : EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m → EuclideanSpace ℝ (n₁ ⊕ n₂))
      (E : EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m → EuclideanSpace ℝ m),
      IsProbabilityMeasure P ∧ HasLaw X (multivariateGaussian 0 C) P ∧
      HasLaw E (multivariateGaussian 0 1) P ∧ IndepFun X E P := by
  let P : Measure (EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m) :=
    (multivariateGaussian 0 C).prod (multivariateGaussian 0 (1 : Matrix m m ℝ))
  have hP : IsProbabilityMeasure P := inferInstance
  have hX : HasLaw Prod.fst (multivariateGaussian 0 C) P := ⟨by fun_prop, by simp [P]⟩
  have hE : HasLaw Prod.snd (multivariateGaussian 0 (1 : Matrix m m ℝ)) P :=
    ⟨by fun_prop, by simp [P]⟩
  have hXE : IndepFun (Prod.fst : EuclideanSpace ℝ (n₁ ⊕ n₂) × EuclideanSpace ℝ m → _)
      Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX hE).mpr ⟨by fun_prop, by simp [P]⟩
  exact ⟨P, Prod.fst, Prod.snd, hP, hX, hE, hXE⟩

/-- **Nontrivial correlated `Fin 1 ⊕ Fin 1` witness**:
exhibits `A₁ = [1]`, `A₂ = [1]`, and a correlated positive-definite prior covariance
`C = [[2, 1], [1, 2]]` (`C₁₂ = 1 ≠ 0`) with explicit observation covariance
`bayesianObsCov = [7]`, marginal posterior mean `μ₁(b) = (3 / 7) b`, and marginal posterior
covariance `D₁ = [5 / 7]`. -/
theorem spotlightMarginal_correlated_fin_witness :
    ∃ (A₁ : Matrix (Fin 1) (Fin 1) ℝ) (A₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
      C.PosDef ∧ C.submatrix Sum.inl Sum.inr ≠ 0 ∧
      bayesianObsCov (Matrix.fromCols A₁ A₂) C = Matrix.of (fun _ _ ↦ (7 : ℝ)) ∧
      spotlightMarginalCov A₁ A₂ C = Matrix.of (fun _ _ ↦ (5 / 7 : ℝ)) ∧
      ∀ b : EuclideanSpace ℝ (Fin 1),
        spotlightMarginalMean A₁ A₂ C b 0 = (3 / 7 : ℝ) * b 0 := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := 1; let A₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ (2 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ))
      (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (2 : ℝ))
  have hC : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_fromBlocks_iff]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i; fin_cases j; simp)
    · have hmul : C *ᵥ x = Sum.elim (fun _ ↦ 2 * x (Sum.inl 0) + x (Sum.inr 0))
          (fun _ ↦ x (Sum.inl 0) + 2 * x (Sum.inr 0)) := by
        ext (i | i) <;> fin_cases i <;> simp [C, Matrix.mulVec, dotProduct]
      have hdot : star x ⬝ᵥ C *ᵥ x =
          (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 + x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
        rw [hmul, star_trivial, dotProduct, Fintype.sum_sum_type]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Sum.elim_inl,
          Sum.elim_inr]; ring
      rw [hdot]
      have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
        by_contra h; push Not at h
        exact hx (by ext (i | i) <;> fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h1 | h2 <;> positivity
  have hC12 : C.submatrix Sum.inl Sum.inr ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun h0 0) 0; simp [C] at h1
  have hobs : bayesianObsCov (Matrix.fromCols A₁ A₂) C = Matrix.of (fun _ _ ↦ (7 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [bayesianObsCov_def, A₁, A₂, C, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
  have hobs_inv : (bayesianObsCov (Matrix.fromCols A₁ A₂) C)⁻¹ =
      Matrix.of (fun _ _ ↦ (1 / 7 : ℝ)) := by
    rw [hobs]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hcov : spotlightMarginalCov A₁ A₂ C = Matrix.of (fun _ _ ↦ (5 / 7 : ℝ)) := by
    rw [spotlightMarginalCov_def, hobs_inv]
    ext i j; fin_cases i; fin_cases j; simp [A₁, A₂, C, Matrix.mul_apply]; norm_num
  have hmean : ∀ b : EuclideanSpace ℝ (Fin 1),
      spotlightMarginalMean A₁ A₂ C b 0 = (3 / 7 : ℝ) * b 0 := fun b ↦ by
    rw [spotlightMarginalMean_def, hobs_inv]
    simp [A₁, A₂, C, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]; ring
  exact ⟨A₁, A₂, C, hC, hC12, hobs, hcov, hmean⟩

/-- **Negative/sharpness witness**: when the prior covariance `C = 0` fails to be positive
definite, the ROI posterior covariance `spotlightMarginalCov A₁ A₂ 0 = 0` is not positive
definite on a nonempty index type `Fin 1`. -/
theorem not_posDef_spotlightMarginalCov_zero_witness :
    ¬ (spotlightMarginalCov (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0).PosDef := by
  rw [spotlightMarginalCov_zero_cov]
  intro h; have h0 : 0 < (0 : Matrix (Fin 1) (Fin 1) ℝ).det := h.det_pos; simp at h0

end Witnesses

end Papers.arxiv_2509_15512
