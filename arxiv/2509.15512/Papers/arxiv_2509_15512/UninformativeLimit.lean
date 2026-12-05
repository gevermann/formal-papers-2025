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

public import Papers.arxiv_2509_15512.ForwardSpotlight
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Uninformative Prior Limit: Likelihood Factorization, Precision, and Nuisance Integral

Core infrastructure for Section 3.2 (likelihood factorization, nuisance precision resolvent,
and full-rank Gaussian marginal integral) of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`, lines 404–496).

The rank-deficient singular-value analysis, whitened SPD and normalized Bayesian posterior limit
theorems, concrete witnesses, and source-errata counterexamples live in companion modules under
`Papers.«arxiv-2509.15512»`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Likelihood factorization**:
  `likelihood_factorization`, `likelihood_factorization_of_mulVec_injective`.
- **Nuisance precision, resolvent identity, and completion of the square**:
  `nuisancePrecision`, `nuisancePrecision_def`, `nuisancePrecision_zero`,
  `nuisancePrecision_neg`, `nuisancePrecision_zero_matrix`, `isHermitian_nuisancePrecision`,
  `posSemidef_nuisancePrecision`, `posDef_nuisancePrecision`,
  `posDef_transpose_mul_self_of_mulVec_injective`,
  `posDef_nuisancePrecision_of_mulVec_injective`, `inv_nuisancePrecision_eq_sub`,
  `mul_inv_transpose_mul_self_toEuclideanLin_eq_self`,
  `nuisance_quadratic_completion_of_square_general`, `nuisance_quadratic_completion_of_square`.
- **Nuisance marginal integral and full-rank limit**:
  `nuisanceMarginalIntegral`, `nuisanceMarginalIntegral_def`, `nuisanceMarginalIntegral_neg`,
  `nuisanceMarginalIntegral_nonneg`, `nuisanceMarginalIntegral_eq_general`,
  `nuisanceMarginalIntegral_eq`, `tendsto_nuisanceMarginalIntegral`.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Lines 416–419 (`\label{likelihood factor}`): `likelihood_factorization`,
    `likelihood_factorization_of_mulVec_injective`.
  - Lines 452–495 (Theorem 3.2 proof): `nuisancePrecision`, `inv_nuisancePrecision_eq_sub`,
    `mul_inv_transpose_mul_self_toEuclideanLin_eq_self`,
    `nuisance_quadratic_completion_of_square`, `nuisanceMarginalIntegral`,
    `nuisanceMarginalIntegral_eq`, `tendsto_nuisanceMarginalIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real Filter Topology TauCeti.Probability
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

section PrivateHelpers

private lemma inner_transpose_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ)
    (v : EuclideanSpace ℝ ι) : ⟪M.toEuclideanLin u, v⟫ = ⟪u, Mᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_symm_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  have hMT : Mᵀ = M := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.eq]
  calc ⟪u, M.toEuclideanLin v⟫ = ⟪M.toEuclideanLin v, u⟫ := real_inner_comm _ _
    _ = ⟪v, Mᵀ.toEuclideanLin u⟫ := inner_transpose_toEuclideanLin M v u
    _ = ⟪v, M.toEuclideanLin u⟫ := by rw [hMT]

private lemma multivariateGaussianPDFReal_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ 1 x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-(‖x - μ‖ ^ 2) / 2) := by
  rw [multivariateGaussianPDFReal_def]
  simp only [Matrix.det_one, one_rpow, mul_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

private lemma multivariateGaussianPDFReal_inv_sq_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * α ^ Fintype.card ι *
        exp (-(α ^ 2 * ‖x‖ ^ 2) / 2) := by
  have hdet : (((α ^ 2)⁻¹ • (1 : Matrix ι ι ℝ)).det) ^ (-(1 : ℝ) / 2) = α ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, inv_pow, ← pow_mul,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast α (2 * Fintype.card ι),
      ← Real.rpow_mul hα.le]
    have hexp : ((2 * Fintype.card ι : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(Fintype.card ι : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hα.le, inv_inv, Real.rpow_natCast]
  have hinv : ((α ^ 2)⁻¹ • (1 : Matrix ι ι ℝ))⁻¹ = (α ^ 2) • 1 := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hα.ne'), one_smul]
  rw [multivariateGaussianPDFReal_def]; dsimp only
  rw [hdet, hinv, sub_zero, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]

private lemma lintegral_gaussianPDF_private {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ x, multivariateGaussianPDF μ S x = 1 := by
  have h := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (multivariateGaussianPDF μ S) MeasurableSet.univ
  rw [Measure.restrict_univ, ← multivariateGaussian_eq_withDensity hS μ, measure_univ] at h
  exact h.symm

private lemma integral_exp_neg_quad_div_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∫ x, exp (-⟪x - μ, H.toEuclideanLin (x - μ)⟫ / 2) =
      (2 * π) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 : ℝ) / 2) := by
  have hinv_inv : (H⁻¹)⁻¹ = H :=
    Matrix.nonsing_inv_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hdet_inv : (H⁻¹).det = H.det⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hpdf : ∀ x, multivariateGaussianPDFReal μ H⁻¹ x =
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (H⁻¹).det ^ (-(1 : ℝ) / 2)) *
        exp (-⟪x - μ, H.toEuclideanLin (x - μ)⟫ / 2) := fun x ↦ by
    rw [multivariateGaussianPDFReal_def, hinv_inv]
  have hint : ∫ x, multivariateGaussianPDFReal μ H⁻¹ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (multivariateGaussianPDFReal_nonneg μ H⁻¹))
      (measurable_multivariateGaussianPDFReal μ H⁻¹).aestronglyMeasurable,
      ← multivariateGaussianPDF_def μ H⁻¹, lintegral_gaussianPDF_private μ hH.inv,
      ENNReal.toReal_one]
  simp_rw [hpdf] at hint
  rw [MeasureTheory.integral_const_mul] at hint
  rw [eq_inv_of_mul_eq_one_right hint, mul_inv, hdet_inv, Real.inv_rpow hH.det_pos.le, inv_inv,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
  congr 2; ring

private lemma clutterResidual_mem_range {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) :
    (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁ ∈
      LinearMap.range A₂.toEuclideanLin := by
  have hb : (clutterProj A₂).toEuclideanLin b ∈ LinearMap.range A₂.toEuclideanLin := by
    rw [toEuclideanLin_clutterProj]; exact Submodule.starProjection_apply_mem _ _
  have hx : (clutterProj A₂ * A₁).toEuclideanLin x₁ ∈ LinearMap.range A₂.toEuclideanLin := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, toEuclideanLin_clutterProj]
    exact Submodule.starProjection_apply_mem _ _
  exact Submodule.sub_mem _ hb hx

end PrivateHelpers

section LikelihoodFactorization

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- **Likelihood factorization** into projected spotlight and clutter Gaussian factors
(`r = A₂.rank`). -/
theorem likelihood_factorization (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b =
      ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
        exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) *
      ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
        exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
          (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) := by
  rw [multivariateGaussianPDFReal_one_eq, sub_add_eq_sub_sub,
    norm_sub_toEuclideanLin_sq_eq A₁ A₂ b x₁ x₂]
  have hpi : (2 * π) ^ (-(Fintype.card m : ℝ) / 2) =
      (2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
        (2 * π) ^ (-(A₂.rank : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]; congr 1; ring
  have hexp :
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2 +
          ‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
            (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2) =
        exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2) *
        exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
          (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hpi, hexp]; ring

/-- Full-column-rank specialization of `likelihood_factorization` when `A₂.mulVec` is
injective. -/
theorem likelihood_factorization_of_mulVec_injective (A₁ : Matrix m n₁ ℝ) {A₂ : Matrix m n₂ ℝ}
    (hA₂ : Function.Injective A₂.mulVec)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (x₂ : EuclideanSpace ℝ n₂) :
    multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b =
      ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
        exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) *
      ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
        exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
          (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) := by
  simpa only [(Matrix.rank_eq_card_iff_mulVec_injective A₂).mpr hA₂] using
    likelihood_factorization A₁ A₂ b x₁ x₂

end LikelihoodFactorization

section NuisancePrecision

variable {m n₂ : Type*}

/-- The regularized normal-equation (nuisance precision) matrix `H_α = A₂ᵀ * A₂ + α² • 1`. -/
noncomputable def nuisancePrecision [Fintype m] [DecidableEq n₂]
    (A₂ : Matrix m n₂ ℝ) (α : ℝ) : Matrix n₂ n₂ ℝ :=
  A₂ᵀ * A₂ + (α ^ 2) • 1

/-- Definitional formula for `Papers.«arxiv-2509.15512».nuisancePrecision`. -/
theorem nuisancePrecision_def [Fintype m] [DecidableEq n₂]
    (A₂ : Matrix m n₂ ℝ) (α : ℝ) :
    nuisancePrecision A₂ α = A₂ᵀ * A₂ + (α ^ 2) • 1 := rfl

@[simp, grind =]
theorem nuisancePrecision_zero [Fintype m] [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) :
    nuisancePrecision A₂ 0 = A₂ᵀ * A₂ := by simp [nuisancePrecision_def]

@[simp, grind =]
theorem nuisancePrecision_neg [Fintype m] [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) (α : ℝ) :
    nuisancePrecision A₂ (-α) = nuisancePrecision A₂ α := by simp [nuisancePrecision_def]

@[simp, grind =]
theorem nuisancePrecision_zero_matrix [Fintype m] [DecidableEq n₂] (α : ℝ) :
    nuisancePrecision (0 : Matrix m n₂ ℝ) α = (α ^ 2) • 1 := by simp [nuisancePrecision_def]

/-- `nuisancePrecision A₂ α` is symmetric (Hermitian over `ℝ`). -/
theorem isHermitian_nuisancePrecision [Fintype m] [DecidableEq n₂]
    (A₂ : Matrix m n₂ ℝ) (α : ℝ) : (nuisancePrecision A₂ α).IsHermitian := by
  rw [nuisancePrecision_def]
  have h1 : (A₂ᵀ * A₂).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self A₂
  have h2 : ((α ^ 2) • (1 : Matrix n₂ n₂ ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  exact h1.add h2

/-- `nuisancePrecision A₂ α` is positive semidefinite for all `α : ℝ`. -/
theorem posSemidef_nuisancePrecision [Fintype m] [DecidableEq n₂] [Finite n₂]
    (A₂ : Matrix m n₂ ℝ) (α : ℝ) : (nuisancePrecision A₂ α).PosSemidef := by
  have : Fintype n₂ := Fintype.ofFinite n₂
  rw [nuisancePrecision_def]
  have h1 : (A₂ᵀ * A₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A₂
  exact h1.add (Matrix.PosSemidef.one.smul (sq_nonneg α))

/-- For any nonzero `α : ℝ`, `nuisancePrecision A₂ α` is symmetric positive definite. -/
theorem posDef_nuisancePrecision [Fintype m] [DecidableEq n₂] [Finite n₂]
    (A₂ : Matrix m n₂ ℝ) {α : ℝ} (hα : α ≠ 0) : (nuisancePrecision A₂ α).PosDef := by
  have : Fintype n₂ := Fintype.ofFinite n₂
  rw [nuisancePrecision_def, add_comm]
  have h1 : (A₂ᵀ * A₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A₂
  exact (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hα)).add_posSemidef h1

/-- If `A₂.mulVec` is injective, the Gram matrix `A₂ᵀ * A₂` is symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_mulVec_injective [Fintype m] [Fintype n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec) : (A₂ᵀ * A₂).PosDef := by
  classical
  have hpsd : (A₂ᵀ * A₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A₂
  have hunit : IsUnit (A₂ᵀ * A₂) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A₂).mpr hA₂
  exact hpsd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- If `A₂.mulVec` is injective, `nuisancePrecision A₂ α` is positive definite for all `α : ℝ`. -/
theorem posDef_nuisancePrecision_of_mulVec_injective [Fintype m] [Fintype n₂] [DecidableEq n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec) (α : ℝ) :
    (nuisancePrecision A₂ α).PosDef := by
  rw [nuisancePrecision_def]
  exact (posDef_transpose_mul_self_of_mulVec_injective hA₂).add_posSemidef
    (Matrix.PosSemidef.one.smul (sq_nonneg α))

/-- **Resolvent identity**: when `A₂.mulVec` is injective,
`H_α⁻¹ = H_0⁻¹ - α² • (H_0⁻¹ * H_α⁻¹)` for every `α : ℝ`. -/
theorem inv_nuisancePrecision_eq_sub [Fintype m] [Fintype n₂] [DecidableEq n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec) (α : ℝ) :
    (nuisancePrecision A₂ α)⁻¹ =
      (A₂ᵀ * A₂)⁻¹ - (α ^ 2) • ((A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹) := by
  set H₀ := A₂ᵀ * A₂
  set Hα := nuisancePrecision A₂ α
  have hH₀_det : IsUnit H₀.det :=
    (Matrix.isUnit_iff_isUnit_det H₀).mp
      (posDef_transpose_mul_self_of_mulVec_injective hA₂).isUnit
  have hHα_det : IsUnit Hα.det :=
    (Matrix.isUnit_iff_isUnit_det Hα).mp
      (posDef_nuisancePrecision_of_mulVec_injective hA₂ α).isUnit
  have hmul : H₀⁻¹ * Hα * Hα⁻¹ = Hα⁻¹ + (α ^ 2) • (H₀⁻¹ * Hα⁻¹) := by
    calc H₀⁻¹ * Hα * Hα⁻¹
        = (H₀⁻¹ * H₀ + (α ^ 2) • (H₀⁻¹ * 1)) * Hα⁻¹ := by
          rw [show Hα = H₀ + (α ^ 2) • 1 from rfl, Matrix.mul_add, Matrix.mul_smul]
      _ = (1 + (α ^ 2) • H₀⁻¹) * Hα⁻¹ := by
          rw [Matrix.nonsing_inv_mul H₀ hH₀_det, Matrix.mul_one]
      _ = Hα⁻¹ + (α ^ 2) • (H₀⁻¹ * Hα⁻¹) := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hlhs : H₀⁻¹ * Hα * Hα⁻¹ = H₀⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Hα hHα_det, Matrix.mul_one]
  rw [hlhs] at hmul
  exact eq_sub_of_add_eq hmul.symm

/-- **Range projection identity**: when `A₂.mulVec` is injective, `A₂ * (A₂ᵀ * A₂)⁻¹ * A₂ᵀ`
acts as the identity on `LinearMap.range A₂.toEuclideanLin`. -/
theorem mul_inv_transpose_mul_self_toEuclideanLin_eq_self
    [Fintype m] [DecidableEq m] [Fintype n₂] [DecidableEq n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    {y : EuclideanSpace ℝ m} (hy : y ∈ LinearMap.range A₂.toEuclideanLin) :
    (A₂ * (A₂ᵀ * A₂)⁻¹ * A₂ᵀ).toEuclideanLin y = y := by
  have hproj : clutterProj A₂ = A₂ * (A₂ᵀ * A₂)⁻¹ * A₂ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      clutterProj_eq_of_mulVec_injective hA₂
  rw [← hproj, toEuclideanLin_clutterProj]
  exact Submodule.starProjection_eq_self_iff.mpr hy

private lemma mul_inv_nuisancePrecision_mul_transpose_sub {m n₂ : Type*}
    [Fintype m] [Fintype n₂] [DecidableEq n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec) (α : ℝ) :
    A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ =
      A₂ * (A₂ᵀ * A₂)⁻¹ * A₂ᵀ -
        (α ^ 2) • (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ) := by
  conv_lhs =>
    rw [inv_nuisancePrecision_eq_sub hA₂ α, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- **General quadratic completion of the square** whenever `(nuisancePrecision A₂ α).PosDef`. -/
theorem nuisance_quadratic_completion_of_square_general
    [Fintype m] [DecidableEq m] [Fintype n₂] [DecidableEq n₂]
    (A₂ : Matrix m n₂ ℝ) {α : ℝ} (hHα : (nuisancePrecision A₂ α).PosDef)
    (y : EuclideanSpace ℝ m) (x₂ : EuclideanSpace ℝ n₂) :
    ‖y - A₂.toEuclideanLin x₂‖ ^ 2 + α ^ 2 * ‖x₂‖ ^ 2 =
      ⟪x₂ - ((nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y,
        (nuisancePrecision A₂ α).toEuclideanLin
          (x₂ - ((nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y)⟫ +
      (‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) := by
  set Hα := nuisancePrecision A₂ α
  set μ := (Hα⁻¹ * A₂ᵀ).toEuclideanLin y
  have hHα_det : IsUnit Hα.det := (Matrix.isUnit_iff_isUnit_det Hα).mp hHα.isUnit
  have hHα_μ : Hα.toEuclideanLin μ = A₂ᵀ.toEuclideanLin y := by
    have hmul : Hα * (Hα⁻¹ * A₂ᵀ) = A₂ᵀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Hα hHα_det, Matrix.one_mul]
    rw [show μ = (Hα⁻¹ * A₂ᵀ).toEuclideanLin y from rfl,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul]
  have hquad_x : ⟪x₂, Hα.toEuclideanLin x₂⟫ = ‖A₂.toEuclideanLin x₂‖ ^ 2 + α ^ 2 * ‖x₂‖ ^ 2 := by
    rw [show Hα = A₂ᵀ * A₂ + (α ^ 2) • 1 from rfl, map_add, LinearMap.add_apply, inner_add_right,
      map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq]
    congr 1
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← inner_transpose_toEuclideanLin A₂ x₂ _,
      real_inner_self_eq_norm_sq]
  have hsq : ⟪x₂ - μ, Hα.toEuclideanLin (x₂ - μ)⟫ =
      ⟪x₂, Hα.toEuclideanLin x₂⟫ - 2 * ⟪x₂, A₂ᵀ.toEuclideanLin y⟫ +
        ⟪μ, A₂ᵀ.toEuclideanLin y⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_symm_toEuclideanLin hHα.isHermitian μ x₂, hHα_μ]
    ring
  have hμy : ⟪μ, A₂ᵀ.toEuclideanLin y⟫ = ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫ := by
    calc ⟪μ, A₂ᵀ.toEuclideanLin y⟫
        = ⟪A₂ᵀ.toEuclideanLin y, (Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫ := real_inner_comm _ _
      _ = ⟪y, (A₂ᵀ)ᵀ.toEuclideanLin ((Hα⁻¹ * A₂ᵀ).toEuclideanLin y)⟫ :=
          inner_transpose_toEuclideanLin A₂ᵀ y _
      _ = ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫ := by
          rw [Matrix.transpose_transpose, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_assoc]
  have hnorm : ‖y - A₂.toEuclideanLin x₂‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * ⟪x₂, A₂ᵀ.toEuclideanLin y⟫ + ‖A₂.toEuclideanLin x₂‖ ^ 2 := by
    rw [norm_sub_sq_real, ← inner_transpose_toEuclideanLin A₂ x₂ y,
      real_inner_comm (A₂.toEuclideanLin x₂) y]
  linarith

/-- **Full-rank completion of the square** for `y ∈ LinearMap.range A₂.toEuclideanLin`. -/
theorem nuisance_quadratic_completion_of_square
    [Fintype m] [DecidableEq m] [Fintype n₂] [DecidableEq n₂]
    {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    (α : ℝ) {y : EuclideanSpace ℝ m} (hy : y ∈ LinearMap.range A₂.toEuclideanLin)
    (x₂ : EuclideanSpace ℝ n₂) :
    ‖y - A₂.toEuclideanLin x₂‖ ^ 2 + α ^ 2 * ‖x₂‖ ^ 2 =
      ⟪x₂ - ((nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y,
        (nuisancePrecision A₂ α).toEuclideanLin
          (x₂ - ((nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y)⟫ +
      α ^ 2 * ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫ := by
  rw [nuisance_quadratic_completion_of_square_general A₂
    (posDef_nuisancePrecision_of_mulVec_injective hA₂ α) y x₂]
  congr 1
  rw [mul_inv_nuisancePrecision_mul_transpose_sub hA₂ α, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, mul_inv_transpose_mul_self_toEuclideanLin_eq_self hA₂ hy,
    inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_sub_cancel]

end NuisancePrecision

section NuisanceMarginalIntegral

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

/-- The clutter marginalization integral `I_α` over `x₂`. -/
noncomputable def nuisanceMarginalIntegral
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (α : ℝ) : ℝ :=
  ∫ x₂, multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
    exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
      (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)

/-- Definitional formula for `Papers.«arxiv-2509.15512».nuisanceMarginalIntegral`. -/
theorem nuisanceMarginalIntegral_def
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (α : ℝ) :
    nuisanceMarginalIntegral A₁ A₂ b x₁ α =
      ∫ x₂, multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
        exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
          (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2) := rfl

@[simp, grind =]
theorem nuisanceMarginalIntegral_neg
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (α : ℝ) :
    nuisanceMarginalIntegral A₁ A₂ b x₁ (-α) = nuisanceMarginalIntegral A₁ A₂ b x₁ α := by
  simp [nuisanceMarginalIntegral_def]

/-- `nuisanceMarginalIntegral` is nonnegative for all parameter values. -/
theorem nuisanceMarginalIntegral_nonneg
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) (α : ℝ) :
    0 ≤ nuisanceMarginalIntegral A₁ A₂ b x₁ α :=
  MeasureTheory.integral_nonneg fun x₂ ↦
    mul_nonneg (multivariateGaussianPDFReal_nonneg _ _ x₂) (Real.exp_nonneg _)

/-- **Exact closed form of `nuisanceMarginalIntegral`** for arbitrary `A₂` and `0 < α`. -/
theorem nuisanceMarginalIntegral_eq_general
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) {α : ℝ} (hα : 0 < α) :
    let y := (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁
    nuisanceMarginalIntegral A₁ A₂ b x₁ α =
      α ^ Fintype.card n₂ * (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2) *
        exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2) := by
  intro y
  set Hα := nuisancePrecision A₂ α
  set μ := (Hα⁻¹ * A₂ᵀ).toEuclideanLin y
  have hHα : Hα.PosDef := posDef_nuisancePrecision A₂ hα.ne'
  rw [nuisanceMarginalIntegral_def]
  have hint_eq : ∀ x₂,
      multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          exp (-(‖(clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
            (clutterProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2) =
        ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * α ^ Fintype.card n₂ *
          exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2)) *
        exp (-⟪x₂ - μ, Hα.toEuclideanLin (x₂ - μ)⟫ / 2) := by
    intro x₂
    have hsub : (clutterProj A₂).toEuclideanLin b - A₂.toEuclideanLin x₂ -
        (clutterProj A₂ * A₁).toEuclideanLin x₁ = y - A₂.toEuclideanLin x₂ := by
      dsimp only [y]; abel
    rw [hsub, multivariateGaussianPDFReal_inv_sq_smul_one hα x₂]
    have hcomb : exp (-(α ^ 2 * ‖x₂‖ ^ 2) / 2) * exp (-(‖y - A₂.toEuclideanLin x₂‖ ^ 2) / 2) =
        exp (-(‖y - A₂.toEuclideanLin x₂‖ ^ 2 + α ^ 2 * ‖x₂‖ ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsplit : exp (-(‖y - A₂.toEuclideanLin x₂‖ ^ 2 + α ^ 2 * ‖x₂‖ ^ 2) / 2) =
        exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2) *
          exp (-⟪x₂ - μ, Hα.toEuclideanLin (x₂ - μ)⟫ / 2) := by
      rw [nuisance_quadratic_completion_of_square_general A₂ hHα y x₂, ← Real.exp_add]
      congr 1; ring
    calc (2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * α ^ Fintype.card n₂ *
            exp (-(α ^ 2 * ‖x₂‖ ^ 2) / 2) * exp (-(‖y - A₂.toEuclideanLin x₂‖ ^ 2) / 2)
        = (2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * α ^ Fintype.card n₂ *
            (exp (-(α ^ 2 * ‖x₂‖ ^ 2) / 2) * exp (-(‖y - A₂.toEuclideanLin x₂‖ ^ 2) / 2)) := by
          ring
      _ = _ := by rw [hcomb, hsplit]; ring
  simp_rw [hint_eq]
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_quad_div_two μ hHα]
  have hpi : (2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * (2 * π) ^ ((Fintype.card n₂ : ℝ) / 2) =
      1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]
    have hzero : -(Fintype.card n₂ : ℝ) / 2 + (Fintype.card n₂ : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero]
  calc (2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * α ^ Fintype.card n₂ *
          exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2) *
          ((2 * π) ^ ((Fintype.card n₂ : ℝ) / 2) * Hα.det ^ (-(1 : ℝ) / 2))
      = ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * (2 * π) ^ ((Fintype.card n₂ : ℝ) / 2)) *
          (α ^ Fintype.card n₂ * Hα.det ^ (-(1 : ℝ) / 2) *
            exp (-(‖y‖ ^ 2 - ⟪y, (A₂ * Hα⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2)) := by ring
    _ = _ := by rw [hpi, one_mul]

/-- **Full-rank closed form of `nuisanceMarginalIntegral`** for `0 < α` and
injective `A₂.mulVec`. -/
theorem nuisanceMarginalIntegral_eq
    (A₁ : Matrix m n₁ ℝ) {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) {α : ℝ} (hα : 0 < α) :
    let y := (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁
    nuisanceMarginalIntegral A₁ A₂ b x₁ α =
      α ^ Fintype.card n₂ * (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2) *
        exp (-(α ^ 2 *
          ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2) := by
  intro y
  rw [nuisanceMarginalIntegral_eq_general A₁ A₂ b x₁ hα]
  congr 2
  have hy : y ∈ LinearMap.range A₂.toEuclideanLin := clutterResidual_mem_range A₁ A₂ b x₁
  have hres : (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y =
      y - (α ^ 2) • (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y := by
    rw [mul_inv_nuisancePrecision_mul_transpose_sub hA₂ α]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_inv_transpose_mul_self_toEuclideanLin_eq_self hA₂ hy]
  change -(‖y‖ ^ 2 - ⟪y, (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2 =
    -(α ^ 2 * ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2
  rw [hres, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_sub_cancel]

/-- **Full-rank limit of the rescaled nuisance marginal integral**: when `A₂.mulVec` is injective,
`α⁻¹ ^ card n₂ * nuisanceMarginalIntegral A₁ A₂ b x₁ α → (det (A₂ᵀ * A₂))^{-1/2}` as `α → 0⁺`. -/
theorem tendsto_nuisanceMarginalIntegral
    (A₁ : Matrix m n₁ ℝ) {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁) :
    Tendsto (fun α ↦ α⁻¹ ^ Fintype.card n₂ * nuisanceMarginalIntegral A₁ A₂ b x₁ α)
      (𝓝[>] 0) (𝓝 ((A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2))) := by
  set y := (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin x₁
  have hH₀ : (A₂ᵀ * A₂).PosDef := posDef_transpose_mul_self_of_mulVec_injective hA₂
  have hcontH : Continuous (fun α : ℝ ↦ nuisancePrecision A₂ α) := by
    simp only [nuisancePrecision_def]; fun_prop
  have hcont_det :
      ContinuousAt (fun α : ℝ ↦ (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2)) 0 := by
    refine ContinuousAt.rpow_const (Continuous.matrix_det hcontH).continuousAt (Or.inl ?_)
    rw [nuisancePrecision_zero]; exact hH₀.det_pos.ne'
  have hcont_inv : ContinuousAt (fun α : ℝ ↦ (nuisancePrecision A₂ α)⁻¹) 0 := by
    refine hcontH.continuousAt.matrix_inv ?_
    rw [nuisancePrecision_zero]; exact hH₀.det_pos.ne'
  have hcont_quad : ContinuousAt
      (fun α : ℝ ↦ ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫)
      0 := by
    have hmat : ContinuousAt
        (fun α : ℝ ↦ A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ) 0 := by
      let L : Matrix n₂ n₂ ℝ →ₗ[ℝ] Matrix m m ℝ :=
        { toFun := fun M ↦ A₂ * (A₂ᵀ * A₂)⁻¹ * M * A₂ᵀ
          map_add' := fun M N ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by
            simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
      exact (LinearMap.continuous_of_finiteDimensional L).continuousAt.comp hcont_inv
    have hlin : ContinuousAt
        (fun α : ℝ ↦ (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y)
        0 := by
      have hclm : Continuous (fun M : Matrix m m ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M y) :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m) y).continuous.comp
          Matrix.continuous_toEuclideanCLM
      exact (hclm.continuousAt.comp hmat).congr
        (Filter.Eventually.of_forall fun α ↦ Matrix.toEuclideanCLM_apply _ y)
    exact continuousAt_const.inner hlin
  have hcont_exp : ContinuousAt
      (fun α : ℝ ↦ exp (-(α ^ 2 *
        ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2)) 0 :=
    Real.continuous_exp.continuousAt.comp
      ((((continuous_pow 2).continuousAt.mul hcont_quad).neg).div_const 2)
  have htend : Tendsto
      (fun α : ℝ ↦ (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2) *
        exp (-(α ^ 2 *
          ⟪y, (A₂ * (A₂ᵀ * A₂)⁻¹ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin y⟫) / 2))
      (𝓝[>] 0) (𝓝 ((A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2))) := by
    have hlim := (hcont_det.tendsto.mul hcont_exp.tendsto).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [nuisancePrecision_zero, zero_pow two_ne_zero, zero_mul, neg_zero, zero_div,
      Real.exp_zero, mul_one] using hlim
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [nuisanceMarginalIntegral_eq A₁ hA₂ b x₁ hα, ← mul_assoc, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hα.ne', one_pow, one_mul]

end NuisanceMarginalIntegral

end Papers.arxiv_2509_15512
