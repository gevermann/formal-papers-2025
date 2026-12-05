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

public import Papers.arxiv_2509_15512.UninformativeLimitSVD

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uninformative Prior Limit Theorems

Continuation of `Papers.«arxiv-2509.15512».UninformativeLimit` and
`Papers.«arxiv-2509.15512».UninformativeLimitSVD` formalizing the full-rank, rank-deficient,
general SPD covariance, and normalized Bayesian posterior convergence theorems from
Section 3.2 of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 435–512).

Concrete witnesses and source-errata counterexamples live in
`Papers.«arxiv-2509.15512».UninformativeLimitWitnesses`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- **Uninformative prior limit theorems (unnormalized, general SPD `G`, normalized Bayes)**:
  - `tendsto_unnormalized_marginal_of_mulVec_injective`,
    `tendsto_unnormalized_marginal_rank`,
    `unnormalized_marginal_spd_eq_whitened`,
    `tendsto_unnormalized_marginal_spd_of_mulVec_injective`.
  - `tendsto_normalized_posterior_of_integrable_projected`,
    `tendsto_normalized_posterior`,
    `tendsto_normalized_posterior_spd`.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Lines 435–437 (whitening $X_2 \sim \mathcal{N}(0, \alpha^{-2} G)$):
    `unnormalized_marginal_spd_eq_whitened`,
    `tendsto_unnormalized_marginal_spd_of_mulVec_injective`,
    `tendsto_normalized_posterior_spd`.
  - Lines 439–495 (Theorem 3.2):
    `tendsto_unnormalized_marginal_of_mulVec_injective`,
    `tendsto_normalized_posterior`.
  - Lines 498–511 (rank-deficient remark, $\mathrm{rank}(A_2) = r$):
    `tendsto_unnormalized_marginal_rank`,
    `tendsto_normalized_posterior_of_integrable_projected`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real Filter Topology TauCeti.Probability
open ProbabilityTheory (multivariateGaussian HasLaw IsGaussian)
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

section LocalHelpers

private lemma integral_comp_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.det ≠ 0) (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ x, f x = |R.det| * ∫ z, f (R.toEuclideanLin z) := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLE R hR
  have hdet_e : LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = R.det :=
    Matrix.det_toEuclideanCLE R hR
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal |R.det⁻¹| • volume := by
    have hne : LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≠ 0 := by
      rwa [hdet_e]
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (EuclideanSpace ℝ ι)) hne
    rwa [hdet_e] at hm
  have hint := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    e.toHomeomorph.toMeasurableEquiv f
  change ∫ x, f x ∂(Measure.map e volume) = ∫ z, f (e z) at hint
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    abs_inv] at hint
  have hfz : (fun z ↦ f (e z)) = fun z ↦ f (R.toEuclideanLin z) := by
    ext z; simp [e, Matrix.toEuclideanCLE_apply]
  rw [hfz] at hint
  calc ∫ x, f x = |R.det| * (|R.det|⁻¹ * ∫ x, f x) := by
        rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hR), one_mul]
    _ = |R.det| * ∫ z, f (R.toEuclideanLin z) := by rw [hint]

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

private lemma singularValues_pos_of_lt_rank {m n₂ : Type*} [Fintype m]
    [Fintype n₂] [DecidableEq n₂] (A₂ : Matrix m n₂ ℝ) (j : Fin A₂.rank) :
    0 < A₂.toEuclideanLin.singularValues j.1 := by
  classical
  have hne : A₂.toEuclideanLin.singularValues j.1 ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact not_le.mpr j.2
  exact lt_of_le_of_ne (A₂.toEuclideanLin.singularValues_nonneg j.1) hne.symm

end LocalHelpers

section UninformativeLimits

variable {m n₁ n₂ : Type*} [Fintype m] [DecidableEq m]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]

private lemma unnormalized_marginal_eq_mul_nuisanceMarginalIntegral
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (π₁ : EuclideanSpace ℝ n₁ → ℝ)
    (x₁ : EuclideanSpace ℝ n₁) (α : ℝ) :
    ∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
        multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b =
      ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)))) *
      nuisanceMarginalIntegral A₁ A₂ b x₁ α := by
  rw [nuisanceMarginalIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₂ ↦ ?_)
  dsimp only; rw [likelihood_factorization A₁ A₂ b x₁ x₂]; ring

/-- **Uninformative prior limit (unnormalized joint marginal, full column rank)**. -/
theorem tendsto_unnormalized_marginal_of_mulVec_injective
    (A₁ : Matrix m n₁ ℝ) {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    (b : EuclideanSpace ℝ m) (π₁ : EuclideanSpace ℝ n₁ → ℝ) (x₁ : EuclideanSpace ℝ n₁) :
    Tendsto
      (fun α ↦ α⁻¹ ^ Fintype.card n₂ *
        ∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b)
      (𝓝[>] 0)
      (𝓝 (((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * (A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2)) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))))) := by
  have hrank : A₂.rank = Fintype.card n₂ := (Matrix.rank_eq_card_iff_mulVec_injective A₂).mpr hA₂
  have hlim := (tendsto_nuisanceMarginalIntegral A₁ hA₂ b x₁).const_mul
    ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
      (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
        exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))))
  have heq_lim :
      ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)))) *
        (A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2) =
      ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) * (A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2)) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))) := by ring
  rw [heq_lim] at hlim
  refine hlim.congr fun α ↦ ?_
  rw [unnormalized_marginal_eq_mul_nuisanceMarginalIntegral A₁ A₂ b π₁ x₁ α, hrank]; ring

/-- **Uninformative prior limit (unnormalized joint marginal, arbitrary rank `r = A₂.rank`)**. -/
theorem tendsto_unnormalized_marginal_rank
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (π₁ : EuclideanSpace ℝ n₁ → ℝ) (x₁ : EuclideanSpace ℝ n₁) :
    Tendsto
      (fun α ↦ α⁻¹ ^ A₂.rank *
        ∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b)
      (𝓝[>] 0)
      (𝓝 (((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
          ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))))) := by
  have hlim := (tendsto_nuisanceMarginalIntegral_rank A₁ A₂ b x₁).const_mul
    ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
      (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
        exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))))
  have heq_lim :
      ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)))) *
        (∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹) =
      ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
          ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))) := by ring
  rw [heq_lim] at hlim
  refine hlim.congr fun α ↦ ?_
  rw [unnormalized_marginal_eq_mul_nuisanceMarginalIntegral A₁ A₂ b π₁ x₁ α]; ring

/-- **Whitening transformation for a general SPD nuisance prior covariance `G`**. -/
theorem unnormalized_marginal_spd_eq_whitened
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {G : Matrix n₂ n₂ ℝ} (hG : G.PosDef)
    (b : EuclideanSpace ℝ m) (π₁ : EuclideanSpace ℝ n₁ → ℝ)
    (x₁ : EuclideanSpace ℝ n₁) {α : ℝ} (hα : 0 < α) :
    ∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) x₂ *
        multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b =
      ∫ z, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) z *
        multivariateGaussianPDFReal
          (A₁.toEuclideanLin x₁ + (A₂ * CFC.sqrt G).toEuclideanLin z) 1 b := by
  set R := CFC.sqrt G
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.eq]
  have hdetR : R.det = √G.det := by
    have h := hG.posSemidef.det_sqrt
    simpa only [R, RCLike.sqrt_real] using h
  have hdetR_pos : 0 < R.det := by rw [hdetR]; exact Real.sqrt_pos.mpr hG.det_pos
  have hdetG_pos : 0 < G.det := hG.det_pos
  have hinv_smul : ((α ^ 2)⁻¹ • G)⁻¹ = (α ^ 2) • G⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hα.ne'),
      one_smul, Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)]
  have hRGR : Rᵀ * G⁻¹ * R = 1 := by
    have hR_det_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdetR_pos.ne'
    have hG_inv : G⁻¹ = R⁻¹ * R⁻¹ := by rw [← hRR, Matrix.mul_inv_rev]
    calc Rᵀ * G⁻¹ * R = R * (R⁻¹ * (R⁻¹ * R)) := by
          rw [hR_tr, hG_inv, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = R * (R⁻¹ * 1) := by rw [Matrix.nonsing_inv_mul R hR_det_unit]
      _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv R hR_det_unit]
  rw [integral_comp_toEuclideanLin R hdetR_pos.ne', abs_of_pos hdetR_pos,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hpdf_eq : R.det * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) (R.toEuclideanLin z) =
      multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) z := by
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_inv_sq_smul_one hα z]
    dsimp only
    have hdet_fac : R.det * (((α ^ 2)⁻¹ • G).det) ^ (-(1 : ℝ) / 2) = α ^ Fintype.card n₂ := by
      rw [Matrix.det_smul, Real.mul_rpow (by positivity) hdetG_pos.le, hdetR, Real.sqrt_eq_rpow]
      have hG_cancel : G.det ^ ((1 : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hdetG_pos]; norm_num
      have hα_pow : (((α ^ 2)⁻¹) ^ Fintype.card n₂) ^ (-(1 : ℝ) / 2) = α ^ Fintype.card n₂ := by
        rw [inv_pow, ← pow_mul, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast α (2 * Fintype.card n₂), ← Real.rpow_mul hα.le]
        have hexp :
            ((2 * Fintype.card n₂ : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(Fintype.card n₂ : ℝ) := by
          push_cast; ring
        rw [hexp, Real.rpow_neg hα.le, inv_inv, Real.rpow_natCast]
      calc G.det ^ ((1 : ℝ) / 2) *
            ((((α ^ 2)⁻¹) ^ Fintype.card n₂) ^ (-(1 : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2))
          = (G.det ^ ((1 : ℝ) / 2) * G.det ^ (-(1 : ℝ) / 2)) *
              (((α ^ 2)⁻¹) ^ Fintype.card n₂) ^ (-(1 : ℝ) / 2) := by ring
        _ = α ^ Fintype.card n₂ := by rw [hG_cancel, one_mul, hα_pow]
    have hquad_eq : ⟪R.toEuclideanLin z - 0,
        (((α ^ 2)⁻¹ • G)⁻¹).toEuclideanLin (R.toEuclideanLin z - 0)⟫ = α ^ 2 * ‖z‖ ^ 2 := by
      rw [sub_zero, hinv_smul, map_smul, LinearMap.smul_apply, inner_smul_right]
      congr 1
      have h1 : ⟪R.toEuclideanLin z, G⁻¹.toEuclideanLin (R.toEuclideanLin z)⟫ =
          ⟪z, (Rᵀ * G⁻¹ * R).toEuclideanLin z⟫ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.inner_toEuclideanLin_toEuclideanLin R G⁻¹ z
      rw [h1, hRGR, Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
    rw [hquad_eq]
    calc R.det * ((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
            (((α ^ 2)⁻¹ • G).det) ^ (-(1 : ℝ) / 2) * exp (-(α ^ 2 * ‖z‖ ^ 2) / 2))
        = (2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
            (R.det * (((α ^ 2)⁻¹ • G).det) ^ (-(1 : ℝ) / 2)) *
            exp (-(α ^ 2 * ‖z‖ ^ 2) / 2) := by ring
      _ = _ := by rw [hdet_fac]
  have hAR : A₂.toEuclideanLin (R.toEuclideanLin z) = (A₂ * R).toEuclideanLin z := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hAR]
  calc R.det * (π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) (R.toEuclideanLin z) *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + (A₂ * R).toEuclideanLin z) 1 b)
      = π₁ x₁ * (R.det * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) (R.toEuclideanLin z)) *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + (A₂ * R).toEuclideanLin z) 1 b := by
        ring
    _ = _ := by rw [hpdf_eq]

private lemma spotlightProj_mul_sqrt_eq (A₂ : Matrix m n₂ ℝ) {G : Matrix n₂ n₂ ℝ}
    (hG : G.PosDef) : spotlightProj (A₂ * CFC.sqrt G) = spotlightProj A₂ := by
  have hrange : LinearMap.range (A₂ * CFC.sqrt G).toEuclideanLin =
      LinearMap.range A₂.toEuclideanLin := by
    rw [Matrix.toLpLin_mul_same, LinearMap.range_comp]
    have hsurj : LinearMap.range (CFC.sqrt G).toEuclideanLin = ⊤ := by
      rw [hG.posSemidef.range_toEuclideanLin_sqrt, LinearMap.range_eq_top]
      intro y; refine ⟨(Matrix.toEuclideanCLE G hG.det_pos.ne').symm y, ?_⟩
      simpa only [Matrix.toEuclideanCLE_apply] using
        (Matrix.toEuclideanCLE G hG.det_pos.ne').apply_symm_apply y
    rw [hsurj, Submodule.map_top]
  rw [spotlightProj_def, spotlightProj_def, hrange]

/-- **Uninformative prior limit for general SPD nuisance covariance `G`** (full column rank). -/
theorem tendsto_unnormalized_marginal_spd_of_mulVec_injective
    (A₁ : Matrix m n₁ ℝ) {A₂ : Matrix m n₂ ℝ} (hA₂ : Function.Injective A₂.mulVec)
    {G : Matrix n₂ n₂ ℝ} (hG : G.PosDef)
    (b : EuclideanSpace ℝ m) (π₁ : EuclideanSpace ℝ n₁ → ℝ) (x₁ : EuclideanSpace ℝ n₁) :
    Tendsto
      (fun α ↦ α⁻¹ ^ Fintype.card n₂ *
        ∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b)
      (𝓝[>] 0)
      (𝓝 (((2 * π) ^ (-(Fintype.card n₂ : ℝ) / 2) *
          (G.det ^ (-(1 : ℝ) / 2) * (A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2))) *
        (π₁ x₁ * ((2 * π) ^ (-((Fintype.card m : ℝ) - Fintype.card n₂) / 2) *
          exp (-(‖(spotlightProj A₂).toEuclideanLin b -
            (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2))))) := by
  set R := CFC.sqrt G
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)
  have hRR : R * R = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hR_psd.isHermitian.eq]
  have hdetR : R.det = √G.det := by
    have h := hG.posSemidef.det_sqrt
    simpa only [R, RCLike.sqrt_real] using h
  have hR_unit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr
      (isUnit_iff_ne_zero.mpr (by rw [hdetR]; exact (Real.sqrt_pos.mpr hG.det_pos).ne'))
  have hAR_inj : Function.Injective (A₂ * R).mulVec := by
    intro v w hvw
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hvw
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hR_unit) (hA₂ hvw)
  have hdet_whitened :
      ((A₂ * R)ᵀ * (A₂ * R)).det ^ (-(1 : ℝ) / 2) =
        G.det ^ (-(1 : ℝ) / 2) * (A₂ᵀ * A₂).det ^ (-(1 : ℝ) / 2) := by
    have hdet_eq : ((A₂ * R)ᵀ * (A₂ * R)).det = G.det * (A₂ᵀ * A₂).det := by
      rw [Matrix.transpose_mul, hR_tr, Matrix.mul_assoc, ← Matrix.mul_assoc A₂ᵀ, Matrix.det_mul,
        Matrix.det_mul, mul_comm R.det, mul_assoc, ← Matrix.det_mul, hRR, mul_comm]
    rw [hdet_eq, Real.mul_rpow hG.det_pos.le
      (posDef_transpose_mul_self_of_mulVec_injective hA₂).det_pos.le]
  have hlim := tendsto_unnormalized_marginal_of_mulVec_injective A₁ hAR_inj b π₁ x₁
  rw [hdet_whitened, spotlightProj_mul_sqrt_eq A₂ hG] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [unnormalized_marginal_spd_eq_whitened A₁ A₂ hG b π₁ x₁ hα]

/-- **Normalized posterior density limit** (exact Bayes' rule, arbitrary rank `A₂`). -/
theorem tendsto_normalized_posterior_of_integrable_projected
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁)
    {π₁ : EuclideanSpace ℝ n₁ → ℝ}
    (hπ₁_nonneg : ∀ u, 0 ≤ π₁ u)
    (hπ₁_int : Integrable (fun u ↦ π₁ u *
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) volume)
    (hZ_pos : 0 < ∫ u, π₁ u *
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) :
    Tendsto
      (fun α : ℝ ↦
        (∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        (∫ u, ∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b))
      (𝓝[>] 0)
      (𝓝 ((π₁ x₁ * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) /
        (∫ u, π₁ u * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)))) := by
  set L : EuclideanSpace ℝ n₁ → ℝ := fun u ↦
    exp (-(‖(spotlightProj A₂).toEuclideanLin b -
      (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)
  set c : ℝ := ∏ j : Fin A₂.rank, (A₂.toEuclideanLin.singularValues j.1)⁻¹
  have hc_pos : 0 < c :=
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (singularValues_pos_of_lt_rank A₂ j)
  have hnum_tend : Tendsto
      (fun α : ℝ ↦ π₁ x₁ * L x₁ * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α))
      (𝓝[>] 0) (𝓝 (π₁ x₁ * L x₁ * c)) :=
    (tendsto_nuisanceMarginalIntegral_rank A₁ A₂ b x₁).const_mul (π₁ x₁ * L x₁)
  have hden_tend : Tendsto
      (fun α : ℝ ↦ ∫ u, π₁ u * L u * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α))
      (𝓝[>] 0) (𝓝 ((∫ u, π₁ u * L u) * c)) := by
    have hlim_eq : (∫ u, π₁ u * L u) * c = ∫ u, π₁ u * L u * c :=
      (MeasureTheory.integral_mul_const c (fun u ↦ π₁ u * L u)).symm
    rw [hlim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ c * (π₁ u * L u)) ?_ ?_ (hπ₁_int.const_mul c) ?_
    · filter_upwards [self_mem_nhdsWithin] with α hα
      have hcont_I :
          Continuous (fun u ↦ α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α) := by
        have hfun : (fun u ↦ α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α) =
            fun u ↦ (α⁻¹ ^ A₂.rank * (α ^ Fintype.card n₂ *
              (nuisancePrecision A₂ α).det ^ (-(1 : ℝ) / 2))) *
              exp (-(‖(clutterProj A₂).toEuclideanLin b -
                  (clutterProj A₂ * A₁).toEuclideanLin u‖ ^ 2
                - ⟪(clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin u,
                    (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin
                      ((clutterProj A₂).toEuclideanLin b -
                        (clutterProj A₂ * A₁).toEuclideanLin u)⟫) / 2) := by
          ext u; rw [nuisanceMarginalIntegral_eq_general A₁ A₂ b u hα]; ring
        rw [hfun]
        have hy_cont : Continuous (fun u : EuclideanSpace ℝ n₁ ↦
            (clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin u) :=
          continuous_const.sub (LinearMap.continuous_of_finiteDimensional _)
        have hM_cont : Continuous (fun u : EuclideanSpace ℝ n₁ ↦
            (A₂ * (nuisancePrecision A₂ α)⁻¹ * A₂ᵀ).toEuclideanLin
              ((clutterProj A₂).toEuclideanLin b - (clutterProj A₂ * A₁).toEuclideanLin u)) :=
          (LinearMap.continuous_of_finiteDimensional _).comp hy_cont
        exact continuous_const.mul (Real.continuous_exp.comp
          ((((hy_cont.norm.pow 2).sub (hy_cont.inner hM_cont)).neg).div_const 2))
      exact hπ₁_int.aestronglyMeasurable.mul hcont_I.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with α hα
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have hnonneg_u : 0 ≤ π₁ u * L u := mul_nonneg (hπ₁_nonneg u) (Real.exp_nonneg _)
      have hnonneg_I : 0 ≤ α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr hα.le) _)
          (nuisanceMarginalIntegral_nonneg A₁ A₂ b u α)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnonneg_u hnonneg_I), mul_comm c]
      exact mul_le_mul_of_nonneg_left
        (inv_pow_rank_mul_nuisanceMarginalIntegral_le A₁ A₂ b u hα) hnonneg_u
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      exact (tendsto_nuisanceMarginalIntegral_rank A₁ A₂ b u).const_mul (π₁ u * L u)
  have hdiv_tend : Tendsto
      (fun α : ℝ ↦
        (π₁ x₁ * L x₁ * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α)) /
        (∫ u, π₁ u * L u * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α)))
      (𝓝[>] 0) (𝓝 ((π₁ x₁ * L x₁) / (∫ u, π₁ u * L u))) := by
    have hlim_div : (π₁ x₁ * L x₁ * c) / ((∫ u, π₁ u * L u) * c) =
        (π₁ x₁ * L x₁) / (∫ u, π₁ u * L u) := mul_div_mul_right _ _ hc_pos.ne'
    rw [← hlim_div]
    exact hnum_tend.div hden_tend (mul_pos hZ_pos hc_pos).ne'
  refine hdiv_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hscale_ne : α⁻¹ ^ A₂.rank * (2 * π) ^ ((Fintype.card m : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero hα.ne')) (by positivity)
  have hpi_comb : (2 * π) ^ ((Fintype.card m : ℝ) / 2) *
      ((2 * π) ^ (-(A₂.rank : ℝ) / 2) * (2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2)) =
      1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π),
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]
    have hexp : (Fintype.card m : ℝ) / 2 +
        (-(A₂.rank : ℝ) / 2 + -((Fintype.card m : ℝ) - A₂.rank) / 2) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hresc : ∀ u,
      (α⁻¹ ^ A₂.rank * (2 * π) ^ ((Fintype.card m : ℝ) / 2)) *
        (∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b) =
        π₁ u * L u * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α) := by
    intro u
    rw [unnormalized_marginal_eq_mul_nuisanceMarginalIntegral A₁ A₂ b π₁ u α]
    calc (α⁻¹ ^ A₂.rank * (2 * π) ^ ((Fintype.card m : ℝ) / 2)) *
          ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
            (π₁ u * ((2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2) * L u)) *
            nuisanceMarginalIntegral A₁ A₂ b u α)
        = ((2 * π) ^ ((Fintype.card m : ℝ) / 2) *
            ((2 * π) ^ (-(A₂.rank : ℝ) / 2) *
              (2 * π) ^ (-((Fintype.card m : ℝ) - A₂.rank) / 2))) *
            (π₁ u * L u * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α)) := by ring
      _ = _ := by rw [hpi_comb, one_mul]
  calc (π₁ x₁ * L x₁ * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b x₁ α)) /
        (∫ u, π₁ u * L u * (α⁻¹ ^ A₂.rank * nuisanceMarginalIntegral A₁ A₂ b u α))
      = ((α⁻¹ ^ A₂.rank * (2 * π) ^ ((Fintype.card m : ℝ) / 2)) *
          (∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b)) /
        ((α⁻¹ ^ A₂.rank * (2 * π) ^ ((Fintype.card m : ℝ) / 2)) *
          (∫ u, ∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b)) := by
          rw [hresc x₁, ← MeasureTheory.integral_const_mul]; simp_rw [hresc]
    _ = _ := mul_div_mul_left _ _ hscale_ne

/-- **Normalized posterior density limit** for integrable nonnegative `π₁`
(arbitrary rank `A₂`). -/
theorem tendsto_normalized_posterior
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁)
    {π₁ : EuclideanSpace ℝ n₁ → ℝ}
    (hπ₁_nonneg : ∀ u, 0 ≤ π₁ u)
    (hπ₁_int : Integrable π₁ volume)
    (hZ_pos : 0 < ∫ u, π₁ u *
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) :
    Tendsto
      (fun α : ℝ ↦
        (∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        (∫ u, ∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b))
      (𝓝[>] 0)
      (𝓝 ((π₁ x₁ * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) /
        (∫ u, π₁ u * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)))) := by
  have hL_cont : Continuous (fun u : EuclideanSpace ℝ n₁ ↦
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) := by
    have hlin : Continuous (fun u : EuclideanSpace ℝ n₁ ↦
        (spotlightProj A₂).toEuclideanLin b - (spotlightProj A₂ * A₁).toEuclideanLin u) :=
      continuous_const.sub (LinearMap.continuous_of_finiteDimensional _)
    exact Real.continuous_exp.comp (((hlin.norm.pow 2).neg).div_const 2)
  have hproj_int : Integrable (fun u ↦ π₁ u *
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) volume := by
    refine hπ₁_int.mono' (hπ₁_int.aestronglyMeasurable.mul hL_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hexp_le : exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [sq_nonneg ‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hπ₁_nonneg u) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (hπ₁_nonneg u) hexp_le
  exact tendsto_normalized_posterior_of_integrable_projected
    A₁ A₂ b x₁ hπ₁_nonneg hproj_int hZ_pos

/-- **Normalized posterior density limit for general SPD nuisance covariance `G`**
(arbitrary rank). -/
theorem tendsto_normalized_posterior_spd
    (A₁ : Matrix m n₁ ℝ) (A₂ : Matrix m n₂ ℝ) {G : Matrix n₂ n₂ ℝ} (hG : G.PosDef)
    (b : EuclideanSpace ℝ m) (x₁ : EuclideanSpace ℝ n₁)
    {π₁ : EuclideanSpace ℝ n₁ → ℝ}
    (hπ₁_nonneg : ∀ u, 0 ≤ π₁ u)
    (hπ₁_int : Integrable π₁ volume)
    (hZ_pos : 0 < ∫ u, π₁ u *
      exp (-(‖(spotlightProj A₂).toEuclideanLin b -
        (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)) :
    Tendsto
      (fun α : ℝ ↦
        (∫ x₂, π₁ x₁ * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin x₁ + A₂.toEuclideanLin x₂) 1 b) /
        (∫ u, ∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b))
      (𝓝[>] 0)
      (𝓝 ((π₁ x₁ * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin x₁‖ ^ 2) / 2)) /
        (∫ u, π₁ u * exp (-(‖(spotlightProj A₂).toEuclideanLin b -
          (spotlightProj A₂ * A₁).toEuclideanLin u‖ ^ 2) / 2)))) := by
  have hproj_eq := spotlightProj_mul_sqrt_eq A₂ hG
  have hlim := tendsto_normalized_posterior A₁ (A₂ * CFC.sqrt G) b x₁ hπ₁_nonneg hπ₁_int
    (by rwa [hproj_eq])
  rw [hproj_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hnum := unnormalized_marginal_spd_eq_whitened A₁ A₂ hG b π₁ x₁ hα
  have hden :
      (∫ u, ∫ x₂, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • G) x₂ *
        multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 b) =
      ∫ u, ∫ z, π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) z *
        multivariateGaussianPDFReal
          (A₁.toEuclideanLin u + (A₂ * CFC.sqrt G).toEuclideanLin z) 1 b :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦
      unnormalized_marginal_spd_eq_whitened A₁ A₂ hG b π₁ u hα)
  rw [hnum, hden]

end UninformativeLimits

end Papers.arxiv_2509_15512
