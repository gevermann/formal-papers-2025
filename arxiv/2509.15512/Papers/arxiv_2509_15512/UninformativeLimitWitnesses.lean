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

public import Papers.arxiv_2509_15512.UninformativeLimitTheorems

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uninformative Prior Limit: Concrete Witnesses and Errata Counterexamples

Concrete $2 \times 1$ positive witness and compiling counterexamples for the Section 3.2 errata
of:

> D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo,
> *Spotlight inversion by orthogonal projections*,
> `arXiv:2509.15512` (`ProjectionPaperRevision.tex`,
> lines 439–511).

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2509.15512»`.

- `uninformativeLimit_fin_two_witness`: explicit $2 \times 1$ orthogonal-block witness verifying
  both the unnormalized limit $(2\pi)^{-3/2}$ and the normalized limit $\pi^{-1/2}$.
- `erratum_normalized_posterior_rescaled_tendsto_atTop`: counterexample showing that multiplying
  the normalized marginal posterior density by $\alpha^{-r}$ ($r = \mathrm{rank}(A_2) = 1$)
  diverges to $+\infty$ as $\alpha \to 0^+$.
- `erratum_rank_deficient_left_vs_right_projector`: $2 \times 2$ rank-$1$ non-normal
  counterexample showing $A_2 (P_U x_2) \neq A_2 x_2$ while $A_2 (P_V x_2) = A_2 x_2$.

## Source correspondence

- `ProjectionPaperRevision.tex`:
  - Lines 439–495 (Theorem 3.2): `uninformativeLimit_fin_two_witness`,
    `erratum_normalized_posterior_rescaled_tendsto_atTop`.
  - Lines 498–505 (rank-deficient singular-projector remark):
    `erratum_rank_deficient_left_vs_right_projector`.
-/

@[expose] public section

namespace Papers.arxiv_2509_15512

open MeasureTheory Real Filter Topology TauCeti.Probability
open ProbabilityTheory (multivariateGaussian HasLaw IsGaussian)
open scoped Matrix MatrixOrder RealInnerProductSpace ENNReal

section LocalHelpers

private lemma multivariateGaussianPDFReal_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ 1 x =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-(‖x - μ‖ ^ 2) / 2) := by
  rw [multivariateGaussianPDFReal_def]
  simp only [Matrix.det_one, one_rpow, mul_one, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

private lemma lintegral_gaussianPDF_private {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫⁻ x, multivariateGaussianPDF μ S x = 1 := by
  have h := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (multivariateGaussianPDF μ S) MeasurableSet.univ
  rw [Measure.restrict_univ, ← multivariateGaussian_eq_withDensity hS μ, measure_univ] at h
  exact h.symm

private lemma integrable_gaussianPDF_private {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal μ S) volume := by
  refine ⟨(measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x ↦ ‖multivariateGaussianPDFReal μ S x‖ₑ) = multivariateGaussianPDF μ S := by
    ext x; rw [multivariateGaussianPDF_def,
      Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg _ _ _)]
  rw [hnorm, lintegral_gaussianPDF_private μ hS]; exact ENNReal.one_lt_top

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

end LocalHelpers

section WitnessesAndErrata

private def witnessA₁ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private def witnessA₂ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

private lemma witnessA₂_transpose_mul_self :
    witnessA₂ᵀ * witnessA₂ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [witnessA₂, Matrix.mul_apply]

private lemma witnessA₂_mulVec_injective : Function.Injective witnessA₂.mulVec := by
  intro v w hvw; ext j; fin_cases j
  simpa [witnessA₂, Matrix.mulVec, dotProduct] using congrFun hvw 1

private lemma witnessA₂_spotlightProj_mul_A₁ :
    spotlightProj witnessA₂ * witnessA₁ = witnessA₁ := by
  have hclut : clutterProj witnessA₂ = witnessA₂ * witnessA₂ᵀ := by
    have h := clutterProj_eq_of_mulVec_injective witnessA₂_mulVec_injective
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, witnessA₂_transpose_mul_self,
      inv_one, Matrix.mul_one] using h
  have horth : witnessA₂ᵀ * witnessA₁ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [witnessA₁, witnessA₂, Matrix.mul_apply]
  rw [spotlightProj_eq_one_sub_clutterProj, Matrix.sub_mul, Matrix.one_mul, hclut,
    Matrix.mul_assoc, horth, Matrix.mul_zero, sub_zero]

private lemma witness_projected_integral_eq :
    ∫ u : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal 0 1 u *
        exp (-(‖(spotlightProj witnessA₂).toEuclideanLin 0 -
          (spotlightProj witnessA₂ * witnessA₁).toEuclideanLin u‖ ^ 2) / 2) =
      (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
  rw [witnessA₂_spotlightProj_mul_A₁, map_zero]
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin 1),
      ‖0 - witnessA₁.toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [witnessA₁, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hfun : ∀ u : EuclideanSpace ℝ (Fin 1),
      multivariateGaussianPDFReal 0 1 u * exp (-(‖0 - witnessA₁.toEuclideanLin u‖ ^ 2) / 2) =
        (2 * π) ^ (-(1 : ℝ) / 2) *
          exp (-⟪u - 0,
            ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (u - 0)⟫ / 2) := by
    intro u
    rw [hnorm u, multivariateGaussianPDFReal_one_eq, sub_zero, Fintype.card_fin, Nat.cast_one,
      map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [hfun]
  have h2pos : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_quad_div_two 0 h2pos, Fintype.card_fin,
    Nat.cast_one, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, pow_one, mul_one,
    ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]
  norm_num

/-- **Positive `Fin 2 × Fin 1` witness**: verifies exact unnormalized and normalized limits. -/
theorem uninformativeLimit_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let π₁ : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    Tendsto
      (fun α : ℝ ↦ α⁻¹ ^ 1 *
        ∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ 0 * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal (A₁.toEuclideanLin 0 + A₂.toEuclideanLin x₂) 1 0)
      (𝓝[>] 0) (𝓝 ((2 * π) ^ (-(3 : ℝ) / 2))) ∧
    Tendsto
      (fun α : ℝ ↦
        (∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ 0 * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal (A₁.toEuclideanLin 0 + A₂.toEuclideanLin x₂) 1 0) /
        (∫ u : EuclideanSpace ℝ (Fin 1), ∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 0))
      (𝓝[>] 0) (𝓝 (π ^ (-(1 : ℝ) / 2))) := by
  intro A₁ A₂ π₁
  change Tendsto
      (fun α : ℝ ↦ α⁻¹ ^ 1 *
        ∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ 0 * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal
              (witnessA₁.toEuclideanLin 0 + witnessA₂.toEuclideanLin x₂) 1 0)
      (𝓝[>] 0) (𝓝 ((2 * π) ^ (-(3 : ℝ) / 2))) ∧
    Tendsto
      (fun α : ℝ ↦
        (∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ 0 * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal
              (witnessA₁.toEuclideanLin 0 + witnessA₂.toEuclideanLin x₂) 1 0) /
        (∫ u : EuclideanSpace ℝ (Fin 1), ∫ x₂ : EuclideanSpace ℝ (Fin 1),
          π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
            multivariateGaussianPDFReal
              (witnessA₁.toEuclideanLin u + witnessA₂.toEuclideanLin x₂) 1 0))
      (𝓝[>] 0) (𝓝 (π ^ (-(1 : ℝ) / 2)))
  constructor
  · have h := tendsto_unnormalized_marginal_of_mulVec_injective witnessA₁
      witnessA₂_mulVec_injective 0 π₁ 0
    have hval :
        ((2 * π) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
            (witnessA₂ᵀ * witnessA₂).det ^ (-(1 : ℝ) / 2)) *
          (π₁ 0 * ((2 * π) ^ (-((Fintype.card (Fin 2) : ℝ) - Fintype.card (Fin 1)) / 2) *
            exp (-(‖(spotlightProj witnessA₂).toEuclideanLin 0 -
              (spotlightProj witnessA₂ * witnessA₁).toEuclideanLin 0‖ ^ 2) / 2))) =
        (2 * π) ^ (-(3 : ℝ) / 2) := by
      rw [witnessA₂_transpose_mul_self, Matrix.det_one, one_rpow, mul_one,
        show π₁ 0 = (2 * π) ^ (-(1 : ℝ) / 2) by simp [π₁, multivariateGaussianPDFReal_one_eq]]
      simp only [map_zero, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π),
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * π)]
      congr 1; ring
    rw [hval] at h
    simpa only [Fintype.card_fin] using h
  · have hZ_pos : 0 < ∫ u : EuclideanSpace ℝ (Fin 1),
        π₁ u * exp (-(‖(spotlightProj witnessA₂).toEuclideanLin 0 -
          (spotlightProj witnessA₂ * witnessA₁).toEuclideanLin u‖ ^ 2) / 2) := by
      rw [witness_projected_integral_eq]; positivity
    have h := tendsto_normalized_posterior witnessA₁ witnessA₂ 0 0
      (fun u ↦ multivariateGaussianPDFReal_nonneg 0 1 u)
      (integrable_gaussianPDF_private 0 Matrix.PosDef.one) hZ_pos
    have hval :
        (π₁ 0 * exp (-(‖(spotlightProj witnessA₂).toEuclideanLin 0 -
            (spotlightProj witnessA₂ * witnessA₁).toEuclideanLin 0‖ ^ 2) / 2)) /
          (∫ u : EuclideanSpace ℝ (Fin 1),
            π₁ u * exp (-(‖(spotlightProj witnessA₂).toEuclideanLin 0 -
              (spotlightProj witnessA₂ * witnessA₁).toEuclideanLin u‖ ^ 2) / 2)) =
        π ^ (-(1 : ℝ) / 2) := by
      rw [witness_projected_integral_eq,
        show π₁ 0 = (2 * π) ^ (-(1 : ℝ) / 2) by simp [π₁, multivariateGaussianPDFReal_one_eq],
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) Real.pi_pos.le]
      simp only [map_zero, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      rw [mul_div_cancel_left₀ _ (by positivity)]
    rwa [hval] at h

/-- **Unscaled vs. rescaled normalized marginal posterior counterexample**: rescaling the
normalized marginal posterior density by `α⁻¹ ^ 1` diverges to `+∞`. -/
theorem erratum_normalized_posterior_rescaled_tendsto_atTop :
    let A₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let π₁ : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 1
    let post : ℝ → ℝ := fun α ↦
      (∫ x₂ : EuclideanSpace ℝ (Fin 1),
        π₁ 0 * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin 0 + A₂.toEuclideanLin x₂) 1 0) /
      (∫ u : EuclideanSpace ℝ (Fin 1), ∫ x₂ : EuclideanSpace ℝ (Fin 1),
        π₁ u * multivariateGaussianPDFReal 0 ((α ^ 2)⁻¹ • 1) x₂ *
          multivariateGaussianPDFReal (A₁.toEuclideanLin u + A₂.toEuclideanLin x₂) 1 0)
    A₂.rank = 1 ∧
    Tendsto (fun α : ℝ ↦ α⁻¹ ^ 1 * post α) (𝓝[>] 0) atTop ∧
    ¬ ∃ L : ℝ, Tendsto (fun α : ℝ ↦ α⁻¹ ^ 1 * post α) (𝓝[>] 0) (𝓝 L) := by
  intro A₁ A₂ π₁ post
  have hrank : A₂.rank = 1 :=
    ((Matrix.rank_eq_card_iff_mulVec_injective witnessA₂).mpr witnessA₂_mulVec_injective).trans
      (Fintype.card_fin 1)
  have hpost : Tendsto post (𝓝[>] 0) (𝓝 (π ^ (-(1 : ℝ) / 2))) :=
    uninformativeLimit_fin_two_witness.2
  have hinv : Tendsto (fun α : ℝ ↦ α⁻¹ ^ 1) (𝓝[>] 0) atTop := by
    simpa only [pow_one] using tendsto_inv_nhdsGT_zero
  have hatTop : Tendsto (fun α : ℝ ↦ α⁻¹ ^ 1 * post α) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_mul_pos (by positivity : 0 < π ^ (-(1 : ℝ) / 2)) hinv hpost
  refine ⟨hrank, hatTop, ?_⟩
  rintro ⟨L, hL⟩
  exact not_tendsto_nhds_of_tendsto_atTop hatTop L hL

/-- **Left vs. right singular projector counterexample**: for `A₂ = [[0, 1], [0, 0]]`,
left-singular projection `P_U` does not satisfy `A₂ (P_U x₂) = A₂ x₂`, whereas right-singular
projection `P_V` preserves `A₂ x₂`. -/
theorem erratum_rank_deficient_left_vs_right_projector :
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let P_U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let P_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let x₂ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    A₂.rank = 1 ∧
    clutterProj A₂ = P_U ∧
    clutterProj A₂ᵀ = P_V ∧
    A₂ *ᵥ (P_U *ᵥ x₂) ≠ A₂ *ᵥ x₂ ∧
    A₂ *ᵥ (P_V *ᵥ x₂) = A₂ *ᵥ x₂ := by
  intro A₂ P_U P_V x₂
  have hclut_of : ∀ (B P : Matrix (Fin 2) (Fin 2) ℝ),
      P * P = P → P.IsHermitian →
      LinearMap.range P.toEuclideanLin = LinearMap.range B.toEuclideanLin →
      clutterProj B = P := by
    intro B P hidemp hherm hrange
    apply Matrix.toEuclideanLin.injective
    have hsymm : P.toEuclideanLin.IsSymmetricProjection := by
      refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm⟩
      rw [isIdempotentElem_iff]
      change P.toEuclideanLin ∘ₗ P.toEuclideanLin = P.toEuclideanLin
      rw [← Matrix.toLpLin_mul_same, hidemp]
    obtain ⟨_, hp⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsymm
    rw [toEuclideanLin_clutterProj, hp]
    refine congrArg ContinuousLinearMap.toLinearMap
      (ContinuousLinearMap.IsStarProjection.ext
        isStarProjection_starProjection isStarProjection_starProjection ?_).symm
    rw [Submodule.range_starProjection, Submodule.range_starProjection, hrange]
  have hPU_eq : clutterProj A₂ = P_U := by
    refine hclut_of A₂ P_U ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P_U, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P_U]
    · ext z; simp only [LinearMap.mem_range]; constructor
      · rintro ⟨w, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then w 0 else 0), ?_⟩
        ext i; fin_cases i <;> simp [A₂, P_U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · rintro ⟨w, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then w 1 else 0), ?_⟩
        ext i; fin_cases i <;> simp [A₂, P_U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hPV_eq : clutterProj A₂ᵀ = P_V := by
    refine hclut_of A₂ᵀ P_V ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P_V, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P_V]
    · ext z; simp only [LinearMap.mem_range]; constructor
      · rintro ⟨w, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then w 1 else 0), ?_⟩
        ext i; fin_cases i <;> simp [A₂, P_V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · rintro ⟨w, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then w 0 else 0), ?_⟩
        ext i; fin_cases i <;> simp [A₂, P_V, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrank : A₂.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hspan : LinearMap.range A₂.toEuclideanLin =
        Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨w 1, ?_⟩
        ext i; fin_cases i <;> simp [A₂, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_⟩
        ext i; fin_cases i <;> simp [A₂, Matrix.toLpLin_apply]
    rw [hspan, finrank_span_singleton]
    intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp at h
  have hne : A₂ *ᵥ (P_U *ᵥ x₂) ≠ A₂ *ᵥ x₂ := by
    intro h; have h0 := congrFun h 0; simp [A₂, P_U, x₂, Matrix.mulVec, dotProduct] at h0
  have heq : A₂ *ᵥ (P_V *ᵥ x₂) = A₂ *ᵥ x₂ := by
    ext i; fin_cases i <;> simp [A₂, P_V, x₂, Matrix.mulVec, dotProduct]
  exact ⟨hrank, hPU_eq, hPV_eq, hne, heq⟩

end WitnessesAndErrata

end Papers.arxiv_2509_15512
