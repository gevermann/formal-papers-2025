module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Enrique Aguilar, Paul-Christian
   Bürkner, "Dependency-Aware Shrinkage Priors for High Dimensional Regression",
   arXiv:2505.10715 (v1), https://arxiv.org/abs/2505.10715. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2505_10715.SpectralBounds

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# KL Divergence, Scalar & Matrix Shrinkage, Effective Parameters, and Bivariate Mean

Formalization of Section 2.2.3 (`content/02_methods.tex`, Eqs. 10–11)
and Section 2.2.6 (`content/02_methods.tex`, Eqs. 13–17) of
Javier Enrique Aguilar and Paul-Christian Bürkner,
*Dependency-Aware Shrinkage Priors for High Dimensional Regression* (`arXiv:2505.10715v1`).

## Main declarations

* `klDiv_daspPrior_eq_klDiv_multivariateGaussian`, `toReal_klDiv_daspPrior_one_left`,
  `toReal_klDiv_daspPrior_one_right`, `klDiv_daspPrior_one_left_eq_zero_iff`,
  `toReal_klDiv_daspPrior_one_equicorr_fin_two`: exact scale-invariance of the Kullback–Leibler
  divergence between DASP priors (independent of `σ`, `τ`, and `lam`), closed-form formulas
  `2⁻¹ * ((Ω⁻¹).trace + Real.log Ω.det - Fintype.card κ)` and `-2⁻¹ * Real.log Ω.det`,
  characterization `klDiv = 0 ↔ Ω = 1`, and bivariate equicorrelation specialization.
* `daspScalarShrinkage`, `daspScalarShrinkage_mem_Ioc`, `abs_one_sub_daspScalarShrinkage_mul_le`,
  `horseshoeHalfCauchyPrior_shrinkage_eq_beta`: scalar normal-means shrinkage factor
  `κ_i = (1 + λ_i²)⁻¹ ∈ (0, 1]`, scalar contraction `|(1 - κ_i) y_i| ≤ |y_i|`, and exact
  distributional identity showing that under the Horseshoe half-Cauchy prior `λ_i ~ C⁺(0, 1)`,
  `κ_i = (1 + λ_i²)⁻¹ ~ Beta(1/2, 1/2)`.
* `daspShrinkageMatrix`, `daspEffectiveParams`, `daspShrinkageMatrix_one_one`,
  `daspEffectiveParams_one_one`: the matrix shrinkage factor `κ_Ω = 1 - Q_Ω⁻¹ * (Xᵀ * X)` and
  effective number of parameters `m_eff = (1 - κ_Ω).trace`, with exact reduction at
  `X = 1, τ = 1, Ω = 1` to `Matrix.diagonal (fun i ↦ daspScalarShrinkage (lam i))` and
  `∑ i, (1 - daspScalarShrinkage (lam i))`, full-column-rank OLS agreement, interval bounds
  `0 ≤ m_eff ≤ Fintype.card κ`, and asymptotic shrinkage limits `m_eff → 0` as `τ → 0` and
  `m_eff → Fintype.card κ` as `τ → ∞`.
* `daspPosteriorMean_fin2_equicorr_zero`, `daspPosteriorMean_fin2_equicorr_one`: exact bivariate
  (`κ = Fin 2`, `X = 1`, `τ = 1`, `Ω = Matrix.equicorr (Fin 2) ρ`) closed-form posterior mean
  formulas, together with the isotropic (`ρ = 0`) reduction and collinear (`ρ → 1⁻`, `ρ → (-1)⁺`)
  limits.

## Source correspondence

* `content/02_methods.tex`, Section 2.2.3:
  - Eq. (10) (line 142) and Eq. (11) (line 149):
    `klDiv_daspPrior_eq_klDiv_multivariateGaussian`, `toReal_klDiv_daspPrior_one_left`,
    `toReal_klDiv_daspPrior_one_right`, `klDiv_daspPrior_one_left_eq_zero_iff`,
    `toReal_klDiv_daspPrior_one_equicorr_fin_two`.
* `content/02_methods.tex`, Section 2.2.6:
  - Eq. (13) (line 218) and Horseshoe `Beta(1/2, 1/2)` shrinkage law (line 227):
    `daspScalarShrinkage`, `daspScalarShrinkage_mem_Ioc`,
    `abs_one_sub_daspScalarShrinkage_mul_le`, `horseshoeHalfCauchyPrior_shrinkage_eq_beta`.
  - Eq. (14) (line 232): `daspShrinkageMatrix`,
    `daspShrinkageMatrix_eq_of_injective`, `daspShrinkageMatrix_one_one`,
    `daspPosteriorMean_one_one_apply`.
  - Eq. (15) (lines 238–247): `daspPosteriorMean_fin2_equicorr_zero`,
    `daspPosteriorMean_fin2_equicorr_one`, `daspPosteriorMean_fin2_equicorr_at_zero`,
    `tendsto_daspPosteriorMean_fin2_equicorr_one_left`,
    `tendsto_daspPosteriorMean_fin2_equicorr_neg_one_right`.
  - Eq. (16) (line 256) and Eq. (17) (line 264): `daspEffectiveParams`,
    `daspEffectiveParams_one_one`, `daspEffectiveParams_mem_Icc`,
    `tendsto_daspEffectiveParams_nhdsWithin_zero`, `tendsto_daspEffectiveParams_atTop`.

## Formalization Notes

* `content/02_methods.tex`, line 150, Eq. (11) omits the standard factor
  `1/2` in the multivariate Gaussian KL divergence display (writing `tr(Ω⁻¹) - p + log det(Ω)`
  instead of `(1/2)(tr(Ω⁻¹) - p + log det(Ω))`, whereas `figs/priors-kldiv.pdf` plots the
  `1/2`-scaled values). Proved with `2⁻¹` in `toReal_klDiv_daspPrior_one_left` and refuted without
  `2⁻¹` in `klDiv_daspPrior_erratum_factor_half_counterexample` (`Witnesses.lean`). See
  `README.md#formalization-notes`, Item 1.
* `content/02_methods.tex`, lines 244–245, Eq. (15) write `(1 - ρ)` instead of `(1 - ρ²)` in both
  coordinate numerators of the bivariate equicorrelated posterior mean (while writing `(1 - ρ²)` in
  the common denominator). Proved with `(1 - ρ²)` in `daspPosteriorMean_fin2_equicorr_zero` and
  `daspPosteriorMean_fin2_equicorr_one`, and refuted for `(1 - ρ)` in
  `daspPosteriorMean_fin2_erratum_exponent_counterexample` (`Witnesses.lean`). See
  `README.md#formalization-notes`,
  Item 2.
-/

public section

namespace Papers.arxiv_2505_10715

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. KL Divergence Between DASP and Independent Shrinkage Priors -/

section KLDivergence

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Exact scale and local-shrinkage invariance of KL divergence**:
for any nonzero `σ`, `τ`, nonzero local scales `∀ i, lam i ≠ 0`, and positive-definite correlation
matrices `Ω₁, Ω₂`, `klDiv (daspPrior σ τ lam Ω₁) (daspPrior σ τ lam Ω₂)` is completely independent
of `σ`, `τ`, and `lam`, coinciding with
`klDiv (multivariateGaussian 0 Ω₁) (multivariateGaussian 0 Ω₂)`. -/
theorem klDiv_daspPrior_eq_klDiv_multivariateGaussian
    {σ τ : ℝ} {lam : κ → ℝ} {Ω₁ Ω₂ : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0)
    (hΩ₁ : Ω₁.PosDef) (hΩ₂ : Ω₂.PosDef) :
    klDiv (daspPrior σ τ lam Ω₁) (daspPrior σ τ lam Ω₂) =
      klDiv (multivariateGaussian 0 Ω₁) (multivariateGaussian 0 Ω₂) := by
  let d : κ → ℝ := fun i ↦ σ * τ * lam i
  have hd : ∀ i, d i ≠ 0 := fun i ↦ mul_ne_zero (mul_ne_zero hσ hτ) (hlam i)
  have hcov : ∀ Ω : Matrix κ κ ℝ, daspCov σ τ lam Ω =
      Matrix.diagonal d * Ω * Matrix.diagonal d := fun Ω ↦ by
    ext i j
    simp only [daspCov_apply, d, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [daspPrior_def, daspPrior_def, hcov Ω₁, hcov Ω₂]
  simpa only [map_zero] using klDiv_multivariateGaussian_diagonal_congruence 0 hd hΩ₁ hΩ₂

/-- **Closed-form KL divergence from independent shrinkage prior to DASP**:
`(klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam Ω)).toReal =
  2⁻¹ * ((Ω⁻¹).trace + Real.log Ω.det - Fintype.card κ)`. -/
theorem toReal_klDiv_daspPrior_one_left
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    (klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam Ω)).toReal =
      2⁻¹ * ((Ω⁻¹).trace + Real.log Ω.det - (Fintype.card κ : ℝ)) := by
  rw [klDiv_daspPrior_eq_klDiv_multivariateGaussian hσ hτ hlam Matrix.PosDef.one hΩ,
    toReal_klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hΩ,
    Matrix.det_one, div_one, Matrix.mul_one]
  ring

/-- **Reverse KL divergence from DASP to independent shrinkage prior**:
for a positive-definite correlation matrix `Ω` with unit diagonal (`∀ i, Ω i i = 1`),
`(klDiv (daspPrior σ τ lam Ω) (daspPrior σ τ lam 1)).toReal = -2⁻¹ * Real.log Ω.det`. -/
theorem toReal_klDiv_daspPrior_one_right
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0)
    (hΩ : Ω.PosDef) (hdiag : ∀ i, Ω i i = 1) :
    (klDiv (daspPrior σ τ lam Ω) (daspPrior σ τ lam 1)).toReal =
      -2⁻¹ * Real.log Ω.det := by
  have htr : Ω.trace = (Fintype.card κ : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hdiag]
  rw [klDiv_daspPrior_eq_klDiv_multivariateGaussian hσ hτ hlam hΩ Matrix.PosDef.one,
    toReal_klDiv_multivariateGaussian_same_mean 0 hΩ Matrix.PosDef.one,
    Matrix.det_one, inv_one, Matrix.one_mul, htr,
    Real.log_div one_ne_zero hΩ.det_pos.ne', Real.log_one]
  ring

/-- Exact vanishing criterion: `klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam Ω) = 0 ↔ Ω = 1`. -/
theorem klDiv_daspPrior_one_left_eq_zero_iff
    {σ τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam Ω) = 0 ↔ Ω = 1 := by
  rw [klDiv_daspPrior_eq_klDiv_multivariateGaussian hσ hτ hlam Matrix.PosDef.one hΩ]
  constructor
  · intro h0
    have heq_meas : multivariateGaussian (0 : EuclideanSpace ℝ κ) 1 =
        multivariateGaussian 0 Ω := klDiv_eq_zero_iff.mp h0
    have hcov := congrArg TauCeti.covMatrix heq_meas
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hΩ.posSemidef] at hcov
    exact hcov.symm
  · intro h1
    subst h1
    exact klDiv_self _

/-- Closed-form bivariate equicorrelated DASP KL divergence:
for `ρ ∈ (-1, 1)`,
`(klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam (Matrix.equicorr (Fin 2) ρ))).toReal =
  2⁻¹ * Real.log (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2)`. -/
theorem toReal_klDiv_daspPrior_one_equicorr_fin_two
    {σ τ : ℝ} {lam : Fin 2 → ℝ} {ρ : ℝ}
    (hσ : σ ≠ 0) (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hρ : ρ ∈ Set.Ioo (-1) 1) :
    (klDiv (daspPrior σ τ lam 1) (daspPrior σ τ lam (Matrix.equicorr (Fin 2) ρ))).toReal =
      2⁻¹ * Real.log (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num; exact hρ
  have hpd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  rw [klDiv_daspPrior_eq_klDiv_multivariateGaussian hσ hτ hlam Matrix.PosDef.one hpd]
  exact toReal_klDiv_multivariateGaussian_one_equicorr_fin_two hρ

end KLDivergence

/-! ### 2. Scalar Shrinkage Factor and Horseshoe `Beta(1/2, 1/2)` Law -/

section ScalarShrinkage

/-- Scalar shrinkage factor `κ_i = (1 + λ_i²)⁻¹` in the orthogonal normal-means regime
`X = I`, `τ = σ = 1`, `Ω = I`. -/
noncomputable def daspScalarShrinkage (lam_i : ℝ) : ℝ :=
  (1 + lam_i ^ 2)⁻¹

theorem daspScalarShrinkage_def (lam_i : ℝ) :
    daspScalarShrinkage lam_i = (1 + lam_i ^ 2)⁻¹ := by
  rfl

/-- Every scalar shrinkage factor lies in `(0, 1]`, and strictly below `1` whenever `lam_i ≠ 0`. -/
theorem daspScalarShrinkage_mem_Ioc (lam_i : ℝ) :
    daspScalarShrinkage lam_i ∈ Set.Ioc 0 1 ∧
      (lam_i ≠ 0 → daspScalarShrinkage lam_i < 1) := by
  rw [daspScalarShrinkage_def]
  have hden : 1 ≤ 1 + lam_i ^ 2 := by nlinarith [sq_nonneg lam_i]
  have hpos : 0 < 1 + lam_i ^ 2 := by positivity
  refine ⟨⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ hden⟩, fun hne ↦ ?_⟩
  exact inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_ne_zero hne])

/-- Scalar shrinkage contraction toward zero: `|(1 - κ_i) * y_i| ≤ |y_i|`. -/
theorem abs_one_sub_daspScalarShrinkage_mul_le (lam_i y_i : ℝ) :
    |(1 - daspScalarShrinkage lam_i) * y_i| ≤ |y_i| := by
  have hmem := (daspScalarShrinkage_mem_Ioc lam_i).1
  rw [abs_mul, abs_of_nonneg (by linarith [hmem.2])]
  exact mul_le_of_le_one_left (abs_nonneg y_i) (by linarith [hmem.1])

/-- **Horseshoe `Beta(1/2, 1/2)` shrinkage profile**:
under the Half-Cauchy local scale prior `λ_i ~ C⁺(0, 1)`, the scalar shrinkage factor
`κ_i = daspScalarShrinkage λ_i = (1 + λ_i²)⁻¹` has exact distribution `Beta(1/2, 1/2)`. -/
theorem horseshoeHalfCauchyPrior_shrinkage_eq_beta :
    horseshoeHalfCauchyPrior.map daspScalarShrinkage = betaMeasure (1 / 2) (1 / 2) := by
  have hcomp : daspScalarShrinkage = (fun s : ℝ ↦ (1 + s)⁻¹) ∘ (fun x : ℝ ↦ x ^ 2) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (continuous_pow 2).measurable,
    horseshoeHalfCauchyPrior_sq_eq_betaPrime,
    betaPrimeMeasure_eq_map (by norm_num) (by norm_num),
    Measure.map_map (by fun_prop) (measurable_fisherSnedecorMap 2 2)]
  have hae : ∀ᵐ u ∂betaMeasure (1 / 2) (1 / 2),
      ((fun s : ℝ ↦ (1 + s)⁻¹) ∘ fisherSnedecorMap 2 2) u = 1 - u := by
    filter_upwards [ae_mem_Ioo_betaMeasure (1 / 2) (1 / 2)] with u hu
    simp only [Function.comp_apply, fisherSnedecorMap_def]
    have h1mu : 1 - u ≠ 0 := by linarith [hu.2]
    field_simp [h1mu]
    ring
  rw [Measure.map_congr hae, betaMeasure_map_one_sub]

end ScalarShrinkage

/-! ### 3. Matrix Shrinkage, Effective Parameters, and Orthogonal Reductions -/

section ShrinkageAndEffectiveParams

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Matrix shrinkage factor `κ_Ω = 1 - Q_Ω⁻¹ * (Xᵀ * X)`, defined for arbitrary design matrices
without requiring `Xᵀ * X` to be invertible. -/
noncomputable def daspShrinkageMatrix (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  1 - (daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)

theorem daspShrinkageMatrix_def (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspShrinkageMatrix X τ lam Ω = 1 - (daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X) := by
  rfl

/-- Full-column-rank agreement: when `X` has full column rank,
`daspPosteriorMean X y τ lam Ω = (1 - daspShrinkageMatrix X τ lam Ω) *ᵥ multipleOlsEstimate X y`
and `daspShrinkageMatrix X τ lam Ω = 1 - S₀ * (S₀ + (Xᵀ * X)⁻¹)⁻¹` where
`S₀ = τ² • (D_λ * Ω * D_λ)`. -/
theorem daspShrinkageMatrix_eq_of_injective
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    let S₀ := τ ^ 2 • (daspScaleMatrix lam * Ω * daspScaleMatrix lam)
    daspShrinkageMatrix X τ lam Ω = 1 - S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹ ∧
      ∀ y : ι → ℝ, daspPosteriorMean X y τ lam Ω =
        (1 - daspShrinkageMatrix X τ lam Ω) *ᵥ multipleOlsEstimate X y := by
  intro S₀
  have hG_pd : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
  have hG_det : IsUnit (gramMatrix X).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hS₀_pd : S₀.PosDef := by
    simpa only [daspCov_def, one_pow, one_mul] using posDef_daspCov one_ne_zero hτ hlam hΩ
  have hS₀_det : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀_pd.det_pos.ne'
  have hsum_pd : (S₀ + (gramMatrix X)⁻¹).PosDef := hS₀_pd.add_posSemidef hG_pd.inv.posSemidef
  have hsum_det : IsUnit (S₀ + (gramMatrix X)⁻¹).det :=
    isUnit_iff_ne_zero.mpr hsum_pd.det_pos.ne'
  have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
  have hQ_det : IsUnit (daspPrecision X τ lam Ω).det :=
    isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hS₀_inv : S₀⁻¹ =
      (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹) := by
    have h := inv_daspCov (σ := 1) one_ne_zero hτ hlam (isUnit_iff_ne_zero.mpr hΩ.det_pos.ne')
    simpa only [daspCov_def, one_pow, one_mul, inv_pow] using h
  have hQ_eq : daspPrecision X τ lam Ω = gramMatrix X + S₀⁻¹ := by
    rw [daspPrecision_def, gramMatrix_def, hS₀_inv]
  have hmat_id : (daspPrecision X τ lam Ω)⁻¹ * gramMatrix X = S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
    have hprod : daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) = gramMatrix X := by
      have hfactor : (gramMatrix X + S₀⁻¹) * S₀ = gramMatrix X * (S₀ + (gramMatrix X)⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.nonsing_inv_mul _ hS₀_det,
          Matrix.mul_nonsing_inv _ hG_det, add_comm]
      calc daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹)
          = ((gramMatrix X + S₀⁻¹) * S₀) * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
              rw [hQ_eq, Matrix.mul_assoc]
        _ = gramMatrix X * ((S₀ + (gramMatrix X)⁻¹) * (S₀ + (gramMatrix X)⁻¹)⁻¹) := by
              rw [hfactor, Matrix.mul_assoc]
        _ = gramMatrix X := by rw [Matrix.mul_nonsing_inv _ hsum_det, Matrix.mul_one]
    calc (daspPrecision X τ lam Ω)⁻¹ * gramMatrix X
        = (daspPrecision X τ lam Ω)⁻¹ *
            (daspPrecision X τ lam Ω * (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹)) := by rw [hprod]
      _ = ((daspPrecision X τ lam Ω)⁻¹ * daspPrecision X τ lam Ω) *
            (S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹) := by rw [Matrix.mul_assoc]
      _ = S₀ * (S₀ + (gramMatrix X)⁻¹)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mul]
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [daspShrinkageMatrix_def, ← gramMatrix_def, hmat_id]
  · rw [daspShrinkageMatrix_def, sub_sub_cancel, ← gramMatrix_def, hmat_id]
    exact daspPosteriorMean_eq_shrinkage_mulVec_ols hX y hτ hlam hΩ

/-- Effective number of parameters `m_eff = tr(I - κ_Ω) = tr(Q_Ω⁻¹ (Xᵀ X))`. -/
noncomputable def daspEffectiveParams (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ)
    (Ω : Matrix κ κ ℝ) : ℝ :=
  (1 - daspShrinkageMatrix X τ lam Ω).trace

theorem daspEffectiveParams_def (X : Matrix ι κ ℝ) (τ : ℝ) (lam : κ → ℝ) (Ω : Matrix κ κ ℝ) :
    daspEffectiveParams X τ lam Ω = ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace := by
  rw [daspEffectiveParams, daspShrinkageMatrix_def, sub_sub_cancel]

/-- In the orthogonal normal-means regime `X = 1`, `τ = 1`, `Ω = 1` (`∀ i, lam i ≠ 0`),
the matrix shrinkage factor reduces to the diagonal matrix of scalar shrinkage factors
`Matrix.diagonal (fun i ↦ daspScalarShrinkage (lam i))`. -/
theorem daspShrinkageMatrix_one_one {lam : κ → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    daspShrinkageMatrix (1 : Matrix κ κ ℝ) 1 lam 1 =
      Matrix.diagonal fun i ↦ daspScalarShrinkage (lam i) := by
  have hQ_eq : daspPrecision (1 : Matrix κ κ ℝ) 1 lam 1 =
      Matrix.diagonal fun i ↦ 1 + (lam i)⁻¹ ^ 2 := by
    rw [daspPrecision_one 1 1 hlam, Matrix.transpose_one, Matrix.one_mul, inv_one, one_pow,
      one_smul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hQ_inv : (daspPrecision (1 : Matrix κ κ ℝ) 1 lam 1)⁻¹ =
      Matrix.diagonal fun i ↦ 1 - daspScalarShrinkage (lam i) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hQ_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, daspScalarShrinkage_def]
      have hli : lam i ≠ 0 := hlam i
      have h1l : 1 + lam i ^ 2 ≠ 0 := by positivity
      field_simp [hli, h1l]
      ring
    · simp [hij]
  rw [daspShrinkageMatrix_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hQ_inv]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Coordinatewise normal-means posterior mean at `X = 1`, `τ = 1`, `Ω = 1`:
`daspPosteriorMean 1 y 1 lam 1 i = (1 - daspScalarShrinkage (lam i)) * y i`. -/
theorem daspPosteriorMean_one_one_apply {lam : κ → ℝ} (hlam : ∀ i, lam i ≠ 0)
    (y : κ → ℝ) (i : κ) :
    daspPosteriorMean (1 : Matrix κ κ ℝ) y 1 lam 1 i =
      (1 - daspScalarShrinkage (lam i)) * y i := by
  have hinv : (daspPrecision (1 : Matrix κ κ ℝ) 1 lam 1)⁻¹ =
      1 - Matrix.diagonal fun j ↦ daspScalarShrinkage (lam j) := by
    have h := daspShrinkageMatrix_one_one hlam
    rw [daspShrinkageMatrix_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    ext a b
    have hab := congrFun (congrFun h a) b
    simp only [Matrix.sub_apply] at hab ⊢
    linarith
  rw [daspPosteriorMean_def, Matrix.transpose_one, Matrix.one_mulVec, hinv]
  simp [Matrix.sub_mulVec, Matrix.mulVec_diagonal]
  ring

/-- In the orthogonal normal-means regime `X = 1`, `τ = 1`, `Ω = 1` (`∀ i, lam i ≠ 0`),
the effective number of parameters `daspEffectiveParams 1 1 lam 1` reduces to the classical sum
`∑ i : κ, (1 - daspScalarShrinkage (lam i))`. -/
theorem daspEffectiveParams_one_one {lam : κ → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    daspEffectiveParams (1 : Matrix κ κ ℝ) 1 lam 1 =
      ∑ i : κ, (1 - daspScalarShrinkage (lam i)) := by
  rw [daspEffectiveParams, daspShrinkageMatrix_one_one hlam, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag]

omit [DecidableEq κ] in
/-- Nonnegativity of `trace (A * B)` for positive-semidefinite real symmetric matrices `A` and `B`,
proved via the orthonormal eigenbasis of `A`. -/
private lemma trace_mul_nonneg_of_posSemidef {A B : Matrix κ κ ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let U : Matrix κ κ ℝ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix κ κ ℝ := Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)
  let C : Matrix κ κ ℝ := star U * B * U
  have hUD : A = U * D * star U := hA.isHermitian.spectral_theorem
  have htr : (A * B).trace = (D * C).trace := by
    rw [hUD, Matrix.mul_assoc U D (star U), Matrix.mul_assoc U (D * star U) B,
      Matrix.trace_mul_comm U]
    simp only [C, Matrix.mul_assoc]
  rw [htr]
  have hC_psd : C.PosSemidef := by
    have hstar : star U = Uᴴ := rfl
    simpa only [C, hstar, Matrix.conjTranspose_conjTranspose] using
      hB.mul_mul_conjTranspose_same (Uᴴ)
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [D, Matrix.diag, Matrix.diagonal_mul, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq]
  exact mul_nonneg (hA.eigenvalues_nonneg i) (hC_psd.diag_nonneg)

/-- Entrywise diagonal bound `M.diag i ≤ ‖M‖` in the Euclidean operator norm. -/
private lemma diag_le_l2_opNorm (M : Matrix κ κ ℝ) (i : κ) :
    M.diag i ≤ ‖M‖ := by
  let e : EuclideanSpace ℝ κ := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have hdiag : M.diag i = ⟪e, M.toEuclideanLin e⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp [e, Matrix.diag, dotProduct, Matrix.mulVec]
  rw [hdiag]
  calc ⟪e, M.toEuclideanLin e⟫_ℝ
      ≤ ‖e‖ * ‖M.toEuclideanLin e‖ := real_inner_le_norm e _
    _ ≤ 1 * (‖M‖ * 1) := by
        rw [he, ← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]
        have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm e
        rw [he] at hop
        linarith
    _ = ‖M‖ := by ring

/-- **Sharp interval bounds `0 ≤ m_eff ≤ p`**:
for any design matrix `X` (even rank-deficient or `p > n`), `τ ≠ 0`, `∀ i, lam i ≠ 0`, and
`Ω.PosDef`, `0 ≤ daspEffectiveParams X τ lam Ω ≤ Fintype.card κ`. -/
theorem daspEffectiveParams_mem_Icc (X : Matrix ι κ ℝ)
    {τ : ℝ} {lam : κ → ℝ} {Ω : Matrix κ κ ℝ}
    (hτ : τ ≠ 0) (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    0 ≤ daspEffectiveParams X τ lam Ω ∧
      daspEffectiveParams X τ lam Ω ≤ (Fintype.card κ : ℝ) := by
  have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
  have hQ_det : IsUnit (daspPrecision X τ lam Ω).det :=
    isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  let P0 := (τ⁻¹ ^ 2) • ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹)
  have hP0_pd : P0.PosDef := by
    have hprior : ((daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹).PosDef := by
      rw [inv_daspScaleMatrix hlam]
      exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff fun i ↦ inv_ne_zero (hlam i)).mpr hΩ.inv
    exact hprior.smul (sq_pos_of_ne_zero (inv_ne_zero hτ))
  have h1_nn : 0 ≤ ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace :=
    trace_mul_nonneg_of_posSemidef hQ_pd.inv.posSemidef (gramMatrix_posSemidef X)
  have h2_nn : 0 ≤ ((daspPrecision X τ lam Ω)⁻¹ * P0).trace :=
    trace_mul_nonneg_of_posSemidef hQ_pd.inv.posSemidef hP0_pd.posSemidef
  have hsum_tr : ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace +
      ((daspPrecision X τ lam Ω)⁻¹ * P0).trace = (Fintype.card κ : ℝ) := by
    rw [← Matrix.trace_add, ← Matrix.mul_add]
    have hQ_eq : Xᵀ * X + P0 = daspPrecision X τ lam Ω := by rw [daspPrecision_def]
    rw [hQ_eq, Matrix.nonsing_inv_mul _ hQ_det, Matrix.trace_one]
  rw [daspEffectiveParams_def]
  exact ⟨h1_nn, by linarith⟩

/-- **Total shrinkage limit as `τ → 0`**:
for any design matrix `X`, nonzero local scales `lam`, and positive-definite `Ω`,
`Tendsto (fun τ ↦ daspEffectiveParams X τ lam Ω) (nhdsWithin 0 {0}ᶜ) (nhds 0)`. -/
theorem tendsto_daspEffectiveParams_nhdsWithin_zero (X : Matrix ι κ ℝ)
    {lam : κ → ℝ} {Ω : Matrix κ κ ℝ} (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    Tendsto (fun τ : ℝ ↦ daspEffectiveParams X τ lam Ω) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rcases isEmpty_or_nonempty κ with hEmpty | hNe
  · have hzero : ∀ τ : ℝ, daspEffectiveParams X τ lam Ω = 0 := fun τ ↦ by
      simp [daspEffectiveParams_def, Matrix.trace]
    simp [hzero]
  · let P_base := (daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹
    have hP_pd : P_base.PosDef := by
      dsimp only [P_base]
      rw [inv_daspScaleMatrix hlam]
      exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff fun i ↦ inv_ne_zero (hlam i)).mpr hΩ.inv
    have hP_det : IsUnit P_base.det := isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne'
    have hμ_pos : 0 < hP_pd.isHermitian.minEigenvalue := hP_pd.minEigenvalue_pos
    have hbound : ∀ τ : ℝ, τ ≠ 0 →
        daspEffectiveParams X τ lam Ω ≤
          ((Fintype.card κ : ℝ) * ‖Xᵀ * X‖ / hP_pd.isHermitian.minEigenvalue) * τ ^ 2 := by
      intro τ hτ
      have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
      have hGram_h : (Xᵀ * X).IsHermitian := (gramMatrix_posSemidef X).isHermitian
      have hGram_min : 0 ≤ hGram_h.minEigenvalue :=
        hGram_h.posSemidef_iff_minEigenvalue_nonneg.mp (gramMatrix_posSemidef X)
      have hc_pos : 0 < τ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hτ)
      have hPτ_pd : ((τ⁻¹ ^ 2) • P_base).PosDef := hP_pd.smul hc_pos
      have hPτ_min : (τ⁻¹ ^ 2) * hP_pd.isHermitian.minEigenvalue ≤
          hQ_pd.isHermitian.minEigenvalue := by
        have hsmul_inv : ((τ⁻¹ ^ 2) • P_base)⁻¹ = (τ⁻¹ ^ 2)⁻¹ • P_base⁻¹ := by
          have h := Matrix.inv_smul' P_base (Units.mk0 (τ⁻¹ ^ 2) hc_pos.ne') hP_det
          simpa only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] using h
        have h1_inv : (hPτ_pd.isHermitian.minEigenvalue)⁻¹ =
            (τ⁻¹ ^ 2)⁻¹ * (hP_pd.isHermitian.minEigenvalue)⁻¹ := by
          rw [← hPτ_pd.l2_opNorm_inv_eq_inv_minEigenvalue, hsmul_inv, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
            hP_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
        have h1 : hPτ_pd.isHermitian.minEigenvalue =
            (τ⁻¹ ^ 2) * hP_pd.isHermitian.minEigenvalue := by
          have := congrArg Inv.inv h1_inv
          simpa only [inv_inv, mul_inv] using this
        have hw := hGram_h.le_minEigenvalue_add hPτ_pd.isHermitian
        have hQ_eq : Xᵀ * X + (τ⁻¹ ^ 2) • P_base = daspPrecision X τ lam Ω := by
          rw [daspPrecision_def]
        have hcongr : (hGram_h.add hPτ_pd.isHermitian).minEigenvalue =
            hQ_pd.isHermitian.minEigenvalue :=
          Matrix.IsHermitian.minEigenvalue_congr hQ_eq (hGram_h.add hPτ_pd.isHermitian)
            hQ_pd.isHermitian
        linarith [hGram_min, hw, hcongr, h1]
      have hQinv_norm : ‖(daspPrecision X τ lam Ω)⁻¹‖ ≤
          τ ^ 2 / hP_pd.isHermitian.minEigenvalue := by
        rw [hQ_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
        have hpos : 0 < (τ⁻¹ ^ 2) * hP_pd.isHermitian.minEigenvalue := mul_pos hc_pos hμ_pos
        calc hQ_pd.isHermitian.minEigenvalue⁻¹
            ≤ ((τ⁻¹ ^ 2) * hP_pd.isHermitian.minEigenvalue)⁻¹ := inv_anti₀ hpos hPτ_min
          _ = τ ^ 2 / hP_pd.isHermitian.minEigenvalue := by field_simp [hτ, hμ_pos.ne']
      have htr_le : ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace ≤
          (Fintype.card κ : ℝ) * ‖(daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)‖ := by
        rw [Matrix.trace]
        calc (∑ i : κ, ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).diag i)
            ≤ ∑ _i : κ, ‖(daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)‖ :=
              Finset.sum_le_sum fun i _ ↦ diag_le_l2_opNorm _ i
          _ = (Fintype.card κ : ℝ) * ‖(daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [daspEffectiveParams_def]
      calc ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace
          ≤ (Fintype.card κ : ℝ) * ‖(daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)‖ := htr_le
        _ ≤ (Fintype.card κ : ℝ) * (‖(daspPrecision X τ lam Ω)⁻¹‖ * ‖Xᵀ * X‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
        _ ≤ (Fintype.card κ : ℝ) * ((τ ^ 2 / hP_pd.isHermitian.minEigenvalue) * ‖Xᵀ * X‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hQinv_norm (norm_nonneg _)) (Nat.cast_nonneg _)
        _ = ((Fintype.card κ : ℝ) * ‖Xᵀ * X‖ / hP_pd.isHermitian.minEigenvalue) * τ ^ 2 := by
            ring
    have hlim_rhs : Tendsto
        (fun τ : ℝ ↦
          ((Fintype.card κ : ℝ) * ‖Xᵀ * X‖ / hP_pd.isHermitian.minEigenvalue) * τ ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcont : Continuous
          (fun τ : ℝ ↦
            ((Fintype.card κ : ℝ) * ‖Xᵀ * X‖ / hP_pd.isHermitian.minEigenvalue) * τ ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦
        (daspEffectiveParams_mem_Icc X hτ hlam hΩ).1))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ hbound τ hτ))

/-- **Zero-shrinkage limit as `τ → ∞` under full column rank**:
when `X` has full column rank (`Function.Injective X.mulVec`),
`Tendsto (fun τ ↦ daspEffectiveParams X τ lam Ω) atTop (nhds (Fintype.card κ))`. -/
theorem tendsto_daspEffectiveParams_atTop
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {lam : κ → ℝ} {Ω : Matrix κ κ ℝ} (hlam : ∀ i, lam i ≠ 0) (hΩ : Ω.PosDef) :
    Tendsto (fun τ : ℝ ↦ daspEffectiveParams X τ lam Ω) atTop (nhds (Fintype.card κ : ℝ)) := by
  rcases isEmpty_or_nonempty κ with hEmpty | hNe
  · have hzero : ∀ τ : ℝ, daspEffectiveParams X τ lam Ω = 0 := fun τ ↦ by
      simp [daspEffectiveParams_def, Matrix.trace]
    simp [hzero]
  · have hG_pd : (gramMatrix X).PosDef := (posDef_gramMatrix_iff_injective X).mpr hX
    have hν_pos : 0 < hG_pd.isHermitian.minEigenvalue := hG_pd.minEigenvalue_pos
    let P_base := (daspScaleMatrix lam)⁻¹ * Ω⁻¹ * (daspScaleMatrix lam)⁻¹
    have hP_pd : P_base.PosDef := by
      dsimp only [P_base]
      rw [inv_daspScaleMatrix hlam]
      exact (Matrix.posDef_diagonal_mul_mul_diagonal_iff fun i ↦ inv_ne_zero (hlam i)).mpr hΩ.inv
    have hsub_le : ∀ τ : ℝ, 0 < τ →
        |(Fintype.card κ : ℝ) - daspEffectiveParams X τ lam Ω| ≤
          ((Fintype.card κ : ℝ) * ‖P_base‖ / hG_pd.isHermitian.minEigenvalue) * (τ ^ 2)⁻¹ := by
      intro τ hτ_pos
      have hτ : τ ≠ 0 := hτ_pos.ne'
      have hQ_pd := posDef_daspPrecision X hτ hlam hΩ
      have hQ_det : IsUnit (daspPrecision X τ lam Ω).det :=
        isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
      have hIcc := daspEffectiveParams_mem_Icc X hτ hlam hΩ
      rw [abs_of_nonneg (sub_nonneg.mpr hIcc.2)]
      have hrem_eq : (Fintype.card κ : ℝ) - daspEffectiveParams X τ lam Ω =
          ((daspPrecision X τ lam Ω)⁻¹ * ((τ⁻¹ ^ 2) • P_base)).trace := by
        rw [daspEffectiveParams_def]
        have hsum : ((daspPrecision X τ lam Ω)⁻¹ * (Xᵀ * X)).trace +
            ((daspPrecision X τ lam Ω)⁻¹ * ((τ⁻¹ ^ 2) • P_base)).trace =
            (Fintype.card κ : ℝ) := by
          rw [← Matrix.trace_add, ← Matrix.mul_add]
          have hQ_eq : Xᵀ * X + (τ⁻¹ ^ 2) • P_base = daspPrecision X τ lam Ω := by
            rw [daspPrecision_def]
          rw [hQ_eq, Matrix.nonsing_inv_mul _ hQ_det, Matrix.trace_one]
        linarith
      have hQ_min : hG_pd.isHermitian.minEigenvalue ≤ hQ_pd.isHermitian.minEigenvalue := by
        have hPτ_pd : ((τ⁻¹ ^ 2) • P_base).PosDef :=
          hP_pd.smul (sq_pos_of_ne_zero (inv_ne_zero hτ))
        have hPτ_nn : 0 ≤ hPτ_pd.isHermitian.minEigenvalue := hPτ_pd.minEigenvalue_pos.le
        have hw := hG_pd.isHermitian.le_minEigenvalue_add hPτ_pd.isHermitian
        have hQ_eq : Xᵀ * X + (τ⁻¹ ^ 2) • P_base = daspPrecision X τ lam Ω := by
          rw [daspPrecision_def]
        have hcongr : (hG_pd.isHermitian.add hPτ_pd.isHermitian).minEigenvalue =
            hQ_pd.isHermitian.minEigenvalue :=
          Matrix.IsHermitian.minEigenvalue_congr hQ_eq (hG_pd.isHermitian.add hPτ_pd.isHermitian)
            hQ_pd.isHermitian
        linarith [hPτ_nn, hw, hcongr]
      have hQinv_norm : ‖(daspPrecision X τ lam Ω)⁻¹‖ ≤ hG_pd.isHermitian.minEigenvalue⁻¹ := by
        rw [hQ_pd.l2_opNorm_inv_eq_inv_minEigenvalue]
        exact inv_anti₀ hν_pos hQ_min
      let M := (daspPrecision X τ lam Ω)⁻¹ * ((τ⁻¹ ^ 2) • P_base)
      have htr_le : M.trace ≤ (Fintype.card κ : ℝ) * ‖M‖ := by
        rw [Matrix.trace]
        calc (∑ i : κ, M.diag i)
            ≤ ∑ _i : κ, ‖M‖ := Finset.sum_le_sum fun i _ ↦ diag_le_l2_opNorm M i
          _ = (Fintype.card κ : ℝ) * ‖M‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hM_norm : ‖M‖ ≤ hG_pd.isHermitian.minEigenvalue⁻¹ * ((τ ^ 2)⁻¹ * ‖P_base‖) := by
        calc ‖M‖ ≤ ‖(daspPrecision X τ lam Ω)⁻¹‖ * ‖(τ⁻¹ ^ 2) • P_base‖ := norm_mul_le _ _
          _ = ‖(daspPrecision X τ lam Ω)⁻¹‖ * ((τ ^ 2)⁻¹ * ‖P_base‖) := by
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), inv_pow]
          _ ≤ hG_pd.isHermitian.minEigenvalue⁻¹ * ((τ ^ 2)⁻¹ * ‖P_base‖) :=
              mul_le_mul_of_nonneg_right hQinv_norm (by positivity)
      rw [hrem_eq]
      calc M.trace ≤ (Fintype.card κ : ℝ) * ‖M‖ := htr_le
        _ ≤ (Fintype.card κ : ℝ) *
              (hG_pd.isHermitian.minEigenvalue⁻¹ * ((τ ^ 2)⁻¹ * ‖P_base‖)) :=
            mul_le_mul_of_nonneg_left hM_norm (Nat.cast_nonneg _)
        _ = ((Fintype.card κ : ℝ) * ‖P_base‖ / hG_pd.isHermitian.minEigenvalue) * (τ ^ 2)⁻¹ := by
            ring
    have hlim0 : Tendsto
        (fun τ : ℝ ↦
          ((Fintype.card κ : ℝ) * ‖P_base‖ / hG_pd.isHermitian.minEigenvalue) * (τ ^ 2)⁻¹)
        atTop (nhds 0) := by
      have hsq_top : Tendsto (fun τ : ℝ ↦ τ ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      simpa only [mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsq_top)
    have hdiff_lim : Tendsto
        (fun τ : ℝ ↦ (Fintype.card κ : ℝ) - daspEffectiveParams X τ lam Ω) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_gt_atTop (0 : ℝ)).mono fun τ hτ ↦ by
          simpa only [Real.norm_eq_abs] using hsub_le τ hτ)
    have h := tendsto_const_nhds (x := (Fintype.card κ : ℝ)).sub hdiff_lim
    simpa only [sub_sub_cancel, sub_zero] using h

end ShrinkageAndEffectiveParams

/-! ### 4. Closed-Form Bivariate Equicorrelated Posterior Mean -/

section BivariateClosedForm

/-- **Exact bivariate closed-form posterior mean (coordinate `0`)**:
for orthogonal unit design `X = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `τ = 1`, nonzero local scales
`lam 0 ≠ 0`, `lam 1 ≠ 0`, and equicorrelation `Ω = Matrix.equicorr (Fin 2) ρ` with `ρ ∈ (-1, 1)`,
the first coordinate of `daspPosteriorMean 1 b_hat 1 lam (Matrix.equicorr (Fin 2) ρ)` equals
`(lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
  ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2)`. -/
theorem daspPosteriorMean_fin2_equicorr_zero
    {lam : Fin 2 → ℝ} (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) (b_hat : Fin 2 → ℝ) :
    daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) ρ) 0 =
      (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
        ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2) := by
  have hlam : ∀ i : Fin 2, lam i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num; exact hρ
  have hΩ_pd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have hQ_pd := posDef_daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) one_ne_zero hlam hΩ_pd
  have hQ_det : IsUnit (daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 lam
      (Matrix.equicorr (Fin 2) ρ)).det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have h1mρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
  have h1pρ : 1 + ((Fintype.card (Fin 2) : ℝ) - 1) * ρ ≠ 0 := by
    rw [Fintype.card_fin]; norm_num; linarith [hρ.1]
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hden_pos : 0 < (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 := by
    have hrew : (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 =
        1 + lam 0 ^ 2 + lam 1 ^ 2 + (1 - ρ ^ 2) * lam 0 ^ 2 * lam 1 ^ 2 := by ring
    rw [hrew]; positivity
  let den := (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2
  let v : Fin 2 → ℝ := fun i ↦
    if i = 0 then
      (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) / den
    else
      (lam 1 ^ 2 * (1 + lam 0 ^ 2 * (1 - ρ ^ 2)) * b_hat 1 + ρ * lam 0 * lam 1 * b_hat 0) / den
  have hden_ne : den ≠ 0 := hden_pos.ne'
  suffices hQv : daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 lam
      (Matrix.equicorr (Fin 2) ρ) *ᵥ v = b_hat by
    have hv_eq : daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam
        (Matrix.equicorr (Fin 2) ρ) = v := by
      rw [daspPosteriorMean_def, Matrix.transpose_one, Matrix.one_mulVec, ← hQv,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec]
    simpa [v, den] using congrFun hv_eq 0
  ext i
  rw [daspPrecision_def, Matrix.transpose_one, Matrix.one_mul, inv_one, one_pow, one_smul,
    inv_daspScaleMatrix hlam, Matrix.inv_equicorr h1mρ h1pρ]
  have h1pρ' : 1 + ρ ≠ 0 := by linarith [hρ.1]
  fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fintype.card_fin, v]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, ↓reduceIte]
      norm_num
      field_simp [hlam0, hlam1, h1mρ, h1pρ', hden_ne]
      dsimp only [den]
      ring

/-- **Exact bivariate closed-form posterior mean (coordinate `1`)**:
for orthogonal unit design `X = 1 : Matrix (Fin 2) (Fin 2) ℝ`, `τ = 1`, nonzero local scales
`lam 0 ≠ 0`, `lam 1 ≠ 0`, and equicorrelation `Ω = Matrix.equicorr (Fin 2) ρ` with `ρ ∈ (-1, 1)`,
the second coordinate of `daspPosteriorMean 1 b_hat 1 lam (Matrix.equicorr (Fin 2) ρ)` equals
`(lam 1 ^ 2 * (1 + lam 0 ^ 2 * (1 - ρ ^ 2)) * b_hat 1 + ρ * lam 0 * lam 1 * b_hat 0) /
  ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2)`. -/
theorem daspPosteriorMean_fin2_equicorr_one
    {lam : Fin 2 → ℝ} (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1) 1) (b_hat : Fin 2 → ℝ) :
    daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) ρ) 1 =
      (lam 1 ^ 2 * (1 + lam 0 ^ 2 * (1 - ρ ^ 2)) * b_hat 1 + ρ * lam 0 * lam 1 * b_hat 0) /
        ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2) := by
  have hlam : ∀ i : Fin 2, lam i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hρ' : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    rw [Fintype.card_fin]; norm_num; exact hρ
  have hΩ_pd := Matrix.posDef_equicorr_of_mem_Ioo hcard hρ'
  have hQ_pd := posDef_daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) one_ne_zero hlam hΩ_pd
  have hQ_det : IsUnit (daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 lam
      (Matrix.equicorr (Fin 2) ρ)).det := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have h1mρ : 1 - ρ ≠ 0 := by linarith [hρ.2]
  have h1pρ : 1 + ((Fintype.card (Fin 2) : ℝ) - 1) * ρ ≠ 0 := by
    rw [Fintype.card_fin]; norm_num; linarith [hρ.1]
  have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hden_pos : 0 < (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 := by
    have hrew : (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 =
        1 + lam 0 ^ 2 + lam 1 ^ 2 + (1 - ρ ^ 2) * lam 0 ^ 2 * lam 1 ^ 2 := by ring
    rw [hrew]; positivity
  let den := (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2
  let v : Fin 2 → ℝ := fun i ↦
    if i = 0 then
      (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) / den
    else
      (lam 1 ^ 2 * (1 + lam 0 ^ 2 * (1 - ρ ^ 2)) * b_hat 1 + ρ * lam 0 * lam 1 * b_hat 0) / den
  have hden_ne : den ≠ 0 := hden_pos.ne'
  suffices hQv : daspPrecision (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 lam
      (Matrix.equicorr (Fin 2) ρ) *ᵥ v = b_hat by
    have hv_eq : daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam
        (Matrix.equicorr (Fin 2) ρ) = v := by
      rw [daspPosteriorMean_def, Matrix.transpose_one, Matrix.one_mulVec, ← hQv,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec]
    simpa [v, den] using congrFun hv_eq 1
  ext i
  rw [daspPrecision_def, Matrix.transpose_one, Matrix.one_mul, inv_one, one_pow, one_smul,
    inv_daspScaleMatrix hlam, Matrix.inv_equicorr h1mρ h1pρ]
  have h1pρ' : 1 + ρ ≠ 0 := by linarith [hρ.1]
  fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fintype.card_fin, v]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, ↓reduceIte]
      norm_num
      field_simp [hlam0, hlam1, h1mρ, h1pρ', hden_ne]
      dsimp only [den]
      ring

/-- Uncorrelated reduction (`ρ = 0`): each coordinate shrinks independently via
`(lam i ^ 2 / (1 + lam i ^ 2)) * b_hat i`. -/
theorem daspPosteriorMean_fin2_equicorr_at_zero
    {lam : Fin 2 → ℝ} (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (b_hat : Fin 2 → ℝ) :
    daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) 0) 0 =
        (lam 0 ^ 2 / (1 + lam 0 ^ 2)) * b_hat 0 ∧
      daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam (Matrix.equicorr (Fin 2) 0) 1 =
        (lam 1 ^ 2 / (1 + lam 1 ^ 2)) * b_hat 1 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have hc0 := daspPosteriorMean_fin2_equicorr_zero hlam0 hlam1 h0 b_hat
  have hc1 := daspPosteriorMean_fin2_equicorr_one hlam0 hlam1 h0 b_hat
  have hd0 : 1 + lam 0 ^ 2 ≠ 0 := by positivity
  have hd1 : 1 + lam 1 ^ 2 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hc0]; field_simp [hd0, hd1]; ring
  · rw [hc1]; field_simp [hd0, hd1]; ring

/-- Collinear boundary limit (`ρ → 1⁻`):
as `ρ → 1⁻`, the bivariate DASP posterior mean converges to the rank-one collinear pooling
formula `(lam 0 ^ 2 * b_hat 0 + lam 0 * lam 1 * b_hat 1) / (1 + lam 0 ^ 2 + lam 1 ^ 2)`. -/
theorem tendsto_daspPosteriorMean_fin2_equicorr_one_left
    {lam : Fin 2 → ℝ} (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (b_hat : Fin 2 → ℝ) :
    Tendsto (fun ρ : ℝ ↦
        daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam
          (Matrix.equicorr (Fin 2) ρ) 0)
      (nhdsWithin 1 (Set.Ioo (-1) 1))
      (nhds ((lam 0 ^ 2 * b_hat 0 + lam 0 * lam 1 * b_hat 1) /
        (1 + lam 0 ^ 2 + lam 1 ^ 2))) := by
  let f : ℝ → ℝ := fun ρ ↦
    (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
      ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2)
  have hden1 : (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - (1 : ℝ) ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 =
      1 + lam 0 ^ 2 + lam 1 ^ 2 := by ring
  have hden_ne : (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - (1 : ℝ) ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 ≠ 0 := by
    rw [hden1]; positivity
  have hf_cont : ContinuousAt f 1 := by
    dsimp only [f]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne
  have hf_val : f 1 = (lam 0 ^ 2 * b_hat 0 + lam 0 * lam 1 * b_hat 1) /
      (1 + lam 0 ^ 2 + lam 1 ^ 2) := by
    dsimp only [f]; rw [hden1]; ring
  have hlim_f : Tendsto f (nhdsWithin 1 (Set.Ioo (-1) 1))
      (nhds ((lam 0 ^ 2 * b_hat 0 + lam 0 * lam 1 * b_hat 1) / (1 + lam 0 ^ 2 + lam 1 ^ 2))) := by
    rw [← hf_val]
    exact hf_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim_f.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ρ hρ ↦
    (daspPosteriorMean_fin2_equicorr_zero hlam0 hlam1 hρ b_hat).symm))

/-- Anti-collinear boundary limit (`ρ → (-1)⁺`):
as `ρ → (-1)⁺`, the bivariate DASP posterior mean converges to
`(lam 0 ^ 2 * b_hat 0 - lam 0 * lam 1 * b_hat 1) / (1 + lam 0 ^ 2 + lam 1 ^ 2)`. -/
theorem tendsto_daspPosteriorMean_fin2_equicorr_neg_one_right
    {lam : Fin 2 → ℝ} (hlam0 : lam 0 ≠ 0) (hlam1 : lam 1 ≠ 0) (b_hat : Fin 2 → ℝ) :
    Tendsto (fun ρ : ℝ ↦
        daspPosteriorMean (1 : Matrix (Fin 2) (Fin 2) ℝ) b_hat 1 lam
          (Matrix.equicorr (Fin 2) ρ) 0)
      (nhdsWithin (-1) (Set.Ioo (-1) 1))
      (nhds ((lam 0 ^ 2 * b_hat 0 - lam 0 * lam 1 * b_hat 1) /
        (1 + lam 0 ^ 2 + lam 1 ^ 2))) := by
  let f : ℝ → ℝ := fun ρ ↦
    (lam 0 ^ 2 * (1 + lam 1 ^ 2 * (1 - ρ ^ 2)) * b_hat 0 + ρ * lam 0 * lam 1 * b_hat 1) /
      ((1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - ρ ^ 2 * lam 0 ^ 2 * lam 1 ^ 2)
  have hden1 : (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - (-1 : ℝ) ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 =
      1 + lam 0 ^ 2 + lam 1 ^ 2 := by ring
  have hden_ne :
      (1 + lam 0 ^ 2) * (1 + lam 1 ^ 2) - (-1 : ℝ) ^ 2 * lam 0 ^ 2 * lam 1 ^ 2 ≠ 0 := by
    rw [hden1]; positivity
  have hf_cont : ContinuousAt f (-1) := by
    dsimp only [f]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne
  have hf_val : f (-1) = (lam 0 ^ 2 * b_hat 0 - lam 0 * lam 1 * b_hat 1) /
      (1 + lam 0 ^ 2 + lam 1 ^ 2) := by
    dsimp only [f]; rw [hden1]; ring
  have hlim_f : Tendsto f (nhdsWithin (-1) (Set.Ioo (-1) 1))
      (nhds ((lam 0 ^ 2 * b_hat 0 - lam 0 * lam 1 * b_hat 1) /
        (1 + lam 0 ^ 2 + lam 1 ^ 2))) := by
    rw [← hf_val]
    exact hf_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim_f.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ρ hρ ↦
    (daspPosteriorMean_fin2_equicorr_zero hlam0 hlam1 hρ b_hat).symm))

end BivariateClosedForm

end Papers.arxiv_2505_10715
