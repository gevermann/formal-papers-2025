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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2508_02412.GaussianStein
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Two-Component Gaussian Location Mixtures, Standing Parameters, and Central Moments

This module defines the two-component multivariate Gaussian location mixture model, its standing
discriminant parameters ($\beta$, $\gamma$, $\boldsymbol{\theta}$, $\tau$, $C_0$), and population
and empirical mean vectors, second central moment matrices, and third central moment skewness
vectors, together with symmetry, positive semidefiniteness, measurability, translation invariance,
and affine / orthogonal equivariance.

## Main declarations

* `mixtureBeta`, `mixtureGamma`, `discriminantDir`, `mahalanobisTau`, `limitingConstC0`,
  `gaussianLocationMixture`: standing parameters and two-component multivariate Gaussian location
  mixture.
* `popMeanVec`, `popCovMatrix`, `popThirdMomentVec`, `sampleMeanVec`, `sampleCovMatrix`,
  `sampleThirdMomentVec`: population and sample mean vectors, second central moment matrices, and
  third central moment skewness vectors, together with transformation laws and regularity
  properties.

## Source correspondence

Formalizes Section 1, Section 2, and Section 4 of Una Radojičić, Klaus Nordhausen,
and Joni Virta, *Unsupervised linear discrimination using skewness*, `arXiv:2508.02412v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators ENNReal Matrix.Norms.Elementwise MatrixOrder NNReal RealInnerProductSpace
open scoped Papers.arxiv_2508_02412

/-! ### 1. Standing Parameters and Two-Component Gaussian Location Mixture -/

/-- Product parameter $\beta := \alpha_1 \alpha_2$ of two mixture weights. -/
def mixtureBeta (α₁ α₂ : ℝ) : ℝ := α₁ * α₂
theorem mixtureBeta_def (α₁ α₂ : ℝ) : mixtureBeta α₁ α₂ = α₁ * α₂ := rfl
theorem mixtureBeta_swap (α₁ α₂ : ℝ) : mixtureBeta α₂ α₁ = mixtureBeta α₁ α₂ := mul_comm α₂ α₁
@[simp, grind =] theorem mixtureBeta_zero_left (α₂ : ℝ) : mixtureBeta 0 α₂ = 0 := zero_mul α₂
@[simp, grind =] theorem mixtureBeta_zero_right (α₁ : ℝ) : mixtureBeta α₁ 0 = 0 := mul_zero α₁

/-- Asymmetry parameter $\gamma := \alpha_1 - \alpha_2$ of two mixture weights. -/
def mixtureGamma (α₁ α₂ : ℝ) : ℝ := α₁ - α₂
theorem mixtureGamma_def (α₁ α₂ : ℝ) : mixtureGamma α₁ α₂ = α₁ - α₂ := rfl
theorem mixtureGamma_swap (α₁ α₂ : ℝ) : mixtureGamma α₂ α₁ = -mixtureGamma α₁ α₂ :=
  (neg_sub α₁ α₂).symm
@[simp, grind =] theorem mixtureGamma_self (α : ℝ) : mixtureGamma α α = 0 := sub_self α

/-- Unnormalized Fisher linear discriminant direction
$\boldsymbol{\theta} := \boldsymbol{\Sigma}^{-1}\mathbf{h}$. -/
noncomputable def discriminantDir {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : EuclideanSpace ℝ (Fin p) := S⁻¹.toEuclideanLin h
theorem discriminantDir_def {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : discriminantDir h S = S⁻¹.toEuclideanLin h := rfl
@[simp, grind =] theorem discriminantDir_ofLp {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : (discriminantDir h S).ofLp = S⁻¹ *ᵥ h.ofLp := by
  simpa only [discriminantDir_def, Matrix.toLin'_apply] using
    Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ h
@[simp, grind =] theorem discriminantDir_apply {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    discriminantDir h S i = (S⁻¹ *ᵥ h.ofLp) i := congrFun (discriminantDir_ofLp h S) i
@[simp, grind =] theorem discriminantDir_zero {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    discriminantDir (0 : EuclideanSpace ℝ (Fin p)) S = 0 := by simp [discriminantDir_def]
@[simp, grind =] theorem discriminantDir_neg {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : discriminantDir (-h) S = -discriminantDir h S := by
  simp [discriminantDir_def]
@[simp, grind =] theorem discriminantDir_smul {p : ℕ} (c : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : discriminantDir (c • h) S = c • discriminantDir h S := by
  simp [discriminantDir_def]
@[simp, grind =] theorem discriminantDir_one {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    discriminantDir h (1 : Matrix (Fin p) (Fin p) ℝ) = h := by simp [discriminantDir_def]

/-- Squared Mahalanobis separation $\tau := \mathbf{h}^\top \boldsymbol{\Sigma}^{-1} \mathbf{h}$. -/
noncomputable def mahalanobisTau {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : ℝ := h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp)
theorem mahalanobisTau_def {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : mahalanobisTau h S = h.ofLp ⬝ᵥ (S⁻¹ *ᵥ h.ofLp) := rfl
theorem mahalanobisTau_eq_inner_discriminantDir {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : mahalanobisTau h S = ⟪h, discriminantDir h S⟫ := by
  simp only [mahalanobisTau_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    discriminantDir_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
@[simp, grind =] theorem mahalanobisTau_zero {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    mahalanobisTau (0 : EuclideanSpace ℝ (Fin p)) S = 0 := by simp [mahalanobisTau_def]
@[simp, grind =] theorem mahalanobisTau_neg {p : ℕ} (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : mahalanobisTau (-h) S = mahalanobisTau h S := by
  rw [mahalanobisTau_eq_inner_discriminantDir, discriminantDir_neg, inner_neg_left,
    inner_neg_right, neg_neg, ← mahalanobisTau_eq_inner_discriminantDir]
@[simp, grind =] theorem mahalanobisTau_smul {p : ℕ} (c : ℝ) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) : mahalanobisTau (c • h) S = c ^ 2 * mahalanobisTau h S := by
  rw [mahalanobisTau_eq_inner_discriminantDir, discriminantDir_smul, real_inner_smul_left,
    real_inner_smul_right, ← mahalanobisTau_eq_inner_discriminantDir]; ring
@[simp, grind =] theorem mahalanobisTau_one {p : ℕ} (h : EuclideanSpace ℝ (Fin p)) :
    mahalanobisTau h (1 : Matrix (Fin p) (Fin p) ℝ) = ‖h‖ ^ 2 := by
  rw [mahalanobisTau_eq_inner_discriminantDir, discriminantDir_one, real_inner_self_eq_norm_sq]

/-- Baseline asymptotic covariance factor
$C_0(\beta, \tau) :=
  (1 + \beta \tau)(\beta \tau^2 + 6 \beta \tau + 2) / (\beta^2 (1 - 4\beta) \tau^3)$
for skewness-based affine-equivariant discriminant estimators. -/
noncomputable def limitingConstC0 (β τ : ℝ) : ℝ :=
  (1 + β * τ) * (β * τ ^ 2 + 6 * β * τ + 2) / (β ^ 2 * (1 - 4 * β) * τ ^ 3)
theorem limitingConstC0_def (β τ : ℝ) : limitingConstC0 β τ =
    (1 + β * τ) * (β * τ ^ 2 + 6 * β * τ + 2) / (β ^ 2 * (1 - 4 * β) * τ ^ 3) := rfl

section ParameterAlgebra
theorem alpha_one_pos {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁) : 0 < α₁ := hα₂.trans hα
theorem mixtureBeta_pos {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁) : 0 < mixtureBeta α₁ α₂ :=
  mul_pos (alpha_one_pos hα₂ hα) hα₂
theorem mixtureGamma_pos {α₁ α₂ : ℝ} (hα : α₂ < α₁) : 0 < mixtureGamma α₁ α₂ := sub_pos.mpr hα
theorem sq_mixtureGamma {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1) :
    mixtureGamma α₁ α₂ ^ 2 = 1 - 4 * mixtureBeta α₁ α₂ := by
  rw [mixtureGamma_def, mixtureBeta_def]; linear_combination (α₁ + α₂ + 1) * hsum
theorem one_sub_four_mixtureBeta_pos {α₁ α₂ : ℝ} (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1) :
    0 < 1 - 4 * mixtureBeta α₁ α₂ := by
  rw [← sq_mixtureGamma hsum]; exact sq_pos_of_pos (mixtureGamma_pos hα)
theorem mixtureBeta_lt_one_fourth {α₁ α₂ : ℝ} (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1) :
    mixtureBeta α₁ α₂ < 1 / 4 := by linarith [one_sub_four_mixtureBeta_pos hα hsum]
theorem sq_add_sq_eq_one_sub_two_mixtureBeta {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1) :
    α₁ ^ 2 + α₂ ^ 2 = 1 - 2 * mixtureBeta α₁ α₂ := by
  rw [mixtureBeta_def]; linear_combination (α₁ + α₂ + 1) * hsum
theorem pow_three_add_pow_three_eq_one_sub_three_mixtureBeta {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1) :
    α₁ ^ 3 + α₂ ^ 3 = 1 - 3 * mixtureBeta α₁ α₂ := by
  rw [mixtureBeta_def]
  linear_combination ((α₁ + α₂) ^ 2 + (α₁ + α₂) + 1 - 3 * α₁ * α₂) * hsum
theorem mul_neg_pow_three_add_mul_pow_three {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1) :
    α₁ * (-α₂) ^ 3 + α₂ * α₁ ^ 3 = mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ := by
  rw [mixtureBeta_def, mixtureGamma_def]; linear_combination α₁ * α₂ * (α₁ - α₂) * hsum
theorem pow_five_add_pow_five_eq {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1) :
    α₁ ^ 5 + α₂ ^ 5 = 1 - 5 * mixtureBeta α₁ α₂ + 5 * mixtureBeta α₁ α₂ ^ 2 := by
  rw [mixtureBeta_def]
  linear_combination
    ((α₁ + α₂) ^ 4 + (α₁ + α₂) ^ 3 + (α₁ + α₂) ^ 2 + (α₁ + α₂) + 1 -
      5 * α₁ * α₂ * ((α₁ + α₂) ^ 2 + (α₁ + α₂) + 1) + 5 * α₁ ^ 2 * α₂ ^ 2) * hsum
theorem discriminantDir_ne_zero {p : ℕ} {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) : discriminantDir h S ≠ 0 := by
  intro hzero
  have hmul : S⁻¹ *ᵥ h.ofLp = 0 := by
    simpa [discriminantDir_ofLp] using congrArg (WithLp.ofLp (p := 2)) hzero
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hofLp : h.ofLp = 0 := by
    calc h.ofLp = (S * S⁻¹) *ᵥ h.ofLp := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      _ = S *ᵥ (S⁻¹ *ᵥ h.ofLp) := (Matrix.mulVec_mulVec h.ofLp S S⁻¹).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  exact hh (WithLp.ofLp_injective 2 hofLp)
theorem mahalanobisTau_pos {p : ℕ} {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) : 0 < mahalanobisTau h S :=
  hS.inv.dotProduct_mulVec_pos fun h0 ↦ hh (WithLp.ofLp_injective 2 h0)
theorem one_add_mixtureBeta_mul_mahalanobisTau_pos {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    0 < 1 + mixtureBeta α₁ α₂ * mahalanobisTau h S :=
  add_pos zero_lt_one (mul_pos (mixtureBeta_pos hα₂ hα) (mahalanobisTau_pos hh hS))
theorem limitingConstC0_pos_of_bounds {β τ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 4) (hτ : 0 < τ) :
    0 < limitingConstC0 β τ := by
  rw [limitingConstC0_def]; have h1 : 0 < 1 - 4 * β := by linarith
  exact div_pos (mul_pos (by positivity) (by positivity)) (by positivity)
theorem limitingConstC0_pos {p : ℕ} {α₁ α₂ : ℝ} (hα₂ : 0 < α₂) (hα : α₂ < α₁)
    (hsum : α₁ + α₂ = 1) {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    0 < limitingConstC0 (mixtureBeta α₁ α₂) (mahalanobisTau h S) :=
  limitingConstC0_pos_of_bounds (mixtureBeta_pos hα₂ hα) (mixtureBeta_lt_one_fourth hα hsum)
    (mahalanobisTau_pos hh hS)
end ParameterAlgebra

/-- Two-component $p$-variate Gaussian location mixture
$\alpha_1 \mathcal{N}_p(\boldsymbol{\mu}_1, \boldsymbol{\Sigma}) +
\alpha_2 \mathcal{N}_p(\boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def gaussianLocationMixture {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  ENNReal.ofReal α₁ • multivariateGaussian μ₁ S +
    ENNReal.ofReal α₂ • multivariateGaussian μ₂ S
theorem gaussianLocationMixture_def {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianLocationMixture α₁ α₂ μ₁ μ₂ S =
      ENNReal.ofReal α₁ • multivariateGaussian μ₁ S +
        ENNReal.ofReal α₂ • multivariateGaussian μ₂ S := rfl
@[simp, grind =] theorem gaussianLocationMixture_apply {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (s : Set (EuclideanSpace ℝ (Fin p))) :
    gaussianLocationMixture α₁ α₂ μ₁ μ₂ S s =
      ENNReal.ofReal α₁ * multivariateGaussian μ₁ S s +
        ENNReal.ofReal α₂ * multivariateGaussian μ₂ S s := by simp [gaussianLocationMixture_def]
theorem gaussianLocationMixture_swap {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianLocationMixture α₂ α₁ μ₂ μ₁ S = gaussianLocationMixture α₁ α₂ μ₁ μ₂ S := add_comm _ _
theorem gaussianLocationMixture_same_mean {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (μ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianLocationMixture α₁ α₂ μ μ S = multivariateGaussian μ S := by
  rw [gaussianLocationMixture_def, ← add_smul, ← ENNReal.ofReal_add hα₁ hα₂, hsum,
    ENNReal.ofReal_one, one_smul]
theorem isProbabilityMeasure_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) where
  measure_univ := by simp [← ENNReal.ofReal_add hα₁ hα₂, hsum]
theorem integrable_gaussianLocationMixture {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin p) → E}
    (α₁ α₂ : ℝ) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hf₁ : Integrable f (multivariateGaussian μ₁ S))
    (hf₂ : Integrable f (multivariateGaussian μ₂ S)) :
    Integrable f (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) :=
  (hf₁.smul_measure ENNReal.ofReal_ne_top).add_measure (hf₂.smul_measure ENNReal.ofReal_ne_top)
theorem integral_gaussianLocationMixture {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin p) → E}
    (hf : Integrable f (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)) :
    ∫ x, f x ∂(gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) =
      α₁ • ∫ x, f x ∂(multivariateGaussian μ₁ S) +
        α₂ • ∫ x, f x ∂(multivariateGaussian μ₂ S) := by
  rw [gaussianLocationMixture_def] at hf ⊢
  obtain ⟨hf₁, hf₂⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure hf₁ hf₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα₁, ENNReal.toReal_ofReal hα₂]
theorem integral_gaussianLocationMixture_of_integrable {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {f : EuclideanSpace ℝ (Fin p) → E}
    (hf₁ : Integrable f (multivariateGaussian μ₁ S))
    (hf₂ : Integrable f (multivariateGaussian μ₂ S)) :
    ∫ x, f x ∂(gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) =
      α₁ • ∫ x, f x ∂(multivariateGaussian μ₁ S) +
        α₂ • ∫ x, f x ∂(multivariateGaussian μ₂ S) :=
  integral_gaussianLocationMixture hα₁ hα₂
    (integrable_gaussianLocationMixture α₁ α₂ hf₁ hf₂)
private lemma memLp_add_smul_ofReal {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {f : Ω → E} {q : ℝ≥0∞} (α₁ α₂ : ℝ) {μ₁ μ₂ : Measure Ω}
    (h₁ : MemLp f q μ₁) (h₂ : MemLp f q μ₂) :
    MemLp f q (ENNReal.ofReal α₁ • μ₁ + ENNReal.ofReal α₂ • μ₂) :=
  (h₁.smul_measure ENNReal.ofReal_ne_top).add_measure (h₂.smul_measure ENNReal.ofReal_ne_top)
theorem memLp_id_gaussianLocationMixture {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) (q : ℝ≥0) :
    MemLp id q (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) :=
  memLp_add_smul_ofReal α₁ α₂ (IsGaussian.memLp_id _ q ENNReal.coe_ne_top)
    (IsGaussian.memLp_id _ q ENNReal.coe_ne_top)
theorem memLp_of_norm_le_pow_multivariateGaussian {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (q : ℝ≥0) {f : EuclideanSpace ℝ (Fin p) → E}
    (hf : AEStronglyMeasurable f (multivariateGaussian μ S))
    {C : ℝ} {d : ℕ} (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ d) :
    MemLp f q (multivariateGaussian μ S) := by
  let C' : ℝ := max C 0
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ 1 + ‖x‖) (d * q : ℝ≥0)
      (multivariateGaussian μ S) :=
    (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id _ (d * q : ℝ≥0) ENNReal.coe_ne_top).norm
  have hpow : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ C' * (1 + ‖x‖) ^ d) q
      (multivariateGaussian μ S) := by
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using memLp_const C'
    · have h0 : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ |1 + ‖x‖| ^ d)
          (((d * q : ℝ≥0) : ℝ≥0∞) / d) (multivariateGaussian μ S) := by
        simpa using h1.norm_rpow_div (d : ℝ≥0)
      have habs : (fun x : EuclideanSpace ℝ (Fin p) ↦ |1 + ‖x‖| ^ d) =
          fun x ↦ (1 + ‖x‖) ^ d := by ext x; rw [abs_of_pos (by positivity)]
      have hdiv : (((d * q : ℝ≥0) : ℝ≥0∞) / d) = (q : ℝ≥0∞) := by
        rw [ENNReal.coe_mul, ENNReal.coe_natCast, mul_comm,
          ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d)]
      rw [habs, hdiv] at h0; exact h0.const_mul C'
  refine MemLp.of_le_mul (c := (1 : ℝ)) hpow hf (.of_forall fun x ↦ ?_)
  have hnorm : ‖C' * (1 + ‖x‖) ^ d‖ = C' * (1 + ‖x‖) ^ d :=
    Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (by positivity))
  rw [one_mul, hnorm]
  exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
theorem memLp_of_norm_le_pow_gaussianLocationMixture {p : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) (q : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin p) → E} (hf : Measurable f)
    {C : ℝ} {d : ℕ} (hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ d) :
    MemLp f q (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) :=
  memLp_add_smul_ofReal α₁ α₂
    (memLp_of_norm_le_pow_multivariateGaussian μ₁ S q hf.aestronglyMeasurable hbound)
    (memLp_of_norm_le_pow_multivariateGaussian μ₂ S q hf.aestronglyMeasurable hbound)
theorem integrable_prod_pow_sub_gaussianLocationMixture {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ c : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) (n : Fin p → ℕ) :
    Integrable (fun x ↦ ∏ i, (x i - c i) ^ n i) (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) :=
  integrable_gaussianLocationMixture α₁ α₂
    (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian μ₁ c S n)
    (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian μ₂ c S n)
@[simp] theorem map_affine_gaussianLocationMixture {p q : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (L : Matrix (Fin q) (Fin p) ℝ) (c : EuclideanSpace ℝ (Fin q)) :
    (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S).map (fun x ↦ L.toEuclideanLin x + c) =
      gaussianLocationMixture α₁ α₂ (L.toEuclideanLin μ₁ + c) (L.toEuclideanLin μ₂ + c)
        (L * S * Lᵀ) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ L.toEuclideanLin x + c) := by fun_prop
  rw [gaussianLocationMixture_def, Measure.map_add _ _ hm,
    Measure.map_smul, Measure.map_smul,
    TauCeti.Probability.map_affine_multivariateGaussian μ₁ hS L c,
    TauCeti.Probability.map_affine_multivariateGaussian μ₂ hS L c, gaussianLocationMixture_def]
  all_goals exact hm.aemeasurable
theorem gaussianLocationMixture_absolutelyContinuous_volume {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    gaussianLocationMixture α₁ α₂ μ₁ μ₂ S ≪ volume := by
  rw [gaussianLocationMixture_def]
  exact ((InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₁ hS).smul_left
    (ENNReal.ofReal α₁)).add_left
    ((InformationTheory.multivariateGaussian_absolutelyContinuous_volume μ₂ hS).smul_left
      (ENNReal.ofReal α₂))
theorem integral_id_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x, x ∂(gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) = α₁ • μ₁ + α₂ • μ₂ := by
  rw [integral_gaussianLocationMixture_of_integrable (f := fun x ↦ x) hα₁ hα₂
    IsGaussian.integrable_id IsGaussian.integrable_id,
    integral_id_multivariateGaussian, integral_id_multivariateGaussian]
theorem map_sub_mean_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S).map (fun x ↦ x - (α₁ • μ₁ + α₂ • μ₂)) =
      gaussianLocationMixture α₁ α₂ (-α₂ • (μ₂ - μ₁)) (α₁ • (μ₂ - μ₁)) S := by
  have hfn : (fun x : EuclideanSpace ℝ (Fin p) ↦ x - (α₁ • μ₁ + α₂ • μ₂)) =
      fun x ↦ (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x + (-(α₁ • μ₁ + α₂ • μ₂)) := by
    ext x i; simp [sub_eq_add_neg]
  have hm₁ : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin μ₁ + (-(α₁ • μ₁ + α₂ • μ₂)) =
      -α₂ • (μ₂ - μ₁) := by
    ext i; simp only [Matrix.toLpLin_one, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]; linear_combination -μ₁ i * hsum
  have hm₂ : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin μ₂ + (-(α₁ • μ₁ + α₂ • μ₂)) =
      α₁ • (μ₂ - μ₁) := by
    ext i; simp only [Matrix.toLpLin_one, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]; linear_combination -μ₂ i * hsum
  rw [hfn, map_affine_gaussianLocationMixture α₁ α₂ μ₁ μ₂ hS 1 (-(α₁ • μ₁ + α₂ • μ₂)), hm₁, hm₂]
  simp

/-! ### 2. Population and Sample Second and Third Central Moments -/

lemma vecMulVec_mulVec {m n k l : Type*} [Fintype k] [Fintype l]
    (A : Matrix m k ℝ) (B : Matrix n l ℝ) (u : k → ℝ) (v : l → ℝ) :
    Matrix.vecMulVec (A *ᵥ u) (B *ᵥ v) = A * Matrix.vecMulVec u v * Bᵀ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ y : l, ∑ x : k, (A i x * u x) * (B j y * v y)
      = ∑ y : l, ∑ x : k, A i x * (u x * v y) * B j y :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma norm_orthogonal_toEuclideanLin {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hov : (O.toEuclideanLin v).ofLp = O *ᵥ v.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) O v
    calc ⟪O.toEuclideanLin v, O.toEuclideanLin v⟫
        = (O *ᵥ v.ofLp) ⬝ᵥ (O *ᵥ v.ofLp) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hov i, mul_comm]
      _ = v.ofLp ⬝ᵥ (Oᵀ *ᵥ (O *ᵥ v.ofLp)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
      _ = ⟪v, v⟫ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private def matrixEntryCLM (m n : Type*) [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm A)

/-- Entrywise characterization of Bochner integrability for finite real matrices. -/
theorem integrable_matrix_iff {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {F : Ω → Matrix m n ℝ} :
    Integrable F μ ↔ ∀ i j, Integrable (fun ω ↦ F ω i j) μ := by
  classical
  constructor
  · exact fun hF i j ↦ (matrixEntryCLM m n i j).integrable_comp hF
  · intro h
    let E : m → n → Matrix m n ℝ := fun i j ↦ Matrix.of fun r s ↦ if i = r ∧ j = s then 1 else 0
    have hsum : F = fun ω ↦ ∑ i : m, ∑ j : n, (F ω i j) • E i j := by
      ext ω r s
      rw [Matrix.sum_apply, Fintype.sum_eq_single r, Matrix.sum_apply, Fintype.sum_eq_single s]
      · simp [E]
      · intro j hj
        suffices (F ω r j) • E r j r s = 0 by simpa [E] using this
        have hE : E r j r s = 0 := by simp [E, hj]
        simp [hE]
      · intro i hi; rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hE : E i j r s = 0 := by simp [E, hi]
        simp [hE]
    rw [hsum]
    exact integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (h i j).smul_const _

/-- Matrix entries commute with Bochner integration. -/
theorem integral_matrix_apply {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {F : Ω → Matrix m n ℝ} (hF : Integrable F μ) (i : m) (j : n) :
    (∫ ω, F ω ∂μ) i j = ∫ ω, F ω i j ∂μ :=
  ((matrixEntryCLM m n i j).integral_comp_comm hF).symm

private lemma integral_bilinear_matrix {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n]
    {μ : Measure Ω} {F : Ω → Matrix m n ℝ} (hF : Integrable F μ) (w : m → n → ℝ) :
    ∫ ω, (∑ i, ∑ j, w i j * F ω i j) ∂μ = ∑ i, ∑ j, w i j * (∫ ω, F ω ∂μ) i j := by
  have hentry := integrable_matrix_iff.mp hF
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hentry i j).const_mul (w i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hentry i j).const_mul (w i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_matrix_apply hF i j]

private lemma continuous_of_matrix_entries {X m n : Type*} [TopologicalSpace X]
    {F : X → Matrix m n ℝ} (h : ∀ i j, Continuous (fun x ↦ F x i j)) : Continuous F :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ h i j

/-- Population mean vector $\mathrm{E}[\mathbf{x}]$ of a measure on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def popMeanVec {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    EuclideanSpace ℝ (Fin p) := ∫ x, x ∂μ
theorem popMeanVec_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    popMeanVec μ = ∫ x, x ∂μ := rfl
@[simp, grind =] theorem popMeanVec_zero {p : ℕ} :
    popMeanVec (0 : Measure (EuclideanSpace ℝ (Fin p))) = 0 := by simp [popMeanVec_def]
@[simp, grind =] theorem popMeanVec_dirac {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) :
    popMeanVec (Measure.dirac a) = a := by simp [popMeanVec_def]
@[simp, grind =] theorem popMeanVec_multivariateGaussian {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    popMeanVec (multivariateGaussian m S) = m := integral_id_multivariateGaussian
theorem popMeanVec_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ) :
    popMeanVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) = α₁ • μ₁ + α₂ • μ₂ :=
  integral_id_gaussianLocationMixture hα₁ hα₂ μ₁ μ₂ S
theorem popMeanVec_gaussianLocationMixture_centered {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    popMeanVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) = 0 := by
  rw [popMeanVec_gaussianLocationMixture hα₁ hα₂]; ext i; simp [smul_eq_mul]; ring
@[simp, grind =] theorem popMeanVec_gaussianLocationMixture_centered_neg {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (h : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    popMeanVec (gaussianLocationMixture α₁ α₂ (-(α₂ • h)) (α₁ • h) S) = 0 := by
  simpa only [neg_smul] using popMeanVec_gaussianLocationMixture_centered hα₁ hα₂ h S
theorem map_sub_popMeanVec_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S).map
        (fun x ↦ x - popMeanVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)) =
      gaussianLocationMixture α₁ α₂ (-α₂ • (μ₂ - μ₁)) (α₁ • (μ₂ - μ₁)) S := by
  rw [popMeanVec_gaussianLocationMixture hα₁ hα₂]
  exact map_sub_mean_gaussianLocationMixture hsum μ₁ μ₂ hS

/-- Population second central moment matrix
$\mathbf{C}_2(\mu) :=
  \int (\mathbf{x} - \mathrm{E}[\mathbf{x}])(\mathbf{x} - \mathrm{E}[\mathbf{x}])^\top\,d\mu$. -/
noncomputable def popCovMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∫ x, Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp ∂μ
theorem popCovMatrix_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) : popCovMatrix μ =
    ∫ x, Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp ∂μ := rfl
theorem popCovMatrix_eq_covMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) : popCovMatrix μ = TauCeti.covMatrix μ := by
  have hcoord (i : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hmean (i : Fin p) : (popMeanVec μ) i = ∫ x, x i ∂μ :=
    eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
  have hc (i : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x i - (popMeanVec μ) i) 2 μ :=
    (hcoord i).sub (memLp_const _)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp) μ :=
    integrable_matrix_iff.mpr fun i j ↦ (hc i).integrable_mul (hc j)
  ext i j; rw [popCovMatrix_def, integral_matrix_apply hint i j, TauCeti.covMatrix_apply,
    covariance, ← hmean i, ← hmean j]; rfl
@[simp] theorem popCovMatrix_multivariateGaussian {p : ℕ} (m : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    popCovMatrix (multivariateGaussian m S) = S := by
  rw [popCovMatrix_eq_covMatrix _ IsGaussian.memLp_two_id,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS]
@[simp] theorem isSymm_popCovMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    (popCovMatrix μ).IsSymm := by
  by_cases hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp) μ
  · rw [Matrix.IsSymm.ext_iff]; intro i j
    rw [popCovMatrix_def, integral_matrix_apply hint j i, integral_matrix_apply hint i j]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · rw [popCovMatrix_def, integral_undef hint]; exact Matrix.isSymm_zero
theorem posSemidef_popCovMatrix {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    (popCovMatrix μ).PosSemidef := by
  by_cases hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp) μ
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_popCovMatrix μ)) fun v ↦ ?_
    have hquad : star v ⬝ᵥ (popCovMatrix μ *ᵥ v) = ∑ i, ∑ j, (v i * v j) *
        (∫ x, Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp ∂μ) i j := by
      rw [← popCovMatrix_def]; simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, ← integral_bilinear_matrix hint (fun i j ↦ v i * v j)]
    refine integral_nonneg fun x ↦ ?_
    have hsq : (∑ i, ∑ j, (v i * v j) *
        Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp i j) =
        (v ⬝ᵥ (x - popMeanVec μ).ofLp) ^ 2 := by
      simp only [Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq]; exact sq_nonneg _
  · rw [popCovMatrix_def, integral_undef hint]; exact Matrix.PosSemidef.zero

/-- Population third central moment (skewness) vector
$\mathbf{c}_3(\mu) :=
  \int \|\mathbf{x} - \mathrm{E}[\mathbf{x}]\|^2 (\mathbf{x} - \mathrm{E}[\mathbf{x}])\,d\mu$. -/
noncomputable def popThirdMomentVec {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    EuclideanSpace ℝ (Fin p) := ∫ x, ‖x - popMeanVec μ‖ ^ 2 • (x - popMeanVec μ) ∂μ
theorem popThirdMomentVec_def {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p))) :
    popThirdMomentVec μ = ∫ x, ‖x - popMeanVec μ‖ ^ 2 • (x - popMeanVec μ) ∂μ := rfl
@[simp, grind =] theorem popThirdMomentVec_zero {p : ℕ} :
    popThirdMomentVec (0 : Measure (EuclideanSpace ℝ (Fin p))) = 0 := by
  simp [popThirdMomentVec_def]
@[simp, grind =] theorem popThirdMomentVec_dirac {p : ℕ} (a : EuclideanSpace ℝ (Fin p)) :
    popThirdMomentVec (Measure.dirac a) = 0 := by simp [popThirdMomentVec_def]

theorem popMeanVec_map_affine {p q : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (L : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    popMeanVec (μ.map (fun x ↦ L.toEuclideanLin x + b)) = L.toEuclideanLin (popMeanVec μ) + b := by
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    L.toEuclideanLin.toContinuousLinearMap
  rw [popMeanVec_def, integral_map (by fun_prop) (by fun_prop)]
  calc ∫ x, (L.toEuclideanLin x + b) ∂μ
      = (∫ x, T (id x) ∂μ) + ∫ _, b ∂μ := integral_add (T.integrable_comp hμ) (integrable_const b)
    _ = L.toEuclideanLin (popMeanVec μ) + b := by
        rw [T.integral_comp_comm hμ, integral_const, probReal_univ, one_smul]; rfl
theorem popMeanVec_map_add {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (b : EuclideanSpace ℝ (Fin p)) :
    popMeanVec (μ.map (fun x ↦ x + b)) = popMeanVec μ + b := by
  simpa using popMeanVec_map_affine μ hμ 1 b
@[simp] theorem popCovMatrix_map_add {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (b : EuclideanSpace ℝ (Fin p)) :
    popCovMatrix (μ.map (fun x ↦ x + b)) = popCovMatrix μ := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin p) (Fin p) ℝ) :=
    TopologicalSpace.pseudoMetrizableSpace_pi
  rw [popCovMatrix_def, popMeanVec_map_add μ hμ b, integral_map (by fun_prop)
      ((continuous_of_matrix_entries fun i j ↦ by fun_prop).aestronglyMeasurable)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [add_sub_add_right_eq_sub]
theorem popCovMatrix_map_affine {p q : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (A : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    popCovMatrix (μ.map (fun x ↦ Aᵀ.toEuclideanLin x + b)) = Aᵀ * popCovMatrix μ * A := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin q) (Fin q) ℝ) :=
    TopologicalSpace.pseudoMetrizableSpace_pi
  have hcoord (i : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hc (i : Fin p) : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ x i - (popMeanVec μ) i) 2 μ :=
    (hcoord i).sub (memLp_const _)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp) μ :=
    integrable_matrix_iff.mpr fun i j ↦ (hc i).integrable_mul (hc j)
  have hint' : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
      Aᵀ * Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp * A) μ := by
    rw [integrable_matrix_iff]; intro r s; simp only [Matrix.mul_apply, Finset.sum_mul]
    exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _ ↦
      (((hc k).integrable_mul (hc l)).const_mul (Aᵀ r k)).mul_const (A l s)
  rw [popCovMatrix_def, popMeanVec_map_affine μ (hμ.integrable one_le_two) Aᵀ b,
    integral_map (by fun_prop)
      ((continuous_of_matrix_entries fun i j ↦ by fun_prop).aestronglyMeasurable)]
  have hrew : (fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec (Aᵀ.toEuclideanLin x + b - (Aᵀ.toEuclideanLin (popMeanVec μ) + b)).ofLp
          (Aᵀ.toEuclideanLin x + b - (Aᵀ.toEuclideanLin (popMeanVec μ) + b)).ofLp) =
      fun x ↦ Aᵀ * Matrix.vecMulVec (x - popMeanVec μ).ofLp (x - popMeanVec μ).ofLp * A := by
    ext x r s
    have hv : (Aᵀ.toEuclideanLin (x - popMeanVec μ)).ofLp = Aᵀ *ᵥ (x - popMeanVec μ).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) Aᵀ (x - popMeanVec μ)
    rw [add_sub_add_right_eq_sub, ← map_sub, hv, vecMulVec_mulVec, Matrix.transpose_transpose]
  rw [hrew]; ext r s; rw [integral_matrix_apply hint' r s]
  have hpt : (fun ω : EuclideanSpace ℝ (Fin p) ↦
        (Aᵀ * Matrix.vecMulVec (ω - popMeanVec μ).ofLp (ω - popMeanVec μ).ofLp * A) r s) =
      fun ω ↦ ∑ k, ∑ l, (Aᵀ r k * A l s) *
        Matrix.vecMulVec (ω - popMeanVec μ).ofLp (ω - popMeanVec μ).ofLp k l := by
    ext ω; simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)
  rw [hpt, integral_bilinear_matrix hint (fun k l ↦ Aᵀ r k * A l s), ← popCovMatrix_def]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
@[simp] theorem popThirdMomentVec_map_add {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) (b : EuclideanSpace ℝ (Fin p)) :
    popThirdMomentVec (μ.map (fun x ↦ x + b)) = popThirdMomentVec μ := by
  rw [popThirdMomentVec_def, popMeanVec_map_add μ hμ b, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [add_sub_add_right_eq_sub]
private lemma integral_orthogonal_comm {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (g : Ω → EuclideanSpace ℝ (Fin p)) :
    ∫ ω, O.toEuclideanLin (g ω) ∂μ = O.toEuclideanLin (∫ ω, g ω ∂μ) := by
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    O.toEuclideanLin.toContinuousLinearMap
  let Tinv : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Oᵀ.toEuclideanLin.toContinuousLinearMap
  by_cases hg : Integrable g μ
  · exact T.integral_comp_comm hg
  · have hnot : ¬ Integrable (fun ω ↦ O.toEuclideanLin (g ω)) μ := by
      intro hOg
      have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
      have hrec : g = fun ω ↦ Tinv (O.toEuclideanLin (g ω)) := by
        ext ω i
        have hcomp :
            Oᵀ.toEuclideanLin (O.toEuclideanLin (g ω)) = (Oᵀ * O).toEuclideanLin (g ω) := by
          simp [Matrix.toEuclideanLin]
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i) hcomp
        rw [hOtO, Matrix.toLpLin_one, LinearMap.id_apply] at hi
        exact hi.symm
      exact hg (hrec ▸ Tinv.integrable_comp hOg)
    rw [integral_undef hnot, integral_undef hg, map_zero]
theorem popThirdMomentVec_map_orthogonal {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    popThirdMomentVec (μ.map (fun x ↦ O.toEuclideanLin x)) =
      O.toEuclideanLin (popThirdMomentVec μ) := by
  have hm : popMeanVec (μ.map (fun x ↦ O.toEuclideanLin x)) =
      O.toEuclideanLin (popMeanVec μ) := by
    rw [popMeanVec_def, integral_map (by fun_prop) (by fun_prop)]
    exact integral_orthogonal_comm hO id
  rw [popThirdMomentVec_def, hm, integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun x : EuclideanSpace ℝ (Fin p) ↦
        ‖O.toEuclideanLin x - O.toEuclideanLin (popMeanVec μ)‖ ^ 2 •
          (O.toEuclideanLin x - O.toEuclideanLin (popMeanVec μ))) =
      fun x ↦ O.toEuclideanLin (‖x - popMeanVec μ‖ ^ 2 • (x - popMeanVec μ)) := by
    ext x i; rw [← map_sub, norm_orthogonal_toEuclideanLin hO, map_smul]
  rw [hrew]; exact integral_orthogonal_comm hO _
theorem popThirdMomentVec_map_orthogonal_add {p : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin p)))
    [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    popThirdMomentVec (μ.map (fun x ↦ O.toEuclideanLin x + b)) =
      O.toEuclideanLin (popThirdMomentVec μ) := by
  have hcomp : μ.map (fun x ↦ O.toEuclideanLin x + b) =
      (μ.map (fun x ↦ O.toEuclideanLin x)).map (fun y ↦ y + b) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  let T : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    O.toEuclideanLin.toContinuousLinearMap
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦ O.toEuclideanLin x) := T.measurable
  have hprob : IsProbabilityMeasure (μ.map (fun x ↦ O.toEuclideanLin x)) :=
    { measure_univ := by rw [Measure.map_apply hm MeasurableSet.univ]; simp }
  have hint_map : Integrable id (μ.map (fun x ↦ O.toEuclideanLin x)) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr (T.integrable_comp hμ)
  rw [hcomp, popThirdMomentVec_map_add _ hint_map b, popThirdMomentVec_map_orthogonal μ hO]

/-- Empirical mean vector $\bar{\mathbf{x}} := n^{-1} \sum_{i=1}^n \mathbf{x}_i$. -/
noncomputable def sampleMeanVec {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := (n : ℝ)⁻¹ • ∑ i : Fin n, x i
theorem sampleMeanVec_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleMeanVec x = (n : ℝ)⁻¹ • ∑ i : Fin n, x i := rfl
@[simp, grind =] theorem sampleMeanVec_apply {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (k : Fin p) : sampleMeanVec x k = (n : ℝ)⁻¹ * ∑ i : Fin n, x i k := by
  simp [sampleMeanVec_def, PiLp.smul_apply, smul_eq_mul]
theorem sampleMeanVec_affine {p q n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (L : Matrix (Fin q) (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin q)) :
    sampleMeanVec (fun i ↦ L.toEuclideanLin (x i) + b) =
      L.toEuclideanLin (sampleMeanVec x) + b := by
  have hn₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sampleMeanVec_def, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_add, ← map_smul, ← sampleMeanVec_def, ← Nat.cast_smul_eq_nsmul ℝ n b,
    smul_smul, inv_mul_cancel₀ hn₀, one_smul]
theorem sampleMeanVec_add_const {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin p)) :
    sampleMeanVec (fun i ↦ x i + b) = sampleMeanVec x + b := by
  simpa using sampleMeanVec_affine hn x 1 b
@[fun_prop] theorem continuous_sampleMeanVec {p n : ℕ} :
    Continuous
      (sampleMeanVec : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  unfold sampleMeanVec; fun_prop
@[fun_prop] theorem measurable_sampleMeanVec {p n : ℕ} :
    Measurable
      (sampleMeanVec : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :=
  continuous_sampleMeanVec.measurable

/-- Empirical second central moment matrix
$\hat{\mathbf{C}}_2(\mathbf{x}) :=
  n^{-1} \sum_{i=1}^n (\mathbf{x}_i - \bar{\mathbf{x}})(\mathbf{x}_i - \bar{\mathbf{x}})^\top$. -/
noncomputable def sampleCovMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    Matrix.vecMulVec (x i - sampleMeanVec x).ofLp (x i - sampleMeanVec x).ofLp
theorem sampleCovMatrix_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovMatrix x = (n : ℝ)⁻¹ • ∑ i : Fin n,
      Matrix.vecMulVec (x i - sampleMeanVec x).ofLp (x i - sampleMeanVec x).ofLp := rfl
@[simp] theorem isSymm_sampleCovMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovMatrix x).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro k l
  simp only [sampleCovMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
theorem posSemidef_sampleCovMatrix {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovMatrix x).PosSemidef := by
  rw [sampleCovMatrix_def]
  refine (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]; exact fun r s ↦ mul_comm _ _
  · have hsq : star v ⬝ᵥ (Matrix.vecMulVec (x i - sampleMeanVec x).ofLp
        (x i - sampleMeanVec x).ofLp *ᵥ v) = (v ⬝ᵥ (x i - sampleMeanVec x).ofLp) ^ 2 := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsq]; exact sq_nonneg _
theorem sampleCovMatrix_affine {p q n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (A : Matrix (Fin p) (Fin q) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i) + b) = Aᵀ * sampleCovMatrix x * A := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sampleCovMatrix_def]
  · have hmean := sampleMeanVec_affine (Nat.pos_of_ne_zero hn) x Aᵀ b
    have hterm (i : Fin n) :
        Matrix.vecMulVec
          (Aᵀ.toEuclideanLin (x i) + b - (Aᵀ.toEuclideanLin (sampleMeanVec x) + b)).ofLp
          (Aᵀ.toEuclideanLin (x i) + b - (Aᵀ.toEuclideanLin (sampleMeanVec x) + b)).ofLp =
        Aᵀ * Matrix.vecMulVec (x i - sampleMeanVec x).ofLp (x i - sampleMeanVec x).ofLp * A := by
      have hv : (Aᵀ.toEuclideanLin (x i - sampleMeanVec x)).ofLp =
          Aᵀ *ᵥ (x i - sampleMeanVec x).ofLp := by
        simpa only [Matrix.toLin'_apply] using
          Matrix.ofLp_toLpLin (p := 2) (q := 2) Aᵀ (x i - sampleMeanVec x)
      rw [add_sub_add_right_eq_sub, ← map_sub, hv, vecMulVec_mulVec, Matrix.transpose_transpose]
    rw [sampleCovMatrix_def, hmean, sampleCovMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; simp_rw [hterm]; ext r s
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
@[simp] theorem sampleCovMatrix_add_const {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    sampleCovMatrix (fun i ↦ x i + b) = sampleCovMatrix x := by
  simpa using sampleCovMatrix_affine x 1 b
@[fun_prop] theorem continuous_sampleCovMatrix {p n : ℕ} :
    Continuous
      (sampleCovMatrix : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ) := by
  refine continuous_of_matrix_entries fun r s ↦ ?_
  simp only [sampleCovMatrix_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  fun_prop
@[fun_prop] theorem measurable_sampleCovMatrix {p n : ℕ} :
    Measurable
      (sampleCovMatrix : (Fin n → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin p) ℝ) :=
  continuous_sampleCovMatrix.measurable

/-- Empirical third central moment (skewness) vector
$\hat{\mathbf{c}}_3(\mathbf{x}) :=
  n^{-1} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|^2 (\mathbf{x}_i - \bar{\mathbf{x}})$. -/
noncomputable def sampleThirdMomentVec {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, ‖x i - sampleMeanVec x‖ ^ 2 • (x i - sampleMeanVec x)
theorem sampleThirdMomentVec_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleThirdMomentVec x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, ‖x i - sampleMeanVec x‖ ^ 2 • (x i - sampleMeanVec x) := rfl
theorem sampleThirdMomentVec_orthogonal_add {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    sampleThirdMomentVec (fun i ↦ O.toEuclideanLin (x i) + b) =
      O.toEuclideanLin (sampleThirdMomentVec x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sampleThirdMomentVec_def]
  · have hmean := sampleMeanVec_affine (Nat.pos_of_ne_zero hn) x O b
    rw [sampleThirdMomentVec_def, hmean, sampleThirdMomentVec_def, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_sub_add_right_eq_sub, ← map_sub, norm_orthogonal_toEuclideanLin hO, map_smul]
theorem sampleThirdMomentVec_orthogonal {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    {O : Matrix (Fin p) (Fin p) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    sampleThirdMomentVec (fun i ↦ O.toEuclideanLin (x i)) =
      O.toEuclideanLin (sampleThirdMomentVec x) := by
  simpa using sampleThirdMomentVec_orthogonal_add x hO 0
@[simp] theorem sampleThirdMomentVec_add_const {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    sampleThirdMomentVec (fun i ↦ x i + b) = sampleThirdMomentVec x := by
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) ∈ Matrix.orthogonalGroup (Fin p) ℝ := by simp
  simpa using sampleThirdMomentVec_orthogonal_add x h1 b
@[fun_prop] theorem continuous_sampleThirdMomentVec {p n : ℕ} :
    Continuous
      (sampleThirdMomentVec : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) := by
  unfold sampleThirdMomentVec; fun_prop
@[fun_prop] theorem measurable_sampleThirdMomentVec {p n : ℕ} :
    Measurable
      (sampleThirdMomentVec : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)) :=
  continuous_sampleThirdMomentVec.measurable

end Papers.arxiv_2508_02412
