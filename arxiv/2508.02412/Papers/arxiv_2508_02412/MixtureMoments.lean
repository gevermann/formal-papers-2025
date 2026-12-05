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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2508_02412.GaussianStein
public import Papers.arxiv_2508_02412.MixtureBasic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Mixture Higher-Order Moments and Population Method-of-Moments Identification

This module formalizes univariate standardized normal mixture moments up to fourth order, all
second- through sixth-order centered covariance blocks of `(x, x ⊗ x, ‖x‖² • x)` under the
centered two-component Gaussian location mixture, and population method-of-moments recovery of the
within-group covariance matrix $\boldsymbol{\Sigma}$ and Fisher discriminant direction
$\boldsymbol{\theta}$ from $(\mathbf{C}_2, \mathbf{c}_3)$. It publicly re-exports
`Papers.arxiv-2508.02412.GaussianStein` and `Papers.arxiv-2508.02412.MixtureBasic`.

## Main declarations

* `gaussianRealLocationMixture`, `integral_id_gaussianRealLocationMixture_std`,
  `integral_sq_gaussianRealLocationMixture_std`,
  `integral_pow_three_gaussianRealLocationMixture_std`,
  `integral_pow_four_gaussianRealLocationMixture_std`: univariate standardized two-component
  Gaussian mixture and its first four moments.
* `cov_x`, `popCovMatrix_gaussianLocationMixture`,
  `popThirdMomentVec_gaussianLocationMixture_centered`, `popThirdMomentVec_gaussianLocationMixture`,
  `cov_x_kronecker`, `cov_x_normSq_smul`, `cov_kronecker_self`, `cov_kronecker_normSq_smul`,
  `cov_normSq_smul_self`: closed-form mixture moments and covariance blocks up to order six,
  together with `not_cov_normSq_smul_literal_gamma`.
* `momPopMatrix`, `momPopEstimator`, `norm_popThirdMomentVec_gaussianLocationMixture`,
  `norm_popThirdMomentVec_gaussianLocationMixture_pos`, `momPopMatrix_eq_cov`,
  `discriminantDir_eq_momPopEstimator`, `discriminantDir_eq_momPopEstimator_centered`: population
  method-of-moments identification of $\boldsymbol{\Sigma}$ and $\boldsymbol{\theta}$.

## Source correspondence

Formalizes Section 2, Section 6.4 (univariate
standardized moments), and Section 8.1 of Una Radojičić,
Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1`.

## Formalization Notes

In the displayed statement of `\label{lem:moment_gathering_lemma}` (`arXiv:2508.02412v1`,
Section 8.1, lines 903–904 of `main.tex`), the sixth-moment covariance block
$\mathrm{Cov}(\mathbf{x}\mathbf{x}^\top\mathbf{x})$ writes $\gamma = \alpha_1 - \alpha_2$ in place
of $\alpha_1^3 + \alpha_2^3 = 1 - 3\beta$ in the two terms
$4\beta\gamma\|\mathbf{h}\|^2\boldsymbol{\Sigma}\mathbf{h}\mathbf{h}^\top$ and
$4\beta\gamma\|\mathbf{h}\|^2\mathbf{h}\mathbf{h}^\top\boldsymbol{\Sigma}$ (inside
$4\{\cdots\}\boldsymbol{\Sigma}$), whereas the proof in lines 1026–1028 derives the factor
$1 - 3\beta$ in both places. Theorem `cov_normSq_smul_self` proves the identity with $1 - 3\beta$,
and `not_cov_normSq_smul_literal_gamma` verifies on a concrete two-dimensional positive-definite
instance satisfying all standing assumptions ($\alpha_1 = 3/4$, $\alpha_2 = 1/4$,
$\mathbf{h} = (1, 0)^\top$, $\boldsymbol{\Sigma} = \mathbf{I}_2$) that the literal
$\gamma$-substituted expression differs from $\mathrm{Cov}(\|\mathbf{x}\|^2\mathbf{x})$.
-/

@[expose] public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators ENNReal Kronecker Matrix.Norms.Elementwise NNReal RealInnerProductSpace
open scoped Papers.arxiv_2508_02412

/-! ### 1. Univariate Standardized Mixture Moments -/

/-- Univariate two-component Gaussian location mixture
$\alpha_1 \mathcal{N}(\mu_1, v) + \alpha_2 \mathcal{N}(\mu_2, v)$ on `ℝ`. -/
noncomputable def gaussianRealLocationMixture (α₁ α₂ μ₁ μ₂ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ENNReal.ofReal α₁ • gaussianReal μ₁ v + ENNReal.ofReal α₂ • gaussianReal μ₂ v
theorem gaussianRealLocationMixture_def (α₁ α₂ μ₁ μ₂ : ℝ) (v : ℝ≥0) :
    gaussianRealLocationMixture α₁ α₂ μ₁ μ₂ v =
      ENNReal.ofReal α₁ • gaussianReal μ₁ v + ENNReal.ofReal α₂ • gaussianReal μ₂ v := rfl
@[simp, grind =] theorem gaussianRealLocationMixture_apply (α₁ α₂ μ₁ μ₂ : ℝ) (v : ℝ≥0)
    (s : Set ℝ) : gaussianRealLocationMixture α₁ α₂ μ₁ μ₂ v s =
      ENNReal.ofReal α₁ * gaussianReal μ₁ v s + ENNReal.ofReal α₂ * gaussianReal μ₂ v s := by
  simp [gaussianRealLocationMixture_def]

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  have hLp : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal m v) :=
    memLp_id_gaussianReal' (μ := m) (v := v) (k : ℝ≥0) ENNReal.coe_ne_top
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h0 : MemLp (fun x : ℝ ↦ |x| ^ k) (((k : ℝ≥0) : ℝ≥0∞) / k) (gaussianReal m v) := by
      simpa using hLp.norm_rpow_div (k : ℝ≥0)
    have hdiv : (((k : ℝ≥0) : ℝ≥0∞) / k) = 1 :=
      ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)
    rw [hdiv] at h0
    exact (memLp_one_iff_integrable.mp h0).mono (by fun_prop) (.of_forall fun x ↦ by simp)

private lemma integral_gaussianRealLocationMixture_pow {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (μ₁ μ₂ : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, x ^ k ∂(gaussianRealLocationMixture α₁ α₂ μ₁ μ₂ v) =
      α₁ * (∫ x, x ^ k ∂(gaussianReal μ₁ v)) + α₂ * (∫ x, x ^ k ∂(gaussianReal μ₂ v)) := by
  have hf₁ := integrable_pow_gaussianReal μ₁ v k; have hf₂ := integrable_pow_gaussianReal μ₂ v k
  rw [gaussianRealLocationMixture_def, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hα₁, ENNReal.toReal_ofReal hα₂, smul_eq_mul, smul_eq_mul]

private lemma integral_pow_three_gaussianReal_one (m : ℝ) :
    ∫ x, x ^ 3 ∂(gaussianReal m 1) = 3 * m + m ^ 3 := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun z ↦ m + z) := by
    simpa [add_comm] using (gaussianReal_map_const_add (μ := 0) (v := 1) m).symm
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun z : ℝ ↦ (m + z) ^ 3) =
      fun z ↦ (m ^ 3 + 3 * m ^ 2 * z) + (3 * m * z ^ 2 + z ^ 3) := by ext z; ring
  have hz1 := integrable_pow_gaussianReal 0 1 1; have hz2 := integrable_pow_gaussianReal 0 1 2
  have hz3 := integrable_pow_gaussianReal 0 1 3
  have hi1 : Integrable (fun z : ℝ ↦ 3 * m ^ 2 * z) (gaussianReal 0 1) := by
    simpa [pow_one] using hz1.const_mul (3 * m ^ 2)
  have hi2 : Integrable (fun z : ℝ ↦ 3 * m * z ^ 2) (gaussianReal 0 1) := hz2.const_mul (3 * m)
  change ∫ z : ℝ, (m + z) ^ 3 ∂(gaussianReal 0 1) = _
  rw [show (fun z : ℝ ↦ (m + z) ^ 3) =
      fun z ↦ (m ^ 3 + 3 * m ^ 2 * z) + (3 * m * z ^ 2 + z ^ 3) from hrew]
  have hadd1 : Integrable (fun z : ℝ ↦ m ^ 3 + 3 * m ^ 2 * z) (gaussianReal 0 1) :=
    (integrable_const _).add hi1
  have hadd2 : Integrable (fun z : ℝ ↦ 3 * m * z ^ 2 + z ^ 3) (gaussianReal 0 1) := hi2.add hz3
  change ∫ z : ℝ, (fun z ↦ m ^ 3 + 3 * m ^ 2 * z) z +
      (fun z ↦ 3 * m * z ^ 2 + z ^ 3) z ∂(gaussianReal 0 1) = _
  rw [integral_add hadd1 hadd2]
  have h1 : ∫ z : ℝ, (m ^ 3 + 3 * m ^ 2 * z) ∂(gaussianReal 0 1) =
      (∫ _ : ℝ, m ^ 3 ∂(gaussianReal 0 1)) + ∫ z : ℝ, 3 * m ^ 2 * z ∂(gaussianReal 0 1) :=
    integral_add (integrable_const _) hi1
  have h2 : ∫ z : ℝ, (3 * m * z ^ 2 + z ^ 3) ∂(gaussianReal 0 1) =
      (∫ z : ℝ, 3 * m * z ^ 2 ∂(gaussianReal 0 1)) + ∫ z : ℝ, z ^ 3 ∂(gaussianReal 0 1) :=
    integral_add hi2 hz3
  rw [h1, h2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  have hod3 : ∫ z : ℝ, z ^ 3 ∂(gaussianReal 0 1) = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  rw [hod3]; norm_num; ring

private lemma integral_pow_four_gaussianReal_one (m : ℝ) :
    ∫ x, x ^ 4 ∂(gaussianReal m 1) = m ^ 4 + 6 * m ^ 2 + 3 := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun z ↦ m + z) := by
    simpa [add_comm] using (gaussianReal_map_const_add (μ := 0) (v := 1) m).symm
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  have hrew : (fun z : ℝ ↦ (m + z) ^ 4) =
      fun z ↦ ((m ^ 4 + 4 * m ^ 3 * z) + 6 * m ^ 2 * z ^ 2) + (4 * m * z ^ 3 + z ^ 4) := by
    ext z; ring
  have hz1 := integrable_pow_gaussianReal 0 1 1; have hz2 := integrable_pow_gaussianReal 0 1 2
  have hz3 := integrable_pow_gaussianReal 0 1 3; have hz4 := integrable_pow_gaussianReal 0 1 4
  have hi1 : Integrable (fun z : ℝ ↦ 4 * m ^ 3 * z) (gaussianReal 0 1) := by
    simpa [pow_one] using hz1.const_mul (4 * m ^ 3)
  have hi2 : Integrable (fun z : ℝ ↦ 6 * m ^ 2 * z ^ 2) (gaussianReal 0 1) :=
    hz2.const_mul (6 * m ^ 2)
  have hi3 : Integrable (fun z : ℝ ↦ 4 * m * z ^ 3) (gaussianReal 0 1) := hz3.const_mul (4 * m)
  change ∫ z : ℝ, (m + z) ^ 4 ∂(gaussianReal 0 1) = _
  rw [show (fun z : ℝ ↦ (m + z) ^ 4) =
      fun z ↦ ((m ^ 4 + 4 * m ^ 3 * z) + 6 * m ^ 2 * z ^ 2) + (4 * m * z ^ 3 + z ^ 4) from hrew]
  have hadd12 : Integrable (fun z : ℝ ↦ (m ^ 4 + 4 * m ^ 3 * z) + 6 * m ^ 2 * z ^ 2)
      (gaussianReal 0 1) := ((integrable_const _).add hi1).add hi2
  have hadd34 : Integrable (fun z : ℝ ↦ 4 * m * z ^ 3 + z ^ 4) (gaussianReal 0 1) := hi3.add hz4
  change ∫ z : ℝ, (fun z ↦ (m ^ 4 + 4 * m ^ 3 * z) + 6 * m ^ 2 * z ^ 2) z +
      (fun z ↦ 4 * m * z ^ 3 + z ^ 4) z ∂(gaussianReal 0 1) = _
  rw [integral_add hadd12 hadd34]
  have h12 : ∫ z : ℝ, ((m ^ 4 + 4 * m ^ 3 * z) + 6 * m ^ 2 * z ^ 2) ∂(gaussianReal 0 1) =
      (∫ z : ℝ, (m ^ 4 + 4 * m ^ 3 * z) ∂(gaussianReal 0 1)) +
        ∫ z : ℝ, 6 * m ^ 2 * z ^ 2 ∂(gaussianReal 0 1) :=
    integral_add ((integrable_const _).add hi1) hi2
  have h1 : ∫ z : ℝ, (m ^ 4 + 4 * m ^ 3 * z) ∂(gaussianReal 0 1) =
      (∫ _ : ℝ, m ^ 4 ∂(gaussianReal 0 1)) + ∫ z : ℝ, 4 * m ^ 3 * z ∂(gaussianReal 0 1) :=
    integral_add (integrable_const _) hi1
  have h34 : ∫ z : ℝ, (4 * m * z ^ 3 + z ^ 4) ∂(gaussianReal 0 1) =
      (∫ z : ℝ, 4 * m * z ^ 3 ∂(gaussianReal 0 1)) + ∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1) :=
    integral_add hi3 hz4
  rw [h12, h1, h34, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal 0 1]
  have hod3 : ∫ z : ℝ, z ^ 3 ∂(gaussianReal 0 1) = 0 := by
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
  have hev4 : ∫ z : ℝ, z ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [hod3, hev4]; norm_num

/-- First moment $\mathrm{E}[X_1] = 0$ of the standardized univariate normal mixture
$\alpha_1 \mathcal{N}(-\alpha_2 \sqrt{\tau}, 1) + \alpha_2 \mathcal{N}(\alpha_1 \sqrt{\tau}, 1)$. -/
theorem integral_id_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    ∫ x, x ∂(gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1) = 0 := by
  simpa [pow_one, integral_id_gaussianReal] using
    (integral_gaussianRealLocationMixture_pow hα₁ hα₂ (-α₂ * √τ) (α₁ * √τ) 1 1).trans (by
      simp [pow_one, integral_id_gaussianReal]; ring)

/-- Second moment $\mathrm{E}[X_1^2] = 1 + \beta \tau$ of the standardized univariate normal
mixture for $\tau \ge 0$. -/
theorem integral_sq_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hτ : 0 ≤ τ) :
    ∫ x, x ^ 2 ∂(gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1) =
      1 + mixtureBeta α₁ α₂ * τ := by
  rw [integral_gaussianRealLocationMixture_pow hα₁ hα₂ _ _ 1 2,
    TauCeti.Probability.integral_sq_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal,
    NNReal.coe_one, mul_pow, mul_pow, Real.sq_sqrt hτ, mixtureBeta_def]
  linear_combination (1 + α₁ * α₂ * τ) * hsum

/-- Third moment $\mathrm{E}[X_1^3] = \beta \gamma \tau^{3/2}$ of the standardized univariate
normal mixture for $\tau \ge 0$. -/
theorem integral_pow_three_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hτ : 0 ≤ τ) :
    ∫ x, x ^ 3 ∂(gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1) =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * τ ^ ((3 : ℝ) / 2) := by
  rw [integral_gaussianRealLocationMixture_pow hα₁ hα₂ _ _ 1 3,
    integral_pow_three_gaussianReal_one, integral_pow_three_gaussianReal_one]
  have htau : √τ ^ 3 = τ ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (τ ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hτ]; norm_num
  have halg : α₁ * (3 * (-α₂ * √τ) + (-α₂ * √τ) ^ 3) + α₂ * (3 * (α₁ * √τ) + (α₁ * √τ) ^ 3) =
      (α₁ * (-α₂) ^ 3 + α₂ * α₁ ^ 3) * √τ ^ 3 := by ring
  rw [halg, mul_neg_pow_three_add_mul_pow_three hsum, htau]

/-- Fourth moment $\mathrm{E}[X_1^4] = \beta(1 - 3\beta)\tau^2 + 6\beta\tau + 3$ of the
standardized univariate normal mixture for $\tau \ge 0$. -/
theorem integral_pow_four_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hτ : 0 ≤ τ) :
    ∫ x, x ^ 4 ∂(gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1) =
      mixtureBeta α₁ α₂ * (1 - 3 * mixtureBeta α₁ α₂) * τ ^ 2 +
        6 * mixtureBeta α₁ α₂ * τ + 3 := by
  rw [integral_gaussianRealLocationMixture_pow hα₁ hα₂ _ _ 1 4,
    integral_pow_four_gaussianReal_one, integral_pow_four_gaussianReal_one]
  have hsqrt4 : √τ ^ 4 = τ ^ 2 := by
    calc √τ ^ 4 = (√τ ^ 2) ^ 2 := by ring
      _ = τ ^ 2 := by rw [Real.sq_sqrt hτ]
  have hexp : α₁ * ((-α₂ * √τ) ^ 4 + 6 * (-α₂ * √τ) ^ 2 + 3) +
        α₂ * ((α₁ * √τ) ^ 4 + 6 * (α₁ * √τ) ^ 2 + 3) =
      α₁ * α₂ * (α₁ ^ 3 + α₂ ^ 3) * √τ ^ 4 + 6 * α₁ * α₂ * (α₁ + α₂) * √τ ^ 2 +
        3 * (α₁ + α₂) := by ring
  rw [hexp, pow_three_add_pow_three_eq_one_sub_three_mixtureBeta hsum, hsum, Real.sq_sqrt hτ,
    hsqrt4, mixtureBeta_def]; ring

/-! ### 2. Centered Mixture Moments and Covariances up to Order Six -/

private lemma integral_vecMulVec_sub_eq {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : Ω → m → ℝ} {v : Ω → n → ℝ} {mu : m → ℝ} {mv : n → ℝ}
    (hu : ∀ i, Integrable (fun ω ↦ u ω i) μ) (hv : ∀ j, Integrable (fun ω ↦ v ω j) μ)
    (huv : ∀ i j, Integrable (fun ω ↦ u ω i * v ω j) μ)
    (hmu : ∀ i, ∫ ω, u ω i ∂μ = mu i) (hmv : ∀ j, ∫ ω, v ω j ∂μ = mv j) :
    ∫ ω, Matrix.vecMulVec (u ω - mu) (v ω - mv) ∂μ =
      (∫ ω, Matrix.vecMulVec (u ω) (v ω) ∂μ) - Matrix.vecMulVec mu mv := by
  have hint_sub : Integrable (fun ω ↦ Matrix.vecMulVec (u ω - mu) (v ω - mv)) μ := by
    rw [integrable_matrix_iff]; intro i j
    have hrew : (fun ω ↦ Matrix.vecMulVec (u ω - mu) (v ω - mv) i j) =
        fun ω ↦ ((u ω i * v ω j - u ω i * mv j) - mu i * v ω j) + mu i * mv j := by
      ext ω; simp [Matrix.vecMulVec_apply]; ring
    rw [hrew]
    exact (((huv i j).sub ((hu i).mul_const (mv j))).sub ((hv j).const_mul (mu i))).add
      (integrable_const _)
  have hint_raw : Integrable (fun ω ↦ Matrix.vecMulVec (u ω) (v ω)) μ :=
    integrable_matrix_iff.mpr huv
  ext i j
  rw [integral_matrix_apply hint_sub i j, Matrix.sub_apply, integral_matrix_apply hint_raw i j,
    Matrix.vecMulVec_apply]
  have h1 : Integrable (fun ω ↦ u ω i * v ω j - u ω i * mv j) μ :=
    (huv i j).sub ((hu i).mul_const (mv j))
  have h2 : Integrable (fun ω ↦ (u ω i * v ω j - u ω i * mv j) - mu i * v ω j) μ :=
    h1.sub ((hv j).const_mul (mu i))
  have hrew : (fun ω ↦ Matrix.vecMulVec (u ω - mu) (v ω - mv) i j) =
      fun ω ↦ ((fun ω ↦ (u ω i * v ω j - u ω i * mv j) - mu i * v ω j) ω) + mu i * mv j := by
    ext ω; simp [Matrix.vecMulVec_apply]; ring
  rw [hrew, integral_add h2 (integrable_const _)]
  have hsub2 : ∫ ω, (u ω i * v ω j - u ω i * mv j) - mu i * v ω j ∂μ =
      (∫ ω, u ω i * v ω j - u ω i * mv j ∂μ) - ∫ ω, mu i * v ω j ∂μ :=
    integral_sub h1 ((hv j).const_mul (mu i))
  have hsub1 : ∫ ω, u ω i * v ω j - u ω i * mv j ∂μ =
      (∫ ω, u ω i * v ω j ∂μ) - ∫ ω, u ω i * mv j ∂μ :=
    integral_sub (huv i j) ((hu i).mul_const (mv j))
  rw [hsub2, hsub1, integral_mul_const, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hmu i, hmv j]
  simp only [Matrix.vecMulVec_apply]; ring

private lemma integral_matrix_gaussianLocationMixture_apply {p : ℕ} {m n : Type*}
    [Fintype m] [Fintype n] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    {F : EuclideanSpace ℝ (Fin p) → Matrix m n ℝ}
    (h₁ : ∀ i j, Integrable (fun x ↦ F x i j) (multivariateGaussian μ₁ S))
    (h₂ : ∀ i j, Integrable (fun x ↦ F x i j) (multivariateGaussian μ₂ S)) (i : m) (j : n) :
    (∫ x, F x ∂(gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)) i j =
      α₁ * (∫ x, F x i j ∂(multivariateGaussian μ₁ S)) +
        α₂ * (∫ x, F x i j ∂(multivariateGaussian μ₂ S)) := by
  have hF₁ := integrable_matrix_iff.mpr h₁; have hF₂ := integrable_matrix_iff.mpr h₂
  rw [integral_gaussianLocationMixture_of_integrable hα₁ hα₂ hF₁ hF₂, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, integral_matrix_apply hF₁, integral_matrix_apply hF₂,
    smul_eq_mul, smul_eq_mul]

/-- Covariance matrix $\mathrm{Cov}(\mathbf{x}) =
\boldsymbol{\Sigma} + \beta \mathbf{h}\mathbf{h}^\top$ of the centered two-component Gaussian
location mixture. -/
theorem cov_x {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      S + mixtureBeta α₁ α₂ • Matrix.vecMulVec h.ofLp h.ofLp := by
  rw [popCovMatrix_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂]
  simp only [sub_zero]; ext i j
  have hint (μ : EuclideanSpace ℝ (Fin p)) (r s : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Matrix.vecMulVec x.ofLp x.ofLp r s)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S (MvPolynomial.X r * MvPolynomial.X s)
      fun x ↦ by simp [Matrix.vecMulVec_apply]
  rw [integral_matrix_gaussianLocationMixture_apply hα₁ hα₂ (hint _) (hint _) i j]
  simp only [Matrix.vecMulVec_apply, integral_mul_eval_multivariateGaussian _ hS,
    PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, mixtureBeta_def]
  linear_combination (S i j + α₁ * α₂ * h i * h j) * hsum

/-- Population covariance matrix of a general two-component Gaussian location mixture
`gaussianLocationMixture α₁ α₂ μ₁ μ₂ S` with separation `μ₂ - μ₁`. -/
theorem popCovMatrix_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    popCovMatrix (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) =
      S + mixtureBeta α₁ α₂ • Matrix.vecMulVec (μ₂ - μ₁).ofLp (μ₂ - μ₁).ofLp := by
  let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  have hint : Integrable id μ_mix :=
    (memLp_id_gaussianLocationMixture α₁ α₂ μ₁ μ₂ S 1).integrable le_rfl
  have hshift := map_sub_popMeanVec_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS
  have hadd : μ_mix.map (fun x ↦ x + (-popMeanVec μ_mix)) =
      gaussianLocationMixture α₁ α₂ (-α₂ • (μ₂ - μ₁)) (α₁ • (μ₂ - μ₁)) S := by
    simpa [sub_eq_add_neg] using hshift
  rw [← popCovMatrix_map_add μ_mix hint (-popMeanVec μ_mix), hadd,
    cov_x hα₁ hα₂ hsum (μ₂ - μ₁) hS]

/-- Population third central moment vector $\mathbf{c}_3 = \beta \gamma \|\mathbf{h}\|^2 \mathbf{h}$
of the centered two-component Gaussian location mixture. -/
theorem popThirdMomentVec_gaussianLocationMixture_centered {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h := by
  rw [popThirdMomentVec_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂]
  simp only [sub_zero]
  have hint (μ : EuclideanSpace ℝ (Fin p)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2 • x) (multivariateGaussian μ S) := by
    refine memLp_one_iff_integrable.mp (memLp_of_norm_le_pow_multivariateGaussian μ S 1
      (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (d := 3) fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x‖), one_mul]
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x; nlinarith
  rw [integral_gaussianLocationMixture_of_integrable hα₁ hα₂ (hint _) (hint _)]; ext j
  have hcoord (μ : EuclideanSpace ℝ (Fin p)) :
      (∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 2 • x ∂(multivariateGaussian μ S)) j =
        ∫ x : EuclideanSpace ℝ (Fin p), ‖x‖ ^ 2 * x j ∂(multivariateGaussian μ S) := by
    simpa [PiLp.smul_apply, smul_eq_mul] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hint μ)).symm
  have hneg : (S *ᵥ (-α₂ • h).ofLp) j = -α₂ * (S *ᵥ h.ofLp) j := by
    change (S *ᵥ (-α₂ • h.ofLp)) j = _; rw [Matrix.mulVec_smul]; simp
  have hpos : (S *ᵥ (α₁ • h).ofLp) j = α₁ * (S *ᵥ h.ofLp) j := by
    change (S *ᵥ (α₁ • h.ofLp)) j = _; rw [Matrix.mulVec_smul]; simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoord,
    integral_norm_sq_mul_eval_multivariateGaussian _ hS, norm_neg, norm_smul,
    Real.norm_of_nonneg hα₁, Real.norm_of_nonneg hα₂, mul_pow, hneg, hpos]
  linear_combination (‖h‖ ^ 2 * h j) * mul_neg_pow_three_add_mul_pow_three hsum

/-- Population third central moment vector
$\mathbf{c}_3 = \beta \gamma \|\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1\|^2
(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ of a general two-component Gaussian location mixture. -/
theorem popThirdMomentVec_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖μ₂ - μ₁‖ ^ 2) • (μ₂ - μ₁) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  have hint : Integrable id μ_mix :=
    (memLp_id_gaussianLocationMixture α₁ α₂ μ₁ μ₂ S 1).integrable le_rfl
  have hadd : μ_mix.map (fun x ↦ x + (-popMeanVec μ_mix)) =
      gaussianLocationMixture α₁ α₂ (-α₂ • (μ₂ - μ₁)) (α₁ • (μ₂ - μ₁)) S := by
    simpa [sub_eq_add_neg] using map_sub_popMeanVec_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS
  rw [← popThirdMomentVec_map_add μ_mix hint (-popMeanVec μ_mix), hadd,
    popThirdMomentVec_gaussianLocationMixture_centered hα₁ hα₂ hsum (μ₂ - μ₁) hS]

/-- Cross-covariance
$\mathrm{Cov}(\mathbf{x}, \mathbf{x} \otimes \mathbf{x}) =
\beta \gamma \mathbf{h}(\mathbf{h} \otimes \mathbf{h})^\top$ under the centered Gaussian location
mixture. -/
theorem cov_x_kronecker {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ x, Matrix.vecMulVec x.ofLp (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂) •
        Matrix.vecMulVec h.ofLp (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) := by
  have hint (μ : EuclideanSpace ℝ (Fin p)) (i : Fin p) (kl : Fin p × Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec x.ofLp (fun rs : Fin p × Fin p ↦ x rs.1 * x rs.2) i kl)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S
      (MvPolynomial.X i * (MvPolynomial.X kl.1 * MvPolynomial.X kl.2))
      fun x ↦ by simp [Matrix.vecMulVec_apply]
  ext i ⟨k, l⟩
  rw [integral_matrix_gaussianLocationMixture_apply hα₁ hα₂ (hint _) (hint _) i (k, l)]
  simp only [Matrix.vecMulVec_apply, integral_mul_three_multivariateGaussian _ hS,
    PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  linear_combination (h i * h k * h l) * mul_neg_pow_three_add_mul_pow_three hsum

/-- Cross-covariance
$\mathrm{Cov}(\mathbf{x}, \|\mathbf{x}\|^2 \mathbf{x}) =
\mathrm{E}[\mathbf{x}(\|\mathbf{x}\|^2\mathbf{x})^\top]$ under the centered Gaussian location
mixture. -/
theorem cov_x_normSq_smul {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ x, Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      S.trace • S + (2 : ℝ) • (S * S) +
        (2 * mixtureBeta α₁ α₂) • (Matrix.vecMulVec h.ofLp h.ofLp * S) +
        (2 * mixtureBeta α₁ α₂) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
        (mixtureBeta α₁ α₂ * ‖h‖ ^ 2) • S +
        (mixtureBeta α₁ α₂ * S.trace) • Matrix.vecMulVec h.ofLp h.ofLp +
        (mixtureBeta α₁ α₂ * (1 - 3 * mixtureBeta α₁ α₂) * ‖h‖ ^ 2) •
          Matrix.vecMulVec h.ofLp h.ofLp := by
  have hint (μ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ Matrix.vecMulVec x.ofLp (‖x‖ ^ 2 • x).ofLp i j)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S (MvPolynomial.X i * (normSqMvPoly p * MvPolynomial.X j))
      fun x ↦ by simp [Matrix.vecMulVec_apply, eval_normSqMvPoly]
  have hvec (c : ℝ) : Matrix.vecMulVec (c • h).ofLp (c • h).ofLp =
      c ^ 2 • Matrix.vecMulVec h.ofLp h.ofLp := by
    ext r s; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring
  ext i j; rw [integral_matrix_gaussianLocationMixture_apply hα₁ hα₂ (hint _) (hint _) i j]
  have hneg : -α₂ • h = (-α₂) • h := by ext r; simp
  rw [hneg]
  simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    integral_norm_sq_mul_mul_multivariateGaussian _ hS, hvec, norm_smul, Real.norm_eq_abs,
    sq_abs, mul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, sq S]
  have hc3 := pow_three_add_pow_three_eq_one_sub_three_mixtureBeta hsum
  rw [mixtureBeta_def] at hc3 ⊢
  linear_combination
    (S.trace * S i j + 2 * (S * S) i j +
        (2 * (Matrix.vecMulVec h.ofLp h.ofLp * S) i j +
          2 * (S * Matrix.vecMulVec h.ofLp h.ofLp) i j + ‖h‖ ^ 2 * S i j +
          S.trace * (h i * h j)) * (α₁ * α₂)) * hsum +
      (α₁ * α₂ * ‖h‖ ^ 2 * (h i * h j)) * hc3

private lemma integral_kronecker_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2)
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      fun kl ↦ S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hint_kl (kl : Fin p × Fin p) :
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ y kl.1 * y kl.2) μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun y ↦ by simp)
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun y ↦ by simp)
  ext kl
  rw [MeasureTheory.eval_integral hint_kl kl, integral_gaussianLocationMixture_of_integrable hα₁ hα₂
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun y ↦ by simp)
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun y ↦ by simp)]
  simp only [integral_mul_eval_multivariateGaussian _ hS, PiLp.smul_apply, smul_eq_mul,
    mixtureBeta_def]
  linear_combination (S kl.1 kl.2 + α₁ * α₂ * h kl.1 * h kl.2) * hsum

/-- Centered covariance matrix
$\mathrm{Cov}(\mathbf{x} \otimes \mathbf{x}) = (\mathbf{I}_{p^2} + \mathbf{K}_{p,p})
(\boldsymbol{\Sigma} \otimes \boldsymbol{\Sigma} +
\beta \mathbf{h}\mathbf{h}^\top \otimes \boldsymbol{\Sigma} +
\beta \boldsymbol{\Sigma} \otimes \mathbf{h}\mathbf{h}^\top) +
\beta(1 - 4\beta)(\mathbf{h}\mathbf{h}^\top \otimes \mathbf{h}\mathbf{h}^\top)$
under the centered Gaussian location mixture. -/
theorem cov_kronecker_self {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ x, Matrix.vecMulVec
        ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
          ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2)
            ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
          ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2)
            ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (1 + Matrix.kroneckerComm ℝ (Fin p) (Fin p)) *
        (S ⊗ₖ S + mixtureBeta α₁ α₂ • (Matrix.vecMulVec h.ofLp h.ofLp ⊗ₖ S) +
          mixtureBeta α₁ α₂ • (S ⊗ₖ Matrix.vecMulVec h.ofLp h.ofLp)) +
        (mixtureBeta α₁ α₂ * (1 - 4 * mixtureBeta α₁ α₂)) •
          (Matrix.vecMulVec h.ofLp h.ofLp ⊗ₖ Matrix.vecMulVec h.ofLp h.ofLp) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hmean := integral_kronecker_gaussianLocationMixture hα₁ hα₂ hsum h hS
  have hu (kl : Fin p × Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ x kl.1 * x kl.2) μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun x ↦ by simp)
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun x ↦ by simp)
  have huv_comp (μ : EuclideanSpace ℝ (Fin p)) (ij kl : Fin p × Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x ij.1 * x ij.2) * (x kl.1 * x kl.2))
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S
      ((MvPolynomial.X ij.1 * MvPolynomial.X ij.2) * (MvPolynomial.X kl.1 * MvPolynomial.X kl.2))
      fun x ↦ by simp
  have huv (ij kl : Fin p × Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x ij.1 * x ij.2) * (x kl.1 * x kl.2))
        μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂ (huv_comp _ ij kl) (huv_comp _ ij kl)
  have hmu (kl : Fin p × Fin p) :
      ∫ x, x kl.1 * x kl.2 ∂μ_mix = S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2) := by
    have h0 := congrFun hmean kl; rwa [MeasureTheory.eval_integral hu kl] at h0
  have hsub : ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix)
      ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix) ∂μ_mix =
      (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
          (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) ∂μ_mix) -
        Matrix.vecMulVec (fun kl ↦ S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2))
          (fun kl ↦ S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2)) := by
    rw [hmean]; exact integral_vecMulVec_sub_eq hu hu huv hmu hmu
  change ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix)
      ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix) ∂μ_mix = _
  rw [hsub]; ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.sub_apply]
  have hint_raw : (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
        (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) ∂μ_mix) (i, j) (k, l) =
      α₁ * ∫ x, (x i * x j) * (x k * x l) ∂(multivariateGaussian (-α₂ • h) S) +
        α₂ * ∫ x, (x i * x j) * (x k * x l) ∂(multivariateGaussian (α₁ • h) S) := by
    have h1 := integral_matrix_gaussianLocationMixture_apply
      (F := fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
          (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2))
      hα₁ hα₂ (huv_comp (-α₂ • h)) (huv_comp (α₁ • h)) (i, j) (k, l)
    simpa only [Matrix.vecMulVec_apply] using h1
  rw [hint_raw, Matrix.add_mul, one_mul, Matrix.kroneckerComm_mul]
  simp only [Matrix.vecMulVec_apply, integral_mul_four_multivariateGaussian _ hS,
    PiLp.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id_eq, Matrix.smul_apply, Matrix.kroneckerMap_apply]
  have hc3 := pow_three_add_pow_three_eq_one_sub_three_mixtureBeta hsum
  rw [mixtureBeta_def] at hc3 ⊢
  linear_combination
    (S i j * S k l + S i k * S j l + S i l * S j k +
        α₁ * α₂ * (S i j * h k * h l + S i k * h j * h l + S i l * h j * h k +
          S j k * h i * h l + S j l * h i * h k + S k l * h i * h j)) * hsum +
      (α₁ * α₂ * h i * h j * h k * h l) * hc3

/-- Centered cross-covariance matrix
$\mathrm{Cov}(\mathbf{x} \otimes \mathbf{x}, \|\mathbf{x}\|^2\mathbf{x})$ under the centered
Gaussian location mixture. -/
theorem cov_kronecker_normSq_smul {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ x, Matrix.vecMulVec
        ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
          ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2)
            ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        (‖x‖ ^ 2 • x -
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)).ofLp
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ *
          (S.trace + (1 - 3 * mixtureBeta α₁ α₂) * ‖h‖ ^ 2)) •
          Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) h.ofLp +
        (2 * mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂) •
          (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ S + S ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
            Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) h.ofLp) +
        (2 * mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂) •
          (Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) h.ofLp * S) +
        (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) •
          Matrix.of (fun (kl : Fin p × Fin p) j ↦ h kl.1 * S kl.2 j) +
        (mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) •
          Matrix.of (fun (kl : Fin p × Fin p) j ↦ S kl.1 j * h kl.2) := by
  have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hmean := integral_kronecker_gaussianLocationMixture hα₁ hα₂ hsum h hS
  have hc₃ := popThirdMomentVec_gaussianLocationMixture_centered hα₁ hα₂ hsum h hS
  have hu (kl : Fin p × Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ x kl.1 * x kl.2) μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun x ↦ by simp)
      (integrable_of_eval_mvPolynomial_eq _ S (MvPolynomial.X kl.1 * MvPolynomial.X kl.2)
        fun x ↦ by simp)
  have hv (j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2 • x).ofLp j) μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂
      (integrable_of_eval_mvPolynomial_eq _ S (normSqMvPoly p * MvPolynomial.X j)
        fun x ↦ by simp [eval_normSqMvPoly])
      (integrable_of_eval_mvPolynomial_eq _ S (normSqMvPoly p * MvPolynomial.X j)
        fun x ↦ by simp [eval_normSqMvPoly])
  have huv_comp (μ : EuclideanSpace ℝ (Fin p)) (kl : Fin p × Fin p) (j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x kl.1 * x kl.2) * (‖x‖ ^ 2 • x).ofLp j)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S
      ((MvPolynomial.X kl.1 * MvPolynomial.X kl.2) * (normSqMvPoly p * MvPolynomial.X j))
      fun x ↦ by simp [eval_normSqMvPoly]
  have huv (kl : Fin p × Fin p) (j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (x kl.1 * x kl.2) * (‖x‖ ^ 2 • x).ofLp j)
        μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂ (huv_comp _ kl j) (huv_comp _ kl j)
  have hmu (kl : Fin p × Fin p) :
      ∫ x, x kl.1 * x kl.2 ∂μ_mix = S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2) := by
    have h0 := congrFun hmean kl; rwa [MeasureTheory.eval_integral hu kl] at h0
  have hmv (j : Fin p) :
      ∫ x, (‖x‖ ^ 2 • x).ofLp j ∂μ_mix =
        ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp j := by
    have hint_vec : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2 • x) μ_mix := by
      refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
        refine memLp_one_iff_integrable.mp (memLp_of_norm_le_pow_multivariateGaussian _ S 1
          (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (d := 3) fun x ↦ ?_) <;>
        (rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x‖), one_mul];
          have := norm_nonneg x; nlinarith)
    have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_vec).symm
    have hc₃_eq : popThirdMomentVec μ_mix = ∫ x, ‖x‖ ^ 2 • x ∂μ_mix := by
      rw [popThirdMomentVec_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂]; simp
    rw [← hc₃, hc₃_eq]; exact hj.symm
  have hofLp_sub : (fun x : EuclideanSpace ℝ (Fin p) ↦
        (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp) =
      fun x ↦ (‖x‖ ^ 2 • x).ofLp -
        ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp := by
    ext x j; rw [hc₃]; rfl
  have hsub : ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix)
      (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix =
      (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
          (‖x‖ ^ 2 • x).ofLp ∂μ_mix) -
        Matrix.vecMulVec (fun kl ↦ S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2))
          ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp := by
    have h0 := integral_vecMulVec_sub_eq hu hv huv hmu hmv
    have hcongr : ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
          ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix)
        (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix =
        ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
          (fun kl ↦ S kl.1 kl.2 + mixtureBeta α₁ α₂ * (h kl.1 * h kl.2)))
        ((‖x‖ ^ 2 • x).ofLp -
          ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp) ∂μ_mix := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [hmean, hc₃]; rfl
    exact hcongr.trans h0
  change ∫ x, Matrix.vecMulVec ((fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) -
        ∫ y, (fun kl : Fin p × Fin p ↦ y kl.1 * y kl.2) ∂μ_mix)
      (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix = _
  rw [hsub]
  ext ⟨k, l⟩ j
  rw [Matrix.sub_apply]
  have hint_raw : (∫ x, Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2)
        (‖x‖ ^ 2 • x).ofLp ∂μ_mix) (k, l) j =
      α₁ * ∫ x, (x k * x l) * (‖x‖ ^ 2 * x j) ∂(multivariateGaussian (-α₂ • h) S) +
        α₂ * ∫ x, (x k * x l) * (‖x‖ ^ 2 * x j) ∂(multivariateGaussian (α₁ • h) S) := by
    have h1 := integral_matrix_gaussianLocationMixture_apply
      (F := fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ x kl.1 * x kl.2) (‖x‖ ^ 2 • x).ofLp)
      hα₁ hα₂ (huv_comp (-α₂ • h)) (huv_comp (α₁ • h)) (k, l) j
    simpa only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul] using h1
  rw [hint_raw]
  have hvec (c : ℝ) : Matrix.vecMulVec (c • h).ofLp (c • h).ofLp =
      c ^ 2 • Matrix.vecMulVec h.ofLp h.ofLp := by
    ext r s; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring
  have hterm2 : (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ S + S ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) h.ofLp) (k, l) j =
      h k * (S *ᵥ h.ofLp) l * h j + (S *ᵥ h.ofLp) k * h l * h j := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type]
    have hs1 : (∑ r : Fin p, ∑ s : Fin p,
          ((if k = r then (1 : ℝ) else 0) * S l s + S k r * (if l = s then (1 : ℝ) else 0)) *
            (h r * h s * h j)) =
        (∑ r : Fin p, (if k = r then (1 : ℝ) else 0) * (h r * (S *ᵥ h.ofLp) l * h j)) +
          ∑ s : Fin p, (if l = s then (1 : ℝ) else 0) * ((S *ᵥ h.ofLp) k * h s * h j) := by
      simp only [add_mul, Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hs1, Fintype.sum_eq_single k (fun r hr ↦ by simp [Ne.symm hr]),
      Fintype.sum_eq_single l (fun s hs ↦ by simp [Ne.symm hs])]
    simp only [↓reduceIte, one_mul, Matrix.mulVec, dotProduct]
  have hterm3 : (Matrix.vecMulVec (fun kl : Fin p × Fin p ↦ h kl.1 * h kl.2) h.ofLp * S) (k, l) j =
      h k * h l * (S *ᵥ h.ofLp) j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply s j]; ring
  have hmv1 : (Matrix.vecMulVec h.ofLp h.ofLp * S) k l = h k * (S *ᵥ h.ofLp) l := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hsymm.apply s l]; ring
  have hmv2 : (S * Matrix.vecMulVec h.ofLp h.ofLp) k l = (S *ᵥ h.ofLp) k * h l := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hneg : -α₂ • h = (-α₂) • h := by ext r; simp
  have hsmv_neg : (S *ᵥ ((-α₂) • h).ofLp) = (-α₂) • (S *ᵥ h.ofLp) := by
    change S *ᵥ ((-α₂) • h.ofLp) = _; rw [Matrix.mulVec_smul]
  have hsmv_pos : (S *ᵥ (α₁ • h).ofLp) = α₁ • (S *ᵥ h.ofLp) := by
    change S *ᵥ (α₁ • h.ofLp) = _; rw [Matrix.mulVec_smul]
  rw [hneg]
  simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    integral_norm_sq_mul_three_multivariateGaussian _ hS,
    integral_norm_sq_mul_mul_multivariateGaussian _ hS, hvec, hsmv_neg, hsmv_pos,
    norm_smul, Real.norm_eq_abs, sq_abs, mul_pow, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, hterm2, hterm3, hmv1, hmv2,
    hsymm.apply j k, hsymm.apply j l, mixtureBeta_def, mixtureGamma_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hα₁_eq : α₁ = 1 - α₂ := by linarith
  rw [hα₁_eq]; ring

/-- Centered covariance matrix $\mathrm{Cov}(\|\mathbf{x}\|^2 \mathbf{x})$ under the centered
Gaussian location mixture, with the factor $1 - 3\beta$ on both
$4\beta(1 - 3\beta)\|\mathbf{h}\|^2\boldsymbol{\Sigma}\mathbf{h}\mathbf{h}^\top$ and
$4\beta(1 - 3\beta)\|\mathbf{h}\|^2\mathbf{h}\mathbf{h}^\top\boldsymbol{\Sigma}$. -/
theorem cov_normSq_smul_self {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) (h : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ∫ x, Matrix.vecMulVec
        (‖x‖ ^ 2 • x -
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)).ofLp
        (‖x‖ ^ 2 • x -
          popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)).ofLp
        ∂(gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S) =
      (4 * mixtureBeta α₁ α₂ * S.trace) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
        (8 * mixtureBeta α₁ α₂) • (S ^ 2 * Matrix.vecMulVec h.ofLp h.ofLp) +
        (4 * mixtureBeta α₁ α₂ * (1 - 3 * mixtureBeta α₁ α₂) * ‖h‖ ^ 2) •
          (S * Matrix.vecMulVec h.ofLp h.ofLp) +
        (2 * (S ^ 2).trace + S.trace ^ 2) •
          (S + mixtureBeta α₁ α₂ • Matrix.vecMulVec h.ofLp h.ofLp) +
        (4 : ℝ) •
          ((S.trace • S + (2 : ℝ) • S ^ 2 +
              (2 * mixtureBeta α₁ α₂) • (Matrix.vecMulVec h.ofLp h.ofLp * S) +
              (mixtureBeta α₁ α₂ * S.trace) • Matrix.vecMulVec h.ofLp h.ofLp +
              (2 * mixtureBeta α₁ α₂) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
              (mixtureBeta α₁ α₂ * (1 - 3 * mixtureBeta α₁ α₂) * ‖h‖ ^ 2) •
                Matrix.vecMulVec h.ofLp h.ofLp +
              (mixtureBeta α₁ α₂ * ‖h‖ ^ 2) • S) * S) +
        (mixtureBeta α₁ α₂ *
            (2 * S.trace * ‖h‖ ^ 2 + 4 * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)))) •
          (S + (1 - 3 * mixtureBeta α₁ α₂) • Matrix.vecMulVec h.ofLp h.ofLp) +
        (mixtureBeta α₁ α₂ * (1 - 3 * mixtureBeta α₁ α₂) * ‖h‖ ^ 4) •
          (S + (1 - 3 * mixtureBeta α₁ α₂) • Matrix.vecMulVec h.ofLp h.ofLp) := by
  let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
  have hprob := isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • h) (α₁ • h) S
  have hc₃ := popThirdMomentVec_gaussianLocationMixture_centered hα₁ hα₂ hsum h hS
  have hv (j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2 • x).ofLp j) μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂
      (integrable_of_eval_mvPolynomial_eq _ S (normSqMvPoly p * MvPolynomial.X j)
        fun x ↦ by simp [eval_normSqMvPoly])
      (integrable_of_eval_mvPolynomial_eq _ S (normSqMvPoly p * MvPolynomial.X j)
        fun x ↦ by simp [eval_normSqMvPoly])
  have huv_comp (μ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2 • x).ofLp i * (‖x‖ ^ 2 • x).ofLp j)
        (multivariateGaussian μ S) :=
    integrable_of_eval_mvPolynomial_eq μ S
      ((normSqMvPoly p * MvPolynomial.X i) * (normSqMvPoly p * MvPolynomial.X j))
      fun x ↦ by simp [eval_normSqMvPoly]
  have huv (i j : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2 • x).ofLp i * (‖x‖ ^ 2 • x).ofLp j)
        μ_mix :=
    integrable_gaussianLocationMixture α₁ α₂ (huv_comp _ i j) (huv_comp _ i j)
  have hmv (j : Fin p) :
      ∫ x, (‖x‖ ^ 2 • x).ofLp j ∂μ_mix =
        ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp j := by
    have hint_vec : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2 • x) μ_mix := by
      refine integrable_gaussianLocationMixture α₁ α₂ ?_ ?_ <;>
        refine memLp_one_iff_integrable.mp (memLp_of_norm_le_pow_multivariateGaussian _ S 1
          (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (d := 3) fun x ↦ ?_) <;>
        (rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖x‖), one_mul];
          have := norm_nonneg x; nlinarith)
    have hj := ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_vec).symm
    have hc₃_eq : popThirdMomentVec μ_mix = ∫ x, ‖x‖ ^ 2 • x ∂μ_mix := by
      rw [popThirdMomentVec_def, popMeanVec_gaussianLocationMixture_centered hα₁ hα₂]; simp
    rw [← hc₃, hc₃_eq]; exact hj.symm
  have hofLp_sub : (fun x : EuclideanSpace ℝ (Fin p) ↦
        (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp) =
      fun x ↦ (‖x‖ ^ 2 • x).ofLp -
        ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp := by
    ext x j; rw [hc₃]; rfl
  have hsub : ∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
      (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix =
      (∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x).ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix) -
      Matrix.vecMulVec ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp
        ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp := by
    have h0 := integral_vecMulVec_sub_eq hv hv huv hmv hmv
    have hcongr : ∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
          (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix =
        ∫ x, Matrix.vecMulVec
          ((‖x‖ ^ 2 • x).ofLp -
            ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp)
          ((‖x‖ ^ 2 • x).ofLp -
            ((mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖h‖ ^ 2) • h).ofLp) ∂μ_mix := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      rw [hc₃]; rfl
    exact hcongr.trans h0
  change ∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
      (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix = _
  rw [hsub]
  have hvec (c : ℝ) : Matrix.vecMulVec (c • h).ofLp (c • h).ofLp =
      c ^ 2 • Matrix.vecMulVec h.ofLp h.ofLp := by
    ext r s; simp [Matrix.vecMulVec_apply, smul_eq_mul]; ring
  have hdot (c : ℝ) : (c • h).ofLp ⬝ᵥ (S *ᵥ (c • h).ofLp) = c ^ 2 * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)) := by
    change (c • h.ofLp) ⬝ᵥ (S *ᵥ (c • h.ofLp)) = _
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hneg : -α₂ • h = (-α₂) • h := by ext r; simp
  have hα₁_eq : α₁ = 1 - α₂ := by linarith
  have habs4 (c : ℝ) : |c| ^ 4 = c ^ 4 := by
    calc |c| ^ 4 = (|c| ^ 2) ^ 2 := by ring
      _ = (c ^ 2) ^ 2 := by rw [sq_abs]
      _ = c ^ 4 := by ring
  ext i j; rw [Matrix.sub_apply]
  have hint_raw : (∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x).ofLp (‖x‖ ^ 2 • x).ofLp ∂μ_mix) i j =
      α₁ * ∫ x, (‖x‖ ^ 2 * x i) * (‖x‖ ^ 2 * x j) ∂(multivariateGaussian (-α₂ • h) S) +
        α₂ * ∫ x, (‖x‖ ^ 2 * x i) * (‖x‖ ^ 2 * x j) ∂(multivariateGaussian (α₁ • h) S) := by
    have h1 := integral_matrix_gaussianLocationMixture_apply
      (F := fun x : EuclideanSpace ℝ (Fin p) ↦
        Matrix.vecMulVec (‖x‖ ^ 2 • x).ofLp (‖x‖ ^ 2 • x).ofLp)
      hα₁ hα₂ (huv_comp (-α₂ • h)) (huv_comp (α₁ • h)) i j
    simpa only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul] using h1
  rw [hint_raw, hneg]
  simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    integral_norm_pow_four_mul_mul_multivariateGaussian _ hS, hvec, hdot, norm_smul,
    Real.norm_eq_abs, sq_abs, habs4, mul_pow, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, mixtureBeta_def, mixtureGamma_def, hα₁_eq]
  ring

/-- Concrete two-dimensional counterexample on genuine positive-definite mixture parameters
($p = 2$, $\alpha_1 = 3/4$, $\alpha_2 = 1/4$, $\mathbf{h} = (1, 0)^\top \ne \mathbf{0}$,
$\boldsymbol{\Sigma} = \mathbf{I}_2$) showing that all standing model assumptions hold while the
literal $\gamma$-substituted sixth-moment formula in lines 903–905 of `arXiv:2508.02412v1` differs
from $\mathrm{Cov}(\|\mathbf{x}\|^2 \mathbf{x})$. -/
theorem not_cov_normSq_smul_literal_gamma :
    let α₁ : ℝ := 3 / 4
    let α₂ : ℝ := 1 / 4
    let h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let μ_mix := gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S
    0 < α₂ ∧ α₂ < α₁ ∧ α₁ + α₂ = 1 ∧ h ≠ 0 ∧ S.PosDef ∧
      (∫ x, Matrix.vecMulVec (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp
          (‖x‖ ^ 2 • x - popThirdMomentVec μ_mix).ofLp ∂μ_mix) ≠
        (4 * β * S.trace) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
          (8 * β) • (S ^ 2 * Matrix.vecMulVec h.ofLp h.ofLp) +
          (4 * β * γ * ‖h‖ ^ 2) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
          (2 * (S ^ 2).trace + S.trace ^ 2) • (S + β • Matrix.vecMulVec h.ofLp h.ofLp) +
          (4 : ℝ) •
            ((S.trace • S + (2 : ℝ) • S ^ 2 +
                (2 * β) • (Matrix.vecMulVec h.ofLp h.ofLp * S) +
                (β * S.trace) • Matrix.vecMulVec h.ofLp h.ofLp +
                (2 * β) • (S * Matrix.vecMulVec h.ofLp h.ofLp) +
                (β * γ * ‖h‖ ^ 2) • Matrix.vecMulVec h.ofLp h.ofLp +
                (β * ‖h‖ ^ 2) • S) * S) +
          (β * (2 * S.trace * ‖h‖ ^ 2 + 4 * (h.ofLp ⬝ᵥ (S *ᵥ h.ofLp)))) •
            (S + (1 - 3 * β) • Matrix.vecMulVec h.ofLp h.ofLp) +
          (β * (1 - 3 * β) * ‖h‖ ^ 4) •
            (S + (1 - 3 * β) • Matrix.vecMulVec h.ofLp h.ofLp) := by
  dsimp only
  set α₁ : ℝ := 3 / 4; set α₂ : ℝ := 1 / 4
  set h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set S : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hα₁ : 0 ≤ α₁ := by norm_num [α₁]
  have hα₂_pos : 0 < α₂ := by norm_num [α₂]
  have hα_lt : α₂ < α₁ := by norm_num [α₁, α₂]
  have hsum : α₁ + α₂ = 1 := by norm_num [α₁, α₂]
  have hh_ne : h ≠ 0 := by
    intro h0; have h1 : h 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [h] at h1
  have hS_pd : S.PosDef := Matrix.PosDef.one
  refine ⟨hα₂_pos, hα_lt, hsum, hh_ne, hS_pd, ?_⟩
  rw [cov_normSq_smul_self hα₁ hα₂_pos.le hsum h hS_pd.posSemidef]; intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  have hnh : ‖h‖ ^ 2 = 1 := by rw [norm_sq_eq_dotProduct, Fin.sum_univ_two]; norm_num [h]
  have hnh4 : ‖h‖ ^ 4 = 1 := by calc ‖h‖ ^ 4 = (‖h‖ ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hnh]; norm_num
  have hS_sq : S ^ 2 = 1 := by simp [S]
  simp only [S, hS_sq, one_mul, mul_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply_eq, smul_eq_mul, hnh, hnh4, mixtureBeta_def,
    mixtureGamma_def] at h00
  norm_num [α₁, α₂, h] at h00

/-! ### 3. Method-of-Moments Population Identification -/

/-- Population method-of-moments covariance estimator
$\mathbf{C}_2 - \beta^{1/3}\gamma^{-2/3}\|\mathbf{c}_3\|^{-4/3}\mathbf{c}_3\mathbf{c}_3^\top$
recovering $\boldsymbol{\Sigma}$ from $(\mathbf{C}_2, \mathbf{c}_3)$. -/
noncomputable def momPopMatrix {p : ℕ} (β γ : ℝ)
    (C₂ : Matrix (Fin p) (Fin p) ℝ) (c₃ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  C₂ - (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(4 : ℝ) / 3)) •
    Matrix.vecMulVec c₃.ofLp c₃.ofLp
theorem momPopMatrix_def {p : ℕ} (β γ : ℝ)
    (C₂ : Matrix (Fin p) (Fin p) ℝ) (c₃ : EuclideanSpace ℝ (Fin p)) :
    momPopMatrix β γ C₂ c₃ = C₂ -
      (β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(4 : ℝ) / 3)) •
        Matrix.vecMulVec c₃.ofLp c₃.ofLp := rfl

/-- Population method-of-moments functional
$(\mathbf{C}_2 - \beta^{1/3}\gamma^{-2/3}\|\mathbf{c}_3\|^{-4/3}\mathbf{c}_3\mathbf{c}_3^\top)^{-1}
\beta^{-1/3}\gamma^{-1/3}\|\mathbf{c}_3\|^{-2/3}\mathbf{c}_3$
recovering Fisher's discriminant direction $\boldsymbol{\theta}$. -/
noncomputable def momPopEstimator {p : ℕ} (β γ : ℝ)
    (C₂ : Matrix (Fin p) (Fin p) ℝ) (c₃ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (momPopMatrix β γ C₂ c₃)⁻¹.toEuclideanLin
    ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) • c₃)
theorem momPopEstimator_def {p : ℕ} (β γ : ℝ)
    (C₂ : Matrix (Fin p) (Fin p) ℝ) (c₃ : EuclideanSpace ℝ (Fin p)) :
    momPopEstimator β γ C₂ c₃ = (momPopMatrix β γ C₂ c₃)⁻¹.toEuclideanLin
      ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) • c₃) := rfl

/-- Euclidean norm $\|\mathbf{c}_3\| = \beta \gamma \|\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1\|^3$
of the population third central moment vector when $0 \le \alpha_2 \le \alpha_1$ and
$\alpha_1 + \alpha_2 = 1$. -/
theorem norm_popThirdMomentVec_gaussianLocationMixture {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (hα : α₂ ≤ α₁) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    ‖popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)‖ =
      mixtureBeta α₁ α₂ * mixtureGamma α₁ α₂ * ‖μ₂ - μ₁‖ ^ 3 := by
  have hα₁ : 0 ≤ α₁ := hα₂.trans hα
  have hβ : 0 ≤ mixtureBeta α₁ α₂ := mul_nonneg hα₁ hα₂
  have hγ : 0 ≤ mixtureGamma α₁ α₂ := sub_nonneg.mpr hα
  rw [popThirdMomentVec_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ hS, norm_smul,
    Real.norm_of_nonneg (by positivity)]; ring

/-- Under the standing model conditions, `‖popThirdMomentVec μ_mix‖` is strictly positive. -/
theorem norm_popThirdMomentVec_gaussianLocationMixture_pos {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    0 < ‖popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)‖ := by
  rw [norm_popThirdMomentVec_gaussianLocationMixture hα₂.le hα.le hsum μ₁ μ₂ hS]
  have hβ := mixtureBeta_pos hα₂ hα; have hγ := mixtureGamma_pos hα
  have hh : 0 < ‖μ₂ - μ₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ.symm); positivity

private lemma momPopMeanDiff_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let c₃ := popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)
    (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) • c₃ = μ₂ - μ₁ := by
  dsimp only
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂; set h := μ₂ - μ₁
  set c₃ := popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα; have hγ : 0 < γ := mixtureGamma_pos hα
  have hh : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ.symm)
  have hc₃ : c₃ = (β * γ * ‖h‖ ^ 2) • h :=
    popThirdMomentVec_gaussianLocationMixture hα₁ hα₂.le hsum μ₁ μ₂ hS
  have hnc₃ : ‖c₃‖ = β * γ * ‖h‖ ^ 3 :=
    norm_popThirdMomentVec_gaussianLocationMixture hα₂.le hα.le hsum μ₁ μ₂ hS
  have hscalar :
      (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) *
        (β * γ * ‖h‖ ^ 2) = 1 := by
    rw [hnc₃, Real.mul_rpow (mul_nonneg hβ.le hγ.le) (pow_nonneg hh.le 3),
      Real.mul_rpow hβ.le hγ.le, ← Real.rpow_natCast ‖h‖ 3, ← Real.rpow_mul hh.le]
    have h1 : β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3) * β = 1 := by
      nth_rw 3 [← Real.rpow_one β]; rw [← Real.rpow_add hβ, ← Real.rpow_add hβ]; norm_num
    have h2 : γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * γ = 1 := by
      nth_rw 3 [← Real.rpow_one γ]; rw [← Real.rpow_add hγ, ← Real.rpow_add hγ]; norm_num
    have h3 : ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) * ‖h‖ ^ (2 : ℕ) = 1 := by
      rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_add hh]; norm_num
    calc (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) *
            (β ^ (-(2 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)))) *
          (β * γ * ‖h‖ ^ (2 : ℕ))
        = (β ^ (-(1 : ℝ) / 3) * β ^ (-(2 : ℝ) / 3) * β) *
            (γ ^ (-(1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * γ) *
            (‖h‖ ^ ((3 : ℕ) * (-(2 : ℝ) / 3)) * ‖h‖ ^ (2 : ℕ)) := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  have hc₃' : (β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) • c₃ =
      ((β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)) *
        (β * γ * ‖h‖ ^ 2)) • h := by rw [hc₃, smul_smul]
  rw [hc₃', hscalar, one_smul]

/-- Population recovery of the within-group covariance matrix `S` via `momPopMatrix` from the
second and third central moments of `gaussianLocationMixture α₁ α₂ μ₁ μ₂ S`. -/
theorem momPopMatrix_eq_cov {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    momPopMatrix (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂)
        (popCovMatrix (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S))
        (popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)) = S := by
  set β := mixtureBeta α₁ α₂; set γ := mixtureGamma α₁ α₂
  set μ_mix := gaussianLocationMixture α₁ α₂ μ₁ μ₂ S; set c₃ := popThirdMomentVec μ_mix
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  have hβ : 0 < β := mixtureBeta_pos hα₂ hα; have hγ : 0 < γ := mixtureGamma_pos hα
  have hnc₃ : 0 < ‖c₃‖ := norm_popThirdMomentVec_gaussianLocationMixture_pos hα₂ hα hsum hμ hS
  have hdiff := momPopMeanDiff_eq hα₂ hα hsum hμ hS
  set s₁ := β ^ (-(1 : ℝ) / 3) * γ ^ (-(1 : ℝ) / 3) * ‖c₃‖ ^ (-(2 : ℝ) / 3)
  have hs₂ : β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(4 : ℝ) / 3) = β * s₁ ^ 2 := by
    have hb : β * (β ^ (-(1 : ℝ) / 3)) ^ 2 = β ^ ((1 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one β]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ.le, ← Real.rpow_add hβ]; norm_num
    have hg : (γ ^ (-(1 : ℝ) / 3)) ^ 2 = γ ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hγ.le]; norm_num
    have hc : (‖c₃‖ ^ (-(2 : ℝ) / 3)) ^ 2 = ‖c₃‖ ^ (-(4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnc₃.le]; norm_num
    calc β ^ ((1 : ℝ) / 3) * γ ^ (-(2 : ℝ) / 3) * ‖c₃‖ ^ (-(4 : ℝ) / 3)
        = (β * (β ^ (-(1 : ℝ) / 3)) ^ 2) * (γ ^ (-(1 : ℝ) / 3)) ^ 2 *
            (‖c₃‖ ^ (-(2 : ℝ) / 3)) ^ 2 := by rw [hb, hg, hc]
      _ = β * s₁ ^ 2 := by dsimp [s₁]; ring
  have hrank1 : (β * s₁ ^ 2) • Matrix.vecMulVec c₃.ofLp c₃.ofLp =
      β • Matrix.vecMulVec (μ₂ - μ₁).ofLp (μ₂ - μ₁).ofLp := by
    rw [← hdiff]; ext i j; simp [Matrix.vecMulVec_apply, smul_eq_mul, s₁]; ring
  rw [momPopMatrix_def, popCovMatrix_gaussianLocationMixture hα₁ hα₂.le hsum μ₁ μ₂ hS, hs₂,
    hrank1, add_sub_cancel_right]

/-- Under the standing mixture assumptions, Fisher's discriminant direction
$\boldsymbol{\theta} = \boldsymbol{\Sigma}^{-1}(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$ equals
the population method-of-moments functional of $(\mathbf{C}_2, \mathbf{c}_3)$. -/
theorem discriminantDir_eq_momPopEstimator {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    discriminantDir (μ₂ - μ₁) S =
      momPopEstimator (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂)
        (popCovMatrix (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S))
        (popThirdMomentVec (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S)) := by
  rw [momPopEstimator_def, momPopMatrix_eq_cov hα₂ hα hsum hμ hS.posSemidef,
    momPopMeanDiff_eq hα₂ hα hsum hμ hS.posSemidef, ← discriminantDir_def]

/-- Centered specialization of `discriminantDir_eq_momPopEstimator` for
$\boldsymbol{\mu}_1 = -\alpha_2 \mathbf{h}$ and $\boldsymbol{\mu}_2 = \alpha_1 \mathbf{h}$
with $\mathbf{h} \ne \mathbf{0}$. -/
theorem discriminantDir_eq_momPopEstimator_centered {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {h : EuclideanSpace ℝ (Fin p)} (hh : h ≠ 0)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    discriminantDir h S =
      momPopEstimator (mixtureBeta α₁ α₂) (mixtureGamma α₁ α₂)
        (popCovMatrix (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S))
        (popThirdMomentVec (gaussianLocationMixture α₁ α₂ (-α₂ • h) (α₁ • h) S)) := by
  have hdiff : α₁ • h - (-α₂ • h) = h := by
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination h i * hsum
  have hne : -α₂ • h ≠ α₁ • h := fun hEq ↦ hh (by rw [← hdiff, hEq, sub_self])
  simpa only [hdiff] using discriminantDir_eq_momPopEstimator hα₂ hα hsum hne hS

end Papers.arxiv_2508_02412
