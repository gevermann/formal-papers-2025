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

public import Papers.arxiv_2508_02412.UnivariateMixtureVariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Asymptotic Variance Reduction and Sign-Aligned CLT Transfer

This module packages the univariate variance calculations and sign-aligned orthogonal-complement
CLT transfer used by Sections 4, 5, and 6 of Una Radojičić, Klaus Nordhausen, and Joni Virta,
*Unsupervised linear discrimination using skewness*, `arXiv:2508.02412v1`:

1. `aeMomLimitingConst`, `aeMomLimitingConst_def`, `limitingConstC0_lt_aeMomLimitingConst`:
   Section 4 asymptotic variance constant $C(p,\beta,\tau) > C_0(\beta,\tau)$.
2. `aeMom_orthCompl_cov_eq`, `tobi_jade_orthCompl_cov_eq`: exact zero-mean and covariance formulas
   giving $C(p,\beta,\tau)$ for $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ and $C_0(\beta,\tau)$
   for TOBI ($\hat{\boldsymbol{\theta}}_{\mathrm{L}}$) and 3-JADE
   ($\hat{\boldsymbol{\theta}}_{\mathrm{J}}$).
3. `signAligned_orthCompl_clt_transfer` and `unsigned_orthCompl_clt_transfer`: general
   standardized-to-data CLT transfer under a.s. sign-aligned affine equivariance without needing
   uniformly unit-length $\hat{\mathbf{u}}$ or limiting covariance of the radial $\mathbf{m}$
   component.

## Source correspondence

Formalizes Section 4 (`\label{theo:limiting_st_moment}`, `lines 292–302`), Appendix A
(`lines 1460–1466`, `1647–1654`, `1933–1938`) of `main.tex`
(`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Affine-Equivariant Method-of-Moments Constant $C(p, \beta, \tau)$ -/

section LimitingConst

/-- Limiting covariance constant
$C(p, \beta, \tau) := C_0(\beta, \tau) +
  \frac{2(p + 1)(1 + \beta \tau)^4}{\beta^2 (1 - 4\beta) \tau^3}$
for the affine equivariant method-of-moments estimator $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$
(`main.tex` line 301). -/
noncomputable def aeMomLimitingConst (p : ℕ) (β τ : ℝ) : ℝ :=
  limitingConstC0 β τ + 2 * ((p : ℝ) + 1) * (1 + β * τ) ^ 4 / (β ^ 2 * (1 - 4 * β) * τ ^ 3)

/-- Definitional unfolding of `aeMomLimitingConst`. -/
theorem aeMomLimitingConst_def (p : ℕ) (β τ : ℝ) :
    aeMomLimitingConst p β τ =
      limitingConstC0 β τ +
        2 * ((p : ℝ) + 1) * (1 + β * τ) ^ 4 / (β ^ 2 * (1 - 4 * β) * τ ^ 3) := by
  unfold aeMomLimitingConst; rfl

/-- Strict asymptotic inefficiency of $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$ relative to $C_0$
(`main.tex` line 292): $C_0(\beta, \tau) < C(p, \beta, \tau)$ for all $p \in \mathbb{N}$,
$0 < \alpha_2 < \alpha_1$ with $\alpha_1 + \alpha_2 = 1$, and $\tau > 0$. -/
theorem limitingConstC0_lt_aeMomLimitingConst {p : ℕ} {α₁ α₂ τ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1) (hτ : 0 < τ) :
    limitingConstC0 (mixtureBeta α₁ α₂) τ < aeMomLimitingConst p (mixtureBeta α₁ α₂) τ := by
  have hβ : 0 < mixtureBeta α₁ α₂ := mixtureBeta_pos hα₂ hα
  have h1_4β : 0 < 1 - 4 * mixtureBeta α₁ α₂ := one_sub_four_mixtureBeta_pos hα hsum
  have h1βτ : 0 < 1 + mixtureBeta α₁ α₂ * τ := by positivity
  have hextra : 0 < 2 * ((p : ℝ) + 1) * (1 + mixtureBeta α₁ α₂ * τ) ^ 4 /
      (mixtureBeta α₁ α₂ ^ 2 * (1 - 4 * mixtureBeta α₁ α₂) * τ ^ 3) := by positivity
  rw [aeMomLimitingConst_def]
  linarith

end LimitingConst

/-! ### 2. Univariate Variance Reductions for $C_0(\beta,\tau)$ and $C(p,\beta,\tau)$ -/

section UnivariateVarianceReductions

private lemma integrable_pow_gaussianReal_tr (m : ℝ) (v : ℝ≥0) (k : ℕ) :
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

private lemma isProbabilityMeasure_gaussianRealLocationMixture_tr {α₁ α₂ m₁ m₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianRealLocationMixture α₁ α₂ m₁ m₂ v) where
  measure_univ := by
    rw [gaussianRealLocationMixture_def]
    simp [← ENNReal.ofReal_add hα₁ hα₂, hsum]

private lemma integrable_pow_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ} (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k)
      (gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1) := by
  rw [gaussianRealLocationMixture_def]
  exact ((integrable_pow_gaussianReal_tr _ 1 k).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_pow_gaussianReal_tr _ 1 k).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_quad_poly_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hτ : 0 ≤ τ) (a₀ a₁ a₂ : ℝ) :
    let μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
    let β := mixtureBeta α₁ α₂
    (∫ x : ℝ, a₀ + a₁ * x + a₂ * x ^ 2 ∂μ_x) = a₀ + a₂ * (1 + β * τ) := by
  dsimp only
  set μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
  have hprob : IsProbabilityMeasure μ_x :=
    isProbabilityMeasure_gaussianRealLocationMixture_tr hα₁ hα₂ hsum 1
  have hi0 : Integrable (fun _ : ℝ ↦ a₀) μ_x := integrable_const a₀
  have hi1 : Integrable (fun x : ℝ ↦ a₁ * x) μ_x :=
    ((integrable_pow_gaussianRealLocationMixture_std 1).const_mul a₁).congr
      (.of_forall fun x ↦ by simp)
  have hi2 : Integrable (fun x : ℝ ↦ a₂ * x ^ 2) μ_x :=
    (integrable_pow_gaussianRealLocationMixture_std 2).const_mul a₂
  have hi01 : Integrable (fun x : ℝ ↦ a₀ + a₁ * x) μ_x := hi0.add hi1
  have hsplit : (∫ x : ℝ, a₀ + a₁ * x + a₂ * x ^ 2 ∂μ_x) =
      (∫ _ : ℝ, a₀ ∂μ_x) + (∫ x : ℝ, a₁ * x ∂μ_x) + ∫ x : ℝ, a₂ * x ^ 2 ∂μ_x := by
    rw [integral_add hi01 hi2]
    congr 1
    exact integral_add hi0 hi1
  rw [hsplit, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_id_gaussianRealLocationMixture_std hα₁ hα₂,
    integral_sq_gaussianRealLocationMixture_std hα₁ hα₂ hsum hτ]
  ring

private lemma integral_quad_poly_sq_gaussianRealLocationMixture_std {α₁ α₂ τ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hτ : 0 ≤ τ) (a₀ a₁ a₂ : ℝ) :
    let μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    (∫ x : ℝ, (a₀ + a₁ * x + a₂ * x ^ 2) ^ 2 ∂μ_x) =
      a₀ ^ 2 + (a₁ ^ 2 + 2 * a₀ * a₂) * (1 + β * τ) +
        2 * a₁ * a₂ * (β * γ * τ ^ ((3 : ℝ) / 2)) +
        a₂ ^ 2 * (β * (1 - 3 * β) * τ ^ 2 + 6 * β * τ + 3) := by
  dsimp only
  set μ_x := gaussianRealLocationMixture α₁ α₂ (-α₂ * √τ) (α₁ * √τ) 1
  have hprob : IsProbabilityMeasure μ_x :=
    isProbabilityMeasure_gaussianRealLocationMixture_tr hα₁ hα₂ hsum 1
  have hi0 : Integrable (fun _ : ℝ ↦ a₀ ^ 2) μ_x := integrable_const _
  have hi1 : Integrable (fun x : ℝ ↦ 2 * a₀ * a₁ * x) μ_x :=
    ((integrable_pow_gaussianRealLocationMixture_std 1).const_mul (2 * a₀ * a₁)).congr
      (.of_forall fun x ↦ by simp only [pow_one, mul_assoc])
  have hi2 : Integrable (fun x : ℝ ↦ (a₁ ^ 2 + 2 * a₀ * a₂) * x ^ 2) μ_x :=
    (integrable_pow_gaussianRealLocationMixture_std 2).const_mul _
  have hi3 : Integrable (fun x : ℝ ↦ 2 * a₁ * a₂ * x ^ 3) μ_x :=
    (integrable_pow_gaussianRealLocationMixture_std 3).const_mul _
  have hi4 : Integrable (fun x : ℝ ↦ a₂ ^ 2 * x ^ 4) μ_x :=
    (integrable_pow_gaussianRealLocationMixture_std 4).const_mul _
  have hi01 : Integrable (fun x : ℝ ↦ a₀ ^ 2 + 2 * a₀ * a₁ * x) μ_x := hi0.add hi1
  have hi012 : Integrable (fun x : ℝ ↦ a₀ ^ 2 + 2 * a₀ * a₁ * x +
      (a₁ ^ 2 + 2 * a₀ * a₂) * x ^ 2) μ_x := hi01.add hi2
  have hi0123 : Integrable (fun x : ℝ ↦ a₀ ^ 2 + 2 * a₀ * a₁ * x +
      (a₁ ^ 2 + 2 * a₀ * a₂) * x ^ 2 + 2 * a₁ * a₂ * x ^ 3) μ_x := hi012.add hi3
  have hrew : (fun x : ℝ ↦ (a₀ + a₁ * x + a₂ * x ^ 2) ^ 2) = fun x ↦
      a₀ ^ 2 + 2 * a₀ * a₁ * x + (a₁ ^ 2 + 2 * a₀ * a₂) * x ^ 2 +
        2 * a₁ * a₂ * x ^ 3 + a₂ ^ 2 * x ^ 4 := by
    ext x; ring
  rw [hrew, integral_add hi0123 hi4, integral_add hi012 hi3, integral_add hi01 hi2,
    integral_add hi0 hi1, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_id_gaussianRealLocationMixture_std hα₁ hα₂,
    integral_sq_gaussianRealLocationMixture_std hα₁ hα₂ hsum hτ,
    integral_pow_three_gaussianRealLocationMixture_std hα₁ hα₂ hsum hτ,
    integral_pow_four_gaussianRealLocationMixture_std hα₁ hα₂ hsum hτ]
  ring

/-- Mean-zero and exact covariance identity for the orthogonal-complement polynomial map defining
the standardized limiting distribution of $\hat{\boldsymbol{\theta}}_{\mathrm{R}}$
(`main.tex` lines 1460–1466). -/
theorem aeMom_orthCompl_cov_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let H := β * γ * Δ ^ 4 * τ
    let G_R : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
      (-((p : ℝ) + 2) - H * ‖m‖ * ⟪w, z⟫ + Δ ^ 2 * ⟪w, z⟫ ^ 2 + ‖Q.toEuclideanLin z‖ ^ 2) •
        Q.toEuclideanLin z
    ∫ z, G_R z ∂μ_z = 0 ∧
      TauCeti.covMatrix (μ_z.map G_R) =
        ((H * ‖m‖) ^ 2 * aeMomLimitingConst p β τ) • Q := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  set H := β * γ * Δ ^ 4 * τ
  let a₀ : ℝ := -((p : ℝ) + 2)
  let a₁ : ℝ := -(H * ‖m‖)
  let a₂ : ℝ := Δ ^ 2
  have hG_rew :
      (fun z ↦ (-((p : ℝ) + 2) - H * ‖m‖ * ⟪w, z⟫ + Δ ^ 2 * ⟪w, z⟫ ^ 2 +
          ‖Q.toEuclideanLin z‖ ^ 2) • Q.toEuclideanLin z) =
        fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + (1 : ℝ) * ‖Q.toEuclideanLin z‖ ^ 2) •
          Q.toEuclideanLin z := by
    ext z i; simp only [PiLp.smul_apply, smul_eq_mul, a₀, a₁, a₂]; ring
  rw [hG_rew]
  refine ⟨integral_orthComplProj_poly_gaussianLocationMixture_std hα₁ hα₂.le hsum hm a₀ a₁ a₂ 1,
    ?_⟩
  rw [covMatrix_orthComplProj_poly_gaussianLocationMixture_std hα₁ hα₂.le hsum hm a₀ a₁ a₂ 1]
  congr 1
  have hτ_pos : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hβ_pos : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ_pos : 0 < γ := mixtureGamma_pos hα
  have h1βτ_pos : 0 < 1 + β * τ := by positivity
  have hΔ_sq : Δ ^ 2 = (1 + β * τ)⁻¹ := by
    dsimp only [Δ]; rw [inv_pow, Real.sq_sqrt h1βτ_pos.le]
  have hΔ6 : Δ ^ 6 = (1 + β * τ)⁻¹ ^ 3 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hΔ_sq]
  have hΔ8 : Δ ^ 8 = (1 + β * τ)⁻¹ ^ 4 := by rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hΔ_sq]
  have hγ2 : γ ^ 2 = 1 - 4 * β := sq_mixtureGamma hsum
  have h1_4β_pos : 0 < 1 - 4 * β := one_sub_four_mixtureBeta_pos hα hsum
  have hm_sq_rpow : ‖m‖ * τ ^ ((3 : ℝ) / 2) = τ ^ 2 := by
    have h1 : ‖m‖ = τ ^ ((1 : ℝ) / 2) := by
      dsimp only [τ]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg m)]
    rw [h1, ← Real.rpow_add hτ_pos]; norm_num
  have hm2 : ‖m‖ ^ 2 = τ := rfl
  rw [integral_quad_poly_gaussianRealLocationMixture_std hα₁ hα₂.le hsum hτ_pos.le a₀ a₁ a₂,
    integral_quad_poly_sq_gaussianRealLocationMixture_std hα₁ hα₂.le hsum hτ_pos.le a₀ a₁ a₂,
    aeMomLimitingConst_def, limitingConstC0_def]
  dsimp only [a₀, a₁, a₂, H]
  have hcross : 2 * -(β * γ * Δ ^ 4 * τ * ‖m‖) * Δ ^ 2 * (β * γ * τ ^ ((3 : ℝ) / 2)) =
      -2 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 := by
    calc 2 * -(β * γ * Δ ^ 4 * τ * ‖m‖) * Δ ^ 2 * (β * γ * τ ^ ((3 : ℝ) / 2))
        = -2 * β ^ 2 * γ ^ 2 * (Δ ^ 4 * Δ ^ 2) * τ * (‖m‖ * τ ^ ((3 : ℝ) / 2)) := by ring
      _ = -2 * β ^ 2 * γ ^ 2 * Δ ^ 6 * τ ^ 3 := by rw [hm_sq_rpow]; ring
  have hsq1 : (-(β * γ * Δ ^ 4 * τ * ‖m‖)) ^ 2 = β ^ 2 * γ ^ 2 * Δ ^ 8 * τ ^ 3 := by
    calc (-(β * γ * Δ ^ 4 * τ * ‖m‖)) ^ 2
        = β ^ 2 * γ ^ 2 * (Δ ^ 4) ^ 2 * τ ^ 2 * ‖m‖ ^ 2 := by ring
      _ = β ^ 2 * γ ^ 2 * Δ ^ 8 * τ ^ 3 := by rw [hm2]; ring
  have hH_sq : (β * γ * Δ ^ 4 * τ * ‖m‖) ^ 2 = β ^ 2 * γ ^ 2 * Δ ^ 8 * τ ^ 3 := by
    calc (β * γ * Δ ^ 4 * τ * ‖m‖) ^ 2
        = β ^ 2 * γ ^ 2 * (Δ ^ 4) ^ 2 * τ ^ 2 * ‖m‖ ^ 2 := by ring
      _ = β ^ 2 * γ ^ 2 * Δ ^ 8 * τ ^ 3 := by rw [hm2]; ring
  rw [hcross, hsq1, hH_sq, hΔ_sq, hΔ6, hΔ8, hγ2]
  dsimp only [β] at *
  have h14_ne : 1 - 4 * mixtureBeta α₁ α₂ ≠ 0 := h1_4β_pos.ne'
  have hβ_ne : mixtureBeta α₁ α₂ ≠ 0 := hβ_pos.ne'
  have h1bt_ne : 1 + mixtureBeta α₁ α₂ * τ ≠ 0 := h1βτ_pos.ne'
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  field_simp
  have hinv : (1 - mixtureBeta α₁ α₂ * 4) * (1 - mixtureBeta α₁ α₂ * 4)⁻¹ = 1 :=
    mul_inv_cancel₀ (by linarith [h1_4β_pos])
  linear_combination -(4 + (p : ℝ) * 2 + (p : ℝ) * mixtureBeta α₁ α₂ * τ * 6 +
    (p : ℝ) * mixtureBeta α₁ α₂ ^ 2 * τ ^ 2 * 6 + (p : ℝ) * mixtureBeta α₁ α₂ ^ 3 * τ ^ 3 * 2 +
    mixtureBeta α₁ α₂ * τ * 12 + mixtureBeta α₁ α₂ * τ ^ 2 +
    mixtureBeta α₁ α₂ ^ 2 * τ ^ 2 * 6 + mixtureBeta α₁ α₂ ^ 3 * τ ^ 3 * 2) * hinv

/-- Mean-zero and exact covariance identity for the common orthogonal-complement polynomial map
defining the standardized limiting distributions of TOBI ($\hat{\boldsymbol{\theta}}_{\mathrm{L}}$)
and 3-JADE ($\hat{\boldsymbol{\theta}}_{\mathrm{J}}$) (`main.tex` lines 1648–1654, 1933–1938). -/
theorem tobi_jade_orthCompl_cov_eq {p : ℕ} {α₁ α₂ : ℝ}
    (hα₂ : 0 < α₂) (hα : α₂ < α₁) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let β := mixtureBeta α₁ α₂
    let γ := mixtureGamma α₁ α₂
    let τ := ‖m‖ ^ 2
    let Δ := (Real.sqrt (1 + β * τ))⁻¹
    let G₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
      (-(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ - ⟪w, z⟫ +
          (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪w, z⟫ ^ 2) •
        Q.toEuclideanLin z
    ∫ z, G₀ z ∂μ_z = 0 ∧
      TauCeti.covMatrix (μ_z.map G₀) = limitingConstC0 β τ • Q := by
  dsimp only
  have hα₁ : 0 ≤ α₁ := (alpha_one_pos hα₂ hα).le
  set μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  set β := mixtureBeta α₁ α₂
  set γ := mixtureGamma α₁ α₂
  set τ := ‖m‖ ^ 2
  set Δ := (Real.sqrt (1 + β * τ))⁻¹
  let a₀ : ℝ := -(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹
  let a₁ : ℝ := -1
  let a₂ : ℝ := (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹
  have hG_rew :
      (fun z ↦ (-(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ - ⟪w, z⟫ +
          (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * ⟪w, z⟫ ^ 2) • Q.toEuclideanLin z) =
        fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + (0 : ℝ) * ‖Q.toEuclideanLin z‖ ^ 2) •
          Q.toEuclideanLin z := by
    ext z i; simp only [PiLp.smul_apply, smul_eq_mul, a₀, a₁, a₂]; ring
  rw [hG_rew]
  refine ⟨integral_orthComplProj_poly_gaussianLocationMixture_std hα₁ hα₂.le hsum hm a₀ a₁ a₂ 0,
    ?_⟩
  rw [covMatrix_orthComplProj_poly_gaussianLocationMixture_std hα₁ hα₂.le hsum hm a₀ a₁ a₂ 0]
  congr 1
  have hτ_pos : 0 < τ := sq_pos_of_pos (norm_pos_iff.mpr hm)
  have hβ_pos : 0 < β := mixtureBeta_pos hα₂ hα
  have hγ_pos : 0 < γ := mixtureGamma_pos hα
  have h1βτ_pos : 0 < 1 + β * τ := by positivity
  have hΔ_sq : Δ ^ 2 = (1 + β * τ)⁻¹ := by
    dsimp only [Δ]; rw [inv_pow, Real.sq_sqrt h1βτ_pos.le]
  have hΔ4 : Δ ^ 4 = (1 + β * τ)⁻¹ ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hΔ_sq]
  have hγ2 : γ ^ 2 = 1 - 4 * β := sq_mixtureGamma hsum
  have h1_4β_pos : 0 < 1 - 4 * β := one_sub_four_mixtureBeta_pos hα hsum
  have hrpow3 : (τ ^ ((3 : ℝ) / 2)) ^ 2 = τ ^ 3 := by
    rw [← Real.rpow_natCast (τ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hτ_pos.le]
    norm_num
  have hτ3_pos : 0 < τ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hτ_pos _
  rw [integral_quad_poly_gaussianRealLocationMixture_std hα₁ hα₂.le hsum hτ_pos.le a₀ a₁ a₂,
    integral_quad_poly_sq_gaussianRealLocationMixture_std hα₁ hα₂.le hsum hτ_pos.le a₀ a₁ a₂,
    limitingConstC0_def]
  dsimp only [a₀, a₁, a₂]
  have h_a0_sq : (-(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹) ^ 2 =
      ((β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 4 * τ ^ 3))⁻¹ := by
    rw [neg_sq, inv_pow]
    congr 1
    calc (β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2)) ^ 2
        = β ^ 2 * γ ^ 2 * (Δ ^ 2) ^ 4 * (τ ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 4 * τ ^ 3 := by rw [hγ2, hΔ_sq, hrpow3]
  have h_a2_sq : ((β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹) ^ 2 =
      ((β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 2 * τ ^ 3))⁻¹ := by
    rw [inv_pow]
    congr 1
    calc (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2)) ^ 2
        = β ^ 2 * γ ^ 2 * (Δ ^ 2) ^ 2 * (τ ^ ((3 : ℝ) / 2)) ^ 2 := by ring
      _ = β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 2 * τ ^ 3 := by rw [hγ2, hΔ_sq, hrpow3]
  have h_a0a2 : 2 * -(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ *
      (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ =
      -2 * (β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 3 * τ ^ 3)⁻¹ := by
    have hprod : (β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2)) * (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2)) =
        β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 3 * τ ^ 3 := by
      calc (β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2)) * (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))
          = β ^ 2 * γ ^ 2 * (Δ ^ 2) ^ 3 * (τ ^ ((3 : ℝ) / 2)) ^ 2 := by ring
        _ = β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 3 * τ ^ 3 := by rw [hγ2, hΔ_sq, hrpow3]
    calc 2 * -(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ *
          (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹
        = -2 * ((β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ *
            (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹) := by ring
      _ = -2 * ((β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2)) *
            (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2)))⁻¹ := by rw [← mul_inv]
      _ = -2 * (β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 3 * τ ^ 3)⁻¹ := by rw [hprod]
  have h_a1a2 : 2 * (-1 : ℝ) * (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ *
      (β * γ * τ ^ ((3 : ℝ) / 2)) = -2 * (1 + β * τ) := by
    have hcan : (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * (β * γ * τ ^ ((3 : ℝ) / 2)) =
        1 + β * τ := by
      have hfac : β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2) =
          (β * γ * τ ^ ((3 : ℝ) / 2)) * Δ ^ 2 := by ring
      rw [hfac, mul_inv, mul_assoc, hΔ_sq, inv_inv, mul_comm (1 + β * τ), ← mul_assoc,
        inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hβ_pos.ne' hγ_pos.ne') hτ3_pos.ne'), one_mul]
    calc 2 * (-1 : ℝ) * (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * (β * γ * τ ^ ((3 : ℝ) / 2))
        = -2 * ((β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * (β * γ * τ ^ ((3 : ℝ) / 2))) := by ring
      _ = -2 * (1 + β * τ) := by rw [hcan]
  simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero]
  calc (-(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹) ^ 2 +
        ((-1) ^ 2 + 2 * -(β * γ * Δ ^ 4 * τ ^ ((3 : ℝ) / 2))⁻¹ *
            (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹) * (1 + β * τ) +
        2 * (-1 : ℝ) * (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ * (β * γ * τ ^ ((3 : ℝ) / 2)) +
        (β * γ * Δ ^ 2 * τ ^ ((3 : ℝ) / 2))⁻¹ ^ 2 *
          (β * (1 - 3 * β) * τ ^ 2 + 6 * β * τ + 3)
      = (β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 4 * τ ^ 3)⁻¹ +
          ((-1) ^ 2 + -2 * (β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 3 * τ ^ 3)⁻¹) * (1 + β * τ) +
          (-2 * (1 + β * τ)) +
          (β ^ 2 * (1 - 4 * β) * (1 + β * τ)⁻¹ ^ 2 * τ ^ 3)⁻¹ *
            (β * (1 - 3 * β) * τ ^ 2 + 6 * β * τ + 3) := by
          rw [h_a0_sq, h_a0a2, h_a1a2, h_a2_sq]
    _ = (1 + β * τ) * (β * τ ^ 2 + 6 * β * τ + 2) / (β ^ 2 * (1 - 4 * β) * τ ^ 3) := by
          dsimp only [β] at *
          have h14_ne : 1 - 4 * mixtureBeta α₁ α₂ ≠ 0 := h1_4β_pos.ne'
          have hβ_ne : mixtureBeta α₁ α₂ ≠ 0 := hβ_pos.ne'
          have h1bt_ne : 1 + mixtureBeta α₁ α₂ * τ ≠ 0 := h1βτ_pos.ne'
          have hτ_ne : τ ≠ 0 := hτ_pos.ne'
          field_simp
          have hinv : (1 - mixtureBeta α₁ α₂ * 4) * (1 - mixtureBeta α₁ α₂ * 4)⁻¹ = 1 :=
            mul_inv_cancel₀ (by linarith [h1_4β_pos])
          linear_combination (mixtureBeta α₁ α₂ ^ 2 * τ ^ 3) * hinv

end UnivariateVarianceReductions

/-! ### 3. Sign-Aligned Orthogonal-Complement CLT Transfer -/

section SignAlignedTransfer

private lemma toEuclideanLin_ofLp_sat {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_mul_sat {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  have h := congr_fun (Matrix.mulVec_mulVec v.ofLp A B) i
  simpa only [toEuclideanLin_ofLp_sat] using h.symm

private lemma inner_toEuclideanLin_left_sat {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin q)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  have hi (a b : EuclideanSpace ℝ (Fin p)) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hiq (a b : EuclideanSpace ℝ (Fin q)) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hi, hiq, toEuclideanLin_ofLp_sat, toEuclideanLin_ofLp_sat, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, transpose_transpose]

/-- **Sign-aligned orthogonal-complement CLT transfer**:
If $\mathbf{X}_k \sim_{\mathrm{i.i.d.}} \alpha_1\mathcal{N}_p(\boldsymbol{\mu}_1,
\boldsymbol{\Sigma}) + \alpha_2\mathcal{N}_p(\boldsymbol{\mu}_2,\boldsymbol{\Sigma})$
with standardized sample
$\mathbf{z}_k = \boldsymbol{\Sigma}^{-1/2}(\mathbf{X}_k - \bar{\boldsymbol{\mu}})$,
and measurable estimators $\hat{\boldsymbol{\theta}}_{\mathbf{X}}$ and
$\hat{\boldsymbol{\theta}}_{\mathbf{z}}$ satisfy almost-sure sign-aligned equivariance
$\hat{\boldsymbol{\theta}}_{\mathbf{X}} = \pm \boldsymbol{\Sigma}^{-1/2}
\hat{\boldsymbol{\theta}}_{\mathbf{z}}$ alongside
$\sqrt{n}(s_z \hat{\boldsymbol{\theta}}_{\mathbf{z}} - H\mathbf{m}) = O_P(1)$ and
$\mathbf{Q}_{\mathbf{m}}\sqrt{n}(s_z \hat{\boldsymbol{\theta}}_{\mathbf{z}} - H\mathbf{m})
  = \sqrt{n}\bar{G}(\mathbf{z}) + o_P(1)$
for a centered polynomial map $G(\mathbf{z}) \in \mathrm{im}(\mathbf{Q}_{\mathbf{m}})$ with
covariance $\mathrm{Cov}(G(\mathbf{z})) = V_C \mathbf{Q}_{\mathbf{m}}$, then the hemisphere-aligned
normalized estimator converges to
$\mathcal{N}_p(\mathbf{0}, C(\tau/\|\boldsymbol{\theta}\|^2)\mathbf{Q}_{\boldsymbol{\theta}}
\boldsymbol{\Sigma}^{-1}\mathbf{Q}_{\boldsymbol{\theta}})$ with $C = V_C / (H^2 \tau)$. -/
theorem signAligned_orthCompl_clt_transfer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X)
    {θ_X θ_z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθ_X_meas : ∀ n, Measurable (θ_X n))
    {s_z : ℕ → Ω → ℝ} (hs_z_sign : ∀ n ω, s_z n ω = 1 ∨ s_z n ω = -1)
    (hAE_as : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      θ_X n ω = s • (posDefInvSqrt S).toEuclideanLin (θ_z n ω))
    {H : ℝ} (hH : 0 < H)
    (hbigO : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (s_z n ω • θ_z n ω - H • m)))
    {a₀ a₁ a₂ c V_C : ℝ}
    (hcov : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
      let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
        (a₀ + a₁ * ⟪‖m‖⁻¹ • m, z⟫ + a₂ * ⟪‖m‖⁻¹ • m, z⟫ ^ 2 +
            c * ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2) •
          (orthComplProjMatrix m).toEuclideanLin z
      ∫ y, G y ∂μ_z = 0 ∧ TauCeti.covMatrix (μ_z.map G) = V_C • orthComplProjMatrix m)
    (hlin : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      let z : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
        fun k ω ↦ (posDefInvSqrt S).toEuclideanLin (X k ω - (α₁ • μ₁ + α₂ • μ₂))
      let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
        (a₀ + a₁ * ⟪‖m‖⁻¹ • m, z⟫ + a₂ * ⟪‖m‖⁻¹ • m, z⟫ ^ 2 +
            c * ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2) •
          (orthComplProjMatrix m).toEuclideanLin z
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (s_z n ω • θ_z n ω - H • m)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G (z i.1 ω)))) :
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let C := V_C / (H ^ 2 * τ)
    let s_X : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪θ_X n ω, ‖θ‖⁻¹ • θ⟫ then 1 else -1
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P)
      (multivariateGaussian 0
        ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  set h : EuclideanSpace ℝ (Fin p) := μ₂ - μ₁
  set τ : ℝ := mahalanobisTau h S
  set θ : EuclideanSpace ℝ (Fin p) := discriminantDir h S
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
  set A_S : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt S
  set Qm : Matrix (Fin p) (Fin p) ℝ := orthComplProjMatrix m
  set Qθ : Matrix (Fin p) (Fin p) ℝ := orthComplProjMatrix θ
  set μ_z : Measure (EuclideanSpace ℝ (Fin p)) :=
    gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  set z : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun k ω ↦ A_S.toEuclideanLin (X k ω - (α₁ • μ₁ + α₂ • μ₂))
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦
    (a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
        c * ‖Qm.toEuclideanLin y‖ ^ 2) • Qm.toEuclideanLin y
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have hτ_pos : 0 < τ := mahalanobisTau_pos hh hS
  have hm_sq : ‖m‖ ^ 2 = τ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left_sat, hS.isSymm_posDefInvSqrt.eq,
      ← toEuclideanLin_mul_sat, hS.posDefInvSqrt_mul_self]
    exact (mahalanobisTau_eq_inner_discriminantDir h S).symm
  have hA_S_m : A_S.toEuclideanLin m = θ := by
    dsimp only [A_S, m, θ, discriminantDir_def]
    rw [← toEuclideanLin_mul_sat, hS.posDefInvSqrt_mul_self]
  have hm : m ≠ 0 := fun h0 ↦ hθ (by rw [← hA_S_m, h0, map_zero])
  have ⟨hz_iid, hX_eq⟩ := hX.whiten hsum hS
  obtain ⟨hX_indep, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  obtain ⟨hG_cont, hG_mem⟩ :=
    integrable_orthComplProj_poly_gaussianLocationMixture hα₁ hα₂ m a₀ a₁ a₂ c
  have hG_bound : ∃ C_b : ℝ, ∀ y : EuclideanSpace ℝ (Fin p), ‖G y‖ ≤ C_b * (1 + ‖y‖) ^ 3 := by
    let nQ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Qm‖
    let C_b : ℝ := (|a₀| + |a₁| + |a₂| + |c| * nQ ^ 2 + 1) * nQ
    refine ⟨C_b, fun y ↦ ?_⟩
    have hw_norm : ‖‖m‖⁻¹ • m‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
    have hinner_bd : |⟪‖m‖⁻¹ • m, y⟫| ≤ ‖y‖ := by
      simpa only [hw_norm, one_mul] using abs_real_inner_le_norm (‖m‖⁻¹ • m) y
    have hQy_bd : ‖Qm.toEuclideanLin y‖ ≤ nQ * ‖y‖ := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Qm).le_opNorm y
    have hQ_op : ‖Qm.toEuclideanLin y‖ ≤ nQ * ‖y‖ := hQy_bd
    have hy_nn := norm_nonneg y
    have hnQ_nn : 0 ≤ nQ := norm_nonneg _
    have hsc_bd : |a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
          c * ‖Qm.toEuclideanLin y‖ ^ 2| ≤
        (|a₀| + |a₁| + |a₂| + |c| * nQ ^ 2 + 1) * (1 + ‖y‖) ^ 2 := by
      have t1 := (abs_add_le (a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2)
        (c * ‖Qm.toEuclideanLin y‖ ^ 2)).trans
        (add_le_add ((abs_add_le (a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫)
          (a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2)).trans
          (add_le_add (abs_add_le a₀ (a₁ * ⟪‖m‖⁻¹ • m, y⟫)) le_rfl)) le_rfl)
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_of_nonneg (norm_nonneg (Qm.toEuclideanLin y))] at t1
      have hsq_in : |⟪‖m‖⁻¹ • m, y⟫| ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hinner_bd 2
      have hsq_Q : ‖Qm.toEuclideanLin y‖ ^ 2 ≤ nQ ^ 2 * ‖y‖ ^ 2 := by
        calc ‖Qm.toEuclideanLin y‖ ^ 2 ≤ (nQ * ‖y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hQy_bd 2
          _ = nQ ^ 2 * ‖y‖ ^ 2 := by ring
      have h1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ 2 := by nlinarith
      have h2 : ‖y‖ ≤ (1 + ‖y‖) ^ 2 := by nlinarith
      have h3 : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith
      have h_1 : |a₀| ≤ |a₀| * (1 + ‖y‖) ^ 2 := le_mul_of_one_le_right (abs_nonneg _) h1
      have h_2 : |a₁| * |⟪‖m‖⁻¹ • m, y⟫| ≤ |a₁| * (1 + ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (hinner_bd.trans h2) (abs_nonneg _)
      have h_3 : |a₂| * |⟪‖m‖⁻¹ • m, y⟫| ^ 2 ≤ |a₂| * (1 + ‖y‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (hsq_in.trans h3) (abs_nonneg _)
      have h_4 : |c| * ‖Qm.toEuclideanLin y‖ ^ 2 ≤ (|c| * nQ ^ 2) * (1 + ‖y‖) ^ 2 := by
        calc |c| * ‖Qm.toEuclideanLin y‖ ^ 2 ≤ |c| * (nQ ^ 2 * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_Q (abs_nonneg _)
          _ = (|c| * nQ ^ 2) * ‖y‖ ^ 2 := by ring
          _ ≤ (|c| * nQ ^ 2) * (1 + ‖y‖) ^ 2 :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    calc |a₀ + a₁ * ⟪‖m‖⁻¹ • m, y⟫ + a₂ * ⟪‖m‖⁻¹ • m, y⟫ ^ 2 +
          c * ‖Qm.toEuclideanLin y‖ ^ 2| * ‖Qm.toEuclideanLin y‖
        ≤ ((|a₀| + |a₁| + |a₂| + |c| * nQ ^ 2 + 1) * (1 + ‖y‖) ^ 2) * (nQ * ‖y‖) :=
          mul_le_mul hsc_bd hQ_op (norm_nonneg _) (by positivity)
      _ ≤ ((|a₀| + |a₁| + |a₂| + |c| * nQ ^ 2 + 1) * (1 + ‖y‖) ^ 2) * (nQ * (1 + ‖y‖)) := by
          gcongr; linarith
      _ = C_b * (1 + ‖y‖) ^ 3 := by dsimp only [C_b]; ring
  obtain ⟨C_b, hG_bd⟩ := hG_bound
  have hclt := iid_mixture_sample_avg_clt hα₁ hα₂ hsum m hz_iid G hG_cont.measurable hG_bd
  dsimp only at hclt
  rw [hcov.1, hcov.2] at hclt
  have hprob_μ : IsProbabilityMeasure μ_z :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have hVQ_psd : (V_C • Qm).PosSemidef := by
    rw [← hcov.2]; exact posSemidef_covMatrix_map hG_mem
  let M : Matrix (Fin p) (Fin p) ℝ := (H * ‖θ‖)⁻¹ • (Qθ * A_S)
  have hM_clt := tendstoInDistribution_toEuclideanLin_multivariateGaussian hVQ_psd hclt M
  have hM_cov : M * (V_C • Qm) * Mᵀ =
      ((V_C / (H ^ 2 * τ)) * (τ / ‖θ‖ ^ 2)) • (Qθ * S⁻¹ * Qθ) := by
    have hQθ_symm : Qθᵀ = Qθ := isSymm_orthComplProjMatrix θ
    have hMT : Mᵀ = (H * ‖θ‖)⁻¹ • (A_S * Qθ) := by
      dsimp only [M]; rw [transpose_smul, transpose_mul, hQθ_symm, hS.isSymm_posDefInvSqrt.eq]
    have hcombo := posDef_orthComplProj_posDefInvSqrt_combo_eq hS h 0 1
    dsimp only [Qθ, Qm, θ, m, discriminantDir_def, A_S] at hcombo ⊢
    rw [zero_smul, one_smul, zero_add, one_smul] at hcombo
    calc M * (V_C • Qm) * Mᵀ
        = (((H * ‖θ‖)⁻¹ ^ 2) * V_C) • ((Qθ * A_S) * Qm * A_S * Qθ) := by
          dsimp only [M]; rw [hMT]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          congr 1; ring
      _ = (((H * ‖θ‖)⁻¹ ^ 2) * V_C) • (Qθ * S⁻¹ * Qθ) := by
          dsimp only [Qθ, Qm, θ, m, A_S]
          rw [discriminantDir_def, hcombo]
      _ = ((V_C / (H ^ 2 * τ)) * (τ / ‖θ‖ ^ 2)) • (Qθ * S⁻¹ * Qθ) := by
          congr 1
          have hθ_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
          field_simp [hH.ne', hθ_ne, hτ_pos.ne']
  rw [hM_cov] at hM_clt
  let w_X : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ A_S.toEuclideanLin (s_z n ω • θ_z n ω)
  have hw_X_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (w_X n ω - H • θ)) := by
    let L_A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      A_S.toEuclideanLin.toContinuousLinearMap
    refine (hbigO.continuousLinearMap_comp L_A).congr_ae_eventually
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
    change A_S.toEuclideanLin (Real.sqrt _ • (s_z _ _ • θ_z _ _ - H • m)) = _
    dsimp only [w_X]
    rw [map_smul, map_sub, map_smul A_S.toEuclideanLin H m, hA_S_m]
  have hnorm_lin_w := isLittleOInProb_sqrt_norm_inv_smul_sub hθ hH hw_X_bigO
  have hQθA_kill (v : EuclideanSpace ℝ (Fin p)) :
      Qθ.toEuclideanLin (A_S.toEuclideanLin (Qm.toEuclideanLin v)) =
        Qθ.toEuclideanLin (A_S.toEuclideanLin v) := by
    have hmat : Qθ * A_S * Qm = Qθ * A_S := by
      have hQm_def : Qm = 1 - lineProjMatrix m := orthComplProjMatrix_def m
      have hkill : Qθ * A_S * lineProjMatrix m = 0 := by
        simpa only [Qθ, Qm, θ, m, discriminantDir_def, A_S] using
          posDef_orthComplProj_mul_posDefInvSqrt_mul_lineProj_eq_zero hS h
      rw [hQm_def, Matrix.mul_sub, Matrix.mul_one, hkill, sub_zero]
    rw [← toEuclideanLin_mul_sat A_S Qm, ← toEuclideanLin_mul_sat Qθ (A_S * Qm),
      ← Matrix.mul_assoc, hmat, toEuclideanLin_mul_sat]
  have hw_to_G : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - ‖θ‖⁻¹ • θ) -
        M.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G (z i.1 ω) - 0))) := by
    let L_M : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      M.toEuclideanLin.toContinuousLinearMap
    have h1 := hlin.continuousLinearMap_comp L_M
    have h2 : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - ‖θ‖⁻¹ • θ) -
          M.toEuclideanLin (Qm.toEuclideanLin (Real.sqrt n • (s_z n ω • θ_z n ω - H • m)))) := by
      refine hnorm_lin_w.congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
      have hQθ_eq : ((1 : Matrix (Fin p) (Fin p) ℝ) -
          (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp) = Qθ := rfl
      rw [hQθ_eq]
      congr 1
      have hL : (H * ‖θ‖)⁻¹ • Qθ.toEuclideanLin (Real.sqrt n • (w_X n ω - H • θ)) =
          M.toEuclideanLin (Qm.toEuclideanLin (Real.sqrt n • (s_z n ω • θ_z n ω - H • m))) := by
        have hw_sub : Real.sqrt n • (w_X n ω - H • θ) =
            A_S.toEuclideanLin (Real.sqrt n • (s_z n ω • θ_z n ω - H • m)) := by
          dsimp only [w_X]; rw [← hA_S_m, ← map_smul, ← map_sub, ← map_smul]
        have hM_ap (v : EuclideanSpace ℝ (Fin p)) :
            M.toEuclideanLin v = (H * ‖θ‖)⁻¹ • Qθ.toEuclideanLin (A_S.toEuclideanLin v) := by
          dsimp only [M]
          rw [← toEuclideanLin_mul_sat Qθ A_S]
          ext i
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
            PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hM_ap, hQθA_kill, hw_sub]
      exact hL
    refine (h2.add h1).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    simp only [L_M, LinearMap.coe_toContinuousLinearMap', sub_zero, map_sub]
    abel
  have hw_conv_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ ‖w_X n ω‖⁻¹ • w_X n ω - ‖θ‖⁻¹ • θ) := by
    have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hw_bigO_norm : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - ‖θ‖⁻¹ • θ)) :=
      (IsBigOInProb.of_isLittleOInProb hw_to_G).add (IsBigOInProb.of_tendstoInDistribution hM_clt)
        |>.congr_ae_eventually (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
          dsimp only [z]; rw [sub_zero]; abel)
    exact IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hw_bigO_norm
  let uθ : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
  have huθ_norm : ‖uθ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg θ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]
  let s_X : ℕ → Ω → ℝ := fun n ω ↦ if 0 ≤ ⟪θ_X n ω, uθ⟫ then 1 else -1
  have hsign_diff : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - uθ) -
        Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - uθ)) := by
    rw [isLittleOInProb_def]; intro ε hε
    have hw_half := (isLittleOInProb_def _ _).mp hw_conv_o (1 / 2 : ℝ) (by norm_num)
    have hev_le : ∀ᶠ (n : ℕ) in atTop,
        P.real {ω | ε ≤ ‖Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - uθ) -
          Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - uθ)‖} ≤
        P.real {ω | (1 / 2 : ℝ) ≤ ‖‖w_X n ω‖⁻¹ • w_X n ω - uθ‖} := by
      filter_upwards [hAE_as] with n hn_ae
      have hzero_ae : ∀ᵐ ω ∂P,
          ω ∉ {ω | (1 / 2 : ℝ) ≤ ‖‖w_X n ω‖⁻¹ • w_X n ω - uθ‖} →
            Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - uθ) -
              Real.sqrt n • (‖w_X n ω‖⁻¹ • w_X n ω - uθ) = 0 := by
        filter_upwards [hn_ae] with ω ⟨s, hs, hθ_eq⟩ hlt
        simp only [not_le] at hlt
        let v : EuclideanSpace ℝ (Fin p) := ‖w_X n ω‖⁻¹ • w_X n ω
        have hv_ne : w_X n ω ≠ 0 := by
          intro h0
          have hnorm0 : ‖v - uθ‖ = 1 := by simp [v, h0, huθ_norm]
          linarith [hnorm0]
        have hw_pos : 0 < ‖w_X n ω‖ := norm_pos_iff.mpr hv_ne
        have hvu_pos : 0 < ⟪v, uθ⟫ := by
          have hinner1 : ⟪uθ, uθ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, huθ_norm, one_pow]
          have hbd : |⟪v - uθ, uθ⟫| < 1 / 2 :=
            (abs_real_inner_le_norm (v - uθ) uθ).trans_lt
              (by simpa only [huθ_norm, mul_one] using hlt)
          have hsub_in : ⟪v, uθ⟫ = 1 + ⟪v - uθ, uθ⟫ := by rw [inner_sub_left, hinner1]; ring
          linarith [(abs_lt.mp hbd).1]
        have hs_z_sq : s_z n ω * s_z n ω = 1 := by
          rcases hs_z_sign n ω with h1 | h1 <;> rw [h1] <;> norm_num
        have hθ_eq' : θ_X n ω = (s * s_z n ω) • w_X n ω := by
          dsimp only [w_X]; rw [hθ_eq, map_smul, smul_smul, mul_assoc, hs_z_sq, mul_one]
        have hprod_sign : s * s_z n ω = 1 ∨ s * s_z n ω = -1 := by
          rcases hs with rfl | rfl <;> rcases hs_z_sign n ω with h1 | h1 <;> rw [h1] <;> norm_num
        have hprod_abs : |s * s_z n ω| = 1 := by
          rcases hprod_sign with h1 | h1 <;> rw [h1] <;> norm_num
        have hnorm_θX : ‖θ_X n ω‖ = ‖w_X n ω‖ := by
          rw [hθ_eq', norm_smul, Real.norm_eq_abs, hprod_abs, one_mul]
        have hunit_θX : ‖θ_X n ω‖⁻¹ • θ_X n ω = (s * s_z n ω) • v := by
          rw [hnorm_θX, hθ_eq', smul_comm]
        have hsign_eq : s_X n ω = s * s_z n ω := by
          dsimp only [s_X]
          have hinner_θX : ⟪θ_X n ω, uθ⟫ = (s * s_z n ω) * (‖w_X n ω‖ * ⟪v, uθ⟫) := by
            have hw_eq : w_X n ω = ‖w_X n ω‖ • v := by
              dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
            conv_lhs => rw [hθ_eq', hw_eq, inner_smul_left, inner_smul_left]
            simp only [starRingEnd_apply, star_trivial]
          rw [hinner_θX]
          rcases hprod_sign with h1 | h1
          · have hpos : 0 ≤ 1 * (‖w_X n ω‖ * ⟪v, uθ⟫) := by nlinarith [mul_pos hw_pos hvu_pos]
            simp only [h1, hpos, ↓reduceIte]
          · have hneg : ¬ 0 ≤ -1 * (‖w_X n ω‖ * ⟪v, uθ⟫) := by
              linarith [mul_pos hw_pos hvu_pos]
            simp only [h1, hneg, ↓reduceIte]
        have hs_sq : (s * s_z n ω) * (s * s_z n ω) = 1 := by
          rcases hprod_sign with h1 | h1 <;> rw [h1] <;> norm_num
        rw [hsign_eq, hunit_θX, smul_smul, hs_sq, one_smul, sub_self]
      refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
      filter_upwards [hzero_ae] with ω hω hω_ge
      change ε ≤ _ at hω_ge
      by_contra hnot
      have h0 := hω hnot
      rw [h0, norm_zero] at hω_ge
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_half
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le
  have hX_to_M : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ) -
        M.toEuclideanLin (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          G ((posDefInvSqrt S).toEuclideanLin (X i.1 ω - (α₁ • μ₁ + α₂ • μ₂))) - 0))) := by
    refine (hw_to_G.add hsign_diff).congr_eventually (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only [z, uθ, A_S]; abel
  have hX_meas (n : ℕ) : AEMeasurable (fun ω ↦
      Real.sqrt n • (s_X n ω • (‖θ_X n ω‖⁻¹ • θ_X n ω) - uθ)) P := by
    have hnorm_inv : AEMeasurable (fun ω ↦ ‖θ_X n ω‖⁻¹ • θ_X n ω) P :=
      ((continuous_norm.measurable.comp (hθ_X_meas n)).inv).smul (hθ_X_meas n) |>.aemeasurable
    have hs_meas : AEMeasurable (s_X n) P :=
      (Measurable.ite (measurableSet_le measurable_const
        ((continuous_id.inner continuous_const).measurable.comp (hθ_X_meas n)))
        measurable_const measurable_const).aemeasurable
    exact (((hs_meas.smul hnorm_inv).sub aemeasurable_const).const_smul (Real.sqrt n))
  exact TendstoInDistribution.of_isLittleOInProb_sub hM_clt hX_meas hX_to_M

/-- **Unsigned orthogonal-complement CLT transfer**: specialization of
`signAligned_orthCompl_clt_transfer` when $\hat{\boldsymbol{\theta}}_{\mathbf{X}} =
\boldsymbol{\Sigma}^{-1/2} \hat{\boldsymbol{\theta}}_{\mathbf{z}}$ a.s. without sign
ambiguity ($s = s_z = 1$), giving convergence of the unaligned normalized estimator
$\sqrt{n}(\hat{\boldsymbol{\theta}}_{\mathbf{X}}/\|\hat{\boldsymbol{\theta}}_{\mathbf{X}}\| -
\boldsymbol{\theta}/\|\boldsymbol{\theta}\|)$. -/
theorem unsigned_orthCompl_clt_transfer {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X)
    {θ_X θ_z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθ_X_meas : ∀ n, Measurable (θ_X n))
    (hAE_as : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      θ_X n ω = (posDefInvSqrt S).toEuclideanLin (θ_z n ω))
    {H : ℝ} (hH : 0 < H)
    (hbigO : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦ Real.sqrt n • (θ_z n ω - H • m)))
    {a₀ a₁ a₂ c V_C : ℝ}
    (hcov : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
      let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
        (a₀ + a₁ * ⟪‖m‖⁻¹ • m, z⟫ + a₂ * ⟪‖m‖⁻¹ • m, z⟫ ^ 2 +
            c * ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2) •
          (orthComplProjMatrix m).toEuclideanLin z
      ∫ y, G y ∂μ_z = 0 ∧ TauCeti.covMatrix (μ_z.map G) = V_C • orthComplProjMatrix m)
    (hlin : let m := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
      let z : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
        fun k ω ↦ (posDefInvSqrt S).toEuclideanLin (X k ω - (α₁ • μ₁ + α₂ • μ₂))
      let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun z ↦
        (a₀ + a₁ * ⟪‖m‖⁻¹ • m, z⟫ + a₂ * ⟪‖m‖⁻¹ • m, z⟫ ^ 2 +
            c * ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2) •
          (orthComplProjMatrix m).toEuclideanLin z
      IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (orthComplProjMatrix m).toEuclideanLin (Real.sqrt n • (θ_z n ω - H • m)) -
          Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i : Fin n, G (z i.1 ω)))) :
    let h := μ₂ - μ₁
    let τ := mahalanobisTau h S
    let θ := discriminantDir h S
    let C := V_C / (H ^ 2 * τ)
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω - ‖θ‖⁻¹ • θ))
      atTop id (fun _ : ℕ ↦ P)
      (multivariateGaussian 0
        ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) := by
  dsimp only
  set h := μ₂ - μ₁
  set θ := discriminantDir h S
  set uθ : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
  have hh : h ≠ 0 := sub_ne_zero.mpr hμ.symm
  have hθ : θ ≠ 0 := discriminantDir_ne_zero hh hS
  have huθ_norm : ‖uθ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg θ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]
  have hsigned := signAligned_orthCompl_clt_transfer hα₁ hα₂ hsum hμ hS hX hθ_X_meas
    (s_z := fun _ _ ↦ 1) (fun _ _ ↦ Or.inl rfl)
    (by
      filter_upwards [hAE_as] with n hn
      filter_upwards [hn] with ω hω
      exact ⟨1, Or.inl rfl, by simpa only [one_smul] using hω⟩)
    hH (by simpa only [one_smul] using hbigO) hcov (by simpa only [one_smul] using hlin)
  dsimp only at hsigned
  have hconv_uθ : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ (if 0 ≤ ⟪θ_X n ω, uθ⟫ then (1 : ℝ) else -1) • (‖θ_X n ω‖⁻¹ • θ_X n ω) - uθ) := by
    have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr
      (IsBigOInProb.of_tendstoInDistribution hsigned)
  have hX_bigO : IsBigOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ Real.sqrt n • (θ_X n ω - H • θ)) := by
    set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin h
    have hA_S_m : (posDefInvSqrt S).toEuclideanLin m = θ := by
      dsimp only [m, θ, discriminantDir_def]
      rw [← toEuclideanLin_mul_sat, hS.posDefInvSqrt_mul_self]
    let L_A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (posDefInvSqrt S).toEuclideanLin.toContinuousLinearMap
    refine (hbigO.continuousLinearMap_comp L_A).congr_ae_eventually ?_
    filter_upwards [hAE_as] with n hn
    filter_upwards [hn] with ω hω
    change (posDefInvSqrt S).toEuclideanLin (Real.sqrt n • (θ_z n ω - H • m)) = _
    rw [map_smul, map_sub, map_smul, hA_S_m, ← hω]
  have hnorm_X_o : IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun n ω ↦ ‖θ_X n ω‖⁻¹ • θ_X n ω - uθ) := by
    have hr : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    let Qθ_clm : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (orthComplProjMatrix θ))
    have hQθ_O : IsBigOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
        (H * ‖θ‖)⁻¹ • (orthComplProjMatrix θ).toEuclideanLin (Real.sqrt n • (θ_X n ω - H • θ))) :=
      ((hX_bigO.continuousLinearMap_comp Qθ_clm).const_smul (H * ‖θ‖)⁻¹).congr_ae_eventually
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by
          simp [Qθ_clm, Matrix.toEuclideanCLM_apply])
    have hbo : IsBigOInProb (fun _ : ℕ ↦ P)
        (fun n ω ↦ Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω - uθ)) := by
      have h1 := (IsBigOInProb.of_isLittleOInProb
        (isLittleOInProb_sqrt_norm_inv_smul_sub hθ hH hX_bigO)).add hQθ_O
      refine h1.congr_ae_eventually (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_)
      have hQ_eq : ((1 : Matrix (Fin p) (Fin p) ℝ) -
          (‖θ‖ ^ 2)⁻¹ • Matrix.vecMulVec θ.ofLp θ.ofLp) = orthComplProjMatrix θ := rfl
      rw [hQ_eq]; change _ = Real.sqrt _ • (‖θ_X _ _‖⁻¹ • θ_X _ _ - uθ); dsimp only [uθ]; abel
    exact IsLittleOInProb.of_tendsto_atTop_smul_isBigOInProb hr hbo
  have hdiff_o : IsLittleOInProb (fun _ : ℕ ↦ P) (fun n ω ↦
      Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω - ‖θ‖⁻¹ • θ) -
        Real.sqrt n • ((if 0 ≤ ⟪θ_X n ω, uθ⟫ then (1 : ℝ) else -1) •
          (‖θ_X n ω‖⁻¹ • θ_X n ω) - ‖θ‖⁻¹ • θ)) := by
    rw [isLittleOInProb_def]; intro ε hε
    have hx_half := (isLittleOInProb_def _ _).mp hnorm_X_o (1 / 2 : ℝ) (by norm_num)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hx_half
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hω
    by_contra hlt_mem
    have hlt : ‖‖θ_X n ω‖⁻¹ • θ_X n ω - uθ‖ < 1 / 2 := not_le.mp hlt_mem
    let v := ‖θ_X n ω‖⁻¹ • θ_X n ω
    have hθ_ne : θ_X n ω ≠ 0 := by
      intro h0; have : ‖v - uθ‖ = 1 := by simp [v, h0, huθ_norm]
      linarith
    have hθ_pos : 0 < ‖θ_X n ω‖ := norm_pos_iff.mpr hθ_ne
    have hvu_pos : 0 < ⟪v, uθ⟫ := by
      have hinner1 : ⟪uθ, uθ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, huθ_norm, one_pow]
      have hbd : |⟪v - uθ, uθ⟫| < 1 / 2 :=
        (abs_real_inner_le_norm (v - uθ) uθ).trans_lt
          (by simpa only [huθ_norm, mul_one] using hlt)
      have hsub_in : ⟪v, uθ⟫ = 1 + ⟪v - uθ, uθ⟫ := by rw [inner_sub_left, hinner1]; ring
      linarith [(abs_lt.mp hbd).1]
    have hθ_in : 0 ≤ ⟪θ_X n ω, uθ⟫ := by
      have h1 : θ_X n ω = ‖θ_X n ω‖ • v := by
        dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
      rw [h1, inner_smul_left, starRingEnd_apply, star_trivial]
      exact mul_nonneg hθ_pos.le hvu_pos.le
    have hs1 : (if 0 ≤ ⟪θ_X n ω, uθ⟫ then (1 : ℝ) else -1) = 1 := by simp only [hθ_in, ↓reduceIte]
    simp only [Set.mem_ofPred_eq, hs1, one_smul, sub_self, norm_zero] at hω
    linarith
  have hX_meas (n : ℕ) : AEMeasurable (fun ω ↦
      Real.sqrt n • (‖θ_X n ω‖⁻¹ • θ_X n ω - ‖θ‖⁻¹ • θ)) P := by
    have hnorm_inv : AEMeasurable (fun ω ↦ ‖θ_X n ω‖⁻¹ • θ_X n ω) P :=
      ((continuous_norm.measurable.comp (hθ_X_meas n)).inv).smul (hθ_X_meas n) |>.aemeasurable
    exact (hnorm_inv.sub aemeasurable_const).const_smul (Real.sqrt n)
  exact TendstoInDistribution.of_isLittleOInProb_sub hsigned hX_meas hdiff_o

end SignAlignedTransfer

end Papers.arxiv_2508_02412
