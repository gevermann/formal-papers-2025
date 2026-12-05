module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17697.LinearModelAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Papers.arxiv_2507_17697.UnderdispersionAndNonEquivalence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exact Mean-Field Gaussian Variational Inference in the Linear Model

This module formalizes exact mean-field Gaussian variational inference for the two-parameter linear
Gaussian model with unknown log-variance from Janis Keck, *Frequentist Asymptotics of Variational
Laplace* (`arXiv:2507.17697`):

1. **Exact posterior and closed-form ELBO**: the unnormalized joint density `linearJointDens`, the
   exact posterior `linearPosterior`, and the closed-form Gaussian ELBO `linearExactGaussianElbo`
   matching `elbo` of `(gaussianReal μ_θ σ_θ.toNNReal).prod (gaussianReal μ_lam σ_lam.toNNReal)`
   in the ELBO–KL decomposition `log_evidence_eq_elbo_add_klDiv`.
2. **Global maximizers and stationarity**: unconditional existence of global maximizers of
   `linearExactGaussianElbo` (equivalently global mean-field Gaussian KL minimizers) via coercivity,
   and their first-order fixed-point equations `IsLinearGaussianVIFixedPoint`.
3. **Asymptotics of exact mean-field Gaussian VI**: unconditional `0 < σ_lam ≤ s_lam^2`, `O_P(1)`
   bounds, consistency, rescaled variance limits `(n σ_θ*, n σ_lam*) → (e^{λ₀}/a², 2)`, and
   `√n`-Bahadur equivalence matching the Variational Laplace fixed-point asymptotics.

## Main declarations

* `Papers.arxiv_2507_17697.linearJointDens`, `Papers.arxiv_2507_17697.linearPosterior`,
  `Papers.arxiv_2507_17697.linearExactGaussianElbo`,
  `Papers.arxiv_2507_17697.log_evidence_eq_linearExactGaussianElbo_add_klDiv`,
  `Papers.arxiv_2507_17697.klDiv_prod_gaussianReal_linearPosterior_le_iff`.
* `Papers.arxiv_2507_17697.IsLinearGaussianVIFixedPoint`,
  `Papers.arxiv_2507_17697.exists_linearExactGaussianElbo_global_max`,
  `Papers.arxiv_2507_17697.IsLinearGaussianVIFixedPoint.of_isMaxOn`,
  `Papers.arxiv_2507_17697.exists_isLinearGaussianVIFixedPoint`.
* `Papers.arxiv_2507_17697.linear_exact_vi_rescaled_cov_entry_tendsto`,
  `Papers.arxiv_2507_17697.linear_exact_vi_bahadur_representation`.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):
* Section `sec:review` & `sec:linear` (`optimalGaussian`, `variationalbernstein`, L596,
  L812–840, L960–970, L1851–1868): exact mean-field Gaussian KL-minimizer `q*^{(n)}` and its
  asymptotic expansion in the linear model.
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_17697

/-! ### 1. Exact Posterior and Closed-Form Gaussian ELBO -/

section ExactPosteriorAndElbo

/-- Unnormalized joint density `p(y_0, ..., y_{n-1}, θ, λ)` of the linear Gaussian model on
`ℝ × ℝ`. -/
noncomputable def linearJointDens (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i)) *
    gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 *
    gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2

/-- Definitional unfolding of `linearJointDens`. -/
theorem linearJointDens_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) (p : ℝ × ℝ) :
    linearJointDens a m_θ s_θ m_lam s_lam n y p =
      (∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i)) *
        gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 *
        gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2 :=
  by rfl

/-- Strict positivity of `linearJointDens` whenever `s_θ ≠ 0` and `s_lam ≠ 0`. -/
theorem linearJointDens_pos (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (m_lam : ℝ) {s_lam : ℝ}
    (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ) (p : ℝ × ℝ) :
    0 < linearJointDens a m_θ s_θ m_lam s_lam n y p := by
  rw [linearJointDens_def]
  have h1 : ∀ i ∈ Finset.range n,
      0 < gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) := fun i _ ↦
    gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne'
  have h2 := gaussianPDFReal_pos m_θ (s_θ ^ 2).toNNReal p.1
    (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hs_θ)).ne'
  have h3 := gaussianPDFReal_pos m_lam (s_lam ^ 2).toNNReal p.2
    (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hs_lam)).ne'
  exact mul_pos (mul_pos (Finset.prod_pos h1) h2) h3

/-- Measurability of `linearJointDens`. -/
theorem measurable_linearJointDens (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    Measurable (linearJointDens a m_θ s_θ m_lam s_lam n y) := by
  have h_eq : linearJointDens a m_θ s_θ m_lam s_lam n y = fun p : ℝ × ℝ ↦
      (∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i)) *
        gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 *
        gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2 :=
    funext (linearJointDens_def a m_θ s_θ m_lam s_lam n y)
  rw [h_eq]
  have hlik : Measurable fun p : ℝ × ℝ ↦
      ∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) := by
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have hcomp : Measurable fun p : ℝ × ℝ ↦
        (a * p.1, (Real.exp p.2).toNNReal, y i) :=
      (measurable_const.mul measurable_fst).prodMk
        (((Real.measurable_exp.comp measurable_snd).real_toNNReal).prodMk measurable_const)
    exact measurable_uncurry_gaussianPDFReal.comp hcomp
  have hp1 : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 :=
    (measurable_gaussianPDFReal m_θ _).comp measurable_fst
  have hp2 : Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2 :=
    (measurable_gaussianPDFReal m_lam _).comp measurable_snd
  exact (hlik.mul hp1).mul hp2

/-- Integrability of `linearJointDens` with respect to Lebesgue measure on `ℝ × ℝ`. -/
theorem integrable_linearJointDens (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (m_lam : ℝ)
    {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ) :
    Integrable (linearJointDens a m_θ s_θ m_lam s_lam n y) (volume : Measure (ℝ × ℝ)) := by
  set C : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ n
  have hf : Integrable (fun θ : ℝ ↦ C * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal θ) volume :=
    (integrable_gaussianPDFReal m_θ _).const_mul C
  have hg : Integrable (fun lam : ℝ ↦ Real.exp ((-(n : ℝ) / 2) * lam) *
      gaussianPDFReal m_lam (s_lam ^ 2).toNNReal lam) volume := by
    have hv : (s_lam ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hs_lam)).ne'
    have hexp := integrable_exp_mul_gaussianReal (μ := m_lam) (v := (s_lam ^ 2).toNNReal)
      (-(n : ℝ) / 2)
    rw [gaussianReal_of_var_ne_zero _ hv,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hexp
    simpa only [toReal_gaussianPDF] using hexp
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      (C * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1) *
        (Real.exp ((-(n : ℝ) / 2) * p.2) * gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact hf.mul_prod hg
  refine hprod.mono (measurable_linearJointDens a m_θ s_θ m_lam s_lam n y).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  have hpos := linearJointDens_pos a m_θ hs_θ m_lam hs_lam n y p
  have hprod_nn : 0 ≤ (C * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1) *
      (Real.exp ((-(n : ℝ) / 2) * p.2) * gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2) :=
    mul_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
        (gaussianPDFReal_nonneg _ _ _))
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
  rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hprod_nn]
  have hbd_i : ∀ i ∈ Finset.range n,
      gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 / 2) := fun i _ ↦ by
    rw [gaussianPDFReal_def, Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hle1 : Real.exp (-(y i - a * p.1) ^ 2 / (2 * Real.exp p.2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hsqrt : (Real.sqrt (2 * Real.pi * Real.exp p.2))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 / 2) := by
      rw [Real.sqrt_mul (by positivity), mul_inv, ← Real.exp_half, ← Real.exp_neg, neg_div]
    calc (Real.sqrt (2 * Real.pi * Real.exp p.2))⁻¹ *
          Real.exp (-(y i - a * p.1) ^ 2 / (2 * Real.exp p.2))
        ≤ (Real.sqrt (2 * Real.pi * Real.exp p.2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 / 2) := by rw [mul_one, hsqrt]
  have hprod_bd :
      ∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) ≤
        C * Real.exp ((-(n : ℝ) / 2) * p.2) := by
    have h1 : ∀ s : Finset ℕ,
        (∀ i ∈ s, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 / 2)) →
        ∏ i ∈ s, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i) ≤
          ∏ _i ∈ s, ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-p.2 / 2)) := by
      intro s hs
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hs i (Finset.mem_insert_self i s))
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
          (Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _) (by positivity)
    have h1' := h1 (Finset.range n) hbd_i
    rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul] at h1'
    exact h1'.trans_eq (by congr 2; ring)
  rw [linearJointDens_def]
  have h2_nn := gaussianPDFReal_nonneg m_θ (s_θ ^ 2).toNNReal p.1
  have h3_nn := gaussianPDFReal_nonneg m_lam (s_lam ^ 2).toNNReal p.2
  calc (∏ i ∈ Finset.range n, gaussianPDFReal (a * p.1) (Real.exp p.2).toNNReal (y i)) *
        gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 *
        gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2
      ≤ (C * Real.exp ((-(n : ℝ) / 2) * p.2)) *
          gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1 *
          gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2 := by gcongr
    _ = (C * gaussianPDFReal m_θ (s_θ ^ 2).toNNReal p.1) *
          (Real.exp ((-(n : ℝ) / 2) * p.2) * gaussianPDFReal m_lam (s_lam ^ 2).toNNReal p.2) := by
        ring

/-- Strict positivity of the marginal evidence `∫ p, linearJointDens ... p ∂volume`. -/
theorem integral_pos_linearJointDens (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (m_lam : ℝ)
    {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ) :
    0 < ∫ p, linearJointDens a m_θ s_θ m_lam s_lam n y p ∂(volume : Measure (ℝ × ℝ)) := by
  rw [integral_pos_iff_support_of_nonneg
    (fun p ↦ (linearJointDens_pos a m_θ hs_θ m_lam hs_lam n y p).le)
    (integrable_linearJointDens a m_θ hs_θ m_lam hs_lam n y)]
  rw [Function.support_eq_univ fun p ↦ (linearJointDens_pos a m_θ hs_θ m_lam hs_lam n y p).ne',
    Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  simp

/-- Exact posterior distribution on `ℝ × ℝ` for `(θ, λ)` in the linear Gaussian model. -/
noncomputable def linearPosterior (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun p ↦
    ENNReal.ofReal (linearJointDens a m_θ s_θ m_lam s_lam n y p /
      ∫ q, linearJointDens a m_θ s_θ m_lam s_lam n y q ∂(volume : Measure (ℝ × ℝ)))

/-- Definitional unfolding of `linearPosterior`. -/
theorem linearPosterior_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    linearPosterior a m_θ s_θ m_lam s_lam n y =
      (volume : Measure (ℝ × ℝ)).withDensity fun p ↦
        ENNReal.ofReal (linearJointDens a m_θ s_θ m_lam s_lam n y p /
          ∫ q, linearJointDens a m_θ s_θ m_lam s_lam n y q ∂(volume : Measure (ℝ × ℝ))) :=
  by rfl

/-- `linearPosterior` is a probability measure whenever `s_θ ≠ 0` and `s_lam ≠ 0`. -/
theorem isProbabilityMeasure_linearPosterior (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : s_θ ≠ 0) (m_lam : ℝ)
    {s_lam : ℝ} (hs_lam : s_lam ≠ 0) (n : ℕ) (y : ℕ → ℝ) :
    IsProbabilityMeasure (linearPosterior a m_θ s_θ m_lam s_lam n y) := by
  set Z : ℝ := ∫ q, linearJointDens a m_θ s_θ m_lam s_lam n y q ∂(volume : Measure (ℝ × ℝ))
  have hZ : 0 < Z := integral_pos_linearJointDens a m_θ hs_θ m_lam hs_lam n y
  have hint := integrable_linearJointDens a m_θ hs_θ m_lam hs_lam n y
  constructor
  rw [linearPosterior_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z)
      (Eventually.of_forall fun p ↦ div_nonneg
        (linearJointDens_pos a m_θ hs_θ m_lam hs_lam n y p).le hZ.le),
    integral_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Exact closed-form Gaussian ELBO for the mean-field variational family
`q(θ, λ) = N(μ_θ, σ_θ) × N(μ_λ, σ_λ)` in the linear Gaussian model. -/
noncomputable def linearExactGaussianElbo (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -2⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
      (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
    (n : ℝ) / 2 * x.2.2.1 -
    ((x.1 - m_θ) ^ 2 + x.2.1) / (2 * s_θ ^ 2) -
    ((x.2.2.1 - m_lam) ^ 2 + x.2.2.2) / (2 * s_lam ^ 2) +
    2⁻¹ * Real.log x.2.1 + 2⁻¹ * Real.log x.2.2.2 -
    (n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log s_θ - Real.log s_lam + 1

/-- Definitional unfolding of `linearExactGaussianElbo`. -/
theorem linearExactGaussianElbo_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x =
      -2⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
          (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
        (n : ℝ) / 2 * x.2.2.1 -
        ((x.1 - m_θ) ^ 2 + x.2.1) / (2 * s_θ ^ 2) -
        ((x.2.2.1 - m_lam) ^ 2 + x.2.2.2) / (2 * s_lam ^ 2) +
        2⁻¹ * Real.log x.2.1 + 2⁻¹ * Real.log x.2.2.2 -
        (n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log s_θ - Real.log s_lam + 1 :=
  by rfl

private lemma gaussianReal_prod_eq_withDensity (μ₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) :
    (gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun p : ℝ × ℝ ↦ gaussianPDF μ₁ v₁ p.1 * gaussianPDF μ₂ v₂ p.2) := by
  rw [gaussianReal_of_var_ne_zero _ hv₁, gaussianReal_of_var_ne_zero _ hv₂,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    Measure.volume_eq_prod]

private lemma integrable_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2) (gaussianReal μ v) :=
  InformationTheory.integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) c

private lemma integral_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂(gaussianReal μ v) = (v : ℝ) + (μ - c) ^ 2 := by
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using
    InformationTheory.integral_sub_sq_eq_variance_add_sq
      (P := gaussianReal μ v) (memLp_id_gaussianReal 2) c

private lemma integral_affine_sq_gaussianReal (a μ : ℝ) (v : ℝ≥0) (y : ℝ) :
    ∫ θ, (y - a * θ) ^ 2 ∂(gaussianReal μ v) = (y - a * μ) ^ 2 + a ^ 2 * (v : ℝ) := by
  have hfun : (fun θ : ℝ ↦ (y - a * θ) ^ 2) =
      fun θ ↦ y ^ 2 - 2 * a * y * θ + a ^ 2 * θ ^ 2 := funext fun _ ↦ by ring
  have h1 : Integrable (fun θ : ℝ ↦ θ) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have h2 : Integrable (fun θ : ℝ ↦ θ ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1a : Integrable (fun _ : ℝ ↦ y ^ 2) (gaussianReal μ v) := integrable_const _
  have h1b : Integrable (fun θ : ℝ ↦ 2 * a * y * θ) (gaussianReal μ v) := h1.const_mul _
  have h1' : Integrable (fun θ : ℝ ↦ y ^ 2 - 2 * a * y * θ) (gaussianReal μ v) := h1a.sub h1b
  have h2' : Integrable (fun θ : ℝ ↦ a ^ 2 * θ ^ 2) (gaussianReal μ v) := h2.const_mul _
  rw [hfun, integral_add h1' h2', integral_sub h1a h1b, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]
  ring

private lemma gaussianReal_prod_elbo_data {a m_θ s_θ m_lam s_lam : ℝ} (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (n : ℕ) (y : ℕ → ℝ) {μ_θ σ_θ μ_lam σ_lam : ℝ} (hσ_θ : 0 < σ_θ)
    (hσ_lam : 0 < σ_lam) :
    let q := (gaussianReal μ_θ σ_θ.toNNReal).prod (gaussianReal μ_lam σ_lam.toNNReal)
    q ≪ (volume : Measure (ℝ × ℝ)) ∧
      Integrable (fun p ↦ Real.log (q.rnDeriv volume p).toReal) q ∧
      Integrable (fun p ↦ Real.log (linearJointDens a m_θ s_θ m_lam s_lam n y p)) q ∧
      ∫ p, Real.log (linearJointDens a m_θ s_θ m_lam s_lam n y p) ∂q -
          ∫ p, Real.log (q.rnDeriv volume p).toReal ∂q =
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam) := by
  set v₁ : ℝ≥0 := σ_θ.toNNReal; set v₂ : ℝ≥0 := σ_lam.toNNReal
  have hv₁ : v₁ ≠ 0 := (Real.toNNReal_pos.mpr hσ_θ).ne'
  have hv₂ : v₂ ≠ 0 := (Real.toNNReal_pos.mpr hσ_lam).ne'
  have hv₁_coe : (v₁ : ℝ) = σ_θ := Real.coe_toNNReal _ hσ_θ.le
  have hv₂_coe : (v₂ : ℝ) = σ_lam := Real.coe_toNNReal _ hσ_lam.le
  set q₁ := gaussianReal μ_θ v₁; set q₂ := gaussianReal μ_lam v₂
  set q := q₁.prod q₂
  have hdens : q = (volume : Measure (ℝ × ℝ)).withDensity
      (fun p ↦ gaussianPDF μ_θ v₁ p.1 * gaussianPDF μ_lam v₂ p.2) :=
    gaussianReal_prod_eq_withDensity μ_θ hv₁ μ_lam hv₂
  have hq_ac : q ≪ (volume : Measure (ℝ × ℝ)) := by
    rw [hdens]; exact withDensity_absolutelyContinuous _ _
  have hrn : q.rnDeriv (volume : Measure (ℝ × ℝ)) =ᵐ[volume]
      fun p ↦ gaussianPDF μ_θ v₁ p.1 * gaussianPDF μ_lam v₂ p.2 := by
    rw [hdens]
    exact Measure.rnDeriv_withDensity _ ((measurable_gaussianPDF _ _).comp measurable_fst |>.mul
      ((measurable_gaussianPDF _ _).comp measurable_snd))
  have hlog_rn_ae : (fun p ↦ Real.log (q.rnDeriv (volume : Measure (ℝ × ℝ)) p).toReal) =ᵐ[q]
      fun p ↦ (-2⁻¹ * Real.log (2 * Real.pi * σ_θ) - 2⁻¹ * (p.1 - μ_θ) ^ 2 / σ_θ) +
        (-2⁻¹ * Real.log (2 * Real.pi * σ_lam) - 2⁻¹ * (p.2 - μ_lam) ^ 2 / σ_lam) := by
    filter_upwards [hq_ac hrn] with p hp
    rw [hp, ENNReal.toReal_mul, toReal_gaussianPDF, toReal_gaussianPDF,
      Real.log_mul (gaussianPDFReal_pos _ _ _ hv₁).ne' (gaussianPDFReal_pos _ _ _ hv₂).ne',
      gaussianPDFReal_def, gaussianPDFReal_def, hv₁_coe, hv₂_coe,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))) (Real.exp_ne_zero _),
      Real.log_inv, Real.log_inv, Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      Real.log_exp, Real.log_exp]
    ring
  have h_rn1_int : Integrable (fun x : ℝ ↦
      -2⁻¹ * Real.log (2 * Real.pi * σ_θ) - 2⁻¹ * (x - μ_θ) ^ 2 / σ_θ) q₁ :=
    (integrable_const _).sub (((integrable_sub_sq_gaussianReal μ_θ v₁ μ_θ).const_mul _).div_const _)
  have h_rn2_int : Integrable (fun y : ℝ ↦
      -2⁻¹ * Real.log (2 * Real.pi * σ_lam) - 2⁻¹ * (y - μ_lam) ^ 2 / σ_lam) q₂ :=
    (integrable_const _).sub
      (((integrable_sub_sq_gaussianReal μ_lam v₂ μ_lam).const_mul _).div_const _)
  have hq_log_sum_int : Integrable (fun p : ℝ × ℝ ↦
      (-2⁻¹ * Real.log (2 * Real.pi * σ_θ) - 2⁻¹ * (p.1 - μ_θ) ^ 2 / σ_θ) +
        (-2⁻¹ * Real.log (2 * Real.pi * σ_lam) - 2⁻¹ * (p.2 - μ_lam) ^ 2 / σ_lam)) q :=
    (h_rn1_int.comp_fst q₂).add (h_rn2_int.comp_snd q₁)
  have hq_log_int : Integrable (fun p ↦ Real.log (q.rnDeriv volume p).toReal) q :=
    hq_log_sum_int.congr hlog_rn_ae.symm
  have hint_fst : ∀ {f : ℝ → ℝ}, Integrable f q₁ → ∫ p : ℝ × ℝ, f p.1 ∂q = ∫ x, f x ∂q₁ := by
    intro f hf
    dsimp only [q]
    rw [integral_prod _ (hf.comp_fst q₂)]
    simp [integral_const, probReal_univ]
  have hint_snd : ∀ {g : ℝ → ℝ}, Integrable g q₂ → ∫ p : ℝ × ℝ, g p.2 ∂q = ∫ y, g y ∂q₂ := by
    intro g hg
    dsimp only [q]
    rw [integral_prod _ (hg.comp_snd q₁)]
    simp [integral_const, probReal_univ]
  have h_ent : -∫ p, Real.log (q.rnDeriv volume p).toReal ∂q =
      Real.log (2 * Real.pi) + 2⁻¹ * Real.log σ_θ + 2⁻¹ * Real.log σ_lam + 1 := by
    rw [integral_congr_ae hlog_rn_ae,
      integral_add (h_rn1_int.comp_fst q₂) (h_rn2_int.comp_snd q₁),
      hint_fst h_rn1_int, hint_snd h_rn2_int,
      integral_sub (integrable_const _)
        (((integrable_sub_sq_gaussianReal μ_θ v₁ μ_θ).const_mul _).div_const _),
      integral_sub (integrable_const _)
        (((integrable_sub_sq_gaussianReal μ_lam v₂ μ_lam).const_mul _).div_const _),
      integral_const, integral_const, integral_div, integral_div,
      integral_const_mul, integral_const_mul, integral_sub_sq_gaussianReal,
      integral_sub_sq_gaussianReal, hv₁_coe, hv₂_coe,
      Real.log_mul (by positivity) hσ_θ.ne', Real.log_mul (by positivity) hσ_lam.ne']
    simp_rw [probReal_univ, one_smul, sub_self, zero_pow two_ne_zero]
    field_simp [hσ_θ.ne', hσ_lam.ne']; ring
  set C_norm : ℝ := (n : ℝ) / 2 * Real.log (2 * Real.pi) +
    2⁻¹ * Real.log (2 * Real.pi * s_θ ^ 2) + 2⁻¹ * Real.log (2 * Real.pi * s_lam ^ 2)
  have hlogj_eq : (fun p : ℝ × ℝ ↦ Real.log (linearJointDens a m_θ s_θ m_lam s_lam n y p)) =
      fun p ↦ (-2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp (-p.2))) +
        (-(n : ℝ) / 2 * p.2 - 2⁻¹ * (p.2 - m_lam) ^ 2 / s_lam ^ 2) +
        (-2⁻¹ * (p.1 - m_θ) ^ 2 / s_θ ^ 2 - C_norm) := funext fun p ↦ by
    have h1 := Finset.prod_pos fun i (_ : i ∈ Finset.range n) ↦
      gaussianPDFReal_pos (a * p.1) (Real.exp p.2).toNNReal (y i)
        (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne'
    have h2 := gaussianPDFReal_pos m_θ (s_θ ^ 2).toNNReal p.1
      (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hs_θ.ne')).ne'
    have h3 := gaussianPDFReal_pos m_lam (s_lam ^ 2).toNNReal p.2
      (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hs_lam.ne')).ne'
    have hlin := linearLogJoint_eq_log_gaussianPDFReal a m_θ hs_θ.ne' m_lam hs_lam.ne' n y p.1 p.2
    rw [linearJointDens_def, Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_prod fun i _ ↦ (gaussianPDFReal_pos _ _ _
        (Real.toNNReal_pos.mpr (Real.exp_pos _)).ne').ne', hlin, linearLogJoint_def,
      Real.exp_neg]
    dsimp only [C_norm]; ring
  have hθ_i_int : ∀ i : ℕ, Integrable (fun θ : ℝ ↦ (y i - a * θ) ^ 2) q₁ := fun i ↦ by
    have h1 : Integrable (fun θ : ℝ ↦ θ) q₁ :=
      (memLp_id_gaussianReal (μ := μ_θ) (v := v₁) 2).integrable one_le_two
    have h2 : Integrable (fun θ : ℝ ↦ θ ^ 2) q₁ :=
      (memLp_id_gaussianReal (μ := μ_θ) (v := v₁) 2).integrable_sq
    rw [show (fun θ : ℝ ↦ (y i - a * θ) ^ 2) =
        fun θ ↦ y i ^ 2 - 2 * a * y i * θ + a ^ 2 * θ ^ 2 from funext fun _ ↦ by ring]
    exact ((integrable_const _).sub (h1.const_mul _)).add (h2.const_mul _)
  have hθ_sum_int : Integrable (fun θ : ℝ ↦ ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2) q₁ :=
    integrable_finsetSum _ fun i _ ↦ hθ_i_int i
  have hlam_exp_int : Integrable (fun l : ℝ ↦ Real.exp ((-1 : ℝ) * l)) q₂ :=
    integrable_exp_mul_gaussianReal (-1)
  have hterm1_int : Integrable (fun p : ℝ × ℝ ↦
      -2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp (-p.2))) q := by
    simpa [neg_one_mul] using (hθ_sum_int.mul_prod hlam_exp_int).const_mul (-2⁻¹ : ℝ)
  have hterm2_int : Integrable (fun l : ℝ ↦
      -(n : ℝ) / 2 * l - 2⁻¹ * (l - m_lam) ^ 2 / s_lam ^ 2) q₂ :=
    (((memLp_id_gaussianReal 2).integrable one_le_two).const_mul _).sub
      (((integrable_sub_sq_gaussianReal μ_lam v₂ m_lam).const_mul _).div_const _)
  have hterm3_int : Integrable (fun θ : ℝ ↦ -2⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 - C_norm) q₁ :=
    (((integrable_sub_sq_gaussianReal μ_θ v₁ m_θ).const_mul _).div_const _).sub
      (integrable_const _)
  have h2_int : Integrable (fun p : ℝ × ℝ ↦
      -(n : ℝ) / 2 * p.2 - 2⁻¹ * (p.2 - m_lam) ^ 2 / s_lam ^ 2) q := hterm2_int.comp_snd q₁
  have h3_int : Integrable (fun p : ℝ × ℝ ↦
      -2⁻¹ * (p.1 - m_θ) ^ 2 / s_θ ^ 2 - C_norm) q := hterm3_int.comp_fst q₂
  have h12_int : Integrable (fun p : ℝ × ℝ ↦
      -2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp (-p.2)) +
        (-(n : ℝ) / 2 * p.2 - 2⁻¹ * (p.2 - m_lam) ^ 2 / s_lam ^ 2)) q :=
    hterm1_int.add h2_int
  have hlogj_int : Integrable (fun p ↦ Real.log (linearJointDens a m_θ s_θ m_lam s_lam n y p))
      q := by
    rw [hlogj_eq]; exact h12_int.add h3_int
  have h_lik_int : ∫ p, -2⁻¹ * ((∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp (-p.2)) ∂q =
      -2⁻¹ * Real.exp (-μ_lam + σ_lam / 2) *
        (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ) := by
    have hev : (fun p : ℝ × ℝ ↦
        (∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp (-p.2)) =
        fun p ↦ (∑ i ∈ Finset.range n, (y i - a * p.1) ^ 2) * Real.exp ((-1 : ℝ) * p.2) :=
      funext fun p ↦ by rw [neg_one_mul]
    rw [integral_const_mul, hev]
    dsimp only [q]
    rw [integral_prod_mul (fun θ ↦ ∑ i ∈ Finset.range n, (y i - a * θ) ^ 2)
        (fun l ↦ Real.exp ((-1 : ℝ) * l)),
      integral_exp_mul_gaussianReal μ_lam v₂ (-1), hv₂_coe,
      integral_finsetSum _ fun i _ ↦ hθ_i_int i]
    dsimp only [q₁]
    simp_rw [integral_affine_sq_gaussianReal, hv₁_coe, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show (-1 : ℝ) * μ_lam + (-1) ^ 2 * σ_lam / 2 = -μ_lam + σ_lam / 2 by ring]; ring
  have h_p2_int : ∫ p, (-(n : ℝ) / 2 * p.2 - 2⁻¹ * (p.2 - m_lam) ^ 2 / s_lam ^ 2) ∂q =
      -(n : ℝ) / 2 * μ_lam - ((μ_lam - m_lam) ^ 2 + σ_lam) / (2 * s_lam ^ 2) := by
    rw [hint_snd hterm2_int]
    dsimp only [q₂]
    have hi1 : Integrable (fun y : ℝ ↦ -(n : ℝ) / 2 * y) (gaussianReal μ_lam v₂) :=
      ((memLp_id_gaussianReal 2).integrable one_le_two).const_mul _
    have hi2 : Integrable (fun y : ℝ ↦ 2⁻¹ * (y - m_lam) ^ 2 / s_lam ^ 2)
        (gaussianReal μ_lam v₂) :=
      ((integrable_sub_sq_gaussianReal μ_lam v₂ m_lam).const_mul _).div_const _
    rw [integral_sub hi1 hi2, integral_const_mul, integral_id_gaussianReal, integral_div,
      integral_const_mul, integral_sub_sq_gaussianReal, hv₂_coe]; ring
  have h_p1_int : ∫ p, (-2⁻¹ * (p.1 - m_θ) ^ 2 / s_θ ^ 2 - C_norm) ∂q =
      -((μ_θ - m_θ) ^ 2 + σ_θ) / (2 * s_θ ^ 2) - C_norm := by
    rw [hint_fst hterm3_int]
    dsimp only [q₁]
    rw [integral_sub (((integrable_sub_sq_gaussianReal μ_θ v₁ m_θ).const_mul _).div_const _)
        (integrable_const _),
      integral_div, integral_const_mul, integral_sub_sq_gaussianReal, hv₁_coe,
      integral_const, probReal_univ, one_smul]; ring
  refine ⟨hq_ac, hq_log_int, hlogj_int, ?_⟩
  rw [sub_eq_add_neg, h_ent, hlogj_eq, integral_add h12_int h3_int,
    integral_add hterm1_int h2_int, h_lik_int, h_p2_int, h_p1_int,
    show C_norm = (n : ℝ) / 2 * Real.log (2 * Real.pi) + Real.log (2 * Real.pi) +
        Real.log s_θ + Real.log s_lam by
      dsimp only [C_norm]
      rw [Real.log_mul (by positivity) (sq_pos_of_pos hs_θ).ne',
        Real.log_mul (by positivity) (sq_pos_of_pos hs_lam).ne',
        Real.log_pow, Real.log_pow, Nat.cast_ofNat]; ring,
    linearExactGaussianElbo_def]
  ring

/-- **ELBO–KL decomposition for the linear-model exact Gaussian variational family**: for `0 < s_θ`,
`0 < s_lam`, `0 < σ_θ`, `0 < σ_lam`, the KL divergence `klDiv q (linearPosterior ...)` is finite and
satisfies `log Z = linearExactGaussianElbo ... + (klDiv q (linearPosterior ...)).toReal`. -/
theorem log_evidence_eq_linearExactGaussianElbo_add_klDiv {a m_θ s_θ m_lam s_lam : ℝ}
    (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) (n : ℕ) (y : ℕ → ℝ) {μ_θ σ_θ μ_lam σ_lam : ℝ}
    (hσ_θ : 0 < σ_θ) (hσ_lam : 0 < σ_lam) :
    let q := (gaussianReal μ_θ σ_θ.toNNReal).prod (gaussianReal μ_lam σ_lam.toNNReal)
    let Z := ∫ p, linearJointDens a m_θ s_θ m_lam s_lam n y p ∂(volume : Measure (ℝ × ℝ))
    klDiv q (linearPosterior a m_θ s_θ m_lam s_lam n y) ≠ ∞ ∧
      Real.log Z =
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam) +
          (klDiv q (linearPosterior a m_θ s_θ m_lam s_lam n y)).toReal := by
  intro q Z
  have hZ_pos : 0 < Z := integral_pos_linearJointDens a m_θ hs_θ.ne' m_lam hs_lam.ne' n y
  have hjoint_meas := measurable_linearJointDens a m_θ s_θ m_lam s_lam n y
  have hjoint_pos := linearJointDens_pos a m_θ hs_θ.ne' m_lam hs_lam.ne' n y
  have hjoint_int := integrable_linearJointDens a m_θ hs_θ.ne' m_lam hs_lam.ne' n y
  obtain ⟨hq_ac, hq_log, hlogj_int, helbo⟩ :=
    gaussianReal_prod_elbo_data hs_θ hs_lam n y hσ_θ hσ_lam
  have hdecomp := log_evidence_eq_elbo_add_klDiv hZ_pos hjoint_meas hjoint_pos rfl hjoint_int
    hq_ac hq_log hlogj_int
  have hpost_rn : (linearPosterior a m_θ s_θ m_lam s_lam n y).rnDeriv volume =ᵐ[volume]
      fun p ↦ ENNReal.ofReal (linearJointDens a m_θ s_θ m_lam s_lam n y p / Z) :=
    Measure.rnDeriv_withDensity volume (hjoint_meas.div_const Z).ennreal_ofReal
  have hq_post_ac : q ≪ linearPosterior a m_θ s_θ m_lam s_lam n y :=
    hq_ac.trans (absolutelyContinuous_withDensity_ofReal (hjoint_meas.div_const Z).aemeasurable
      (Eventually.of_forall fun p ↦ div_pos (hjoint_pos p) hZ_pos))
  have hllr_int : Integrable (llr q (linearPosterior a m_θ s_θ m_lam s_lam n y)) q := by
    have _ := isProbabilityMeasure_linearPosterior a m_θ hs_θ.ne' m_lam hs_lam.ne' n y
    have hq_rn_pos : ∀ᵐ p ∂q, 0 < (q.rnDeriv volume p).toReal := by
      filter_upwards [Measure.rnDeriv_pos hq_ac, hq_ac (Measure.rnDeriv_lt_top q volume)] with
        p h0 ht
      exact ENNReal.toReal_pos h0.ne' ht.ne
    have hllr_ae : llr q (linearPosterior a m_θ s_θ m_lam s_lam n y) =ᵐ[q]
        fun p ↦ Real.log (q.rnDeriv volume p).toReal -
          Real.log (linearJointDens a m_θ s_θ m_lam s_lam n y p) + Real.log Z := by
      have hchain := hq_ac (Measure.rnDeriv_mul_rnDeriv
        (μ := q) (ν := linearPosterior a m_θ s_θ m_lam s_lam n y) (κ := volume) hq_post_ac)
      filter_upwards [hchain, hq_ac hpost_rn, hq_rn_pos,
        hq_ac (Measure.rnDeriv_lt_top q volume),
        hq_post_ac (Measure.rnDeriv_lt_top q _)] with p hmul hp hpos _ _
      have hprod : (q.rnDeriv (linearPosterior a m_θ s_θ m_lam s_lam n y) p).toReal *
          (linearJointDens a m_θ s_θ m_lam s_lam n y p / Z) = (q.rnDeriv volume p).toReal := by
        have h1 := congr_arg ENNReal.toReal hmul
        rw [Pi.mul_apply, ENNReal.toReal_mul, hp,
          ENNReal.toReal_ofReal (div_pos (hjoint_pos p) hZ_pos).le] at h1
        exact h1
      have hqp : (q.rnDeriv (linearPosterior a m_θ s_θ m_lam s_lam n y) p).toReal =
          (q.rnDeriv volume p).toReal / (linearJointDens a m_θ s_θ m_lam s_lam n y p / Z) :=
        (eq_div_iff (div_pos (hjoint_pos p) hZ_pos).ne').mpr hprod
      rw [llr_def]; dsimp only
      rw [hqp, Real.log_div hpos.ne' (div_pos (hjoint_pos p) hZ_pos).ne',
        Real.log_div (hjoint_pos p).ne' hZ_pos.ne']; ring
    exact ((hq_log.sub hlogj_int).add (integrable_const _)).congr hllr_ae.symm
  refine ⟨klDiv_ne_top hq_post_ac hllr_int, ?_⟩
  rw [← helbo]
  exact hdecomp

/-- If either variance vanishes, the mean-field product Gaussian is singular with respect to
`linearPosterior` and thus has infinite KL divergence. -/
theorem klDiv_prod_gaussianReal_linearPosterior_eq_top_of_zero {a m_θ s_θ m_lam s_lam : ℝ}
    (n : ℕ) (y : ℕ → ℝ) (μ_θ μ_lam : ℝ) {v_θ v_lam : ℝ≥0} (h0 : v_θ = 0 ∨ v_lam = 0) :
    klDiv ((gaussianReal μ_θ v_θ).prod (gaussianReal μ_lam v_lam))
      (linearPosterior a m_θ s_θ m_lam s_lam n y) = ∞ := by
  refine klDiv_of_not_ac fun hac ↦ ?_
  rcases h0 with rfl | rfl
  · have hq : ((gaussianReal μ_θ 0).prod (gaussianReal μ_lam v_lam)) ({μ_θ} ×ˢ univ) = 1 := by
      rw [gaussianReal_zero_var, Measure.dirac_prod,
        Measure.map_apply measurable_prodMk_left ((measurableSet_singleton _).prod .univ),
        show Prod.mk μ_θ ⁻¹' ({μ_θ} ×ˢ univ) = univ by ext; simp, measure_univ]
    have hp : linearPosterior a m_θ s_θ m_lam s_lam n y ({μ_θ} ×ˢ univ) = 0 :=
      withDensity_absolutelyContinuous _ _ (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
    exact one_ne_zero (hq.symm.trans (hac hp))
  · have hq : ((gaussianReal μ_θ v_θ).prod (gaussianReal μ_lam 0)) (univ ×ˢ {μ_lam}) = 1 := by
      rw [Measure.prod_prod, gaussianReal_zero_var, measure_univ, one_mul,
        Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    have hp : linearPosterior a m_θ s_θ m_lam s_lam n y (univ ×ˢ {μ_lam}) = 0 :=
      withDensity_absolutelyContinuous _ _ (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero])
    exact one_ne_zero (hq.symm.trans (hac hp))

/-- KL minimization among non-degenerate mean-field Gaussian distributions is equivalent to
maximizing `linearExactGaussianElbo`. -/
theorem klDiv_prod_gaussianReal_linearPosterior_le_iff {a m_θ s_θ m_lam s_lam : ℝ}
    (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam) (n : ℕ) (y : ℕ → ℝ)
    {x₁ x₂ : ℝ × ℝ × ℝ × ℝ} (h₁ : 0 < x₁.2.1 ∧ 0 < x₁.2.2.2) (h₂ : 0 < x₂.2.1 ∧ 0 < x₂.2.2.2) :
    klDiv ((gaussianReal x₁.1 x₁.2.1.toNNReal).prod (gaussianReal x₁.2.2.1 x₁.2.2.2.toNNReal))
        (linearPosterior a m_θ s_θ m_lam s_lam n y) ≤
      klDiv ((gaussianReal x₂.1 x₂.2.1.toNNReal).prod (gaussianReal x₂.2.2.1 x₂.2.2.2.toNNReal))
        (linearPosterior a m_θ s_θ m_lam s_lam n y) ↔
      linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x₂ ≤
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x₁ := by
  obtain ⟨hf₁, hZ₁⟩ := log_evidence_eq_linearExactGaussianElbo_add_klDiv (a := a) (m_θ := m_θ)
    hs_θ (m_lam := m_lam) hs_lam n y h₁.1 h₁.2
  obtain ⟨hf₂, hZ₂⟩ := log_evidence_eq_linearExactGaussianElbo_add_klDiv (a := a) (m_θ := m_θ)
    hs_θ (m_lam := m_lam) hs_lam n y h₂.1 h₂.2
  rw [← ENNReal.toReal_le_toReal hf₁ hf₂]
  constructor <;> intro h <;> linarith

end ExactPosteriorAndElbo

/-! ### 2. Global Maximizers, Stationarity, and `IsLinearGaussianVIFixedPoint` -/

section GlobalMaxAndFixedPoints

/-- First-order stationarity predicate for exact mean-field Gaussian variational inference in the
linear Gaussian model: `0 < σ_θ`, `0 < σ_lam`, and all four partial derivatives of
`linearExactGaussianElbo` vanish at `(μ_θ, σ_θ, μ_lam, σ_lam)`. -/
def IsLinearGaussianVIFixedPoint (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) : Prop :=
  0 < x.2.1 ∧ 0 < x.2.2.2 ∧
    a * Real.exp (-x.2.2.1 + x.2.2.2 / 2) * (∑ i ∈ Finset.range n, (y i - a * x.1)) -
        (x.1 - m_θ) / s_θ ^ 2 = 0 ∧
      -2⁻¹ * ((n : ℝ) * a ^ 2 * Real.exp (-x.2.2.1 + x.2.2.2 / 2) + 1 / s_θ ^ 2) +
        (2 * x.2.1)⁻¹ = 0 ∧
      2⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
          (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
        (n : ℝ) / 2 - (x.2.2.1 - m_lam) / s_lam ^ 2 = 0 ∧
      -4⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
          (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
        (2 * s_lam ^ 2)⁻¹ + (2 * x.2.2.2)⁻¹ = 0

/-- Definitional unfolding of `IsLinearGaussianVIFixedPoint`. -/
theorem isLinearGaussianVIFixedPoint_def (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (x : ℝ × ℝ × ℝ × ℝ) :
    IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x =
      (0 < x.2.1 ∧ 0 < x.2.2.2 ∧
        a * Real.exp (-x.2.2.1 + x.2.2.2 / 2) * (∑ i ∈ Finset.range n, (y i - a * x.1)) -
            (x.1 - m_θ) / s_θ ^ 2 = 0 ∧
          -2⁻¹ * ((n : ℝ) * a ^ 2 * Real.exp (-x.2.2.1 + x.2.2.2 / 2) + 1 / s_θ ^ 2) +
            (2 * x.2.1)⁻¹ = 0 ∧
          2⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
              (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
            (n : ℝ) / 2 - (x.2.2.1 - m_lam) / s_lam ^ 2 = 0 ∧
          -4⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
              (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) -
            (2 * s_lam ^ 2)⁻¹ + (2 * x.2.2.2)⁻¹ = 0) :=
  by rfl

/-- Componentwise characterization of `IsLinearGaussianVIFixedPoint`. -/
theorem isLinearGaussianVIFixedPoint_iff (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (μ_θ σ_θ μ_lam σ_lam : ℝ) :
    IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, σ_lam) ↔
      0 < σ_θ ∧ 0 < σ_lam ∧
        a * Real.exp (-μ_lam + σ_lam / 2) * (∑ i ∈ Finset.range n, (y i - a * μ_θ)) -
            (μ_θ - m_θ) / s_θ ^ 2 = 0 ∧
          -2⁻¹ * ((n : ℝ) * a ^ 2 * Real.exp (-μ_lam + σ_lam / 2) + 1 / s_θ ^ 2) +
            (2 * σ_θ)⁻¹ = 0 ∧
          2⁻¹ * Real.exp (-μ_lam + σ_lam / 2) *
              (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ) -
            (n : ℝ) / 2 - (μ_lam - m_lam) / s_lam ^ 2 = 0 ∧
          -4⁻¹ * Real.exp (-μ_lam + σ_lam / 2) *
              (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ) -
            (2 * s_lam ^ 2)⁻¹ + (2 * σ_lam)⁻¹ = 0 := by
  rw [isLinearGaussianVIFixedPoint_def]

private lemma log_half_sub_div_le (s v : ℝ) (hs : 0 < s) (hv : 0 < v) :
    2⁻¹ * Real.log v - v / (2 * s ^ 2) ≤ 2⁻¹ * Real.log (s ^ 2) - 2⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv (sq_pos_of_pos hs))
  rw [Real.log_div hv.ne' (sq_pos_of_pos hs).ne'] at h
  have h' : v / (2 * s ^ 2) = 2⁻¹ * (v / s ^ 2) := by ring
  linarith

private lemma neg_quad_linear_le (m s : ℝ) (hs : 0 < s) (n : ℕ) (l : ℝ) :
    -(n : ℝ) / 2 * l - (l - m) ^ 2 / (2 * s ^ 2) ≤
      (n : ℝ) ^ 2 * s ^ 2 / 8 - (n : ℝ) / 2 * m := by
  have hs2 : 0 < 2 * s ^ 2 := by positivity
  have h : 0 ≤ (l - (m - (n : ℝ) * s ^ 2 / 2)) ^ 2 / (2 * s ^ 2) := by positivity
  linarith [show -(n : ℝ) / 2 * l - (l - m) ^ 2 / (2 * s ^ 2) =
    (n : ℝ) ^ 2 * s ^ 2 / 8 - (n : ℝ) / 2 * m -
      (l - (m - (n : ℝ) * s ^ 2 / 2)) ^ 2 / (2 * s ^ 2) by field_simp [hs.ne']; ring]

/-- Unconditional global maximizer existence for `linearExactGaussianElbo` on the open positive-
variance domain `{x : ℝ × ℝ × ℝ × ℝ | 0 < x.2.1 ∧ 0 < x.2.2.2}`. -/
theorem exists_linearExactGaussianElbo_global_max (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ)
    (m_lam : ℝ) {s_lam : ℝ} (hs_lam : 0 < s_lam) (n : ℕ) (y : ℕ → ℝ) :
    ∃ x : ℝ × ℝ × ℝ × ℝ, 0 < x.2.1 ∧ 0 < x.2.2.2 ∧
      ∀ x' : ℝ × ℝ × ℝ × ℝ, 0 < x'.2.1 → 0 < x'.2.2.2 →
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x' ≤
          linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x := by
  set F := linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
  set x₀ : ℝ × ℝ × ℝ × ℝ := (m_θ, s_θ ^ 2, m_lam, s_lam ^ 2)
  set v₀ : ℝ := F x₀
  set C₀ : ℝ := -(n : ℝ) / 2 * Real.log (2 * Real.pi) - Real.log s_θ - Real.log s_lam + 1
  set C_θ : ℝ := 2⁻¹ * Real.log (s_θ ^ 2) - 2⁻¹
  set C_lam : ℝ := 2⁻¹ * Real.log (s_lam ^ 2) - 2⁻¹
  set C_μl : ℝ := (n : ℝ) ^ 2 * s_lam ^ 2 / 8 - (n : ℝ) / 2 * m_lam
  set C_tot : ℝ := C_θ + C_lam + C_μl + C₀
  set D : ℝ := max 0 (C_tot - v₀)
  have hD : 0 ≤ D := le_max_left _ _
  set R_θ : ℝ := Real.sqrt (2 * s_θ ^ 2 * D)
  set R_μl : ℝ := Real.sqrt (2 * s_lam ^ 2 * D)
  set C_s1 : ℝ := 2⁻¹ * Real.log (2 * s_θ ^ 2) - 2⁻¹
  set C_s2 : ℝ := 2⁻¹ * Real.log (2 * s_lam ^ 2) - 2⁻¹
  set lo_θ : ℝ := Real.exp (2 * (v₀ - (C_lam + C_μl + C₀)))
  set hi_θ : ℝ := 4 * s_θ ^ 2 * max 0 (C_s1 + C_lam + C_μl + C₀ - v₀) + 1
  set lo_l : ℝ := Real.exp (2 * (v₀ - (C_θ + C_μl + C₀)))
  set hi_l : ℝ := 4 * s_lam ^ 2 * max 0 (C_θ + C_s2 + C_μl + C₀ - v₀) + 1
  have hlo_θ : 0 < lo_θ := Real.exp_pos _
  have hlo_l : 0 < lo_l := Real.exp_pos _
  set K : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc (m_θ - R_θ) (m_θ + R_θ) ×ˢ Set.Icc lo_θ hi_θ ×ˢ
      Set.Icc (m_lam - (n : ℝ) * s_lam ^ 2 / 2 - R_μl)
        (m_lam - (n : ℝ) * s_lam ^ 2 / 2 + R_μl) ×ˢ
      Set.Icc lo_l hi_l
  have hK_cpct : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hcont : ContinuousOn F K := by
    have hK_pos : ∀ z ∈ K, 0 < z.2.1 ∧ 0 < z.2.2.2 :=
      fun z hz ↦ ⟨hlo_θ.trans_le hz.2.1.1, hlo_l.trans_le hz.2.2.2.1⟩
    rw [show F = fun z : ℝ × ℝ × ℝ × ℝ ↦
        -2⁻¹ * Real.exp (-z.2.2.1 + z.2.2.2 / 2) *
          (∑ i ∈ Finset.range n, (y i - a * z.1) ^ 2 + (n : ℝ) * a ^ 2 * z.2.1) -
          (n : ℝ) / 2 * z.2.2.1 - ((z.1 - m_θ) ^ 2 + z.2.1) / (2 * s_θ ^ 2) -
          ((z.2.2.1 - m_lam) ^ 2 + z.2.2.2) / (2 * s_lam ^ 2) +
          2⁻¹ * Real.log z.2.1 + 2⁻¹ * Real.log z.2.2.2 + C₀ from
      funext fun z ↦ by dsimp [F, C₀]; rw [linearExactGaussianElbo_def]; ring]
    have hc1 : Continuous fun z : ℝ × ℝ × ℝ × ℝ ↦ z.1 := continuous_fst
    have hc2 : Continuous fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.1 := continuous_fst.comp continuous_snd
    have hc3 : Continuous fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hc4 : Continuous fun z : ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    refine (((((((continuous_const.mul (Real.continuous_exp.comp (hc3.neg.add
      (hc4.div_const 2)))).mul ((continuous_finsetSum _ fun i _ ↦
        (continuous_const.sub (continuous_const.mul hc1)).pow 2).add
      (continuous_const.mul hc2))).sub (continuous_const.mul hc3)).sub
      (((hc1.sub continuous_const).pow 2 |>.add hc2).div_const _)).sub
      (((hc3.sub continuous_const).pow 2 |>.add hc4).div_const _)).continuousOn.add
      (continuousOn_const.mul (hc2.continuousOn.log fun z hz ↦ (hK_pos z hz).1.ne'))).add
      (continuousOn_const.mul (hc4.continuousOn.log fun z hz ↦ (hK_pos z hz).2.ne'))).add
      continuousOn_const
  have hsuper : ∀ z : ℝ × ℝ × ℝ × ℝ, 0 < z.2.1 → 0 < z.2.2.2 → v₀ ≤ F z → z ∈ K := by
    intro z hz1 hz2 hv
    have h_lik : -2⁻¹ * Real.exp (-z.2.2.1 + z.2.2.2 / 2) *
        (∑ i ∈ Finset.range n, (y i - a * z.1) ^ 2 + (n : ℝ) * a ^ 2 * z.2.1) ≤ 0 := by
      have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * z.1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have : 0 ≤ (n : ℝ) * a ^ 2 * z.2.1 := mul_nonneg (by positivity) hz1.le
      have : 0 ≤ Real.exp (-z.2.2.1 + z.2.2.2 / 2) := (Real.exp_pos _).le
      nlinarith
    have h_σθ := log_half_sub_div_le s_θ z.2.1 hs_θ hz1
    have h_σl := log_half_sub_div_le s_lam z.2.2.2 hs_lam hz2
    have h_μl := neg_quad_linear_le m_lam s_lam hs_lam n z.2.2.1
    have h_eq : F z = -2⁻¹ * Real.exp (-z.2.2.1 + z.2.2.2 / 2) *
          (∑ i ∈ Finset.range n, (y i - a * z.1) ^ 2 + (n : ℝ) * a ^ 2 * z.2.1) -
        (z.1 - m_θ) ^ 2 / (2 * s_θ ^ 2) +
        (2⁻¹ * Real.log z.2.1 - z.2.1 / (2 * s_θ ^ 2)) +
        (2⁻¹ * Real.log z.2.2.2 - z.2.2.2 / (2 * s_lam ^ 2)) +
        (-(n : ℝ) / 2 * z.2.2.1 - (z.2.2.1 - m_lam) ^ 2 / (2 * s_lam ^ 2)) + C₀ := by
      dsimp only [F, C₀]; rw [linearExactGaussianElbo_def]; ring
    have hq_nn : 0 ≤ (z.1 - m_θ) ^ 2 / (2 * s_θ ^ 2) := by positivity
    have hz_θ : z.1 ∈ Set.Icc (m_θ - R_θ) (m_θ + R_θ) := by
      have hsq : (z.1 - m_θ) ^ 2 ≤ 2 * s_θ ^ 2 * D := by
        have hbd : (z.1 - m_θ) ^ 2 / (2 * s_θ ^ 2) ≤ C_tot - v₀ := by
          dsimp only [C_tot, C_θ, C_lam, C_μl]; linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * s_θ ^ 2)] at hbd
        linarith [mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) (C_tot - v₀))
          (by positivity : (0 : ℝ) ≤ 2 * s_θ ^ 2)]
      have habs : |z.1 - m_θ| ≤ R_θ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hz_σθ : z.2.1 ∈ Set.Icc lo_θ hi_θ := by
      have hlo_log : 2 * (v₀ - (C_lam + C_μl + C₀)) ≤ Real.log z.2.1 := by
        have : 0 ≤ z.2.1 / (2 * s_θ ^ 2) := by positivity
        dsimp only [C_lam, C_μl]; linarith
      have hlo : lo_θ ≤ z.2.1 := (Real.exp_le_exp.mpr hlo_log).trans_eq (Real.exp_log hz1)
      have hsplit : 2⁻¹ * Real.log z.2.1 - z.2.1 / (2 * s_θ ^ 2) =
          (2⁻¹ * Real.log z.2.1 - z.2.1 / (2 * (2 * s_θ ^ 2))) - z.2.1 / (4 * s_θ ^ 2) := by ring
      have hsub := log_half_sub_div_le (Real.sqrt 2 * s_θ) z.2.1 (by positivity) hz1
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hsub
      have hup : z.2.1 / (4 * s_θ ^ 2) ≤ C_s1 + C_lam + C_μl + C₀ - v₀ := by
        dsimp only [C_s1, C_lam, C_μl] at hsub ⊢; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s_θ ^ 2)] at hup
      have hhi : z.2.1 ≤ hi_θ := by
        dsimp only [hi_θ]
        linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (C_s1 + C_lam + C_μl + C₀ - v₀))
          (by positivity : (0 : ℝ) ≤ 4 * s_θ ^ 2)]
      exact ⟨hlo, hhi⟩
    have hz_μl : z.2.2.1 ∈ Set.Icc (m_lam - (n : ℝ) * s_lam ^ 2 / 2 - R_μl)
        (m_lam - (n : ℝ) * s_lam ^ 2 / 2 + R_μl) := by
      have hid : -(n : ℝ) / 2 * z.2.2.1 - (z.2.2.1 - m_lam) ^ 2 / (2 * s_lam ^ 2) =
          C_μl - (z.2.2.1 - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) := by
        dsimp only [C_μl]; field_simp [hs_lam.ne']; ring
      have hbd : (z.2.2.1 - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) ≤ D := by
        rw [hid] at h_eq
        have : (z.2.2.1 - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)) ^ 2 / (2 * s_lam ^ 2) ≤
            C_tot - v₀ := by dsimp only [C_tot, C_θ, C_lam]; linarith
        exact this.trans (le_max_right _ _)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * s_lam ^ 2)] at hbd
      have habs : |z.2.2.1 - (m_lam - (n : ℝ) * s_lam ^ 2 / 2)| ≤ R_μl := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    have hz_σl : z.2.2.2 ∈ Set.Icc lo_l hi_l := by
      have hlo_log : 2 * (v₀ - (C_θ + C_μl + C₀)) ≤ Real.log z.2.2.2 := by
        have : 0 ≤ z.2.2.2 / (2 * s_lam ^ 2) := by positivity
        dsimp only [C_θ, C_μl]; linarith
      have hlo : lo_l ≤ z.2.2.2 := (Real.exp_le_exp.mpr hlo_log).trans_eq (Real.exp_log hz2)
      have hsplit : 2⁻¹ * Real.log z.2.2.2 - z.2.2.2 / (2 * s_lam ^ 2) =
          (2⁻¹ * Real.log z.2.2.2 - z.2.2.2 / (2 * (2 * s_lam ^ 2))) -
            z.2.2.2 / (4 * s_lam ^ 2) := by ring
      have hsub := log_half_sub_div_le (Real.sqrt 2 * s_lam) z.2.2.2 (by positivity) hz2
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hsub
      have hup : z.2.2.2 / (4 * s_lam ^ 2) ≤ C_θ + C_s2 + C_μl + C₀ - v₀ := by
        dsimp only [C_θ, C_s2, C_μl] at hsub ⊢; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * s_lam ^ 2)] at hup
      have hhi : z.2.2.2 ≤ hi_l := by
        dsimp only [hi_l]
        linarith [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (C_θ + C_s2 + C_μl + C₀ - v₀))
          (by positivity : (0 : ℝ) ≤ 4 * s_lam ^ 2)]
      exact ⟨hlo, hhi⟩
    exact ⟨hz_θ, hz_σθ, hz_μl, hz_σl⟩
  have hx₀_mem : x₀ ∈ K := hsuper x₀ (sq_pos_of_pos hs_θ) (sq_pos_of_pos hs_lam) le_rfl
  obtain ⟨x, hxK, hxmax⟩ := hK_cpct.exists_isMaxOn ⟨x₀, hx₀_mem⟩ hcont
  refine ⟨x, hlo_θ.trans_le hxK.2.1.1, hlo_l.trans_le hxK.2.2.2.1, fun x' hx1' hx2' ↦ ?_⟩
  by_cases hle : v₀ ≤ F x'
  · exact hxmax (hsuper x' hx1' hx2' hle)
  · exact (not_le.mp hle).le.trans (hxmax hx₀_mem)

/-- Partial derivative of `linearExactGaussianElbo` in `μ_θ`. -/
theorem hasDerivAt_linearExactGaussianElbo_muTheta (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (y : ℕ → ℝ) (μ_θ σ_θ μ_lam σ_lam : ℝ) :
    HasDerivAt (fun t ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (t, σ_θ, μ_lam, σ_lam))
      (a * Real.exp (-μ_lam + σ_lam / 2) * (∑ i ∈ Finset.range n, (y i - a * μ_θ)) -
        (μ_θ - m_θ) / s_θ ^ 2) μ_θ := by
  simp_rw [linearExactGaussianElbo_def]
  have hS : HasDerivAt (fun t : ℝ ↦ ∑ i ∈ Finset.range n, (y i - a * t) ^ 2)
      (∑ i ∈ Finset.range n, -(2 * a * (y i - a * μ_θ))) μ_θ :=
    HasDerivAt.fun_sum fun i _ ↦ by
      convert (((hasDerivAt_id' μ_θ).const_mul a).const_sub (y i)).pow 2 using 1; ring
  have h1 := ((hS.add_const ((n : ℝ) * a ^ 2 * σ_θ)).const_mul
    (-2⁻¹ * Real.exp (-μ_lam + σ_lam / 2))).sub_const ((n : ℝ) / 2 * μ_lam)
  have h2 : HasDerivAt (fun t : ℝ ↦ ((t - m_θ) ^ 2 + σ_θ) / (2 * s_θ ^ 2))
      ((μ_θ - m_θ) / s_θ ^ 2) μ_θ := by
    have hsq := ((hasDerivAt_id' μ_θ).sub_const m_θ).pow 2
    convert (hsq.add_const σ_θ).div_const (2 * s_θ ^ 2) using 1; ring
  convert (((((((h1.sub h2).sub_const _).add_const _).add_const _).sub_const _).sub_const
    _).sub_const _).add_const _ using 1
  simp only [show ∀ i, -(2 * a * (y i - a * μ_θ)) = (-2 * a) * (y i - a * μ_θ) from fun _ ↦ by ring,
    ← Finset.mul_sum]; ring

/-- Partial derivative of `linearExactGaussianElbo` in `σ_θ`. -/
theorem hasDerivAt_linearExactGaussianElbo_sigmaTheta (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (y : ℕ → ℝ) (μ_θ : ℝ) {σ_θ : ℝ} (hσ_θ : 0 < σ_θ) (μ_lam σ_lam : ℝ) :
    HasDerivAt (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (μ_θ, v, μ_lam, σ_lam))
      (-2⁻¹ * ((n : ℝ) * a ^ 2 * Real.exp (-μ_lam + σ_lam / 2) + 1 / s_θ ^ 2) +
        (2 * σ_θ)⁻¹) σ_θ := by
  simp_rw [linearExactGaussianElbo_def]
  have h1 := ((((hasDerivAt_id' σ_θ).const_mul ((n : ℝ) * a ^ 2)).const_add
    (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2)).const_mul
    (-2⁻¹ * Real.exp (-μ_lam + σ_lam / 2))).sub_const ((n : ℝ) / 2 * μ_lam)
  have h2 : HasDerivAt (fun v : ℝ ↦ ((μ_θ - m_θ) ^ 2 + v) / (2 * s_θ ^ 2))
      (1 / (2 * s_θ ^ 2)) σ_θ := by
    convert ((hasDerivAt_id' σ_θ).const_add _).div_const (2 * s_θ ^ 2) using 1
  have hlog : HasDerivAt (fun v : ℝ ↦ 2⁻¹ * Real.log v) (2 * σ_θ)⁻¹ σ_θ := by
    convert (Real.hasDerivAt_log hσ_θ.ne').const_mul 2⁻¹ using 1; ring
  convert (((((((h1.sub h2).sub_const _).add hlog).add_const _).sub_const _).sub_const
    _).sub_const _).add_const _ using 1; ring

/-- Partial derivative of `linearExactGaussianElbo` in `μ_lam`. -/
theorem hasDerivAt_linearExactGaussianElbo_muLambda (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (y : ℕ → ℝ) (μ_θ σ_θ μ_lam σ_lam : ℝ) :
    HasDerivAt (fun l ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, l, σ_lam))
      (2⁻¹ * Real.exp (-μ_lam + σ_lam / 2) *
          (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ) -
        (n : ℝ) / 2 - (μ_lam - m_lam) / s_lam ^ 2) μ_lam := by
  simp_rw [linearExactGaussianElbo_def]
  have hl : HasDerivAt (fun l : ℝ ↦ -l + σ_lam / 2) (-1) μ_lam := by
    simpa using (hasDerivAt_id' μ_lam).neg.add_const (σ_lam / 2)
  have hexp : HasDerivAt (fun l : ℝ ↦ Real.exp (-l + σ_lam / 2))
      (-Real.exp (-μ_lam + σ_lam / 2)) μ_lam := by
    convert hl.exp using 1; ring
  have h1 := ((hexp.const_mul (-2⁻¹)).mul_const
    (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ)).sub
    ((hasDerivAt_id' μ_lam).const_mul ((n : ℝ) / 2))
  have h2 : HasDerivAt (fun l : ℝ ↦ ((l - m_lam) ^ 2 + σ_lam) / (2 * s_lam ^ 2))
      ((μ_lam - m_lam) / s_lam ^ 2) μ_lam := by
    convert (((hasDerivAt_id' μ_lam).sub_const m_lam).pow 2 |>.add_const σ_lam).div_const
      (2 * s_lam ^ 2) using 1; ring
  convert (((((((h1.sub_const _).sub h2).add_const _).add_const _).sub_const _).sub_const
    _).sub_const _).add_const _ using 1; ring

/-- Partial derivative of `linearExactGaussianElbo` in `σ_lam`. -/
theorem hasDerivAt_linearExactGaussianElbo_sigmaLambda (a m_θ s_θ m_lam s_lam : ℝ) (n : ℕ)
    (y : ℕ → ℝ) (μ_θ σ_θ μ_lam : ℝ) {σ_lam : ℝ} (hσ_lam : 0 < σ_lam) :
    HasDerivAt (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y (μ_θ, σ_θ, μ_lam, v))
      (-4⁻¹ * Real.exp (-μ_lam + σ_lam / 2) *
          (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ) -
        (2 * s_lam ^ 2)⁻¹ + (2 * σ_lam)⁻¹) σ_lam := by
  simp_rw [linearExactGaussianElbo_def]
  have hl : HasDerivAt (fun v : ℝ ↦ -μ_lam + v / 2) (2⁻¹ : ℝ) σ_lam := by
    simpa using ((hasDerivAt_id' σ_lam).div_const 2).const_add (-μ_lam)
  have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (-μ_lam + v / 2))
      (2⁻¹ * Real.exp (-μ_lam + σ_lam / 2)) σ_lam := by
    convert hl.exp using 1; ring
  have h1 := (((hexp.const_mul (-2⁻¹)).mul_const
      (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 + (n : ℝ) * a ^ 2 * σ_θ)).sub_const
    ((n : ℝ) / 2 * μ_lam)).sub_const (((μ_θ - m_θ) ^ 2 + σ_θ) / (2 * s_θ ^ 2))
  have h2 : HasDerivAt (fun v : ℝ ↦ ((μ_lam - m_lam) ^ 2 + v) / (2 * s_lam ^ 2))
      (2 * s_lam ^ 2)⁻¹ σ_lam := by
    convert ((hasDerivAt_id' σ_lam).const_add _).div_const (2 * s_lam ^ 2) using 1; ring
  have hlog : HasDerivAt (fun v : ℝ ↦ 2⁻¹ * Real.log v) (2 * σ_lam)⁻¹ σ_lam := by
    convert (Real.hasDerivAt_log hσ_lam.ne').const_mul 2⁻¹ using 1; ring
  convert (((((h1.sub h2).add_const _).add hlog).sub_const _).sub_const _).sub_const
    _ |>.add_const _ using 1; ring

/-- Every maximizer of `linearExactGaussianElbo` on the open positive-variance domain satisfies
`IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.of_isMaxOn {a m_θ s_θ m_lam s_lam : ℝ} {n : ℕ}
    {y : ℕ → ℝ} {x : ℝ × ℝ × ℝ × ℝ} (hx1 : 0 < x.2.1) (hx2 : 0 < x.2.2.2)
    (hmax : ∀ x' : ℝ × ℝ × ℝ × ℝ, 0 < x'.2.1 → 0 < x'.2.2.2 →
      linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x' ≤
        linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y x) :
    IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x := by
  have h1m : IsLocalMax (fun t ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (t, x.2.1, x.2.2.1, x.2.2.2)) x.1 :=
    Filter.Eventually.of_forall fun t ↦ hmax (t, x.2.1, x.2.2.1, x.2.2.2) hx1 hx2
  have h1 : deriv (fun t ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (t, x.2.1, x.2.2.1, x.2.2.2)) x.1 = 0 := h1m.deriv_eq_zero
  have h2m : IsLocalMax (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, v, x.2.2.1, x.2.2.2)) x.2.1 :=
    eventually_of_mem (Ioi_mem_nhds hx1) fun v hv ↦ hmax (x.1, v, x.2.2.1, x.2.2.2) hv hx2
  have h2 : deriv (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, v, x.2.2.1, x.2.2.2)) x.2.1 = 0 := h2m.deriv_eq_zero
  have h3m : IsLocalMax (fun l ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, x.2.1, l, x.2.2.2)) x.2.2.1 :=
    Filter.Eventually.of_forall fun l ↦ hmax (x.1, x.2.1, l, x.2.2.2) hx1 hx2
  have h3 : deriv (fun l ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, x.2.1, l, x.2.2.2)) x.2.2.1 = 0 := h3m.deriv_eq_zero
  have h4m : IsLocalMax (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, x.2.1, x.2.2.1, v)) x.2.2.2 :=
    eventually_of_mem (Ioi_mem_nhds hx2) fun v hv ↦ hmax (x.1, x.2.1, x.2.2.1, v) hx1 hv
  have h4 : deriv (fun v ↦ linearExactGaussianElbo a m_θ s_θ m_lam s_lam n y
      (x.1, x.2.1, x.2.2.1, v)) x.2.2.2 = 0 := h4m.deriv_eq_zero
  rw [(hasDerivAt_linearExactGaussianElbo_muTheta a m_θ s_θ m_lam s_lam n y
      x.1 x.2.1 x.2.2.1 x.2.2.2).deriv] at h1
  rw [(hasDerivAt_linearExactGaussianElbo_sigmaTheta a m_θ s_θ m_lam s_lam n y
      x.1 hx1 x.2.2.1 x.2.2.2).deriv] at h2
  rw [(hasDerivAt_linearExactGaussianElbo_muLambda a m_θ s_θ m_lam s_lam n y
      x.1 x.2.1 x.2.2.1 x.2.2.2).deriv] at h3
  rw [(hasDerivAt_linearExactGaussianElbo_sigmaLambda a m_θ s_θ m_lam s_lam n y
      x.1 x.2.1 x.2.2.1 hx2).deriv] at h4
  exact ⟨hx1, hx2, h1, h2, h3, h4⟩

/-- Universal existence of `IsLinearGaussianVIFixedPoint`. -/
theorem exists_isLinearGaussianVIFixedPoint (a m_θ : ℝ) {s_θ : ℝ} (hs_θ : 0 < s_θ) (m_lam : ℝ)
    {s_lam : ℝ} (hs_lam : 0 < s_lam) (n : ℕ) (y : ℕ → ℝ) :
    ∃ x : ℝ × ℝ × ℝ × ℝ, IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x := by
  obtain ⟨x, hx1, hx2, hmax⟩ :=
    exists_linearExactGaussianElbo_global_max a m_θ hs_θ m_lam hs_lam n y
  exact ⟨x, IsLinearGaussianVIFixedPoint.of_isMaxOn hx1 hx2 hmax⟩

section VIFixedPointProps

variable {a m_θ s_θ m_lam s_lam : ℝ} {n : ℕ} {y : ℕ → ℝ} {x : ℝ × ℝ × ℝ × ℝ}

/-- Upper bound `σ_lam ≤ s_lam ^ 2` at any `IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.sigmaLambda_le (hs_lam : 0 < s_lam)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    x.2.2.2 ≤ s_lam ^ 2 := by
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨hx1, hx2, _, _, _, h4⟩
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg (by positivity) hx1.le)
  have hge : (2 * s_lam ^ 2)⁻¹ ≤ (2 * x.2.2.2)⁻¹ := by
    have : 0 ≤ 4⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
        (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hS
    linarith
  have := inv_anti₀ (by positivity : 0 < (2 * s_lam ^ 2)⁻¹) hge
  rw [inv_inv, inv_inv] at this; linarith

/-- Exact inverse-variance relation `σ_lam⁻¹ = n / 2 + (μ_lam - m_lam + 1) / s_lam^2`. -/
theorem IsLinearGaussianVIFixedPoint.sigmaLambda_inv_eq (hs_lam : 0 < s_lam)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    x.2.2.2⁻¹ = (n : ℝ) / 2 + (x.2.2.1 - m_lam + 1) / s_lam ^ 2 := by
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨_, hx2, _, _, h3, h4⟩
  have hdiv : (x.2.2.1 - m_lam) / (2 * s_lam ^ 2) = 2⁻¹ * ((x.2.2.1 - m_lam) / s_lam ^ 2) := by
    ring
  have hexp_c : 2⁻¹ * (2⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
        (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1)) +
      -4⁻¹ * Real.exp (-x.2.2.1 + x.2.2.2 / 2) *
        (∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2 + (n : ℝ) * a ^ 2 * x.2.1) = 0 := by ring
  have hcomb : (2 * x.2.2.2)⁻¹ = (n : ℝ) / 4 + (x.2.2.1 - m_lam) / (2 * s_lam ^ 2) +
      (2 * s_lam ^ 2)⁻¹ := by linarith
  field_simp [hs_lam.ne', hx2.ne'] at hcomb ⊢; linarith

/-- Exact closed-form expression for `σ_θ` at any `IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.sigmaTheta_eq (hs_θ : 0 < s_θ)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    x.2.1 = Real.exp (x.2.2.1 - x.2.2.2 / 2) * s_θ ^ 2 /
      (a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (x.2.2.1 - x.2.2.2 / 2)) := by
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨hx1, _, _, h2, _, _⟩
  have hinv : Real.exp (-x.2.2.1 + x.2.2.2 / 2) = (Real.exp (x.2.2.1 - x.2.2.2 / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hden : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (x.2.2.1 - x.2.2.2 / 2) := by
    have : 0 ≤ a ^ 2 * (n : ℝ) * s_θ ^ 2 := by positivity
    linarith [Real.exp_pos (x.2.2.1 - x.2.2.2 / 2)]
  rw [hinv] at h2
  field_simp [hs_θ.ne', hx1.ne', hden.ne', (Real.exp_pos _).ne'] at h2 ⊢; linarith

/-- Upper bound `σ_θ ≤ s_θ ^ 2` at any `IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.sigmaTheta_le (hs_θ : 0 < s_θ)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    x.2.1 ≤ s_θ ^ 2 := by
  rw [hx.sigmaTheta_eq hs_θ]
  exact (linearUpdateSigmaTheta_le a s_θ n (x.2.2.1 - x.2.2.2 / 2)).trans_eq'
    (linearUpdateSigmaTheta_def a s_θ n (x.2.2.1 - x.2.2.2 / 2))

/-- Uniform mean bound `|μ_θ| ≤ |ȳ / a| + |m_θ|` at any `IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.abs_muTheta_le (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hn : 1 ≤ n)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    |x.1| ≤ |(∑ i ∈ Finset.range n, y i) / (n : ℝ) / a| + |m_θ| := by
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨_, _, h1, _, _, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set E := Real.exp (-x.2.2.1 + x.2.2.2 / 2)
  set A := (n : ℝ) * a ^ 2 * E
  set B := (s_θ ^ 2)⁻¹
  have hA : 0 < A := by dsimp [A, E]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hsum : ∑ i ∈ Finset.range n, (y i - a * x.1) =
      (∑ i ∈ Finset.range n, y i) - (n : ℝ) * a * x.1 := by
    simp [Finset.sum_sub_distrib]; ring
  rw [hsum] at h1
  have hmu : x.1 = (A * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) / a) + B * m_θ) / (A + B) := by
    field_simp [(add_pos hA hB).ne']
    dsimp only [A, B, E] at h1 ⊢
    field_simp [ha, hn_pos.ne', hs_θ.ne', (Real.exp_pos _).ne'] at h1 ⊢
    ring_nf at h1 ⊢; linarith
  rw [hmu]
  have hAB : 0 < A + B := add_pos hA hB
  rw [abs_div, abs_of_pos hAB, div_le_iff₀ hAB]
  calc |A * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) / a) + B * m_θ|
      ≤ |A * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) / a)| + |B * m_θ| := abs_add_le _ _
    _ = A * |(∑ i ∈ Finset.range n, y i) / (n : ℝ) / a| + B * |m_θ| := by
        rw [abs_mul A, abs_mul B, abs_of_pos hA, abs_of_pos hB]
    _ ≤ (|(∑ i ∈ Finset.range n, y i) / (n : ℝ) / a| + |m_θ|) * (A + B) := by
        nlinarith [abs_nonneg ((∑ i ∈ Finset.range n, y i) / (n : ℝ) / a), abs_nonneg m_θ]

/-- Lambert `W` representation of `μ_λ` at any `IsLinearGaussianVIFixedPoint`. -/
theorem IsLinearGaussianVIFixedPoint.muLambda_eq_lambertW (hs_lam : 0 < s_lam) (hn : 1 ≤ n)
    (hx : IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    x.2.2.1 = Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2) * Real.exp (x.2.2.2 / 2) *
        ((∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2) / (n : ℝ) + a ^ 2 * x.2.1) *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by
  rcases (isLinearGaussianVIFixedPoint_def ..).mp hx with ⟨hx1, _, _, _, h3, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set S : ℝ := ∑ i ∈ Finset.range n, (y i - a * x.1) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsplit : Real.exp (-x.2.2.1 + x.2.2.2 / 2) =
      (Real.exp x.2.2.1)⁻¹ * Real.exp (x.2.2.2 / 2) := by
    rw [Real.exp_add, Real.exp_neg]
  rw [hsplit] at h3
  have hid : Real.exp x.2.2.1 * ((2 / s_lam ^ 2) * x.2.2.1 + ((n : ℝ) - 2 * m_lam / s_lam ^ 2)) =
      Real.exp (x.2.2.2 / 2) * (S + (n : ℝ) * a ^ 2 * x.2.1) := by
    field_simp [(Real.exp_pos x.2.2.1).ne', hs_lam.ne'] at h3 ⊢; linarith
  have hW := (exp_mul_linear_eq_iff_lambertW (a := 2 / s_lam ^ 2)
    (b := Real.exp (x.2.2.2 / 2) * (S + (n : ℝ) * a ^ 2 * x.2.1))
    (c := (n : ℝ) - 2 * m_lam / s_lam ^ 2) (by positivity)
    (mul_nonneg (Real.exp_pos _).le (add_nonneg hS (mul_nonneg (by positivity) hx1.le)))).mp hid
  have hca : ((n : ℝ) - 2 * m_lam / s_lam ^ 2) / (2 / s_lam ^ 2) =
      (n : ℝ) * (s_lam ^ 2 / 2) - m_lam := by field_simp [hs_lam.ne']
  rw [hca] at hW
  refine hW.trans ?_
  congr 2; field_simp [hs_lam.ne', hn_pos.ne']

end VIFixedPointProps

end GlobalMaxAndFixedPoints

/-! ### 3. Asymptotics of Exact Mean-Field Gaussian VI -/

section ExactVIAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {vi : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

/-- Unconditional `O_P(1)` bound on `μ_θ` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_muTheta_isBigOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsBigOP P (fun n ω ↦ (vi n ω).1) := by
  have hybar := linear_sampleMean_isLittleOP hindep hlaw
  rw [isBigOP_iff]
  intro ε hε
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨(|a * θ₀| + |a|) / |a| + |m_θ|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (hybar |a| ha_pos).eventually (gt_mem_nhds hε)] with n hn1 hn_ev
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn_ev
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have hle := (hvi n hn1 ω).abs_muTheta_le ha hs_θ hn1
  have hy_le : |(∑ i ∈ Finset.range n, y i ω) / (n : ℝ)| ≤ |a * θ₀| + |a| := by
    have htri := abs_add_le ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * θ₀) (a * θ₀)
    rw [sub_add_cancel] at htri; linarith
  have hdiv_le : |(∑ i ∈ Finset.range n, y i ω) / (n : ℝ) / a| ≤ (|a * θ₀| + |a|) / |a| := by
    rw [abs_div]; exact div_le_div_of_nonneg_right hy_le ha_pos.le
  linarith

/-- Unconditional `O_P(1)` bound on `μ_λ` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_muLambda_isBigOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsBigOP P (fun n ω ↦ (vi n ω).2.2.1) := by
  let A_n : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, (y i ω - a * (vi n ω).1) ^ 2) / (n : ℝ) + a ^ 2 * (vi n ω).2.1
  let r_n : ℕ → Ω → ℝ := fun n ω ↦ (a * (θ₀ - (vi n ω).1)) ^ 2 + a ^ 2 * (vi n ω).2.1
  have hμ_big := linear_exact_vi_muTheta_isBigOP ha hs_θ hindep hlaw hvi
  have he_op : IsLittleOP P (fun n ω ↦ A_n n ω - (Real.exp lam₀ + r_n n ω)) := by
    have hprod := ((linear_sampleMean_isLittleOP hindep hlaw).const_mul (2 * a)).mul_isBigOP hμ_big
    refine ((linear_sampleSqMean_isLittleOP hindep hlaw).sub hprod).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hid := residualSqMean_sub_identity a θ₀ lam₀ (vi n ω).1 n hn (fun i ↦ y i ω)
    dsimp only [A_n, r_n]; linarith
  have hr_big : IsBigOP P r_n := by
    have hdiff_big : IsBigOP P (fun n ω ↦ θ₀ - (vi n ω).1) := by
      have hc : IsBigOP P (fun _ _ ↦ θ₀) := isBigOP_of_isLittleOP_sub_const (c := θ₀)
        (by simpa using isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds)
      simpa only [sub_eq_add_neg] using hc.add
        (isBigOP_of_norm_le hμ_big (Eventually.of_forall fun _ _ ↦ (norm_neg _).le))
    intro ε hε
    obtain ⟨K, _, hevK⟩ := hdiff_big ε hε
    refine ⟨a ^ 2 * K ^ 2 + a ^ 2 * s_θ ^ 2 + 1, by positivity, ?_⟩
    filter_upwards [hevK, eventually_ge_atTop 1] with n hnK hn1
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hnK
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hle; rw [Real.norm_eq_abs] at hle
    have h1 : |θ₀ - (vi n ω).1| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at h1
    have hσ_pos : 0 < (vi n ω).2.1 := (hvi n hn1 ω).1
    have hσ_le : (vi n ω).2.1 ≤ s_θ ^ 2 := (hvi n hn1 ω).sigmaTheta_le hs_θ
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg a) hσ_pos.le))] at hω
    nlinarith [sq_nonneg a]
  intro ε hε
  obtain ⟨R, _, hevR⟩ := hr_big (ε / 2) (half_pos hε)
  set m_lo : ℝ := Real.exp lam₀ / 2
  set M_hi : ℝ := Real.exp (s_lam ^ 2 / 2) * (Real.exp lam₀ + R + Real.exp lam₀ / 2)
  have hm_pos : 0 < m_lo := by positivity
  have hM_pos : 0 < M_hi := by positivity
  let W_seq (c : ℝ) (n : ℕ) : ℝ :=
    Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2) * c * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  set B_lim : ℝ := max |Real.log m_lo| |Real.log M_hi| + 1
  refine ⟨B_lim, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hevR,
    (he_op m_lo hm_pos).eventually (gt_mem_nhds (half_pos hε)),
    (tendsto_lambertW_linear_arg hm_pos hs_lam m_lam).eventually
      (Metric.ball_mem_nhds (Real.log m_lo) zero_lt_one),
    (tendsto_lambertW_linear_arg hM_pos hs_lam m_lam).eventually
      (Metric.ball_mem_nhds (Real.log M_hi) zero_lt_one)] with n hn1 hnR hne hnlo hnhi
  have hsub : {ω : Ω | B_lim < ‖(vi n ω).2.2.1‖} ⊆
      {ω | R < ‖r_n n ω‖} ∪ {ω | m_lo ≤ ‖A_n n ω - (Real.exp lam₀ + r_n n ω)‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    obtain ⟨hR_le, he_lt⟩ := hgood
    have hfp := hvi n hn1 ω
    have hσ_pos : 0 < (vi n ω).2.1 := hfp.1
    have hσl_pos : 0 < (vi n ω).2.2.2 := hfp.2.1
    have hσl_le : (vi n ω).2.2.2 ≤ s_lam ^ 2 := hfp.sigmaLambda_le hs_lam
    have hr_nn : 0 ≤ (a * (θ₀ - (vi n ω).1)) ^ 2 + a ^ 2 * (vi n ω).2.1 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg a) hσ_pos.le)
    rw [Real.norm_of_nonneg hr_nn] at hR_le
    rw [Real.norm_eq_abs] at he_lt
    dsimp only [r_n] at he_lt
    have hA_lo : m_lo ≤ A_n n ω := by dsimp only [m_lo] at he_lt ⊢; linarith [(abs_lt.mp he_lt).1]
    have hA_hi : A_n n ω ≤ Real.exp lam₀ + R + m_lo := by
      dsimp only [m_lo] at he_lt ⊢; linarith [(abs_lt.mp he_lt).2]
    have hexp_lo : 1 ≤ Real.exp ((vi n ω).2.2.2 / 2) := Real.one_le_exp (by positivity)
    have hexp_hi : Real.exp ((vi n ω).2.2.2 / 2) ≤ Real.exp (s_lam ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    set argA : ℝ := Real.exp ((vi n ω).2.2.2 / 2) * A_n n ω
    have harg_lo : m_lo ≤ argA := by dsimp [argA]; nlinarith
    have harg_hi : argA ≤ M_hi := by
      dsimp [argA, M_hi, m_lo]
      exact mul_le_mul hexp_hi hA_hi (hm_pos.le.trans hA_lo) (Real.exp_pos _).le
    set k_n : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
    have hk_nn : 0 ≤ k_n := by positivity
    have hneg_e : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1 : ℝ)]
    have hμ_eq : (vi n ω).2.2.1 = Real.lambertW (k_n * argA) -
        ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by
      rw [hfp.muLambda_eq_lambertW hs_lam hn1]; dsimp only [k_n, argA, A_n]; congr 2; ring
    have hmono_lo : W_seq m_lo n ≤ (vi n ω).2.2.1 := by
      rw [hμ_eq]; dsimp [W_seq]
      rw [show (n : ℝ) * (s_lam ^ 2 / 2) * m_lo *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * m_lo by dsimp [k_n]; ring]
      linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn hm_pos.le))
        (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans harg_lo)))
        (mul_le_mul_of_nonneg_left harg_lo hk_nn)]
    have hmono_hi : (vi n ω).2.2.1 ≤ W_seq M_hi n := by
      rw [hμ_eq]; dsimp [W_seq]
      rw [show (n : ℝ) * (s_lam ^ 2 / 2) * M_hi *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * M_hi by dsimp [k_n]; ring]
      linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans harg_lo)))
        (hneg_e.trans (mul_nonneg hk_nn hM_pos.le)) (mul_le_mul_of_nonneg_left harg_hi hk_nn)]
    rw [Real.dist_eq] at hnlo hnhi
    have hlo_bd : -B_lim ≤ W_seq m_lo n := by
      dsimp [B_lim, W_seq] at *
      linarith [(abs_lt.mp hnlo).1, neg_abs_le (Real.log m_lo),
        le_max_left |Real.log m_lo| |Real.log M_hi|]
    have hhi_bd : W_seq M_hi n ≤ B_lim := by
      dsimp [B_lim, W_seq] at *
      linarith [(abs_lt.mp hnhi).2, le_abs_self (Real.log M_hi),
        le_max_right |Real.log m_lo| |Real.log M_hi|]
    have : ‖(vi n ω).2.2.1‖ ≤ B_lim := by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Rescaled variance convergence `n σ_λ* - 2 = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_rescaled_sigmaLambda_tendsto (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (n : ℝ) * (vi n ω).2.2.2 - 2) := by
  have hμl_big := linear_exact_vi_muLambda_isBigOP ha hs_θ hs_lam hindep hlaw hvi
  have hc : IsBigOP P (fun _ _ ↦ -m_lam + 1) := isBigOP_of_isLittleOP_sub_const
    (c := -m_lam + 1)
    (by simpa using isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds)
  have hshift_big : IsBigOP P (fun n ω ↦ (vi n ω).2.2.1 - m_lam + 1) :=
    isBigOP_of_norm_le (hμl_big.add hc) (Eventually.of_forall fun _ _ ↦ by ring_nf; rfl)
  have hden : IsLittleOP P (fun n ω ↦
      (1 + 2 * ((vi n ω).2.2.1 - m_lam + 1) / (n : ℝ) / s_lam ^ 2) - 1) :=
    (((isLittleOP_div_nat_of_isBigOP hshift_big).const_mul 2).const_mul (s_lam ^ 2)⁻¹).congr'
      (Eventually.of_forall fun _ ↦ by funext ω; ring)
  have hnum : IsLittleOP P (fun (_ : ℕ) (_ : Ω) ↦ (2 : ℝ) - 2) := by
    simpa only [sub_self] using
      isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds
  have hquot := isLittleOP_div_sub_div one_ne_zero hnum hden
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp := hvi n hn ω
  have hinv := hfp.sigmaLambda_inv_eq hs_lam
  have hden_pos : 0 < 1 + 2 * ((vi n ω).2.2.1 - m_lam + 1) / (n : ℝ) / s_lam ^ 2 := by
    have hpos : 0 < (vi n ω).2.2.2⁻¹ := inv_pos.mpr hfp.2.1
    rw [hinv] at hpos
    rw [show 1 + 2 * ((vi n ω).2.2.1 - m_lam + 1) / (n : ℝ) / s_lam ^ 2 =
        (2 / (n : ℝ)) * ((n : ℝ) / 2 + ((vi n ω).2.2.1 - m_lam + 1) / s_lam ^ 2) by
      field_simp [hn_pos.ne', hs_lam.ne']]
    exact mul_pos (by positivity) hpos
  rw [show (vi n ω).2.2.2 = ((n : ℝ) / 2 + ((vi n ω).2.2.1 - m_lam + 1) / s_lam ^ 2)⁻¹ by
    rw [← hinv, inv_inv]]
  field_simp [hn_pos.ne', hs_lam.ne', hden_pos.ne']

/-- `√n * σ_λ* = o_P(1)` and `σ_λ* = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_sqrt_sigmaLambda_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ)
    (hs_lam : 0 < s_lam) (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ √(n : ℝ) * (vi n ω).2.2.2) := by
  have hbig : IsBigOP P (fun n ω ↦ (n : ℝ) * (vi n ω).2.2.2) :=
    isBigOP_of_isLittleOP_sub_const
      (linear_exact_vi_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hvi)
  have hinv : IsLittleOP P (fun (n : ℕ) (_ : Ω) ↦ (√(n : ℝ))⁻¹) :=
    isLittleOP_const (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine (hinv.mul_isBigOP hbig).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (√(n : ℝ))⁻¹ * ((n : ℝ) * (vi n ω).2.2.2)
      = (√(n : ℝ))⁻¹ * ((√(n : ℝ) * √(n : ℝ)) * (vi n ω).2.2.2) := by
          rw [Real.mul_self_sqrt hn_pos.le]
    _ = √(n : ℝ) * (vi n ω).2.2.2 := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']

/-- Consistency `μ_θ* - θ₀ = o_P(1)` for exact mean-field Gaussian VI. -/
theorem linear_exact_vi_muTheta_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hvi : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearGaussianVIFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (vi n ω)) :
    IsLittleOP P (fun n ω ↦ (vi n ω).1 - θ₀) := by
  have hσ_op : IsLittleOP P (fun n ω ↦ (vi n ω).2.2.2) :=
    (isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const
      (linear_exact_vi_rescaled_sigmaLambda_tendsto ha hs_θ hs_lam hindep hlaw hvi))).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          field_simp [hn_pos.ne'])
  have hdiff_big : IsBigOP P (fun n ω ↦ (vi n ω).2.2.1 - (vi n ω).2.2.2 / 2) :=
    isBigOP_of_norm_le ((linear_exact_vi_muLambda_isBigOP ha hs_θ hs_lam hindep hlaw hvi).add
      (hσ_op.const_mul (-2⁻¹)).isBigOP)
      (Eventually.of_forall fun _ _ ↦ by ring_nf; rfl)
  have hexp_div := isLittleOP_div_nat_of_isBigOP (isBigOP_exp_of_isBigOP hdiff_big)
  have hc : IsBigOP P (fun _ _ ↦ -m_θ) := isBigOP_of_isLittleOP_sub_const (c := -m_θ)
    (by simpa using isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds)
  have hμ_diff : IsBigOP P (fun n ω ↦ (vi n ω).1 - m_θ) :=
    isBigOP_of_norm_le ((linear_exact_vi_muTheta_isBigOP ha hs_θ hindep hlaw hvi).add hc)
      (Eventually.of_forall fun _ _ ↦ by rw [sub_eq_add_neg])
  have h_rem := (hexp_div.mul_isBigOP hμ_diff).const_mul (a ^ 2 * s_θ ^ 2)⁻¹
  have h_lead := (linear_sampleMean_isLittleOP hindep hlaw).const_mul a⁻¹
  refine (h_lead.sub h_rem).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3 := ((isLinearGaussianVIFixedPoint_iff ..).mp (hvi n hn ω)).2.2.1
  rw [show ∑ i ∈ Finset.range n, (y i ω - a * (vi n ω).1) =
      (∑ i ∈ Finset.range n, y i ω) - (n : ℝ) * a * (vi n ω).1 by
    simp [Finset.sum_sub_distrib]; ring,
    show Real.exp (-(vi n ω).2.2.1 + (vi n ω).2.2.2 / 2) =
      (Real.exp ((vi n ω).2.2.1 - (vi n ω).2.2.2 / 2))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring] at h3
  field_simp [ha, hs_θ.ne', hn_pos.ne', (Real.exp_pos _).ne'] at h3 ⊢
  ring_nf at h3 ⊢; linarith

end ExactVIAsymptotics

end Papers.arxiv_2507_17697
