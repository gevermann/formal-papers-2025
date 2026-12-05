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

public import PaperLib.Statistics.Asymptotic.MEstimator
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_17697.AuxFoundations

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.Compact

/-!
# Single-Parameter Model and MAP Consistency for Variational Laplace

Formalization of the single-parameter nonlinear Gaussian model, its derivatives and Gauss–Newton
update scheme, general MAP consistency and MLE–MAP criterion-gap bounds, unconditional single-
parameter MAP consistency, counterexamples to the auxiliary infinite-limit claim in the paper's
compactification proof, and intended-domain simulation witnesses in Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`).

## Main declarations

* `Papers.arxiv_2507_17697.singleParamLogJoint`,
  `Papers.arxiv_2507_17697.singleParamLogLikRatio`,
  `Papers.arxiv_2507_17697.sum_log_gaussianPDFReal_add_prior`,
  `Papers.arxiv_2507_17697.hasDerivAt_singleParamLogJoint`,
  `Papers.arxiv_2507_17697.hasDerivAt_deriv_singleParamLogJoint`,
  `Papers.arxiv_2507_17697.singleParamGaussNewtonHess`,
  `Papers.arxiv_2507_17697.singleParamGaussNewton_update_mean_and_var`,
  `Papers.arxiv_2507_17697.exists_maximizer_singleParamLogJoint`: log-joint density, derivatives,
  Gauss–Newton Hessian and update equations, and global maximizer existence.
* `Papers.arxiv_2507_17697.prop1_map_isApproxMaximizer`,
  `Papers.arxiv_2507_17697.prop1_map_consistent`,
  `Papers.arxiv_2507_17697.prop1_mle_consistent`,
  `Papers.arxiv_2507_17697.prop1_mle_gap_isLittleOP`: general MAP consistency and the `o_P(1)`
  MLE–MAP criterion gap.
* `Papers.arxiv_2507_17697.prop2_singleParam_map_consistent`,
  `Papers.arxiv_2507_17697.prop2_singleParam_logJoint_map_consistent`: unconditional consistency
  of the single-parameter Gaussian-prior MAP estimator via prior coercivity and Chebyshev bounds.
* `Papers.arxiv_2507_17697.erratum_prop2_limit_equals_true_value`,
  `Papers.arxiv_2507_17697.erratum_prop2_limit_does_not_exist`: counterexamples to the auxiliary
  infinite-limit step in the proof of `\label{prop2}`.
* `Papers.arxiv_2507_17697.simExp_continuous_and_injective`,
  `Papers.arxiv_2507_17697.simCube_continuous_and_injective`,
  `Papers.arxiv_2507_17697.simExpCube_continuous_and_injective`,
  `Papers.arxiv_2507_17697.singleParam_prop2_witness_of_continuous_identifiable`,
  `Papers.arxiv_2507_17697.singleParam_simulation_models_consistent`,
  `Papers.arxiv_2507_17697.prop1_gaussian_location_witness`: non-vacuity witnesses for the
  simulation models and a compact Gaussian location model.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):

* `\label{sec:singleparam}` (L538–580, L1186–1219): `singleParamLogJoint`,
  `sum_log_gaussianPDFReal_add_prior`, `hasDerivAt_singleParamLogJoint`,
  `hasDerivAt_deriv_singleParamLogJoint`, `singleParamGaussNewtonHess`,
  `singleParamGaussNewton_update_mean_and_var`.
* `\label{prop1}` and `\label{claim}` (L900–902, L1228–1303): `prop1_map_isApproxMaximizer`,
  `prop1_map_consistent`, `prop1_mle_consistent`, `prop1_mle_gap_isLittleOP`.
* `\label{prop2}` (L911–914, L1306–1439): `prop2_singleParam_map_consistent`,
  `prop2_singleParam_logJoint_map_consistent`, `erratum_prop2_limit_equals_true_value`,
  `erratum_prop2_limit_does_not_exist`.
* `\label{sec:simulations}` (L1071–1085): `simExp_continuous_and_injective`,
  `simCube_continuous_and_injective`, `simExpCube_continuous_and_injective`,
  `singleParam_simulation_models_consistent`.

## Formalization Notes

* Proof of `\label{prop2}` (L1328–1333): continuity and identifiability at `θ₀` do not imply
  `lim_{θ → ±∞} f(θ)` exists and differs from `f(θ₀)` (`f₁(θ) = θ / (1 + θ²)` has limits
  `f₁(0) = 0`; `f₂(θ) = (2 + sin θ) * θ² / (1 + θ²)` has neither limit). The theorem holds
  unconditionally via quadratic coercivity of the Gaussian prior.
* Minor typographical notes: L912 omits `1 / n` in `M^{(n)}(θ, y)` (present in the proof at L1390,
  L1407, L1413 and matching MAP estimation); L1217 writes `- s²` instead of `+ s²` in the combined
  numerator of the Gauss–Newton Hessian (L567 has the exact `+ s²`).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Single-Parameter Model, Derivatives, and Gauss–Newton Updates -/

section SingleParamModel

/-- Single-parameter nonlinear Gaussian log-joint density up to `θ`-independent normalizing
constants: `-(1/2) ∑_{i < n} (f θ - y i)^2 / s^2 - (1/2) (θ - m_θ)^2 / s_θ^2`. -/
noncomputable def singleParamLogJoint (f : ℝ → ℝ) (s m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ : ℝ) : ℝ :=
  -(2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2) -
    (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2

/-- Unfolding lemma for `singleParamLogJoint`. -/
theorem singleParamLogJoint_def (f : ℝ → ℝ) (s m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) (θ : ℝ) :
    singleParamLogJoint f s m_θ s_θ n y θ =
      -(2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2) -
        (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 :=
  rfl

/-- Single-observation log-likelihood ratio `log (p(y | θ) / p(y | θ₀))` for the single-parameter
Gaussian model with mean function `f` and observation standard deviation `s`. -/
noncomputable def singleParamLogLikRatio (f : ℝ → ℝ) (s θ₀ θ y : ℝ) : ℝ :=
  Real.log (gaussianPDFReal (f θ) ⟨s ^ 2, sq_nonneg s⟩ y /
    gaussianPDFReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩ y)

/-- Unfolding lemma for `singleParamLogLikRatio`. -/
theorem singleParamLogLikRatio_def (f : ℝ → ℝ) (s θ₀ θ y : ℝ) :
    singleParamLogLikRatio f s θ₀ θ y =
      Real.log (gaussianPDFReal (f θ) ⟨s ^ 2, sq_nonneg s⟩ y /
        gaussianPDFReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩ y) :=
  rfl

private lemma log_gaussianPDFReal_sq (m : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m ⟨σ ^ 2, sq_nonneg σ⟩ x) =
      -Real.log √(2 * Real.pi * σ ^ 2) - (x - m) ^ 2 / (2 * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hsqrt : 0 < √(2 * Real.pi * (v : ℝ)) := by rw [hv]; exact Real.sqrt_pos.mpr (by positivity)
  change Real.log (gaussianPDFReal m v x) = _
  rw [gaussianPDFReal_def, Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp, hv]
  ring

/-- Closed-form quadratic expression for the single-observation log-likelihood ratio when
`s ≠ 0`. -/
theorem singleParamLogLikRatio_eq (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (θ₀ θ y : ℝ) :
    singleParamLogLikRatio f s θ₀ θ y =
      (2 * (y - f θ₀) * (f θ - f θ₀) - (f θ - f θ₀) ^ 2) / (2 * s ^ 2) := by
  have hv : (⟨s ^ 2, sq_nonneg s⟩ : ℝ≥0) ≠ 0 := fun h ↦
    hs (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  rw [singleParamLogLikRatio_def,
    Real.log_div (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hv).ne',
    log_gaussianPDFReal_sq (f θ) hs y, log_gaussianPDFReal_sq (f θ₀) hs y]
  ring

private lemma avg_singleParamLogLikRatio_eq (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (θ₀ θ : ℝ)
    {n : ℕ} (hn : n ≠ 0) (y : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ (y i) =
      (2 * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) - f θ₀) * (f θ - f θ₀) -
        (f θ - f θ₀) ^ 2) / (2 * s ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp_rw [singleParamLogLikRatio_eq f hs]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne, hs]

/-- Exact relation between the full Gaussian log-joint density and `singleParamLogJoint`: they
differ only by a `θ`-independent normalizing constant. -/
theorem sum_log_gaussianPDFReal_add_prior (f : ℝ → ℝ) {s s_θ : ℝ} (m_θ : ℝ) (n : ℕ) (y : ℕ → ℝ)
    (θ : ℝ) (hs : s ≠ 0) (hs_θ : s_θ ≠ 0) :
    (∑ i ∈ Finset.range n, Real.log (gaussianPDFReal (f θ) ⟨s ^ 2, sq_nonneg s⟩ (y i))) +
        Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ) =
      singleParamLogJoint f s m_θ s_θ n y θ -
        ((n : ℝ) * Real.log √(2 * Real.pi * s ^ 2) + Real.log √(2 * Real.pi * s_θ ^ 2)) := by
  have hsum : ∑ i ∈ Finset.range n, Real.log (gaussianPDFReal (f θ) ⟨s ^ 2, sq_nonneg s⟩ (y i)) =
      -(n : ℝ) * Real.log √(2 * Real.pi * s ^ 2) -
        (2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2) := by
    simp_rw [log_gaussianPDFReal_sq (f θ) hs, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    have hcongr : ∑ i ∈ Finset.range n, (y i - f θ) ^ 2 / (2 * s ^ 2) =
        ∑ i ∈ Finset.range n, (2 : ℝ)⁻¹ * ((f θ - y i) ^ 2 / s ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr]; ring
  rw [hsum, log_gaussianPDFReal_sq m_θ hs_θ θ, singleParamLogJoint_def]; ring

/-- For `n ≥ 1`, `s ≠ 0`, and `s_θ ≠ 0`, comparing two parameter values under the normalized MAP
log-likelihood-ratio criterion is equivalent to comparing them under `singleParamLogJoint`. -/
theorem singleParamMapObj_le_iff_logJoint_le (f : ℝ → ℝ) {s s_θ : ℝ} (θ₀ m_θ : ℝ) {n : ℕ}
    (y : ℕ → ℝ) (θ₁ θ₂ : ℝ) (hs : s ≠ 0) (hs_θ : s_θ ≠ 0) (hn : 1 ≤ n) :
    ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ₁ (y i) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ₁)) ≤
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ₂ (y i) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ₂)) ↔
      singleParamLogJoint f s m_θ s_θ n y θ₁ ≤ singleParamLogJoint f s m_θ s_θ n y θ₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiff (θ : ℝ) :
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ (y i) +
          (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ) =
        (n : ℝ)⁻¹ * singleParamLogJoint f s m_θ s_θ n y θ +
          (n : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ₀ - y i) ^ 2 / s ^ 2) -
            Real.log √(2 * Real.pi * s_θ ^ 2)) := by
    have hlik : ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ (y i) =
        -(2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2) +
          (2 : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (f θ₀ - y i) ^ 2 / s ^ 2) := by
      simp_rw [singleParamLogLikRatio_eq f hs]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlik, log_gaussianPDFReal_sq m_θ hs_θ θ, singleParamLogJoint_def]; ring
  rw [hdiff θ₁, hdiff θ₂, add_le_add_iff_right, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]

/-- Negative Kullback–Leibler divergence between equal-variance univariate Gaussians with means
`f θ₀` and `f θ` and standard deviation `s ≠ 0`. -/
theorem neg_toReal_klDiv_gaussianReal_eq (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) (θ₀ θ : ℝ) :
    -(klDiv (gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩)
        (gaussianReal (f θ) ⟨s ^ 2, sq_nonneg s⟩)).toReal =
      -(f θ - f θ₀) ^ 2 / (2 * s ^ 2) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hv : v ≠ 0 := fun h ↦ hs (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  change -(klDiv (gaussianReal (f θ₀) v) (gaussianReal (f θ) v)).toReal = _
  rw [InformationTheory.toReal_klDiv_gaussianReal_same_var (f θ₀) (f θ) hv,
    show (v : ℝ) = s ^ 2 from rfl]
  ring

/-- The expected log-likelihood ratio under the true Gaussian distribution `N(f θ₀, s²)` equals
`-D_KL(N(f θ₀, s²) ‖ N(f θ, s²))`. -/
theorem integral_singleParamLogLikRatio_eq_neg_klDiv (f : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (θ₀ θ : ℝ) :
    ∫ x, singleParamLogLikRatio f s θ₀ θ x ∂gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩ =
      -(klDiv (gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩)
        (gaussianReal (f θ) ⟨s ^ 2, sq_nonneg s⟩)).toReal := by
  simp_rw [singleParamLogLikRatio_eq f hs]
  let μ : Measure ℝ := gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩
  have hprob_inst : IsProbabilityMeasure μ := instIsProbabilityMeasureGaussianReal _ _
  have hid : Integrable (fun x : ℝ ↦ x) μ := (memLp_id_gaussianReal 1).integrable le_rfl
  have hlin : Integrable (fun x : ℝ ↦ 2 * (x - f θ₀) * (f θ - f θ₀)) μ :=
    ((hid.sub (integrable_const _)).const_mul 2).mul_const _
  have hprob : μ.real Set.univ = 1 := @probReal_univ ℝ _ μ hprob_inst
  have hint : ∫ x, (2 * (x - f θ₀) * (f θ - f θ₀) - (f θ - f θ₀) ^ 2) / (2 * s ^ 2) ∂μ =
      -(f θ - f θ₀) ^ 2 / (2 * s ^ 2) := by
    rw [integral_div, integral_sub hlin (integrable_const _), integral_mul_const,
      integral_const_mul, integral_sub hid (integrable_const _), integral_const, hprob, one_smul,
      show ∫ x, x ∂μ = f θ₀ from integral_id_gaussianReal,
      show ∫ _ : ℝ, (f θ - f θ₀) ^ 2 ∂μ = (f θ - f θ₀) ^ 2 by rw [integral_const, hprob, one_smul]]
    ring
  exact hint.trans (neg_toReal_klDiv_gaussianReal_eq f hs θ₀ θ).symm

private lemma hasDerivAt_singleParamLogJoint_sum (f : ℝ → ℝ) (s m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ)
    {θ f' : ℝ} (hf : HasDerivAt f f' θ) :
    HasDerivAt (singleParamLogJoint f s m_θ s_θ n y)
      ((m_θ - θ) / s_θ ^ 2 - (∑ i ∈ Finset.range n, (f θ - y i)) * f' / s ^ 2) θ := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range n) ↦ by
    simpa [pow_one] using ((hf.sub_const (y i)).pow 2).div_const (s ^ 2)
  have hprior : HasDerivAt (fun t ↦ (2 : ℝ)⁻¹ * (t - m_θ) ^ 2 / s_θ ^ 2)
      ((θ - m_θ) / s_θ ^ 2) θ := by
    have h1 : HasDerivAt (fun t ↦ (t - m_θ) ^ 2) (2 * (θ - m_θ) ^ (2 - 1) * 1) θ :=
      ((hasDerivAt_id θ).sub_const m_θ).pow 2
    convert (h1.const_mul (2 : ℝ)⁻¹).div_const (s_θ ^ 2) using 1
    ring
  refine ((hsum.const_mul (-(2 : ℝ)⁻¹)).sub hprior).congr_deriv ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    Finset.sum_congr rfl fun i _ ↦ show -(2 : ℝ)⁻¹ * (2 * (f θ - y i) * f' / s ^ 2) =
      -((f θ - y i) * f' / s ^ 2) by ring, Finset.sum_neg_distrib]
  ring

/-- Exact first derivative of the single-parameter log-joint density in terms of the sample mean
`ybar = (∑ i < n, y i) / n` (valid for `n ≠ 0`). -/
theorem hasDerivAt_singleParamLogJoint (f : ℝ → ℝ) (s m_θ s_θ : ℝ) {n : ℕ} (y : ℕ → ℝ)
    {θ f' : ℝ} (hf : HasDerivAt f f' θ) (hn : n ≠ 0) :
    let ybar := (∑ i ∈ Finset.range n, y i) / (n : ℝ)
    HasDerivAt (singleParamLogJoint f s m_θ s_θ n y)
      ((m_θ - θ) / s_θ ^ 2 - (n : ℝ) / s ^ 2 * (f' * (f θ - ybar))) θ := by
  intro ybar
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine (hasDerivAt_singleParamLogJoint_sum f s m_θ s_θ n y hf).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show ∑ i ∈ Finset.range n, y i = (n : ℝ) * ybar by dsimp [ybar]; field_simp [hn_ne]]
  ring

/-- Exact second derivative of the single-parameter log-joint density when `f` is twice
differentiable near `θ`. -/
theorem hasDerivAt_deriv_singleParamLogJoint (f f' : ℝ → ℝ) (s m_θ s_θ : ℝ) (n : ℕ) (y : ℕ → ℝ)
    {θ f'' : ℝ} (hf : ∀ᶠ t in 𝓝 θ, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f'' θ) :
    HasDerivAt (deriv (singleParamLogJoint f s m_θ s_θ n y))
      (-(n : ℝ) / s ^ 2 * (f' θ) ^ 2 -
        (∑ i ∈ Finset.range n, (f θ - y i)) / s ^ 2 * f'' - 1 / s_θ ^ 2) θ := by
  have heq : deriv (singleParamLogJoint f s m_θ s_θ n y) =ᶠ[𝓝 θ]
      fun t ↦ (m_θ - t) / s_θ ^ 2 - (∑ i ∈ Finset.range n, (f t - y i)) * f' t / s ^ 2 :=
    hf.mono fun t ht ↦ (hasDerivAt_singleParamLogJoint_sum f s m_θ s_θ n y ht).deriv
  have h1 : HasDerivAt (fun t ↦ (m_θ - t) / s_θ ^ 2) (-1 / s_θ ^ 2) θ := by
    simpa [zero_sub, neg_div] using
      ((hasDerivAt_const θ m_θ).sub (hasDerivAt_id θ)).div_const (s_θ ^ 2)
  have hsum : HasDerivAt (fun t ↦ ∑ i ∈ Finset.range n, (f t - y i)) ((n : ℝ) * f' θ) θ := by
    have h0 := HasDerivAt.fun_sum (u := Finset.range n) fun i _ ↦ hf.self_of_nhds.sub_const (y i)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
  refine ((h1.sub ((hsum.mul hf').div_const (s ^ 2))).congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Gauss–Newton approximate second derivative of the single-parameter log-joint density obtained
by dropping the second derivative `f''`: `-(n * f'² * s_θ² + s²) / (s² * s_θ²)`. -/
noncomputable def singleParamGaussNewtonHess (f' s s_θ : ℝ) (n : ℕ) : ℝ :=
  -((n : ℝ) * f' ^ 2 * s_θ ^ 2 + s ^ 2) / (s ^ 2 * s_θ ^ 2)

/-- Unfolding lemma for `singleParamGaussNewtonHess`. -/
theorem singleParamGaussNewtonHess_def (f' s s_θ : ℝ) (n : ℕ) :
    singleParamGaussNewtonHess f' s s_θ n =
      -((n : ℝ) * f' ^ 2 * s_θ ^ 2 + s ^ 2) / (s ^ 2 * s_θ ^ 2) :=
  rfl

/-- Algebraic decomposition `-(n / s²) * f'² - 1 / s_θ²` of the Gauss–Newton approximate
Hessian (confirming the `+ s²` sign in the combined numerator). -/
theorem singleParamGaussNewtonHess_eq_sub (f' : ℝ) {s s_θ : ℝ} (n : ℕ)
    (hs : s ≠ 0) (hs_θ : s_θ ≠ 0) :
    singleParamGaussNewtonHess f' s s_θ n = -(n : ℝ) / s ^ 2 * f' ^ 2 - 1 / s_θ ^ 2 := by
  rw [singleParamGaussNewtonHess_def]; field_simp [hs, hs_θ]; ring

/-- The Gauss–Newton approximate Hessian is strictly negative whenever `s ≠ 0` and `s_θ ≠ 0`. -/
theorem singleParamGaussNewtonHess_neg (f' : ℝ) {s s_θ : ℝ} (n : ℕ)
    (hs : s ≠ 0) (hs_θ : s_θ ≠ 0) :
    singleParamGaussNewtonHess f' s s_θ n < 0 := by
  rw [singleParamGaussNewtonHess_def]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (by positivity)
    (sq_pos_of_ne_zero hs))) (mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_ne_zero hs_θ))

/-- Exact correspondence between the Newton / Variational Laplace update formulas using
`singleParamGaussNewtonHess` and the closed-form single-parameter mean and variance updates. -/
theorem singleParamGaussNewton_update_mean_and_var (μ f_μ f' ybar m_θ : ℝ) {s s_θ : ℝ} (n : ℕ) :
    μ - (singleParamGaussNewtonHess f' s s_θ n)⁻¹ *
        ((m_θ - μ) / s_θ ^ 2 - (n : ℝ) / s ^ 2 * (f' * (f_μ - ybar))) =
      μ + s ^ 2 * s_θ ^ 2 / ((n : ℝ) * f' ^ 2 * s_θ ^ 2 + s ^ 2) *
        ((m_θ - μ) / s_θ ^ 2 - (n : ℝ) / s ^ 2 * (f' * (f_μ - ybar))) ∧
    -(singleParamGaussNewtonHess f' s s_θ n)⁻¹ =
      s ^ 2 * s_θ ^ 2 / ((n : ℝ) * f' ^ 2 * s_θ ^ 2 + s ^ 2) := by
  have hinv : -(singleParamGaussNewtonHess f' s s_θ n)⁻¹ =
      s ^ 2 * s_θ ^ 2 / ((n : ℝ) * f' ^ 2 * s_θ ^ 2 + s ^ 2) := by
    rw [singleParamGaussNewtonHess_def, neg_div, inv_neg, neg_neg, inv_div]
  exact ⟨by rw [← hinv]; ring, hinv⟩

/-- Global existence of a MAP maximizer of `singleParamLogJoint` for any continuous transform
function `f` and nonzero prior standard deviation `s_θ`, by quadratic coercivity of the Gaussian
prior. -/
theorem exists_maximizer_singleParamLogJoint {f : ℝ → ℝ} (hf : Continuous f) {s s_θ : ℝ}
    (m_θ : ℝ) (n : ℕ) (y : ℕ → ℝ) (hs_θ : s_θ ≠ 0) :
    ∃ θ_hat : ℝ, ∀ θ : ℝ,
      singleParamLogJoint f s m_θ s_θ n y θ ≤ singleParamLogJoint f s m_θ s_θ n y θ_hat := by
  set L : ℝ → ℝ := singleParamLogJoint f s m_θ s_θ n y
  have hL_cont : Continuous L :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((hf.sub continuous_const).pow 2).div_const (s ^ 2))).sub
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const (s_θ ^ 2))
  set R : ℝ := √(2 * s_θ ^ 2 * (|L m_θ| + 1))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hm_mem : m_θ ∈ Set.Icc (m_θ - R) (m_θ + R) := ⟨by linarith, by linarith⟩
  obtain ⟨θ_hat, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨m_θ, hm_mem⟩ hL_cont.continuousOn
  refine ⟨θ_hat, fun θ ↦ ?_⟩
  by_cases hmem : θ ∈ Set.Icc (m_θ - R) (m_θ + R)
  · exact hmax hmem
  · have hge : R ≤ |θ - m_θ| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hmem
      rcases hmem with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hsq : 2 * s_θ ^ 2 * (|L m_θ| + 1) ≤ (θ - m_θ) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * s_θ ^ 2 * (|L m_θ| + 1)), ← sq_abs (θ - m_θ)]
      exact pow_le_pow_left₀ hR_nn hge 2
    have hpri : |L m_θ| + 1 ≤ (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero hs_θ)]; linarith
    have hsum_nn : 0 ≤ (2 : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2 :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hL_le : L θ ≤ L m_θ := by
      have h0 : L θ = -((2 : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f θ - y i) ^ 2 / s ^ 2) -
          (2 : ℝ)⁻¹ * (θ - m_θ) ^ 2 / s_θ ^ 2 := by
        dsimp [L]; rw [singleParamLogJoint_def]; ring
      linarith [neg_abs_le (L m_θ)]
    exact hL_le.trans (hmax hm_mem)

/-- Global existence of a maximizer of the normalized single-parameter MAP log-likelihood-ratio
criterion for any `n ≥ 1`, continuous `f`, and nonzero `s, s_θ`. -/
theorem exists_maximizer_singleParamMapObj {f : ℝ → ℝ} (hf : Continuous f) {s s_θ : ℝ}
    (θ₀ m_θ : ℝ) {n : ℕ} (y : ℕ → ℝ) (hs : s ≠ 0) (hs_θ : s_θ ≠ 0) (hn : 1 ≤ n) :
    ∃ θ_hat : ℝ, ∀ θ : ℝ,
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ (y i) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ)) ≤
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ_hat (y i) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ_hat)) := by
  obtain ⟨θ_hat, hmax⟩ := exists_maximizer_singleParamLogJoint hf m_θ n y hs_θ
  exact ⟨θ_hat, fun θ ↦
    (singleParamMapObj_le_iff_logJoint_le f θ₀ m_θ y θ θ_hat hs hs_θ hn).mpr (hmax θ)⟩

end SingleParamModel

/-! ### 2. General MAP Consistency and MLE–MAP Criterion Gap -/

section GeneralMAPConsistency

variable {Ω Θ : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every MAP maximizer of `M_n(θ) + n⁻¹ * logPrior θ` with `logPrior` bounded above is an
approximate $M$-estimator (`ProbabilityTheory.IsApproxMaximizer`) of `M_n` relative to `θ₀`. -/
theorem prop1_map_isApproxMaximizer {M_n : ℕ → Ω → Θ → ℝ} {logPrior : Θ → ℝ} {θ₀ : Θ}
    {μ : ℕ → Ω → Θ} (hprior_bdd : ∃ C : ℝ, ∀ θ : Θ, logPrior θ ≤ C)
    (hμ_max : ∀ n : ℕ, 1 ≤ n → ∀ ω θ,
      M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤ M_n n ω (μ n ω) + (n : ℝ)⁻¹ * logPrior (μ n ω)) :
    IsApproxMaximizer atTop (fun _ : ℕ ↦ P) (fun n ↦ M_n (n + 1)) θ₀ (fun n ↦ μ (n + 1)) := by
  obtain ⟨C, hC⟩ := hprior_bdd
  set K : ℝ := max 0 (C - logPrior θ₀)
  refine ⟨fun n _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * K, fun _ ↦ measurable_const,
    fun _ _ ↦ by positivity, fun c hc ↦ ?_, fun n ω ↦ ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * K) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const K
    refine tendsto_const_nhds.congr' ((htend.eventually (gt_mem_nhds hc)).mono fun n hn ↦ ?_)
    have hemp : {ω : Ω | c ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * K} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hn
    change 0 = P.real {ω : Ω | c ≤ (((n + 1 : ℕ) : ℝ)⁻¹ * K)}
    rw [hemp, measureReal_empty]
  · have hopt := hμ_max (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) ω θ₀
    have hdiff : logPrior (μ (n + 1) ω) - logPrior θ₀ ≤ K :=
      (sub_le_sub_right (hC _) _).trans (le_max_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹)
    linarith

variable [PseudoMetricSpace Θ] [IsFiniteMeasure P]

/-- **General MAP consistency**: if `M` is well-separated at `θ₀`, `M_n` converges uniformly in
probability to `M` over `Θ`, `logPrior` is bounded above, and `μ n` maximizes
`M_n n · + n⁻¹ * logPrior` for `n ≥ 1`, then `μ n` converges in probability to `θ₀`. -/
theorem prop1_map_consistent {M_n : ℕ → Ω → Θ → ℝ} {M logPrior : Θ → ℝ} {θ₀ : Θ}
    {μ : ℕ → Ω → Θ} (hsep : IsWellSeparatedMaximizer M θ₀)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | ∃ θ : Θ, δ ≤ |M_n n ω θ - M θ|}) atTop (𝓝 0))
    (hprior_bdd : ∃ C : ℝ, ∀ θ : Θ, logPrior θ ≤ C)
    (hμ_max : ∀ n : ℕ, 1 ≤ n → ∀ ω θ,
      M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤ M_n n ω (μ n ω) + (n : ℝ)⁻¹ * logPrior (μ n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (μ n ω) θ₀}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  obtain ⟨C, hC⟩ := hprior_bdd
  set K : ℝ := max 0 (C - logPrior θ₀)
  have htol_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * K) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hunif (δ / 3) (by positivity))
  filter_upwards [(eventually_ge_atTop 1).and
    (htol_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))] with n ⟨hn1, htol⟩
  refine measureReal_mono fun ω hω ↦ ?_
  have hM_gap : M (μ n ω) ≤ M θ₀ - δ := hδ (μ n ω) hω
  have hopt := hμ_max n hn1 ω θ₀
  have hpen : (n : ℝ)⁻¹ * (logPrior (μ n ω) - logPrior θ₀) ≤ (n : ℝ)⁻¹ * K :=
    mul_le_mul_of_nonneg_left ((sub_le_sub_right (hC _) _).trans (le_max_right _ _)) (by positivity)
  by_contra hnot
  change ¬ ∃ θ : Θ, δ / 3 ≤ |M_n n ω θ - M θ| at hnot
  push Not at hnot
  linarith [(abs_lt.mp (hnot (μ n ω))).1, (abs_lt.mp (hnot (μ n ω))).2,
    (abs_lt.mp (hnot θ₀)).1, (abs_lt.mp (hnot θ₀)).2]

/-- **Consistency of an MLE** under well-separation and uniform convergence in probability. -/
theorem prop1_mle_consistent {M_n : ℕ → Ω → Θ → ℝ} {M : Θ → ℝ} {θ₀ : Θ}
    {θ_mle : ℕ → Ω → Θ} (hsep : IsWellSeparatedMaximizer M θ₀)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | ∃ θ : Θ, δ ≤ |M_n n ω θ - M θ|}) atTop (𝓝 0))
    (hmle_max : ∀ n : ℕ, 1 ≤ n → ∀ ω θ, M_n n ω θ ≤ M_n n ω (θ_mle n ω))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist (θ_mle n ω) θ₀}) atTop (𝓝 0) :=
  prop1_map_consistent (logPrior := fun _ ↦ 0) hsep hunif ⟨0, fun _ ↦ le_rfl⟩
    (fun n hn ω θ ↦ by simpa using hmle_max n hn ω θ) hε

/-- **MLE–MAP criterion gap (`o_P(1)`)**: under well-separation, uniform convergence in
probability, continuity of `logPrior` at `θ₀`, and an upper bound on `logPrior`, the criterion
difference `M_n(θ_mle) - M_n(μ)` between an MLE and a MAP estimator converges in probability to
`0`. -/
theorem prop1_mle_gap_isLittleOP {M_n : ℕ → Ω → Θ → ℝ} {M logPrior : Θ → ℝ} {θ₀ : Θ}
    {θ_mle μ : ℕ → Ω → Θ} (hsep : IsWellSeparatedMaximizer M θ₀)
    (hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | ∃ θ : Θ, δ ≤ |M_n n ω θ - M θ|}) atTop (𝓝 0))
    (hprior_cont : ContinuousAt logPrior θ₀)
    (hprior_bdd : ∃ C : ℝ, ∀ θ : Θ, logPrior θ ≤ C)
    (hmle_max : ∀ n : ℕ, 1 ≤ n → ∀ ω θ, M_n n ω θ ≤ M_n n ω (θ_mle n ω))
    (hμ_max : ∀ n : ℕ, 1 ≤ n → ∀ ω θ,
      M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤ M_n n ω (μ n ω) + (n : ℝ)⁻¹ * logPrior (μ n ω)) :
    IsLittleOP P (fun n ω ↦ M_n n ω (θ_mle n ω) - M_n n ω (μ n ω)) := by
  obtain ⟨C, hC⟩ := hprior_bdd
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hprior_cont 1 zero_lt_one
  intro ε hε
  set B : ℝ := max 0 (C - (logPrior θ₀ - 1))
  have hB_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * B) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const B
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (prop1_mle_consistent hsep hunif hmle_max hr_pos)
  filter_upwards [(eventually_ge_atTop 1).and (hB_tend.eventually (gt_mem_nhds hε))] with n
    ⟨hn1, hB_lt⟩
  refine measureReal_mono fun ω hω ↦ ?_
  have hge0 : 0 ≤ M_n n ω (θ_mle n ω) - M_n n ω (μ n ω) :=
    sub_nonneg.mpr (hmle_max n hn1 ω (μ n ω))
  have hgap : ε ≤ M_n n ω (θ_mle n ω) - M_n n ω (μ n ω) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hge0] using hω
  by_contra hlt_r
  have hprior_lb : logPrior θ₀ - 1 ≤ logPrior (θ_mle n ω) := by
    have habs : |logPrior (θ_mle n ω) - logPrior θ₀| < 1 := by
      simpa [Real.dist_eq] using hr (not_le.mp hlt_r)
    linarith [(abs_lt.mp habs).1]
  have hdiff : logPrior (μ n ω) - logPrior (θ_mle n ω) ≤ B :=
    (sub_le_sub (hC _) hprior_lb).trans (le_max_right _ _)
  have hpen : (n : ℝ)⁻¹ * (logPrior (μ n ω) - logPrior (θ_mle n ω)) < ε :=
    (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_lt hB_lt
  linarith [hμ_max n hn1 ω (θ_mle n ω)]

end GeneralMAPConsistency

/-! ### 3. Unconditional Consistency for the Single-Parameter Model & Limit Counterexamples -/

section SingleParamConsistency

private lemma chebyshev_sampleMean_gaussian_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m s : ℝ} {y : ℕ → Ω → ℝ} (hy_indep : iIndepFun y P)
    (hy_law : ∀ i : ℕ, HasLaw (y i) (gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    P.real {ω | √u ≤ |(∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - m|} ≤
      s ^ 2 / ((n : ℝ) * u) := by
  set ybar : Ω → ℝ := fun ω ↦ (∑ i ∈ Finset.range n, y i ω) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem (i : ℕ) : MemLp (y i) 2 P := (hy_law i).memLp (memLp_id_gaussianReal 2)
  have hybar_eq : ybar = (n : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range n, y i ω := by
    ext ω; simp [ybar, div_eq_inv_mul]
  have hybar_mem : MemLp ybar 2 P := by
    rw [hybar_eq]; exact (memLp_finsetSum (Finset.range n) fun i _ ↦ hmem i).const_smul (n : ℝ)⁻¹
  have hybar_mean : P[ybar] = m := by
    have hmean_i (i : ℕ) : P[y i] = m := by
      rw [(hy_law i).integral_eq]; exact integral_id_gaussianReal
    have hsum_int : ∫ ω, ∑ i ∈ Finset.range n, y i ω ∂P = ∑ i ∈ Finset.range n, P[y i] := by
      simpa using integral_finsetSum (Finset.range n) fun i _ ↦ (hmem i).integrable one_le_two
    rw [show P[ybar] = (∑ i ∈ Finset.range n, P[y i]) / (n : ℝ) by
      dsimp [ybar]; rw [integral_div, hsum_int]]
    simp_rw [hmean_i]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ m hn_pos.ne']
  have hybar_var : Var[ybar; P] = s ^ 2 / (n : ℝ) := by
    have hvar_i (i : ℕ) : Var[y i; P] = s ^ 2 := by
      rw [(hy_law i).variance_eq]; exact @variance_id_gaussianReal m ⟨s ^ 2, sq_nonneg s⟩
    rw [hybar_eq, show (fun ω ↦ ∑ i ∈ Finset.range n, y i ω) = ∑ i ∈ Finset.range n, y i by
      ext ω; simp, variance_smul, IndepFun.variance_sum (fun i _ ↦ hmem i)
      (fun i _ j _ hij ↦ hy_indep.indepFun hij)]
    simp_rw [hvar_i]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hybar_mem (Real.sqrt_pos.mpr hu)
  rw [hybar_mean, hybar_var, Real.sq_sqrt hu.le] at hcheb
  have hreal : P.real {ω | √u ≤ |ybar ω - m|} ≤ (s ^ 2 / (n : ℝ)) / u := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  simpa [ybar, div_div] using hreal

private lemma tendsto_const_div_nat_mul (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ a / ((n : ℝ) * b)) atTop (𝓝 0) := by
  have hrew : (fun n : ℕ ↦ a / ((n : ℝ) * b)) = fun n : ℕ ↦ (a / b) * (n : ℝ)⁻¹ := by
    ext n; ring
  rw [hrew]
  simpa [mul_zero] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (a / b)

private lemma singleParam_coercivity_and_fit
    {f : ℝ → ℝ} {θ₀ s m_θ s_θ ybar μ : ℝ} {n : ℕ}
    (hs : 0 < s) (hs_θ : 0 < s_θ) (hn : 1 ≤ n)
    (hkey : 0 ≤ (2 * (ybar - f θ₀) * (f μ - f θ₀) - (f μ - f θ₀) ^ 2) / (2 * s ^ 2) +
      ((θ₀ - m_θ) ^ 2 - (μ - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2)) :
    (μ - m_θ) ^ 2 ≤ (θ₀ - m_θ) ^ 2 + (s_θ / s) ^ 2 * ((n : ℝ) * (ybar - f θ₀) ^ 2) ∧
    (f μ - f θ₀) ^ 2 ≤ 4 * (ybar - f θ₀) ^ 2 + 2 * (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set a := ybar - f θ₀
  set b := f μ - f θ₀
  have hcoerc : (μ - m_θ) ^ 2 ≤ (θ₀ - m_θ) ^ 2 + (s_θ / s) ^ 2 * ((n : ℝ) * a ^ 2) := by
    have hdiv : (2 * a * b - b ^ 2) / (2 * s ^ 2) ≤ a ^ 2 / (2 * s ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (show 0 ≤ a ^ 2 / (2 * s ^ 2) +
        ((θ₀ - m_θ) ^ 2 - (μ - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2) by linarith)
      (by positivity : 0 ≤ 2 * (n : ℝ) * s_θ ^ 2)
    have hsimp : 2 * (n : ℝ) * s_θ ^ 2 * (a ^ 2 / (2 * s ^ 2) +
        ((θ₀ - m_θ) ^ 2 - (μ - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2)) =
        (s_θ / s) ^ 2 * ((n : ℝ) * a ^ 2) + ((θ₀ - m_θ) ^ 2 - (μ - m_θ) ^ 2) := by
      field_simp [hs.ne', hs_θ.ne', hn_pos.ne']
    linarith
  have hfit : b ^ 2 ≤ 4 * a ^ 2 + 2 * (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) := by
    have hdrop : ((θ₀ - m_θ) ^ 2 - (μ - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2) ≤
        (θ₀ - m_θ) ^ 2 / (2 * (n : ℝ) * s_θ ^ 2) :=
      div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (show 0 ≤ (2 * a * b - b ^ 2) / (2 * s ^ 2) +
        (θ₀ - m_θ) ^ 2 / (2 * (n : ℝ) * s_θ ^ 2) by linarith) (by positivity : 0 ≤ 2 * s ^ 2)
    have hsimp : 2 * s ^ 2 * ((2 * a * b - b ^ 2) / (2 * s ^ 2) +
        (θ₀ - m_θ) ^ 2 / (2 * (n : ℝ) * s_θ ^ 2)) =
        2 * a * b - b ^ 2 + (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) := by
      field_simp [hs.ne', hs_θ.ne', hn_pos.ne']
    have hlin : 0 ≤ 2 * a * b - b ^ 2 + (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) := by linarith
    have h2ab : 2 * a * b - b ^ 2 ≤ 2 * a ^ 2 - b ^ 2 / 2 := by nlinarith [sq_nonneg (b - 2 * a)]
    have hhalf : b ^ 2 / 2 ≤ 2 * a ^ 2 + (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) := by linarith
    linarith [show 2 * (b ^ 2 / 2) = b ^ 2 by ring,
      show 2 * (2 * a ^ 2 + (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ)) =
        4 * a ^ 2 + 2 * (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2 / (n : ℝ) by ring]
  exact ⟨hcoerc, hfit⟩

/-- **Unconditional MAP consistency for the single-parameter nonlinear Gaussian model**: for any
continuous transform `f : ℝ → ℝ` that is identifiable at `θ₀` (`θ ≠ θ₀ → f θ ≠ f θ₀`), any
positive observation and prior standard deviations `s, s_θ > 0`, any prior mean `m_θ`, and i.i.d.
observations `y_i ~ N(f θ₀, s²)`, any global MAP maximizer `μ n` converges in probability to `θ₀`
without any auxiliary limit assumption on `f` at `±∞`. -/
theorem prop2_singleParam_map_consistent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {θ₀ s m_θ s_θ : ℝ} {y : ℕ → Ω → ℝ} {μ : ℕ → Ω → ℝ}
    (hf_cont : Continuous f) (hf_id : ∀ θ : ℝ, θ ≠ θ₀ → f θ ≠ f θ₀)
    (hs : 0 < s) (hs_θ : 0 < s_θ)
    (hy_indep : iIndepFun y P)
    (hy_law : ∀ i : ℕ, HasLaw (y i) (gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩) P)
    (hμ_max : ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω, ∀ θ : ℝ,
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ (y i ω) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ θ)) ≤
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ (μ n ω) (y i ω) +
        (n : ℝ)⁻¹ * Real.log (gaussianPDFReal m_θ ⟨s_θ ^ 2, sq_nonneg s_θ⟩ (μ n ω)))) :
    IsLittleOP P (fun n ω ↦ μ n ω - θ₀) := by
  set ybar : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ Finset.range n, y i ω) / (n : ℝ)
  have hkey (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
      0 ≤ (2 * (ybar n ω - f θ₀) * (f (μ n ω) - f θ₀) - (f (μ n ω) - f θ₀) ^ 2) / (2 * s ^ 2) +
        ((θ₀ - m_θ) ^ 2 - (μ n ω - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    have hopt := hμ_max n hn ω θ₀
    have hsum_θ0 : ∑ i ∈ Finset.range n, singleParamLogLikRatio f s θ₀ θ₀ (y i ω) = 0 := by
      simp [singleParamLogLikRatio_eq f hs.ne']
    rw [hsum_θ0, mul_zero, zero_add,
      avg_singleParamLogLikRatio_eq f hs.ne' θ₀ (μ n ω) (Nat.one_le_iff_ne_zero.mp hn) _,
      log_gaussianPDFReal_sq m_θ hs_θ.ne' θ₀,
      log_gaussianPDFReal_sq m_θ hs_θ.ne' (μ n ω)] at hopt
    have hpri :
        (n : ℝ)⁻¹ * (-Real.log √(2 * Real.pi * s_θ ^ 2) - (μ n ω - m_θ) ^ 2 / (2 * s_θ ^ 2)) -
          (n : ℝ)⁻¹ * (-Real.log √(2 * Real.pi * s_θ ^ 2) - (θ₀ - m_θ) ^ 2 / (2 * s_θ ^ 2)) =
          ((θ₀ - m_θ) ^ 2 - (μ n ω - m_θ) ^ 2) / (2 * (n : ℝ) * s_θ ^ 2) := by
      field_simp [hn_ne, hs_θ.ne']; ring
    linarith
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set M : ℝ := 2 * s ^ 2 / η + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : s ^ 2 / M < η / 2 := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (2 * s ^ 2 / η) * (η / 2) = s ^ 2 := by field_simp [hη.ne']
    dsimp [M]; nlinarith
  have hcheb_M (n : ℕ) (hn : 1 ≤ n) :
      P.real {ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} ≤ s ^ 2 / M := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hset : {ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} =
        {ω | √(M / (n : ℝ)) ≤ |ybar n ω - f θ₀|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (sq_nonneg _), div_le_iff₀ hn_pos, mul_comm]
    rw [hset]
    have hcb := chebyshev_sampleMean_gaussian_sq hy_indep hy_law hn (div_pos hM_pos hn_pos)
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hcb
  set R : ℝ := √((θ₀ - m_θ) ^ 2 + (s_θ / s) ^ 2 * M)
  set K : Set ℝ := Set.Icc (m_θ - R) (m_θ + R) ∩ {θ : ℝ | ε ≤ |θ - θ₀|}
  have hK_compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have mem_Icc_of_lt {n : ℕ} (hn1 : 1 ≤ n) {ω : Ω} (hM_lt : (n : ℝ) * (ybar n ω - f θ₀) ^ 2 < M) :
      μ n ω ∈ Set.Icc (m_θ - R) (m_θ + R) := by
    have hco := (singleParam_coercivity_and_fit hs hs_θ hn1 (hkey n hn1 ω)).1
    have hsq_le : (μ n ω - m_θ) ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hM_lt.le (sq_nonneg (s_θ / s))]
    have habs : |μ n ω - m_θ| ≤ R :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (Real.sqrt_nonneg _))
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  by_cases hK_ne : K.Nonempty
  · obtain ⟨θ_min, hθ_min_K, hmin⟩ := hK_compact.exists_isMinOn hK_ne
      ((hf_cont.sub continuous_const).pow 2).continuousOn
    have hθ_min_ne : θ_min ≠ θ₀ := fun heq ↦ by
      have hge : ε ≤ |θ_min - θ₀| := hθ_min_K.2
      rw [heq, sub_self, abs_zero] at hge; linarith
    set c : ℝ := (f θ_min - f θ₀) ^ 2
    have hc_pos : 0 < c := sq_pos_of_ne_zero (sub_ne_zero.mpr (hf_id θ_min hθ_min_ne))
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_const_div_nat_mul (2 * (s / s_θ) ^ 2 * (θ₀ - m_θ) ^ 2) 1).eventually
        (gt_mem_nhds (half_pos hc_pos)),
      (tendsto_const_div_nat_mul (s ^ 2) (c / 8)).eventually (gt_mem_nhds (half_pos hη))] with
      n hn1 hpri_lt htail_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ ‖μ n ω - θ₀‖} ⊆
        {ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} ∪
          {ω | √(c / 8) ≤ |ybar n ω - f θ₀|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
      by_contra! hlt
      have hc_le : c ≤ (f (μ n ω) - f θ₀) ^ 2 := hmin ⟨mem_Icc_of_lt hn1 hlt.1, hω⟩
      have hybar_sq : (ybar n ω - f θ₀) ^ 2 < c / 8 := by
        have hsq := pow_lt_pow_left₀ hlt.2 (abs_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
      simp only [mul_one] at hpri_lt
      linarith [(singleParam_coercivity_and_fit hs hs_θ hn1 (hkey n hn1 ω)).2]
    have hcb2 := chebyshev_sampleMean_gaussian_sq hy_indep hy_law hn1 (by positivity : 0 < c / 8)
    calc P.real {ω | ε ≤ ‖μ n ω - θ₀‖}
        ≤ P.real ({ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} ∪
            {ω | √(c / 8) ≤ |ybar n ω - f θ₀|}) := measureReal_mono hsub
      _ ≤ P.real {ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} +
            P.real {ω | √(c / 8) ≤ |ybar n ω - f θ₀|} := measureReal_union_le _ _
      _ ≤ s ^ 2 / M + s ^ 2 / ((n : ℝ) * (c / 8)) := add_le_add (hcheb_M n hn1) hcb2
      _ < η := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hsub : {ω | ε ≤ ‖μ n ω - θ₀‖} ⊆ {ω | M ≤ (n : ℝ) * (ybar n ω - f θ₀) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      by_contra! hM_lt
      have hmem_K : μ n ω ∈ K := ⟨mem_Icc_of_lt hn1 hM_lt, hω⟩
      rw [hK_ne] at hmem_K
      exact hmem_K
    exact ((measureReal_mono hsub).trans (hcheb_M n hn1)).trans_lt (by linarith)

/-- Equivalent log-joint formulation of unconditional single-parameter MAP consistency: any global
maximizer `μ n` of `singleParamLogJoint f s m_θ s_θ n (fun i ↦ y i ω)` converges in probability
to `θ₀`. -/
theorem prop2_singleParam_logJoint_map_consistent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {θ₀ s m_θ s_θ : ℝ} {y : ℕ → Ω → ℝ} {μ : ℕ → Ω → ℝ}
    (hf_cont : Continuous f) (hf_id : ∀ θ : ℝ, θ ≠ θ₀ → f θ ≠ f θ₀)
    (hs : 0 < s) (hs_θ : 0 < s_θ)
    (hy_indep : iIndepFun y P)
    (hy_law : ∀ i : ℕ, HasLaw (y i) (gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩) P)
    (hμ_max : ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω, ∀ θ : ℝ,
      singleParamLogJoint f s m_θ s_θ n (fun i ↦ y i ω) θ ≤
        singleParamLogJoint f s m_θ s_θ n (fun i ↦ y i ω) (μ n ω)) :
    IsLittleOP P (fun n ω ↦ μ n ω - θ₀) :=
  prop2_singleParam_map_consistent hf_cont hf_id hs hs_θ hy_indep hy_law fun n hn ω θ ↦
    (singleParamMapObj_le_iff_logJoint_le f θ₀ m_θ (fun i ↦ y i ω) θ (μ n ω)
      hs.ne' hs_θ.ne' hn).mpr (hμ_max n hn ω θ)

/-- **Counterexample 1 to the auxiliary limit claim at L1333**: `f₁(θ) = θ / (1 + θ²)` is continuous
and identifiable at `θ₀ = 0`, yet `lim_{θ → +∞} f₁(θ) = lim_{θ → -∞} f₁(θ) = f₁(0) = 0`. -/
theorem erratum_prop2_limit_equals_true_value :
    let f₁ : ℝ → ℝ := fun θ ↦ θ / (1 + θ ^ 2)
    Continuous f₁ ∧ (∀ θ : ℝ, θ ≠ 0 → f₁ θ ≠ f₁ 0) ∧
      Tendsto f₁ atTop (𝓝 (f₁ 0)) ∧ Tendsto f₁ atBot (𝓝 (f₁ 0)) := by
  intro f₁
  have hden (θ : ℝ) : 0 < 1 + θ ^ 2 := by positivity
  have hf0 : f₁ 0 = 0 := by simp [f₁]
  have hbound (θ : ℝ) (hθ : θ ≠ 0) : ‖f₁ θ‖ ≤ |θ|⁻¹ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hden θ)]
    have hsq : |θ| ^ 2 ≤ 1 + θ ^ 2 := by rw [sq_abs]; linarith
    calc |θ| / (1 + θ ^ 2) ≤ |θ| / |θ| ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsq
      _ = |θ|⁻¹ := by field_simp [abs_pos.mpr hθ |>.ne']
  refine ⟨continuous_id.div (continuous_const.add (continuous_id.pow 2)) fun θ ↦ (hden θ).ne',
    fun θ hθ ↦ by rw [hf0]; exact div_ne_zero hθ (hden θ).ne', ?_, ?_⟩
  · rw [hf0]
    exact squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ hbound _ h.ne')
      (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop)
  · rw [hf0]
    exact squeeze_zero_norm' ((eventually_lt_atBot (0 : ℝ)).mono fun _ h ↦ hbound _ h.ne)
      (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop)

/-- **Counterexample 2 to the auxiliary limit claim at L1328–1333**:
`f₂(θ) = (2 + sin θ) * θ² / (1 + θ²)` is continuous and identifiable at `θ₀ = 0`, yet neither
`lim_{θ → +∞} f₂(θ)` nor `lim_{θ → -∞} f₂(θ)` exists. -/
theorem erratum_prop2_limit_does_not_exist :
    let f₂ : ℝ → ℝ := fun θ ↦ (2 + Real.sin θ) * (θ ^ 2 / (1 + θ ^ 2))
    Continuous f₂ ∧ (∀ θ : ℝ, θ ≠ 0 → f₂ θ ≠ f₂ 0) ∧
      (¬ ∃ L : ℝ, Tendsto f₂ atTop (𝓝 L)) ∧ (¬ ∃ L : ℝ, Tendsto f₂ atBot (𝓝 L)) := by
  intro f₂
  have hden (θ : ℝ) : 0 < 1 + θ ^ 2 := by positivity
  have hf0 : f₂ 0 = 0 := by simp [f₂]
  have hrat_one {u : ℕ → ℝ} (hu : Tendsto (fun k ↦ |u k|) atTop atTop) :
      Tendsto (fun k ↦ (u k) ^ 2 / (1 + (u k) ^ 2)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun k ↦ (u k) ^ 2) atTop atTop := by
      simpa only [Function.comp_def, sq_abs] using (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (((u k) ^ 2)⁻¹ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
      tendsto_const_nhds.div
        ((tendsto_inv_atTop_zero.comp hsq).add tendsto_const_nhds) (by norm_num)
    simp only [zero_add, div_one] at h1
    refine h1.congr' ((hu.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
    have hu_ne : u k ≠ 0 := abs_pos.mp hk
    field_simp [hu_ne]
  set a : ℕ → ℝ := fun k ↦ Real.pi / 2 + k * (2 * Real.pi)
  set b : ℕ → ℝ := fun k ↦ -(Real.pi / 2) + k * (2 * Real.pi)
  have ha_top : Tendsto a atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hb_top : Tendsto b atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))
  have hsin_a (k : ℕ) : Real.sin (a k) = 1 := by
    dsimp [a]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_b (k : ℕ) : Real.sin (b k) = -1 := by
    dsimp [b]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hfa : Tendsto (fun k ↦ f₂ (a k)) atTop (𝓝 3) := by
    have heq : (fun k ↦ f₂ (a k)) = fun k ↦ 3 * ((a k) ^ 2 / (1 + (a k) ^ 2)) := by
      ext k; simp only [f₂, hsin_a]; norm_num
    rw [heq]; simpa using (hrat_one (tendsto_abs_atTop_atTop.comp ha_top)).const_mul 3
  have hfb : Tendsto (fun k ↦ f₂ (b k)) atTop (𝓝 1) := by
    have heq : (fun k ↦ f₂ (b k)) = fun k ↦ 1 * ((b k) ^ 2 / (1 + (b k) ^ 2)) := by
      ext k; simp only [f₂, hsin_b]; norm_num
    rw [heq]; simpa using (hrat_one (tendsto_abs_atTop_atTop.comp hb_top)).const_mul 1
  have hfna : Tendsto (fun k ↦ f₂ (-a k)) atTop (𝓝 1) := by
    have heq : (fun k ↦ f₂ (-a k)) = fun k ↦ 1 * ((a k) ^ 2 / (1 + (a k) ^ 2)) := by
      ext k; simp only [f₂, Real.sin_neg, hsin_a, neg_sq]; norm_num
    rw [heq]; simpa using (hrat_one (tendsto_abs_atTop_atTop.comp ha_top)).const_mul 1
  have hfnb : Tendsto (fun k ↦ f₂ (-b k)) atTop (𝓝 3) := by
    have heq : (fun k ↦ f₂ (-b k)) = fun k ↦ 3 * ((b k) ^ 2 / (1 + (b k) ^ 2)) := by
      ext k; simp only [f₂, Real.sin_neg, hsin_b, neg_sq]; norm_num
    rw [heq]; simpa using (hrat_one (tendsto_abs_atTop_atTop.comp hb_top)).const_mul 3
  refine ⟨(continuous_const.add Real.continuous_sin).mul ((continuous_id.pow 2).div
      (continuous_const.add (continuous_id.pow 2)) fun θ ↦ (hden θ).ne'),
    fun θ hθ ↦ by rw [hf0]; exact (mul_pos (by linarith [Real.neg_one_le_sin θ])
      (div_pos (sq_pos_of_ne_zero hθ) (hden θ))).ne', ?_, ?_⟩
  · rintro ⟨L, hL⟩
    linarith [tendsto_nhds_unique (hL.comp ha_top) hfa, tendsto_nhds_unique (hL.comp hb_top) hfb]
  · rintro ⟨L, hL⟩
    linarith [tendsto_nhds_unique (hL.comp (tendsto_neg_atTop_atBot.comp ha_top)) hfna,
      tendsto_nhds_unique (hL.comp (tendsto_neg_atTop_atBot.comp hb_top)) hfnb]

end SingleParamConsistency

/-! ### 4. Simulation Models and Intended-Domain Non-Vacuity Witnesses -/

section SimulationAndNonVacuity

/-- The exponential transform `θ ↦ exp θ` is continuous and globally injective. -/
theorem simExp_continuous_and_injective :
    Continuous Real.exp ∧ Function.Injective Real.exp :=
  ⟨Real.continuous_exp, Real.exp_injective⟩

/-- The cubic transform `θ ↦ θ ^ 3` is continuous and globally injective. -/
theorem simCube_continuous_and_injective :
    Continuous (fun θ : ℝ ↦ θ ^ 3) ∧ Function.Injective (fun θ : ℝ ↦ θ ^ 3) :=
  ⟨continuous_pow 3, (Odd.strictMono_pow (by decide : Odd 3)).injective⟩

/-- The combined nonlinear transform `θ ↦ exp (2 * θ) + θ ^ 3` is continuous and globally
injective. -/
theorem simExpCube_continuous_and_injective :
    Continuous (fun θ : ℝ ↦ Real.exp (2 * θ) + θ ^ 3) ∧
      Function.Injective (fun θ : ℝ ↦ Real.exp (2 * θ) + θ ^ 3) :=
  ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).add (continuous_pow 3),
    ((Real.exp_strictMono.comp (strictMono_mul_left_of_pos two_pos)).add
      (Odd.strictMono_pow (by decide : Odd 3))).injective⟩

private lemma isProb_infinitePi_of (ν : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (Measure.infinitePi ν) :=
  inferInstance

private lemma iIndepFun_eval_infinitePi_of (ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi ν) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma hasLaw_eval_infinitePi_of (ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (ν i) (Measure.infinitePi ν) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval ν i⟩

/-- **Non-vacuity witness for single-parameter MAP consistency**: for any continuous identifiable
transform `f` at `θ₀` and `s, s_θ > 0`, the i.i.d. product Gaussian probability space
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (f θ₀) ⟨s², _⟩)` admits a global MAP maximizer
`μ` satisfying every hypothesis of `prop2_singleParam_map_consistent` and converging in probability
to `θ₀`. -/
theorem singleParam_prop2_witness_of_continuous_identifiable
    {f : ℝ → ℝ} (hf_cont : Continuous f) {θ₀ s m_θ s_θ : ℝ}
    (hf_id : ∀ θ : ℝ, θ ≠ θ₀ → f θ ≠ f θ₀) (hs : 0 < s) (hs_θ : 0 < s_θ) :
    let P : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩)
    ∃ μ : ℕ → (ℕ → ℝ) → ℝ,
      (∀ n : ℕ, 1 ≤ n → ∀ ω : ℕ → ℝ, ∀ θ : ℝ,
        singleParamLogJoint f s m_θ s_θ n ω θ ≤ singleParamLogJoint f s m_θ s_θ n ω (μ n ω)) ∧
      IsLittleOP P (fun n ω ↦ μ n ω - θ₀) := by
  intro P
  let ν : ℕ → Measure ℝ := fun _ ↦ gaussianReal (f θ₀) ⟨s ^ 2, sq_nonneg s⟩
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
  choose μ hμ_max using fun n (ω : ℕ → ℝ) ↦
    exists_maximizer_singleParamLogJoint hf_cont m_θ n ω hs_θ.ne'
  exact ⟨μ, fun n _ ω θ ↦ hμ_max n ω θ,
    @prop2_singleParam_logJoint_map_consistent (ℕ → ℝ) _ P (@isProb_infinitePi_of ν hν)
      f θ₀ s m_θ s_θ (fun i ω ↦ ω i) μ hf_cont hf_id hs hs_θ
      (@iIndepFun_eval_infinitePi_of ν hν) (@hasLaw_eval_infinitePi_of ν hν)
      fun n _ ω θ ↦ hμ_max n ω θ⟩

/-- **Simulation-model instantiation**: all three simulation models (`exp θ`, `θ³`,
`exp (2θ) + θ³`) at the paper's simulation parameters (`θ₀ = 1, m_θ = 10, s_θ = 10, s = 1`) admit
consistent global MAP estimators on the canonical i.i.d. Gaussian product space. -/
theorem singleParam_simulation_models_consistent :
    (let P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (Real.exp 1) ⟨1 ^ 2, sq_nonneg 1⟩)
      ∃ μ : ℕ → (ℕ → ℝ) → ℝ,
        (∀ n ≥ 1, ∀ ω θ, singleParamLogJoint Real.exp 1 10 10 n ω θ ≤
          singleParamLogJoint Real.exp 1 10 10 n ω (μ n ω)) ∧
        IsLittleOP P (fun n ω ↦ μ n ω - 1)) ∧
    (let f : ℝ → ℝ := fun θ ↦ θ ^ 3
      let P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (f 1) ⟨1 ^ 2, sq_nonneg 1⟩)
      ∃ μ : ℕ → (ℕ → ℝ) → ℝ,
        (∀ n ≥ 1, ∀ ω θ, singleParamLogJoint f 1 10 10 n ω θ ≤
          singleParamLogJoint f 1 10 10 n ω (μ n ω)) ∧
        IsLittleOP P (fun n ω ↦ μ n ω - 1)) ∧
    (let f : ℝ → ℝ := fun θ ↦ Real.exp (2 * θ) + θ ^ 3
      let P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (f 1) ⟨1 ^ 2, sq_nonneg 1⟩)
      ∃ μ : ℕ → (ℕ → ℝ) → ℝ,
        (∀ n ≥ 1, ∀ ω θ, singleParamLogJoint f 1 10 10 n ω θ ≤
          singleParamLogJoint f 1 10 10 n ω (μ n ω)) ∧
        IsLittleOP P (fun n ω ↦ μ n ω - 1)) :=
  ⟨singleParam_prop2_witness_of_continuous_identifiable simExp_continuous_and_injective.1
      (fun _ hne ↦ simExp_continuous_and_injective.2.ne hne) one_pos (by norm_num),
    singleParam_prop2_witness_of_continuous_identifiable simCube_continuous_and_injective.1
      (fun _ hne ↦ simCube_continuous_and_injective.2.ne hne) one_pos (by norm_num),
    singleParam_prop2_witness_of_continuous_identifiable simExpCube_continuous_and_injective.1
      (fun _ hne ↦ simExpCube_continuous_and_injective.2.ne hne) one_pos (by norm_num)⟩

private lemma prop1_gaussian_location_of (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P]
    (hy_indep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) P)
    (hy_law : ∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (gaussianReal 1 ⟨1 ^ 2, sq_nonneg 1⟩) P) :
    let Θ := Set.Icc (-2 : ℝ) 2
    let θ₀ : Θ := ⟨1, by constructor <;> norm_num⟩
    let M_n : ℕ → (ℕ → ℝ) → Θ → ℝ := fun n ω θ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio id 1 1 θ.1 (ω i)
    let logPrior : Θ → ℝ := fun θ ↦ -(θ.1) ^ 2 / 2
    ∃ θ_mle μ : ℕ → (ℕ → ℝ) → Θ,
      (∀ n ≥ 1, ∀ ω θ, M_n n ω θ ≤ M_n n ω (θ_mle n ω)) ∧
      (∀ n ≥ 1, ∀ ω θ, M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤
        M_n n ω (μ n ω) + (n : ℝ)⁻¹ * logPrior (μ n ω)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ dist (μ n ω) θ₀}) atTop (𝓝 0)) ∧
      IsLittleOP P (fun n ω ↦ M_n n ω (θ_mle n ω) - M_n n ω (μ n ω)) := by
  intro Θ θ₀ M_n logPrior
  let M : Θ → ℝ := fun θ ↦ -(θ.1 - 1) ^ 2 / 2
  have hΘ_univ : IsCompact (Set.univ : Set Θ) :=
    (isCompact_iff_compactSpace.mp isCompact_Icc).isCompact_univ
  have hΘ_ne : (Set.univ : Set Θ).Nonempty := ⟨θ₀, Set.mem_univ θ₀⟩
  have hMn_eq (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℝ) (θ : Θ) :
      M_n n ω θ = (((∑ i ∈ Finset.range n, ω i) / (n : ℝ)) - 1) * (θ.1 - 1) -
        (θ.1 - 1) ^ 2 / 2 := by
    change (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio id 1 1 θ.1 (ω i) = _
    rw [avg_singleParamLogLikRatio_eq id one_ne_zero 1 θ.1 (Nat.one_le_iff_ne_zero.mp hn) ω]
    simp only [id_eq]; ring
  have hMn_cont (n : ℕ) (ω : ℕ → ℝ) : Continuous (M_n n ω) := by
    by_cases hn : 1 ≤ n
    · rw [show M_n n ω = fun θ : Θ ↦
          (((∑ i ∈ Finset.range n, ω i) / (n : ℝ)) - 1) * (θ.1 - 1) - (θ.1 - 1) ^ 2 / 2 by
        ext θ; exact hMn_eq n hn ω θ]
      exact (continuous_const.mul (continuous_subtype_val.sub continuous_const)).sub
        (((continuous_subtype_val.sub continuous_const).pow 2).div_const 2)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by omega)
      subst hn0; rw [show M_n 0 ω = fun _ ↦ 0 by ext θ; simp [M_n]]; exact continuous_const
  have hprior_cont : Continuous logPrior := ((continuous_subtype_val.pow 2).neg).div_const 2
  have hex_mle (n : ℕ) (ω : ℕ → ℝ) : ∃ θ_hat : Θ, ∀ θ : Θ, M_n n ω θ ≤ M_n n ω θ_hat := by
    obtain ⟨θ_hat, -, hmax⟩ := hΘ_univ.exists_isMaxOn hΘ_ne (hMn_cont n ω).continuousOn
    exact ⟨θ_hat, fun θ ↦ hmax (Set.mem_univ θ)⟩
  have hex_map (n : ℕ) (ω : ℕ → ℝ) : ∃ θ_hat : Θ, ∀ θ : Θ,
      M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤ M_n n ω θ_hat + (n : ℝ)⁻¹ * logPrior θ_hat := by
    obtain ⟨θ_hat, -, hmax⟩ := hΘ_univ.exists_isMaxOn hΘ_ne
      ((hMn_cont n ω).add (continuous_const.mul hprior_cont)).continuousOn
    exact ⟨θ_hat, fun θ ↦ hmax (Set.mem_univ θ)⟩
  choose θ_mle hmle_max using hex_mle
  choose μ hμ_max using hex_map
  have hsep : IsWellSeparatedMaximizer M θ₀ := by
    rw [isWellSeparatedMaximizer_iff]
    intro ε hε
    refine ⟨ε ^ 2 / 2, by positivity, fun θ hθ ↦ ?_⟩
    have hdist : ε ≤ |θ.1 - 1| := by simpa [Subtype.dist_eq, Real.dist_eq, θ₀] using hθ
    have hsq : ε ^ 2 ≤ (θ.1 - 1) ^ 2 := by
      rw [← sq_abs (θ.1 - 1)]; exact pow_le_pow_left₀ hε.le hdist 2
    simp only [M, θ₀, sub_self, sq, zero_mul, neg_zero, zero_div, zero_sub]
    linarith
  have hunif : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P.real {ω | ∃ θ : Θ, δ ≤ |M_n n ω θ - M θ|}) atTop (𝓝 0) := by
    intro δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_const_div_nat_mul ((1 : ℝ) ^ 2) ((δ / 3) ^ 2))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsub : {ω | ∃ θ : Θ, δ ≤ |M_n n ω θ - M θ|} ⊆
        {ω | √((δ / 3) ^ 2) ≤ |(∑ i ∈ Finset.range n, ω i) / (n : ℝ) - 1|} := by
      rintro ω ⟨θ, hθ⟩
      have hdiff : M_n n ω θ - M θ =
          ((∑ i ∈ Finset.range n, ω i) / (n : ℝ) - 1) * (θ.1 - 1) := by
        rw [hMn_eq n hn1 ω θ]; dsimp [M]; ring
      rw [hdiff, abs_mul] at hθ
      have hθ_bd : |θ.1 - 1| ≤ 3 := abs_le.mpr ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩
      have hmul := mul_le_mul_of_nonneg_left hθ_bd
        (abs_nonneg ((∑ i ∈ Finset.range n, ω i) / (n : ℝ) - 1))
      change √((δ / 3) ^ 2) ≤ |(∑ i ∈ Finset.range n, ω i) / (n : ℝ) - 1|
      rw [Real.sqrt_sq (by positivity)]; linarith
    have hcb := chebyshev_sampleMean_gaussian_sq hy_indep hy_law hn1
      (by positivity : 0 < (δ / 3) ^ 2)
    exact (measureReal_mono hsub).trans hcb
  have hprior_bdd : ∃ C : ℝ, ∀ θ : Θ, logPrior θ ≤ C :=
    ⟨0, fun θ ↦ by dsimp [logPrior]; linarith [sq_nonneg θ.1]⟩
  exact ⟨θ_mle, μ, fun n _ ω θ ↦ hmle_max n ω θ, fun n _ ω θ ↦ hμ_max n ω θ,
    fun _ hε ↦ prop1_map_consistent hsep hunif hprior_bdd (fun n _ ω θ ↦ hμ_max n ω θ) hε,
    prop1_mle_gap_isLittleOP hsep hunif hprior_cont.continuousAt hprior_bdd
      (fun n _ ω θ ↦ hmle_max n ω θ) (fun n _ ω θ ↦ hμ_max n ω θ)⟩

/-- **Non-vacuity witness for general MAP consistency and MLE–MAP gap**: the compact Gaussian
location model on `Θ = Set.Icc (-2 : ℝ) 2` with `θ₀ = 1`, i.i.d. observations `N(1, 1)`, and
quadratic log-prior `-θ² / 2` satisfies every hypothesis of `prop1_map_consistent` and
`prop1_mle_gap_isLittleOP`, yielding both MAP consistency and an `o_P(1)` MLE–MAP criterion gap. -/
theorem prop1_gaussian_location_witness :
    let Θ := Set.Icc (-2 : ℝ) 2
    let θ₀ : Θ := ⟨1, by constructor <;> norm_num⟩
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 1 ⟨1 ^ 2, sq_nonneg 1⟩)
    let M_n : ℕ → (ℕ → ℝ) → Θ → ℝ := fun n ω θ ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, singleParamLogLikRatio id 1 1 θ.1 (ω i)
    let logPrior : Θ → ℝ := fun θ ↦ -(θ.1) ^ 2 / 2
    ∃ θ_mle μ : ℕ → (ℕ → ℝ) → Θ,
      (∀ n ≥ 1, ∀ ω θ, M_n n ω θ ≤ M_n n ω (θ_mle n ω)) ∧
      (∀ n ≥ 1, ∀ ω θ, M_n n ω θ + (n : ℝ)⁻¹ * logPrior θ ≤
        M_n n ω (μ n ω) + (n : ℝ)⁻¹ * logPrior (μ n ω)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ dist (μ n ω) θ₀}) atTop (𝓝 0)) ∧
      IsLittleOP P (fun n ω ↦ M_n n ω (θ_mle n ω) - M_n n ω (μ n ω)) := by
  let ν : ℕ → Measure ℝ := fun _ ↦ gaussianReal 1 ⟨1 ^ 2, sq_nonneg 1⟩
  have hν : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ instIsProbabilityMeasureGaussianReal _ _
  exact @prop1_gaussian_location_of (Measure.infinitePi ν) (@isProb_infinitePi_of ν hν)
    (@iIndepFun_eval_infinitePi_of ν hν) (@hasLaw_eval_infinitePi_of ν hν)

end SimulationAndNonVacuity

end Papers.arxiv_2507_17697
