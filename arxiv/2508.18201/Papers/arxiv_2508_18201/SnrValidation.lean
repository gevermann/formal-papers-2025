module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braghadeesh Lakshminarayanan, Cristian R.
   Rojas, "On Asymptotic Analysis of the Two-Stage Approach: Towards Data-Driven Parameter
   Estimation", arXiv:2508.18201 (v1), https://arxiv.org/abs/2508.18201. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian Signal-to-Noise Ratio Validation, Score Fisher Information, and Cramér–Rao Bounds

This module formalizes Section 4 (`Numerical Validation of Asymptotic Results`) of Braghadeesh
Lakshminarayanan and Cristian R. Rojas, *"On Asymptotic Analysis of the Two-Stage Approach:
Towards Data-Driven Parameter Estimation"* (`arXiv:2508.18201v1`), under standard Lean axioms:

1. **Gaussian SNR Model and Log-Likelihood Score Derivatives**: `snrObservation`, `snrParameter`,
   `snrVariance`, `monteCarloMse`, `snrLogLikelihoodSigmaSq`, `snrScoreSigmaSq`,
   `hasDerivAt_snrLogLikelihoodSigmaSq`, `hasDerivAt_snrVariance`, `snrLogLikelihoodTheta`,
   `snrScoreTheta`, and `hasDerivAt_snrLogLikelihoodTheta`.
2. **Fourth Gaussian Central Moment and Probabilistic Score Fisher Information Expectations**:
   `integral_sub_mean_pow_four_gaussianReal`, `variance_sq_sub_mean_gaussianReal`,
   `integral_snrScoreSigmaSq_eq_zero`, `integral_sq_snrScoreSigmaSq_eq`, `snrSampleVariance`,
   `variance_snrSampleVariance_eq`, `variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo`,
   `integral_snrScoreTheta_eq_zero`, and `integral_sq_snrScoreTheta_eq`.
3. **Reparameterization Chain-Rule and Cramér–Rao Bound Comparison**: `trueGaussianVarFisherInfo`,
   `paperGaussianVarFisherInfo`, `chainRuleFisherInfo`, `trueSnrFisherInfo`, `trueSnrCrb`,
   `paperSnrFisherInfo`, `paperSnrCrbReciprocal`, `paperSnrCrbLinear`,
   `paperSnrCrbReciprocal_eq_paperSnrCrbLinear_iff`, `snr_crb_discrepancy_at_paper_benchmark`, and
   `snr_fisher_expectations_at_paper_benchmark`.

## Main declarations

- `Papers.«arxiv-2508.18201».snrObservation`, `Papers.«arxiv-2508.18201».snrParameter`,
  `Papers.«arxiv-2508.18201».snrVariance`, `Papers.«arxiv-2508.18201».monteCarloMse`
- `Papers.«arxiv-2508.18201».snrLogLikelihoodSigmaSq`,
  `Papers.«arxiv-2508.18201».hasDerivAt_snrLogLikelihoodSigmaSq`,
  `Papers.«arxiv-2508.18201».hasDerivAt_snrVariance`,
  `Papers.«arxiv-2508.18201».hasDerivAt_snrLogLikelihoodTheta`
- `Papers.«arxiv-2508.18201».integral_sub_mean_pow_four_gaussianReal`,
  `Papers.«arxiv-2508.18201».integral_sq_snrScoreSigmaSq_eq`,
  `Papers.«arxiv-2508.18201».snrSampleVariance`,
  `Papers.«arxiv-2508.18201».variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo`,
  `Papers.«arxiv-2508.18201».integral_sq_snrScoreTheta_eq`
- `Papers.«arxiv-2508.18201».trueSnrFisherInfo`, `Papers.«arxiv-2508.18201».trueSnrCrb`,
  `Papers.«arxiv-2508.18201».paperSnrFisherInfo`,
  `Papers.«arxiv-2508.18201».paperSnrCrbReciprocal`, `Papers.«arxiv-2508.18201».paperSnrCrbLinear`,
  `Papers.«arxiv-2508.18201».snr_crb_discrepancy_at_paper_benchmark`,
  `Papers.«arxiv-2508.18201».snr_fisher_expectations_at_paper_benchmark`

## Source correspondence

- Section 4 (`\label{sec: numerical validation}`, `\label{eq: snr_model}`,
  `\label{eq: snr_fisher_theta}`, `main_rough.tex` lines 1254–1317).

## Formalization notes

See `README.md#formalization-notes` (Item 3) for the Gaussian variance Fisher information
coefficient ($1/2$ vs. $1/4$ on line 1280), the inverse-square chain-rule exponent in Eq. (31)
(line 1286), and the displayed Cramér–Rao bound equality on line 1289
(`snr_fisher_expectations_at_paper_benchmark`, `snr_crb_discrepancy_at_paper_benchmark`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2508_18201

/-! ### 2. Numerical Validation: Signal-to-Noise Ratio (SNR) Model, Fisher Info, and CRB -/

section SnrModelAndMonteCarloMse

/-- Additive Gaussian observation model $y_t = \mu + e_t$ with known mean $\mu$ and noise $e_t$. -/
def snrObservation (μ e : ℝ) : ℝ := μ + e

lemma snrObservation_def (μ e : ℝ) : snrObservation μ e = μ + e := rfl

@[simp, grind =]
lemma snrObservation_apply (μ e : ℝ) : snrObservation μ e = μ + e := rfl

/-- Subtracting the known mean $\mu$ from `snrObservation μ e` recovers the noise $e$. -/
@[grind =]
lemma snrObservation_sub_mean (μ e : ℝ) : snrObservation μ e - μ = e := add_sub_cancel_left μ e

/-- Signal-to-noise ratio (SNR) parameter $\theta = \mu^2 / \sigma^2$. -/
noncomputable def snrParameter (μ σSq : ℝ) : ℝ := μ ^ 2 / σSq

lemma snrParameter_def (μ σSq : ℝ) : snrParameter μ σSq = μ ^ 2 / σSq := rfl

@[simp, grind =]
lemma snrParameter_apply (μ σSq : ℝ) : snrParameter μ σSq = μ ^ 2 / σSq := rfl

/-- Inverse variance parameterization $\sigma^2(\theta) = \mu^2 / \theta$. -/
noncomputable def snrVariance (μ θ : ℝ) : ℝ := μ ^ 2 / θ

lemma snrVariance_def (μ θ : ℝ) : snrVariance μ θ = μ ^ 2 / θ := rfl

@[simp, grind =]
lemma snrVariance_apply (μ θ : ℝ) : snrVariance μ θ = μ ^ 2 / θ := rfl

/-- Positivity of `snrParameter μ σSq` for $\mu \ne 0$ and $\sigma^2 > 0$. -/
lemma snrParameter_pos {μ σSq : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σSq) : 0 < snrParameter μ σSq :=
  div_pos (sq_pos_of_ne_zero hμ) hσ

/-- Positivity of `snrVariance μ θ` for $\mu \ne 0$ and $\theta > 0$. -/
lemma snrVariance_pos {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : 0 < θ) : 0 < snrVariance μ θ :=
  div_pos (sq_pos_of_ne_zero hμ) hθ

/-- For $\mu \ne 0$ and $\theta \ne 0$, `snrParameter μ (snrVariance μ θ) = θ`. -/
theorem snrParameter_snrVariance {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : θ ≠ 0) :
    snrParameter μ (snrVariance μ θ) = θ := by
  rw [snrParameter_def, snrVariance_def]; field_simp [hμ, hθ]

/-- For $\mu \ne 0$ and $\sigma^2 \ne 0$, `snrVariance μ (snrParameter μ σSq) = σSq`. -/
theorem snrVariance_snrParameter {μ σSq : ℝ} (hμ : μ ≠ 0) (hσ : σSq ≠ 0) :
    snrVariance μ (snrParameter μ σSq) = σSq := by
  rw [snrVariance_def, snrParameter_def]; field_simp [hμ, hσ]

/-- At the benchmark parameters $\mu = 5$ and $\theta_0 = 5$, $\sigma_0^2 = 5$. -/
@[grind =]
theorem snrVariance_five_five : snrVariance 5 5 = 5 := by norm_num [snrVariance_def]

/-- At $\mu = 5$ and $\sigma_0^2 = 5$, the signal-to-noise ratio is $\theta_0 = 5$. -/
@[grind =]
theorem snrParameter_five_five : snrParameter 5 5 = 5 := by norm_num [snrParameter_def]

/-- Empirical Monte-Carlo mean squared error
$\mathrm{MSE} = \frac{1}{R} \sum_{r \in \mathrm{Fin}\ R} (\hat{\theta}^{(r)} - \theta_0)^2$. -/
noncomputable def monteCarloMse {R : ℕ} (θ₀ : ℝ) (θ_hat : Fin R → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r : Fin R, (θ_hat r - θ₀) ^ 2

lemma monteCarloMse_def {R : ℕ} (θ₀ : ℝ) (θ_hat : Fin R → ℝ) :
    monteCarloMse θ₀ θ_hat = (R : ℝ)⁻¹ * ∑ r : Fin R, (θ_hat r - θ₀) ^ 2 := rfl

@[simp, grind =]
lemma monteCarloMse_apply {R : ℕ} (θ₀ : ℝ) (θ_hat : Fin R → ℝ) :
    monteCarloMse θ₀ θ_hat = (R : ℝ)⁻¹ * ∑ r : Fin R, (θ_hat r - θ₀) ^ 2 := rfl

/-- Nonnegativity of the empirical Monte-Carlo MSE. -/
lemma monteCarloMse_nonneg {R : ℕ} (θ₀ : ℝ) (θ_hat : Fin R → ℝ) : 0 ≤ monteCarloMse θ₀ θ_hat :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg R))
    (Finset.sum_nonneg fun r _ ↦ sq_nonneg (θ_hat r - θ₀))

/-- For $R > 0$ Monte-Carlo runs, `monteCarloMse θ₀ θ_hat = 0` holds if and only if every run
achieves exact recovery $\hat{\theta}^{(r)} = \theta_0$. -/
theorem monteCarloMse_eq_zero_iff {R : ℕ} (hR : 0 < R) (θ₀ : ℝ) (θ_hat : Fin R → ℝ) :
    monteCarloMse θ₀ θ_hat = 0 ↔ ∀ r : Fin R, θ_hat r = θ₀ := by
  have hR_ne : (R : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hR.ne')
  rw [monteCarloMse_def, mul_eq_zero, or_iff_right hR_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg (θ_hat r - θ₀))]
  refine ⟨fun h r ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h r (Finset.mem_univ r))),
    fun h r _ ↦ by rw [h r, sub_self, sq_eq_zero_iff]⟩

end SnrModelAndMonteCarloMse

section SnrLogLikelihoodAndScore

/-- The $N$-sample Gaussian log-likelihood as a function of the noise variance $\sigma^2$:
$\ell_N(\sigma^2; \boldsymbol{y}) = -\frac{N}{2} \log(2\pi \sigma^2) -
\frac{1}{2\sigma^2} \sum_{t \in \mathrm{Fin}\ N} (y_t - \mu)^2$. -/
noncomputable def snrLogLikelihoodSigmaSq {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (σSq : ℝ) : ℝ :=
  -(N : ℝ) / 2 * Real.log (2 * Real.pi * σSq) - (2 * σSq)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2

lemma snrLogLikelihoodSigmaSq_def {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (σSq : ℝ) :
    snrLogLikelihoodSigmaSq μ y σSq =
      -(N : ℝ) / 2 * Real.log (2 * Real.pi * σSq) -
        (2 * σSq)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2 := rfl

/-- The Gaussian score function with respect to $\sigma^2$:
$\frac{\partial \ell_N}{\partial \sigma^2} = -\frac{N}{2\sigma^2} +
\frac{1}{2(\sigma^2)^2} \sum_{t \in \mathrm{Fin}\ N} (y_t - \mu)^2$. -/
noncomputable def snrScoreSigmaSq {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (σSq : ℝ) : ℝ :=
  -(N : ℝ) / (2 * σSq) + (2 * σSq ^ 2)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2

lemma snrScoreSigmaSq_def {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (σSq : ℝ) :
    snrScoreSigmaSq μ y σSq =
      -(N : ℝ) / (2 * σSq) + (2 * σSq ^ 2)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2 := rfl

/-- For $\sigma^2 \ne 0$, the Gaussian variance score `snrScoreSigmaSq` factors as
$\frac{1}{2(\sigma^2)^2} \sum_{t \in \mathrm{Fin}\ N} ((y_t - \mu)^2 - \sigma^2)$. -/
theorem snrScoreSigmaSq_eq_centered_sum {N : ℕ} (μ : ℝ) (y : Fin N → ℝ)
    {σSq : ℝ} (hσ : σSq ≠ 0) :
    snrScoreSigmaSq μ y σSq = (2 * σSq ^ 2)⁻¹ * ∑ t : Fin N, ((y t - μ) ^ 2 - σSq) := by
  rw [snrScoreSigmaSq_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hσ]
  ring

/-- Exact score derivative of the $N$-sample Gaussian log-likelihood `snrLogLikelihoodSigmaSq`
with respect to $\sigma^2 > 0$. -/
theorem hasDerivAt_snrLogLikelihoodSigmaSq {N : ℕ} (μ : ℝ) (y : Fin N → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) :
    HasDerivAt (snrLogLikelihoodSigmaSq μ y) (snrScoreSigmaSq μ y σSq) σSq := by
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h2pi_σ : 2 * Real.pi * σSq ≠ 0 := mul_ne_zero hpi_ne hσ.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) σSq := by
    simpa using (hasDerivAt_id σSq).const_mul (2 * Real.pi)
  have hterm1 : HasDerivAt (fun s : ℝ ↦ -(N : ℝ) / 2 * Real.log (2 * Real.pi * s))
      (-(N : ℝ) / 2 * (2 * Real.pi / (2 * Real.pi * σSq))) σSq :=
    (hlin.log h2pi_σ).const_mul (-(N : ℝ) / 2)
  have hinv : HasDerivAt (fun s : ℝ ↦ (2 * s)⁻¹) (-2 / (2 * σSq) ^ 2) σSq := by
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 σSq := by
      simpa using (hasDerivAt_id σSq).const_mul (2 : ℝ)
    exact h2.inv (by positivity)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (2 * s)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2)
      ((-2 / (2 * σSq) ^ 2) * ∑ t : Fin N, (y t - μ) ^ 2) σSq :=
    hinv.mul_const (∑ t : Fin N, (y t - μ) ^ 2)
  refine (hterm1.sub hterm2).congr_deriv ?_
  rw [snrScoreSigmaSq_def]
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  field_simp [hpi_ne, hσ_ne]
  ring

/-- Derivative of the variance reparameterization $\sigma^2(\theta) = \mu^2 / \theta$ for
$\theta \ne 0$: $\frac{\partial \sigma^2(\theta)}{\partial \theta} = -\frac{\mu^2}{\theta^2}$. -/
theorem hasDerivAt_snrVariance (μ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (snrVariance μ) (-μ ^ 2 / θ ^ 2) θ := by
  have hinv : HasDerivAt (fun t : ℝ ↦ μ ^ 2 * t⁻¹) (μ ^ 2 * (-(θ ^ 2)⁻¹)) θ :=
    (hasDerivAt_inv hθ).const_mul (μ ^ 2)
  have hfun : (fun t : ℝ ↦ μ ^ 2 * t⁻¹) = snrVariance μ := by
    ext t; rw [snrVariance_def, div_eq_mul_inv]
  rw [hfun] at hinv
  exact hinv.congr_deriv (by ring)

/-- Reparameterized $N$-sample Gaussian log-likelihood
$\ell_N(\sigma^2(\theta); \boldsymbol{y})$ as a function of the signal-to-noise ratio $\theta$. -/
noncomputable def snrLogLikelihoodTheta {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (θ : ℝ) : ℝ :=
  snrLogLikelihoodSigmaSq μ y (snrVariance μ θ)

lemma snrLogLikelihoodTheta_def {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (θ : ℝ) :
    snrLogLikelihoodTheta μ y θ = snrLogLikelihoodSigmaSq μ y (snrVariance μ θ) := rfl

/-- Reparameterized Gaussian score function with respect to the SNR parameter $\theta$:
$\frac{\partial \ell_N(\sigma^2(\theta); \boldsymbol{y})}{\partial \theta} =
\frac{\partial \ell_N}{\partial \sigma^2}(\sigma^2(\theta); \boldsymbol{y}) \cdot
\left(-\frac{\mu^2}{\theta^2}\right)$. -/
noncomputable def snrScoreTheta {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (θ : ℝ) : ℝ :=
  snrScoreSigmaSq μ y (snrVariance μ θ) * (-μ ^ 2 / θ ^ 2)

lemma snrScoreTheta_def {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) (θ : ℝ) :
    snrScoreTheta μ y θ = snrScoreSigmaSq μ y (snrVariance μ θ) * (-μ ^ 2 / θ ^ 2) := rfl

/-- Chain-rule score derivative of the reparameterized Gaussian log-likelihood
`snrLogLikelihoodTheta` with respect to $\theta > 0$ for $\mu \ne 0$. -/
theorem hasDerivAt_snrLogLikelihoodTheta {N : ℕ} {μ : ℝ} (hμ : μ ≠ 0)
    (y : Fin N → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (snrLogLikelihoodTheta μ y) (snrScoreTheta μ y θ) θ :=
  (hasDerivAt_snrLogLikelihoodSigmaSq μ y (snrVariance_pos hμ hθ)).comp θ
    (hasDerivAt_snrVariance μ hθ.ne')

end SnrLogLikelihoodAndScore

section SnrFisherInformationAndCrb

/-- Exact Fisher information $I_{\mathrm{true}}(\sigma^2) = \frac{N}{2(\sigma^2)^2}$ for the noise
variance $\sigma^2$ of $N$ i.i.d. $\mathcal{N}(\mu, \sigma^2)$ observations. -/
noncomputable def trueGaussianVarFisherInfo (N : ℕ) (σSq : ℝ) : ℝ := (N : ℝ) / (2 * σSq ^ 2)

lemma trueGaussianVarFisherInfo_def (N : ℕ) (σSq : ℝ) :
    trueGaussianVarFisherInfo N σSq = (N : ℝ) / (2 * σSq ^ 2) := rfl

/-- Displayed Gaussian variance Fisher information expression
$I_{\mathrm{paper}}(\sigma^2) = \frac{N}{4(\sigma^2)^2}$ with denominator coefficient $4$. -/
noncomputable def paperGaussianVarFisherInfo (N : ℕ) (σSq : ℝ) : ℝ := (N : ℝ) / (4 * σSq ^ 2)

lemma paperGaussianVarFisherInfo_def (N : ℕ) (σSq : ℝ) :
    paperGaussianVarFisherInfo N σSq = (N : ℝ) / (4 * σSq ^ 2) := rfl

/-- Exact Fisher information reparameterization rule under a differentiable change of parameter
$\sigma^2 = \sigma^2(\theta)$:
$I(\theta) = I(\sigma^2(\theta)) \cdot \left(\frac{\partial \sigma^2}{\partial \theta}\right)^2$. -/
def chainRuleFisherInfo (I_sigmaSq dSigmaSq_dTheta : ℝ) : ℝ := I_sigmaSq * dSigmaSq_dTheta ^ 2

lemma chainRuleFisherInfo_def (I_sigmaSq dSigmaSq_dTheta : ℝ) :
    chainRuleFisherInfo I_sigmaSq dSigmaSq_dTheta = I_sigmaSq * dSigmaSq_dTheta ^ 2 := rfl

/-- Exact Fisher information $I_{\mathrm{true}}(\theta) = \frac{N}{2\theta^2}$ for the SNR
$\theta = \mu^2 / \sigma^2$ of $N$ i.i.d. $\mathcal{N}(\mu, \sigma^2)$ observations. -/
noncomputable def trueSnrFisherInfo (N : ℕ) (θ : ℝ) : ℝ := (N : ℝ) / (2 * θ ^ 2)

lemma trueSnrFisherInfo_def (N : ℕ) (θ : ℝ) :
    trueSnrFisherInfo N θ = (N : ℝ) / (2 * θ ^ 2) := rfl

/-- Exact Cramér–Rao lower bound $\mathrm{CRB}_{\mathrm{true}}(\theta) = \frac{2\theta^2}{N}$ for
unbiased estimation of the SNR $\theta = \mu^2 / \sigma^2$. -/
noncomputable def trueSnrCrb (N : ℕ) (θ : ℝ) : ℝ := 2 * θ ^ 2 / (N : ℝ)

lemma trueSnrCrb_def (N : ℕ) (θ : ℝ) : trueSnrCrb N θ = 2 * θ ^ 2 / (N : ℝ) := rfl

/-- Second central moment $\int (x - \mu)^2 \, d\mathcal{N}(\mu, v) = v$ of `gaussianReal μ v`. -/
lemma integral_sq_sub_mean_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    (∫ x, (x - μ) ^ 2 ∂gaussianReal μ v) = v := by
  have h := variance_id_gaussianReal (μ := μ) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [id_eq, integral_id_gaussianReal] using h

/-- Fourth central moment $\int (x - \mu)^4 \, d\mathcal{N}(\mu, v) = 3 v^2$ of a real Gaussian
distribution `gaussianReal μ v`. -/
theorem integral_sub_mean_pow_four_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    (∫ x, (x - μ) ^ 4 ∂gaussianReal μ v) = 3 * (v : ℝ) ^ 2 := by
  let e : ℝ → ℝ := fun t ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)
  let d₁ : ℝ → ℝ := fun t ↦ (v : ℝ) * t * e t
  let d₂ : ℝ → ℝ := fun t ↦ ((v : ℝ) + (v : ℝ) ^ 2 * t ^ 2) * e t
  let d₃ : ℝ → ℝ := fun t ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) * e t
  have hq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * t) t :=
    (((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2).congr_deriv (by ring)
  have hd₀ (t : ℝ) : HasDerivAt e (d₁ t) t := (hq t).exp.congr_deriv (by dsimp [e, d₁]; ring)
  have hd₁ (t : ℝ) : HasDerivAt d₁ (d₂ t) t :=
    (((hasDerivAt_id t).const_mul (v : ℝ)).mul (hd₀ t)).congr_deriv (by dsimp [d₁, d₂]; ring)
  have hd₂ (t : ℝ) : HasDerivAt d₂ (d₃ t) t :=
    ((((hasDerivAt_pow 2 t).const_mul ((v : ℝ) ^ 2)).const_add (v : ℝ)).mul (hd₀ t)).congr_deriv
      (by dsimp [d₁, d₃]; ring)
  have hd₃ : HasDerivAt d₃ (3 * (v : ℝ) ^ 2) 0 :=
    (((((hasDerivAt_id (0 : ℝ)).const_mul (3 * (v : ℝ) ^ 2)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul ((v : ℝ) ^ 3)))).mul (hd₀ 0)).congr_deriv
        (by simp [e, d₁])
  have hmgf : mgf (fun x ↦ x) (gaussianReal 0 v) = e := by
    rw [mgf_fun_id_gaussianReal]; ext t; simp [e]
  calc
    (∫ x, (x - μ) ^ 4 ∂gaussianReal μ v)
      = ∫ x, x ^ 4 ∂(gaussianReal μ v).map (fun x ↦ x - μ) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x, x ^ 4 ∂gaussianReal 0 v := by simp [gaussianReal_map_sub_const]
    _ = iteratedDeriv 4 (mgf (fun x ↦ x) (gaussianReal 0 v)) 0 := by
        symm; simpa using
          iteratedDeriv_mgf_zero (X := fun x ↦ x) (μ := gaussianReal 0 v) (by simp) 4
    _ = deriv d₃ 0 := by
        rw [hmgf, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
          show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
          show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
          funext fun t ↦ (hd₀ t).deriv, funext fun t ↦ (hd₁ t).deriv,
          funext fun t ↦ (hd₂ t).deriv]
    _ = 3 * (v : ℝ) ^ 2 := hd₃.deriv

/-- Square-integrability of $(x - \mu)^2$ under `gaussianReal μ v`. -/
lemma memLp_sq_sub_mean_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (fun x ↦ (x - μ) ^ 2) 2 (gaussianReal μ v) := by
  have h4 : MemLp (fun x : ℝ ↦ x - μ) 4 (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 4 (by norm_num)).sub (memLp_const μ)
  convert h4.norm_rpow_div 2 using 1
  · ext x; simp [Real.norm_eq_abs, sq_abs]
  · exact (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Variance $\mathrm{Var}[(X - \mu)^2] = 2 v^2$ under `gaussianReal μ v`. -/
theorem variance_sq_sub_mean_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Var[fun x ↦ (x - μ) ^ 2; gaussianReal μ v] = 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_sq_sub_mean_gaussianReal μ v)]
  have hpow : ((fun y : ℝ ↦ (y - μ) ^ 2) ^ 2) = fun y : ℝ ↦ (y - μ) ^ 4 := by
    ext y; simp only [Pi.pow_apply]; ring
  rw [hpow, integral_sub_mean_pow_four_gaussianReal, integral_sq_sub_mean_gaussianReal]; ring

private lemma integral_sq_sub_mean_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {v : ℝ≥0} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal μ v) P) :
    (∫ ω, (Z ω - μ) ^ 2 ∂P) = v :=
  (hZ.integral_comp (f := fun x : ℝ ↦ (x - μ) ^ 2) (by fun_prop)).trans
    (integral_sq_sub_mean_gaussianReal μ v)

private lemma variance_sq_sub_mean_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {v : ℝ≥0} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal μ v) P) :
    Var[fun ω ↦ (Z ω - μ) ^ 2; P] = 2 * (v : ℝ) ^ 2 := by
  rw [show (fun ω ↦ (Z ω - μ) ^ 2) = (fun x : ℝ ↦ (x - μ) ^ 2) ∘ Z from rfl,
    ← variance_map (by fun_prop) hZ.aemeasurable, hZ.map_eq, variance_sq_sub_mean_gaussianReal]

private lemma variance_sum_sq_sub_mean_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ} {v : ℝ≥0} {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    Var[fun ω ↦ ∑ t : Fin N, (Y t ω - μ) ^ 2; P] = (N : ℝ) * (2 * (v : ℝ) ^ 2) := by
  let Z : Fin N → Ω → ℝ := fun t ω ↦ (Y t ω - μ) ^ 2
  have hsum : (fun ω ↦ ∑ t : Fin N, (Y t ω - μ) ^ 2) = ∑ t ∈ Finset.univ, Z t := by ext ω; simp [Z]
  have hLp : ∀ t ∈ (Finset.univ : Finset (Fin N)), MemLp (Z t) 2 P := fun t _ ↦
    (hY t).memLp_fun_comp (memLp_sq_sub_mean_gaussianReal μ v)
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) fun i j ↦ Z i ⟂ᵢ[P] Z j :=
    fun _ _ _ _ hij ↦ (h_indep.indepFun hij).comp (φ := fun x : ℝ ↦ (x - μ) ^ 2)
      (ψ := fun x : ℝ ↦ (x - μ) ^ 2) (by fun_prop) (by fun_prop)
  rw [hsum, IndepFun.variance_sum hLp hpair,
    Finset.sum_congr rfl fun t _ ↦ variance_sq_sub_mean_of_hasLaw (hY t),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- For $N$ Gaussian observations $Y_t \sim \mathcal{N}(\mu, v)$ ($v \ne 0$) on a probability
space $(\Omega, P)$, the score function `snrScoreSigmaSq` has expectation zero:
$\mathbb{E}[\partial_{\sigma^2} \ell_N(v; \boldsymbol{Y})] = 0$. -/
theorem integral_snrScoreSigmaSq_eq_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {Y : Fin N → Ω → ℝ} (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    (∫ ω, snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ) ∂P) = 0 := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hrew : (fun ω ↦ snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ)) =
      fun ω ↦ (2 * (v : ℝ) ^ 2)⁻¹ * ∑ t : Fin N, ((Y t ω - μ) ^ 2 - (v : ℝ)) :=
    funext fun ω ↦ snrScoreSigmaSq_eq_centered_sum μ (fun t ↦ Y t ω) hv'
  have hint : ∀ t : Fin N, Integrable (fun ω ↦ (Y t ω - μ) ^ 2) P := fun t ↦
    ((hY t).memLp_fun_comp (memLp_sq_sub_mean_gaussianReal μ v)).integrable one_le_two
  rw [hrew, integral_const_mul,
    integral_finsetSum Finset.univ (f := fun t ω ↦ (Y t ω - μ) ^ 2 - (v : ℝ))
      fun t _ ↦ (hint t).sub (integrable_const (v : ℝ)),
    Finset.sum_eq_zero fun t _ ↦ by
      rw [integral_sub (hint t) (integrable_const (v : ℝ)),
        integral_sq_sub_mean_of_hasLaw (hY t), integral_const, probReal_univ, one_smul, sub_self],
    mul_zero]

/-- **Exact Gaussian Variance Fisher Information**: for $N$ mutually independent observations
$Y_t \sim \mathcal{N}(\mu, v)$ ($v \ne 0$) on $(\Omega, P)$, the score second moment equals
`trueGaussianVarFisherInfo N v = N / (2 * v ^ 2)`. -/
theorem integral_sq_snrScoreSigmaSq_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    (∫ ω, (snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ)) ^ 2 ∂P) =
      trueGaussianVarFisherInfo N (v : ℝ) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  let S : Ω → ℝ := fun ω ↦ snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ)
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ t : Fin N, (Y t ω - μ) ^ 2) P :=
    Finset.univ.aemeasurable_fun_sum fun t _ ↦ (((hY t).aemeasurable).sub_const μ).pow_const 2
  have hS_meas : AEMeasurable S P :=
    (hsum_meas.const_mul (2 * (v : ℝ) ^ 2)⁻¹).const_add (-(N : ℝ) / (2 * (v : ℝ)))
  change (∫ ω, S ω ^ 2 ∂P) = trueGaussianVarFisherInfo N (v : ℝ)
  rw [← variance_of_integral_eq_zero hS_meas (integral_snrScoreSigmaSq_eq_zero hv hY),
    show S = fun ω ↦ -(N : ℝ) / (2 * (v : ℝ)) +
      (2 * (v : ℝ) ^ 2)⁻¹ * ∑ t : Fin N, (Y t ω - μ) ^ 2 from rfl,
    variance_const_add (hsum_meas.const_mul _).aestronglyMeasurable, variance_const_mul,
    variance_sum_sq_sub_mean_eq h_indep hY, trueGaussianVarFisherInfo_def]
  field_simp [hv']

/-- For $N > 0$ and $v \ne 0$, the genuine Gaussian variance score second moment differs from
`paperGaussianVarFisherInfo N v = N / (4 * v ^ 2)`. -/
theorem integral_sq_snrScoreSigmaSq_ne_paperGaussianVarFisherInfo {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {Y : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Y P) (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    (∫ ω, (snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ)) ^ 2 ∂P) ≠
      paperGaussianVarFisherInfo N (v : ℝ) := by
  rw [integral_sq_snrScoreSigmaSq_eq hv h_indep hY, trueGaussianVarFisherInfo_def,
    paperGaussianVarFisherInfo_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv_pos : 0 < (v : ℝ) ^ 2 := sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr hv)
  exact ne_of_gt (div_lt_div_of_pos_left hN_pos (by positivity) (by linarith))

/-- Known-mean sample-variance estimator
$\hat{\sigma}_N^2(\boldsymbol{y}) = \frac{1}{N} \sum_{t \in \mathrm{Fin}\ N} (y_t - \mu)^2$. -/
noncomputable def snrSampleVariance {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2

lemma snrSampleVariance_def {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) :
    snrSampleVariance μ y = (N : ℝ)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2 := rfl

@[simp, grind =]
lemma snrSampleVariance_apply {N : ℕ} (μ : ℝ) (y : Fin N → ℝ) :
    snrSampleVariance μ y = (N : ℝ)⁻¹ * ∑ t : Fin N, (y t - μ) ^ 2 := rfl

/-- Unbiasedness of `snrSampleVariance μ` for $N > 0$ Gaussian observations
$Y_t \sim \mathcal{N}(\mu, v)$: $\mathbb{E}[\hat{\sigma}_N^2(\boldsymbol{Y})] = v$. -/
theorem integral_snrSampleVariance_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} {Y : Fin N → Ω → ℝ}
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    (∫ ω, snrSampleVariance μ (fun t : Fin N ↦ Y t ω) ∂P) = v := by
  let _ : IsProbabilityMeasure P := (hY ⟨0, hN⟩).isProbabilityMeasure
  have hint : ∀ t : Fin N, Integrable (fun ω ↦ (Y t ω - μ) ^ 2) P := fun t ↦
    ((hY t).memLp_fun_comp (memLp_sq_sub_mean_gaussianReal μ v)).integrable one_le_two
  simp only [snrSampleVariance_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun t _ ↦ hint t,
    Finset.sum_congr rfl fun t _ ↦ integral_sq_sub_mean_of_hasLaw (hY t),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Exact variance $\mathrm{Var}[\hat{\sigma}_N^2(\boldsymbol{Y})] = \frac{2 v^2}{N} =
I_{\mathrm{true}}(v)^{-1}$ of `snrSampleVariance μ` on $N > 0$ i.i.d. $\mathcal{N}(\mu, v)$
observations. -/
theorem variance_snrSampleVariance_eq {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} {Y : Fin N → Ω → ℝ}
    (h_indep : iIndepFun Y P) (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    Var[fun ω ↦ snrSampleVariance μ (fun t : Fin N ↦ Y t ω); P] = 2 * (v : ℝ) ^ 2 / (N : ℝ) ∧
    Var[fun ω ↦ snrSampleVariance μ (fun t : Fin N ↦ Y t ω); P] =
      (trueGaussianVarFisherInfo N (v : ℝ))⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvar : Var[fun ω ↦ snrSampleVariance μ (fun t : Fin N ↦ Y t ω); P] =
      2 * (v : ℝ) ^ 2 / (N : ℝ) := by
    simp only [snrSampleVariance_def]
    rw [variance_const_mul, variance_sum_sq_sub_mean_eq h_indep hY]; field_simp [hN_ne]
  exact ⟨hvar, by rw [hvar, trueGaussianVarFisherInfo_def, inv_div]⟩

/-- **Unbiased Estimator Refutation of `paperGaussianVarFisherInfo`**: for $N > 0$ and $v \ne 0$,
`snrSampleVariance μ` is unbiased for $v$ under i.i.d. $\mathcal{N}(\mu, v)$ observations and has
variance $\frac{2 v^2}{N}$, strictly below
`(paperGaussianVarFisherInfo N v)⁻¹ = 4 * v ^ 2 / N`. -/
theorem variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ v) P) :
    (∫ ω, snrSampleVariance μ (fun t : Fin N ↦ Y t ω) ∂P) = v ∧
    Var[fun ω ↦ snrSampleVariance μ (fun t : Fin N ↦ Y t ω); P] =
      (trueGaussianVarFisherInfo N (v : ℝ))⁻¹ ∧
    (paperGaussianVarFisherInfo N (v : ℝ))⁻¹ = 4 * (v : ℝ) ^ 2 / (N : ℝ) ∧
    Var[fun ω ↦ snrSampleVariance μ (fun t : Fin N ↦ Y t ω); P] <
      (paperGaussianVarFisherInfo N (v : ℝ))⁻¹ := by
  obtain ⟨hvar, hvar_inv⟩ := variance_snrSampleVariance_eq hN h_indep hY
  have hpaper_inv : (paperGaussianVarFisherInfo N (v : ℝ))⁻¹ = 4 * (v : ℝ) ^ 2 / (N : ℝ) := by
    rw [paperGaussianVarFisherInfo_def, inv_div]
  have hv_pos : 0 < (v : ℝ) ^ 2 := sq_pos_of_ne_zero (NNReal.coe_ne_zero.mpr hv)
  refine ⟨integral_snrSampleVariance_eq hN hY, hvar_inv, hpaper_inv, ?_⟩
  rw [hvar, hpaper_inv]
  exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hN)

/-- Applying `chainRuleFisherInfo` to `trueGaussianVarFisherInfo` with
$\frac{\partial \sigma^2}{\partial \theta} = -\frac{\mu^2}{\theta^2}$ yields
`trueSnrFisherInfo N θ = N / (2 * θ ^ 2)`, independent of $\mu \ne 0$. -/
theorem chainRule_trueGaussianVarFisherInfo (N : ℕ) {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : θ ≠ 0) :
    chainRuleFisherInfo (trueGaussianVarFisherInfo N (snrVariance μ θ)) (-μ ^ 2 / θ ^ 2) =
      trueSnrFisherInfo N θ := by
  rw [chainRuleFisherInfo_def, trueGaussianVarFisherInfo_def, snrVariance_def,
    trueSnrFisherInfo_def]
  field_simp [hμ, hθ]

/-- `trueSnrCrb N θ` is the reciprocal of `trueSnrFisherInfo N θ`. -/
@[simp, grind =]
theorem inv_trueSnrFisherInfo (N : ℕ) (θ : ℝ) :
    (trueSnrFisherInfo N θ)⁻¹ = trueSnrCrb N θ := by
  rw [trueSnrFisherInfo_def, trueSnrCrb_def, inv_div]

/-- Zero-mean property $\mathbb{E}[\partial_\theta \ell_N(\sigma^2(\theta); \boldsymbol{Y})] = 0$
of the reparameterized SNR score `snrScoreTheta` for $\mu \ne 0$ and $\theta > 0$. -/
theorem integral_snrScoreTheta_eq_zero {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ} (hμ : μ ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    {Y : Fin N → Ω → ℝ}
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ ⟨snrVariance μ θ, (snrVariance_pos hμ hθ).le⟩) P) :
    (∫ ω, snrScoreTheta μ (fun t : Fin N ↦ Y t ω) θ ∂P) = 0 := by
  let v : ℝ≥0 := ⟨snrVariance μ θ, (snrVariance_pos hμ hθ).le⟩
  have hv : v ≠ 0 := fun h ↦ (snrVariance_pos hμ hθ).ne' (congrArg Subtype.val h)
  simp only [snrScoreTheta_def]; rw [integral_mul_const]
  change (∫ ω, snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ) ∂P) * (-μ ^ 2 / θ ^ 2) = 0
  rw [integral_snrScoreSigmaSq_eq_zero hv hY, zero_mul]

/-- **Exact Reparameterized SNR Fisher Information**: for $\mu \ne 0$, $\theta > 0$, and $N$
mutually independent observations $Y_t \sim \mathcal{N}(\mu, \sigma^2(\theta))$ on $(\Omega, P)$,
the second moment of `snrScoreTheta` equals `trueSnrFisherInfo N θ = N / (2 * θ ^ 2)`. -/
theorem integral_sq_snrScoreTheta_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : ℝ} (hμ : μ ≠ 0) {θ : ℝ} (hθ : 0 < θ)
    {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ ⟨snrVariance μ θ, (snrVariance_pos hμ hθ).le⟩) P) :
    (∫ ω, (snrScoreTheta μ (fun t : Fin N ↦ Y t ω) θ) ^ 2 ∂P) = trueSnrFisherInfo N θ := by
  let v : ℝ≥0 := ⟨snrVariance μ θ, (snrVariance_pos hμ hθ).le⟩
  have hv : v ≠ 0 := fun h ↦ (snrVariance_pos hμ hθ).ne' (congrArg Subtype.val h)
  have hpow : (fun ω ↦ (snrScoreTheta μ (fun t : Fin N ↦ Y t ω) θ) ^ 2) =
      fun ω ↦ (snrScoreSigmaSq μ (fun t : Fin N ↦ Y t ω) (v : ℝ)) ^ 2 * (-μ ^ 2 / θ ^ 2) ^ 2 := by
    ext ω; rw [snrScoreTheta_def, mul_pow]; rfl
  rw [hpow, integral_mul_const, integral_sq_snrScoreSigmaSq_eq hv h_indep hY]
  exact chainRule_trueGaussianVarFisherInfo N hμ hθ.ne'

/-- Applying `chainRuleFisherInfo` to `paperGaussianVarFisherInfo` yields $\frac{N}{4\theta^2}$
(independent of $\mu \ne 0$). -/
theorem chainRule_snrFisherInfo_of_paperVarFisher (N : ℕ) {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : θ ≠ 0) :
    chainRuleFisherInfo (paperGaussianVarFisherInfo N (snrVariance μ θ)) (-μ ^ 2 / θ ^ 2) =
      (N : ℝ) / (4 * θ ^ 2) := by
  rw [chainRuleFisherInfo_def, paperGaussianVarFisherInfo_def, snrVariance_def]
  field_simp [hμ, hθ]

/-- Displayed SNR Fisher information expression
$I_{\mathrm{paper}}(\theta) = \frac{N \theta^2}{4 \mu^4}$. -/
noncomputable def paperSnrFisherInfo (N : ℕ) (μ θ : ℝ) : ℝ := (N : ℝ) * θ ^ 2 / (4 * μ ^ 4)

lemma paperSnrFisherInfo_def (N : ℕ) (μ θ : ℝ) :
    paperSnrFisherInfo N μ θ = (N : ℝ) * θ ^ 2 / (4 * μ ^ 4) := rfl

/-- For $N > 0$, $\mu > 0$, and $\theta > 0$, the genuine SNR score second moment
$\mathbb{E}[(\partial_\theta \ell_N)^2]$ on i.i.d. $\mathcal{N}(\mu, \sigma^2(\theta))$ samples
equals `paperSnrFisherInfo N μ θ` if and only if $\theta^4 = 2 \mu^4$. -/
theorem integral_sq_snrScoreTheta_eq_paperSnrFisherInfo_iff {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ ⟨snrVariance μ θ, (snrVariance_pos hμ.ne' hθ).le⟩) P) :
    (∫ ω, (snrScoreTheta μ (fun t : Fin N ↦ Y t ω) θ) ^ 2 ∂P) =
      paperSnrFisherInfo N μ θ ↔ θ ^ 4 = 2 * μ ^ 4 := by
  rw [integral_sq_snrScoreTheta_eq hμ.ne' hθ h_indep hY, trueSnrFisherInfo_def,
    paperSnrFisherInfo_def, div_eq_div_iff (by positivity) (by positivity)]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun h ↦ mul_left_cancel₀ hN_ne (by nlinarith), fun h ↦ ?_⟩
  calc
    (N : ℝ) * (4 * μ ^ 4) = (N : ℝ) * (2 * (2 * μ ^ 4)) := by ring
    _ = (N : ℝ) * (2 * θ ^ 4) := by rw [← h]
    _ = (N : ℝ) * θ ^ 2 * (2 * θ ^ 2) := by ring

/-- Whenever $N > 0$, $\mu > 0$, $\theta > 0$, and $\theta^4 \ne 2 \mu^4$, the genuine SNR score
second moment differs from `paperSnrFisherInfo N μ θ`. -/
theorem integral_sq_snrScoreTheta_ne_paperSnrFisherInfo {N : ℕ} (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ^ 4 ≠ 2 * μ ^ 4)
    {Y : Fin N → Ω → ℝ} (h_indep : iIndepFun Y P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal μ ⟨snrVariance μ θ, (snrVariance_pos hμ.ne' hθ).le⟩) P) :
    (∫ ω, (snrScoreTheta μ (fun t : Fin N ↦ Y t ω) θ) ^ 2 ∂P) ≠ paperSnrFisherInfo N μ θ :=
  mt (integral_sq_snrScoreTheta_eq_paperSnrFisherInfo_iff hN hμ hθ h_indep hY).mp hne

/-- Evaluating `paperGaussianVarFisherInfo` at $\sigma^2(\theta) = \mu^2 / \theta$ directly equals
`paperSnrFisherInfo N μ θ = N * θ ^ 2 / (4 * μ ^ 4)`, whereas multiplying by the inverse square
$((- \mu^2 / \theta^2)^{-1})^2$ yields $\frac{N \theta^6}{4 \mu^8}$. -/
theorem paperSnrFisherInfo_eq_inv_sq_transform (N : ℕ) {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : θ ≠ 0) :
    paperGaussianVarFisherInfo N (snrVariance μ θ) = paperSnrFisherInfo N μ θ ∧
    paperGaussianVarFisherInfo N (snrVariance μ θ) * ((-μ ^ 2 / θ ^ 2)⁻¹) ^ 2 =
      (N : ℝ) * θ ^ 6 / (4 * μ ^ 8) := by
  refine ⟨?_, ?_⟩
  · rw [paperGaussianVarFisherInfo_def, snrVariance_def, paperSnrFisherInfo_def]
    field_simp [hμ, hθ]
  · rw [paperGaussianVarFisherInfo_def, snrVariance_def]
    field_simp [hμ, hθ]

/-- For $N > 0, \mu > 0, \theta > 0$, the chain-rule transformation of
`paperGaussianVarFisherInfo` equals `paperSnrFisherInfo N μ θ` if and only if $\theta = \mu$. -/
theorem chainRule_eq_paperSnrFisherInfo_iff {N : ℕ} (hN : 0 < N)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) :
    chainRuleFisherInfo (paperGaussianVarFisherInfo N (snrVariance μ θ)) (-μ ^ 2 / θ ^ 2) =
      paperSnrFisherInfo N μ θ ↔ θ = μ := by
  rw [chainRule_snrFisherInfo_of_paperVarFisher N hμ.ne' hθ.ne', paperSnrFisherInfo_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; field_simp [hθ_ne]⟩
  have hpow : θ ^ 4 = μ ^ 4 := by
    have h1 : (N : ℝ) * (4 * μ ^ 4) = (N : ℝ) * θ ^ 2 * (4 * θ ^ 2) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp h
    nlinarith [mul_left_cancel₀ hN_ne (by linarith : (N : ℝ) * θ ^ 4 = (N : ℝ) * μ ^ 4)]
  have hsq : θ ^ 2 = μ ^ 2 := by nlinarith [sq_nonneg (θ ^ 2 + μ ^ 2), hpow]
  nlinarith [hsq]

/-- Whenever $N > 0, \mu > 0, \theta > 0$ and $\theta \ne \mu$, `paperSnrFisherInfo N μ θ` differs
from `chainRuleFisherInfo (paperGaussianVarFisherInfo N (snrVariance μ θ)) (-μ ^ 2 / θ ^ 2)`. -/
theorem chainRule_ne_paperSnrFisherInfo_of_ne {N : ℕ} (hN : 0 < N)
    {μ θ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hne : θ ≠ μ) :
    chainRuleFisherInfo (paperGaussianVarFisherInfo N (snrVariance μ θ)) (-μ ^ 2 / θ ^ 2) ≠
      paperSnrFisherInfo N μ θ :=
  mt (chainRule_eq_paperSnrFisherInfo_iff hN hμ hθ).mp hne

/-- Reciprocal Cramér–Rao expression
$I_{\mathrm{paper}}(\theta)^{-1} = \frac{4 \mu^4}{N \theta^2}$. -/
noncomputable def paperSnrCrbReciprocal (N : ℕ) (μ θ : ℝ) : ℝ := 4 * μ ^ 4 / ((N : ℝ) * θ ^ 2)

lemma paperSnrCrbReciprocal_def (N : ℕ) (μ θ : ℝ) :
    paperSnrCrbReciprocal N μ θ = 4 * μ ^ 4 / ((N : ℝ) * θ ^ 2) := rfl

/-- `paperSnrCrbReciprocal N μ θ` is the exact reciprocal of `paperSnrFisherInfo N μ θ`. -/
@[simp, grind =]
theorem inv_paperSnrFisherInfo (N : ℕ) (μ θ : ℝ) :
    (paperSnrFisherInfo N μ θ)⁻¹ = paperSnrCrbReciprocal N μ θ := by
  rw [paperSnrFisherInfo_def, paperSnrCrbReciprocal_def, inv_div]

/-- Linear-in-$\theta$ Cramér–Rao expression $\frac{4 \theta \mu^2}{N}$. -/
noncomputable def paperSnrCrbLinear (N : ℕ) (μ θ : ℝ) : ℝ := 4 * θ * μ ^ 2 / (N : ℝ)

lemma paperSnrCrbLinear_def (N : ℕ) (μ θ : ℝ) :
    paperSnrCrbLinear N μ θ = 4 * θ * μ ^ 2 / (N : ℝ) := rfl

/-- For $N > 0, \mu \ne 0, \theta \ne 0$, `paperSnrCrbReciprocal N μ θ = paperSnrCrbLinear N μ θ`
holds if and only if $\theta^3 = \mu^2$. -/
theorem paperSnrCrbReciprocal_eq_paperSnrCrbLinear_iff {N : ℕ} (hN : 0 < N)
    {μ θ : ℝ} (hμ : μ ≠ 0) (hθ : θ ≠ 0) :
    paperSnrCrbReciprocal N μ θ = paperSnrCrbLinear N μ θ ↔ θ ^ 3 = μ ^ 2 := by
  rw [paperSnrCrbReciprocal_def, paperSnrCrbLinear_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hθ2_ne : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  have hμ2_ne : 4 * μ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hμ)
  rw [div_eq_div_iff (mul_ne_zero hN_ne hθ2_ne) hN_ne]
  refine ⟨fun h ↦ mul_left_cancel₀ hN_ne (mul_left_cancel₀ hμ2_ne (by linarith)), fun h ↦ ?_⟩
  calc
    4 * μ ^ 4 * (N : ℝ) = 4 * μ ^ 2 * μ ^ 2 * (N : ℝ) := by ring
    _ = 4 * μ ^ 2 * θ ^ 3 * (N : ℝ) := by rw [← h]
    _ = 4 * θ * μ ^ 2 * ((N : ℝ) * θ ^ 2) := by ring

/-- **Benchmark CRB verification and counterexample at $\mu = 5, \theta_0 = 5$**: for every
$N > 0$, `trueSnrCrb N 5 = 50 / N`, `paperSnrCrbReciprocal N 5 5 = 100 / N`, and
`paperSnrCrbLinear N 5 5 = 500 / N`, which are pairwise distinct. -/
theorem snr_crb_discrepancy_at_paper_benchmark {N : ℕ} (hN : 0 < N) :
    trueSnrCrb N 5 = 50 / (N : ℝ) ∧
    paperSnrCrbReciprocal N 5 5 = 100 / (N : ℝ) ∧
    paperSnrCrbLinear N 5 5 = 500 / (N : ℝ) ∧
    paperSnrCrbReciprocal N 5 5 ≠ paperSnrCrbLinear N 5 5 ∧
    trueSnrCrb N 5 ≠ paperSnrCrbReciprocal N 5 5 ∧
    trueSnrCrb N 5 ≠ paperSnrCrbLinear N 5 5 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_true : trueSnrCrb N 5 = 50 / (N : ℝ) := by rw [trueSnrCrb_def]; norm_num
  have h_recip : paperSnrCrbReciprocal N 5 5 = 100 / (N : ℝ) := by
    rw [paperSnrCrbReciprocal_def]; field_simp [hN_ne]; norm_num
  have h_lin : paperSnrCrbLinear N 5 5 = 500 / (N : ℝ) := by rw [paperSnrCrbLinear_def]; norm_num
  refine ⟨h_true, h_recip, h_lin, ?_, ?_, ?_⟩
  · rw [h_recip, h_lin]; intro h
    have h1 : (100 : ℝ) = 500 := (div_left_inj₀ hN_ne).mp h; norm_num at h1
  · rw [h_true, h_recip]; intro h
    have h1 : (50 : ℝ) = 100 := (div_left_inj₀ hN_ne).mp h; norm_num at h1
  · rw [h_true, h_lin]; intro h
    have h1 : (50 : ℝ) = 500 := (div_left_inj₀ hN_ne).mp h; norm_num at h1

/-- **Measure-theoretic benchmark counterexample at $\mu = 5, \theta_0 = 5$**: on the canonical
$N$-fold i.i.d. Gaussian product space `Measure.pi (fun _ : Fin N ↦ gaussianReal 5 5)` ($N > 0$),
the coordinate observations $Y_t(\omega) = \omega_t$ are mutually independent with law
$\mathcal{N}(5, \sigma^2(5)) = \mathcal{N}(5, 5)$, their variance and SNR score second moments
both equal $\frac{N}{50} \ne \frac{N}{100}$ (`paperGaussianVarFisherInfo N 5` and
`paperSnrFisherInfo N 5 5`), and `snrSampleVariance 5` is unbiased with variance
$\frac{50}{N} < \frac{100}{N}$. -/
theorem snr_fisher_expectations_at_paper_benchmark {N : ℕ} (hN : 0 < N) :
    let P : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ gaussianReal 5 5)
    let Y : Fin N → (Fin N → ℝ) → ℝ := fun t ω ↦ ω t
    iIndepFun Y P ∧
    (∀ t : Fin N, HasLaw (Y t) (gaussianReal 5 5) P) ∧
    (∫ ω, (snrScoreSigmaSq 5 (fun t ↦ Y t ω) 5) ^ 2 ∂P) = (N : ℝ) / 50 ∧
    (∫ ω, (snrScoreSigmaSq 5 (fun t ↦ Y t ω) 5) ^ 2 ∂P) ≠ paperGaussianVarFisherInfo N 5 ∧
    (∫ ω, snrSampleVariance 5 (fun t ↦ Y t ω) ∂P) = 5 ∧
    Var[fun ω ↦ snrSampleVariance 5 (fun t ↦ Y t ω); P] < (paperGaussianVarFisherInfo N 5)⁻¹ ∧
    (∫ ω, (snrScoreTheta 5 (fun t ↦ Y t ω) 5) ^ 2 ∂P) = (N : ℝ) / 50 ∧
    (∫ ω, (snrScoreTheta 5 (fun t ↦ Y t ω) 5) ^ 2 ∂P) ≠ paperSnrFisherInfo N 5 5 := by
  intro P Y
  have h_indep : iIndepFun Y P :=
    iIndepFun_pi (X := fun _ : Fin N ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hY : ∀ t : Fin N, HasLaw (Y t) (gaussianReal 5 5) P := fun t ↦
    (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin N ↦ gaussianReal 5 5) t).hasLaw
  have hv5 : (5 : ℝ≥0) ≠ 0 := by norm_num
  have hY_snr : ∀ t : Fin N,
      HasLaw (Y t) (gaussianReal 5 ⟨snrVariance 5 5, (snrVariance_pos (by norm_num)
        (by norm_num)).le⟩) P := by
    have hv_eq : (⟨snrVariance 5 5, (snrVariance_pos (by norm_num) (by norm_num)).le⟩ : ℝ≥0) =
        5 := Subtype.ext snrVariance_five_five
    rw [hv_eq]; exact hY
  obtain ⟨hunb, _, _, hlt⟩ :=
    variance_snrSampleVariance_lt_inv_paperGaussianVarFisherInfo hN hv5 h_indep hY
  have hscore_sig := integral_sq_snrScoreSigmaSq_eq hv5 h_indep hY
  have hscore_sig_ne := integral_sq_snrScoreSigmaSq_ne_paperGaussianVarFisherInfo hN hv5 h_indep hY
  have hscore_theta := integral_sq_snrScoreTheta_eq (by norm_num : (5 : ℝ) ≠ 0)
    (by norm_num : (0 : ℝ) < 5) h_indep hY_snr
  have hscore_theta_ne := integral_sq_snrScoreTheta_ne_paperSnrFisherInfo hN
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (5 : ℝ) ^ 4 ≠ 2 * 5 ^ 4) h_indep hY_snr
  have hc5 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  refine ⟨h_indep, hY, ?_, ?_, hunb, ?_, ?_, hscore_theta_ne⟩
  · rwa [hc5, show trueGaussianVarFisherInfo N 5 = (N : ℝ) / 50 by
      rw [trueGaussianVarFisherInfo_def]; norm_num] at hscore_sig
  · rwa [hc5] at hscore_sig_ne
  · rwa [hc5] at hlt
  · rwa [show trueSnrFisherInfo N 5 = (N : ℝ) / 50 by
      rw [trueSnrFisherInfo_def]; norm_num] at hscore_theta

/-- Concrete evaluation at sample size $N = 100$ with $\mu = 5$ and $\theta_0 = 5$:
`trueSnrCrb 100 5 = 1 / 2`, `paperSnrCrbReciprocal 100 5 5 = 1`, and
`paperSnrCrbLinear 100 5 5 = 5`. -/
theorem snr_crb_values_at_N_100 :
    trueSnrCrb 100 5 = 1 / 2 ∧
    paperSnrCrbReciprocal 100 5 5 = 1 ∧
    paperSnrCrbLinear 100 5 5 = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [trueSnrCrb_def, paperSnrCrbReciprocal_def, paperSnrCrbLinear_def]

end SnrFisherInformationAndCrb


end Papers.arxiv_2508_18201
