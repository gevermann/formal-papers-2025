module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Derrida, Shahar Lutati, Eliya
   Nachmani, "Toward Optimal ANC: Establishing Mutual Information Lower Bound", arXiv:2505.17877
   (v1), https://arxiv.org/abs/2505.17877v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Tensorization
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2505_17877.ShannonLowerBound

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Information-Theoretic Bounds on Active Noise Cancellation Error

This module formalizes Section 4 (lines 161–240, Lemma 1 and Equations 2, 6–8) of
`arXiv:2505.17877v1` under standard Lean axioms, re-exporting all Section 4 Shannon rate-distortion
and entropy-power foundations from `Papers.arxiv_2505_17877.ShannonLowerBound` and establishing
the unconditional Gaussian bounds, normalized NMSE bounds, unit-variance white-noise error-power dB
bounds, and finite-block average entropy and mutual-information rate identities for stationary
i.i.d. processes.

## Main declarations

- `Papers.arxiv_2505_17877.gaussian_processPower_eq_entropy_power`,
  `Papers.arxiv_2505_17877.gaussian_exp_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.gaussian_linear_two_mul_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.gaussian_processPower_le_of_mutualInfo_eq_zero`: Lemma 1 Gaussian
  variance–entropy identity $\sigma_d^2 = \frac{1}{2\pi e} e^{2 H(d(n))}$, unconditional Gaussian
  exponential and linearized error-power lower bounds (Equations 6–7), and the $\alpha = 0$
  boundary case.
- `Papers.arxiv_2505_17877.info_nmse_lower_bound_shannon`,
  `Papers.arxiv_2505_17877.info_nmseDB_lower_bound_shannon`,
  `Papers.arxiv_2505_17877.info_nmse_lower_bound_gaussian_exp`,
  `Papers.arxiv_2505_17877.info_nmseDB_lower_bound_gaussian_exp`,
  `Papers.arxiv_2505_17877.IsWhiteNoise.summable_abs_autoCorr`,
  `Papers.arxiv_2505_17877.IsWhiteNoise.realPSD_eq`,
  `Papers.arxiv_2505_17877.processPower_primaryDisturbance_of_isWhiteNoise`,
  `Papers.arxiv_2505_17877.processPower_primaryDisturbance_of_unit_isWhiteNoise`,
  `Papers.arxiv_2505_17877.info_error_power_dB_lower_bound_unit_white_noise_gaussian_exp`:
  unconditional Shannon and Gaussian NMSE lower bounds (Equation 8) and the unit-variance
  white-noise error-power dB lower bound.
- `Papers.arxiv_2505_17877.blockDisturbanceEntropy`,
  `Papers.arxiv_2505_17877.blockDisturbanceEntropyAvg`,
  `Papers.arxiv_2505_17877.blockCancellationMutualInfo`,
  `Papers.arxiv_2505_17877.blockCancellationMutualInfoAvg`,
  `Papers.arxiv_2505_17877.blockDisturbanceEntropyAvg_eq_of_iid`,
  `Papers.arxiv_2505_17877.sum_cancellationMutualInfo_le_blockCancellationMutualInfo`,
  `Papers.arxiv_2505_17877.blockCancellationMutualInfoAvg_eq_of_iid`,
  `Papers.arxiv_2505_17877.shannon_exp_error_power_lower_bound_block_iid`: finite-block
  differential entropy and mutual-information rate averages and exact stationary i.i.d. rate
  equalities.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 4. Gaussian Entropy-Power Identity and Lemma 1 (Equations 2, 6, 7) -/

section GaussianInformationBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If the marginal distribution of $d(n)$ under $\mu$ is $\mathcal{N}(0, v)$, then $d(n) \in
L^2(\mu)$. -/
theorem memLp_of_map_eq_gaussianReal {d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ} {v : ℝ≥0}
    (hd : Measurable (d n)) (hgauss : μ.map (d n) = gaussianReal 0 v) : MemLp (d n) 2 μ :=
  (memLp_map_measure_iff aestronglyMeasurable_id hd.aemeasurable).mp
    (hgauss ▸ memLp_id_gaussianReal 2)

/-- If $d(n) \sim \mathcal{N}(0, v)$ under $\mu$, its second moment is $\mathbb{E}[d(n)^2] = v$. -/
theorem integral_sq_of_map_eq_gaussianReal {d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ} {v : ℝ≥0}
    (hd : Measurable (d n)) (hgauss : μ.map (d n) = gaussianReal 0 v) :
    ∫ ω, (d n ω) ^ 2 ∂μ = (v : ℝ) := by
  have hmap : ∫ x : ℝ, x ^ 2 ∂(μ.map (d n)) = ∫ ω, (d n ω) ^ 2 ∂μ :=
    integral_map hd.aemeasurable (aestronglyMeasurable_id.pow 2)
  rw [← hmap, hgauss, TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero]

/-- If $d(n) \sim \mathcal{N}(0, v)$ with $v \ne 0$, its differential entropy in `EReal` is
$\frac{1}{2} \log(2\pi e v)$ and is neither $\bot$ nor $\top$. -/
theorem disturbanceEntropy_of_map_eq_gaussianReal {d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ}
    {v : ℝ≥0} (hgauss : μ.map (d n) = gaussianReal 0 v) (hv : v ≠ 0) :
    disturbanceEntropy d μ n =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) : ℝ) : EReal) := by
  rw [disturbanceEntropy_apply, hgauss, InformationTheory.diffEntropy_gaussianReal 0 hv]

/-- If $d(n) \sim \mathcal{N}(0, v)$ with $v \ne 0$, its real-valued differential entropy is
$H(d(n)) = \frac{1}{2} \log(2\pi e v)$. -/
theorem disturbanceEntropyReal_of_map_eq_gaussianReal {d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ}
    {v : ℝ≥0} (hgauss : μ.map (d n) = gaussianReal 0 v) (hv : v ≠ 0) :
    disturbanceEntropyReal d μ n = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by
  rw [disturbanceEntropyReal_apply, disturbanceEntropy_of_map_eq_gaussianReal hgauss hv,
    EReal.toReal_coe]

/-- **Gaussian Variance–Entropy Identity (Section 4, line 207).**
For a zero-mean Gaussian disturbance $d(n) \sim \mathcal{N}(0, v)$ with $v \ne 0$,
$\sigma_d^2 = \mathbb{E}[d(n)^2] = \frac{1}{2\pi e} e^{2 H(d(n))}$. -/
theorem gaussian_processPower_eq_entropy_power {d : ℤ → Ω → ℝ} {μ : Measure Ω} {n : ℤ}
    {v : ℝ≥0} (hd : Measurable (d n)) (hgauss : μ.map (d n) = gaussianReal 0 v) (hv : v ≠ 0) :
    ∫ ω, (d n ω) ^ 2 ∂μ =
      (1 / (2 * Real.pi * Real.exp 1)) * Real.exp (2 * disturbanceEntropyReal d μ n) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [integral_sq_of_map_eq_gaussianReal hd hgauss,
    disturbanceEntropyReal_of_map_eq_gaussianReal hgauss hv,
    mul_inv_cancel_left₀ two_ne_zero, Real.exp_log (by positivity)]
  field_simp

/-- **Unconditional Gaussian Exponential Error-Power Lower Bound.**
When $d(n) \sim \mathcal{N}(0, v)$ ($v \ne 0$) and $I(y(n); d(n)) < \infty$, for any measurable
$y(n)$ and $f$ with $e(n) \in L^2(\mu)$,
$\mathbb{E}[d(n)^2] \exp(-2 I(y(n); d(n))) \le \mathbb{E}[e(n)^2]$. -/
theorem gaussian_exp_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} {v : ℝ≥0} (hd : Measurable (d n))
    (hy : Measurable (y n)) (hf : Measurable f) (hgauss : μ.map (d n) = gaussianReal 0 v)
    (hv : v ≠ 0) (he2 : MemLp (residualError d y f n) 2 μ)
    (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    (∫ ω, (d n ω) ^ 2 ∂μ) * Real.exp (-2 * cancellationMutualInfoReal y d μ n) ≤
      ∫ ω, (residualError d y f n ω) ^ 2 ∂μ := by
  have hd2 := memLp_of_map_eq_gaussianReal hd hgauss
  have hH_bot : disturbanceEntropy d μ n ≠ ⊥ := by
    rw [disturbanceEntropy_of_map_eq_gaussianReal hgauss hv]; exact EReal.coe_ne_bot _
  have hsh := shannon_exp_error_power_lower_bound hd hy hf hd2 he2 hH_bot hI_top
  rw [gaussian_processPower_eq_entropy_power hd hgauss hv, mul_assoc, ← Real.exp_add]
  convert hsh using 3; ring

/-- **Unconditional Gaussian First-Order Linear Error-Power Lower Bound.**
When $d(n) \sim \mathcal{N}(0, v)$ ($v \ne 0$) and $I(y(n); d(n)) < \infty$,
$\mathbb{E}[d(n)^2] (1 - 2 I(y(n); d(n))) \le \mathbb{E}[e(n)^2]$. -/
theorem gaussian_linear_two_mul_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {n : ℤ} {v : ℝ≥0} (hd : Measurable (d n))
    (hy : Measurable (y n)) (hf : Measurable f) (hgauss : μ.map (d n) = gaussianReal 0 v)
    (hv : v ≠ 0) (he2 : MemLp (residualError d y f n) 2 μ)
    (hI_top : cancellationMutualInfo y d μ n ≠ ⊤) :
    (∫ ω, (d n ω) ^ 2 ∂μ) * (1 - 2 * cancellationMutualInfoReal y d μ n) ≤
      ∫ ω, (residualError d y f n ω) ^ 2 ∂μ := by
  have hd2 := memLp_of_map_eq_gaussianReal hd hgauss
  have hH_bot : disturbanceEntropy d μ n ≠ ⊥ := by
    rw [disturbanceEntropy_of_map_eq_gaussianReal hgauss hv]; exact EReal.coe_ne_bot _
  rw [gaussian_processPower_eq_entropy_power hd hgauss hv]
  exact shannon_linear_two_mul_error_power_lower_bound hd hy hf hd2 he2 hH_bot hI_top

/-- **Zero-information boundary case ($\alpha = 0$, Section 4, line 216).**
When $I(y(0); d(0)) = 0$ for a Gaussian disturbance $d(0) \sim \mathcal{N}(0, v)$ ($v \ne 0$),
no average cancellation is achieved: $\sigma_d^2 \le \sigma_e^2$ (holding for all $v \ne 0$). -/
theorem gaussian_processPower_le_of_mutualInfo_eq_zero {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {v : ℝ≥0} (hd : Measurable (d 0))
    (hy : Measurable (y 0)) (hf : Measurable f) (hgauss : μ.map (d 0) = gaussianReal 0 v)
    (hv : v ≠ 0) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hI0 : cancellationMutualInfo y d μ 0 = 0) :
    processPower d μ ≤ processPower (residualError d y f) μ := by
  have hI_ne : cancellationMutualInfo y d μ 0 ≠ ⊤ := hI0 ▸ ENNReal.zero_ne_top
  have h := gaussian_exp_error_power_lower_bound hd hy hf hgauss hv he2 hI_ne
  rw [cancellationMutualInfoReal_apply, hI0, ENNReal.toReal_zero, mul_zero, Real.exp_zero,
    mul_one] at h
  exact h

end GaussianInformationBound

/-! ### 5. Normalized Information-Theoretic NMSE Bound (Equation 8) -/

section NMSEBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Unconditional Shannon NMSE Lower Bound (linear scale).** -/
theorem info_nmse_lower_bound_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hd : Measurable (d 0)) (hy : Measurable (y 0))
    (hf : Measurable f) (hd2 : MemLp (d 0) 2 μ) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal y d μ 0)) ≤
      nmse (residualError d y f) d μ := by
  rw [nmse_apply, le_div_iff₀ hpow]
  have hsh := shannon_exp_processPower_lower_bound hd hy hf hd2 he2 hH_bot hI_top
  have hrew : (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
      Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal y d μ 0)) *
        processPower d μ =
      (1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal y d μ 0)) := by
    have hne : processPower d μ ≠ 0 := hpow.ne'; field_simp
  rwa [hrew]

/-- **Unconditional Shannon NMSE Lower Bound in decibels.** -/
theorem info_nmseDB_lower_bound_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hd : Measurable (d 0)) (hy : Measurable (y 0))
    (hf : Measurable f) (hd2 : MemLp (d 0) 2 μ) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal y d μ 0))) ≤
      nmseDB (residualError d y f) d μ :=
  toDecibels_mono (by positivity)
    (info_nmse_lower_bound_shannon hd hy hf hd2 he2 hH_bot hI_top hpow)

/-- **Unconditional Gaussian Exponential NMSE Lower Bound (linear scale).**
For any Gaussian disturbance $d(0) \sim \mathcal{N}(0, v)$ ($v \ne 0$) and $I(y(0); d(0)) < \infty$,
$\exp(-2 I(y(0); d(0))) \le \mathrm{NMSE}$. -/
theorem info_nmse_lower_bound_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {v : ℝ≥0} (hd : Measurable (d 0))
    (hy : Measurable (y 0)) (hf : Measurable f) (hgauss : μ.map (d 0) = gaussianReal 0 v)
    (hv : v ≠ 0) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤) :
    Real.exp (-2 * cancellationMutualInfoReal y d μ 0) ≤
      nmse (residualError d y f) d μ := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpow_eq : processPower d μ = (v : ℝ) := integral_sq_of_map_eq_gaussianReal hd hgauss
  have hpow : 0 < processPower d μ := by rw [hpow_eq]; exact hv_pos
  rw [nmse_apply, le_div_iff₀ hpow, mul_comm]
  exact gaussian_exp_error_power_lower_bound hd hy hf hgauss hv he2 hI_top

/-- **Unconditional Gaussian Exponential NMSE Lower Bound in decibels.**
$10 \log_{10}(\exp(-2 I(y(0); d(0)))) \le \mathrm{NMSE}_{\mathrm{dB}}$. -/
theorem info_nmseDB_lower_bound_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {v : ℝ≥0} (hd : Measurable (d 0))
    (hy : Measurable (y 0)) (hf : Measurable f) (hgauss : μ.map (d 0) = gaussianReal 0 v)
    (hv : v ≠ 0) (he2 : MemLp (residualError d y f 0) 2 μ)
    (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤) :
    toDecibels (Real.exp (-2 * cancellationMutualInfoReal y d μ 0)) ≤
      nmseDB (residualError d y f) d μ :=
  toDecibels_mono (Real.exp_pos _)
    (info_nmse_lower_bound_gaussian_exp hd hy hf hgauss hv he2 hI_top)

/-- For a weak white-noise process $x$ with innovation variance $\sigma^2$, the autocorrelation
sequence is absolutely summable over $\mathbb{Z}$. -/
theorem IsWhiteNoise.summable_abs_autoCorr {x : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsWhiteNoise x σSq μ) :
    Summable (fun τ : ℤ ↦ |autoCorr x μ τ|) := by
  have h0 : ∀ τ : ℤ, autoCorr x μ τ = ProbabilityTheory.autocovariance x μ τ :=
    (IsWhiteNoise.isZeroMeanWSS hx).autoCorr_eq_autocovariance
  simp_rw [h0]; exact hx.summable_abs_autocovariance

/-- The real PSD of a weak white-noise process $x$ with innovation variance $\sigma^2$ is constant
across all frequencies: $S_{xx}(e^{j\omega}) = \sigma^2$. -/
theorem IsWhiteNoise.realPSD_eq {x : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsWhiteNoise x σSq μ) (ω : ℝ) :
    realPSD x μ ω = σSq := by
  rw [realPSD_apply, powerSpectralDensity_apply,
    dtft_re_eq_tsum_cos (IsWhiteNoise.summable_abs_autoCorr hx) ω, tsum_eq_single 0]
  · rw [(IsWhiteNoise.isZeroMeanWSS hx).autoCorr_eq_autocovariance 0, hx.autocovariance_zero,
      Int.cast_zero, mul_zero, Real.cos_zero, mul_one]
  · intro τ hτ
    rw [(IsWhiteNoise.isZeroMeanWSS hx).autoCorr_eq_autocovariance τ,
      hx.autocovariance_of_ne_zero hτ, zero_mul]

/-- Filtering a weak white-noise reference signal $x$ with variance $\sigma^2$ through an
$\ell^1$-stable LTI primary path $p$ produces primary disturbance power
$\sigma_d^2 = \sigma^2 \|P(z)\|_2^2$. -/
theorem processPower_primaryDisturbance_of_isWhiteNoise {x : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsWhiteNoise x σSq μ)
    {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) :
    processPower (primaryDisturbance p x) μ = σSq * filterH2NormSq p := by
  rw [processPower_primaryDisturbance_eq_integral_freqResponse_mul_psd
    (IsWhiteNoise.isZeroMeanWSS hx) (IsWhiteNoise.summable_abs_autoCorr hx) hp]
  simp_rw [IsWhiteNoise.realPSD_eq hx, mul_comm (‖freqResponse p _‖ ^ 2) σSq,
    intervalIntegral.integral_const_mul]
  rw [filterH2NormSq_def]; ring

/-- Filtering unit-variance white noise ($\sigma^2 = 1$) through an $\ell^1$-stable primary path
$p$ produces primary disturbance power $\sigma_d^2 = \|P(z)\|_2^2$. -/
theorem processPower_primaryDisturbance_of_unit_isWhiteNoise {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsWhiteNoise x 1 μ)
    {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) :
    processPower (primaryDisturbance p x) μ = filterH2NormSq p := by
  rw [processPower_primaryDisturbance_of_isWhiteNoise hx hp, one_mul]

/-- **Unconditional Gaussian Exponential Error-Power Lower Bound in decibels under unit-variance
white noise.**
When $x$ is unit-variance white noise filtered by $p$ ($\sigma_d^2 = \|P(z)\|_2^2$) and
$d(0) \sim \mathcal{N}(0, v)$ ($v \ne 0$) with $I(y(0); d(0)) < \infty$,
$10 \log_{10}(\exp(-2 I(y(0); d(0)))) + 10 \log_{10}(\|P(z)\|_2^2) \le
10 \log_{10}(\sigma_e^2)$. -/
theorem info_error_power_dB_lower_bound_unit_white_noise_gaussian_exp {x y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsWhiteNoise x 1 μ)
    {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) {f : ℝ → ℝ} {v : ℝ≥0}
    (hd : Measurable (primaryDisturbance p x 0)) (hy : Measurable (y 0)) (hf : Measurable f)
    (hgauss : μ.map (primaryDisturbance p x 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (he2 : MemLp (residualError (primaryDisturbance p x) y f 0) 2 μ)
    (hI_top : cancellationMutualInfo y (primaryDisturbance p x) μ 0 ≠ ⊤) :
    toDecibels (Real.exp (-2 * cancellationMutualInfoReal y (primaryDisturbance p x) μ 0)) +
        10 * Real.logb 10 (filterH2NormSq p) ≤
      toDecibels (processPower (residualError (primaryDisturbance p x) y f) μ) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpow_v : processPower (primaryDisturbance p x) μ = (v : ℝ) :=
    integral_sq_of_map_eq_gaussianReal hd hgauss
  have hpow_p : processPower (primaryDisturbance p x) μ = filterH2NormSq p :=
    processPower_primaryDisturbance_of_unit_isWhiteNoise hx hp
  have hp_pos : 0 < filterH2NormSq p := by rw [← hpow_p, hpow_v]; exact hv_pos
  have hexp_pos : 0 < Real.exp (-2 * cancellationMutualInfoReal y (primaryDisturbance p x) μ 0) :=
    Real.exp_pos _
  have hle := gaussian_exp_error_power_lower_bound hd hy hf hgauss hv he2 hI_top
  change processPower (primaryDisturbance p x) μ *
      Real.exp (-2 * cancellationMutualInfoReal y (primaryDisturbance p x) μ 0) ≤
    processPower (residualError (primaryDisturbance p x) y f) μ at hle
  rw [hpow_p] at hle
  have hdB := toDecibels_mono (mul_pos hp_pos hexp_pos) hle
  rw [toDecibels_apply, Real.logb_mul hp_pos.ne' hexp_pos.ne', toDecibels_apply] at hdB
  simp_rw [toDecibels_apply]; linarith

end NMSEBounds

/-! ### 6. Finite-Block Entropy and Mutual-Information Rate Bridge -/

section BlockRateBridge

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint $N$-block differential entropy $H(d(0), \dots, d(N-1))$ relative to the product
Lebesgue measure on $\mathbb{R}^N$. -/
@[expose] noncomputable def blockDisturbanceEntropy (d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    EReal :=
  InformationTheory.relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
    (μ.map fun ω (i : Fin N) ↦ d i ω)

lemma blockDisturbanceEntropy_def (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockDisturbanceEntropy d μ = fun N ↦
      InformationTheory.relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
        (μ.map fun ω (i : Fin N) ↦ d i ω) := rfl

@[simp, grind =]
lemma blockDisturbanceEntropy_apply (d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    blockDisturbanceEntropy d μ N =
      InformationTheory.relDiffEntropy (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ))
        (μ.map fun ω (i : Fin N) ↦ d i ω) := rfl

/-- Finite-block average differential entropy rate
$\frac{1}{N} H(d(0), \dots, d(N-1)) \in \mathbb{R}$. -/
@[expose] noncomputable def blockDisturbanceEntropyAvg (d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    ℝ :=
  (N : ℝ)⁻¹ * (blockDisturbanceEntropy d μ N).toReal

lemma blockDisturbanceEntropyAvg_def (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockDisturbanceEntropyAvg d μ =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * (blockDisturbanceEntropy d μ N).toReal := rfl

@[simp, grind =]
lemma blockDisturbanceEntropyAvg_apply (d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    blockDisturbanceEntropyAvg d μ N =
      (N : ℝ)⁻¹ * (blockDisturbanceEntropy d μ N).toReal := rfl

/-- Joint $N$-block mutual information $I(y(0), \dots, y(N-1); d(0), \dots, d(N-1))$. -/
@[expose] noncomputable def blockCancellationMutualInfo (y d : ℤ → Ω → ℝ) (μ : Measure Ω)
    (N : ℕ) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (fun ω (i : Fin N) ↦ y i ω) (fun ω (i : Fin N) ↦ d i ω) μ

lemma blockCancellationMutualInfo_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockCancellationMutualInfo y d μ = fun N ↦
      InformationTheory.mutualInfoRV (fun ω (i : Fin N) ↦ y i ω) (fun ω (i : Fin N) ↦ d i ω) μ :=
  rfl

@[simp, grind =]
lemma blockCancellationMutualInfo_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    blockCancellationMutualInfo y d μ N =
      InformationTheory.mutualInfoRV (fun ω (i : Fin N) ↦ y i ω) (fun ω (i : Fin N) ↦ d i ω) μ :=
  rfl

/-- Finite-block average mutual information rate
$\frac{1}{N} I(y(0), \dots, y(N-1); d(0), \dots, d(N-1)) \in [0, \infty)$. -/
@[expose] noncomputable def blockCancellationMutualInfoAvg (y d : ℤ → Ω → ℝ) (μ : Measure Ω)
    (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * (blockCancellationMutualInfo y d μ N).toReal

lemma blockCancellationMutualInfoAvg_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    blockCancellationMutualInfoAvg y d μ =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * (blockCancellationMutualInfo y d μ N).toReal := rfl

@[simp, grind =]
lemma blockCancellationMutualInfoAvg_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (N : ℕ) :
    blockCancellationMutualInfoAvg y d μ N =
      (N : ℝ)⁻¹ * (blockCancellationMutualInfo y d μ N).toReal := rfl

/-- **Stationary i.i.d. Gaussian differential-entropy rate equality**: when the disturbance block
$(d(0), \dots, d(N-1))$ ($N > 0$) is an i.i.d. sample from $\mathcal{N}(0, v)$ ($v \ne 0$), its
$N$-block average differential entropy rate equals the single-letter marginal entropy
$H(d(0))$. -/
theorem blockDisturbanceEntropyAvg_eq_of_iid {d : ℤ → Ω → ℝ} {μ : Measure Ω} {N : ℕ}
    (hN : 0 < N) {v : ℝ≥0} (hv : v ≠ 0)
    (hiid : ProbabilityTheory.IsIIDSample (fun i : Fin N ↦ d i) (gaussianReal 0 v) μ) :
    blockDisturbanceEntropyAvg d μ N = disturbanceEntropyReal d μ 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hpi : (μ.map fun ω (i : Fin N) ↦ d i ω) =
      Measure.pi fun _ : Fin N ↦ gaussianReal 0 v := by
    rw [hiid.iIndepFun.map_fun_eq_pi_map fun i ↦ (hiid.measurable i).aemeasurable]
    exact congrArg Measure.pi (funext hiid.map_eq)
  have hent := InformationTheory.relDiffEntropy_pi_gaussianReal (fun _ : Fin N ↦ (0 : ℝ))
    (fun _ : Fin N ↦ hv)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hent
  have h0 : μ.map (d 0) = gaussianReal 0 v := by simpa using hiid.map_eq (0 : Fin N)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [blockDisturbanceEntropyAvg_apply, blockDisturbanceEntropy_apply, hpi, hent, EReal.toReal_coe,
    disturbanceEntropyReal_of_map_eq_gaussianReal h0 hv]
  field_simp

/-- **Superadditivity of block mutual information over independent reference blocks**: when the
reference block $(y(0), \dots, y(N-1))$ is an i.i.d. sample from $\nu_Y$, the $N$-block mutual
information dominates the sum of coordinate mutual informations
$\sum_{i=0}^{N-1} I(y(i); d(i)) \le I(y(0), \dots, y(N-1); d(0), \dots, d(N-1))$. -/
theorem sum_cancellationMutualInfo_le_blockCancellationMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {νY : Measure ℝ}
    (hiidY : ProbabilityTheory.IsIIDSample (fun i : Fin N ↦ y i) νY μ)
    (hd : ∀ i : Fin N, Measurable (d i)) :
    ∑ i : Fin N, cancellationMutualInfo y d μ i ≤ blockCancellationMutualInfo y d μ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  have hy_meas : Measurable (fun ω (i : Fin N) ↦ y i ω) :=
    Measurable.of_eval fun i ↦ hiidY.measurable i
  have hd_meas : Measurable (fun ω (i : Fin N) ↦ d i ω) :=
    Measurable.of_eval hd
  let ρ : Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
    μ.map fun ω ↦ ((fun i : Fin N ↦ y i ω), (fun i : Fin N ↦ d i ω))
  have hρ_aem : AEMeasurable (fun ω ↦ ((fun i : Fin N ↦ y i ω), (fun i : Fin N ↦ d i ω))) μ :=
    (hy_meas.prodMk hd_meas).aemeasurable
  have : IsProbabilityMeasure ρ := instIsProbabilityMeasureMap
  have hfst : ρ.fst = Measure.pi fun _ : Fin N ↦ νY := by
    rw [Measure.fst, Measure.map_map measurable_fst (hy_meas.prodMk hd_meas)]
    change (μ.map fun ω (i : Fin N) ↦ y i ω) = _
    rw [hiidY.iIndepFun.map_fun_eq_pi_map fun i ↦ (hiidY.measurable i).aemeasurable]
    exact congrArg Measure.pi (funext hiidY.map_eq)
  have : IsProbabilityMeasure νY := hiidY.isProbabilityMeasure_right
  have hsum := InformationTheory.RateDistortion.sum_mutualInfo_map_eval_le
    (fun _ : Fin N ↦ νY) ρ hfst
  have hcoord : ∀ i : Fin N,
      InformationTheory.mutualInfo (ρ.map fun p ↦ (p.1 i, p.2 i)) =
        cancellationMutualInfo y d μ i := fun i ↦ by
    have hev : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    dsimp only [ρ]
    rw [Measure.map_map hev (hy_meas.prodMk hd_meas), cancellationMutualInfo_apply,
      InformationTheory.mutualInfoRV_def]
    rfl
  simp_rw [hcoord] at hsum
  rw [blockCancellationMutualInfo_apply, InformationTheory.mutualInfoRV_def]
  exact hsum

/-- **Stationary i.i.d. mutual-information rate equality**: when the joint pairs
$((y(0), d(0)), \dots, (y(N-1), d(N-1)))$ ($N > 0$) form an i.i.d. sample under $\mu$, the
$N$-block average mutual information rate equals the single-letter marginal mutual information
$I(y(0); d(0))$. -/
theorem blockCancellationMutualInfoAvg_eq_of_iid {y d : ℤ → Ω → ℝ} {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) {νYD : Measure (ℝ × ℝ)}
    (hiid : ProbabilityTheory.IsIIDSample (fun (i : Fin N) ω ↦ (y i ω, d i ω)) νYD μ) :
    blockCancellationMutualInfoAvg y d μ N = cancellationMutualInfoReal y d μ 0 := by
  have : NeZero N := ⟨hN.ne'⟩
  have : IsProbabilityMeasure νYD := hiid.isProbabilityMeasure_right
  have hpi : (μ.map fun ω (i : Fin N) ↦ (y i ω, d i ω)) =
      Measure.pi fun _ : Fin N ↦ νYD := by
    rw [hiid.iIndepFun.map_fun_eq_pi_map fun i ↦ (hiid.measurable i).aemeasurable]
    exact congrArg Measure.pi (funext hiid.map_eq)
  have hpair_meas : Measurable (fun ω (i : Fin N) ↦ (y i ω, d i ω)) :=
    Measurable.of_eval fun i ↦ hiid.measurable i
  have hmap_eq : (μ.map fun ω ↦ ((fun i : Fin N ↦ y i ω), (fun i : Fin N ↦ d i ω))) =
      (Measure.pi fun _ : Fin N ↦ νYD).map
        (fun f : Fin N → ℝ × ℝ ↦ ((fun i ↦ (f i).1), (fun i ↦ (f i).2))) := by
    rw [← hpi, Measure.map_map (by fun_prop) hpair_meas]
    rfl
  have hten := InformationTheory.mutualInfo_pi_couplings (fun _ : Fin N ↦ νYD)
  have hν_eq : InformationTheory.mutualInfo νYD = cancellationMutualInfo y d μ 0 := by
    have h0 := hiid.map_eq (0 : Fin N)
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Int.ofNat_zero] at h0
    rw [← h0, cancellationMutualInfo_apply, InformationTheory.mutualInfoRV_def]
  have hblock : blockCancellationMutualInfo y d μ N =
      (N : ℝ≥0∞) * cancellationMutualInfo y d μ 0 := by
    rw [blockCancellationMutualInfo_apply, InformationTheory.mutualInfoRV_def, hmap_eq, hten]
    simp [hν_eq]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [blockCancellationMutualInfoAvg_apply, hblock, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    cancellationMutualInfoReal_apply]
  field_simp

/-- **Block-Rate Exponential Shannon Entropy-Power Lower Bound for Stationary i.i.d. Processes**:
for an i.i.d. Gaussian disturbance block $d(0), \dots, d(N-1) \sim \mathcal{N}(0, v)$ ($v \ne 0$,
$N > 0$) and i.i.d. joint pairs $(y(i), d(i))$ with finite marginal mutual information
$I(y(0); d(0)) < \infty$, the single-step residual error power satisfies
$\frac{1}{2\pi e} \exp(2 (H_N(d) - I_N(y; d))) \le \mathbb{E}[e(0)^2]$, where $H_N(d)$ and
$I_N(y; d)$ are the $N$-block average differential entropy and mutual information rates. -/
theorem shannon_exp_error_power_lower_bound_block_iid {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {v : ℝ≥0} (hv : v ≠ 0)
    (hiidD : ProbabilityTheory.IsIIDSample (fun i : Fin N ↦ d i) (gaussianReal 0 v) μ)
    {νYD : Measure (ℝ × ℝ)}
    (hiidYD : ProbabilityTheory.IsIIDSample (fun (i : Fin N) ω ↦ (y i ω, d i ω)) νYD μ)
    (hy0 : Measurable (y 0)) (hf : Measurable f)
    (he2 : MemLp (residualError d y f 0) 2 μ)
    (hI_top : cancellationMutualInfo y d μ 0 ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (blockDisturbanceEntropyAvg d μ N -
          blockCancellationMutualInfoAvg y d μ N)) ≤
      ∫ ω, (residualError d y f 0 ω) ^ 2 ∂μ := by
  have : NeZero N := ⟨hN.ne'⟩
  have hd0 : Measurable (d 0) := by simpa using hiidD.measurable (0 : Fin N)
  have hgauss0 : μ.map (d 0) = gaussianReal 0 v := by simpa using hiidD.map_eq (0 : Fin N)
  have hd2 : MemLp (d 0) 2 μ := memLp_of_map_eq_gaussianReal hd0 hgauss0
  have hH_bot : disturbanceEntropy d μ 0 ≠ ⊥ := by
    rw [disturbanceEntropy_of_map_eq_gaussianReal hgauss0 hv]; exact EReal.coe_ne_bot _
  rw [blockDisturbanceEntropyAvg_eq_of_iid hN hv hiidD,
    blockCancellationMutualInfoAvg_eq_of_iid hN hiidYD]
  exact shannon_exp_error_power_lower_bound hd0 hy0 hf hd2 he2 hH_bot hI_top

end BlockRateBridge

end Papers.arxiv_2505_17877
