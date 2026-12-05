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

public import Papers.arxiv_2505_17877.DiscreteUnifiedBound
public import Papers.arxiv_2505_17877.InformationBound

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Unified Residual Error Power and Linear NMSE Lower Bounds (Section 6)

This module formalizes the process-level trajectory mutual information $I(y(\cdot); d(n))$, LTI
data processing inequality $I((s * y)(n); d(n)) \le I(y(\cdot); d(n))$, and unconditional Shannon
and Gaussian-exponential unified lower bounds on residual error power $\sigma_e^2$ and linear
$\mathrm{NMSE}$ from Section 6 (lines 274–286) of `arXiv:2505.17877v1` under standard Lean axioms,
and re-exports `Papers.arxiv_2505_17877.DiscreteUnifiedBound`.
-/

public section

open ComplexConjugate Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. LTI Residual Error Bridge and Process-Level Trajectory Data Processing Inequality -/

section TrajectoryDPI

variable {Ω : Type*}

/-- For any disturbance process $d$, secondary path $s$, and controller output $y$, the LTI
residual error `residualErrorLTI d (antiNoiseLTI s y)` coincides with
`residualError d (antiNoiseLTI s y) id`. -/
theorem residualErrorLTI_antiNoiseLTI_eq_residualError_id (d y : ℤ → Ω → ℝ) (s : ℤ → ℝ) :
    residualErrorLTI d (antiNoiseLTI s y) = residualError d (antiNoiseLTI s y) id := rfl

variable [MeasurableSpace Ω]

/-- Process-level trajectory mutual information $I(y(\cdot); d(n)) \in [0, \infty]$ between the
entire discrete-time controller trajectory $\omega \mapsto (y(k, \omega))_{k \in \mathbb{Z}}$
and the disturbance sample $d(n)$. -/
@[expose] noncomputable def trajectoryMutualInfo (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (d n) μ

/-- Definitional equality for `trajectoryMutualInfo`. -/
lemma trajectoryMutualInfo_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    trajectoryMutualInfo y d μ n =
      InformationTheory.mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (d n) μ := by
  rfl

/-- Pointwise evaluation of `trajectoryMutualInfo`. -/
@[simp]
lemma trajectoryMutualInfo_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    trajectoryMutualInfo y d μ n =
      InformationTheory.mutualInfoRV (fun ω (k : ℤ) ↦ y k ω) (d n) μ := by
  rfl

/-- Real-valued process-level trajectory mutual information
`trajectoryMutualInfoReal y d μ n = (trajectoryMutualInfo y d μ n).toReal`. -/
@[expose] noncomputable def trajectoryMutualInfoReal
    (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) : ℝ :=
  (trajectoryMutualInfo y d μ n).toReal

/-- Definitional equality for `trajectoryMutualInfoReal`. -/
lemma trajectoryMutualInfoReal_def (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    trajectoryMutualInfoReal y d μ n = (trajectoryMutualInfo y d μ n).toReal := by
  rfl

/-- Pointwise evaluation of `trajectoryMutualInfoReal`. -/
@[simp]
lemma trajectoryMutualInfoReal_apply (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    trajectoryMutualInfoReal y d μ n = (trajectoryMutualInfo y d μ n).toReal := by
  rfl

/-- `trajectoryMutualInfoReal` is always non-negative. -/
theorem trajectoryMutualInfoReal_nonneg (y d : ℤ → Ω → ℝ) (μ : Measure Ω) (n : ℤ) :
    0 ≤ trajectoryMutualInfoReal y d μ n :=
  ENNReal.toReal_nonneg

/-- Pointwise evaluation of a discrete-time LTI filter $g \mapsto \sum_{k \in \mathbb{Z}}
s(k) g(n - k)$ is Borel measurable on the trajectory space $\mathbb{Z} \to \mathbb{R}$. -/
private lemma measurable_ltiFilter_eval (s : ℤ → ℝ) (n : ℤ) :
    Measurable (fun g : ℤ → ℝ ↦ ∑' k : ℤ, s k * g (n - k)) :=
  Measurable.tsum fun k ↦ measurable_const.mul (measurable_pi_apply (n - k))

/-- If every time sample $y(k)$ is measurable, then every sample of the LTI-filtered anti-noise
process $(s * y)(n)$ is measurable. -/
theorem measurable_antiNoiseLTI (s : ℤ → ℝ) {y : ℤ → Ω → ℝ}
    (hy : ∀ k : ℤ, Measurable (y k)) (n : ℤ) :
    Measurable (antiNoiseLTI s y n) := by
  have heq : antiNoiseLTI s y n =
      (fun g : ℤ → ℝ ↦ ∑' k : ℤ, s k * g (n - k)) ∘ (fun ω (k : ℤ) ↦ y k ω) := by
    ext ω; rw [antiNoiseLTI_apply, ltiFilter_apply]; rfl
  rw [heq]
  exact (measurable_ltiFilter_eval s n).comp (measurable_pi_iff.mpr hy)

/-- **Data Processing Inequality for LTI Secondary Paths.**
Because $(s * y)(n)$ is a measurable function of the full trajectory $y(\cdot)$,
$$I((s * y)(n); d(n)) \le I(y(\cdot); d(n))$$
holds unconditionally for every filter $s : \mathbb{Z} \to \mathbb{R}$. -/
theorem cancellationMutualInfo_antiNoiseLTI_le_trajectoryMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℤ → ℝ) {n : ℤ}
    (hy : ∀ k : ℤ, Measurable (y k)) (hd : Measurable (d n)) :
    cancellationMutualInfo (antiNoiseLTI s y) d μ n ≤ trajectoryMutualInfo y d μ n := by
  rw [cancellationMutualInfo_apply, trajectoryMutualInfo_apply]
  have heq : antiNoiseLTI s y n =
      (fun g : ℤ → ℝ ↦ ∑' k : ℤ, s k * g (n - k)) ∘ (fun ω (k : ℤ) ↦ y k ω) := by
    ext ω; rw [antiNoiseLTI_apply, ltiFilter_apply]; rfl
  have hid : d n = id ∘ d n := rfl
  rw [heq, hid]
  exact InformationTheory.mutualInfoRV_comp_le
    (measurable_pi_iff.mpr hy).aemeasurable hd.aemeasurable
    (measurable_ltiFilter_eval s n) measurable_id

/-- Single-sample mutual information is always bounded above by trajectory mutual information:
$I(y(n); d(n)) \le I(y(\cdot); d(n))$. -/
theorem cancellationMutualInfo_le_trajectoryMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℤ}
    (hy : ∀ k : ℤ, Measurable (y k)) (hd : Measurable (d n)) :
    cancellationMutualInfo y d μ n ≤ trajectoryMutualInfo y d μ n := by
  rw [cancellationMutualInfo_apply, trajectoryMutualInfo_apply]
  have heq : y n = (fun g : ℤ → ℝ ↦ g n) ∘ (fun ω (k : ℤ) ↦ y k ω) := rfl
  have hid : d n = id ∘ d n := rfl
  rw [heq, hid]
  exact InformationTheory.mutualInfoRV_comp_le
    (measurable_pi_iff.mpr hy).aemeasurable hd.aemeasurable
    (measurable_pi_apply n) measurable_id

/-- Real-valued LTI data processing inequality: when $I(y(\cdot); d(n)) < \infty$,
$I((s * y)(n); d(n)) < \infty$ and
$I((s * y)(n); d(n))_{\mathbb{R}} \le I(y(\cdot); d(n))_{\mathbb{R}}$. -/
theorem cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℤ → ℝ) {n : ℤ}
    (hy : ∀ k : ℤ, Measurable (y k)) (hd : Measurable (d n))
    (hI_top : trajectoryMutualInfo y d μ n ≠ ⊤) :
    cancellationMutualInfo (antiNoiseLTI s y) d μ n ≠ ⊤ ∧
      cancellationMutualInfoReal (antiNoiseLTI s y) d μ n ≤ trajectoryMutualInfoReal y d μ n := by
  have hle := cancellationMutualInfo_antiNoiseLTI_le_trajectoryMutualInfo (μ := μ) s hy hd
  exact ⟨ne_top_of_le_ne_top hI_top hle, ENNReal.toReal_mono hI_top hle⟩

private lemma shannon_exp_processPower_lower_bound_residualErrorLTI {d a : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : Measurable (d 0)) (ha : Measurable (a 0))
    (hd2 : MemLp (d 0) 2 μ) (he2 : MemLp (residualErrorLTI d a 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤) :
    (1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal a d μ 0)) ≤
      processPower (residualErrorLTI d a) μ := by
  rw [← residualError_eq_residualErrorLTI_of_id] at he2 ⊢
  exact shannon_exp_processPower_lower_bound hd ha measurable_id hd2 he2 hH_bot hI_top

private lemma gaussian_exp_processPower_lower_bound_residualErrorLTI {d a : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0} (hd : Measurable (d 0))
    (ha : Measurable (a 0)) (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (he2 : MemLp (residualErrorLTI d a 0) 2 μ) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤) :
    processPower d μ * Real.exp (-2 * cancellationMutualInfoReal a d μ 0) ≤
      processPower (residualErrorLTI d a) μ :=
  gaussian_exp_error_power_lower_bound hd ha measurable_id hgauss hv he2 hI_top

private lemma info_nmse_lower_bound_shannon_residualErrorLTI {d a : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : Measurable (d 0)) (ha : Measurable (a 0))
    (hd2 : MemLp (d 0) 2 μ) (he2 : MemLp (residualErrorLTI d a 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal a d μ 0)) ≤
      nmse (residualErrorLTI d a) d μ :=
  info_nmse_lower_bound_shannon hd ha measurable_id hd2 he2 hH_bot hI_top hpow

private lemma info_nmse_lower_bound_gaussian_exp_residualErrorLTI {d a : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0} (hd : Measurable (d 0))
    (ha : Measurable (a 0)) (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (he2 : MemLp (residualErrorLTI d a 0) 2 μ) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤) :
    Real.exp (-2 * cancellationMutualInfoReal a d μ 0) ≤ nmse (residualErrorLTI d a) d μ :=
  info_nmse_lower_bound_gaussian_exp hd ha measurable_id hgauss hv he2 hI_top

end TrajectoryDPI

/-! ### 2. Unified Residual Error Power and Linear NMSE Lower Bounds (Section 6) -/

section UnifiedErrorPowerAndLinearNMSE

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Unified Shannon Residual Error Power Lower Bound (anti-noise form).**
For any jointly zero-mean WSS pair $(d, y)$ on a probability space with absolutely summable auto-
and cross-correlations, any primary filter $p$, and any $\ell^1$-stable secondary filter $s$ with
$H(d(0)) \ne -\infty$ and $I((s * y)(0); d(0)) < \infty$, the residual error power $\sigma_e^2$ is
at least the maximum of the Shannon entropy-power bound and the uncancelable disturbance power
$\sigma_{d, \mathrm{uncancelable}}^2$. -/
theorem unified_error_power_lower_bound_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤) :
    max ((1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 -
          cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)))
      (uncancelablePower p s d μ) ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ :=
  max_le
    (shannon_exp_processPower_lower_bound_residualErrorLTI hd ha (hdy.1.memLp 0)
      ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top)
    (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs)

/-- **Unified Shannon Residual Error Power Lower Bound (trajectory form).**
Unconditional process-level bound combining the Shannon entropy-power inequality, the LTI data
processing inequality $I((s * y)(0); d(0)) \le I(y(\cdot); d(0))$, and the spectral support
bound. -/
theorem unified_error_power_lower_bound_trajectory_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤) :
    max ((1 / (2 * Real.pi * Real.exp 1)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)))
      (uncancelablePower p s d μ) ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ := by
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_ (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs)
  have hexp :
      Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) ≤
        Real.exp (2 * (disturbanceEntropyReal d μ 0 -
          cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
    (shannon_exp_processPower_lower_bound_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      (hdy.1.memLp 0) ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top)

/-- **Unified Unconditional Gaussian Exponential Residual Error Power Lower Bound
(anti-noise form).** -/
theorem unified_error_power_lower_bound_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤) :
    max (processPower d μ * Real.exp (-2 * cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0))
      (uncancelablePower p s d μ) ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ :=
  max_le
    (gaussian_exp_processPower_lower_bound_residualErrorLTI hd ha hgauss hv
      ((hdy.residualErrorLTI hs).memLp 0) hIa_top)
    (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs)

/-- **Unified Unconditional Gaussian Exponential Residual Error Power Lower Bound
(trajectory form).** -/
theorem unified_error_power_lower_bound_trajectory_gaussian_exp {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤) :
    max (processPower d μ * Real.exp (-2 * trajectoryMutualInfoReal y d μ 0))
      (uncancelablePower p s d μ) ≤
      processPower (residualErrorLTI d (antiNoiseLTI s y)) μ := by
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_ (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs)
  have hexp : Real.exp (-2 * trajectoryMutualInfoReal y d μ 0) ≤
      Real.exp (-2 * cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp (processPower_nonneg d μ)).trans
    (gaussian_exp_processPower_lower_bound_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      hgauss hv ((hdy.residualErrorLTI hs).memLp 0) hIa_top)

/-- **Unified Shannon Linear NMSE Lower Bound (anti-noise form).** -/
theorem unified_nmse_lower_bound_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    max ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 -
          cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)))
      ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ :=
  max_le
    (info_nmse_lower_bound_shannon_residualErrorLTI hd ha (hdy.1.memLp 0)
      ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top hpow)
    (support_based_nmse_lower_bound_integral_ratio hdy hd_sum hy_sum hdy_sum p hs hpow)

/-- **Unified Shannon Linear NMSE Lower Bound (trajectory form).** -/
theorem unified_nmse_lower_bound_trajectory_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    max ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)))
      ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_
    (support_based_nmse_lower_bound_integral_ratio hdy hd_sum hy_sum hdy_sum p hs hpow)
  have hexp :
      Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) ≤
        Real.exp (2 * (disturbanceEntropyReal d μ 0 -
          cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans
    (info_nmse_lower_bound_shannon_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      (hdy.1.memLp 0) ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top hpow)

/-- **Unified Unconditional Gaussian Exponential Linear NMSE Lower Bound (anti-noise form).** -/
theorem unified_nmse_lower_bound_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤) :
    max (Real.exp (-2 * cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0))
      ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hpow : 0 < processPower d μ := by
    rw [processPower_apply, integral_sq_of_map_eq_gaussianReal hd hgauss]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  exact max_le
    (info_nmse_lower_bound_gaussian_exp_residualErrorLTI hd ha hgauss hv
      ((hdy.residualErrorLTI hs).memLp 0) hIa_top)
    (support_based_nmse_lower_bound_integral_ratio hdy hd_sum hy_sum hdy_sum p hs hpow)

/-- **Unified Unconditional Gaussian Exponential Linear NMSE Lower Bound (trajectory form).** -/
theorem unified_nmse_lower_bound_trajectory_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤) :
    max (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0))
      ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hpow : 0 < processPower d μ := by
    rw [processPower_apply, integral_sq_of_map_eq_gaussianReal hd hgauss]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_
    (support_based_nmse_lower_bound_integral_ratio hdy hd_sum hy_sum hdy_sum p hs hpow)
  exact (Real.exp_le_exp.mpr (by linarith)).trans
    (info_nmse_lower_bound_gaussian_exp_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      hgauss hv ((hdy.residualErrorLTI hs).memLp 0) hIa_top)

end UnifiedErrorPowerAndLinearNMSE

end Papers.arxiv_2505_17877
