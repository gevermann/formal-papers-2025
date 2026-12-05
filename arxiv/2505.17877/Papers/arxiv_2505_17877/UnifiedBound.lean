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
public import Papers.arxiv_2505_17877.UnifiedPowerNMSE

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Unified Active Noise Cancellation Performance Bound

This module formalizes the unconditional Shannon and Gaussian-exponential decibel counterparts of
Section 6 (lines 274–286, Theorem 2 and Equation 13 `\label{eq:unified_bound}`) of
`arXiv:2505.17877v1` under standard Lean axioms, and re-exports
`Papers.arxiv_2505_17877.UnifiedPowerNMSE` and `Papers.arxiv_2505_17877.DiscreteUnifiedBound`.

Because an LTI secondary path $a(n) = (s * y)(n)$ depends on the entire trajectory
$y(\cdot) = (y(k))_{k \in \mathbb{Z}}$ rather than solely on the contemporaneous sample $y(n)$,
the data processing inequality relates the anti-noise mutual information
$I((s * y)(n); d(n))$ unconditionally to the process-level trajectory mutual information
`trajectoryMutualInfo y d μ n` $= I(y(\cdot); d(n))$ rather than to the single-sample marginal
mutual information $I(y(n); d(n))$ (which can vanish for a pure delay filter $s(k) = \delta_{k,1}$,
as shown in `Papers.arxiv_2505_17877.Counterexamples`).

## Main declarations

- `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_shannon`,
  `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_trajectory_shannon`,
  `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_gaussian_exp`,
  `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_trajectory_gaussian_exp`,
  `Papers.arxiv_2505_17877.unified_primaryDisturbance_nmseDB_lower_bound_trajectory_shannon`,
  `Papers.arxiv_2505_17877.unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp`,
  `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_antiNoiseWithSpeaker_shannon`,
  `Papers.arxiv_2505_17877.unified_nmseDB_lower_bound_antiNoiseWithSpeaker_gaussian_exp`:
  unconditional Shannon and Gaussian-exponential unified lower bounds on $\mathrm{NMSE}$ in
  decibels.
- `Papers.arxiv_2505_17877.exists_zero_var_nmseDB_totalization_gap`: formal proof that
  non-degeneracy ($v \ne 0$) is mathematically indispensable because at $v = 0$ totalized division
  yields $\mathrm{NMSE} = 0 / 0 = 0 < 1 = \exp(-2I)$.
- Re-exported from `Papers.arxiv_2505_17877.UnifiedPowerNMSE` and
  `Papers.arxiv_2505_17877.DiscreteUnifiedBound`:
  `trajectoryMutualInfo`, `trajectoryMutualInfoReal`,
  `cancellationMutualInfo_antiNoiseLTI_le_trajectoryMutualInfo`,
  `unified_error_power_lower_bound_*`, `unified_nmse_lower_bound_*`, `discreteUnifiedBoundDB`,
  `exists_nontrivial_discrete_support_and_unified_witness`, and
  `exists_nontrivial_dftMagnitude_support_and_unified_witness`.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`, Section 6 (lines 274–286),
Theorem 2 and Equation (13).

## Formalization notes

The literal $1 - I/H$ forms of Theorem 2 / Equation (13) are Case-2
refuted in `Papers.arxiv_2505_17877.Counterexamples` (see `Papers/arxiv_2505_17877/README.md`).
In the unconditional Gaussian-exponential unified bounds, `hd : Measurable (d 0)` is required for
`integral_map` and Gaussian entropy-power; `hy : ∀ k, Measurable (y k)` is required for trajectory
measurability and the LTI data processing inequality; `hgauss : μ.map (d 0) = gaussianReal 0 v`
establishes Gaussianity; `hI_top` ensures finite mutual information; `hpos` ensures positivity of
the spectral ratio inside $10 \log_{10}$; and `hv : v ≠ 0` is strictly necessary because at $v = 0$,
$d(0) = 0$ a.e., totalizing $\mathrm{NMSE} = 0/0 = 0 < 1 = \exp(-2I)$ (proved in
`exists_zero_var_nmseDB_totalization_gap`).
-/

public section

open ComplexConjugate Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

private lemma info_nmseDB_lower_bound_shannon_residualErrorLTI {Ω : Type*} [MeasurableSpace Ω]
    {d a : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hd : Measurable (d 0))
    (ha : Measurable (a 0)) (hd2 : MemLp (d 0) 2 μ)
    (he2 : MemLp (residualErrorLTI d a 0) 2 μ)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤)
    (hpow : 0 < processPower d μ) :
    toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - cancellationMutualInfoReal a d μ 0))) ≤
      nmseDB (residualErrorLTI d a) d μ := by
  rw [← residualError_eq_residualErrorLTI_of_id]
  exact info_nmseDB_lower_bound_shannon hd ha measurable_id hd2 he2 hH_bot hI_top hpow

private lemma info_nmseDB_lower_bound_gaussian_exp_residualErrorLTI {Ω : Type*} [MeasurableSpace Ω]
    {d a : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {v : ℝ≥0} (hd : Measurable (d 0))
    (ha : Measurable (a 0)) (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (he2 : MemLp (residualErrorLTI d a 0) 2 μ) (hI_top : cancellationMutualInfo a d μ 0 ≠ ⊤) :
    toDecibels (Real.exp (-2 * cancellationMutualInfoReal a d μ 0)) ≤
      nmseDB (residualErrorLTI d a) d μ := by
  rw [← residualError_eq_residualErrorLTI_of_id]
  exact info_nmseDB_lower_bound_gaussian_exp hd ha measurable_id hgauss hv he2 hI_top

/-! ### 1. Unified Lower Bound on NMSE in Decibels (Theorem 2, Eq. 13) -/

section UnifiedDecibelBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Unconditional Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$
(anti-noise form).** -/
theorem unified_nmseDB_lower_bound_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 -
          cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0))))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hpow : 0 < processPower d μ :=
    hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  exact max_le
    (info_nmseDB_lower_bound_shannon_residualErrorLTI hd ha (hdy.1.memLp 0)
      ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top hpow)
    (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)

/-- **Unconditional Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$
(trajectory form).** -/
theorem unified_nmseDB_lower_bound_trajectory_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0))))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  have hpow : 0 < processPower d μ :=
    hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  refine max_le ?_ (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)
  have harg_pos :
      0 < (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) := by
    positivity
  have hmono :
      (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
          Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) ≤
        (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
          Real.exp (2 * (disturbanceEntropyReal d μ 0 -
            cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  exact (toDecibels_mono harg_pos hmono).trans
    (info_nmseDB_lower_bound_shannon_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      (hdy.1.memLp 0) ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top hpow)

/-- **Unconditional Gaussian Exponential Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$
(anti-noise form).** -/
theorem unified_nmseDB_lower_bound_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (ha : Measurable (antiNoiseLTI s y 0))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hIa_top : cancellationMutualInfo (antiNoiseLTI s y) d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels (Real.exp (-2 * cancellationMutualInfoReal (antiNoiseLTI s y) d μ 0)))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ :=
  max_le
    (info_nmseDB_lower_bound_gaussian_exp_residualErrorLTI hd ha hgauss hv
      ((hdy.residualErrorLTI hs).memLp 0) hIa_top)
    (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)

/-- **Unconditional Gaussian Exponential Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$
(trajectory form).** -/
theorem unified_nmseDB_lower_bound_trajectory_gaussian_exp {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_ (support_based_nmseDB_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpos)
  exact (toDecibels_mono (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))).trans
    (info_nmseDB_lower_bound_gaussian_exp_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      hgauss hv ((hdy.residualErrorLTI hs).memLp 0) hIa_top)

/-- **Unconditional Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$ for LTI
Primary Disturbance $d = p * x$ (trajectory form).** -/
theorem unified_primaryDisturbance_nmseDB_lower_bound_trajectory_shannon
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (primaryDisturbance p x 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hH_bot : disturbanceEntropy (primaryDisturbance p x) μ 0 ≠ ⊥)
    (hI_top : trajectoryMutualInfo y (primaryDisturbance p x) μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s (primaryDisturbance p x) μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower (primaryDisturbance p x) μ)) *
        Real.exp (2 * (disturbanceEntropyReal (primaryDisturbance p x) μ 0 -
          trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0))))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) /
          (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω))) ≤
      nmseDB (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y))
        (primaryDisturbance p x) μ := by
  have hdy : IsJointlyZeroMeanWSS (primaryDisturbance p x) y μ := hxy.primaryDisturbance_left hp
  have hd_sum : Summable (fun τ : ℤ ↦ |autoCorr (primaryDisturbance p x) μ τ|) :=
    summable_abs_autoCorr_ltiFilter hxy.1 hx_sum hp
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  have hpow : 0 < processPower (primaryDisturbance p x) μ :=
    hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  refine max_le ?_
    (support_based_primaryDisturbance_nmseDB_lower_bound hxy hx_sum hy_sum hxy_sum hp hs hpos)
  have harg_pos :
      0 < (1 / (2 * Real.pi * Real.exp 1 * processPower (primaryDisturbance p x) μ)) *
        Real.exp (2 * (disturbanceEntropyReal (primaryDisturbance p x) μ 0 -
          trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0)) := by
    positivity
  have hmono :
      (1 / (2 * Real.pi * Real.exp 1 * processPower (primaryDisturbance p x) μ)) *
          Real.exp (2 * (disturbanceEntropyReal (primaryDisturbance p x) μ 0 -
            trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0)) ≤
        (1 / (2 * Real.pi * Real.exp 1 * processPower (primaryDisturbance p x) μ)) *
          Real.exp (2 * (disturbanceEntropyReal (primaryDisturbance p x) μ 0 -
            cancellationMutualInfoReal (antiNoiseLTI s y) (primaryDisturbance p x) μ 0)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  exact (toDecibels_mono harg_pos hmono).trans
    (info_nmseDB_lower_bound_shannon_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      (hdy.1.memLp 0) ((hdy.residualErrorLTI hs).memLp 0) hH_bot hIa_top hpow)

/-- **Unconditional Gaussian Exponential Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$ for
LTI Primary Disturbance $d = p * x$ (trajectory form).** -/
theorem unified_primaryDisturbance_nmseDB_lower_bound_trajectory_gaussian_exp
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (primaryDisturbance p x 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hgauss : μ.map (primaryDisturbance p x 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y (primaryDisturbance p x) μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s (primaryDisturbance p x) μ) :
    max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y (primaryDisturbance p x) μ 0)))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) /
          (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω))) ≤
      nmseDB (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y))
        (primaryDisturbance p x) μ := by
  have hdy : IsJointlyZeroMeanWSS (primaryDisturbance p x) y μ := hxy.primaryDisturbance_left hp
  obtain ⟨hIa_top, hI_le⟩ :=
    cancellationMutualInfoReal_antiNoiseLTI_le_trajectoryMutualInfoReal s hy hd hI_top
  refine max_le ?_
    (support_based_primaryDisturbance_nmseDB_lower_bound hxy hx_sum hy_sum hxy_sum hp hs hpos)
  exact (toDecibels_mono (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))).trans
    (info_nmseDB_lower_bound_gaussian_exp_residualErrorLTI hd (measurable_antiNoiseLTI s hy 0)
      hgauss hv ((hdy.residualErrorLTI hs).memLp 0) hIa_top)

omit [MeasurableSpace Ω] in
/-- The loudspeaker-transformed LTI secondary path $a(n) = (s * f_{\mathrm{LS}}(y))(n)$ coincides
with `antiNoiseLTI s (fun n ω ↦ fLS (y n ω))`. -/
theorem antiNoiseWithSpeaker_eq_antiNoiseLTI (s : ℤ → ℝ) (fLS : ℝ → ℝ) (y : ℤ → Ω → ℝ) :
    antiNoiseWithSpeaker s fLS y = antiNoiseLTI s (fun n ω ↦ fLS (y n ω)) :=
  rfl

omit [MeasurableSpace Ω] in
/-- For an ideal linear loudspeaker $f_{\mathrm{LS}} = \mathrm{id}$, `antiNoiseWithSpeaker` reduces
to `antiNoiseLTI`. -/
theorem antiNoiseWithSpeaker_id (s : ℤ → ℝ) (y : ℤ → Ω → ℝ) :
    antiNoiseWithSpeaker s id y = antiNoiseLTI s y :=
  rfl

/-- If the loudspeaker map $f_{\mathrm{LS}}$ is Borel-measurable and every sample $y(k)$ is
measurable, then every sample of $a(n) = (s * f_{\mathrm{LS}}(y))(n)$ is measurable. -/
theorem measurable_antiNoiseWithSpeaker (s : ℤ → ℝ) {fLS : ℝ → ℝ} (hfLS : Measurable fLS)
    {y : ℤ → Ω → ℝ} (hy : ∀ k : ℤ, Measurable (y k)) (n : ℤ) :
    Measurable (antiNoiseWithSpeaker s fLS y n) := by
  rw [antiNoiseWithSpeaker_eq_antiNoiseLTI]
  exact measurable_antiNoiseLTI s (fun k ↦ hfLS.comp (hy k)) n

/-- **Data Processing Inequality for Loudspeaker + LTI Secondary Paths.**
Because $(s * f_{\mathrm{LS}}(y))(n)$ is a measurable function of the controller trajectory
$y(\cdot)$,
$$I((s * f_{\mathrm{LS}}(y))(n); d(n)) \le I(y(\cdot); d(n))$$
holds unconditionally for every filter $s : \mathbb{Z} \to \mathbb{R}$ and measurable loudspeaker
map $f_{\mathrm{LS}} : \mathbb{R} \to \mathbb{R}$. -/
theorem cancellationMutualInfo_antiNoiseWithSpeaker_le_trajectoryMutualInfo {y d : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : ℤ → ℝ) {fLS : ℝ → ℝ} (hfLS : Measurable fLS)
    {n : ℤ} (hy : ∀ k : ℤ, Measurable (y k)) (hd : Measurable (d n)) :
    cancellationMutualInfo (antiNoiseWithSpeaker s fLS y) d μ n ≤ trajectoryMutualInfo y d μ n := by
  rw [cancellationMutualInfo_apply, trajectoryMutualInfo_apply]
  have heq : antiNoiseWithSpeaker s fLS y n =
      (fun g : ℤ → ℝ ↦ ∑' k : ℤ, s k * fLS (g (n - k))) ∘ (fun ω (k : ℤ) ↦ y k ω) := by
    ext ω; rw [antiNoiseWithSpeaker_apply, ltiFilter_apply]; rfl
  have hid : d n = id ∘ d n := rfl
  have hmeas : Measurable (fun g : ℤ → ℝ ↦ ∑' k : ℤ, s k * fLS (g (n - k))) :=
    Measurable.tsum fun k ↦ measurable_const.mul (hfLS.comp (measurable_pi_apply (n - k)))
  rw [heq, hid]
  exact InformationTheory.mutualInfoRV_comp_le
    (measurable_pi_iff.mpr hy).aemeasurable hd.aemeasurable hmeas measurable_id

/-- **Unconditional Shannon Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$ with Loudspeaker
Map $f_{\mathrm{LS}}$ and LTI Secondary Path $s$ (trajectory form).** -/
theorem unified_nmseDB_lower_bound_antiNoiseWithSpeaker_shannon {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {fLS : ℝ → ℝ}
    (hdy : IsJointlyZeroMeanWSS d (fun n ω ↦ fLS (y n ω)) μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr (fun n ω ↦ fLS (y n ω)) μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d (fun n ω ↦ fLS (y n ω)) μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hfLS : Measurable fLS)
    (hH_bot : disturbanceEntropy d μ 0 ≠ ⊥)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels ((1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0))))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseWithSpeaker s fLS y)) d μ := by
  have hle := cancellationMutualInfo_antiNoiseWithSpeaker_le_trajectoryMutualInfo
    (μ := μ) s hfLS hy hd
  have hIa_top : cancellationMutualInfo (antiNoiseWithSpeaker s fLS y) d μ 0 ≠ ⊤ :=
    ne_top_of_le_ne_top hI_top hle
  have hIa_le :
      cancellationMutualInfoReal (antiNoiseWithSpeaker s fLS y) d μ 0 ≤
        trajectoryMutualInfoReal y d μ 0 :=
    ENNReal.toReal_mono hI_top hle
  have hpow : 0 < processPower d μ :=
    hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  have hbase := unified_nmseDB_lower_bound_shannon hdy hd_sum hy_sum hdy_sum p hs hd
    (measurable_antiNoiseWithSpeaker s hfLS hy 0) hH_bot hIa_top hpos
  refine max_le ?_ (le_trans (le_max_right _ _) hbase)
  have harg_pos :
      0 < (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
        Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) := by
    positivity
  have hmono :
      (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
          Real.exp (2 * (disturbanceEntropyReal d μ 0 - trajectoryMutualInfoReal y d μ 0)) ≤
        (1 / (2 * Real.pi * Real.exp 1 * processPower d μ)) *
          Real.exp (2 * (disturbanceEntropyReal d μ 0 -
            cancellationMutualInfoReal (antiNoiseWithSpeaker s fLS y) d μ 0)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  exact (toDecibels_mono harg_pos hmono).trans (le_trans (le_max_left _ _) hbase)

/-- **Unconditional Gaussian Exponential Unified Lower Bound on $\mathrm{NMSE}_{\mathrm{dB}}$
with Loudspeaker Map $f_{\mathrm{LS}}$ and LTI Secondary Path $s$ (trajectory form).** -/
theorem unified_nmseDB_lower_bound_antiNoiseWithSpeaker_gaussian_exp {d y : ℤ → Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {fLS : ℝ → ℝ}
    (hdy : IsJointlyZeroMeanWSS d (fun n ω ↦ fLS (y n ω)) μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr (fun n ω ↦ fLS (y n ω)) μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d (fun n ω ↦ fLS (y n ω)) μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    {v : ℝ≥0} (hd : Measurable (d 0)) (hy : ∀ k : ℤ, Measurable (y k))
    (hfLS : Measurable fLS)
    (hgauss : μ.map (d 0) = gaussianReal 0 v) (hv : v ≠ 0)
    (hI_top : trajectoryMutualInfo y d μ 0 ≠ ⊤)
    (hpos : 0 < uncancelablePower p s d μ) :
    max (toDecibels (Real.exp (-2 * trajectoryMutualInfoReal y d μ 0)))
      (10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω))) ≤
      nmseDB (residualErrorLTI d (antiNoiseWithSpeaker s fLS y)) d μ := by
  have hle := cancellationMutualInfo_antiNoiseWithSpeaker_le_trajectoryMutualInfo
    (μ := μ) s hfLS hy hd
  have hIa_top : cancellationMutualInfo (antiNoiseWithSpeaker s fLS y) d μ 0 ≠ ⊤ :=
    ne_top_of_le_ne_top hI_top hle
  have hIa_le :
      cancellationMutualInfoReal (antiNoiseWithSpeaker s fLS y) d μ 0 ≤
        trajectoryMutualInfoReal y d μ 0 :=
    ENNReal.toReal_mono hI_top hle
  have hbase := unified_nmseDB_lower_bound_gaussian_exp hdy hd_sum hy_sum hdy_sum p hs hd
    (measurable_antiNoiseWithSpeaker s hfLS hy 0) hgauss hv hIa_top hpos
  refine max_le ?_ (le_trans (le_max_right _ _) hbase)
  have hmono :
      Real.exp (-2 * trajectoryMutualInfoReal y d μ 0) ≤
        Real.exp (-2 * cancellationMutualInfoReal (antiNoiseWithSpeaker s fLS y) d μ 0) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (toDecibels_mono (Real.exp_pos _) hmono).trans (le_trans (le_max_left _ _) hbase)

/-- **Non-Degeneracy Necessity (`hv : v ≠ 0`) under Totalized Division.**
When $v = 0$, the degenerate Gaussian law $\mathcal{N}(0, 0) = \delta_0$ gives $d(0) = 0$ a.e.
and totalized division $\mathrm{NMSE} = 0 / 0 = 0$ (so $\mathrm{NMSE}_{\mathrm{dB}} =
10\log_{10}(0) = 0$), whereas for zero mutual information $\exp(-2I) = 1 > 0$ (linear scale).
Thus `hv : v ≠ 0` is mathematically indispensable for the linear NMSE bound
`unified_nmse_lower_bound_trajectory_gaussian_exp` (and `hpos` / `hv` for the dB bounds). -/
theorem exists_zero_var_nmseDB_totalization_gap :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (d y : ℤ → Unit → ℝ) (p s : ℤ → ℝ),
      IsJointlyZeroMeanWSS d y μ ∧
        Summable (fun τ : ℤ ↦ |autoCorr d μ τ|) ∧
        Summable (fun τ : ℤ ↦ |autoCorr y μ τ|) ∧
        Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|) ∧
        Summable (fun k : ℤ ↦ |p k|) ∧ Summable (fun k : ℤ ↦ |s k|) ∧
        Measurable (d 0) ∧ (∀ k : ℤ, Measurable (y k)) ∧
        μ.map (d 0) = gaussianReal 0 0 ∧
        trajectoryMutualInfo y d μ 0 ≠ ⊤ ∧
        nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ = 0 ∧
        Real.exp (-2 * trajectoryMutualInfoReal y d μ 0) = 1 ∧
        nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ <
          Real.exp (-2 * trajectoryMutualInfoReal y d μ 0) := by
  let μ : Measure Unit := Measure.dirac ()
  let d : ℤ → Unit → ℝ := 0
  let y : ℤ → Unit → ℝ := 0
  let p : ℤ → ℝ := 0
  let s : ℤ → ℝ := 0
  have hd_wss : IsZeroMeanWSS d μ := by
    refine ⟨⟨fun _ ↦ MemLp.zero, fun _ ↦ by simp [d], fun _ _ ↦ by simp [d]⟩,
      fun _ ↦ by simp [d]⟩
  have hdy : IsJointlyZeroMeanWSS d y μ :=
    ⟨hd_wss, hd_wss, fun _ _ ↦ by simp [d, y]⟩
  have hmap : μ.map (d 0) = gaussianReal 0 0 := by
    change (Measure.dirac ()).map (0 : Unit → ℝ) = gaussianReal 0 0
    rw [Measure.map_dirac' (f := (0 : Unit → ℝ)) measurable_zero, gaussianReal_zero_var]; rfl
  have hI0 : trajectoryMutualInfo y d μ 0 = 0 := by
    rw [trajectoryMutualInfo_apply]
    change InformationTheory.mutualInfoRV (fun _ : Unit ↦ (0 : ℤ → ℝ)) (0 : Unit → ℝ) μ = 0
    rw [InformationTheory.mutualInfoRV_eq_zero_iff_indepFun
      measurable_const.aemeasurable measurable_zero.aemeasurable]
    exact ProbabilityTheory.indepFun_const_left (0 : ℤ → ℝ) (0 : Unit → ℝ)
  have hnmse : nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ = 0 := by
    simp [nmse_apply, processPower_apply, d]
  have hexp : Real.exp (-2 * trajectoryMutualInfoReal y d μ 0) = 1 := by
    rw [trajectoryMutualInfoReal_apply, hI0, ENNReal.toReal_zero, mul_zero, Real.exp_zero]
  refine ⟨μ, inferInstance, d, y, p, s, hdy, by simp [d], by simp [y], by simp [d, y],
    by simp [p], by simp [s], measurable_zero, fun _ ↦ measurable_zero, hmap,
    hI0 ▸ ENNReal.zero_ne_top, hnmse, hexp, by linarith⟩

end UnifiedDecibelBounds

end Papers.arxiv_2505_17877
