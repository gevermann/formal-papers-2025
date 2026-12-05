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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2505_17877.DiscreteSupport
public import Papers.arxiv_2505_17877.SupportErrorPSD
public import Papers.arxiv_2505_17877.WSSProcesses
public import Papers.arxiv_2505_17877.WienerKhinchin

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# System Support Constraints and Model-Independent ANC Performance Bounds

This module formalizes the model-independent spectral support lower bounds on Active Noise
Cancellation (ANC) residual error power and Normalized Mean Squared Error (NMSE) from Section 5
(lines 241–273, Lemma 2 and Equations 9–12) of `arXiv:2505.17877v1`, and re-exports
`Papers.arxiv_2505_17877.SupportErrorPSD` and `Papers.arxiv_2505_17877.DiscreteSupport` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.support_based_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_error_second_moment_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_error_power_lower_bound_expanded`:
  Lemma 2 (Equation 10 `\label{eq:support_bound_raw}`) model-independent lower bounds on residual
  error power $\sigma_e^2$ in general disturbance and LTI primary disturbance forms.
- `Papers.arxiv_2505_17877.complex_support_based_error_power_lower_bound`: complex-valued WSS
  version of Lemma 2 matching $\mathbb{E}[|e(n)|^2] \ge \frac{1}{2\pi}
  \int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} S_{dd}(e^{j\omega}) \, d\omega$.
- `Papers.arxiv_2505_17877.support_based_nmse_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_nmse_lower_bound_integral_ratio`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_nmse_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_nmseDB_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_nmseDB_lower_bound`: linear and
  decibel support-based NMSE lower bounds (Equations 11–12 `\label{eq:support-nmse_elaborated}`).

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`, Section 5 (lines 241–273):
- Lemma 2 (`\label{eq:support_bound_raw}`, Equation 10, lines 256–262):
  `support_based_error_power_lower_bound`, `support_based_error_second_moment_lower_bound`,
  `support_based_primaryDisturbance_error_power_lower_bound`,
  `complex_support_based_error_power_lower_bound`.
- Equations (11)–(12) (`\label{eq:support-nmse_elaborated}`, lines 264–272):
  `support_based_nmse_lower_bound`, `support_based_nmse_lower_bound_integral_ratio`,
  `support_based_primaryDisturbance_nmse_lower_bound`, `support_based_nmseDB_lower_bound`,
  `support_based_primaryDisturbance_nmseDB_lower_bound`.

## Formalization notes

None in Section 5. All support-based bounds hold unconditionally for arbitrary jointly zero-mean
WSS processes $(d, y)$ (or $(x, y)$ with $d = p * x$) and $\ell^1$-stable LTI paths.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Support-Based Lower Bounds on Cancellation Error Power and NMSE (Lemma 2, Eqs. 10–12) -/

section SupportBounds

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma intervalIntegral_neg_pi_to_pi_eq_setIntegral_Icc' (f : ℝ → ℝ) :
    (∫ ω in -Real.pi..Real.pi, f ω) = ∫ ω in Set.Icc (-Real.pi) Real.pi, f ω := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc]

/-- **Support-Based Lower Bound on Cancellation Error Power (Lemma 2, general disturbance form).**
For any jointly zero-mean WSS disturbance and controller output pair $(d, y)$ on a probability space
with absolutely summable auto- and cross-correlations, and any $\ell^1$-stable secondary path $s$,
the average power of the residual error $e = d - (s * y)$ is lower bounded by the uncancelable
disturbance power:
$\sigma_e^2 \ge \sigma_{d, \mathrm{uncancelable}}^2 = \frac{1}{2\pi}
\int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} S_{dd}(e^{j\omega}) \, d\omega$. -/
theorem support_based_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) :
    uncancelablePower p s d μ ≤ processPower (residualErrorLTI d (antiNoiseLTI s y)) μ := by
  let e := residualErrorLTI d (antiNoiseLTI s y)
  have he_wss : IsZeroMeanWSS e μ := hdy.residualErrorLTI hs
  have he_sum := summable_abs_autoCorr_residualErrorLTI hdy hd_sum hy_sum hdy_sum hs
  rw [uncancelablePower_apply, wiener_khinchin_processPower he_wss he_sum,
    intervalIntegral_neg_pi_to_pi_eq_setIntegral_Icc']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcongr :
      (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) =
        ∫ ω in uncancelableFreqSet p s, realPSD e μ ω :=
    setIntegral_congr_fun (measurableSet_uncancelableFreqSet p s) fun _ hω ↦
      (realPSD_residualErrorLTI_eq_of_mem_uncancelableFreqSet hdy hd_sum hy_sum hdy_sum hs hω).symm
  rw [hcongr]
  have hint : IntegrableOn (realPSD e μ) (Set.Icc (-Real.pi) Real.pi) volume :=
    (continuous_realPSD he_sum).integrableOn_Icc
  have hnn : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ realPSD e μ ω :=
    ae_of_all _ fun ω ↦ he_wss.realPSD_nonneg he_sum ω
  exact setIntegral_mono_set hint hnn (Eventually.of_forall (uncancelableFreqSet_subset_Icc p s))

/-- **Support-Based Lower Bound on Residual Error Second Moment at Arbitrary Time $n \in
\mathbb{Z}$.** -/
theorem support_based_error_second_moment_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (n : ℤ) :
    uncancelablePower p s d μ ≤ ∫ ω, (residualErrorLTI d (antiNoiseLTI s y) n ω) ^ 2 ∂μ := by
  rw [(hdy.residualErrorLTI hs).integral_sq_eq_processPower n]
  exact support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs

/-- **Complex-Valued WSS Support-Based Lower Bound on Cancellation Error Power (Lemma 2).**
For any jointly zero-mean real WSS disturbance and controller output pair $(d, y)$ on a probability
space with absolutely summable auto- and cross-correlations and any $\ell^1$-stable secondary path
$s$, the expected squared modulus $\mathbb{E}[\|e(n)\|^2]$ of the complexified residual error
$e(n) = d(n) - (s * y)(n)$ satisfies
$\mathbb{E}[\|e(n)\|^2] \ge \frac{1}{2\pi} \int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)}
\mathrm{Re}(S_{dd}(e^{j\omega})) \, d\omega$. -/
theorem complex_support_based_error_power_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (n : ℤ) :
    (1 / (2 * Real.pi)) *
        ∫ ω in uncancelableFreqSet p s, (complexPSD (fun m ω' ↦ (d m ω' : ℂ)) μ ω).re ≤
      ∫ ω, ‖(residualErrorLTI d (antiNoiseLTI s y) n ω : ℂ)‖ ^ 2 ∂μ := by
  have hpsd : (∫ ω in uncancelableFreqSet p s,
      (complexPSD (fun m ω' ↦ (d m ω' : ℂ)) μ ω).re) =
      ∫ ω in uncancelableFreqSet p s, realPSD d μ ω := by
    refine setIntegral_congr_fun (measurableSet_uncancelableFreqSet p s) fun ω _ ↦ ?_
    rw [hdy.1.complexPSD_ofReal ω, realPSD_apply]
  have hnorm : (∫ ω, ‖(residualErrorLTI d (antiNoiseLTI s y) n ω : ℂ)‖ ^ 2 ∂μ) =
      ∫ ω, (residualErrorLTI d (antiNoiseLTI s y) n ω) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hpsd, hnorm, ← uncancelablePower_apply]
  exact support_based_error_second_moment_lower_bound hdy hd_sum hy_sum hdy_sum p hs n

/-- **Support-Based Lower Bound on Cancellation Error Power for LTI Primary Disturbance
$d = p * x$.**
For any jointly zero-mean WSS reference and controller output pair $(x, y)$ on a probability space
with absolutely summable auto- and cross-correlations, and any $\ell^1$-stable primary and secondary
LTI paths $p, s$, $\sigma_{d, \mathrm{uncancelable}}^2 \le \sigma_e^2$. -/
theorem support_based_primaryDisturbance_error_power_lower_bound
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|)) :
    uncancelablePower p s (primaryDisturbance p x) μ ≤
      processPower (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y)) μ :=
  support_based_error_power_lower_bound (hxy.primaryDisturbance_left hp)
    (summable_abs_autoCorr_ltiFilter hxy.1 hx_sum hp) hy_sum
    (summable_abs_crossCorr_primaryDisturbance_left hxy hxy_sum hp) p hs

/-- **Support-Based Lower Bound on Cancellation Error Power in Terms of $|P(e^{j\omega})|^2
S_{xx}(e^{j\omega})$.**
For any jointly zero-mean WSS pair $(x, y)$ on a probability space with absolutely summable auto-
and cross-correlations and $\ell^1$-stable primary and secondary paths $p, s$,
$\frac{1}{2\pi} \int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} |P(e^{j\omega})|^2
S_{xx}(e^{j\omega}) \, d\omega \le \sigma_e^2$. -/
theorem support_based_primaryDisturbance_error_power_lower_bound_expanded
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|)) :
    (1 / (2 * Real.pi)) *
        (∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) ≤
      processPower (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y)) μ := by
  rw [← uncancelablePower_primaryDisturbance_eq hxy.1 hx_sum hp s]
  exact support_based_primaryDisturbance_error_power_lower_bound hxy hx_sum hy_sum hxy_sum hp hs

/-- The ratio $\sigma_{d, \mathrm{uncancelable}}^2 / \sigma_d^2$ equals the ratio of the spectral
integral over $\mathrm{supp}(P) \setminus \mathrm{supp}(S)$ to the full-band spectral integral over
$[-\pi, \pi]$. -/
theorem uncancelablePower_div_processPower_eq_ratio_integrals
    {d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : IsZeroMeanWSS d μ) (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|)) (p s : ℤ → ℝ) :
    uncancelablePower p s d μ / processPower d μ =
      (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) := by
  rw [uncancelablePower_apply, wiener_khinchin_processPower hd hd_sum]
  exact mul_div_mul_left _ _ (one_div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))

/-- **Linear Support-Based NMSE Lower Bound (power ratio form).**
For any jointly zero-mean WSS pair $(d, y)$ on a probability space with absolutely summable auto-
and cross-correlations, positive disturbance power $\sigma_d^2 > 0$, and any $\ell^1$-stable
secondary path $s$, $\sigma_{d, \mathrm{uncancelable}}^2 / \sigma_d^2 \le \mathrm{NMSE}(e, d)$. -/
theorem support_based_nmse_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (hpow : 0 < processPower d μ) :
    uncancelablePower p s d μ / processPower d μ ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  rw [nmse_apply]
  exact div_le_div_of_nonneg_right
    (support_based_error_power_lower_bound hdy hd_sum hy_sum hdy_sum p hs) hpow.le

/-- **Linear Support-Based NMSE Lower Bound (spectral integral ratio form).**
For any jointly zero-mean WSS pair $(d, y)$ on a probability space with absolutely summable auto-
and cross-correlations, positive disturbance power $\sigma_d^2 > 0$, and any $\ell^1$-stable
secondary path $s$,
$\frac{\int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} S_{dd}(e^{j\omega}) \, d\omega}
{\int_{-\pi}^{\pi} S_{dd}(e^{j\omega}) \, d\omega} \le \mathrm{NMSE}(e, d)$. -/
theorem support_based_nmse_lower_bound_integral_ratio {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (hpow : 0 < processPower d μ) :
    (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
        (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) ≤
      nmse (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  rw [← uncancelablePower_div_processPower_eq_ratio_integrals hdy.1 hd_sum p s]
  exact support_based_nmse_lower_bound hdy hd_sum hy_sum hdy_sum p hs hpow

/-- **Linear Support-Based NMSE Lower Bound for LTI Primary Disturbance $d = p * x$.**
When the primary disturbance power $\sigma_d^2$ is strictly positive,
$\frac{\int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \,
d\omega}{\int_{-\pi}^{\pi} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \, d\omega} \le
\mathrm{NMSE}(e, d)$. -/
theorem support_based_primaryDisturbance_nmse_lower_bound
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|))
    (hpow : 0 < processPower (primaryDisturbance p x) μ) :
    (∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) /
        (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) ≤
      nmse (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y))
        (primaryDisturbance p x) μ := by
  have hnum : (∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) =
      ∫ ω in uncancelableFreqSet p s, realPSD (primaryDisturbance p x) μ ω := by
    rw [primaryDisturbance_def]; simp_rw [realPSD_ltiFilter hxy.1 hx_sum hp]
  have hden : (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) =
      ∫ ω in -Real.pi..Real.pi, realPSD (primaryDisturbance p x) μ ω := by
    rw [primaryDisturbance_def]; simp_rw [realPSD_ltiFilter hxy.1 hx_sum hp]
  rw [hnum, hden]
  exact support_based_nmse_lower_bound_integral_ratio (hxy.primaryDisturbance_left hp)
    (summable_abs_autoCorr_ltiFilter hxy.1 hx_sum hp) hy_sum
    (summable_abs_crossCorr_primaryDisturbance_left hxy hxy_sum hp) p hs hpow

/-- **Decibel Support-Based NMSE Lower Bound (general disturbance PSD form).**
When the uncancelable disturbance power $\sigma_{d, \mathrm{uncancelable}}^2$ is strictly positive,
$10 \log_{10} \left( \frac{\int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} S_{dd}(e^{j\omega}) \,
d\omega}{\int_{-\pi}^{\pi} S_{dd}(e^{j\omega}) \, d\omega} \right) \le
\mathrm{NMSE}_{\mathrm{dB}}(e, d)$. -/
theorem support_based_nmseDB_lower_bound {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    (p : ℤ → ℝ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|))
    (hpos : 0 < uncancelablePower p s d μ) :
    10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
          (∫ ω in -Real.pi..Real.pi, realPSD d μ ω)) ≤
      nmseDB (residualErrorLTI d (antiNoiseLTI s y)) d μ := by
  have hd_pos : 0 < processPower d μ :=
    hpos.trans_le (uncancelablePower_le_processPower hdy.1 hd_sum p s)
  have hrat_pos : 0 < (∫ ω in uncancelableFreqSet p s, realPSD d μ ω) /
      (∫ ω in -Real.pi..Real.pi, realPSD d μ ω) := by
    rw [← uncancelablePower_div_processPower_eq_ratio_integrals hdy.1 hd_sum p s]
    exact div_pos hpos hd_pos
  rw [nmseDB_apply, ← toDecibels_apply]
  exact toDecibels_mono hrat_pos
    (support_based_nmse_lower_bound_integral_ratio hdy hd_sum hy_sum hdy_sum p hs hd_pos)

/-- **Decibel Support-Based NMSE Lower Bound for LTI Primary Disturbance $d = p * x$.**
When the uncancelable primary disturbance power is strictly positive,
$10 \log_{10} \left( \frac{\int_{\mathrm{supp}(P) \setminus \mathrm{supp}(S)} |P(e^{j\omega})|^2
S_{xx}(e^{j\omega}) \, d\omega}{\int_{-\pi}^{\pi} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \,
d\omega} \right) \le \mathrm{NMSE}_{\mathrm{dB}}(e, d)$. -/
theorem support_based_primaryDisturbance_nmseDB_lower_bound
    {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hx_sum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|))
    {p s : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (hs : Summable (fun k : ℤ ↦ |s k|))
    (hpos : 0 < uncancelablePower p s (primaryDisturbance p x) μ) :
    10 * Real.logb 10
        ((∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) /
          (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω)) ≤
      nmseDB (residualErrorLTI (primaryDisturbance p x) (antiNoiseLTI s y))
        (primaryDisturbance p x) μ := by
  have hnum : (∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) =
      ∫ ω in uncancelableFreqSet p s, realPSD (primaryDisturbance p x) μ ω := by
    rw [primaryDisturbance_def]; simp_rw [realPSD_ltiFilter hxy.1 hx_sum hp]
  have hden : (∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω) =
      ∫ ω in -Real.pi..Real.pi, realPSD (primaryDisturbance p x) μ ω := by
    rw [primaryDisturbance_def]; simp_rw [realPSD_ltiFilter hxy.1 hx_sum hp]
  rw [hnum, hden]
  exact support_based_nmseDB_lower_bound (hxy.primaryDisturbance_left hp)
    (summable_abs_autoCorr_ltiFilter hxy.1 hx_sum hp) hy_sum
    (summable_abs_crossCorr_primaryDisturbance_left hxy hxy_sum hp) p hs hpos

end SupportBounds

end Papers.arxiv_2505_17877
