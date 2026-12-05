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

public import PaperLib.Statistics.TimeSeries.Cyclostationary
public import PaperLib.Statistics.TimeSeries.PolyphaseFilter
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2505_17877.DiscreteSupport
public import Papers.arxiv_2505_17877.WienerKhinchin

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# System Support Constraints and Model-Independent ANC Performance Bounds

This module formalizes the frequency-domain support analysis and model-independent lower bounds on
Active Noise Cancellation (ANC) residual error power and Normalized Mean Squared Error (NMSE) from
Section 5 (lines 241–273, Lemma 2 and Equations 9–12) of `arXiv:2505.17877v1`, and re-exports the
Appendix A.2 discrete FFT support metrics from `Papers.arxiv_2505_17877.DiscreteSupport`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17877.freqSupport`, `Papers.arxiv_2505_17877.uncancelableFreqSet`,
  `Papers.arxiv_2505_17877.uncancelablePower`: frequency support
  $\mathrm{supp}(H) = \{\omega \in [-\pi, \pi] \mid H(e^{j\omega}) \ne 0\}$, uncancelable frequency
  region $\Omega_{\mathrm{uncancelable}} = \mathrm{supp}(P) \setminus \mathrm{supp}(S)$, and
  uncancelable disturbance power $\sigma_{d, \mathrm{uncancelable}}^2$.
- `Papers.arxiv_2505_17877.uncancelablePower_primaryDisturbance_eq`: spectral representation
  $\sigma_{d, \mathrm{uncancelable}}^2 = \frac{1}{2\pi} \int_{\Omega_{\mathrm{uncancelable}}}
  |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \, d\omega$.
- `Papers.arxiv_2505_17877.IsJointlyZeroMeanWSS.residualErrorLTI`,
  `Papers.arxiv_2505_17877.powerSpectralDensity_residualErrorLTI`,
  `Papers.arxiv_2505_17877.realPSD_residualErrorLTI_eq_of_freqResponse_eq_zero`,
  `Papers.arxiv_2505_17877.realPSD_residualErrorLTI_eq_of_mem_uncancelableFreqSet`: closure of
  zero-mean WSS processes under LTI residual error formation, full cross-spectral PSD decomposition
  of $e(n) = d(n) - (s * y)(n)$, and invariance $S_{ee}(e^{j\omega}) = S_{dd}(e^{j\omega})$ on the
  uncancelable frequency set where $S(e^{j\omega}) = 0$.
- `Papers.arxiv_2505_17877.support_based_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_error_power_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_nmse_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_nmseDB_lower_bound`,
  `Papers.arxiv_2505_17877.support_based_primaryDisturbance_nmseDB_lower_bound`,
  `Papers.arxiv_2505_17877.complex_support_based_error_power_lower_bound`: model-independent
  support-based lower bounds on residual error power $\sigma_e^2$ (real and complex WSS forms),
  linear $\mathrm{NMSE}$, and decibel $\mathrm{NMSE}_{\mathrm{dB}}$.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`:
- Section 5 (lines 245–254), Equation (9): frequency support $\mathrm{supp}(P)$, $\mathrm{supp}(S)$,
  uncancelable frequency region $\Omega_{\mathrm{uncancelable}}$, and uncancelable disturbance power
  (`freqSupport`, `uncancelableFreqSet`, `uncancelablePower`,
  `uncancelablePower_primaryDisturbance_eq`).
- Section 5, Lemma 2 (`\label{eq:support_bound_raw}`, Equation 10, lines 256–262): Support-Based
  Bound on Cancellation Error (`support_based_error_power_lower_bound`,
  `support_based_error_second_moment_lower_bound`,
  `support_based_primaryDisturbance_error_power_lower_bound`,
  `complex_support_based_error_power_lower_bound`).
- Section 5, Equations (11)–(12) (`\label{eq:support-nmse_elaborated}`, lines 264–272): linear and
  decibel support-based NMSE lower bounds (`support_based_nmse_lower_bound`,
  `support_based_nmse_lower_bound_integral_ratio`, `support_based_nmseDB_lower_bound`,
  `support_based_primaryDisturbance_nmseDB_lower_bound`).

## Formalization notes

None in Section 5. All support-based bounds hold unconditionally for arbitrary jointly zero-mean
WSS processes $(d, y)$ (or $(x, y)$ with $d = p * x$) and $\ell^1$-stable LTI paths.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Frequency Support, Uncancelable Frequency Set, and Uncancelable Disturbance Power -/

section FrequencySupport

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Discrete-Time Fourier Transform $\omega \mapsto \mathcal{F}\{r\}(\omega)$ of any real
sequence $r : \mathbb{Z} \to \mathbb{R}$ is Borel-measurable. -/
@[fun_prop]
theorem measurable_dtft (r : ℤ → ℝ) : Measurable (dtft r) := by
  rw [dtft_def]; fun_prop

/-- The frequency response $\omega \mapsto H(e^{j\omega})$ of any discrete-time LTI filter
$h : \mathbb{Z} \to \mathbb{R}$ is Borel-measurable. -/
@[fun_prop]
theorem measurable_freqResponse (h : ℤ → ℝ) : Measurable (freqResponse h) :=
  measurable_dtft h

/-- Frequency support $\mathrm{supp}(H) = \{\omega \in [-\pi, \pi] \mid H(e^{j\omega}) \ne 0\}$ of a
discrete-time LTI filter $h : \mathbb{Z} \to \mathbb{R}$ on the fundamental frequency interval
$[-\pi, \pi]$. -/
@[expose] def freqSupport (h : ℤ → ℝ) : Set ℝ :=
  {ω ∈ Set.Icc (-Real.pi) Real.pi | freqResponse h ω ≠ 0}

/-- Definitional equality for `freqSupport`. -/
lemma freqSupport_def (h : ℤ → ℝ) :
    freqSupport h = {ω ∈ Set.Icc (-Real.pi) Real.pi | freqResponse h ω ≠ 0} := rfl

/-- Membership characterization for `freqSupport`. -/
@[simp, grind =]
lemma mem_freqSupport_iff {h : ℤ → ℝ} {ω : ℝ} :
    ω ∈ freqSupport h ↔ ω ∈ Set.Icc (-Real.pi) Real.pi ∧ freqResponse h ω ≠ 0 := Iff.rfl

/-- The frequency support of any filter is contained in $[-\pi, \pi]$. -/
theorem freqSupport_subset_Icc (h : ℤ → ℝ) : freqSupport h ⊆ Set.Icc (-Real.pi) Real.pi :=
  fun _ hω ↦ hω.1

/-- At any frequency in `freqSupport h`, the frequency response $H(e^{j\omega})$ is nonzero. -/
theorem freqResponse_ne_zero_of_mem_freqSupport {h : ℤ → ℝ} {ω : ℝ} (hω : ω ∈ freqSupport h) :
    freqResponse h ω ≠ 0 := hω.2

/-- At any frequency in $[-\pi, \pi]$ outside `freqSupport h`, the frequency response
$H(e^{j\omega})$ vanishes. -/
theorem freqResponse_eq_zero_of_mem_Icc_of_notMem_freqSupport {h : ℤ → ℝ} {ω : ℝ}
    (hIcc : ω ∈ Set.Icc (-Real.pi) Real.pi) (hnot : ω ∉ freqSupport h) :
    freqResponse h ω = 0 := by
  by_contra hne; exact hnot ⟨hIcc, hne⟩

/-- For any discrete-time LTI filter $h : \mathbb{Z} \to \mathbb{R}$, `freqSupport h` is a
Borel-measurable subset of $\mathbb{R}$. -/
theorem measurableSet_freqSupport (h : ℤ → ℝ) : MeasurableSet (freqSupport h) := by
  have heq : freqSupport h = Set.Icc (-Real.pi) Real.pi ∩ (freqResponse h) ⁻¹' ({0} : Set ℂ)ᶜ := by
    ext ω; simp [freqSupport]
  rw [heq]
  exact measurableSet_Icc.inter (measurable_freqResponse h isOpen_compl_singleton.measurableSet)

/-- Uncancelable frequency region
$\Omega_{\mathrm{uncancelable}} = \mathrm{supp}(P) \setminus \mathrm{supp}(S)$ where the primary
path $p$ has non-zero frequency response while the secondary path $s$ has zero response. -/
@[expose] def uncancelableFreqSet (p s : ℤ → ℝ) : Set ℝ :=
  freqSupport p \ freqSupport s

/-- Definitional equality for `uncancelableFreqSet`. -/
lemma uncancelableFreqSet_def (p s : ℤ → ℝ) :
    uncancelableFreqSet p s = freqSupport p \ freqSupport s := rfl

/-- Membership characterization for `uncancelableFreqSet`. -/
@[simp, grind =]
lemma mem_uncancelableFreqSet_iff {p s : ℤ → ℝ} {ω : ℝ} :
    ω ∈ uncancelableFreqSet p s ↔ ω ∈ freqSupport p ∧ ω ∉ freqSupport s := Iff.rfl

/-- The uncancelable frequency set is a subset of the primary path frequency support. -/
theorem uncancelableFreqSet_subset_freqSupport (p s : ℤ → ℝ) :
    uncancelableFreqSet p s ⊆ freqSupport p := Set.sdiff_subset

/-- The uncancelable frequency set is contained in $[-\pi, \pi]$. -/
theorem uncancelableFreqSet_subset_Icc (p s : ℤ → ℝ) :
    uncancelableFreqSet p s ⊆ Set.Icc (-Real.pi) Real.pi :=
  (uncancelableFreqSet_subset_freqSupport p s).trans (freqSupport_subset_Icc p)

/-- The uncancelable frequency set is contained in $[-\pi, \pi] \setminus \mathrm{supp}(S)$. -/
theorem uncancelableFreqSet_subset_Icc_diff_freqSupport (p s : ℤ → ℝ) :
    uncancelableFreqSet p s ⊆ Set.Icc (-Real.pi) Real.pi \ freqSupport s :=
  Set.sdiff_subset_sdiff_left (freqSupport_subset_Icc p)

/-- At every frequency in `uncancelableFreqSet p s`, the primary path response is non-zero. -/
theorem freqResponse_primary_ne_zero_of_mem_uncancelableFreqSet {p s : ℤ → ℝ} {ω : ℝ}
    (hω : ω ∈ uncancelableFreqSet p s) : freqResponse p ω ≠ 0 := hω.1.2

/-- At every frequency in `uncancelableFreqSet p s`, the secondary path response vanishes:
$S(e^{j\omega}) = 0$. -/
theorem freqResponse_eq_zero_of_mem_uncancelableFreqSet {p s : ℤ → ℝ} {ω : ℝ}
    (hω : ω ∈ uncancelableFreqSet p s) : freqResponse s ω = 0 :=
  freqResponse_eq_zero_of_mem_Icc_of_notMem_freqSupport hω.1.1 hω.2

/-- For any primary and secondary filters $p$ and $s$, `uncancelableFreqSet p s` is a
Borel-measurable subset of $\mathbb{R}$. -/
theorem measurableSet_uncancelableFreqSet (p s : ℤ → ℝ) :
    MeasurableSet (uncancelableFreqSet p s) :=
  (measurableSet_freqSupport p).diff (measurableSet_freqSupport s)

private lemma intervalIntegral_neg_pi_to_pi_eq_setIntegral_Icc (f : ℝ → ℝ) :
    (∫ ω in -Real.pi..Real.pi, f ω) = ∫ ω in Set.Icc (-Real.pi) Real.pi, f ω := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Icc_eq_integral_Ioc]

/-- Uncancelable disturbance power
$\sigma_{d, \mathrm{uncancelable}}^2 = \frac{1}{2\pi} \int_{\mathrm{supp}(P) \setminus
\mathrm{supp}(S)} S_{dd}(e^{j\omega}) \, d\omega$ residing in the frequency region where the
primary path has support but the secondary path does not. -/
@[expose] noncomputable def uncancelablePower (p s : ℤ → ℝ) (d : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω in uncancelableFreqSet p s, realPSD d μ ω

/-- Definitional equality for `uncancelablePower`. -/
lemma uncancelablePower_def (p s : ℤ → ℝ) (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    uncancelablePower p s d μ =
      (1 / (2 * Real.pi)) * ∫ ω in uncancelableFreqSet p s, realPSD d μ ω := rfl

/-- Evaluation lemma for `uncancelablePower`. -/
@[simp, grind =]
lemma uncancelablePower_apply (p s : ℤ → ℝ) (d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    uncancelablePower p s d μ =
      (1 / (2 * Real.pi)) * ∫ ω in uncancelableFreqSet p s, realPSD d μ ω := rfl

/-- For a zero-mean WSS disturbance $d$ on a probability space with absolutely summable
autocorrelation sequence, the uncancelable disturbance power is non-negative. -/
theorem uncancelablePower_nonneg {d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : IsZeroMeanWSS d μ) (hsum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|)) (p s : ℤ → ℝ) :
    0 ≤ uncancelablePower p s d μ := by
  rw [uncancelablePower_apply]
  exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦ hd.realPSD_nonneg hsum ω)

/-- For a zero-mean WSS disturbance $d$ on a probability space with absolutely summable
autocorrelation sequence, the uncancelable disturbance power does not exceed the total disturbance
power: $\sigma_{d, \mathrm{uncancelable}}^2 \le \sigma_d^2$. -/
theorem uncancelablePower_le_processPower {d : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : IsZeroMeanWSS d μ) (hsum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|)) (p s : ℤ → ℝ) :
    uncancelablePower p s d μ ≤ processPower d μ := by
  rw [uncancelablePower_apply, wiener_khinchin_processPower hd hsum,
    intervalIntegral_neg_pi_to_pi_eq_setIntegral_Icc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint : IntegrableOn (realPSD d μ) (Set.Icc (-Real.pi) Real.pi) volume :=
    (continuous_realPSD hsum).integrableOn_Icc
  have hnn : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ realPSD d μ ω :=
    ae_of_all _ fun ω ↦ hd.realPSD_nonneg hsum ω
  exact setIntegral_mono_set hint hnn (Eventually.of_forall (uncancelableFreqSet_subset_Icc p s))

/-- **Uncancelable primary disturbance power via the primary frequency response and reference PSD.**
For any zero-mean WSS reference signal $x$ on a probability space with absolutely summable
autocorrelation sequence and any $\ell^1$-stable primary filter $p$,
$\sigma_{d, \mathrm{uncancelable}}^2 = \frac{1}{2\pi} \int_{\mathrm{supp}(P) \setminus
\mathrm{supp}(S)} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \, d\omega$. -/
theorem uncancelablePower_primaryDisturbance_eq {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (s : ℤ → ℝ) :
    uncancelablePower p s (primaryDisturbance p x) μ =
      (1 / (2 * Real.pi)) *
        ∫ ω in uncancelableFreqSet p s, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω := by
  rw [uncancelablePower_apply, primaryDisturbance_def]; simp_rw [realPSD_ltiFilter hx hsum hp]

/-- For the filtered disturbance $d = p * x$, integrating $S_{dd}(e^{j\omega})$ over all of
$[-\pi, \pi] \setminus \mathrm{supp}(S)$ coincides with integrating over
$\mathrm{supp}(P) \setminus \mathrm{supp}(S)$, because $S_{dd}(e^{j\omega}) = 0$ whenever
$P(e^{j\omega}) = 0$. -/
theorem setIntegral_realPSD_primaryDisturbance_Icc_diff_eq {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (s : ℤ → ℝ) :
    (∫ ω in Set.Icc (-Real.pi) Real.pi \ freqSupport s,
        realPSD (primaryDisturbance p x) μ ω) =
      ∫ ω in uncancelableFreqSet p s, realPSD (primaryDisturbance p x) μ ω := by
  have hmeas_u : MeasurableSet (uncancelableFreqSet p s) := measurableSet_uncancelableFreqSet p s
  have hmeas_d : MeasurableSet (Set.Icc (-Real.pi) Real.pi \ freqSupport s) :=
    measurableSet_Icc.diff (measurableSet_freqSupport s)
  rw [← integral_indicator hmeas_d, ← integral_indicator hmeas_u]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ uncancelableFreqSet p s
  · rw [Set.indicator_of_mem (uncancelableFreqSet_subset_Icc_diff_freqSupport p s hω),
      Set.indicator_of_mem hω]
  · rw [Set.indicator_of_notMem hω]
    by_cases hω' : ω ∈ Set.Icc (-Real.pi) Real.pi \ freqSupport s
    · rw [Set.indicator_of_mem hω', primaryDisturbance_def, realPSD_ltiFilter hx hsum hp ω]
      have hP0 : freqResponse p ω = 0 :=
        freqResponse_eq_zero_of_mem_Icc_of_notMem_freqSupport hω'.1 (fun hP ↦ hω ⟨hP, hω'.2⟩)
      rw [hP0, norm_zero, sq, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hω']

end FrequencySupport

/-! ### 2. Residual Error WSS Closure, Error PSD Decomposition, and Vanishing Secondary Response -/

section ResidualErrorPSD

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma norm_exp_neg_I_mul_sb (ω : ℝ) (τ : ℤ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
  have heq : -Complex.I * (ω : ℂ) * (τ : ℂ) = (((-(ω * (τ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma summable_dtft_term_sb {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    Summable (fun τ : ℤ ↦ (r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) := by
  refine Summable.of_norm_bounded (g := fun τ : ℤ ↦ |r τ|) hr fun τ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_sb, mul_one]

private lemma dtft_add {r₁ r₂ : ℤ → ℝ}
    (hr₁ : Summable (fun τ : ℤ ↦ |r₁ τ|)) (hr₂ : Summable (fun τ : ℤ ↦ |r₂ τ|)) (ω : ℝ) :
    dtft (fun τ ↦ r₁ τ + r₂ τ) ω = dtft r₁ ω + dtft r₂ ω := by
  rw [dtft_apply, dtft_apply, dtft_apply,
    ← (summable_dtft_term_sb hr₁ ω).tsum_add (summable_dtft_term_sb hr₂ ω)]
  exact tsum_congr fun τ ↦ by push_cast; ring

private lemma dtft_sub {r₁ r₂ : ℤ → ℝ}
    (hr₁ : Summable (fun τ : ℤ ↦ |r₁ τ|)) (hr₂ : Summable (fun τ : ℤ ↦ |r₂ τ|)) (ω : ℝ) :
    dtft (fun τ ↦ r₁ τ - r₂ τ) ω = dtft r₁ ω - dtft r₂ ω := by
  rw [dtft_apply, dtft_apply, dtft_apply,
    ← (summable_dtft_term_sb hr₁ ω).tsum_sub (summable_dtft_term_sb hr₂ ω)]
  exact tsum_congr fun τ ↦ by push_cast; ring

private lemma dtft_comp_neg_sb (r : ℤ → ℝ) (ω : ℝ) :
    dtft (fun τ : ℤ ↦ r (-τ)) ω = star (dtft r ω) := by
  change dtft (fun τ : ℤ ↦ r (-τ)) ω = conj (dtft r ω)
  rw [dtft_apply, dtft_apply, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun τ ↦ ?_
  change (r (- -τ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * ((-τ : ℤ) : ℂ)) =
    conj ((r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)))
  rw [neg_neg, map_mul, Complex.conj_ofReal]; congr 1
  rw [← Complex.exp_conj]; congr 1; simp

private lemma summable_prod_convAdd_abs {s r : ℤ → ℝ}
    (hs : Summable (fun m : ℤ ↦ |s m|)) (hr : Summable (fun τ : ℤ ↦ |r τ|)) :
    Summable (Function.uncurry fun τ m : ℤ ↦ |s m * r (τ + m)|) := by
  rw [← (Equiv.prodComm ℤ ℤ).summable_iff]
  refine (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨fun m ↦ ?_, ?_⟩
  · change Summable (fun τ : ℤ ↦ |s m * r (τ + m)|)
    simp_rw [abs_mul]; exact ((Equiv.addRight m).summable_iff.mpr hr).mul_left |s m|
  · change Summable (fun m : ℤ ↦ ∑' τ : ℤ, |s m * r (τ + m)|)
    have hrow : (fun m : ℤ ↦ ∑' τ : ℤ, |s m * r (τ + m)|) =
        fun m : ℤ ↦ |s m| * ∑' u : ℤ, |r u| := by
      ext m; simp_rw [abs_mul]; rw [tsum_mul_left]; congr 1
      exact (Equiv.addRight m).tsum_eq (fun u : ℤ ↦ |r u|)
    rw [hrow]; exact hs.mul_right (∑' u : ℤ, |r u|)

private lemma summable_abs_convAdd {s r : ℤ → ℝ}
    (hs : Summable (fun m : ℤ ↦ |s m|)) (hr : Summable (fun τ : ℤ ↦ |r τ|)) :
    Summable (fun τ : ℤ ↦ |∑' m : ℤ, s m * r (τ + m)|) := by
  have hprod := (summable_prod_of_nonneg (f := Function.uncurry fun τ m : ℤ ↦ |s m * r (τ + m)|)
    fun _ ↦ abs_nonneg _).mp (summable_prod_convAdd_abs hs hr)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun τ ↦ ?_) hprod.2
  have h1 : Summable (fun m : ℤ ↦ ‖s m * r (τ + m)‖) := by
    simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using hprod.1 τ
  simpa only [Real.norm_eq_abs, Function.uncurry_apply_pair] using norm_tsum_le_tsum_norm h1

private lemma dtft_convAdd {s r : ℤ → ℝ}
    (hs : Summable (fun m : ℤ ↦ |s m|)) (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    dtft (fun τ ↦ ∑' m : ℤ, s m * r (τ + m)) ω = star (dtft s ω) * dtft r ω := by
  have hprod := summable_prod_convAdd_abs hs hr
  have hprod_split := (summable_prod_of_nonneg
    (f := Function.uncurry fun τ m : ℤ ↦ |s m * r (τ + m)|) fun _ ↦ abs_nonneg _).mp hprod
  let G : ℤ → ℤ → ℂ := fun τ m ↦
    ((s m * r (τ + m) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
  have hG_norm : ∀ τ m : ℤ, ‖G τ m‖ = |s m * r (τ + m)| := fun τ m ↦ by
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_mul_sb, mul_one]
  have hG_prod : Summable (Function.uncurry G) :=
    Summable.of_norm_bounded hprod fun q ↦ (hG_norm q.1 q.2).le
  have hG_row : ∀ τ : ℤ, Summable (G τ) := fun τ ↦
    Summable.of_norm_bounded (hprod_split.1 τ) fun m ↦ (hG_norm τ m).le
  have hG_col : ∀ m : ℤ, Summable (fun τ : ℤ ↦ G τ m) := fun m ↦ by
    have hcol : Summable (fun τ : ℤ ↦ |s m * r (τ + m)|) := by
      simp_rw [abs_mul]; exact ((Equiv.addRight m).summable_iff.mpr hr).mul_left |s m|
    exact Summable.of_norm_bounded hcol fun τ ↦ (hG_norm τ m).le
  have hlhs : dtft (fun τ ↦ ∑' m : ℤ, s m * r (τ + m)) ω = ∑' τ : ℤ, ∑' m : ℤ, G τ m := by
    rw [dtft_apply]; refine tsum_congr fun τ ↦ ?_
    dsimp only [G]; rw [Complex.ofReal_tsum, ← tsum_mul_right]
  rw [hlhs, ← hG_prod.tsum_comm' hG_row hG_col]
  have hinner : ∀ m : ℤ,
      (∑' τ : ℤ, G τ m) =
        conj ((s m : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (m : ℂ))) * dtft r ω := by
    intro m
    rw [← (Equiv.subRight m).tsum_eq, dtft_apply, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    change ((s m * r (u - m + m) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * ((u - m : ℤ) : ℂ)) =
      conj ((s m : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (m : ℂ))) *
        ((r u : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)))
    rw [sub_add_cancel, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : conj (-Complex.I * (ω : ℂ) * (m : ℂ)) = Complex.I * (ω : ℂ) * (m : ℂ) := by simp
    rw [hconj]
    have hexp :
        Complex.exp (-Complex.I * (ω : ℂ) * ((u - m : ℤ) : ℂ)) =
          Complex.exp (Complex.I * (ω : ℂ) * (m : ℂ)) *
            Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; push_cast; ring
  simp_rw [hinner]
  rw [tsum_mul_right, ← Complex.conj_tsum, ← dtft_apply]; rfl

/-- Second-moment product expansion for the difference `residualErrorLTI u v` of two jointly
zero-mean WSS processes $u$ and $v$ on a probability space:
$\mathbb{E}[(u(n) - v(n))(u(m) - v(m))] = R_{uu}(n - m) - R_{uv}(n - m) - R_{uv}(m - n) +
R_{vv}(n - m)$. -/
theorem IsJointlyZeroMeanWSS.integral_residualErrorLTI_mul {u v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (huv : IsJointlyZeroMeanWSS u v μ) (n m : ℤ) :
    ∫ ω, residualErrorLTI u v n ω * residualErrorLTI u v m ω ∂μ =
      autoCorr u μ (n - m) - crossCorr u v μ (n - m) -
        crossCorr u v μ (-(n - m)) + autoCorr v μ (n - m) := by
  have huu : Integrable (fun ω ↦ u n ω * u m ω) μ :=
    (huv.1.memLp n).integrable_mul (huv.1.memLp m)
  have huv_int : Integrable (fun ω ↦ u n ω * v m ω) μ :=
    (huv.1.memLp n).integrable_mul (huv.2.1.memLp m)
  have hvu_int : Integrable (fun ω ↦ v n ω * u m ω) μ :=
    (huv.2.1.memLp n).integrable_mul (huv.1.memLp m)
  have hvv : Integrable (fun ω ↦ v n ω * v m ω) μ :=
    (huv.2.1.memLp n).integrable_mul (huv.2.1.memLp m)
  have h12 : Integrable (fun ω ↦ u n ω * u m ω - u n ω * v m ω) μ := huu.sub huv_int
  have h123 : Integrable (fun ω ↦ u n ω * u m ω - u n ω * v m ω - v n ω * u m ω) μ :=
    h12.sub hvu_int
  have hexpand :
      (fun ω ↦ residualErrorLTI u v n ω * residualErrorLTI u v m ω) =
        fun ω ↦ u n ω * u m ω - u n ω * v m ω - v n ω * u m ω + v n ω * v m ω := by
    ext ω; dsimp only [residualErrorLTI_apply]; ring
  rw [hexpand, integral_add h123 hvv, integral_sub h12 hvu_int, integral_sub huu huv_int]
  have h1 : ∫ ω, u n ω * u m ω ∂μ = autoCorr u μ (n - m) := by
    simpa only [sub_sub_cancel] using huv.1.integral_mul_sub_eq_autoCorr n (n - m)
  have h2 : ∫ ω, u n ω * v m ω ∂μ = crossCorr u v μ (n - m) := by
    simpa only [sub_sub_cancel] using huv.integral_mul_sub_eq_crossCorr n (n - m)
  have h3 : ∫ ω, v n ω * u m ω ∂μ = crossCorr u v μ (-(n - m)) := by
    have hvu : ∫ ω, v n ω * u m ω ∂μ = crossCorr v u μ (n - m) := by
      simpa only [sub_sub_cancel] using huv.symm.integral_mul_sub_eq_crossCorr n (n - m)
    rw [hvu, huv.crossCorr_swap (n - m)]
  have h4 : ∫ ω, v n ω * v m ω ∂μ = autoCorr v μ (n - m) := by
    simpa only [sub_sub_cancel] using huv.2.1.integral_mul_sub_eq_autoCorr n (n - m)
  rw [h1, h2, h3, h4]

/-- The difference `residualErrorLTI u v` of two jointly zero-mean WSS processes $u$ and $v$ on a
probability space is a zero-mean WSS process. -/
theorem IsJointlyZeroMeanWSS.isZeroMeanWSS_residualErrorLTI {u v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (huv : IsJointlyZeroMeanWSS u v μ) :
    IsZeroMeanWSS (residualErrorLTI u v) μ := by
  have hL2 : ∀ n : ℤ, MemLp (residualErrorLTI u v n) 2 μ :=
    fun n ↦ (huv.1.memLp n).sub (huv.2.1.memLp n)
  have hmean : ∀ n : ℤ, ∫ ω, residualErrorLTI u v n ω ∂μ = 0 := by
    intro n; change ∫ ω, (u n ω - v n ω) ∂μ = 0
    rw [integral_sub ((huv.1.memLp n).integrable one_le_two)
      ((huv.2.1.memLp n).integrable one_le_two),
      huv.1.integral_eq_zero n, huv.2.1.integral_eq_zero n, sub_self]
  refine ⟨⟨hL2, fun t ↦ by rw [hmean t, hmean 0], fun t s ↦ ?_⟩, hmean⟩
  rw [covariance_eq_sub (hL2 t) (hL2 s), covariance_eq_sub (hL2 (t - s)) (hL2 0),
    hmean t, hmean s, hmean (t - s), hmean 0, zero_mul, sub_zero, sub_zero]
  change (∫ ω, residualErrorLTI u v t ω * residualErrorLTI u v s ω ∂μ) =
    ∫ ω, residualErrorLTI u v (t - s) ω * residualErrorLTI u v 0 ω ∂μ
  rw [huv.integral_residualErrorLTI_mul t s, huv.integral_residualErrorLTI_mul (t - s) 0, sub_zero]

/-- Exact autocorrelation decomposition for `residualErrorLTI u v` of two jointly zero-mean WSS
processes $u$ and $v$ on a probability space:
$R_{u - v, u - v}(\tau) = R_{uu}(\tau) - R_{uv}(\tau) - R_{uv}(-\tau) + R_{vv}(\tau)$. -/
theorem IsJointlyZeroMeanWSS.autoCorr_residualErrorLTI_raw {u v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (huv : IsJointlyZeroMeanWSS u v μ) (τ : ℤ) :
    autoCorr (residualErrorLTI u v) μ τ =
      autoCorr u μ τ - crossCorr u v μ τ - crossCorr u v μ (-τ) + autoCorr v μ τ := by
  simpa only [autoCorr_apply, zero_sub, neg_neg] using huv.integral_residualErrorLTI_mul 0 (-τ)

/-- If $(d, y)$ is jointly zero-mean WSS on a probability space and $s$ is an $\ell^1$-stable LTI
secondary path, then the residual error process $e = d - (s * y)$ is a zero-mean WSS process. -/
theorem IsJointlyZeroMeanWSS.residualErrorLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) :
    IsZeroMeanWSS (Papers.arxiv_2505_17877.residualErrorLTI d (antiNoiseLTI s y)) μ :=
  (hdy.ltiFilter_right hs).isZeroMeanWSS_residualErrorLTI

/-- Autocorrelation decomposition of the LTI residual error $e = d - (s * y)$ for jointly zero-mean
WSS processes $(d, y)$ on a probability space:
$R_{ee}(\tau) = R_{dd}(\tau) - R_{da}(\tau) - R_{da}(-\tau) + R_{aa}(\tau)$ where $a = s * y$. -/
theorem autoCorr_residualErrorLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hdy : IsJointlyZeroMeanWSS d y μ) {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (τ : ℤ) :
    autoCorr (residualErrorLTI d (antiNoiseLTI s y)) μ τ =
      autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ -
        crossCorr d (antiNoiseLTI s y) μ (-τ) + autoCorr (antiNoiseLTI s y) μ τ :=
  (hdy.ltiFilter_right hs).autoCorr_residualErrorLTI_raw τ

/-- Absolute summability of the filtered cross-correlation $R_{d, s * y}(\tau)$ when $(d, y)$ is
jointly zero-mean WSS with absolutely summable cross-correlation and $s$ is $\ell^1$-stable. -/
theorem summable_abs_crossCorr_antiNoiseLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) :
    Summable (fun τ : ℤ ↦ |crossCorr d (antiNoiseLTI s y) μ τ|) := by
  simp_rw [antiNoiseLTI_def, crossCorr_ltiFilter_right hdy hs]
  exact summable_abs_convAdd hs hdy_sum

/-- Cross-spectral density transfer identity for the anti-noise process $a = s * y$:
$\mathcal{F}\{R_{da}\}(\omega) = \overline{S(e^{j\omega})} \mathcal{F}\{R_{dy}\}(\omega)$. -/
theorem dtft_crossCorr_antiNoiseLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hdy : IsJointlyZeroMeanWSS d y μ) (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|))
    {s : ℤ → ℝ} (hs : Summable (fun k : ℤ ↦ |s k|)) (ω : ℝ) :
    dtft (crossCorr d (antiNoiseLTI s y) μ) ω =
      star (freqResponse s ω) * dtft (crossCorr d y μ) ω := by
  have heq : crossCorr d (antiNoiseLTI s y) μ =
      fun τ ↦ ∑' m : ℤ, s m * crossCorr d y μ (τ + m) := by
    ext τ; exact crossCorr_ltiFilter_right hdy hs τ
  rw [heq, dtft_convAdd hs hdy_sum ω, freqResponse_apply]

/-- Absolute summability of the residual error autocorrelation $R_{ee}(\tau)$ when $(d, y)$ is
jointly zero-mean WSS with absolutely summable auto- and cross-correlations and $s$ is an
$\ell^1$-stable secondary path. -/
theorem summable_abs_autoCorr_residualErrorLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) :
    Summable (fun τ : ℤ ↦ |autoCorr (residualErrorLTI d (antiNoiseLTI s y)) μ τ|) := by
  have hda := summable_abs_crossCorr_antiNoiseLTI hdy hdy_sum hs
  have hda_neg : Summable (fun τ : ℤ ↦ |crossCorr d (antiNoiseLTI s y) μ (-τ)|) :=
    (Equiv.neg ℤ).summable_iff.mpr hda
  have haa : Summable (fun τ : ℤ ↦ |autoCorr (antiNoiseLTI s y) μ τ|) :=
    summable_abs_autoCorr_ltiFilter hdy.2.1 hy_sum hs
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun τ ↦ ?_)
    (((hd_sum.add hda).add hda_neg).add haa)
  rw [autoCorr_residualErrorLTI hdy hs τ]
  have h1 := abs_add_le (autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ -
    crossCorr d (antiNoiseLTI s y) μ (-τ)) (autoCorr (antiNoiseLTI s y) μ τ)
  have h2 := abs_sub (autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ)
    (crossCorr d (antiNoiseLTI s y) μ (-τ))
  have h3 := abs_sub (autoCorr d μ τ) (crossCorr d (antiNoiseLTI s y) μ τ)
  linarith

/-- **Full complex PSD decomposition of the LTI residual error $e = d - (s * y)$.**
For any jointly zero-mean WSS pair $(d, y)$ on a probability space with absolutely summable auto-
and cross-correlations and any $\ell^1$-stable secondary path $s$,
$S_{ee}(e^{j\omega}) = S_{dd}(e^{j\omega}) - \overline{S(e^{j\omega})} S_{dy}(e^{j\omega}) -
S(e^{j\omega}) \overline{S_{dy}(e^{j\omega})} + |S(e^{j\omega})|^2 S_{yy}(e^{j\omega})$. -/
theorem powerSpectralDensity_residualErrorLTI {d y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) (ω : ℝ) :
    powerSpectralDensity (residualErrorLTI d (antiNoiseLTI s y)) μ ω =
      powerSpectralDensity d μ ω -
        star (freqResponse s ω) * dtft (crossCorr d y μ) ω -
        freqResponse s ω * star (dtft (crossCorr d y μ) ω) +
        (‖freqResponse s ω‖ ^ 2 : ℂ) * powerSpectralDensity y μ ω := by
  have hda := summable_abs_crossCorr_antiNoiseLTI hdy hdy_sum hs
  have hda_neg : Summable (fun τ : ℤ ↦ |crossCorr d (antiNoiseLTI s y) μ (-τ)|) :=
    (Equiv.neg ℤ).summable_iff.mpr hda
  have haa : Summable (fun τ : ℤ ↦ |autoCorr (antiNoiseLTI s y) μ τ|) :=
    summable_abs_autoCorr_ltiFilter hdy.2.1 hy_sum hs
  have hsub1 : Summable (fun τ : ℤ ↦ |autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun τ ↦ abs_sub _ _) (hd_sum.add hda)
  have hsub2 : Summable (fun τ : ℤ ↦
      |autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ -
        crossCorr d (antiNoiseLTI s y) μ (-τ)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun τ ↦ abs_sub _ _) (hsub1.add hda_neg)
  have heq : autoCorr (residualErrorLTI d (antiNoiseLTI s y)) μ =
      fun τ ↦ autoCorr d μ τ - crossCorr d (antiNoiseLTI s y) μ τ -
        crossCorr d (antiNoiseLTI s y) μ (-τ) + autoCorr (antiNoiseLTI s y) μ τ := by
    ext τ; exact autoCorr_residualErrorLTI hdy hs τ
  rw [powerSpectralDensity_apply, heq, dtft_add hsub2 haa ω, dtft_sub hsub1 hda_neg ω,
    dtft_sub hd_sum hda ω, dtft_comp_neg_sb _ ω, dtft_crossCorr_antiNoiseLTI hdy hdy_sum hs ω,
    star_mul', star_star, ← powerSpectralDensity_apply, ← powerSpectralDensity_apply,
    antiNoiseLTI_def, powerSpectralDensity_ltiFilter hdy.2.1 hy_sum hs ω]

/-- At any frequency $\omega \in \mathbb{R}$ where the secondary path response vanishes
($S(e^{j\omega}) = 0$), the complex PSD of the residual error $e = d - (s * y)$ coincides with the
complex PSD of the disturbance $d$. -/
theorem powerSpectralDensity_residualErrorLTI_eq_of_freqResponse_eq_zero
    {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) {ω : ℝ} (hω : freqResponse s ω = 0) :
    powerSpectralDensity (residualErrorLTI d (antiNoiseLTI s y)) μ ω =
      powerSpectralDensity d μ ω := by
  rw [powerSpectralDensity_residualErrorLTI hdy hd_sum hy_sum hdy_sum hs ω, hω]; simp

/-- At any frequency $\omega \in \mathbb{R}$ where the secondary path response vanishes
($S(e^{j\omega}) = 0$), the real PSD of the residual error $e = d - (s * y)$ coincides with the
real PSD of the disturbance $d$: $S_{ee}(e^{j\omega}) = S_{dd}(e^{j\omega})$. -/
theorem realPSD_residualErrorLTI_eq_of_freqResponse_eq_zero
    {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) {ω : ℝ} (hω : freqResponse s ω = 0) :
    realPSD (residualErrorLTI d (antiNoiseLTI s y)) μ ω = realPSD d μ ω := by
  rw [realPSD_apply, realPSD_apply,
    powerSpectralDensity_residualErrorLTI_eq_of_freqResponse_eq_zero hdy hd_sum hy_sum hdy_sum hs
      hω]

/-- On the uncancelable frequency region $\Omega_{\mathrm{uncancelable}} = \mathrm{supp}(P)
\setminus \mathrm{supp}(S)$, the real PSD of the residual error $e = d - (s * y)$ equals the real
PSD of the disturbance $d$: $S_{ee}(e^{j\omega}) = S_{dd}(e^{j\omega})$. -/
theorem realPSD_residualErrorLTI_eq_of_mem_uncancelableFreqSet
    {d y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hdy : IsJointlyZeroMeanWSS d y μ)
    (hd_sum : Summable (fun τ : ℤ ↦ |autoCorr d μ τ|))
    (hy_sum : Summable (fun τ : ℤ ↦ |autoCorr y μ τ|))
    (hdy_sum : Summable (fun τ : ℤ ↦ |crossCorr d y μ τ|)) {p s : ℤ → ℝ}
    (hs : Summable (fun k : ℤ ↦ |s k|)) {ω : ℝ} (hω : ω ∈ uncancelableFreqSet p s) :
    realPSD (residualErrorLTI d (antiNoiseLTI s y)) μ ω = realPSD d μ ω :=
  realPSD_residualErrorLTI_eq_of_freqResponse_eq_zero hdy hd_sum hy_sum hdy_sum hs
    (freqResponse_eq_zero_of_mem_uncancelableFreqSet hω)

/-- If $(x, y)$ is jointly zero-mean WSS on a probability space and $p$ is an $\ell^1$-stable
primary path, then the primary disturbance $d = p * x$ and $y$ are jointly zero-mean WSS. -/
theorem IsJointlyZeroMeanWSS.primaryDisturbance_left {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) :
    IsJointlyZeroMeanWSS (primaryDisturbance p x) y μ :=
  hxy.ltiFilter_left hp

/-- Cross-correlation formula between the primary disturbance $d = p * x$ and the controller output
$y$ for jointly zero-mean WSS $(x, y)$:
$R_{dy}(\tau) = \sum_{k \in \mathbb{Z}} p(k) R_{xy}(\tau - k)$. -/
theorem crossCorr_primaryDisturbance_left {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hxy : IsJointlyZeroMeanWSS x y μ) {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (τ : ℤ) :
    crossCorr (primaryDisturbance p x) y μ τ = ∑' k : ℤ, p k * crossCorr x y μ (τ - k) := by
  have hd : IsJointlyZeroMeanWSS (primaryDisturbance p x) y μ := hxy.primaryDisturbance_left hp
  rw [← neg_neg τ, ← hd.crossCorr_swap (-τ), primaryDisturbance_def,
    crossCorr_ltiFilter_right hxy.symm hp (-τ)]
  refine tsum_congr fun k ↦ ?_
  rw [hxy.crossCorr_swap (-τ + k)]
  have hlag : -(-τ + k) = - -τ - k := by ring
  rw [hlag]

/-- If $(x, y)$ is jointly zero-mean WSS on a probability space with absolutely summable
cross-correlation $R_{xy}$ and $p$ is an $\ell^1$-stable primary path, then the cross-correlation
$R_{dy}$ between $d = p * x$ and $y$ is also absolutely summable. -/
theorem summable_abs_crossCorr_primaryDisturbance_left {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ)
    (hxy_sum : Summable (fun τ : ℤ ↦ |crossCorr x y μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) :
    Summable (fun τ : ℤ ↦ |crossCorr (primaryDisturbance p x) y μ τ|) := by
  have hneg : Summable (fun τ : ℤ ↦ |crossCorr (primaryDisturbance p x) y μ (-τ)|) := by
    have heq : (fun τ : ℤ ↦ |crossCorr (primaryDisturbance p x) y μ (-τ)|) =
        fun τ : ℤ ↦ |∑' k : ℤ, p k * crossCorr y x μ (τ + k)| := by
      ext τ
      have hd : IsJointlyZeroMeanWSS (primaryDisturbance p x) y μ := hxy.primaryDisturbance_left hp
      rw [← hd.crossCorr_swap τ, primaryDisturbance_def, crossCorr_ltiFilter_right hxy.symm hp τ]
    rw [heq]
    have hyx_sum : Summable (fun τ : ℤ ↦ |crossCorr y x μ τ|) := by
      simp_rw [hxy.crossCorr_swap]; exact (Equiv.neg ℤ).summable_iff.mpr hxy_sum
    exact summable_abs_convAdd hp hyx_sum
  exact ((Equiv.neg ℤ).summable_iff
    (f := fun τ : ℤ ↦ |crossCorr (primaryDisturbance p x) y μ τ|)).mp hneg

end ResidualErrorPSD

end Papers.arxiv_2505_17877

