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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_17877.WSSProcesses

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Active Noise Cancellation Signal Model and LTI Spectral Transfer

This module formalizes the discrete-time Active Noise Cancellation (ANC) feedforward signal model,
$\ell^1$-stable linear time-invariant (LTI) filtering of real- and complex-valued Wide-Sense
Stationary (WSS) processes, Parseval's identity $\|H(z)\|_2^2 = \sum_{k \in \mathbb{Z}} h(k)^2$,
bridges to canonical `ProbabilityTheory.intFilterConv` and `ProbabilityTheory.dtftResponse`, and
Equation (1) for primary disturbance spectral power under standard Lean
axioms.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`:
- Section 3 (lines 119–123) and Section 4 (lines 126–144, 234–238): ANC feedforward signal
  architecture (`ltiFilter`, `primaryDisturbance`, `antiNoiseWithSpeaker`, `antiNoiseLTI`,
  `residualError`, `residualErrorLTI`, `nmse`, `toDecibels`, `nmseDB`).
- Section 4, Equation (1) (`\label{eq:d_power_psd}`, lines 155–159): LTI spectral transfer law
  $S_{dd}(e^{j\omega}) = |P(e^{j\omega})|^2 S_{xx}(e^{j\omega})$ and primary disturbance power
  $\sigma_d^2 = \mathbb{E}[|d(n)|^2] = \frac{1}{2\pi} \int_{-\pi}^{\pi} S_{dd}(e^{j\omega}) \,
  d\omega = \frac{1}{2\pi} \int_{-\pi}^{\pi} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \, d\omega$.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. ANC Signal Model and LTI Convolution Definitions -/
section ANCSignalModel
variable {Ω : Type*}

/-- Two-sided discrete-time LTI convolution filter
$(h * x)(n)(\omega) = \sum_{k \in \mathbb{Z}} h(k) x(n - k, \omega)$. -/
@[expose] noncomputable def ltiFilter (h : ℤ → ℝ) (x : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) : ℝ :=
  ∑' k : ℤ, h k * x (n - k) ω
lemma ltiFilter_def (h : ℤ → ℝ) (x : ℤ → Ω → ℝ) :
    ltiFilter h x = fun n ω ↦ ∑' k : ℤ, h k * x (n - k) ω := rfl
@[simp, grind =] lemma ltiFilter_apply (h : ℤ → ℝ) (x : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    ltiFilter h x n ω = ∑' k : ℤ, h k * x (n - k) ω := rfl
/-- Bridge connecting real samplewise `ltiFilter` to canonical `ProbabilityTheory.intFilterConv`. -/
theorem ltiFilter_eq_intFilterConv {h : ℤ → ℝ} {x : ℤ → Ω → ℝ} {n : ℤ} {ω : Ω} :
    ((ltiFilter h x n ω : ℝ) : ℂ) =
      ProbabilityTheory.intFilterConv (fun k ↦ (h k : ℂ)) (fun m ↦ (x m ω : ℂ)) n := by
  rw [ltiFilter_apply, ProbabilityTheory.intFilterConv_apply, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by push_cast; rfl
/-- Frequency response $H(e^{j\omega}) = \sum_{k \in \mathbb{Z}} h(k) e^{-j \omega k}$ of $h$. -/
@[expose] noncomputable def freqResponse (h : ℤ → ℝ) (ω : ℝ) : ℂ := dtft h ω
lemma freqResponse_def (h : ℤ → ℝ) : freqResponse h = dtft h := rfl
@[simp, grind =] lemma freqResponse_apply (h : ℤ → ℝ) (ω : ℝ) : freqResponse h ω = dtft h ω := rfl
/-- Bridge connecting `freqResponse` to canonical `ProbabilityTheory.dtftResponse`. -/
theorem freqResponse_eq_dtftResponse (h : ℤ → ℝ) (ω : ℝ) :
    freqResponse h ω = ProbabilityTheory.dtftResponse (fun k ↦ (h k : ℂ)) ω := rfl
/-- Continuity of $\omega \mapsto H(e^{j\omega})$ for an $\ell^1$-stable LTI filter. -/
theorem continuous_freqResponse {h : ℤ → ℝ} (hh : Summable (fun k : ℤ ↦ |h k|)) :
    Continuous (freqResponse h) := continuous_dtft hh
/-- Squared $H_2$ norm $\|H(z)\|_2^2 = \frac{1}{2\pi} \int_{-\pi}^{\pi} |H(e^{j\omega})|^2 \,
d\omega$ of a discrete-time LTI filter $h : \mathbb{Z} \to \mathbb{R}$. -/
@[expose] noncomputable def filterH2NormSq (h : ℤ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ ω in -Real.pi..Real.pi, ‖freqResponse h ω‖ ^ 2
lemma filterH2NormSq_def (h : ℤ → ℝ) : filterH2NormSq h =
    (1 / (2 * Real.pi)) * ∫ ω in -Real.pi..Real.pi, ‖freqResponse h ω‖ ^ 2 := rfl
/-- The squared $H_2$ norm of any LTI filter is nonnegative. -/
theorem filterH2NormSq_nonneg (h : ℤ → ℝ) : 0 ≤ filterH2NormSq h := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _)
/-- Primary disturbance signal $d(n) = (p * x)(n)$. -/
@[expose] noncomputable def primaryDisturbance (p : ℤ → ℝ) (x : ℤ → Ω → ℝ) : ℤ → Ω → ℝ :=
  ltiFilter p x
lemma primaryDisturbance_def (p : ℤ → ℝ) (x : ℤ → Ω → ℝ) :
    primaryDisturbance p x = ltiFilter p x := rfl
@[simp, grind =] lemma primaryDisturbance_apply (p : ℤ → ℝ) (x : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    primaryDisturbance p x n ω = ltiFilter p x n ω := rfl
/-- Anti-noise signal $a(n) = (s * f_{\mathrm{LS}}(y))(n)$ through secondary path $s$ and map
$f_{\mathrm{LS}}$. -/
@[expose] noncomputable def antiNoiseWithSpeaker (s : ℤ → ℝ) (fLS : ℝ → ℝ) (y : ℤ → Ω → ℝ) :
    ℤ → Ω → ℝ := ltiFilter s (fun n ω ↦ fLS (y n ω))
lemma antiNoiseWithSpeaker_def (s : ℤ → ℝ) (fLS : ℝ → ℝ) (y : ℤ → Ω → ℝ) :
    antiNoiseWithSpeaker s fLS y = ltiFilter s (fun n ω ↦ fLS (y n ω)) := rfl
@[simp, grind =] lemma antiNoiseWithSpeaker_apply
    (s : ℤ → ℝ) (fLS : ℝ → ℝ) (y : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    antiNoiseWithSpeaker s fLS y n ω = ltiFilter s (fun m ω' ↦ fLS (y m ω')) n ω := rfl
/-- Linear secondary-path anti-noise signal $a(n) = (s * y)(n)$. -/
@[expose] noncomputable def antiNoiseLTI (s : ℤ → ℝ) (y : ℤ → Ω → ℝ) : ℤ → Ω → ℝ := ltiFilter s y
lemma antiNoiseLTI_def (s : ℤ → ℝ) (y : ℤ → Ω → ℝ) : antiNoiseLTI s y = ltiFilter s y := rfl
@[simp, grind =] lemma antiNoiseLTI_apply (s : ℤ → ℝ) (y : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    antiNoiseLTI s y n ω = ltiFilter s y n ω := rfl
/-- Residual error signal $e(n) = d(n) - f(y(n))$. -/
@[expose] def residualError (d y : ℤ → Ω → ℝ) (f : ℝ → ℝ) (n : ℤ) (ω : Ω) : ℝ := d n ω - f (y n ω)
lemma residualError_def (d y : ℤ → Ω → ℝ) (f : ℝ → ℝ) :
    residualError d y f = fun n ω ↦ d n ω - f (y n ω) := rfl
@[simp, grind =] lemma residualError_apply (d y : ℤ → Ω → ℝ) (f : ℝ → ℝ) (n : ℤ) (ω : Ω) :
    residualError d y f n ω = d n ω - f (y n ω) := rfl
/-- Residual error signal $e(n) = d(n) - a(n)$. -/
@[expose] def residualErrorLTI (d a : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) : ℝ := d n ω - a n ω
lemma residualErrorLTI_def (d a : ℤ → Ω → ℝ) : residualErrorLTI d a = fun n ω ↦ d n ω - a n ω := rfl
@[simp, grind =] lemma residualErrorLTI_apply (d a : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    residualErrorLTI d a n ω = d n ω - a n ω := rfl
/-- When $f = \mathrm{id}$, `residualError` coincides with `residualErrorLTI`. -/
theorem residualError_eq_residualErrorLTI_of_id (d a : ℤ → Ω → ℝ) :
    residualError d a id = residualErrorLTI d a := rfl
/-- Normalized Mean Squared Error $\mathrm{NMSE} = \mathbb{E}[e(0)^2] / \mathbb{E}[d(0)^2]$. -/
@[expose] noncomputable def nmse [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  processPower e μ / processPower d μ
lemma nmse_def [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    nmse e d μ = processPower e μ / processPower d μ := rfl
@[simp, grind =] lemma nmse_apply [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    nmse e d μ = processPower e μ / processPower d μ := rfl
/-- Conversion of a positive power ratio $r$ to decibels: $10 \log_{10}(r)$. -/
@[expose] noncomputable def toDecibels (r : ℝ) : ℝ := 10 * Real.logb 10 r
lemma toDecibels_def : toDecibels = fun r : ℝ ↦ 10 * Real.logb 10 r := rfl
@[simp, grind =] lemma toDecibels_apply (r : ℝ) : toDecibels r = 10 * Real.logb 10 r := rfl
/-- Monotonicity of `toDecibels` on positive power ratios $(0, \infty)$. -/
theorem toDecibels_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) : toDecibels r₁ ≤ toDecibels r₂ :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hr₁ h) (by norm_num)
/-- Normalized Mean Squared Error in dB:
$\mathrm{NMSE}_{\mathrm{dB}} = 10 \log_{10}(\mathrm{NMSE})$. -/
@[expose] noncomputable def nmseDB [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  toDecibels (nmse e d μ)
lemma nmseDB_def [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    nmseDB e d μ = toDecibels (nmse e d μ) := rfl
@[simp, grind =] lemma nmseDB_apply [MeasurableSpace Ω] (e d : ℤ → Ω → ℝ) (μ : Measure Ω) :
    nmseDB e d μ = toDecibels (nmse e d μ) := rfl
/-- Complex-valued two-sided LTI convolution filter via `ProbabilityTheory.intFilterConv`. -/
@[expose] noncomputable def ltiFilterComplex (h : ℤ → ℂ) (x : ℤ → Ω → ℂ) (n : ℤ) (ω : Ω) : ℂ :=
  ProbabilityTheory.intFilterConv h (fun m ↦ x m ω) n
lemma ltiFilterComplex_def (h : ℤ → ℂ) (x : ℤ → Ω → ℂ) :
    ltiFilterComplex h x = fun n ω ↦ ProbabilityTheory.intFilterConv h (fun m ↦ x m ω) n := rfl
@[simp, grind =] lemma ltiFilterComplex_apply (h : ℤ → ℂ) (x : ℤ → Ω → ℂ) (n : ℤ) (ω : Ω) :
    ltiFilterComplex h x n ω = ProbabilityTheory.intFilterConv h (fun m ↦ x m ω) n := rfl
/-- Complex-valued frequency response defined via canonical `ProbabilityTheory.dtftResponse`. -/
@[expose] noncomputable def freqResponseComplex (h : ℤ → ℂ) (ω : ℝ) : ℂ := dtftResponse h ω
lemma freqResponseComplex_def (h : ℤ → ℂ) : freqResponseComplex h = dtftResponse h := rfl
@[simp, grind =] lemma freqResponseComplex_apply (h : ℤ → ℂ) (ω : ℝ) :
    freqResponseComplex h ω = ProbabilityTheory.dtftResponse h ω := rfl
/-- Filtered cross-correlation $(p \star q \star r)(\tau) = \sum_{k, m \in \mathbb{Z}} p(k) q(m)
r(\tau - k + m)$. -/
@[expose] noncomputable def filteredCrossCorr (p q : ℤ → ℝ) (r : ℤ → ℝ) (τ : ℤ) : ℝ :=
  ∑' k : ℤ, ∑' m : ℤ, p k * q m * r (τ - k + m)
lemma filteredCrossCorr_def (p q : ℤ → ℝ) (r : ℤ → ℝ) :
    filteredCrossCorr p q r = fun τ ↦ ∑' k : ℤ, ∑' m : ℤ, p k * q m * r (τ - k + m) := rfl
@[simp, grind =] lemma filteredCrossCorr_apply (p q : ℤ → ℝ) (r : ℤ → ℝ) (τ : ℤ) :
    filteredCrossCorr p q r τ = ∑' k : ℤ, ∑' m : ℤ, p k * q m * r (τ - k + m) := rfl
/-- Filtered autocorrelation $(p \star p \star r)(\tau) = \sum_{k, m \in \mathbb{Z}} p(k) p(m)
r(\tau - k + m)$. -/
@[expose] noncomputable def filteredAutoCorr (p : ℤ → ℝ) (r : ℤ → ℝ) (τ : ℤ) : ℝ :=
  filteredCrossCorr p p r τ
lemma filteredAutoCorr_def (p : ℤ → ℝ) (r : ℤ → ℝ) :
    filteredAutoCorr p r = filteredCrossCorr p p r := rfl
@[simp, grind =] lemma filteredAutoCorr_apply (p : ℤ → ℝ) (r : ℤ → ℝ) (τ : ℤ) :
    filteredAutoCorr p r τ = filteredCrossCorr p p r τ := rfl
/-- Filtered complex autocorrelation sequence
$(p \star p^* \star R)(\tau) = \sum_{k, m \in \mathbb{Z}} p(k) \overline{p(m)} R(\tau - k + m)$. -/
@[expose] noncomputable def filteredComplexAutoCorr (p : ℤ → ℂ) (R : ℤ → ℂ) (τ : ℤ) : ℂ :=
  ∑' k : ℤ, ∑' m : ℤ, p k * star (p m) * R (τ - k + m)
lemma filteredComplexAutoCorr_def (p : ℤ → ℂ) (R : ℤ → ℂ) : filteredComplexAutoCorr p R =
    fun τ ↦ ∑' k : ℤ, ∑' m : ℤ, p k * star (p m) * R (τ - k + m) := rfl
@[simp, grind =] lemma filteredComplexAutoCorr_apply (p : ℤ → ℂ) (R : ℤ → ℂ) (τ : ℤ) :
    filteredComplexAutoCorr p R τ = ∑' k : ℤ, ∑' m : ℤ, p k * star (p m) * R (τ - k + m) := rfl
end ANCSignalModel

/-! ### 2. Convolution Spectral Factorization, Parseval's Identity, and Bochner LTI Lemmas -/
section LTIHelpers
variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def convSubC (p r : ℤ → ℂ) (τ : ℤ) : ℂ := ∑' k : ℤ, p k * r (τ - k)

private lemma convSubC_comp_neg (p r : ℤ → ℂ) (σ : ℤ) :
    convSubC (fun k : ℤ ↦ star (p (-k))) r σ = ∑' m : ℤ, star (p m) * r (σ + m) := by
  dsimp only [convSubC]; rw [← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun m ↦ by change star (p (- -m)) * r (σ - -m) = _; rw [neg_neg, sub_neg_eq_add]

private lemma filteredComplexAutoCorr_eq_convSubC (p R : ℤ → ℂ) (τ : ℤ) :
    filteredComplexAutoCorr p R τ = convSubC p (convSubC (fun m : ℤ ↦ star (p (-m))) R) τ := by
  rw [filteredComplexAutoCorr_apply]; dsimp only [convSubC]; refine tsum_congr fun k ↦ ?_
  have hneg := convSubC_comp_neg p R (τ - k); dsimp only [convSubC] at hneg
  rw [hneg, ← tsum_mul_left]; exact tsum_congr fun m ↦ by ring

private def shearEquiv : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun q ↦ (q.1 + q.2, q.1), fun q ↦ (q.2, q.1 - q.2),
    fun q ↦ Prod.ext rfl (by ring), fun q ↦ Prod.ext (by ring) rfl⟩

private lemma summable_norm_convSubC {p r : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖))
    (hr : Summable (fun τ : ℤ ↦ ‖r τ‖)) : Summable (fun τ : ℤ ↦ ‖convSubC p r τ‖) := by
  have hprod : Summable (fun q : ℤ × ℤ ↦ ‖p q.2‖ * ‖r (q.1 - q.2)‖) :=
    shearEquiv.symm.summable_iff.mpr
      (hp.mul_of_nonneg hr (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hsplit := (summable_prod_of_nonneg (f := Function.uncurry fun τ k : ℤ ↦ ‖p k‖ * ‖r (τ - k)‖)
    fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hprod
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_) hsplit.2
  exact (norm_tsum_le_tsum_norm ((hsplit.1 τ).congr fun k ↦ (norm_mul _ _).symm)).trans_eq
    (tsum_congr fun k ↦ norm_mul _ _)

private lemma norm_exp_neg_I_mul_wk (ω : ℝ) (τ : ℤ) :
    ‖Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ω : ℂ) * (τ : ℂ) = (((-(ω * (τ : ℝ)) : ℝ) : ℂ) * Complex.I) by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma dtftResponse_convSubC {p r : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖))
    (hr : Summable (fun τ : ℤ ↦ ‖r τ‖)) (ω : ℝ) : ProbabilityTheory.dtftResponse (convSubC p r) ω =
      ProbabilityTheory.dtftResponse p ω * ProbabilityTheory.dtftResponse r ω := by
  let f : ℤ → ℂ := fun k ↦ p k * Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ))
  let g : ℤ → ℂ := fun u ↦ r u * Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ))
  have hf : Summable (fun k ↦ ‖f k‖) :=
    hp.congr fun k ↦ by dsimp only [f]; rw [norm_mul, norm_exp_neg_I_mul_wk, mul_one]
  have hg : Summable (fun u ↦ ‖g u‖) :=
    hr.congr fun u ↦ by dsimp only [g]; rw [norm_mul, norm_exp_neg_I_mul_wk, mul_one]
  have hprod : Summable (fun q : ℤ × ℤ ↦ f q.2 * g (q.1 - q.2)) :=
    shearEquiv.symm.summable_iff.mpr (summable_mul_of_summable_norm hf hg)
  rw [ProbabilityTheory.dtftResponse_apply, ProbabilityTheory.dtftResponse_apply,
    ProbabilityTheory.dtftResponse_apply]
  change ∑' τ : ℤ, convSubC p r τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
    (∑' k : ℤ, f k) * (∑' u : ℤ, g u)
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← shearEquiv.symm.tsum_eq]
  change ∑' τ : ℤ, convSubC p r τ * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
    ∑' q : ℤ × ℤ, f q.2 * g (q.1 - q.2)
  rw [hprod.tsum_prod]; refine tsum_congr fun τ ↦ ?_; dsimp only [convSubC]; rw [← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_; dsimp only [f, g]; rw [mul_mul_mul_comm]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma dtftResponse_star_comp_neg (p : ℤ → ℂ) (ω : ℝ) :
    ProbabilityTheory.dtftResponse (fun k : ℤ ↦ star (p (-k))) ω =
      star (ProbabilityTheory.dtftResponse p ω) := by
  rw [ProbabilityTheory.dtftResponse_apply, ProbabilityTheory.dtftResponse_apply,
    Complex.star_def, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change (starRingEnd ℂ) (p (- -k)) * Complex.exp (-Complex.I * (ω : ℂ) * ((-k : ℤ) : ℂ)) =
    (starRingEnd ℂ) (p k * Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)))
  rw [neg_neg, map_mul]; congr 1; rw [← Complex.exp_conj]; congr 1; simp

/-- **Parseval's theorem for $\ell^1$-stable discrete-time LTI filters.** -/
theorem filterH2NormSq_eq_tsum_sq {h : ℤ → ℝ} (hh : Summable (fun k : ℤ ↦ |h k|)) :
    filterH2NormSq h = ∑' k : ℤ, (h k) ^ 2 := by
  let hC : ℤ → ℂ := fun k ↦ (h k : ℂ)
  let hrev : ℤ → ℂ := fun k ↦ star (hC (-k))
  have hhC : Summable (fun k : ℤ ↦ ‖hC k‖) := by simpa [hC] using hh
  have hhrev : Summable (fun k : ℤ ↦ ‖hrev k‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr hhC).congr fun k ↦ by simp [hrev]
  have hg_dtft : ProbabilityTheory.dtftResponse (convSubC hrev hC) =
      fun ω : ℝ ↦ ((‖freqResponse h ω‖ ^ 2 : ℝ) : ℂ) := funext fun ω ↦ by
    dsimp only [hrev]
    rw [dtftResponse_convSubC hhrev hhC ω, dtftResponse_star_comp_neg hC ω, mul_comm,
      Complex.star_def, Complex.mul_conj', freqResponse_eq_dtftResponse]; norm_cast
  have hint : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ ω in -Real.pi..Real.pi, ((‖freqResponse h ω‖ ^ 2 : ℝ) : ℂ)) =
      ((filterH2NormSq h : ℝ) : ℂ) := by
    rw [filterH2NormSq_def, intervalIntegral.integral_ofReal]; push_cast; rfl
  have hinv := dtftResponse_inverse_integral (summable_norm_convSubC hhrev hhC) 0
  rw [hg_dtft] at hinv; simp only [Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, hint] at hinv
  refine Complex.ofReal_injective (hinv.trans ?_)
  dsimp only [hrev]; rw [convSubC_comp_neg, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by
    simp only [hC, zero_add, Complex.star_def, Complex.conj_ofReal, sq]; push_cast; rfl

private lemma integrable_tsum_of_lintegral_ne_top {E : Type*} [NormedAddCommGroup E]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E] {μ : Measure Ω} {G : ℤ → Ω → E}
    (hG_meas : ∀ k : ℤ, AEStronglyMeasurable (G k) μ)
    (hG_top : (∑' k : ℤ, ∫⁻ ω, ‖G k ω‖ₑ ∂μ) ≠ ∞) : Integrable (fun ω ↦ ∑' k : ℤ, G k ω) μ := by
  refine ⟨AEStronglyMeasurable.tsum hG_meas, ?_⟩; dsimp [HasFiniteIntegral]
  calc (∫⁻ ω, ‖∑' k : ℤ, G k ω‖ₑ ∂μ)
      ≤ ∫⁻ ω, (∑' k : ℤ, ‖G k ω‖ₑ) ∂μ := lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' k : ℤ, ∫⁻ ω, ‖G k ω‖ₑ ∂μ := lintegral_tsum fun k ↦ (hG_meas k).eNorm
    _ < ∞ := hG_top.lt_top

private lemma ae_summable_and_integrable_of_summable_integral_norm
    {μ : Measure Ω} {F : ℤ → Ω → ℂ} (hF_int : ∀ k : ℤ, Integrable (F k) μ)
    (hF_sum : Summable (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun k : ℤ ↦ ‖F k ω‖)) ∧ Integrable (fun ω ↦ ∑' k : ℤ, F k ω) μ ∧
      (∫ ω, (∑' k : ℤ, F k ω) ∂μ) = ∑' k : ℤ, ∫ ω, F k ω ∂μ ∧
      (∫ ω, ‖∑' k : ℤ, F k ω‖ ∂μ) ≤ ∑' k : ℤ, ∫ ω, ‖F k ω‖ ∂μ := by
  have hlint : ∀ k : ℤ, ∫⁻ ω, ‖F k ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, ‖F k ω‖ ∂μ) := fun k ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hF_int k).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun ω ↦ (ofReal_norm (F k ω)).symm
  have htop : (∑' k : ℤ, ∫⁻ ω, ‖F k ω‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hmeas_enorm : ∀ k : ℤ, AEMeasurable (fun ω ↦ ‖F k ω‖ₑ) μ := fun k ↦ (hF_int k).1.eNorm
  have hae : ∀ᵐ ω ∂μ, Summable (fun k : ℤ ↦ ‖F k ω‖) :=
    (ae_lt_top' (AEMeasurable.tsum hmeas_enorm) (by rwa [lintegral_tsum hmeas_enorm])).mono
      fun ω hω ↦ NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
  have hint_tsum := integrable_tsum_of_lintegral_ne_top (fun k ↦ (hF_int k).1) htop
  have habs_le : (∫ ω, ‖∑' k : ℤ, F k ω‖ ∂μ) ≤ ∑' k : ℤ, ∫ ω, ‖F k ω‖ ∂μ := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm (fun k ↦ (hF_int k).norm)
      (by simpa only [norm_norm] using hF_sum)]
    exact integral_mono_ae hint_tsum.norm (integrable_tsum_of_lintegral_ne_top
      (fun k ↦ (hF_int k).norm.1) (by simpa only [eNorm_norm] using htop))
      (hae.mono fun _ ↦ norm_tsum_le_tsum_norm)
  exact ⟨hae, hint_tsum, (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm,
    habs_le⟩

private lemma integral_norm_mul_le_of_memLp {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤ ((∫ ω, ‖f ω‖ ^ 2 ∂μ) + (∫ ω, ‖g ω‖ ^ 2 ∂μ)) / 2 := by
  have hfsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hgsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  calc ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤ ∫ ω, ((‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) ∂μ :=
        integral_mono (hf.norm.integrable_mul hg.norm) ((hfsq.add hgsq).div_const 2)
          fun ω ↦ by have h := sq_nonneg (‖f ω‖ - ‖g ω‖); linarith
    _ = ((∫ ω, ‖f ω‖ ^ 2 ∂μ) + (∫ ω, ‖g ω‖ ^ 2 ∂μ)) / 2 := by
      rw [integral_div, integral_add hfsq hgsq]

private lemma ae_summable_intFilterConv {x : ℤ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx_L2 : ∀ t : ℤ, MemLp (x t) 2 μ) {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ Cx)
    {p : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖)) (n : ℤ) :
    (∀ᵐ ω ∂μ, Summable (fun k : ℤ ↦ ‖p k * x (n - k) ω‖)) ∧ Integrable (ltiFilterComplex p x n) μ ∧
      (∫ ω, ltiFilterComplex p x n ω ∂μ) = ∑' k : ℤ, p k * ∫ ω, x (n - k) ω ∂μ := by
  let F : ℤ → Ω → ℂ := fun k ω ↦ p k * x (n - k) ω
  have hF_int : ∀ k : ℤ, Integrable (F k) μ :=
    fun k ↦ ((hx_L2 (n - k)).integrable one_le_two).const_mul (p k)
  have hF_sum : Summable (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hp.mul_right ((Cx + 1) / 2))
    rw [show (fun ω ↦ ‖F k ω‖) = fun ω ↦ ‖p k‖ * ‖x (n - k) ω‖ from
      funext fun ω ↦ norm_mul _ _, integral_const_mul]
    have hnle := integral_norm_mul_le_of_memLp (hx_L2 (n - k)) (memLp_const (1 : ℂ))
    simp only [norm_one, mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hnle
    exact mul_le_mul_of_nonneg_left (hnle.trans (by linarith [hCx (n - k)])) (norm_nonneg _)
  obtain ⟨hae, hint, htsum, _⟩ := ae_summable_and_integrable_of_summable_integral_norm hF_int hF_sum
  refine ⟨hae, hint, ?_⟩
  change (∫ ω, (∑' k : ℤ, F k ω) ∂μ) = ∑' k : ℤ, p k * ∫ ω, x (n - k) ω ∂μ
  rw [htsum]; exact tsum_congr fun k ↦ integral_const_mul (p k) _

private lemma integral_intFilterConv_mul_left {x w : ℤ → Ω → ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx_L2 : ∀ t : ℤ, MemLp (x t) 2 μ)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ Cx)
    {p : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖))
    (hw_int : ∀ s t : ℤ, Integrable (fun ω ↦ x s ω * w t ω) μ)
    {C : ℝ} (hC : ∀ s t : ℤ, ∫ ω, ‖x s ω * w t ω‖ ∂μ ≤ C) (n m : ℤ) :
    Integrable (fun ω ↦ ltiFilterComplex p x n ω * w m ω) μ ∧
      (∫ ω, ltiFilterComplex p x n ω * w m ω ∂μ) = ∑' k : ℤ, p k * ∫ ω, x (n - k) ω * w m ω ∂μ ∧
      (∫ ω, ‖ltiFilterComplex p x n ω * w m ω‖ ∂μ) ≤ (∑' k : ℤ, ‖p k‖) * C := by
  let F : ℤ → Ω → ℂ := fun k ω ↦ p k * (x (n - k) ω * w m ω)
  have hF_int : ∀ k : ℤ, Integrable (F k) μ := fun k ↦ (hw_int (n - k) m).const_mul (p k)
  have hF_le : ∀ k : ℤ, ∫ ω, ‖F k ω‖ ∂μ ≤ ‖p k‖ * C := fun k ↦ by
    rw [show (fun ω ↦ ‖F k ω‖) = fun ω ↦ ‖p k‖ * ‖x (n - k) ω * w m ω‖ from
      funext fun ω ↦ norm_mul _ _, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC (n - k) m) (norm_nonneg _)
  have hF_sum : Summable (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_le (hp.mul_right C)
  obtain ⟨_, hint_tsum, htsum_eq, habs_le⟩ :=
    ae_summable_and_integrable_of_summable_integral_norm hF_int hF_sum
  have hae_eq : (fun ω ↦ ltiFilterComplex p x n ω * w m ω) =ᵐ[μ] fun ω ↦ ∑' k : ℤ, F k ω := by
    filter_upwards [(ae_summable_intFilterConv hx_L2 hCx hp n).1] with ω _
    rw [ltiFilterComplex_apply, ProbabilityTheory.intFilterConv_apply, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by dsimp only [F]; ring
  refine ⟨hint_tsum.congr hae_eq.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae_eq, htsum_eq]; exact tsum_congr fun k ↦ integral_const_mul (p k) _
  · rw [integral_congr_ae (hae_eq.mono fun _ hω ↦ congrArg norm hω)]
    exact habs_le.trans
      ((Summable.tsum_le_tsum hF_le hF_sum (hp.mul_right C)).trans_eq tsum_mul_right)

private lemma integral_intFilterConv_mul_star {x y : ℤ → Ω → ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx_L2 : ∀ t : ℤ, MemLp (x t) 2 μ)
    {Cx : ℝ} (hCx : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ Cx) (hy_L2 : ∀ t : ℤ, MemLp (y t) 2 μ)
    {Cy : ℝ} (hCy : ∀ t : ℤ, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤ Cy) {p q : ℤ → ℂ}
    (hp : Summable (fun k : ℤ ↦ ‖p k‖)) (hq : Summable (fun m : ℤ ↦ ‖q m‖)) (n m : ℤ) :
    Integrable (fun ω ↦ ltiFilterComplex p x n ω * star (ltiFilterComplex q y m ω)) μ ∧
      (∫ ω, ltiFilterComplex p x n ω * star (ltiFilterComplex q y m ω) ∂μ) =
        ∑' k : ℤ, ∑' l : ℤ, p k * star (q l) * ∫ ω, x (n - k) ω * star (y (m - l) ω) ∂μ := by
  let C : ℝ := (Cx + Cy) / 2
  have hC : ∀ s t : ℤ, ∫ ω, ‖x s ω * star (y t ω)‖ ∂μ ≤ C := fun s t ↦ by
    have h := integral_norm_mul_le_of_memLp (hx_L2 s) (hy_L2 t)
    rw [show (fun ω ↦ ‖x s ω * star (y t ω)‖) = fun ω ↦ ‖x s ω‖ * ‖y t ω‖ from
      funext fun ω ↦ by rw [norm_mul, Complex.star_def, Complex.norm_conj]]
    dsimp only [C]; linarith [hCx s, hCy t]
  let q' : ℤ → ℂ := fun l ↦ star (q l)
  let y' : ℤ → Ω → ℂ := fun u ω ↦ star (y u ω)
  have hq' : Summable (fun l : ℤ ↦ ‖q' l‖) :=
    hq.congr fun l ↦ by simp only [q', Complex.star_def, Complex.norm_conj]
  have hy'_L2 : ∀ t : ℤ, MemLp (y' t) 2 μ := fun t ↦ (hy_L2 t).star
  have hCy' : ∀ t : ℤ, ∫ ω, ‖y' t ω‖ ^ 2 ∂μ ≤ Cy :=
    fun t ↦ by simpa only [y', Complex.star_def, Complex.norm_conj] using hCy t
  have hstep1 := fun s t ↦ integral_intFilterConv_mul_left hx_L2 hCx hp
    (fun u v ↦ (hx_L2 u).integrable_mul (hy'_L2 v)) hC s t
  have hstep2 := integral_intFilterConv_mul_left (w := ltiFilterComplex p x) hy'_L2 hCy' hq'
    (fun s t ↦ by simp_rw [mul_comm (y' s _) (ltiFilterComplex p x t _)]; exact (hstep1 t s).1)
    (fun s t ↦ by rw [show (fun ω ↦ ‖y' s ω * ltiFilterComplex p x t ω‖) =
          fun ω ↦ ‖ltiFilterComplex p x t ω * y' s ω‖ from
        funext fun ω ↦ by rw [norm_mul, norm_mul, mul_comm]]; exact (hstep1 t s).2.2) m n
  have heq : (fun ω ↦ ltiFilterComplex p x n ω * star (ltiFilterComplex q y m ω)) =
      fun ω ↦ ltiFilterComplex q' y' m ω * ltiFilterComplex p x n ω := funext fun ω ↦ by
    rw [ltiFilterComplex_apply, ltiFilterComplex_apply, ProbabilityTheory.intFilterConv_apply,
      ProbabilityTheory.intFilterConv_apply, Complex.star_def, Complex.conj_tsum, mul_comm]
    congr 1; exact tsum_congr fun l ↦ by rw [map_mul]; rfl
  refine ⟨heq ▸ hstep2.1, ?_⟩; rw [heq, hstep2.2.1]
  have hdouble : (∑' l : ℤ, q' l * ∫ ω, y' (m - l) ω * ltiFilterComplex p x n ω ∂μ) =
      ∑' l : ℤ, ∑' k : ℤ, p k * star (q l) * ∫ ω, x (n - k) ω * star (y (m - l) ω) ∂μ := by
    refine tsum_congr fun l ↦ ?_
    rw [show (∫ ω, y' (m - l) ω * ltiFilterComplex p x n ω ∂μ) =
        ∫ ω, ltiFilterComplex p x n ω * y' (m - l) ω ∂μ from
      integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _), (hstep1 n (m - l)).2.1, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by dsimp only [q', y']; ring
  rw [hdouble]
  let G : ℤ → ℤ → ℂ := fun l k ↦ p k * star (q l) * ∫ ω, x (n - k) ω * star (y (m - l) ω) ∂μ
  have hG_sum : Summable (Function.uncurry G) := by
    refine Summable.of_norm_bounded
      ((hq.mul_of_nonneg hp (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right C)
      fun ⟨l, k⟩ ↦ ?_
    dsimp only [Function.uncurry, G]; rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
    calc ‖p k‖ * ‖q l‖ * ‖∫ ω, x (n - k) ω * star (y (m - l) ω) ∂μ‖
        ≤ (‖p k‖ * ‖q l‖) * C := mul_le_mul_of_nonneg_left
          ((norm_integral_le_integral_norm _).trans (hC (n - k) (m - l))) (by positivity)
      _ = (‖q l‖ * ‖p k‖) * C := by ring
  exact hG_sum.tsum_comm.symm
end LTIHelpers

/-! ### 3. Complex WSS Closure, Complex Spectral Transfer, and Complex Equation (1) -/
section ComplexLTIFiltering
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_norm_sq_eq_complexProcessPower {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hx : ProbabilityTheory.IsComplexWSS x μ) (t : ℤ) :
    ∫ ω, ‖x t ω‖ ^ 2 ∂μ = complexProcessPower x μ := by
  rw [complexProcessPower_apply]
  exact Complex.ofReal_injective ((integral_norm_sq_eq_complexLagAutoCorr_zero hx t).trans
    (integral_norm_sq_eq_complexLagAutoCorr_zero hx 0).symm)

/-- Filtering a complex WSS process $x$ on a probability space through an $\ell^1$-stable complex
LTI filter $p$ yields `ProbabilityTheory.IsComplexWSS (ltiFilterComplex p x) μ`. -/
theorem IsComplexWSS.ltiFilterComplex {x : ℤ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : ProbabilityTheory.IsComplexWSS x μ) {p : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖)) :
    ProbabilityTheory.IsComplexWSS (ltiFilterComplex p x) μ := by
  let y : ℤ → Ω → ℂ := _root_.Papers.arxiv_2505_17877.ltiFilterComplex p x
  have hCx : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ complexProcessPower x μ :=
    fun t ↦ (integral_norm_sq_eq_complexProcessPower hx t).le
  have hmean : ∀ n : ℤ, ProbabilityTheory.complexMean y μ n =
      (∑' k : ℤ, p k) * ProbabilityTheory.complexMean x μ 0 := fun n ↦ by
    rw [ProbabilityTheory.complexMean_apply, (ae_summable_intFilterConv hx.1 hCx hp n).2.2,
      ← tsum_mul_right]
    exact tsum_congr fun k ↦ by rw [← ProbabilityTheory.complexMean_apply, hx.2.1 (n - k)]
  have hL2 : ∀ n : ℤ, MemLp (y n) 2 μ := fun n ↦ by
    rw [memLp_two_iff_integrable_sq_norm (ae_summable_intFilterConv hx.1 hCx hp n).2.1.1,
      show (fun ω ↦ ‖y n ω‖ ^ 2) = fun ω ↦ (y n ω * star (y n ω)).re from
        funext fun ω ↦ by rw [Complex.star_def, Complex.mul_conj']; norm_cast]
    exact Complex.reCLM.integrable_comp
      (integral_intFilterConv_mul_star hx.1 hCx hx.1 hCx hp hp n n).1
  refine ⟨hL2, fun t ↦ by rw [hmean t, hmean 0], fun s t ↦ ?_⟩
  rw [ProbabilityTheory.complexAutoCorr_apply, ProbabilityTheory.complexAutoCorr_apply,
    (integral_intFilterConv_mul_star hx.1 hCx hx.1 hCx hp hp s t).2,
    (integral_intFilterConv_mul_star hx.1 hCx hx.1 hCx hp hp (s - t) 0).2]
  refine tsum_congr fun k ↦ tsum_congr fun l ↦ ?_; congr 1
  rw [← ProbabilityTheory.complexAutoCorr_apply, ← ProbabilityTheory.complexAutoCorr_apply,
    hx.2.2 (s - k) (t - l), hx.2.2 (s - t - k) (0 - l)]; congr 1; ring

/-- Exact complex lag-autocorrelation formula for an $\ell^1$-stable complex LTI filter. -/
theorem complexLagAutoCorr_ltiFilterComplex {x : ℤ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : ProbabilityTheory.IsComplexWSS x μ) {p : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖))
    (τ : ℤ) : complexLagAutoCorr (ltiFilterComplex p x) μ τ =
      filteredComplexAutoCorr p (complexLagAutoCorr x μ) τ := by
  have hCx : ∀ t : ℤ, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ complexProcessPower x μ :=
    fun t ↦ (integral_norm_sq_eq_complexProcessPower hx t).le
  rw [complexLagAutoCorr_apply, ProbabilityTheory.complexAutoCorr_apply,
    (integral_intFilterConv_mul_star hx.1 hCx hx.1 hCx hp hp τ 0).2, filteredComplexAutoCorr_apply]
  refine tsum_congr fun k ↦ tsum_congr fun l ↦ ?_; congr 1
  rw [← ProbabilityTheory.complexAutoCorr_apply, hx.2.2 (τ - k) (0 - l), complexLagAutoCorr_apply]
  congr 1; ring

/-- Absolute summability of the complex lag-autocorrelation of `ltiFilterComplex p x`. -/
theorem summable_norm_complexLagAutoCorr_ltiFilterComplex {x : ℤ → Ω → ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : ProbabilityTheory.IsComplexWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr x μ τ‖)) {p : ℤ → ℂ}
    (hp : Summable (fun k : ℤ ↦ ‖p k‖)) :
    Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr (ltiFilterComplex p x) μ τ‖) := by
  have hp' : Summable (fun m : ℤ ↦ ‖star (p (-m))‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr hp).congr fun m ↦ by simp
  simp_rw [complexLagAutoCorr_ltiFilterComplex hx hp, filteredComplexAutoCorr_eq_convSubC]
  exact summable_norm_convSubC hp (summable_norm_convSubC hp' hsum)

/-- **Complex LTI spectral transfer identity:**
$S_{p * x, p * x}(e^{j\omega}) = |P(e^{j\omega})|^2 S_{xx}(e^{j\omega})$. -/
theorem complexPSD_ltiFilterComplex {x : ℤ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : ProbabilityTheory.IsComplexWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr x μ τ‖)) {p : ℤ → ℂ}
    (hp : Summable (fun k : ℤ ↦ ‖p k‖)) (ω : ℝ) : complexPSD (ltiFilterComplex p x) μ ω =
      ((‖freqResponseComplex p ω‖ ^ 2 : ℝ) : ℂ) * complexPSD x μ ω := by
  have hp' : Summable (fun m : ℤ ↦ ‖star (p (-m))‖) :=
    ((Equiv.neg ℤ).summable_iff.mpr hp).congr fun m ↦ by simp
  have heq : complexLagAutoCorr (ltiFilterComplex p x) μ =
      convSubC p (convSubC (fun m : ℤ ↦ star (p (-m))) (complexLagAutoCorr x μ)) := by
    ext τ; rw [complexLagAutoCorr_ltiFilterComplex hx hp, filteredComplexAutoCorr_eq_convSubC]
  rw [complexPSD_apply, heq, dtftResponse_convSubC hp (summable_norm_convSubC hp' hsum) ω,
    dtftResponse_convSubC hp' hsum ω, dtftResponse_star_comp_neg p ω, ← mul_assoc,
    Complex.star_def, Complex.mul_conj', freqResponseComplex_apply, complexPSD_apply]; norm_cast

/-- **Complex Equation (1) spectral transfer & disturbance power identity:**
$\mathbb{E}[\|(p * x)(n)\|^2] = \frac{1}{2\pi} \int_{-\pi}^{\pi} \|P(e^{j\omega})\|^2
S_{xx}(e^{j\omega}) \, d\omega$. -/
theorem complex_processPower_primaryDisturbance_eq_integral_freqResponse_mul_psd
    {x : ℤ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : ProbabilityTheory.IsComplexWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr x μ τ‖))
    {p : ℤ → ℂ} (hp : Summable (fun k : ℤ ↦ ‖p k‖)) (n : ℤ) :
    ((∫ ω, ‖ltiFilterComplex p x n ω‖ ^ 2 ∂μ : ℝ) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω in -Real.pi..Real.pi,
          ((‖freqResponseComplex p ω‖ ^ 2 : ℝ) : ℂ) * complexPSD x μ ω := by
  rw [complex_wiener_khinchin_processPower (IsComplexWSS.ltiFilterComplex hx hp)
    (summable_norm_complexLagAutoCorr_ltiFilterComplex hx hsum hp) n]
  exact congrArg _
    (intervalIntegral.integral_congr fun ω _ ↦ complexPSD_ltiFilterComplex hx hsum hp ω)
end ComplexLTIFiltering

/-! ### 4. Real WSS Closure, Spectral Transfer, and Equation (1) -/
section RealLTIFiltering
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_ofReal_complex {μ : Measure Ω} (f : Ω → ℝ) (hf : Integrable f μ) :
    ∫ ω, (f ω : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma ae_ltiFilter_eq_ltiFilterComplex {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (n : ℤ) : (fun ω ↦ ((ltiFilter p x n ω : ℝ) : ℂ)) =ᵐ[μ]
      ltiFilterComplex (fun k ↦ (p k : ℂ)) (fun m ω ↦ (x m ω : ℂ)) n := by
  have hCx : ∀ t : ℤ, ∫ ω, ‖(x t ω : ℂ)‖ ^ 2 ∂μ ≤ processPower x μ :=
    fun t ↦ by simpa [Real.norm_eq_abs, sq_abs] using (hx.integral_sq_eq_processPower t).le
  have hpC : Summable (fun k : ℤ ↦ ‖(p k : ℂ)‖) := by simpa using hp
  filter_upwards [(ae_summable_intFilterConv hx.isComplexWSS.1 hCx hpC n).1] with ω _
  exact ltiFilter_eq_intFilterConv

/-- Filtering a zero-mean WSS process $x$ through an $\ell^1$-stable LTI filter $p$ yields a
zero-mean WSS process `ltiFilter p x`. -/
theorem IsZeroMeanWSS.ltiFilter {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : IsZeroMeanWSS x μ) {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) :
    IsZeroMeanWSS (ltiFilter p x) μ := by
  let d : ℤ → Ω → ℝ := _root_.Papers.arxiv_2505_17877.ltiFilter p x
  let xC : ℤ → Ω → ℂ := fun m ω ↦ (x m ω : ℂ)
  let pC : ℤ → ℂ := fun k ↦ (p k : ℂ)
  have hpC : Summable (fun k : ℤ ↦ ‖pC k‖) := by simpa [pC] using hp
  have hdC := IsComplexWSS.ltiFilterComplex hx.isComplexWSS hpC
  have hCx : ∀ t : ℤ, ∫ ω, ‖xC t ω‖ ^ 2 ∂μ ≤ processPower x μ := fun t ↦ by
    dsimp only [xC]; simpa [Real.norm_eq_abs, sq_abs] using (hx.integral_sq_eq_processPower t).le
  have hae := fun n ↦ ae_ltiFilter_eq_ltiFilterComplex hx hp n
  have hL2 : ∀ n : ℤ, MemLp (d n) 2 μ := fun n ↦ by
    have hre : MemLp (fun ω ↦ ((d n ω : ℝ) : ℂ).re) 2 μ :=
      Complex.reCLM.comp_memLp' ((hdC.1 n).ae_eq (hae n).symm)
    simpa only [Complex.ofReal_re] using hre
  have hmean : ∀ n : ℤ, ∫ ω, d n ω ∂μ = 0 := fun n ↦ by
    refine Complex.ofReal_injective ?_
    rw [← integral_ofReal_complex _ ((hL2 n).integrable one_le_two), integral_congr_ae (hae n),
      (ae_summable_intFilterConv hx.isComplexWSS.1 hCx hpC n).2.2, Complex.ofReal_zero]
    have hzero : ∀ k : ℤ, pC k * ∫ ω, ((x (n - k) ω : ℝ) : ℂ) ∂μ = 0 := fun k ↦ by
      rw [integral_ofReal_complex _ ((hx.memLp (n - k)).integrable one_le_two),
        hx.integral_eq_zero (n - k), Complex.ofReal_zero, mul_zero]
    exact (tsum_congr hzero).trans tsum_zero
  refine ⟨⟨hL2, fun t ↦ by rw [hmean t, hmean 0], fun t s ↦ ?_⟩, hmean⟩
  have hcov : ∀ u v : ℤ, ((cov[d u, d v; μ] : ℝ) : ℂ) =
      ProbabilityTheory.complexAutoCorr (ltiFilterComplex pC xC) μ u v := fun u v ↦ by
    rw [covariance_eq_sub (hL2 u) (hL2 v), hmean u, hmean v, zero_mul, sub_zero,
      ProbabilityTheory.complexAutoCorr_apply,
      ← integral_ofReal_complex _ ((hL2 u).integrable_mul (hL2 v))]
    refine integral_congr_ae ?_; filter_upwards [hae u, hae v] with ω hu hv
    change ((d u ω * d v ω : ℝ) : ℂ) =
      ltiFilterComplex pC xC u ω * star (ltiFilterComplex pC xC v ω)
    rw [← hu, ← hv, Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
  exact Complex.ofReal_injective (by rw [hcov t s, hcov (t - s) 0, hdC.2.2 t s])

private lemma complexLagAutoCorr_ltiFilterComplex_ofReal {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (τ : ℤ) :
    complexLagAutoCorr (ltiFilterComplex (fun k ↦ (p k : ℂ)) (fun m ω ↦ (x m ω : ℂ))) μ τ =
      (autoCorr (ltiFilter p x) μ τ : ℂ) := by
  have h1 : complexLagAutoCorr (ltiFilterComplex (fun k ↦ (p k : ℂ)) (fun m ω ↦ (x m ω : ℂ))) μ τ =
      complexLagAutoCorr (fun n ω ↦ (ltiFilter p x n ω : ℂ)) μ τ := by
    rw [complexLagAutoCorr_apply, complexLagAutoCorr_apply,
      ProbabilityTheory.complexAutoCorr_apply, ProbabilityTheory.complexAutoCorr_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae_ltiFilter_eq_ltiFilterComplex hx hp τ,
      ae_ltiFilter_eq_ltiFilterComplex hx hp 0] with ω hτ h0; rw [hτ, h0]
  rw [h1, (hx.ltiFilter hp).complexLagAutoCorr_ofReal τ]

/-- Exact autocorrelation formula for an LTI-filtered zero-mean WSS process. -/
theorem autoCorr_ltiFilter {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : IsZeroMeanWSS x μ) {p : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|)) (τ : ℤ) :
    autoCorr (ltiFilter p x) μ τ = filteredAutoCorr p (autoCorr x μ) τ := by
  let pC : ℤ → ℂ := fun k ↦ (p k : ℂ)
  have hpC : Summable (fun k : ℤ ↦ ‖pC k‖) := by simpa [pC] using hp
  have h1 := (complexLagAutoCorr_ltiFilterComplex_ofReal hx hp τ).symm
  have h2 := complexLagAutoCorr_ltiFilterComplex hx.isComplexWSS hpC τ
  refine Complex.ofReal_injective (h1.trans (h2.trans ?_))
  rw [filteredComplexAutoCorr_apply, filteredAutoCorr_apply, filteredCrossCorr_apply,
    Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_; rw [Complex.ofReal_tsum]; refine tsum_congr fun l ↦ ?_
  rw [hx.complexLagAutoCorr_ofReal (τ - k + l)]
  simp only [pC, Complex.star_def, Complex.conj_ofReal]; push_cast; rfl

private lemma integral_mul_ltiFilter_right {z y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hz : IsZeroMeanWSS z μ) (hy : IsZeroMeanWSS y μ) {q : ℤ → ℝ}
    (hq : Summable (fun m : ℤ ↦ |q m|)) (n m : ℤ) :
    Integrable (fun ω ↦ z n ω * ltiFilter q y m ω) μ ∧ (∫ ω, z n ω * ltiFilter q y m ω ∂μ) =
        ∑' l : ℤ, q l * ∫ ω, z n ω * y (m - l) ω ∂μ := by
  let zC : ℤ → Ω → ℂ := fun t ω ↦ (z t ω : ℂ)
  let yC : ℤ → Ω → ℂ := fun t ω ↦ (y t ω : ℂ)
  let qC : ℤ → ℂ := fun l ↦ (q l : ℂ)
  have hqC : Summable (fun l : ℤ ↦ ‖qC l‖) := by simpa [qC] using hq
  have hCy : ∀ t : ℤ, ∫ ω, ‖yC t ω‖ ^ 2 ∂μ ≤ processPower y μ := fun t ↦ by
    dsimp only [yC]; simpa [Real.norm_eq_abs, sq_abs] using (hy.integral_sq_eq_processPower t).le
  have hC : ∀ s t : ℤ, ∫ ω, ‖yC s ω * zC t ω‖ ∂μ ≤ (processPower y μ + processPower z μ) / 2 :=
    fun s t ↦ by
      have h := integral_norm_mul_le_of_memLp (hy.isComplexWSS.1 s) (hz.isComplexWSS.1 t)
      have h1 : (∫ ω, ‖yC s ω‖ ^ 2 ∂μ) = processPower y μ := by
        dsimp only [yC]; simpa [Real.norm_eq_abs, sq_abs] using hy.integral_sq_eq_processPower s
      have h2 : (∫ ω, ‖zC t ω‖ ^ 2 ∂μ) = processPower z μ := by
        dsimp only [zC]; simpa [Real.norm_eq_abs, sq_abs] using hz.integral_sq_eq_processPower t
      rw [h1, h2] at h; exact (integral_congr_ae (ae_of_all _ fun ω ↦ norm_mul _ _)).le.trans h
  obtain ⟨hintC, htsumC, _⟩ := integral_intFilterConv_mul_left hy.isComplexWSS.1 hCy hqC
    (fun s t ↦ (hy.isComplexWSS.1 s).integrable_mul (hz.isComplexWSS.1 t)) hC m n
  have hae_eq : (fun ω ↦ ((z n ω * ltiFilter q y m ω : ℝ) : ℂ)) =ᵐ[μ]
      fun ω ↦ ltiFilterComplex qC yC m ω * zC n ω := by
    filter_upwards [ae_ltiFilter_eq_ltiFilterComplex hy hq m] with ω hω
    change ((z n ω * ltiFilter q y m ω : ℝ) : ℂ) = ltiFilterComplex qC yC m ω * (z n ω : ℂ)
    rw [← hω]; push_cast; ring
  have hint : Integrable (fun ω ↦ z n ω * ltiFilter q y m ω) μ := by
    have hre : Integrable (fun ω ↦ ((z n ω * ltiFilter q y m ω : ℝ) : ℂ).re) μ :=
      Complex.reCLM.integrable_comp (hintC.congr hae_eq.symm)
    simpa only [Complex.ofReal_re] using hre
  refine ⟨hint, Complex.ofReal_injective ?_⟩
  rw [← integral_ofReal_complex _ hint, integral_congr_ae hae_eq, htsumC, Complex.ofReal_tsum]
  refine tsum_congr fun l ↦ ?_
  have hmul : (∫ ω, yC (m - l) ω * zC n ω ∂μ) = ∫ ω, ((z n ω * y (m - l) ω : ℝ) : ℂ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [yC, zC]; push_cast; ring)
  rw [hmul, integral_ofReal_complex (fun ω ↦ z n ω * y (m - l) ω)
    ((hz.memLp n).integrable_mul (hy.memLp (m - l)))]
  simp only [qC]; push_cast; rfl

/-- Filtering $y$ of a jointly zero-mean WSS pair $(x, y)$ by an $\ell^1$-stable filter $q$
preserves joint zero-mean WSS. -/
theorem IsJointlyZeroMeanWSS.ltiFilter_right {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ) {q : ℤ → ℝ}
    (hq : Summable (fun m : ℤ ↦ |q m|)) : IsJointlyZeroMeanWSS x (ltiFilter q y) μ := by
  refine ⟨hxy.1, hxy.2.1.ltiFilter hq, fun n m ↦ ?_⟩
  rw [(integral_mul_ltiFilter_right hxy.1 hxy.2.1 hq n m).2,
    (integral_mul_ltiFilter_right hxy.1 hxy.2.1 hq 0 (m - n)).2]
  refine tsum_congr fun l ↦ ?_
  rw [hxy.2.2 n (m - l), hxy.2.2 0 (m - n - l), show m - l - n = m - n - l - 0 by ring]

/-- Filtering $x$ of a jointly zero-mean WSS pair $(x, y)$ by an $\ell^1$-stable filter $p$
preserves joint zero-mean WSS. -/
theorem IsJointlyZeroMeanWSS.ltiFilter_left {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hxy : IsJointlyZeroMeanWSS x y μ) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) :
    IsJointlyZeroMeanWSS (ltiFilter p x) y μ := (hxy.symm.ltiFilter_right hp).symm

/-- Filtering both processes of a jointly zero-mean WSS pair $(x, y)$ by $\ell^1$-stable filters
preserves joint zero-mean WSS. -/
theorem IsJointlyZeroMeanWSS.ltiFilter {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hxy : IsJointlyZeroMeanWSS x y μ) {p q : ℤ → ℝ} (hp : Summable (fun k : ℤ ↦ |p k|))
    (hq : Summable (fun m : ℤ ↦ |q m|)) : IsJointlyZeroMeanWSS (ltiFilter p x) (ltiFilter q y) μ :=
  (hxy.ltiFilter_left hp).ltiFilter_right hq

/-- Cross-correlation formula between $x$ and `ltiFilter q y` for jointly zero-mean WSS $(x, y)$. -/
theorem crossCorr_ltiFilter_right {x y : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hxy : IsJointlyZeroMeanWSS x y μ) {q : ℤ → ℝ} (hq : Summable (fun m : ℤ ↦ |q m|)) (τ : ℤ) :
    crossCorr x (ltiFilter q y) μ τ = ∑' m : ℤ, q m * crossCorr x y μ (τ + m) := by
  rw [crossCorr_apply, (integral_mul_ltiFilter_right hxy.1 hxy.2.1 hq 0 (-τ)).2]
  refine tsum_congr fun m ↦ ?_; rw [crossCorr_apply, show -τ - m = -(τ + m) by ring]

/-- Absolute summability of the autocorrelation of `ltiFilter p x`. -/
theorem summable_abs_autoCorr_ltiFilter {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : IsZeroMeanWSS x μ) (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) :
    Summable (fun τ : ℤ ↦ |autoCorr (ltiFilter p x) μ τ|) := by
  have hsumC : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr (fun m ω ↦ (x m ω : ℂ)) μ τ‖) := by
    simpa only [hx.complexLagAutoCorr_ofReal, Complex.norm_real, Real.norm_eq_abs] using hsum
  refine (summable_norm_complexLagAutoCorr_ltiFilterComplex
    hx.isComplexWSS hsumC (by simpa using hp : Summable fun k ↦ ‖(p k : ℂ)‖)).congr fun τ ↦ ?_
  rw [complexLagAutoCorr_ltiFilterComplex_ofReal hx hp τ, Complex.norm_real, Real.norm_eq_abs]

/-- **LTI spectral transfer identity (complex PSD):**
$S_{p * x, p * x}(e^{j\omega}) = |P(e^{j\omega})|^2 S_{xx}(e^{j\omega})$. -/
theorem powerSpectralDensity_ltiFilter {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : IsZeroMeanWSS x μ) (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (ω : ℝ) : powerSpectralDensity (ltiFilter p x) μ ω =
      (‖freqResponse p ω‖ ^ 2 : ℂ) * powerSpectralDensity x μ ω := by
  have hsumC : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr (fun m ω' ↦ (x m ω' : ℂ)) μ τ‖) := by
    simpa only [hx.complexLagAutoCorr_ofReal, Complex.norm_real, Real.norm_eq_abs] using hsum
  have hC := complexPSD_ltiFilterComplex hx.isComplexWSS hsumC
    (by simpa using hp : Summable fun k ↦ ‖(p k : ℂ)‖) ω
  have hleft : complexPSD (ltiFilterComplex (fun k ↦ (p k : ℂ)) (fun m ω' ↦ (x m ω' : ℂ))) μ ω =
      complexPSD (fun n ω' ↦ (ltiFilter p x n ω' : ℂ)) μ ω := by
    simp only [complexPSD_apply]; congr 1; ext τ
    exact (complexLagAutoCorr_ltiFilterComplex_ofReal hx hp τ).trans
      ((hx.ltiFilter hp).complexLagAutoCorr_ofReal τ).symm
  rw [hleft, (hx.ltiFilter hp).complexPSD_ofReal ω, hx.complexPSD_ofReal ω,
    freqResponseComplex_apply, ← freqResponse_eq_dtftResponse] at hC
  simpa only [Complex.ofReal_pow] using hC

/-- **LTI spectral transfer identity (real PSD):**
$\mathrm{Re}(S_{p * x, p * x}(e^{j\omega})) =
  |P(e^{j\omega})|^2 \mathrm{Re}(S_{xx}(e^{j\omega}))$. -/
theorem realPSD_ltiFilter {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hx : IsZeroMeanWSS x μ) (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) (ω : ℝ) :
    realPSD (ltiFilter p x) μ ω = ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω := by
  have h := congrArg Complex.re (powerSpectralDensity_ltiFilter hx hsum hp ω)
  have hcoe : (‖freqResponse p ω‖ ^ 2 : ℂ) = ((‖freqResponse p ω‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [← realPSD_apply, hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← realPSD_apply] at h; exact h

/-- **Primary disturbance power via its own PSD (Equation 1):**
$\sigma_d^2 = \frac{1}{2\pi} \int_{-\pi}^{\pi} S_{dd}(e^{j\omega}) \, d\omega$. -/
theorem processPower_primaryDisturbance_eq_integral_psd {x : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) : processPower (primaryDisturbance p x) μ =
      (1 / (2 * Real.pi)) * ∫ ω in -Real.pi..Real.pi, realPSD (primaryDisturbance p x) μ ω :=
  wiener_khinchin_processPower (hx.ltiFilter hp) (summable_abs_autoCorr_ltiFilter hx hsum hp)

/-- **Primary disturbance power via primary path frequency response and reference PSD
(Equation 1):**
$\sigma_d^2 = \frac{1}{2\pi} \int_{-\pi}^{\pi} |P(e^{j\omega})|^2 S_{xx}(e^{j\omega}) \,
  d\omega$. -/
theorem processPower_primaryDisturbance_eq_integral_freqResponse_mul_psd
    {x : ℤ → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hx : IsZeroMeanWSS x μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr x μ τ|)) {p : ℤ → ℝ}
    (hp : Summable (fun k : ℤ ↦ |p k|)) : processPower (primaryDisturbance p x) μ =
      (1 / (2 * Real.pi)) * ∫ ω in -Real.pi..Real.pi, ‖freqResponse p ω‖ ^ 2 * realPSD x μ ω := by
  rw [processPower_primaryDisturbance_eq_integral_psd hx hsum hp]
  exact congrArg _ (intervalIntegral.integral_congr fun ω _ ↦ realPSD_ltiFilter hx hsum hp ω)
end RealLTIFiltering
end Papers.arxiv_2505_17877
