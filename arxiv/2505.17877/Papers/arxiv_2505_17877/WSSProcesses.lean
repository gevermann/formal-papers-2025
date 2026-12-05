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
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wide-Sense Stationary Processes, DTFT, and the Wiener–Khinchin Theorem

This module formalizes real- and complex-valued zero-mean Wide-Sense Stationary (WSS) stochastic
processes, autocorrelation and cross-correlation functions, the Discrete-Time Fourier Transform
(DTFT) and Power Spectral Density (PSD), the Wiener–Khinchin inverse DTFT theorem, Bochner–Fejér
PSD non-negativity, and bridges to canonical `ProbabilityTheory.IsComplexWSS`,
`ProbabilityTheory.complexAutoCorr`, `ProbabilityTheory.complexCrossCorr`, and
`ProbabilityTheory.dtftResponse` under standard Lean axioms.

## Source correspondence

Corresponds to `neurips_2025_arxiv.tex`:
- Section 4 opening (lines 126–144): WSS definitions (`IsZeroMeanWSS`, `IsJointlyZeroMeanWSS`,
  `autoCorr`, `crossCorr`, `processPower`).
- Section 4, Theorem 1 (lines 146–153): Wiener–Khinchin Theorem for Discrete-Time WSS Processes
  with $R_{vv}(\tau) = \mathbb{E}[v(n) v^*(n - \tau)]$ and
  $\mathbb{E}[|v(n)|^2] = R_{vv}(0) = \frac{1}{2\pi} \int_{-\pi}^{\pi} S_{vv}(e^{j\omega}) \,
  d\omega$.
-/

public section

open ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2505_17877

/-! ### 1. Wide-Sense Stationary (WSS) Processes, Autocorrelation, and Cross-Correlation -/
section WSSProcesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real discrete-time stochastic process $v : \mathbb{Z} \to \Omega \to \mathbb{R}$ is zero-mean
WSS w.r.t. $\mu$ if it is weakly stationary with zero mean. -/
@[expose] def IsZeroMeanWSS (v : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IsWeaklyStationary v μ ∧ ∀ n : ℤ, ∫ ω, v n ω ∂μ = 0
lemma isZeroMeanWSS_def (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsZeroMeanWSS v μ =
      (ProbabilityTheory.IsWeaklyStationary v μ ∧ ∀ n : ℤ, ∫ ω, v n ω ∂μ = 0) := rfl
@[simp, grind =]
lemma isZeroMeanWSS_iff {v : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsZeroMeanWSS v μ ↔
      ProbabilityTheory.IsWeaklyStationary v μ ∧ ∀ n : ℤ, ∫ ω, v n ω ∂μ = 0 := Iff.rfl
lemma IsZeroMeanWSS.isWeaklyStationary {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hv : IsZeroMeanWSS v μ) : ProbabilityTheory.IsWeaklyStationary v μ := hv.1
lemma IsZeroMeanWSS.memLp {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hv : IsZeroMeanWSS v μ) (n : ℤ) : MemLp (v n) 2 μ := hv.1.memLp n
lemma IsZeroMeanWSS.integral_eq_zero {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hv : IsZeroMeanWSS v μ) (n : ℤ) : ∫ ω, v n ω ∂μ = 0 := hv.2 n

/-- Every weak white-noise process is a zero-mean WSS process. -/
theorem IsWhiteNoise.isZeroMeanWSS {ε : ℤ → Ω → ℝ} {σSq : ℝ} {μ : Measure Ω}
    (hε : ProbabilityTheory.IsWhiteNoise ε σSq μ) : IsZeroMeanWSS ε μ :=
  ⟨hε.isWeaklyStationary, hε.integral_eq_zero⟩

/-- Autocorrelation function $R_{vv}(\tau) = \mathbb{E}[v(0) v(-\tau)]$ of $v$. -/
@[expose] noncomputable def autoCorr (v : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) : ℝ :=
  ∫ ω, v 0 ω * v (-τ) ω ∂μ
lemma autoCorr_def (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    autoCorr v μ = fun τ ↦ ∫ ω, v 0 ω * v (-τ) ω ∂μ := rfl
@[simp, grind =]
lemma autoCorr_apply (v : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) :
    autoCorr v μ τ = ∫ ω, v 0 ω * v (-τ) ω ∂μ := rfl

/-- Product expectation $\mathbb{E}[v(n) v(n - \tau)]$ equals lag-$\tau$ autocovariance. -/
theorem IsZeroMeanWSS.integral_mul_sub_eq_autocovariance {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (n τ : ℤ) :
    ∫ ω, v n ω * v (n - τ) ω ∂μ = ProbabilityTheory.autocovariance v μ τ := by
  have hcov := covariance_eq_sub (hv.memLp n) (hv.memLp (n - τ))
  rw [hv.integral_eq_zero n, hv.integral_eq_zero (n - τ), zero_mul, sub_zero,
    hv.isWeaklyStationary.cov_sub_eq_autocovariance n τ] at hcov
  simpa only [Pi.mul_apply] using hcov.symm

/-- For a zero-mean WSS process, `autoCorr` coincides with `autocovariance`. -/
theorem IsZeroMeanWSS.autoCorr_eq_autocovariance {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (τ : ℤ) :
    autoCorr v μ τ = ProbabilityTheory.autocovariance v μ τ := by
  simpa only [autoCorr_apply, zero_sub] using hv.integral_mul_sub_eq_autocovariance 0 τ

/-- Shift-invariance $\mathbb{E}[v(n) v(n - \tau)] = R_{vv}(\tau)$ for a zero-mean WSS process. -/
theorem IsZeroMeanWSS.integral_mul_sub_eq_autoCorr {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (n τ : ℤ) :
    ∫ ω, v n ω * v (n - τ) ω ∂μ = autoCorr v μ τ := by
  rw [hv.integral_mul_sub_eq_autocovariance n τ, hv.autoCorr_eq_autocovariance τ]

/-- Evenness $R_{vv}(-\tau) = R_{vv}(\tau)$ of the autocorrelation function. -/
theorem IsZeroMeanWSS.autoCorr_neg {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (τ : ℤ) :
    autoCorr v μ (-τ) = autoCorr v μ τ := by
  rw [hv.autoCorr_eq_autocovariance (-τ), hv.autoCorr_eq_autocovariance τ,
    hv.isWeaklyStationary.autocovariance_neg τ]

/-- Magnitude bound $|R_{vv}(\tau)| \le R_{vv}(0)$ for a zero-mean WSS process. -/
theorem IsZeroMeanWSS.abs_autoCorr_le {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (τ : ℤ) :
    |autoCorr v μ τ| ≤ autoCorr v μ 0 := by
  rw [hv.autoCorr_eq_autocovariance τ, hv.autoCorr_eq_autocovariance 0]
  exact hv.isWeaklyStationary.abs_autocovariance_le τ

/-- Average power $\sigma_v^2 = \mathbb{E}[v(0)^2]$ of a discrete-time real process. -/
@[expose] noncomputable def processPower (v : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (v 0 ω) ^ 2 ∂μ
lemma processPower_def (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    processPower v μ = ∫ ω, (v 0 ω) ^ 2 ∂μ := rfl
@[simp, grind =]
lemma processPower_apply (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    processPower v μ = ∫ ω, (v 0 ω) ^ 2 ∂μ := rfl

/-- Average process power is always nonnegative. -/
theorem processPower_nonneg (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    0 ≤ processPower v μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Average power coincides with lag-$0$ autocorrelation $R_{vv}(0)$. -/
theorem processPower_eq_autoCorr_zero (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    processPower v μ = autoCorr v μ 0 := by
  simp only [processPower_apply, autoCorr_apply, neg_zero, sq]

/-- Time-invariance of second moment $\mathbb{E}[v(n)^2] = \sigma_v^2$. -/
theorem IsZeroMeanWSS.integral_sq_eq_processPower {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (n : ℤ) :
    ∫ ω, (v n ω) ^ 2 ∂μ = processPower v μ := by
  calc ∫ ω, (v n ω) ^ 2 ∂μ = ∫ ω, v n ω * v (n - 0) ω ∂μ := by simp only [sub_zero, sq]
    _ = autoCorr v μ 0 := hv.integral_mul_sub_eq_autoCorr n 0
    _ = processPower v μ := (processPower_eq_autoCorr_zero v μ).symm

/-- Average power equals marginal variance $\mathrm{Var}_\mu(v(n))$ at every time $n$. -/
theorem IsZeroMeanWSS.processPower_eq_variance {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (n : ℤ) :
    processPower v μ = Var[v n; μ] := by
  rw [processPower_eq_autoCorr_zero v μ, hv.autoCorr_eq_autocovariance 0,
    hv.isWeaklyStationary.autocovariance_zero_eq_variance n]

/-- Two processes $x, y : \mathbb{Z} \to \Omega \to \mathbb{R}$ are jointly zero-mean WSS if each
is zero-mean WSS and $\mathbb{E}[x(n) y(m)]$ depends only on $m - n$. -/
@[expose] def IsJointlyZeroMeanWSS (x y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  IsZeroMeanWSS x μ ∧ IsZeroMeanWSS y μ ∧
    ∀ n m : ℤ, ∫ ω, x n ω * y m ω ∂μ = ∫ ω, x 0 ω * y (m - n) ω ∂μ
lemma isJointlyZeroMeanWSS_def (x y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsJointlyZeroMeanWSS x y μ =
      (IsZeroMeanWSS x μ ∧ IsZeroMeanWSS y μ ∧
        ∀ n m : ℤ, ∫ ω, x n ω * y m ω ∂μ = ∫ ω, x 0 ω * y (m - n) ω ∂μ) := rfl
@[simp, grind =]
lemma isJointlyZeroMeanWSS_iff {x y : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsJointlyZeroMeanWSS x y μ ↔
      IsZeroMeanWSS x μ ∧ IsZeroMeanWSS y μ ∧
        ∀ n m : ℤ, ∫ ω, x n ω * y m ω ∂μ = ∫ ω, x 0 ω * y (m - n) ω ∂μ := Iff.rfl

/-- Cross-correlation function $R_{xy}(\tau) = \mathbb{E}[x(0) y(-\tau)]$. -/
@[expose] noncomputable def crossCorr (x y : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) : ℝ :=
  ∫ ω, x 0 ω * y (-τ) ω ∂μ
lemma crossCorr_def (x y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    crossCorr x y μ = fun τ ↦ ∫ ω, x 0 ω * y (-τ) ω ∂μ := rfl
@[simp, grind =]
lemma crossCorr_apply (x y : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℤ) :
    crossCorr x y μ τ = ∫ ω, x 0 ω * y (-τ) ω ∂μ := rfl

/-- Shift-invariance $\mathbb{E}[x(n) y(n - \tau)] = R_{xy}(\tau)$. -/
theorem IsJointlyZeroMeanWSS.integral_mul_sub_eq_crossCorr {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyZeroMeanWSS x y μ) (n τ : ℤ) :
    ∫ ω, x n ω * y (n - τ) ω ∂μ = crossCorr x y μ τ := by
  rw [hxy.2.2 n (n - τ), crossCorr_apply, sub_sub_cancel_left]

/-- Symmetry of joint zero-mean wide-sense stationarity. -/
theorem IsJointlyZeroMeanWSS.symm {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyZeroMeanWSS x y μ) : IsJointlyZeroMeanWSS y x μ := by
  refine ⟨hxy.2.1, hxy.1, fun n m ↦ ?_⟩
  have h1 : ∫ ω, y n ω * x m ω ∂μ = ∫ ω, x 0 ω * y (n - m) ω ∂μ := by
    simp_rw [mul_comm (y n _) (x m _)]; exact hxy.2.2 m n
  have h2 : ∫ ω, y 0 ω * x (m - n) ω ∂μ = ∫ ω, x 0 ω * y (n - m) ω ∂μ := by
    simp_rw [mul_comm (y 0 _) (x (m - n) _)]
    rw [hxy.2.2 (m - n) 0, zero_sub, neg_sub]
  exact h1.trans h2.symm

/-- Conjugate-lag symmetry $R_{yx}(\tau) = R_{xy}(-\tau)$. -/
theorem IsJointlyZeroMeanWSS.crossCorr_swap {x y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hxy : IsJointlyZeroMeanWSS x y μ) (τ : ℤ) :
    crossCorr y x μ τ = crossCorr x y μ (-τ) := by
  rw [crossCorr_apply, crossCorr_apply]
  simp_rw [mul_comm (y 0 _) (x (-τ) _)]
  rw [hxy.2.2 (-τ) 0, zero_sub]

/-- Every zero-mean WSS process on a probability space is jointly zero-mean WSS with itself. -/
theorem IsZeroMeanWSS.isJointlyZeroMeanWSS_self {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) :
    IsJointlyZeroMeanWSS v v μ := by
  refine ⟨hv, hv, fun n m ↦ ?_⟩
  have h1 : ∫ ω, v n ω * v m ω ∂μ = autoCorr v μ (n - m) := by
    simpa only [sub_sub_cancel] using hv.integral_mul_sub_eq_autoCorr n (n - m)
  have h2 : ∫ ω, v 0 ω * v (m - n) ω ∂μ = autoCorr v μ (n - m) := by
    rw [autoCorr_apply, neg_sub]
  exact h1.trans h2.symm
end WSSProcesses
/-! ### 2. DTFT, Power Spectral Density (PSD), and the Wiener–Khinchin Theorem -/
section WienerKhinchin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Discrete-Time Fourier Transform $\mathcal{F}\{r\}(\omega) = \sum_{\tau \in \mathbb{Z}}
r(\tau) e^{-j \omega \tau}$. -/
@[expose] noncomputable def dtft (r : ℤ → ℝ) (ω : ℝ) : ℂ :=
  ∑' τ : ℤ, (r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))
lemma dtft_def (r : ℤ → ℝ) :
    dtft r = fun ω : ℝ ↦ ∑' τ : ℤ, (r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) :=
  rfl
@[simp, grind =]
lemma dtft_apply (r : ℤ → ℝ) (ω : ℝ) :
    dtft r ω = ∑' τ : ℤ, (r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) := rfl

/-- Bridge connecting real-sequence `dtft` to canonical `ProbabilityTheory.dtftResponse`. -/
theorem dtft_eq_dtftResponse (r : ℤ → ℝ) (ω : ℝ) :
    dtft r ω = ProbabilityTheory.dtftResponse (fun τ ↦ (r τ : ℂ)) ω := rfl

/-- Complex Power Spectral Density $S_{vv}(e^{j\omega}) = \mathcal{F}\{R_{vv}\}(\omega)$. -/
@[expose] noncomputable def powerSpectralDensity (v : ℤ → Ω → ℝ) (μ : Measure Ω) (ω : ℝ) : ℂ :=
  dtft (autoCorr v μ) ω
lemma powerSpectralDensity_def (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    powerSpectralDensity v μ = fun ω ↦ dtft (autoCorr v μ) ω := rfl
@[simp, grind =]
lemma powerSpectralDensity_apply (v : ℤ → Ω → ℝ) (μ : Measure Ω) (ω : ℝ) :
    powerSpectralDensity v μ ω = dtft (autoCorr v μ) ω := rfl

/-- Real-valued Power Spectral Density $\mathrm{Re}(S_{vv}(e^{j\omega}))$. -/
@[expose] noncomputable def realPSD (v : ℤ → Ω → ℝ) (μ : Measure Ω) (ω : ℝ) : ℝ :=
  (powerSpectralDensity v μ ω).re
lemma realPSD_def (v : ℤ → Ω → ℝ) (μ : Measure Ω) :
    realPSD v μ = fun ω ↦ (powerSpectralDensity v μ ω).re := rfl
@[simp, grind =]
lemma realPSD_apply (v : ℤ → Ω → ℝ) (μ : Measure Ω) (ω : ℝ) :
    realPSD v μ ω = (powerSpectralDensity v μ ω).re := rfl

private lemma exp_neg_I_mul_eq (ω : ℝ) (τ : ℤ) :
    Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      Complex.exp (((-(ω * (τ : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma exp_I_mul_eq (ω : ℝ) (τ : ℤ) :
    Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) =
      Complex.exp (((ω * (τ : ℝ) : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma continuous_exp_c_mul_int (c : ℂ) (τ : ℤ) :
    Continuous (fun ω : ℝ ↦ Complex.exp (c * (ω : ℂ) * (τ : ℂ))) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

private lemma norm_dtft_term (r : ℤ → ℝ) (ω : ℝ) (τ : ℤ) :
    ‖(r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))‖ = |r τ| := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, exp_neg_I_mul_eq,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma summable_dtft_term {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    Summable (fun τ : ℤ ↦ (r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))) :=
  Summable.of_norm_bounded (g := fun τ : ℤ ↦ |r τ|) hr fun τ ↦ (norm_dtft_term r ω τ).le

/-- Real part of the DTFT of an $\ell^1(\mathbb{Z})$ real sequence as a cosine series. -/
theorem dtft_re_eq_tsum_cos {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    (dtft r ω).re = ∑' τ : ℤ, r τ * Real.cos (ω * (τ : ℝ)) := by
  rw [dtft_apply, Complex.re_tsum (summable_dtft_term hr ω)]
  refine tsum_congr fun τ ↦ ?_
  rw [exp_neg_I_mul_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- Imaginary part of the DTFT of an even $\ell^1(\mathbb{Z})$ real sequence vanishes. -/
theorem dtft_im_eq_zero_of_even {r : ℤ → ℝ} (heven : ∀ τ : ℤ, r (-τ) = r τ)
    (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    (dtft r ω).im = 0 := by
  rw [dtft_apply, Complex.im_tsum (summable_dtft_term hr ω)]
  let f : ℤ → ℝ := fun τ ↦ -(r τ * Real.sin (ω * (τ : ℝ)))
  have hf : (∑' τ : ℤ, ((r τ : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ))).im) =
      ∑' τ : ℤ, f τ := tsum_congr fun τ ↦ by
    rw [exp_neg_I_mul_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  rw [hf]
  have hneg : (∑' τ : ℤ, f τ) = -(∑' τ : ℤ, f τ) := by
    calc (∑' τ : ℤ, f τ) = ∑' τ : ℤ, f (Equiv.neg ℤ τ) := ((Equiv.neg ℤ).tsum_eq f).symm
      _ = ∑' τ : ℤ, -f τ := tsum_congr fun τ ↦ by
          change -(r (-τ) * Real.sin (ω * ((-τ : ℤ) : ℝ))) = - -(r τ * Real.sin (ω * (τ : ℝ)))
          rw [heven τ, Int.cast_neg, mul_neg, Real.sin_neg, mul_neg, neg_neg]
      _ = -(∑' τ : ℤ, f τ) := tsum_neg
  linarith

/-- DTFT of an even $\ell^1(\mathbb{Z})$ real sequence is purely real. -/
theorem dtft_eq_ofReal_re_of_even {r : ℤ → ℝ} (heven : ∀ τ : ℤ, r (-τ) = r τ)
    (hr : Summable (fun τ : ℤ ↦ |r τ|)) (ω : ℝ) :
    dtft r ω = ((dtft r ω).re : ℂ) := by
  apply Complex.ext
  · simp
  · rw [dtft_im_eq_zero_of_even heven hr ω, Complex.ofReal_im]

/-- Continuity of the DTFT of an $\ell^1(\mathbb{Z})$ sequence. -/
theorem continuous_dtft {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) :
    Continuous (dtft r) := by
  rw [dtft_def]
  exact continuous_tsum (fun τ ↦ continuous_const.mul (continuous_exp_c_mul_int (-Complex.I) τ))
    hr fun τ ω ↦ (norm_dtft_term r ω τ).le

/-- Continuity of the real part of the DTFT of an $\ell^1(\mathbb{Z})$ sequence. -/
theorem continuous_dtft_re {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) :
    Continuous (fun ω ↦ (dtft r ω).re) :=
  Complex.continuous_re.comp (continuous_dtft hr)

/-- Complex PSD of a zero-mean WSS process coincides with the coercion of `realPSD`. -/
theorem IsZeroMeanWSS.powerSpectralDensity_eq_ofReal_realPSD {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (ω : ℝ) :
    powerSpectralDensity v μ ω = (realPSD v μ ω : ℂ) :=
  dtft_eq_ofReal_re_of_even hv.autoCorr_neg hsum ω

/-- Continuity of `realPSD` for a process with $\ell^1(\mathbb{Z})$ autocorrelation. -/
theorem continuous_realPSD {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) :
    Continuous (realPSD v μ) :=
  continuous_dtft_re hsum

private lemma intervalIntegral_exp_I_mul_int (k : ℤ) :
    (∫ ω in -Real.pi..Real.pi, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    push_cast; ring
  · rw [ite_eq_right hk]
    let c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun ω ↦ Complex.exp (c * (ω : ℂ)) / c
    have hderiv : ∀ ω ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) ω := fun ω _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ω := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          ((hasDerivAt_id ω).ofReal_comp).const_mul c
      have h2 := h1.cexp.div_const c
      have heq : (Complex.exp (c * (ω : ℂ)) * c) / c =
          Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) := by
        rw [mul_div_cancel_right₀ _ hc]; dsimp only [c]; ring_nf
      rwa [heq] at h2
    have hint : IntervalIntegrable
        (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) volume (-Real.pi) Real.pi :=
      (continuous_exp_c_mul_int Complex.I k).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    refine sub_eq_zero.mpr ?_
    dsimp only [F, c]; congr 1
    have hsplit : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
        Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- **Fourier orthogonality of discrete-time complex exponentials on $[-\pi, \pi]$.** -/
theorem fourier_orthogonality_int (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        (∫ ω in -Real.pi..Real.pi, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) =
      if k = (0 : ℤ) then 1 else 0 := by
  rw [intervalIntegral_exp_I_mul_int]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  split_ifs
  · exact one_div_mul_cancel hpi
  · rw [mul_zero]

/-- **Complex inverse DTFT recovery formula** for any $\ell^1(\mathbb{Z})$ complex sequence $r$. -/
theorem dtftResponse_inverse_integral {r : ℤ → ℂ} (hr : Summable (fun τ : ℤ ↦ ‖r τ‖)) (τ : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω in -Real.pi..Real.pi,
          ProbabilityTheory.dtftResponse r ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      r τ := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  let F : ℤ → ℝ → ℂ := fun k ω ↦ r k * Complex.exp (Complex.I * (ω : ℂ) * ((τ - k : ℤ) : ℂ))
  have hterm : ∀ ω : ℝ,
      ProbabilityTheory.dtftResponse r ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) =
        ∑' k : ℤ, F k ω := fun ω ↦ by
    rw [ProbabilityTheory.dtftResponse_apply, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hF_int : ∀ k : ℤ, Integrable (F k) μI := fun k ↦
    (continuous_const.mul (continuous_exp_c_mul_int Complex.I (τ - k))).integrableOn_Ioc
  have hF_norm : ∀ k : ℤ, ∀ ω : ℝ, ‖F k ω‖ = ‖r k‖ := fun k ω ↦ by
    dsimp only [F]; rw [norm_mul, exp_I_mul_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_sum : Summable (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μI) := by
    have heq : (fun k : ℤ ↦ ∫ ω, ‖F k ω‖ ∂μI) = fun k : ℤ ↦ ‖r k‖ * μI.real Set.univ := by
      ext k; simp_rw [hF_norm k, integral_const, smul_eq_mul, mul_comm]
    rw [heq]; exact hr.mul_right (μI.real Set.univ)
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_swap :
      (∫ ω in -Real.pi..Real.pi,
          ProbabilityTheory.dtftResponse r ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
        ∑' k : ℤ, r k *
          (∫ ω in -Real.pi..Real.pi,
            Complex.exp (Complex.I * (ω : ℂ) * ((τ - k : ℤ) : ℂ))) := by
    simp_rw [hterm, intervalIntegral.integral_of_le hle]
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact tsum_congr fun k ↦ integral_const_mul (r k) _
  have hcoe : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * Real.pi : ℂ) := by push_cast; rfl
  rw [hint_swap, hcoe, ← tsum_mul_left]
  have hsingle : ∀ k : ℤ,
      (1 / (2 * Real.pi : ℂ)) * (r k * ∫ ω in -Real.pi..Real.pi,
          Complex.exp (Complex.I * (ω : ℂ) * ((τ - k : ℤ) : ℂ))) =
        if k = τ then r τ else 0 := fun k ↦ by
    rw [← mul_assoc, mul_comm (1 / (2 * Real.pi : ℂ)) (r k), mul_assoc,
      fourier_orthogonality_int (τ - k)]
    by_cases hk : k = τ
    · subst hk; simp
    · have hne : τ - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      simp [hk, hne]
  simp_rw [hsingle]
  exact tsum_ite_eq τ fun _ : ℤ ↦ r τ

/-- **Inverse DTFT recovery formula** for an $\ell^1(\mathbb{Z})$ real sequence $r$. -/
theorem dtft_inverse_integral {r : ℤ → ℝ} (hr : Summable (fun τ : ℤ ↦ |r τ|)) (τ : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω in -Real.pi..Real.pi,
          dtft r ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (r τ : ℂ) := by
  have hrC : Summable (fun k : ℤ ↦ ‖(r k : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  simpa only [dtft_eq_dtftResponse] using dtftResponse_inverse_integral hrC τ

/-- **Wiener–Khinchin inverse DTFT formula for `autoCorr` (complex form).** -/
theorem wiener_khinchin_inverse_dtft_autoCorr {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (τ : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω in -Real.pi..Real.pi,
          powerSpectralDensity v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      (autoCorr v μ τ : ℂ) :=
  dtft_inverse_integral hsum τ

/-- **Wiener–Khinchin inverse DTFT formula at arbitrary time $n \in \mathbb{Z}$ (Theorem 1).** -/
theorem wiener_khinchin_inverse_dtft {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (n τ : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω in -Real.pi..Real.pi,
          powerSpectralDensity v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      ((∫ ω, v n ω * v (n - τ) ω ∂μ : ℝ) : ℂ) := by
  rw [hv.integral_mul_sub_eq_autoCorr n τ]; exact dtft_inverse_integral hsum τ

/-- **Wiener–Khinchin inverse DTFT formula (real cosine form).** -/
theorem wiener_khinchin_inverse_dtft_real {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (τ : ℤ) :
    autoCorr v μ τ =
      (1 / (2 * Real.pi)) *
        ∫ ω in -Real.pi..Real.pi, realPSD v μ ω * Real.cos (ω * (τ : ℝ)) := by
  have h1 := congrArg Complex.re (wiener_khinchin_inverse_dtft_autoCorr hsum τ)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h1
  rw [← h1]; congr 1
  have hint : IntervalIntegrable
      (fun ω : ℝ ↦ powerSpectralDensity v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      volume (-Real.pi) Real.pi :=
    ((continuous_dtft hsum).mul (continuous_exp_c_mul_int Complex.I τ)).intervalIntegrable _ _
  have hre :
      (∫ ω in -Real.pi..Real.pi,
          powerSpectralDensity v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re =
        ∫ ω in -Real.pi..Real.pi,
          (powerSpectralDensity v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))).re :=
    (ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint).symm
  rw [hre]
  refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [hv.powerSpectralDensity_eq_ofReal_realPSD hsum ω, exp_I_mul_eq, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]

/-- **Wiener–Khinchin average power identity.** -/
theorem wiener_khinchin_processPower {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) :
    processPower v μ =
      (1 / (2 * Real.pi)) * ∫ ω in -Real.pi..Real.pi, realPSD v μ ω := by
  rw [processPower_eq_autoCorr_zero v μ, wiener_khinchin_inverse_dtft_real hv hsum 0]
  simp only [Int.cast_zero, mul_zero, Real.cos_zero, mul_one]

/-- **Wiener–Khinchin second-moment integral identity at arbitrary time $n \in \mathbb{Z}$.** -/
theorem wiener_khinchin_integral_sq {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (n : ℤ) :
    ∫ ω, (v n ω) ^ 2 ∂μ =
      (1 / (2 * Real.pi)) * ∫ freq in -Real.pi..Real.pi, realPSD v μ freq := by
  rw [hv.integral_sq_eq_processPower n, wiener_khinchin_processPower hv hsum]

private lemma card_filter_sub_eq_wk (m : ℕ) (h : ℤ) :
    #{p ∈ range m ×ˢ range m | (p.1 : ℤ) - (p.2 : ℤ) = h} = m - h.natAbs := by
  rcases le_or_gt 0 h with hh | hh
  · rw [← card_range (m - h.natAbs)]; symm
    refine card_bij (fun k _ ↦ (k + h.natAbs, k)) (fun k hk ↦ ?_)
      (fun _ _ _ _ hab ↦ (Prod.mk.inj hab).2) (fun p hp ↦ ?_)
    · simp only [mem_range, mem_filter, mem_product] at hk ⊢; omega
    · simp only [mem_filter, mem_product, mem_range] at hp
      exact ⟨p.2, mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
  · rw [← card_range (m - h.natAbs)]; symm
    refine card_bij (fun k _ ↦ (k, k + h.natAbs)) (fun k hk ↦ ?_)
      (fun _ _ _ _ hab ↦ (Prod.mk.inj hab).1) (fun p hp ↦ ?_)
    · simp only [mem_range, mem_filter, mem_product] at hk ⊢; omega
    · simp only [mem_filter, mem_product, mem_range] at hp
      exact ⟨p.1, mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩

/-- **Non-negativity of the Power Spectral Density (Bochner–Fejér theorem for WSS processes).** -/
theorem IsZeroMeanWSS.realPSD_nonneg {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ |autoCorr v μ τ|)) (ω : ℝ) :
    0 ≤ realPSD v μ ω := by
  let g : ℤ → ℝ := fun τ ↦ autoCorr v μ τ * Real.cos (ω * (τ : ℝ))
  have hg_sum : Summable (fun τ : ℤ ↦ |g τ|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun τ ↦ by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      hsum
  let S : ℕ → ℝ := fun n ↦
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g ((a : ℤ) - (b : ℤ))) / (n : ℝ)
  have hS_nonneg : ∀ n : ℕ, 0 ≤ S n := fun n ↦ by
    refine div_nonneg ?_ (Nat.cast_nonneg n)
    have hcos := hv.isWeaklyStationary.sum_mul_autocovariance_sub_nonneg
      (ι := Fin n) (fun i : Fin n ↦ (i.1 : ℤ)) (fun i : Fin n ↦ Real.cos (ω * (i.1 : ℝ)))
    have hsin := hv.isWeaklyStationary.sum_mul_autocovariance_sub_nonneg
      (ι := Fin n) (fun i : Fin n ↦ (i.1 : ℤ)) (fun i : Fin n ↦ Real.sin (ω * (i.1 : ℝ)))
    have hadd := add_nonneg hcos hsin
    rw [← Finset.sum_add_distrib] at hadd
    rw [← Fin.sum_univ_eq_sum_range]
    refine le_of_le_of_eq hadd (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]
    rw [hv.autoCorr_eq_autocovariance ((i.1 : ℤ) - (j.1 : ℤ)), Int.cast_sub, mul_sub, Real.cos_sub]
    push_cast; ring
  have hS_eq : ∀ {n : ℕ}, 0 < n →
      S n = ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ),
        (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only [S]; rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range n ×ˢ Finset.range n,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ) := by
      intro p hp; simp only [mem_product, mem_range, mem_Icc] at hp ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hle : h.natAbs ≤ n := by simp only [mem_Icc] at hh; omega
    have hfib : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), g ((p.1 : ℤ) - (p.2 : ℤ)) =
          ((n - h.natAbs : ℕ) : ℝ) * g h := by
      calc ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), g ((p.1 : ℤ) - (p.2 : ℤ))
          = ∑ _p ∈ (Finset.range n ×ˢ Finset.range n).filter
              (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ) = h), g h :=
            Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
        _ = ((n - h.natAbs : ℕ) : ℝ) * g h := by
            rw [Finset.sum_const, card_filter_sub_eq_wk, nsmul_eq_mul]
    rw [hfib, Nat.cast_sub hle, mul_div_right_comm, sub_div, div_self hn0]
  let F : ℕ → ℤ → ℝ := fun n h ↦
    if h.natAbs < n then (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h else 0
  have hdom : Filter.Tendsto (fun n : ℕ ↦ ∑' h : ℤ, F n h) Filter.atTop
      (nhds (realPSD v μ ω)) := by
    rw [realPSD_apply, powerSpectralDensity_apply, dtft_re_eq_tsum_cos hsum ω]
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun h ↦ ?_)
      (Eventually.of_forall fun n h ↦ ?_)
    · have hlin : Filter.Tendsto (fun n : ℕ ↦ (1 - (h.natAbs : ℝ) / (n : ℝ)) * g h)
          Filter.atTop (nhds (g h)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ))).mul_const (g h)
      refine hlin.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop h.natAbs] with n hn
      exact (ite_eq_left hn).symm
    · dsimp only [F]; split_ifs with hlt
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hlt)
        have h1 : 0 ≤ 1 - (h.natAbs : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; exact Nat.cast_le.mpr hlt.le
        have h2 : 1 - (h.natAbs : ℝ) / (n : ℝ) ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
        exact mul_le_of_le_one_left (abs_nonneg _) h2
      · simp
  have hStend : Filter.Tendsto S Filter.atTop (nhds (realPSD v μ ω)) := by
    refine hdom.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have htsum : ∑' h : ℤ, F n h = ∑ h ∈ Finset.Icc (-(n - 1 : ℤ)) (n - 1 : ℤ), F n h :=
      tsum_eq_sum fun h hh ↦ ite_eq_right (by simp only [mem_Icc] at hh; omega)
    rw [htsum, hS_eq hn]
    exact Finset.sum_congr rfl fun h hh ↦ ite_eq_left (by simp only [mem_Icc] at hh; omega)
  exact ge_of_tendsto' hStend hS_nonneg
end WienerKhinchin
/-! ### 3. Complex-Valued WSS Processes and Theorem 1 Bridge -/
section ComplexWSS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lag-$\tau$ complex autocorrelation $R_{vv}(\tau) = \mathbb{E}[v(0) \overline{v(-\tau)}]$
defined via canonical `ProbabilityTheory.complexAutoCorr`. -/
@[expose] noncomputable def complexLagAutoCorr (v : ℤ → Ω → ℂ) (μ : Measure Ω) (τ : ℤ) : ℂ :=
  ProbabilityTheory.complexAutoCorr v μ τ 0
lemma complexLagAutoCorr_def (v : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexLagAutoCorr v μ = fun τ ↦ ProbabilityTheory.complexAutoCorr v μ τ 0 := rfl
@[simp, grind =]
lemma complexLagAutoCorr_apply (v : ℤ → Ω → ℂ) (μ : Measure Ω) (τ : ℤ) :
    complexLagAutoCorr v μ τ = ProbabilityTheory.complexAutoCorr v μ τ 0 := rfl

/-- Complex Power Spectral Density $S_{vv}(e^{j\omega}) = \sum_{\tau \in \mathbb{Z}} R_{vv}(\tau)
e^{-j \omega \tau}$ defined via canonical `ProbabilityTheory.dtftResponse`. -/
@[expose] noncomputable def complexPSD (v : ℤ → Ω → ℂ) (μ : Measure Ω) (ω : ℝ) : ℂ :=
  ProbabilityTheory.dtftResponse (complexLagAutoCorr v μ) ω
lemma complexPSD_def (v : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexPSD v μ = fun ω ↦ ProbabilityTheory.dtftResponse (complexLagAutoCorr v μ) ω := rfl
@[simp, grind =]
lemma complexPSD_apply (v : ℤ → Ω → ℂ) (μ : Measure Ω) (ω : ℝ) :
    complexPSD v μ ω = ProbabilityTheory.dtftResponse (complexLagAutoCorr v μ) ω := rfl

/-- Average second-moment power $\mathbb{E}[\|v(0)\|^2]$ of a complex discrete-time process. -/
@[expose] noncomputable def complexProcessPower (v : ℤ → Ω → ℂ) (μ : Measure Ω) : ℝ :=
  ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ
lemma complexProcessPower_def (v : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexProcessPower v μ = ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := rfl
@[simp, grind =]
lemma complexProcessPower_apply (v : ℤ → Ω → ℂ) (μ : Measure Ω) :
    complexProcessPower v μ = ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := rfl

/-- For any complex WSS process $v$, $\mathbb{E}[v(n) \overline{v(n - \tau)}] = R_{vv}(\tau)$. -/
theorem complexAutoCorr_sub_eq_of_isComplexWSS {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ) (n τ : ℤ) :
    ProbabilityTheory.complexAutoCorr v μ n (n - τ) = complexLagAutoCorr v μ τ := by
  rw [complexLagAutoCorr_apply, hv.2.2 n (n - τ)]; congr 1; ring

/-- Conjugate symmetry $R_{vv}(-\tau) = \overline{R_{vv}(\tau)}$ for a complex WSS process. -/
theorem complexLagAutoCorr_neg_of_isComplexWSS {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ) (τ : ℤ) :
    complexLagAutoCorr v μ (-τ) = star (complexLagAutoCorr v μ τ) := by
  rw [complexLagAutoCorr_apply, complexLagAutoCorr_apply,
    ProbabilityTheory.complexAutoCorr_swap v μ 0 τ, hv.2.2 0 τ, zero_sub]
  simp

private lemma integral_ofReal_complex {μ : Measure Ω} (f : Ω → ℝ) (hf : Integrable f μ) :
    ∫ ω, (f ω : ℂ) ∂μ = ((∫ ω, f ω ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- Average power $\mathbb{E}[\|v(n)\|^2]$ at any time $n$ for complex WSS equals $R_{vv}(0)$. -/
theorem integral_norm_sq_eq_complexLagAutoCorr_zero {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ) (n : ℤ) :
    ((∫ ω, ‖v n ω‖ ^ 2 ∂μ : ℝ) : ℂ) = complexLagAutoCorr v μ 0 := by
  have hint : Integrable (fun ω ↦ ‖v n ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hv.1 n).aestronglyMeasurable).mp (hv.1 n)
  have hmul : (fun ω ↦ v n ω * star (v n ω)) = fun ω ↦ ((‖v n ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [Complex.star_def, Complex.mul_conj']; norm_cast
  calc ((∫ ω, ‖v n ω‖ ^ 2 ∂μ : ℝ) : ℂ)
      = ∫ ω, ((‖v n ω‖ ^ 2 : ℝ) : ℂ) ∂μ := (integral_ofReal_complex _ hint).symm
    _ = ∫ ω, v n ω * star (v n ω) ∂μ := by rw [hmul]
    _ = ProbabilityTheory.complexAutoCorr v μ n n :=
        (ProbabilityTheory.complexAutoCorr_apply v μ n n).symm
    _ = complexLagAutoCorr v μ 0 := by
        simpa only [sub_zero] using complexAutoCorr_sub_eq_of_isComplexWSS hv n 0

/-- **Complex Wiener–Khinchin inverse DTFT theorem (Theorem 1).** -/
theorem complex_wiener_khinchin_inverse_dtft {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr v μ τ‖)) (n τ : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω in -Real.pi..Real.pi,
          complexPSD v μ ω * Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) =
      ProbabilityTheory.complexAutoCorr v μ n (n - τ) := by
  rw [complexAutoCorr_sub_eq_of_isComplexWSS hv n τ, complexPSD_def]
  exact dtftResponse_inverse_integral hsum τ

/-- **Complex Wiener–Khinchin average power theorem (Theorem 1).** -/
theorem complex_wiener_khinchin_processPower {v : ℤ → Ω → ℂ} {μ : Measure Ω}
    (hv : ProbabilityTheory.IsComplexWSS v μ)
    (hsum : Summable (fun τ : ℤ ↦ ‖complexLagAutoCorr v μ τ‖)) (n : ℤ) :
    ((∫ ω, ‖v n ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ω in -Real.pi..Real.pi, complexPSD v μ ω := by
  have h0 := complex_wiener_khinchin_inverse_dtft hv hsum n 0
  simp only [sub_zero, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  rw [integral_norm_sq_eq_complexLagAutoCorr_zero hv n, h0]
  simpa only [sub_zero] using (complexAutoCorr_sub_eq_of_isComplexWSS hv n 0).symm

/-- Embedding a real zero-mean WSS process on a probability space into $\mathbb{C}$ yields a
canonical `ProbabilityTheory.IsComplexWSS` process with zero complex mean. -/
theorem IsZeroMeanWSS.isComplexWSS {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) :
    ProbabilityTheory.IsComplexWSS (fun n ω ↦ (v n ω : ℂ)) μ := by
  refine ⟨fun n ↦ Complex.ofRealCLM.comp_memLp' (hv.memLp n), fun n ↦ ?_, fun s t ↦ ?_⟩
  · have hm : ∀ k : ℤ, ProbabilityTheory.complexMean (fun m ω ↦ (v m ω : ℂ)) μ k = 0 := fun k ↦ by
      rw [ProbabilityTheory.complexMean_apply,
        integral_ofReal_complex _ ((hv.memLp k).integrable one_le_two),
        hv.integral_eq_zero k, Complex.ofReal_zero]
    rw [hm n, hm 0]
  · simp only [ProbabilityTheory.complexAutoCorr_apply, Complex.star_def, Complex.conj_ofReal]
    have hmul : ∀ a b : ℤ,
        (fun ω ↦ (v a ω : ℂ) * (v b ω : ℂ)) = fun ω ↦ ((v a ω * v b ω : ℝ) : ℂ) :=
      fun a b ↦ by ext ω; push_cast; rfl
    rw [hmul s t, hmul (s - t) 0,
      integral_ofReal_complex (fun ω ↦ v s ω * v t ω) ((hv.memLp s).integrable_mul (hv.memLp t)),
      integral_ofReal_complex (fun ω ↦ v (s - t) ω * v 0 ω)
        ((hv.memLp (s - t)).integrable_mul (hv.memLp 0))]
    congr 1
    have h1 : ∫ ω, v s ω * v t ω ∂μ = autoCorr v μ (s - t) := by
      simpa only [sub_sub_cancel] using hv.integral_mul_sub_eq_autoCorr s (s - t)
    have h2 : ∫ ω, v (s - t) ω * v 0 ω ∂μ = autoCorr v μ (s - t) := by
      simpa only [sub_self] using hv.integral_mul_sub_eq_autoCorr (s - t) (s - t)
    exact h1.trans h2.symm

/-- For a real zero-mean WSS process on a probability space, `complexLagAutoCorr` coincides with
the coerced real autocorrelation `autoCorr`. -/
theorem IsZeroMeanWSS.complexLagAutoCorr_ofReal {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (τ : ℤ) :
    complexLagAutoCorr (fun n ω ↦ (v n ω : ℂ)) μ τ = (autoCorr v μ τ : ℂ) := by
  rw [complexLagAutoCorr_apply, ProbabilityTheory.complexAutoCorr_apply]
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hmul : (fun ω ↦ (v τ ω : ℂ) * (v 0 ω : ℂ)) = fun ω ↦ ((v τ ω * v 0 ω : ℝ) : ℂ) := by
    ext ω; push_cast; rfl
  rw [hmul,
    integral_ofReal_complex (fun ω ↦ v τ ω * v 0 ω) ((hv.memLp τ).integrable_mul (hv.memLp 0))]
  congr 1
  calc ∫ ω, v τ ω * v 0 ω ∂μ = ∫ ω, v 0 ω * v τ ω ∂μ := by simp_rw [mul_comm (v τ _) (v 0 _)]
    _ = autoCorr v μ (-τ) := by rw [autoCorr_apply, neg_neg]
    _ = autoCorr v μ τ := hv.autoCorr_neg τ

/-- For a real zero-mean WSS process on a probability space, the complex PSD of its complexification
coincides with `powerSpectralDensity`. -/
theorem IsZeroMeanWSS.complexPSD_ofReal {v : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hv : IsZeroMeanWSS v μ) (ω : ℝ) :
    complexPSD (fun n ω' ↦ (v n ω' : ℂ)) μ ω = powerSpectralDensity v μ ω := by
  rw [complexPSD_apply, powerSpectralDensity_apply, dtft_eq_dtftResponse]
  congr 1; ext τ; exact hv.complexLagAutoCorr_ofReal τ
end ComplexWSS
end Papers.arxiv_2505_17877
