module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri,
Thomas Kjær Rasmussen, Otto Anker Nielsen, "Improving Travel Time Reliability with Variable
Speed Limits", arXiv:2505.08059 (2025-09-15), https://arxiv.org/abs/2505.08059. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Distributions.HermiteCovariance
public import TauCeti.Probability.Distributions.InverseGaussian.Moments
public import TauCeti.Probability.Distributions.TruncatedNormal.Moments

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Capped Ornstein–Uhlenbeck Bottleneck Capacity and Queue-Delay Moments

Formalization under standard Lean axioms of Section 4.1.2 ("Travel Time Calculation",
lines 680–807) of Alexander Hammerl, Ravi Seshadri, Thomas Kjær Rasmussen, and Otto Anker Nielsen,
*Improving Travel Time Reliability with Variable Speed Limits*, `arXiv:2505.08059` (2025-09-15).

This module models the capped Ornstein–Uhlenbeck bottleneck capacity law, derives its exact
truncated-Gaussian pointwise expectation and asymptotic limits, analyzes the stationary clipped
bivariate Gaussian covariance kernel and its cumulative-discharge variance double integral, and
establishes the Wald inverse-Gaussian hitting-time mean and variance for bottleneck queue delay.

## Main declarations

* `cappedOULaw`, `cappedOUDriftLoss`, `cappedOUThreshold`, `cappedOUMeanApprox`:
  marginal law of the capped Ornstein–Uhlenbeck capacity $C_{t_0+s} = \min(\widetilde{C}_{t_0+s},
  c_{\max})$, asymptotic drift loss $\delta = \sigma / \sqrt{4\pi\kappa}$, standardized threshold
  $d_s = (c_{\max} - m_s) / \sqrt{v_s}$, and closed-form cumulative-discharge mean approximation.
* `integral_id_cappedOULaw_eq_truncatedNormal`, `integral_id_cappedOULaw`,
  `tendsto_integral_id_cappedOULaw_sigma_zero`, `integral_id_cappedOULaw_self`,
  `tendsto_integral_id_cappedOULaw_atTop`, `not_tendsto_integral_cappedOULaw_cmax_calibrated`:
  law-of-total-expectation decomposition via `TauCeti.Probability.truncatedNormalMeasure`, exact
  pointwise mean formula, zero-noise limit $\sigma \to 0^+$, exact evaluation at $c_0 = c_{\max}$,
  long-horizon limit $c_{\max} - \delta$ as $s \to \infty$, and calibrated counterexample to the
  prose limit claim at $c_0 = c_{\max}$.
* `clippedGaussianCovKernel`, `stationaryCappedOUPairLaw`,
  `covariance_fst_snd_stationaryCappedOUPairLaw`, `clippedGaussianCovKernel_nonneg`,
  `one_div_four_mul_le_clippedGaussianCovKernel`, `clippedGaussianCovKernel_le_variance_mul`,
  `clippedGaussianCovKernel_le_one_sub_two_div_pi_mul`:
  clipped standard-Gaussian covariance kernel $h(\rho) = \mathrm{Cov}(\min(0, Z_1), \min(0, Z_2))$,
  exact one-dimensional moments of $\min(0, Z)$, stationary pair covariance scaling, and sharp
  linear bounds $\frac{1}{4}\rho \le h(\rho) \le (\frac{1}{2} - \frac{1}{2\pi})\rho \le
  (1 - \frac{2}{\pi})\rho$ on $[0, 1]$.
* `cappedOUVarianceConstant`, `doubleIntegral_clippedGaussianCovKernel_eq_single`,
  `doubleIntegral_clippedGaussianCovKernel_eq_log_integral`,
  `tendsto_doubleIntegral_clippedGaussianCovKernel_div`, `not_unedited_var_SY_exact_calibrated`:
  asymptotic variance constant $K = \int_0^1 \frac{h(r)}{r}\,\mathrm{d}r \in
  [\frac{1}{4}, 1 - \frac{2}{\pi}]$, exact single-integral and logarithmic $r$-substitution
  reductions of the double covariance integral, asymptotic linear variance growth
  $\mathrm{Var}[M(u)] / u \to K \sigma^2 / \kappa^2$, and calibrated counterexample to the
  bounded pre-asymptotic display.
* `queueDelayIGLaw`, `isProbabilityMeasure_queueDelayIGLaw`, `integral_id_queueDelayIGLaw`,
  `variance_id_queueDelayIGLaw`, `cappedOUDriftLoss_calibrated_lt_cmax`:
  Wald inverse-Gaussian hitting-time law $\mathrm{IG}(B / (c_{\max} - \delta),
  B^2 / \sigma_{\mathrm{eff}}^2)$, exact mean and variance formulas, and verification on the
  calibrated corridor parameters $(\kappa, c_{\max}, \sigma, B) = (0.2, 6240, 139.5, 500)$.

## Source correspondence

* `\label{eq:OU_free}` and `\label{eq:OU_cap}` (`lines 683–687`):
  `cappedOULaw`, `instIsProbabilityMeasureCappedOULaw`.
* `\label{eq:C_mean_final}` and `\label{eq:EMuExact}` (`lines 695–749`):
  `cappedOUDriftLoss`, `cappedOUThreshold`, `cappedOUMeanApprox`,
  `integral_id_cappedOULaw_eq_truncatedNormal`, `integral_id_cappedOULaw`,
  `tendsto_integral_id_cappedOULaw_sigma_zero`, `integral_id_cappedOULaw_self`,
  `tendsto_integral_id_cappedOULaw_atTop`, `integral_cappedOUMeanApprox_deriv`,
  `tendsto_cappedOUMeanApprox_div_atTop`.
* `\label{eq:cov_clipped_kernel}` (`lines 751–758`):
  `clippedGaussianCovKernel`, `memLp_two_min_zero_gaussianReal`,
  `integral_min_zero_gaussianReal`, `integral_sq_min_zero_gaussianReal`,
  `variance_min_zero_gaussianReal`, `gaussianHermiteCoeff_min_zero_one`,
  `stationaryCappedOUPairLaw`, `covariance_fst_snd_stationaryCappedOUPairLaw`,
  `clippedGaussianCovKernel_nonneg`, `one_div_four_mul_le_clippedGaussianCovKernel`,
  `clippedGaussianCovKernel_le_variance_mul`, `clippedGaussianCovKernel_le_one_sub_two_div_pi_mul`.
* `\label{eq:var_SY_exact}` and `\label{eq:VarMu}` (`lines 760–782`):
  `cappedOUVarianceConstant`, `continuousOn_clippedGaussianCovKernel`,
  `intervalIntegrable_clippedGaussianCovKernel_div`, `one_div_four_le_cappedOUVarianceConstant`,
  `cappedOUVarianceConstant_le_variance`, `cappedOUVarianceConstant_le_one_sub_two_div_pi`,
  `doubleIntegral_clippedGaussianCovKernel_eq_single`,
  `doubleIntegral_clippedGaussianCovKernel_eq_log_integral`,
  `tendsto_doubleIntegral_clippedGaussianCovKernel_div`, `unedited_var_SY_exact_le`,
  `not_unedited_var_SY_exact_calibrated`.
* `\label{eq:tauqMom}` and calibrated parameters (`lines 787–806`):
  `queueDelayIGLaw`, `isProbabilityMeasure_queueDelayIGLaw`, `integral_id_queueDelayIGLaw`,
  `variance_id_queueDelayIGLaw`, `cappedOUDriftLoss_calibrated_lt_cmax`,
  `isProbabilityMeasure_queueDelayIGLaw_calibrated`, `integral_id_queueDelayIGLaw_calibrated`,
  `variance_id_queueDelayIGLaw_calibrated`.

## Formalization Notes

Two pre-asymptotic remarks in `elsarticle-template-harv.tex` (`arXiv:2505.08059`, 2025-09-15)
require correction, while the downstream approximations actually used in the controller remain
unaffected:
1. **Lines 739–740 ($a \to 0$ / $s \to \infty$ prose remark after `\label{eq:C_mean_final}`)**:
   at $c_0 = c_{\max}$ ($a = 0$), the term $-\sqrt{v_s}\,\varphi(0) = -\sqrt{v_s / (2\pi)}$ in
   `\eqref{eq:C_mean_final}` does not vanish when $\sigma > 0$ and $s > 0$; as $s \to \infty$,
   $\mathbb{E}[C_{t_0+s}] \to c_{\max} - \delta$ rather than $c_{\max}$ (consistent with the drift
   $c_{\max} - \delta$ subsequently used in `\eqref{eq:EMuExact}` and `\eqref{eq:tauqMom}`). See
   `integral_id_cappedOULaw_self`, `tendsto_integral_id_cappedOULaw_atTop`, and
   `not_tendsto_integral_cappedOULaw_cmax_calibrated`.
2. **Lines 766–773**:
   applying $r = e^{-\kappa\tau}$ to $2\int_0^u (u - \tau) h(e^{-\kappa\tau})\,\mathrm{d}\tau$
   yields $\frac{\sigma^2}{\kappa^2}\int_{e^{-\kappa u}}^1 \frac{h(r)}{r}(u + \frac{\ln r}{\kappa})
   \,\mathrm{d}r$ (`doubleIntegral_clippedGaussianCovKernel_eq_log_integral`),
   whereas the display `\eqref{eq:var_SY_exact}` is bounded above by $K \sigma^2 / \kappa^2$ for
   all $u \ge 0$ (`unedited_var_SY_exact_le` and `not_unedited_var_SY_exact_calibrated`). The
   asymptotic linear variance law `\eqref{eq:VarMu}` holds directly from the true double integral
   (`tendsto_doubleIntegral_clippedGaussianCovKernel_div`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2505_08059

private lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).congr fun _ ↦ by
      simp only [id_eq, neg_mul])

private lemma half_sub_inv_two_pi_le :
    (1 / 2 : ℝ) - 1 / (2 * Real.pi) ≤ 1 - 2 / Real.pi := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h3 : 3 < Real.pi := Real.pi_gt_three
  rw [show (1 / 2 : ℝ) - 1 / (2 * Real.pi) = (Real.pi - 1) / (2 * Real.pi) by field_simp,
    show (1 : ℝ) - 2 / Real.pi = (2 * Real.pi - 4) / (2 * Real.pi) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith) hpi.le

/-! ### 1. Capped Ornstein–Uhlenbeck Marginal Law and Pointwise Mean -/

section CappedOUMean

/-- Marginal probability law of the capped Ornstein–Uhlenbeck bottleneck capacity
$C_{t_0+s} = \min(\widetilde{C}_{t_0+s}, c_{\max})$ at time lag $s$ from initial state $c_0$,
with mean-reversion rate $\kappa$, cap and long-run mean $c_{\max}$, and volatility $\sigma$. -/
def cappedOULaw (κ cmax σ s c₀ : ℝ) : Measure ℝ :=
  (ornsteinUhlenbeckKernel κ cmax σ s c₀).map (fun x ↦ min x cmax)

/-- Definitional equality for `cappedOULaw`. -/
lemma cappedOULaw_def (κ cmax σ s c₀ : ℝ) :
    cappedOULaw κ cmax σ s c₀ =
      (ornsteinUhlenbeckKernel κ cmax σ s c₀).map (fun x ↦ min x cmax) := rfl

/-- Measurable-set evaluation of `cappedOULaw`. -/
@[simp, grind =]
lemma cappedOULaw_apply (κ cmax σ s c₀ : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    cappedOULaw κ cmax σ s c₀ A =
      gaussianReal (ornsteinUhlenbeckMean κ cmax s c₀) (ornsteinUhlenbeckVar κ σ s)
        ((fun x ↦ min x cmax) ⁻¹' A) := by
  rw [cappedOULaw_def, Measure.map_apply (by fun_prop) hA, ornsteinUhlenbeckKernel_apply]

/-- `cappedOULaw` is a probability measure on
$(\mathbb{R}, \mathcal{B}(\mathbb{R}))$ for all parameter values. -/
instance instIsProbabilityMeasureCappedOULaw (κ cmax σ s c₀ : ℝ) :
    IsProbabilityMeasure (cappedOULaw κ cmax σ s c₀) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Stationary capping drift loss $\delta = \sigma / \sqrt{4\pi\kappa}$ induced by upper clipping
at the long-run Ornstein–Uhlenbeck mean. -/
def cappedOUDriftLoss (σ κ : ℝ) : ℝ :=
  σ / Real.sqrt (4 * Real.pi * κ)

/-- Definitional function equality for `cappedOUDriftLoss`. -/
lemma cappedOUDriftLoss_def (σ : ℝ) :
    cappedOUDriftLoss σ = fun κ ↦ σ / Real.sqrt (4 * Real.pi * κ) := rfl

/-- Pointwise evaluation of `cappedOUDriftLoss`. -/
@[simp, grind =]
lemma cappedOUDriftLoss_apply (σ κ : ℝ) :
    cappedOUDriftLoss σ κ = σ / Real.sqrt (4 * Real.pi * κ) := rfl

/-- Standardized upper-truncation threshold $d_s = (c_{\max} - m_s) / \sqrt{v_s}$ of the uncapped
Ornstein–Uhlenbeck marginal at lag $s$. -/
def cappedOUThreshold (κ cmax σ s c₀ : ℝ) : ℝ :=
  (cmax - ornsteinUhlenbeckMean κ cmax s c₀) / Real.sqrt (ornsteinUhlenbeckVar κ σ s)

/-- Definitional function equality for `cappedOUThreshold`. -/
lemma cappedOUThreshold_def (κ cmax σ s : ℝ) :
    cappedOUThreshold κ cmax σ s =
      fun c₀ ↦ (cmax - ornsteinUhlenbeckMean κ cmax s c₀) /
        Real.sqrt (ornsteinUhlenbeckVar κ σ s) := rfl

/-- Pointwise evaluation of `cappedOUThreshold`. -/
@[simp, grind =]
lemma cappedOUThreshold_apply (κ cmax σ s c₀ : ℝ) :
    cappedOUThreshold κ cmax σ s c₀ =
      (cmax - ornsteinUhlenbeckMean κ cmax s c₀) / Real.sqrt (ornsteinUhlenbeckVar κ σ s) := rfl

/-- Closed-form cumulative-discharge mean approximation
$c_{\max} u - \frac{c_{\max} - c_0}{\kappa}(1 - e^{-\kappa u}) - \delta u +
\frac{\delta}{4\kappa}(1 - e^{-2\kappa u})$ over horizon $u$. -/
def cappedOUMeanApprox (κ cmax σ c₀ u : ℝ) : ℝ :=
  cmax * u - ((cmax - c₀) / κ) * (1 - Real.exp (-κ * u)) -
    cappedOUDriftLoss σ κ * u + (cappedOUDriftLoss σ κ / (4 * κ)) * (1 - Real.exp (-2 * κ * u))

/-- Definitional function equality for `cappedOUMeanApprox`. -/
lemma cappedOUMeanApprox_def (κ cmax σ c₀ : ℝ) :
    cappedOUMeanApprox κ cmax σ c₀ =
      fun u ↦ cmax * u - ((cmax - c₀) / κ) * (1 - Real.exp (-κ * u)) -
        cappedOUDriftLoss σ κ * u +
          (cappedOUDriftLoss σ κ / (4 * κ)) * (1 - Real.exp (-2 * κ * u)) := rfl

/-- Pointwise evaluation of `cappedOUMeanApprox`. -/
@[simp, grind =]
lemma cappedOUMeanApprox_apply (κ cmax σ c₀ u : ℝ) :
    cappedOUMeanApprox κ cmax σ c₀ u =
      cmax * u - ((cmax - c₀) / κ) * (1 - Real.exp (-κ * u)) -
        cappedOUDriftLoss σ κ * u +
          (cappedOUDriftLoss σ κ / (4 * κ)) * (1 - Real.exp (-2 * κ * u)) := rfl

private lemma ornsteinUhlenbeckVar_pos {κ σ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hs : 0 < s) :
    0 < (ornsteinUhlenbeckVar κ σ s : ℝ) := by
  rw [coe_ornsteinUhlenbeckVar hκ hs.le σ]
  refine mul_pos (div_pos (sq_pos_of_pos hσ) (by positivity)) ?_
  have hexp : Real.exp (-2 * κ * s) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hs)
  linarith

private lemma ornsteinUhlenbeckVar_ne_zero {κ σ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hs : 0 < s) :
    ornsteinUhlenbeckVar κ σ s ≠ 0 :=
  NNReal.coe_ne_zero.mp (ornsteinUhlenbeckVar_pos hκ hσ hs).ne'

/-- Law-of-total-expectation decomposition of the capped Ornstein–Uhlenbeck mean into its lower
truncated-normal conditional expectation on $(-\infty, c_{\max})$ and the upper-tail cap atom at
$c_{\max}$, for $\kappa > 0$, $\sigma > 0$, and $s > 0$. -/
theorem integral_id_cappedOULaw_eq_truncatedNormal {κ σ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : 0 < s) (cmax c₀ : ℝ) :
    let m := ornsteinUhlenbeckMean κ cmax s c₀
    let v := ornsteinUhlenbeckVar κ σ s
    ∫ x, x ∂cappedOULaw κ cmax σ s c₀ =
      (gaussianReal m v).real (Iio cmax) *
          (∫ x, x ∂TauCeti.Probability.truncatedNormalMeasure m v (Iio cmax)) +
        cmax * (gaussianReal m v).real (Ici cmax) := by
  intro m v
  have hv : v ≠ 0 := ornsteinUhlenbeckVar_ne_zero hκ hσ hs
  rw [cappedOULaw_def, integral_map (by fun_prop) (by fun_prop), ornsteinUhlenbeckKernel_apply]
  change ∫ x, min x cmax ∂gaussianReal m v = _
  have hsplit : (fun x : ℝ ↦ min x cmax) =
      fun x ↦ (Iio cmax).indicator id x + (Ici cmax).indicator (fun _ ↦ cmax) x := by
    ext x
    by_cases hx : x < cmax
    · simp [hx, not_le.mpr hx, le_of_lt hx]
    · simp [hx, not_lt.mp hx]
  have hint1 : Integrable ((Iio cmax).indicator id) (gaussianReal m v) :=
    ((memLp_id_gaussianReal' (μ := m) (v := v) 1 ENNReal.one_ne_top).integrable le_rfl).indicator
      measurableSet_Iio
  have hint2 : Integrable ((Ici cmax).indicator (fun _ : ℝ ↦ cmax)) (gaussianReal m v) :=
    (integrable_const cmax).indicator measurableSet_Ici
  rw [hsplit, integral_add hint1 hint2, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm _ cmax]
  congr 1
  have hpos : 0 < (gaussianReal m v).real (Iio cmax) :=
    TauCeti.Probability.measureReal_gaussianReal_pos m hv (l := ⊥) (r := (cmax : EReal))
      (EReal.bot_lt_coe cmax) (fun _ hx ↦ EReal.coe_lt_coe_iff.mp hx.2)
  rw [TauCeti.Probability.truncatedNormalMeasure_def, ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  simp only [id_eq]
  field_simp [hpos.ne']

/-- Exact closed-form expectation of the capped Ornstein–Uhlenbeck capacity at lag $s > 0$ for
$\kappa > 0$ and $\sigma > 0$:
$\mathbb{E}[C_{t_0+s}] = c_{\max} - (c_{\max} - c_0) e^{-\kappa s} \Phi(d_s) -
\sqrt{v_s}\,\varphi(d_s)$. -/
theorem integral_id_cappedOULaw {κ σ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hs : 0 < s)
    (cmax c₀ : ℝ) :
    ∫ x, x ∂cappedOULaw κ cmax σ s c₀ =
      cmax - (cmax - c₀) * Real.exp (-κ * s) *
          cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀) -
        Real.sqrt (ornsteinUhlenbeckVar κ σ s) *
          gaussianPDFReal 0 1 (cappedOUThreshold κ cmax σ s c₀) := by
  set m := ornsteinUhlenbeckMean κ cmax s c₀
  set v := ornsteinUhlenbeckVar κ σ s
  have hv_pos : 0 < (v : ℝ) := ornsteinUhlenbeckVar_pos hκ hσ hs
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hv_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  rw [integral_id_cappedOULaw_eq_truncatedNormal hκ hσ hs cmax c₀]
  have hs₁ : Real.toEReal ⁻¹' Ioo (⊥ : EReal) (cmax : EReal) ⊆ Iio cmax := fun _ hx ↦
    EReal.coe_lt_coe_iff.mp hx.2
  have hs₂ : Iio cmax ⊆ Real.toEReal ⁻¹' Icc (⊥ : EReal) (cmax : EReal) := fun _ hx ↦
    ⟨bot_le, EReal.coe_le_coe_iff.mpr (le_of_lt hx)⟩
  have htrunc := TauCeti.Probability.integral_id_truncatedNormalMeasure (m := m) (v := v)
    (s := Iio cmax) hv (EReal.bot_lt_coe cmax) hs₁ hs₂
  have hZ_pos : 0 < (gaussianReal m v).real (Iio cmax) :=
    TauCeti.Probability.measureReal_gaussianReal_pos m hv (EReal.bot_lt_coe cmax) hs₁
  have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal (μ := m) hv
  have hZ_cdf : (gaussianReal m v).real (Iio cmax) =
      cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀) := by
    rw [measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal m v)), ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv cmax, cappedOUThreshold_apply]
  have hcompl : (gaussianReal m v).real (Ici cmax) =
      1 - cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀) := by
    rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, hZ_cdf]
  have hpdf : (v : ℝ) * gaussianPDFReal m v cmax =
      Real.sqrt (v : ℝ) * gaussianPDFReal 0 1 (cappedOUThreshold κ cmax σ s c₀) := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v cmax,
      cappedOUThreshold_apply]
    change (v : ℝ) * (gaussianPDFReal 0 1 ((cmax - m) / Real.sqrt (v : ℝ)) / Real.sqrt (v : ℝ)) =
      Real.sqrt (v : ℝ) * gaussianPDFReal 0 1 ((cmax - m) / Real.sqrt (v : ℝ))
    have hv_sq : (v : ℝ) = Real.sqrt (v : ℝ) ^ 2 := (Real.sq_sqrt hv_pos.le).symm
    rw [mul_div_assoc', div_eq_iff hsqrt_pos.ne']
    linear_combination gaussianPDFReal 0 1 ((cmax - m) / Real.sqrt (v : ℝ)) * hv_sq
  change (gaussianReal m v).real (Iio cmax) *
      (∫ x, x ∂TauCeti.Probability.truncatedNormalMeasure m v (Iio cmax)) +
    cmax * (gaussianReal m v).real (Ici cmax) = _
  rw [htrunc, TauCeti.Probability.gaussianPDFRealEReal_bot,
    TauCeti.Probability.gaussianPDFRealEReal_coe, zero_sub]
  have hmul : (gaussianReal m v).real (Iio cmax) *
      (m + (v : ℝ) * -gaussianPDFReal m v cmax / (gaussianReal m v).real (Iio cmax)) =
      m * (gaussianReal m v).real (Iio cmax) - (v : ℝ) * gaussianPDFReal m v cmax := by
    field_simp [hZ_pos.ne']; ring
  rw [hmul, hZ_cdf, hcompl, hpdf]
  have hm_eq : m = cmax - (cmax - c₀) * Real.exp (-κ * s) := by
    simp only [m, ornsteinUhlenbeckMean_apply]; ring
  rw [hm_eq]; ring

/-- Zero-noise limit ($\sigma \to 0^+$) of the capped Ornstein–Uhlenbeck mean: for $\kappa > 0$,
$s > 0$, and $c_0 \le c_{\max}$, $\mathbb{E}[C_{t_0+s}]$ converges to the uncapped
Ornstein–Uhlenbeck mean $m_s$. -/
theorem tendsto_integral_id_cappedOULaw_sigma_zero {κ s c₀ cmax : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hc₀ : c₀ ≤ cmax) :
    Tendsto (fun σ ↦ ∫ x, x ∂cappedOULaw κ cmax σ s c₀) (nhdsWithin 0 (Ioi 0))
      (nhds (ornsteinUhlenbeckMean κ cmax s c₀)) := by
  have hv_tendsto : Tendsto (fun σ : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2 / (2 * κ)) (nhds 0) (nhds 0) := by
      simpa using ((continuous_pow 2).div_const (2 * κ)).tendsto 0
    have h1 : Tendsto (fun σ : ℝ ↦ (σ ^ 2 / (2 * κ)) * (1 - Real.exp (-2 * κ * s)))
        (nhds 0) (nhds 0) := by
      simpa using hsq.mul_const (1 - Real.exp (-2 * κ * s))
    have h2 : Tendsto (fun σ : ℝ ↦ Real.sqrt ((σ ^ 2 / (2 * κ)) * (1 - Real.exp (-2 * κ * s))))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp (h1.mono_left nhdsWithin_le_nhds)
    exact h2.congr fun σ ↦ by rw [coe_ornsteinUhlenbeckVar hκ hs.le σ]
  have hpdf_le : ∀ x : ℝ, |gaussianPDFReal 0 1 x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun x ↦ by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg x) zero_le_two)))
  have hprod_zero : Tendsto
      (fun σ : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s) *
        gaussianPDFReal 0 1 (cappedOUThreshold κ cmax σ s c₀))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hmaj := hv_tendsto.mul_const (Real.sqrt (2 * Real.pi))⁻¹
    rw [zero_mul] at hmaj
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun σ ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hpdf_le _) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hc₀ with rfl | hlt
  · rw [ornsteinUhlenbeckMean_self]
    have hlim := (tendsto_const_nhds (x := c₀)).sub hprod_zero
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [integral_id_cappedOULaw hκ hσ hs c₀ c₀, sub_self, zero_mul, zero_mul, sub_zero]
  · have hnum_pos : 0 < (cmax - c₀) * Real.exp (-κ * s) :=
      mul_pos (sub_pos.mpr hlt) (Real.exp_pos _)
    have hv_pos_nhds : Tendsto (fun σ : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s))
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv_tendsto, by
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact Real.sqrt_pos.mpr (ornsteinUhlenbeckVar_pos hκ hσ hs)⟩
    have hd_top : Tendsto (fun σ : ℝ ↦ cappedOUThreshold κ cmax σ s c₀)
        (nhdsWithin 0 (Ioi 0)) atTop := by
      have hinv : Tendsto (fun σ : ℝ ↦ (Real.sqrt (ornsteinUhlenbeckVar κ σ s))⁻¹)
          (nhdsWithin 0 (Ioi 0)) atTop := tendsto_inv_nhdsGT_zero.comp hv_pos_nhds
      refine (hinv.const_mul_atTop hnum_pos).congr fun σ ↦ ?_
      rw [cappedOUThreshold_apply, ornsteinUhlenbeckMean_apply, div_eq_mul_inv]
      ring
    have hcdf_one : Tendsto
        (fun σ : ℝ ↦ cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
      (tendsto_cdf_atTop (gaussianReal 0 1)).comp hd_top
    have hlim := ((tendsto_const_nhds (x := cmax)).sub
      (hcdf_one.const_mul ((cmax - c₀) * Real.exp (-κ * s)))).sub hprod_zero
    have hmean_eq : cmax - ((cmax - c₀) * Real.exp (-κ * s)) * 1 - 0 =
        ornsteinUhlenbeckMean κ cmax s c₀ := by
      rw [ornsteinUhlenbeckMean_apply]; ring
    rw [hmean_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (integral_id_cappedOULaw hκ hσ hs cmax c₀).symm

/-- Exact evaluation of the capped Ornstein–Uhlenbeck mean when $c_0 = c_{\max}$ for $\kappa > 0$,
$\sigma > 0$, and $s > 0$: $\mathbb{E}[C_{t_0+s}] = c_{\max} - \sqrt{v_s / (2\pi)}$. -/
theorem integral_id_cappedOULaw_self {κ σ s : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hs : 0 < s)
    (cmax : ℝ) :
    ∫ x, x ∂cappedOULaw κ cmax σ s cmax =
      cmax - Real.sqrt ((ornsteinUhlenbeckVar κ σ s : ℝ) / (2 * Real.pi)) := by
  rw [integral_id_cappedOULaw hκ hσ hs cmax cmax]
  have hd0 : cappedOUThreshold κ cmax σ s cmax = 0 := by
    rw [cappedOUThreshold_apply, ornsteinUhlenbeckMean_self, sub_self, zero_div]
  rw [sub_self, zero_mul, zero_mul, sub_zero, hd0,
    TauCeti.Probability.gaussianPDFReal_zero_one 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one]
  rw [Real.sqrt_div (NNReal.coe_nonneg _), div_eq_mul_inv]

/-- Long-horizon limit ($s \to \infty$) of the capped Ornstein–Uhlenbeck mean: for $\kappa > 0$,
$\sigma > 0$, and any initial state $c_0 \in \mathbb{R}$,
$\lim_{s \to \infty} \mathbb{E}[C_{t_0+s}] = c_{\max} - \delta$. -/
theorem tendsto_integral_id_cappedOULaw_atTop {κ σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (cmax c₀ : ℝ) :
    Tendsto (fun s ↦ ∫ x, x ∂cappedOULaw κ cmax σ s c₀) atTop
      (nhds (cmax - cappedOUDriftLoss σ κ)) := by
  have hexp1 : Tendsto (fun s : ℝ ↦ Real.exp (-κ * s)) atTop (nhds 0) :=
    tendsto_exp_neg_mul_atTop hκ
  have hexp2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * κ * s)) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * κ)).congr fun _ ↦ by ring_nf
  have hv_lim : Tendsto (fun s : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s)) atTop
      (nhds (Real.sqrt (σ ^ 2 / (2 * κ)))) := by
    have hbase : Tendsto (fun s : ℝ ↦ (σ ^ 2 / (2 * κ)) * (1 - Real.exp (-2 * κ * s))) atTop
        (nhds (σ ^ 2 / (2 * κ))) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2).const_mul (σ ^ 2 / (2 * κ))
    have hsqrt : Tendsto
        (fun s : ℝ ↦ Real.sqrt ((σ ^ 2 / (2 * κ)) * (1 - Real.exp (-2 * κ * s)))) atTop
        (nhds (Real.sqrt (σ ^ 2 / (2 * κ)))) :=
      (Real.continuous_sqrt.tendsto _).comp hbase
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact congrArg Real.sqrt (coe_ornsteinUhlenbeckVar hκ hs σ).symm
  have hv_pos : Real.sqrt (σ ^ 2 / (2 * κ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hσ) (by positivity))).ne'
  have hd_zero : Tendsto (fun s : ℝ ↦ cappedOUThreshold κ cmax σ s c₀) atTop (nhds 0) := by
    have hnum : Tendsto (fun s : ℝ ↦ cmax - ornsteinUhlenbeckMean κ cmax s c₀) atTop (nhds 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ (cmax - c₀) * Real.exp (-κ * s)) atTop (nhds 0) := by
        simpa using hexp1.const_mul (cmax - c₀)
      exact h1.congr fun s ↦ by rw [ornsteinUhlenbeckMean_apply]; ring
    have hdiv := hnum.div hv_lim hv_pos
    rw [zero_div] at hdiv
    exact hdiv.congr fun s ↦ (cappedOUThreshold_apply κ cmax σ s c₀).symm
  have hterm1 : Tendsto
      (fun s : ℝ ↦ (cmax - c₀) * Real.exp (-κ * s) *
        cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀))
      atTop (nhds 0) := by
    have hprod : Tendsto
        (fun s : ℝ ↦ Real.exp (-κ * s) *
          cdf (gaussianReal 0 1) (cappedOUThreshold κ cmax σ s c₀))
        atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
        (fun _ ↦ norm_nonneg _)
        (fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (cdf_nonneg _ _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (cdf_le_one _ _))
        hexp1
    have hcm := hprod.const_mul (cmax - c₀)
    rw [mul_zero] at hcm
    exact hcm.congr fun _ ↦ (mul_assoc _ _ _).symm
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hterm2 : Tendsto
      (fun s : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s) *
        gaussianPDFReal 0 1 (cappedOUThreshold κ cmax σ s c₀))
      atTop (nhds (cappedOUDriftLoss σ κ)) := by
    have hmul : Tendsto
        (fun s : ℝ ↦ Real.sqrt (ornsteinUhlenbeckVar κ σ s) *
          gaussianPDFReal 0 1 (cappedOUThreshold κ cmax σ s c₀))
        atTop (nhds (Real.sqrt (σ ^ 2 / (2 * κ)) * gaussianPDFReal 0 1 0)) :=
      hv_lim.mul ((hpdf_cont.tendsto 0).comp hd_zero)
    have hval : Real.sqrt (σ ^ 2 / (2 * κ)) * gaussianPDFReal 0 1 0 = cappedOUDriftLoss σ κ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one 0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero, mul_one]
      rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le, cappedOUDriftLoss_apply,
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv,
        ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * κ)]
      congr 3; ring
    rwa [hval] at hmul
  have hcomb := ((tendsto_const_nhds (x := cmax)).sub hterm1).sub hterm2
  rw [sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (integral_id_cappedOULaw hκ hσ hs cmax c₀).symm

/-- On the calibrated bottleneck parameters $(\kappa, c_{\max}, \sigma) = (0.2, 6240, 139.5)$
with initial capacity $c_0 = c_{\max} = 6240$, the capped Ornstein–Uhlenbeck expectation does not
converge to $6240$ as $s \to \infty$. -/
theorem not_tendsto_integral_cappedOULaw_cmax_calibrated :
    ¬ Tendsto (fun s ↦ ∫ x, x ∂cappedOULaw 0.2 6240 139.5 s 6240) atTop (nhds 6240) := by
  intro h
  have htrue := tendsto_integral_id_cappedOULaw_atTop (by norm_num : (0 : ℝ) < 0.2)
    (by norm_num : (0 : ℝ) < 139.5) 6240 6240
  have heq : 6240 - cappedOUDriftLoss 139.5 0.2 = 6240 := tendsto_nhds_unique htrue h
  have hpos : 0 < cappedOUDriftLoss 139.5 0.2 := by
    rw [cappedOUDriftLoss_apply]; positivity
  linarith

/-- Integral representation of `cappedOUMeanApprox` from first-order expansion of
the capping loss term: for $\kappa \ne 0$, integrating $m_s - \delta(1 - \frac{1}{2}e^{-2\kappa s})$
over $[0, u]$ yields `cappedOUMeanApprox`. -/
theorem integral_cappedOUMeanApprox_deriv {κ : ℝ} (hκ : κ ≠ 0) (cmax σ c₀ u : ℝ) :
    ∫ s in (0 : ℝ)..u,
        (ornsteinUhlenbeckMean κ cmax s c₀ -
          cappedOUDriftLoss σ κ * (1 - (1 / 2 : ℝ) * Real.exp (-2 * κ * s))) =
      cappedOUMeanApprox κ cmax σ c₀ u := by
  have hderiv : ∀ s : ℝ, HasDerivAt (cappedOUMeanApprox κ cmax σ c₀)
      (ornsteinUhlenbeckMean κ cmax s c₀ -
        cappedOUDriftLoss σ κ * (1 - (1 / 2 : ℝ) * Real.exp (-2 * κ * s))) s := fun s ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (Real.exp (-κ * s) * (-κ)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-κ)).exp
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * κ * t))
        (Real.exp (-2 * κ * s) * (-2 * κ)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-2 * κ)).exp
    have hd := ((((hasDerivAt_id' s).const_mul cmax).fun_sub
      (((hasDerivAt_const s (1 : ℝ)).fun_sub hd1).const_mul ((cmax - c₀) / κ))).fun_sub
      ((hasDerivAt_id' s).const_mul (cappedOUDriftLoss σ κ))).fun_add
      (((hasDerivAt_const s (1 : ℝ)).fun_sub hd2).const_mul (cappedOUDriftLoss σ κ / (4 * κ)))
    rw [cappedOUMeanApprox_def]
    refine hd.congr_deriv ?_
    rw [ornsteinUhlenbeckMean_apply]
    field_simp [hκ]; ring
  have hcont : Continuous (fun s : ℝ ↦ ornsteinUhlenbeckMean κ cmax s c₀ -
      cappedOUDriftLoss σ κ * (1 - (1 / 2 : ℝ) * Real.exp (-2 * κ * s))) := by
    simp_rw [ornsteinUhlenbeckMean_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 u)]
  have h0 : cappedOUMeanApprox κ cmax σ c₀ 0 = 0 := by simp [cappedOUMeanApprox_apply]
  rw [h0, sub_zero]

/-- Asymptotic per-unit-time drift of `cappedOUMeanApprox`: for $\kappa > 0$,
$\mathrm{cappedOUMeanApprox}(\kappa, c_{\max}, \sigma, c_0, u) / u \to c_{\max} - \delta$ as
$u \to \infty$. -/
theorem tendsto_cappedOUMeanApprox_div_atTop {κ : ℝ} (hκ : 0 < κ) (cmax σ c₀ : ℝ) :
    Tendsto (fun u ↦ cappedOUMeanApprox κ cmax σ c₀ u / u) atTop
      (nhds (cmax - cappedOUDriftLoss σ κ)) := by
  have hexp1 : Tendsto (fun u : ℝ ↦ Real.exp (-κ * u)) atTop (nhds 0) :=
    tendsto_exp_neg_mul_atTop hκ
  have hexp2 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * κ * u)) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * κ)).congr fun _ ↦ by ring_nf
  have h1 : Tendsto (fun u : ℝ ↦ ((cmax - c₀) / κ) * (1 - Real.exp (-κ * u)) / u) atTop
      (nhds 0) :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1).const_mul _).div_atTop tendsto_id)
  have h2 : Tendsto (fun u : ℝ ↦ (cappedOUDriftLoss σ κ / (4 * κ)) *
      (1 - Real.exp (-2 * κ * u)) / u) atTop (nhds 0) :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2).const_mul _).div_atTop tendsto_id)
  have hcomb := ((tendsto_const_nhds (x := cmax - cappedOUDriftLoss σ κ)).sub h1).add h2
  simp only [sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [cappedOUMeanApprox_apply]
  field_simp [hu.ne']; ring

end CappedOUMean

/-! ### 2. Clipped Bivariate Gaussian Covariance Kernel and Sharp Bounds -/

section ClippedGaussianCovariance

/-- Clipped standard-Gaussian covariance kernel
$h(\rho) = \mathrm{Cov}(\min(0, Z_1), \min(0, Z_2))$ under `bivariateStdGaussian ρ`. -/
def clippedGaussianCovKernel (ρ : ℝ) : ℝ :=
  cov[fun p : ℝ × ℝ ↦ min 0 p.1, fun p : ℝ × ℝ ↦ min 0 p.2; bivariateStdGaussian ρ]

/-- Definitional function equality for `clippedGaussianCovKernel`. -/
lemma clippedGaussianCovKernel_def :
    clippedGaussianCovKernel =
      fun ρ ↦ cov[fun p : ℝ × ℝ ↦ min 0 p.1, fun p : ℝ × ℝ ↦ min 0 p.2;
        bivariateStdGaussian ρ] := rfl

/-- Pointwise evaluation of `clippedGaussianCovKernel`. -/
@[simp, grind =]
lemma clippedGaussianCovKernel_apply (ρ : ℝ) :
    clippedGaussianCovKernel ρ =
      cov[fun p : ℝ × ℝ ↦ min 0 p.1, fun p : ℝ × ℝ ↦ min 0 p.2; bivariateStdGaussian ρ] := rfl

/-- The upper-clipped standard Gaussian variable $z \mapsto \min(0, z)$ belongs to
$L^2(\mathcal{N}(0, 1))$. -/
theorem memLp_two_min_zero_gaussianReal :
    MemLp (fun z : ℝ ↦ min 0 z) 2 (gaussianReal 0 1) := by
  refine ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).norm).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp only [id_eq, Real.norm_eq_abs]
  rcases le_total 0 z with hz | hz
  · rw [min_eq_left hz, abs_zero]; exact abs_nonneg z
  · rw [min_eq_right hz]

/-- Exact mean of $\min(0, Z)$ under $Z \sim \mathcal{N}(0, 1)$:
$\mathbb{E}[\min(0, Z)] = -1 / \sqrt{2\pi}$. -/
theorem integral_min_zero_gaussianReal :
    ∫ z, min 0 z ∂(gaussianReal 0 1) = -1 / Real.sqrt (2 * Real.pi) := by
  have hint : Integrable (fun z : ℝ ↦ min 0 z) (gaussianReal 0 1) :=
    memLp_two_min_zero_gaussianReal.integrable one_le_two
  have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hint_neg : Integrable (fun z : ℝ ↦ min 0 (-z)) (gaussianReal 0 1) := by
    have h1 : Integrable (fun z : ℝ ↦ min 0 z) ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by
      rwa [hsym]
    exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).mp h1
  have hneg_eq : ∫ z, min 0 (-z) ∂(gaussianReal 0 1) = ∫ z, min 0 z ∂(gaussianReal 0 1) := by
    conv_rhs => rw [← hsym]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hpt : (fun z : ℝ ↦ min 0 z + min 0 (-z)) = fun z ↦ -|z| := by
    ext z
    rcases le_total 0 z with hz | hz
    · rw [min_eq_left hz, min_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz, zero_add]
    · rw [min_eq_right hz, min_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz]; ring
  have hsum : (∫ z, min 0 z ∂(gaussianReal 0 1)) + ∫ z, min 0 (-z) ∂(gaussianReal 0 1) =
      -Real.sqrt (2 * (1 : ℝ≥0) / Real.pi) := by
    rw [← integral_add hint hint_neg, hpt, integral_neg,
      TauCeti.Probability.integral_abs_gaussianReal 1]
  rw [hneg_eq] at hsum
  have halg : -Real.sqrt (2 * (1 : ℝ≥0) / Real.pi) / 2 = -1 / Real.sqrt (2 * Real.pi) := by
    simp only [NNReal.coe_one, mul_one]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp
    linear_combination -h2
  linarith

/-- Exact second moment of $\min(0, Z)$ under $Z \sim \mathcal{N}(0, 1)$:
$\mathbb{E}[\min(0, Z)^2] = 1 / 2$. -/
theorem integral_sq_min_zero_gaussianReal :
    ∫ z, (min 0 z) ^ 2 ∂(gaussianReal 0 1) = 1 / 2 := by
  have hint : Integrable (fun z : ℝ ↦ (min 0 z) ^ 2) (gaussianReal 0 1) :=
    memLp_two_min_zero_gaussianReal.integrable_sq
  have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hint_neg : Integrable (fun z : ℝ ↦ (min 0 (-z)) ^ 2) (gaussianReal 0 1) := by
    have h1 : Integrable (fun z : ℝ ↦ (min 0 z) ^ 2)
        ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rwa [hsym]
    exact (integrable_map_measure h1.aestronglyMeasurable (by fun_prop)).mp h1
  have hneg_eq : ∫ z, (min 0 (-z)) ^ 2 ∂(gaussianReal 0 1) =
      ∫ z, (min 0 z) ^ 2 ∂(gaussianReal 0 1) := by
    conv_rhs => rw [← hsym]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hpt : (fun z : ℝ ↦ (min 0 z) ^ 2 + (min 0 (-z)) ^ 2) = fun z ↦ z ^ 2 := by
    ext z
    rcases le_total 0 z with hz | hz
    · rw [min_eq_left hz, min_eq_right (neg_nonpos.mpr hz)]; ring
    · rw [min_eq_right hz, min_eq_left (neg_nonneg.mpr hz)]; ring
  have hsum : (∫ z, (min 0 z) ^ 2 ∂(gaussianReal 0 1)) +
      ∫ z, (min 0 (-z)) ^ 2 ∂(gaussianReal 0 1) = 1 := by
    rw [← integral_add hint hint_neg, hpt, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    norm_num
  linarith

/-- Exact variance of $\min(0, Z)$ under $Z \sim \mathcal{N}(0, 1)$:
$\mathrm{Var}(\min(0, Z)) = \frac{1}{2} - \frac{1}{2\pi}$. -/
theorem variance_min_zero_gaussianReal :
    Var[fun z ↦ min 0 z; gaussianReal 0 1] = 1 / 2 - 1 / (2 * Real.pi) := by
  rw [variance_eq_sub memLp_two_min_zero_gaussianReal]
  change (∫ z, (min 0 z) ^ 2 ∂(gaussianReal 0 1)) -
    (∫ z, min 0 z ∂(gaussianReal 0 1)) ^ 2 = _
  rw [integral_sq_min_zero_gaussianReal, integral_min_zero_gaussianReal, div_pow, neg_sq,
    one_pow, Real.sq_sqrt (by positivity)]

/-- First probabilists' Gaussian Hermite coefficient of $z \mapsto \min(0, z)$:
$c_1(\min(0, \cdot)) = 1 / 2$. -/
theorem gaussianHermiteCoeff_min_zero_one :
    gaussianHermiteCoeff (fun z ↦ min 0 z) 1 = 1 / 2 := by
  rw [gaussianHermiteCoeff_one]
  have hpt : (fun z : ℝ ↦ min 0 z * z) = fun z ↦ (min 0 z) ^ 2 := by
    ext z
    rcases le_total 0 z with hz | hz
    · rw [min_eq_left hz]; ring
    · rw [min_eq_right hz]; ring
  rw [hpt, integral_sq_min_zero_gaussianReal]

/-- Joint law of the stationary capped Ornstein–Uhlenbeck pair $(C_{t_0}, C_{t_0+\tau})$ at lag
$\tau$, constructed as the affine-clipped pushforward of
`bivariateStdGaussian (Real.exp (-κ * τ))`. -/
def stationaryCappedOUPairLaw (κ cmax σ τ : ℝ) : Measure (ℝ × ℝ) :=
  (bivariateStdGaussian (Real.exp (-κ * τ))).map
    (fun p ↦
      (cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.1,
        cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.2))

/-- Definitional equality for `stationaryCappedOUPairLaw`. -/
lemma stationaryCappedOUPairLaw_def (κ cmax σ τ : ℝ) :
    stationaryCappedOUPairLaw κ cmax σ τ =
      (bivariateStdGaussian (Real.exp (-κ * τ))).map
        (fun p ↦
          (cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.1,
            cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.2)) := rfl

/-- Measurable-set evaluation of `stationaryCappedOUPairLaw`. -/
@[simp, grind =]
lemma stationaryCappedOUPairLaw_apply (κ cmax σ τ : ℝ) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    stationaryCappedOUPairLaw κ cmax σ τ A =
      bivariateStdGaussian (Real.exp (-κ * τ))
        ((fun p : ℝ × ℝ ↦
          (cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.1,
            cmax + (σ / Real.sqrt (2 * κ)) * min 0 p.2)) ⁻¹' A) := by
  rw [stationaryCappedOUPairLaw_def, Measure.map_apply (by fun_prop) hA]

/-- `stationaryCappedOUPairLaw` is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureStationaryCappedOUPairLaw (κ cmax σ τ : ℝ) :
    IsProbabilityMeasure (stationaryCappedOUPairLaw κ cmax σ τ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Exact stationary autocovariance scaling of the capped Ornstein–Uhlenbeck pair for $\kappa > 0$
and $\tau \ge 0$:
$\mathrm{Cov}[C_{t_0}, C_{t_0+\tau}] = \frac{\sigma^2}{2\kappa}\,h(e^{-\kappa\tau})$. -/
theorem covariance_fst_snd_stationaryCappedOUPairLaw {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (cmax σ : ℝ) :
    cov[Prod.fst, Prod.snd; stationaryCappedOUPairLaw κ cmax σ τ] =
      (σ ^ 2 / (2 * κ)) * clippedGaussianCovKernel (Real.exp (-κ * τ)) := by
  set ρ := Real.exp (-κ * τ)
  set s := σ / Real.sqrt (2 * κ)
  have hρ : ρ ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [Real.exp_pos (-κ * τ)],
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ)⟩
  have hf1 : Integrable (fun p : ℝ × ℝ ↦ s * min 0 p.1) (bivariateStdGaussian ρ) :=
    ((memLp_two_min_zero_gaussianReal.comp_measurePreserving
      (measurePreserving_fst_bivariateStdGaussian ρ)).integrable one_le_two).const_mul s
  have hf2 : Integrable (fun p : ℝ × ℝ ↦ s * min 0 p.2) (bivariateStdGaussian ρ) :=
    ((memLp_two_min_zero_gaussianReal.comp_measurePreserving
      (measurePreserving_snd_bivariateStdGaussian hρ)).integrable one_le_two).const_mul s
  rw [stationaryCappedOUPairLaw_def,
    covariance_map_fun measurable_fst.aestronglyMeasurable
      measurable_snd.aestronglyMeasurable (by fun_prop)]
  change cov[fun p : ℝ × ℝ ↦ cmax + s * min 0 p.1,
    fun p : ℝ × ℝ ↦ cmax + s * min 0 p.2; bivariateStdGaussian ρ] = _
  rw [covariance_const_add_left hf1 cmax, covariance_const_add_right hf2 cmax,
    covariance_const_mul_left, covariance_const_mul_right, ← clippedGaussianCovKernel_apply]
  have hsq : s ^ 2 = σ ^ 2 / (2 * κ) := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt (by positivity)]
  linear_combination clippedGaussianCovKernel ρ * hsq

/-- Sharp Hermite lower bound on `clippedGaussianCovKernel` for
$\rho \in [0, 1]$: $\frac{1}{4}\rho \le h(\rho)$. -/
theorem one_div_four_mul_le_clippedGaussianCovKernel {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (1 / 4 : ℝ) * ρ ≤ clippedGaussianCovKernel ρ := by
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hf := memLp_two_min_zero_gaussianReal
  rw [clippedGaussianCovKernel_apply, covariance_bivariateStdGaussian_eq_tsum hf hf hρ']
  have hsum : Summable (fun k : ℕ ↦
      gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) *
        gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) /
          ((k + 1).factorial : ℝ) * ρ ^ (k + 1)) :=
    (summable_gaussianHermiteCoeff_mul_pow hf hf hρ').comp_injective Nat.succ_injective
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one,
    gaussianHermiteCoeff_min_zero_one]
  have htail : 0 ≤ ∑' k : ℕ,
      gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1 + 1) *
        gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1 + 1) /
          ((k + 1 + 1).factorial : ℝ) * ρ ^ (k + 1 + 1) :=
    tsum_nonneg fun _ ↦ mul_nonneg
      (div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hρ.1 _)
  linarith

/-- Nonnegativity of `clippedGaussianCovKernel` on $[0, 1]$:
$0 \le h(\rho)$. -/
theorem clippedGaussianCovKernel_nonneg {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    0 ≤ clippedGaussianCovKernel ρ :=
  (mul_nonneg (by norm_num) hρ.1).trans (one_div_four_mul_le_clippedGaussianCovKernel hρ)

/-- Sharp Gebelein variance upper bound on `clippedGaussianCovKernel` for
$\rho \in [0, 1]$: $h(\rho) \le (\frac{1}{2} - \frac{1}{2\pi})\rho$. -/
theorem clippedGaussianCovKernel_le_variance_mul {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    clippedGaussianCovKernel ρ ≤ (1 / 2 - 1 / (2 * Real.pi)) * ρ := by
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hf := memLp_two_min_zero_gaussianReal
  have habs := abs_covariance_bivariateStdGaussian_le hf hf hρ'
  rw [Real.sqrt_mul_self (variance_nonneg _ _), variance_min_zero_gaussianReal,
    abs_of_nonneg hρ.1, ← clippedGaussianCovKernel_apply] at habs
  have hle : clippedGaussianCovKernel ρ ≤ |clippedGaussianCovKernel ρ| := le_abs_self _
  linarith

/-- Linear upper bound $h(\rho) \le (1 - 2 / \pi)\rho$ on
`clippedGaussianCovKernel` for all $\rho \in [0, 1]$. -/
theorem clippedGaussianCovKernel_le_one_sub_two_div_pi_mul {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    clippedGaussianCovKernel ρ ≤ (1 - 2 / Real.pi) * ρ :=
  (clippedGaussianCovKernel_le_variance_mul hρ).trans
    (mul_le_mul_of_nonneg_right half_sub_inv_two_pi_le hρ.1)

end ClippedGaussianCovariance

/-! ### 3. Cumulative Discharge Variance Double Integral and Asymptotic Linear Growth -/

section CumulativeDischargeVariance

/-- Asymptotic cumulative-discharge variance constant
$K = \int_0^1 \frac{h(r)}{r}\,\mathrm{d}r$. -/
def cappedOUVarianceConstant : ℝ :=
  ∫ r in (0 : ℝ)..1, clippedGaussianCovKernel r / r

/-- Definitional equality for `cappedOUVarianceConstant`. -/
lemma cappedOUVarianceConstant_def :
    cappedOUVarianceConstant = ∫ r in (0 : ℝ)..1, clippedGaussianCovKernel r / r := rfl

private def clippedGaussianCovQuotientSeries (r : ℝ) : ℝ :=
  ∑' k : ℕ, gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) ^ 2 /
    ((k + 1).factorial : ℝ) * r ^ k

private lemma continuousOn_clippedGaussianCovQuotientSeries :
    ContinuousOn clippedGaussianCovQuotientSeries (Icc (-1 : ℝ) 1) := by
  unfold clippedGaussianCovQuotientSeries
  refine continuousOn_tsum
    (fun k ↦ (by fun_prop : Continuous fun r : ℝ ↦
      gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) ^ 2 /
        ((k + 1).factorial : ℝ) * r ^ k).continuousOn)
    (summable_succ_gaussianHermiteCoeff_sq_div_factorial memLp_two_min_zero_gaussianReal)
    fun k r hr ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)), abs_pow]
  exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (pow_le_one₀ (abs_nonneg r) (abs_le.mpr ⟨hr.1, hr.2⟩))

private lemma clippedGaussianCovQuotientSeries_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ clippedGaussianCovQuotientSeries r := by
  unfold clippedGaussianCovQuotientSeries
  exact tsum_nonneg fun _ ↦
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hr.1 _)

private lemma clippedGaussianCovQuotientSeries_le_one {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    clippedGaussianCovQuotientSeries r ≤ 1 := by
  unfold clippedGaussianCovQuotientSeries
  have hf := memLp_two_min_zero_gaussianReal
  have hsum := summable_succ_gaussianHermiteCoeff_sq_div_factorial hf
  have hsum_r : Summable (fun k : ℕ ↦
      gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) ^ 2 /
        ((k + 1).factorial : ℝ) * r ^ k) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hr.1 _))
      (fun _ ↦ mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (pow_le_one₀ hr.1 hr.2))
      hsum
  have hle : (∑' k : ℕ, gaussianHermiteCoeff (fun z ↦ min 0 z) (k + 1) ^ 2 /
      ((k + 1).factorial : ℝ) * r ^ k) ≤ Var[fun z ↦ min 0 z; gaussianReal 0 1] := by
    rw [← tsum_succ_gaussianHermiteCoeff_sq_div_factorial hf]
    exact hsum_r.tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (pow_le_one₀ hr.1 hr.2))
      hsum
  refine hle.trans ?_
  rw [variance_min_zero_gaussianReal]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  linarith

private lemma clippedGaussianCovKernel_eq_mul_quotientSeries {r : ℝ}
    (hr : r ∈ Icc (-1 : ℝ) 1) :
    clippedGaussianCovKernel r = r * clippedGaussianCovQuotientSeries r := by
  have hf := memLp_two_min_zero_gaussianReal
  rw [clippedGaussianCovKernel_apply, covariance_bivariateStdGaussian_eq_tsum hf hf hr]
  unfold clippedGaussianCovQuotientSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [sq, pow_succ']; ring

private lemma clippedGaussianCovKernel_div_eq_quotientSeries {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    clippedGaussianCovKernel r / r = clippedGaussianCovQuotientSeries r := by
  rw [clippedGaussianCovKernel_eq_mul_quotientSeries ⟨by linarith [hr.1], hr.2⟩,
    mul_div_cancel_left₀ _ hr.1.ne']

/-- Continuity of `clippedGaussianCovKernel` on $[0, 1]$. -/
theorem continuousOn_clippedGaussianCovKernel :
    ContinuousOn clippedGaussianCovKernel (Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r * clippedGaussianCovQuotientSeries r)
      (Icc (0 : ℝ) 1) :=
    continuousOn_id.mul
      (continuousOn_clippedGaussianCovQuotientSeries.mono (Icc_subset_Icc (by norm_num) le_rfl))
  exact hcont.congr fun r hr ↦
    clippedGaussianCovKernel_eq_mul_quotientSeries ⟨by linarith [hr.1], hr.2⟩

/-- Interval integrability of $r \mapsto h(r) / r$ on $[0, 1]$. -/
theorem intervalIntegrable_clippedGaussianCovKernel_div :
    IntervalIntegrable (fun r ↦ clippedGaussianCovKernel r / r) volume 0 1 := by
  have hcont : ContinuousOn clippedGaussianCovQuotientSeries (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_clippedGaussianCovQuotientSeries.mono (Icc_subset_Icc (by norm_num) le_rfl)
  refine hcont.intervalIntegrable.congr fun r hr ↦ ?_
  rw [uIoc_of_le zero_le_one] at hr
  exact (clippedGaussianCovKernel_div_eq_quotientSeries hr).symm

/-- Sharp Hermite lower bound $1 / 4 \le K$ on `cappedOUVarianceConstant`. -/
theorem one_div_four_le_cappedOUVarianceConstant :
    1 / 4 ≤ cappedOUVarianceConstant := by
  rw [cappedOUVarianceConstant_def]
  have hconst : ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) = 1 / 4 := by simp
  rw [← hconst, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on intervalIntegrable_const.1
    intervalIntegrable_clippedGaussianCovKernel_div.1 measurableSet_Ioc fun r hr ↦ ?_
  exact (le_div_iff₀ hr.1).mpr (one_div_four_mul_le_clippedGaussianCovKernel ⟨hr.1.le, hr.2⟩)

/-- Sharp variance upper bound $K \le \frac{1}{2} - \frac{1}{2\pi}$ on
`cappedOUVarianceConstant`. -/
theorem cappedOUVarianceConstant_le_variance :
    cappedOUVarianceConstant ≤ 1 / 2 - 1 / (2 * Real.pi) := by
  rw [cappedOUVarianceConstant_def]
  have hconst : ∫ _ in (0 : ℝ)..1, (1 / 2 - 1 / (2 * Real.pi)) =
      1 / 2 - 1 / (2 * Real.pi) := by simp
  rw [← hconst, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on intervalIntegrable_clippedGaussianCovKernel_div.1
    intervalIntegrable_const.1 measurableSet_Ioc fun r hr ↦ ?_
  exact (div_le_iff₀ hr.1).mpr (clippedGaussianCovKernel_le_variance_mul ⟨hr.1.le, hr.2⟩)

/-- Upper bound $K \le 1 - 2 / \pi$ on `cappedOUVarianceConstant`. -/
theorem cappedOUVarianceConstant_le_one_sub_two_div_pi :
    cappedOUVarianceConstant ≤ 1 - 2 / Real.pi :=
  cappedOUVarianceConstant_le_variance.trans half_sub_inv_two_pi_le

private lemma continuous_clippedGaussianCovKernel_exp_abs {κ : ℝ} (hκ : 0 < κ) :
    Continuous (fun x : ℝ ↦ clippedGaussianCovKernel (Real.exp (-κ * |x|))) :=
  continuousOn_clippedGaussianCovKernel.comp_continuous (by fun_prop) fun x ↦
    ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg x))⟩

/-- Exact reduction of the stationary cumulative-discharge variance double integral to a single
lag integral for $\kappa > 0$ and $u > 0$:
$\int_0^u \int_0^u \frac{\sigma^2}{2\kappa} h(e^{-\kappa|t-s|})\,\mathrm{d}s\,\mathrm{d}t =
\frac{\sigma^2}{\kappa} \int_0^u (u - \tau) h(e^{-\kappa\tau})\,\mathrm{d}\tau$. -/
theorem doubleIntegral_clippedGaussianCovKernel_eq_single {κ u : ℝ} (hκ : 0 < κ) (hu : 0 < u)
    (σ : ℝ) :
    (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u,
        (σ ^ 2 / (2 * κ)) * clippedGaussianCovKernel (Real.exp (-κ * |t - s|))) =
      (σ ^ 2 / κ) * ∫ τ in (0 : ℝ)..u,
        (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ)) := by
  set Φ : ℝ → ℝ := fun x ↦ clippedGaussianCovKernel (Real.exp (-κ * |x|))
  have hΦ : Continuous Φ := continuous_clippedGaussianCovKernel_exp_abs hκ
  have heven : ∀ x : ℝ, Φ (-x) = Φ x := fun x ↦ by simp only [Φ, abs_neg]
  set G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Φ τ
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (Φ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hΦ.intervalIntegrable 0 t)
      hΦ.stronglyMeasurable.stronglyMeasurableAtFilter hΦ.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
  have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..u, Φ (t - s)) = G t + G (u - t) := fun t ↦ by
    have hts : Continuous (fun s : ℝ ↦ Φ (t - s)) := hΦ.comp (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hts.intervalIntegrable 0 t) (hts.intervalIntegrable t u)]
    congr 1
    · simpa only [sub_self, sub_zero, G] using
        intervalIntegral.integral_comp_sub_left Φ t (a := (0 : ℝ)) (b := t)
    · have hsym : (∫ s in t..u, Φ (t - s)) = ∫ s in t..u, Φ (s - t) :=
        intervalIntegral.integral_congr fun s _ ↦ by simpa only [neg_sub] using heven (s - t)
      rw [hsym]
      simpa only [sub_self, G] using
        intervalIntegral.integral_comp_sub_right Φ t (a := t) (b := u)
  have hibp : (∫ t in (0 : ℝ)..u, (u - t) * Φ t) = ∫ t in (0 : ℝ)..u, G t := by
    have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := (0 : ℝ)) (b := u)
      (u := fun t ↦ u - t) (u' := fun _ ↦ (-1 : ℝ)) (v := G) (v' := Φ)
      (fun t _ ↦ by simpa using (hasDerivAt_id' t).const_sub u) (fun t _ ↦ hG_deriv t)
      intervalIntegrable_const (hΦ.intervalIntegrable 0 u)
    have hG0 : G 0 = 0 := intervalIntegral.integral_same
    simpa only [smul_eq_mul, sub_self, zero_mul, sub_zero, hG0, mul_zero, neg_one_mul,
      intervalIntegral.integral_neg, sub_neg_eq_add, zero_add] using h
  have hdouble : (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u, Φ (t - s)) =
      2 * ∫ τ in (0 : ℝ)..u, (u - τ) * Φ τ := by
    simp_rw [hinner]
    have hGu : Continuous (fun t : ℝ ↦ G (u - t)) := hG_cont.comp (by fun_prop)
    rw [intervalIntegral.integral_add (hG_cont.intervalIntegrable 0 u)
      (hGu.intervalIntegrable 0 u)]
    have hsub := intervalIntegral.integral_comp_sub_left G u (a := (0 : ℝ)) (b := u)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, ← two_mul, hibp]
  have hpull : (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u, (σ ^ 2 / (2 * κ)) * Φ (t - s)) =
      (σ ^ 2 / (2 * κ)) * ∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u, Φ (t - s) := by
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hpull, hdouble]
  have hpos_eq : (∫ τ in (0 : ℝ)..u, (u - τ) * Φ τ) =
      ∫ τ in (0 : ℝ)..u, (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hu.le] at hτ
    simp only [Φ, abs_of_nonneg hτ.1]
  rw [hpos_eq]
  field_simp [hκ.ne']

/-- Exact $r = e^{-\kappa\tau}$ change-of-variables representation of the cumulative-discharge
variance double integral for $\kappa > 0$ and $u > 0$:
$\int_0^u \int_0^u \frac{\sigma^2}{2\kappa} h(e^{-\kappa|t-s|})\,\mathrm{d}s\,\mathrm{d}t =
\frac{\sigma^2}{\kappa^2} \int_{e^{-\kappa u}}^1 \frac{h(r)}{r}\bigl(u + \frac{\ln r}{\kappa}\bigr)
\,\mathrm{d}r$. -/
theorem doubleIntegral_clippedGaussianCovKernel_eq_log_integral {κ u : ℝ} (hκ : 0 < κ)
    (hu : 0 < u) (σ : ℝ) :
    (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u,
        (σ ^ 2 / (2 * κ)) * clippedGaussianCovKernel (Real.exp (-κ * |t - s|))) =
      (σ ^ 2 / κ ^ 2) * ∫ r in Real.exp (-κ * u)..1,
        (clippedGaussianCovKernel r / r) * (u + Real.log r / κ) := by
  rw [doubleIntegral_clippedGaussianCovKernel_eq_single hκ hu σ]
  set f : ℝ → ℝ := fun τ ↦ Real.exp (-κ * τ)
  set f' : ℝ → ℝ := fun τ ↦ Real.exp (-κ * τ) * (-κ)
  set g : ℝ → ℝ := fun r ↦ (clippedGaussianCovKernel r / r) * (u + Real.log r / κ)
  have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) u, HasDerivAt f (f' τ) τ := fun τ _ ↦ by
    simpa [f, f'] using ((hasDerivAt_id' τ).const_mul (-κ)).exp
  have hf'_cont : ContinuousOn f' (uIcc (0 : ℝ) u) := by dsimp [f']; fun_prop
  have himg : f '' uIcc (0 : ℝ) u ⊆ Ioc 0 1 := by
    rw [uIcc_of_le hu.le]
    rintro r ⟨τ, hτ, rfl⟩
    exact ⟨Real.exp_pos _,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
  have hg_Ioc : ContinuousOn g (Ioc 0 1) := by
    refine ((continuousOn_clippedGaussianCovKernel.mono Ioc_subset_Icc_self).div
      continuousOn_id fun r hr ↦ hr.1.ne').mul ?_
    exact continuousOn_const.add
      ((Real.continuousOn_log.mono fun r (hr : r ∈ Ioc 0 1) ↦
        show r ∈ ({0} : Set ℝ)ᶜ from hr.1.ne').div_const κ)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont (hg_Ioc.mono himg)
  have hf0 : f 0 = 1 := by simp [f]
  have hfu : f u = Real.exp (-κ * u) := rfl
  rw [hf0, hfu, intervalIntegral.integral_symm (Real.exp (-κ * u)) 1] at hsub
  have hintegrand : (fun τ : ℝ ↦ (g ∘ f) τ * f' τ) =
      fun τ ↦ (-κ) * ((u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ))) := by
    ext τ
    dsimp only [Function.comp_apply, g, f, f']
    have hexp_ne : Real.exp (-κ * τ) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_exp]
    field_simp [hexp_ne, hκ.ne']; ring
  rw [hintegrand, intervalIntegral.integral_const_mul] at hsub
  have h1 : κ * ∫ τ in (0 : ℝ)..u, (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ)) =
      ∫ r in Real.exp (-κ * u)..1, g r := by linarith
  rw [← h1]
  have hne : κ ≠ 0 := hκ.ne'
  generalize ∫ τ in (0 : ℝ)..u, (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ)) = I
  field_simp [hne]

/-- Exact asymptotic linear variance growth law: for $\kappa > 0$,
$\frac{1}{u} \int_0^u \int_0^u \frac{\sigma^2}{2\kappa}
h(e^{-\kappa|t-s|})\,\mathrm{d}s\,\mathrm{d}t \to K \frac{\sigma^2}{\kappa^2}$ as $u \to \infty$. -/
theorem tendsto_doubleIntegral_clippedGaussianCovKernel_div {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) :
    Tendsto
      (fun u ↦ (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u,
        (σ ^ 2 / (2 * κ)) * clippedGaussianCovKernel (Real.exp (-κ * |t - s|))) / u)
      atTop (nhds (cappedOUVarianceConstant * (σ ^ 2 / κ ^ 2))) := by
  have hK_eq : cappedOUVarianceConstant =
      ∫ r in (0 : ℝ)..1, clippedGaussianCovQuotientSeries r := by
    rw [cappedOUVarianceConstant_def]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun r hr ↦ clippedGaussianCovKernel_div_eq_quotientSeries hr
  have hpiece1 : Tendsto
      (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, clippedGaussianCovKernel (Real.exp (-κ * τ)))
      atTop (nhds ((1 / κ) * cappedOUVarianceConstant)) := by
    have hcov_sub : ∀ {u : ℝ}, 0 ≤ u →
        (∫ τ in (0 : ℝ)..u, clippedGaussianCovKernel (Real.exp (-κ * τ))) =
          (1 / κ) * ∫ r in Real.exp (-κ * u)..1, clippedGaussianCovQuotientSeries r := by
      intro u hu
      set f : ℝ → ℝ := fun τ ↦ Real.exp (-κ * τ)
      set f' : ℝ → ℝ := fun τ ↦ Real.exp (-κ * τ) * (-κ)
      have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) u, HasDerivAt f (f' τ) τ := fun τ _ ↦ by
        simpa [f, f'] using ((hasDerivAt_id' τ).const_mul (-κ)).exp
      have hf'_cont : ContinuousOn f' (uIcc (0 : ℝ) u) := by dsimp [f']; fun_prop
      have himg : f '' uIcc (0 : ℝ) u ⊆ Icc (-1 : ℝ) 1 := by
        rw [uIcc_of_le hu]
        rintro r ⟨τ, hτ, rfl⟩
        exact ⟨by linarith [Real.exp_pos (-κ * τ)],
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
      have hsub := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont
        (continuousOn_clippedGaussianCovQuotientSeries.mono himg)
      have hf0 : f 0 = 1 := by simp [f]
      have hfu : f u = Real.exp (-κ * u) := rfl
      rw [hf0, hfu, intervalIntegral.integral_symm (Real.exp (-κ * u)) 1] at hsub
      have hintegrand : ∀ τ ∈ uIcc (0 : ℝ) u,
          (clippedGaussianCovQuotientSeries ∘ f) τ * f' τ =
            (-κ) * clippedGaussianCovKernel (Real.exp (-κ * τ)) := fun τ hτ ↦ by
        rw [uIcc_of_le hu] at hτ
        have hr : Real.exp (-κ * τ) ∈ Icc (-1 : ℝ) 1 :=
          ⟨by linarith [Real.exp_pos (-κ * τ)],
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
        dsimp only [Function.comp_apply, f, f']
        rw [clippedGaussianCovKernel_eq_mul_quotientSeries hr]; ring
      rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_const_mul] at hsub
      have h1 : κ * ∫ τ in (0 : ℝ)..u, clippedGaussianCovKernel (Real.exp (-κ * τ)) =
          ∫ r in Real.exp (-κ * u)..1, clippedGaussianCovQuotientSeries r := by linarith
      rw [← h1]
      have hne : κ ≠ 0 := hκ.ne'
      generalize ∫ τ in (0 : ℝ)..u, clippedGaussianCovKernel (Real.exp (-κ * τ)) = J
      field_simp [hne]
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-κ * u)) atTop (nhds 0) :=
      tendsto_exp_neg_mul_atTop hκ
    have hrem : Tendsto
        (fun u : ℝ ↦ ∫ r in (0 : ℝ)..Real.exp (-κ * u), clippedGaussianCovQuotientSeries r)
        atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have ha0 : 0 ≤ Real.exp (-κ * u) := (Real.exp_pos _).le
      have ha1 : Real.exp (-κ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
      have hint_a : IntervalIntegrable clippedGaussianCovQuotientSeries volume
          0 (Real.exp (-κ * u)) := by
        refine (continuousOn_clippedGaussianCovQuotientSeries.mono ?_).intervalIntegrable
        rw [uIcc_of_le ha0]; exact Icc_subset_Icc (by norm_num) ha1
      have hnn : 0 ≤ ∫ r in (0 : ℝ)..Real.exp (-κ * u), clippedGaussianCovQuotientSeries r :=
        intervalIntegral.integral_nonneg ha0 fun r hr ↦
          clippedGaussianCovQuotientSeries_nonneg ⟨hr.1, hr.2.trans ha1⟩
      have hle : (∫ r in (0 : ℝ)..Real.exp (-κ * u), clippedGaussianCovQuotientSeries r) ≤
          Real.exp (-κ * u) := by
        have hc : ∫ _ in (0 : ℝ)..Real.exp (-κ * u), (1 : ℝ) = Real.exp (-κ * u) := by simp
        conv_rhs => rw [← hc]
        exact intervalIntegral.integral_mono_on ha0 hint_a intervalIntegrable_const fun r hr ↦
          clippedGaussianCovQuotientSeries_le_one ⟨hr.1, hr.2.trans ha1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have htail := ((tendsto_const_nhds (x := cappedOUVarianceConstant)).sub hrem).const_mul (1 / κ)
    rw [sub_zero] at htail
    refine htail.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [hcov_sub hu]
    congr 1
    have ha0 : 0 ≤ Real.exp (-κ * u) := (Real.exp_pos _).le
    have ha1 : Real.exp (-κ * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
    have hint1 : IntervalIntegrable clippedGaussianCovQuotientSeries volume
        0 (Real.exp (-κ * u)) := by
      refine (continuousOn_clippedGaussianCovQuotientSeries.mono ?_).intervalIntegrable
      rw [uIcc_of_le ha0]; exact Icc_subset_Icc (by norm_num) ha1
    have hint2 : IntervalIntegrable clippedGaussianCovQuotientSeries volume
        (Real.exp (-κ * u)) 1 := by
      refine (continuousOn_clippedGaussianCovQuotientSeries.mono ?_).intervalIntegrable
      rw [uIcc_of_le ha1]; exact Icc_subset_Icc (by linarith) le_rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    linarith [hK_eq, hadj]
  have hpiece2 : Tendsto
      (fun u : ℝ ↦
        (∫ τ in (0 : ℝ)..u, τ * clippedGaussianCovKernel (Real.exp (-κ * τ))) / u)
      atTop (nhds 0) := by
    have hupper : Tendsto (fun u : ℝ ↦ (1 / κ ^ 2) / u) atTop (nhds 0) :=
      (tendsto_const_nhds (x := 1 / κ ^ 2)).div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      refine div_nonneg ?_ hu.le
      refine intervalIntegral.integral_nonneg hu.le fun τ hτ ↦ mul_nonneg hτ.1 ?_
      exact clippedGaussianCovKernel_nonneg ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      refine div_le_div_of_nonneg_right ?_ hu.le
      have hcont_k : ContinuousOn
          (fun τ : ℝ ↦ τ * clippedGaussianCovKernel (Real.exp (-κ * τ))) (uIcc 0 u) := by
        refine continuousOn_id.mul ?_
        refine continuousOn_clippedGaussianCovKernel.comp (by fun_prop) fun τ hτ ↦ ?_
        rw [uIcc_of_le hu.le] at hτ
        exact ⟨(Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
      have hmono : (∫ τ in (0 : ℝ)..u, τ * clippedGaussianCovKernel (Real.exp (-κ * τ))) ≤
          ∫ τ in (0 : ℝ)..u, τ * Real.exp (-κ * τ) := by
        refine intervalIntegral.integral_mono_on hu.le hcont_k.intervalIntegrable
          ((by fun_prop : Continuous fun τ : ℝ ↦ τ * Real.exp (-κ * τ)).intervalIntegrable 0 u)
          fun τ hτ ↦ mul_le_mul_of_nonneg_left ?_ hτ.1
        have hr : Real.exp (-κ * τ) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
        refine (clippedGaussianCovKernel_le_one_sub_two_div_pi_mul hr).trans ?_
        have hpos : (0 : ℝ) ≤ 2 / Real.pi := by positivity
        exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)
      have hftc : (∫ τ in (0 : ℝ)..u, τ * Real.exp (-κ * τ)) =
          (1 - (1 + κ * u) * Real.exp (-κ * u)) / κ ^ 2 := by
        set F : ℝ → ℝ := fun τ ↦ -((1 + κ * τ) / κ ^ 2) * Real.exp (-κ * τ)
        have hF : ∀ τ : ℝ, HasDerivAt F (τ * Real.exp (-κ * τ)) τ := fun τ ↦ by
          have hd1 : HasDerivAt (fun t : ℝ ↦ -((1 + κ * t) / κ ^ 2)) (-(κ / κ ^ 2)) τ := by
            simpa using
              (((hasDerivAt_id' τ).const_mul κ).const_add 1 |>.div_const (κ ^ 2)).fun_neg
          have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t))
              (Real.exp (-κ * τ) * (-κ)) τ := by
            simpa using ((hasDerivAt_id' τ).const_mul (-κ)).exp
          refine (hd1.fun_mul hd2).congr_deriv ?_
          field_simp [hκ.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
          ((by fun_prop : Continuous fun τ : ℝ ↦ τ * Real.exp (-κ * τ)).intervalIntegrable 0 u)]
        simp only [F, mul_zero, add_zero, Real.exp_zero, mul_one]
        field_simp [hκ.ne']; ring
      rw [hftc] at hmono
      refine hmono.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg κ))
      have hnn : 0 ≤ (1 + κ * u) * Real.exp (-κ * u) :=
        mul_nonneg (by positivity) (Real.exp_pos _).le
      linarith
  have hcomb := (hpiece1.sub hpiece2).const_mul (σ ^ 2 / κ)
  have htarget : (σ ^ 2 / κ) * ((1 / κ) * cappedOUVarianceConstant - 0) =
      cappedOUVarianceConstant * (σ ^ 2 / κ ^ 2) := by
    field_simp [hκ.ne']; ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [doubleIntegral_clippedGaussianCovKernel_eq_single hκ hu σ]
  have hc1 : ContinuousOn (fun τ : ℝ ↦ clippedGaussianCovKernel (Real.exp (-κ * τ)))
      (uIcc 0 u) := by
    refine continuousOn_clippedGaussianCovKernel.comp (by fun_prop) fun τ hτ ↦ ?_
    rw [uIcc_of_le hu.le] at hτ
    exact ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ.1)⟩
  have hlin : (∫ τ in (0 : ℝ)..u, (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ))) =
      u * (∫ τ in (0 : ℝ)..u, clippedGaussianCovKernel (Real.exp (-κ * τ))) -
        ∫ τ in (0 : ℝ)..u, τ * clippedGaussianCovKernel (Real.exp (-κ * τ)) := by
    have hfn : (fun τ : ℝ ↦ (u - τ) * clippedGaussianCovKernel (Real.exp (-κ * τ))) =
        fun τ ↦ u * clippedGaussianCovKernel (Real.exp (-κ * τ)) -
          τ * clippedGaussianCovKernel (Real.exp (-κ * τ)) := by ext τ; ring
    have hc_u : ContinuousOn (fun τ : ℝ ↦ u * clippedGaussianCovKernel (Real.exp (-κ * τ)))
        (uIcc 0 u) := continuousOn_const.mul hc1
    have hc_t : ContinuousOn (fun τ : ℝ ↦ τ * clippedGaussianCovKernel (Real.exp (-κ * τ)))
        (uIcc 0 u) := continuousOn_id.mul hc1
    rw [hfn, intervalIntegral.integral_sub hc_u.intervalIntegrable hc_t.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [hlin]
  field_simp [hu.ne']

/-- Uniform upper bound on $\frac{\sigma^2}{\kappa^2} \int_0^1 \frac{h(r)}{r}
\bigl(1 - e^{-\kappa u}(1 + r) + e^{-2\kappa u} r\bigr)\,\mathrm{d}r$: for $\kappa > 0$ and
$u \ge 0$, this integral is bounded above by $K \frac{\sigma^2}{\kappa^2}$ uniformly in $u$. -/
theorem unedited_var_SY_exact_le {κ u : ℝ} (hκ : 0 < κ) (hu : 0 ≤ u) (σ : ℝ) :
    (σ ^ 2 / κ ^ 2) * (∫ r in (0 : ℝ)..1,
        (clippedGaussianCovKernel r / r) *
          (1 - Real.exp (-κ * u) * (1 + r) + Real.exp (-2 * κ * u) * r)) ≤
      (σ ^ 2 / κ ^ 2) * cappedOUVarianceConstant := by
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg σ) (sq_nonneg κ))
  rw [cappedOUVarianceConstant_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable
      (fun r : ℝ ↦ (clippedGaussianCovKernel r / r) *
        (1 - Real.exp (-κ * u) * (1 + r) + Real.exp (-2 * κ * u) * r)) volume 0 1 := by
    simpa only [smul_eq_mul] using
      intervalIntegrable_clippedGaussianCovKernel_div.smul_continuousOn
        (by fun_prop : ContinuousOn (fun r : ℝ ↦
          1 - Real.exp (-κ * u) * (1 + r) + Real.exp (-2 * κ * u) * r) (uIcc 0 1))
  refine setIntegral_mono_on hint.1 intervalIntegrable_clippedGaussianCovKernel_div.1
    measurableSet_Ioc fun r hr ↦ ?_
  have hq_nn : 0 ≤ clippedGaussianCovKernel r / r :=
    div_nonneg (clippedGaussianCovKernel_nonneg ⟨hr.1.le, hr.2⟩) hr.1.le
  refine mul_le_of_le_one_right hq_nn ?_
  have he0 : 0 ≤ Real.exp (-κ * u) := (Real.exp_pos _).le
  have he1 : Real.exp (-κ * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
  have he2 : Real.exp (-2 * κ * u) = Real.exp (-κ * u) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [he2, show 1 - Real.exp (-κ * u) * (1 + r) + Real.exp (-κ * u) ^ 2 * r =
    1 - Real.exp (-κ * u) * (1 + r * (1 - Real.exp (-κ * u))) by ring]
  have hprod_nn : 0 ≤ Real.exp (-κ * u) * (1 + r * (1 - Real.exp (-κ * u))) :=
    mul_nonneg he0 (add_nonneg zero_le_one (mul_nonneg hr.1.le (by linarith)))
  linarith

/-- On the calibrated bottleneck parameters $(\kappa, \sigma) = (0.2, 139.5)$, the uniformly
bounded integral $\frac{\sigma^2}{\kappa^2} \int_0^1 \frac{h(r)}{r}\bigl(1 - e^{-\kappa u}(1 + r) +
e^{-2\kappa u} r\bigr)\,\mathrm{d}r$ does not equal the cumulative-discharge variance double
integral for all $u > 0$ (refuted at $u = 30$). -/
theorem not_unedited_var_SY_exact_calibrated :
    ¬ ∀ u > (0 : ℝ),
      (∫ t in (0 : ℝ)..u, ∫ s in (0 : ℝ)..u,
          (139.5 ^ 2 / (2 * 0.2)) * clippedGaussianCovKernel (Real.exp (-0.2 * |t - s|))) =
        (139.5 ^ 2 / 0.2 ^ 2) * ∫ r in (0 : ℝ)..1,
          (clippedGaussianCovKernel r / r) *
            (1 - Real.exp (-0.2 * u) * (1 + r) + Real.exp (-2 * 0.2 * u) * r) := by
  intro hall
  have h30 := hall 30 (by norm_num)
  have hub_rhs : (139.5 ^ 2 / 0.2 ^ 2) * (∫ r in (0 : ℝ)..1,
      (clippedGaussianCovKernel r / r) *
        (1 - Real.exp (-0.2 * 30) * (1 + r) + Real.exp (-2 * 0.2 * 30) * r)) ≤
      139.5 ^ 2 / 0.2 ^ 2 := by
    refine (unedited_var_SY_exact_le (by norm_num) (by norm_num) 139.5).trans ?_
    refine mul_le_of_le_one_right (by positivity) ?_
    refine cappedOUVarianceConstant_le_one_sub_two_div_pi.trans ?_
    have hpos : (0 : ℝ) ≤ 2 / Real.pi := by positivity
    linarith
  have hlb_lhs : (139.5 ^ 2 / 0.2 ^ 2) * (25 / 4 : ℝ) <
      ∫ t in (0 : ℝ)..30, ∫ s in (0 : ℝ)..30,
        (139.5 ^ 2 / (2 * 0.2)) * clippedGaussianCovKernel (Real.exp (-0.2 * |t - s|)) := by
    rw [doubleIntegral_clippedGaussianCovKernel_eq_single (by norm_num) (by norm_num) 139.5]
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ (30 - τ) * clippedGaussianCovKernel (Real.exp (-0.2 * τ)))
        (uIcc 0 30) := by
      refine (continuousOn_const.sub continuousOn_id).mul ?_
      refine continuousOn_clippedGaussianCovKernel.comp (by fun_prop) fun τ hτ ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 30)] at hτ
      exact ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hτ.1)⟩
    have hmono : (∫ τ in (0 : ℝ)..30, (30 - τ) * ((1 / 4 : ℝ) * Real.exp (-0.2 * τ))) ≤
        ∫ τ in (0 : ℝ)..30, (30 - τ) * clippedGaussianCovKernel (Real.exp (-0.2 * τ)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun τ : ℝ ↦
          (30 - τ) * ((1 / 4 : ℝ) * Real.exp (-0.2 * τ))).intervalIntegrable 0 30)
        hcont.intervalIntegrable fun τ hτ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [hτ.2])
      exact one_div_four_mul_le_clippedGaussianCovKernel ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hτ.1)⟩
    have hftc : (∫ τ in (0 : ℝ)..30, (30 - τ) * ((1 / 4 : ℝ) * Real.exp (-0.2 * τ))) =
        (25 / 4 : ℝ) * Real.exp (-6) + 125 / 4 := by
      set F : ℝ → ℝ := fun τ ↦ ((5 / 4 : ℝ) * τ - 125 / 4) * Real.exp (-0.2 * τ)
      have hF : ∀ τ : ℝ, HasDerivAt F ((30 - τ) * ((1 / 4 : ℝ) * Real.exp (-0.2 * τ))) τ :=
        fun τ ↦ by
          have hd1 : HasDerivAt (fun t : ℝ ↦ (5 / 4 : ℝ) * t - 125 / 4) (5 / 4) τ := by
            simpa using ((hasDerivAt_id' τ).const_mul (5 / 4 : ℝ)).sub_const (125 / 4 : ℝ)
          have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-0.2 * t))
              (Real.exp (-0.2 * τ) * (-0.2)) τ := by
            simpa using ((hasDerivAt_id' τ).const_mul (-0.2 : ℝ)).exp
          refine (hd1.fun_mul hd2).congr_deriv ?_
          ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ)
        ((by fun_prop : Continuous fun τ : ℝ ↦
          (30 - τ) * ((1 / 4 : ℝ) * Real.exp (-0.2 * τ))).intervalIntegrable 0 30)]
      simp only [F]
      rw [show (-0.2 : ℝ) * 30 = -6 by norm_num, show (-0.2 : ℝ) * 0 = 0 by norm_num,
        Real.exp_zero]
      ring
    have hexp_pos : 0 < (25 / 4 : ℝ) * Real.exp (-6) := mul_pos (by norm_num) (Real.exp_pos _)
    have hgt : (125 / 4 : ℝ) <
        ∫ τ in (0 : ℝ)..30, (30 - τ) * clippedGaussianCovKernel (Real.exp (-0.2 * τ)) := by
      linarith
    calc (139.5 ^ 2 / 0.2 ^ 2) * (25 / 4 : ℝ)
        = (139.5 ^ 2 / 0.2) * (125 / 4 : ℝ) := by norm_num
      _ < (139.5 ^ 2 / 0.2) *
          ∫ τ in (0 : ℝ)..30, (30 - τ) * clippedGaussianCovKernel (Real.exp (-0.2 * τ)) :=
          mul_lt_mul_of_pos_left hgt (by norm_num)
  linarith

end CumulativeDischargeVariance

/-! ### 4. Wald Inverse-Gaussian Queue-Delay Law and Calibrated Corridor Moments -/

section WaldQueueDelay

/-- Wald inverse-Gaussian law $\mathrm{IG}\bigl(\frac{B}{c_{\max} - \delta},
\frac{B^2}{\sigma_{\mathrm{eff}}^2}\bigr)$ of the bottleneck queue-delay first-passage time
$\tau_q = \inf\{u \ge 0 : M(u) \ge B\}$ under drift $c_{\max} - \delta$ and effective diffusion
volatility $\sigma_{\mathrm{eff}}$. -/
def queueDelayIGLaw (B cmax δ σEff : ℝ) : Measure ℝ :=
  TauCeti.Probability.inverseGaussianMeasure (B / (cmax - δ)) (B ^ 2 / σEff ^ 2)

/-- Definitional equality for `queueDelayIGLaw`. -/
lemma queueDelayIGLaw_def (B cmax δ σEff : ℝ) :
    queueDelayIGLaw B cmax δ σEff =
      TauCeti.Probability.inverseGaussianMeasure (B / (cmax - δ)) (B ^ 2 / σEff ^ 2) := rfl

/-- Set evaluation of `queueDelayIGLaw`. -/
@[simp, grind =]
lemma queueDelayIGLaw_apply (B cmax δ σEff : ℝ) (A : Set ℝ) :
    queueDelayIGLaw B cmax δ σEff A =
      TauCeti.Probability.inverseGaussianMeasure (B / (cmax - δ)) (B ^ 2 / σEff ^ 2) A := rfl

/-- `queueDelayIGLaw` is a probability measure whenever $B > 0$,
$\delta < c_{\max}$, and $\sigma_{\mathrm{eff}} > 0$. -/
theorem isProbabilityMeasure_queueDelayIGLaw {B cmax δ σEff : ℝ} (hB : 0 < B)
    (hδ : δ < cmax) (hσ : 0 < σEff) :
    IsProbabilityMeasure (queueDelayIGLaw B cmax δ σEff) := by
  rw [queueDelayIGLaw_def]
  exact TauCeti.Probability.isProbabilityMeasure_inverseGaussianMeasure
    (div_pos hB (sub_pos.mpr hδ)) (div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hσ))

/-- Exact expectation of `queueDelayIGLaw`: for $B > 0$, $\delta < c_{\max}$, and
$\sigma_{\mathrm{eff}} > 0$, $\mathbb{E}[\tau_q] = \frac{B}{c_{\max} - \delta}$. -/
theorem integral_id_queueDelayIGLaw {B cmax δ σEff : ℝ} (hB : 0 < B) (hδ : δ < cmax)
    (hσ : 0 < σEff) :
    ∫ x, x ∂queueDelayIGLaw B cmax δ σEff = B / (cmax - δ) := by
  rw [queueDelayIGLaw_def]
  exact TauCeti.Probability.integral_id_inverseGaussianMeasure
    (div_pos hB (sub_pos.mpr hδ)) (div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hσ))

/-- Exact variance of `queueDelayIGLaw`: for $B > 0$, $\delta < c_{\max}$, and
$\sigma_{\mathrm{eff}} > 0$,
$\mathrm{Var}[\tau_q] = \frac{B\,\sigma_{\mathrm{eff}}^2}{(c_{\max} - \delta)^3}$. -/
theorem variance_id_queueDelayIGLaw {B cmax δ σEff : ℝ} (hB : 0 < B) (hδ : δ < cmax)
    (hσ : 0 < σEff) :
    variance id (queueDelayIGLaw B cmax δ σEff) = B * σEff ^ 2 / (cmax - δ) ^ 3 := by
  have hsub : cmax - δ ≠ 0 := (sub_pos.mpr hδ).ne'
  rw [queueDelayIGLaw_def, TauCeti.Probability.variance_id_inverseGaussianMeasure
    (div_pos hB (sub_pos.mpr hδ)) (div_pos (sq_pos_of_pos hB) (sq_pos_of_pos hσ))]
  field_simp [hB.ne', hsub, hσ.ne']

/-- On the calibrated bottleneck parameters $\kappa = 0.2$ and $\sigma = 139.5$, the stationary
capping drift loss $\delta = \sigma / \sqrt{4\pi\kappa}$ is strictly below the capacity cap
$c_{\max} = 6240$, ensuring positive net discharge drift $c_{\max} - \delta > 0$. -/
theorem cappedOUDriftLoss_calibrated_lt_cmax :
    cappedOUDriftLoss 139.5 0.2 < 6240 := by
  rw [cappedOUDriftLoss_apply]
  have hrad : (1 : ℝ) < 4 * Real.pi * 0.2 := by linarith [Real.pi_gt_three]
  have hsqrt : (1 : ℝ) < Real.sqrt (4 * Real.pi * 0.2) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hrad
  have hdiv : (139.5 : ℝ) / Real.sqrt (4 * Real.pi * 0.2) < 139.5 :=
    div_lt_self (by norm_num) hsqrt
  linarith

/-- Non-vacuous probability-measure instantiation of `queueDelayIGLaw` on the
calibrated I-880N bottleneck parameters $(\kappa, c_{\max}, \sigma, B) = (0.2, 6240, 139.5, 500)$
with asymptotic diffusion volatility $\sigma_{\mathrm{eff}} = \sqrt{K}\,(\sigma / \kappa)$. -/
theorem isProbabilityMeasure_queueDelayIGLaw_calibrated :
    IsProbabilityMeasure
      (queueDelayIGLaw 500 6240 (cappedOUDriftLoss 139.5 0.2)
        (Real.sqrt cappedOUVarianceConstant * (139.5 / 0.2))) := by
  refine isProbabilityMeasure_queueDelayIGLaw (by norm_num)
    cappedOUDriftLoss_calibrated_lt_cmax ?_
  have hK : 0 < cappedOUVarianceConstant :=
    lt_of_lt_of_le (by norm_num) one_div_four_le_cappedOUVarianceConstant
  exact mul_pos (Real.sqrt_pos.mpr hK) (by norm_num)

/-- Calibrated queue-delay mean on $(\kappa, c_{\max}, \sigma, B) = (0.2, 6240, 139.5, 500)$. -/
theorem integral_id_queueDelayIGLaw_calibrated :
    (∫ x, x ∂queueDelayIGLaw 500 6240 (cappedOUDriftLoss 139.5 0.2)
        (Real.sqrt cappedOUVarianceConstant * (139.5 / 0.2))) =
      500 / (6240 - cappedOUDriftLoss 139.5 0.2) := by
  refine integral_id_queueDelayIGLaw (by norm_num) cappedOUDriftLoss_calibrated_lt_cmax ?_
  have hK : 0 < cappedOUVarianceConstant :=
    lt_of_lt_of_le (by norm_num) one_div_four_le_cappedOUVarianceConstant
  exact mul_pos (Real.sqrt_pos.mpr hK) (by norm_num)

/-- Calibrated queue-delay variance on $(\kappa, c_{\max}, \sigma, B) = (0.2, 6240, 139.5, 500)$
with effective diffusion variance rate $K \sigma^2 / \kappa^2$. -/
theorem variance_id_queueDelayIGLaw_calibrated :
    variance id
        (queueDelayIGLaw 500 6240 (cappedOUDriftLoss 139.5 0.2)
          (Real.sqrt cappedOUVarianceConstant * (139.5 / 0.2))) =
      500 * (cappedOUVarianceConstant * (139.5 ^ 2 / 0.2 ^ 2)) /
        (6240 - cappedOUDriftLoss 139.5 0.2) ^ 3 := by
  have hK : 0 < cappedOUVarianceConstant :=
    lt_of_lt_of_le (by norm_num) one_div_four_le_cappedOUVarianceConstant
  rw [variance_id_queueDelayIGLaw (by norm_num) cappedOUDriftLoss_calibrated_lt_cmax
    (mul_pos (Real.sqrt_pos.mpr hK) (by norm_num)), mul_pow, Real.sq_sqrt hK.le, div_pow]

end WaldQueueDelay

end Papers.arxiv_2505_08059
