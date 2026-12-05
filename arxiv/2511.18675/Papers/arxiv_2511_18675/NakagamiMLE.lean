module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, D. A. Riofrío Almeida, D. P. Moya Osorio, "Exploring Spatial Flexibility
   and Phase Design in Fluid Reconfigurable Intelligent Surfaces: A Physical Layer Security
   Perspective", arXiv:2511.18675 (v1), https://arxiv.org/abs/2511.18675. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.18675/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Maximum Likelihood Estimation and Approximate Gamma SNR Laws for Nakagami-m Fading

This module formalizes Section IV.A and Appendix A of Vega-Sánchez et al. (`arXiv:2511.18675v1`),
developing the Nakagami-$m$ fading envelope density, the exact Gamma law of the scaled squared
envelope $\gamma = \overline{\gamma}|H|^2$, the maximum likelihood estimation (MLE) log-likelihood
and score equations from positive channel training samples, existence and uniqueness of the exact
MLE $(\hat{m}, \hat{\Omega})$, the closed-form quadratic estimator arising from the second-order
asymptotic expansion of the digamma function, and the resulting approximate Gamma received-SNR
PDF and CDF in Proposition 1, all proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `NakagamiParams`, `nakagamiChannelPDF`, `nakagamiChannelPDF_eq_nakagamiPDFReal`,
  `nakagamiChannelPDF_pos`, `integral_nakagamiChannelPDF_eq_one`, `hasLaw_snr_gammaMeasure`:
  Nakagami-$m$ envelope parameters, density, unit-integral normalization, and Gamma law of
  $\overline{\gamma} H^2$.
- `ChannelSample`, `ChannelSample.sampleOmega`, `ChannelSample.sampleLogMeanSq`,
  `ChannelSample.amgmDelta`, `ChannelSample.sampleOmega_pos`, `ChannelSample.amgmDelta_nonneg`,
  `ChannelSample.amgmDelta_eq_zero_iff`: positive training samples, closed-form spread estimator
  $\hat{\Omega}$, and nonnegativity and strict-positivity characterization of the AM--GM
  discrepancy $\Delta$.
- `nakagamiLogLik`, `nakagamiLogLik_eq`, `hasDerivAt_nakagamiLogLik_omega`,
  `deriv_nakagamiLogLik_omega_eq_zero_iff`, `nakagamiLogLik_le_sampleOmega`,
  `hasDerivAt_nakagamiLogLik_m`, `deriv_nakagamiLogLik_m_eq_zero_iff`: log-likelihood formula,
  partial derivatives with respect to $\Omega$ and $m$, and exact score equations.
- `strictAntiOn_log_sub_digamma`, `tendsto_log_sub_digamma_atTop`,
  `tendsto_log_sub_digamma_nhdsGT_zero`, `existsUnique_log_sub_digamma_eq`,
  `existsUnique_exactNakagamiMLE`, `existsUnique_globalMax_nakagamiLogLik`: strict monotonicity
  and boundary limits of $\log m - \psi(m)$ and unique global optimality of the exact MLE on
  $(0, \infty) \times (0, \infty)$ for non-constant samples.
- `digammaSecondOrder`, `approxNakagamiM`, `approxNakagamiM_pos`,
  `approxNakagamiM_solves_quadratic`: second-order asymptotic digamma truncation and closed-form
  positive root of the resulting quadratic equation.
- `snrGammaPDF`, `snrGammaCDF`, `snrGammaPDF_eq_gammaPDFReal_of_ne_zero`,
  `snrGammaPDF_ae_eq_gammaPDFReal`, `snrGammaCDF_eq_cdf_gammaMeasure`,
  `hasPDF_and_cdf_snr_of_nakagami`: approximate Gamma received-SNR PDF and CDF and their exact
  agreement with `ProbabilityTheory.gammaPDFReal` and `ProbabilityTheory.cdf`.

## Source correspondence

* `main.tex` (`arXiv:2511.18675v1`):
  - Section IV.A, `\label{eq:eq8}`: `nakagamiLogLik`, `nakagamiLogLik_eq`.
  - Section IV.A, `\label{eq:eq9}`: `hasDerivAt_nakagamiLogLik_omega`,
    `deriv_nakagamiLogLik_omega_eq_zero_iff`, `hasDerivAt_nakagamiLogLik_m`,
    `deriv_nakagamiLogLik_m_eq_zero_iff`.
  - Section IV.A, `\label{Propos1}` and `\label{eqEveBob}`: `snrGammaPDF`, `snrGammaCDF`,
    `snrGammaPDF_eq_gammaPDFReal_of_ne_zero`, `snrGammaPDF_ae_eq_gammaPDFReal`,
    `snrGammaCDF_eq_cdf_gammaMeasure`, `hasPDF_and_cdf_snr_of_nakagami`.
  - Section IV.A, `\label{eq:parameters}`(a): `ChannelSample.sampleOmega`,
    `nakagamiLogLik_le_sampleOmega`, `existsUnique_exactNakagamiMLE`.
  - Section IV.A, `\label{eq:parameters}`(b): `digammaSecondOrder`, `approxNakagamiM`,
    `approxNakagamiM_pos`, `approxNakagamiM_solves_quadratic`.
  - Appendix A, `\label{eq:Nakagami}`: `NakagamiParams`, `nakagamiChannelPDF`,
    `nakagamiChannelPDF_eq_nakagamiPDFReal`, `nakagamiChannelPDF_pos`,
    `integral_nakagamiChannelPDF_eq_one`, `hasLaw_snr_gammaMeasure`.
  - Appendix A, `\label{eq:mMLNaka}`: `ChannelSample.sampleLogMeanSq`,
    `ChannelSample.amgmDelta`, `ChannelSample.amgmDelta_nonneg`,
    `ChannelSample.amgmDelta_eq_zero_iff`, `strictAntiOn_log_sub_digamma`,
    `existsUnique_log_sub_digamma_eq`, `existsUnique_exactNakagamiMLE`.

## Formalization notes

* Section IV.A, Proposition 1 (`\label{Propos1}`, `\label{eqEveBob}` in `arXiv:2511.18675v1`):
  The denominator of the eavesdropper received-SNR PDF
  $f_{\gamma_{\mathrm{E},(\mathcal{P}^\star)}}(\gamma_{\mathrm{E}})$ is printed as
  $\Gamma(k_{\mathrm{E}})\,\overline{\gamma}_{\mathrm{E}}\,\theta_{\mathrm{E}}^{k_{\mathrm{E}}}$,
  omitting the exponent $k_{\mathrm{E}}$ on $\overline{\gamma}_{\mathrm{E}}$. Since
  $\gamma_{\mathrm{E},(\mathcal{P}^\star)} = \overline{\gamma}_{\mathrm{E}} |H_{\mathrm{E}}|^2$
  where $|H_{\mathrm{E}}|^2$ is Gamma-distributed with shape $k_{\mathrm{E}}$ and scale
  $\theta_{\mathrm{E}} = \Omega_{\mathrm{E}} / m_{\mathrm{E}}$, scaling by
  $\overline{\gamma}_{\mathrm{E}} > 0$ yields a Gamma distribution with shape $k_{\mathrm{E}}$
  and scale $\overline{\gamma}_{\mathrm{E}} \theta_{\mathrm{E}}$, whose normalizing factor is
  $\Gamma(k_{\mathrm{E}})\,(\overline{\gamma}_{\mathrm{E}}\theta_{\mathrm{E}})^{k_{\mathrm{E}}}$.
  `snrGammaPDF` formalizes this repaired density so that it integrates to $1$ and matches
  `ProbabilityTheory.gammaPDFReal`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2511_18675

/-! ### Nakagami-m Density and Squared-Envelope Gamma Law -/

/-- Positive shape and spread parameters `(m, Ω)` of a Nakagami-`m` fading distribution. -/
@[ext]
structure NakagamiParams where
  /-- Fading shape parameter `m > 0`. -/
  m : ℝ
  /-- Average fading power (spread) parameter `Ω > 0`. -/
  Ω : ℝ
  /-- Positivity of the shape parameter. -/
  m_pos : 0 < m
  /-- Positivity of the spread parameter. -/
  omega_pos : 0 < Ω

/-- Probability density function of the Nakagami-`m` fading envelope magnitude on `ℝ`,
vanishing on `h ≤ 0`. -/
def nakagamiChannelPDF (p : NakagamiParams) (h : ℝ) : ℝ :=
  if 0 < h then
    2 * p.m ^ p.m * h ^ (2 * p.m - 1) / (Real.Gamma p.m * p.Ω ^ p.m) *
      Real.exp (-(p.m * h ^ 2 / p.Ω))
  else 0

/-- Definitional unfolding of `nakagamiChannelPDF`. -/
theorem nakagamiChannelPDF_def (p : NakagamiParams) (h : ℝ) :
    nakagamiChannelPDF p h =
      if 0 < h then
        2 * p.m ^ p.m * h ^ (2 * p.m - 1) / (Real.Gamma p.m * p.Ω ^ p.m) *
          Real.exp (-(p.m * h ^ 2 / p.Ω))
      else 0 :=
  rfl

/-- Evaluation of `nakagamiChannelPDF` for positive arguments `0 < h`. -/
@[simp]
theorem nakagamiChannelPDF_of_pos (p : NakagamiParams) {h : ℝ} (hh : 0 < h) :
    nakagamiChannelPDF p h =
      2 * p.m ^ p.m * h ^ (2 * p.m - 1) / (Real.Gamma p.m * p.Ω ^ p.m) *
        Real.exp (-(p.m * h ^ 2 / p.Ω)) :=
  ite_eq_left hh

/-- Evaluation of `nakagamiChannelPDF` for nonpositive arguments `h ≤ 0`. -/
@[simp]
theorem nakagamiChannelPDF_of_nonpos (p : NakagamiParams) {h : ℝ} (hh : h ≤ 0) :
    nakagamiChannelPDF p h = 0 :=
  ite_eq_right (not_lt.mpr hh)

/-- The Nakagami-`m` channel PDF coincides pointwise on `ℝ` with
`TauCeti.Probability.nakagamiPDFReal`. -/
theorem nakagamiChannelPDF_eq_nakagamiPDFReal (p : NakagamiParams) (h : ℝ) :
    nakagamiChannelPDF p h = TauCeti.Probability.nakagamiPDFReal p.m p.Ω h := by
  by_cases hh : 0 < h
  · rw [nakagamiChannelPDF_of_pos p hh,
      TauCeti.Probability.nakagamiPDFReal_of_pos p.m_pos p.omega_pos hh,
      Real.div_rpow p.m_pos.le p.omega_pos.le]
    have hΩ : p.Ω ^ p.m ≠ 0 := (Real.rpow_pos_of_pos p.omega_pos p.m).ne'
    have hΓ : Real.Gamma p.m ≠ 0 := (Real.Gamma_pos_of_pos p.m_pos).ne'
    have hΩ0 : p.Ω ≠ 0 := p.omega_pos.ne'
    congr 1
    · field_simp [hΩ, hΓ]
    · congr 1
      field_simp [hΩ0]
  · have hle : h ≤ 0 := le_of_not_gt hh
    rw [nakagamiChannelPDF_of_nonpos p hle, TauCeti.Probability.nakagamiPDFReal_of_nonpos hle]

/-- `nakagamiChannelPDF` is nonnegative everywhere on `ℝ`. -/
theorem nakagamiChannelPDF_nonneg (p : NakagamiParams) (h : ℝ) :
    0 ≤ nakagamiChannelPDF p h := by
  rw [nakagamiChannelPDF_eq_nakagamiPDFReal]
  exact TauCeti.Probability.nakagamiPDFReal_nonneg p.m p.Ω h

/-- `nakagamiChannelPDF` is strictly positive on the positive half-line `0 < h`. -/
theorem nakagamiChannelPDF_pos (p : NakagamiParams) {h : ℝ} (hh : 0 < h) :
    0 < nakagamiChannelPDF p h := by
  rw [nakagamiChannelPDF_eq_nakagamiPDFReal,
    TauCeti.Probability.nakagamiPDFReal_pos_iff p.m_pos p.omega_pos]
  exact hh

/-- `nakagamiChannelPDF` is Lebesgue measurable. -/
@[fun_prop]
theorem measurable_nakagamiChannelPDF (p : NakagamiParams) :
    Measurable (nakagamiChannelPDF p) := by
  simpa only [funext (nakagamiChannelPDF_eq_nakagamiPDFReal p)] using
    TauCeti.Probability.measurable_nakagamiPDFReal p.m p.Ω

/-- `nakagamiChannelPDF` integrates to `1` over `ℝ`. -/
theorem integral_nakagamiChannelPDF_eq_one (p : NakagamiParams) :
    ∫ h : ℝ, nakagamiChannelPDF p h = 1 := by
  simp_rw [nakagamiChannelPDF_eq_nakagamiPDFReal]
  exact TauCeti.Probability.integral_nakagamiPDFReal p.m_pos p.omega_pos

/-- If `H` has a Nakagami-`m` law with parameters `p = (m, Ω)` and `0 < avgSNR`, then the
instantaneous SNR `avgSNR * H ^ 2` follows a Gamma law with shape `m` and rate
`m / (avgSNR * Ω)`. -/
theorem hasLaw_snr_gammaMeasure {α : Type*} [MeasurableSpace α] {P : Measure α} {H : α → ℝ}
    (p : NakagamiParams) (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure p.m p.Ω) P)
    {avgSNR : ℝ} (hSNR : 0 < avgSNR) :
    HasLaw (fun ω ↦ avgSNR * (H ω) ^ 2) (gammaMeasure p.m (p.m / (avgSNR * p.Ω))) P := by
  have hsq : HasLaw (fun ω ↦ (H ω) ^ 2) (gammaMeasure p.m (p.m / p.Ω)) P :=
    TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure p.m_pos p.omega_pos hH
  have hmul : HasLaw (fun x : ℝ ↦ avgSNR * x)
      (gammaMeasure p.m ((p.m / p.Ω) / avgSNR)) (gammaMeasure p.m (p.m / p.Ω)) :=
    ⟨by fun_prop, TauCeti.Probability.gammaMeasure_map_const_mul hSNR⟩
  have hrate : (p.m / p.Ω) / avgSNR = p.m / (avgSNR * p.Ω) := by
    rw [div_div, mul_comm p.Ω avgSNR]
  rw [← hrate]
  exact hmul.fun_comp hsq

/-! ### Training Samples, Log-Likelihood, and Exact MLE Score Equations -/

/-- A non-empty training sample of `n + 1` positive channel envelope magnitudes. -/
@[ext]
structure ChannelSample (n : ℕ) where
  /-- Observed positive channel envelope magnitudes. -/
  vals : Fin (n + 1) → ℝ
  /-- Strict positivity of every observed channel magnitude. -/
  vals_pos : ∀ j : Fin (n + 1), 0 < vals j

namespace ChannelSample

/-- Sample mean-square estimator `(1 / (n + 1)) * ∑ j, (s.vals j) ^ 2` for the Nakagami
spread parameter `Ω`. -/
def sampleOmega {n : ℕ} (s : ChannelSample n) : ℝ :=
  (∑ j : Fin (n + 1), (s.vals j) ^ 2) / ((n + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `ChannelSample.sampleOmega`. -/
theorem sampleOmega_def {n : ℕ} (s : ChannelSample n) :
    s.sampleOmega = (∑ j : Fin (n + 1), (s.vals j) ^ 2) / ((n + 1 : ℕ) : ℝ) :=
  rfl

/-- Evaluation of `ChannelSample.sampleOmega` for a singleton sample `n = 0`. -/
@[simp]
theorem sampleOmega_zero (s : ChannelSample 0) :
    s.sampleOmega = (s.vals 0) ^ 2 := by
  simp [sampleOmega_def]

/-- Sample mean of the squared log-magnitudes `(1 / (n + 1)) * ∑ j, log ((s.vals j) ^ 2)`. -/
def sampleLogMeanSq {n : ℕ} (s : ChannelSample n) : ℝ :=
  (∑ j : Fin (n + 1), Real.log ((s.vals j) ^ 2)) / ((n + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `ChannelSample.sampleLogMeanSq`. -/
theorem sampleLogMeanSq_def {n : ℕ} (s : ChannelSample n) :
    s.sampleLogMeanSq = (∑ j : Fin (n + 1), Real.log ((s.vals j) ^ 2)) / ((n + 1 : ℕ) : ℝ) :=
  rfl

/-- Evaluation of `ChannelSample.sampleLogMeanSq` for a singleton sample `n = 0`. -/
@[simp]
theorem sampleLogMeanSq_zero (s : ChannelSample 0) :
    s.sampleLogMeanSq = Real.log ((s.vals 0) ^ 2) := by
  simp [sampleLogMeanSq_def]

/-- Logarithmic arithmetic–geometric mean discrepancy `log s.sampleOmega - s.sampleLogMeanSq`
of the squared channel magnitudes. -/
def amgmDelta {n : ℕ} (s : ChannelSample n) : ℝ :=
  Real.log s.sampleOmega - s.sampleLogMeanSq

/-- Definitional unfolding of `ChannelSample.amgmDelta`. -/
theorem amgmDelta_def {n : ℕ} (s : ChannelSample n) :
    s.amgmDelta = Real.log s.sampleOmega - s.sampleLogMeanSq :=
  rfl

/-- Evaluation of `ChannelSample.amgmDelta` for a singleton sample `n = 0`. -/
@[simp]
theorem amgmDelta_zero (s : ChannelSample 0) :
    s.amgmDelta = 0 := by
  simp [amgmDelta_def]

/-- The sample mean-square `s.sampleOmega` is strictly positive. -/
theorem sampleOmega_pos {n : ℕ} (s : ChannelSample n) : 0 < s.sampleOmega := by
  rw [sampleOmega_def]
  have hsum : 0 < ∑ j : Fin (n + 1), (s.vals j) ^ 2 :=
    Finset.sum_pos (fun j _ ↦ sq_pos_of_pos (s.vals_pos j)) Finset.univ_nonempty
  positivity

private lemma sampleOmega_eq_weighted_sum {n : ℕ} (s : ChannelSample n) :
    s.sampleOmega =
      ∑ j ∈ Finset.univ, (1 / ((n + 1 : ℕ) : ℝ)) • (s.vals j) ^ 2 := by
  rw [sampleOmega_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, one_div]

private lemma sampleLogMeanSq_eq_weighted_sum {n : ℕ} (s : ChannelSample n) :
    s.sampleLogMeanSq =
      ∑ j ∈ Finset.univ, (1 / ((n + 1 : ℕ) : ℝ)) • Real.log ((s.vals j) ^ 2) := by
  rw [sampleLogMeanSq_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, one_div]

/-- The logarithmic AM--GM discrepancy `s.amgmDelta` is nonnegative by Jensen's inequality. -/
theorem amgmDelta_nonneg {n : ℕ} (s : ChannelSample n) : 0 ≤ s.amgmDelta := by
  have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin (n + 1))), (1 / ((n + 1 : ℕ) : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), (s.vals j) ^ 2 ∈ Set.Ioi (0 : ℝ) :=
    fun j _ ↦ Set.mem_Ioi.mpr (sq_pos_of_pos (s.vals_pos j))
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_pos hw_sum hmem
  rw [← sampleLogMeanSq_eq_weighted_sum s, ← sampleOmega_eq_weighted_sum s] at hjensen
  rw [amgmDelta_def]
  linarith

/-- The logarithmic AM--GM discrepancy `s.amgmDelta` vanishes if and only if all sample
observations are equal. -/
theorem amgmDelta_eq_zero_iff {n : ℕ} (s : ChannelSample n) :
    s.amgmDelta = 0 ↔ ∀ j k : Fin (n + 1), s.vals j = s.vals k := by
  have hw_pos : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 < 1 / ((n + 1 : ℕ) : ℝ) :=
    fun _ _ ↦ by positivity
  have hw_sum : ∑ _j ∈ (Finset.univ : Finset (Fin (n + 1))), (1 / ((n + 1 : ℕ) : ℝ)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), (s.vals j) ^ 2 ∈ Set.Ioi (0 : ℝ) :=
    fun j _ ↦ Set.mem_Ioi.mpr (sq_pos_of_pos (s.vals_pos j))
  have heq_iff := strictConcaveOn_log_Ioi.map_sum_eq_iff_of_pos hw_pos hw_sum hmem
  rw [← sampleOmega_eq_weighted_sum s, ← sampleLogMeanSq_eq_weighted_sum s] at heq_iff
  rw [amgmDelta_def, sub_eq_zero, heq_iff]
  constructor
  · intro h j k
    exact (sq_eq_sq₀ (s.vals_pos j).le (s.vals_pos k).le).mp
      (h (Finset.mem_univ j) (Finset.mem_univ k))
  · intro h j _ k _
    rw [h j k]

/-- `s.amgmDelta` is strictly positive if and only if the sample contains two distinct values. -/
theorem amgmDelta_pos_iff {n : ℕ} (s : ChannelSample n) :
    0 < s.amgmDelta ↔ ∃ j k : Fin (n + 1), s.vals j ≠ s.vals k := by
  rw [lt_iff_le_and_ne, and_iff_right s.amgmDelta_nonneg, ne_comm,
    ne_eq, s.amgmDelta_eq_zero_iff]
  push Not
  rfl

end ChannelSample

/-- Nakagami-`m` log-likelihood function of a positive channel sample `s` at shape `m` and
spread `Ω`. -/
def nakagamiLogLik {n : ℕ} (s : ChannelSample n) (m Ω : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), Real.log (TauCeti.Probability.nakagamiPDFReal m Ω (s.vals j))

/-- Definitional unfolding of `nakagamiLogLik`. -/
theorem nakagamiLogLik_def {n : ℕ} (s : ChannelSample n) (m Ω : ℝ) :
    nakagamiLogLik s m Ω =
      ∑ j : Fin (n + 1), Real.log (TauCeti.Probability.nakagamiPDFReal m Ω (s.vals j)) :=
  rfl

/-- Outside the positive parameter orthant `0 < m ∧ 0 < Ω`, `nakagamiLogLik` evaluates to `0`
by Mathlib's convention `Real.log 0 = 0`. -/
@[simp]
theorem nakagamiLogLik_of_not_pos {n : ℕ} (s : ChannelSample n) {m Ω : ℝ}
    (h : ¬ (0 < m ∧ 0 < Ω)) : nakagamiLogLik s m Ω = 0 := by
  rw [nakagamiLogLik_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [TauCeti.Probability.nakagamiPDFReal_of_not_pos (fun h' ↦ h ⟨h'.1, h'.2.1⟩), Real.log_zero]

/-- Explicit closed-form expansion of the Nakagami-`m` log-likelihood for `0 < m` and `0 < Ω`. -/
theorem nakagamiLogLik_eq {n : ℕ} (s : ChannelSample n) {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiLogLik s m Ω =
      (n + 1 : ℝ) * (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m) - m * Real.log Ω) +
        (2 * m - 1) * ∑ j : Fin (n + 1), Real.log (s.vals j) -
        (m / Ω) * ∑ j : Fin (n + 1), (s.vals j) ^ 2 := by
  have hterm (j : Fin (n + 1)) :
      Real.log (TauCeti.Probability.nakagamiPDFReal m Ω (s.vals j)) =
        (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m) - m * Real.log Ω) +
          (2 * m - 1) * Real.log (s.vals j) - (m / Ω) * (s.vals j) ^ 2 := by
    have hj : 0 < s.vals j := s.vals_pos j
    have h1 : 0 < 2 * (m / Ω) ^ m / Real.Gamma m :=
      div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hm hΩ) m))
        (Real.Gamma_pos_of_pos hm)
    have h2 : 0 < (s.vals j) ^ (2 * m - 1) := Real.rpow_pos_of_pos hj (2 * m - 1)
    have h3 : 0 < Real.exp (-(m / Ω * (s.vals j) ^ 2)) := Real.exp_pos _
    have h12 : 0 < 2 * (m / Ω) ^ m / Real.Gamma m * (s.vals j) ^ (2 * m - 1) := mul_pos h1 h2
    have hnum : 0 < 2 * (m / Ω) ^ m :=
      mul_pos two_pos (Real.rpow_pos_of_pos (div_pos hm hΩ) m)
    rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hj,
      Real.log_mul h12.ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_div hnum.ne' (Real.Gamma_pos_of_pos hm).ne',
      Real.log_mul two_ne_zero (Real.rpow_pos_of_pos (div_pos hm hΩ) m).ne',
      Real.log_rpow (div_pos hm hΩ), Real.log_div hm.ne' hΩ.ne',
      Real.log_rpow hj, Real.log_exp]
    ring
  rw [nakagamiLogLik_def]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Partial derivative of `Ω ↦ nakagamiLogLik s m Ω` on `(0, ∞)` for fixed `m > 0`. -/
theorem hasDerivAt_nakagamiLogLik_omega {n : ℕ} (s : ChannelSample n) {m Ω : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) :
    HasDerivAt (fun x ↦ nakagamiLogLik s m x)
      ((n + 1 : ℝ) * m * (s.sampleOmega - Ω) / Ω ^ 2) Ω := by
  let S₁ : ℝ := ∑ j : Fin (n + 1), Real.log (s.vals j)
  let S₂ : ℝ := ∑ j : Fin (n + 1), (s.vals j) ^ 2
  have hev : (fun x ↦ (n + 1 : ℝ) *
      (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m) - m * Real.log x) +
      (2 * m - 1) * S₁ - (m / x) * S₂) =ᶠ[𝓝 Ω] fun x ↦ nakagamiLogLik s m x := by
    filter_upwards [isOpen_Ioi.mem_nhds hΩ] with x hx
    exact (nakagamiLogLik_eq s hm hx).symm
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x) Ω⁻¹ Ω := Real.hasDerivAt_log hΩ.ne'
  have h1 : HasDerivAt
      (fun x : ℝ ↦ (n + 1 : ℝ) *
        (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m) - m * Real.log x))
      ((n + 1 : ℝ) * -(m * Ω⁻¹)) Ω :=
    ((hlog.const_mul m).const_sub
      (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m))).const_mul (n + 1 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ ↦ m / x) (m * (-(Ω ^ 2)⁻¹)) Ω :=
    ((hasDerivAt_inv hΩ.ne').const_mul m).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv m x).symm)
  have h2 : HasDerivAt (fun x : ℝ ↦ (m / x) * S₂) ((m * (-(Ω ^ 2)⁻¹)) * S₂) Ω :=
    hinv.mul_const S₂
  have hS₂ : S₂ = (n + 1 : ℝ) * s.sampleOmega := by
    rw [ChannelSample.sampleOmega_def, Nat.cast_add_one]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [S₂]
    field_simp [hn]
  refine ((h1.add_const ((2 * m - 1) * S₁)).fun_sub h2).congr_of_eventuallyEq hev.symm
    |>.congr_deriv ?_
  rw [hS₂]
  have hΩ0 : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩ0]
  ring

/-- The `Ω`-derivative of `nakagamiLogLik s m Ω` vanishes on `(0, ∞)` if and only if
`Ω = s.sampleOmega`. -/
theorem deriv_nakagamiLogLik_omega_eq_zero_iff {n : ℕ} (s : ChannelSample n) {m Ω : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) :
    deriv (fun x ↦ nakagamiLogLik s m x) Ω = 0 ↔ Ω = s.sampleOmega := by
  rw [(hasDerivAt_nakagamiLogLik_omega s hm hΩ).deriv, div_eq_zero_iff,
    mul_eq_zero, sub_eq_zero, eq_comm]
  have hpos1 : (n + 1 : ℝ) * m ≠ 0 := by positivity
  have hpos2 : Ω ^ 2 ≠ 0 := (sq_pos_of_pos hΩ).ne'
  tauto

private theorem le_max_of_deriv_pos_neg {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Set.Ioi 0))
    (hpos : ∀ x ∈ Set.Ioo 0 c, 0 < deriv f x)
    (hneg : ∀ x ∈ Set.Ioi c, deriv f x < 0) {x : ℝ} (hx : 0 < x) :
    f x ≤ f c ∧ (f x = f c ↔ x = c) := by
  have hmono : StrictMonoOn f (Set.Ioc 0 c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 c)
      (hcont.mono fun y hy ↦ hy.1) fun y hy ↦ ?_
    rw [interior_Ioc] at hy
    exact hpos y hy
  have hanti : StrictAntiOn f (Set.Ici c) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici c)
      (hcont.mono fun y hy ↦ hc.trans_le hy) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    exact hneg y hy
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hlt' := hmono ⟨hx, hlt.le⟩ ⟨hc, le_rfl⟩ hlt
    exact ⟨hlt'.le, ⟨fun heq ↦ (hlt'.ne heq).elim, fun heq ↦ (hlt.ne heq).elim⟩⟩
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt' := hanti le_rfl hgt.le hgt
    exact ⟨hlt'.le, ⟨fun heq ↦ (hlt'.ne heq).elim, fun heq ↦ (hgt.ne heq.symm).elim⟩⟩

/-- For any fixed `m > 0`, `Ω ↦ nakagamiLogLik s m Ω` achieves its global maximum on `(0, ∞)`
at `Ω = s.sampleOmega`. -/
theorem nakagamiLogLik_le_sampleOmega {n : ℕ} (s : ChannelSample n) {m Ω : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiLogLik s m Ω ≤ nakagamiLogLik s m s.sampleOmega := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun y ↦ nakagamiLogLik s m y) x :=
    fun x hx ↦ (hasDerivAt_nakagamiLogLik_omega s hm hx).differentiableAt
  have hcont : ContinuousOn (fun y ↦ nakagamiLogLik s m y) (Set.Ioi 0) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  refine (le_max_of_deriv_pos_neg s.sampleOmega_pos hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_) hΩ).1
  · rw [(hasDerivAt_nakagamiLogLik_omega s hm hx.1).deriv]
    have hnum : 0 < (n + 1 : ℝ) * m * (s.sampleOmega - x) :=
      mul_pos (by positivity) (sub_pos.mpr hx.2)
    exact div_pos hnum (sq_pos_of_pos hx.1)
  · rw [(hasDerivAt_nakagamiLogLik_omega s hm (s.sampleOmega_pos.trans hx)).deriv]
    have hnum : (n + 1 : ℝ) * m * (s.sampleOmega - x) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (s.sampleOmega_pos.trans hx))

/-- For fixed `m > 0` and `Ω > 0`, `nakagamiLogLik s m Ω = nakagamiLogLik s m s.sampleOmega`
if and only if `Ω = s.sampleOmega`. -/
theorem nakagamiLogLik_eq_sampleOmega_iff {n : ℕ} (s : ChannelSample n) {m Ω : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiLogLik s m Ω = nakagamiLogLik s m s.sampleOmega ↔ Ω = s.sampleOmega := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun y ↦ nakagamiLogLik s m y) x :=
    fun x hx ↦ (hasDerivAt_nakagamiLogLik_omega s hm hx).differentiableAt
  have hcont : ContinuousOn (fun y ↦ nakagamiLogLik s m y) (Set.Ioi 0) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  refine (le_max_of_deriv_pos_neg s.sampleOmega_pos hcont (fun x hx ↦ ?_) (fun x hx ↦ ?_) hΩ).2
  · rw [(hasDerivAt_nakagamiLogLik_omega s hm hx.1).deriv]
    have hnum : 0 < (n + 1 : ℝ) * m * (s.sampleOmega - x) :=
      mul_pos (by positivity) (sub_pos.mpr hx.2)
    exact div_pos hnum (sq_pos_of_pos hx.1)
  · rw [(hasDerivAt_nakagamiLogLik_omega s hm (s.sampleOmega_pos.trans hx)).deriv]
    have hnum : (n + 1 : ℝ) * m * (s.sampleOmega - x) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hx)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (s.sampleOmega_pos.trans hx))

private theorem nakagamiLogLik_at_sampleOmega_eq {n : ℕ} (s : ChannelSample n) {m : ℝ}
    (hm : 0 < m) :
    nakagamiLogLik s m s.sampleOmega =
      (n + 1 : ℝ) *
        (Real.log 2 + m * Real.log m - Real.log (Real.Gamma m) - m * s.amgmDelta - m) -
        ∑ j : Fin (n + 1), Real.log (s.vals j) := by
  rw [nakagamiLogLik_eq s hm s.sampleOmega_pos]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hΩ : s.sampleOmega ≠ 0 := s.sampleOmega_pos.ne'
  have hS₂ : ∑ j : Fin (n + 1), (s.vals j) ^ 2 = (n + 1 : ℝ) * s.sampleOmega := by
    rw [ChannelSample.sampleOmega_def, Nat.cast_add_one]
    field_simp [hn]
  have hS₁ : 2 * ∑ j : Fin (n + 1), Real.log (s.vals j) = (n + 1 : ℝ) * s.sampleLogMeanSq := by
    rw [ChannelSample.sampleLogMeanSq_def, Nat.cast_add_one]
    have hlogsq : ∑ j : Fin (n + 1), Real.log ((s.vals j) ^ 2) =
        2 * ∑ j : Fin (n + 1), Real.log (s.vals j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [hlogsq]
    field_simp [hn]
  have hterm1 : (m / s.sampleOmega) * ∑ j : Fin (n + 1), (s.vals j) ^ 2 = (n + 1 : ℝ) * m := by
    rw [hS₂]
    field_simp [hΩ]
  have hterm2 : (2 * m - 1) * ∑ j : Fin (n + 1), Real.log (s.vals j) =
      (n + 1 : ℝ) * (m * s.sampleLogMeanSq) - ∑ j : Fin (n + 1), Real.log (s.vals j) := by
    linear_combination m * hS₁
  rw [hterm1, hterm2, ChannelSample.amgmDelta_def]
  ring

/-- Derivative of the profile log-likelihood `m ↦ nakagamiLogLik s m s.sampleOmega` on `(0, ∞)`. -/
theorem hasDerivAt_nakagamiLogLik_m {n : ℕ} (s : ChannelSample n) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x ↦ nakagamiLogLik s x s.sampleOmega)
      ((n + 1 : ℝ) * (Real.log m - Real.digamma m - s.amgmDelta)) m := by
  let S₁ : ℝ := ∑ j : Fin (n + 1), Real.log (s.vals j)
  have hev : (fun x ↦ (n + 1 : ℝ) *
      (Real.log 2 + x * Real.log x - Real.log (Real.Gamma x) - x * s.amgmDelta - x) - S₁) =ᶠ[𝓝 m]
      fun x ↦ nakagamiLogLik s x s.sampleOmega := by
    filter_upwards [isOpen_Ioi.mem_nhds hm] with x hx
    exact (nakagamiLogLik_at_sampleOmega_eq s hx).symm
  have hxlog : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log m + m * m⁻¹) m :=
    (hasDerivAt_id m).mul (Real.hasDerivAt_log hm.ne')
  have hlogΓ : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma x)) (Real.digamma m) m :=
    Real.hasDerivAt_log_Gamma fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hxΔ : HasDerivAt (fun x : ℝ ↦ x * s.amgmDelta) (1 * s.amgmDelta) m :=
    (hasDerivAt_id m).mul_const s.amgmDelta
  have hinner : HasDerivAt
      (fun x : ℝ ↦ Real.log 2 + x * Real.log x - Real.log (Real.Gamma x) - x * s.amgmDelta - x)
      ((1 * Real.log m + m * m⁻¹) - Real.digamma m - 1 * s.amgmDelta - 1) m :=
    (((hxlog.const_add (Real.log 2)).sub hlogΓ).sub hxΔ).sub (hasDerivAt_id m)
  refine ((hinner.const_mul (n + 1 : ℝ)).sub_const S₁).congr_of_eventuallyEq hev.symm
    |>.congr_deriv ?_
  rw [mul_inv_cancel₀ hm.ne']
  ring

/-- The `m`-derivative of `nakagamiLogLik s m s.sampleOmega` vanishes on `(0, ∞)` if and only if
`Real.log m - Real.digamma m = s.amgmDelta`. -/
theorem deriv_nakagamiLogLik_m_eq_zero_iff {n : ℕ} (s : ChannelSample n) {m : ℝ} (hm : 0 < m) :
    deriv (fun x ↦ nakagamiLogLik s x s.sampleOmega) m = 0 ↔
      Real.log m - Real.digamma m = s.amgmDelta := by
  rw [(hasDerivAt_nakagamiLogLik_m s hm).deriv, mul_eq_zero]
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [hpos, false_or, sub_eq_zero]

/-! ### Exact MLE Existence and Uniqueness, and Quadratic Digamma Approximation -/

private theorem one_div_lt_polygamma_one {x : ℝ} (hx : 0 < x) :
    1 / x < Real.polygamma 1 x := by
  let f : ℕ → ℝ := fun k ↦ 1 / (x + k) - 1 / (x + k + 1)
  let g : ℕ → ℝ := fun k ↦ 1 / (x + k) ^ 2
  have hf_nn (k : ℕ) : 0 ≤ f k := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hxk (by linarith))
  have hf_sum (N : ℕ) : ∑ k ∈ Finset.range N, f k = 1 / x - 1 / (x + N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [f]
      push_cast
      ring
  have hf_lim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 (1 / x)) := by
    simp_rw [hf_sum, one_div]
    have hinv : Tendsto (fun N : ℕ ↦ (x + (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hf : HasSum f (1 / x) := (hasSum_iff_tendsto_nat_of_nonneg hf_nn (1 / x)).mpr hf_lim
  have hg : HasSum g (Real.polygamma 1 x) :=
    (Real.hasSum_polygamma_of_pos (le_refl 1) hx).congr_fun fun k ↦ by
      dsimp only [g]
      norm_num
  have hle (k : ℕ) : f k ≤ g k := by
    have hxk : 0 < x + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hxk1 : 0 < x + k + 1 := by linarith
    have hfeq : f k = 1 / ((x + k) * (x + k + 1)) := by
      dsimp only [f]
      field_simp [hxk.ne', hxk1.ne']
      ring
    rw [hfeq]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hxk) (by nlinarith)
  have hlt0 : f 0 < g 0 := by
    have hfeq : f 0 = 1 / (x * (x + 1)) := by
      dsimp only [f]
      simp only [Nat.cast_zero, add_zero]
      field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
      ring
    have hgeq : g 0 = 1 / x ^ 2 := by simp [g]
    rw [hfeq, hgeq]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hx) (by nlinarith)
  exact hasSum_lt hle hlt0 hf hg

/-- The function `m ↦ Real.log m - Real.digamma m` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_log_sub_digamma :
    StrictAntiOn (fun m : ℝ ↦ Real.log m - Real.digamma m) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun m : ℝ ↦ Real.log m - Real.digamma m) (Set.Ioi 0) :=
    (Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp hx).ne').sub
      (by simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun x hx ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hx
  have hd_dig : HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
    rw [Real.polygamma_one]
    simpa only [funext Real.polygamma_zero] using
      ((Real.contDiffAt_polygamma 0 (x := x) fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k]).differentiableAt (by simp)).hasDerivAt
  rw [((Real.hasDerivAt_log hx.ne').fun_sub hd_dig).deriv, ← one_div]
  exact sub_neg.mpr (one_div_lt_polygamma_one hx)

/-- `Real.log m - Real.digamma m` tends to `0` as `m → +∞`. -/
theorem tendsto_log_sub_digamma_atTop :
    Tendsto (fun m : ℝ ↦ Real.log m - Real.digamma m) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℝ ↦ 1 / m) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact Real.abs_digamma_sub_log_le hm

/-- `Real.log m - Real.digamma m` tends to `+∞` as `m → 0⁺`. -/
theorem tendsto_log_sub_digamma_nhdsGT_zero :
    Tendsto (fun m : ℝ ↦ Real.log m - Real.digamma m) (𝓝[>] 0) atTop := by
  have hsqrt_pos : ∀ᶠ m : ℝ in 𝓝[>] 0, Real.sqrt m ∈ Set.Ioi (0 : ℝ) :=
    eventually_nhdsWithin_of_forall fun m hm ↦ Real.sqrt_pos.mpr hm
  have h0 : Tendsto (fun m : ℝ ↦ Real.sqrt m) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun m : ℝ ↦ Real.sqrt m) (Set.Ioi 0) 0 :=
      Real.continuous_sqrt.continuousWithinAt
    simpa only [ContinuousWithinAt, Real.sqrt_zero] using hc
  have hsqrt_tendsto : Tendsto (fun m : ℝ ↦ Real.sqrt m) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hsqrt_pos
  have hinv_tendsto : Tendsto (fun m : ℝ ↦ (Real.sqrt m)⁻¹ - Real.log 2) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_add (tendsto_inv_nhdsGT_zero.comp hsqrt_tendsto) tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hinv_tendsto
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with m hm
  have hm0 : 0 < m := hm.1
  have hm4 : m < 1 / 4 := hm.2
  have hsqrt0 : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hsqrt_lt : Real.sqrt m < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hm0.le (by linarith)
  let u : ℝ := (Real.sqrt m)⁻¹
  have hu2 : 2 < u := by
    have h := one_div_lt_one_div_of_lt hsqrt0 hsqrt_lt
    simpa [u] using h
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt0)
  have hlogm : Real.log m = -2 * Real.log u := by
    have : Real.log u = -(Real.log m / 2) := by
      dsimp only [u]
      rw [Real.log_inv, Real.log_sqrt hm0.le]
    linarith
  have hinvm : 1 / m = u ^ 2 := by
    dsimp only [u]
    rw [inv_pow, Real.sq_sqrt hm0.le, one_div]
  have hsum_ge : u ≤ Real.log m + 1 / m := by
    rw [hlogm, hinvm]
    nlinarith
  have hrec : Real.digamma (m + 1) = Real.digamma m + 1 / m :=
    Real.digamma_apply_add_one fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdig_le : Real.digamma (m + 1) ≤ Real.log 2 :=
    (Real.digamma_le_log_le (by linarith)).1.trans
      (Real.log_le_log (by linarith) (by linarith))
  linarith

/-- For every `Δ > 0`, there exists a unique `m > 0` solving `Real.log m - Real.digamma m = Δ`. -/
theorem existsUnique_log_sub_digamma_eq {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃! m : ℝ, 0 < m ∧ Real.log m - Real.digamma m = Δ := by
  have hcont : ContinuousOn (fun m : ℝ ↦ Real.log m - Real.digamma m) (Set.Ioi 0) :=
    (Real.continuousOn_log.mono fun x hx ↦ (Set.mem_Ioi.mp hx).ne').sub
      (by simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn)
  have hivt := isPreconnected_Ioi.intermediate_value_Ioi
    (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ)))
    (le_principal_iff.mpr self_mem_nhdsWithin)
    hcont tendsto_log_sub_digamma_atTop tendsto_log_sub_digamma_nhdsGT_zero hΔ
  obtain ⟨m, hm, hmeq⟩ := hivt
  refine ⟨m, ⟨hm, hmeq⟩, fun m' ⟨hm', hmeq'⟩ ↦ ?_⟩
  exact strictAntiOn_log_sub_digamma.injOn hm' hm (hmeq'.trans hmeq.symm)

/-- Any positive solution `mHat` to the profile score equation `Real.log mHat - Real.digamma mHat
= s.amgmDelta` makes `(mHat, s.sampleOmega)` the unique global maximizer of `nakagamiLogLik s` on
`(0, ∞) × (0, ∞)`. -/
theorem nakagamiLogLik_le_of_score {n : ℕ} (s : ChannelSample n) {mHat m Ω : ℝ}
    (hmHat : 0 < mHat) (hscore : Real.log mHat - Real.digamma mHat = s.amgmDelta)
    (hm : 0 < m) (hΩ : 0 < Ω) :
    nakagamiLogLik s m Ω ≤ nakagamiLogLik s mHat s.sampleOmega ∧
      (nakagamiLogLik s m Ω = nakagamiLogLik s mHat s.sampleOmega ↔
        m = mHat ∧ Ω = s.sampleOmega) := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun y ↦ nakagamiLogLik s y s.sampleOmega) x :=
    fun x hx ↦ (hasDerivAt_nakagamiLogLik_m s hx).differentiableAt
  have hcont : ContinuousOn (fun y ↦ nakagamiLogLik s y s.sampleOmega) (Set.Ioi 0) :=
    fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hm_opt := le_max_of_deriv_pos_neg hmHat hcont
    (fun x hx ↦ by
      rw [(hasDerivAt_nakagamiLogLik_m s hx.1).deriv]
      have hgt := strictAntiOn_log_sub_digamma hx.1 hmHat hx.2
      exact mul_pos (by positivity) (by linarith))
    (fun x hx ↦ by
      rw [(hasDerivAt_nakagamiLogLik_m s (hmHat.trans hx)).deriv]
      have hlt := strictAntiOn_log_sub_digamma hmHat (hmHat.trans hx) hx
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)) hm
  have hΩ_le := nakagamiLogLik_le_sampleOmega s hm hΩ
  have hΩ_iff := nakagamiLogLik_eq_sampleOmega_iff s hm hΩ
  refine ⟨hΩ_le.trans hm_opt.1, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have h1 : nakagamiLogLik s m Ω = nakagamiLogLik s m s.sampleOmega :=
      le_antisymm hΩ_le (hm_opt.1.trans_eq heq.symm)
    have h2 : nakagamiLogLik s m s.sampleOmega = nakagamiLogLik s mHat s.sampleOmega :=
      h1.symm.trans heq
    exact ⟨hm_opt.2.mp h2, hΩ_iff.mp h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Existence and uniqueness of the exact Nakagami-`m` MLE**: for any non-constant channel
sample (`0 < s.amgmDelta`), there exists a unique pair `(mHat, ΩHat)` in `(0, ∞) × (0, ∞)`
satisfying the exact score equations and globally maximizing `nakagamiLogLik s` on
`(0, ∞) × (0, ∞)`. -/
theorem existsUnique_exactNakagamiMLE {n : ℕ} (s : ChannelSample n) (hΔ : 0 < s.amgmDelta) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      Real.log p.1 - Real.digamma p.1 = s.amgmDelta ∧
      p.2 = s.sampleOmega ∧
      ∀ m Ω : ℝ, 0 < m → 0 < Ω → nakagamiLogLik s m Ω ≤ nakagamiLogLik s p.1 p.2 := by
  obtain ⟨mHat, ⟨hmHat, hscore⟩, huniq⟩ := existsUnique_log_sub_digamma_eq hΔ
  refine ⟨(mHat, s.sampleOmega),
    ⟨hmHat, s.sampleOmega_pos, hscore, rfl, fun m Ω hm hΩ ↦
      (nakagamiLogLik_le_of_score s hmHat hscore hm hΩ).1⟩, ?_⟩
  rintro ⟨m', Ω'⟩ ⟨hm', hΩ', hscore', hΩeq, _⟩
  exact Prod.ext (huniq m' ⟨hm', hscore'⟩) hΩeq

/-- Global maximizer uniqueness for `nakagamiLogLik s` on `(0, ∞) × (0, ∞)` without assuming the
score equations in the uniqueness predicate. -/
theorem existsUnique_globalMax_nakagamiLogLik {n : ℕ} (s : ChannelSample n)
    (hΔ : 0 < s.amgmDelta) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∀ m Ω : ℝ, 0 < m → 0 < Ω → nakagamiLogLik s m Ω ≤ nakagamiLogLik s p.1 p.2 := by
  obtain ⟨mHat, ⟨hmHat, hscore⟩, _⟩ := existsUnique_log_sub_digamma_eq hΔ
  refine ⟨(mHat, s.sampleOmega),
    ⟨hmHat, s.sampleOmega_pos, fun m Ω hm hΩ ↦
      (nakagamiLogLik_le_of_score s hmHat hscore hm hΩ).1⟩, ?_⟩
  rintro ⟨m', Ω'⟩ ⟨hm', hΩ', hmax⟩
  have hle := (nakagamiLogLik_le_of_score s hmHat hscore hm' hΩ').1
  have hge := hmax mHat s.sampleOmega hmHat s.sampleOmega_pos
  obtain ⟨rfl, rfl⟩ :=
    (nakagamiLogLik_le_of_score s hmHat hscore hm' hΩ').2.mp (le_antisymm hle hge)
  rfl

/-- Second-order asymptotic approximation `log m - 1 / (2 * m) - 1 / (12 * m ^ 2)` to the
digamma function `ψ(m)` for large `m > 0`. -/
def digammaSecondOrder (m : ℝ) : ℝ :=
  Real.log m - 1 / (2 * m) - 1 / (12 * m ^ 2)

/-- Definitional unfolding of `digammaSecondOrder`. -/
theorem digammaSecondOrder_def (m : ℝ) :
    digammaSecondOrder m = Real.log m - 1 / (2 * m) - 1 / (12 * m ^ 2) :=
  rfl

/-- Totalized value of `digammaSecondOrder` at `0`. -/
@[simp]
theorem digammaSecondOrder_zero : digammaSecondOrder 0 = 0 := by
  simp [digammaSecondOrder_def]

/-- Closed-form approximate Nakagami-`m` maximum likelihood estimator obtained by substituting
the second-order asymptotic digamma expansion into the score equation. -/
def approxNakagamiM (Δ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ)

/-- Definitional unfolding of `approxNakagamiM`. -/
theorem approxNakagamiM_def (Δ : ℝ) :
    approxNakagamiM Δ = (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ) :=
  rfl

/-- Totalized value of `approxNakagamiM` at `0`. -/
@[simp]
theorem approxNakagamiM_zero : approxNakagamiM 0 = 0 := by
  simp [approxNakagamiM_def]

/-- For every `Δ > 0`, the closed-form approximate estimator `approxNakagamiM Δ` is strictly
positive. -/
theorem approxNakagamiM_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < approxNakagamiM Δ := by
  rw [approxNakagamiM_def]
  positivity

/-- For `Δ > 0` and `m > 0`, the second-order approximate score equation
`Real.log m - digammaSecondOrder m = Δ` holds if and only if `m = approxNakagamiM Δ`. -/
theorem approxNakagamiM_solves_quadratic {Δ m : ℝ} (hΔ : 0 < Δ) (hm : 0 < m) :
    Real.log m - digammaSecondOrder m = Δ ↔ m = approxNakagamiM Δ := by
  have hdiff : Real.log m - digammaSecondOrder m = 1 / (2 * m) + 1 / (12 * m ^ 2) := by
    rw [digammaSecondOrder_def]
    ring
  have hm0 : m ≠ 0 := hm.ne'
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have hquad_iff : 1 / (2 * m) + 1 / (12 * m ^ 2) = Δ ↔ 12 * Δ * m ^ 2 - 6 * m - 1 = 0 := by
    constructor
    · intro h
      have hmul : (1 / (2 * m) + 1 / (12 * m ^ 2)) * (12 * m ^ 2) = Δ * (12 * m ^ 2) :=
        congrArg (· * (12 * m ^ 2)) h
      have hsimp : (1 / (2 * m) + 1 / (12 * m ^ 2)) * (12 * m ^ 2) = 6 * m + 1 := by
        field_simp [hm0]
        ring
      linarith
    · intro h
      have h6 : 6 * m + 1 = 12 * Δ * m ^ 2 := by linarith
      calc
        1 / (2 * m) + 1 / (12 * m ^ 2) = (6 * m + 1) / (12 * m ^ 2) := by
          field_simp [hm0]
          ring
        _ = (12 * Δ * m ^ 2) / (12 * m ^ 2) := by rw [h6]
        _ = Δ := by field_simp [hm0]
  have harg_pos : 0 < 1 + 4 * Δ / 3 := by positivity
  have hsqrt_sq : (3 * Real.sqrt (1 + 4 * Δ / 3)) ^ 2 = 9 + 12 * Δ := by
    rw [mul_pow, Real.sq_sqrt harg_pos.le]
    ring
  have hcomp_sq : (12 * Δ * m - 3) ^ 2 - (3 * Real.sqrt (1 + 4 * Δ / 3)) ^ 2 =
      12 * Δ * (12 * Δ * m ^ 2 - 6 * m - 1) := by
    rw [hsqrt_sq]
    ring
  rw [hdiff, hquad_iff]
  constructor
  · intro hq
    have hsq : (12 * Δ * m - 3) ^ 2 = (3 * Real.sqrt (1 + 4 * Δ / 3)) ^ 2 := by
      rw [hq, mul_zero, sub_eq_zero] at hcomp_sq
      exact hcomp_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · rw [approxNakagamiM_def]
      have hlin : 12 * Δ * m = 3 * (1 + Real.sqrt (1 + 4 * Δ / 3)) := by linarith
      have hdiv : (12 * Δ * m) / (12 * Δ) = (3 * (1 + Real.sqrt (1 + 4 * Δ / 3))) / (12 * Δ) :=
        congrArg (· / (12 * Δ)) hlin
      have hlhs : (12 * Δ * m) / (12 * Δ) = m := by field_simp [hΔ0]
      have hrhs : (3 * (1 + Real.sqrt (1 + 4 * Δ / 3))) / (12 * Δ) =
          (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ) := by field_simp [hΔ0]; ring
      linarith
    · exfalso
      have hgt1 : 1 < Real.sqrt (1 + 4 * Δ / 3) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt (1 + 4 * Δ / 3) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hprod : 0 < 12 * Δ * m := by positivity
      linarith
  · intro hm_eq
    rw [hm_eq, approxNakagamiM_def] at hcomp_sq ⊢
    have hlin : 12 * Δ * ((1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ)) - 3 =
        3 * Real.sqrt (1 + 4 * Δ / 3) := by
      field_simp [hΔ0]
      ring
    rw [hlin, sub_self] at hcomp_sq
    exact (mul_eq_zero.mp hcomp_sq.symm).resolve_left (by positivity)

/-! ### Proposition 1: Approximate Gamma SNR PDF and CDF -/

/-- Gamma probability density function for the received SNR `γ = avgSNR * |H| ^ 2` with shape
`k`, scale `θ = Ω / m`, and average SNR `avgSNR` (with the repaired exponent `k` on
`avgSNR`). -/
def snrGammaPDF (k θ avgSNR γ : ℝ) : ℝ :=
  if 0 < γ then
    γ ^ (k - 1) / (Real.Gamma k * (avgSNR * θ) ^ k) * Real.exp (-γ / (avgSNR * θ))
  else 0

/-- Definitional unfolding of `snrGammaPDF`. -/
theorem snrGammaPDF_def (k θ avgSNR γ : ℝ) :
    snrGammaPDF k θ avgSNR γ =
      if 0 < γ then
        γ ^ (k - 1) / (Real.Gamma k * (avgSNR * θ) ^ k) * Real.exp (-γ / (avgSNR * θ))
      else 0 :=
  rfl

/-- Evaluation of `snrGammaPDF` on the positive half-line `0 < γ`. -/
@[simp]
theorem snrGammaPDF_of_pos (k θ avgSNR : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    snrGammaPDF k θ avgSNR γ =
      γ ^ (k - 1) / (Real.Gamma k * (avgSNR * θ) ^ k) * Real.exp (-γ / (avgSNR * θ)) :=
  ite_eq_left hγ

/-- Evaluation of `snrGammaPDF` on the nonpositive half-line `γ ≤ 0`. -/
@[simp]
theorem snrGammaPDF_of_nonpos (k θ avgSNR : ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    snrGammaPDF k θ avgSNR γ = 0 :=
  ite_eq_right (not_lt.mpr hγ)

/-- Gamma cumulative distribution function for the received SNR `γ = avgSNR * |H| ^ 2` with
shape `k`, scale `θ = Ω / m`, and average SNR `avgSNR`, expressed via the regularized lower
incomplete gamma function. -/
def snrGammaCDF (k θ avgSNR γ : ℝ) : ℝ :=
  TauCeti.regularizedGamma k (γ / (avgSNR * θ))

/-- Definitional unfolding of `snrGammaCDF`. -/
theorem snrGammaCDF_def (k θ avgSNR γ : ℝ) :
    snrGammaCDF k θ avgSNR γ = TauCeti.regularizedGamma k (γ / (avgSNR * θ)) :=
  rfl

/-- Outside the positive shape domain `k ≤ 0`, `snrGammaCDF` vanishes. -/
@[simp]
theorem snrGammaCDF_of_nonpos_shape {k : ℝ} (hk : k ≤ 0) (θ avgSNR γ : ℝ) :
    snrGammaCDF k θ avgSNR γ = 0 := by
  rw [snrGammaCDF_def, TauCeti.regularizedGamma_eq_zero_of_nonpos_left hk]

/-- For positive scale `0 < avgSNR * θ`, `snrGammaCDF` vanishes on `γ ≤ 0`. -/
@[simp]
theorem snrGammaCDF_of_nonpos_arg (k : ℝ) {θ avgSNR γ : ℝ} (hscale : 0 < avgSNR * θ)
    (hγ : γ ≤ 0) : snrGammaCDF k θ avgSNR γ = 0 := by
  rw [snrGammaCDF_def, TauCeti.regularizedGamma_eq_zero_of_nonpos_right k
    (div_nonpos_of_nonpos_of_nonneg hγ hscale.le)]

/-- For all `0 < m`, `0 < Ω`, `0 < avgSNR`, and every nonzero `γ : ℝ`, `snrGammaPDF m (Ω / m)
avgSNR γ` coincides with Mathlib's `ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω)) γ`. -/
theorem snrGammaPDF_eq_gammaPDFReal_of_ne_zero {m Ω avgSNR γ : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hSNR : 0 < avgSNR) (hγ : γ ≠ 0) :
    snrGammaPDF m (Ω / m) avgSNR γ = ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω)) γ := by
  rcases lt_or_gt_of_ne hγ with hneg | hpos
  · rw [snrGammaPDF_of_nonpos _ _ _ hneg.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · rw [snrGammaPDF_of_pos _ _ _ hpos, ProbabilityTheory.gammaPDFReal, ite_eq_left hpos.le]
    have hscale : avgSNR * (Ω / m) = (avgSNR * Ω) / m := by ring
    have hpow1 : (avgSNR * (Ω / m)) ^ m = (avgSNR * Ω) ^ m / m ^ m := by
      rw [hscale, Real.div_rpow (by positivity) hm.le m]
    have hpow2 : (m / (avgSNR * Ω)) ^ m = m ^ m / (avgSNR * Ω) ^ m :=
      Real.div_rpow hm.le (by positivity) m
    have hΓ : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hm_pow : m ^ m ≠ 0 := (Real.rpow_pos_of_pos hm m).ne'
    have hden_pow : (avgSNR * Ω) ^ m ≠ 0 := (Real.rpow_pos_of_pos (by positivity) m).ne'
    have hexp : -γ / (avgSNR * (Ω / m)) = -(m / (avgSNR * Ω) * γ) := by
      field_simp [hm.ne', hΩ.ne', hSNR.ne']
    rw [hpow1, hpow2, hexp]
    congr 1
    field_simp [hΓ, hm_pow, hden_pow]

/-- When `m ≠ 1`, `snrGammaPDF m (Ω / m) avgSNR γ` equals
`ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω)) γ` for every `γ : ℝ` including `γ = 0`. -/
theorem snrGammaPDF_eq_gammaPDFReal {m Ω avgSNR : ℝ}
    (hm : 0 < m) (hm1 : m ≠ 1) (hΩ : 0 < Ω) (hSNR : 0 < avgSNR) (γ : ℝ) :
    snrGammaPDF m (Ω / m) avgSNR γ = ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω)) γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [snrGammaPDF_of_nonpos _ _ _ le_rfl, ProbabilityTheory.gammaPDFReal, ite_eq_left le_rfl,
      Real.zero_rpow (sub_ne_zero.mpr hm1), mul_zero, zero_mul]
  · exact snrGammaPDF_eq_gammaPDFReal_of_ne_zero hm hΩ hSNR hγ

/-- For all `0 < m`, `0 < Ω`, and `0 < avgSNR`, `snrGammaPDF m (Ω / m) avgSNR` agrees almost
everywhere with respect to Lebesgue measure with
`ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω))`. -/
theorem snrGammaPDF_ae_eq_gammaPDFReal {m Ω avgSNR : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hSNR : 0 < avgSNR) :
    snrGammaPDF m (Ω / m) avgSNR =ᵐ[volume]
      ProbabilityTheory.gammaPDFReal m (m / (avgSNR * Ω)) := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with γ hγ
  exact snrGammaPDF_eq_gammaPDFReal_of_ne_zero hm hΩ hSNR hγ

/-- For all `0 < m`, `0 < Ω`, `0 < avgSNR`, and every `γ : ℝ`, `snrGammaCDF m (Ω / m) avgSNR γ`
equals the cumulative distribution function of `ProbabilityTheory.gammaMeasure m
(m / (avgSNR * Ω))` at `γ`. -/
theorem snrGammaCDF_eq_cdf_gammaMeasure {m Ω avgSNR : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hSNR : 0 < avgSNR) (γ : ℝ) :
    snrGammaCDF m (Ω / m) avgSNR γ =
      ProbabilityTheory.cdf (gammaMeasure m (m / (avgSNR * Ω))) γ := by
  rw [snrGammaCDF_def, TauCeti.Probability.cdf_gammaMeasure_eq hm (by positivity) γ]
  congr 1
  field_simp [hm.ne', hΩ.ne', hSNR.ne']

/-- **Approximate Gamma SNR Law**: if `H` has a Nakagami-`m` law with parameters
`0 < m` and `0 < Ω`, and `0 < avgSNR`, then the received SNR `γ_rv = fun ω ↦ avgSNR * (H ω) ^ 2`
has cumulative distribution function `snrGammaCDF m (Ω / m) avgSNR` and Lebesgue density
`snrGammaPDF m (Ω / m) avgSNR`. -/
theorem hasPDF_and_cdf_snr_of_nakagami {α : Type*} [MeasurableSpace α] {P : Measure α}
    {H : α → ℝ} {m Ω avgSNR : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hSNR : 0 < avgSNR)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    let γ_rv : α → ℝ := fun ω ↦ avgSNR * (H ω) ^ 2
    (∀ γ : ℝ, ProbabilityTheory.cdf (Measure.map γ_rv P) γ = snrGammaCDF m (Ω / m) avgSNR γ) ∧
      Measure.map γ_rv P =
        volume.withDensity (fun γ ↦ ENNReal.ofReal (snrGammaPDF m (Ω / m) avgSNR γ)) := by
  intro γ_rv
  have hlaw : HasLaw γ_rv (gammaMeasure m (m / (avgSNR * Ω))) P :=
    hasLaw_snr_gammaMeasure ⟨m, Ω, hm, hΩ⟩ hH hSNR
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rw [hlaw.map_eq, snrGammaCDF_eq_cdf_gammaMeasure hm hΩ hSNR γ]
  · rw [hlaw.map_eq, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    exact withDensity_congr_ae ((snrGammaPDF_ae_eq_gammaPDFReal hm hΩ hSNR).mono fun γ hγ ↦ by
      simp only [hγ])

/-! ### Benchmark Instantiation on Concrete Non-Degenerate Channel Data -/

/-- Concrete Nakagami-`m` parameters `(m, Ω) = (2, 1.5)` in the intended positive domain. -/
def exampleNakagamiParams : NakagamiParams where
  m := 2
  Ω := 1.5
  m_pos := by norm_num
  omega_pos := by norm_num

/-- Concrete non-constant positive channel sample `![0.8, 1.1, 1.3, 0.9]`. -/
def exampleChannelSample : ChannelSample 3 where
  vals := ![0.8, 1.1, 1.3, 0.9]
  vals_pos := by
    intro j
    fin_cases j <;> norm_num

/-- The concrete channel sample `exampleChannelSample` has strictly positive AM--GM
discrepancy `0 < exampleChannelSample.amgmDelta`. -/
theorem exampleChannelSample_amgmDelta_pos : 0 < exampleChannelSample.amgmDelta := by
  rw [exampleChannelSample.amgmDelta_pos_iff]
  refine ⟨0, 2, ?_⟩
  simp [exampleChannelSample]
  norm_num

/-- The closed-form approximate Nakagami-`m` estimator on `exampleChannelSample` is strictly
positive. -/
theorem example_approxNakagamiM_pos : 0 < approxNakagamiM exampleChannelSample.amgmDelta :=
  approxNakagamiM_pos exampleChannelSample_amgmDelta_pos

/-- The exact Nakagami-`m` MLE exists and is unique on `exampleChannelSample`. -/
theorem example_existsUnique_exactNakagamiMLE :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      Real.log p.1 - Real.digamma p.1 = exampleChannelSample.amgmDelta ∧
      p.2 = exampleChannelSample.sampleOmega ∧
      ∀ m Ω : ℝ, 0 < m → 0 < Ω →
        nakagamiLogLik exampleChannelSample m Ω ≤ nakagamiLogLik exampleChannelSample p.1 p.2 :=
  existsUnique_exactNakagamiMLE exampleChannelSample exampleChannelSample_amgmDelta_pos

end Papers.arxiv_2511_18675
