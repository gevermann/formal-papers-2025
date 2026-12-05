module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: KiHyun Yun, "An explicit formulation of the
   learned noise predictor $ε_θ({\bf x}_t, t)$ via the forward-process noise $ε_{t}$ in
   denoising diffusion probabilistic models (DDPMs)", arXiv:2507.04203 (v1),
   https://arxiv.org/abs/2507.04203. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2507_04203.ForwardProcess

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Density

/-!
# Data Distribution, Marginal Density, Posterior Kernel, and Posterior Noise Expectation

This module formalizes the data measure $q({\bf x}_0)$, joint density $q({\bf x}_t, {\bf x}_0)$,
marginal density $q({\bf x}_t)$, posterior density $q({\bf x}_0 \mid {\bf x}_t)$, Markov posterior
kernel `posteriorKernel` (and its equivalence to `ProbabilityTheory.posterior`), and the posterior
expectation of the forward-process noise
$\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,
d{\bf x}_0$ from `arXiv:2507.04203v1`.

## Main declarations

- `Papers.«arxiv-2507.04203».dataMeasure`,
  `Papers.«arxiv-2507.04203».isProbabilityMeasure_dataMeasure`:
  data distribution $q({\bf x}_0)\,d{\bf x}_0$ on `EuclideanSpace ℝ ι`.
- `Papers.«arxiv-2507.04203».jointPDF`, `Papers.«arxiv-2507.04203».marginalPDF`,
  `Papers.«arxiv-2507.04203».posteriorPDF`: joint density $q({\bf x}_t, {\bf x}_0)$, marginal
  density $q({\bf x}_t)$, and posterior density $q({\bf x}_0 \mid {\bf x}_t)$.
- `Papers.«arxiv-2507.04203».continuous_marginalPDF`, `Papers.«arxiv-2507.04203».marginalPDF_pos`,
  `Papers.«arxiv-2507.04203».integral_marginalPDF`: continuity, strict positivity, and total
  mass of $q({\bf x}_t)$.
- `Papers.«arxiv-2507.04203».marginalMeasure`, `Papers.«arxiv-2507.04203».posteriorKernel`,
  `Papers.«arxiv-2507.04203».posteriorKernel_ae_eq_posterior`: kernel composition law
  $q_t = q(\cdot \mid {\bf x}_0) \circ_m q_0$ and equivalence of `posteriorKernel` with
  `ProbabilityTheory.posterior (forwardTransitionKernel αBar) (dataMeasure q₀)`.
- `Papers.«arxiv-2507.04203».posteriorNoiseExpectation`,
  `Papers.«arxiv-2507.04203».continuous_posteriorNoiseExpectation`: conditional expectation
  $\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,
  d{\bf x}_0$ and its everywhere continuity in ${\bf x}_t$.

## Source correspondence

- `noise_predictor_2.tex` (`arXiv:2507.04203v1`):
  - Lines 213–215: `dataMeasure`, `isProbabilityMeasure_dataMeasure`.
  - Lines 230–232, 261–266, 298–304: `jointPDF`, `marginalPDF`, `posteriorPDF`,
    `marginalMeasure`, `posteriorKernel`, `posteriorKernel_ae_eq_posterior`.
  - Theorem 1.1 (`\label{main}`, line 230) RHS: `posteriorNoiseExpectation`,
    `continuous_posteriorNoiseExpectation`, `posteriorNoiseExpectation_ae_eq_integral_posterior`.
-/

public section

namespace Papers.arxiv_2507_04203

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Data Measure `dataMeasure` -/

section DataMeasure

variable {ι : Type*} [Fintype ι]

/-- Data distribution on `EuclideanSpace ℝ ι` with Lebesgue density $q_0$. -/
def dataMeasure (q₀ : EuclideanSpace ℝ ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun x₀ ↦ ENNReal.ofReal (q₀ x₀))

lemma dataMeasure_def (q₀ : EuclideanSpace ℝ ι → ℝ) :
    dataMeasure q₀ = volume.withDensity (fun x₀ ↦ ENNReal.ofReal (q₀ x₀)) := by rfl

/-- Total mass of `dataMeasure q₀` equals $\mathrm{ENNReal.ofReal}(\int q_0)$. -/
theorem dataMeasure_univ {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    dataMeasure q₀ Set.univ = ENNReal.ofReal (∫ x₀, q₀ x₀) := by
  rw [dataMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hq₀_int (ae_of_all _ hq₀_nn)]

/-- Finiteness of `dataMeasure q₀` for any nonnegative integrable density $q_0$. -/
theorem isFiniteMeasure_dataMeasure {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    IsFiniteMeasure (dataMeasure q₀) :=
  ⟨by rw [dataMeasure_univ hq₀_int hq₀_nn]; exact ENNReal.ofReal_lt_top⟩

/-- `dataMeasure q₀` is a probability measure whenever $q_0 \ge 0$ integrates to $1$. -/
theorem isProbabilityMeasure_dataMeasure {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (hq₀_one : ∫ x₀, q₀ x₀ = 1) :
    IsProbabilityMeasure (dataMeasure q₀) :=
  ⟨by rw [dataMeasure_univ hq₀_int hq₀_nn, hq₀_one, ENNReal.ofReal_one]⟩

/-- Lebesgue integral against `dataMeasure q₀`. -/
theorem lintegral_dataMeasure_eq {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    {g : EuclideanSpace ℝ ι → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ x₀, g x₀ ∂(dataMeasure q₀) = ∫⁻ x₀, ENNReal.ofReal (q₀ x₀) * g x₀ := by
  have hρ : AEMeasurable (fun x₀ ↦ ENNReal.ofReal (q₀ x₀)) volume :=
    hq₀_int.aemeasurable.ennreal_ofReal
  rw [dataMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hρ hg]
  simp [Pi.mul_apply]

/-- Bochner integral against `dataMeasure q₀`. -/
theorem integral_dataMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (g : EuclideanSpace ℝ ι → E) :
    ∫ x₀, g x₀ ∂(dataMeasure q₀) = ∫ x₀, q₀ x₀ • g x₀ := by
  rw [dataMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal hq₀_int.aemeasurable
    (ae_of_all _ hq₀_nn) g

/-- Bochner integrability equivalence against `dataMeasure q₀`. -/
theorem integrable_dataMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (g : EuclideanSpace ℝ ι → E) :
    Integrable g (dataMeasure q₀) ↔ Integrable (fun x₀ ↦ q₀ x₀ • g x₀) volume := by
  rw [dataMeasure_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff hq₀_int.aemeasurable
    (ae_of_all _ hq₀_nn)

end DataMeasure

section DataAndDensities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 2. Joint and Marginal Densities $q({\bf x}_t, {\bf x}_0)$ and $q({\bf x}_t)$ -/

/-- Joint density $q({\bf x}_t, {\bf x}_0) = q({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0)$ of
$({\bf x}_t, {\bf x}_0)$. -/
def jointPDF (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) : ℝ :=
  forwardTransitionPDF αBar xₜ x₀ * q₀ x₀

lemma jointPDF_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    jointPDF αBar q₀ xₜ x₀ = forwardTransitionPDF αBar xₜ x₀ * q₀ x₀ := by rfl

/-- Nonnegativity of $q({\bf x}_t, {\bf x}_0)$ for nonnegative $q_0$. -/
theorem jointPDF_nonneg (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    0 ≤ jointPDF αBar q₀ xₜ x₀ :=
  mul_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀) (hq₀_nn x₀)

/-- Continuity of ${\bf x}_t \mapsto q({\bf x}_t, {\bf x}_0)$ for $\bar\alpha_t \in (0, 1)$. -/
theorem continuous_jointPDF_left {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (q₀ : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Continuous (fun xₜ ↦ jointPDF αBar q₀ xₜ x₀) := by
  have hfun : (fun xₜ ↦ jointPDF αBar q₀ xₜ x₀) =
      fun xₜ ↦ forwardTransitionPDF αBar xₜ x₀ * q₀ x₀ :=
    funext fun xₜ ↦ jointPDF_def αBar q₀ xₜ x₀
  rw [hfun]
  exact (continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).mul_const _

/-- Joint measurability of $({\bf x}_t, {\bf x}_0) \mapsto q({\bf x}_t, {\bf x}_0)$ when $q_0$ is
measurable and $\bar\alpha_t \in (0, 1)$. -/
theorem measurable_jointPDF_uncurry {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_meas : Measurable q₀) :
    Measurable (Function.uncurry (jointPDF αBar q₀)) := by
  have hfun : Function.uncurry (jointPDF αBar q₀) =
      fun p ↦ forwardTransitionPDF αBar p.1 p.2 * q₀ p.2 := by
    funext p
    exact jointPDF_def αBar q₀ p.1 p.2
  rw [hfun]
  exact (measurable_forwardTransitionPDF_uncurry hα₀ hα₁).mul (hq₀_meas.comp measurable_snd)

/-- Product `AEStronglyMeasurable` property of `jointPDF` for integrable $q_0$ and
$\bar\alpha_t \in (0, 1)$. -/
theorem aestronglyMeasurable_jointPDF_uncurry {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) :
    AEStronglyMeasurable (Function.uncurry (jointPDF αBar q₀)) (volume.prod volume) := by
  have hfun : Function.uncurry (jointPDF αBar q₀) =
      fun p ↦ forwardTransitionPDF αBar p.1 p.2 * q₀ p.2 := by
    funext p
    exact jointPDF_def αBar q₀ p.1 p.2
  rw [hfun]
  exact (measurable_forwardTransitionPDF_uncurry hα₀ hα₁).aestronglyMeasurable.mul
    hq₀_int.aestronglyMeasurable.comp_snd

/-- Integrability of ${\bf x}_0 \mapsto q({\bf x}_t, {\bf x}_0)$ at fixed ${\bf x}_t$. -/
theorem integrable_jointPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀) volume := by
  have hmeas : AEStronglyMeasurable (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀) volume := by
    have hfun : (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀) =
        fun x₀ ↦ forwardTransitionPDF αBar xₜ x₀ * q₀ x₀ :=
      funext (jointPDF_def αBar q₀ xₜ)
    rw [hfun]
    exact (continuous_forwardTransitionPDF_right hα₀ hα₁ xₜ).aestronglyMeasurable.mul
      hq₀_int.aestronglyMeasurable
  refine (hq₀_int.norm.const_mul (forwardNormalizingConst ι αBar)).mono' hmeas
    (ae_of_all _ fun x₀ ↦ ?_)
  rw [jointPDF_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (forwardTransitionPDF_le_normalizingConst hα₀ hα₁ xₜ x₀)
    (abs_nonneg _)

/-- Joint product integrability of $({\bf x}_t, {\bf x}_0) \mapsto q({\bf x}_t, {\bf x}_0)$ on
`volume.prod volume` for $\bar\alpha_t \in (0, 1)$. -/
theorem integrable_jointPDF_prod {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    Integrable (Function.uncurry (jointPDF αBar q₀)) (volume.prod volume) := by
  rw [integrable_prod_iff' (aestronglyMeasurable_jointPDF_uncurry hα₀ hα₁ hq₀_int)]
  refine ⟨ae_of_all _ fun x₀ ↦ ?_, ?_⟩
  · simp only [Function.uncurry_apply_pair, jointPDF_def]
    exact (integrable_forwardTransitionPDF_left hα₀ hα₁ x₀).mul_const _
  · have hnorm : (fun y ↦ ∫ x, ‖Function.uncurry (jointPDF αBar q₀) (x, y)‖) = q₀ := by
      funext x₀
      have heq : (fun xₜ ↦ ‖Function.uncurry (jointPDF αBar q₀) (xₜ, x₀)‖) =
          fun xₜ ↦ forwardTransitionPDF αBar xₜ x₀ * q₀ x₀ := by
        funext xₜ
        simp only [Function.uncurry_apply_pair, jointPDF_def]
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀) (hq₀_nn x₀))]
      rw [heq, integral_mul_const, integral_forwardTransitionPDF hα₀ hα₁ x₀, one_mul]
    rw [hnorm]
    exact hq₀_int

/-- Bochner integrability of ${\bf x}_0 \mapsto q({\bf x}_t, {\bf x}_0)\,\epsilon_t({\bf x}_t \mid
{\bf x}_0)$ at fixed ${\bf x}_t$. -/
theorem integrable_jointPDF_smul_forwardNoise {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) volume := by
    have hfun : (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) =
        fun x₀ ↦ (forwardTransitionPDF αBar xₜ x₀ * q₀ x₀) • forwardNoise αBar xₜ x₀ :=
      funext fun x₀ ↦ by rw [jointPDF_def]
    rw [hfun]
    exact ((continuous_forwardTransitionPDF_right hα₀ hα₁ xₜ).aestronglyMeasurable.mul
      hq₀_int.aestronglyMeasurable).smul
        (continuous_forwardNoise_right αBar xₜ).aestronglyMeasurable
  refine (hq₀_int.norm.const_mul (forwardNormalizingConst ι αBar)).mono' hmeas
    (ae_of_all _ fun x₀ ↦ ?_)
  rw [jointPDF_def, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀), Real.norm_eq_abs]
  calc forwardTransitionPDF αBar xₜ x₀ * |q₀ x₀| * ‖forwardNoise αBar xₜ x₀‖
      = (‖forwardNoise αBar xₜ x₀‖ * forwardTransitionPDF αBar xₜ x₀) * |q₀ x₀| := by ring
    _ ≤ forwardNormalizingConst ι αBar * |q₀ x₀| :=
      mul_le_mul_of_nonneg_right (norm_forwardNoise_mul_forwardTransitionPDF_le hα₀ hα₁ xₜ x₀)
        (abs_nonneg _)

/-- Bochner integrability of ${\bf x}_0 \mapsto \|\epsilon_t({\bf x}_t \mid {\bf x}_0) - v\|^2
q({\bf x}_t, {\bf x}_0)$ at fixed ${\bf x}_t$ and $v$. -/
theorem integrable_norm_sub_sq_mul_jointPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (xₜ v : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x₀ ↦ ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) volume := by
    have hnoise : AEStronglyMeasurable (fun x₀ ↦ ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2) volume :=
      ((((continuous_forwardNoise_right αBar xₜ).sub
        continuous_const).norm).pow 2).aestronglyMeasurable
    exact hnoise.mul (integrable_jointPDF hα₀ hα₁ hq₀_int xₜ).aestronglyMeasurable
  let C : ℝ :=
    (4 * forwardNormalizingConst ι αBar + 2 * ‖v‖ ^ 2 * forwardNormalizingConst ι αBar)
  refine (hq₀_int.norm.const_mul C).mono' hmeas (ae_of_all _ fun x₀ ↦ ?_)
  have htri : ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 ≤
      2 * ‖forwardNoise αBar xₜ x₀‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 : ‖forwardNoise αBar xₜ x₀ - v‖ ≤ ‖forwardNoise αBar xₜ x₀‖ + ‖v‖ :=
      norm_sub_le _ _
    nlinarith [sq_nonneg (‖forwardNoise αBar xₜ x₀‖ - ‖v‖),
      norm_nonneg (forwardNoise αBar xₜ x₀ - v)]
  have hpdf_nn : 0 ≤ forwardTransitionPDF αBar xₜ x₀ := forwardTransitionPDF_nonneg αBar xₜ x₀
  rw [jointPDF_def, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpdf_nn, Real.norm_eq_abs]
  calc ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 * (forwardTransitionPDF αBar xₜ x₀ * |q₀ x₀|)
      ≤ (2 * ‖forwardNoise αBar xₜ x₀‖ ^ 2 + 2 * ‖v‖ ^ 2) *
          (forwardTransitionPDF αBar xₜ x₀ * |q₀ x₀|) := by
        gcongr
    _ = (2 * (‖forwardNoise αBar xₜ x₀‖ ^ 2 * forwardTransitionPDF αBar xₜ x₀) +
          2 * ‖v‖ ^ 2 * forwardTransitionPDF αBar xₜ x₀) * |q₀ x₀| := by ring
    _ ≤ (2 * (2 * forwardNormalizingConst ι αBar) +
          2 * ‖v‖ ^ 2 * forwardNormalizingConst ι αBar) * |q₀ x₀| := by
        have h1 := norm_forwardNoise_sq_mul_forwardTransitionPDF_le hα₀ hα₁ xₜ x₀
        have h2 := forwardTransitionPDF_le_normalizingConst hα₀ hα₁ xₜ x₀
        have hv2 : 0 ≤ 2 * ‖v‖ ^ 2 := by positivity
        have hsum : 2 * (‖forwardNoise αBar xₜ x₀‖ ^ 2 * forwardTransitionPDF αBar xₜ x₀) +
            2 * ‖v‖ ^ 2 * forwardTransitionPDF αBar xₜ x₀ ≤
            2 * (2 * forwardNormalizingConst ι αBar) +
            2 * ‖v‖ ^ 2 * forwardNormalizingConst ι αBar := by
          linarith [mul_le_mul_of_nonneg_left h1 zero_le_two,
            mul_le_mul_of_nonneg_left h2 hv2]
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ = C * |q₀ x₀| := by ring

/-- Marginal density $q({\bf x}_t) = \int_{\Omega({\bf x}_0)} q({\bf x}_t, {\bf x}_0)\,d{\bf x}_0$
of ${\bf x}_t$. -/
def marginalPDF (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, jointPDF αBar q₀ xₜ x₀

lemma marginalPDF_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ : EuclideanSpace ℝ ι) :
    marginalPDF αBar q₀ xₜ = ∫ x₀, jointPDF αBar q₀ xₜ x₀ := by rfl

/-- Nonnegativity of $q({\bf x}_t)$ for nonnegative $q_0$. -/
theorem marginalPDF_nonneg (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    0 ≤ marginalPDF αBar q₀ xₜ :=
  integral_nonneg fun x₀ ↦ jointPDF_nonneg αBar hq₀_nn xₜ x₀

/-- Continuity of the marginal density ${\bf x}_t \mapsto q({\bf x}_t)$ for
$\bar\alpha_t \in (0, 1)$ and integrable $q_0$. -/
theorem continuous_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) :
    Continuous (marginalPDF αBar q₀) := by
  refine continuous_of_dominated (F := jointPDF αBar q₀)
    (bound := fun x₀ ↦ forwardNormalizingConst ι αBar * ‖q₀ x₀‖) ?_ ?_ ?_ ?_
  · exact fun xₜ ↦ (integrable_jointPDF hα₀ hα₁ hq₀_int xₜ).aestronglyMeasurable
  · refine fun xₜ ↦ ae_of_all _ fun x₀ ↦ ?_
    rw [jointPDF_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (forwardTransitionPDF_le_normalizingConst hα₀ hα₁ xₜ x₀)
      (abs_nonneg _)
  · exact hq₀_int.norm.const_mul (forwardNormalizingConst ι αBar)
  · exact ae_of_all _ fun x₀ ↦ continuous_jointPDF_left hα₀ hα₁ q₀ x₀

/-- Strict positivity $q({\bf x}_t) > 0$ everywhere for $\bar\alpha_t \in (0, 1)$ and nonnegative
integrable $q_0$ with $\int q_0 > 0$. -/
theorem marginalPDF_pos {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    0 < marginalPDF αBar q₀ xₜ := by
  have hq₀_supp : 0 < volume (Function.support q₀) :=
    (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hq₀_nn) hq₀_int).mp hq₀_pos
  have hsupp_eq : Function.support (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀) = Function.support q₀ := by
    ext x₀
    simp only [Function.mem_support, jointPDF_def, ne_eq, mul_eq_zero,
      (forwardTransitionPDF_pos hα₀ hα₁ xₜ x₀).ne', false_or]
  rw [marginalPDF_def,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x₀ ↦ jointPDF_nonneg αBar hq₀_nn xₜ x₀)
      (integrable_jointPDF hα₀ hα₁ hq₀_int xₜ),
    hsupp_eq]
  exact hq₀_supp

/-- Integrability of the marginal density $q({\bf x}_t)$. -/
theorem integrable_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    Integrable (marginalPDF αBar q₀) volume := by
  have hfun : marginalPDF αBar q₀ = fun xₜ ↦ ∫ x₀, (Function.uncurry (jointPDF αBar q₀)) (xₜ, x₀) :=
    funext (marginalPDF_def αBar q₀)
  rw [hfun]
  exact (integrable_jointPDF_prod hα₀ hα₁ hq₀_int hq₀_nn).integral_prod_left

/-- Total mass of the marginal density equals the total mass of $q_0$:
$\int q({\bf x}_t)\,d{\bf x}_t = \int q({\bf x}_0)\,d{\bf x}_0$. -/
theorem integral_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    ∫ xₜ, marginalPDF αBar q₀ xₜ = ∫ x₀, q₀ x₀ := by
  have heq : (fun xₜ ↦ marginalPDF αBar q₀ xₜ) = fun xₜ ↦ ∫ x₀, jointPDF αBar q₀ xₜ x₀ :=
    funext (marginalPDF_def αBar q₀)
  rw [heq, integral_integral_swap (integrable_jointPDF_prod hα₀ hα₁ hq₀_int hq₀_nn)]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  simp_rw [jointPDF_def]
  rw [integral_mul_const, integral_forwardTransitionPDF hα₀ hα₁ x₀, one_mul]

/-! ### 3. Posterior Density, Marginal Measure, and `ProbabilityTheory.posterior` -/

/-- Posterior density $q({\bf x}_0 \mid {\bf x}_t) = q({\bf x}_t, {\bf x}_0) / q({\bf x}_t)$. -/
def posteriorPDF (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (x₀ xₜ : EuclideanSpace ℝ ι) : ℝ :=
  jointPDF αBar q₀ xₜ x₀ / marginalPDF αBar q₀ xₜ

lemma posteriorPDF_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) (x₀ xₜ : EuclideanSpace ℝ ι) :
    posteriorPDF αBar q₀ x₀ xₜ = jointPDF αBar q₀ xₜ x₀ / marginalPDF αBar q₀ xₜ := by rfl

/-- Nonnegativity of $q({\bf x}_0 \mid {\bf x}_t)$ for nonnegative $q_0$. -/
theorem posteriorPDF_nonneg (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    (x₀ xₜ : EuclideanSpace ℝ ι) :
    0 ≤ posteriorPDF αBar q₀ x₀ xₜ :=
  div_nonneg (jointPDF_nonneg αBar hq₀_nn xₜ x₀) (marginalPDF_nonneg αBar hq₀_nn xₜ)

/-- Bayes denominator cancellation $q({\bf x}_0 \mid {\bf x}_t)\,q({\bf x}_t) =
q({\bf x}_t, {\bf x}_0)$. -/
theorem posteriorPDF_mul_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (x₀ xₜ : EuclideanSpace ℝ ι) :
    posteriorPDF αBar q₀ x₀ xₜ * marginalPDF αBar q₀ xₜ = jointPDF αBar q₀ xₜ x₀ := by
  rw [posteriorPDF_def, div_mul_cancel₀ _ (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne']

/-- Integrability of ${\bf x}_0 \mapsto q({\bf x}_0 \mid {\bf x}_t)$ at fixed ${\bf x}_t$. -/
theorem integrable_posteriorPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ) volume := by
  have hfun : (fun x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ) =
      fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ / marginalPDF αBar q₀ xₜ :=
    funext fun x₀ ↦ posteriorPDF_def αBar q₀ x₀ xₜ
  rw [hfun]
  exact (integrable_jointPDF hα₀ hα₁ hq₀_int xₜ).div_const _

/-- Normalization $\int q({\bf x}_0 \mid {\bf x}_t)\,d{\bf x}_0 = 1$ at every ${\bf x}_t$. -/
theorem integral_posteriorPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    ∫ x₀, posteriorPDF αBar q₀ x₀ xₜ = 1 := by
  have hpos : marginalPDF αBar q₀ xₜ ≠ 0 :=
    (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne'
  have hfun : (fun x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ) =
      fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ / marginalPDF αBar q₀ xₜ :=
    funext fun x₀ ↦ posteriorPDF_def αBar q₀ x₀ xₜ
  rw [hfun, integral_div, ← marginalPDF_def, div_self hpos]

/-- Marginal law of ${\bf x}_t$ obtained by composing `forwardTransitionKernel αBar` with
`dataMeasure q₀`. -/
def marginalMeasure (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (forwardTransitionKernel αBar) ∘ₘ (dataMeasure q₀)

lemma marginalMeasure_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ) :
    marginalMeasure αBar q₀ = (forwardTransitionKernel αBar) ∘ₘ (dataMeasure q₀) := by rfl

/-- `marginalMeasure αBar q₀` has Lebesgue density `marginalPDF αBar q₀`. -/
theorem marginalMeasure_eq_withDensity {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    marginalMeasure αBar q₀ =
      volume.withDensity (fun xₜ ↦ ENNReal.ofReal (marginalPDF αBar q₀ xₜ)) := by
  ext s hs
  rw [marginalMeasure_def,
    Measure.bind_apply hs (forwardTransitionKernel (ι := ι) αBar).measurable.aemeasurable,
    withDensity_apply _ hs, lintegral_dataMeasure_eq hq₀_int]
  swap
  · exact (Kernel.measurable_coe (forwardTransitionKernel (ι := ι) αBar) hs).aemeasurable
  have hleft : (∫⁻ x₀, ENNReal.ofReal (q₀ x₀) * forwardTransitionKernel αBar x₀ s) =
      ∫⁻ x₀, ∫⁻ xₜ in s, ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀) := by
    refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only
    rw [forwardTransitionKernel_apply, forwardTransitionLaw_eq_withDensity hα₀ hα₁ x₀,
      withDensity_apply _ hs, ← lintegral_const_mul]
    · refine setLIntegral_congr_fun hs (fun xₜ _ ↦ ?_)
      rw [jointPDF_def, ENNReal.ofReal_mul (forwardTransitionPDF_nonneg αBar xₜ x₀), mul_comm]
    · exact (continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).measurable.ennreal_ofReal
  have hright : (∫⁻ xₜ in s, ENNReal.ofReal (marginalPDF αBar q₀ xₜ)) =
      ∫⁻ xₜ in s, ∫⁻ x₀, ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀) := by
    refine setLIntegral_congr_fun hs (fun xₜ _ ↦ ?_)
    rw [marginalPDF_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_jointPDF hα₀ hα₁ hq₀_int xₜ)
        (ae_of_all _ fun x₀ ↦ jointPDF_nonneg αBar hq₀_nn xₜ x₀)]
  rw [hleft, hright]
  have hae : AEMeasurable
      (Function.uncurry fun x₀ xₜ ↦ ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀))
      (volume.prod (volume.restrict s)) := by
    have hae_swap : AEMeasurable
        (Function.uncurry fun x₀ xₜ ↦ ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀))
        (volume.prod volume) := by
      have hfun : (Function.uncurry fun x₀ xₜ ↦ jointPDF αBar q₀ xₜ x₀) =
          fun p ↦ forwardTransitionPDF αBar p.2 p.1 * q₀ p.1 := by
        funext p
        exact jointPDF_def αBar q₀ p.2 p.1
      have hae_real : AEStronglyMeasurable
          (Function.uncurry fun x₀ xₜ ↦ jointPDF αBar q₀ xₜ x₀) (volume.prod volume) := by
        rw [hfun]
        exact ((measurable_forwardTransitionPDF_uncurry hα₀ hα₁).comp
          measurable_swap).aestronglyMeasurable.mul hq₀_int.aestronglyMeasurable.comp_fst
      exact hae_real.aemeasurable.ennreal_ofReal
    exact hae_swap.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact lintegral_lintegral_swap hae

/-- `marginalMeasure αBar q₀` is a probability measure whenever $q_0 \ge 0$ integrates to $1$. -/
theorem isProbabilityMeasure_marginalMeasure (αBar : ℝ)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_one : ∫ x₀, q₀ x₀ = 1) :
    IsProbabilityMeasure (marginalMeasure αBar q₀) := by
  have : IsProbabilityMeasure (dataMeasure q₀) :=
    isProbabilityMeasure_dataMeasure hq₀_int hq₀_nn hq₀_one
  rw [marginalMeasure_def]
  exact inferInstance

/-- Lebesgue measure is absolutely continuous with respect to `marginalMeasure αBar q₀`. -/
theorem volume_absolutelyContinuous_marginalMeasure {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    volume ≪ marginalMeasure αBar q₀ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs_zero ↦ ?_
  rw [marginalMeasure_eq_withDensity hα₀ hα₁ hq₀_int hq₀_nn,
    withDensity_apply_eq_zero
      (continuous_marginalPDF hα₀ hα₁ hq₀_int).measurable.ennreal_ofReal] at hs_zero
  have huniv : {xₜ : EuclideanSpace ℝ ι | ENNReal.ofReal (marginalPDF αBar q₀ xₜ) ≠ 0} =
      Set.univ := by
    ext xₜ
    simp only [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_univ, iff_true]
    exact marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ
  rw [huniv, Set.univ_inter] at hs_zero
  exact hs_zero

/-- Explicit Markov kernel ${\bf x}_t \mapsto q(\cdot \mid {\bf x}_t)$ with Lebesgue density
`posteriorPDF αBar q₀`. -/
def posteriorKernel {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_meas : Measurable q₀) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun xₜ := volume.withDensity (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun xₜ ↦
        (volume.withDensity (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ))) s) =
        fun xₜ ↦ ∫⁻ x₀ in s, ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ) := by
      funext xₜ
      exact withDensity_apply _ hs
    rw [hfun]
    have hm : Measurable (Function.uncurry fun xₜ x₀ ↦
        ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) := by
      have hdiv : (Function.uncurry fun xₜ x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ) =
          fun p ↦ jointPDF αBar q₀ p.1 p.2 / marginalPDF αBar q₀ p.1 := by
        funext p
        exact posteriorPDF_def αBar q₀ p.2 p.1
      have hm_real : Measurable (Function.uncurry fun xₜ x₀ ↦
          posteriorPDF αBar q₀ x₀ xₜ) := by
        rw [hdiv]
        exact (measurable_jointPDF_uncurry hα₀ hα₁ hq₀_meas).div
          ((continuous_marginalPDF hα₀ hα₁ hq₀_int).measurable.comp measurable_fst)
      exact hm_real.ennreal_ofReal
    have hind : ∀ xₜ, (∫⁻ x₀ in s, ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) =
        ∫⁻ x₀, s.indicator (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) x₀ := by
      intro xₜ
      rw [lintegral_indicator hs]
    simp_rw [hind]
    have hm_ind : Measurable (Function.uncurry fun xₜ x₀ ↦
        s.indicator (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) x₀) := by
      let S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := Prod.snd ⁻¹' s
      have hS : MeasurableSet S := measurable_snd hs
      have hEq : (Function.uncurry fun xₜ x₀ ↦
          s.indicator (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) x₀) =
          S.indicator (Function.uncurry fun xₜ x₀ ↦
            ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) := by
        funext p
        by_cases hp : p.2 ∈ s <;> simp [Function.uncurry, S, hp]
      rw [hEq]
      exact hm.indicator hS
    exact hm_ind.lintegral_prod_right'

@[simp]
lemma posteriorKernel_apply {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_meas : Measurable q₀)
    (xₜ : EuclideanSpace ℝ ι) :
    posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas xₜ =
      volume.withDensity (fun x₀ ↦ ENNReal.ofReal (posteriorPDF αBar q₀ x₀ xₜ)) := by rfl

/-- `posteriorKernel` is a Markov kernel whenever $q_0 \ge 0$ is integrable with $\int q_0 > 0$. -/
theorem isMarkovKernel_posteriorKernel {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_meas : Measurable q₀)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    ProbabilityTheory.IsMarkovKernel (posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas) := by
  refine ⟨fun xₜ ↦ ⟨?_⟩⟩
  rw [posteriorKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_posteriorPDF hα₀ hα₁ hq₀_int xₜ)
      (ae_of_all _ fun x₀ ↦ posteriorPDF_nonneg αBar hq₀_nn x₀ xₜ),
    integral_posteriorPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ, ENNReal.ofReal_one]

/-- Equivalence between `posteriorKernel` and Mathlib's `ProbabilityTheory.posterior`
`κ†μ` almost everywhere under `marginalMeasure αBar q₀`. -/
theorem posteriorKernel_ae_eq_posterior {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (hq₀_meas : Measurable q₀)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    let _ : IsFiniteMeasure (dataMeasure q₀) := isFiniteMeasure_dataMeasure hq₀_int hq₀_nn
    posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas =ᵐ[marginalMeasure αBar q₀]
      (forwardTransitionKernel αBar) † (dataMeasure q₀) := by
  have : IsFiniteMeasure (dataMeasure q₀) := isFiniteMeasure_dataMeasure hq₀_int hq₀_nn
  have : IsMarkovKernel (posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas) :=
    isMarkovKernel_posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas hq₀_nn hq₀_pos
  have : IsFiniteMeasure (marginalMeasure αBar q₀) := by
    rw [marginalMeasure_def]
    exact inferInstance
  refine ae_eq_posterior_of_compProd_eq ?_
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht)]
  have hpre : Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s := by
    ext p
    simp [Set.mem_prod]
  rw [hpre, Measure.compProd_apply_prod ht hs]
  have hm_dens : marginalMeasure αBar q₀ =
      volume.withDensity (fun xₜ ↦ ENNReal.ofReal (marginalPDF αBar q₀ xₜ)) :=
    marginalMeasure_eq_withDensity hα₀ hα₁ hq₀_int hq₀_nn
  have hlhs :
      (∫⁻ xₜ in s, posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas xₜ t ∂marginalMeasure αBar q₀) =
        ∫⁻ xₜ in s, ∫⁻ x₀ in t, ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀) := by
    rw [hm_dens, setLIntegral_withDensity_eq_lintegral_mul₀
      (continuous_marginalPDF hα₀ hα₁ hq₀_int).measurable.ennreal_ofReal.aemeasurable
      (Kernel.measurable_coe _ ht).aemeasurable hs]
    refine setLIntegral_congr_fun hs fun xₜ _ ↦ ?_
    rw [Pi.mul_apply, posteriorKernel_apply, withDensity_apply _ ht, ← lintegral_const_mul]
    · refine setLIntegral_congr_fun ht fun x₀ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (marginalPDF_nonneg αBar hq₀_nn xₜ), mul_comm,
        posteriorPDF_mul_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos x₀ xₜ]
    · exact ((measurable_jointPDF_uncurry hα₀ hα₁ hq₀_meas).comp
        (measurable_const.prodMk measurable_id)).div_const _ |>.ennreal_ofReal
  have hrhs : (∫⁻ x₀ in t, forwardTransitionKernel αBar x₀ s ∂dataMeasure q₀) =
      ∫⁻ x₀ in t, ∫⁻ xₜ in s, ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀) := by
    rw [dataMeasure_def, setLIntegral_withDensity_eq_lintegral_mul₀
      hq₀_meas.ennreal_ofReal.aemeasurable
      (Kernel.measurable_coe _ hs).aemeasurable ht]
    refine setLIntegral_congr_fun ht fun x₀ _ ↦ ?_
    rw [Pi.mul_apply, forwardTransitionKernel_apply,
      forwardTransitionLaw_eq_withDensity hα₀ hα₁ x₀, withDensity_apply _ hs,
      ← lintegral_const_mul]
    · refine setLIntegral_congr_fun hs fun xₜ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (hq₀_nn x₀), mul_comm, jointPDF_def]
    · exact (continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).measurable.ennreal_ofReal
  rw [← marginalMeasure_def, hlhs, hrhs]
  have hm_prod :
      Measurable (Function.uncurry fun xₜ x₀ ↦ ENNReal.ofReal (jointPDF αBar q₀ xₜ x₀)) :=
    (measurable_jointPDF_uncurry hα₀ hα₁ hq₀_meas).ennreal_ofReal
  exact lintegral_lintegral_swap hm_prod.aemeasurable

/-! ### 4. Posterior Noise Expectation -/

/-- Explicit posterior expectation of the conditional forward-process noise:
$$\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,
d{\bf x}_0.$$ -/
def posteriorNoiseExpectation (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (xₜ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ∫ x₀, posteriorPDF αBar q₀ x₀ xₜ • forwardNoise αBar xₜ x₀

lemma posteriorNoiseExpectation_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (xₜ : EuclideanSpace ℝ ι) :
    posteriorNoiseExpectation αBar q₀ xₜ =
      ∫ x₀, posteriorPDF αBar q₀ x₀ xₜ • forwardNoise αBar xₜ x₀ := by rfl

/-- Bochner integrability of ${\bf x}_0 \mapsto q({\bf x}_0 \mid {\bf x}_t)\,
\epsilon_t({\bf x}_t \mid {\bf x}_0)$ at fixed ${\bf x}_t$. -/
theorem integrable_posteriorPDF_smul_forwardNoise {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ • forwardNoise αBar xₜ x₀) volume := by
  have hfun : (fun x₀ ↦ posteriorPDF αBar q₀ x₀ xₜ • forwardNoise αBar xₜ x₀) =
      fun x₀ ↦ (marginalPDF αBar q₀ xₜ)⁻¹ •
        (jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) := by
    funext x₀
    rw [posteriorPDF_def, div_eq_inv_mul, mul_smul]
  rw [hfun]
  exact (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀_int xₜ).smul
    (marginalPDF αBar q₀ xₜ)⁻¹

/-- Ratio form of `posteriorNoiseExpectation`:
$$\int \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,d{\bf x}_0 =
\frac{1}{q({\bf x}_t)} \int \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_t, {\bf x}_0)\,
d{\bf x}_0.$$ -/
theorem posteriorNoiseExpectation_eq_inv_marginalPDF_smul (αBar : ℝ)
    (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ : EuclideanSpace ℝ ι) :
    posteriorNoiseExpectation αBar q₀ xₜ =
      (marginalPDF αBar q₀ xₜ)⁻¹ •
        ∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ := by
  rw [posteriorNoiseExpectation_def, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  dsimp only
  rw [posteriorPDF_def, div_eq_inv_mul, mul_smul]

/-- Clearing the marginal denominator:
$$q({\bf x}_t) \int \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,d{\bf x}_0 =
\int \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_t, {\bf x}_0)\,d{\bf x}_0.$$ -/
theorem marginalPDF_smul_posteriorNoiseExpectation {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    marginalPDF αBar q₀ xₜ • posteriorNoiseExpectation αBar q₀ xₜ =
      ∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ := by
  have hpos : marginalPDF αBar q₀ xₜ ≠ 0 :=
    (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne'
  rw [posteriorNoiseExpectation_eq_inv_marginalPDF_smul, smul_inv_smul₀ hpos]

/-- Everywhere continuity of `posteriorNoiseExpectation αBar q₀` in ${\bf x}_t$ for
$\bar\alpha_t \in (0, 1)$ and nonnegative integrable $q_0$ with $\int q_0 > 0$. -/
theorem continuous_posteriorNoiseExpectation {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    Continuous (posteriorNoiseExpectation αBar q₀) := by
  have hnum_cont : Continuous (fun xₜ ↦
      ∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) := by
    refine continuous_of_dominated
      (F := fun xₜ x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀)
      (bound := fun x₀ ↦ forwardNormalizingConst ι αBar * ‖q₀ x₀‖) ?_ ?_ ?_ ?_
    · exact fun xₜ ↦
        (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀_int xₜ).aestronglyMeasurable
    · refine fun xₜ ↦ ae_of_all _ fun x₀ ↦ ?_
      rw [jointPDF_def, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (forwardTransitionPDF_nonneg αBar xₜ x₀), Real.norm_eq_abs]
      calc forwardTransitionPDF αBar xₜ x₀ * |q₀ x₀| * ‖forwardNoise αBar xₜ x₀‖
          = (‖forwardNoise αBar xₜ x₀‖ * forwardTransitionPDF αBar xₜ x₀) * |q₀ x₀| := by ring
        _ ≤ forwardNormalizingConst ι αBar * |q₀ x₀| :=
          mul_le_mul_of_nonneg_right
            (norm_forwardNoise_mul_forwardTransitionPDF_le hα₀ hα₁ xₜ x₀) (abs_nonneg _)
    · exact hq₀_int.norm.const_mul (forwardNormalizingConst ι αBar)
    · refine ae_of_all _ fun x₀ ↦ ?_
      exact (continuous_jointPDF_left hα₀ hα₁ q₀ x₀).smul
        (continuous_forwardNoise_left αBar x₀)
  have hden_cont : Continuous (fun xₜ ↦ (marginalPDF αBar q₀ xₜ)⁻¹) :=
    (continuous_marginalPDF hα₀ hα₁ hq₀_int).inv₀ fun xₜ ↦
      (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne'
  have hfun : posteriorNoiseExpectation αBar q₀ =
      fun xₜ ↦ (marginalPDF αBar q₀ xₜ)⁻¹ •
        ∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ :=
    funext (posteriorNoiseExpectation_eq_inv_marginalPDF_smul αBar q₀)
  rw [hfun]
  exact hden_cont.smul hnum_cont

/-- Measurability of `posteriorNoiseExpectation αBar q₀`. -/
theorem measurable_posteriorNoiseExpectation {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    Measurable (posteriorNoiseExpectation αBar q₀) :=
  (continuous_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos).measurable

/-- `posteriorNoiseExpectation` expressed directly as the Bochner integral against
`posteriorKernel`. -/
theorem posteriorNoiseExpectation_eq_integral_posteriorKernel {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_meas : Measurable q₀) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (xₜ : EuclideanSpace ℝ ι) :
    posteriorNoiseExpectation αBar q₀ xₜ =
      ∫ x₀, forwardNoise αBar xₜ x₀ ∂(posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas xₜ) := by
  rw [posteriorKernel_apply, TauCeti.Probability.integral_withDensity_ofReal]
  · rw [posteriorNoiseExpectation_def]
  · exact ((measurable_jointPDF_uncurry hα₀ hα₁ hq₀_meas).comp
      (measurable_const.prodMk measurable_id)).div_const _ |>.aemeasurable
  · exact ae_of_all _ fun x₀ ↦ posteriorPDF_nonneg αBar hq₀_nn x₀ xₜ

/-- Equivalence of `posteriorNoiseExpectation` with the Bochner integral against
Mathlib's `ProbabilityTheory.posterior` kernel `(forwardTransitionKernel αBar) † (dataMeasure q₀)`
for Lebesgue-a.e. ${\bf x}_t$. -/
theorem posteriorNoiseExpectation_ae_eq_integral_posterior {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_meas : Measurable q₀) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    let _ : IsFiniteMeasure (dataMeasure q₀) := isFiniteMeasure_dataMeasure hq₀_int hq₀_nn
    posteriorNoiseExpectation αBar q₀ =ᵐ[volume]
      fun xₜ ↦ ∫ x₀, forwardNoise αBar xₜ x₀
        ∂(((forwardTransitionKernel αBar) † (dataMeasure q₀)) xₜ) := by
  have : IsFiniteMeasure (dataMeasure q₀) := isFiniteMeasure_dataMeasure hq₀_int hq₀_nn
  have hae := posteriorKernel_ae_eq_posterior hα₀ hα₁ hq₀_int hq₀_meas hq₀_nn hq₀_pos
  have hac : volume ≪ marginalMeasure αBar q₀ :=
    volume_absolutelyContinuous_marginalMeasure hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos
  filter_upwards [hac.ae_le hae] with xₜ hxₜ
  rw [posteriorNoiseExpectation_eq_integral_posteriorKernel hα₀ hα₁ hq₀_int hq₀_meas hq₀_nn xₜ,
    hxₜ]

end DataAndDensities

end

end Papers.arxiv_2507_04203
