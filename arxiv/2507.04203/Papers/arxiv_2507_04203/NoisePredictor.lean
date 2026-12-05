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

public import Papers.arxiv_2507_04203.Densities

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Order.Compact

/-!
# DDPM Minimization Objective, Variational Proof, and Theorem 1.1 (`\label{main}`)

This module formalizes the DDPM noise-prediction objective in `ℝ≥0∞`, the $\mathrm{argmin}$
minimizer predicates (`IsDDPMNoiseMinimizer`, `IsContinuousDDPMNoiseMinimizer`), the transition
reformulation (`\label{f_*}`), the full Section 2 variational proof (`F_h'(0) = 0`, Fubini
interchange, and the fundamental lemma of the calculus of variations on `\label{zero_equal}`),
and **Theorem 1.1** (`\label{main}`) of KiHyun Yun, *"An explicit formulation of the learned noise
predictor $\epsilon_{\theta}({\bf x}_t, t)$ via the forward-process noise $\epsilon_{t}$ in
denoising diffusion probabilistic models (DDPMs)"* (`arXiv:2507.04203v1`).

## Main declarations

- `Papers.«arxiv-2507.04203».ddpmNoiseLossENNReal`,
  `Papers.«arxiv-2507.04203».ddpmTransitionLossENNReal`,
  `Papers.«arxiv-2507.04203».ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal`:
  `ℝ≥0∞`-valued DDPM noise-prediction objective and its forward-transition reformulation
  (`\label{f_*}`, Section 1 lines 220–225 & Section 2 lines 279–285).
- `Papers.«arxiv-2507.04203».IsDDPMNoiseMinimizer`,
  `Papers.«arxiv-2507.04203».IsContinuousDDPMNoiseMinimizer`: measurable and continuous
  `argmin` minimizer predicates for $\epsilon_\theta(\cdot, t) = f_*(\cdot)$.
- `Papers.«arxiv-2507.04203».variationalResidual`,
  `Papers.«arxiv-2507.04203».conditionalPerturbationLoss`,
  `Papers.«arxiv-2507.04203».globalPerturbationLoss`,
  `Papers.«arxiv-2507.04203».hasDerivAt_globalPerturbationLoss_zero`:
  Section 2 variational perturbation functional $F_h(s)$, exact $-2$ derivative at $s = 0$
  (`\label{zero_equal}`), and residual vector field $g_f({\bf x}_t)$.
- `Papers.«arxiv-2507.04203».theorem_main_ae`,
  `Papers.«arxiv-2507.04203».theorem_main_continuous`,
  `Papers.«arxiv-2507.04203».existsUnique_isContinuousDDPMNoiseMinimizer`,
  `Papers.«arxiv-2507.04203».theorem_main_schedule`: **Theorem 1.1** (`\label{main}`) proving
  that any minimizer $f_*$ equals `posteriorNoiseExpectation αBar q₀` almost everywhere (and
  everywhere when continuous), together with existence, uniqueness, and multi-timestep schedule
  specialization.

## Source correspondence

- `noise_predictor_2.tex` (`arXiv:2507.04203v1`):
  - Section 1, lines 219–226: `ddpmNoiseLossENNReal`, `IsDDPMNoiseMinimizer`,
    `IsContinuousDDPMNoiseMinimizer`, `theorem_main_schedule`.
  - Section 2, Equation (2.1) (`\label{f_*}`, lines 279–285):
    `conditionalNoiseLossENNReal_eq_conditionalTransitionLossENNReal`,
    `ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal`,
    `ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss`.
  - Section 2, Equation (2.2) (`\label{zero_equal}`, lines 286–305):
    `variationalResidual`, `conditionalPerturbationLoss`, `globalPerturbationLoss`,
    `hasDerivAt_conditionalPerturbationLoss_zero`, `hasDerivAt_globalPerturbationLoss_zero`,
    `integral_inner_forwardNoise_sub_eq_integral_variationalResidual`,
    `variationalResidual_eq_zero_iff`, `zero_equal_sign_discrepancy`.
  - Theorem 1.1 (`\label{main}`, lines 229–231 & Section 2 lines 296–305):
    `theorem_main_ae`, `theorem_main_continuous`,
    `ddpmNoiseLossENNReal_posteriorNoiseExpectation_le`,
    `existsUnique_isContinuousDDPMNoiseMinimizer`.
-/

public section

namespace Papers.arxiv_2507_04203

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

section NoiseObjective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Extended-Real DDPM Noise Objective and Reformulation (`\label{f_*}`) -/

/-- Extended-real conditional DDPM noise-prediction loss at fixed initial sample ${\bf x}_0$:
$$\mathbb{E}_{\epsilon_t \sim \mathcal{N}({\bf 0}, \mathbb{I})}\left[
\left\|\epsilon_t - f\left(\sqrt{\bar\alpha_t}\,{\bf x}_0 +
\sqrt{1 - \bar\alpha_t}\,\epsilon_t\right)\right\|^2\right] \in [0, \infty].$$ -/
def conditionalNoiseLossENNReal (αBar : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ ε, ENNReal.ofReal (‖ε - f (forwardSample αBar x₀ ε)‖ ^ 2)
    ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ))

lemma conditionalNoiseLossENNReal_def (αBar : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι) :
    conditionalNoiseLossENNReal αBar f x₀ =
      ∫⁻ ε, ENNReal.ofReal (‖ε - f (forwardSample αBar x₀ ε)‖ ^ 2)
        ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by rfl

/-- Extended-real conditional DDPM transition loss at fixed ${\bf x}_0$
(Section 2, Equation (2.1) `\label{f_*}`, line 285):
$$\int_{\Omega({\bf x}_t)} \left\|\epsilon_t({\bf x}_t \mid {\bf x}_0) - f({\bf x}_t)\right\|^2
q({\bf x}_t \mid {\bf x}_0)\,d{\bf x}_t \in [0, \infty].$$ -/
def conditionalTransitionLossENNReal (αBar : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x₀ : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ xₜ, ENNReal.ofReal (forwardTransitionPDF αBar xₜ x₀ * ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2)

lemma conditionalTransitionLossENNReal_def (αBar : ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x₀ : EuclideanSpace ℝ ι) :
    conditionalTransitionLossENNReal αBar f x₀ =
      ∫⁻ xₜ, ENNReal.ofReal
        (forwardTransitionPDF αBar xₜ x₀ * ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2) := by rfl

/-- Extended-real global DDPM noise-prediction objective (Section 1, lines 220–225):
$$\mathbb{E}_{{\bf x}_0 \sim q({\bf x}_0)}\left[
\mathbb{E}_{\epsilon_t \sim \mathcal{N}({\bf 0}, \mathbb{I})}\left[
\left\|\epsilon_t - f\left(\sqrt{\bar\alpha_t}\,{\bf x}_0 +
\sqrt{1 - \bar\alpha_t}\,\epsilon_t\right)\right\|^2\right]\right] \in [0, \infty].$$ -/
def ddpmNoiseLossENNReal (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ x₀, conditionalNoiseLossENNReal αBar f x₀ ∂(dataMeasure q₀)

lemma ddpmNoiseLossENNReal_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ddpmNoiseLossENNReal αBar q₀ f =
      ∫⁻ x₀, conditionalNoiseLossENNReal αBar f x₀ ∂(dataMeasure q₀) := by rfl

/-- Extended-real global DDPM transition objective (Section 2, Equation (2.1) `\label{f_*}`,
line 285):
$$\mathbb{E}_{{\bf x}_0 \sim q({\bf x}_0)}\left[
\mathbb{E}_{{\bf x}_t \sim q(\cdot \mid {\bf x}_0)}\left[
\left\|\epsilon_t({\bf x}_t \mid {\bf x}_0) - f({\bf x}_t)\right\|^2\right]\right]
\in [0, \infty].$$ -/
def ddpmTransitionLossENNReal (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ x₀, conditionalTransitionLossENNReal αBar f x₀ ∂(dataMeasure q₀)

lemma ddpmTransitionLossENNReal_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    ddpmTransitionLossENNReal αBar q₀ f =
      ∫⁻ x₀, conditionalTransitionLossENNReal αBar f x₀ ∂(dataMeasure q₀) := by rfl

/-- Pointwise conditional quadratic risk at ${\bf x}_t$ for candidate vector $v$:
$$\mathcal{R}({\bf x}_t, v) =
\int_{\Omega({\bf x}_0)} \left\|\epsilon_t({\bf x}_t \mid {\bf x}_0) - v\right\|^2
q({\bf x}_t, {\bf x}_0)\,d{\bf x}_0.$$ -/
def conditionalPointwiseLoss (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (xₜ v : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x₀, ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 * jointPDF αBar q₀ xₜ x₀

lemma conditionalPointwiseLoss_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (xₜ v : EuclideanSpace ℝ ι) :
    conditionalPointwiseLoss αBar q₀ xₜ v =
      ∫ x₀, ‖forwardNoise αBar xₜ x₀ - v‖ ^ 2 * jointPDF αBar q₀ xₜ x₀ := by rfl

/-- Nonnegativity of `conditionalPointwiseLoss` for nonnegative $q_0$. -/
theorem conditionalPointwiseLoss_nonneg (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (xₜ v : EuclideanSpace ℝ ι) :
    0 ≤ conditionalPointwiseLoss αBar q₀ xₜ v :=
  integral_nonneg fun x₀ ↦ mul_nonneg (sq_nonneg _) (jointPDF_nonneg αBar hq₀_nn xₜ x₀)

/-- Change-of-variables equivalence between the Gaussian noise expectation and the forward
transition Lebesgue integral at fixed ${\bf x}_0$ (Section 2, Equation (2.1) `\label{f_*}`,
lines 279–285). -/
theorem conditionalNoiseLossENNReal_eq_conditionalTransitionLossENNReal {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f)
    (x₀ : EuclideanSpace ℝ ι) :
    conditionalNoiseLossENNReal αBar f x₀ = conditionalTransitionLossENNReal αBar f x₀ := by
  rw [conditionalNoiseLossENNReal_def, conditionalTransitionLossENNReal_def]
  have heq :
      (fun xₜ ↦ ENNReal.ofReal
        (forwardTransitionPDF αBar xₜ x₀ * ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2)) =
        (fun xₜ ↦ ENNReal.ofReal (forwardTransitionPDF αBar xₜ x₀)) *
          (fun xₜ ↦ ENNReal.ofReal (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2)) := by
    funext xₜ
    exact ENNReal.ofReal_mul (forwardTransitionPDF_nonneg αBar xₜ x₀)
  have hg_meas : Measurable (fun xₜ ↦ ENNReal.ofReal (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2)) :=
    ((((continuous_forwardNoise_left αBar x₀).measurable.sub hf).norm).pow_const 2).ennreal_ofReal
  have hpdf_meas : Measurable (fun xₜ ↦ ENNReal.ofReal (forwardTransitionPDF αBar xₜ x₀)) :=
    (continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).measurable.ennreal_ofReal
  rw [heq, ← lintegral_withDensity_eq_lintegral_mul₀ hpdf_meas.aemeasurable hg_meas.aemeasurable,
    ← forwardTransitionLaw_eq_withDensity hα₀ hα₁ x₀,
    ← map_forwardSample_stdGaussian hα₀ hα₁ x₀,
    lintegral_map hg_meas (continuous_forwardSample αBar x₀).measurable]
  refine lintegral_congr_ae (ae_of_all _ fun ε ↦ ?_)
  dsimp only
  rw [forwardNoise_forwardSample hα₀ hα₁]

/-- Equivalence of the global `ℝ≥0∞` DDPM noise-prediction objective and the transition-density
objective (Section 2, Equation (2.1) `\label{f_*}`, lines 279–285). -/
theorem ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) (q₀ : EuclideanSpace ℝ ι → ℝ)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    ddpmNoiseLossENNReal αBar q₀ f = ddpmTransitionLossENNReal αBar q₀ f := by
  simp only [ddpmNoiseLossENNReal_def, ddpmTransitionLossENNReal_def,
    conditionalNoiseLossENNReal_eq_conditionalTransitionLossENNReal hα₀ hα₁ hf]

omit [Fintype ι] [DecidableEq ι] in
private lemma measurable_forwardNoise_uncurry [Finite ι] (αBar : ℝ) :
    Measurable (Function.uncurry (forwardNoise αBar :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : Function.uncurry (forwardNoise αBar :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun p ↦ (√(1 - αBar))⁻¹ • (p.1 - √αBar • p.2) := by
    funext p
    exact forwardNoise_def αBar p.1 p.2
  rw [hfun]
  have hcont : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (√(1 - αBar))⁻¹ • (p.1 - √αBar • p.2)) :=
    (continuous_const_smul ((√(1 - αBar))⁻¹)).comp
      (continuous_fst.sub ((continuous_const_smul (√αBar)).comp continuous_snd))
  exact hcont.measurable

private lemma aestronglyMeasurable_sq_norm_sub_mul_jointPDF {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    AEStronglyMeasurable
      (Function.uncurry fun x₀ xₜ ↦
        ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀)
      (volume.prod volume) := by
  have hnoise : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖forwardNoise αBar p.2 p.1 - f p.2‖ ^ 2) := by
    have hfn : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        forwardNoise αBar p.2 p.1) :=
      (measurable_forwardNoise_uncurry αBar).comp measurable_swap
    exact ((hfn.sub (hf.comp measurable_snd)).norm).pow_const 2
  have hjoint : AEStronglyMeasurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      jointPDF αBar q₀ p.2 p.1) (volume.prod volume) := by
    have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ jointPDF αBar q₀ p.2 p.1) =
        fun p ↦ forwardTransitionPDF αBar p.2 p.1 * q₀ p.1 := by
      funext p
      exact jointPDF_def αBar q₀ p.2 p.1
    rw [hfun]
    exact ((measurable_forwardTransitionPDF_uncurry hα₀ hα₁).comp
      measurable_swap).aestronglyMeasurable.mul hq₀_int.aestronglyMeasurable.comp_fst
  exact hnoise.aestronglyMeasurable.mul hjoint

/-- Tonelli representation of `ddpmTransitionLossENNReal` as the `xₜ`-integral of
`conditionalPointwiseLoss`. -/
theorem ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    ddpmTransitionLossENNReal αBar q₀ f =
      ∫⁻ xₜ, ENNReal.ofReal (conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) := by
  have hm_sub : Measurable (Function.uncurry fun x₀ xₜ ↦
      ENNReal.ofReal
        (forwardTransitionPDF αBar xₜ x₀ * ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2)) := by
    have hpdf : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        forwardTransitionPDF αBar p.2 p.1) :=
      (measurable_forwardTransitionPDF_uncurry hα₀ hα₁).comp measurable_swap
    have hfn : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        forwardNoise αBar p.2 p.1) :=
      (measurable_forwardNoise_uncurry αBar).comp measurable_swap
    exact (hpdf.mul (((hfn.sub (hf.comp measurable_snd)).norm).pow_const 2)).ennreal_ofReal
  have hm_cond : AEMeasurable (conditionalTransitionLossENNReal αBar f) volume := by
    have hfun : conditionalTransitionLossENNReal αBar f = fun x₀ ↦ ∫⁻ xₜ,
        ENNReal.ofReal
          (forwardTransitionPDF αBar xₜ x₀ * ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2) :=
      funext (conditionalTransitionLossENNReal_def αBar f)
    rw [hfun]
    exact hm_sub.lintegral_prod_right'.aemeasurable
  rw [ddpmTransitionLossENNReal_def, lintegral_dataMeasure_eq hq₀_int hm_cond]
  have hinner :
      (∫⁻ x₀, ENNReal.ofReal (q₀ x₀) * conditionalTransitionLossENNReal αBar f x₀) =
        ∫⁻ x₀, ∫⁻ xₜ, ENNReal.ofReal
          (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) := by
    refine lintegral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only
    rw [conditionalTransitionLossENNReal_def, ← lintegral_const_mul]
    · refine lintegral_congr_ae (ae_of_all _ fun xₜ ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_mul (hq₀_nn x₀), jointPDF_def]
      congr 1
      ring
    · exact ((continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).measurable.mul
        ((((continuous_forwardNoise_left αBar x₀).measurable.sub
          hf).norm).pow_const 2)).ennreal_ofReal
  have hae_prod : AEMeasurable
      (Function.uncurry fun x₀ xₜ ↦
        ENNReal.ofReal (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀))
      (volume.prod volume) :=
    (aestronglyMeasurable_sq_norm_sub_mul_jointPDF hα₀ hα₁ hq₀_int hf).aemeasurable.ennreal_ofReal
  rw [hinner, lintegral_lintegral_swap hae_prod]
  refine lintegral_congr_ae (ae_of_all _ fun xₜ ↦ ?_)
  dsimp only
  rw [conditionalPointwiseLoss_def,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_sub_sq_mul_jointPDF hα₀ hα₁ hq₀_int xₜ (f xₜ))
      (ae_of_all _ fun x₀ ↦ mul_nonneg (sq_nonneg _) (jointPDF_nonneg αBar hq₀_nn xₜ x₀))]

/-- Exact DDPM noise loss of the zero predictor $f = 0$:
$\mathbb{E}_{{\bf x}_0 \sim q_0}[\mathbb{E}_{\epsilon \sim \mathcal{N}({\bf 0}, \mathbb{I})}
[\|\epsilon\|^2]] = d \int q_0({\bf x}_0)\,d{\bf x}_0 < \infty$. -/
theorem ddpmNoiseLossENNReal_zero (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    ddpmNoiseLossENNReal αBar q₀ 0 = ENNReal.ofReal ((Fintype.card ι : ℝ) * ∫ x₀, q₀ x₀) := by
  have hcond : ∀ x₀ : EuclideanSpace ℝ ι, conditionalNoiseLossENNReal αBar 0 x₀ =
      ENNReal.ofReal (Fintype.card ι : ℝ) := by
    intro x₀
    rw [conditionalNoiseLossENNReal_def]
    simp only [Pi.zero_apply, sub_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_sq_norm_stdGaussian (ι := ι))
      (ae_of_all _ fun ε ↦ sq_nonneg _), integral_sq_norm_stdGaussian (ι := ι)]
  rw [ddpmNoiseLossENNReal_def]
  simp_rw [hcond, lintegral_const, dataMeasure_univ hq₀_int hq₀_nn,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- Finiteness of `ddpmNoiseLossENNReal` for the zero predictor $f = 0$. -/
theorem ddpmNoiseLossENNReal_zero_lt_top (αBar : ℝ) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) :
    ddpmNoiseLossENNReal αBar q₀ 0 < ⊤ := by
  rw [ddpmNoiseLossENNReal_zero αBar hq₀_int hq₀_nn]
  exact ENNReal.ofReal_lt_top

/-- Any measurable predictor $f$ with finite `ddpmNoiseLossENNReal` has jointly integrable
quadratic residual against `jointPDF` on `volume.prod volume`. -/
theorem integrable_sq_norm_sub_mul_jointPDF_of_ddpmNoiseLossENNReal_lt_top {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f)
    (hfin : ddpmNoiseLossENNReal αBar q₀ f < ⊤) :
    Integrable
      (Function.uncurry fun x₀ xₜ ↦
        ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀)
      (volume.prod volume) := by
  have hmeas := aestronglyMeasurable_sq_norm_sub_mul_jointPDF hα₀ hα₁ hq₀_int hf
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_def]
  have hen :
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖Function.uncurry (fun x₀ xₜ ↦
          ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) p‖ₑ) =
        fun p ↦ ENNReal.ofReal (Function.uncurry (fun x₀ xₜ ↦
          ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) p) := by
    funext p
    dsimp only [Function.uncurry]
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (jointPDF_nonneg αBar hq₀_nn p.2 p.1))]
  rw [hen, lintegral_prod_symm _ hmeas.aemeasurable.ennreal_ofReal]
  dsimp only [Function.uncurry]
  have heq : (∫⁻ xₜ, ∫⁻ x₀, ENNReal.ofReal
      (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀)) =
      ddpmNoiseLossENNReal αBar q₀ f := by
    rw [ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal hα₀ hα₁ q₀ hf,
      ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss hα₀ hα₁ hq₀_int hq₀_nn hf]
    refine lintegral_congr_ae (ae_of_all _ fun xₜ ↦ ?_)
    dsimp only
    rw [conditionalPointwiseLoss_def,
      ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_sub_sq_mul_jointPDF hα₀ hα₁ hq₀_int xₜ (f xₜ))
        (ae_of_all _ fun x₀ ↦ mul_nonneg (sq_nonneg _) (jointPDF_nonneg αBar hq₀_nn xₜ x₀))]
  rw [heq]
  exact hfin

/-- `ddpmNoiseLossENNReal` equals `ENNReal.ofReal` of the integrated pointwise risk whenever the
predictor has finite loss. -/
theorem ddpmNoiseLossENNReal_eq_ofReal_integral_conditionalPointwiseLoss {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f)
    (hfin : ddpmNoiseLossENNReal αBar q₀ f < ⊤) :
    ddpmNoiseLossENNReal αBar q₀ f =
      ENNReal.ofReal (∫ xₜ, conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) := by
  have hint_prod :=
    integrable_sq_norm_sub_mul_jointPDF_of_ddpmNoiseLossENNReal_lt_top
      hα₀ hα₁ hq₀_int hq₀_nn hf hfin
  have hint_pt : Integrable (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) volume :=
    hint_prod.integral_prod_right
  rw [ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal hα₀ hα₁ q₀ hf,
    ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss hα₀ hα₁ hq₀_int hq₀_nn hf,
    ← ofReal_integral_eq_lintegral_ofReal hint_pt
      (ae_of_all _ fun xₜ ↦ conditionalPointwiseLoss_nonneg αBar hq₀_nn xₜ (f xₜ))]

/-! ### 2. `argmin` Minimizer Predicates and Variational Analysis (`\label{zero_equal}`) -/

/-- Measurable minimizer predicate corresponding to the DDPM objective
$f_* = \mathrm{argmin}_{f(\cdot)}\,\mathbb{E}_{{\bf x}_0,\epsilon_t}
[\|\epsilon_t - f({\bf x}_t)\|^2]$ (Section 1, line 224 & Section 2, `\label{f_*}`,
lines 283–285). -/
def IsDDPMNoiseMinimizer (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  Measurable fStar ∧
    ∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Measurable f →
      ddpmNoiseLossENNReal αBar q₀ fStar ≤ ddpmNoiseLossENNReal αBar q₀ f

lemma isDDPMNoiseMinimizer_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsDDPMNoiseMinimizer αBar q₀ fStar ↔
      Measurable fStar ∧
        ∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Measurable f →
          ddpmNoiseLossENNReal αBar q₀ fStar ≤ ddpmNoiseLossENNReal αBar q₀ f := by rfl

/-- Continuous minimizer predicate matching neural noise predictors $\epsilon_\theta(\cdot, t)$
in the DDPM objective (Section 1, lines 222–225 & Section 2, `\label{f_*}`). -/
def IsContinuousDDPMNoiseMinimizer (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  Continuous fStar ∧
    ∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Continuous f →
      ddpmNoiseLossENNReal αBar q₀ fStar ≤ ddpmNoiseLossENNReal αBar q₀ f

lemma isContinuousDDPMNoiseMinimizer_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsContinuousDDPMNoiseMinimizer αBar q₀ fStar ↔
      Continuous fStar ∧
        ∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Continuous f →
          ddpmNoiseLossENNReal αBar q₀ fStar ≤ ddpmNoiseLossENNReal αBar q₀ f := by rfl

/-- Variational residual vector field $g_f({\bf x}_t)$ from Section 2 (lines 296–302):
$$g_f({\bf x}_t) =
\int_{\Omega({\bf x}_0)} \left(\epsilon_t({\bf x}_t \mid {\bf x}_0) - f({\bf x}_t)\right)
q({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0)\,d{\bf x}_0.$$ -/
def variationalResidual (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ∫ x₀, jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)

lemma variationalResidual_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    variationalResidual αBar q₀ f xₜ =
      ∫ x₀, jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ) := by rfl

/-- Expansion of the variational residual $g_f({\bf x}_t)$ (Section 2, lines 298–302):
$$g_f({\bf x}_t) =
\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_t, {\bf x}_0)\,d{\bf x}_0
- q({\bf x}_t)\,f({\bf x}_t).$$ -/
theorem variationalResidual_eq_sub {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    variationalResidual αBar q₀ f xₜ =
      (∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) -
        marginalPDF αBar q₀ xₜ • f xₜ := by
  rw [variationalResidual_def]
  have hsub : (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) =
      fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ -
        jointPDF αBar q₀ xₜ x₀ • f xₜ := by
    funext x₀
    exact smul_sub (jointPDF αBar q₀ xₜ x₀) (forwardNoise αBar xₜ x₀) (f xₜ)
  rw [hsub, integral_sub (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀ xₜ)
    ((integrable_jointPDF hα₀ hα₁ hq₀ xₜ).smul_const (f xₜ)),
    integral_smul_const, marginalPDF_def]

/-- Factorization of the variational residual in terms of `posteriorNoiseExpectation`:
$$g_f({\bf x}_t) = q({\bf x}_t)\,\left(
\int \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,d{\bf x}_0 -
f({\bf x}_t)\right).$$ -/
theorem variationalResidual_eq_marginalPDF_smul_sub {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    variationalResidual αBar q₀ f xₜ =
      marginalPDF αBar q₀ xₜ • (posteriorNoiseExpectation αBar q₀ xₜ - f xₜ) := by
  rw [variationalResidual_eq_sub hα₀ hα₁ hq₀_int, smul_sub,
    marginalPDF_smul_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos]

/-- Euler–Lagrange stationarity equivalence (Section 2, lines 298–305): at any ${\bf x}_t$ with
$q({\bf x}_t) > 0$, $g_f({\bf x}_t) = 0$ if and only if
$f({\bf x}_t) = \mathrm{posteriorNoiseExpectation}\;\bar\alpha_t\;q_0\;{\bf x}_t$. -/
theorem variationalResidual_eq_zero_iff {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    variationalResidual αBar q₀ f xₜ = 0 ↔ f xₜ = posteriorNoiseExpectation αBar q₀ xₜ := by
  have hpos : marginalPDF αBar q₀ xₜ ≠ 0 :=
    (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne'
  rw [variationalResidual_eq_marginalPDF_smul_sub hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    smul_eq_zero_iff_right hpos, sub_eq_zero, eq_comm]

/-- `posteriorNoiseExpectation` has identically vanishing variational residual
(Section 2, lines 298–305). -/
@[simp]
theorem variationalResidual_posteriorNoiseExpectation {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    variationalResidual αBar q₀ (posteriorNoiseExpectation αBar q₀) xₜ = 0 :=
  (variationalResidual_eq_zero_iff hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos _ xₜ).mpr rfl

/-- Fubini interchange for the first variation (Section 2, Equation (2.2) `\label{zero_equal}`,
lines 292–294):
$$\int_{\Omega({\bf x}_0)} \left(\int_{\Omega({\bf x}_t)}
\left\langle \epsilon_t({\bf x}_t \mid {\bf x}_0) - f({\bf x}_t),\,h({\bf x}_t)\right\rangle
q({\bf x}_t \mid {\bf x}_0)\,d{\bf x}_t\right) q({\bf x}_0)\,d{\bf x}_0 =
\int_{\Omega({\bf x}_t)} \left\langle g_f({\bf x}_t),\,h({\bf x}_t)\right\rangle d{\bf x}_t.$$ -/
theorem integral_inner_forwardNoise_sub_eq_integral_variationalResidual {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hint : Integrable
      (Function.uncurry fun x₀ xₜ ↦
        ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫)
      (volume.prod volume)) :
    (∫ x₀, (∫ xₜ, ⟪forwardNoise αBar xₜ x₀ - f xₜ, h xₜ⟫ * forwardTransitionPDF αBar xₜ x₀) *
      q₀ x₀) =
      ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫ := by
  have houter : (fun x₀ ↦
      (∫ xₜ, ⟪forwardNoise αBar xₜ x₀ - f xₜ, h xₜ⟫ * forwardTransitionPDF αBar xₜ x₀) *
        q₀ x₀) =
      fun x₀ ↦ ∫ xₜ, ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫ := by
    funext x₀
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun xₜ ↦ ?_)
    dsimp only
    rw [jointPDF_def, real_inner_smul_left]
    ring
  rw [houter, MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun xₜ ↦ ?_)
  dsimp only
  have hint_res : Integrable
      (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) volume := by
    have hsub : (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) =
        fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ -
          jointPDF αBar q₀ xₜ x₀ • f xₜ := by
      funext x₀
      exact smul_sub (jointPDF αBar q₀ xₜ x₀) (forwardNoise αBar xₜ x₀) (f xₜ)
    rw [hsub]
    exact (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀ xₜ).sub
      ((integrable_jointPDF hα₀ hα₁ hq₀ xₜ).smul_const (f xₜ))
  rw [variationalResidual_def, real_inner_comm (h xₜ), ← innerSL_apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.integral_comp_comm _ hint_res]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  simp only [innerSL_apply_apply, real_inner_comm]

/-- Conditional 1-parameter perturbation functional at fixed ${\bf x}_t$ along direction $h$
(Section 2, line 288):
$$F_{h,{\bf x}_t}(s) =
\int_{\Omega({\bf x}_0)} \left\|\epsilon_t({\bf x}_t \mid {\bf x}_0) -
(f({\bf x}_t) + s h({\bf x}_t))\right\|^2 q({\bf x}_t, {\bf x}_0)\,d{\bf x}_0.$$ -/
def conditionalPerturbationLoss (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) (s : ℝ) : ℝ :=
  conditionalPointwiseLoss αBar q₀ xₜ (f xₜ + s • h xₜ)

lemma conditionalPerturbationLoss_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) (s : ℝ) :
    conditionalPerturbationLoss αBar q₀ f h xₜ s =
      conditionalPointwiseLoss αBar q₀ xₜ (f xₜ + s • h xₜ) := by rfl

/-- Global 1-parameter perturbation functional $F_h(s)$ integrated over ${\bf x}_t$
(Section 2, line 288):
$$F_h(s) = \int_{\Omega({\bf x}_t)} F_{h,{\bf x}_t}(s)\,d{\bf x}_t.$$ -/
def globalPerturbationLoss (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ) : ℝ :=
  ∫ xₜ, conditionalPerturbationLoss αBar q₀ f h xₜ s

lemma globalPerturbationLoss_def (αBar : ℝ) (q₀ : EuclideanSpace ℝ ι → ℝ)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ) :
    globalPerturbationLoss αBar q₀ f h s =
      ∫ xₜ, conditionalPerturbationLoss αBar q₀ f h xₜ s := by rfl

/-- Quadratic expansion of `conditionalPerturbationLoss` in $s$:
$$F_{h,{\bf x}_t}(s) = F_{h,{\bf x}_t}(0) - 2 s \left\langle g_f({\bf x}_t), h({\bf x}_t)
\right\rangle + s^2 q({\bf x}_t) \|h({\bf x}_t)\|^2.$$ -/
theorem conditionalPerturbationLoss_eq_quadratic {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) (s : ℝ) :
    conditionalPerturbationLoss αBar q₀ f h xₜ s =
      conditionalPointwiseLoss αBar q₀ xₜ (f xₜ) -
        2 * s * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫ +
        s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) := by
  rw [conditionalPerturbationLoss_def, conditionalPointwiseLoss_def, conditionalPointwiseLoss_def]
  have hint0 : Integrable
      (fun x₀ ↦ ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) volume :=
    integrable_norm_sub_sq_mul_jointPDF hα₀ hα₁ hq₀ xₜ (f xₜ)
  have hint_res : Integrable
      (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) volume := by
    have hsub : (fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) =
        fun x₀ ↦ jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ -
          jointPDF αBar q₀ xₜ x₀ • f xₜ := by
      funext x₀
      exact smul_sub (jointPDF αBar q₀ xₜ x₀) (forwardNoise αBar xₜ x₀) (f xₜ)
    rw [hsub]
    exact (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀ xₜ).sub
      ((integrable_jointPDF hα₀ hα₁ hq₀ xₜ).smul_const (f xₜ))
  have hint1 : Integrable
      (fun x₀ ↦ 2 * s * ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫)
      volume := by
    have hlin : (fun x₀ ↦
        2 * s * ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫) =
        fun x₀ ↦ (2 * s) * (innerSL ℝ (h xₜ))
          (jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)) := by
      funext x₀
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hlin]
    exact ((innerSL ℝ (h xₜ)).integrable_comp hint_res).const_mul (2 * s)
  have hint2 : Integrable
      (fun x₀ ↦ s ^ 2 * (jointPDF αBar q₀ xₜ x₀ * ‖h xₜ‖ ^ 2)) volume :=
    ((integrable_jointPDF hα₀ hα₁ hq₀ xₜ).mul_const (‖h xₜ‖ ^ 2)).const_mul (s ^ 2)
  have hint01 : Integrable
      (fun x₀ ↦ ‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀ -
        2 * s * ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫) volume :=
    hint0.sub hint1
  have hpoint : (fun x₀ ↦
      ‖forwardNoise αBar xₜ x₀ - (f xₜ + s • h xₜ)‖ ^ 2 * jointPDF αBar q₀ xₜ x₀) =
      fun x₀ ↦ (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀ -
        2 * s * ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫) +
        s ^ 2 * (jointPDF αBar q₀ xₜ x₀ * ‖h xₜ‖ ^ 2) := by
    funext x₀
    have hsub : forwardNoise αBar xₜ x₀ - (f xₜ + s • h xₜ) =
        (forwardNoise αBar xₜ x₀ - f xₜ) - s • h xₜ := sub_add_eq_sub_sub _ _ _
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_smul_left]
    ring
  rw [hpoint, integral_add hint01 hint2, integral_sub hint0 hint1]
  have hinner_int :
      (∫ x₀, 2 * s * ⟪jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ), h xₜ⟫) =
        2 * s * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫ := by
    rw [integral_const_mul]
    congr 1
    rw [variationalResidual_def, real_inner_comm (h xₜ), ← innerSL_apply_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.integral_comp_comm _ hint_res]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    simp only [innerSL_apply_apply, real_inner_comm]
  have hquad_int :
      (∫ x₀, s ^ 2 * (jointPDF αBar q₀ xₜ x₀ * ‖h xₜ‖ ^ 2)) =
        s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) := by
    rw [integral_const_mul, integral_mul_const, marginalPDF_def]
  rw [hinner_int, hquad_int]

/-- Derivative of `conditionalPerturbationLoss` at $s = 0$
(repaired Section 2, Equation (2.2) `\label{zero_equal}`, lines 290–295):
$$\left.\frac{d}{ds}\right|_{s=0} F_{h,{\bf x}_t}(s) =
-2 \left\langle g_f({\bf x}_t), h({\bf x}_t)\right\rangle.$$ -/
theorem hasDerivAt_conditionalPerturbationLoss_zero {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    (f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (xₜ : EuclideanSpace ℝ ι) :
    HasDerivAt (conditionalPerturbationLoss αBar q₀ f h xₜ)
      (-2 * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) 0 := by
  have hfun : conditionalPerturbationLoss αBar q₀ f h xₜ =
      fun s : ℝ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ) -
        2 * s * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫ +
        s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) :=
    funext (conditionalPerturbationLoss_eq_quadratic hα₀ hα₁ hq₀ f h xₜ)
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) 0 0 :=
    hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫)
      (2 * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) 0 := by
    have hmul : (fun s : ℝ ↦ 2 * s * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) =
        fun s : ℝ ↦ (2 * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) * s := by
      funext s; ring
    rw [hmul]
    simpa [mul_one] using
      (hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫)
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2))
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2)) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  refine ((h1.sub h2).add h3).congr_deriv ?_
  ring

/-- Derivative of the global perturbation functional $F_h(s)$ at $s = 0$
(repaired Section 2, Equation (2.2) `\label{zero_equal}`, lines 290–295):
$$F_h'(0) = -2 \int_{\Omega({\bf x}_t)} \left\langle g_f({\bf x}_t), h({\bf x}_t)\right\rangle\,
d{\bf x}_t.$$ -/
theorem hasDerivAt_globalPerturbationLoss_zero {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    {f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hint0 : Integrable (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) volume)
    (hint1 : Integrable (fun xₜ ↦ ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) volume)
    (hint2 : Integrable (fun xₜ ↦ marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) volume) :
    HasDerivAt (globalPerturbationLoss αBar q₀ f h)
      (-2 * ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) 0 := by
  have hfun : globalPerturbationLoss αBar q₀ f h =
      fun s : ℝ ↦ (∫ xₜ, conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) -
        (2 * ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) * s +
        s ^ 2 * ∫ xₜ, marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2 := by
    funext s
    rw [globalPerturbationLoss_def]
    have hint1s : Integrable
        (fun xₜ ↦ (2 * s) * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) volume :=
      hint1.const_mul (2 * s)
    have hint01 : Integrable
        (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ) -
          (2 * s) * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) volume :=
      hint0.sub hint1s
    have hpoint : (fun xₜ ↦ conditionalPerturbationLoss αBar q₀ f h xₜ s) =
        fun xₜ ↦ (conditionalPointwiseLoss αBar q₀ xₜ (f xₜ) -
          (2 * s) * ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) +
          s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) := by
      funext xₜ
      exact conditionalPerturbationLoss_eq_quadratic hα₀ hα₁ hq₀ f h xₜ s
    rw [hpoint, integral_add hint01 (hint2.const_mul (s ^ 2)),
      integral_sub hint0 hint1s, integral_const_mul, integral_const_mul]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ ↦ ∫ xₜ, conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) 0 0 :=
    hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 * ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) * s)
      ((2 * ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_mul _
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ∫ xₜ, marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2)
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * ∫ xₜ, marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
  refine ((h1.sub h2).add h3).congr_deriv ?_
  ring

omit [DecidableEq ι] in
/-- Discrepancy counterexample for the sign in Equation (2.2) (`\label{zero_equal}`,
lines 291–295): the derivative of $s \mapsto \|\epsilon - (v + s w)\|^2$ at $s = 0$ is
$-2 \langle \epsilon - v, w \rangle$, differing from $+2 \langle \epsilon - v, w \rangle$
whenever $\langle \epsilon - v, w \rangle \ne 0$. -/
theorem zero_equal_sign_discrepancy {ε v w : EuclideanSpace ℝ ι} (h : ⟪ε - v, w⟫ ≠ 0) :
    deriv (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) 0 = -2 * ⟪ε - v, w⟫ ∧
      deriv (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) 0 ≠ 2 * ⟪ε - v, w⟫ := by
  have hquad : (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) =
      fun s : ℝ ↦ ‖ε - v‖ ^ 2 - (2 * ⟪ε - v, w⟫) * s + s ^ 2 * ‖w‖ ^ 2 := by
    funext s
    have hsub : ε - (v + s • w) = (ε - v) - s • w := sub_add_eq_sub_sub _ _ _
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right]
    ring
  have hderiv : HasDerivAt (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) (-2 * ⟪ε - v, w⟫) 0 := by
    rw [hquad]
    have h1 : HasDerivAt (fun _ : ℝ ↦ ‖ε - v‖ ^ 2) 0 0 := hasDerivAt_const 0 _
    have h2 : HasDerivAt (fun s : ℝ ↦ (2 * ⟪ε - v, w⟫) * s) ((2 * ⟪ε - v, w⟫) * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul _
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖w‖ ^ 2)
        (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * ‖w‖ ^ 2) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    refine ((h1.sub h2).add h3).congr_deriv ?_
    ring
  refine ⟨hderiv.deriv, ?_⟩
  rw [hderiv.deriv]
  intro heq
  apply h
  linarith

omit [DecidableEq ι] in
/-- Non-vacuity witness for `zero_equal_sign_discrepancy` on any nonempty coordinate index type. -/
theorem exists_zero_equal_sign_discrepancy [Nonempty ι] :
    ∃ ε v w : EuclideanSpace ℝ ι,
      ⟪ε - v, w⟫ ≠ 0 ∧
        deriv (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) 0 = -2 * ⟪ε - v, w⟫ ∧
        deriv (fun s : ℝ ↦ ‖ε - (v + s • w)‖ ^ 2) 0 ≠ 2 * ⟪ε - v, w⟫ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
  have hw : ⟪w - 0, w⟫ ≠ 0 := by
    rw [sub_zero, real_inner_self_eq_norm_sq, ne_eq, sq_eq_zero_iff, norm_eq_zero]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
    simp [w] at h0
  exact ⟨w, 0, w, hw, zero_equal_sign_discrepancy hw⟩

/-- Functional-level sign discrepancy for Equation (2.2) (`\label{zero_equal}`): whenever the
variational pairing $\int \langle g_f, h \rangle \ne 0$, the exact derivative $F_h'(0) =
-2 \int \langle g_f, h \rangle$ differs from the printed $+2 \int \langle g_f, h \rangle$. -/
theorem globalPerturbationLoss_sign_discrepancy {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume)
    {f h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hint0 : Integrable (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (f xₜ)) volume)
    (hint1 : Integrable (fun xₜ ↦ ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) volume)
    (hint2 : Integrable (fun xₜ ↦ marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) volume)
    (hne : (∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫) ≠ 0) :
    deriv (globalPerturbationLoss αBar q₀ f h) 0 ≠
      2 * ∫ xₜ, ⟪variationalResidual αBar q₀ f xₜ, h xₜ⟫ := by
  rw [(hasDerivAt_globalPerturbationLoss_zero hα₀ hα₁ hq₀ hint0 hint1 hint2).deriv]
  intro heq
  apply hne
  linarith

/-! ### 3. Variational Proof of Theorem 1.1 (`\label{main}`) -/

private lemma integrable_variationalResidual_of_ddpmNoiseLossENNReal_lt_top {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f)
    (hfin : ddpmNoiseLossENNReal αBar q₀ f < ⊤) :
    Integrable (variationalResidual αBar q₀ f) volume := by
  have hint_sq :=
    integrable_sq_norm_sub_mul_jointPDF_of_ddpmNoiseLossENNReal_lt_top
      hα₀ hα₁ hq₀_int hq₀_nn hf hfin
  have hint_j := integrable_jointPDF_prod hα₀ hα₁ hq₀_int hq₀_nn
  let F : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    Function.uncurry fun x₀ xₜ ↦ jointPDF αBar q₀ xₜ x₀ • (forwardNoise αBar xₜ x₀ - f xₜ)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have hnoise : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        forwardNoise αBar p.2 p.1 - f p.2) :=
      ((measurable_forwardNoise_uncurry αBar).comp measurable_swap).sub (hf.comp measurable_snd)
    have hjoint : AEStronglyMeasurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        jointPDF αBar q₀ p.2 p.1) (volume.prod volume) := by
      have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          jointPDF αBar q₀ p.2 p.1) =
          fun p ↦ forwardTransitionPDF αBar p.2 p.1 * q₀ p.1 := by
        funext p
        exact jointPDF_def αBar q₀ p.2 p.1
      rw [hfun]
      exact ((measurable_forwardTransitionPDF_uncurry hα₀ hα₁).comp
        measurable_swap).aestronglyMeasurable.mul hq₀_int.aestronglyMeasurable.comp_fst
    exact hjoint.smul hnoise.aestronglyMeasurable
  let B : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    Function.uncurry fun x₀ xₜ ↦
      (1 / 2 : ℝ) * (‖forwardNoise αBar xₜ x₀ - f xₜ‖ ^ 2 * jointPDF αBar q₀ xₜ x₀ +
        jointPDF αBar q₀ xₜ x₀)
  have hB_int : Integrable B (volume.prod volume) := by
    have hint_j_swap : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        jointPDF αBar q₀ p.2 p.1) (volume.prod volume) :=
      hint_j.swap
    exact (hint_sq.add hint_j_swap).const_mul (1 / 2 : ℝ)
  have hF_int : Integrable F (volume.prod volume) := by
    refine hB_int.mono' hF_meas (ae_of_all _ fun p ↦ ?_)
    have hj_nn : 0 ≤ jointPDF αBar q₀ p.2 p.1 := jointPDF_nonneg αBar hq₀_nn p.2 p.1
    change ‖jointPDF αBar q₀ p.2 p.1 • (forwardNoise αBar p.2 p.1 - f p.2)‖ ≤
      (1 / 2 : ℝ) * (‖forwardNoise αBar p.2 p.1 - f p.2‖ ^ 2 * jointPDF αBar q₀ p.2 p.1 +
        jointPDF αBar q₀ p.2 p.1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hj_nn]
    have h1 : ‖forwardNoise αBar p.2 p.1 - f p.2‖ ≤
        (1 / 2 : ℝ) * (‖forwardNoise αBar p.2 p.1 - f p.2‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg (‖forwardNoise αBar p.2 p.1 - f p.2‖ - 1)]
    calc jointPDF αBar q₀ p.2 p.1 * ‖forwardNoise αBar p.2 p.1 - f p.2‖
        ≤ jointPDF αBar q₀ p.2 p.1 *
            ((1 / 2 : ℝ) * (‖forwardNoise αBar p.2 p.1 - f p.2‖ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h1 hj_nn
      _ = (1 / 2 : ℝ) * (‖forwardNoise αBar p.2 p.1 - f p.2‖ ^ 2 * jointPDF αBar q₀ p.2 p.1 +
            jointPDF αBar q₀ p.2 p.1) := by ring
  exact hF_int.integral_prod_right

private lemma theorem_main_ae_of_smooth_perturbations {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf_meas : Measurable fStar)
    (hf_le_zero : ddpmNoiseLossENNReal αBar q₀ fStar ≤ ddpmNoiseLossENNReal αBar q₀ 0)
    (hf_pert : ∀ (g : EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι) (s : ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
      ddpmNoiseLossENNReal αBar q₀ fStar ≤
        ddpmNoiseLossENNReal αBar q₀ (fun xₜ ↦ fStar xₜ + s • (g xₜ • w))) :
    fStar =ᵐ[volume] posteriorNoiseExpectation αBar q₀ := by
  have hfin : ddpmNoiseLossENNReal αBar q₀ fStar < ⊤ :=
    hf_le_zero.trans_lt (ddpmNoiseLossENNReal_zero_lt_top αBar hq₀_int hq₀_nn)
  have hint_prod :=
    integrable_sq_norm_sub_mul_jointPDF_of_ddpmNoiseLossENNReal_lt_top
      hα₀ hα₁ hq₀_int hq₀_nn hf_meas hfin
  have hint0 : Integrable (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (fStar xₜ)) volume :=
    hint_prod.integral_prod_right
  have hres_int : Integrable (variationalResidual αBar q₀ fStar) volume :=
    integrable_variationalResidual_of_ddpmNoiseLossENNReal_lt_top
      hα₀ hα₁ hq₀_int hq₀_nn hf_meas hfin
  have hpair_zero : ∀ (w : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) g → HasCompactSupport g →
      ∫ xₜ, g xₜ • ⟪variationalResidual αBar q₀ fStar xₜ, w⟫ = 0 := by
    intro w g hg_cd hg_supp
    let h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun xₜ ↦ g xₜ • w
    have hh_cont : Continuous h := hg_cd.continuous.smul continuous_const
    have hh_supp : HasCompactSupport h := hg_supp.smul_right
    obtain ⟨C, hC⟩ := hh_cont.bounded_above_of_compact_support hh_supp
    have hint1 : Integrable (fun xₜ ↦ ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫) volume := by
      have hm : AEStronglyMeasurable
          (fun xₜ ↦ ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫) volume :=
        hres_int.aestronglyMeasurable.inner hh_cont.aestronglyMeasurable
      refine (hres_int.norm.const_mul C).mono' hm (ae_of_all _ fun xₜ ↦ ?_)
      rw [Real.norm_eq_abs]
      calc |⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫|
          ≤ ‖variationalResidual αBar q₀ fStar xₜ‖ * ‖h xₜ‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖variationalResidual αBar q₀ fStar xₜ‖ * C :=
          mul_le_mul_of_nonneg_left (hC xₜ) (norm_nonneg _)
        _ = C * ‖variationalResidual αBar q₀ fStar xₜ‖ := mul_comm _ _
    have hint2 : Integrable (fun xₜ ↦ marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) volume := by
      have hm : AEStronglyMeasurable (fun xₜ ↦ marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) volume :=
        ((continuous_marginalPDF hα₀ hα₁ hq₀_int).aestronglyMeasurable).mul
          ((hh_cont.norm.pow 2).aestronglyMeasurable)
      have hmarg_int := integrable_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn
      refine (hmarg_int.const_mul (C ^ 2)).mono' hm (ae_of_all _ fun xₜ ↦ ?_)
      have hmarg_nn := marginalPDF_nonneg αBar hq₀_nn xₜ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hmarg_nn (sq_nonneg _))]
      have hsq_le : ‖h xₜ‖ ^ 2 ≤ C ^ 2 := by
        have hx := hC xₜ
        nlinarith [norm_nonneg (h xₜ)]
      calc marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2
          ≤ marginalPDF αBar q₀ xₜ * C ^ 2 := mul_le_mul_of_nonneg_left hsq_le hmarg_nn
        _ = C ^ 2 * marginalPDF αBar q₀ xₜ := mul_comm _ _
    have hloss_eq : ∀ s : ℝ,
        ddpmNoiseLossENNReal αBar q₀ (fun xₜ ↦ fStar xₜ + s • h xₜ) =
          ENNReal.ofReal (globalPerturbationLoss αBar q₀ fStar h s) := by
      intro s
      have hf_s_meas : Measurable (fun xₜ ↦ fStar xₜ + s • h xₜ) :=
        hf_meas.add (hh_cont.measurable.const_smul s)
      have hcond_eq : (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (fStar xₜ + s • h xₜ)) =
          fun xₜ ↦ (conditionalPointwiseLoss αBar q₀ xₜ (fStar xₜ) -
            2 * s * ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫) +
            s ^ 2 * (marginalPDF αBar q₀ xₜ * ‖h xₜ‖ ^ 2) := by
        funext xₜ
        exact conditionalPerturbationLoss_eq_quadratic hα₀ hα₁ hq₀_int fStar h xₜ s
      have hcond_int : Integrable
          (fun xₜ ↦ conditionalPointwiseLoss αBar q₀ xₜ (fStar xₜ + s • h xₜ)) volume := by
        rw [hcond_eq]
        have h1s : Integrable
            (fun xₜ ↦ 2 * s * ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫) volume := by
          simpa [mul_assoc] using hint1.const_mul (2 * s)
        exact (hint0.sub h1s).add (hint2.const_mul (s ^ 2))
      rw [ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal hα₀ hα₁ q₀ hf_s_meas,
        ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss
          hα₀ hα₁ hq₀_int hq₀_nn hf_s_meas,
        globalPerturbationLoss_def,
        ← ofReal_integral_eq_lintegral_ofReal hcond_int
          (ae_of_all _ fun xₜ ↦ conditionalPointwiseLoss_nonneg αBar hq₀_nn xₜ _)]
      rfl
    have hmin_real : ∀ s : ℝ,
        globalPerturbationLoss αBar q₀ fStar h 0 ≤ globalPerturbationLoss αBar q₀ fStar h s := by
      intro s
      have hle := hf_pert g w s hg_cd hg_supp
      have h0 : (fun xₜ ↦ fStar xₜ + (0 : ℝ) • h xₜ) = fStar := by
        funext xₜ; simp
      have h0_eq : ddpmNoiseLossENNReal αBar q₀ fStar =
          ENNReal.ofReal (globalPerturbationLoss αBar q₀ fStar h 0) := by
        have hs0 := hloss_eq 0
        rwa [h0] at hs0
      rw [h0_eq, hloss_eq s] at hle
      have hrhs_nn : 0 ≤ globalPerturbationLoss αBar q₀ fStar h s :=
        integral_nonneg fun xₜ ↦ conditionalPointwiseLoss_nonneg αBar hq₀_nn xₜ _
      exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle
    have hlocal : IsLocalMin (globalPerturbationLoss αBar q₀ fStar h) 0 :=
      Filter.Eventually.of_forall hmin_real
    have hderiv0 := hlocal.hasDerivAt_eq_zero
      (hasDerivAt_globalPerturbationLoss_zero hα₀ hα₁ hq₀_int hint0 hint1 hint2)
    have hint_zero : ∫ xₜ, ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫ = 0 := by
      linarith
    have heq_integrand : (fun xₜ ↦ g xₜ • ⟪variationalResidual αBar q₀ fStar xₜ, w⟫) =
        fun xₜ ↦ ⟪variationalResidual αBar q₀ fStar xₜ, h xₜ⟫ := by
      funext xₜ
      simp only [h, real_inner_smul_right, smul_eq_mul]
    rw [heq_integrand, hint_zero]
  have hw_ae : ∀ w : EuclideanSpace ℝ ι,
      ∀ᵐ xₜ ∂volume, ⟪variationalResidual αBar q₀ fStar xₜ, w⟫ = 0 := by
    intro w
    have hint_w : Integrable (fun xₜ ↦ ⟪variationalResidual αBar q₀ fStar xₜ, w⟫) volume :=
      (innerSL ℝ w).integrable_comp hres_int |>.congr
        (ae_of_all _ fun xₜ ↦ by simp [innerSL_apply_apply, real_inner_comm])
    exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hint_w.locallyIntegrable
      fun g hg_cd hg_supp ↦ hpair_zero w g hg_cd hg_supp
  have hbasis_ae : ∀ᵐ xₜ ∂volume,
      ∀ i : ι, ⟪variationalResidual αBar q₀ fStar xₜ, EuclideanSpace.single i (1 : ℝ)⟫ = 0 :=
    ae_all_iff.mpr fun i ↦ hw_ae (EuclideanSpace.single i (1 : ℝ))
  filter_upwards [hbasis_ae] with xₜ hxₜ
  have hres_zero : variationalResidual αBar q₀ fStar xₜ = 0 := by
    refine PiLp.ext fun i ↦ ?_
    simpa [EuclideanSpace.inner_single_right] using hxₜ i
  exact (variationalResidual_eq_zero_iff hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos fStar xₜ).mp hres_zero

/-- **Theorem 1.1** (`\label{main}`, Section 1 lines 229–231 & Section 2 lines 273–305),
measurable minimizer version: any measurable minimizer $f_*$ of the DDPM noise-prediction
objective agrees Lebesgue-almost everywhere with `posteriorNoiseExpectation αBar q₀`:
$$f_*({\bf x}_t) =
\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,
d{\bf x}_0 \quad \text{a.e.}$$ -/
theorem theorem_main_ae {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : IsDDPMNoiseMinimizer αBar q₀ fStar) :
    fStar =ᵐ[volume] posteriorNoiseExpectation αBar q₀ := by
  refine theorem_main_ae_of_smooth_perturbations hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hfStar.1
    (hfStar.2 0 measurable_zero) ?_
  intro g w s hg_cd _hg_supp
  exact hfStar.2 _ (hfStar.1.add ((hg_cd.continuous.smul continuous_const).measurable.const_smul s))

/-- **Theorem 1.1** (`\label{main}`, Section 1 lines 229–231 & Section 2 lines 273–305),
continuous minimizer version: any continuous minimizer $f_*$ of the DDPM noise-prediction
objective equals `posteriorNoiseExpectation αBar q₀` everywhere:
$$f_*({\bf x}_t) =
\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0 \mid {\bf x}_t)\,
d{\bf x}_0.$$ -/
theorem theorem_main_continuous {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : IsContinuousDDPMNoiseMinimizer αBar q₀ fStar) (xₜ : EuclideanSpace ℝ ι) :
    fStar xₜ = posteriorNoiseExpectation αBar q₀ xₜ := by
  have hae : fStar =ᵐ[volume] posteriorNoiseExpectation αBar q₀ := by
    refine theorem_main_ae_of_smooth_perturbations hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos
      hfStar.1.measurable (hfStar.2 0 continuous_zero) ?_
    intro g w s hg_cd _hg_supp
    exact hfStar.2 _ (hfStar.1.add ((hg_cd.continuous.smul continuous_const).const_smul s))
  exact congrFun ((Continuous.ae_eq_iff_eq volume hfStar.1
    (continuous_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos)).mp hae) xₜ

/-- Pointwise Pythagorean decomposition of the conditional quadratic risk at ${\bf x}_t$:
$$\mathcal{R}({\bf x}_t, v) =
\mathcal{R}({\bf x}_t, \mathrm{posteriorNoiseExpectation}({\bf x}_t)) +
q({\bf x}_t)\,\left\|\mathrm{posteriorNoiseExpectation}({\bf x}_t) - v\right\|^2.$$ -/
theorem conditionalPointwiseLoss_eq_min_add_sq_norm {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ v : EuclideanSpace ℝ ι) :
    conditionalPointwiseLoss αBar q₀ xₜ v =
      conditionalPointwiseLoss αBar q₀ xₜ (posteriorNoiseExpectation αBar q₀ xₜ) +
        marginalPDF αBar q₀ xₜ * ‖posteriorNoiseExpectation αBar q₀ xₜ - v‖ ^ 2 := by
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := posteriorNoiseExpectation αBar q₀
  let h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y ↦ v - posteriorNoiseExpectation αBar q₀ y
  have hpert := conditionalPerturbationLoss_eq_quadratic hα₀ hα₁ hq₀_int f h xₜ 1
  simp only [conditionalPerturbationLoss_def, f, h, one_smul, add_sub_cancel,
    variationalResidual_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ,
    inner_zero_left, mul_zero, sub_zero, one_pow, one_mul] at hpert
  rw [norm_sub_rev (posteriorNoiseExpectation αBar q₀ xₜ) v]
  exact hpert

/-- Pointwise optimality of `posteriorNoiseExpectation` at every ${\bf x}_t$, with strict
uniqueness. -/
theorem conditionalPointwiseLoss_posteriorNoiseExpectation_le {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ v : EuclideanSpace ℝ ι) :
    conditionalPointwiseLoss αBar q₀ xₜ (posteriorNoiseExpectation αBar q₀ xₜ) ≤
      conditionalPointwiseLoss αBar q₀ xₜ v ∧
      (conditionalPointwiseLoss αBar q₀ xₜ v =
        conditionalPointwiseLoss αBar q₀ xₜ (posteriorNoiseExpectation αBar q₀ xₜ) ↔
          v = posteriorNoiseExpectation αBar q₀ xₜ) := by
  have hm_pos : 0 < marginalPDF αBar q₀ xₜ :=
    marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ
  rw [conditionalPointwiseLoss_eq_min_add_sq_norm hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ v]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hm_pos.le (sq_nonneg _)), ?_⟩
  rw [add_eq_left, mul_eq_zero, or_iff_right hm_pos.ne', sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm]

/-- Global minimization of `ddpmNoiseLossENNReal` by `posteriorNoiseExpectation` over all
measurable predictors $f$ (without extra integrability assumptions). -/
theorem ddpmNoiseLossENNReal_posteriorNoiseExpectation_le {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    ddpmNoiseLossENNReal αBar q₀ (posteriorNoiseExpectation αBar q₀) ≤
      ddpmNoiseLossENNReal αBar q₀ f := by
  have hmeas_min := measurable_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos
  rw [ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal hα₀ hα₁ q₀ hmeas_min,
    ddpmNoiseLossENNReal_eq_ddpmTransitionLossENNReal hα₀ hα₁ q₀ hf,
    ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss hα₀ hα₁ hq₀_int hq₀_nn
      hmeas_min,
    ddpmTransitionLossENNReal_eq_lintegral_conditionalPointwiseLoss hα₀ hα₁ hq₀_int hq₀_nn hf]
  refine lintegral_mono fun xₜ ↦ ENNReal.ofReal_le_ofReal ?_
  exact (conditionalPointwiseLoss_posteriorNoiseExpectation_le
    hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ (f xₜ)).1

/-- `posteriorNoiseExpectation αBar q₀` is a measurable DDPM noise minimizer. -/
theorem isDDPMNoiseMinimizer_posteriorNoiseExpectation {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    IsDDPMNoiseMinimizer αBar q₀ (posteriorNoiseExpectation αBar q₀) :=
  ⟨measurable_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    fun _ hf ↦ ddpmNoiseLossENNReal_posteriorNoiseExpectation_le hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hf⟩

/-- `posteriorNoiseExpectation αBar q₀` is a continuous DDPM noise minimizer. -/
theorem isContinuousDDPMNoiseMinimizer_posteriorNoiseExpectation {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    IsContinuousDDPMNoiseMinimizer αBar q₀ (posteriorNoiseExpectation αBar q₀) :=
  ⟨continuous_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    fun _ hf ↦ ddpmNoiseLossENNReal_posteriorNoiseExpectation_le hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos
      hf.measurable⟩

/-- **Theorem 1.1** (`\label{main}`), existence and uniqueness among continuous predictors: there
exists a unique continuous DDPM noise minimizer $f_*$, namely
`posteriorNoiseExpectation αBar q₀`. -/
theorem existsUnique_isContinuousDDPMNoiseMinimizer {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀) :
    ∃! fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
      IsContinuousDDPMNoiseMinimizer αBar q₀ fStar :=
  ⟨posteriorNoiseExpectation αBar q₀,
    isContinuousDDPMNoiseMinimizer_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    fun _ hfStar ↦ funext (theorem_main_continuous hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hfStar)⟩

/-- Multi-timestep DDPM formulation (Section 1, lines 215–226): for a noise schedule
$\bar\alpha_t \in (0, 1)$ indexed by $t \in \mathrm{Fin}\;T$ and a family of continuous minimizers
$\epsilon_\theta(\cdot, t) = f_*(\cdot, t)$, each timestep satisfies Theorem 1.1 individually. -/
theorem theorem_main_schedule {T : ℕ} {αBar : Fin T → ℝ} (hα : ∀ t, 0 < αBar t ∧ αBar t < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : Fin T → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : ∀ t, IsContinuousDDPMNoiseMinimizer (αBar t) q₀ (fStar t))
    (t : Fin T) (xₜ : EuclideanSpace ℝ ι) :
    fStar t xₜ = posteriorNoiseExpectation (αBar t) q₀ xₜ :=
  theorem_main_continuous (hα t).1 (hα t).2 hq₀_int hq₀_nn hq₀_pos (hfStar t) xₜ

end NoiseObjective

end

end Papers.arxiv_2507_04203
