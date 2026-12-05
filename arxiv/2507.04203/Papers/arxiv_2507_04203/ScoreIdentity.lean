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

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Papers.arxiv_2507_04203.NoisePredictor

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Density

/-!
# Fundamental Score Identity via Differentiation Under the Integral Sign (Corollary 1.2)

This module formalizes the proof of **Corollary 1.2** (`\label{cor}`) and the fundamental score
identity **Equation (1.1)** (`\label{fundam_equality}`) of KiHyun Yun, *"An explicit formulation
of the learned noise predictor $\epsilon_{\theta}({\bf x}_t, t)$ via the forward-process noise
$\epsilon_{t}$ in denoising diffusion probabilistic models (DDPMs)"* (`arXiv:2507.04203v1`),
both for `posteriorNoiseExpectation` and end-to-end for any DDPM noise minimizer $f_*$ satisfying
`IsContinuousDDPMNoiseMinimizer` or `IsDDPMNoiseMinimizer`, together with full intended-domain
non-vacuity verification on a 2-dimensional standard Gaussian DDPM.

## Main declarations

- `Papers.«arxiv-2507.04203».hasGradientAt_marginalPDF`,
  `Papers.«arxiv-2507.04203».gradient_marginalPDF`,
  `Papers.«arxiv-2507.04203».marginalPDF_smul_posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient`:
  differentiation under the integral sign for $\nabla_{{\bf x}_t} q({\bf x}_t)$ and the
  marginal-gradient identity (Section 1, lines 261–267).
- `Papers.«arxiv-2507.04203».hasGradientAt_log_marginalPDF`,
  `Papers.«arxiv-2507.04203».gradient_log_marginalPDF`,
  `Papers.«arxiv-2507.04203».posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient_log_marginalPDF`:
  score identity for `posteriorNoiseExpectation`.
- `Papers.«arxiv-2507.04203».hasGradientAt_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer`,
  `Papers.«arxiv-2507.04203».gradient_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer`,
  `Papers.«arxiv-2507.04203».gradient_log_marginalPDF_ae_of_isDDPMNoiseMinimizer`,
  `Papers.«arxiv-2507.04203».corollary_cor_schedule`: **Corollary 1.2** (`\label{cor}`) and
  Fundamental Equality (1.1) (`\label{fundam_equality}`, lines 208, 239–241, 268) for any
  DDPM minimizer $f_*$.
- `Papers.«arxiv-2507.04203».stdGaussianDataPDF2D`,
  `Papers.«arxiv-2507.04203».nonvacuity_gaussianDDPM_2D`: joint non-vacuity verification on
  `EuclideanSpace ℝ (Fin 2)` with standard Gaussian initial data density
  $q_0 = \mathcal{N}({\bf 0}, \mathbb{I})$ and schedule parameter $\bar\alpha_t = 1/2 \in (0, 1)$.

## Source correspondence

- `noise_predictor_2.tex` (`arXiv:2507.04203v1`):
  - Section 1, lines 260–267: `hasGradientAt_jointPDF`,
    `smul_gradient_forwardTransitionPDF_eq`, `hasGradientAt_marginalPDF`,
    `gradient_marginalPDF`, `gradient_marginalPDF_eq_neg_inv_sqrt_smul_integral`,
    `marginalPDF_smul_posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient`.
  - Equation (1.1) (`\label{fundam_equality}`, line 208) & Corollary 1.2 (`\label{cor}`,
    lines 239–241, 268): `hasGradientAt_log_marginalPDF`, `gradient_log_marginalPDF`,
    `posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient_log_marginalPDF`,
    `hasGradientAt_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer`,
    `gradient_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer`,
    `gradient_log_marginalPDF_ae_of_isDDPMNoiseMinimizer`, `corollary_cor_schedule`.
-/

public section

namespace Papers.arxiv_2507_04203

open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter
open scoped ENNReal NNReal RealInnerProductSpace Gradient Topology

noncomputable section

section ScoreDerivation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### 1. Differentiation Under the Integral Sign and Corollary 1.2 (`\label{cor}`) -/

/-- `HasGradientAt` formula for the joint density ${\bf x}_t \mapsto q({\bf x}_t, {\bf x}_0)$:
$$\nabla_{{\bf x}_t} q({\bf x}_t, {\bf x}_0) =
q({\bf x}_0)\,\nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0).$$ -/
theorem hasGradientAt_jointPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ jointPDF αBar q₀ y x₀)
      (q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) xₜ := by
  have hmul : HasDerivAt (fun r : ℝ ↦ r * q₀ x₀) (q₀ x₀) (forwardTransitionPDF αBar xₜ x₀) := by
    have hid := (hasDerivAt_id (forwardTransitionPDF αBar xₜ x₀)).mul_const (q₀ x₀)
    rwa [one_mul] at hid
  have hgrad : HasGradientAt (fun y ↦ forwardTransitionPDF αBar y x₀)
      (∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) xₜ := by
    rw [gradient_forwardTransitionPDF hα₀ hα₁ xₜ x₀]
    exact hasGradientAt_forwardTransitionPDF hα₀ hα₁ xₜ x₀
  have hfun : (fun y ↦ forwardTransitionPDF αBar y x₀ * q₀ x₀) =
      fun y ↦ jointPDF αBar q₀ y x₀ := by
    funext y
    exact (jointPDF_def αBar q₀ y x₀).symm
  have hcomp := hmul.comp_hasGradientAt (g := fun y ↦ forwardTransitionPDF αBar y x₀) hgrad
  change HasGradientAt (fun y ↦ forwardTransitionPDF αBar y x₀ * q₀ x₀)
    (q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) xₜ at hcomp
  rwa [hfun] at hcomp

/-- Expression of the spatial gradient of the joint density in terms of `forwardNoise`:
$$q({\bf x}_0)\,\nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0) =
-(\sqrt{1 - \bar\alpha_t})^{-1} q({\bf x}_t, {\bf x}_0)\,\epsilon_t({\bf x}_t \mid {\bf x}_0).$$ -/
theorem smul_gradient_forwardTransitionPDF_eq {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (q₀ : EuclideanSpace ℝ ι → ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ =
      -(√(1 - αBar))⁻¹ • (jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) := by
  rw [gradient_forwardTransitionPDF hα₀ hα₁, jointPDF_def, smul_smul, smul_smul]
  congr 1
  ring

/-- Bochner integrability of ${\bf x}_0 \mapsto q({\bf x}_0)\,\nabla_{{\bf x}_t} q({\bf x}_t \mid
{\bf x}_0)$ for $\bar\alpha_t \in (0, 1)$ and integrable $q_0$. -/
theorem integrable_smul_gradient_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    Integrable (fun x₀ ↦ q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) volume := by
  have hfun : (fun x₀ ↦ q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) =
      fun x₀ ↦ (-(√(1 - αBar))⁻¹) • (jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀) :=
    funext (smul_gradient_forwardTransitionPDF_eq hα₀ hα₁ q₀ xₜ)
  rw [hfun]
  exact (integrable_jointPDF_smul_forwardNoise hα₀ hα₁ hq₀ xₜ).smul (-(√(1 - αBar))⁻¹)

/-- Differentiation under the integral sign for the marginal density $q({\bf x}_t)$
(Section 1, lines 263–266):
$$\nabla_{{\bf x}_t} q({\bf x}_t) =
\int_{\Omega({\bf x}_0)} \nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_0)\,
d{\bf x}_0.$$ -/
theorem hasGradientAt_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    HasGradientAt (marginalPDF αBar q₀)
      (∫ x₀, q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) xₜ := by
  have hmarg : marginalPDF αBar q₀ = fun y ↦ ∫ x₀, jointPDF αBar q₀ y x₀ :=
    funext (marginalPDF_def αBar q₀)
  rw [hmarg, hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (toDual ℝ (EuclideanSpace ℝ ι)).toContinuousLinearEquiv.toContinuousLinearMap
  let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y x₀ ↦ q₀ x₀ • ∇ (fun z ↦ forwardTransitionPDF αBar z x₀) y
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun y x₀ ↦ L (g y x₀)
  let bound : EuclideanSpace ℝ ι → ℝ :=
    fun x₀ ↦ ((√(1 - αBar))⁻¹ * forwardNormalizingConst ι αBar) * ‖q₀ x₀‖
  have hg_int : Integrable (g xₜ) volume :=
    integrable_smul_gradient_forwardTransitionPDF hα₀ hα₁ hq₀ xₜ
  have hFDeriv : HasFDerivAt (fun y ↦ ∫ x₀, jointPDF αBar q₀ y x₀) (∫ x₀, F' xₜ x₀) xₜ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F := jointPDF αBar q₀) (F' := F') (bound := bound) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun y ↦ (integrable_jointPDF hα₀ hα₁ hq₀ y).aestronglyMeasurable
    · exact integrable_jointPDF hα₀ hα₁ hq₀ xₜ
    · exact (L.integrable_comp hg_int).aestronglyMeasurable
    · refine ae_of_all _ fun x₀ y _ ↦ ?_
      change ‖(toDual ℝ (EuclideanSpace ℝ ι)) (g y x₀)‖ ≤ bound x₀
      rw [LinearIsometryEquiv.norm_map, norm_smul, mul_comm ‖q₀ x₀‖]
      exact mul_le_mul_of_nonneg_right (norm_gradient_forwardTransitionPDF_le hα₀ hα₁ y x₀)
        (norm_nonneg _)
    · exact hq₀.norm.const_mul ((√(1 - αBar))⁻¹ * forwardNormalizingConst ι αBar)
    · refine ae_of_all _ fun x₀ y _ ↦ ?_
      exact (hasGradientAt_jointPDF hα₀ hα₁ q₀ y x₀).hasFDerivAt
  have hcomm : (∫ x₀, F' xₜ x₀) = (toDual ℝ (EuclideanSpace ℝ ι)) (∫ x₀, g xₜ x₀) :=
    L.integral_comp_comm hg_int
  rw [← hcomm]
  exact hFDeriv

/-- Gradient formula for the marginal density $q({\bf x}_t)$ via differentiation under the
integral sign (Section 1, lines 263–266). -/
theorem gradient_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    ∇ (marginalPDF αBar q₀) xₜ =
      ∫ x₀, q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ :=
  (hasGradientAt_marginalPDF hα₀ hα₁ hq₀ xₜ).gradient

/-- Expression of $\nabla_{{\bf x}_t} q({\bf x}_t)$ in terms of the joint-density weighted forward
noise (Section 1, lines 261–267):
$$\nabla_{{\bf x}_t} q({\bf x}_t) =
-\frac{1}{\sqrt{1 - \bar\alpha_t}}
\int_{\Omega({\bf x}_0)} \epsilon_t({\bf x}_t \mid {\bf x}_0)\,q({\bf x}_t, {\bf x}_0)\,
d{\bf x}_0.$$ -/
theorem gradient_marginalPDF_eq_neg_inv_sqrt_smul_integral {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀ : Integrable q₀ volume) (xₜ : EuclideanSpace ℝ ι) :
    ∇ (marginalPDF αBar q₀) xₜ =
      -(√(1 - αBar))⁻¹ • ∫ x₀, jointPDF αBar q₀ xₜ x₀ • forwardNoise αBar xₜ x₀ := by
  rw [gradient_marginalPDF hα₀ hα₁ hq₀, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
  exact smul_gradient_forwardTransitionPDF_eq hα₀ hα₁ q₀ xₜ x₀

/-- Chain identity in the proof of Corollary 1.2 (Section 1, lines 261–267):
$$q({\bf x}_t)\,\mathrm{posteriorNoiseExpectation}({\bf x}_t) =
-\sqrt{1 - \bar\alpha_t}\,\nabla_{{\bf x}_t} q({\bf x}_t).$$ -/
theorem marginalPDF_smul_posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    marginalPDF αBar q₀ xₜ • posteriorNoiseExpectation αBar q₀ xₜ =
      -√(1 - αBar) • ∇ (marginalPDF αBar q₀) xₜ := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  rw [marginalPDF_smul_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    gradient_marginalPDF_eq_neg_inv_sqrt_smul_integral hα₀ hα₁ hq₀_int, smul_smul,
    neg_mul_neg, mul_inv_cancel₀ hpos.ne', one_smul]

/-- `HasGradientAt` form of the score identity for `posteriorNoiseExpectation`:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t) =
-\frac{1}{\sqrt{1 - \bar\alpha_t}}\,\mathrm{posteriorNoiseExpectation}(\bar\alpha_t, q_0,
{\bf x}_t).$$ -/
theorem hasGradientAt_log_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (marginalPDF αBar q₀ y))
      (-(√(1 - αBar))⁻¹ • posteriorNoiseExpectation αBar q₀ xₜ) xₜ := by
  have hm_pos : 0 < marginalPDF αBar q₀ xₜ :=
    marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ
  have hlog : HasDerivAt Real.log (marginalPDF αBar q₀ xₜ)⁻¹ (marginalPDF αBar q₀ xₜ) :=
    Real.hasDerivAt_log hm_pos.ne'
  have hcomp := hlog.comp_hasGradientAt (g := marginalPDF αBar q₀)
    (hasGradientAt_marginalPDF hα₀ hα₁ hq₀_int xₜ)
  have hvec : (marginalPDF αBar q₀ xₜ)⁻¹ •
      (∫ x₀, q₀ x₀ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ) =
      -(√(1 - αBar))⁻¹ • posteriorNoiseExpectation αBar q₀ xₜ := by
    rw [← gradient_marginalPDF hα₀ hα₁ hq₀_int,
      gradient_marginalPDF_eq_neg_inv_sqrt_smul_integral hα₀ hα₁ hq₀_int,
      posteriorNoiseExpectation_eq_inv_marginalPDF_smul, smul_comm]
  rwa [hvec] at hcomp

/-- Gradient score identity for `posteriorNoiseExpectation`:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t) =
-\frac{1}{\sqrt{1 - \bar\alpha_t}}\,\mathrm{posteriorNoiseExpectation}(\bar\alpha_t, q_0,
{\bf x}_t).$$ -/
theorem gradient_log_marginalPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ =
      -(√(1 - αBar))⁻¹ • posteriorNoiseExpectation αBar q₀ xₜ :=
  (hasGradientAt_log_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).gradient

/-- Penultimate line in the proof of Corollary 1.2 (Section 1, line 268) for
`posteriorNoiseExpectation`. -/
theorem posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient_log_marginalPDF {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    (xₜ : EuclideanSpace ℝ ι) :
    posteriorNoiseExpectation αBar q₀ xₜ =
      -√(1 - αBar) • ((marginalPDF αBar q₀ xₜ)⁻¹ • ∇ (marginalPDF αBar q₀) xₜ) ∧
      posteriorNoiseExpectation αBar q₀ xₜ =
        -√(1 - αBar) • ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  have hm_pos : marginalPDF αBar q₀ xₜ ≠ 0 :=
    (marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ).ne'
  have h1 : posteriorNoiseExpectation αBar q₀ xₜ =
      -√(1 - αBar) • ((marginalPDF αBar q₀ xₜ)⁻¹ • ∇ (marginalPDF αBar q₀) xₜ) := by
    rw [smul_comm, ← marginalPDF_smul_posteriorNoiseExpectation_eq_neg_sqrt_smul_gradient
      hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos, inv_smul_smul₀ hm_pos]
  have h2 : posteriorNoiseExpectation αBar q₀ xₜ =
      -√(1 - αBar) • ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ := by
    rw [gradient_log_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ hpos.ne', one_smul]
  exact ⟨h1, h2⟩

/-- `HasGradientAt` form of **Corollary 1.2** (`\label{cor}`) and Fundamental Equality (1.1)
(`\label{fundam_equality}`, lines 208, 239–241, 268) for any continuous DDPM minimizer $f_*$:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t) = -\frac{1}{\sqrt{1 - \bar\alpha_t}}\,f_*({\bf x}_t).$$ -/
theorem hasGradientAt_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : IsContinuousDDPMNoiseMinimizer αBar q₀ fStar) (xₜ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (marginalPDF αBar q₀ y))
      (-(√(1 - αBar))⁻¹ • fStar xₜ) xₜ := by
  rw [theorem_main_continuous hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hfStar xₜ]
  exact hasGradientAt_log_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ

/-- **Corollary 1.2** (`\label{cor}`) and Fundamental Equality (1.1) (`\label{fundam_equality}`,
lines 208, 239–241, 268) for any continuous DDPM minimizer $f_*$:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t) = -\frac{1}{\sqrt{1 - \bar\alpha_t}}\,f_*({\bf x}_t).$$ -/
theorem gradient_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : IsContinuousDDPMNoiseMinimizer αBar q₀ fStar) (xₜ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ =
      -(√(1 - αBar))⁻¹ • fStar xₜ :=
  (hasGradientAt_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer
    hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hfStar xₜ).gradient

/-- **Corollary 1.2** (`\label{cor}`) and Fundamental Equality (1.1) (`\label{fundam_equality}`)
almost everywhere for any measurable DDPM minimizer $f_*$. -/
theorem gradient_log_marginalPDF_ae_of_isDDPMNoiseMinimizer {αBar : ℝ}
    (hα₀ : 0 < αBar) (hα₁ : αBar < 1) {q₀ : EuclideanSpace ℝ ι → ℝ}
    (hq₀_int : Integrable q₀ volume) (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : IsDDPMNoiseMinimizer αBar q₀ fStar) :
    (fun xₜ ↦ ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ) =ᵐ[volume]
      fun xₜ ↦ -(√(1 - αBar))⁻¹ • fStar xₜ := by
  have hae := theorem_main_ae hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hfStar
  filter_upwards [hae] with xₜ hxₜ
  rw [gradient_log_marginalPDF hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ, hxₜ]

/-- Multi-timestep Corollary 1.2 (`\label{cor}`) and Equation (1.1) (`\label{fundam_equality}`)
along a schedule $\bar\alpha_t \in (0, 1)$, $t \in \mathrm{Fin}\;T$. -/
theorem corollary_cor_schedule {T : ℕ} {αBar : Fin T → ℝ} (hα : ∀ t, 0 < αBar t ∧ αBar t < 1)
    {q₀ : EuclideanSpace ℝ ι → ℝ} (hq₀_int : Integrable q₀ volume)
    (hq₀_nn : ∀ x₀, 0 ≤ q₀ x₀) (hq₀_pos : 0 < ∫ x₀, q₀ x₀)
    {fStar : Fin T → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hfStar : ∀ t, IsContinuousDDPMNoiseMinimizer (αBar t) q₀ (fStar t))
    (t : Fin T) (xₜ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (marginalPDF (αBar t) q₀ y)) xₜ =
      -(√(1 - αBar t))⁻¹ • fStar t xₜ :=
  gradient_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer
    (hα t).1 (hα t).2 hq₀_int hq₀_nn hq₀_pos (hfStar t) xₜ

end ScoreDerivation

/-! ### 2. Intended-Domain Non-Vacuity on 2D Standard Gaussian DDPM -/

section NonVacuity

/-- Canonical 2-dimensional standard Gaussian initial data density
$q_0({\bf x}_0) = \mathcal{N}({\bf x}_0 \mid {\bf 0}, \mathbb{I})$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def stdGaussianDataPDF2D (x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x₀

lemma stdGaussianDataPDF2D_def (x₀ : EuclideanSpace ℝ (Fin 2)) :
    stdGaussianDataPDF2D x₀ =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) x₀ := by
  rfl

/-- Nonnegativity of `stdGaussianDataPDF2D`. -/
theorem stdGaussianDataPDF2D_nonneg (x₀ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stdGaussianDataPDF2D x₀ :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1 x₀

/-- Measurability of `stdGaussianDataPDF2D`. -/
theorem measurable_stdGaussianDataPDF2D : Measurable stdGaussianDataPDF2D :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma stdGaussian_2D_eq_withDensity :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      volume.withDensity (fun x₀ ↦ ENNReal.ofReal (stdGaussianDataPDF2D x₀)) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0,
    TauCeti.Probability.multivariateGaussianPDF_def]
  rfl

/-- Integrability of `stdGaussianDataPDF2D`. -/
theorem integrable_stdGaussianDataPDF2D : Integrable stdGaussianDataPDF2D volume :=
  TauCeti.Probability.integrable_of_eq_withDensity stdGaussian_2D_eq_withDensity
    measurable_stdGaussianDataPDF2D.aemeasurable (ae_of_all _ stdGaussianDataPDF2D_nonneg)

/-- Normalization $\int q_0({\bf x}_0)\,d{\bf x}_0 = 1$ for `stdGaussianDataPDF2D`. -/
theorem integral_stdGaussianDataPDF2D : ∫ x₀, stdGaussianDataPDF2D x₀ = 1 := by
  have huniv :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).real Set.univ = 1 :=
    probReal_univ
  rw [stdGaussian_2D_eq_withDensity, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussianDataPDF2D
      (ae_of_all _ stdGaussianDataPDF2D_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg stdGaussianDataPDF2D_nonneg)] at huniv
  exact huniv

/-- Joint non-vacuity verification on `EuclideanSpace ℝ (Fin 2)` with initial data distribution
$q_0 = \mathcal{N}({\bf 0}, \mathbb{I})$ and schedule parameter $\bar\alpha_t = 1/2 \in (0, 1)$:
all standing hypotheses, probability measure properties, `argmin` minimization (Theorem 1.1),
unique continuous minimizer characterization, posterior kernel correspondence, and Corollary 1.2
score identity hold jointly without any unproved assumptions. -/
theorem nonvacuity_gaussianDDPM_2D :
    let q₀ := stdGaussianDataPDF2D
    let αBar : ℝ := 1 / 2
    let fStar := posteriorNoiseExpectation αBar q₀
    (0 < αBar ∧ αBar < 1) ∧
      IsProbabilityMeasure (dataMeasure q₀) ∧
      IsProbabilityMeasure (marginalMeasure αBar q₀) ∧
      ddpmNoiseLossENNReal αBar q₀ fStar < ⊤ ∧
      IsContinuousDDPMNoiseMinimizer αBar q₀ fStar ∧
      IsDDPMNoiseMinimizer αBar q₀ fStar ∧
      (∃! f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsContinuousDDPMNoiseMinimizer αBar q₀ f) ∧
      (∀ xₜ, 0 < marginalPDF αBar q₀ xₜ) ∧
      (∀ xₜ, ∇ (fun y ↦ Real.log (marginalPDF αBar q₀ y)) xₜ =
        -(√(1 - αBar))⁻¹ • fStar xₜ) ∧
      (let _ : IsFiniteMeasure (dataMeasure q₀) :=
        isFiniteMeasure_dataMeasure integrable_stdGaussianDataPDF2D stdGaussianDataPDF2D_nonneg
       fStar =ᵐ[volume]
         fun xₜ ↦ ∫ x₀, forwardNoise αBar xₜ x₀
           ∂(((forwardTransitionKernel αBar) † (dataMeasure q₀)) xₜ)) := by
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hq₀_int := integrable_stdGaussianDataPDF2D
  have hq₀_meas := measurable_stdGaussianDataPDF2D
  have hq₀_nn := stdGaussianDataPDF2D_nonneg
  have hq₀_one := integral_stdGaussianDataPDF2D
  have hq₀_pos : 0 < ∫ x₀, stdGaussianDataPDF2D x₀ := by
    rw [hq₀_one]
    exact zero_lt_one
  have hf_min := isContinuousDDPMNoiseMinimizer_posteriorNoiseExpectation
    hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos
  have hfin : ddpmNoiseLossENNReal (1 / 2 : ℝ) stdGaussianDataPDF2D
      (posteriorNoiseExpectation (1 / 2 : ℝ) stdGaussianDataPDF2D) < ⊤ :=
    (((isContinuousDDPMNoiseMinimizer_def _ _ _).mp hf_min).2 0 continuous_zero).trans_lt
      (ddpmNoiseLossENNReal_zero_lt_top (1 / 2 : ℝ) hq₀_int hq₀_nn)
  exact ⟨⟨hα₀, hα₁⟩,
    isProbabilityMeasure_dataMeasure hq₀_int hq₀_nn hq₀_one,
    isProbabilityMeasure_marginalMeasure (1 / 2 : ℝ) hq₀_int hq₀_nn hq₀_one,
    hfin,
    hf_min,
    isDDPMNoiseMinimizer_posteriorNoiseExpectation hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    existsUnique_isContinuousDDPMNoiseMinimizer hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos,
    fun xₜ ↦ marginalPDF_pos hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos xₜ,
    fun xₜ ↦ gradient_log_marginalPDF_of_isContinuousDDPMNoiseMinimizer
      hα₀ hα₁ hq₀_int hq₀_nn hq₀_pos hf_min xₜ,
    posteriorNoiseExpectation_ae_eq_integral_posterior
      hα₀ hα₁ hq₀_int hq₀_meas hq₀_nn hq₀_pos⟩

end NonVacuity

end

end Papers.arxiv_2507_04203
