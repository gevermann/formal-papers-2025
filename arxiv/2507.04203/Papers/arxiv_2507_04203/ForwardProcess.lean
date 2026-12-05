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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Kernel.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Forward Diffusion Process, Transition Kernel, and Conditional Score Identity

This module formalizes the forward diffusion process, conditional forward-process noise
$\epsilon_t({\bf x}_t \mid {\bf x}_0)$, Gaussian transition kernel $q({\bf x}_t \mid {\bf x}_0)$,
Equations (1.2)–(1.4), and uniform Gaussian kernel bounds from Section 1 of KiHyun Yun,
*"An explicit formulation of the learned noise predictor $\epsilon_{\theta}({\bf x}_t, t)$ via
the forward-process noise $\epsilon_{t}$ in denoising diffusion probabilistic models (DDPMs)"*
(`arXiv:2507.04203v1`).

## Main declarations

- `Papers.«arxiv-2507.04203».forwardSample`: forward diffusion synthesis
  ${\bf x}_t = \sqrt{\bar\alpha_t}\,{\bf x}_0 + \sqrt{1 - \bar\alpha_t}\,\epsilon_t$.
- `Papers.«arxiv-2507.04203».forwardNoise`: conditional forward-process noise
  $\epsilon_t({\bf x}_t \mid {\bf x}_0) = (\sqrt{1 - \bar\alpha_t})^{-1}
  ({\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0)$.
- `Papers.«arxiv-2507.04203».forwardTransitionLaw`,
  `Papers.«arxiv-2507.04203».forwardTransitionKernel`,
  `Papers.«arxiv-2507.04203».forwardTransitionPDF`: Gaussian conditional law, Markov kernel, and
  Lebesgue density $q({\bf x}_t \mid {\bf x}_0) = \mathcal{N}({\bf x}_t \mid
  \sqrt{\bar\alpha_t}\,{\bf x}_0, (1 - \bar\alpha_t)\mathbb{I})$.
- `Papers.«arxiv-2507.04203».map_forwardNoise_forwardTransitionLaw`: Equation (1.2)
  (`\label{step1-1}`) $\epsilon_t({\bf x}_t \mid {\bf x}_0) \sim \mathcal{N}({\bf 0}, \mathbb{I})$.
- `Papers.«arxiv-2507.04203».forwardTransitionPDF_eq_jacobian_mul_stdGaussianPDF`: Equation (1.3)
  (`\label{step1-2}`) with exact Jacobian factor $(1 - \bar\alpha_t)^{-d/2}$.
- `Papers.«arxiv-2507.04203».hasGradientAt_log_forwardTransitionPDF`,
  `Papers.«arxiv-2507.04203».gradient_log_forwardTransitionPDF`: Equation (1.4)
  (`\label{grad_log_q}`).
- `Papers.«arxiv-2507.04203».integral_sq_norm_stdGaussian`: second moment
  $\mathbb{E}_{\epsilon \sim \mathcal{N}({\bf 0}, \mathbb{I})}[\|\epsilon\|^2] = d$.

## Source correspondence

- `noise_predictor_2.tex` (`arXiv:2507.04203v1`):
  - Lines 215–217 & 245: `forwardSample`, `forwardNoise`, `forwardNoise_forwardSample`,
    `forwardSample_forwardNoise`.
  - Equation (1.2) (`\label{step1-1}`, lines 247–248): `map_forwardSample_stdGaussian`,
    `map_forwardNoise_forwardTransitionLaw`, `step1_1_printed_discrepancy`.
  - Equation (1.3) (`\label{step1-2}`, lines 249–253): `forwardTransitionPDF_eq_exp`,
    `forwardTransitionPDF_eq_jacobian_mul_stdGaussianPDF`, `step1_2_printed_discrepancy`.
  - Equation (1.4) (`\label{grad_log_q}`, lines 254–257):
    `hasGradientAt_log_forwardTransitionPDF`, `gradient_log_forwardTransitionPDF`,
    `hasGradientAt_forwardTransitionPDF`, `gradient_forwardTransitionPDF`.
-/

public section

namespace Papers.arxiv_2507_04203

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Gradient MatrixOrder

noncomputable section

/-! ### 1. Forward Diffusion Transformation and Conditional Noise -/

section ForwardTransform

variable {ι : Type*}

/-- Forward diffusion sample transformation
${\bf x}_t = \sqrt{\bar\alpha_t}\,{\bf x}_0 + \sqrt{1 - \bar\alpha_t}\,\epsilon_t$ on
`EuclideanSpace ℝ ι` for cumulative noise schedule parameter $\bar\alpha_t \in (0, 1)$. -/
def forwardSample (αBar : ℝ) (x₀ ε : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  √αBar • x₀ + √(1 - αBar) • ε

lemma forwardSample_def (αBar : ℝ) (x₀ ε : EuclideanSpace ℝ ι) :
    forwardSample αBar x₀ ε = √αBar • x₀ + √(1 - αBar) • ε := by rfl

@[simp, grind =]
theorem forwardSample_apply (αBar : ℝ) (x₀ ε : EuclideanSpace ℝ ι) (i : ι) :
    forwardSample αBar x₀ ε i = √αBar * x₀ i + √(1 - αBar) * ε i := by rfl

/-- Conditional forward-process noise
$\epsilon_t({\bf x}_t \mid {\bf x}_0) = (\sqrt{1 - \bar\alpha_t})^{-1}
({\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0)$ reconstructing $\epsilon_t$ from ${\bf x}_0$ and
${\bf x}_t$ for $\bar\alpha_t \in (0, 1)$. -/
def forwardNoise (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (√(1 - αBar))⁻¹ • (xₜ - √αBar • x₀)

lemma forwardNoise_def (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardNoise αBar xₜ x₀ = (√(1 - αBar))⁻¹ • (xₜ - √αBar • x₀) := by rfl

@[simp, grind =]
theorem forwardNoise_apply (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) (i : ι) :
    forwardNoise αBar xₜ x₀ i = (√(1 - αBar))⁻¹ * (xₜ i - √αBar * x₀ i) := by rfl

@[fun_prop]
theorem continuous_forwardSample [Finite ι] (αBar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Continuous (forwardSample αBar x₀) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : forwardSample αBar x₀ = fun ε ↦ √αBar • x₀ + √(1 - αBar) • ε :=
    funext (forwardSample_def αBar x₀)
  rw [hfun]
  fun_prop

@[fun_prop]
theorem continuous_forwardNoise_left [Finite ι] (αBar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    Continuous (fun xₜ ↦ forwardNoise αBar xₜ x₀) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : (fun xₜ ↦ forwardNoise αBar xₜ x₀) =
      fun xₜ ↦ (√(1 - αBar))⁻¹ • (xₜ - √αBar • x₀) :=
    funext fun xₜ ↦ forwardNoise_def αBar xₜ x₀
  rw [hfun]
  fun_prop

@[fun_prop]
theorem continuous_forwardNoise_right [Finite ι] (αBar : ℝ) (xₜ : EuclideanSpace ℝ ι) :
    Continuous (fun x₀ ↦ forwardNoise αBar xₜ x₀) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfun : (fun x₀ ↦ forwardNoise αBar xₜ x₀) =
      fun x₀ ↦ (√(1 - αBar))⁻¹ • (xₜ - √αBar • x₀) :=
    funext fun x₀ ↦ forwardNoise_def αBar xₜ x₀
  rw [hfun]
  fun_prop

/-- Recovering the forward-process noise $\epsilon_t$ from
${\bf x}_t = \sqrt{\bar\alpha_t}\,{\bf x}_0 + \sqrt{1 - \bar\alpha_t}\,\epsilon_t$ for
$\bar\alpha_t \in (0, 1)$. -/
@[simp]
theorem forwardNoise_forwardSample {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ ε : EuclideanSpace ℝ ι) :
    forwardNoise αBar (forwardSample αBar x₀ ε) x₀ = ε := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  rw [forwardNoise_def, forwardSample_def, add_sub_cancel_left, inv_smul_smul₀ hpos.ne']

/-- Reconstructing ${\bf x}_t$ from ${\bf x}_0$ and $\epsilon_t({\bf x}_t \mid {\bf x}_0)$ for
$\bar\alpha_t \in (0, 1)$. -/
@[simp]
theorem forwardSample_forwardNoise {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardSample αBar x₀ (forwardNoise αBar xₜ x₀) = xₜ := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  rw [forwardSample_def, forwardNoise_def, smul_inv_smul₀ hpos.ne', add_sub_cancel]

/-- Squared Euclidean norm of the conditional forward-process noise
$\|\epsilon_t({\bf x}_t \mid {\bf x}_0)\|^2 =
\|{\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0\|^2 / (1 - \bar\alpha_t)$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem norm_forwardNoise_sq [Fintype ι] {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    ‖forwardNoise αBar xₜ x₀‖ ^ 2 = ‖xₜ - √αBar • x₀‖ ^ 2 / (1 - αBar) := by
  have hsub : 0 < 1 - αBar := sub_pos.mpr hα₁
  rw [forwardNoise_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt hsub.le, div_eq_inv_mul]

/-- Discrepancy counterexample for Equation (1.2) (`\label{step1-1}`, line 247): the printed
expression $(\sqrt{1 - \bar\alpha_t})^{-1}({\bf x}_0 - \sqrt{\bar\alpha_t}\,{\bf x}_0)$ differs
from $\epsilon_t({\bf x}_t \mid {\bf x}_0)$ whenever $\bar\alpha_t \in (0, 1)$ and
${\bf x}_t \ne {\bf x}_0$. -/
theorem step1_1_printed_discrepancy {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    {xₜ x₀ : EuclideanSpace ℝ ι} (hne : xₜ ≠ x₀) :
    (√(1 - αBar))⁻¹ • (x₀ - √αBar • x₀) ≠ forwardNoise αBar xₜ x₀ := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  rw [forwardNoise_def]
  intro h
  have h1 := congrArg (fun v ↦ √(1 - αBar) • v + √αBar • x₀) h
  rw [smul_inv_smul₀ hpos.ne', smul_inv_smul₀ hpos.ne', sub_add_cancel, sub_add_cancel] at h1
  exact hne h1.symm

/-- Non-vacuity witness for `step1_1_printed_discrepancy` on any nonempty coordinate index type. -/
theorem exists_step1_1_printed_discrepancy [Nonempty ι] {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) :
    ∃ xₜ x₀ : EuclideanSpace ℝ ι,
      xₜ ≠ x₀ ∧ (√(1 - αBar))⁻¹ • (x₀ - √αBar • x₀) ≠ forwardNoise αBar xₜ x₀ := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let xₜ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0)
  have hne : xₜ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i₀) h
    simp [xₜ] at h0
  exact ⟨xₜ, 0, hne, step1_1_printed_discrepancy hα₀ hα₁ hne⟩

end ForwardTransform

/-! ### 2. Gaussian Forward Transition Law, Kernel, and Density -/

section ForwardTransition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forward transition Gaussian law
$q(\cdot \mid {\bf x}_0) =
\mathcal{N}(\sqrt{\bar\alpha_t}\,{\bf x}_0, (1 - \bar\alpha_t)\mathbb{I})$
on `EuclideanSpace ℝ ι`. -/
def forwardTransitionLaw (αBar : ℝ) (x₀ : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (√αBar • x₀) ((1 - αBar) • (1 : Matrix ι ι ℝ))

lemma forwardTransitionLaw_def (αBar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionLaw αBar x₀ =
      multivariateGaussian (√αBar • x₀) ((1 - αBar) • (1 : Matrix ι ι ℝ)) := by rfl

/-- Measurability of `forwardTransitionLaw` in the conditioning vector ${\bf x}_0$. -/
@[fun_prop]
theorem measurable_forwardTransitionLaw (αBar : ℝ) :
    Measurable (forwardTransitionLaw αBar : EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) := by
  have hfun : (forwardTransitionLaw αBar : EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) =
      fun x₀ ↦ multivariateGaussian (√αBar • x₀) ((1 - αBar) • (1 : Matrix ι ι ℝ)) :=
    funext (forwardTransitionLaw_def αBar)
  rw [hfun]
  have hsmul : Measurable (fun x₀ : EuclideanSpace ℝ ι ↦ √αBar • x₀) :=
    (continuous_const_smul (√αBar)).measurable
  exact measurable_multivariateGaussian.comp (hsmul.prodMk measurable_const)

/-- Forward transition Markov kernel ${\bf x}_0 \mapsto q(\cdot \mid {\bf x}_0)$ on
`EuclideanSpace ℝ ι`. -/
def forwardTransitionKernel (αBar : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  ⟨forwardTransitionLaw αBar, measurable_forwardTransitionLaw αBar⟩

@[simp]
lemma forwardTransitionKernel_apply (αBar : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionKernel αBar x₀ = forwardTransitionLaw αBar x₀ := by rfl

/-- `forwardTransitionKernel` is a Markov kernel for every schedule parameter `αBar`. -/
instance instIsMarkovKernel_forwardTransitionKernel (αBar : ℝ) :
    ProbabilityTheory.IsMarkovKernel (forwardTransitionKernel (ι := ι) αBar) := by
  refine ⟨fun x₀ ↦ ?_⟩
  rw [forwardTransitionKernel_apply, forwardTransitionLaw_def]
  exact inferInstance

omit [Fintype ι] in
/-- Positive definiteness of the isotropic covariance matrix $(1 - \bar\alpha_t)\mathbb{I}$ for
$\bar\alpha_t < 1$. -/
private theorem posDef_one_sub_smul_one {αBar : ℝ} (hα₁ : αBar < 1) :
    ((1 - αBar) • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sub_pos.mpr hα₁)

/-- The forward sample map
${\bf x}_t = \sqrt{\bar\alpha_t}\,{\bf x}_0 + \sqrt{1 - \bar\alpha_t}\,\epsilon_t$
pushes the standard Gaussian $\mathcal{N}({\bf 0}, \mathbb{I})$ forward to the transition law
$\mathcal{N}(\sqrt{\bar\alpha_t}\,{\bf x}_0, (1 - \bar\alpha_t)\mathbb{I})$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem map_forwardSample_stdGaussian {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (forwardSample αBar x₀) =
      forwardTransitionLaw αBar x₀ := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    Matrix.PosSemidef.one (√αBar • x₀) (√(1 - αBar))
  rw [smul_zero, add_zero, Real.sq_sqrt (sub_pos.mpr hα₁).le] at h
  have hfun : forwardSample αBar x₀ = fun z ↦ √αBar • x₀ + √(1 - αBar) • z :=
    funext (forwardSample_def αBar x₀)
  rw [hfun, forwardTransitionLaw_def]
  exact h

/-- Repaired Equation (1.2) (`\label{step1-1}`, lines 247–248): under
${\bf x}_t \sim q(\cdot \mid {\bf x}_0)$, the conditional forward-process noise
$\epsilon_t({\bf x}_t \mid {\bf x}_0) = (\sqrt{1 - \bar\alpha_t})^{-1}
({\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0)$ has the standard Gaussian distribution
$\mathcal{N}({\bf 0}, \mathbb{I})$. -/
theorem map_forwardNoise_forwardTransitionLaw {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    (forwardTransitionLaw αBar x₀).map (fun xₜ ↦ forwardNoise αBar xₜ x₀) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  rw [← map_forwardSample_stdGaussian hα₀ hα₁ x₀,
    Measure.map_map (continuous_forwardNoise_left αBar x₀).measurable
      (continuous_forwardSample αBar x₀).measurable]
  have hcomp : ((fun xₜ ↦ forwardNoise αBar xₜ x₀) ∘ forwardSample αBar x₀) = id := by
    ext ε
    simp [forwardNoise_forwardSample hα₀ hα₁]
  rw [hcomp, Measure.map_id]

omit [Fintype ι] [DecidableEq ι] in
private lemma integrable_finset_sum_helper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [hsum]
    exact hfi.add hfs

omit [Fintype ι] [DecidableEq ι] in
private lemma integral_finset_sum_helper {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hfs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_helper s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [hsum, integral_add hfi hfs, Finset.sum_insert hi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integrability of the squared norm $\|\epsilon\|^2$ under the standard multivariate Gaussian
$\mathcal{N}({\bf 0}, \mathbb{I})$. -/
theorem integrable_sq_norm_stdGaussian :
    Integrable (fun ε : EuclideanSpace ℝ ι ↦ ‖ε‖ ^ 2)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
  have hcoord : ∀ i : ι,
      Integrable (fun ε : EuclideanSpace ℝ ι ↦ ε.ofLp i ^ 2)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) (Matrix.PosSemidef.one (R := ℝ)) (i := i)
    have hg : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal ((0 : EuclideanSpace ℝ ι).ofLp i)
        ((1 : Matrix ι ι ℝ) i i).toNNReal) := by
      have hm : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal ((0 : EuclideanSpace ℝ ι).ofLp i)
          ((1 : Matrix ι ι ℝ) i i).toNNReal) :=
        memLp_id_gaussianReal' 2 (by norm_num)
      simpa using hm.integrable_sq
    exact hmp.integrable_comp_of_integrable hg
  have hsum : (fun ε : EuclideanSpace ℝ ι ↦ ‖ε‖ ^ 2) =
      fun ε ↦ ∑ i : ι, ε.ofLp i ^ 2 := by
    funext ε
    exact EuclideanSpace.real_norm_sq_eq ε
  rw [hsum]
  exact integrable_finset_sum_helper Finset.univ fun i _ ↦ hcoord i

/-- Second moment of the standard multivariate Gaussian:
$\mathbb{E}_{\epsilon \sim \mathcal{N}({\bf 0}, \mathbb{I})}[\|\epsilon\|^2] = d$. -/
theorem integral_sq_norm_stdGaussian :
    ∫ ε : EuclideanSpace ℝ ι, ‖ε‖ ^ 2 ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) := by
  have hcoord_int : ∀ i : ι,
      Integrable (fun ε : EuclideanSpace ℝ ι ↦ ε.ofLp i ^ 2)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) (Matrix.PosSemidef.one (R := ℝ)) (i := i)
    have hm : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal ((0 : EuclideanSpace ℝ ι).ofLp i)
        ((1 : Matrix ι ι ℝ) i i).toNNReal) :=
      memLp_id_gaussianReal' 2 (by norm_num)
    exact hmp.integrable_comp_of_integrable (by simpa using hm.integrable_sq)
  have hcoord_val : ∀ i : ι,
      ∫ ε : EuclideanSpace ℝ ι, ε.ofLp i ^ 2 ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) = 1 := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) (Matrix.PosSemidef.one (R := ℝ)) (i := i)
    have hmap :
        (∫ ε : EuclideanSpace ℝ ι, ε.ofLp i ^ 2 ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ))) =
          ∫ y : ℝ, y ^ 2 ∂(gaussianReal ((0 : EuclideanSpace ℝ ι).ofLp i)
            ((1 : Matrix ι ι ℝ) i i).toNNReal) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    rw [hmap]
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hsum : (fun ε : EuclideanSpace ℝ ι ↦ ‖ε‖ ^ 2) =
      fun ε ↦ ∑ i : ι, ε.ofLp i ^ 2 := by
    funext ε
    exact EuclideanSpace.real_norm_sq_eq ε
  rw [hsum, integral_finset_sum_helper Finset.univ fun i _ ↦ hcoord_int i]
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord_val i]
  simp

/-- Real-valued Lebesgue density $q({\bf x}_t \mid {\bf x}_0)$ of the forward transition law
$\mathcal{N}(\sqrt{\bar\alpha_t}\,{\bf x}_0, (1 - \bar\alpha_t)\mathbb{I})$. -/
def forwardTransitionPDF (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (√αBar • x₀)
    ((1 - αBar) • (1 : Matrix ι ι ℝ)) xₜ

lemma forwardTransitionPDF_def (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ =
      TauCeti.Probability.multivariateGaussianPDFReal (√αBar • x₀)
        ((1 - αBar) • (1 : Matrix ι ι ℝ)) xₜ := by rfl

variable (ι) in
/-- Normalizing prefactor $Z^{-1} = (2\pi)^{-d/2} ((1 - \bar\alpha_t)^d)^{-1/2}$ of the forward
transition density $q({\bf x}_t \mid {\bf x}_0)$. -/
def forwardNormalizingConst (αBar : ℝ) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
    ((1 - αBar) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2)

omit [DecidableEq ι] in
lemma forwardNormalizingConst_def (αBar : ℝ) :
    forwardNormalizingConst ι αBar =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
        ((1 - αBar) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by rfl

omit [DecidableEq ι] in
/-- Positivity of the normalizing prefactor $Z^{-1}$ for $\bar\alpha_t \in (0, 1)$. -/
theorem forwardNormalizingConst_pos {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1) :
    0 < forwardNormalizingConst ι αBar := by
  have hsub : 0 < 1 - αBar := sub_pos.mpr hα₁
  rw [forwardNormalizingConst_def]
  positivity

/-- The forward transition law is Lebesgue measure weighted by `forwardTransitionPDF` for
$\bar\alpha_t \in (0, 1)$. -/
theorem forwardTransitionLaw_eq_withDensity {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionLaw αBar x₀ =
      volume.withDensity (fun xₜ ↦ ENNReal.ofReal (forwardTransitionPDF αBar xₜ x₀)) := by
  rw [forwardTransitionLaw_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_one_sub_smul_one hα₁)
      (√αBar • x₀),
    TauCeti.Probability.multivariateGaussianPDF_def]
  rfl

/-- Explicit Gaussian exponential formula for $q({\bf x}_t \mid {\bf x}_0)$ (Section 1, line 252):
$$q({\bf x}_t \mid {\bf x}_0) = \frac{1}{Z}
\exp\left(-\frac{1}{2(1 - \bar\alpha_t)}\|{\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0\|^2\right).$$
-/
theorem forwardTransitionPDF_eq_exp {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ =
      forwardNormalizingConst ι αBar *
        exp (-‖xₜ - √αBar • x₀‖ ^ 2 / (2 * (1 - αBar))) := by
  have hsub : (1 - αBar) ≠ 0 := (sub_pos.mpr hα₁).ne'
  have hinv : ((1 - αBar) • (1 : Matrix ι ι ℝ))⁻¹ = (1 - αBar)⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hsub, one_smul, mul_one])
  rw [forwardTransitionPDF_def,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def (√αBar • x₀)
      ((1 - αBar) • (1 : Matrix ι ι ℝ))) xₜ,
    forwardNormalizingConst_def, Matrix.det_smul, Matrix.det_one, mul_one,
    hinv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 2
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_inv]
  ring

/-- Expression of $q({\bf x}_t \mid {\bf x}_0)$ in terms of
$\|\epsilon_t({\bf x}_t \mid {\bf x}_0)\|^2$:
$q({\bf x}_t \mid {\bf x}_0) = Z^{-1} \exp(-\|\epsilon_t({\bf x}_t \mid {\bf x}_0)\|^2 / 2)$. -/
theorem forwardTransitionPDF_eq_exp_forwardNoise {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ =
      forwardNormalizingConst ι αBar * exp (-‖forwardNoise αBar xₜ x₀‖ ^ 2 / 2) := by
  rw [forwardTransitionPDF_eq_exp hα₀ hα₁, norm_forwardNoise_sq hα₀ hα₁]
  congr 2
  rw [neg_div, neg_div, div_div, mul_comm (1 - αBar) 2]

/-- Repaired Equation (1.3) (`\label{step1-2}`, lines 249–252): change-of-variables relation
between the conditional density $q({\bf x}_t \mid {\bf x}_0)$ and the standard Gaussian density
evaluated at $\epsilon_t({\bf x}_t \mid {\bf x}_0)$:
$$q({\bf x}_t \mid {\bf x}_0) = ((1 - \bar\alpha_t)^d)^{-1/2}
\mathcal{N}(\epsilon_t({\bf x}_t \mid {\bf x}_0) \mid {\bf 0}, \mathbb{I}).$$ -/
theorem forwardTransitionPDF_eq_jacobian_mul_stdGaussianPDF {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ =
      ((1 - αBar) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix ι ι ℝ)
          (forwardNoise αBar xₜ x₀) := by
  rw [forwardTransitionPDF_eq_exp_forwardNoise hα₀ hα₁, forwardNormalizingConst_def,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 (1 : Matrix ι ι ℝ))
      (forwardNoise αBar xₜ x₀)]
  simp only [Matrix.det_one, Real.one_rpow, mul_one, sub_zero, inv_one, Matrix.toLpLin_one,
    LinearMap.id_apply, real_inner_self_eq_norm_sq]
  ring

/-- Discrepancy counterexample for Equation (1.3) (`\label{step1-2}`, line 249): on any nonempty
coordinate index set `ι` with $\bar\alpha_t \in (0, 1)$, the Jacobian factor
$((1 - \bar\alpha_t)^d)^{-1/2}$ is strictly greater than $1$, so
$q({\bf x}_t \mid {\bf x}_0) \ne
\mathcal{N}(\epsilon_t({\bf x}_t \mid {\bf x}_0) \mid {\bf 0}, \mathbb{I})$. -/
theorem step1_2_printed_discrepancy [Nonempty ι] {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ ≠
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix ι ι ℝ)
        (forwardNoise αBar xₜ x₀) := by
  rw [forwardTransitionPDF_eq_jacobian_mul_stdGaussianPDF hα₀ hα₁]
  have hpdf_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix ι ι ℝ)
      (forwardNoise αBar xₜ x₀) :=
    TauCeti.Probability.multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos 0 _
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hsub_pos : 0 < 1 - αBar := sub_pos.mpr hα₁
  have hsub_lt : 1 - αBar < 1 := by linarith
  have hpow_pos : 0 < (1 - αBar) ^ Fintype.card ι := pow_pos hsub_pos _
  have hpow_lt : (1 - αBar) ^ Fintype.card ι < 1 := pow_lt_one₀ hsub_pos.le hsub_lt hcard.ne'
  have hrpow_gt : 1 < ((1 - αBar) ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hpow_pos hpow_lt (by norm_num)
  intro h
  nlinarith

/-- Strict positivity of $q({\bf x}_t \mid {\bf x}_0)$ everywhere for
$\bar\alpha_t \in (0, 1)$. -/
theorem forwardTransitionPDF_pos {αBar : ℝ} (_hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    0 < forwardTransitionPDF αBar xₜ x₀ :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (posDef_one_sub_smul_one hα₁).det_pos
    (√αBar • x₀) xₜ

/-- Nonnegativity of $q({\bf x}_t \mid {\bf x}_0)$. -/
theorem forwardTransitionPDF_nonneg (αBar : ℝ) (xₜ x₀ : EuclideanSpace ℝ ι) :
    0 ≤ forwardTransitionPDF αBar xₜ x₀ :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg (√αBar • x₀)
    ((1 - αBar) • (1 : Matrix ι ι ℝ)) xₜ

/-- Continuity of $({\bf x}_t, {\bf x}_0) \mapsto q({\bf x}_t \mid {\bf x}_0)$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem continuous_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1) :
    Continuous (Function.uncurry (forwardTransitionPDF αBar :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)) := by
  have hfun : Function.uncurry (forwardTransitionPDF αBar :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ) =
      fun p ↦ forwardNormalizingConst ι αBar *
        exp (-‖p.1 - √αBar • p.2‖ ^ 2 / (2 * (1 - αBar))) := by
    funext p
    exact forwardTransitionPDF_eq_exp hα₀ hα₁ p.1 p.2
  rw [hfun]
  fun_prop

/-- Joint measurability of $({\bf x}_t, {\bf x}_0) \mapsto q({\bf x}_t \mid {\bf x}_0)$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem measurable_forwardTransitionPDF_uncurry {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1) :
    Measurable (Function.uncurry (forwardTransitionPDF αBar :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)) :=
  (continuous_forwardTransitionPDF hα₀ hα₁).measurable

/-- Continuity of ${\bf x}_0 \mapsto q({\bf x}_t \mid {\bf x}_0)$ for $\bar\alpha_t \in (0, 1)$. -/
theorem continuous_forwardTransitionPDF_right {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ : EuclideanSpace ℝ ι) :
    Continuous (fun x₀ ↦ forwardTransitionPDF αBar xₜ x₀) :=
  (continuous_forwardTransitionPDF hα₀ hα₁).comp (continuous_const.prodMk continuous_id)

/-- Continuity of ${\bf x}_t \mapsto q({\bf x}_t \mid {\bf x}_0)$ for $\bar\alpha_t \in (0, 1)$. -/
theorem continuous_forwardTransitionPDF_left {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    Continuous (fun xₜ ↦ forwardTransitionPDF αBar xₜ x₀) :=
  (continuous_forwardTransitionPDF hα₀ hα₁).comp (continuous_id.prodMk continuous_const)

/-- Integrability of ${\bf x}_t \mapsto q({\bf x}_t \mid {\bf x}_0)$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem integrable_forwardTransitionPDF_left {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    Integrable (fun xₜ ↦ forwardTransitionPDF αBar xₜ x₀) volume := by
  have hprob : IsProbabilityMeasure (forwardTransitionLaw αBar x₀) := by
    rw [forwardTransitionLaw_def]
    exact inferInstance
  have hmeas : Measurable fun xₜ ↦ forwardTransitionPDF αBar xₜ x₀ :=
    (continuous_forwardTransitionPDF_left hα₀ hα₁ x₀).measurable
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (forwardTransitionLaw_eq_withDensity hα₀ hα₁ x₀) hmeas.aemeasurable
    (ae_of_all _ fun xₜ ↦ forwardTransitionPDF_nonneg αBar xₜ x₀)

/-- Normalization $\int q({\bf x}_t \mid {\bf x}_0)\,d{\bf x}_t = 1$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem integral_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (x₀ : EuclideanSpace ℝ ι) :
    ∫ xₜ, forwardTransitionPDF αBar xₜ x₀ = 1 := by
  have hprob : IsProbabilityMeasure (forwardTransitionLaw αBar x₀) := by
    rw [forwardTransitionLaw_def]
    exact inferInstance
  have huniv : (forwardTransitionLaw αBar x₀).real Set.univ = 1 := probReal_univ
  rw [forwardTransitionLaw_eq_withDensity hα₀ hα₁ x₀, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_forwardTransitionPDF_left hα₀ hα₁ x₀)
      (ae_of_all _ fun xₜ ↦ forwardTransitionPDF_nonneg αBar xₜ x₀),
    ENNReal.toReal_ofReal
      (integral_nonneg fun xₜ ↦ forwardTransitionPDF_nonneg αBar xₜ x₀)] at huniv
  exact huniv

end ForwardTransition

/-! ### 3. Conditional Score Identity (`\label{grad_log_q}`) and Uniform Gaussian Bounds -/

section ConditionalScore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- HasGradientAt form of Equation (1.4) (`\label{grad_log_q}`, lines 255–257):
$$\nabla_{{\bf x}_t} \log q({\bf x}_t \mid {\bf x}_0) =
-\frac{1}{1 - \bar\alpha_t}\left({\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0\right) =
-\frac{1}{\sqrt{1 - \bar\alpha_t}}\epsilon_t({\bf x}_t \mid {\bf x}_0).$$ -/
theorem hasGradientAt_log_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ Real.log (forwardTransitionPDF αBar y x₀))
      (-(√(1 - αBar))⁻¹ • forwardNoise αBar xₜ x₀) xₜ := by
  have hsub : 0 < 1 - αBar := sub_pos.mpr hα₁
  have hconst_pos : 0 < forwardNormalizingConst ι αBar := forwardNormalizingConst_pos hα₀ hα₁
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ‖y - √αBar • x₀‖ ^ 2)
      ((2 : ℝ) • (xₜ - √αBar • x₀)) xₜ :=
    TauCeti.hasGradientAt_norm_sq_sub (√αBar • x₀) xₜ
  have hlin : HasDerivAt
      (fun r : ℝ ↦ Real.log (forwardNormalizingConst ι αBar) + (-(2 * (1 - αBar))⁻¹) * r)
      (-(2 * (1 - αBar))⁻¹) (‖xₜ - √αBar • x₀‖ ^ 2) := by
    have hid := (hasDerivAt_id (‖xₜ - √αBar • x₀‖ ^ 2)).const_mul (-(2 * (1 - αBar))⁻¹)
    rw [mul_one] at hid
    exact hid.const_add (Real.log (forwardNormalizingConst ι αBar))
  have hcomp := hlin.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ ι ↦ ‖y - √αBar • x₀‖ ^ 2)
    hnorm
  have hfun : ((fun r : ℝ ↦ Real.log (forwardNormalizingConst ι αBar) +
      (-(2 * (1 - αBar))⁻¹) * r) ∘ fun y : EuclideanSpace ℝ ι ↦ ‖y - √αBar • x₀‖ ^ 2) =
      fun y ↦ Real.log (forwardTransitionPDF αBar y x₀) := by
    ext y
    simp only [Function.comp_apply, forwardTransitionPDF_eq_exp hα₀ hα₁,
      Real.log_mul hconst_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hvec : (-(2 * (1 - αBar))⁻¹) • ((2 : ℝ) • (xₜ - √αBar • x₀)) =
      -(√(1 - αBar))⁻¹ • forwardNoise αBar xₜ x₀ := by
    rw [forwardNoise_def, smul_smul, smul_smul]
    congr 1
    have hsq : √(1 - αBar) * √(1 - αBar) = 1 - αBar := Real.mul_self_sqrt hsub.le
    calc -(2 * (1 - αBar))⁻¹ * 2 = -(1 - αBar)⁻¹ := by field_simp [hsub.ne']
      _ = -(√(1 - αBar) * √(1 - αBar))⁻¹ := by rw [hsq]
      _ = -(√(1 - αBar))⁻¹ * (√(1 - αBar))⁻¹ := by rw [mul_inv, neg_mul]
  rwa [hfun, hvec] at hcomp

/-- Equation (1.4) (`\label{grad_log_q}`, lines 255–257), first equality:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t \mid {\bf x}_0) =
-\frac{1}{1 - \bar\alpha_t}\left({\bf x}_t - \sqrt{\bar\alpha_t}\,{\bf x}_0\right).$$ -/
theorem gradient_log_forwardTransitionPDF_eq_sub {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (forwardTransitionPDF αBar y x₀)) xₜ =
      -(1 - αBar)⁻¹ • (xₜ - √αBar • x₀) := by
  have hsub : 0 < 1 - αBar := sub_pos.mpr hα₁
  rw [(hasGradientAt_log_forwardTransitionPDF hα₀ hα₁ xₜ x₀).gradient, forwardNoise_def, smul_smul]
  congr 1
  have hsq : (√(1 - αBar))⁻¹ * (√(1 - αBar))⁻¹ = (1 - αBar)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hsub.le]
  rw [neg_mul, hsq]

/-- Equation (1.4) (`\label{grad_log_q}`, lines 255–257), second equality:
$$\nabla_{{\bf x}_t} \log q({\bf x}_t \mid {\bf x}_0) =
-\frac{1}{\sqrt{1 - \bar\alpha_t}}\epsilon_t({\bf x}_t \mid {\bf x}_0).$$ -/
theorem gradient_log_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ Real.log (forwardTransitionPDF αBar y x₀)) xₜ =
      -(√(1 - αBar))⁻¹ • forwardNoise αBar xₜ x₀ :=
  (hasGradientAt_log_forwardTransitionPDF hα₀ hα₁ xₜ x₀).gradient

/-- HasGradientAt formula for the conditional transition density $q({\bf x}_t \mid {\bf x}_0)$
(Section 1, lines 262–263):
$$\nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0) =
-(\sqrt{1 - \bar\alpha_t})^{-1} q({\bf x}_t \mid {\bf x}_0)\,
\epsilon_t({\bf x}_t \mid {\bf x}_0).$$ -/
theorem hasGradientAt_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ forwardTransitionPDF αBar y x₀)
      ((-(√(1 - αBar))⁻¹ * forwardTransitionPDF αBar xₜ x₀) • forwardNoise αBar xₜ x₀) xₜ := by
  have hlog := hasGradientAt_log_forwardTransitionPDF hα₀ hα₁ xₜ x₀
  have hexp : HasDerivAt Real.exp (Real.exp (Real.log (forwardTransitionPDF αBar xₜ x₀)))
      (Real.log (forwardTransitionPDF αBar xₜ x₀)) := Real.hasDerivAt_exp _
  have hcomp := hexp.comp_hasGradientAt
    (g := fun y ↦ Real.log (forwardTransitionPDF αBar y x₀)) hlog
  rw [Real.exp_log (forwardTransitionPDF_pos hα₀ hα₁ xₜ x₀)] at hcomp
  have hfun : (Real.exp ∘ fun y ↦ Real.log (forwardTransitionPDF αBar y x₀)) =
      fun y ↦ forwardTransitionPDF αBar y x₀ := by
    ext y
    exact Real.exp_log (forwardTransitionPDF_pos hα₀ hα₁ y x₀)
  have hvec : forwardTransitionPDF αBar xₜ x₀ • (-(√(1 - αBar))⁻¹ • forwardNoise αBar xₜ x₀) =
      ((-(√(1 - αBar))⁻¹ * forwardTransitionPDF αBar xₜ x₀) • forwardNoise αBar xₜ x₀) := by
    rw [smul_smul, mul_comm]
  rwa [hfun, hvec] at hcomp

/-- Gradient of the conditional transition density $q({\bf x}_t \mid {\bf x}_0)$ with respect to
${\bf x}_t$ (Section 1, lines 262–263). -/
theorem gradient_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ =
      ((-(√(1 - αBar))⁻¹ * forwardTransitionPDF αBar xₜ x₀) • forwardNoise αBar xₜ x₀) :=
  (hasGradientAt_forwardTransitionPDF hα₀ hα₁ xₜ x₀).gradient

/-- Logarithmic derivative identity
$\frac{\nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0)}{q({\bf x}_t \mid {\bf x}_0)} =
\nabla_{{\bf x}_t} \log q({\bf x}_t \mid {\bf x}_0)$ (Section 1, lines 262–263). -/
theorem inv_smul_gradient_forwardTransitionPDF {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    (forwardTransitionPDF αBar xₜ x₀)⁻¹ • ∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ =
      ∇ (fun y ↦ Real.log (forwardTransitionPDF αBar y x₀)) xₜ := by
  have hpos : forwardTransitionPDF αBar xₜ x₀ ≠ 0 :=
    (forwardTransitionPDF_pos hα₀ hα₁ xₜ x₀).ne'
  rw [gradient_forwardTransitionPDF hα₀ hα₁, gradient_log_forwardTransitionPDF hα₀ hα₁, smul_smul]
  congr 1
  field_simp [hpos]

/-- Uniform bound $q({\bf x}_t \mid {\bf x}_0) \le Z^{-1}$ for $\bar\alpha_t \in (0, 1)$. -/
theorem forwardTransitionPDF_le_normalizingConst {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    forwardTransitionPDF αBar xₜ x₀ ≤ forwardNormalizingConst ι αBar := by
  have hconst : 0 ≤ forwardNormalizingConst ι αBar := (forwardNormalizingConst_pos hα₀ hα₁).le
  rw [forwardTransitionPDF_eq_exp_forwardNoise hα₀ hα₁]
  have hexp : exp (-‖forwardNoise αBar xₜ x₀‖ ^ 2 / 2) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two)
  nlinarith

/-- Uniform first-moment Gaussian kernel bound
$\|\epsilon_t({\bf x}_t \mid {\bf x}_0)\|\,q({\bf x}_t \mid {\bf x}_0) \le Z^{-1}$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem norm_forwardNoise_mul_forwardTransitionPDF_le {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) (xₜ x₀ : EuclideanSpace ℝ ι) :
    ‖forwardNoise αBar xₜ x₀‖ * forwardTransitionPDF αBar xₜ x₀ ≤
      forwardNormalizingConst ι αBar := by
  set r : ℝ := ‖forwardNoise αBar xₜ x₀‖
  have hr_le : r ≤ r ^ 2 / 2 + 1 := by
    nlinarith [sq_nonneg (r - 1)]
  have hexp_le : r * exp (-r ^ 2 / 2) ≤ 1 := by
    calc r * exp (-r ^ 2 / 2)
        ≤ (r ^ 2 / 2 + 1) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
      _ ≤ exp (r ^ 2 / 2) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r ^ 2 / 2)) (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add]
          have hzero : r ^ 2 / 2 + -r ^ 2 / 2 = 0 := by ring
          rw [hzero, Real.exp_zero]
  have hconst : 0 ≤ forwardNormalizingConst ι αBar := (forwardNormalizingConst_pos hα₀ hα₁).le
  rw [forwardTransitionPDF_eq_exp_forwardNoise hα₀ hα₁]
  calc r * (forwardNormalizingConst ι αBar * exp (-r ^ 2 / 2))
      = forwardNormalizingConst ι αBar * (r * exp (-r ^ 2 / 2)) := by ring
    _ ≤ forwardNormalizingConst ι αBar * 1 := mul_le_mul_of_nonneg_left hexp_le hconst
    _ = forwardNormalizingConst ι αBar := mul_one _

/-- Uniform second-moment Gaussian kernel bound
$\|\epsilon_t({\bf x}_t \mid {\bf x}_0)\|^2\,q({\bf x}_t \mid {\bf x}_0) \le 2 Z^{-1}$ for
$\bar\alpha_t \in (0, 1)$. -/
theorem norm_forwardNoise_sq_mul_forwardTransitionPDF_le {αBar : ℝ} (hα₀ : 0 < αBar)
    (hα₁ : αBar < 1) (xₜ x₀ : EuclideanSpace ℝ ι) :
    ‖forwardNoise αBar xₜ x₀‖ ^ 2 * forwardTransitionPDF αBar xₜ x₀ ≤
      2 * forwardNormalizingConst ι αBar := by
  set r : ℝ := ‖forwardNoise αBar xₜ x₀‖
  have hexp_le : r ^ 2 * exp (-r ^ 2 / 2) ≤ 2 := by
    have h1 : r ^ 2 / 2 ≤ exp (r ^ 2 / 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (r ^ 2 / 2))
    calc r ^ 2 * exp (-r ^ 2 / 2)
        = 2 * ((r ^ 2 / 2) * exp (-r ^ 2 / 2)) := by ring
      _ ≤ 2 * (exp (r ^ 2 / 2) * exp (-r ^ 2 / 2)) := by gcongr
      _ = 2 := by
          rw [← Real.exp_add]
          have hzero : r ^ 2 / 2 + -r ^ 2 / 2 = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
  have hconst : 0 ≤ forwardNormalizingConst ι αBar := (forwardNormalizingConst_pos hα₀ hα₁).le
  rw [forwardTransitionPDF_eq_exp_forwardNoise hα₀ hα₁]
  calc r ^ 2 * (forwardNormalizingConst ι αBar * exp (-r ^ 2 / 2))
      = forwardNormalizingConst ι αBar * (r ^ 2 * exp (-r ^ 2 / 2)) := by ring
    _ ≤ forwardNormalizingConst ι αBar * 2 := mul_le_mul_of_nonneg_left hexp_le hconst
    _ = 2 * forwardNormalizingConst ι αBar := by ring

/-- Uniform bound on the spatial gradient of the transition density:
$\|\nabla_{{\bf x}_t} q({\bf x}_t \mid {\bf x}_0)\| \le (\sqrt{1 - \bar\alpha_t})^{-1} Z^{-1}$
for $\bar\alpha_t \in (0, 1)$. -/
theorem norm_gradient_forwardTransitionPDF_le {αBar : ℝ} (hα₀ : 0 < αBar) (hα₁ : αBar < 1)
    (xₜ x₀ : EuclideanSpace ℝ ι) :
    ‖∇ (fun y ↦ forwardTransitionPDF αBar y x₀) xₜ‖ ≤
      (√(1 - αBar))⁻¹ * forwardNormalizingConst ι αBar := by
  have hpos : 0 < √(1 - αBar) := Real.sqrt_pos.mpr (sub_pos.mpr hα₁)
  have hpdf_nn : 0 ≤ forwardTransitionPDF αBar xₜ x₀ := forwardTransitionPDF_nonneg αBar xₜ x₀
  rw [gradient_forwardTransitionPDF hα₀ hα₁, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hpos), abs_of_nonneg hpdf_nn, mul_assoc,
    mul_comm (forwardTransitionPDF αBar xₜ x₀)]
  exact mul_le_mul_of_nonneg_left (norm_forwardNoise_mul_forwardTransitionPDF_le hα₀ hα₁ xₜ x₀)
    (inv_pos.mpr hpos).le

end ConditionalScore

end

end Papers.arxiv_2507_04203
