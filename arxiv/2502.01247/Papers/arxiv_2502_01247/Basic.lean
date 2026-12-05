module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Khalfaoui-Hassani, Stefan
   Kesselheim, "Polynomial, trigonometric, and tropical activations", arXiv:2502.01247 (v3),
   https://arxiv.org/abs/2502.01247v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Variance-Preserving Initialization and ReLU Gain Calculations

This module formalizes Section 3.1 ("Variance Preserving Initialization") and Appendix B
("Forward and Backward Second Moment calculation for the ReLU Activation Function") of
*Polynomial, trigonometric, and tropical activations* (`arXiv:2502.01247v3`).

## Main definitions

* `Papers.arxiv_2502_01247.forwardGain`: the forward gain
  `α = Var[x] * (𝔼[F(x)^2])⁻¹` of an activation `F : ℝ → ℝ` under a law `μ : Measure ℝ`.
* `Papers.arxiv_2502_01247.backwardGain`: the backward gain
  `α' = Var[x] * (𝔼[F'(x)^2])⁻¹` of an activation `F : ℝ → ℝ` under a law `μ : Measure ℝ`.
* `Papers.arxiv_2502_01247.relu`: the Rectified Linear Unit `relu x = max 0 x`.

## Main results

* `Papers.arxiv_2502_01247.variance_mul_of_indepFun`: product variance identity for
  independent random variables (`eq:variance`).
* `Papers.arxiv_2502_01247.variance_sum_mul_of_indep`: variance-preserving weight scaling
  for a `C_in`-dimensional MLP dot-product layer with zero-mean independent weights.
* `Papers.arxiv_2502_01247.relu_sq_integral_gaussianReal`: `𝔼[ReLU(x)^2] = 1/2` for `N(0, 1)`.
* `Papers.arxiv_2502_01247.deriv_relu_sq_integral_gaussianReal`: `𝔼[(ReLU'(x))^2] = 1/2`.
* `Papers.arxiv_2502_01247.forwardGain_relu_gaussianReal` and
  `Papers.arxiv_2502_01247.backwardGain_relu_gaussianReal`: `α = α' = 2` for ReLU.
-/

public section

namespace Papers.arxiv_2502_01247

open MeasureTheory ProbabilityTheory Real
open scoped ProbabilityTheory

/-! ### 1. Variance Preserving Initialization (Section 3.1) -/

/-- The forward gain `α = Var[x] · (𝔼[F(x)^2])⁻¹` of an activation `F : ℝ → ℝ` under `μ`
(Definition `def:gain_forward`). -/
noncomputable def forwardGain (μ : Measure ℝ) (F : ℝ → ℝ) : ℝ :=
  variance id μ * (∫ x, (F x) ^ 2 ∂μ)⁻¹

/-- Definitional equality for `forwardGain`. -/
theorem forwardGain_def (μ : Measure ℝ) (F : ℝ → ℝ) :
    forwardGain μ F = variance id μ * (∫ x, (F x) ^ 2 ∂μ)⁻¹ := by rfl

/-- Pointwise evaluation equality for `forwardGain`. -/
@[simp]
theorem forwardGain_apply (μ : Measure ℝ) (F : ℝ → ℝ) :
    forwardGain μ F = variance id μ * (∫ x, (F x) ^ 2 ∂μ)⁻¹ := by rfl

/-- The backward gain `α' = Var[x] · (𝔼[F'(x)^2])⁻¹` of an activation `F : ℝ → ℝ` under `μ`
(Definition `def:gain_backward`). -/
noncomputable def backwardGain (μ : Measure ℝ) (F : ℝ → ℝ) : ℝ :=
  variance id μ * (∫ x, (deriv F x) ^ 2 ∂μ)⁻¹

/-- Definitional equality for `backwardGain`. -/
theorem backwardGain_def (μ : Measure ℝ) (F : ℝ → ℝ) :
    backwardGain μ F = variance id μ * (∫ x, (deriv F x) ^ 2 ∂μ)⁻¹ := by rfl

/-- Pointwise evaluation equality for `backwardGain`. -/
@[simp]
theorem backwardGain_apply (μ : Measure ℝ) (F : ℝ → ℝ) :
    backwardGain μ F = variance id μ * (∫ x, (deriv F x) ^ 2 ∂μ)⁻¹ := by rfl

/-- When the input signal has unit variance (`Var[id; μ] = 1`), the forward gain equals the
reciprocal second moment `(𝔼[F(x)^2])⁻¹`. -/
theorem forwardGain_eq_inv_of_variance_eq_one {μ : Measure ℝ}
    (hvar : variance id μ = 1) (F : ℝ → ℝ) :
    forwardGain μ F = (∫ x, (F x) ^ 2 ∂μ)⁻¹ := by
  rw [forwardGain_def, hvar, one_mul]

/-- When the input signal has unit variance (`Var[id; μ] = 1`), the backward gain equals the
reciprocal second moment `(𝔼[F'(x)^2])⁻¹`. -/
theorem backwardGain_eq_inv_of_variance_eq_one {μ : Measure ℝ}
    (hvar : variance id μ = 1) (F : ℝ → ℝ) :
    backwardGain μ F = (∫ x, (deriv F x) ^ 2 ∂μ)⁻¹ := by
  rw [backwardGain_def, hvar, one_mul]

/-- If `W` and `F` are independent square-integrable real random variables, then
`Var[W * F] = Var[W] · 𝔼[F^2] + Var[F] · (𝔼[W])^2` (`eq:variance`, Section 3.1). -/
theorem variance_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W F : Ω → ℝ}
    (hWF : W ⟂ᵢ[μ] F) (hW : MemLp W 2 μ) (hF : MemLp F 2 μ) :
    variance (fun ω => W ω * F ω) μ =
      variance W μ * (∫ ω, (F ω) ^ 2 ∂μ) + variance F μ * (∫ ω, W ω ∂μ) ^ 2 := by
  have hW2_int : Integrable (fun ω => (W ω) ^ 2) μ := hW.integrable_sq
  have hF2_int : Integrable (fun ω => (F ω) ^ 2) μ := hF.integrable_sq
  have h_sq_indep : (fun ω => (W ω) ^ 2) ⟂ᵢ[μ] (fun ω => (F ω) ^ 2) :=
    hWF.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmul_sq : Integrable (fun ω => (W ω * F ω) ^ 2) μ := by
    refine (h_sq_indep.integrable_mul hW2_int hF2_int).congr (ae_of_all _ fun ω => ?_)
    rw [Pi.mul_apply, ← mul_pow]
  have hmul_mem : MemLp (fun ω => W ω * F ω) 2 μ :=
    (memLp_two_iff_integrable_sq (hW.aestronglyMeasurable.mul hF.aestronglyMeasurable)).mpr hmul_sq
  have h_mean : ∫ ω, W ω * F ω ∂μ = (∫ ω, W ω ∂μ) * (∫ ω, F ω ∂μ) :=
    hWF.integral_fun_mul_eq_mul_integral hW.aestronglyMeasurable hF.aestronglyMeasurable
  have h_sq_mean : ∫ ω, (W ω * F ω) ^ 2 ∂μ =
      (∫ ω, (W ω) ^ 2 ∂μ) * (∫ ω, (F ω) ^ 2 ∂μ) := by
    simp_rw [mul_pow]
    exact h_sq_indep.integral_fun_mul_eq_mul_integral
      hW2_int.aestronglyMeasurable hF2_int.aestronglyMeasurable
  rw [variance_eq_sub hmul_mem, variance_eq_sub hW, variance_eq_sub hF]
  change (∫ ω, (W ω * F ω) ^ 2 ∂μ) - (∫ ω, W ω * F ω ∂μ) ^ 2 =
    ((∫ ω, (W ω) ^ 2 ∂μ) - (∫ ω, W ω ∂μ) ^ 2) * (∫ ω, (F ω) ^ 2 ∂μ) +
      ((∫ ω, (F ω) ^ 2 ∂μ) - (∫ ω, F ω ∂μ) ^ 2) * (∫ ω, W ω ∂μ) ^ 2
  rw [h_sq_mean, h_mean]
  ring

/-- When weights additionally have zero mean (`𝔼[W] = 0`, Assumption `ass:weight_zero mean`),
the product variance simplifies to `Var[W * F] = Var[W] · 𝔼[F^2]`. -/
theorem variance_mul_of_indepFun_zero_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W F : Ω → ℝ}
    (hWF : W ⟂ᵢ[μ] F) (hW : MemLp W 2 μ) (hF : MemLp F 2 μ) (hW0 : ∫ ω, W ω ∂μ = 0) :
    variance (fun ω => W ω * F ω) μ = variance W μ * (∫ ω, (F ω) ^ 2 ∂μ) := by
  rw [variance_mul_of_indepFun hWF hW hF, hW0]
  ring

/-- Variance of a `C_in`-summand MLP layer `y = ∑ i, W_i * F(x_i)` with mutually independent
zero-mean weights and inputs, plus its variance-preserving scaling `Var[W_i] = α / C_in`
(Section 3.1, equations `(1)`–`(3)`). -/
theorem variance_sum_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {C_in : ℕ}
    {W F_x : Fin C_in → Ω → ℝ}
    (h_indep : Pairwise fun i j =>
      (fun ω => W i ω * F_x i ω) ⟂ᵢ[μ] (fun ω => W j ω * F_x j ω))
    (hWF : ∀ i, W i ⟂ᵢ[μ] F_x i)
    (hW : ∀ i, MemLp (W i) 2 μ) (hF : ∀ i, MemLp (F_x i) 2 μ)
    (hW0 : ∀ i, ∫ ω, W i ω ∂μ = 0)
    {σW2 M2 : ℝ} (h_varW : ∀ i, variance (W i) μ = σW2)
    (h_momF : ∀ i, ∫ ω, (F_x i ω) ^ 2 ∂μ = M2) :
    variance (fun ω => ∑ i : Fin C_in, W i ω * F_x i ω) μ =
      (C_in : ℝ) * (σW2 * M2) := by
  have h_mem : ∀ i, MemLp (fun ω => W i ω * F_x i ω) 2 μ := fun i => by
    have h_indep2 : (fun ω => (W i ω) ^ 2) ⟂ᵢ[μ] (fun ω => (F_x i ω) ^ 2) :=
      (hWF i).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have h2 : Integrable (fun ω => (W i ω * F_x i ω) ^ 2) μ := by
      refine (h_indep2.integrable_mul (hW i).integrable_sq (hF i).integrable_sq).congr
        (ae_of_all _ fun ω => ?_)
      rw [Pi.mul_apply, ← mul_pow]
    exact (memLp_two_iff_integrable_sq
      ((hW i).aestronglyMeasurable.mul (hF i).aestronglyMeasurable)).mpr h2
  rw [variance_fun_sum h_mem]
  have h_cov : ∀ i j : Fin C_in,
      covariance (fun ω => W i ω * F_x i ω) (fun ω => W j ω * F_x j ω) μ =
        if i = j then σW2 * M2 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [covariance_self (h_mem i).aemeasurable,
        variance_mul_of_indepFun_zero_mean (hWF i) (hW i) (hF i) (hW0 i), h_varW i, h_momF i]
    · exact (h_indep hij).covariance_eq_zero (h_mem i) (h_mem j)
  simp_rw [h_cov]
  simp

/-- Solving `Var[x] = C_in * Var[W] * 𝔼[F(x)^2]` gives `Var[W] = α / C_in` where
`α = Var[x] * (𝔼[F(x)^2])⁻¹` (Section 3.1). -/
theorem weight_variance_eq_forwardGain_div {μ : Measure ℝ} {F : ℝ → ℝ}
    {C_in : ℕ} (hC : (C_in : ℝ) ≠ 0) {σW2 : ℝ}
    (hM2 : ∫ x, (F x) ^ 2 ∂μ ≠ 0)
    (h_pres : variance id μ = (C_in : ℝ) * (σW2 * ∫ x, (F x) ^ 2 ∂μ)) :
    σW2 = forwardGain μ F / C_in := by
  rw [forwardGain_def, h_pres]
  field_simp [hC, hM2]

/-! ### 2. ReLU Activation and Gain Calculation (Appendix B) -/

/-- The Rectified Linear Unit `ReLU(x) = max 0 x` (Appendix B), recalled from
`NeuralNetwork.relu`. -/
abbrev relu (x : ℝ) : ℝ := NeuralNetwork.relu x

/-- Definitional equality for `relu`. -/
theorem relu_def : relu = fun x : ℝ => max 0 x :=
  funext fun x => (NeuralNetwork.relu_def x).trans (max_comm x 0)

/-- Pointwise evaluation equality for `relu`. -/
theorem relu_apply (x : ℝ) : relu x = max 0 x :=
  (NeuralNetwork.relu_def x).trans (max_comm x 0)

/-- `relu` is continuous everywhere. -/
theorem continuous_relu : Continuous relu := NeuralNetwork.continuous_relu

/-- `relu` is measurable. -/
theorem measurable_relu : Measurable relu := NeuralNetwork.measurable_relu

/-- Symmetric square identity: `relu x ^ 2 + relu (-x) ^ 2 = x ^ 2`. -/
theorem relu_sq_add_relu_neg_sq (x : ℝ) : relu x ^ 2 + relu (-x) ^ 2 = x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simp [relu_apply, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx)]
  · simp [relu_apply, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx)]

/-- Symmetric linear identity: `relu x + relu (-x) = |x|`. -/
theorem relu_add_relu_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rcases le_total x 0 with hx | hx
  · simp [relu_apply, max_eq_left hx, max_eq_right (neg_nonneg.mpr hx), abs_of_nonpos hx]
  · simp [relu_apply, max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), abs_of_nonneg hx]

/-- Square-integrability of `relu` under `gaussianReal 0 1`. -/
theorem integrable_relu_sq_gaussianReal :
    Integrable (fun x => (relu x) ^ 2) (gaussianReal 0 1) := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    refine (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mpr ?_
    have h_int : Integrable (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)
    refine (h_int.const_mul (Real.sqrt (2 * π))⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
    rw [Real.rpow_two]
    ring
  refine hsq.mono' (measurable_relu.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [relu_apply, Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total x 0 with hx | hx
  · simp [max_eq_left hx, sq_nonneg]
  · simp [max_eq_right hx]

/-- First-moment integrability of `relu` under `gaussianReal 0 1`. -/
theorem integrable_relu_gaussianReal :
    Integrable relu (gaussianReal 0 1) := by
  refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
    measurable_relu.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [relu_apply, Real.norm_of_nonneg (le_max_left 0 x)]
  rcases le_total x 0 with hx | hx
  · simp [max_eq_left hx, abs_nonneg]
  · simp [max_eq_right hx, abs_of_nonneg hx]

private theorem integral_neg_gaussianReal (g : ℝ → ℝ) :
    (∫ x, g (-x) ∂gaussianReal 0 1) = ∫ x, g x ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  calc
    ∫ x, gaussianPDFReal 0 1 x * g (-x)
        = ∫ x, gaussianPDFReal 0 1 (-x) * g (-x) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
    _ = ∫ x, gaussianPDFReal 0 1 x * g x :=
          integral_neg_eq_self (fun x => gaussianPDFReal 0 1 x * g x) volume

/-- First moment of `relu` under `N(0, 1)`: `𝔼[ReLU(x)] = (√(2π))⁻¹` (used in tropical limit). -/
theorem relu_integral_gaussianReal :
    ∫ x, relu x ∂gaussianReal 0 1 = (Real.sqrt (2 * π))⁻¹ := by
  have h_pos := integrable_relu_gaussianReal
  have h_neg : Integrable (fun x => relu (-x)) (gaussianReal 0 1) := by
    have h_abs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    exact h_abs.mono' (measurable_relu.comp measurable_neg).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [relu_apply, Real.norm_of_nonneg (le_max_left 0 (-x))]
        rcases le_total (-x) 0 with hx | hx
        · simp [max_eq_left hx, abs_nonneg]
        · rw [max_eq_right hx, ← abs_neg]
          exact le_abs_self (-x))
  have h_sum : 2 * ∫ x, relu x ∂gaussianReal 0 1 = ∫ x, |x| ∂gaussianReal 0 1 := by
    calc
      2 * ∫ x, relu x ∂gaussianReal 0 1
          = (∫ x, relu x ∂gaussianReal 0 1) + ∫ x, relu (-x) ∂gaussianReal 0 1 := by
            rw [integral_neg_gaussianReal relu, two_mul]
      _ = ∫ x, (relu x + relu (-x)) ∂gaussianReal 0 1 := (integral_add h_pos h_neg).symm
      _ = ∫ x, |x| ∂gaussianReal 0 1 := by
            refine integral_congr_ae (ae_of_all _ fun x => relu_add_relu_neg x)
  rw [TauCeti.Probability.integral_abs_gaussianReal] at h_sum
  have h_eq : ∫ x, relu x ∂gaussianReal 0 1 = √(2 * ↑(1 : NNReal) / π) / 2 := by linarith
  rw [h_eq]
  have hpi : 0 < π := Real.pi_pos
  have hsqrt_pi : √π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have h2sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [NNReal.coe_one, mul_one, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num) π]
  field_simp [hsqrt_pi, hsqrt2]
  nlinarith [h2sq]

/-- Second moment of `relu` under `N(0, 1)`: `𝔼[ReLU(x)^2] = 1/2` (Appendix B). -/
theorem relu_sq_integral_gaussianReal :
    ∫ x, (relu x) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have h_pos := integrable_relu_sq_gaussianReal
  have h_neg : Integrable (fun x => (relu (-x)) ^ 2) (gaussianReal 0 1) := by
    have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      refine (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero).mpr ?_
      have h_int : Integrable (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
        integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)
      refine (h_int.const_mul (Real.sqrt (2 * π))⁻¹).congr (ae_of_all _ fun x => ?_)
      simp only [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
      rw [Real.rpow_two]
      ring
    exact hsq.mono' ((measurable_relu.comp measurable_neg).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := relu_sq_add_relu_neg_sq x
        linarith [sq_nonneg (relu x)])
  have h_sum : 2 * ∫ x, (relu x) ^ 2 ∂gaussianReal 0 1 = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    calc
      2 * ∫ x, (relu x) ^ 2 ∂gaussianReal 0 1
          = (∫ x, (relu x) ^ 2 ∂gaussianReal 0 1) +
              ∫ x, (relu (-x)) ^ 2 ∂gaussianReal 0 1 := by
            rw [integral_neg_gaussianReal (fun x => (relu x) ^ 2), two_mul]
      _ = ∫ x, ((relu x) ^ 2 + (relu (-x)) ^ 2) ∂gaussianReal 0 1 :=
            (integral_add h_pos h_neg).symm
      _ = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
            refine integral_congr_ae (ae_of_all _ fun x => relu_sq_add_relu_neg_sq x)
  rw [TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one] at h_sum
  linarith

/-- Derivative of `relu` away from `0`: `ReLU'(x) = 1` for `x > 0` and `0` for `x < 0`. -/
theorem deriv_relu_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv relu x = if 0 < x then 1 else 0 := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · simp only [hx_neg.not_gt, ↓reduceIte]
    have h_ev : relu =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      simp [relu_apply, max_eq_left hy.le]
    exact h_ev.deriv_eq.trans (deriv_const x 0)
  · simp only [hx_pos, ↓reduceIte]
    have h_ev : relu =ᶠ[nhds x] id := by
      filter_upwards [Ioi_mem_nhds hx_pos] with y hy
      simp [relu_apply, max_eq_right hy.le]
    exact h_ev.deriv_eq.trans (hasDerivAt_id x).deriv

/-- Almost-everywhere formula for `deriv relu` under `gaussianReal 0 1`. -/
theorem deriv_relu_ae_gaussianReal :
    ∀ᵐ x ∂gaussianReal 0 1, deriv relu x = if 0 < x then (1 : ℝ) else 0 := by
  have h_sing : gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (MeasurableSet.singleton 0)]
    simp
  have h_ne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
    simpa [ae_iff] using h_sing
  filter_upwards [h_ne] with x hx
  exact deriv_relu_eq_of_ne_zero hx

/-- Second moment of `ReLU'` under `N(0, 1)`: `𝔼[(ReLU'(x))^2] = 1/2` (Appendix B). -/
theorem deriv_relu_sq_integral_gaussianReal :
    ∫ x, (deriv relu x) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  let ind : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  have h_meas : Measurable ind := measurable_const.ite measurableSet_Ioi measurable_const
  have h_int_pos : Integrable ind (gaussianReal 0 1) := by
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    dsimp [ind]
    split_ifs <;> norm_num
  have h_int_neg : Integrable (fun x => ind (-x)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (h_meas.comp measurable_neg).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    dsimp [ind]
    split_ifs <;> norm_num
  have h_ne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
    have h_sing : gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (MeasurableSet.singleton 0)]
      simp
    simpa [ae_iff] using h_sing
  have h_ind_sum : 2 * ∫ x, ind x ∂gaussianReal 0 1 = 1 := by
    calc
      2 * ∫ x, ind x ∂gaussianReal 0 1
          = (∫ x, ind x ∂gaussianReal 0 1) + ∫ x, ind (-x) ∂gaussianReal 0 1 := by
            rw [integral_neg_gaussianReal ind, two_mul]
      _ = ∫ x, (ind x + ind (-x)) ∂gaussianReal 0 1 := (integral_add h_int_pos h_int_neg).symm
      _ = ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 := by
            refine integral_congr_ae ?_
            filter_upwards [h_ne] with x hx
            dsimp [ind]
            rcases hx.lt_or_gt with hx_neg | hx_pos
            · simp [hx_neg.not_gt, neg_pos.mpr hx_neg]
            · simp [hx_pos, (neg_neg_of_pos hx_pos).not_gt]
      _ = 1 := by simp
  have h_eq_ind : ∫ x, (deriv relu x) ^ 2 ∂gaussianReal 0 1 =
      ∫ x, ind x ∂gaussianReal 0 1 := by
    refine integral_congr_ae ?_
    filter_upwards [deriv_relu_ae_gaussianReal] with x hx
    rw [hx]
    dsimp [ind]
    split_ifs <;> norm_num
  rw [h_eq_ind]
  linarith

/-- Forward gain of ReLU under `N(0, 1)` is `α = 2` (Section 3.1 & Appendix B). -/
theorem forwardGain_relu_gaussianReal :
    forwardGain (gaussianReal 0 1) relu = 2 := by
  rw [forwardGain_def, variance_id_gaussianReal, NNReal.coe_one, relu_sq_integral_gaussianReal]
  norm_num

/-- Backward gain of ReLU under `N(0, 1)` is `α' = 2` (Section 3.1 & Appendix B). -/
theorem backwardGain_relu_gaussianReal :
    backwardGain (gaussianReal 0 1) relu = 2 := by
  rw [backwardGain_def, variance_id_gaussianReal, NNReal.coe_one,
    deriv_relu_sq_integral_gaussianReal]
  norm_num

/-- Forward and backward gains of ReLU coincide (`α = α' = 2`, Appendix B). -/
theorem relu_gains_eq :
    forwardGain (gaussianReal 0 1) relu = backwardGain (gaussianReal 0 1) relu := by
  rw [forwardGain_relu_gaussianReal, backwardGain_relu_gaussianReal]

end Papers.arxiv_2502_01247
