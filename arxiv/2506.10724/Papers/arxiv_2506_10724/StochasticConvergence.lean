module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, Ying Wang, "Detecting transitions from steady states to chaos with gamma distribution",
arXiv:2506.10724, https://arxiv.org/abs/2506.10724. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_10724.DeterministicDynamics
public import Papers.arxiv_2506_10724.GammaProperties

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Logistic and Ricker Expectation Identities and Small-Variance Convergence

This module formalizes the exact expectation relations and small-variance deterministic convergence
for the stochastic logistic and stochastic Ricker difference equations under independent
unit-mean multiplicative perturbations.

## Main declarations

* `Papers.arxiv_2506_10724.integrable_stochasticLogistic_next`,
  `Papers.arxiv_2506_10724.integral_stochasticLogistic_eq`,
  `Papers.arxiv_2506_10724.abs_integral_stochasticLogistic_sub_logisticMap`,
  `Papers.arxiv_2506_10724.integral_stochasticLogistic_eq_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.tendsto_stochasticLogistic_integral_sub`: integrability, exact
  expectation identity `E[X₁] = L_r(E[X]) - r * Var(X)` for arbitrary `L²` random variables,
  specialization to `gammaScaleMeasure k θ`, and convergence as `θ → 0⁺`.
* `Papers.arxiv_2506_10724.integrable_stochasticRicker_of_map_eq_gammaScaleMeasure`,
  `Papers.arxiv_2506_10724.integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure`: exact
  integrability and closed-form expectation `E[X₁] = k * θ * exp r / (1 + r * θ) ^ (k + 1)` for
  `-θ⁻¹ < r`.
* `Papers.arxiv_2506_10724.abs_integral_stochasticRicker_sub_rickerMap_le`: uniform
  non-asymptotic `O(Var(X))` error bound for `r ≥ 0` and `k * θ ^ 2 ≤ 1`.
* `Papers.arxiv_2506_10724.isBigO_stochasticRicker_integral_sub_rickerMap`,
  `Papers.arxiv_2506_10724.isBigO_stochasticRicker_secondOrder`,
  `Papers.arxiv_2506_10724.tendsto_stochasticRicker_integral_sub`: asymptotic `O(Var(X))` and
  second-order `O(Var(X) ^ (3 / 2))` expansions and convergence along `𝓝[>] 0` for fixed `k > 0`
  and all `r : ℝ`.
* `Papers.arxiv_2506_10724.isBigO_stochasticRicker_fixedMean`,
  `Papers.arxiv_2506_10724.isBigO_stochasticRicker_fixedMean_secondOrder`,
  `Papers.arxiv_2506_10724.tendsto_stochasticRicker_fixedMean`: fixed-mean `y > 0` small-variance
  `O(Var(X))` and `O(Var(X) ^ 2)` asymptotics along `𝓝[>] 0` with `X θ ~ Gamma(y / θ, θ)`.
* `Papers.arxiv_2506_10724.stochasticConvergence_gammaScaleMeasure_witness`,
  `Papers.arxiv_2506_10724.exists_nondegenerate_stochasticConvergence_witness`: concrete
  non-vacuity and non-degeneracy witnesses on `gammaScaleMeasure k θ` with unit perturbation
  `ε = 1`.

## Source correspondence

Corresponds to `chaos4-15.tex` (`arXiv:2506.10724v1`):

* Section 1 (equations (4), (5)) and Section 2.2 (Theorem 1, equation (10), lines 103–126):
  `integrable_stochasticLogistic_next`, `integral_stochasticLogistic_eq`,
  `abs_integral_stochasticLogistic_sub_logisticMap`,
  `integral_stochasticLogistic_eq_of_map_eq_gammaScaleMeasure`,
  `tendsto_stochasticLogistic_integral_sub`.
* Section 2.2 (Theorem 1, equation (11), lines 109–184):
  `integrable_stochasticRicker_of_map_eq_gammaScaleMeasure`,
  `integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure`,
  `abs_integral_stochasticRicker_sub_rickerMap_le`,
  `isBigO_stochasticRicker_integral_sub_rickerMap`, `isBigO_stochasticRicker_secondOrder`,
  `tendsto_stochasticRicker_integral_sub`, `isBigO_stochasticRicker_fixedMean`,
  `isBigO_stochasticRicker_fixedMean_secondOrder`, `tendsto_stochasticRicker_fixedMean`.
-/

public section

namespace Papers.arxiv_2506_10724

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology

/-! ### Section 1: Stochastic Logistic Expectation Identity and Convergence -/

section StochasticLogistic

private lemma integrable_logisticMap_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ Dynamics.logisticMap r (X ω)) μ := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  refine ((hX1.const_mul r).sub (hX2.const_mul r)).congr ?_
  filter_upwards with ω
  simp only [Pi.sub_apply]
  rw [Dynamics.logisticMap_apply]
  ring

/-- Integrability of the next state `X₁` in the stochastic logistic equation
`X₁ =ᵐ[μ] (fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)` for any `X ∈ L²(μ)` and independent
unit-mean perturbation `ε`. -/
theorem integrable_stochasticLogistic_next {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} {X X₁ ε : Ω → ℝ}
    (hX : MemLp X 2 μ) (hindep : IndepFun X ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    Integrable X₁ μ := by
  have hε_int : Integrable ε μ :=
    Integrable.of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hL_int : Integrable (fun ω ↦ Dynamics.logisticMap r (X ω)) μ :=
    integrable_logisticMap_comp hX
  have hL_indep : (fun ω ↦ Dynamics.logisticMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (Dynamics.continuous_logisticMap r).measurable measurable_id
  exact (IndepFun.integrable_mul hL_indep hL_int hε_int).congr hstep.symm

/-- **Stochastic logistic expectation identity**: for any `X ∈ L²(μ)` on a probability space
`(Ω, μ)` with independent unit-mean perturbation `ε` and
`X₁ =ᵐ[μ] (fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω)`,
`∫ ω, X₁ ω ∂μ = Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ]`. -/
theorem integral_stochasticLogistic_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} {X X₁ ε : Ω → ℝ}
    (hX : MemLp X 2 μ) (hindep : IndepFun X ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    ∫ ω, X₁ ω ∂μ = Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ] := by
  have hε_int : Integrable ε μ :=
    Integrable.of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hL_int : Integrable (fun ω ↦ Dynamics.logisticMap r (X ω)) μ :=
    integrable_logisticMap_comp hX
  have hL_indep : (fun ω ↦ Dynamics.logisticMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (Dynamics.continuous_logisticMap r).measurable measurable_id
  have hvar : Var[X; μ] = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hX
  calc
    ∫ ω, X₁ ω ∂μ
        = ∫ ω, Dynamics.logisticMap r (X ω) * ε ω ∂μ := integral_congr_ae hstep
    _ = (∫ ω, Dynamics.logisticMap r (X ω) ∂μ) * ∫ ω, ε ω ∂μ :=
          IndepFun.integral_fun_mul_eq_mul_integral hL_indep hL_int.aestronglyMeasurable
            hε_int.aestronglyMeasurable
    _ = ∫ ω, Dynamics.logisticMap r (X ω) ∂μ := by rw [hε_mean, mul_one]
    _ = ∫ ω, (r * X ω - r * X ω ^ 2) ∂μ := by
          refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
          dsimp only
          rw [Dynamics.logisticMap_apply]
          ring
    _ = r * ∫ ω, X ω ∂μ - r * ∫ ω, X ω ^ 2 ∂μ := by
          rw [integral_sub (hX1.const_mul r) (hX2.const_mul r), integral_const_mul,
            integral_const_mul]
    _ = Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ] := by
          rw [hvar, Dynamics.logisticMap_apply]
          ring

/-- Exact deviation identity for the stochastic logistic expectation:
`|∫ ω, X₁ ω ∂μ - Dynamics.logisticMap r (∫ ω, X ω ∂μ)| = |r| * Var[X; μ]`. -/
theorem abs_integral_stochasticLogistic_sub_logisticMap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} {X X₁ ε : Ω → ℝ}
    (hX : MemLp X 2 μ) (hindep : IndepFun X ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    |∫ ω, X₁ ω ∂μ - Dynamics.logisticMap r (∫ ω, X ω ∂μ)| = |r| * Var[X; μ] := by
  rw [integral_stochasticLogistic_eq hX hindep hε_mean hstep]
  have hsub : Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ] -
      Dynamics.logisticMap r (∫ ω, X ω ∂μ) = -(r * Var[X; μ]) := by ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (variance_nonneg X μ)]

/-- Gamma-distributed specialization of the stochastic logistic integrability and expectation
identity: if `Measure.map X μ = gammaScaleMeasure k θ` (`0 < k`, `0 < θ`), then `X₁` is
integrable and `∫ ω, X₁ ω ∂μ = Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ]`. -/
theorem integral_stochasticLogistic_eq_of_map_eq_gammaScaleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r k θ : ℝ} {X X₁ ε : Ω → ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ Dynamics.logisticMap r (X ω) * ε ω) :
    Integrable X₁ μ ∧ ∫ ω, X₁ ω ∂μ = Dynamics.logisticMap r (∫ ω, X ω ∂μ) - r * Var[X; μ] := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_eq_gammaScaleMeasure hk hθ hX
  have hLp : MemLp X 2 μ := memLp_of_map_eq_gammaScaleMeasure hk hθ hX 2
  exact ⟨integrable_stochasticLogistic_next hLp hindep hε_mean hstep,
    integral_stochasticLogistic_eq hLp hindep hε_mean hstep⟩

/-- Small-variance convergence of the stochastic logistic expectation to its deterministic
counterpart as `θ → 0⁺` (`𝓝[>] 0`) for fixed shape `k > 0`. -/
theorem tendsto_stochasticLogistic_integral_sub {Ω : ℝ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {μ : ∀ θ, Measure (Ω θ)} {r k : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ} (hk : 0 < k)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ Dynamics.logisticMap r (X θ ω) * ε θ ω) :
    Tendsto (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - Dynamics.logisticMap r (∫ ω, X θ ω ∂(μ θ)))
      (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - Dynamics.logisticMap r (∫ ω, X θ ω ∂(μ θ))) =ᶠ[𝓝[>] 0]
      fun θ ↦ -(r * (k * θ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    have hlog := (integral_stochasticLogistic_eq_of_map_eq_gammaScaleMeasure hk hθ (hX θ hθ)
      (hindep θ hθ) (hε_mean θ hθ) (hstep θ hθ)).2
    rw [hlog, variance_of_map_eq_gammaScaleMeasure hk hθ (hX θ hθ)]
    ring
  have hlim : Tendsto (fun θ : ℝ ↦ -(r * (k * θ ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun θ : ℝ ↦ -(r * (k * θ ^ 2)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim.congr' heq.symm

end StochasticLogistic

/-! ### Section 2: Stochastic Ricker Exact Integrability and Expectation -/

section StochasticRickerExact

private lemma rickerMap_eq_exp_mul {r x : ℝ} :
    rickerMap r x = Real.exp r * (x * Real.exp (-(r * x))) := by
  rw [rickerMap_apply, mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  ring

private lemma integrable_rickerMap_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r k θ : ℝ} {X : Ω → ℝ} (hk : 0 < k) (hθ : 0 < θ) (hr : -θ⁻¹ < r)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) :
    Integrable (fun ω ↦ rickerMap r (X ω)) μ := by
  have hint := (integrable_mul_exp_of_map_eq_gammaScaleMeasure hk hθ hr hX).const_mul (Real.exp r)
  refine hint.congr (ae_of_all μ fun ω ↦ ?_)
  exact rickerMap_eq_exp_mul.symm

/-- Integrability of the next state `X₁` in the stochastic Ricker equation
`X₁ =ᵐ[μ] (fun ω ↦ rickerMap r (X ω) * ε ω)` when `X` has law `gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`), `-θ⁻¹ < r`, and `ε` is independent of `X` with mean `1`. -/
theorem integrable_stochasticRicker_of_map_eq_gammaScaleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r k θ : ℝ} {X X₁ ε : Ω → ℝ} (hk : 0 < k) (hθ : 0 < θ) (hr : -θ⁻¹ < r)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω) :
    Integrable X₁ μ := by
  have hε_int : Integrable ε μ :=
    Integrable.of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hR_int : Integrable (fun ω ↦ rickerMap r (X ω)) μ :=
    integrable_rickerMap_comp hk hθ hr hX
  have hR_indep : (fun ω ↦ rickerMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (measurable_rickerMap r) measurable_id
  exact (IndepFun.integrable_mul hR_indep hR_int hε_int).congr hstep.symm

/-- **Exact stochastic Ricker expectation**: when `Measure.map X μ = gammaScaleMeasure k θ`
(`0 < k`, `0 < θ`), `-θ⁻¹ < r`, `IndepFun X ε μ`, `∫ ω, ε ω ∂μ = 1`, and
`X₁ =ᵐ[μ] (fun ω ↦ rickerMap r (X ω) * ε ω)`,
`∫ ω, X₁ ω ∂μ = k * θ * Real.exp r / (1 + r * θ) ^ (k + 1)`. -/
theorem integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r k θ : ℝ} {X X₁ ε : Ω → ℝ} (hk : 0 < k) (hθ : 0 < θ) (hr : -θ⁻¹ < r)
    (hX : Measure.map X μ = gammaScaleMeasure k θ) (hindep : IndepFun X ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 1)
    (hstep : X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω) :
    ∫ ω, X₁ ω ∂μ = k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) := by
  have hε_int : Integrable ε μ :=
    Integrable.of_integral_ne_zero (by rw [hε_mean]; exact one_ne_zero)
  have hR_int : Integrable (fun ω ↦ rickerMap r (X ω)) μ :=
    integrable_rickerMap_comp hk hθ hr hX
  have hR_indep : (fun ω ↦ rickerMap r (X ω)) ⟂ᵢ[μ] ε :=
    hindep.comp (measurable_rickerMap r) measurable_id
  calc
    ∫ ω, X₁ ω ∂μ
        = ∫ ω, rickerMap r (X ω) * ε ω ∂μ := integral_congr_ae hstep
    _ = (∫ ω, rickerMap r (X ω) ∂μ) * ∫ ω, ε ω ∂μ :=
          IndepFun.integral_fun_mul_eq_mul_integral hR_indep hR_int.aestronglyMeasurable
            hε_int.aestronglyMeasurable
    _ = ∫ ω, rickerMap r (X ω) ∂μ := by rw [hε_mean, mul_one]
    _ = ∫ ω, Real.exp r * (X ω * Real.exp (-(r * X ω))) ∂μ := by
          refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
          exact rickerMap_eq_exp_mul
    _ = Real.exp r * ∫ ω, X ω * Real.exp (-(r * X ω)) ∂μ := integral_const_mul _ _
    _ = Real.exp r * (k * θ / (1 + r * θ) ^ (k + 1)) := by
          rw [integral_mul_exp_of_map_eq_gammaScaleMeasure hk hθ hr hX]
    _ = k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) := by ring

end StochasticRickerExact

/-! ### Section 3: Private Analytic Bounds and Asymptotics for Ricker Convergence -/

section RickerAnalyticHelpers

private lemma sub_log_one_add_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    t - Real.log (1 + t) ≤ t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x + Real.log (1 + x)
  have hcont : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_)
    have hx0 : (0 : ℝ) ≤ x := hx
    linarith
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (x - 1 + (1 + x)⁻¹) x := fun x hx ↦ by
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1x : 1 + x ≠ 0 := by linarith
    have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y) (x - 1) x := by
      have hp := (((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_id x))
      refine hp.congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 + x)⁻¹ x := by
      have hl := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1x
      refine hl.congr_deriv ?_
      simp
    exact hpoly.add hlog
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx_pos : (0 : ℝ) < x := by rwa [interior_Ici] at hx
    have h1x : 0 < 1 + x := by linarith
    rw [(hderiv x hx_pos.le).deriv]
    have heq : x - 1 + (1 + x)⁻¹ = x ^ 2 / (1 + x) := by
      field_simp [h1x.ne']
      ring
    rw [heq]
    positivity
  have h0 : f 0 ≤ f t := hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
  dsimp only [f] at h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.log_one] at h0
  linarith

private lemma gamma_ricker_expectation_factorization {k θ r : ℝ} (hθ : 0 < θ) (hr : -θ⁻¹ < r) :
    k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) =
      k * θ * Real.exp (r * (1 - k * θ)) *
        Real.exp (k * (r * θ - Real.log (1 + r * θ)) - Real.log (1 + r * θ)) := by
  have h1rθ : 0 < 1 + r * θ := by
    have hmul := mul_lt_mul_of_pos_right hr hθ
    rw [neg_mul, inv_mul_cancel₀ hθ.ne'] at hmul
    linarith
  have hexp_log : Real.exp (-(k + 1) * Real.log (1 + r * θ)) = ((1 + r * θ) ^ (k + 1))⁻¹ := by
    rw [← Real.rpow_neg h1rθ.le, Real.rpow_def_of_pos h1rθ]
    congr 1
    ring
  have hexp_split :
      Real.exp (r * (1 - k * θ)) *
          Real.exp (k * (r * θ - Real.log (1 + r * θ)) - Real.log (1 + r * θ)) =
        Real.exp r * Real.exp (-(k + 1) * Real.log (1 + r * θ)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc (k * θ), hexp_split, div_eq_mul_inv, hexp_log]
  ring

private lemma abs_gamma_ricker_sub_rickerMap_le_of_nonneg {r k θ : ℝ} (hr : 0 ≤ r) (hk : 0 < k)
    (hθ : 0 < θ) (hvar : k * θ ^ 2 ≤ 1) :
    |k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) - rickerMap r (k * θ)| ≤
      r * Real.exp (r + r ^ 2 / 2) * (k * θ ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [rickerMap_apply]
  · have hr_neg : -θ⁻¹ < r := (neg_lt_zero.mpr (inv_pos.mpr hθ)).trans hr_pos
    have h1rθ_ge : 1 ≤ 1 + r * θ := by linarith [mul_pos hr_pos hθ]
    have h1rθ_pos : 0 < 1 + r * θ := by linarith
    let u : ℝ := k * (r * θ - Real.log (1 + r * θ)) - Real.log (1 + r * θ)
    have hdiff :
        k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) - rickerMap r (k * θ) =
          k * θ * Real.exp (r * (1 - k * θ)) * (Real.exp u - 1) := by
      rw [gamma_ricker_expectation_factorization hθ hr_neg, rickerMap_apply]
      dsimp only [u]
      ring
    rw [hdiff, abs_mul, abs_of_pos (mul_pos (mul_pos hk hθ) (Real.exp_pos _))]
    have hlog_nn : 0 ≤ Real.log (1 + r * θ) := Real.log_nonneg h1rθ_ge
    have hlog_le : Real.log (1 + r * θ) ≤ r * θ := by
      linarith [Real.log_le_sub_one_of_pos h1rθ_pos]
    have hsub_nn : 0 ≤ r * θ - Real.log (1 + r * θ) := sub_nonneg.mpr hlog_le
    by_cases hu : 0 ≤ u
    · have hu_le_var : u ≤ r ^ 2 / 2 * (k * θ ^ 2) := by
        have h1 : r * θ - Real.log (1 + r * θ) ≤ (r * θ) ^ 2 / 2 :=
          sub_log_one_add_le_half_sq (mul_pos hr_pos hθ).le
        have h2 : u ≤ k * ((r * θ) ^ 2 / 2) := by
          dsimp only [u]
          linarith [mul_le_mul_of_nonneg_left h1 hk.le]
        linarith [show k * ((r * θ) ^ 2 / 2) = r ^ 2 / 2 * (k * θ ^ 2) by ring]
      have hu_le_half : u ≤ r ^ 2 / 2 := by
        calc u ≤ r ^ 2 / 2 * (k * θ ^ 2) := hu_le_var
          _ ≤ r ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hvar (by positivity)
          _ = r ^ 2 / 2 := mul_one _
      have hexp_sub_le : |Real.exp u - 1| ≤ r ^ 2 / 2 * Real.exp (r ^ 2 / 2) * (k * θ ^ 2) := by
        have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        have hneg := Real.add_one_le_exp (-u)
        have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        have hstep1 : Real.exp u - 1 ≤ u * Real.exp u := by linarith
        have hstep2 : u * Real.exp u ≤ (r ^ 2 / 2 * (k * θ ^ 2)) * Real.exp (r ^ 2 / 2) :=
          mul_le_mul hu_le_var (Real.exp_le_exp.mpr hu_le_half) (Real.exp_pos _).le (by positivity)
        linarith [show (r ^ 2 / 2 * (k * θ ^ 2)) * Real.exp (r ^ 2 / 2) =
          r ^ 2 / 2 * Real.exp (r ^ 2 / 2) * (k * θ ^ 2) by ring]
      have hkθ_exp : k * θ * Real.exp (r * (1 - k * θ)) ≤ Real.exp r / r := by
        have hadd := Real.add_one_le_exp (r * (k * θ))
        have h1 : k * θ * Real.exp (-(r * (k * θ))) ≤ r⁻¹ := by
          have hle_exp : r * (k * θ) ≤ Real.exp (r * (k * θ)) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos (-(r * (k * θ)))).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hr_pos).le
          rw [mul_one] at hmul2
          rwa [show r⁻¹ * (r * (k * θ) * Real.exp (-(r * (k * θ)))) =
            k * θ * Real.exp (-(r * (k * θ))) by field_simp [hr_pos.ne']] at hmul2
        have hsplit : Real.exp (r * (1 - k * θ)) = Real.exp r * Real.exp (-(r * (k * θ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit, show k * θ * (Real.exp r * Real.exp (-(r * (k * θ)))) =
          Real.exp r * (k * θ * Real.exp (-(r * (k * θ)))) by ring, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos r).le
      have hprod :
          k * θ * Real.exp (r * (1 - k * θ)) * |Real.exp u - 1| ≤
            (Real.exp r / r) * (r ^ 2 / 2 * Real.exp (r ^ 2 / 2) * (k * θ ^ 2)) :=
        mul_le_mul hkθ_exp hexp_sub_le (abs_nonneg _) (by positivity)
      have hsimp :
          (Real.exp r / r) * (r ^ 2 / 2 * Real.exp (r ^ 2 / 2) * (k * θ ^ 2)) =
            (r / 2 * Real.exp (r + r ^ 2 / 2)) * (k * θ ^ 2) := by
        rw [Real.exp_add]
        field_simp [hr_pos.ne']
      rw [hsimp] at hprod
      have hhalf : r / 2 * Real.exp (r + r ^ 2 / 2) ≤ r * Real.exp (r + r ^ 2 / 2) := by
        nlinarith [Real.exp_pos (r + r ^ 2 / 2)]
      exact hprod.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
    · push Not at hu
      have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
      have hexp_sub_le : |Real.exp u - 1| ≤ r * θ := by
        rw [abs_of_neg (sub_neg.mpr hexp_lt), neg_sub]
        have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
        have h2 : -u ≤ Real.log (1 + r * θ) := by
          dsimp only [u]
          linarith [mul_nonneg hk.le hsub_nn]
        exact h1.trans (h2.trans hlog_le)
      have hexp_le : Real.exp (r * (1 - k * θ)) ≤ Real.exp r := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_pos hr_pos (mul_pos hk hθ)]
      calc
        k * θ * Real.exp (r * (1 - k * θ)) * |Real.exp u - 1|
            ≤ k * θ * Real.exp r * (r * θ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hexp_sub_le
                (abs_nonneg _) (by positivity)
        _ = r * Real.exp r * (k * θ ^ 2) := by ring
        _ ≤ r * Real.exp (r + r ^ 2 / 2) * (k * θ ^ 2) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr_pos.le)
                (by positivity)
              exact Real.exp_le_exp.mpr (by linarith [sq_nonneg r])

private lemma abs_log_one_add_le_two_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have ht1 : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h0 := Real.abs_log_sub_add_sum_range_le ht1 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_neg_eq_add, zero_add, pow_one,
    abs_neg] at h0
  have hden : (1 / 2 : ℝ) ≤ 1 - |t| := by linarith
  calc
    |Real.log (1 + t)| ≤ |t| / (1 - |t|) := h0
    _ ≤ |t| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) hden
    _ = 2 * |t| := by ring

private lemma abs_sub_log_one_add_le_two_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t - Real.log (1 + t)| ≤ 2 * t ^ 2 := by
  have ht1 : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h1 := Real.abs_log_sub_add_sum_range_le ht1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, sub_neg_eq_add,
    Nat.reduceAdd, abs_neg, sq_abs] at h1
  have hrew : |-t + Real.log (1 + t)| = |t - Real.log (1 + t)| := by
    rw [← abs_neg (-t + Real.log (1 + t))]
    congr 1
    ring
  rw [hrew] at h1
  have hden : (1 / 2 : ℝ) ≤ 1 - |t| := by linarith
  calc
    |t - Real.log (1 + t)| ≤ t ^ 2 / (1 - |t|) := h1
    _ ≤ t ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) hden
    _ = 2 * t ^ 2 := by ring

private lemma abs_sub_half_sq_sub_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t - t ^ 2 / 2 - Real.log (1 + t)| ≤ 2 * |t| ^ 3 := by
  have ht1 : |(-t)| < 1 := by rw [abs_neg]; linarith
  have h2 := Real.abs_log_sub_add_sum_range_le ht1 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, Nat.reduceAdd, neg_sq,
    sub_neg_eq_add, abs_neg] at h2
  norm_num only [Nat.cast_one] at h2
  have hrew : |-t + t ^ 2 / 2 + Real.log (1 + t)| = |t - t ^ 2 / 2 - Real.log (1 + t)| := by
    rw [← abs_neg (-t + t ^ 2 / 2 + Real.log (1 + t))]
    congr 1
    ring
  rw [hrew] at h2
  have hden : (1 / 2 : ℝ) ≤ 1 - |t| := by linarith
  calc
    |t - t ^ 2 / 2 - Real.log (1 + t)| ≤ |t| ^ 3 / (1 - |t|) := h2
    _ ≤ |t| ^ 3 / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * |t| ^ 3 := by ring

private lemma abs_mul_le_half_of_le {r θ : ℝ} (hθ : 0 < θ) (h : θ ≤ 1 / (2 * (|r| + 1))) :
    |r * θ| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_pos hθ]
  calc
    |r| * θ ≤ |r| * (1 / (2 * (|r| + 1))) := mul_le_mul_of_nonneg_left h (abs_nonneg r)
    _ ≤ (|r| + 1) * (1 / (2 * (|r| + 1))) := by gcongr; linarith
    _ = 1 / 2 := by field_simp

private lemma neg_inv_lt_of_abs_mul_le_half {r θ : ℝ} (hθ : 0 < θ) (ht : |r * θ| ≤ 1 / 2) :
    -θ⁻¹ < r := by
  have hlt : -(r * θ) < 1 := lt_of_le_of_lt (neg_le_abs _) (lt_of_le_of_lt ht (by norm_num))
  have hmul : -1 < r * θ := by linarith
  have hdiv := div_lt_div_of_pos_right hmul hθ
  rwa [neg_div, one_div, mul_div_cancel_right₀ r hθ.ne'] at hdiv

private lemma two_mul_quad_add_abs_le_one {r a θ : ℝ} (hθ : 0 < θ) (ha : 0 ≤ a)
    (hu : θ ≤ 1 / (4 * (r ^ 2 * a + |r| + 1))) :
    2 * (r ^ 2 * (a * θ) + |r| * θ) ≤ 1 := by
  have hpos : 0 < r ^ 2 * a + |r| + 1 := by positivity
  calc
    2 * (r ^ 2 * (a * θ) + |r| * θ) ≤ 2 * (r ^ 2 * a + |r| + 1) * θ := by nlinarith
    _ ≤ 2 * (r ^ 2 * a + |r| + 1) * (1 / (4 * (r ^ 2 * a + |r| + 1))) := by gcongr
    _ = 1 / 2 := by field_simp [hpos.ne']; ring
    _ ≤ 1 := by norm_num

private lemma exp_sub_mul_le_of_le_one {r k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    Real.exp (r * (1 - k * θ)) ≤ Real.exp (|r| * (1 + k)) := by
  refine Real.exp_le_exp.mpr ?_
  calc
    r * (1 - k * θ) ≤ |r * (1 - k * θ)| := le_abs_self _
    _ = |r| * |1 - k * θ| := abs_mul _ _
    _ ≤ |r| * (1 + k) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
          have hkθ_le : k * θ ≤ k := by nlinarith
          exact (abs_sub 1 (k * θ)).trans (by
            simp only [abs_one, abs_of_pos (mul_pos hk hθ)]
            linarith)

private lemma abs_gamma_ricker_secondOrder_le {r k θ : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (ht : |r * θ| ≤ 1 / 2) (hu_small : 2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ≤ 1) :
    |k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) - rickerMap r (k * θ) -
        Real.exp (r * (1 - k * θ)) * (r ^ 2 * (k * θ) / 2 - r) * (k * θ ^ 2)| ≤
      k * θ * Real.exp (r * (1 - k * θ)) *
        (4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 +
          2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2) := by
  have hr_neg : -θ⁻¹ < r := neg_inv_lt_of_abs_mul_le_half hθ ht
  let u : ℝ := k * (r * θ - Real.log (1 + r * θ)) - Real.log (1 + r * θ)
  let w : ℝ := k * (r * θ) ^ 2 / 2 - r * θ
  have hrew :
      k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) - rickerMap r (k * θ) -
          Real.exp (r * (1 - k * θ)) * (r ^ 2 * (k * θ) / 2 - r) * (k * θ ^ 2) =
        k * θ * Real.exp (r * (1 - k * θ)) * (Real.exp u - 1 - w) := by
    rw [gamma_ricker_expectation_factorization hθ hr_neg, rickerMap_apply]
    dsimp only [u, w]
    ring
  have hu_bound : |u| ≤ 2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) := by
    have hlog1 := abs_sub_log_one_add_le_two_sq ht
    have hlog0 := abs_log_one_add_le_two_abs ht
    calc
      |u| = |k * (r * θ - Real.log (1 + r * θ)) - Real.log (1 + r * θ)| := rfl
      _ ≤ |k * (r * θ - Real.log (1 + r * θ))| + |Real.log (1 + r * θ)| := abs_sub _ _
      _ = k * |r * θ - Real.log (1 + r * θ)| + |Real.log (1 + r * θ)| := by
            rw [abs_mul, abs_of_pos hk]
      _ ≤ k * (2 * (r * θ) ^ 2) + 2 * |r * θ| :=
            add_le_add (mul_le_mul_of_nonneg_left hlog1 hk.le) hlog0
      _ = 2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) := by
            rw [abs_mul, abs_of_pos hθ]
            ring
  have hexp_err : |Real.exp u - 1 - u| ≤ 4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (hu_bound.trans hu_small)
    have hu_sq : u ^ 2 ≤ (2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ)) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_bound 2
    linarith [show (2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ)) ^ 2 =
      4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 by ring]
  have huw_err : |u - w| ≤ 2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2 := by
    have hsub : u - w =
        k * (r * θ - (r * θ) ^ 2 / 2 - Real.log (1 + r * θ)) +
          (r * θ - Real.log (1 + r * θ)) := by
      dsimp only [u, w]
      ring
    rw [hsub]
    have h2 := abs_sub_half_sq_sub_log_one_add_le ht
    have h1 := abs_sub_log_one_add_le_two_sq ht
    calc
      |k * (r * θ - (r * θ) ^ 2 / 2 - Real.log (1 + r * θ)) + (r * θ - Real.log (1 + r * θ))|
          ≤ |k * (r * θ - (r * θ) ^ 2 / 2 - Real.log (1 + r * θ))| +
              |r * θ - Real.log (1 + r * θ)| := abs_add_le _ _
      _ = k * |r * θ - (r * θ) ^ 2 / 2 - Real.log (1 + r * θ)| +
            |r * θ - Real.log (1 + r * θ)| := by rw [abs_mul, abs_of_pos hk]
      _ ≤ k * (2 * |r * θ| ^ 3) + 2 * (r * θ) ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left h2 hk.le) h1
      _ = 2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2 := by
            rw [abs_mul, abs_of_pos hθ, mul_pow]
            ring
  have htot : |Real.exp u - 1 - w| ≤
      4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 + 2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2 := by
    have hsplit : Real.exp u - 1 - w = (Real.exp u - 1 - u) + (u - w) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hexp_err huw_err).trans_eq (by ring))
  rw [hrew, abs_mul, abs_of_pos (mul_pos (mul_pos hk hθ) (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left htot (by positivity)

end RickerAnalyticHelpers

/-! ### Section 4: Stochastic Ricker Non-Asymptotic Bound and Asymptotic Expansions -/

section StochasticRickerConvergence

/-- **Uniform non-asymptotic `O(Var(X))` bound for the stochastic Ricker model (`r ≥ 0`)**:
for every `r ≥ 0`, there exists `C ≥ 0` such that for any probability space `(Ω, μ)` and any
`X ~ Gamma(k, θ)` (`0 < k`, `0 < θ`, `k * θ ^ 2 ≤ 1`) with independent unit-mean perturbation `ε`
and `X₁ =ᵐ[μ] (fun ω ↦ rickerMap r (X ω) * ε ω)`,
`|∫ ω, X₁ ω ∂μ - rickerMap r (∫ ω, X ω ∂μ)| ≤ C * Var[X; μ]`. -/
theorem abs_integral_stochasticRicker_sub_rickerMap_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k θ : ℝ} {X X₁ ε : Ω → ℝ},
      0 < k → 0 < θ → k * θ ^ 2 ≤ 1 →
      Measure.map X μ = gammaScaleMeasure k θ →
      IndepFun X ε μ → (∫ ω, ε ω ∂μ = 1) →
      (X₁ =ᵐ[μ] fun ω ↦ rickerMap r (X ω) * ε ω) →
      |∫ ω, X₁ ω ∂μ - rickerMap r (∫ ω, X ω ∂μ)| ≤ C * Var[X; μ] := by
  refine ⟨r * Real.exp (r + r ^ 2 / 2), by positivity, ?_⟩
  intro Ω _ μ k θ X X₁ ε hk hθ hvar hX hindep hε_mean hstep
  have hr_neg : -θ⁻¹ < r := (neg_lt_zero.mpr (inv_pos.mpr hθ)).trans_le hr
  rw [integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure hk hθ hr_neg hX hindep hε_mean hstep,
    integral_of_map_eq_gammaScaleMeasure hk hθ hX, variance_of_map_eq_gammaScaleMeasure hk hθ hX]
  exact abs_gamma_ricker_sub_rickerMap_le_of_nonneg hr hk hθ hvar

/-- **Second-order asymptotic expansion of the stochastic Ricker expectation**: for fixed `k > 0`
and arbitrary `r : ℝ`, under `Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ` with independent
unit-mean perturbations `ε θ`,
`∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r (k * θ) -`
`Real.exp (r * (1 - k * θ)) * (r ^ 2 * (k * θ) / 2 - r) * Var[X θ; μ θ]` is
`O(Var[X θ; μ θ] ^ (3 / 2))` as `θ → 0⁺`. -/
theorem isBigO_stochasticRicker_secondOrder {Ω : ℝ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {μ : ∀ θ, Measure (Ω θ)} {r k : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ} (hk : 0 < k)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r (k * θ) -
        Real.exp (r * (1 - k * θ)) * (r ^ 2 * (k * θ) / 2 - r) * Var[X θ; μ θ]) =O[𝓝[>] 0]
      (fun θ ↦ Var[X θ; μ θ] ^ (3 / 2 : ℝ)) := by
  let δ : ℝ := min 1 (min (1 / (2 * (|r| + 1))) (1 / (4 * (r ^ 2 * k + |r| + 1))))
  have hδ_pos : 0 < δ := by positivity
  let C : ℝ := k * Real.exp (|r| * (1 + k)) *
      (4 * (r ^ 2 * k + |r|) ^ 2 + 2 * k * |r| ^ 3 + 2 * r ^ 2) / k ^ (3 / 2 : ℝ)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with θ hθ
  have hθ_pos : 0 < θ := hθ.1
  have hθ_le_1 : θ ≤ 1 := hθ.2.le.trans (min_le_left _ _)
  have hθ_le_r : θ ≤ 1 / (2 * (|r| + 1)) :=
    hθ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_le_u : θ ≤ 1 / (4 * (r ^ 2 * k + |r| + 1)) :=
    hθ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : |r * θ| ≤ 1 / 2 := abs_mul_le_half_of_le hθ_pos hθ_le_r
  have hu_small : 2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ≤ 1 := by
    have hθ_sq : θ ^ 2 ≤ θ := by nlinarith
    exact (by gcongr : 2 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ≤
      2 * (r ^ 2 * (k * θ) + |r| * θ)).trans (two_mul_quad_add_abs_le_one hθ_pos hk.le hθ_le_u)
  have hr_neg : -θ⁻¹ < r := neg_inv_lt_of_abs_mul_le_half hθ_pos ht
  have hvar : Var[X θ; μ θ] = k * θ ^ 2 :=
    variance_of_map_eq_gammaScaleMeasure hk hθ_pos (hX θ hθ_pos)
  have hint : ∫ ω, X₁ θ ω ∂(μ θ) = k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) :=
    integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure hk hθ_pos hr_neg
      (hX θ hθ_pos) (hindep θ hθ_pos) (hε_mean θ hθ_pos) (hstep θ hθ_pos)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hvar, hint,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hmain := abs_gamma_ricker_secondOrder_le hk hθ_pos ht hu_small
  have hexp_le : Real.exp (r * (1 - k * θ)) ≤ Real.exp (|r| * (1 + k)) :=
    exp_sub_mul_le_of_le_one hk hθ_pos hθ_le_1
  have hpoly_le :
      4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 + 2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2 ≤
        (4 * (r ^ 2 * k + |r|) ^ 2 + 2 * k * |r| ^ 3 + 2 * r ^ 2) * θ ^ 2 := by
    have hθ_sq : θ ^ 2 ≤ θ := by nlinarith
    have hθ_cu : θ ^ 3 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
    have h1 : r ^ 2 * (k * θ ^ 2) + |r| * θ ≤ (r ^ 2 * k + |r|) * θ := by
      calc
        r ^ 2 * (k * θ ^ 2) + |r| * θ ≤ r ^ 2 * (k * θ) + |r| * θ := by gcongr
        _ = (r ^ 2 * k + |r|) * θ := by ring
    have h1_sq : (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 ≤ ((r ^ 2 * k + |r|) * θ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc
      4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 + 2 * k * |r| ^ 3 * θ ^ 3 + 2 * r ^ 2 * θ ^ 2
          ≤ 4 * ((r ^ 2 * k + |r|) * θ) ^ 2 + 2 * k * |r| ^ 3 * θ ^ 2 + 2 * r ^ 2 * θ ^ 2 := by
            gcongr
      _ = (4 * (r ^ 2 * k + |r|) ^ 2 + 2 * k * |r| ^ 3 + 2 * r ^ 2) * θ ^ 2 := by ring
  have hvar_rpow : (k * θ ^ 2) ^ (3 / 2 : ℝ) = k ^ (3 / 2 : ℝ) * θ ^ 3 := by
    rw [Real.mul_rpow hk.le (sq_nonneg θ)]
    congr 1
    rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ_pos.le]
    norm_num
  have hcomb :
      k * θ * Real.exp (r * (1 - k * θ)) *
          (4 * (r ^ 2 * (k * θ ^ 2) + |r| * θ) ^ 2 + 2 * k * |r| ^ 3 * θ ^ 3 +
            2 * r ^ 2 * θ ^ 2) ≤
        k * θ * Real.exp (|r| * (1 + k)) *
          ((4 * (r ^ 2 * k + |r|) ^ 2 + 2 * k * |r| ^ 3 + 2 * r ^ 2) * θ ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hpoly_le (by positivity)
      (by positivity)
  have heq_rhs :
      k * θ * Real.exp (|r| * (1 + k)) *
          ((4 * (r ^ 2 * k + |r|) ^ 2 + 2 * k * |r| ^ 3 + 2 * r ^ 2) * θ ^ 2) =
        C * (k * θ ^ 2) ^ (3 / 2 : ℝ) := by
    rw [hvar_rpow]
    have hk_rpow : k ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
    dsimp only [C]
    field_simp [hk_rpow]
  exact hmain.trans (hcomb.trans_eq heq_rhs)

/-- **First-order `O(Var(X))` convergence for the stochastic Ricker model**: for fixed `k > 0`
and arbitrary `r : ℝ`, under `Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ` with independent
unit-mean perturbations `ε θ`,
`∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r (∫ ω, X θ ω ∂(μ θ)) =O[𝓝[>] 0] Var[X θ; μ θ]`. -/
theorem isBigO_stochasticRicker_integral_sub_rickerMap {Ω : ℝ → Type*}
    [∀ θ, MeasurableSpace (Ω θ)] {μ : ∀ θ, Measure (Ω θ)} {r k : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ}
    (hk : 0 < k)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r (∫ ω, X θ ω ∂(μ θ))) =O[𝓝[>] 0]
      (fun θ ↦ Var[X θ; μ θ]) := by
  have h2 := isBigO_stochasticRicker_secondOrder hk hX hindep hε_mean hstep
  have hrpow : (fun θ ↦ Var[X θ; μ θ] ^ (3 / 2 : ℝ)) =O[𝓝[>] 0] (fun θ ↦ Var[X θ; μ θ]) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hδ : 0 < 1 / Real.sqrt k := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with θ hθ
    have hθ_pos : 0 < θ := hθ.1
    have hvar : Var[X θ; μ θ] = k * θ ^ 2 :=
      variance_of_map_eq_gammaScaleMeasure hk hθ_pos (hX θ hθ_pos)
    have hvar_le : k * θ ^ 2 ≤ 1 := by
      have hsq : θ ^ 2 ≤ (1 / Real.sqrt k) ^ 2 :=
        pow_le_pow_left₀ hθ_pos.le hθ.2.le 2
      rw [div_pow, one_pow, Real.sq_sqrt hk.le] at hsq
      calc
        k * θ ^ 2 ≤ k * (1 / k) := mul_le_mul_of_nonneg_left hsq hk.le
        _ = 1 := mul_one_div_cancel hk.ne'
    rw [hvar, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_nonneg (by positivity), one_mul]
    have hsplit : (k * θ ^ 2) ^ (3 / 2 : ℝ) = (k * θ ^ 2) * (k * θ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    have hhalf : (k * θ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) hvar_le (by norm_num)
    rw [hsplit]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hhalf (by positivity)
  have hlin :
      (fun θ ↦ Real.exp (r * (1 - k * θ)) * (r ^ 2 * (k * θ) / 2 - r) * Var[X θ; μ θ]) =O[𝓝[>] 0]
        (fun θ ↦ Var[X θ; μ θ]) := by
    refine Asymptotics.IsBigO.of_bound
      (Real.exp (|r| * (1 + k)) * (r ^ 2 * k / 2 + |r|)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    have hθ_pos : 0 < θ := hθ.1
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hexp_le : Real.exp (r * (1 - k * θ)) ≤ Real.exp (|r| * (1 + k)) :=
      exp_sub_mul_le_of_le_one hk hθ_pos hθ.2.le
    have hcoef_le : |r ^ 2 * (k * θ) / 2 - r| ≤ r ^ 2 * k / 2 + |r| := by
      calc
        |r ^ 2 * (k * θ) / 2 - r| ≤ |r ^ 2 * (k * θ) / 2| + |r| := abs_sub _ _
        _ = r ^ 2 * k / 2 * θ + |r| := by
              rw [abs_of_nonneg (by positivity : 0 ≤ r ^ 2 * (k * θ) / 2)]
              ring
        _ ≤ r ^ 2 * k / 2 * 1 + |r| := by
              gcongr
              exact hθ.2.le
        _ = r ^ 2 * k / 2 + |r| := by ring
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hexp_le hcoef_le (abs_nonneg _) (by positivity)
  have hsum := (h2.trans hrpow).add hlin
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  rw [integral_of_map_eq_gammaScaleMeasure hk hθ (hX θ hθ)]
  ring

/-- Small-variance convergence of the stochastic Ricker expectation to its deterministic
counterpart as `θ → 0⁺` (`𝓝[>] 0`) for fixed shape `k > 0`. -/
theorem tendsto_stochasticRicker_integral_sub {Ω : ℝ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {μ : ∀ θ, Measure (Ω θ)} {r k : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ} (hk : 0 < k)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure k θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    Tendsto (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r (∫ ω, X θ ω ∂(μ θ)))
      (𝓝[>] 0) (𝓝 0) := by
  have ho := isBigO_stochasticRicker_integral_sub_rickerMap hk hX hindep hε_mean hstep
  have hvar_tendsto : Tendsto (fun θ ↦ Var[X θ; μ θ]) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun θ ↦ Var[X θ; μ θ]) =ᶠ[𝓝[>] 0] fun θ ↦ k * θ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      exact variance_of_map_eq_gammaScaleMeasure hk hθ (hX θ hθ)
    have hcont : Continuous fun θ : ℝ ↦ k * θ ^ 2 := by fun_prop
    have hlim : Tendsto (fun θ : ℝ ↦ k * θ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' heq.symm
  exact ho.trans_tendsto hvar_tendsto

/-- **Fixed-mean second-order asymptotic expansion for the stochastic Ricker model**: for fixed
mean `y > 0` and `r : ℝ`, if `Measure.map (X θ) (μ θ) = gammaScaleMeasure (y / θ) θ` (`θ > 0`)
with independent unit-mean perturbations `ε θ`, then `∫ X₁ θ` satisfies
`∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r y - Real.exp (r * (1 - y)) * (r ^ 2 * y / 2 - r) *`
`Var[X θ; μ θ] =O[𝓝[>] 0] (fun θ ↦ Var[X θ; μ θ] ^ 2)`. -/
theorem isBigO_stochasticRicker_fixedMean_secondOrder {Ω : ℝ → Type*}
    [∀ θ, MeasurableSpace (Ω θ)] {μ : ∀ θ, Measure (Ω θ)} {r y : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ}
    (hy : 0 < y)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure (y / θ) θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r y -
        Real.exp (r * (1 - y)) * (r ^ 2 * y / 2 - r) * Var[X θ; μ θ]) =O[𝓝[>] 0]
      (fun θ ↦ Var[X θ; μ θ] ^ 2) := by
  let δ : ℝ := min 1 (min (1 / (2 * (|r| + 1))) (1 / (4 * (r ^ 2 * y + |r| + 1))))
  have hδ_pos : 0 < δ := by positivity
  let C : ℝ := y * Real.exp (r * (1 - y)) *
      (4 * (r ^ 2 * y + |r|) ^ 2 + 2 * y * |r| ^ 3 + 2 * r ^ 2) / y ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with θ hθ
  have hθ_pos : 0 < θ := hθ.1
  have hk_pos : 0 < y / θ := div_pos hy hθ_pos
  have hkθ : (y / θ) * θ = y := div_mul_cancel₀ y hθ_pos.ne'
  have hkθ2 : (y / θ) * θ ^ 2 = y * θ := by
    field_simp [hθ_pos.ne']
  have hθ_le_r : θ ≤ 1 / (2 * (|r| + 1)) :=
    hθ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_le_u : θ ≤ 1 / (4 * (r ^ 2 * y + |r| + 1)) :=
    hθ.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : |r * θ| ≤ 1 / 2 := abs_mul_le_half_of_le hθ_pos hθ_le_r
  have hu_small : 2 * (r ^ 2 * ((y / θ) * θ ^ 2) + |r| * θ) ≤ 1 := by
    rw [hkθ2]
    exact two_mul_quad_add_abs_le_one hθ_pos hy.le hθ_le_u
  have hr_neg : -θ⁻¹ < r := neg_inv_lt_of_abs_mul_le_half hθ_pos ht
  have hvar : Var[X θ; μ θ] = y * θ := by
    rw [variance_of_map_eq_gammaScaleMeasure hk_pos hθ_pos (hX θ hθ_pos), hkθ2]
  have hint : ∫ ω, X₁ θ ω ∂(μ θ) = (y / θ) * θ * Real.exp r / (1 + r * θ) ^ (y / θ + 1) :=
    integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure hk_pos hθ_pos hr_neg
      (hX θ hθ_pos) (hindep θ hθ_pos) (hε_mean θ hθ_pos) (hstep θ hθ_pos)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hvar, hint, abs_of_nonneg (sq_nonneg (y * θ))]
  have hmain := abs_gamma_ricker_secondOrder_le hk_pos hθ_pos ht hu_small
  rw [hkθ, hkθ2] at hmain
  rw [hkθ]
  have heq_main :
      y * Real.exp (r * (1 - y)) *
          (4 * (r ^ 2 * (y * θ) + |r| * θ) ^ 2 + 2 * (y / θ) * |r| ^ 3 * θ ^ 3 +
            2 * r ^ 2 * θ ^ 2) =
        C * (y * θ) ^ 2 := by
    have h2 : 2 * (y / θ) * |r| ^ 3 * θ ^ 3 = 2 * y * |r| ^ 3 * θ ^ 2 := by
      field_simp [hθ_pos.ne']
    have h1 : 4 * (r ^ 2 * (y * θ) + |r| * θ) ^ 2 = 4 * (r ^ 2 * y + |r|) ^ 2 * θ ^ 2 := by
      ring
    rw [h1, h2]
    dsimp only [C]
    field_simp [hy.ne']
  exact hmain.trans_eq heq_main

/-- **Fixed-mean `O(Var(X))` asymptotic for the stochastic Ricker model**: for fixed mean `y > 0`
and `r : ℝ`, if `Measure.map (X θ) (μ θ) = gammaScaleMeasure (y / θ) θ` (`θ > 0`) with
independent unit-mean perturbations `ε θ`, then
`(fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r y) =O[𝓝[>] 0] (fun θ ↦ Var[X θ; μ θ])`. -/
theorem isBigO_stochasticRicker_fixedMean {Ω : ℝ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {μ : ∀ θ, Measure (Ω θ)} {r y : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ} (hy : 0 < y)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure (y / θ) θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ) - rickerMap r y) =O[𝓝[>] 0]
      (fun θ ↦ Var[X θ; μ θ]) := by
  have h2 := isBigO_stochasticRicker_fixedMean_secondOrder hy hX hindep hε_mean hstep
  have hvar_sq : (fun θ ↦ Var[X θ; μ θ] ^ 2) =O[𝓝[>] 0] (fun θ ↦ Var[X θ; μ θ]) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hδ : 0 < 1 / y := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with θ hθ
    have hθ_pos : 0 < θ := hθ.1
    have hk_pos : 0 < y / θ := div_pos hy hθ_pos
    have hvar : Var[X θ; μ θ] = y * θ := by
      rw [variance_of_map_eq_gammaScaleMeasure hk_pos hθ_pos (hX θ hθ_pos)]
      field_simp [hθ_pos.ne']
    have hle : y * θ ≤ 1 := by
      calc
        y * θ ≤ y * (1 / y) := mul_le_mul_of_nonneg_left hθ.2.le hy.le
        _ = 1 := mul_one_div_cancel hy.ne'
    rw [hvar, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity), one_mul]
    nlinarith [mul_pos hy hθ_pos]
  have hlin :
      (fun θ ↦ Real.exp (r * (1 - y)) * (r ^ 2 * y / 2 - r) * Var[X θ; μ θ]) =O[𝓝[>] 0]
        (fun θ ↦ Var[X θ; μ θ]) :=
    Asymptotics.IsBigO.const_mul_left (Asymptotics.isBigO_refl _ _) _
  have hsum := (h2.trans hvar_sq).add hlin
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with θ
  ring

/-- Small-variance convergence of the fixed-mean stochastic Ricker expectation
`∫ ω, X₁ θ ω ∂(μ θ)` to `rickerMap r y` as `θ → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_stochasticRicker_fixedMean {Ω : ℝ → Type*} [∀ θ, MeasurableSpace (Ω θ)]
    {μ : ∀ θ, Measure (Ω θ)} {r y : ℝ} {X X₁ ε : ∀ θ, Ω θ → ℝ} (hy : 0 < y)
    (hX : ∀ θ > 0, Measure.map (X θ) (μ θ) = gammaScaleMeasure (y / θ) θ)
    (hindep : ∀ θ > 0, IndepFun (X θ) (ε θ) (μ θ))
    (hε_mean : ∀ θ > 0, ∫ ω, ε θ ω ∂(μ θ) = 1)
    (hstep : ∀ θ > 0, X₁ θ =ᵐ[μ θ] fun ω ↦ rickerMap r (X θ ω) * ε θ ω) :
    Tendsto (fun θ ↦ ∫ ω, X₁ θ ω ∂(μ θ)) (𝓝[>] 0) (𝓝 (rickerMap r y)) := by
  have ho := isBigO_stochasticRicker_fixedMean hy hX hindep hε_mean hstep
  have hvar_tendsto : Tendsto (fun θ ↦ Var[X θ; μ θ]) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun θ ↦ Var[X θ; μ θ]) =ᶠ[𝓝[>] 0] fun θ ↦ y * θ := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      have hk_pos : 0 < y / θ := div_pos hy hθ
      rw [variance_of_map_eq_gammaScaleMeasure hk_pos hθ (hX θ hθ)]
      field_simp [hθ.ne']
    have hcont : Continuous fun θ : ℝ ↦ y * θ := by fun_prop
    have hlim : Tendsto (fun θ : ℝ ↦ y * θ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' heq.symm
  have hsub := ho.trans_tendsto hvar_tendsto
  simpa using hsub.add_const (rickerMap r y)

end StochasticRickerConvergence

/-! ### Section 5: Concrete Non-Vacuity and Non-Degeneracy Witnesses -/

section NonVacuityWitness

/-- **Parameterized non-vacuity witness** on `(ℝ, gammaScaleMeasure k θ)` (`0 < k`, `0 < θ`,
`-θ⁻¹ < r`) with `X = id` and unit perturbation `ε = fun _ ↦ 1`: all hypotheses of the stochastic
logistic and stochastic Ricker expectation theorems hold jointly with strictly positive variance
`Var[id; gammaScaleMeasure k θ] = k * θ ^ 2 > 0`. -/
theorem stochasticConvergence_gammaScaleMeasure_witness {k θ r : ℝ} (hk : 0 < k) (hθ : 0 < θ)
    (hr : -θ⁻¹ < r) :
    let μ : Measure ℝ := gammaScaleMeasure k θ
    let X : ℝ → ℝ := id
    let ε : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧
      MemLp X 2 μ ∧
      Measure.map X μ = gammaScaleMeasure k θ ∧
      IndepFun X ε μ ∧
      (∫ x, ε x ∂μ = 1) ∧
      0 < Var[X; μ] ∧
      Integrable (Dynamics.logisticMap r) μ ∧
      ∫ x, Dynamics.logisticMap r x ∂μ =
        Dynamics.logisticMap r (∫ x, X x ∂μ) - r * Var[X; μ] ∧
      Integrable (rickerMap r) μ ∧
      ∫ x, rickerMap r x ∂μ = k * θ * Real.exp r / (1 + r * θ) ^ (k + 1) := by
  have hprob : IsProbabilityMeasure (gammaScaleMeasure k θ) :=
    isProbabilityMeasure_gammaScaleMeasure hk hθ
  have hLp : MemLp (id : ℝ → ℝ) 2 (gammaScaleMeasure k θ) :=
    memLp_id_gammaScaleMeasure hk hθ 2
  have hmap : Measure.map (id : ℝ → ℝ) (gammaScaleMeasure k θ) = gammaScaleMeasure k θ :=
    Measure.map_id
  have hindep : IndepFun (id : ℝ → ℝ) (fun _ ↦ (1 : ℝ)) (gammaScaleMeasure k θ) :=
    indepFun_const_right id 1
  have hε_mean : ∫ _x : ℝ, (1 : ℝ) ∂gammaScaleMeasure k θ = 1 := by
    simp [integral_const, probReal_univ]
  have hvar_pos : 0 < Var[(id : ℝ → ℝ); gammaScaleMeasure k θ] := by
    rw [variance_id_gammaScaleMeasure hk hθ]
    positivity
  have hlog := integral_stochasticLogistic_eq_of_map_eq_gammaScaleMeasure
    (X₁ := Dynamics.logisticMap r) (r := r) hk hθ hmap hindep hε_mean
    (ae_of_all _ fun x ↦ by simp)
  have hrick_int := integrable_stochasticRicker_of_map_eq_gammaScaleMeasure
    (X₁ := rickerMap r) (r := r) hk hθ hr hmap hindep hε_mean
    (ae_of_all _ fun x ↦ by simp)
  have hrick_eq := integral_stochasticRicker_eq_of_map_eq_gammaScaleMeasure
    (X₁ := rickerMap r) (r := r) hk hθ hr hmap hindep hε_mean
    (ae_of_all _ fun x ↦ by simp)
  dsimp only
  exact ⟨hprob, hLp, hmap, hindep, hε_mean, hvar_pos, hlog.1, hlog.2, hrick_int, hrick_eq⟩

/-- **Non-degenerate existential witness** on `ℝ` (`k = 1`, `θ = 1 / 2`, `r = 2`, `ε = 1`) showing
joint satisfiability of the stochastic logistic and Ricker hypotheses with strictly positive
variance (`Var = 1 / 4 > 0`) and strict separation from the naive deterministic map evaluations
`Dynamics.logisticMap r (∫ x, X x ∂μ)` and `rickerMap r (∫ x, X x ∂μ)`. -/
theorem exists_nondegenerate_stochasticConvergence_witness :
    ∃ (μ : Measure ℝ) (X ε X₁_log X₁_rick : ℝ → ℝ) (r : ℝ),
      IsProbabilityMeasure μ ∧
      MemLp X 2 μ ∧
      IndepFun X ε μ ∧
      (∫ x, ε x ∂μ = 1) ∧
      (X₁_log =ᵐ[μ] fun x ↦ Dynamics.logisticMap r (X x) * ε x) ∧
      (X₁_rick =ᵐ[μ] fun x ↦ rickerMap r (X x) * ε x) ∧
      0 < Var[X; μ] ∧
      ∫ x, X₁_log x ∂μ = Dynamics.logisticMap r (∫ x, X x ∂μ) - r * Var[X; μ] ∧
      ∫ x, X₁_log x ∂μ ≠ Dynamics.logisticMap r (∫ x, X x ∂μ) ∧
      ∫ x, X₁_rick x ∂μ = (1 / 2 : ℝ) * Real.exp 2 / 2 ^ 2 ∧
      ∫ x, X₁_rick x ∂μ ≠ rickerMap r (∫ x, X x ∂μ) := by
  have hk : (0 : ℝ) < 1 := zero_lt_one
  have hθ : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : -(1 / 2 : ℝ)⁻¹ < 2 := by norm_num
  have hw := stochasticConvergence_gammaScaleMeasure_witness hk hθ hr
  dsimp only at hw
  rcases hw with ⟨hprob, hLp, hmap, hindep, hε_mean, hvar_pos, _, hlog_eq, _, hrick_eq⟩
  have hmean : ∫ x : ℝ, (id : ℝ → ℝ) x ∂gammaScaleMeasure 1 (1 / 2) = 1 / 2 := by
    rw [integral_of_map_eq_gammaScaleMeasure hk hθ hmap]
    norm_num
  have hlog_ne : ∫ x, Dynamics.logisticMap 2 x ∂gammaScaleMeasure 1 (1 / 2) ≠
      Dynamics.logisticMap 2 (∫ x, (id : ℝ → ℝ) x ∂gammaScaleMeasure 1 (1 / 2)) := by
    rw [hlog_eq]
    linarith [hvar_pos]
  have hrick_val :
      ∫ x, rickerMap 2 x ∂gammaScaleMeasure 1 (1 / 2) =
        (1 / 2 : ℝ) * Real.exp 2 / 2 ^ 2 := by
    rw [hrick_eq]
    norm_num
  have hrick_ne :
      ∫ x, rickerMap 2 x ∂gammaScaleMeasure 1 (1 / 2) ≠
        rickerMap 2 (∫ x, (id : ℝ → ℝ) x ∂gammaScaleMeasure 1 (1 / 2)) := by
    rw [hrick_val, hmean, rickerMap_apply]
    have hexp_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : (1 / 2 : ℝ) * Real.exp 2 / 2 ^ 2 < 1 / 2 * Real.exp (2 * (1 - 1 / 2)) := by
      rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, h1]
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact h2.ne
  exact ⟨gammaScaleMeasure 1 (1 / 2), id, fun _ ↦ 1, Dynamics.logisticMap 2,
    rickerMap 2, 2, hprob, hLp, hindep, hε_mean, ae_of_all _ fun x ↦ by simp,
    ae_of_all _ fun x ↦ by simp, hvar_pos, hlog_eq, hlog_ne, hrick_val, hrick_ne⟩

end NonVacuityWitness

end Papers.arxiv_2506_10724
