module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haiyan Wang, "Analysis of Discrete Stochastic Population Models with Normal Distribution",
arXiv:2504.14296 (v1), https://arxiv.org/abs/2504.14296. Original paper copyright (c) 2025 Haiyan
Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_14296/README.md.
-/

public import Papers.arxiv_2504_14296.GaussianMoments
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Logistic Population Model with Gaussian State Distribution

This module formalizes Sections 1 and 2 of Haiyan Wang, *Analysis of Discrete Stochastic Population
Models with Normal Distribution* (`arXiv:2504.14296v1`), establishing the stochastic logistic
update map `X_{t+1} = r * X_t * (1 - X_t) * ε_t`, its expectation, second moment, variance, and
square-integrability under independence of `X` and `ε`, the necessity of the structural parameter
bounds and cubic growth-rate equation, and a constructive probabilistic realization proving
converse existence.

## Main declarations

- `Papers.arxiv_2504_14296.stochasticLogisticStep`: the discrete stochastic logistic update
  `ω ↦ r * X ω * (1 - X ω) * ε ω`.
- `Papers.arxiv_2504_14296.integral_stochasticLogisticStep`: expectation formula
  `r * (μ - (μ ^ 2 + vX))` under independence of `X ~ N(μ, vX)` and `ε` with mean `1`.
- `Papers.arxiv_2504_14296.expectation_cond_iff`,
  `Papers.arxiv_2504_14296.var_eq_of_expectation_cond`,
  `Papers.arxiv_2504_14296.threshold_lt_of_expectation_cond`,
  `Papers.arxiv_2504_14296.sub_sq_sub_div_pos`:
  equivalence of the expectation growth condition `E[X_{t+1}] = α E[X_t]`, formula
  `σ ^ 2 = μ - μ ^ 2 - α * μ / r`, and threshold equivalence `α / (1 - μ) < r`.
- `Papers.arxiv_2504_14296.memLp_two_stochasticLogisticStep`,
  `Papers.arxiv_2504_14296.integral_sq_stochasticLogisticStep`,
  `Papers.arxiv_2504_14296.second_moment_eq_of_expectation_and_variance_cond`,
  `Papers.arxiv_2504_14296.parameter_relation_of_stochasticLogisticStep`:
  square-integrability, second moment identity, and parameter elimination before clearing `r`.
- `Papers.arxiv_2504_14296.cubic_eq_zero_of_stochasticLogisticStep`,
  `Papers.arxiv_2504_14296.pos_and_cubic_eq_zero_of_stochasticLogisticStep`:
  main cubic relation in `r` together with the structural parameter inequalities.
- `Papers.arxiv_2504_14296.exists_stochasticLogisticStep_of_cubic_eq_zero`:
  constructive probabilistic realization on `ℝ × ℝ` for every admissible solution `r` of the cubic
  equation.

## Source correspondence

- `nomal4-18.tex` (`arXiv:2504.14296v1`):
  - Section 1 (`\label{eq:logistic3}`, l. 40): `stochasticLogisticStep`.
  - Section 2 (ll. 83–98, `\label{exp1}`): `integral_stochasticLogisticStep`,
    `expectation_cond_iff`, `var_eq_of_expectation_cond`, `threshold_lt_of_expectation_cond`.
  - Section 2 (`\label{eq:19}`, `\label{eq:17}`, `\label{eq:17b}`, `\label{eq:18}`,
    `\label{mil12}`, `\label{left1}`, `\label{rigt1}`, ll. 100–178):
    `memLp_two_stochasticLogisticStep`, `integral_sq_stochasticLogisticStep`,
    `second_moment_eq_of_expectation_and_variance_cond`,
    `parameter_relation_of_stochasticLogisticStep`.
  - Section 2 (`\label{thm1}`, `\label{r-relation}`, ll. 54–71, 179–186):
    `cubic_eq_zero_of_stochasticLogisticStep`,
    `pos_and_cubic_eq_zero_of_stochasticLogisticStep`,
    `exists_stochasticLogisticStep_of_cubic_eq_zero`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_14296

/-! ### 1. Stochastic Logistic Update Map -/

/-- The one-step discrete stochastic logistic update `r * X ω * (1 - X ω) * ε ω` with intrinsic
structural growth rate `r`, population state `X`, and perturbation `ε`. -/
@[expose] def stochasticLogisticStep {Ω : Type*} (r : ℝ) (X ε : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ r * X ω * (1 - X ω) * ε ω

theorem stochasticLogisticStep_def {Ω : Type*} (r : ℝ) (X ε : Ω → ℝ) :
    stochasticLogisticStep r X ε = fun ω ↦ r * X ω * (1 - X ω) * ε ω := rfl

@[simp, grind =]
theorem stochasticLogisticStep_apply {Ω : Type*} (r : ℝ) (X ε : Ω → ℝ) (ω : Ω) :
    stochasticLogisticStep r X ε ω = r * X ω * (1 - X ω) * ε ω := rfl

/-! ### 2. Expectation, Second Moment, and Parameter Relations -/

section MomentIdentities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X ε : Ω → ℝ} {μ : ℝ} {vX : ℝ≥0}

private lemma memLp_two_of_aemeasurable_of_integral_sq_pos (hε_meas : AEMeasurable ε P)
    {v : ℝ} (hε2 : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v) :
    MemLp ε 2 P := by
  have hint_sq : Integrable (fun ω ↦ ε ω ^ 2) P := .of_integral_ne_zero (hε2 ▸ hv.ne')
  exact (memLp_two_iff_integrable_sq hε_meas.aestronglyMeasurable).2 hint_sq

private lemma one_le_of_integral_eq_one_of_integral_sq [IsProbabilityMeasure P]
    (hε_meas : AEMeasurable ε P) {v : ℝ} (hε1 : ∫ ω, ε ω ∂P = 1)
    (hε2 : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v) :
    1 ≤ v := by
  have hε_L2 : MemLp ε 2 P := memLp_two_of_aemeasurable_of_integral_sq_pos hε_meas hε2 hv
  have hvar_nonneg : 0 ≤ variance ε P := variance_nonneg ε P
  rw [variance_eq_sub hε_L2] at hvar_nonneg
  change 0 ≤ ∫ ω, ε ω ^ 2 ∂P - (∫ ω, ε ω ∂P) ^ 2 at hvar_nonneg
  rw [hε1, hε2] at hvar_nonneg
  linarith

/-- Expectation of `stochasticLogisticStep r X ε` when `X` has Gaussian law `gaussianReal μ vX`,
`ε` is independent of `X`, and `∫ ω, ε ω ∂P = 1`. -/
theorem integral_stochasticLogisticStep (hX : HasLaw X (gaussianReal μ vX) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε) (hε1 : ∫ ω, ε ω ∂P = 1) (r : ℝ) :
    ∫ ω, stochasticLogisticStep r X ε ω ∂P = r * (μ - (μ ^ 2 + (vX : ℝ))) := by
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have h_eq : (fun ω ↦ stochasticLogisticStep r X ε ω) =
      fun ω ↦ r * ((X ω * (1 - X ω)) * ε ω) := by
    ext ω
    simp only [stochasticLogisticStep_apply]
    ring
  have h_prod_meas : AEMeasurable (fun ω ↦ X ω * (1 - X ω)) P :=
    hX_meas.mul (aemeasurable_const.sub hX_meas)
  have h_indep_prod : (fun ω ↦ X ω * (1 - X ω)) ⟂ᵢ[P] ε :=
    hindep.comp (φ := fun x : ℝ ↦ x * (1 - x)) (ψ := id) (by fun_prop) measurable_id
  have h_mul : ∫ ω, (X ω * (1 - X ω)) * ε ω ∂P =
      (∫ ω, X ω * (1 - X ω) ∂P) * ∫ ω, ε ω ∂P := by
    simpa only [Function.id_comp] using
      h_indep_prod.integral_fun_mul_eq_mul_integral
        h_prod_meas.aestronglyMeasurable hε_meas.aestronglyMeasurable
  rw [h_eq, integral_const_mul, h_mul, hε1, mul_one, HasLaw.integral_mul_one_sub_of_gaussianReal hX]

/-- Under `X ~ gaussianReal μ vX`, independence of `X` and `ε`, and `E[ε] = 1`, the expectation
growth condition `E[stochasticLogisticStep r X ε] = α * E[X]` is equivalent to
`r * (μ - μ ^ 2 - vX) = α * μ`. -/
theorem expectation_cond_iff (hX : HasLaw X (gaussianReal μ vX) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε) (hε1 : ∫ ω, ε ω ∂P = 1) (r α : ℝ) :
    ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P ↔
      r * (μ - μ ^ 2 - (vX : ℝ)) = α * μ := by
  rw [integral_stochasticLogisticStep hX hε_meas hindep hε1 r, HasLaw.integral_of_gaussianReal hX,
    sub_add_eq_sub_sub]

/-- Solving the expectation growth condition for the Gaussian variance `vX` when `r ≠ 0`. -/
theorem var_eq_of_expectation_cond (hX : HasLaw X (gaussianReal μ vX) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε) (hε1 : ∫ ω, ε ω ∂P = 1)
    {r α : ℝ} (hr : r ≠ 0) (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P) :
    (vX : ℝ) = μ - μ ^ 2 - α * μ / r := by
  have hrel : r * (μ - μ ^ 2 - (vX : ℝ)) = α * μ :=
    (expectation_cond_iff hX hε_meas hindep hε1 r α).1 hexp
  have hdiv : μ - μ ^ 2 - (vX : ℝ) = α * μ / r := (eq_div_iff hr).2 (by simpa [mul_comm] using hrel)
  linarith

/-- Positivity of `μ - μ ^ 2 - α * μ / r` is equivalent to `α / (1 - μ) < r` when `0 < r`,
`0 < μ`, and `μ < 1`. -/
theorem sub_sq_sub_div_pos {μ α r : ℝ} (hr : 0 < r) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < μ - μ ^ 2 - α * μ / r ↔ α / (1 - μ) < r := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ1
  have hr_ne : r ≠ 0 := hr.ne'
  have h1m_ne : 1 - μ ≠ 0 := h1m.ne'
  have h_id : μ - μ ^ 2 - α * μ / r = μ * (1 - μ) * (r - α / (1 - μ)) / r := by
    field_simp [hr_ne, h1m_ne]
  rw [h_id, div_pos_iff_of_pos_right hr, mul_pos_iff_of_pos_left (mul_pos hμ0 h1m), sub_pos]

/-- Under `0 < vX`, `0 < r`, `0 < μ < 1`, and the expectation identity
`vX = μ - μ ^ 2 - α * μ / r`, the structural growth rate satisfies `α / (1 - μ) < r`. -/
theorem threshold_lt_of_expectation_cond {μ α r : ℝ} {vX : ℝ≥0}
    (hvX : 0 < (vX : ℝ)) (hr : 0 < r) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hvar : (vX : ℝ) = μ - μ ^ 2 - α * μ / r) :
    α / (1 - μ) < r :=
  (sub_sq_sub_div_pos hr hμ0 hμ1).1 (hvar ▸ hvX)

/-- Under independence of `X ~ gaussianReal μ vX` and `ε` with finite second moment
`∫ ε ^ 2 = v > 0`, `stochasticLogisticStep r X ε` belongs to `L²(P)`. -/
theorem memLp_two_stochasticLogisticStep (hX : HasLaw X (gaussianReal μ vX) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε)
    {v : ℝ} (hε2 : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v) (r : ℝ) :
    MemLp (stochasticLogisticStep r X ε) 2 P := by
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have hε_L2 : MemLp ε 2 P := memLp_two_of_aemeasurable_of_integral_sq_pos hε_meas hε2 hv
  have hX_sq : Integrable (fun ω ↦ (X ω * (1 - X ω)) ^ 2) P :=
    (HasLaw.memLp_two_mul_one_sub_of_gaussianReal hX).integrable_sq
  have hε_sq : Integrable (fun ω ↦ ε ω ^ 2) P := hε_L2.integrable_sq
  have h_indep_sq : (fun ω ↦ (X ω * (1 - X ω)) ^ 2) ⟂ᵢ[P] (fun ω ↦ ε ω ^ 2) :=
    hindep.comp (φ := fun x : ℝ ↦ (x * (1 - x)) ^ 2) (ψ := fun y : ℝ ↦ y ^ 2)
      (by fun_prop) (by fun_prop)
  have h_int_prod_sq : Integrable (fun ω ↦ (X ω * (1 - X ω)) ^ 2 * ε ω ^ 2) P :=
    h_indep_sq.integrable_mul hX_sq hε_sq
  have h_int_step_sq : Integrable (fun ω ↦ (stochasticLogisticStep r X ε ω) ^ 2) P := by
    have h_eq : (fun ω ↦ (stochasticLogisticStep r X ε ω) ^ 2) =
        fun ω ↦ r ^ 2 * ((X ω * (1 - X ω)) ^ 2 * ε ω ^ 2) := by
      ext ω
      simp only [stochasticLogisticStep_apply]
      ring
    rw [h_eq]
    exact h_int_prod_sq.const_mul (r ^ 2)
  have h_step_meas : AEStronglyMeasurable (stochasticLogisticStep r X ε) P := by
    have h_eq : stochasticLogisticStep r X ε = fun ω ↦ r * X ω * (1 - X ω) * ε ω := rfl
    rw [h_eq]
    exact (((hX_meas.const_mul r).mul (aemeasurable_const.sub hX_meas)).mul
      hε_meas).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq h_step_meas).2 h_int_step_sq

/-- Second raw moment of `stochasticLogisticStep r X ε` when `X ~ gaussianReal μ vX`,
`X ⟂ᵢ[P] ε`, and `∫ ε ^ 2 = v`. -/
theorem integral_sq_stochasticLogisticStep (hX : HasLaw X (gaussianReal μ vX) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε) {v : ℝ} (hε2 : ∫ ω, ε ω ^ 2 ∂P = v)
    (r : ℝ) :
    ∫ ω, (stochasticLogisticStep r X ε ω) ^ 2 ∂P =
      r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
        (6 * μ ^ 2 * (vX : ℝ) - 6 * μ * (vX : ℝ) + (vX : ℝ)) + 3 * (vX : ℝ) ^ 2) := by
  have hX_meas : AEMeasurable X P := hX.aemeasurable
  have h_eq : (fun ω ↦ (stochasticLogisticStep r X ε ω) ^ 2) =
      fun ω ↦ r ^ 2 * ((X ω ^ 2 * (1 - X ω) ^ 2) * (ε ω ^ 2)) := by
    ext ω
    simp only [stochasticLogisticStep_apply]
    ring
  have hX2_meas : AEStronglyMeasurable (fun ω ↦ X ω ^ 2 * (1 - X ω) ^ 2) P :=
    ((hX_meas.pow_const 2).mul ((aemeasurable_const.sub hX_meas).pow_const 2)).aestronglyMeasurable
  have hε2_meas : AEStronglyMeasurable (fun ω ↦ ε ω ^ 2) P :=
    (hε_meas.pow_const 2).aestronglyMeasurable
  have h_indep_sq : (fun ω ↦ X ω ^ 2 * (1 - X ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ ε ω ^ 2) :=
    hindep.comp (φ := fun x : ℝ ↦ x ^ 2 * (1 - x) ^ 2) (ψ := fun y : ℝ ↦ y ^ 2)
      (by fun_prop) (by fun_prop)
  have h_mul : ∫ ω, (X ω ^ 2 * (1 - X ω) ^ 2) * (ε ω ^ 2) ∂P =
      (∫ ω, X ω ^ 2 * (1 - X ω) ^ 2 ∂P) * ∫ ω, ε ω ^ 2 ∂P := by
    simpa only [Function.id_comp] using
      h_indep_sq.integral_fun_mul_eq_mul_integral hX2_meas hε2_meas
  rw [h_eq, integral_const_mul, h_mul, hε2, HasLaw.integral_sq_mul_one_sub_of_gaussianReal hX]
  ring

/-- Second moment relation combining `E[X_{t+1}] = α * E[X_t]` and `Var[X_{t+1}] = β * Var[X_t]`. -/
theorem second_moment_eq_of_expectation_and_variance_cond [IsProbabilityMeasure P]
    (hX : HasLaw X (gaussianReal μ vX) P) (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε)
    {v : ℝ} (hε2 : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v) {r α β : ℝ}
    (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P)
    (hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P) :
    r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
        (6 * μ ^ 2 * (vX : ℝ) - 6 * μ * (vX : ℝ) + (vX : ℝ)) + 3 * (vX : ℝ) ^ 2) =
      β * (vX : ℝ) + (α * μ) ^ 2 := by
  have h_L2 : MemLp (stochasticLogisticStep r X ε) 2 P :=
    memLp_two_stochasticLogisticStep hX hε_meas hindep hε2 hv r
  have hvar_sub := variance_eq_sub h_L2
  change variance (stochasticLogisticStep r X ε) P =
      ∫ ω, (stochasticLogisticStep r X ε ω) ^ 2 ∂P -
        (∫ ω, stochasticLogisticStep r X ε ω ∂P) ^ 2 at hvar_sub
  rw [hvar, HasLaw.variance_of_gaussianReal hX, hexp, HasLaw.integral_of_gaussianReal hX,
    integral_sq_stochasticLogisticStep hX hε_meas hindep hε2 r] at hvar_sub
  linarith

/-- Eliminating `σ ^ 2` from the second-moment equation before clearing the factor `1 / r`. -/
theorem parameter_relation_of_stochasticLogisticStep [IsProbabilityMeasure P]
    {σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε) (hε1 : ∫ ω, ε ω ∂P = 1)
    {v : ℝ} (hε2 : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v) {r α β : ℝ} (hr : r ≠ 0)
    (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P)
    (hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P) :
    1 / r * v * (-2 * μ ^ 4 * r ^ 3 + 4 * μ ^ 3 * r ^ 3 - 3 * μ ^ 2 * r ^ 3 + μ * r ^ 3 -
        α * μ * r ^ 2 + 3 * α ^ 2 * μ ^ 2 * r) =
      1 / r * (β * μ * r - β * μ ^ 2 * r - β * α * μ + α ^ 2 * μ ^ 2 * r) := by
  have hσ2 : σ ^ 2 = μ - μ ^ 2 - α * μ / r :=
    var_eq_of_expectation_cond hX hε_meas hindep hε1 hr hexp
  have h_sec := second_moment_eq_of_expectation_and_variance_cond hX hε_meas hindep hε2 hv hexp hvar
  change r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
      (6 * μ ^ 2 * σ ^ 2 - 6 * μ * σ ^ 2 + σ ^ 2) + 3 * (σ ^ 2) ^ 2) =
    β * σ ^ 2 + (α * μ) ^ 2 at h_sec
  rw [hσ2] at h_sec
  calc
    1 / r * v * (-2 * μ ^ 4 * r ^ 3 + 4 * μ ^ 3 * r ^ 3 - 3 * μ ^ 2 * r ^ 3 + μ * r ^ 3 -
        α * μ * r ^ 2 + 3 * α ^ 2 * μ ^ 2 * r)
      = r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
          (6 * μ ^ 2 * (μ - μ ^ 2 - α * μ / r) - 6 * μ * (μ - μ ^ 2 - α * μ / r) +
            (μ - μ ^ 2 - α * μ / r)) + 3 * (μ - μ ^ 2 - α * μ / r) ^ 2) := by
        field_simp [hr]
        ring
    _ = β * (μ - μ ^ 2 - α * μ / r) + (α * μ) ^ 2 := h_sec
    _ = 1 / r * (β * μ * r - β * μ ^ 2 * r - β * α * μ + α ^ 2 * μ ^ 2 * r) := by
        field_simp [hr]

end MomentIdentities

/-! ### 3. Main Cubic Growth-Rate Equation and Probabilistic Realization -/

section MainTheorem

/-- Cubic equation satisfied by the uniform structural growth rate `r` under the expectation and
variance scaling conditions `E[X_{t+1}] = α E[X_t]` and `Var[X_{t+1}] = β Var[X_t]`. -/
theorem cubic_eq_zero_of_stochasticLogisticStep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : Ω → ℝ} {μ σ v α β r : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε)
    (hε_mean : ∫ ω, ε ω ∂P = 1) (hε_sq : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v)
    (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P)
    (hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P) :
    v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
      (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ = 0 := by
  have hexp_eq : r * (μ - μ ^ 2 - σ ^ 2) = α * μ :=
    (expectation_cond_iff hX hε_meas hindep hε_mean r α).1 hexp
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hexp_eq
    exact mul_ne_zero hα hμ hexp_eq.symm
  have hrel := parameter_relation_of_stochasticLogisticStep
    hX hε_meas hindep hε_mean hε_sq hv hr hexp hvar
  have h_cleared :
      v * (-2 * μ ^ 4 * r ^ 3 + 4 * μ ^ 3 * r ^ 3 - 3 * μ ^ 2 * r ^ 3 + μ * r ^ 3 -
          α * μ * r ^ 2 + 3 * α ^ 2 * μ ^ 2 * r) =
        β * μ * r - β * μ ^ 2 * r - β * α * μ + α ^ 2 * μ ^ 2 * r := by
    have hmul := congrArg (r * ·) hrel
    have hr_inv : r * (1 / r) = 1 := mul_one_div_cancel hr
    simpa only [← mul_assoc, hr_inv, one_mul] using hmul
  linarith

/-- Full structural package for the discrete stochastic logistic model with normal state
distribution `N(μ, σ ^ 2)` (`σ ^ 2 > 0`, `0 < μ < 1`), perturbation `ε` (`E[ε] = 1`,
`E[ε ^ 2] = v > 0`), and positive scaling factors `α > 0`, `β > 0`, `r > 0`:
establishes `1 ≤ v`, `σ ^ 2 = μ - μ ^ 2 - α * μ / r`, `α / (1 - μ) < r`,
`0 < variance (stochasticLogisticStep r X ε) P`, and the cubic growth-rate relation. -/
theorem pos_and_cubic_eq_zero_of_stochasticLogisticStep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : Ω → ℝ} {μ σ v α β r : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε)
    (hε_mean : ∫ ω, ε ω ∂P = 1) (hε_sq : ∫ ω, ε ω ^ 2 ∂P = v)
    (hv : 0 < v) (hσ2 : 0 < σ ^ 2) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P)
    (hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P) :
    1 ≤ v ∧
      σ ^ 2 = μ - μ ^ 2 - α * μ / r ∧
      α / (1 - μ) < r ∧
      0 < variance (stochasticLogisticStep r X ε) P ∧
      v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
        (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ = 0 := by
  have hv_ge : 1 ≤ v := one_le_of_integral_eq_one_of_integral_sq hε_meas hε_mean hε_sq hv
  have hσ2_eq : σ ^ 2 = μ - μ ^ 2 - α * μ / r :=
    var_eq_of_expectation_cond hX hε_meas hindep hε_mean hr.ne' hexp
  have hr_lt : α / (1 - μ) < r :=
    threshold_lt_of_expectation_cond (vX := ⟨σ ^ 2, sq_nonneg σ⟩) hσ2 hr hμ0 hμ1 hσ2_eq
  have hvar_pos : 0 < variance (stochasticLogisticStep r X ε) P := by
    rw [hvar, HasLaw.variance_of_gaussianReal hX]
    exact mul_pos hβ hσ2
  have hcubic := cubic_eq_zero_of_stochasticLogisticStep
    hX hε_meas hindep hε_mean hε_sq hv hα.ne' hμ0.ne' hexp hvar
  exact ⟨hv_ge, hσ2_eq, hr_lt, hvar_pos, hcubic⟩

/-- Constructive probabilistic realization of the converse: given any parameters `μ, v, α, β, r`
satisfying `1 ≤ v`, `0 < μ < 1`, `0 < α`, `α / (1 - μ) < r`, and the cubic relation, there exist
a probability measure `P` on `ℝ × ℝ`, a positive standard deviation `σ`, a Gaussian random variable
`X` with law `N(μ, σ ^ 2)`, and an independent nonnegative measurable perturbation `ε` with
`E[ε] = 1` and `E[ε ^ 2] = v` realizing `E[X_{t+1}] = α E[X_t]` and
`Var[X_{t+1}] = β Var[X_t]`. -/
theorem exists_stochasticLogisticStep_of_cubic_eq_zero
    {μ v α β r : ℝ} (hv : 1 ≤ v) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α)
    (hr_gt : α / (1 - μ) < r)
    (hcubic : v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
      (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ = 0) :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (σ : ℝ) (X ε : ℝ × ℝ → ℝ),
      0 < σ ^ 2 ∧
      HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
      Measurable ε ∧
      (∀ ω, 0 ≤ ε ω) ∧
      X ⟂ᵢ[P] ε ∧
      ∫ ω, ε ω ∂P = 1 ∧
      ∫ ω, ε ω ^ 2 ∂P = v ∧
      ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P ∧
      variance (stochasticLogisticStep r X ε) P = β * variance X P := by
  have hr_pos : 0 < r := lt_trans (div_pos hα (sub_pos.mpr hμ1)) hr_gt
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
  have hσ2_pos : 0 < μ - μ ^ 2 - α * μ / r := (sub_sq_sub_div_pos hr_pos hμ0 hμ1).2 hr_gt
  let σ : ℝ := √(μ - μ ^ 2 - α * μ / r)
  have hσ2_eq : σ ^ 2 = μ - μ ^ 2 - α * μ / r := Real.sq_sqrt hσ2_pos.le
  set μX : Measure ℝ := gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩
  set ν : Measure ℝ :=
    ENNReal.ofReal (1 / v) • Measure.dirac v + ENNReal.ofReal (1 - 1 / v) • Measure.dirac 0
  have h1div_nonneg : 0 ≤ 1 / v := div_nonneg zero_le_one hv_pos.le
  have h1div_le : 1 / v ≤ 1 := div_le_one_of_le₀ hv hv_pos.le
  have h1sub_nonneg : 0 ≤ 1 - 1 / v := sub_nonneg.mpr h1div_le
  have hμX_prob : IsProbabilityMeasure μX :=
    instIsProbabilityMeasureGaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← ENNReal.ofReal_add h1div_nonneg h1sub_nonneg, add_sub_cancel, ENNReal.ofReal_one]
  set P : Measure (ℝ × ℝ) := μX.prod ν
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : ℝ × ℝ → ℝ := Prod.fst
  let ε : ℝ × ℝ → ℝ := fun ω ↦ |ω.2|
  have hX_law : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P :=
    (measurePreserving_fst (μ := μX) (ν := ν)).hasLaw
  have hε_meas : Measurable ε := continuous_abs.measurable.comp measurable_snd
  have hε_nonneg : ∀ ω, 0 ≤ ε ω := fun ω ↦ abs_nonneg ω.2
  have hindep : X ⟂ᵢ[P] ε :=
    indepFun_prod (μ := μX) (ν := ν) measurable_id continuous_abs.measurable
  have hε_mean_ν : ∫ y : ℝ, |y| ∂ν = 1 := by
    have hi1 : Integrable (fun y : ℝ ↦ |y|) (ENNReal.ofReal (1 / v) • Measure.dirac v) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun y : ℝ ↦ |y|) (ENNReal.ofReal (1 - 1 / v) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [show ν = ENNReal.ofReal (1 / v) • Measure.dirac v +
        ENNReal.ofReal (1 - 1 / v) • Measure.dirac 0 from rfl,
      integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal h1div_nonneg, ENNReal.toReal_ofReal h1sub_nonneg,
      abs_zero, mul_zero, add_zero, abs_of_pos hv_pos, one_div_mul_cancel hv_pos.ne']
  have hε_sq_ν : ∫ y : ℝ, |y| ^ 2 ∂ν = v := by
    have hi1 : Integrable (fun y : ℝ ↦ |y| ^ 2) (ENNReal.ofReal (1 / v) • Measure.dirac v) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun y : ℝ ↦ |y| ^ 2) (ENNReal.ofReal (1 - 1 / v) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [show ν = ENNReal.ofReal (1 / v) • Measure.dirac v +
        ENNReal.ofReal (1 - 1 / v) • Measure.dirac 0 from rfl,
      integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal h1div_nonneg, ENNReal.toReal_ofReal h1sub_nonneg,
      abs_zero, zero_pow two_ne_zero, mul_zero, add_zero, sq_abs]
    field_simp [hv_pos.ne']
  have hε_mean : ∫ ω, ε ω ∂P = 1 := by
    have h_comp : ∫ ω, (fun y : ℝ ↦ |y|) (Prod.snd ω) ∂P = ∫ y : ℝ, |y| ∂ν := by
      rw [← (measurePreserving_snd (μ := μX) (ν := ν)).map_eq,
        integral_map measurable_snd.aemeasurable continuous_abs.aestronglyMeasurable]
    simpa only [ε] using h_comp.trans hε_mean_ν
  have hε_sq : ∫ ω, ε ω ^ 2 ∂P = v := by
    have h_comp : ∫ ω, (fun y : ℝ ↦ |y| ^ 2) (Prod.snd ω) ∂P = ∫ y : ℝ, |y| ^ 2 ∂ν := by
      rw [← (measurePreserving_snd (μ := μX) (ν := ν)).map_eq]
      exact (integral_map measurable_snd.aemeasurable
        ((continuous_abs.pow 2).aestronglyMeasurable)).symm
    simpa only [ε] using h_comp.trans hε_sq_ν
  have hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P := by
    rw [expectation_cond_iff hX_law hε_meas.aemeasurable hindep hε_mean r α]
    change r * (μ - μ ^ 2 - σ ^ 2) = α * μ
    rw [hσ2_eq]
    field_simp [hr_pos.ne']
    ring
  have hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P := by
    have h_L2 : MemLp (stochasticLogisticStep r X ε) 2 P :=
      memLp_two_stochasticLogisticStep hX_law hε_meas.aemeasurable hindep hε_sq hv_pos r
    have hvar_sub := variance_eq_sub h_L2
    change variance (stochasticLogisticStep r X ε) P =
        ∫ ω, (stochasticLogisticStep r X ε ω) ^ 2 ∂P -
          (∫ ω, stochasticLogisticStep r X ε ω ∂P) ^ 2 at hvar_sub
    rw [hvar_sub, integral_sq_stochasticLogisticStep hX_law hε_meas.aemeasurable hindep hε_sq r,
      hexp, HasLaw.integral_of_gaussianReal hX_law, HasLaw.variance_of_gaussianReal hX_law]
    change r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
        (6 * μ ^ 2 * σ ^ 2 - 6 * μ * σ ^ 2 + σ ^ 2) + 3 * (σ ^ 2) ^ 2) - (α * μ) ^ 2 =
      β * σ ^ 2
    rw [hσ2_eq]
    apply eq_of_sub_eq_zero
    have h_poly :
        (r ^ 2 * v * (μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 +
            (6 * μ ^ 2 * (μ - μ ^ 2 - α * μ / r) - 6 * μ * (μ - μ ^ 2 - α * μ / r) +
              (μ - μ ^ 2 - α * μ / r)) + 3 * (μ - μ ^ 2 - α * μ / r) ^ 2) -
          (α * μ) ^ 2 - β * (μ - μ ^ 2 - α * μ / r)) * r =
          v * (-2 * μ ^ 4 + 4 * μ ^ 3 - 3 * μ ^ 2 + μ) * r ^ 3 - v * α * μ * r ^ 2 +
            (v * (3 * α ^ 2 * μ ^ 2) + β * μ * (μ - 1) - α ^ 2 * μ ^ 2) * r + β * α * μ := by
      field_simp [hr_pos.ne']
      ring
    exact mul_right_cancel₀ hr_pos.ne' (by rw [h_poly, hcubic, zero_mul])
  exact ⟨P, hP_prob, σ, X, ε, hσ2_eq ▸ hσ2_pos, hX_law, hε_meas, hε_nonneg, hindep,
    hε_mean, hε_sq, hexp, hvar⟩

end MainTheorem

end Papers.arxiv_2504_14296
