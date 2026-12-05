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
public import Papers.arxiv_2504_14296.StochasticLogisticModel
public import Papers.arxiv_2504_14296.GrowthRateCubic

/-!
# Analysis of Discrete Stochastic Population Models with Normal Distribution

This umbrella module exports the Lean 4 formalization of Haiyan Wang, *Analysis of Discrete
Stochastic Population Models with Normal Distribution*, `arXiv:2504.14296v1` (2025), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external
axioms.

## Mathematical Scope

The paper studies the one-step discrete stochastic logistic equation
`X_{t+1} = r * X_t * (1 - X_t) * ε_t` on a probability space, where `X_t` has a Gaussian law
`N(μ, σ ^ 2)` (`0 < μ < 1`, `0 < σ ^ 2`) and `ε_t` is an independent random perturbation with
`E[ε_t] = 1` and `E[ε_t ^ 2] = v > 0`. Imposing the expectation and variance scaling relations
`E[X_{t+1}] = α E[X_t]` and `Var[X_{t+1}] = β Var[X_t]` (`α > 0`, `β > 0`) eliminates `σ ^ 2` via
`σ ^ 2 = μ - μ ^ 2 - α * μ / r` and characterizes the uniform structural growth rate `r` as a
root of a cubic polynomial `p(r) = 0`. Every mathematical definition, moment formula, theorem,
proof step, and concrete parameter regime in the compiled preprint is formalized across three
modules, together with an end-to-end theorem connecting the two-branch cubic root criterion
directly to independent Gaussian–perturbation realizations on `ℝ × ℝ`.

## Main declarations

- **Gaussian raw and logistic moments** (`Papers.arxiv_2504_14296.GaussianMoments`):
  - `Papers.arxiv_2504_14296.gaussianPDFReal_eq_exp_div_sqrt`,
    `Papers.arxiv_2504_14296.integral_pow_gaussianReal_eq_integral_mul_pdf`
  - `Papers.arxiv_2504_14296.gaussianReal_map_add_mul_std`,
    `Papers.arxiv_2504_14296.integral_pow_gaussianReal_eq_sum_std`
  - `Papers.arxiv_2504_14296.integral_pow_odd_stdGaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_even_stdGaussianReal_eq_gamma`,
    `Papers.arxiv_2504_14296.integral_pow_even_stdGaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_two_stdGaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_four_stdGaussianReal`
  - `Papers.arxiv_2504_14296.integral_pow_one_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_two_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_three_gaussianReal`,
    `Papers.arxiv_2504_14296.integral_pow_four_gaussianReal`
  - `Papers.arxiv_2504_14296.HasLaw.integral_mul_one_sub_of_gaussianReal`,
    `Papers.arxiv_2504_14296.HasLaw.integral_sq_mul_one_sub_of_gaussianReal`
- **Stochastic logistic model and cubic growth-rate relation**
  (`Papers.arxiv_2504_14296.StochasticLogisticModel`):
  - `Papers.arxiv_2504_14296.stochasticLogisticStep`
  - `Papers.arxiv_2504_14296.integral_stochasticLogisticStep`,
    `Papers.arxiv_2504_14296.var_eq_of_expectation_cond`,
    `Papers.arxiv_2504_14296.threshold_lt_of_expectation_cond`,
    `Papers.arxiv_2504_14296.integral_sq_stochasticLogisticStep`,
    `Papers.arxiv_2504_14296.second_moment_eq_of_expectation_and_variance_cond`,
    `Papers.arxiv_2504_14296.parameter_relation_of_stochasticLogisticStep`
  - `Papers.arxiv_2504_14296.cubic_eq_zero_of_stochasticLogisticStep`,
    `Papers.arxiv_2504_14296.pos_and_cubic_eq_zero_of_stochasticLogisticStep`,
    `Papers.arxiv_2504_14296.exists_stochasticLogisticStep_of_cubic_eq_zero`
- **Cubic root multiplicity, inflection ordering, and variance feasibility**
  (`Papers.arxiv_2504_14296.GrowthRateCubic`):
  - `Papers.arxiv_2504_14296.growthCubicAux`, `Papers.arxiv_2504_14296.growthCubicLead`,
    `Papers.arxiv_2504_14296.growthCubicQuad`, `Papers.arxiv_2504_14296.growthCubicLin`,
    `Papers.arxiv_2504_14296.growthCubicConst`, `Papers.arxiv_2504_14296.growthCubicPoly`,
    `Papers.arxiv_2504_14296.growthCubic`, `Papers.arxiv_2504_14296.growthCubicDerivDisc`,
    `Papers.arxiv_2504_14296.growthCubicCritMinus`,
    `Papers.arxiv_2504_14296.growthCubicCritPlus`,
    `Papers.arxiv_2504_14296.growthCubicInflection`
  - `Papers.arxiv_2504_14296.exists_neg_and_two_pos_roots_growthCubic`,
    `Papers.arxiv_2504_14296.ncard_pos_roots_growthCubic_eq_two`,
    `Papers.arxiv_2504_14296.countP_pos_roots_growthCubicPoly_eq_two`,
    `Papers.arxiv_2504_14296.pos_roots_growthCubic_eq_empty_of_critPlus_pos`
  - `Papers.arxiv_2504_14296.inflection_lt_root_iff_growthCubic_inflection_pos`,
    `Papers.arxiv_2504_14296.counterexample_inflection_order`
  - `Papers.arxiv_2504_14296.growthCubic_eval_div_one_sub`,
    `Papers.arxiv_2504_14296.exists_two_feasible_roots_growthCubic`,
    `Papers.arxiv_2504_14296.ncard_feasible_roots_growthCubic_eq_two`,
    `Papers.arxiv_2504_14296.growthCubic_benchmark_two_pos_roots`,
    `Papers.arxiv_2504_14296.growthCubic_benchmark_no_pos_roots`,
    `Papers.arxiv_2504_14296.growthCubic_benchmark_two_feasible_roots`
- **End-to-end two-branch stochastic logistic realization** (this module):
  - `Papers.arxiv_2504_14296.growthCubic_eq_zero_of_stochasticLogisticStep`
  - `Papers.arxiv_2504_14296.exists_two_stochasticLogisticStep_branches`

## Source correspondence

- `nomal4-18.tex` (`arXiv:2504.14296v1`):
  - Section 1 (`\label{eq:logistic3}`, ll. 38–46):
    `Papers.arxiv_2504_14296.stochasticLogisticStep`.
  - Section 2 (`\label{thm1}`, `\label{assmp1}`, `\label{r-relation}`, `\label{r1}`,
    `\label{exp1}`, `\label{eq:19}`, `\label{eq:17}`, `\label{eq:17b}`, `\label{eq:18}`,
    `\label{mil12}`, `\label{left1}`, `\label{rigt1}`, ll. 51–186):
    `Papers.arxiv_2504_14296.StochasticLogisticModel` and
    `Papers.arxiv_2504_14296.growthCubic_eq_zero_of_stochasticLogisticStep`.
  - Section 3 (`\label{mathpro}`, `\label{poly1}`, `\label{thm2}`, `\label{fig:main10}`,
    `\label{fig:main11}`, ll. 191–273):
    `Papers.arxiv_2504_14296.GrowthRateCubic`.
  - Section 4 (ll. 274–362, dual growth-rate branches and infeasible `μ` intervals):
    `Papers.arxiv_2504_14296.GrowthRateCubic` and
    `Papers.arxiv_2504_14296.exists_two_stochasticLogisticStep_branches`.
  - Section 6 (`\label{appendix}`, `\label{gamm}`, ll. 377–456):
    `Papers.arxiv_2504_14296.GaussianMoments`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2504_14296

/-- Under the hypotheses of the Gaussian stochastic logistic model with expectation scaling `α ≠ 0`
and nonzero mean `μ ≠ 0`, the uniform structural growth rate `r` is a root of `growthCubicPoly`
(`growthCubic v α β μ r = 0`). -/
theorem growthCubic_eq_zero_of_stochasticLogisticStep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ε : Ω → ℝ} {μ σ v α β r : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hε_meas : AEMeasurable ε P) (hindep : X ⟂ᵢ[P] ε)
    (hε_mean : ∫ ω, ε ω ∂P = 1) (hε_sq : ∫ ω, ε ω ^ 2 ∂P = v) (hv : 0 < v)
    (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hexp : ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P)
    (hvar : variance (stochasticLogisticStep r X ε) P = β * variance X P) :
    growthCubic v α β μ r = 0 := by
  rw [growthCubic_def]
  exact cubic_eq_zero_of_stochasticLogisticStep
    hX hε_meas hindep hε_mean hε_sq hv hα hμ hexp hvar

/-- End-to-end two-branch realization: when `1 < v`, `0 < β`, `0 < α`, `0 < μ < 1`, `0 < Δ`,
`p(r_+) < 0`, and `α / (1 - μ) < r_+`, there exist two distinct positive uniform structural growth
rates `α / (1 - μ) < r₂ < r_+ < r₃`, each realized on `ℝ × ℝ` by a nondegenerate Gaussian state
`X ~ N(μ, σ ^ 2)` (`0 < σ ^ 2`) and an independent nonnegative perturbation `ε` with `E[ε] = 1`
and `E[ε ^ 2] = v` satisfying `E[X_{t+1}] = α E[X_t]` and `Var[X_{t+1}] = β Var[X_t]`. -/
theorem exists_two_stochasticLogisticStep_branches
    {v α β μ : ℝ} (hv1 : 1 < v) (hβ : 0 < β) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hΔ : 0 < growthCubicDerivDisc v α β μ)
    (hp : growthCubic v α β μ (growthCubicCritPlus v α β μ) < 0)
    (hfeas : α / (1 - μ) < growthCubicCritPlus v α β μ) :
    ∃ r₂ r₃ : ℝ,
      α / (1 - μ) < r₂ ∧
      r₂ < growthCubicCritPlus v α β μ ∧
      growthCubicCritPlus v α β μ < r₃ ∧
      growthCubic v α β μ r₂ = 0 ∧
      growthCubic v α β μ r₃ = 0 ∧
      (∀ r ∈ ({r₂, r₃} : Set ℝ),
        ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (σ : ℝ) (X ε : ℝ × ℝ → ℝ),
          0 < σ ^ 2 ∧
          HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P ∧
          Measurable ε ∧
          (∀ ω, 0 ≤ ε ω) ∧
          X ⟂ᵢ[P] ε ∧
          ∫ ω, ε ω ∂P = 1 ∧
          ∫ ω, ε ω ^ 2 ∂P = v ∧
          ∫ ω, stochasticLogisticStep r X ε ω ∂P = α * ∫ ω, X ω ∂P ∧
          variance (stochasticLogisticStep r X ε) P = β * variance X P) := by
  obtain ⟨r₁, r₂, r₃, -, -, hr₂_div, hr₂_rp, hr₃_rp, -, hset⟩ :=
    exists_two_feasible_roots_growthCubic hv1 hβ hα hμ0 hμ1 hΔ hp hfeas
  have hr₂_zero : growthCubic v α β μ r₂ = 0 := by
    have : r₂ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  have hr₃_zero : growthCubic v α β μ r₃ = 0 := by
    have : r₃ ∈ ({r₁, r₂, r₃} : Set ℝ) := by simp
    rwa [← hset] at this
  have hr₃_div : α / (1 - μ) < r₃ := hr₂_div.trans (hr₂_rp.trans hr₃_rp)
  refine ⟨r₂, r₃, hr₂_div, hr₂_rp, hr₃_rp, hr₂_zero, hr₃_zero, ?_⟩
  rintro r (rfl | rfl)
  · exact exists_stochasticLogisticStep_of_cubic_eq_zero hv1.le hμ0 hμ1 hα hr₂_div
      (by rwa [← growthCubic_def])
  · exact exists_stochasticLogisticStep_of_cubic_eq_zero hv1.le hμ0 hμ1 hα hr₃_div
      (by rwa [← growthCubic_def])

end Papers.arxiv_2504_14296
