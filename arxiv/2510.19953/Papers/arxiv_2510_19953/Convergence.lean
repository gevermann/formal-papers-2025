module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaocong Ma, Heng Huang, "On the Optimal
   Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization", arXiv:2510.19953
   (v1), https://arxiv.org/abs/2510.19953. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19953.SpecificVariances
public import Papers.arxiv_2510_19953.OptimalSampling
public import PaperLib.Optimization.FirstOrder.ExpectedSmoothness
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence Analysis of Zeroth-Order SGD with Unbiased Estimators

This module formalizes the stochastic optimization setup, supporting expected smoothness lemmas,
abstract BC and ABC nonconvex SGD convergence bounds, stochastic zeroth-order estimators, and
genuine-carrier counterexamples for Lemma D.2 and Lemma D.4 of Shaocong Ma and Heng Huang, "On
the Optimal Construction of Unbiased Gradient Estimators for Zeroth-Order Optimization",
`arXiv:2510.19953v1`, verified under standard Lean axioms. (The i.i.d. SGD iterate trajectories,
sample complexity bounds, and joint non-vacuity witness are developed in downstream modules.)

## Main declarations

* `Papers.arxiv_2510_19953.hasLipschitzGrad_expectation`,
  `Papers.arxiv_2510_19953.lemma_0_repaired`,
  `Papers.arxiv_2510_19953.counterexample_lemma_0`: smoothness inheritance for stochastic
  expectations, the repaired sample-gradient expected smoothness bound, and the quadratic
  counterexample to the paper's unguarded gradient-norm bound.
* `Papers.arxiv_2510_19953.lemma_1`,
  `Papers.arxiv_2510_19953.lemma_1_abc`,
  `Papers.arxiv_2510_19953.lemma_1_abc_exp`: supporting nonconvex SGD descent guarantees in BC
  and general ABC regimes.
* `Papers.arxiv_2510_19953.stochasticZOOEstimator`,
  `Papers.arxiv_2510_19953.stochasticEstimatorP4`,
  `Papers.arxiv_2510_19953.stochasticEstimatorP3`,
  `Papers.arxiv_2510_19953.stochasticEstimatorP2`,
  `Papers.arxiv_2510_19953.lemma_2_repaired_p4_sharp`,
  `Papers.arxiv_2510_19953.lemma_2_repaired_p4`,
  `Papers.arxiv_2510_19953.lemma_2_repaired_p3`,
* `Papers.arxiv_2510_19953.counterexample_lemma_2`: stochastic zeroth-order gradient estimators,
  repaired ABC expected smoothness bounds, and counterexamples for `k = 2` and `k = 4`.

## Source correspondence

* `tex/main.tex`:
  `hasLipschitzGrad_expectation`, `gradient_expectation_eq`.
* `tex/appendix.tex`: `lemma_0_repaired`, `counterexample_lemma_0`.
* `tex/appendix.tex`: `lemma_1`, `lemma_1_abc`, `lemma_1_abc_exp`.
* `tex/appendix.tex`: `stochasticZOOEstimator`, `stochasticEstimatorP4`,
  `stochasticEstimatorP3`, `stochasticEstimatorP2`, `zooVarianceConst4`, `zooVarianceConst3`,
  `lemma_2_repaired_p4_sharp`, `lemma_2_repaired_p4`, `lemma_2_repaired_p4_deterministic_bc`,
  `lemma_2_repaired_p3`, `counterexample_lemma_2`.

## Formalization Notes

* In `tex/appendix.tex` of `arXiv:2510.19953v1`, the bound is written with
  `L ‖∇ f(x)‖^2` on the right-hand side instead of the Khaled--Richtárik (2022) suboptimality
  term `2 L (f(x) - f^*)`. On `EuclideanSpace ℝ (Fin 2)` with `f(y) = ‖y‖^2 / 4` (`L = 1 / 2`) at
  `x = (2, 0)`, the stated inequality gives `1 ≤ 1 / 2` (`counterexample_lemma_0`); replacing
  `L ‖∇ f(x)‖^2` by `2 L (f(x) - f^*)` yields `lemma_0_repaired`.
* In `tex/appendix.tex`, substituting the unguarded gradient-norm inequality
  and keeping BC parameters `(A = 0, B = d L)` fails even for `k = 4` (`counterexample_lemma_2`),
  while for `k = 2` the estimator `estimatorP2` has infinite second moment at every point with
  `∇ (F ξ) x ≠ 0` even when `ϱ = μ_1^2` and `φ ≤ 2 μ_1^2`, and for `k = 3` the variance excess
  requires `(9 / 4) L^2 d^3 μ_1^2` and `3 d L` dependence. Repaired ABC bounds hold for
  `estimatorP4` and `estimatorP3` (`lemma_2_repaired_p4`, `lemma_2_repaired_p3`).
-/

public section

namespace Papers.arxiv_2510_19953

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### 1. Stochastic Optimization Objective & Sample Gradient Bound -/

section Objective

private lemma half_norm_sq_div_four_grad {d : ℕ} :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 4) = fun y ↦ (1 / 2 : ℝ) • y := by
  ext y i
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 4) =
      fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) / 2 * ‖z‖ ^ 2 + 0 := by
    ext z; ring
  rw [hfun, TauCeti.gradient_mul_norm_sq_add (1 / 2) 0 y]

private lemma half_norm_sq_div_four_lipschitzGrad {d : ℕ} :
    TauCeti.HasLipschitzGrad (1 / 2) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 4)
      (∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 4)) := by
  rw [half_norm_sq_div_four_grad]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 4) =
        fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (‖z‖ ^ 2 / 2) := by
      ext z; ring
    rw [hfun]
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 / 2)
        (innerSL ℝ x) x := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

private lemma contDiff_two_half_norm_sq_div_four {d : ℕ} :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 4) :=
  (contDiff_norm_sq ℝ).div_const 4

private lemma hasLipschitzGrad_expectation_aux {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hFx : ∀ x, Integrable (fun ξ ↦ F ξ x) ν)
    (hGx : ∀ x, Integrable (fun ξ ↦ ∇ (F ξ) x) ν) :
    TauCeti.HasLipschitzGrad L (fun x ↦ ∫ ξ, F ξ x ∂ν)
      (fun x ↦ ∫ ξ, ∇ (F ξ) x ∂ν) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ ξ, F ξ x ∂ν
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∫ ξ, ∇ (F ξ) x ∂ν
  have hL : 0 ≤ L := by
    rcases isEmpty_or_nonempty Ξ with hΞ | hΞ
    · exact absurd (Measure.eq_zero_of_isEmpty ν) (IsProbabilityMeasure.ne_zero ν)
    · exact (hF hΞ.some).nonneg
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∀ v : EuclideanSpace ℝ (Fin d),
        ‖f (x + v) - f x - innerSL ℝ (G x) v‖ ≤ L / 2 * ‖v‖ ^ 2 := fun v ↦ by
      have hint_in : Integrable (fun ξ ↦ ⟪∇ (F ξ) x, v⟫_ℝ) ν := by
        simpa [real_inner_comm] using (innerSL ℝ v).integrable_comp (hGx x)
      have hcomm : ⟪G x, v⟫_ℝ = ∫ ξ, ⟪∇ (F ξ) x, v⟫_ℝ ∂ν := by
        have hc := (innerSL ℝ v).integral_comp_comm (hGx x)
        simp only [innerSL_apply_apply] at hc
        rw [real_inner_comm, ← hc]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ real_inner_comm _ _)
      have heq : f (x + v) - f x - innerSL ℝ (G x) v =
          ∫ ξ, (F ξ (x + v) - F ξ x - ⟪∇ (F ξ) x, v⟫_ℝ) ∂ν := by
        dsimp [f, innerSL_apply_apply]
        rw [← integral_sub (hFx (x + v)) (hFx x), hcomm]
        exact (integral_sub ((hFx (x + v)).sub (hFx x)) hint_in).symm
      rw [heq]
      calc ‖∫ ξ, (F ξ (x + v) - F ξ x - ⟪∇ (F ξ) x, v⟫_ℝ) ∂ν‖
          ≤ ∫ ξ, ‖F ξ (x + v) - F ξ x - ⟪∇ (F ξ) x, v⟫_ℝ‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, L / 2 * ‖v‖ ^ 2 ∂ν :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun ξ ↦ by
                have hq := (hF ξ).abs_sub_sub_inner_le x (x + v)
                rw [add_sub_cancel_left] at hq
                simpa [Real.norm_eq_abs] using hq)
        _ = L / 2 * ‖v‖ ^ 2 := by simp
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := if L = 0 then 1 else 2 * c / L
    have hδ : 0 < δ := by
      by_cases hL0 : L = 0
      · simp [δ, hL0]
      · have : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
        simp only [δ, hL0, ↓reduceIte]; positivity
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun {v} hv ↦ ?_⟩
    rw [dist_zero_right] at hv
    have hle : L / 2 * ‖v‖ ^ 2 ≤ c * ‖v‖ := by
      by_cases hL0 : L = 0
      · simp only [hL0, zero_div, zero_mul]; exact mul_nonneg hc.le (norm_nonneg v)
      · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
        simp only [δ, hL0, ↓reduceIte] at hv
        have h1 : L / 2 * ‖v‖ ≤ c := by
          have := mul_le_mul_of_nonneg_left hv.le (div_nonneg hLpos.le (by norm_num : (0 : ℝ) ≤ 2))
          rwa [show L / 2 * (2 * c / L) = c by field_simp [hL0]] at this
        calc L / 2 * ‖v‖ ^ 2 = (L / 2 * ‖v‖) * ‖v‖ := by ring
          _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    simpa [f, G] using (hbound v).trans hle
  · rw [← integral_sub (hGx x) (hGx y)]
    calc ‖∫ ξ, (∇ (F ξ) x - ∇ (F ξ) y) ∂ν‖
        ≤ ∫ ξ, ‖∇ (F ξ) x - ∇ (F ξ) y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, L * ‖x - y‖ ∂ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ξ ↦ (hF ξ).lipschitz x y)
      _ = L * ‖x - y‖ := by simp

/-- On a probability space, if sample objectives `F ξ` each have `L`-Lipschitz gradient and both
`ξ ↦ F ξ x` and `ξ ↦ ∇ (F ξ) x` are integrable for all `x`, then `f x := ∫ ξ, F ξ x ∂ν` inherits
`TauCeti.HasLipschitzGrad L f (fun x ↦ ∫ ξ, ∇ (F ξ) x ∂ν)` and satisfies
`∇ f x = ∫ ξ, ∇ (F ξ) x ∂ν`. -/
theorem hasLipschitzGrad_expectation {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hFx : ∀ x, Integrable (fun ξ ↦ F ξ x) ν)
    (hGx : ∀ x, Integrable (fun ξ ↦ ∇ (F ξ) x) ν) :
    TauCeti.HasLipschitzGrad L (fun x ↦ ∫ ξ, F ξ x ∂ν)
      (∇ (fun x ↦ ∫ ξ, F ξ x ∂ν)) := by
  have h := hasLipschitzGrad_expectation_aux hF hFx hGx
  rwa [Optimization.hasLipschitzGrad_gradient_funext h]

/-- Under the hypotheses of `hasLipschitzGrad_expectation`, the gradient of the expected
objective commutes with integration: `∇ (fun y ↦ ∫ ξ, F ξ y ∂ν) x = ∫ ξ, ∇ (F ξ) x ∂ν`. -/
theorem gradient_expectation_eq {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hFx : ∀ x, Integrable (fun ξ ↦ F ξ x) ν)
    (hGx : ∀ x, Integrable (fun ξ ↦ ∇ (F ξ) x) ν) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ ∫ ξ, F ξ y ∂ν) x = ∫ ξ, ∇ (F ξ) x ∂ν :=
  Optimization.hasLipschitzGrad_gradient_eq (hasLipschitzGrad_expectation_aux hF hFx hGx) x

private lemma measurable_grad_sample {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y)) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun ξ ↦ ∇ (F ξ) x) := by
  have hmeas_coord : ∀ i : Fin d, Measurable (fun ξ ↦ (∇ (F ξ) x).ofLp i) := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let g : ℕ → Ξ → ℝ := fun n ξ ↦ ((n : ℝ) + 1) * (F ξ (x + ((n : ℝ) + 1)⁻¹ • e) - F ξ x)
    have hg_lim : ∀ ξ : Ξ, Tendsto (fun n ↦ g n ξ) atTop (𝓝 ((∇ (F ξ) x).ofLp i)) := fun ξ ↦ by
      have hline := (hF ξ).hasFDerivAt x |>.hasLineDerivAt e
      have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp [Nat.cast_add]), Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      have hlim_eq : innerSL ℝ (∇ (F ξ) x) e = (∇ (F ξ) x).ofLp i := by
        rw [innerSL_apply_apply, real_inner_comm, PiLp.inner_apply]; simp [e]
      rw [← hlim_eq]
      exact ((hasLineDerivAt_iff_tendsto_slope_zero.mp hline).comp hinv_tend).congr'
        (Eventually.of_forall fun n ↦ by simp [g])
    exact measurable_of_tendsto_metrizable
      (fun n ↦ measurable_const.mul ((hF_meas _).sub (hF_meas _))) (tendsto_pi_nhds.mpr hg_lim)
  rw [show (fun ξ ↦ ∇ (F ξ) x) =
      fun ξ ↦ ∑ i : Fin d, (∇ (F ξ) x).ofLp i • EuclideanSpace.single i (1 : ℝ) from
    funext fun ξ ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (hmeas_coord i).smul measurable_const

/-- Pointwise measurability and uniform `L`-Lipschitz gradient imply integrability of
`ξ ↦ ∇ (F ξ) x` whenever `ξ ↦ F ξ y` is integrable for all `y`. -/
theorem integrable_grad_of_integrable_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ ↦ ∇ (F ξ) x) ν := by
  have hL : 0 ≤ L := by
    rcases isEmpty_or_nonempty Ξ with hΞ | hΞ
    · exact absurd (Measure.eq_zero_of_isEmpty ν) (IsProbabilityMeasure.ne_zero ν)
    · exact (hF hΞ.some).nonneg
  have hmeas := measurable_grad_sample hF hF_meas x
  have hrepr : ∀ ξ : Ξ,
      ∇ (F ξ) x = ∑ i : Fin d, (∇ (F ξ) x).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
    fun ξ ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hcoord_dom : ∀ (ξ : Ξ) (i : Fin d), |(∇ (F ξ) x).ofLp i| ≤
      |F ξ (x + EuclideanSpace.single i 1) - F ξ x| +
        |F ξ (x - EuclideanSpace.single i 1) - F ξ x| + L / 2 := fun ξ i ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have he_norm : ‖e‖ ≤ 1 := by simp [e]
    have hp := (hF ξ).abs_sub_sub_inner_le x (x + e)
    have hm := (hF ξ).abs_sub_sub_inner_le x (x - e)
    rw [add_sub_cancel_left] at hp
    rw [sub_sub_cancel_left, inner_neg_right, norm_neg] at hm
    have hinner : ⟪∇ (F ξ) x, e⟫_ℝ = (∇ (F ξ) x).ofLp i := by
      rw [real_inner_comm, PiLp.inner_apply]; simp [e]
    rw [hinner] at hp hm
    have hsq : ‖e‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg e]
    have hLnorm : L / 2 * ‖e‖ ^ 2 ≤ L / 2 := by nlinarith
    have hle1 : (∇ (F ξ) x).ofLp i ≤ |F ξ (x + e) - F ξ x| + L / 2 * ‖e‖ ^ 2 := by
      linarith [(abs_le.mp hp).1, le_abs_self (F ξ (x + e) - F ξ x)]
    have hle2 : -(∇ (F ξ) x).ofLp i ≤ |F ξ (x - e) - F ξ x| + L / 2 * ‖e‖ ^ 2 := by
      linarith [(abs_le.mp hm).1, le_abs_self (F ξ (x - e) - F ξ x)]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (F ξ (x + e) - F ξ x)],
      by linarith [abs_nonneg (F ξ (x - e) - F ξ x)]⟩
  have hint_dom : Integrable (fun ξ ↦ ∑ i : Fin d, (|F ξ (x + EuclideanSpace.single i 1) - F ξ x| +
      |F ξ (x - EuclideanSpace.single i 1) - F ξ x| + L / 2)) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (((hFx _).sub (hFx x)).norm.add ((hFx _).sub (hFx x)).norm).add (integrable_const _)
  refine hint_dom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  calc ‖∇ (F ξ) x‖
      = ‖∑ i : Fin d, (∇ (F ξ) x).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := by
        conv_lhs => rw [hrepr ξ]
    _ ≤ ∑ i : Fin d, ‖(∇ (F ξ) x).ofLp i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, |(∇ (F ξ) x).ofLp i| :=
        Finset.sum_le_sum fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]; simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hcoord_dom ξ i

/-- If `f x := ∫ ξ, F ξ x ∂ν` and `∀ ξ y, fStarXi ξ ≤ F ξ y`, then any lower bound `fStar` that
satisfies `IsGLB (Set.range f) fStar` automatically bounds `∫ ξ, fStarXi ξ ∂ν ≤ fStar`. -/
theorem integral_le_of_isGLB {E : Type*} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {f : E → ℝ} {F : Ξ → E → ℝ} {fStarXi : Ξ → ℝ}
    {fStar : ℝ} (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν) (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y)
    (hfStarXi : Integrable fStarXi ν) (hFy : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hglb : IsGLB (Set.range f) fStar) :
    ∫ ξ, fStarXi ξ ∂ν ≤ fStar := by
  refine hglb.2 ?_
  rintro _ ⟨y, rfl⟩
  rw [hf_eq y]
  exact integral_mono hfStarXi (hFy y) fun ξ ↦ hlow ξ y

/-- Repaired Khaled--Richtárik sample-gradient second-moment bound:
`∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν ≤ 2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)`. -/
theorem lemma_0_repaired {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {L : ℝ} (fStar : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ} {fStarXi : Ξ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hFx : Integrable (fun ξ ↦ F ξ x) ν) (hf_eq : f x = ∫ ξ, F ξ x ∂ν)
    (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν) :
    ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν ≤
      2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν) := by
  simpa [← hf_eq] using Optimization.integral_norm_grad_sq_le_expected_smoothness fStar hF hlow
    hfStarXi hFx hGx_sq

/-- Genuine-carrier counterexample to the literal inequality in the source paper: on
`EuclideanSpace ℝ (Fin 2)` with `Ξ = Unit`, `ν = Measure.dirac ()`, `F _ y = ‖y‖ ^ 2 / 4`
(`L = 1 / 2`, `fStar = 0`, `fStarXi _ = 0`), and `x = EuclideanSpace.single 0 2`, all smoothness
and optimality hypotheses hold yet `∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν = 1 > 1 / 2`. -/
theorem counterexample_lemma_0 :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (F : Ξ → EuclideanSpace ℝ (Fin 2) → ℝ) (fStarXi : Ξ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ ξ, F ξ y ∂ν
      let L : ℝ := 1 / 2
      let fStar : ℝ := 0
      (∀ ξ, ContDiff ℝ 2 (F ξ)) ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ))) ∧
      (∀ ξ y, fStarXi ξ ≤ F ξ y) ∧ (∀ ξ, ∃ yStar, F ξ yStar = fStarXi ξ) ∧
      (∀ y, fStar ≤ f y) ∧ (∃ yStar, f yStar = fStar) ∧
      Integrable fStarXi ν ∧ (∀ y, Integrable (fun ξ ↦ F ξ y) ν) ∧
      Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν ∧
      ¬ (∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν ≤
          L * ‖∇ f x‖ ^ 2 + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) := by
  let ν : Measure Unit := Measure.dirac ()
  let F : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖ ^ 2 / 4
  let fStarXi : Unit → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  refine ⟨Unit, inferInstance, ν, inferInstance, F, fStarXi, x, ?_⟩
  dsimp only
  have hf_app : ∀ y : EuclideanSpace ℝ (Fin 2), (∫ ξ : Unit, F ξ y ∂ν) = ‖y‖ ^ 2 / 4 :=
    fun y ↦ by simp [ν, F]
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν) =
      fun y ↦ ‖y‖ ^ 2 / 4 := funext hf_app
  have hgrad_x : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 4) x‖ ^ 2 = 1 := by
    rw [half_norm_sq_div_four_grad]
    have hnorm : ‖(1 / 2 : ℝ) • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      simp [x]
    rw [hnorm, one_pow]
  refine ⟨fun _ ↦ contDiff_two_half_norm_sq_div_four,
    fun _ ↦ half_norm_sq_div_four_lipschitzGrad, fun _ y ↦ by dsimp [F, fStarXi]; positivity,
    fun _ ↦ ⟨0, by simp [F, fStarXi]⟩, fun y ↦ by rw [hf_app]; positivity,
    ⟨0, by rw [hf_app]; simp⟩, Integrable.of_finite, fun _ ↦ Integrable.of_finite,
    Integrable.of_finite, ?_⟩
  rw [hf_eq]
  simp only [ν, fStarXi, integral_dirac, sub_self, mul_zero, add_zero]
  rw [hgrad_x]
  norm_num

end Objective

/-! ### 2. Supporting Nonconvex SGD Bounds -/

section SupportingSGD

/-- BC (`A = 0`) nonconvex SGD stationarity guarantee: under `L`-Lipschitz gradient,
`fStar ≤ f y`, `0 < η`, `L * B * η ≤ 1`, `0 < T`, unbiasedness, and
`∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C`, the best iterate satisfies
`min_{t < T} ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P ≤ L * C * η + 2 / (η * T) * ∫ ω, (f (x 0 ω) - fStar) ∂P`. -/
theorem lemma_1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L fStar B C η : ℝ} {T : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (hbc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤ B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P :=
  Optimization.sgd_min_norm_grad_sq_le_of_bc hf hlow hη hLBη hT hstep hfx_int hgrad_int hg_mem
    hunb hbc

/-- General ABC nonconvex SGD stationarity guarantee with geometric amplification factor
`(1 + L * A * η ^ 2) ^ T`. -/
theorem lemma_1_abc {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L fStar A B C η : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      (1 + L * A * η ^ 2) ^ T *
        (L * C * η + 2 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P) :=
  Optimization.sgd_min_norm_grad_sq_le_of_abc hf hlow hA hC hη hLBη hT hstep hfx_int hgrad_int
    hg_mem hunb habc

/-- Constant-factor exponential ABC nonconvex SGD stationarity guarantee under
`L * A * η ^ 2 * T ≤ 1`. -/
theorem lemma_1_abc_exp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L fStar A B C η : ℝ} {T : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) (hlow : ∀ y, fStar ≤ f y)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hη : 0 < η) (hLBη : L * B * η ≤ 1)
    (hLAT : L * A * η ^ 2 * (T : ℝ) ≤ 1) (hT : 0 < T)
    (hstep : ∀ t ω, x (t + 1) ω = x t ω - η • g t ω)
    (hfx_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) P)
    (hgrad_int : ∀ t, Integrable (fun ω ↦ ‖∇ f (x t ω)‖ ^ 2) P)
    (hg_mem : ∀ t, MemLp (g t) 2 P)
    (hunb : ∀ t, ∫ ω, ⟪∇ f (x t ω), g t ω⟫_ℝ ∂P = ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P)
    (habc : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂P ≤
      2 * A * ∫ ω, (f (x t ω) - fStar) ∂P + B * ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P + C) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hT))
        (fun t ↦ ∫ ω, ‖∇ f (x t ω)‖ ^ 2 ∂P) ≤
      Real.exp 1 * L * C * η +
        2 * Real.exp 1 / (η * (T : ℝ)) * ∫ ω, (f (x 0 ω) - fStar) ∂P :=
  Optimization.sgd_min_norm_grad_sq_le_exp_of_abc hf hlow hA hC hη hLBη hLAT hT hstep hfx_int
    hgrad_int hg_mem hunb habc

end SupportingSGD

/-! ### 3. Stochastic Zeroth-Order Estimators & Expected Smoothness -/

section StochasticZOO

/-- Stochastic zeroth-order vector gradient estimator `P (F ξ) x n v u • v` on the joint sample
space `Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticZOOEstimator {d : ℕ} {Ξ Ω : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω) :
    EuclideanSpace ℝ (Fin d) :=
  P (F q.1) x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1

theorem stochasticZOOEstimator_def {d : ℕ} {Ξ Ω : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticZOOEstimator F P x = fun q ↦ P (F q.1) x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticZOOEstimator; rfl

@[simp, grind =]
theorem stochasticZOOEstimator_apply {d : ℕ} {Ξ Ω : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω) :
    stochasticZOOEstimator F P x q = P (F q.1) x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticZOOEstimator; rfl

/-- Stochastic four-evaluation zeroth-order gradient estimator `estimatorP4 (F ξ) μ p x n v u • v`
on `Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticEstimatorP4 {d : ℕ} {Ξ : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1) :
    EuclideanSpace ℝ (Fin d) :=
  stochasticZOOEstimator F (fun f' y ↦ estimatorP4 f' μ p y) x q

theorem stochasticEstimatorP4_def {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticEstimatorP4 F μ p x =
      fun q ↦ estimatorP4 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP4 stochasticZOOEstimator; rfl

@[simp, grind =]
theorem stochasticEstimatorP4_apply {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d))
    (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1) :
    stochasticEstimatorP4 F μ p x q =
      estimatorP4 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP4 stochasticZOOEstimator; rfl

/-- Stochastic three-evaluation zeroth-order gradient estimator
`estimatorP3 (F ξ) μ p x n v u • v` on `Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticEstimatorP3 {d : ℕ} {Ξ : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2) :
    EuclideanSpace ℝ (Fin d) :=
  stochasticZOOEstimator F (fun f' y ↦ estimatorP3 f' μ p y) x q

theorem stochasticEstimatorP3_def {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticEstimatorP3 F μ p x =
      fun q ↦ estimatorP3 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP3 stochasticZOOEstimator; rfl

@[simp, grind =]
theorem stochasticEstimatorP3_apply {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d))
    (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2) :
    stochasticEstimatorP3 F μ p x q =
      estimatorP3 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP3 stochasticZOOEstimator; rfl

/-- Stochastic two-evaluation zeroth-order gradient estimator `estimatorP2 (F ξ) μ p x n v u • v`
on `Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticEstimatorP2 {d : ℕ} {Ξ : Type*}
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℕ+ → ℝ) (p : PMF ℕ+)
    (x : EuclideanSpace ℝ (Fin d)) (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3) :
    EuclideanSpace ℝ (Fin d) :=
  stochasticZOOEstimator F (fun f' y ↦ estimatorP2 f' μ p y) x q

theorem stochasticEstimatorP2_def {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d)) :
    stochasticEstimatorP2 F μ p x =
      fun q ↦ estimatorP2 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP2 stochasticZOOEstimator; rfl

@[simp, grind =]
theorem stochasticEstimatorP2_apply {d : ℕ} {Ξ : Type*} (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : ℕ+ → ℝ) (p : PMF ℕ+) (x : EuclideanSpace ℝ (Fin d))
    (q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 3) :
    stochasticEstimatorP2 F μ p x q =
      estimatorP2 (F q.1) μ p x q.2.1 q.2.2.1 q.2.2.2 • q.2.2.1 := by
  unfold stochasticEstimatorP2 stochasticZOOEstimator; rfl

/-- Estimator variance constant `5 * L ^ 2 / 4` for `estimatorP4`. -/
@[nolint defsWithUnderscore]
noncomputable def zooVarianceConst4 (L : ℝ) : ℝ := 5 * L ^ 2 / 4

theorem zooVarianceConst4_def (L : ℝ) : zooVarianceConst4 L = 5 * L ^ 2 / 4 := by
  unfold zooVarianceConst4; rfl

@[simp, grind =]
theorem zooVarianceConst4_apply (L : ℝ) : zooVarianceConst4 L = 5 * L ^ 2 / 4 := by
  unfold zooVarianceConst4; rfl

/-- Repaired estimator variance constant `9 * L ^ 2 / 4` for `estimatorP3`. -/
@[nolint defsWithUnderscore]
noncomputable def zooVarianceConst3 (L : ℝ) : ℝ := 9 * L ^ 2 / 4

theorem zooVarianceConst3_def (L : ℝ) : zooVarianceConst3 L = 9 * L ^ 2 / 4 := by
  unfold zooVarianceConst3; rfl

@[simp, grind =]
theorem zooVarianceConst3_apply (L : ℝ) : zooVarianceConst3 L = 9 * L ^ 2 / 4 := by
  unfold zooVarianceConst3; rfl

private lemma measurable_joint_diffQuotient {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ x, Measurable (fun ξ ↦ F ξ x)) (m : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      diffQuotient (F p.2.1) p.1 p.2.2 m) := by
  have hF_joint :=
    measurable_uncurry_of_continuous_of_measurable (fun ξ ↦ (hF ξ).continuous) hF_meas
  have hshift : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      F p.2.1 (p.1 + m • p.2.2)) :=
    hF_joint.comp
      ((measurable_fst.add
          ((measurable_const (a := m)).smul (measurable_snd.comp measurable_snd))).prodMk
        (measurable_fst.comp measurable_snd))
  have hbase : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      F p.2.1 p.1) :=
    hF_joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  simp_rw [diffQuotient_apply]
  exact (hshift.sub hbase).div_const m

private lemma measurable_prod_discrete_left {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Countable β] [DiscreteMeasurableSpace β]
    [MeasurableSpace γ] [Countable γ] [DiscreteMeasurableSpace γ] [MeasurableSpace δ]
    {h : α × β × γ → δ} (hh : ∀ b c, Measurable (fun a ↦ h (a, b, c))) :
    Measurable h := by
  intro s hs
  have hpre : h ⁻¹' s =
      ⋃ (b : β) (c : γ), ((fun a ↦ h (a, b, c)) ⁻¹' s) ×ˢ (({b} : Set β) ×ˢ ({c} : Set γ)) := by
    ext ⟨a, b, c⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun b ↦ MeasurableSet.iUnion fun c ↦
    (hh b c hs).prod (MeasurableSet.of_discrete.prod MeasurableSet.of_discrete)

private def estimatorReassocEquiv (E Ξ Ω : Type*) [MeasurableSpace E] [MeasurableSpace Ξ]
    [MeasurableSpace Ω] : (E × Ξ × E) × ℕ+ × Ω ≃ᵐ E × Ξ × ℕ+ × E × Ω where
  toFun := fun ⟨⟨x, ξ, v⟩, n, u⟩ ↦ (x, ξ, n, v, u)
  invFun := fun ⟨x, ξ, n, v, u⟩ ↦ ((x, ξ, v), n, u)
  left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
  measurable_toFun :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_snd))))
  measurable_invFun :=
    (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))

private lemma measurable_uncurry_stochasticZOO {d : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] [Countable Ω] [DiscreteMeasurableSpace Ω]
    (F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (hscal : ∀ n u, Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      P (F a.2.1) a.1 n a.2.2 u)) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      stochasticZOOEstimator F P pq.1 pq.2) := by
  let e := estimatorReassocEquiv (EuclideanSpace ℝ (Fin d)) Ξ Ω
  have hm_e : Measurable
      (fun r : (EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d)) × ℕ+ × Ω ↦
        P (F r.1.2.1) r.1.1 r.2.1 r.1.2.2 r.2.2 • r.1.2.2) :=
    measurable_prod_discrete_left fun n u ↦ (hscal n u).smul (measurable_snd.comp measurable_snd)
  have hfun : (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      stochasticZOOEstimator F P pq.1 pq.2) =
      (fun r ↦ P (F r.1.2.1) r.1.1 r.2.1 r.1.2.2 r.2.2 • r.1.2.2) ∘ e.symm :=
    funext fun ⟨_, _, _, _, _⟩ ↦ rfl
  rw [hfun]
  exact hm_e.comp e.symm.measurable

private lemma measurable_uncurry_stochasticEstimatorP4 {d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ x, Measurable (fun ξ ↦ F ξ x)) (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 1 ↦
      stochasticEstimatorP4 F μ p pq.1 pq.2) := by
  refine measurable_uncurry_stochasticZOO F (fun f' y ↦ estimatorP4 f' μ p y) fun n _ ↦ ?_
  simp_rw [estimatorP4_apply, telescopingTerm_apply]
  have hdq := measurable_joint_diffQuotient hF hF_meas
  exact (hdq (μ 1)).add (((hdq (μ (n + 1))).sub (hdq (μ n))).div_const (p n).toReal)

private lemma measurable_uncurry_stochasticEstimatorP3 {d : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {L : ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ x, Measurable (fun ξ ↦ F ξ x)) (μ : ℕ+ → ℝ) (p : PMF ℕ+) :
    Measurable (fun pq : EuclideanSpace ℝ (Fin d) × Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Fin 2 ↦
      stochasticEstimatorP3 F μ p pq.1 pq.2) := by
  refine measurable_uncurry_stochasticZOO F (fun f' y ↦ estimatorP3 f' μ p y) fun n u ↦ ?_
  have hdq := measurable_joint_diffQuotient hF hF_meas
  fin_cases u
  · change Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      estimatorP3 (F a.2.1) μ p a.1 n a.2.2 0)
    simp_rw [estimatorP3_zero]
    exact measurable_const.mul (((hdq (μ (n + 1))).sub (hdq (μ n))).div_const (p n).toReal)
  · change Measurable (fun a : EuclideanSpace ℝ (Fin d) × Ξ × EuclideanSpace ℝ (Fin d) ↦
      estimatorP3 (F a.2.1) μ p a.1 n a.2.2 1)
    simp_rw [estimatorP3_one]; exact measurable_const.mul (hdq (μ 1))

private lemma integrable_norm_grad_sq_of_sample {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ} {fStarXi : Ξ → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    {x : EuclideanSpace ℝ (Fin d)} (hFx : Integrable (fun ξ ↦ F ξ x) ν) :
    Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν := by
  have hmeas : Measurable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) :=
    (measurable_grad_sample hF hF_meas x).norm.pow_const 2
  refine ((hFx.sub hfStarXi).const_mul (2 * L)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Optimization.norm_gradient_sq_le_two_mul_sub_of_bddBelow (hF ξ) (hlow ξ) x

private lemma integrable_tail_coeff_estimatorJoint {d : ℕ} [NeZero d] {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {μ : ℕ+ → ℝ} {p : PMF ℕ+}
    (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    Integrable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
        c₁ + c₂ * ((μ (q.1 + 1) - μ q.1) ^ 2 / (p q.1).toReal ^ 2))
      (estimatorJointMeasure p (scaledSphereMeasure d) Q) := by
  let bN : ℕ+ → ℝ := fun n ↦ c₁ + c₂ * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)
  have hsum : Summable (fun n : ℕ+ ↦ (p n).toReal * ‖bN n‖) := by
    have heq : (fun n : ℕ+ ↦ (p n).toReal * ‖bN n‖) = fun n ↦
        (p n).toReal * c₁ + c₂ * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal) := by
      ext n
      have hnn : 0 ≤ bN n := by dsimp [bN]; positivity
      have hp_ne := hp.toReal_ne_zero n
      rw [Real.norm_of_nonneg hnn]
      dsimp [bN]; field_simp [hp_ne]
    rw [heq]
    exact ((summable_pmf_toReal p).mul_right c₁).add (hvarrho.mul_left c₂)
  have hint_bN : Integrable bN p.toMeasure := integrable_pmf_of_summable hsum
  rw [estimatorJointMeasure_def]
  exact hint_bN.comp_fst ((scaledSphereMeasure d).prod Q)

private lemma sq_diffRemainder_pieces_le {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (∇ f)) {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n)
    {p : PMF ℕ+} (x v : EuclideanSpace ℝ (Fin d)) (n : ℕ+) (hv : ‖v‖ ^ 2 = (d : ℝ)) :
    ⟪∇ f x, v⟫_ℝ ^ 2 ≤ ‖∇ f x‖ ^ 2 * (d : ℝ) ∧
      (diffRemainder f x v (μ 1)) ^ 2 ≤ L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 ∧
      ((diffRemainder f x v (μ (n + 1)) - diffRemainder f x v (μ n)) / (p n).toReal) ^ 2 ≤
        L ^ 2 * (d : ℝ) ^ 2 / 4 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · calc ⟪∇ f x, v⟫_ℝ ^ 2 = |⟪∇ f x, v⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖∇ f x‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖∇ f x‖ ^ 2 * (d : ℝ) := by rw [mul_pow, hv]
  · have h1 := abs_diffRemainder_le hf x v (hμ_pos 1).ne'
    rw [hv, abs_of_pos (hμ_pos 1)] at h1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    linarith [show (L / 2 * μ 1 * (d : ℝ)) ^ 2 = L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2 by ring]
  · rw [div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg (p n).toReal)
    have hsub := abs_diffRemainder_sub_le hf x v (hμ_pos (n + 1)) (hμ_pos n)
    rw [hv] at hsub
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    rw [sq_abs] at hsq
    linarith [show (L / 2 * |μ (n + 1) - μ n| * (d : ℝ)) ^ 2 =
      L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ (n + 1) - μ n) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring]

private lemma memLp_two_stochastic_of_bound {d : ℕ} [NeZero d] {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {ν : Measure Ξ} {Q : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q]
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {μ : ℕ+ → ℝ} {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    {x : EuclideanSpace ℝ (Fin d)} (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν)
    (a b₁ b₂ : ℝ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hmeas : Measurable (stochasticZOOEstimator F P x))
    (hbound : ∀ ξ n v u, ‖v‖ ^ 2 = (d : ℝ) →
      (P (F ξ) x n v u) ^ 2 ≤
        a * ‖∇ (F ξ) x‖ ^ 2 * (d : ℝ) + b₁ + b₂ * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)) :
    MemLp (stochasticZOOEstimator F P x) 2
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) Q)) := by
  let μJ := estimatorJointMeasure p (scaledSphereMeasure d) Q
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  let c₁ : ℝ := (d : ℝ) * b₁
  let c₂ : ℝ := (d : ℝ) * b₂
  have hint_q : Integrable (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      c₁ + c₂ * ((μ (q.1 + 1) - μ q.1) ^ 2 / (p q.1).toReal ^ 2)) μJ :=
    integrable_tail_coeff_estimatorJoint hp hvarrho (by positivity) (by positivity)
  have hint_dom : Integrable (fun q : Ξ × ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      a * (d : ℝ) ^ 2 * ‖∇ (F q.1) x‖ ^ 2 +
        (c₁ + c₂ * ((μ (q.2.1 + 1) - μ q.2.1) ^ 2 / (p q.2.1).toReal ^ 2))) (ν.prod μJ) :=
    Integrable.add ((hGx_sq.const_mul (a * (d : ℝ) ^ 2)).comp_fst μJ) (hint_q.comp_snd ν)
  refine hint_dom.mono' ((hmeas.norm.pow_const 2).aestronglyMeasurable) ?_
  have hae : ∀ᵐ q ∂(ν.prod μJ), ‖q.2.2.1‖ ^ 2 = (d : ℝ) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_norm_sq_estimatorJointMeasure p _)
  filter_upwards [hae] with ⟨ξ, n, v, u⟩ hq
  dsimp only at hq
  rw [Real.norm_of_nonneg (sq_nonneg _), stochasticZOOEstimator_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hq]
  have hmul := mul_le_mul_of_nonneg_right (hbound ξ n v u hq) (Nat.cast_nonneg d)
  linarith [show (a * ‖∇ (F ξ) x‖ ^ 2 * (d : ℝ) + b₁ +
      b₂ * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)) * (d : ℝ) =
      a * (d : ℝ) ^ 2 * ‖∇ (F ξ) x‖ ^ 2 +
        (c₁ + c₂ * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2)) by dsimp [c₁, c₂]; ring]

private lemma memLp_two_stochasticEstimatorP4_of_grad_sq {d : ℕ} [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    {x : EuclideanSpace ℝ (Fin d)} (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν) :
    MemLp (stochasticEstimatorP4 F μ p x) 2
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))) := by
  have hmeas : Measurable (stochasticEstimatorP4 F μ p x) :=
    (measurable_uncurry_stochasticEstimatorP4 hF hF_meas μ p).comp
      (measurable_const.prodMk measurable_id)
  refine memLp_two_stochastic_of_bound (P := fun f' y ↦ estimatorP4 f' μ p y) hp hvarrho hGx_sq
    3 (3 * (L ^ 2 * (d : ℝ) ^ 2 / 4 * (μ 1) ^ 2)) (3 * (L ^ 2 * (d : ℝ) ^ 2 / 4))
    (by positivity) (by positivity) hmeas fun ξ n v _ hq ↦ ?_
  rcases sq_diffRemainder_pieces_le (hF ξ) hμ_pos (p := p) x v n hq with ⟨ha, hb, hc⟩
  rw [estimatorP4_apply, telescopingTerm_eq_inner_add_diffRemainder (F ξ) μ p x n v
    (hμ_pos 1).ne' (hμ_pos n).ne' (hμ_pos (n + 1)).ne']
  have h3 : ∀ r₁ r₂ r₃ : ℝ, (r₁ + r₂ + r₃) ^ 2 ≤ 3 * (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) := fun r₁ r₂ r₃ ↦ by
    nlinarith [sq_nonneg (r₁ - r₂), sq_nonneg (r₁ - r₃), sq_nonneg (r₂ - r₃)]
  have := h3 ⟪∇ (F ξ) x, v⟫_ℝ (diffRemainder (F ξ) x v (μ 1))
    ((diffRemainder (F ξ) x v (μ (n + 1)) - diffRemainder (F ξ) x v (μ n)) / (p n).toReal)
  linarith

private lemma memLp_two_stochasticEstimatorP3_of_grad_sq {d : ℕ} [NeZero d] {Ξ : Type*}
    [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    {μ : ℕ+ → ℝ} (hμ_pos : ∀ n : ℕ+, 0 < μ n) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hvarrho : Summable (fun n : ℕ+ ↦ (μ (n + 1) - μ n) ^ 2 / (p n).toReal))
    {x : EuclideanSpace ℝ (Fin d)} (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν) :
    MemLp (stochasticEstimatorP3 F μ p x) 2
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2))) := by
  have hmeas : Measurable (stochasticEstimatorP3 F μ p x) :=
    (measurable_uncurry_stochasticEstimatorP3 hF hF_meas μ p).comp
      (measurable_const.prodMk measurable_id)
  refine memLp_two_stochastic_of_bound (P := fun f' y ↦ estimatorP3 f' μ p y) hp hvarrho hGx_sq
    8 (2 * L ^ 2 * (d : ℝ) ^ 2 * (μ 1) ^ 2) (L ^ 2 * (d : ℝ) ^ 2)
    (by positivity) (by positivity) hmeas fun ξ n v u hq ↦ ?_
  rcases sq_diffRemainder_pieces_le (hF ξ) hμ_pos (p := p) x v n hq with ⟨ha, hb, hc⟩
  have hnn1 : 0 ≤ ‖∇ (F ξ) x‖ ^ 2 * (d : ℝ) := by positivity
  have hnn2 : 0 ≤ L ^ 2 * (d : ℝ) ^ 2 * (μ 1) ^ 2 := by positivity
  have hnn3 : 0 ≤ L ^ 2 * (d : ℝ) ^ 2 * ((μ (n + 1) - μ n) ^ 2 / (p n).toReal ^ 2) := by
    positivity
  fin_cases u
  · change (estimatorP3 (F ξ) μ p x n v 0) ^ 2 ≤ _
    rw [estimatorP3_zero,
      diffQuotient_sub_diffQuotient (F ξ) x v (hμ_pos (n + 1)).ne' (hμ_pos n).ne',
      show (2 * ((diffRemainder (F ξ) x v (μ (n + 1)) - diffRemainder (F ξ) x v (μ n)) /
        (p n).toReal)) ^ 2 = 4 * ((diffRemainder (F ξ) x v (μ (n + 1)) -
        diffRemainder (F ξ) x v (μ n)) / (p n).toReal) ^ 2 by ring]
    linarith
  · change (estimatorP3 (F ξ) μ p x n v 1) ^ 2 ≤ _
    rw [estimatorP3_one, diffQuotient_eq_inner_add_diffRemainder (F ξ) x v (hμ_pos 1).ne']
    have h8 : (2 * (⟪∇ (F ξ) x, v⟫_ℝ + diffRemainder (F ξ) x v (μ 1))) ^ 2 ≤
        8 * ⟪∇ (F ξ) x, v⟫_ℝ ^ 2 + 8 * (diffRemainder (F ξ) x v (μ 1)) ^ 2 := by
      nlinarith [sq_nonneg (⟪∇ (F ξ) x, v⟫_ℝ - diffRemainder (F ξ) x v (μ 1))]
    linarith

private lemma integral_sq_add_variance_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} (hg_mem : MemLp g 2 P) (hg_mean : ∫ ω, g ω ∂P = m) :
    ∫ ω, ‖g ω‖ ^ 2 ∂P = (∫ ω, ‖g ω - m‖ ^ 2 ∂P) + ‖m‖ ^ 2 := by
  have hint_sq : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P := hg_mem.integrable_norm_pow two_ne_zero
  have hint_in : Integrable (fun ω ↦ 2 * ⟪g ω, m⟫_ℝ) P := by
    have h1 : Integrable (fun ω ↦ ⟪m, g ω⟫_ℝ) P :=
      (innerSL ℝ m).integrable_comp (hg_mem.integrable one_le_two)
    have hsymm : (fun ω ↦ 2 * ⟪g ω, m⟫_ℝ) = fun ω ↦ 2 * ⟪m, g ω⟫_ℝ := by
      ext ω; rw [real_inner_comm]
    rw [hsymm]
    exact h1.const_mul 2
  have hsub : Integrable (fun ω ↦ ‖g ω‖ ^ 2 - 2 * ⟪g ω, m⟫_ℝ) P := hint_sq.sub hint_in
  have hexp : (fun ω ↦ ‖g ω - m‖ ^ 2) =
      fun ω ↦ (‖g ω‖ ^ 2 - 2 * ⟪g ω, m⟫_ℝ) + ‖m‖ ^ 2 := by
    ext ω; exact norm_sub_sq_real _ _
  have hcomm : ∫ ω, ⟪g ω, m⟫_ℝ ∂P = ‖m‖ ^ 2 := by
    have hc := (innerSL ℝ m).integral_comp_comm (hg_mem.integrable one_le_two)
    dsimp only [innerSL_apply_apply] at hc
    have hsymm : (fun ω ↦ ⟪g ω, m⟫_ℝ) = fun ω ↦ ⟪m, g ω⟫_ℝ := by
      ext ω; rw [real_inner_comm]
    rw [hsymm, hc, hg_mean, real_inner_self_eq_norm_sq]
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hint_sq hint_in,
    integral_const_mul, hcomm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private lemma integrable_grad_of_grad_sq {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : ℝ}
    {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    {x : EuclideanSpace ℝ (Fin d)} (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν) :
    Integrable (fun ξ ↦ ∇ (F ξ) x) ν :=
  ((memLp_two_iff_integrable_sq_norm (measurable_grad_sample hF hF_meas x).aestronglyMeasurable).mpr
    hGx_sq).integrable one_le_two

private lemma hasExpectedSmoothness_stochastic_slice {d : ℕ} [NeZero d] {Ξ Ω : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ω] {ν : Measure Ξ} {Q : Measure Ω}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) →
      ℕ+ → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {p : PMF ℕ+} {x : EuclideanSpace ℝ (Fin d)} (α β : ℝ)
    (hGx_sq : Integrable (fun ξ ↦ ‖∇ (F ξ) x‖ ^ 2) ν)
    (hgrad_eq : ∇ f x = ∫ ξ, ∇ (F ξ) x ∂ν)
    (hmem : MemLp (stochasticZOOEstimator F P x) 2
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) Q)))
    (hmem_ξ : ∀ ξ, MemLp (fun q : ℕ+ × EuclideanSpace ℝ (Fin d) × Ω ↦
      P (F ξ) x q.1 q.2.1 q.2.2 • q.2.1) 2
      (estimatorJointMeasure p (scaledSphereMeasure d) Q))
    (hmean_ξ : ∀ ξ, ∫ q, P (F ξ) x q.1 q.2.1 q.2.2 • q.2.1
      ∂(estimatorJointMeasure p (scaledSphereMeasure d) Q) = ∇ (F ξ) x)
    (hvar_ξ : ∀ ξ, estimatorVariance (F ξ) p (scaledSphereMeasure d) Q x (P (F ξ) x) ≤
      (α - 1) * ‖∇ (F ξ) x‖ ^ 2 + β) :
    let μJ := estimatorJointMeasure p (scaledSphereMeasure d) Q
    Integrable (stochasticZOOEstimator F P x) (ν.prod μJ) ∧
      MemLp (stochasticZOOEstimator F P x) 2 (ν.prod μJ) ∧
      ∫ q, stochasticZOOEstimator F P x q ∂(ν.prod μJ) = ∇ f x ∧
      ∫ q, ‖stochasticZOOEstimator F P x q‖ ^ 2 ∂(ν.prod μJ) ≤
        α * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν + β := by
  let μJ := estimatorJointMeasure p (scaledSphereMeasure d) Q
  have hint : Integrable (stochasticZOOEstimator F P x) (ν.prod μJ) := hmem.integrable one_le_two
  have hmean : ∫ q, stochasticZOOEstimator F P x q ∂(ν.prod μJ) = ∇ f x := by
    rw [integral_prod _ hint]
    have hinner : ∀ ξ : Ξ, ∫ q, stochasticZOOEstimator F P x (ξ, q) ∂μJ = ∇ (F ξ) x := fun ξ ↦ by
      simpa [stochasticZOOEstimator_apply] using hmean_ξ ξ
    simp_rw [hinner, hgrad_eq]
  have hsq_int : Integrable (fun q ↦ ‖stochasticZOOEstimator F P x q‖ ^ 2) (ν.prod μJ) := by
    simpa using hmem.integrable_norm_pow two_ne_zero
  have hslice_le : ∀ ξ : Ξ,
      ∫ q, ‖stochasticZOOEstimator F P x (ξ, q)‖ ^ 2 ∂μJ ≤ α * ‖∇ (F ξ) x‖ ^ 2 + β := fun ξ ↦ by
    have hdecomp := integral_sq_add_variance_eq (hmem_ξ ξ) (hmean_ξ ξ)
    have hvar := hvar_ξ ξ
    rw [← estimatorVariance_def (F ξ) p (scaledSphereMeasure d) Q x (P (F ξ) x)] at hdecomp
    have heq_slice : (fun q ↦ ‖stochasticZOOEstimator F P x (ξ, q)‖ ^ 2) =
        fun q ↦ ‖P (F ξ) x q.1 q.2.1 q.2.2 • q.2.1‖ ^ 2 := rfl
    rw [heq_slice, hdecomp]
    linarith
  have hdom : Integrable (fun ξ ↦ α * ‖∇ (F ξ) x‖ ^ 2 + β) ν :=
    (hGx_sq.const_mul α).add (integrable_const _)
  have hbound : ∫ q, ‖stochasticZOOEstimator F P x q‖ ^ 2 ∂(ν.prod μJ) ≤
      α * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν + β := by
    rw [integral_prod _ hsq_int]
    calc ∫ ξ, (∫ q, ‖stochasticZOOEstimator F P x (ξ, q)‖ ^ 2 ∂μJ) ∂ν
        ≤ ∫ ξ, (α * ‖∇ (F ξ) x‖ ^ 2 + β) ∂ν :=
          integral_mono hsq_int.integral_prod_left hdom hslice_le
      _ = α * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν + β := by
          rw [integral_add (hGx_sq.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact ⟨hint, hmem, hmean, hbound⟩

/-- Sharp ABC expected smoothness bound for `stochasticEstimatorP4` under `HasLipschitzGrad`,
with optimal noise coefficient `L ^ 2 / 4 * d ^ 3 * μ₁ ^ 2`. -/
theorem lemma_2_repaired_p4_sharp {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p)) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.HasExpectedSmoothness
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)))
      f fStar ((d : ℝ) * L) 0
      (L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 + 2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν))
      x (stochasticEstimatorP4 F (tailStepsize μ₁ p) p x) := by
  let μ := tailStepsize μ₁ p
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := fun n ↦ tailStepsize_pos hμ₁ hp n
  have hvarrho := summable_varrho_tailStepsize μ₁ hp
  have hvarrho_eq := varrho_tailStepsize μ₁ hp
  have hGx_sq := integrable_norm_grad_sq_of_sample hF hlow hfStarXi hF_meas (hFx x)
  have hGx := integrable_grad_of_integrable_apply hF hFx hF_meas
  have hgrad_eq : ∇ f x = ∫ ξ, ∇ (F ξ) x ∂ν := by
    rw [show f = fun y ↦ ∫ ξ, F ξ y ∂ν from funext hf_eq]
    exact gradient_expectation_eq hF hFx hGx x
  rcases hasExpectedSmoothness_stochastic_slice (P := fun f' y ↦ estimatorP4 f' μ p y)
      (d : ℝ) (L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2) hGx_sq hgrad_eq
      (memLp_two_stochasticEstimatorP4_of_grad_sq hF hF_meas hμ_pos hp hvarrho hGx_sq)
      (fun ξ ↦ memLp_two_estimatorP4_of_hasLipschitzGrad (hF ξ) hμ_pos hp hvarrho x)
      (fun ξ ↦ integral_joint_estimatorP4_of_hasLipschitzGrad (hF ξ) hμ_pos hμ_sum hp hvarrho x)
      (fun ξ ↦ by
        have hv := lemma_variance_p4_sharp (hF ξ) hμ_pos hμ_sum hp hvarrho x
        rw [hvarrho_eq] at hv; linarith) with ⟨hint, hmem, hmean, hbound⟩
  have h0 := lemma_0_repaired fStar hF hlow hfStarXi (hFx x) (hf_eq x) hGx_sq
  rw [Optimization.hasExpectedSmoothness_iff]
  refine ⟨hint, hmem, hmean, ?_⟩
  have hbound' : ∫ q, ‖stochasticEstimatorP4 F μ p x q‖ ^ 2
      ∂(ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))) ≤
      (d : ℝ) * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν + L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 := hbound
  have hmul : (d : ℝ) * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν ≤
      (d : ℝ) * (2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) :=
    mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg d)
  have halg : (d : ℝ) * (2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
      L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 =
      2 * ((d : ℝ) * L) * (f x - fStar) + 0 * ‖∇ f x‖ ^ 2 +
        (L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 + 2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) := by
    ring
  exact hbound'.trans ((add_le_add_left hmul _).trans_eq halg)

/-- Repaired ABC expected smoothness bound for `stochasticEstimatorP4` using the source paper's
constant `zooVarianceConst4 L = 5 * L ^ 2 / 4`. -/
theorem lemma_2_repaired_p4 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p)) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.HasExpectedSmoothness
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)))
      f fStar ((d : ℝ) * L) 0
      (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        2 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν))
      x (stochasticEstimatorP4 F (tailStepsize μ₁ p) p x) := by
  have hsharp := lemma_2_repaired_p4_sharp (fStar := fStar)
    hF hlow hfStarXi hF_meas hFx hf_eq hμ₁ hp hμ_sum x
  rw [Optimization.hasExpectedSmoothness_iff] at hsharp ⊢
  refine ⟨hsharp.1, hsharp.2.1, hsharp.2.2.1, hsharp.2.2.2.trans ?_⟩
  rw [zooVarianceConst4_apply]
  have hle : L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 ≤ 5 * L ^ 2 / 4 * (d : ℝ) ^ 3 * μ₁ ^ 2 := by
    have : 0 ≤ L ^ 2 * (d : ℝ) ^ 3 * μ₁ ^ 2 := by positivity
    linarith
  linarith

/-- Deterministic-objective BC expected smoothness bound (`A = 0, B = d`) for `estimatorP4`
without a sample-variation gap. -/
theorem lemma_2_repaired_p4_deterministic_bc {d : ℕ} [NeZero d] {L fStar μ₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzGrad L f (∇ f))
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p)) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.HasExpectedSmoothness
      (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1))
      f fStar 0 (d : ℝ) (zooVarianceConst4 L * (d : ℝ) ^ 3 * μ₁ ^ 2) x
      (fun q ↦ estimatorP4 f (tailStepsize μ₁ p) p x q.1 q.2.1 q.2.2 • q.2.1) := by
  let μ := tailStepsize μ₁ p
  let μJ := estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 1)
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := fun n ↦ tailStepsize_pos hμ₁ hp n
  have hvarrho := summable_varrho_tailStepsize μ₁ hp
  have hvarrho_eq := varrho_tailStepsize μ₁ hp
  have hmem := memLp_two_estimatorP4_of_hasLipschitzGrad hf hμ_pos hp hvarrho x
  have hmean := integral_joint_estimatorP4_of_hasLipschitzGrad hf hμ_pos hμ_sum hp hvarrho x
  have hdecomp := integral_sq_add_variance_eq hmem hmean
  have hvar := lemma_variance_p4_sharp hf hμ_pos hμ_sum hp hvarrho x
  rw [hvarrho_eq] at hvar
  rw [← estimatorVariance_def f p (scaledSphereMeasure d) (uniformFinMeasure 1) x
    (estimatorP4 f μ p x)] at hdecomp
  rw [Optimization.hasExpectedSmoothness_iff, zooVarianceConst4_apply]
  refine ⟨hmem.integrable one_le_two, hmem, hmean, ?_⟩
  have hnn : 0 ≤ L ^ 2 * (d : ℝ) ^ 3 * μ₁ ^ 2 := by positivity
  linarith

/-- Repaired ABC expected smoothness bound for `stochasticEstimatorP3`, with
`A = 3 * d * L`, `B = 0`, and `C = zooVarianceConst3 L * d ^ 3 * μ₁ ^ 2 + 6 * d * L * Δ`. -/
theorem lemma_2_repaired_p3 {d : ℕ} [NeZero d] {Ξ : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L fStar μ₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {F : Ξ → EuclideanSpace ℝ (Fin d) → ℝ}
    {fStarXi : Ξ → ℝ} (hFC2 : ∀ ξ, ContDiff ℝ 2 (F ξ))
    (hF : ∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ)))
    (hlow : ∀ ξ y, fStarXi ξ ≤ F ξ y) (hfStarXi : Integrable fStarXi ν)
    (hF_meas : ∀ y, Measurable (fun ξ ↦ F ξ y))
    (hFx : ∀ y, Integrable (fun ξ ↦ F ξ y) ν)
    (hf_eq : ∀ y, f y = ∫ ξ, F ξ y ∂ν)
    (hμ₁ : 0 < μ₁) {p : PMF ℕ+} (hp : IsPositivePMF p)
    (hμ_sum : Summable (tailStepsize μ₁ p)) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.HasExpectedSmoothness
      (ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2)))
      f fStar (3 * (d : ℝ) * L) 0
      (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
        6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν))
      x (stochasticEstimatorP3 F (tailStepsize μ₁ p) p x) := by
  let μ := tailStepsize μ₁ p
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := fun n ↦ tailStepsize_pos hμ₁ hp n
  have hvarrho := summable_varrho_tailStepsize μ₁ hp
  have hvarrho_eq := varrho_tailStepsize μ₁ hp
  have hGx_sq := integrable_norm_grad_sq_of_sample hF hlow hfStarXi hF_meas (hFx x)
  have hGx := integrable_grad_of_integrable_apply hF hFx hF_meas
  have hgrad_eq : ∇ f x = ∫ ξ, ∇ (F ξ) x ∂ν := by
    rw [show f = fun y ↦ ∫ ξ, F ξ y ∂ν from funext hf_eq]
    exact gradient_expectation_eq hF hFx hGx x
  rcases hasExpectedSmoothness_stochastic_slice (P := fun f' y ↦ estimatorP3 f' μ p y)
      (3 * (d : ℝ)) (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2) hGx_sq hgrad_eq
      (memLp_two_stochasticEstimatorP3_of_grad_sq hF hF_meas hμ_pos hp hvarrho hGx_sq)
      (fun ξ ↦ memLp_two_estimatorP3 (hFC2 ξ) (hF ξ) hμ_pos hp hvarrho x)
      (fun ξ ↦ integral_joint_estimatorP3 (hFC2 ξ) (hF ξ) hμ_pos hμ_sum hp hvarrho x)
      (fun ξ ↦ by
        have hv := thm_variance_p3_repaired (hFC2 ξ) (hF ξ) hμ_pos hμ_sum hp hvarrho x
        rw [hvarrho_eq, show μ 1 = μ₁ from tailStepsize_one μ₁ p] at hv
        rw [zooVarianceConst3_apply]; linarith) with ⟨hint, hmem, hmean, hbound⟩
  have h0 := lemma_0_repaired fStar hF hlow hfStarXi (hFx x) (hf_eq x) hGx_sq
  rw [Optimization.hasExpectedSmoothness_iff]
  refine ⟨hint, hmem, hmean, ?_⟩
  have hbound' : ∫ q, ‖stochasticEstimatorP3 F μ p x q‖ ^ 2
      ∂(ν.prod (estimatorJointMeasure p (scaledSphereMeasure d) (uniformFinMeasure 2))) ≤
      3 * (d : ℝ) * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν + zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 := hbound
  have hmul : 3 * (d : ℝ) * ∫ ξ, ‖∇ (F ξ) x‖ ^ 2 ∂ν ≤
      3 * (d : ℝ) * (2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) :=
    mul_le_mul_of_nonneg_left h0 (by positivity)
  have halg : 3 * (d : ℝ) * (2 * L * (f x - fStar) + 2 * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) +
      zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 =
      2 * (3 * (d : ℝ) * L) * (f x - fStar) + 0 * ‖∇ f x‖ ^ 2 +
        (zooVarianceConst3 L * (d : ℝ) ^ 3 * μ₁ ^ 2 +
          6 * (d : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) := by
    ring
  exact hbound'.trans ((add_le_add_left hmul _).trans_eq halg)

private lemma telescopingTerm_norm_sq_mul {d : ℕ} (c : ℝ) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+}
    (hp : IsPositivePMF p) (x v : EuclideanSpace ℝ (Fin d)) (n : ℕ+) :
    telescopingTerm (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c)
      (tailStepsize μ₁ p) p x n v =
      ⟪(2 * c) • x, v⟫_ℝ := by
  have hμ_pos : ∀ m : ℕ+, 0 < tailStepsize μ₁ p m := fun m ↦ tailStepsize_pos hμ₁ hp m
  have hdq : ∀ m : ℝ, m ≠ 0 →
      diffQuotient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * c) x v m =
        ⟪(2 * c) • x, v⟫_ℝ + m * c * ‖v‖ ^ 2 := fun m hm ↦ by
    rw [diffQuotient_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left]
    field_simp [hm]
    ring
  rw [telescopingTerm_apply, hdq _ (hμ_pos 1).ne', hdq _ (hμ_pos (n + 1)).ne',
    hdq _ (hμ_pos n).ne', tailStepsize_one]
  have hsub := tailStepsize_sub_succ μ₁ p n
  have hp_ne := hp.toReal_ne_zero n
  have hdiff : tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n = -(μ₁ * (p n).toReal) := by
    linarith
  calc ⟪(2 * c) • x, v⟫_ℝ + μ₁ * c * ‖v‖ ^ 2 +
        (⟪(2 * c) • x, v⟫_ℝ + tailStepsize μ₁ p (n + 1) * c * ‖v‖ ^ 2 -
          (⟪(2 * c) • x, v⟫_ℝ + tailStepsize μ₁ p n * c * ‖v‖ ^ 2)) / (p n).toReal
      = ⟪(2 * c) • x, v⟫_ℝ +
          (μ₁ + (tailStepsize μ₁ p (n + 1) - tailStepsize μ₁ p n) /
            (p n).toReal) * c * ‖v‖ ^ 2 := by ring
    _ = ⟪(2 * c) • x, v⟫_ℝ := by rw [hdiff]; field_simp [hp_ne]; ring

private lemma counterexample_lemma_2_p2_not_mem {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {p : PMF ℕ+}
    (hp : IsPositivePMF p) (hμ_sum : Summable (tailStepsize μ₁ p))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 4) :
    ¬ MemLp (stochasticEstimatorP2 (fun (_ : Unit) y ↦ ‖y‖ ^ 2 / 4) (tailStepsize μ₁ p) p x) 2
        ((Measure.dirac ()).prod
          (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 3))) := by
  intro hmem
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2 / 4
  let μ : ℕ+ → ℝ := tailStepsize μ₁ p
  let μJ3 := estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 3)
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := fun n ↦ tailStepsize_pos hμ₁ hp n
  have hgrad_ne : ∇ f0 x ≠ 0 := by
    rw [show f0 = fun y ↦ ‖y‖ ^ 2 / 4 from rfl, half_norm_sq_div_four_grad]
    intro h0
    dsimp only at h0
    have hnorm : ‖(1 / 2 : ℝ) • x‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hx]; norm_num
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  let g2 : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ estimatorP2 f0 μ p x q.1 q.2.1 q.2.2 • q.2.1
  have hmeas_g2 : Measurable g2 := by
    refine measurable_joint_of_measurable fun n u ↦ ?_
    have hcont_dq : ∀ m : ℝ, Continuous (fun v ↦ diffQuotient f0 x v m) := fun m ↦ by
      simp_rw [diffQuotient_apply]
      exact ((half_norm_sq_div_four_lipschitzGrad.continuous.comp
        (continuous_const.add ((continuous_const (y := m)).smul continuous_id))).sub
        continuous_const).div_const m
    have hscal : Continuous (fun v ↦ estimatorP2 f0 μ p x n v u) := by
      fin_cases u
      · change Continuous (fun v ↦ estimatorP2 f0 μ p x n v 0)
        simp_rw [estimatorP2_zero]; exact continuous_const.mul (hcont_dq (μ 1))
      · change Continuous (fun v ↦ estimatorP2 f0 μ p x n v 1)
        simp_rw [estimatorP2_one]
        exact continuous_const.mul ((hcont_dq (μ (n + 1))).div_const _)
      · change Continuous (fun v ↦ estimatorP2 f0 μ p x n v 2)
        simp_rw [estimatorP2_two]
        exact continuous_const.mul ((hcont_dq (μ n)).neg.div_const _)
    exact (hscal.smul continuous_id).measurable
  have hcomp : stochasticEstimatorP2 (fun (_ : Unit) ↦ f0) μ p x = g2 ∘ Prod.snd := by
    ext ⟨_, _, _, _⟩; rfl
  rw [hcomp] at hmem
  have hmem2 : MemLp g2 2 μJ3 := by
    rw [← (measurePreserving_snd (μ := Measure.dirac ()) (ν := μJ3)).map_eq,
      memLp_map_measure_iff
        (by rw [(measurePreserving_snd (μ := Measure.dirac ()) (ν := μJ3)).map_eq]
            exact hmeas_g2.aestronglyMeasurable)
        measurable_snd.aemeasurable]
    exact hmem
  exact not_memLp_two_estimatorP2_of_grad_ne_zero
    (half_norm_sq_div_four_lipschitzGrad (d := 2)) hμ_pos hμ_sum hp hgrad_ne hmem2

/-- Genuine-carrier counterexamples to both the `k = 2` and `k = 4` claims in Lemma D.4
on `EuclideanSpace ℝ (Fin 2)` with `F _ y = ‖y‖ ^ 2 / 4` (`L = 1 / 2`, `fStar = 0`, `fStarXi = 0`),
`x = EuclideanSpace.single 0 4`, `p = geometricPMF (1 / 4)`, and `μ = tailStepsize (1 / 10) p`:
(a) `varrho = μ₁ ^ 2` and `varphi = (16 / 9) * μ₁ ^ 2 ≤ 2 * μ₁ ^ 2`, yet `stochasticEstimatorP2`
has variance `⊤` and fails `MemLp _ 2`;
(b) `stochasticEstimatorP4` has second moment `8`, exceeding `d * L * ‖∇ f x‖ ^ 2 + C_4 d^3 μ₁^2 =
161 / 40`. -/
theorem counterexample_lemma_2 :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : Measure Ξ) (_ : IsProbabilityMeasure ν)
      (F : Ξ → EuclideanSpace ℝ (Fin 2) → ℝ) (fStarXi : Ξ → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (p : PMF ℕ+) (μ₁ : ℝ),
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∫ ξ, F ξ y ∂ν
      let μ : ℕ+ → ℝ := tailStepsize μ₁ p
      let L : ℝ := 1 / 2
      let fStar : ℝ := 0
      0 < μ₁ ∧ IsPositivePMF p ∧ Summable μ ∧
      varrho μ p = μ₁ ^ 2 ∧ varphi μ p ≤ 2 * μ₁ ^ 2 ∧
      (∀ ξ, ContDiff ℝ 2 (F ξ)) ∧
      (∀ ξ, TauCeti.HasLipschitzGrad L (F ξ) (∇ (F ξ))) ∧
      (∀ ξ y, fStarXi ξ ≤ F ξ y) ∧ (∀ y, fStar ≤ f y) ∧
      (∀ ξ, estimatorVarianceENNReal (F ξ) p (scaledSphereMeasure 2) (uniformFinMeasure 3) x
        (estimatorP2 (F ξ) μ p x) = ⊤) ∧
      ¬ MemLp (stochasticEstimatorP2 F μ p x) 2
          (ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 3))) ∧
      ¬ (∫ q, ‖stochasticEstimatorP4 F μ p x q‖ ^ 2
            ∂(ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))) ≤
          (2 : ℝ) * L * ‖∇ f x‖ ^ 2 + zooVarianceConst4 L * (2 : ℝ) ^ 3 * μ₁ ^ 2 +
            2 * (2 : ℝ) * L * (fStar - ∫ ξ, fStarXi ξ ∂ν)) := by
  let ν : Measure Unit := Measure.dirac ()
  let F : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ ‖y‖ ^ 2 / 4
  let fStarXi : Unit → ℝ := fun _ ↦ 0
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  let hc0 : (0 : ℝ) < 1 / 4 := by norm_num
  let hc1 : (1 / 4 : ℝ) < 1 := by norm_num
  let p : PMF ℕ+ := geometricPMF (1 / 4) hc0 hc1
  let μ₁ : ℝ := 1 / 10
  refine ⟨Unit, inferInstance, ν, inferInstance, F, fStarXi, x, p, μ₁, ?_⟩
  dsimp only
  let μ : ℕ+ → ℝ := tailStepsize μ₁ p
  have hp : IsPositivePMF p := isPositivePMF_geometricPMF (1 / 4) hc0 hc1
  have hμ₁ : 0 < μ₁ := by norm_num
  have hμ_eq : μ = geometricStepsize μ₁ (1 / 4) :=
    funext fun n ↦ tailStepsize_geometricPMF μ₁ hc0 hc1 n
  have hμ_sum : Summable μ := by
    rw [hμ_eq]; exact summable_geometricStepsize μ₁ hc0 hc1
  have hμ_pos : ∀ n : ℕ+, 0 < μ n := fun n ↦ tailStepsize_pos hμ₁ hp n
  have hvarrho : varrho μ p = μ₁ ^ 2 := varrho_tailStepsize μ₁ hp
  have hvarphi : varphi μ p ≤ 2 * μ₁ ^ 2 := by
    rw [hμ_eq, varphi_geometric μ₁ hc0 hc1]
    norm_num [μ₁]
  have hf_app : ∀ y : EuclideanSpace ℝ (Fin 2), (∫ ξ : Unit, F ξ y ∂ν) = ‖y‖ ^ 2 / 4 :=
    fun y ↦ by simp [ν, F]
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ∫ ξ : Unit, F ξ y ∂ν) =
      fun y ↦ ‖y‖ ^ 2 / 4 := funext hf_app
  have hx_norm : ‖x‖ = 4 := by simp [x]
  have hgrad_x_sq : ‖∇ (F ()) x‖ ^ 2 = 4 := by
    rw [show F () = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 4 from rfl,
      half_norm_sq_div_four_grad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      hx_norm]
    norm_num
  have hgrad_ne : ∇ (F ()) x ≠ 0 := fun h0 ↦ by simp [h0] at hgrad_x_sq
  have hP4_int : ∫ q, ‖stochasticEstimatorP4 F μ p x q‖ ^ 2
        ∂(ν.prod (estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1))) = 8 := by
    let μJ1 := estimatorJointMeasure p (scaledSphereMeasure 2) (uniformFinMeasure 1)
    have hF_fun : F () = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * (1 / 4) := by
      ext y; simp [F, div_eq_mul_inv]
    have hgrad_fun : ∇ (F ()) x = (2 * (1 / 4 : ℝ)) • x := by
      rw [show F () = fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 4 from rfl,
        half_norm_sq_div_four_grad]
      norm_num
    have heq_dir : (fun q : Unit × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
          ‖stochasticEstimatorP4 F μ p x q‖ ^ 2) =
        fun q ↦ ‖directionalGradEstimator (F ()) x q.2.2.1‖ ^ 2 := by
      ext ⟨⟨⟩, n, v, _⟩
      have htel : telescopingTerm (F ()) μ p x n v = ⟪∇ (F ()) x, v⟫_ℝ := by
        rw [show telescopingTerm (F ()) μ p x n v =
            telescopingTerm (fun y ↦ ‖y‖ ^ 2 * (1 / 4)) μ p x n v by rw [hF_fun],
          telescopingTerm_norm_sq_mul (1 / 4 : ℝ) hμ₁ hp x v n, ← hgrad_fun]
      simp only [stochasticEstimatorP4_apply, estimatorP4_apply, directionalGradEstimator_apply]
      rw [htel]
    rw [heq_dir]
    change ∫ q : Unit × ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1,
        ‖directionalGradEstimator (F ()) x q.2.2.1‖ ^ 2 ∂(ν.prod μJ1) = 8
    dsimp [μJ1]
    rw [estimatorJointMeasure_def,
      integral_fun_snd (f := fun r : ℕ+ × EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
        ‖directionalGradEstimator (F ()) x r.2.1‖ ^ 2),
      integral_fun_snd (f := fun r : EuclideanSpace ℝ (Fin 2) × Fin 1 ↦
        ‖directionalGradEstimator (F ()) x r.1‖ ^ 2),
      integral_fun_fst (f := fun v ↦ ‖directionalGradEstimator (F ()) x v‖ ^ 2),
      integral_norm_sq_directionalGradEstimator (F ()) x, hgrad_x_sq]
    simp [probReal_univ]
    norm_num
  refine ⟨hμ₁, hp, hμ_sum, hvarrho, hvarphi, fun _ ↦ contDiff_two_half_norm_sq_div_four,
    fun _ ↦ half_norm_sq_div_four_lipschitzGrad, fun _ y ↦ by dsimp [F, fStarXi]; positivity,
    fun y ↦ by rw [hf_app]; positivity, fun _ ↦
      estimatorVarianceENNReal_estimatorP2_eq_top_of_grad_ne_zero
        (half_norm_sq_div_four_lipschitzGrad (d := 2)) hμ_pos hμ_sum hp hgrad_ne,
    counterexample_lemma_2_p2_not_mem hμ₁ hp hμ_sum hx_norm, ?_⟩
  rw [hP4_int, hf_eq]
  have hgf : ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 4) x‖ ^ 2 = 4 := hgrad_x_sq
  rw [hgf, zooVarianceConst4_apply]
  simp only [ν, fStarXi, integral_dirac, sub_self, mul_zero, add_zero]
  norm_num [μ₁]

end StochasticZOO

end Papers.arxiv_2510_19953
