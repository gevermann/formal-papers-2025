/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johanssson, "Preference-based optimization from noisy pairwise comparisons",
   arXiv:2512.18511, https://arxiv.org/abs/2512.18511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18511/README.md.
-/

public import Papers.arxiv_2512_18511.Descent

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional
import TauCeti.Probability.Independence.CondExp

/-!
# Assumption-Compliant Counterexamples and Universal Disproofs (`arXiv:2512.18511`)

Provides compiling Lean 4 counterexamples and universal negation disproofs (`¬ ...`) on genuine
carriers satisfying the standing assumptions of Siyi Wang, Zifan Wang, and Karl Henrik Johanssson,
*Preference-based optimization from noisy pairwise comparisons* (`arXiv:2512.18511`, CC0 1.0;
`2025-12-20` `v1`):

1. **Second-order Taylor expansion at the base point (`2_mainresults.tex:66-74`)**:
   `Papers.arxiv_2512_18511.errata_taylor_base_point_counterexample` (and universal disproof
   `Papers.arxiv_2512_18511.errata_taylor_base_point_disproof`) shows that
   `f(x, ξ) = cos (x 0)` on `EuclideanSpace ℝ (Fin 1)` satisfies `HasSmoothStochasticCost 1 f` and
   `HasBoundedCostVariance σ σf f (Measure.dirac ())` for all `σ, σf > 0`, yet at `x_t = 0`,
   `δ = 1`, `u_t = e_0 ∈ S^0` the base-point Taylor equality
   `f(x_t + δ u_t, ξ) = f(x_t, ξ) + δ ⟪∇f(x_t, ξ), u_t⟫ + (δ^2 / 2) ⟪H_f(x_t, ξ) u_t, u_t⟫`
   fails (`cos 1 ≠ 1 / 2`).
2. **Telescoping off-by-one (`2_mainresults.tex:135-144`)**:
   `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_counterexample` (and universal disproof
   `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_disproof`) shows that for
   `f(x, ξ) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 1)` (`HasSmoothStochasticCost 1`,
   `HasBoundedCostVariance σ σf` for all `σ, σf > 0`), canonical i.i.d. sphere sampling, `T = 1`,
   `δ = 1`, `η = 1`, and `x_0 = 10 e_0`, the true sum
   `∑_{t=1}^T (E[F(x_t)] - E[F(x_{t+1})]) = 17 / 2` strictly exceeds the printed bound
   `E[F(x_1)] - E[F(x_T)] = 0`.
3. **Theorem 1 convergence rate under stated assumptions (`2_mainresults.tex:42-47, 147-151`)**:
   - `Papers.arxiv_2512_18511.errata_theorem1_unbounded_below_counterexample`: `f(x, ξ) = x 0`
     on `EuclideanSpace ℝ (Fin 1)` satisfies `HasSmoothStochasticCost 1` and
     `HasBoundedCostVariance σ σf` for every `σ, σf > 0`, yet `avgExpectedGradNorm = 1` identically
     for all `T ≥ 1`, `δ > 0`, and `η > 0`, refuting `\tilde{O}(T^{-1/2} + σ + σ_f)` as
     `T → ∞, σ, σ_f → 0`.
   - `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_counterexample`,
     `Papers.arxiv_2512_18511.errata_theorem1_zero_init_counterexample`, and the universal
     negation disproofs `Papers.arxiv_2512_18511.errata_theorem1_disproof`,
     `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_disproof`,
     `Papers.arxiv_2512_18511.errata_theorem1_noiseless_disproof`, and
     `Papers.arxiv_2512_18511.errata_theorem1_noiseless_constant_delta_disproof`: even when
     `F` is nonnegative, strongly convex, and coercive (`f(x, ξ) = ‖x‖^2 / 2` on
     `EuclideanSpace ℝ (Fin 1)`, `F(x) ≥ 0`), under canonical i.i.d. uniform-sphere sampling,
     `x_0 = 0`, and Theorem 1's parameter choice `η = (Real.sqrt T)⁻¹`, for **every** positive
     constant smoothing radius `δ > 0`, there is a strictly positive `T`-independent constant
     `min (δ / 48, (26 * δ ^ 3)⁻¹) > 0` such that
     `avgExpectedGradNorm ≥ min (δ / 48, (26 * δ ^ 3)⁻¹)` whenever `1 ≤ T` and
     `16 / δ ^ 4 ≤ (T : ℝ)` (and in particular `avgExpectedGradNorm ≥ 1 / 48` at `δ = 1, x_0 = 0`
     for all `T ≥ 16`), refuting both Theorem 1 (`σ, σ_f > 0` arbitrarily small) and the
     deterministic `\tilde{O}(T^{-1/2})` specialization at `2_mainresults.tex:151`.

## Main declarations

* `Papers.arxiv_2512_18511.errata_taylor_base_point_counterexample`,
  `Papers.arxiv_2512_18511.errata_taylor_base_point_disproof`.
* `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_counterexample`,
  `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_disproof`.
* `Papers.arxiv_2512_18511.errata_theorem1_unbounded_below_counterexample`.
* `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_counterexample`,
  `Papers.arxiv_2512_18511.errata_theorem1_zero_init_counterexample`,
  `Papers.arxiv_2512_18511.errata_theorem1_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_noiseless_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_noiseless_constant_delta_disproof`.

## Source correspondence

Documents statement and proof discrepancies in `2_mainresults.tex`:
* `2_mainresults.tex:66-74`:
  `Papers.arxiv_2512_18511.errata_taylor_base_point_counterexample`,
  `Papers.arxiv_2512_18511.errata_taylor_base_point_disproof`.
* `2_mainresults.tex:135-144`:
  `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_counterexample`,
  `Papers.arxiv_2512_18511.errata_telescoping_off_by_one_disproof`.
* `2_mainresults.tex:42-47, 147-151`:
  `Papers.arxiv_2512_18511.errata_theorem1_unbounded_below_counterexample`,
  `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_counterexample`,
  `Papers.arxiv_2512_18511.errata_theorem1_zero_init_counterexample`,
  `Papers.arxiv_2512_18511.errata_theorem1_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_constant_delta_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_noiseless_disproof`,
  `Papers.arxiv_2512_18511.errata_theorem1_noiseless_constant_delta_disproof`.

## Formalization notes

Companion formalization module for `Papers/arxiv_2512_18511/README.md` (`## Formalization Notes`
and `## Refuted Key Results`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18511

open Filter InnerProductSpace MeasureTheory Metric Module PaperLib.Optimization
  ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### Shared `EuclideanSpace ℝ (Fin 1)` helpers -/

section Fin1Helpers

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private def e1Unit : E1 := EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_e1Unit : ‖e1Unit‖ = 1 := by
  change ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1
  rw [PiLp.norm_single, Real.norm_eq_abs]
  norm_num

private def s1Unit : sphere (0 : E1) 1 :=
  ⟨e1Unit, mem_sphere_zero_iff_norm.2 norm_e1Unit⟩

private lemma finrank_E1 : finrank ℝ E1 = 1 := by simp [E1]

private lemma norm_E1_eq_abs (x : E1) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private lemma coord_zero_E1_eq_inner (x : E1) : x 0 = ⟪e1Unit, x⟫ := by
  rw [e1Unit, EuclideanSpace.inner_single_left]
  simp

private lemma integral_uniformSphereMeasure_E1 (g : sphere (0 : E1) 1 → ℝ) :
    ∫ u : sphere (0 : E1) 1, g u ∂TauCeti.Probability.uniformSphereMeasure E1 =
      (1 / 2 : ℝ) * g s1Unit + (1 / 2 : ℝ) * g (-s1Unit) := by
  rw [TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one finrank_E1 s1Unit,
    integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  simp [smul_eq_mul]

private def quadUnitCost (x : E1) (_ : Unit) : ℝ := ‖x‖ ^ 2 / 2

private lemma expectedObjective_quadUnitCost (x : E1) :
    expectedObjective quadUnitCost (Measure.dirac ()) x = ‖x‖ ^ 2 / 2 := by
  simp [expectedObjective_def, quadUnitCost]

private lemma gradient_quadUnitCost (x : E1) :
    gradient (fun y : E1 ↦ quadUnitCost y ()) x = x := by
  have hd := TauCeti.hasGradientAt_mul_norm_sq_add (E := E1) 1 0 x
  have heq : (fun y : E1 ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = fun y ↦ quadUnitCost y () := by
    ext y; simp [quadUnitCost, div_eq_inv_mul, mul_comm]
  rw [heq, one_smul] at hd
  exact hd.gradient

private lemma gradient_expectedObjective_quadUnitCost (x : E1) :
    gradient (expectedObjective quadUnitCost (Measure.dirac ())) x = x := by
  rw [show expectedObjective quadUnitCost (Measure.dirac ()) = fun y : E1 ↦ quadUnitCost y ()
    from funext expectedObjective_quadUnitCost]
  exact gradient_quadUnitCost x

private lemma hasSmoothStochasticCost_quadUnitCost :
    HasSmoothStochasticCost 1 quadUnitCost := by
  refine ⟨zero_le_one, fun _ ↦ (contDiff_norm_sq ℝ).div_const 2, fun x _ ↦ ?_,
    fun _ ↦ measurable_const⟩
  have hfd1 : fderiv ℝ (fun y : E1 ↦ quadUnitCost y ()) = (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ) := by
    ext y v
    have hg := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E1)).hasFDerivAt y
    exact DFunLike.congr_fun hg.fderiv v
  rw [hfd1, (innerSL ℝ : E1 →L[ℝ] E1 →L[ℝ] ℝ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, innerSL_apply_norm]

private lemma hasBoundedCostVariance_quadUnitCost {σ σf : ℝ} (hσ : 0 ≤ σ) (hσf : 0 ≤ σf) :
    HasBoundedCostVariance σ σf quadUnitCost (Measure.dirac ()) := by
  refine ⟨hσ, hσf, fun x ↦ ⟨MemLp.of_discrete, MemLp.of_discrete, ?_, ?_⟩⟩
  · rw [integral_dirac, gradient_quadUnitCost x, gradient_expectedObjective_quadUnitCost x,
      sub_self, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg σ
  · rw [integral_dirac, expectedObjective_quadUnitCost x]
    simp only [quadUnitCost, sub_self]
    exact sq_nonneg σf

private abbrev Ω1 := ℕ → sphere (0 : E1) 1 × Unit × Unit
private abbrev D1Unit : Measure Unit := Measure.dirac ()
private def u1Coord (t : ℕ) (ω : Ω1) : sphere (0 : E1) 1 := (ω t).1
private def ξ1Coord (t : ℕ) (ω : Ω1) : Unit := (ω t).2.1
private def ζ1Coord (t : ℕ) (ω : Ω1) : Unit := (ω t).2.2

end Fin1Helpers

/-! ### 1. Discrepancy 2: Base-point second-order Taylor equality (`2_mainresults.tex:66-74`) -/

section TaylorErratum

private def cosUnitCost (x : E1) (_ : Unit) : ℝ := Real.cos (x 0)

private lemma hasGradientAt_cosUnitCost (x : E1) :
    HasGradientAt (fun y : E1 ↦ cosUnitCost y ()) (-Real.sin (x 0) • e1Unit) x := by
  have hcoord : HasGradientAt (fun y : E1 ↦ y 0) e1Unit x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hinner : (fun y : E1 ↦ y 0) = ⇑(innerSL ℝ e1Unit) := funext coord_zero_E1_eq_inner
    have hdual : toDual ℝ E1 e1Unit = innerSL ℝ e1Unit := by ext v; rfl
    rw [hinner, hdual]
    exact (innerSL ℝ e1Unit).hasFDerivAt
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : E1 ↦ y 0)
    (Real.hasDerivAt_cos (x 0)) hcoord
  simpa only [Function.comp_def, cosUnitCost, neg_smul] using hcomp

private lemma fderiv_fderiv_cosUnitCost (x : E1) :
    fderiv ℝ (fderiv ℝ (fun y : E1 ↦ cosUnitCost y ())) x =
      (-Real.cos (x 0)) • ((innerSL ℝ e1Unit).smulRight (innerSL ℝ e1Unit)) := by
  have hcoord_eq : (fun y : E1 ↦ y 0) = ⇑(innerSL ℝ e1Unit) := funext coord_zero_E1_eq_inner
  have hfd1 : fderiv ℝ (fun y : E1 ↦ cosUnitCost y ()) =
      fun y : E1 ↦ (-Real.sin (y 0)) • innerSL ℝ e1Unit := by
    ext y v
    rw [(hasGradientAt_cosUnitCost y).hasFDerivAt.fderiv]
    change ⟪(-Real.sin (y 0)) • e1Unit, v⟫ = (-Real.sin (y 0)) * ⟪e1Unit, v⟫
    rw [real_inner_smul_left]
  rw [hfd1]
  have hc : HasFDerivAt (fun y : E1 ↦ y 0) (innerSL ℝ e1Unit) x := by
    rw [hcoord_eq]; exact (innerSL ℝ e1Unit).hasFDerivAt
  have hsin : HasFDerivAt (fun y : E1 ↦ -Real.sin (y 0))
      ((-Real.cos (x 0)) • innerSL ℝ e1Unit) x := by
    refine ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x hc).neg.congr_fderiv ?_
    ext v
    simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul]
    ring
  refine ((hsin.smul_const (innerSL ℝ e1Unit)).congr_fderiv ?_).fderiv
  ext v w
  simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Counterexample to exact second-order Taylor equality with base-point Hessian evaluation:
`f(x, ξ) = cos (x 0)` on `EuclideanSpace ℝ (Fin 1)` satisfies `HasSmoothStochasticCost 1 f` and
`HasBoundedCostVariance σ σf f (Measure.dirac ())` for all `σ, σf > 0`, yet at `x = 0`, `δ = 1`,
and `u = e_0 ∈ sphere 0 1`,
`f(x + δ u, ξ) ≠ f(x, ξ) + δ ⟪∇f(x, ξ), u⟫ + (δ^2 / 2) D^2 f(x, ξ)(u, u)`. -/
theorem errata_taylor_base_point_counterexample {σ σf : ℝ} (hσ : 0 < σ) (hσf : 0 < σf) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ)
      (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
      HasSmoothStochasticCost 1 f ∧
      HasBoundedCostVariance σ σf f (Measure.dirac ()) ∧
      f ((0 : EuclideanSpace ℝ (Fin 1)) + (1 : ℝ) • (u : EuclideanSpace ℝ (Fin 1))) () ≠
        f 0 () + (1 : ℝ) * ⟪gradient (fun y ↦ f y ()) 0, (u : EuclideanSpace ℝ (Fin 1))⟫ +
          (1 : ℝ) ^ 2 / 2 *
            fderiv ℝ (fderiv ℝ (fun y ↦ f y ())) 0
              (u : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)) := by
  have hhs : HasSmoothStochasticCost 1 cosUnitCost := by
    have hf_eq : (fun x : E1 ↦ cosUnitCost x ()) =
        fun x : E1 ↦ Real.cos (innerSL ℝ e1Unit x) := by
      ext x; simp [cosUnitCost, ← coord_zero_E1_eq_inner]
    refine ⟨zero_le_one, fun _ ↦ ?_, fun x _ ↦ ?_, fun _ ↦ measurable_const⟩
    · rw [hf_eq]
      exact Real.contDiff_cos.comp (innerSL ℝ e1Unit).contDiff
    · rw [fderiv_fderiv_cosUnitCost x]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, innerSL_apply_norm, norm_e1Unit, mul_one,
        innerSL_apply_apply]
      have hcos : |Real.cos (x 0)| ≤ 1 := Real.abs_cos_le_one (x 0)
      have hcs : |⟪e1Unit, v⟫| ≤ ‖v‖ := by
        calc |⟪e1Unit, v⟫| ≤ ‖e1Unit‖ * ‖v‖ := abs_real_inner_le_norm e1Unit v
          _ = ‖v‖ := by rw [norm_e1Unit, one_mul]
      nlinarith [abs_nonneg ⟪e1Unit, v⟫]
  have hhv : HasBoundedCostVariance σ σf cosUnitCost (Measure.dirac ()) := by
    refine ⟨hσ.le, hσf.le, fun x ↦ ⟨MemLp.of_discrete, MemLp.of_discrete, ?_, ?_⟩⟩
    · have hgrad_eq : gradient (expectedObjective cosUnitCost (Measure.dirac ())) x =
          gradient (fun y : E1 ↦ cosUnitCost y ()) x := by
        congr 1
        ext y
        simp [expectedObjective_def]
      rw [integral_dirac, hgrad_eq, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg σ
    · rw [integral_dirac]
      simp only [expectedObjective_def, integral_dirac, sub_self]
      exact sq_nonneg σf
  refine ⟨cosUnitCost, s1Unit, hhs, hhv, ?_⟩
  have hg0 : gradient (fun y : E1 ↦ cosUnitCost y ()) 0 = 0 := by
    have hg := (hasGradientAt_cosUnitCost 0).gradient
    simpa using hg
  rw [hg0, inner_zero_left, mul_zero, add_zero, fderiv_fderiv_cosUnitCost 0]
  have hs1_add : (0 : E1) + (1 : ℝ) • (s1Unit : E1) = e1Unit := by simp [s1Unit]
  have he1_coord : e1Unit 0 = 1 := by simp [e1Unit]
  have h0_coord : (0 : E1) 0 = 0 := rfl
  have he1_self : innerSL ℝ e1Unit (s1Unit : E1) = 1 := by
    change ⟪e1Unit, e1Unit⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_e1Unit, one_pow]
  rw [hs1_add]
  simp only [cosUnitCost, he1_coord, h0_coord, Real.cos_zero, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, he1_self, one_smul, smul_eq_mul]
  intro hcos_eq
  have hcos_gt : (1 / 2 : ℝ) < Real.cos 1 := by
    have hbound := Real.one_sub_sq_div_two_lt_cos (x := 1) one_ne_zero
    linarith
  linarith

/-- Universal disproof of the base-point second-order Taylor equality (`2_mainresults.tex:66-74`)
under Assumptions 1 and 2 (`L = 1`, arbitrary `σ, σf > 0`). -/
theorem errata_taylor_base_point_disproof :
    ¬ ∀ {σ σf : ℝ}, 0 < σ → 0 < σf →
      ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance σ σf f (Measure.dirac ()) →
        ∀ (x : EuclideanSpace ℝ (Fin 1)) (δ : ℝ)
          (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
          f (x + δ • (u : EuclideanSpace ℝ (Fin 1))) () =
            f x () + δ * ⟪gradient (fun y ↦ f y ()) x, (u : EuclideanSpace ℝ (Fin 1))⟫ +
              δ ^ 2 / 2 *
                fderiv ℝ (fderiv ℝ (fun y ↦ f y ())) x
                  (u : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1)) := by
  intro h
  obtain ⟨f, u, hhs, hhv, hne⟩ :=
    errata_taylor_base_point_counterexample zero_lt_one zero_lt_one
  exact hne (h zero_lt_one zero_lt_one f hhs hhv 0 1 u)

end TaylorErratum

/-! ### 2. Discrepancy 3: Telescoping off-by-one (`2_mainresults.tex:135-144`) -/

section TelescopingErratum

/-- Counterexample to telescoping `∑_{t=1}^T (E[F(x_t)] - E[F(x_{t+1})])` into
`E[F(x_1)] - E[F(x_T)]`: for `f(x, ξ) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 1)`, canonical
i.i.d. sampling, `T = 1`, `δ = 1`, `η = 1`, and `x_0 = 10 • e_0`, the sum
`∑_{t=1}^1 (E[F(x_t)] - E[F(x_{t+1})]) = 17 / 2` strictly exceeds `E[F(x_1)] - E[F(x_1)] = 0`. -/
theorem errata_telescoping_off_by_one_counterexample {σ σf : ℝ} (hσ : 0 < σ) (hσf : 0 < σf) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
      HasSmoothStochasticCost 1 f ∧
      HasBoundedCostVariance σ σf f (Measure.dirac ()) ∧
      IsIIDComparisonSample (Measure.dirac ())
        (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
        (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) ∧
      (∫ ω, expectedObjective f (Measure.dirac ())
          (comparisonSGDIterate f 1 1 x₀
            (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) 1 ω)
          ∂comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ())) -
        (∫ ω, expectedObjective f (Measure.dirac ())
          (comparisonSGDIterate f 1 1 x₀
            (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) 1 ω)
          ∂comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ())) <
        ∑ t ∈ Finset.Icc 1 1,
          ((∫ ω, expectedObjective f (Measure.dirac ())
              (comparisonSGDIterate f 1 1 x₀
                (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) t ω)
              ∂comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ())) -
            ∫ ω, expectedObjective f (Measure.dirac ())
              (comparisonSGDIterate f 1 1 x₀
                (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) (t + 1) ω)
              ∂comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ())) := by
  let x0 : E1 := (10 : ℝ) • e1Unit
  let x := comparisonSGDIterate quadUnitCost 1 1 x0 u1Coord ξ1Coord ζ1Coord
  let F := expectedObjective quadUnitCost D1Unit
  refine ⟨quadUnitCost, x0, hasSmoothStochasticCost_quadUnitCost,
    hasBoundedCostVariance_quadUnitCost hσ.le hσf.le, isIIDComparisonSample_canonical E1 D1Unit, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton, sub_self]
  have hstep_dec : ∀ (k : ℝ), 2 ≤ k → ∀ z : sphere (0 : E1) 1 × Unit × Unit,
      comparisonSGDStep quadUnitCost 1 1 (k • e1Unit) z = (k - 1) • e1Unit := by
    intro k hk z
    have hpts : z.1 = s1Unit ∨ z.1 = -s1Unit := by
      have hd := TauCeti.eq_or_eq_neg_of_norm_eq_of_finrank_eq_one finrank_E1
        ((norm_eq_of_mem_sphere z.1).trans (norm_eq_of_mem_sphere s1Unit).symm)
      exact hd.imp Subtype.ext Subtype.ext
    rw [comparisonSGDStep_def, comparisonGradEst_def, finrank_E1]
    rcases hpts with hz | hz
    · rw [hz]
      have hdiff : 0 ≤ quadUnitCost (k • e1Unit + (1 : ℝ) • (s1Unit : E1)) () -
          quadUnitCost (k • e1Unit) () := by
        change 0 ≤ ‖k • e1Unit + (1 : ℝ) • e1Unit‖ ^ 2 / 2 - ‖k • e1Unit‖ ^ 2 / 2
        rw [← add_smul, norm_smul, norm_smul, norm_e1Unit, mul_one, mul_one, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
        nlinarith
      rw [Real.signOne_of_nonneg hdiff]
      ext i; fin_cases i; simp [s1Unit, e1Unit]
    · rw [hz]
      have hdiff : quadUnitCost (k • e1Unit + (1 : ℝ) • ((-s1Unit : sphere (0 : E1) 1) : E1)) () -
          quadUnitCost (k • e1Unit) () < 0 := by
        change ‖k • e1Unit + (1 : ℝ) • (-e1Unit)‖ ^ 2 / 2 - ‖k • e1Unit‖ ^ 2 / 2 < 0
        rw [smul_neg, one_smul, show k • e1Unit + -e1Unit = (k - 1) • e1Unit by
          ext i; fin_cases i; simp [e1Unit]; ring,
          norm_smul, norm_smul, norm_e1Unit, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        nlinarith
      rw [Real.signOne_of_neg hdiff]
      ext i; fin_cases i; simp [s1Unit, e1Unit]
  let P := comparisonSGDCanonicalMeasure E1 D1Unit
  have hx1 : ∀ ω, x 1 ω = (9 : ℝ) • e1Unit := fun ω ↦ by
    have h := hstep_dec 10 (by norm_num) (u1Coord 0 ω, ξ1Coord 0 ω, ζ1Coord 0 ω)
    norm_num at h
    exact h
  have hx2 : ∀ ω, x 2 ω = (8 : ℝ) • e1Unit := fun ω ↦ by
    change comparisonSGDStep quadUnitCost 1 1 (x 1 ω) (u1Coord 1 ω, ξ1Coord 1 ω, ζ1Coord 1 ω) =
      (8 : ℝ) • e1Unit
    rw [hx1 ω]
    have h := hstep_dec 9 (by norm_num) (u1Coord 1 ω, ξ1Coord 1 ω, ζ1Coord 1 ω)
    norm_num at h
    exact h
  have hF1 : ∫ ω, F (x 1 ω) ∂P = 81 / 2 := by
    have hconst : (fun ω ↦ F (x 1 ω)) = fun _ ↦ (81 / 2 : ℝ) := by
      ext ω
      dsimp only [F, D1Unit]
      rw [hx1 ω, expectedObjective_quadUnitCost, norm_smul, norm_e1Unit, mul_one, Real.norm_eq_abs]
      norm_num
    rw [hconst, integral_const]
    simp only [probReal_univ, one_smul]
  have hF2 : ∫ ω, F (x 2 ω) ∂P = 32 := by
    have hconst : (fun ω ↦ F (x 2 ω)) = fun _ ↦ (32 : ℝ) := by
      ext ω
      dsimp only [F, D1Unit]
      rw [hx2 ω, expectedObjective_quadUnitCost, norm_smul, norm_e1Unit, mul_one, Real.norm_eq_abs]
      norm_num
    rw [hconst, integral_const]
    simp only [probReal_univ, one_smul]
  change 0 < (∫ ω, F (x 1 ω) ∂P) - ∫ ω, F (x 2 ω) ∂P
  rw [hF1, hF2]
  norm_num

/-- Universal disproof of telescoping `∑_{t=1}^T (E[F(x_t)] - E[F(x_{t+1})])` into
`E[F(x_1)] - E[F(x_T)]` (`2_mainresults.tex:135-144`) under Assumptions 1 and 2. -/
theorem errata_telescoping_off_by_one_disproof :
    ¬ ∀ {σ σf : ℝ}, 0 < σ → 0 < σf →
      ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance σ σf f (Measure.dirac ()) →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (u : ℕ → Ω → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (ξ ζ : ℕ → Ω → Unit),
          IsIIDComparisonSample (Measure.dirac ()) P u ξ ζ →
          ∀ (δ η : ℝ) (T : ℕ), 1 ≤ T → 0 < δ → 0 < η →
          ∀ x₀ : EuclideanSpace ℝ (Fin 1),
            ∑ t ∈ Finset.Icc 1 T,
              ((∫ ω, expectedObjective f (Measure.dirac ())
                  (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) ∂P) -
                ∫ ω, expectedObjective f (Measure.dirac ())
                  (comparisonSGDIterate f δ η x₀ u ξ ζ (t + 1) ω) ∂P) ≤
            (∫ ω, expectedObjective f (Measure.dirac ())
                (comparisonSGDIterate f δ η x₀ u ξ ζ 1 ω) ∂P) -
              ∫ ω, expectedObjective f (Measure.dirac ())
                (comparisonSGDIterate f δ η x₀ u ξ ζ T ω) ∂P := by
  intro h
  obtain ⟨f, x₀, hhs, hhv, hsamp, hlt⟩ :=
    errata_telescoping_off_by_one_counterexample zero_lt_one zero_lt_one
  have hle := h zero_lt_one zero_lt_one f hhs hhv _
    (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
    (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) hsamp
    1 1 1 le_rfl zero_lt_one zero_lt_one x₀
  linarith

end TelescopingErratum

/-! ### 3. Discrepancy 4(a): Unbounded-below objective (`2_mainresults.tex:42-47`) -/

section UnboundedBelowErratum

private def linearUnitCost (x : E1) (_ : Unit) : ℝ := x 0

/-- Counterexample showing necessity of a lower bound on the expected objective:
`f(x, ξ) = x 0` on `EuclideanSpace ℝ (Fin 1)` satisfies `HasSmoothStochasticCost 1 f` and
`HasBoundedCostVariance σ σf f (Measure.dirac ())` for every `σ > 0` and `σf > 0`, yet
`avgExpectedGradNorm = 1` identically for every `T ≥ 1`, `δ : ℝ`, `η : ℝ`, and `x₀`. -/
theorem errata_theorem1_unbounded_below_counterexample {σ σf : ℝ} (hσ : 0 < σ) (hσf : 0 < σf) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
      HasSmoothStochasticCost 1 f ∧
      HasBoundedCostVariance σ σf f (Measure.dirac ()) ∧
      IsIIDComparisonSample (Measure.dirac ())
        (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
        (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) ∧
      ∀ (T : ℕ), 1 ≤ T → ∀ (δ η : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)),
        avgExpectedGradNorm f (Measure.dirac ())
          (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
          (comparisonSGDIterate f δ η x₀
            (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T = 1 := by
  let D : Measure Unit := Measure.dirac ()
  let P := comparisonSGDCanonicalMeasure E1 D
  let u := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).1
  let ξ := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).2.1
  let ζ := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).2.2
  refine ⟨linearUnitCost, ?_⟩
  have hlin_eq : (fun x : E1 ↦ linearUnitCost x ()) = ⇑(innerSL ℝ e1Unit) :=
    funext coord_zero_E1_eq_inner
  have hgrad_lin : ∀ x : E1, gradient (fun y : E1 ↦ linearUnitCost y ()) x = e1Unit := by
    intro x
    have hg : HasGradientAt (fun y : E1 ↦ linearUnitCost y ()) e1Unit x := by
      rw [hasGradientAt_iff_hasFDerivAt, hlin_eq]
      have hdual : toDual ℝ E1 e1Unit = innerSL ℝ e1Unit := by ext v; rfl
      rw [hdual]
      exact (innerSL ℝ e1Unit).hasFDerivAt
    exact hg.gradient
  have hexp_eq : expectedObjective linearUnitCost D = fun y : E1 ↦ linearUnitCost y () := by
    ext y; simp [D, expectedObjective_def]
  have hhs : HasSmoothStochasticCost 1 linearUnitCost := by
    refine ⟨zero_le_one, fun _ ↦ ?_, fun x _ ↦ ?_, fun _ ↦ measurable_const⟩
    · rw [hlin_eq]; exact (innerSL ℝ e1Unit).contDiff
    · have hfd1 : fderiv ℝ (fun y : E1 ↦ linearUnitCost y ()) = fun _ ↦ innerSL ℝ e1Unit := by
        ext y v; rw [hlin_eq, (innerSL ℝ e1Unit).fderiv]
      rw [hfd1, fderiv_const_apply, norm_zero]
      exact zero_le_one
  have hhv : HasBoundedCostVariance σ σf linearUnitCost D := by
    refine ⟨hσ.le, hσf.le, fun x ↦ ⟨MemLp.of_discrete, MemLp.of_discrete, ?_, ?_⟩⟩
    · rw [hexp_eq, integral_dirac, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg σ
    · simp only [D, expectedObjective_def, integral_dirac, sub_self]
      exact sq_nonneg σf
  refine ⟨hhs, hhv, isIIDComparisonSample_canonical E1 D, fun T hT δ η x₀ ↦ ?_⟩
  rw [avgExpectedGradNorm_def, hexp_eq]
  have hnorm_one : ∀ t : ℕ,
      ∫ ω, ‖gradient (fun y : E1 ↦ linearUnitCost y ())
        (comparisonSGDIterate linearUnitCost δ η x₀ u ξ ζ t ω)‖ ∂P = 1 := by
    intro t
    simp_rw [hgrad_lin, norm_e1Unit]
    simp
  rw [Finset.sum_congr rfl fun t _ ↦ hnorm_one t, Finset.sum_const, Nat.card_Icc,
    show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact inv_mul_cancel₀ hT_ne

end UnboundedBelowErratum

/-! ### 4. Discrepancy 4(b): Irreducible constant-`δ` floor (`2_mainresults.tex:42-47, 147-151`) -/

section ConstantDeltaErratum

/-- Smooth $C^1$ quartic potential `ψ(y) = 1 - (max(1 - y^2, 0))^2` on `ℝ`. On `|y| ≤ 1`
(`|x| ≤ δ / 2`), `ψ(y) = 2 y^2 - y^4` satisfies `ψ'(±1) = 0`, `ψ(y) ≤ 1`, and `ψ(y) ≤ 2 |y|`. -/
private def quarticPotential (y : ℝ) : ℝ :=
  1 - (max (1 - y ^ 2) 0) ^ 2

private lemma quarticPotential_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    quarticPotential y = 2 * y ^ 2 - y ^ 4 := by
  have hy2 : 0 ≤ 1 - y ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  rw [quarticPotential, max_eq_left hy2]
  ring

private lemma quarticPotential_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    quarticPotential y = 1 := by
  have hy2 : 1 - y ^ 2 ≤ 0 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  rw [quarticPotential, max_eq_right hy2]
  norm_num

private lemma quarticPotential_nonneg (y : ℝ) : 0 ≤ quarticPotential y := by
  by_cases hy : |y| ≤ 1
  · rw [quarticPotential_of_abs_le_one hy]
    have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hfac : 2 * y ^ 2 - y ^ 4 = y ^ 2 * (2 - y ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg y) (by linarith)
  · rw [quarticPotential_of_one_le_abs (not_le.1 hy).le]
    exact zero_le_one

private lemma quarticPotential_le_one (y : ℝ) : quarticPotential y ≤ 1 := by
  rw [quarticPotential]
  linarith [sq_nonneg (max (1 - y ^ 2) 0)]

private lemma quarticPotential_le_two_abs (y : ℝ) : quarticPotential y ≤ 2 * |y| := by
  by_cases hy : |y| ≤ 1
  · rw [quarticPotential_of_abs_le_one hy]
    have hsq : y ^ 2 = |y| * |y| := by rw [← sq_abs, sq]
    nlinarith [abs_nonneg y, sq_nonneg (y ^ 2)]
  · rw [quarticPotential_of_one_le_abs (not_le.1 hy).le]
    linarith [not_le.1 hy]

private lemma continuous_quarticPotential : Continuous quarticPotential := by
  rw [show quarticPotential = fun y : ℝ ↦ 1 - (max (1 - y ^ 2) 0) ^ 2 from rfl]
  fun_prop

private lemma poly_le_quarticPotential (t : ℝ) :
    2 * t ^ 2 - t ^ 4 ≤ quarticPotential t := by
  by_cases ht : |t| ≤ 1
  · rw [quarticPotential_of_abs_le_one ht]
  · rw [quarticPotential_of_one_le_abs (not_le.1 ht).le]
    linarith [sq_nonneg (1 - t ^ 2)]

private lemma quarticPotential_ge_sub_four_sq_of_one_le_abs {y d : ℝ} (hy : 1 ≤ |y|)
    (hd : |d| ≤ 1 / 2) :
    1 - 4 * d ^ 2 ≤ quarticPotential (y + d) := by
  by_cases h1 : 1 ≤ |y + d|
  · rw [quarticPotential_of_one_le_abs h1]
    linarith [sq_nonneg d]
  · rw [quarticPotential]
    have hy_d_ge : 1 - |d| ≤ |y + d| := by
      have htri := abs_add_le (y + d) (-d)
      rw [add_neg_cancel_right, abs_neg] at htri
      linarith
    have h1md_nn : 0 ≤ 1 - |d| := by linarith [abs_le.1 hd]
    have hsq_ge : (1 - |d|) ^ 2 ≤ (y + d) ^ 2 := by
      rw [← sq_abs (y + d)]
      nlinarith
    have h1my2_nn : 0 ≤ 1 - (y + d) ^ 2 := by
      have hlt : |y + d| < 1 := not_le.1 h1
      rw [← sq_abs (y + d)]
      nlinarith [abs_nonneg (y + d)]
    rw [max_eq_left h1my2_nn]
    have h1my2_le : 1 - (y + d) ^ 2 ≤ 2 * |d| := by
      nlinarith [sq_abs d, sq_nonneg d]
    have hsq_le : (1 - (y + d) ^ 2) ^ 2 ≤ 4 * d ^ 2 := by
      have h4 : (2 * |d|) ^ 2 = 4 * d ^ 2 := by rw [mul_pow, sq_abs]; ring
      nlinarith
    linarith

/-- Symmetric deadzone drift inequality: for `0 ≤ h ≤ 1 / 2` and `|y| < 1`,
`ψ(y) + h^2 - 12 |y| h^2 ≤ (ψ(y - h) + ψ(y + h)) / 2`. -/
private lemma quarticPotential_symm_step_ge {y h : ℝ} (hh : 0 ≤ h) (hh_half : h ≤ 1 / 2)
    (hy : |y| < 1) :
    quarticPotential y + h ^ 2 - 12 * |y| * h ^ 2 ≤
      (1 / 2 : ℝ) * quarticPotential (y - h) + (1 / 2 : ℝ) * quarticPotential (y + h) := by
  have hy_le : |y| ≤ 1 := hy.le
  have hm := poly_le_quarticPotential (y - h)
  have hp := poly_le_quarticPotential (y + h)
  have havg : (1 / 2 : ℝ) * (2 * (y - h) ^ 2 - (y - h) ^ 4) +
        (1 / 2 : ℝ) * (2 * (y + h) ^ 2 - (y + h) ^ 4) =
      (2 * y ^ 2 - y ^ 4) + h ^ 2 * (2 - 6 * y ^ 2 - h ^ 2) := by ring
  rw [quarticPotential_of_abs_le_one hy_le]
  have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith
  have hmid : 1 - 12 * |y| ≤ 2 - 6 * y ^ 2 - h ^ 2 := by
    by_cases hsmall : |y| ≤ 1 / 4
    · have hy2 : y ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
      linarith [abs_nonneg y]
    · have hlarge : 1 / 4 < |y| := not_le.1 hsmall
      by_cases hmed : |y| ≤ 1 / 2
      · have hy2 : y ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
        linarith
      · have hbig : 1 / 2 < |y| := not_le.1 hmed
        have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
        linarith
  have hmul := mul_le_mul_of_nonneg_left hmid (sq_nonneg h)
  nlinarith

private lemma quarticPotential_step_coord_outside_ge {δ η x0 c : ℝ} (hδ : 0 < δ)
    (hh_half : 2 * η / δ ^ 2 ≤ 1 / 2) (hy : 1 ≤ |(2 / δ) * x0|) (hc : |c - x0| = η * (1 / δ)) :
    1 - 4 * (2 * η / δ ^ 2) ^ 2 ≤ quarticPotential ((2 / δ) * c) := by
  let d : ℝ := (2 / δ) * c - (2 / δ) * x0
  have hd_eq : d = (2 / δ) * (c - x0) := (mul_sub (2 / δ) c x0).symm
  have hd_abs : |d| = 2 * η / δ ^ 2 := by
    rw [hd_eq, abs_mul, abs_of_pos (div_pos two_pos hδ), hc, mul_one_div, div_mul_div_comm, sq]
  have hd_sq : (2 * η / δ ^ 2) ^ 2 = d ^ 2 := by
    rw [← hd_abs, sq_abs]
  have hd_le : |d| ≤ 1 / 2 := by rwa [hd_abs]
  have hsum : (2 / δ) * c = (2 / δ) * x0 + d := (add_sub_cancel _ _).symm
  rw [hd_sq, hsum]
  exact quarticPotential_ge_sub_four_sq_of_one_le_abs hy hd_le

private lemma integral_prod_dirac_quarticPotential (δ η : ℝ) (x : E1) :
    ∫ z : sphere (0 : E1) 1 × Unit × Unit,
      quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x z) 0)
      ∂((TauCeti.Probability.uniformSphereMeasure E1).prod
        ((Measure.dirac ()).prod (Measure.dirac ()))) =
    (1 / 2 : ℝ) *
        quarticPotential ((2 / δ) *
          (comparisonSGDStep quadUnitCost δ η x (s1Unit, (), ())) 0) +
      (1 / 2 : ℝ) *
        quarticPotential ((2 / δ) *
          (comparisonSGDStep quadUnitCost δ η x (-s1Unit, (), ())) 0) := by
  set μs := TauCeti.Probability.uniformSphereMeasure E1
  set μu := (Measure.dirac ()).prod (Measure.dirac ())
  have hm_step : Measurable (comparisonSGDStep quadUnitCost δ η x) :=
    (measurable_comparisonSGDStep hasSmoothStochasticCost_quadUnitCost δ η).comp
      (measurable_const.prodMk measurable_id)
  have hm_coord : Measurable (fun v : E1 ↦ v 0) := by
    rw [funext coord_zero_E1_eq_inner]
    exact (innerSL ℝ e1Unit).continuous.measurable
  have hm : Measurable (fun z : sphere (0 : E1) 1 × Unit × Unit ↦
      quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x z) 0)) :=
    continuous_quarticPotential.measurable.comp (measurable_const.mul (hm_coord.comp hm_step))
  have hint_joint : Integrable (fun z : sphere (0 : E1) 1 × Unit × Unit ↦
      quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x z) 0)) (μs.prod μu) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticPotential_nonneg _)]
    exact quarticPotential_le_one _
  rw [integral_prod _ hint_joint]
  have hfub : ∫ u : sphere (0 : E1) 1,
        (∫ p : Unit × Unit,
          quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (u, p)) 0) ∂μu) ∂μs =
      ∫ u : sphere (0 : E1) 1,
        quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (u, (), ())) 0) ∂μs := by
    refine integral_congr_ae (ae_of_all μs fun u ↦ ?_)
    dsimp only
    have hconst : (fun p : Unit × Unit ↦
        quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (u, p)) 0)) =
        fun _ ↦
          quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (u, (), ())) 0) :=
      rfl
    rw [hconst, integral_const]
    simp [μu]
  rw [hfub, integral_uniformSphereMeasure_E1]

private lemma quadUnitCost_step_coord_diff {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (x : E1)
    (u : sphere (0 : E1) 1) :
    |(comparisonSGDStep quadUnitCost δ η x (u, (), ())) 0 - x 0| = η * (1 / δ) := by
  have hn := norm_comparisonSGDStep_sub quadUnitCost δ η x (u, (), ())
  rw [norm_E1_eq_abs, finrank_E1, Nat.cast_one, abs_of_nonneg hη, abs_of_pos hδ] at hn
  exact hn

private lemma quadUnitCost_step_quarticPotential_ge {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hη_le : η ≤ δ ^ 2 / 4) (x : E1) :
    let h := 2 * η / δ ^ 2
    quarticPotential ((2 / δ) * x 0) + h ^ 2 - (24 / δ) * h ^ 2 * ‖x‖ ≤
      ∫ z : sphere (0 : E1) 1 × Unit × Unit,
        quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x z) 0)
        ∂((TauCeti.Probability.uniformSphereMeasure E1).prod
          ((Measure.dirac ()).prod (Measure.dirac ()))) := by
  intro h
  rw [integral_prod_dirac_quarticPotential]
  set y : ℝ := (2 / δ) * x 0
  have hh_nn : 0 ≤ h := by positivity
  have hh_half : h ≤ 1 / 2 := by
    dsimp only [h]
    rw [div_le_iff₀ (sq_pos_of_pos hδ)]
    linarith
  have habs_y : |y| = (2 / δ) * ‖x‖ := by
    dsimp only [y]
    rw [abs_mul, abs_of_pos (div_pos two_pos hδ), norm_E1_eq_abs]
  by_cases hy : |y| < 1
  · have hx_lt : |x 0| < δ / 2 := by
      rw [habs_y, norm_E1_eq_abs] at hy
      have hm := mul_lt_mul_of_pos_left hy hδ
      have hl : δ * (2 / δ * |x 0|) = 2 * |x 0| := by field_simp [hδ.ne']
      rw [hl] at hm
      linarith
    have hx_bd := abs_lt.1 hx_lt
    have hpos_s1 : quadUnitCost (x + δ • (s1Unit : E1)) () - quadUnitCost x () > 0 := by
      change ‖x + δ • e1Unit‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 > 0
      have hcoord : (x + δ • e1Unit) 0 = x 0 + δ := by simp [e1Unit]
      rw [norm_E1_eq_abs, norm_E1_eq_abs, sq_abs, sq_abs, hcoord]
      nlinarith [hx_bd.1, hx_bd.2]
    have hpos_neg : quadUnitCost (x + δ • ((-s1Unit : sphere (0 : E1) 1) : E1)) () -
        quadUnitCost x () > 0 := by
      change ‖x + δ • (-e1Unit)‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 > 0
      have hcoord : (x + δ • (-e1Unit)) 0 = x 0 - δ := by simp [e1Unit]; ring
      rw [norm_E1_eq_abs, norm_E1_eq_abs, sq_abs, sq_abs, hcoord]
      nlinarith [hx_bd.1, hx_bd.2]
    have hstep_plus : (2 / δ) * (comparisonSGDStep quadUnitCost δ η x (s1Unit, (), ())) 0 =
        y - h := by
      rw [comparisonSGDStep_def, comparisonGradEst_def, finrank_E1,
        Real.signOne_of_nonneg hpos_s1.le]
      have hc : (x - η • (((1 : ℕ) : ℝ) / δ) • ((1 : ℝ) • (s1Unit : E1))) 0 = x 0 - η / δ := by
        simp [s1Unit, e1Unit, div_eq_mul_inv]
      rw [hc]
      dsimp only [y, h]
      field_simp [hδ.ne']
    have hstep_minus : (2 / δ) * (comparisonSGDStep quadUnitCost δ η x (-s1Unit, (), ())) 0 =
        y + h := by
      rw [comparisonSGDStep_def, comparisonGradEst_def, finrank_E1,
        Real.signOne_of_nonneg hpos_neg.le]
      have hc :
          (x - η • (((1 : ℕ) : ℝ) / δ) •
            ((1 : ℝ) • ((-s1Unit : sphere (0 : E1) 1) : E1))) 0 = x 0 + η / δ := by
        change (x - η • (((1 : ℕ) : ℝ) / δ) • ((1 : ℝ) • (-e1Unit))) 0 = x 0 + η / δ
        simp [e1Unit, div_eq_mul_inv]
      rw [hc]
      dsimp only [y, h]
      field_simp [hδ.ne']
    rw [hstep_plus, hstep_minus]
    have hdrift := quarticPotential_symm_step_ge hh_nn hh_half hy
    have hrew : 12 * |y| * h ^ 2 = (24 / δ) * h ^ 2 * ‖x‖ := by
      rw [habs_y]; ring
    linarith
  · have hy_ge : 1 ≤ |y| := not_lt.1 hy
    have hqy : quarticPotential y = 1 := quarticPotential_of_one_le_abs hy_ge
    have hnorm_ge : δ / 2 ≤ ‖x‖ := by
      rw [habs_y] at hy_ge
      have hm := mul_le_mul_of_nonneg_left hy_ge hδ.le
      have hr : δ * (2 / δ * ‖x‖) = 2 * ‖x‖ := by field_simp [hδ.ne']
      rw [hr] at hm
      linarith
    have h24 : 12 ≤ (24 / δ) * ‖x‖ := by
      have hm := mul_le_mul_of_nonneg_left hnorm_ge (by positivity : 0 ≤ 24 / δ)
      have hl : (24 / δ) * (δ / 2) = 12 := by field_simp [hδ.ne']; ring
      rwa [hl] at hm
    have h1 : 1 - 4 * h ^ 2 ≤
        quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (s1Unit, (), ())) 0) :=
      quarticPotential_step_coord_outside_ge hδ hh_half hy_ge
        (quadUnitCost_step_coord_diff hδ hη x s1Unit)
    have h2 : 1 - 4 * h ^ 2 ≤
        quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η x (-s1Unit, (), ())) 0) :=
      quarticPotential_step_coord_outside_ge hδ hh_half hy_ge
        (quadUnitCost_step_coord_diff hδ hη x (-s1Unit))
    have hsub : 12 * h ^ 2 ≤ (24 / δ) * h ^ 2 * ‖x‖ := by
      calc 12 * h ^ 2 ≤ ((24 / δ) * ‖x‖) * h ^ 2 := mul_le_mul_of_nonneg_right h24 (sq_nonneg h)
        _ = (24 / δ) * h ^ 2 * ‖x‖ := by ring
    rw [hqy]
    calc 1 + h ^ 2 - (24 / δ) * h ^ 2 * ‖x‖
        ≤ 1 + h ^ 2 - 12 * h ^ 2 := sub_le_sub_left hsub _
      _ ≤ 1 - 4 * h ^ 2 := by nlinarith [sq_nonneg h]
      _ = (1 / 2 : ℝ) * (1 - 4 * h ^ 2) + (1 / 2 : ℝ) * (1 - 4 * h ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) *
            quarticPotential ((2 / δ) *
              (comparisonSGDStep quadUnitCost δ η x (s1Unit, (), ())) 0) +
          (1 / 2 : ℝ) *
            quarticPotential ((2 / δ) *
              (comparisonSGDStep quadUnitCost δ η x (-s1Unit, (), ())) 0) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
          (mul_le_mul_of_nonneg_left h2 (by norm_num))

private lemma quadUnitCost_expected_quarticPotential_step_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hη_le : η ≤ δ ^ 2 / 4) {u : ℕ → Ω → sphere (0 : E1) 1} {ξ ζ : ℕ → Ω → Unit}
    (hsamp : IsIIDComparisonSample (Measure.dirac ()) P u ξ ζ) (x₀ : E1) (t : ℕ) :
    let x := comparisonSGDIterate quadUnitCost δ η x₀ u ξ ζ
    let h := 2 * η / δ ^ 2
    (∫ ω, quarticPotential ((2 / δ) * (x t ω) 0) ∂P) + h ^ 2 -
        (24 / δ) * h ^ 2 * (∫ ω, ‖x t ω‖ ∂P) ≤
      ∫ ω, quarticPotential ((2 / δ) * (x (t + 1) ω) 0) ∂P := by
  intro x h
  have hhs := hasSmoothStochasticCost_quadUnitCost
  have hhv := hasBoundedCostVariance_quadUnitCost zero_le_one zero_le_one
  have hm_coord : Measurable (fun v : E1 ↦ v 0) := by
    rw [funext coord_zero_E1_eq_inner]
    exact (innerSL ℝ e1Unit).continuous.measurable
  let Ψ : E1 × sphere (0 : E1) 1 × Unit × Unit → ℝ :=
    fun p ↦ quarticPotential ((2 / δ) * (comparisonSGDStep quadUnitCost δ η p.1 p.2) 0)
  have hΨ_meas : StronglyMeasurable Ψ :=
    (continuous_quarticPotential.measurable.comp
      (measurable_const.mul
        (hm_coord.comp (measurable_comparisonSGDStep hhs δ η)))).stronglyMeasurable
  have hm_le : comparisonSGDPastSigma u ξ ζ t ≤ (inferInstance : MeasurableSpace Ω) :=
    comparisonSGDPastSigma_le (mΩ := inferInstance)
      hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta t
  have hx_meas : Measurable[comparisonSGDPastSigma u ξ ζ t] (x t) :=
    measurable_pastSigma_comparisonSGDIterate hhs δ η x₀ u ξ ζ t
  have hz_meas : Measurable (comparisonSGDNoise u ξ ζ t) := hsamp.measurable_noise t
  have hindep := indep_noise_comparisonSGDPastSigma hsamp t
  have hint_pot : ∀ k : ℕ, Integrable (fun ω ↦ quarticPotential ((2 / δ) * (x k ω) 0)) P := by
    intro k
    have hxk : Measurable (x k) :=
      (measurable_pastSigma_comparisonSGDIterate hhs δ η x₀ u ξ ζ k).mono
        (comparisonSGDPastSigma_le (mΩ := inferInstance)
          hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta k) le_rfl
    have hmk : Measurable (fun ω ↦ quarticPotential ((2 / δ) * (x k ω) 0)) :=
      continuous_quarticPotential.measurable.comp (measurable_const.mul (hm_coord.comp hxk))
    refine Integrable.of_bound hmk.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticPotential_nonneg _)]
    exact quarticPotential_le_one _
  have hint_next : Integrable (fun ω ↦ Ψ (x t ω, comparisonSGDNoise u ξ ζ t ω)) P :=
    hint_pot (t + 1)
  have hae := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm_le hx_meas hz_meas hindep hΨ_meas hint_next
  rw [(hsamp.hasLaw_noise t).map_eq] at hae
  have hae_ge : (fun ω ↦ quarticPotential ((2 / δ) * (x t ω) 0) + h ^ 2 -
        (24 / δ) * h ^ 2 * ‖x t ω‖) ≤ᵐ[P]
      P[fun ω' ↦ quarticPotential ((2 / δ) * (x (t + 1) ω') 0) |
        comparisonSGDPastSigma u ξ ζ t] :=
    hae.mono fun ω hω ↦
      (quadUnitCost_step_quarticPotential_ge hδ hη hη_le (x t ω)).trans hω.symm.le
  have hint_norm : Integrable (fun ω ↦ ‖x t ω‖) P := by
    have hg := integrable_norm_gradient_comparisonSGDIterate hhs hhv hsamp δ η x₀ t
    simpa only [gradient_expectedObjective_quadUnitCost] using hg
  have hint_lhs1 : Integrable (fun ω ↦ quarticPotential ((2 / δ) * (x t ω) 0) + h ^ 2) P :=
    (hint_pot t).add (integrable_const (h ^ 2))
  have hint_lhs : Integrable (fun ω ↦
      (quarticPotential ((2 / δ) * (x t ω) 0) + h ^ 2) - (24 / δ) * h ^ 2 * ‖x t ω‖) P :=
    hint_lhs1.sub (hint_norm.const_mul ((24 / δ) * h ^ 2))
  have hmono := integral_mono_ae hint_lhs integrable_condExp hae_ge
  rw [integral_condExp hm_le,
    integral_sub hint_lhs1 (hint_norm.const_mul ((24 / δ) * h ^ 2)),
    integral_add (hint_pot t) (integrable_const (h ^ 2)),
    integral_const, integral_const_mul, probReal_univ, one_smul] at hmono
  exact hmono

private lemma sum_range_succ_sub (a : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, (a (t + 1) - a t) = a N - a 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma two_mul_sum_range_cast (N : ℕ) :
    2 * ∑ t ∈ Finset.range (N + 1), (t : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma quadUnitCost_avgExpectedGradNorm_ge {δ : ℝ} (hδ : 0 < δ) {T : ℕ}
    (hT : 1 ≤ T) (hT_large : 16 / δ ^ 4 ≤ (T : ℝ)) :
    min (δ / 48) ((26 * δ ^ 3)⁻¹) ≤
      avgExpectedGradNorm quadUnitCost (Measure.dirac ())
        (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
        (comparisonSGDIterate quadUnitCost δ (Real.sqrt (T : ℝ))⁻¹ 0
          (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T := by
  let D : Measure Unit := Measure.dirac ()
  let P := comparisonSGDCanonicalMeasure E1 D
  let u := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).1
  let ξ := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).2.1
  let ζ := fun t (ω : ℕ → sphere (0 : E1) 1 × Unit × Unit) ↦ (ω t).2.2
  have hsamp : IsIIDComparisonSample D P u ξ ζ := isIIDComparisonSample_canonical E1 D
  set η : ℝ := (Real.sqrt (T : ℝ))⁻¹
  set x := comparisonSGDIterate quadUnitCost δ η 0 u ξ ζ
  set h : ℝ := 2 * η / δ ^ 2
  have hT_r : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have hT_pos : (0 : ℝ) < T := lt_of_lt_of_le zero_lt_one hT_r
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hη_nn : 0 ≤ η := inv_nonneg.2 hsqrtT_pos.le
  have hsqrtT_ge : 4 / δ ^ 2 ≤ Real.sqrt (T : ℝ) := by
    have hsq_eq : (4 / δ ^ 2) ^ 2 = 16 / δ ^ 4 := by ring
    have hle := Real.sqrt_le_sqrt hT_large
    rwa [← hsq_eq, Real.sqrt_sq (by positivity)] at hle
  have hη_le : η ≤ δ ^ 2 / 4 := by
    dsimp only [η]
    rw [inv_le_comm₀ hsqrtT_pos (by positivity)]
    have hinv : (δ ^ 2 / 4)⁻¹ = 4 / δ ^ 2 := by field_simp [hδ.ne']
    rwa [hinv]
  let a : ℕ → ℝ := fun t ↦ ∫ ω, quarticPotential ((2 / δ) * (x t ω) 0) ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ω, ‖x t ω‖ ∂P
  have ha0 : a 0 = 0 := by
    dsimp only [a, x]
    simp [quarticPotential]
  have hm_coord : Measurable (fun v : E1 ↦ v 0) := by
    rw [funext coord_zero_E1_eq_inner]
    exact (innerSL ℝ e1Unit).continuous.measurable
  have hint_a : ∀ k : ℕ, Integrable (fun ω ↦ quarticPotential ((2 / δ) * (x k ω) 0)) P := by
    intro k
    have hxk : Measurable (x k) :=
      (measurable_pastSigma_comparisonSGDIterate hasSmoothStochasticCost_quadUnitCost
        δ η 0 u ξ ζ k).mono
        (comparisonSGDPastSigma_le (mΩ := inferInstance)
          hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta k) le_rfl
    refine Integrable.of_bound
      (continuous_quarticPotential.measurable.comp
        (measurable_const.mul (hm_coord.comp hxk))).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (quarticPotential_nonneg _)]
    exact quarticPotential_le_one _
  have ha_le_one : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by
    calc a k ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono (hint_a k) (integrable_const 1) fun _ ↦ quarticPotential_le_one _
      _ = 1 := by simp
  have ha_le_four_G : ∀ k : ℕ, a k ≤ (4 / δ) * G k := fun k ↦ by
    have hint_G : Integrable (fun ω ↦ ‖x k ω‖) P := by
      have hg := integrable_norm_gradient_comparisonSGDIterate
        hasSmoothStochasticCost_quadUnitCost
        (hasBoundedCostVariance_quadUnitCost zero_le_one zero_le_one) hsamp δ η 0 k
      simpa only [gradient_expectedObjective_quadUnitCost] using hg
    have hpt : ∀ ω, quarticPotential ((2 / δ) * (x k ω) 0) ≤ (4 / δ) * ‖x k ω‖ := fun ω ↦ by
      have h1 := quarticPotential_le_two_abs ((2 / δ) * (x k ω) 0)
      rw [abs_mul, abs_of_pos (div_pos two_pos hδ), ← norm_E1_eq_abs] at h1
      have h24_eq : 2 * (2 / δ * ‖x k ω‖) = (4 / δ) * ‖x k ω‖ := by ring
      rwa [h24_eq] at h1
    calc a k ≤ ∫ ω, (4 / δ) * ‖x k ω‖ ∂P :=
          integral_mono (hint_a k) (hint_G.const_mul (4 / δ)) hpt
      _ = (4 / δ) * G k := integral_const_mul _ _
  have hstep : ∀ k : ℕ, h ^ 2 - (24 / δ) * h ^ 2 * G k ≤ a (k + 1) - a k := fun k ↦ by
    have hge := quadUnitCost_expected_quarticPotential_step_ge hδ hη_nn hη_le hsamp 0 k
    dsimp only [a, G, x, h] at hge ⊢
    linarith
  have hG0 : G 0 = 0 := by dsimp only [G, x]; simp
  have havg_eq : avgExpectedGradNorm quadUnitCost D P x T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t := by
    rw [avgExpectedGradNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact integral_congr_ae (ae_of_all P fun ω ↦ by
      dsimp only [D]
      rw [gradient_expectedObjective_quadUnitCost])
  rw [havg_eq]
  have hh2_eq : h ^ 2 = 4 / ((T : ℝ) * δ ^ 4) := by
    dsimp only [h, η]
    have hsqT : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
    field_simp [hsqrtT_pos.ne', hT_pos.ne', hδ.ne']
    rw [hsqT]
    ring
  have hh2_pos : 0 < h ^ 2 := by rw [hh2_eq]; positivity
  by_cases hregime : (T : ℝ) * h ^ 2 ≥ 2
  · have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (T + 1)) ↦ hstep k
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_succ_sub a (T + 1), ha0, sub_zero] at hsum
    have hrange_split : ∑ k ∈ Finset.range (T + 1), G k = ∑ t ∈ Finset.Icc 1 T, G t := by
      have hsplit : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), hG0, zero_add]
    rw [hrange_split] at hsum
    have haT1 := ha_le_one (T + 1)
    have hTp1 : ((T + 1 : ℕ) : ℝ) * h ^ 2 ≥ (T : ℝ) * h ^ 2 := by
      push_cast; nlinarith [hh2_pos.le]
    have h1 : (1 / 2 : ℝ) * ((T : ℝ) * h ^ 2) ≤
        (24 / δ) * h ^ 2 * ∑ t ∈ Finset.Icc 1 T, G t := by linarith
    have h2 : δ / 48 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t := by
      have hdiv : (1 / 2 : ℝ) * (T : ℝ) ≤ (24 / δ) * ∑ t ∈ Finset.Icc 1 T, G t := by
        nlinarith [hh2_pos]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 48)]
      have hm := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hδ.le (inv_nonneg.2 hT_pos.le))
      have hl : δ * (T : ℝ)⁻¹ * ((1 / 2 : ℝ) * (T : ℝ)) = δ / 2 := by
        field_simp [hT_pos.ne']
      have hr : δ * (T : ℝ)⁻¹ * ((24 / δ) * ∑ t ∈ Finset.Icc 1 T, G t) =
          24 * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t) := by
        field_simp [hδ.ne', hT_pos.ne']
      rw [hl, hr] at hm
      linarith
    exact (min_le_left _ _).trans h2
  · have hTh2_lt : (T : ℝ) * h ^ 2 < 2 := not_le.1 hregime
    have prefix_bound : ∀ t ∈ Finset.Icc 1 T,
        (t : ℝ) * h ^ 2 ≤
          (4 / δ) * G t + (24 / δ) * h ^ 2 * ∑ s ∈ Finset.Icc 1 T, G s := by
      intro t ht
      have ht_le : t ≤ T := (Finset.mem_Icc.1 ht).2
      have hsum_t := Finset.sum_le_sum fun k (_ : k ∈ Finset.range t) ↦ hstep k
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, sum_range_succ_sub a t, ha0, sub_zero] at hsum_t
      have hsub_sum : ∑ k ∈ Finset.range t, G k ≤ ∑ s ∈ Finset.Icc 1 T, G s := by
        have hsplit : Finset.range t ⊆ insert 0 (Finset.Icc 1 T) := by
          intro k hk
          simp only [Finset.mem_range] at hk
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        calc ∑ k ∈ Finset.range t, G k
            ≤ ∑ k ∈ insert 0 (Finset.Icc 1 T), G k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsplit fun k _ _ ↦
                integral_nonneg fun _ ↦ norm_nonneg _
          _ = ∑ s ∈ Finset.Icc 1 T, G s := by
              rw [Finset.sum_insert (by simp), hG0, zero_add]
      have hat := ha_le_four_G t
      have hm := mul_le_mul_of_nonneg_left hsub_sum
        (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 24) hδ.le) hh2_pos.le)
      linarith
    have hsum_all := Finset.sum_le_sum prefix_bound
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum_all
    have hsum_Icc_eq : ∑ t ∈ Finset.Icc 1 T, (t : ℝ) = ∑ t ∈ Finset.range (T + 1), (t : ℝ) := by
      have hsplit : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
    have hquad_t : (T : ℝ) ^ 2 / 2 ≤ ∑ t ∈ Finset.Icc 1 T, (t : ℝ) := by
      rw [hsum_Icc_eq]
      have h2sum := two_mul_sum_range_cast T
      nlinarith [hT_pos]
    have hlhs_ge : ((T : ℝ) ^ 2 / 2) * h ^ 2 ≤ (∑ t ∈ Finset.Icc 1 T, (t : ℝ)) * h ^ 2 :=
      mul_le_mul_of_nonneg_right hquad_t hh2_pos.le
    have hrhs_le : (4 / δ) * (∑ t ∈ Finset.Icc 1 T, G t) +
          (T : ℝ) * ((24 / δ) * h ^ 2 * ∑ s ∈ Finset.Icc 1 T, G s) ≤
        (52 / δ) * ∑ t ∈ Finset.Icc 1 T, G t := by
      have hsumG_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, G t :=
        Finset.sum_nonneg fun t _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      have hTh2_le : (T : ℝ) * h ^ 2 ≤ 2 := hTh2_lt.le
      have hcoef : (T : ℝ) * ((24 / δ) * h ^ 2) ≤ 48 / δ := by
        have heq : (T : ℝ) * ((24 / δ) * h ^ 2) = (24 / δ) * ((T : ℝ) * h ^ 2) := by ring
        rw [heq]
        have hm := mul_le_mul_of_nonneg_left hTh2_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 24) hδ.le)
        linarith [show (24 / δ) * 2 = 48 / δ by ring]
      have hm := mul_le_mul_of_nonneg_right hcoef hsumG_nn
      linarith [show (T : ℝ) * ((24 / δ) * h ^ 2 * ∑ s ∈ Finset.Icc 1 T, G s) =
        ((T : ℝ) * ((24 / δ) * h ^ 2)) * ∑ s ∈ Finset.Icc 1 T, G s by ring,
        show (4 / δ) * (∑ t ∈ Finset.Icc 1 T, G t) +
          (48 / δ) * (∑ t ∈ Finset.Icc 1 T, G t) = (52 / δ) * ∑ t ∈ Finset.Icc 1 T, G t by ring]
    have hcomb : ((T : ℝ) ^ 2 / 2) * h ^ 2 ≤ (52 / δ) * ∑ t ∈ Finset.Icc 1 T, G t :=
      hlhs_ge.trans (hsum_all.trans hrhs_le)
    rw [hh2_eq] at hcomb
    have hlhs_simp : ((T : ℝ) ^ 2 / 2) * (4 / ((T : ℝ) * δ ^ 4)) = 2 * (T : ℝ) / δ ^ 4 := by
      field_simp [hT_pos.ne', hδ.ne']
      ring
    rw [hlhs_simp] at hcomb
    have havg_ge : (26 * δ ^ 3)⁻¹ ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t := by
      have hm := mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (div_nonneg hδ.le (by norm_num : (0 : ℝ) ≤ 52)) (inv_nonneg.2 hT_pos.le))
      have hl : (δ / 52 * (T : ℝ)⁻¹) * (2 * (T : ℝ) / δ ^ 4) = (26 * δ ^ 3)⁻¹ := by
        field_simp [hT_pos.ne', hδ.ne']
        ring
      have hr : (δ / 52 * (T : ℝ)⁻¹) * ((52 / δ) * ∑ t ∈ Finset.Icc 1 T, G t) =
          (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, G t := by
        field_simp [hT_pos.ne', hδ.ne']
      rwa [hl, hr] at hm
    exact (min_le_right _ _).trans havg_ge

/-- Non-vanishing stationarity lower bound under every positive constant smoothing radius `δ > 0`
and step size `η = (Real.sqrt T)⁻¹`: on the nonnegative strongly convex objective
`f(x, ξ) = ‖x‖^2 / 2` on `EuclideanSpace ℝ (Fin 1)` (`F(x) = ‖x‖^2 / 2 ≥ 0`), under canonical
i.i.d. uniform-sphere sampling and initial point `x₀ = 0`, for every `δ > 0` and every
`σ, σf > 0`, `f` satisfies `HasSmoothStochasticCost 1 f` and
`HasBoundedCostVariance σ σf f (Measure.dirac ())`, yet for every horizon `T ≥ 1` with
`16 / δ ^ 4 ≤ (T : ℝ)` one has `min (δ / 48) ((26 * δ ^ 3)⁻¹) ≤ avgExpectedGradNorm` (a strictly
positive constant independent of `T`, `σ`, and `σf`). -/
theorem errata_theorem1_constant_delta_counterexample {δ σ σf : ℝ} (hδ : 0 < δ)
    (hσ : 0 < σ) (hσf : 0 < σf) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
      HasSmoothStochasticCost 1 f ∧
      HasBoundedCostVariance σ σf f (Measure.dirac ()) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) ∧
      IsIIDComparisonSample (Measure.dirac ())
        (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
        (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) ∧
      0 < min (δ / 48) ((26 * δ ^ 3)⁻¹) ∧
      ∀ (T : ℕ), 1 ≤ T → 16 / δ ^ 4 ≤ (T : ℝ) →
        min (δ / 48) ((26 * δ ^ 3)⁻¹) ≤
          avgExpectedGradNorm f (Measure.dirac ())
            (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
            (comparisonSGDIterate f δ (Real.sqrt (T : ℝ))⁻¹ 0
              (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T :=
  ⟨quadUnitCost, hasSmoothStochasticCost_quadUnitCost,
    hasBoundedCostVariance_quadUnitCost hσ.le hσf.le,
    fun x ↦ by rw [expectedObjective_quadUnitCost]; positivity,
    isIIDComparisonSample_canonical E1 D1Unit,
    lt_min (by positivity) (by positivity),
    fun _ hT hT_large ↦ quadUnitCost_avgExpectedGradNorm_ge hδ hT hT_large⟩

/-- Concrete zero-initialization specialization at `δ = 1`: on `f(x, ξ) = ‖x‖^2 / 2` over
`EuclideanSpace ℝ (Fin 1)` (`F ≥ 0, L = 1`), with `x_0 = 0`, `δ = 1`, and `η = T^{-1/2}`,
`avgExpectedGradNorm ≥ 1 / 48` for every `T ≥ 16` and every `σ, σ_f > 0`. -/
theorem errata_theorem1_zero_init_counterexample {σ σf : ℝ} (hσ : 0 < σ) (hσf : 0 < σf) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
      HasSmoothStochasticCost 1 f ∧
      HasBoundedCostVariance σ σf f (Measure.dirac ()) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) ∧
      IsIIDComparisonSample (Measure.dirac ())
        (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
        (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2) ∧
      ∀ (T : ℕ), 16 ≤ T →
        (1 / 48 : ℝ) ≤
          avgExpectedGradNorm f (Measure.dirac ())
            (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
            (comparisonSGDIterate f 1 (Real.sqrt (T : ℝ))⁻¹ 0
              (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T := by
  obtain ⟨f, hs, hv, hlow, hsamp, _, hbound⟩ :=
    errata_theorem1_constant_delta_counterexample (δ := 1) zero_lt_one hσ hσf
  refine ⟨f, hs, hv, hlow, hsamp, fun T hT ↦ ?_⟩
  have h1 : 1 ≤ T := by omega
  have hlarge : 16 / (1 : ℝ) ^ 4 ≤ (T : ℝ) := by
    norm_num
    exact_mod_cast hT
  have hb := hbound T h1 hlarge
  have hmin : (1 / 48 : ℝ) ≤ min ((1 : ℝ) / 48) ((26 * (1 : ℝ) ^ 3)⁻¹) := by norm_num
  exact hmin.trans hb

private lemma pow_log_add_two_div_sqrt_lt (T₀ : ℕ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, max T₀ 16 ≤ T ∧ (Real.log ((T : ℝ) + 2)) ^ k / Real.sqrt (T : ℝ) < ε := by
  let m : ℕ := 2 * k + 2
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 * (m : ℝ)) ^ k / ε)
  let M : ℕ := max (max T₀ 16) (max 2 (B + 1))
  refine ⟨M ^ m, ?_, ?_⟩
  · have hM_ge2 : 2 ≤ M := le_trans (le_max_left 2 (B + 1)) (le_max_right (max T₀ 16) _)
    exact le_trans (le_max_left (max T₀ 16) _) (Nat.le_self_pow (by omega) M)
  · have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (le_max_left 2 (B + 1)) (le_max_right (max T₀ 16) _)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hMm_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ m := one_le_pow₀ hM_ge1
    have hT_cast : ((M ^ m : ℕ) : ℝ) = (M : ℝ) ^ m := by push_cast; rfl
    rw [hT_cast]
    have h2m_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      have hp : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      norm_num at hp
      exact hp
    have hadd_le : (M : ℝ) ^ m + 2 ≤ (2 * (M : ℝ)) ^ m := by
      calc (M : ℝ) ^ m + 2 ≤ 4 * (M : ℝ) ^ m := by linarith
        _ ≤ (2 : ℝ) ^ m * (M : ℝ) ^ m := mul_le_mul_of_nonneg_right h2m_ge4 (by positivity)
        _ = (2 * (M : ℝ)) ^ m := (mul_pow 2 (M : ℝ) m).symm
    have hlog_nn : 0 ≤ Real.log ((M : ℝ) ^ m + 2) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log ((M : ℝ) ^ m + 2) ≤ (2 * (m : ℝ)) * (M : ℝ) := by
      calc Real.log ((M : ℝ) ^ m + 2)
          ≤ Real.log ((2 * (M : ℝ)) ^ m) := Real.log_le_log (by positivity) hadd_le
        _ = (m : ℝ) * Real.log (2 * (M : ℝ)) := Real.log_pow (2 * (M : ℝ)) m
        _ ≤ (m : ℝ) * (2 * (M : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by positivity)
        _ ≤ (2 * (m : ℝ)) * (M : ℝ) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hpow_le : (Real.log ((M : ℝ) ^ m + 2)) ^ k ≤ (2 * (m : ℝ)) ^ k * (M : ℝ) ^ k := by
      calc (Real.log ((M : ℝ) ^ m + 2)) ^ k
          ≤ ((2 * (m : ℝ)) * (M : ℝ)) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
        _ = (2 * (m : ℝ)) ^ k * (M : ℝ) ^ k := mul_pow (2 * (m : ℝ)) (M : ℝ) k
    have hsqrt_eq : Real.sqrt ((M : ℝ) ^ m) = (M : ℝ) ^ (k + 1) := by
      have hm_eq : (M : ℝ) ^ m = ((M : ℝ) ^ (k + 1)) ^ 2 := by
        dsimp only [m]
        rw [← pow_mul]
        congr 1
        omega
      rw [hm_eq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq, pow_succ]
    have hdiv_le :
        (Real.log ((M : ℝ) ^ m + 2)) ^ k / ((M : ℝ) ^ k * (M : ℝ)) ≤
          (2 * (m : ℝ)) ^ k / (M : ℝ) := by
      have hMk_ne : (M : ℝ) ^ k ≠ 0 := by positivity
      calc (Real.log ((M : ℝ) ^ m + 2)) ^ k / ((M : ℝ) ^ k * (M : ℝ))
          ≤ ((2 * (m : ℝ)) ^ k * (M : ℝ) ^ k) / ((M : ℝ) ^ k * (M : ℝ)) :=
            div_le_div_of_nonneg_right hpow_le (by positivity)
        _ = ((2 * (m : ℝ)) ^ k * (M : ℝ) ^ k) / ((M : ℝ) * (M : ℝ) ^ k) := by ring
        _ = (2 * (m : ℝ)) ^ k / (M : ℝ) :=
            mul_div_mul_right ((2 * (m : ℝ)) ^ k) (M : ℝ) hMk_ne
    have hB_lt_M : (B : ℝ) < (M : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self B)
        (le_trans (le_max_right 2 (B + 1)) (le_max_right (max T₀ 16) _))
    have hdiv_lt : (2 * (m : ℝ)) ^ k / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos]
      have hB_mul : (2 * (m : ℝ)) ^ k < (B : ℝ) * ε := (div_lt_iff₀ hε).1 hB
      nlinarith
    exact lt_of_le_of_lt hdiv_le hdiv_lt

private lemma quadUnitCost_not_polylog_noisy_bound {δ C : ℝ} {k T₀ : ℕ} (hδ : 0 < δ)
    (hrate : ∀ {σ σf : ℝ}, 0 < σ → 0 < σf →
      HasBoundedCostVariance σ σf quadUnitCost (Measure.dirac ()) →
      ∀ T : ℕ, T₀ ≤ T →
        avgExpectedGradNorm quadUnitCost (Measure.dirac ())
          (comparisonSGDCanonicalMeasure E1 (Measure.dirac ()))
          (comparisonSGDIterate quadUnitCost δ (Real.sqrt (T : ℝ))⁻¹ 0
            (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
          C * (Real.log ((T : ℝ) + 2)) ^ k * ((Real.sqrt (T : ℝ))⁻¹ + σ + σf)) : False := by
  let c : ℝ := min (δ / 48) ((26 * δ ^ 3)⁻¹)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let N₀ : ℕ := max T₀ (Nat.ceil (16 / δ ^ 4))
  obtain ⟨T, hT, hlog_lt⟩ :=
    pow_log_add_two_div_sqrt_lt N₀ k (by positivity : (0 : ℝ) < c / (2 * C'))
  have hT_ge_N0 : N₀ ≤ T := le_trans (le_max_left N₀ 16) hT
  have hT_ge_T0 : T₀ ≤ T := le_trans (le_max_left T₀ _) hT_ge_N0
  have hT_ge_16 : 16 ≤ T := le_trans (le_max_right N₀ 16) hT
  have hlarge : 16 / δ ^ 4 ≤ (T : ℝ) :=
    (Nat.le_ceil (16 / δ ^ 4)).trans
      (by exact_mod_cast le_trans (le_max_right T₀ (Nat.ceil (16 / δ ^ 4))) hT_ge_N0)
  have hT_r : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_16
  let Lpow : ℝ := (Real.log ((T : ℝ) + 2)) ^ k
  have hLpow_nn : 0 ≤ Lpow := pow_nonneg (Real.log_nonneg (by linarith)) k
  let σ : ℝ := c / (4 * C' * (Lpow + 1))
  have hσ_pos : 0 < σ := by positivity
  have hge := quadUnitCost_avgExpectedGradNorm_ge hδ (by omega) hlarge
  have hle := hrate hσ_pos hσ_pos
    (hasBoundedCostVariance_quadUnitCost hσ_pos.le hσ_pos.le) T hT_ge_T0
  have hterm1 : C' * (Lpow / Real.sqrt (T : ℝ)) < c / 2 := by
    have hm := mul_lt_mul_of_pos_left hlog_lt hC'_pos
    have hr : C' * (c / (2 * C')) = c / 2 := by field_simp [hC'_pos.ne']
    rwa [hr] at hm
  have hterm2 : C' * Lpow * (σ + σ) ≤ c / 2 := by
    have hL_le : C' * Lpow * (σ + σ) ≤ C' * (Lpow + 1) * (σ + σ) := by nlinarith
    have hval : C' * (Lpow + 1) * (σ + σ) = c / 2 := by
      dsimp only [σ]
      field_simp [hC'_pos.ne', (show (0 : ℝ) < Lpow + 1 by linarith).ne']
      ring
    linarith
  have hC_le : C * Lpow * ((Real.sqrt (T : ℝ))⁻¹ + σ + σ) ≤
      C' * Lpow * ((Real.sqrt (T : ℝ))⁻¹ + σ + σ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) hLpow_nn) (by positivity)
  have hsplit : C' * Lpow * ((Real.sqrt (T : ℝ))⁻¹ + σ + σ) =
      C' * (Lpow / Real.sqrt (T : ℝ)) + C' * Lpow * (σ + σ) := by
    rw [div_eq_mul_inv]
    ring
  dsimp only [c, Lpow] at hge hterm1 hterm2 hC_le hsplit
  linarith

private lemma quadUnitCost_not_polylog_noiseless_bound {δ C : ℝ} {k T₀ : ℕ} (hδ : 0 < δ)
    (hrate : ∀ T : ℕ, T₀ ≤ T →
      avgExpectedGradNorm quadUnitCost (Measure.dirac ())
        (comparisonSGDCanonicalMeasure E1 (Measure.dirac ()))
        (comparisonSGDIterate quadUnitCost δ (Real.sqrt (T : ℝ))⁻¹ 0
          (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
        C * (Real.log ((T : ℝ) + 2)) ^ k * (Real.sqrt (T : ℝ))⁻¹) : False := by
  let c : ℝ := min (δ / 48) ((26 * δ ^ 3)⁻¹)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let N₀ : ℕ := max T₀ (Nat.ceil (16 / δ ^ 4))
  obtain ⟨T, hT, hlog_lt⟩ :=
    pow_log_add_two_div_sqrt_lt N₀ k (by positivity : (0 : ℝ) < c / C')
  have hT_ge_N0 : N₀ ≤ T := le_trans (le_max_left N₀ 16) hT
  have hT_ge_T0 : T₀ ≤ T := le_trans (le_max_left T₀ _) hT_ge_N0
  have hT_ge_16 : 16 ≤ T := le_trans (le_max_right N₀ 16) hT
  have hlarge : 16 / δ ^ 4 ≤ (T : ℝ) :=
    (Nat.le_ceil (16 / δ ^ 4)).trans
      (by exact_mod_cast le_trans (le_max_right T₀ (Nat.ceil (16 / δ ^ 4))) hT_ge_N0)
  have hT_r : (16 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge_16
  let Lpow : ℝ := (Real.log ((T : ℝ) + 2)) ^ k
  have hLpow_nn : 0 ≤ Lpow := pow_nonneg (Real.log_nonneg (by linarith)) k
  have hge := quadUnitCost_avgExpectedGradNorm_ge hδ (by omega) hlarge
  have hle := hrate T hT_ge_T0
  have hC_le : C * Lpow * (Real.sqrt (T : ℝ))⁻¹ ≤ C' * (Lpow / Real.sqrt (T : ℝ)) := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) hLpow_nn) (by positivity)
  have hlt : C' * (Lpow / Real.sqrt (T : ℝ)) < c := by
    have hm := mul_lt_mul_of_pos_left hlog_lt hC'_pos
    have hr : C' * (c / C') = c := by field_simp [hC'_pos.ne']
    rwa [hr] at hm
  dsimp only [c, Lpow] at hge hC_le hlt
  linarith

/-- Universal disproof of Theorem 1 (`2_mainresults.tex:42-47`, `arXiv:2512.18511v1`) under
Assumptions 1 and 2 (even on nonnegative objectives `F ≥ 0` initialized at `x₀ = 0`, and
allowing arbitrary hidden constant `C` and polylogarithmic factor `(log (T + 2))^k`). -/
theorem errata_theorem1_disproof :
    ¬ ∃ (C : ℝ) (k : ℕ) (T₀ : ℕ), ∀ {σ σf : ℝ}, 0 < σ → 0 < σf →
      ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance σ σf f (Measure.dirac ()) →
        (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) →
        ∀ T : ℕ, T₀ ≤ T →
          avgExpectedGradNorm f (Measure.dirac ())
            (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
            (comparisonSGDIterate f 1 (Real.sqrt (T : ℝ))⁻¹ 0
              (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
            C * (Real.log ((T : ℝ) + 2)) ^ k * ((Real.sqrt (T : ℝ))⁻¹ + σ + σf) := by
  rintro ⟨C, k, T₀, h⟩
  have hlow : ∀ x : E1, 0 ≤ expectedObjective quadUnitCost D1Unit x := fun x ↦ by
    rw [expectedObjective_quadUnitCost]; positivity
  exact quadUnitCost_not_polylog_noisy_bound (δ := 1) zero_lt_one fun {σ σf} hσ hσf hhv T hT ↦
    h hσ hσf quadUnitCost hasSmoothStochasticCost_quadUnitCost hhv hlow T hT

/-- Universal disproof of the noiseless constant-`δ` specialization (`2_mainresults.tex:151`,
`σ = σ_f = 0`, `δ = 1`, `η = T^{-1/2}`) under Assumption 1 (even on `F ≥ 0` from `x₀ = 0`). -/
theorem errata_theorem1_noiseless_disproof :
    ¬ ∃ (C : ℝ) (k : ℕ) (T₀ : ℕ),
      ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance 0 0 f (Measure.dirac ()) →
        (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) →
        ∀ T : ℕ, T₀ ≤ T →
          avgExpectedGradNorm f (Measure.dirac ())
            (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
            (comparisonSGDIterate f 1 (Real.sqrt (T : ℝ))⁻¹ 0
              (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
            C * (Real.log ((T : ℝ) + 2)) ^ k * (Real.sqrt (T : ℝ))⁻¹ := by
  rintro ⟨C, k, T₀, h⟩
  have hlow : ∀ x : E1, 0 ≤ expectedObjective quadUnitCost D1Unit x := fun x ↦ by
    rw [expectedObjective_quadUnitCost]; positivity
  exact quadUnitCost_not_polylog_noiseless_bound (δ := 1) zero_lt_one fun T hT ↦
    h quadUnitCost hasSmoothStochasticCost_quadUnitCost
      (hasBoundedCostVariance_quadUnitCost le_rfl le_rfl) hlow T hT

/-- Arbitrary-constant-`δ` universal disproof of Theorem 1 (`2_mainresults.tex:42-47, 147-149`):
even when the constant smoothing radius `δ > 0` and the hidden polylogarithmic constants `C`, `k`,
`T₀` may be chosen arbitrarily depending on `f`, no bound of the form
`C * (Real.log ((T : ℝ) + 2)) ^ k * ((Real.sqrt (T : ℝ))⁻¹ + σ + σf)` can hold uniformly over
`σ, σf > 0` and `T ≥ T₀`, even for nonnegative `1`-smooth objectives `F ≥ 0` initialized at
`x₀ = 0`. -/
theorem errata_theorem1_constant_delta_disproof :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) →
        ∃ (δ : ℝ), 0 < δ ∧
          ∃ (C : ℝ) (k : ℕ) (T₀ : ℕ), ∀ {σ σf : ℝ}, 0 < σ → 0 < σf →
            HasBoundedCostVariance σ σf f (Measure.dirac ()) →
            ∀ T : ℕ, T₀ ≤ T →
              avgExpectedGradNorm f (Measure.dirac ())
                (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
                (comparisonSGDIterate f δ (Real.sqrt (T : ℝ))⁻¹ 0
                  (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
                C * (Real.log ((T : ℝ) + 2)) ^ k * ((Real.sqrt (T : ℝ))⁻¹ + σ + σf) := by
  intro h
  have hlow : ∀ x : E1, 0 ≤ expectedObjective quadUnitCost D1Unit x := fun x ↦ by
    rw [expectedObjective_quadUnitCost]; positivity
  obtain ⟨δ, hδ, C, k, T₀, hrate⟩ :=
    h quadUnitCost hasSmoothStochasticCost_quadUnitCost hlow
  exact quadUnitCost_not_polylog_noisy_bound hδ hrate

/-- Arbitrary-constant-`δ` universal disproof of the noiseless specialization
(`2_mainresults.tex:151`, `σ = σ_f = 0`, `η = T^{-1/2}`): even when both the constant smoothing
radius `δ > 0` and the hidden polylogarithmic constants `C`, `k`, `T₀` may depend on `f`, no bound
`avgExpectedGradNorm ≤ C * (Real.log ((T : ℝ) + 2)) ^ k * (Real.sqrt (T : ℝ))⁻¹` holds
asymptotically for `T ≥ T₀`, even on nonnegative `1`-smooth objectives `F ≥ 0` initialized at
`x₀ = 0`. -/
theorem errata_theorem1_noiseless_constant_delta_disproof :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 1) → Unit → ℝ),
        HasSmoothStochasticCost 1 f →
        HasBoundedCostVariance 0 0 f (Measure.dirac ()) →
        (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ expectedObjective f (Measure.dirac ()) x) →
        ∃ (δ : ℝ), 0 < δ ∧
          ∃ (C : ℝ) (k : ℕ) (T₀ : ℕ), ∀ T : ℕ, T₀ ≤ T →
            avgExpectedGradNorm f (Measure.dirac ())
              (comparisonSGDCanonicalMeasure (EuclideanSpace ℝ (Fin 1)) (Measure.dirac ()))
              (comparisonSGDIterate f δ (Real.sqrt (T : ℝ))⁻¹ 0
                (fun t ω ↦ (ω t).1) (fun t ω ↦ (ω t).2.1) (fun t ω ↦ (ω t).2.2)) T ≤
              C * (Real.log ((T : ℝ) + 2)) ^ k * (Real.sqrt (T : ℝ))⁻¹ := by
  intro h
  have hlow : ∀ x : E1, 0 ≤ expectedObjective quadUnitCost D1Unit x := fun x ↦ by
    rw [expectedObjective_quadUnitCost]; positivity
  obtain ⟨δ, hδ, C, k, T₀, hrate⟩ :=
    h quadUnitCost hasSmoothStochasticCost_quadUnitCost
      (hasBoundedCostVariance_quadUnitCost le_rfl le_rfl) hlow
  exact quadUnitCost_not_polylog_noiseless_bound hδ hrate

end ConstantDeltaErratum

end Papers.arxiv_2512_18511

end
