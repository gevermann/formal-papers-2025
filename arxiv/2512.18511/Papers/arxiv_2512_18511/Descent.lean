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

public import Papers.arxiv_2512_18511.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Probability.Independence.CondExp

/-!
# One-Step and Conditional Descent Bounds for Comparison SGD (`arXiv:2512.18511`)

Formalizes the descent inequality and stochastic expectation decomposition in the proof of
Theorem 1 (`2_mainresults.tex:48-132`) of Siyi Wang, Zifan Wang, and Karl Henrik Johanssson,
*Preference-based optimization from noisy pairwise comparisons* (`arXiv:2512.18511`, CC0 1.0):

1. **Deterministic smoothness inequality (`\eqref{eq:smooth inequality}`)**:
   `Papers.arxiv_2512_18511.comparisonSGD_smooth_ineq`.
2. **Noise-triple expected gradient alignment and second moment (`\eqref{eq:int_df_g_1}` to
   `\eqref{eq:g^2}`)**:
   `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_inner_ge` and
   `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_norm_sq`.
3. **One-step and iterated-expectation descent bounds (`\eqref{eq:exp f}`, `\eqref{eq:Exp f 2}`,
   `\eqref{eq:Exp f 3}`)**:
   `Papers.arxiv_2512_18511.comparisonSGD_one_step_expectation_le`,
   `Papers.arxiv_2512_18511.integrable_expectedObjective_comparisonSGDIterate`,
   `Papers.arxiv_2512_18511.integrable_norm_gradient_comparisonSGDIterate`,
   `Papers.arxiv_2512_18511.comparisonSGD_condExp_step_ae_le`, and
   `Papers.arxiv_2512_18511.comparisonSGD_expected_cost_step_le`.

## Main declarations

* `Papers.arxiv_2512_18511.comparisonSGD_smooth_ineq`.
* `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_inner_ge`,
  `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_norm_sq`.
* `Papers.arxiv_2512_18511.comparisonSGD_one_step_expectation_le`.
* `Papers.arxiv_2512_18511.integrable_expectedObjective_comparisonSGDIterate`,
  `Papers.arxiv_2512_18511.integrable_norm_gradient_comparisonSGDIterate`,
  `Papers.arxiv_2512_18511.comparisonSGD_condExp_step_ae_le`,
  `Papers.arxiv_2512_18511.comparisonSGD_expected_cost_step_le`.

## Source correspondence

From `2_mainresults.tex` (compiled LaTeX strictly before
`\end{document}`):

* `\eqref{eq:smooth inequality}` (`2_mainresults.tex:50-53`):
  `Papers.arxiv_2512_18511.comparisonSGD_smooth_ineq`.
* `\eqref{eq:int_df_g_1}`–`\eqref{eq:func derv cov bound}` & `\eqref{eq:E[B]}`
  (`2_mainresults.tex:63-117`):
  `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_inner_ge`.
* `\eqref{eq:g^2}` (`2_mainresults.tex:120-122`):
  `Papers.arxiv_2512_18511.comparisonGradEst_prod_integral_norm_sq`.
* `\eqref{eq:exp f}` & `\eqref{eq:Exp f 2}` (`2_mainresults.tex:56-59, 124-127`):
  `Papers.arxiv_2512_18511.comparisonSGD_one_step_expectation_le`,
  `Papers.arxiv_2512_18511.comparisonSGD_condExp_step_ae_le`.
* `\eqref{eq:Exp f 3}` (`2_mainresults.tex:129-132`):
  `Papers.arxiv_2512_18511.comparisonSGD_expected_cost_step_le`.

## Formalization notes

See `Papers/arxiv_2512_18511/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2512_18511/Errata.lean`: the Taylor expansion at `2_mainresults.tex:66-74` writes the
Hessian evaluated at the base point `x_t` rather than an intermediate point on `[x_t, x_t + δ u_t]`,
whereas the quadratic remainder bound `≤ L δ ^ 2 / 2` still holds globally under
`HasSmoothStochasticCost` via `Optimization.integral_inner_comparisonGradEst_ge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18511

open Filter MeasureTheory Metric Module PaperLib.Optimization ProbabilityTheory Set
open scoped Gradient RealInnerProductSpace

section SmoothInequality

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ξ]

/-- Smoothness descent inequality for the expected cost objective:
`F (x - η • g) ≤ F x - η * ⟪∇F x, g⟫ + (L * η^2 / 2) * ‖g‖^2`. -/
theorem comparisonSGD_smooth_ineq {L σ σf : ℝ} {f : E → Ξ → ℝ} {D : Measure Ξ}
    [IsProbabilityMeasure D] (hs : HasSmoothStochasticCost L f)
    (hv : HasBoundedCostVariance σ σf f D) (x g : E) (η : ℝ) :
    expectedObjective f D (x - η • g) ≤
      expectedObjective f D x - η * ⟪gradient (expectedObjective f D) x, g⟫ +
        L * η ^ 2 / 2 * ‖g‖ ^ 2 := by
  have hsm := hs.hasLipschitzGrad_expectedObjective hv
  have hle := hsm.apply_le_add_inner_add_div_norm_sq x (x - η • g)
  have hdiff : x - η • g - x = (-η) • g := by rw [sub_sub_cancel_left, neg_smul]
  rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
  linarith

end SmoothInequality

section SmoothAndMomentDescent

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

private lemma measurable_comparisonGradEst_noise {L : ℝ} {f : E → Ξ → ℝ}
    (hs : HasSmoothStochasticCost L f) (δ : ℝ) (x : E) :
    Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E) := by
  have hf_unc : Measurable (Function.uncurry f) := hs.measurable_uncurry
  have hu : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦ (z.1 : E) :=
    measurable_subtype_coe.comp measurable_fst
  have h1 : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      f (x + δ • (z.1 : E)) z.2.1 :=
    hf_unc.comp
      ((measurable_const.add (measurable_const.smul hu)).prodMk
        (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦ f x z.2.2 :=
    hf_unc.comp (measurable_const.prodMk (measurable_snd.comp measurable_snd))
  have hsign : Measurable Real.signOne := by
    rw [show Real.signOne = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1 from funext Real.signOne_def]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hsgn : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      Real.signOne (f (x + δ • (z.1 : E)) z.2.1 - f x z.2.2) :=
    hsign.comp (h1.sub h2)
  have heq : (fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
        comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)) =
      fun z ↦ ((finrank ℝ E : ℝ) / δ) •
        (Real.signOne (f (x + δ • (z.1 : E)) z.2.1 - f x z.2.2) • (z.1 : E)) :=
    funext fun z ↦ comparisonGradEst_def δ _ _ _ _
  rw [heq]
  exact (hsgn.smul hu).const_smul _

private lemma integrable_inner_comparisonGradEst_noise {L : ℝ} {f : E → Ξ → ℝ}
    {D : Measure Ξ} [IsProbabilityMeasure D] (hs : HasSmoothStochasticCost L f) (δ : ℝ)
    (x gF : E) :
    Integrable
      (fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
        ⟪gF, comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫)
      ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) := by
  have hm : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      ⟪gF, comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫ :=
    (continuous_const.inner continuous_id).measurable.comp
      (measurable_comparisonGradEst_noise hs δ x)
  refine Integrable.of_bound hm.aestronglyMeasurable (‖gF‖ * ((finrank ℝ E : ℝ) / |δ|))
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪gF, comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫|
      ≤ ‖gF‖ * ‖comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖gF‖ * ((finrank ℝ E : ℝ) / |δ|) := by
        rw [norm_comparisonGradEst_of_mem_sphere δ _ _ x z.1.property]

private lemma integrable_expectedObjective_comparisonSGDStep {L σ σf : ℝ}
    {f : E → Ξ → ℝ} {D : Measure Ξ} [IsProbabilityMeasure D]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    (δ η : ℝ) (x : E) :
    Integrable (fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
        expectedObjective f D (comparisonSGDStep f δ η x z))
      ((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) := by
  have hcont : Continuous (expectedObjective f D) :=
    (hs.hasLipschitzGrad_expectedObjective hv).continuous
  have hmeas_step : Measurable (comparisonSGDStep f δ η x) :=
    (measurable_comparisonSGDStep hs δ η).comp (measurable_const.prodMk measurable_id)
  have hmeas : Measurable fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      expectedObjective f D (comparisonSGDStep f δ η x z) :=
    hcont.measurable.comp hmeas_step
  let R : ℝ := |η| * ((finrank ℝ E : ℝ) / |δ|)
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun z ↦ ?_)
  refine hC (comparisonSGDStep f δ η x z) ?_
  rw [mem_closedBall_iff_norm]
  exact (norm_comparisonSGDStep_sub f δ η x z).le

/-- Expected inner product lower bound over `(u, ξ, ζ) ~ uniformSphereMeasure E × (D × D)`:
`(d / δ^2) * (κ_d δ ‖∇F x‖ - L δ^2 - δ σ - 4 σ_f) ≤ ∫ z, ⟪∇F x, g(x, z)⟫`. -/
theorem comparisonGradEst_prod_integral_inner_ge [Nontrivial E] {L σ σf δ : ℝ} (hδ : 0 < δ)
    {f : E → Ξ → ℝ} {D : Measure Ξ} [IsProbabilityMeasure D]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D) (x : E) :
    ((finrank ℝ E : ℝ) / δ ^ 2) *
        (sphericalAbsMomentConst (finrank ℝ E) * δ * ‖gradient (expectedObjective f D) x‖ -
          L * δ ^ 2 - δ * σ - 4 * σf) ≤
      ∫ z : sphere (0 : E) 1 × Ξ × Ξ,
        ⟪gradient (expectedObjective f D) x,
          comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫
        ∂((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) := by
  set F := expectedObjective f D
  set gF := gradient F x
  set d := finrank ℝ E
  set κ := sphericalAbsMomentConst d
  set μs := TauCeti.Probability.uniformSphereMeasure E
  set μD2 := D.prod D
  have hint_joint : Integrable (fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      ⟪gF, comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫)
      (μs.prod μD2) :=
    integrable_inner_comparisonGradEst_noise hs δ x gF
  have hfub : ∫ z : sphere (0 : E) 1 × Ξ × Ξ,
        ⟪gF, comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)⟫
        ∂(μs.prod μD2) =
      ∫ p : Ξ × Ξ, (∫ u : sphere (0 : E) 1,
        ⟪gF, comparisonGradEst δ (fun y ↦ f y p.1) (fun y ↦ f y p.2) x (u : E)⟫ ∂μs) ∂μD2 :=
    integral_prod_symm _ hint_joint
  rw [hfub]
  have hint_rhs : Integrable (fun p : Ξ × Ξ ↦ ∫ u : sphere (0 : E) 1,
      ⟪gF, comparisonGradEst δ (fun y ↦ f y p.1) (fun y ↦ f y p.2) x (u : E)⟫ ∂μs) μD2 :=
    hint_joint.integral_prod_right
  let lhsFn : Ξ × Ξ → ℝ := fun p ↦
    ((d : ℝ) / δ ^ 2) *
      (-δ * ‖gF - gradient (fun y ↦ f y p.1) x‖ +
        κ * δ * ‖gradient (fun y ↦ f y p.1) x‖ -
        L * δ ^ 2 - 2 * |f x p.1 - f x p.2|)
  have hint_gdiff1 : Integrable (fun ξ : Ξ ↦ ‖gF - gradient (fun y ↦ f y ξ) x‖) D :=
    ((integrable_const gF).sub (hv.integrable_gradient x)).norm
  have hint_gnorm1 : Integrable (fun ξ : Ξ ↦ ‖gradient (fun y ↦ f y ξ) x‖) D :=
    (hv.integrable_gradient x).norm
  have hint_f1 : Integrable (fun p : Ξ × Ξ ↦ f x p.1) μD2 :=
    (hv.integrable_eval x).comp_fst D
  have hint_f2 : Integrable (fun p : Ξ × Ξ ↦ f x p.2) μD2 :=
    (hv.integrable_eval x).comp_snd D
  have hint_fdiff : Integrable (fun p : Ξ × Ξ ↦ |f x p.1 - f x p.2|) μD2 :=
    (hint_f1.sub hint_f2).norm
  have hint_gdiff_prod : Integrable (fun p : Ξ × Ξ ↦ ‖gF - gradient (fun y ↦ f y p.1) x‖) μD2 :=
    hint_gdiff1.comp_fst D
  have hint_gnorm_prod : Integrable (fun p : Ξ × Ξ ↦ ‖gradient (fun y ↦ f y p.1) x‖) μD2 :=
    hint_gnorm1.comp_fst D
  have hint_a : Integrable (fun p : Ξ × Ξ ↦ (-δ) * ‖gF - gradient (fun y ↦ f y p.1) x‖) μD2 :=
    hint_gdiff_prod.const_mul (-δ)
  have hint_b : Integrable (fun p : Ξ × Ξ ↦ (κ * δ) * ‖gradient (fun y ↦ f y p.1) x‖) μD2 :=
    hint_gnorm_prod.const_mul (κ * δ)
  have hint_ab : Integrable (fun p : Ξ × Ξ ↦
      (-δ) * ‖gF - gradient (fun y ↦ f y p.1) x‖ +
        (κ * δ) * ‖gradient (fun y ↦ f y p.1) x‖) μD2 := hint_a.add hint_b
  have hint_abc : Integrable (fun p : Ξ × Ξ ↦
      ((-δ) * ‖gF - gradient (fun y ↦ f y p.1) x‖ +
        (κ * δ) * ‖gradient (fun y ↦ f y p.1) x‖) - L * δ ^ 2) μD2 :=
    hint_ab.sub (integrable_const (L * δ ^ 2))
  have hint_d : Integrable (fun p : Ξ × Ξ ↦ 2 * |f x p.1 - f x p.2|) μD2 :=
    hint_fdiff.const_mul 2
  have hint_lhs : Integrable lhsFn μD2 := by
    have heq : lhsFn = fun p : Ξ × Ξ ↦ ((d : ℝ) / δ ^ 2) *
        ((((-δ) * ‖gF - gradient (fun y ↦ f y p.1) x‖ +
          (κ * δ) * ‖gradient (fun y ↦ f y p.1) x‖) - L * δ ^ 2) -
          2 * |f x p.1 - f x p.2|) := rfl
    rw [heq]
    exact (hint_abc.sub hint_d).const_mul ((d : ℝ) / δ ^ 2)
  have hpt : ∀ p : Ξ × Ξ, lhsFn p ≤ ∫ u : sphere (0 : E) 1,
      ⟪gF, comparisonGradEst δ (fun y ↦ f y p.1) (fun y ↦ f y p.2) x (u : E)⟫ ∂μs := by
    intro p
    have hsm_p : TauCeti.HasLipschitzGrad L (fun y ↦ f y p.1) (gradient (fun y ↦ f y p.1)) :=
      hasLipschitzGrad_of_contDiff_two_norm_fderiv_le hs.nonneg (hs.contDiff p.1)
        (fun z ↦ hs.hessian_norm_le z p.1)
    exact integral_inner_comparisonGradEst_ge hδ hsm_p (fun y ↦ f y p.2) x gF
  have hmono : ∫ p : Ξ × Ξ, lhsFn p ∂μD2 ≤ ∫ p : Ξ × Ξ, ∫ u : sphere (0 : E) 1,
      ⟪gF, comparisonGradEst δ (fun y ↦ f y p.1) (fun y ↦ f y p.2) x (u : E)⟫ ∂μs ∂μD2 :=
    integral_mono hint_lhs hint_rhs hpt
  refine le_trans ?_ hmono
  have hlhs_eval : ∫ p : Ξ × Ξ, lhsFn p ∂μD2 =
      ((d : ℝ) / δ ^ 2) *
        ((-δ) * ∫ p : Ξ × Ξ, ‖gF - gradient (fun y ↦ f y p.1) x‖ ∂μD2 +
          (κ * δ) * ∫ p : Ξ × Ξ, ‖gradient (fun y ↦ f y p.1) x‖ ∂μD2 -
          L * δ ^ 2 - 2 * ∫ p : Ξ × Ξ, |f x p.1 - f x p.2| ∂μD2) := by
    have hfun : lhsFn = fun p : Ξ × Ξ ↦
        ((d : ℝ) / δ ^ 2) *
          ((((-δ) * ‖gF - gradient (fun y ↦ f y p.1) x‖ +
            (κ * δ) * ‖gradient (fun y ↦ f y p.1) x‖) -
            L * δ ^ 2) - 2 * |f x p.1 - f x p.2|) := rfl
    rw [hfun, integral_const_mul, integral_sub hint_abc hint_d,
      integral_sub hint_ab (integrable_const (L * δ ^ 2)), integral_add hint_a hint_b,
      integral_const_mul (-δ), integral_const_mul (κ * δ), integral_const_mul 2, integral_const]
    simp only [μD2, probReal_univ, one_smul]
  rw [hlhs_eval]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg d) (sq_nonneg δ))
  have hfub_gdiff : ∫ p : Ξ × Ξ, ‖gF - gradient (fun y ↦ f y p.1) x‖ ∂μD2 =
      ∫ ξ : Ξ, ‖gF - gradient (fun y ↦ f y ξ) x‖ ∂D := by
    rw [integral_prod _ hint_gdiff_prod]
    simp only [integral_const, probReal_univ, one_smul]
  have hfub_gnorm : ∫ p : Ξ × Ξ, ‖gradient (fun y ↦ f y p.1) x‖ ∂μD2 =
      ∫ ξ : Ξ, ‖gradient (fun y ↦ f y ξ) x‖ ∂D := by
    rw [integral_prod _ hint_gnorm_prod]
    simp only [integral_const, probReal_univ, one_smul]
  have h1 : ∫ ξ : Ξ, ‖gradient (fun y ↦ f y ξ) x - gF‖ ∂D ≤ σ :=
    hv.integral_norm_gradient_sub_le x
  have h1' : ∫ p : Ξ × Ξ, ‖gF - gradient (fun y ↦ f y p.1) x‖ ∂μD2 ≤ σ := by
    rw [hfub_gdiff]
    simpa only [norm_sub_rev] using h1
  have h2 : ‖gF‖ ≤ ∫ p : Ξ × Ξ, ‖gradient (fun y ↦ f y p.1) x‖ ∂μD2 := by
    rw [hfub_gnorm]
    calc ‖gF‖ = ‖∫ ξ : Ξ, gradient (fun y ↦ f y ξ) x ∂D‖ := by
          dsimp only [gF, F]
          rw [hs.gradient_expectedObjective_eq hv x]
      _ ≤ ∫ ξ : Ξ, ‖gradient (fun y ↦ f y ξ) x‖ ∂D := norm_integral_le_integral_norm _
  have hdev : Integrable (fun ξ : Ξ ↦ |f x ξ - F x|) D :=
    ((hv.integrable_eval x).sub (integrable_const _)).norm
  have h3 : ∫ p : Ξ × Ξ, |f x p.1 - f x p.2| ∂μD2 ≤ 2 * σf := by
    have hpt_abs : ∀ p : Ξ × Ξ, |f x p.1 - f x p.2| ≤ |f x p.1 - F x| + |f x p.2 - F x| :=
      fun p ↦ by
        have htri := abs_add_le (f x p.1 - F x) (F x - f x p.2)
        have hrew : (f x p.1 - F x) + (F x - f x p.2) = f x p.1 - f x p.2 := by ring
        rw [hrew, abs_sub_comm (F x) (f x p.2)] at htri
        exact htri
    have hdev_fst : Integrable (fun p : Ξ × Ξ ↦ |f x p.1 - F x|) μD2 := hdev.comp_fst D
    have hdev_snd : Integrable (fun p : Ξ × Ξ ↦ |f x p.2 - F x|) μD2 := hdev.comp_snd D
    calc ∫ p : Ξ × Ξ, |f x p.1 - f x p.2| ∂μD2
        ≤ ∫ p : Ξ × Ξ, (|f x p.1 - F x| + |f x p.2 - F x|) ∂μD2 :=
          integral_mono hint_fdiff (hdev_fst.add hdev_snd) hpt_abs
      _ = (∫ p : Ξ × Ξ, |f x p.1 - F x| ∂μD2) + ∫ p : Ξ × Ξ, |f x p.2 - F x| ∂μD2 :=
          integral_add hdev_fst hdev_snd
      _ = (∫ ξ : Ξ, |f x ξ - F x| ∂D) + ∫ ζ : Ξ, |f x ζ - F x| ∂D := by
          rw [integral_prod _ hdev_fst, integral_prod_symm _ hdev_snd]
          simp only [integral_const, probReal_univ, one_smul]
      _ ≤ σf + σf := add_le_add (hv.integral_abs_sub_expectedObjective_le x)
          (hv.integral_abs_sub_expectedObjective_le x)
      _ = 2 * σf := by ring
  have hκδ_nn : 0 ≤ κ * δ := mul_nonneg (sphericalAbsMomentConst_nonneg d) hδ.le
  have hm1 : -(δ * σ) ≤ (-δ) * ∫ p : Ξ × Ξ, ‖gF - gradient (fun y ↦ f y p.1) x‖ ∂μD2 := by
    nlinarith [hδ.le, h1']
  have hm2 : κ * δ * ‖gF‖ ≤ (κ * δ) * ∫ p : Ξ × Ξ, ‖gradient (fun y ↦ f y p.1) x‖ ∂μD2 :=
    mul_le_mul_of_nonneg_left h2 hκδ_nn
  linarith

/-- Second moment of the comparison gradient estimator under the joint product law:
`∫ z, ‖comparisonGradEst δ (f · ξ) (f · ζ) x u‖^2 ∂μ_z = d^2 / δ^2`. -/
theorem comparisonGradEst_prod_integral_norm_sq [Nontrivial E] {δ : ℝ} (hδ : δ ≠ 0)
    (f : E → Ξ → ℝ) (D : Measure Ξ) [IsProbabilityMeasure D] (x : E) :
    ∫ z : sphere (0 : E) 1 × Ξ × Ξ,
      ‖comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)‖ ^ 2
      ∂((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) =
        (finrank ℝ E : ℝ) ^ 2 / δ ^ 2 := by
  have hconst : (fun z : sphere (0 : E) 1 × Ξ × Ξ ↦
      ‖comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)‖ ^ 2) =
      fun _ ↦ (finrank ℝ E : ℝ) ^ 2 / δ ^ 2 :=
    funext fun z ↦ norm_sq_comparisonGradEst_of_mem_sphere hδ _ _ x z.1.property
  rw [hconst, integral_const]
  simp

/-- One-step expected cost descent bound over a fresh noise triple `(u, ξ, ζ)` at any fixed point
`x : E`. -/
theorem comparisonSGD_one_step_expectation_le [Nontrivial E] {L σ σf δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) {f : E → Ξ → ℝ} {D : Measure Ξ} [IsProbabilityMeasure D]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D) (x : E) :
    ∫ z : sphere (0 : E) 1 × Ξ × Ξ,
      expectedObjective f D (comparisonSGDStep f δ η x z)
      ∂((TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)) ≤
        expectedObjective f D x -
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) / δ) *
            ‖gradient (expectedObjective f D) x‖ +
          η * (finrank ℝ E : ℝ) * L +
          η * (finrank ℝ E : ℝ) * σ / δ +
          4 * η * (finrank ℝ E : ℝ) * σf / δ ^ 2 +
          L * η ^ 2 * (finrank ℝ E : ℝ) ^ 2 / (2 * δ ^ 2) := by
  set F := expectedObjective f D
  set gF := gradient F x
  set d := finrank ℝ E
  set κ := sphericalAbsMomentConst d
  set μz := (TauCeti.Probability.uniformSphereMeasure E).prod (D.prod D)
  let g : sphere (0 : E) 1 × Ξ × Ξ → E := fun z ↦
    comparisonGradEst δ (fun y ↦ f y z.2.1) (fun y ↦ f y z.2.2) x (z.1 : E)
  have hint_step : Integrable (fun z ↦ F (comparisonSGDStep f δ η x z)) μz :=
    integrable_expectedObjective_comparisonSGDStep hs hv δ η x
  have hint_in : Integrable (fun z ↦ ⟪gF, g z⟫) μz :=
    integrable_inner_comparisonGradEst_noise hs δ x gF
  have hsq_pt : ∀ z : sphere (0 : E) 1 × Ξ × Ξ, ‖g z‖ ^ 2 = (d : ℝ) ^ 2 / δ ^ 2 :=
    fun z ↦ norm_sq_comparisonGradEst_of_mem_sphere hδ.ne' _ _ x z.1.property
  have hint_sq : Integrable (fun z ↦ ‖g z‖ ^ 2) μz := by
    simp_rw [hsq_pt]; exact integrable_const _
  have hint_diff : Integrable (fun z ↦ F x - η * ⟪gF, g z⟫) μz :=
    (integrable_const (F x)).sub (hint_in.const_mul η)
  have hint_rhs : Integrable (fun z ↦ F x - η * ⟪gF, g z⟫ + L * η ^ 2 / 2 * ‖g z‖ ^ 2) μz :=
    hint_diff.add (hint_sq.const_mul (L * η ^ 2 / 2))
  have hpt : ∀ z : sphere (0 : E) 1 × Ξ × Ξ,
      F (comparisonSGDStep f δ η x z) ≤ F x - η * ⟪gF, g z⟫ + L * η ^ 2 / 2 * ‖g z‖ ^ 2 :=
    fun z ↦ comparisonSGD_smooth_ineq hs hv x (g z) η
  have hmono : ∫ z, F (comparisonSGDStep f δ η x z) ∂μz ≤
      ∫ z, (F x - η * ⟪gF, g z⟫ + L * η ^ 2 / 2 * ‖g z‖ ^ 2) ∂μz :=
    integral_mono hint_step hint_rhs hpt
  have hrhs_eval : ∫ z, (F x - η * ⟪gF, g z⟫ + L * η ^ 2 / 2 * ‖g z‖ ^ 2) ∂μz =
      F x - η * (∫ z, ⟪gF, g z⟫ ∂μz) +
        (L * η ^ 2 / 2) * (∫ z, ‖g z‖ ^ 2 ∂μz) := by
    rw [integral_add hint_diff (hint_sq.const_mul (L * η ^ 2 / 2)),
      integral_sub (integrable_const (F x)) (hint_in.const_mul η),
      integral_const, integral_const_mul, integral_const_mul]
    simp only [μz, probReal_univ, one_smul]
  have hin_low := comparisonGradEst_prod_integral_inner_ge hδ hs hv x
  have hsq_val := comparisonGradEst_prod_integral_norm_sq hδ.ne' f D x
  have hstep1 : ∫ z, F (comparisonSGDStep f δ η x z) ∂μz ≤
      F x - η * (((d : ℝ) / δ ^ 2) * (κ * δ * ‖gF‖ - L * δ ^ 2 - δ * σ - 4 * σf)) +
        (L * η ^ 2 / 2) * ((d : ℝ) ^ 2 / δ ^ 2) := by
    calc ∫ z, F (comparisonSGDStep f δ η x z) ∂μz
        ≤ ∫ z, (F x - η * ⟪gF, g z⟫ + L * η ^ 2 / 2 * ‖g z‖ ^ 2) ∂μz := hmono
      _ = F x - η * (∫ z, ⟪gF, g z⟫ ∂μz) +
            (L * η ^ 2 / 2) * (∫ z, ‖g z‖ ^ 2 ∂μz) := hrhs_eval
      _ ≤ F x - η * (((d : ℝ) / δ ^ 2) * (κ * δ * ‖gF‖ - L * δ ^ 2 - δ * σ - 4 * σf)) +
            (L * η ^ 2 / 2) * ((d : ℝ) ^ 2 / δ ^ 2) := by
          rw [hsq_val]
          linarith [mul_le_mul_of_nonneg_left hin_low hη]
  have halg : F x - η * (((d : ℝ) / δ ^ 2) * (κ * δ * ‖gF‖ - L * δ ^ 2 - δ * σ - 4 * σf)) +
        (L * η ^ 2 / 2) * ((d : ℝ) ^ 2 / δ ^ 2) =
      F x - (κ * η * (d : ℝ) / δ) * ‖gF‖ + η * (d : ℝ) * L + η * (d : ℝ) * σ / δ +
        4 * η * (d : ℝ) * σf / δ ^ 2 + L * η ^ 2 * (d : ℝ) ^ 2 / (2 * δ ^ 2) := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp [hδ_ne]
    ring
  linarith

end SmoothAndMomentDescent

section ProcessDescent

variable {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ] [MeasurableSpace Ω]

/-- Bochner integrability of `ω ↦ F (x_t ω)` along any smooth comparison SGD trajectory. -/
theorem integrable_expectedObjective_comparisonSGDIterate {L σ σf : ℝ} {f : E → Ξ → ℝ}
    {D : Measure Ξ} {P : Measure Ω} [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (δ η : ℝ) (x₀ : E) (t : ℕ) :
    Integrable (fun ω : Ω ↦ expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)) P := by
  have hcont : Continuous (expectedObjective f D) :=
    (hs.hasLipschitzGrad_expectedObjective hv).continuous
  have hm : Measurable (comparisonSGDIterate f δ η x₀ u ξ ζ t) :=
    (measurable_pastSigma_comparisonSGDIterate hs δ η x₀ u ξ ζ t).mono
      (comparisonSGDPastSigma_le (mΩ := inferInstance)
        hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta t)
      le_rfl
  let R : ℝ := (t : ℝ) * (|η| * ((finrank ℝ E : ℝ) / |δ|))
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound (hcont.measurable.comp hm).aestronglyMeasurable C
    (ae_of_all P fun ω ↦ ?_)
  refine hC (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) ?_
  rw [mem_closedBall_iff_norm]
  exact norm_comparisonSGDIterate_sub_le f δ η x₀ u ξ ζ t ω

/-- Bochner integrability of `ω ↦ ‖∇F (x_t ω)‖` along any smooth comparison SGD trajectory. -/
theorem integrable_norm_gradient_comparisonSGDIterate {L σ σf : ℝ} {f : E → Ξ → ℝ}
    {D : Measure Ξ} {P : Measure Ω} [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (δ η : ℝ) (x₀ : E) (t : ℕ) :
    Integrable
      (fun ω : Ω ↦ ‖gradient (expectedObjective f D) (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)‖)
      P := by
  have hcont : Continuous (fun x : E ↦ ‖gradient (expectedObjective f D) x‖) :=
    (hs.hasLipschitzGrad_expectedObjective hv).continuous_grad.norm
  have hm : Measurable (comparisonSGDIterate f δ η x₀ u ξ ζ t) :=
    (measurable_pastSigma_comparisonSGDIterate hs δ η x₀ u ξ ζ t).mono
      (comparisonSGDPastSigma_le (mΩ := inferInstance)
        hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta t)
      le_rfl
  have hm_fn : Measurable (fun ω : Ω ↦
      ‖gradient (expectedObjective f D) (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)‖) :=
    hcont.measurable.comp hm
  let R : ℝ := (t : ℝ) * (|η| * ((finrank ℝ E : ℝ) / |δ|))
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hm_fn.aestronglyMeasurable C (ae_of_all P fun ω ↦ ?_)
  exact hC (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)
    (mem_closedBall_iff_norm.2 (norm_comparisonSGDIterate_sub_le f δ η x₀ u ξ ζ t ω))

/-- Conditional expectation descent inequality almost everywhere with respect to `P`, conditioning
`F(x_{t+1})` on the past history `comparisonSGDPastSigma u ξ ζ t`. -/
theorem comparisonSGD_condExp_step_ae_le [Nontrivial E] {L σ σf δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) (t : ℕ) :
    P[fun ω ↦ expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (t + 1) ω) |
        comparisonSGDPastSigma u ξ ζ t] ≤ᵐ[P]
      fun ω ↦
        expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) -
          (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) / δ) *
            ‖gradient (expectedObjective f D) (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)‖ +
          η * (finrank ℝ E : ℝ) * L +
          η * (finrank ℝ E : ℝ) * σ / δ +
          4 * η * (finrank ℝ E : ℝ) * σf / δ ^ 2 +
          L * η ^ 2 * (finrank ℝ E : ℝ) ^ 2 / (2 * δ ^ 2) := by
  have hcontF : Continuous (expectedObjective f D) :=
    (hs.hasLipschitzGrad_expectedObjective hv).continuous
  have hΦ_meas : StronglyMeasurable
      (fun p : E × sphere (0 : E) 1 × Ξ × Ξ ↦
        expectedObjective f D (comparisonSGDStep f δ η p.1 p.2)) :=
    (hcontF.measurable.comp (measurable_comparisonSGDStep hs δ η)).stronglyMeasurable
  have hm_le : comparisonSGDPastSigma u ξ ζ t ≤ (inferInstance : MeasurableSpace Ω) :=
    comparisonSGDPastSigma_le (mΩ := inferInstance)
      hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta t
  have hx_meas : Measurable[comparisonSGDPastSigma u ξ ζ t]
      (comparisonSGDIterate f δ η x₀ u ξ ζ t) :=
    measurable_pastSigma_comparisonSGDIterate hs δ η x₀ u ξ ζ t
  have hz_meas : Measurable (comparisonSGDNoise u ξ ζ t) := hsamp.measurable_noise t
  have hindep := indep_noise_comparisonSGDPastSigma hsamp t
  have hint_next : Integrable
      (fun ω ↦ expectedObjective f D
        (comparisonSGDStep f δ η (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)
          (comparisonSGDNoise u ξ ζ t ω))) P :=
    integrable_expectedObjective_comparisonSGDIterate hs hv hsamp δ η x₀ (t + 1)
  have hae := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm_le hx_meas hz_meas hindep hΦ_meas hint_next
  rw [(hsamp.hasLaw_noise t).map_eq] at hae
  exact hae.mono fun ω hω ↦ hω.le.trans
    (comparisonSGD_one_step_expectation_le hδ hη hs hv
      (comparisonSGDIterate f δ η x₀ u ξ ζ t ω))

/-- Unconditional iterated-expectation one-step descent inequality:
`E[F(x_{t+1})] ≤ E[F(x_t)] - (κ_d η d / δ) E[‖∇F(x_t)‖] + η d L + η d σ / δ + 4 η d σ_f / δ^2 +
L η^2 d^2 / (2 δ^2)`. -/
theorem comparisonSGD_expected_cost_step_le [Nontrivial E] {L σ σf δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) {f : E → Ξ → ℝ} {D : Measure Ξ} {P : Measure Ω}
    [IsProbabilityMeasure D] [IsProbabilityMeasure P]
    (hs : HasSmoothStochasticCost L f) (hv : HasBoundedCostVariance σ σf f D)
    {u : ℕ → Ω → sphere (0 : E) 1} {ξ ζ : ℕ → Ω → Ξ}
    (hsamp : IsIIDComparisonSample D P u ξ ζ) (x₀ : E) (t : ℕ) :
    ∫ ω : Ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ (t + 1) ω) ∂P ≤
      ∫ ω : Ω, expectedObjective f D (comparisonSGDIterate f δ η x₀ u ξ ζ t ω) ∂P -
        (sphericalAbsMomentConst (finrank ℝ E) * η * (finrank ℝ E : ℝ) / δ) *
          ∫ ω : Ω,
            ‖gradient (expectedObjective f D) (comparisonSGDIterate f δ η x₀ u ξ ζ t ω)‖ ∂P +
        η * (finrank ℝ E : ℝ) * L +
        η * (finrank ℝ E : ℝ) * σ / δ +
        4 * η * (finrank ℝ E : ℝ) * σf / δ ^ 2 +
        L * η ^ 2 * (finrank ℝ E : ℝ) ^ 2 / (2 * δ ^ 2) := by
  set F := expectedObjective f D
  set x := comparisonSGDIterate f δ η x₀ u ξ ζ
  set d := finrank ℝ E
  set κ := sphericalAbsMomentConst d
  set c : ℝ := η * (d : ℝ) * L + η * (d : ℝ) * σ / δ + 4 * η * (d : ℝ) * σf / δ ^ 2 +
    L * η ^ 2 * (d : ℝ) ^ 2 / (2 * δ ^ 2)
  set α : ℝ := κ * η * (d : ℝ) / δ
  have hm_le : comparisonSGDPastSigma u ξ ζ t ≤ (inferInstance : MeasurableSpace Ω) :=
    comparisonSGDPastSigma_le (mΩ := inferInstance)
      hsamp.measurable_u hsamp.measurable_xi hsamp.measurable_zeta t
  have hae := comparisonSGD_condExp_step_ae_le hδ hη hs hv hsamp x₀ t
  have hint_Ft : Integrable (fun ω ↦ F (x t ω)) P :=
    integrable_expectedObjective_comparisonSGDIterate hs hv hsamp δ η x₀ t
  have hint_gt : Integrable (fun ω ↦ ‖gradient F (x t ω)‖) P :=
    integrable_norm_gradient_comparisonSGDIterate hs hv hsamp δ η x₀ t
  have hint_diff : Integrable (fun ω ↦ F (x t ω) - α * ‖gradient F (x t ω)‖) P :=
    hint_Ft.sub (hint_gt.const_mul α)
  have hint_rhs : Integrable (fun ω ↦ F (x t ω) - α * ‖gradient F (x t ω)‖ + c) P :=
    hint_diff.add (integrable_const c)
  have hmono : ∫ ω, P[fun ω' ↦ F (x (t + 1) ω') | comparisonSGDPastSigma u ξ ζ t] ω ∂P ≤
      ∫ ω, (F (x t ω) - α * ‖gradient F (x t ω)‖ + c) ∂P :=
    integral_mono_ae integrable_condExp hint_rhs (by
      filter_upwards [hae] with ω hω
      dsimp only [F, x, d, κ, c, α] at hω ⊢
      linarith)
  rw [integral_condExp hm_le, integral_add hint_diff (integrable_const c),
    integral_sub hint_Ft (hint_gt.const_mul α), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmono
  dsimp only [F, x, d, κ, c, α] at hmono
  linarith

end ProcessDescent

end Papers.arxiv_2512_18511

end
