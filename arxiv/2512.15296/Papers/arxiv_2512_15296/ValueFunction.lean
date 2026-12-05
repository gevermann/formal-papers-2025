module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.Model

import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.LiminfLimsup

/-!
# Cost Functional, Value Function, Finiteness, and Structural Properties

This module formalizes the infinite-horizon discounted objective functional `J(x, u)`, the value
function `v(x)`, the finiteness bound of Proposition 2.4, and the structural properties of
Proposition 2.6 in Section 2 of Ceci and Semerari (`arXiv:2512.15296v1`):

1. **Polynomial growth assumption (`HasPolynomialCostBound`)**: Assumption 2.3(i), requiring
   `|f(x, u)| ≤ C (1 + x^m)` on `(0, ∞) × [-U₁, U₂]` with `C > 0` and `m ≥ 1`.
2. **Objective and value functions (`costFunctional`, `valueFunction`)**:
   `J(x, u) = 𝔼[∫_0^∞ e^{-λ t} f(X_t^{u, x}, u_t) dt]` (`\eqref{costfun}`) and
   `v(x) = inf_{u ∈ 𝒰} J(x, u)` (`\eqref{valuefun}`).
3. **Finiteness and integrability (`integrable_discounted_cost`, `abs_costFunctional_le`,
   `bddBelow_costFunctional_image`)**: Proposition 2.4, proving joint integrability on
   `(0, ∞) × Ω` and `|J(x, u)| ≤ C x^m / (λ - λ_m) + C / λ` under `λ > λ_m`.
4. **Structural properties for separable costs `f(x, u) = h(x) + k u` (Proposition 2.6)**:
   - Lower bound `v(x) ≥ -k U₁ / λ` and `liminf_{x → 0^+} v(x) ≥ -k U₁ / λ`
     (`valueFunction_ge_neg_div`, `liminf_valueFunction_nhdsGT_zero_ge`).
   - Polynomial upper bound `∃ M > 0, ∀ x > 0, v(x) ≤ M (1 + x^m)` (`valueFunction_le_poly`).
   - Monotonicity when `h` is increasing (`valueFunction_monotoneOn`).
 * - Convexity of `u ↦ J(x, u)` in `x` (`costFunctional_separable_convexOn`, `\eqref{ineq:Jconv}`);
     see `ConvexityCounterexample.lean` for a Wiener-space counterexample showing that the infimum
     `v(x) = inf_{u ∈ 𝒰} J(x, u)` need not be convex in general.

## Main declarations

* `Papers.arxiv_2512_15296.HasPolynomialCostBound`,
  `Papers.arxiv_2512_15296.hasPolynomialCostBound_iff`
* `Papers.arxiv_2512_15296.costFunctional`, `Papers.arxiv_2512_15296.costFunctional_def`
* `Papers.arxiv_2512_15296.valueFunction`, `Papers.arxiv_2512_15296.valueFunction_def`
* `Papers.arxiv_2512_15296.integrable_discounted_cost`,
  `Papers.arxiv_2512_15296.abs_costFunctional_le`,
  `Papers.arxiv_2512_15296.bddBelow_costFunctional_image`
* `Papers.arxiv_2512_15296.valueFunction_ge_neg_div`,
  `Papers.arxiv_2512_15296.liminf_valueFunction_nhdsGT_zero_ge`,
  `Papers.arxiv_2512_15296.tendsto_valueFunction_nhdsGT_zero_ge`,
  `Papers.arxiv_2512_15296.exists_tendsto_valueFunction_nhdsGT_zero_ge`,
  `Papers.arxiv_2512_15296.valueFunction_le_poly`,
  `Papers.arxiv_2512_15296.valueFunction_monotoneOn`,
  `Papers.arxiv_2512_15296.costFunctional_separable_convexOn`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eq. `\eqref{costfun}` (line 265): `costFunctional`.
  * Assumption 2.3 (`\label{assumption1}`, lines 315–326): `HasPolynomialCostBound`.
  * Eq. `\eqref{valuefun}` (line 334): `valueFunction`.
  * Proposition 2.4 (lines 337–352): `integrable_discounted_cost`, `abs_costFunctional_le`.
  * Eq. `\eqref{h}` and `\eqref{P1}` (lines 353–367): separable cost `fun x u ↦ h x + k * u`.
  * Proposition 2.6 (`\label{p31}`, lines 375–491): `valueFunction_ge_neg_div`,
    `liminf_valueFunction_nhdsGT_zero_ge`, `tendsto_valueFunction_nhdsGT_zero_ge`,
    `exists_tendsto_valueFunction_nhdsGT_zero_ge`, `valueFunction_le_poly`,
    `valueFunction_monotoneOn`, `costFunctional_separable_convexOn` (`\eqref{ineq:Jconv}`).

## Formalization notes

* In `arXiv:2512.15296v1`, Proposition 2.6(iv) (lines 388–391) states that convexity of `h` on
  `(0, ∞)` implies convexity of the value function `v(x)` on `(0, ∞)`, using the reversed infimum
  inequality `inf_u (θ J(x, u) + (1 - θ) J(x', u)) ≤ θ inf_u J(x, u) + (1 - θ) inf_u J(x', u)`
  (lines 476–482). While `x ↦ J(x, u)` is convex for every fixed `u ∈ 𝒰`
  (`costFunctional_separable_convexOn`), `v(x)` can be strictly non-convex under Assumptions
  2.2–2.3 (`not_valueFunction_convexOn_of_brownian`, `not_valueFunction_convexOn_counterexample`
  in `ConvexityCounterexample.lean`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Polynomial cost bound, objective functional, and value function -/

/-- Assumption 2.3(i): The running cost function `f : ℝ → ℝ → ℝ` is
jointly measurable and satisfies `|f(x, u)| ≤ C (1 + x^m)` for all `x > 0` and `u ∈ [-U₁, U₂]`. -/
@[expose] def HasPolynomialCostBound (U₁ U₂ C m : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧
    ∀ x : ℝ, 0 < x → ∀ u ∈ Icc (-U₁) U₂, |f x u| ≤ C * (1 + x ^ m)

/-- Characterization of `HasPolynomialCostBound`. -/
@[simp]
theorem hasPolynomialCostBound_iff {U₁ U₂ C m : ℝ} {f : ℝ → ℝ → ℝ} :
    HasPolynomialCostBound U₁ U₂ C m f ↔
      Measurable (Function.uncurry f) ∧
        ∀ x : ℝ, 0 < x → ∀ u ∈ Icc (-U₁) U₂, |f x u| ≤ C * (1 + x ^ m) :=
  Iff.rfl

/-- Infinite-horizon discounted expected cost functional `\eqref{costfun}`:
`J(x, u) = 𝔼[∫_0^∞ e^{-λ t} f(X_t^{u, x}, u_t) dt]`. -/
@[expose] def costFunctional {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (lam x : ℝ) (u : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ ω, (∫ t in Ioi (0 : ℝ),
    Real.exp (-lam * t) * f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P

/-- Unfolding lemma for `costFunctional`. -/
theorem costFunctional_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (lam x : ℝ) (u : ℝ≥0 → Ω → ℝ) :
    costFunctional W P r σ g f lam x u =
      ∫ ω, (∫ t in Ioi (0 : ℝ),
        Real.exp (-lam * t) * f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) ∂P :=
  rfl

/-- Optimal value function `\eqref{valuefun}`: `v(x) = inf_{u ∈ 𝒰} J(x, u)`. -/
@[expose] def valueFunction {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ U₁ U₂ : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (lam x : ℝ) : ℝ :=
  sInf (costFunctional W P r σ g f lam x '' {u | IsAdmissiblePolicy ℱ U₁ U₂ u})

/-- Unfolding lemma for `valueFunction`. -/
theorem valueFunction_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (r σ U₁ U₂ : ℝ) (g : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (lam x : ℝ) :
    valueFunction ℱ W P r σ U₁ U₂ g f lam x =
      sInf (costFunctional W P r σ g f lam x '' {u | IsAdmissiblePolicy ℱ U₁ U₂ u}) :=
  rfl

/-! ### 2. Joint integrability and finiteness (Proposition 2.4) -/

/-- Joint measurability of `(t, ω) ↦ debtRatio W r σ g x u t.toNNReal ω` on `ℝ × Ω` when `W` is
predictable. -/
theorem measurable_debtRatio_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW_pred : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) :
    Measurable (fun p : ℝ × Ω ↦ debtRatio W r σ g x u p.1.toNNReal p.2) := by
  have hu_prod : Measurable (Function.uncurry u) :=
    (hu.mono ℱ.predictable_le_prod).measurable
  have hW_prod : Measurable (Function.uncurry W) :=
    (hW_pred.mono ℱ.predictable_le_prod).measurable
  have hp : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd
  have hu' : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) := hu_prod.comp hp
  have hW' : Measurable (fun p : ℝ × Ω ↦ W p.1.toNNReal p.2) := hW_prod.comp hp
  have hdrift : Measurable (fun q : ℝ × Ω ↦ r - g (u q.1.toNNReal q.2) - u q.1.toNNReal q.2) :=
    (measurable_const.sub (hg.comp hu')).sub hu'
  have hint_meas : StronglyMeasurable (fun q : ℝ≥0 × Ω ↦
      ∫ s in Ioc (0 : ℝ) (q.1 : ℝ), (r - g (u s.toNNReal q.2) - u s.toNNReal q.2)) := by
    let S : Set (ℝ × (ℝ≥0 × Ω)) := {z | (0 : ℝ) < z.1 ∧ z.1 ≤ (z.2.1 : ℝ)}
    have hS : MeasurableSet S :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst
          (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_snd)))
    let F : ℝ × (ℝ≥0 × Ω) → ℝ := fun z ↦
      if z ∈ S then r - g (u z.1.toNNReal z.2.2) - u z.1.toNNReal z.2.2 else 0
    have hind : Measurable F :=
      (hdrift.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).ite hS
        measurable_const
    have hsec : StronglyMeasurable (fun q : ℝ≥0 × Ω ↦ ∫ s : ℝ, F (s, q)) :=
      StronglyMeasurable.integral_prod_left (μ := volume)
        (f := fun (s : ℝ) (q : ℝ≥0 × Ω) ↦ F (s, q)) hind.stronglyMeasurable
    have heq : (fun q : ℝ≥0 × Ω ↦
        ∫ s in Ioc (0 : ℝ) (q.1 : ℝ), (r - g (u s.toNNReal q.2) - u s.toNNReal q.2)) =
        fun q : ℝ≥0 × Ω ↦ ∫ s : ℝ, F (s, q) := by
      ext q
      have hind_q : (fun s : ℝ ↦ F (s, q)) =
          Set.indicator (Ioc (0 : ℝ) (q.1 : ℝ))
            (fun s : ℝ ↦ r - g (u s.toNNReal q.2) - u s.toNNReal q.2) := by
        ext s
        simp only [F, S, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
      rw [hind_q, integral_indicator measurableSet_Ioc]
    exact heq ▸ hsec
  have hint_prod : Measurable (fun p : ℝ × Ω ↦
      ∫ s in Ioc (0 : ℝ) (p.1.toNNReal : ℝ), (r - g (u s.toNNReal p.2) - u s.toNNReal p.2)) :=
    hint_meas.measurable.comp hp
  have htime : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)
  simp_rw [debtRatio_def]
  exact measurable_const.mul
    (Real.measurable_exp.comp
      ((hint_prod.sub (measurable_const.mul htime)).add (measurable_const.mul hW')))

/-- Joint measurability of `(t, ω) ↦ e^{-λ t} f(X_t^{u, x}(ω), u_t(ω))` on `ℝ × Ω`. -/
theorem measurable_discounted_cost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW_pred : IsStronglyPredictable ℱ W)
    (r σ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (lam x : ℝ) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) :
    Measurable (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) * f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2)) := by
  have hu_prod : Measurable (Function.uncurry u) :=
    (hu.mono ℱ.predictable_le_prod).measurable
  have hp : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd
  have hu' : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) := hu_prod.comp hp
  have hX := measurable_debtRatio_prod hW_pred r σ hg x hu
  have hexp : Measurable (fun p : ℝ × Ω ↦ Real.exp (-lam * p.1)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_fst)
  exact hexp.mul (hf.comp (hX.prodMk hu'))

/-- **Proposition 2.4 (Integrability)**: Under Assumptions 2.2 and 2.3 (`λ > 0` and `λ > λ_m`),
`(t, ω) ↦ e^{-λ t} f(X_t^{u, x}(ω), u_t(ω))` is jointly integrable on `(0, ∞) × Ω`. -/
theorem integrable_discounted_cost {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    Integrable (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) * f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
  have hm_pos : 0 < m := by linarith
  have hmeas : AEStronglyMeasurable (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) * f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) :=
    (measurable_discounted_cost hW_pred r σ hg.1 hf.1 lam x hu.1).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hslice_int (t : ℝ) (ht : 0 < t) : Integrable (fun ω ↦
      Real.exp (-lam * t) * f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) P := by
    have hdom : Integrable (fun ω ↦
        Real.exp (-lam * t) * (C * (1 + (debtRatio W r σ g x u t.toNNReal ω) ^ m))) P :=
      (((integrable_const 1).add
        (integrable_debtRatio_rpow hW hr hg hx hu hm_pos t.toNNReal)).const_mul C).const_mul _
    have hm_slice : AEStronglyMeasurable (fun ω ↦
        Real.exp (-lam * t) * f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)) P :=
      ((measurable_discounted_cost hW_pred r σ hg.1 hf.1 lam x hu.1).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    refine hdom.mono' hm_slice ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    exact hf.2 _ (debtRatio_pos W r σ g hx u t.toNNReal ω) _ (hu.2 t.toNNReal ω)
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hslice_int t ht, ?_⟩
  -- Outer integrability of `t ↦ ∫ ω, ‖...‖ ∂P` on `Ioi 0`
  have hdom_outer : IntegrableOn (fun t : ℝ ↦
      C * Real.exp (-lam * t) +
        C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t))
      (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-lam * t)) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 hlam0).const_mul C
    have h2 : IntegrableOn (fun t : ℝ ↦
        C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t)) (Ioi (0 : ℝ)) :=
      (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hlam)).const_mul (C * x ^ m)
    exact h1.add h2
  have hmeas_norm : AEStronglyMeasurable (fun t : ℝ ↦
      ∫ ω, ‖Real.exp (-lam * t) *
        f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)‖ ∂P) (volume.restrict (Ioi 0)) :=
    hmeas.norm.integral_prod_right'
  refine hdom_outer.mono' hmeas_norm ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hdom_w : Integrable (fun ω ↦
      Real.exp (-lam * t) * (C * (1 + (debtRatio W r σ g x u t.toNNReal ω) ^ m))) P :=
    (((integrable_const 1).add
      (integrable_debtRatio_rpow hW hr hg hx hu hm_pos t.toNNReal)).const_mul C).const_mul _
  calc ∫ ω, ‖Real.exp (-lam * t) *
        f (debtRatio W r σ g x u t.toNNReal ω) (u t.toNNReal ω)‖ ∂P
      ≤ ∫ ω, Real.exp (-lam * t) *
          (C * (1 + (debtRatio W r σ g x u t.toNNReal ω) ^ m)) ∂P := by
        refine integral_mono (hslice_int t ht).norm hdom_w fun ω ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (hf.2 _ (debtRatio_pos W r σ g hx u t.toNNReal ω) _ (hu.2 t.toNNReal ω))
          (Real.exp_nonneg _)
    _ = Real.exp (-lam * t) *
          (C * (1 + ∫ ω, (debtRatio W r σ g x u t.toNNReal ω) ^ m ∂P)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_add (integrable_const 1)
            (integrable_debtRatio_rpow hW hr hg hx hu hm_pos t.toNNReal),
          integral_const, probReal_univ, one_smul]
    _ ≤ Real.exp (-lam * t) *
          (C * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t))) := by
        have hmom := integral_debtRatio_rpow_le (σ := σ) hW hr hg hx hu hm_pos t.toNNReal
        rw [ht_nn] at hmom
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmom) hC.le) (Real.exp_nonneg _)
    _ = C * Real.exp (-lam * t) +
          C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t) := by
        have hexp_mul : Real.exp (-lam * t) * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t) =
            Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-lam * t) *
              (C * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t)))
            = C * Real.exp (-lam * t) +
                C * x ^ m * (Real.exp (-lam * t) *
                  Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t)) := by ring
          _ = C * Real.exp (-lam * t) +
                C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t) := by
              rw [hexp_mul]

/-- **Proposition 2.4 (Explicit finite bound)**: Under Assumptions 2.2 and 2.3, for every
admissible strategy `u ∈ 𝒰` and `x > 0`,
`|J(x, u)| ≤ C x^m / (λ - λ_m) + C / λ`. -/
theorem abs_costFunctional_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    |costFunctional W P r σ g f lam x u| ≤
      C * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) + C / lam := by
  have hint := integrable_discounted_cost hW hW_pred hr hg hC hm hf hlam0 hlam hx hu
  rw [costFunctional_def, ← integral_prod_symm (fun p : ℝ × Ω ↦
    Real.exp (-lam * p.1) * f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2)) hint]
  have hm_pos : 0 < m := by linarith
  have hdom : Integrable (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) * (C * (1 + (debtRatio W r σ g x u p.1.toNNReal p.2) ^ m)))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have hpoly : HasPolynomialCostBound U₁ U₂ C m (fun y _ ↦ C * (1 + y ^ m)) := by
      refine ⟨?_, fun y hy _ _ ↦ ?_⟩
      · have h1 : Measurable (fun y : ℝ ↦ C * (1 + y ^ m)) :=
          measurable_const.mul (measurable_const.add (measurable_id.pow_const m))
        exact h1.comp measurable_fst
      · rw [abs_of_pos (mul_pos hC (by positivity))]
    exact integrable_discounted_cost hW hW_pred hr hg hC hm hpoly hlam0 hlam hx hu
  rw [← Real.norm_eq_abs]
  calc ‖∫ p, Real.exp (-lam * p.1) *
          f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod P)‖
      ≤ ∫ p, ‖Real.exp (-lam * p.1) *
          f (debtRatio W r σ g x u p.1.toNNReal p.2) (u p.1.toNNReal p.2)‖
          ∂((volume.restrict (Ioi (0 : ℝ))).prod P) := norm_integral_le_integral_norm _
    _ ≤ ∫ p, Real.exp (-lam * p.1) *
          (C * (1 + (debtRatio W r σ g x u p.1.toNNReal p.2) ^ m))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod P) := by
        refine integral_mono hint.norm hdom fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (hf.2 _ (debtRatio_pos W r σ g hx u p.1.toNNReal p.2) _ (hu.2 p.1.toNNReal p.2))
          (Real.exp_nonneg _)
    _ = ∫ t in Ioi (0 : ℝ), ∫ ω, Real.exp (-lam * t) *
          (C * (1 + (debtRatio W r σ g x u t.toNNReal ω) ^ m)) ∂P := integral_prod _ hdom
    _ ≤ ∫ t in Ioi (0 : ℝ), (C * Real.exp (-lam * t) +
          C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t)) := by
        have hdom_outer : IntegrableOn (fun t : ℝ ↦
            C * Real.exp (-lam * t) +
              C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t))
            (Ioi (0 : ℝ)) :=
          ((exp_neg_integrableOn_Ioi 0 hlam0).const_mul C).add
            ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hlam)).const_mul (C * x ^ m))
        refine setIntegral_mono_on (hdom.integral_prod_left) hdom_outer measurableSet_Ioi ?_
        intro t (ht : 0 < t)
        have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
        have hmom := integral_debtRatio_rpow_le (σ := σ) hW hr hg hx hu hm_pos t.toNNReal
        rw [ht_nn] at hmom
        rw [integral_const_mul, integral_const_mul,
          integral_add (integrable_const 1)
            (integrable_debtRatio_rpow hW hr hg hx hu hm_pos t.toNNReal),
          integral_const, probReal_univ, one_smul]
        have hexp_mul : Real.exp (-lam * t) * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t) =
            Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc Real.exp (-lam * t) * (C * (1 + ∫ ω, (debtRatio W r σ g x u t.toNNReal ω) ^ m ∂P))
            ≤ Real.exp (-lam * t) *
                (C * (1 + x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmom) hC.le) (Real.exp_nonneg _)
          _ = C * Real.exp (-lam * t) +
                C * x ^ m * (Real.exp (-lam * t) *
                  Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * t)) := by ring
          _ = C * Real.exp (-lam * t) +
                C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t) := by
              rw [hexp_mul]
    _ = C * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) + C / lam := by
        have h1 : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-lam * t)) (Ioi (0 : ℝ)) :=
          (exp_neg_integrableOn_Ioi 0 hlam0).const_mul C
        have h2 : IntegrableOn (fun t : ℝ ↦
            C * x ^ m * Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * t))
            (Ioi (0 : ℝ)) :=
          (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hlam)).const_mul (C * x ^ m)
        have hint1 : (∫ a in Ioi (0 : ℝ), Real.exp (-lam * a)) = 1 / lam := by
          have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) hlam0
          simp only [Real.rpow_one, div_one, Real.rpow_neg_one, one_div] at h0 ⊢
          simp_rw [neg_mul] at h0 ⊢
          rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one] at h0
          exact h0
        have hint2 : (∫ a in Ioi (0 : ℝ),
            Real.exp (-(lam - growthRateUpperBound r σ U₁ gBar₁ m) * a)) =
            1 / (lam - growthRateUpperBound r σ U₁ gBar₁ m) := by
          have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) (sub_pos.mpr hlam)
          simp only [Real.rpow_one, div_one, Real.rpow_neg_one, one_div] at h0 ⊢
          simp_rw [neg_mul] at h0 ⊢
          rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one] at h0
          exact h0
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hint1, hint2]
        ring

/-- The set of achievable objective values `{J(x, u) | u ∈ 𝒰}` is bounded below. -/
theorem bddBelow_costFunctional_image {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m : ℝ} (hC : 0 < C) (hm : 1 ≤ m) {f : ℝ → ℝ → ℝ}
    (hf : HasPolynomialCostBound U₁ U₂ C m f)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) :
    BddBelow (costFunctional W P r σ g f lam x '' {u | IsAdmissiblePolicy ℱ U₁ U₂ u}) := by
  refine ⟨-(C * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) + C / lam), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (abs_le.mp (abs_costFunctional_le hW hW_pred hr hg hC hm hf hlam0 hlam hx hu)).1

/-! ### 3. Structural properties for separable cost `f(x, u) = h(x) + k u` (Proposition 2.6) -/

/-- Separable running cost `f(x, u) = h(x) + k * u` (`\eqref{h}`) satisfies
`HasPolynomialCostBound` whenever `h` is measurable and `0 ≤ h(x) ≤ C (1 + x^m)` for `x > 0`. -/
theorem separableCost_hasPolynomialCostBound {U₁ U₂ C m k : ℝ} (hU₁ : 0 ≤ U₁)
    (hk : 0 ≤ k) {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m)) :
    HasPolynomialCostBound U₁ U₂ (C + k * max U₁ U₂) m (fun x u ↦ h x + k * u) := by
  refine ⟨(hh_meas.comp measurable_fst).add (measurable_const.mul measurable_snd), ?_⟩
  intro x hx u hu
  have habs_u : |u| ≤ max U₁ U₂ := abs_le.mpr
    ⟨by linarith [hu.1, le_max_left U₁ U₂], hu.2.trans (le_max_right U₁ U₂)⟩
  have h1xm : 1 ≤ 1 + x ^ m := le_add_of_nonneg_right (Real.rpow_nonneg hx.le m)
  have hmax_nonneg : 0 ≤ max U₁ U₂ := le_max_of_le_left hU₁
  calc |h x + k * u|
      ≤ |h x| + |k * u| := abs_add_le _ _
    _ = h x + k * |u| := by rw [abs_of_nonneg (hh_nonneg x hx), abs_mul, abs_of_nonneg hk]
    _ ≤ C * (1 + x ^ m) + k * max U₁ U₂ := by nlinarith [hh_bound x hx]
    _ ≤ (C + k * max U₁ U₂) * (1 + x ^ m) := by nlinarith [mul_nonneg hk hmax_nonneg]

/-- Lower bound `J(x, u) ≥ -k U₁ / λ` for any admissible policy `u ∈ 𝒰` when `f(x, u) = h(x) + k u`
with `h ≥ 0` and `k ≥ 0`. -/
theorem costFunctional_separable_ge_neg_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 ≤ U₁)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    -(k * U₁ / lam) ≤ costFunctional W P r σ g (fun y v ↦ h y + k * v) lam x u := by
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁ hk hh_meas hh_nonneg hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  have hint := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hx hu
  have hlow_int : Integrable (fun p : ℝ × Ω ↦ Real.exp (-lam * p.1) * (-k * U₁))
      ((volume.restrict (Ioi (0 : ℝ))).prod P) := by
    have hconst : HasPolynomialCostBound U₁ U₂ (C + k * max U₁ U₂) m (fun _ _ ↦ -k * U₁) := by
      refine ⟨measurable_const, fun y hy _ _ ↦ ?_⟩
      have habs : |-k * U₁| = k * U₁ := by
        rw [abs_mul, abs_neg, abs_of_nonneg hk, abs_of_nonneg hU₁]
      rw [habs]
      have h1ym : 1 ≤ 1 + y ^ m := le_add_of_nonneg_right (Real.rpow_nonneg hy.le m)
      nlinarith [le_max_left U₁ U₂]
    exact integrable_discounted_cost hW hW_pred hr hg hC' hm hconst hlam0 hlam hx hu
  rw [costFunctional_def, ← integral_prod_symm (fun p : ℝ × Ω ↦
    Real.exp (-lam * p.1) *
      (h (debtRatio W r σ g x u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) hint]
  calc -(k * U₁ / lam)
      = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (-k * U₁) := by
        have hint1 : (∫ a in Ioi (0 : ℝ), Real.exp (-lam * a)) = 1 / lam := by
          have h0 := integral_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 1) hlam0
          simp only [Real.rpow_one, div_one, Real.rpow_neg_one, one_div] at h0 ⊢
          simp_rw [neg_mul] at h0 ⊢
          rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one] at h0
          exact h0
        rw [integral_mul_const, hint1]
        ring
    _ = ∫ p, Real.exp (-lam * p.1) * (-k * U₁)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod P) := by
        rw [integral_prod _ hlow_int]
        simp_rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ ∫ p, Real.exp (-lam * p.1) *
          (h (debtRatio W r σ g x u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)
          ∂((volume.restrict (Ioi (0 : ℝ))).prod P) := by
        refine integral_mono hlow_int hint fun p ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        have hh0 := hh_nonneg _ (debtRatio_pos W r σ g hx u p.1.toNNReal p.2)
        have hu1 := (hu.2 p.1.toNNReal p.2).1
        nlinarith

/-- **Proposition 2.6(i)**: For `f(x, u) = h(x) + k u`, the value function
satisfies `v(x) ≥ -k U₁ / λ` for all `x > 0`. -/
theorem valueFunction_ge_neg_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {x : ℝ} (hx : 0 < x) :
    -(k * U₁ / lam) ≤ valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam x := by
  rw [valueFunction_def]
  refine le_csInf ⟨costFunctional W P r σ g (fun y v ↦ h y + k * v) lam x 0,
    ⟨0, isAdmissiblePolicy_zero ℱ hU₁ hU₂, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact costFunctional_separable_ge_neg_div hW hW_pred hr hU₁.le hg hC hm hk hh_meas
    hh_nonneg hh_bound hlam0 hlam hx hu

/-- **Proposition 2.6(i) (Asymptotic lower bound as `x → 0^+`)**:
`liminf_{x → 0^+} v(x) ≥ -k U₁ / λ`. -/
theorem liminf_valueFunction_nhdsGT_zero_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    -(k * U₁ / lam) ≤
      Filter.liminf (valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam) (𝓝[>] 0) := by
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      -(k * U₁ / lam) ≤ valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact valueFunction_ge_neg_div hW hW_pred hr hU₁ hU₂ hg hC hm hk hh_meas hh_nonneg hh_bound
      hlam0 hlam hx
  exact Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_eventually_le (l := 𝓝[>] (0 : ℝ))
      (f := valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam)
      (x := (C + k * max U₁ U₂) / (lam - growthRateUpperBound r σ U₁ gBar₁ m) +
        (C + k * max U₁ U₂) / lam) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
      have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁.le hk hh_meas hh_nonneg
        hh_bound
      have hC' : 0 < C + k * max U₁ U₂ := by positivity
      have hle0 : valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam x ≤
          costFunctional W P r σ g (fun y v ↦ h y + k * v) lam x 0 :=
        csInf_le (bddBelow_costFunctional_image hW hW_pred hr hg hC' hm hf hlam0 hlam hx0)
          ⟨0, isAdmissiblePolicy_zero ℱ hU₁ hU₂, rfl⟩
      have hb := (abs_le.mp (abs_costFunctional_le hW hW_pred hr hg hC' hm hf hlam0 hlam hx0
        (isAdmissiblePolicy_zero ℱ hU₁ hU₂))).2
      have hxpow : x ^ m ≤ 1 := by
        simpa using Real.rpow_le_rpow hx0.le hx1.le (by linarith)
      have hdiv : (C + k * max U₁ U₂) * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) ≤
          (C + k * max U₁ U₂) / (lam - growthRateUpperBound r σ U₁ gBar₁ m) := by
        simpa using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxpow hC'.le)
          (sub_pos.mpr hlam).le
      linarith)) hev

/-- **Proposition 2.6(i) (Right-hand limit lower bound)**: Whenever `lim_{x → 0^+} v(x) = L`
exists, `L ≥ -k U₁ / λ`. -/
theorem tendsto_valueFunction_nhdsGT_zero_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) {L : ℝ}
    (hL : Tendsto (valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam)
      (𝓝[>] 0) (𝓝 L)) :
    -(k * U₁ / lam) ≤ L := by
  refine ge_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact valueFunction_ge_neg_div hW hW_pred hr hU₁ hU₂ hg hC hm hk hh_meas hh_nonneg hh_bound
    hlam0 hlam hx

/-- **Proposition 2.6(ii)**: There exists `M > 0` such that
`v(x) ≤ M (1 + x^m)` for all `x > 0`. -/
theorem valueFunction_le_poly {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, 0 < x →
      valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam x ≤ M * (1 + x ^ m) := by
  let f : ℝ → ℝ → ℝ := fun y v ↦ h y + k * v
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁.le hk hh_meas hh_nonneg hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  let M : ℝ := (C + k * max U₁ U₂) / (lam - growthRateUpperBound r σ U₁ gBar₁ m) +
    (C + k * max U₁ U₂) / lam
  have hM : 0 < M := add_pos (div_pos hC' (sub_pos.mpr hlam)) (div_pos hC' hlam0)
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hle_zero : valueFunction ℱ W P r σ U₁ U₂ g f lam x ≤ costFunctional W P r σ g f lam x 0 :=
    csInf_le (bddBelow_costFunctional_image hW hW_pred hr hg hC' hm hf hlam0 hlam hx)
      ⟨0, isAdmissiblePolicy_zero ℱ hU₁ hU₂, rfl⟩
  have hbound := (abs_le.mp (abs_costFunctional_le hW hW_pred hr hg hC' hm hf hlam0 hlam hx
    (isAdmissiblePolicy_zero ℱ hU₁ hU₂))).2
  have hpos1 : 0 < (C + k * max U₁ U₂) / (lam - growthRateUpperBound r σ U₁ gBar₁ m) :=
    div_pos hC' (sub_pos.mpr hlam)
  have hpos2 : 0 < (C + k * max U₁ U₂) / lam := div_pos hC' hlam0
  calc valueFunction ℱ W P r σ U₁ U₂ g f lam x
      ≤ (C + k * max U₁ U₂) * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) +
          (C + k * max U₁ U₂) / lam := hle_zero.trans hbound
    _ ≤ M * (1 + x ^ m) := by
        dsimp [M]
        have hxpow : 0 ≤ x ^ m := Real.rpow_nonneg hx.le m
        have h1 : (C + k * max U₁ U₂) * x ^ m / (lam - growthRateUpperBound r σ U₁ gBar₁ m) =
            ((C + k * max U₁ U₂) / (lam - growthRateUpperBound r σ U₁ gBar₁ m)) * x ^ m := by ring
        rw [h1]
        nlinarith

/-- **Proposition 2.6(iii)**: If `h` is increasing on `(0, ∞)`, then the value
function `v` is increasing on `(0, ∞)`. -/
theorem valueFunction_monotoneOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    (hh_mono : MonotoneOn h (Ioi 0))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    MonotoneOn (valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam) (Ioi 0) := by
  intro x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) hx₁₂
  let f : ℝ → ℝ → ℝ := fun y v ↦ h y + k * v
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁.le hk hh_meas hh_nonneg hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  refine le_csInf ⟨costFunctional W P r σ g f lam x₂ 0,
    ⟨0, isAdmissiblePolicy_zero ℱ hU₁ hU₂, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hle1 : valueFunction ℱ W P r σ U₁ U₂ g f lam x₁ ≤ costFunctional W P r σ g f lam x₁ u :=
    csInf_le (bddBelow_costFunctional_image hW hW_pred hr hg hC' hm hf hlam0 hlam hx₁)
      ⟨u, hu, rfl⟩
  have hint1 := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hx₁ hu
  have hint2 := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hx₂ hu
  have hJ_le : costFunctional W P r σ g f lam x₁ u ≤ costFunctional W P r σ g f lam x₂ u := by
    rw [costFunctional_def, costFunctional_def,
      ← integral_prod_symm (fun p : ℝ × Ω ↦
        Real.exp (-lam * p.1) *
          (h (debtRatio W r σ g x₁ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) hint1,
      ← integral_prod_symm (fun p : ℝ × Ω ↦
        Real.exp (-lam * p.1) *
          (h (debtRatio W r σ g x₂ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) hint2]
    refine integral_mono hint1 hint2 fun p ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hX1 := debtRatio_pos W r σ g hx₁ u p.1.toNNReal p.2
    have hX2 := debtRatio_pos W r σ g hx₂ u p.1.toNNReal p.2
    have hXle := debtRatio_mono_in_init W r σ g hx₁₂ u p.1.toNNReal p.2
    have hhle := hh_mono hX1 hX2 hXle
    exact add_le_add hhle le_rfl
  exact hle1.trans hJ_le

/-- **Proposition 2.6(i) + (iii) (Existence of `lim_{x → 0^+} v(x) ≥ -k U₁ / λ` when `h` is
monotone)**: When `h` is monotone on `(0, ∞)`, `v` admits a finite right-hand limit `L` as
`x → 0^+` satisfying `L ≥ -k U₁ / λ`. -/
theorem exists_tendsto_valueFunction_nhdsGT_zero_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    (hh_mono : MonotoneOn h (Ioi 0))
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    ∃ L : ℝ, -(k * U₁ / lam) ≤ L ∧
      Tendsto (valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam)
        (𝓝[>] 0) (𝓝 L) := by
  let v := valueFunction ℱ W P r σ U₁ U₂ g (fun y v ↦ h y + k * v) lam
  have hv_mono : MonotoneOn v (Ioi 0) :=
    valueFunction_monotoneOn hW hW_pred hr hU₁ hU₂ hg hC hm hk hh_meas hh_nonneg hh_bound
      hh_mono hlam0 hlam
  have hv_bdd : BddBelow (v '' Ioi 0) := by
    refine ⟨-(k * U₁ / lam), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact valueFunction_ge_neg_div hW hW_pred hr hU₁ hU₂ hg hC hm hk hh_meas hh_nonneg hh_bound
      hlam0 hlam hx
  let L := sInf (v '' Ioi 0)
  have hv_ge : -(k * U₁ / lam) ≤ L := by
    refine le_csInf ⟨v 1, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact valueFunction_ge_neg_div hW hW_pred hr hU₁ hU₂ hg hC hm hk hh_meas hh_nonneg hh_bound
      hlam0 hlam hx
  refine ⟨L, hv_ge, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ha.trans_le (csInf_le hv_bdd ⟨x, hx, rfl⟩)
  · obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀b⟩ := (csInf_lt_iff hv_bdd ⟨v 1, 1, zero_lt_one, rfl⟩).mp hb
    filter_upwards [Ioo_mem_nhdsGT hx₀] with x ⟨hx, hxx₀⟩
    exact (hv_mono hx hx₀ hxx₀.le).trans_lt hx₀b

/-- **Equation `\eqref{ineq:Jconv}` (Proposition 2.6(iv) intermediate step)**: If `h` is convex
on `(0, ∞)`, then for every fixed admissible fiscal policy `u ∈ 𝒰`, the map `x ↦ J(x, u)` is
convex on `(0, ∞)`. -/
theorem costFunctional_separable_convexOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hW_pred : IsStronglyPredictable ℱ W)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) (hU₁ : 0 ≤ U₁)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {C m k : ℝ} (hC : 0 < C) (hm : 1 ≤ m) (hk : 0 ≤ k)
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hh_bound : ∀ x : ℝ, 0 < x → h x ≤ C * (1 + x ^ m))
    (hh_conv : ConvexOn ℝ (Ioi 0) h)
    {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) :
    ConvexOn ℝ (Ioi 0) (fun x ↦ costFunctional W P r σ g (fun y v ↦ h y + k * v) lam x u) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) a b ha hb hab
  let f : ℝ → ℝ → ℝ := fun y v ↦ h y + k * v
  have hf := separableCost_hasPolynomialCostBound (U₂ := U₂) hU₁ hk hh_meas hh_nonneg hh_bound
  have hC' : 0 < C + k * max U₁ U₂ := by positivity
  have hxab : 0 < a * x₁ + b * x₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab]; simpa using hx₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx₁) (mul_nonneg hb hx₂.le)
  have hint1 := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hx₁ hu
  have hint2 := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hx₂ hu
  have hintab := integrable_discounted_cost hW hW_pred hr hg hC' hm hf hlam0 hlam hxab hu
  dsimp only
  rw [costFunctional_def, costFunctional_def, costFunctional_def]
  simp only [smul_eq_mul]
  rw [← integral_prod_symm (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) *
        (h (debtRatio W r σ g (a * x₁ + b * x₂) u p.1.toNNReal p.2) +
          k * u p.1.toNNReal p.2)) hintab,
    ← integral_prod_symm (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) *
        (h (debtRatio W r σ g x₁ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) hint1,
    ← integral_prod_symm (fun p : ℝ × Ω ↦
      Real.exp (-lam * p.1) *
        (h (debtRatio W r σ g x₂ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) hint2,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
  refine integral_mono hintab ((hint1.const_mul a).add (hint2.const_mul b)) fun p ↦ ?_
  have hX1 := debtRatio_pos W r σ g hx₁ u p.1.toNNReal p.2
  have hX2 := debtRatio_pos W r σ g hx₂ u p.1.toNNReal p.2
  have hlin := debtRatio_linear_in_init W r σ g x₁ x₂ a b u p.1.toNNReal p.2
  have hconv := hh_conv.2 hX1 hX2 ha hb hab
  simp only [smul_eq_mul] at hconv
  rw [← hlin] at hconv
  have hexp0 : 0 ≤ Real.exp (-lam * p.1) := Real.exp_nonneg _
  have h1 : Real.exp (-lam * p.1) *
      (h (debtRatio W r σ g (a * x₁ + b * x₂) u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2) ≤
      Real.exp (-lam * p.1) *
        ((a * h (debtRatio W r σ g x₁ u p.1.toNNReal p.2) +
          b * h (debtRatio W r σ g x₂ u p.1.toNNReal p.2)) +
          (a + b) * (k * u p.1.toNNReal p.2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hexp0
    rw [hab, one_mul]
    linarith
  linarith [show Real.exp (-lam * p.1) *
      ((a * h (debtRatio W r σ g x₁ u p.1.toNNReal p.2) +
        b * h (debtRatio W r σ g x₂ u p.1.toNNReal p.2)) +
        (a + b) * (k * u p.1.toNNReal p.2)) =
      a * (Real.exp (-lam * p.1) *
        (h (debtRatio W r σ g x₁ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) +
      b * (Real.exp (-lam * p.1) *
        (h (debtRatio W r σ g x₂ u p.1.toNNReal p.2) + k * u p.1.toNNReal p.2)) by ring]

end Papers.arxiv_2512_15296
