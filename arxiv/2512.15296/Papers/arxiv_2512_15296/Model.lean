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

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.Process.Predictable.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Controlled Debt-to-GDP Dynamics and Moment Bounds

This module formalizes Section 2 of Ceci and Semerari (`arXiv:2512.15296v1`), defining the
admissible fiscal policies `𝒰`, the bounded GDP growth rate hypothesis, the explicit exponential
solution `X_t^{u, x}` of the controlled debt-to-GDP stochastic differential equation, and its
pathwise and `m`-th moment bounds:

1. **Admissible fiscal policies (`IsAdmissiblePolicy`)**: `𝔽`-predictable processes taking values
   in `[-U₁, U₂]` (Definition 2.1).
2. **Bounded GDP growth rate (`IsBoundedGrowthRate`)**: measurable `g : ℝ → ℝ` with
   `ḡ₁ ≤ g(u) ≤ ḡ₂` on `[-U₁, U₂]` for constants `ḡ₁ < 0 < ḡ₂` (Assumption 2.2).
3. **Controlled debt-to-GDP process (`debtRatio`)**: explicit exponential representation
   `X_t^{u, x} = x * exp (∫_0^t (r - g(u_s) - u_s) ds - ½ σ² t + σ W_t)` (`\eqref{solexpl}`),
   positivity, linearity and monotonicity in initial condition `x`, and reduction to
   `geometricBrownianMotion` under constant or zero control (`\eqref{solexpl0}`).
4. **Pathwise and moment bounds (`debtRatio_rpow_ge`, `debtRatio_rpow_le`,
   `integral_debtRatio_rpow_le`)**: verification that `𝔼[(X_t^{u, x})^m] ≤ x^m exp(λ_m t)` where
   `λ_m = m (r - ḡ₁ + U₁) + ½ m (m - 1) σ²` (`\eqref{eq:bounds}`, `\eqref{eq:expectation_bound}`,
   `\eqref{eq:lambda_def}`), as well as divergence `𝔼[X_t^{0, x}] → +∞` when `r > g(0)`.

## Main declarations

* `Papers.arxiv_2512_15296.IsAdmissiblePolicy`,
  `Papers.arxiv_2512_15296.isAdmissiblePolicy_iff`
* `Papers.arxiv_2512_15296.IsBoundedGrowthRate`,
  `Papers.arxiv_2512_15296.isBoundedGrowthRate_iff`
* `Papers.arxiv_2512_15296.debtRatio`, `Papers.arxiv_2512_15296.debtRatio_def`,
  `Papers.arxiv_2512_15296.debtRatio_apply`, `Papers.arxiv_2512_15296.debtRatio_pos`
* `Papers.arxiv_2512_15296.growthRateUpperBound`,
  `Papers.arxiv_2512_15296.growthRateUpperBound_def`
* `Papers.arxiv_2512_15296.debtRatio_rpow_ge`, `Papers.arxiv_2512_15296.debtRatio_rpow_le`,
  `Papers.arxiv_2512_15296.integral_debtRatio_rpow_le`
* `Papers.arxiv_2512_15296.uncontrolled_debtRatio_expectation_tendsto_atTop`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Definition 2.1 (`\label{Admissible}`, lines 259–261): `IsAdmissiblePolicy`.
  * Assumption 2.2 (`\label{Ass1}`, lines 271–278): `IsBoundedGrowthRate`.
  * Eq. `\eqref{solexpl}` (line 285): `debtRatio`.
  * Eq. `\eqref{solexpl0}` and divergence remark (lines 289–293):
    `debtRatio_zero_control_eq_gbm`, `uncontrolled_debtRatio_expectation_tendsto_atTop`.
  * Eq. `\eqref{eq:bounds}`, `\eqref{eq:expectation_bound}`, `\eqref{eq:lambda_def}`
    (lines 296–312): `growthRateUpperBound`, `debtRatio_rpow_ge`, `debtRatio_rpow_le`,
    `integral_debtRatio_rpow_le`.

## Formalization notes

* In Eq. `\eqref{eq:bounds}` (line 299) of `arXiv:2512.15296v1`, the upper exponent prints `R`
  instead of the constant real interest rate `r` used in Eq. `\eqref{SDE1}` (line 229) and
  Eq. `\eqref{eq:lambda_def}` (line 310); `debtRatio_rpow_le` uses `r`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Admissible fiscal policies and GDP growth bounds -/

/-- Definition 2.1: An admissible fiscal policy `u : ℝ≥0 → Ω → ℝ` is an
`𝔽`-predictable process taking values in `[-U₁, U₂]` everywhere. -/
@[expose] def IsAdmissiblePolicy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (U₁ U₂ : ℝ) (u : ℝ≥0 → Ω → ℝ) : Prop :=
  IsStronglyPredictable ℱ u ∧ ∀ t ω, u t ω ∈ Icc (-U₁) U₂

/-- Characterization of `IsAdmissiblePolicy`. -/
@[simp]
theorem isAdmissiblePolicy_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {U₁ U₂ : ℝ} {u : ℝ≥0 → Ω → ℝ} :
    IsAdmissiblePolicy ℱ U₁ U₂ u ↔
      IsStronglyPredictable ℱ u ∧ ∀ t ω, u t ω ∈ Icc (-U₁) U₂ :=
  Iff.rfl

/-- Every constant control `c ∈ [-U₁, U₂]` is an admissible fiscal policy. -/
theorem isAdmissiblePolicy_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {U₁ U₂ c : ℝ} (hc : c ∈ Icc (-U₁) U₂) :
    IsAdmissiblePolicy ℱ U₁ U₂ (fun _ _ ↦ c) :=
  ⟨stronglyMeasurable_const, fun _ _ ↦ hc⟩

/-- When `U₁ > 0` and `U₂ > 0`, the null fiscal intervention `u ≡ 0` is admissible. -/
theorem isAdmissiblePolicy_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {U₁ U₂ : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) :
    IsAdmissiblePolicy ℱ U₁ U₂ 0 :=
  isAdmissiblePolicy_const ℱ ⟨neg_nonpos.mpr hU₁.le, hU₂.le⟩

/-- Assumption 2.2: The GDP growth rate `g : ℝ → ℝ` is measurable and bounded on
`[-U₁, U₂]` by constants `ḡ₁ < 0 < ḡ₂`. -/
@[expose] def IsBoundedGrowthRate (U₁ U₂ : ℝ) (g : ℝ → ℝ) (gBar₁ gBar₂ : ℝ) : Prop :=
  Measurable g ∧ gBar₁ < 0 ∧ 0 < gBar₂ ∧ ∀ u ∈ Icc (-U₁) U₂, g u ∈ Icc gBar₁ gBar₂

/-- Characterization of `IsBoundedGrowthRate`. -/
@[simp]
theorem isBoundedGrowthRate_iff {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} :
    IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂ ↔
      Measurable g ∧ gBar₁ < 0 ∧ 0 < gBar₂ ∧ ∀ u ∈ Icc (-U₁) U₂, g u ∈ Icc gBar₁ gBar₂ :=
  Iff.rfl

/-! ### 2. Explicit debt-to-GDP process and pathwise properties -/

/-- Explicit solution `\eqref{solexpl}` of the controlled debt-to-GDP stochastic differential
equation `dX_t^{x, u} = X_t^{x, u} [(r - g(u_t) - u_t) dt + σ dW_t]`, `X_0^{x, u} = x`. -/
@[expose] def debtRatio {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ) (x : ℝ)
    (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x * Real.exp ((∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) -
    (1 / 2) * σ ^ 2 * t + σ * W t ω)

/-- Unfolding lemma for `debtRatio`. -/
theorem debtRatio_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ) (x : ℝ)
    (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g x u t ω =
      x * Real.exp ((∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) -
        (1 / 2) * σ ^ 2 * t + σ * W t ω) :=
  rfl

/-- Pointwise evaluation lemma for `debtRatio`. -/
@[simp]
theorem debtRatio_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ) (x : ℝ)
    (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g x u t ω =
      x * Real.exp ((∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) -
        (1 / 2) * σ ^ 2 * t + σ * W t ω) :=
  rfl

/-- If `W 0 ω = 0`, then `debtRatio` starts at `x` at time `t = 0`. -/
theorem debtRatio_zero_time {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hW0 : W 0 ω = 0)
    (r σ : ℝ) (g : ℝ → ℝ) (x : ℝ) (u : ℝ≥0 → Ω → ℝ) :
    debtRatio W r σ g x u 0 ω = x := by
  simp [hW0]

/-- For positive initial debt-to-GDP `x > 0`, `debtRatio` remains strictly positive everywhere. -/
theorem debtRatio_pos {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x)
    (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < debtRatio W r σ g x u t ω := by
  rw [debtRatio_def]
  exact mul_pos hx (Real.exp_pos _)

/-- Linearity of `debtRatio` in the initial condition `x`. -/
theorem debtRatio_linear_in_init {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ)
    (x₁ x₂ a b : ℝ) (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g (a * x₁ + b * x₂) u t ω =
      a * debtRatio W r σ g x₁ u t ω + b * debtRatio W r σ g x₂ u t ω := by
  simp only [debtRatio_def]
  ring

/-- Monotonicity of `debtRatio` in the initial condition `x`. -/
theorem debtRatio_mono_in_init {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (u : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g x₁ u t ω ≤ debtRatio W r σ g x₂ u t ω := by
  simp only [debtRatio_def]
  exact mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)

/-- Under a constant fiscal control `u ≡ c`, `debtRatio` equals `geometricBrownianMotion` with
drift `r - g c - c` and volatility `σ`. -/
theorem debtRatio_const_control_eq_gbm {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ)
    (x c : ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g x (fun _ _ ↦ c) t ω =
      geometricBrownianMotion x (r - g c - c) σ W t ω := by
  rw [debtRatio_def, geometricBrownianMotion_def, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
  congr 1
  ring_nf

/-- Equation `\eqref{solexpl0}`: Under zero fiscal intervention `u ≡ 0`, `debtRatio` reduces to
`geometricBrownianMotion x (r - g 0) σ W`. -/
theorem debtRatio_zero_control_eq_gbm {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (r σ : ℝ) (g : ℝ → ℝ)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    debtRatio W r σ g x 0 t ω = geometricBrownianMotion x (r - g 0) σ W t ω := by
  have h := debtRatio_const_control_eq_gbm W r σ g x 0 t ω
  simpa using h

/-- When `r > g 0` and `x > 0`, the expected uncontrolled debt-to-GDP ratio `𝔼[X_t^{0, x}]`
diverges to `+∞` as `t → +∞` (Section 2, line 292). -/
theorem uncontrolled_debtRatio_expectation_tendsto_atTop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {r σ : ℝ} {g : ℝ → ℝ} (hrg : g 0 < r) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, debtRatio W r σ g x 0 t ω ∂P) atTop atTop := by
  have heq : (fun t : ℝ≥0 ↦ ∫ ω, debtRatio W r σ g x 0 t ω ∂P) =
      fun t : ℝ≥0 ↦ x * Real.exp ((r - g 0) * (t : ℝ)) := by
    ext t
    simp_rw [debtRatio_zero_control_eq_gbm]
    exact hW.integral_geometricBrownianMotion x (r - g 0) σ t
  rw [heq]
  have h1 : Tendsto (fun t : ℝ≥0 ↦ (r - g 0) * (t : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.mpr hrg) (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  exact Tendsto.const_mul_atTop hx (Real.tendsto_exp_atTop.comp h1)

/-! ### 3. Pathwise and `m`-th moment bounds -/

/-- Critical discount threshold `λ_m = m (r - ḡ₁ + U₁) + ½ m (m - 1) σ²`
(`\eqref{eq:lambda_def}`). -/
@[expose] def growthRateUpperBound (r σ U₁ gBar₁ m : ℝ) : ℝ :=
  m * (r - gBar₁ + U₁) + (1 / 2) * m * (m - 1) * σ ^ 2

/-- Unfolding lemma for `growthRateUpperBound`. -/
theorem growthRateUpperBound_def (r σ U₁ gBar₁ m : ℝ) :
    growthRateUpperBound r σ U₁ gBar₁ m =
      m * (r - gBar₁ + U₁) + (1 / 2) * m * (m - 1) * σ ^ 2 :=
  rfl

/-- Drift integral bounds for any admissible policy `u ∈ 𝒰` under Assumption 2.2:
`-(ḡ₂ + U₂) t ≤ ∫_0^t (r - g(u_s) - u_s) ds ≤ (r - ḡ₁ + U₁) t` (when `r ≥ 0`). -/
theorem drift_integral_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {U₁ U₂ : ℝ} {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) {r : ℝ} (hr : 0 ≤ r) (t : ℝ≥0) (ω : Ω) :
    -(gBar₂ + U₂) * (t : ℝ) ≤
      (∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) ∧
    (∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) ≤
      (r - gBar₁ + U₁) * (t : ℝ) := by
  have hum : Measurable (fun s : ℝ ↦ u s.toNNReal ω) :=
    ((hu.1.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).comp measurable_real_toNNReal
  have hgm : Measurable (fun s : ℝ ↦ g (u s.toNNReal ω)) := hg.1.comp hum
  have hint_fn : Measurable (fun s : ℝ ↦ r - g (u s.toNNReal ω) - u s.toNNReal ω) :=
    (measurable_const.sub hgm).sub hum
  have hbdd : ∀ s : ℝ, |r - g (u s.toNNReal ω) - u s.toNNReal ω| ≤
      |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂| := by
    intro s
    have hus := hu.2 s.toNNReal ω
    have hgs := hg.2.2.2 _ hus
    have habs_g : |g (u s.toNNReal ω)| ≤ max |gBar₁| |gBar₂| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le gBar₁, hgs.1, le_max_left |gBar₁| |gBar₂|],
        hgs.2.trans ((le_abs_self gBar₂).trans (le_max_right _ _))⟩
    have habs_u : |u s.toNNReal ω| ≤ max |(-U₁)| |U₂| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (-U₁), hus.1, le_max_left |(-U₁)| |U₂|],
        hus.2.trans ((le_abs_self U₂).trans (le_max_right _ _))⟩
    calc |r - g (u s.toNNReal ω) - u s.toNNReal ω|
        ≤ |r - g (u s.toNNReal ω)| + |u s.toNNReal ω| := abs_sub _ _
      _ ≤ |r| + |g (u s.toNNReal ω)| + |u s.toNNReal ω| := by
          linarith [abs_sub r (g (u s.toNNReal ω))]
      _ ≤ |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂| := by linarith
  have hint : IntegrableOn (fun s : ℝ ↦ r - g (u s.toNNReal ω) - u s.toNNReal ω)
      (Ioc (0 : ℝ) t) := by
    refine Integrable.mono'
      (integrableOn_const (C := |r| + max |gBar₁| |gBar₂| + max |(-U₁)| |U₂|) (by simp))
      hint_fn.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hbdd s)
  have hmeas_set : MeasurableSet (Ioc (0 : ℝ) (t : ℝ)) := measurableSet_Ioc
  have hvol : (volume.real (Ioc (0 : ℝ) (t : ℝ))) = (t : ℝ) := by
    rw [Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
  constructor
  · calc -(gBar₂ + U₂) * (t : ℝ)
        = ∫ _ in Ioc (0 : ℝ) t, -(gBar₂ + U₂) := by
          rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
      _ ≤ ∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω) := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint hmeas_set fun s _ ↦ ?_
          have hus := hu.2 s.toNNReal ω
          have hgs := hg.2.2.2 _ hus
          linarith [hus.2, hgs.2]
  · calc (∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω))
        ≤ ∫ _ in Ioc (0 : ℝ) t, (r - gBar₁ + U₁) := by
          refine setIntegral_mono_on hint (integrableOn_const (by simp)) hmeas_set fun s _ ↦ ?_
          have hus := hu.2 s.toNNReal ω
          have hgs := hg.2.2.2 _ hus
          linarith [hus.1, hgs.1]
      _ = (r - gBar₁ + U₁) * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]

/-- Pathwise lower bound in Eq. `\eqref{eq:bounds}`: for `m > 0`, `x > 0`, and `r ≥ 0`,
`x^m exp(-m (ḡ₂ + U₂) t - ½ m σ² t + m σ W_t) ≤ (X_t^{u, x})^m`. -/
theorem debtRatio_rpow_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {m : ℝ} (hm : 0 < m) (t : ℝ≥0) (ω : Ω) :
    x ^ m * Real.exp (-m * (gBar₂ + U₂) * (t : ℝ) - (1 / 2) * m * σ ^ 2 * (t : ℝ) +
      m * σ * W t ω) ≤
      (debtRatio W r σ g x u t ω) ^ m := by
  rw [debtRatio_def, Real.mul_rpow hx.le (Real.exp_nonneg _), ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx.le m)
  have hlow := (drift_integral_bounds hg hu hr t ω).1
  nlinarith

/-- Pathwise upper bound in Eq. `\eqref{eq:bounds}`: for `m > 0`, `x > 0`, and `r ≥ 0`,
`(X_t^{u, x})^m ≤ x^m exp(m (r - ḡ₁ + U₁) t - ½ m σ² t + m σ W_t)`. -/
theorem debtRatio_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (W : ℝ≥0 → Ω → ℝ) {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r)
    {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ} (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂)
    {x : ℝ} (hx : 0 < x) {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u)
    {m : ℝ} (hm : 0 < m) (t : ℝ≥0) (ω : Ω) :
    (debtRatio W r σ g x u t ω) ^ m ≤
      x ^ m * Real.exp (m * (r - gBar₁ + U₁) * (t : ℝ) - (1 / 2) * m * σ ^ 2 * (t : ℝ) +
        m * σ * W t ω) := by
  rw [debtRatio_def, Real.mul_rpow hx.le (Real.exp_nonneg _), ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx.le m)
  have hup := (drift_integral_bounds hg hu hr t ω).2
  nlinarith

/-- Rewriting the upper envelope of `(X_t^{u, x})^m` in terms of `growthRateUpperBound` and
`exponentialMartingale (m * σ) W`. -/
theorem upper_envelope_eq_exp_mul_exponentialMartingale {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (r σ U₁ gBar₁ x m : ℝ) (t : ℝ≥0) (ω : Ω) :
    x ^ m * Real.exp (m * (r - gBar₁ + U₁) * (t : ℝ) - (1 / 2) * m * σ ^ 2 * (t : ℝ) +
      m * σ * W t ω) =
      x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) *
        exponentialMartingale (m * σ) W t ω := by
  rw [growthRateUpperBound_def, exponentialMartingale_def, mul_assoc (x ^ m), ← Real.exp_add]
  congr 2
  ring

/-- Measurability of `ω ↦ debtRatio W r σ g x u t ω` for an admissible control `u`. -/
theorem stronglyMeasurable_debtRatio {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (r σ : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (x : ℝ) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyPredictable ℱ u) (t : ℝ≥0) :
    StronglyMeasurable (fun ω ↦ debtRatio W r σ g x u t ω) := by
  have hu_prod : Measurable (Function.uncurry u) :=
    (hu.mono ℱ.predictable_le_prod).measurable
  have hjoint : Measurable (fun p : ℝ × Ω ↦ r - g (u p.1.toNNReal p.2) - u p.1.toNNReal p.2) := by
    have hp : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
      measurable_real_toNNReal.comp measurable_fst |>.prodMk measurable_snd
    have hu' : Measurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) := hu_prod.comp hp
    exact (measurable_const.sub (hg.comp hu')).sub hu'
  have hint_meas : StronglyMeasurable
      (fun ω ↦ ∫ s in Ioc (0 : ℝ) t, (r - g (u s.toNNReal ω) - u s.toNNReal ω)) :=
    StronglyMeasurable.integral_prod_left hjoint.stronglyMeasurable
  have hW_meas : StronglyMeasurable (fun ω ↦ W t ω) :=
    Measurable.stronglyMeasurable ((hW.adapted t).mono (ℱ.le t) le_rfl)
  unfold debtRatio
  exact stronglyMeasurable_const.mul
    (Real.continuous_exp.comp_stronglyMeasurable
      ((hint_meas.sub stronglyMeasurable_const).add (stronglyMeasurable_const.mul hW_meas)))

/-- Integrability of `ω ↦ (debtRatio W r σ g x u t ω) ^ m` at any time `t : ℝ≥0`. -/
theorem integrable_debtRatio_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂) {x : ℝ} (hx : 0 < x)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) {m : ℝ} (hm : 0 < m) (t : ℝ≥0) :
    Integrable (fun ω ↦ (debtRatio W r σ g x u t ω) ^ m) P := by
  have hdom_int : Integrable (fun ω ↦
      x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) *
        exponentialMartingale (m * σ) W t ω) P :=
    (hW.integrable_exponentialMartingale (m * σ) t).const_mul _
  refine hdom_int.mono'
    ((stronglyMeasurable_debtRatio hW r σ hg.1 x hu.1 t).measurable.pow_const
      m).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (debtRatio_pos W r σ g hx u t ω).le m),
    ← upper_envelope_eq_exp_mul_exponentialMartingale]
  exact debtRatio_rpow_le W hr hg hx hu hm t ω

/-- Equation `\eqref{eq:expectation_bound}`: For any admissible strategy `u ∈ 𝒰`, `x > 0`,
`m > 0`, and `t ≥ 0`,
`𝔼[(X_t^{u, x})^m] ≤ x^m exp(λ_m t)`. -/
theorem integral_debtRatio_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    {r σ U₁ U₂ : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} {gBar₁ gBar₂ : ℝ}
    (hg : IsBoundedGrowthRate U₁ U₂ g gBar₁ gBar₂) {x : ℝ} (hx : 0 < x)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsAdmissiblePolicy ℱ U₁ U₂ u) {m : ℝ} (hm : 0 < m) (t : ℝ≥0) :
    ∫ ω, (debtRatio W r σ g x u t ω) ^ m ∂P ≤
      x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) := by
  have hdom_int : Integrable (fun ω ↦
      x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) *
        exponentialMartingale (m * σ) W t ω) P :=
    (hW.integrable_exponentialMartingale (m * σ) t).const_mul _
  calc ∫ ω, (debtRatio W r σ g x u t ω) ^ m ∂P
      ≤ ∫ ω, x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) *
          exponentialMartingale (m * σ) W t ω ∂P := by
        refine integral_mono (integrable_debtRatio_rpow hW hr hg hx hu hm t) hdom_int fun ω ↦ ?_
        rw [← upper_envelope_eq_exp_mul_exponentialMartingale]
        exact debtRatio_rpow_le W hr hg hx hu hm t ω
    _ = x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) *
          ∫ ω, exponentialMartingale (m * σ) W t ω ∂P := integral_const_mul _ _
    _ = x ^ m * Real.exp (growthRateUpperBound r σ U₁ gBar₁ m * (t : ℝ)) := by
        rw [hW.integral_exponentialMartingale (m * σ) t, mul_one]

end Papers.arxiv_2512_15296
