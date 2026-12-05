module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Composite Binary Hypothesis Testing under the Neyman–Pearson Framework: Core Definitions

This module defines the statistical carriers, structural hypotheses, generalized Bayes and
threshold decision rules, behavioral utility classes, composite Neyman–Pearson optimality
predicates, and single-parameter exponential family models formalized across this development
under standard Lean axioms:

1. **Parametric density models, observation distributions, power functions, and power sets**:
   `IsDensityFamily`, `obsMeasure`, `alwaysAcceptRule`, `alwaysRejectRule`, `constDecisionRule`,
   `powerFun`, `powerSet`, and `powerSetContinuous`, linked directly to
   `ProbabilityTheory.IsRandomizedTest` and `ProbabilityTheory.testPower`.
2. **Total-variation continuity, generalized Bayes rules, and signed-measure support points**:
   `HasTVContinuousMutuallyAbsCont`, `genBayesRule`, `genBayesBoundary`, and
   `IsSupportPointSignedMeasure`.
3. **Behavioral power utilities, Tversky–Kahneman prospect weighting, and threshold rules**:
   `IsRegularUtility`, `HasPosDerivOnOpenUnit`, `prospectWeight` (with smoothness for all $v > 0$,
   an explicit counterexample to strict positivity of the derivative at $v = 1/5$, and the sharp
   necessary and sufficient characterization $(1 - v)^{2 - v} < v^{1 - 2v}$ for $0 < v < 1$),
   `weightedAltDensity`, `integratedNullDensity`, `thresholdDensityRule`, `twoSidedStatRule`,
   `detTwoSidedStatRule`, `IsOptimalSimpleNull`, `IsOptimalCompositeAvg`, and
   `IsOptimalCompositeSup`.
4. **Single-parameter exponential families**: `expFamilyDomain`, `expFamilyNormConst`, and
   `expFamilyDensity`, together with convexity of the natural parameter domain and positivity of
   the normalizing constant.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{sec:Pre}` — `IsDensityFamily`, `obsMeasure`, `alwaysAcceptRule`, `alwaysRejectRule`,
  `constDecisionRule`, `powerFun`, `powerSet`, `powerSetContinuous`
- `\label{assumption:continuity}` — `HasTVContinuousMutuallyAbsCont`
- `\label{def:optimal_rule}`, `\label{def:zero_prob}` — `genBayesRule`, `genBayesBoundary`
- `\label{app:proof_general_case}` — `IsSupportPointSignedMeasure`
- `\label{assumption_g_differentiable}`, `\label{assumption_g_increasing}` —
  `IsRegularUtility`, `HasPosDerivOnOpenUnit`, `prospectWeight`
- `\label{def:two_sided_prob}`, `\label{def:optimal_rule_Ty}` — `IsOptimalSimpleNull`,
  `weightedAltDensity`, `thresholdDensityRule`, `twoSidedStatRule`, `detTwoSidedStatRule`
- `\label{def:exponential_family}` — `expFamilyDomain`, `expFamilyNormConst`, `expFamilyDensity`
- `\label{def:two_sided_prob_composite}` — `integratedNullDensity`, `IsOptimalCompositeAvg`
- `\label{def:composite_null_sup}` — `IsOptimalCompositeSup`

## Formalization Notes

In Section IV (`arXiv:2505.17851v1`, lines 292–304), the prose states that the prospect-theory
weighting function $\omega_v(t) = t^v / (t^v + (1 - t)^v)^{1 / v}$ with $v > 0$ satisfies strict
positivity of $\omega_v'(t)$ on $(0, 1)$. While `IsRegularUtility (prospectWeight v)` holds for
every $v > 0$, strict positivity of the derivative fails for $0 < v \le v_0 \approx 0.279095$:
`deriv_prospectWeight_one_fifth_neg` and `not_hasPosDerivOnOpenUnit_prospectWeight_one_fifth`
exhibit $\omega_{1/5}'(1/21) < 0$, and `hasPosDerivOnOpenUnit_prospectWeight_iff` establishes the
exact characterization `1 ≤ v ∨ (1 - v) ^ (2 - v) < v ^ (1 - 2 * v)` (in particular holding for
all $v \ge 1/2$, including $v = 0.69$ used in the numerical examples).
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Parametric Density Model, Power Functions & Power Set -/

/-- A jointly measurable family of nonnegative probability densities `f θ` with respect to `μ`. -/
def IsDensityFamily {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ (∀ θ y, 0 ≤ f θ y) ∧ ∀ θ, ∫ y, f θ y ∂μ = 1

/-- Definitional unfolding of `IsDensityFamily`. -/
theorem isDensityFamily_def {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) :
    IsDensityFamily μ f =
      (Measurable (Function.uncurry f) ∧ (∀ θ y, 0 ≤ f θ y) ∧ ∀ θ, ∫ y, f θ y ∂μ = 1) := (rfl)

/-- Characterization of `IsDensityFamily`. -/
@[simp, grind =] theorem isDensityFamily_iff {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} :
    IsDensityFamily μ f ↔
      Measurable (Function.uncurry f) ∧ (∀ θ y, 0 ≤ f θ y) ∧ ∀ θ, ∫ y, f θ y ∂μ = 1 := (Iff.rfl)

/-- Joint measurability of `Function.uncurry f` for a density family. -/
theorem IsDensityFamily.measurable_uncurry {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) :
    Measurable (Function.uncurry f) := hf.1

/-- Pointwise measurability of each density `f θ`. -/
theorem IsDensityFamily.measurable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (θ : Θ) :
    Measurable (f θ) := hf.1.of_uncurry_left

/-- Nonnegativity of a density family `f θ y`. -/
theorem IsDensityFamily.nonneg {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (θ : Θ) (y : Y) :
    0 ≤ f θ y := hf.2.1 θ y

/-- Unit total integral of each density `f θ` with respect to `μ`. -/
theorem IsDensityFamily.integral_eq_one {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (θ : Θ) :
    ∫ y, f θ y ∂μ = 1 := hf.2.2 θ

/-- Bochner integrability of each density `f θ` with respect to `μ`. -/
theorem IsDensityFamily.integrable {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) (θ : Θ) :
    Integrable (f θ) μ := integrable_of_integral_eq_one (hf.integral_eq_one θ)

/-- Observation distribution `μ_θ` with density `f θ` relative to `μ`. -/
noncomputable def obsMeasure {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (θ : Θ) : Measure Y :=
  μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y))

/-- Unapplied definitional equality for `obsMeasure`. -/
theorem obsMeasure_def {Θ Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Θ → Y → ℝ) :
    obsMeasure μ f = fun θ ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y)) := (rfl)

/-- Evaluation of `obsMeasure`. -/
@[simp, grind =] theorem obsMeasure_apply {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (θ : Θ) :
    obsMeasure μ f θ = μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y)) := (rfl)

/-- Each observation distribution `obsMeasure μ f θ` of a density family is a probability
measure. -/
theorem IsDensityFamily.isProbabilityMeasure_obsMeasure {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (θ : Θ) : IsProbabilityMeasure (obsMeasure μ f θ) := by
  rw [obsMeasure_apply, isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hf.integrable θ)
      (Filter.Eventually.of_forall (hf.nonneg θ)),
    hf.integral_eq_one θ, ENNReal.ofReal_one]

/-- The decision rule `δ̄₀` that always accepts the null hypothesis (`δ(y) = 0`). -/
def alwaysAcceptRule {Y : Type*} : Y → ℝ := fun _ ↦ 0

/-- Unapplied definitional equality for `alwaysAcceptRule`. -/
theorem alwaysAcceptRule_def {Y : Type*} : (alwaysAcceptRule : Y → ℝ) = fun _ ↦ 0 := (rfl)

/-- Pointwise evaluation of `alwaysAcceptRule`. -/
@[simp, grind =] theorem alwaysAcceptRule_apply {Y : Type*} (y : Y) :
    alwaysAcceptRule y = 0 := (rfl)

/-- `alwaysAcceptRule` is a valid randomized test. -/
theorem isRandomizedTest_alwaysAcceptRule {Y : Type*} [MeasurableSpace Y] :
    IsRandomizedTest (alwaysAcceptRule : Y → ℝ) := isRandomizedTest_const ⟨le_rfl, zero_le_one⟩

/-- The decision rule `δ̄₁` that always rejects the null hypothesis (`δ(y) = 1`). -/
def alwaysRejectRule {Y : Type*} : Y → ℝ := fun _ ↦ 1

/-- Unapplied definitional equality for `alwaysRejectRule`. -/
theorem alwaysRejectRule_def {Y : Type*} : (alwaysRejectRule : Y → ℝ) = fun _ ↦ 1 := (rfl)

/-- Pointwise evaluation of `alwaysRejectRule`. -/
@[simp, grind =] theorem alwaysRejectRule_apply {Y : Type*} (y : Y) :
    alwaysRejectRule y = 1 := (rfl)

/-- `alwaysRejectRule` is a valid randomized test. -/
theorem isRandomizedTest_alwaysRejectRule {Y : Type*} [MeasurableSpace Y] :
    IsRandomizedTest (alwaysRejectRule : Y → ℝ) := isRandomizedTest_const ⟨zero_le_one, le_rfl⟩

/-- The constant decision rule rejecting with fixed probability `c`. -/
def constDecisionRule {Y : Type*} (c : ℝ) : Y → ℝ := fun _ ↦ c

/-- Unapplied definitional equality for `constDecisionRule`. -/
theorem constDecisionRule_def {Y : Type*} (c : ℝ) :
    (constDecisionRule c : Y → ℝ) = fun _ ↦ c := (rfl)

/-- Pointwise evaluation of `constDecisionRule`. -/
@[simp, grind =] theorem constDecisionRule_apply {Y : Type*} (c : ℝ) (y : Y) :
    constDecisionRule c y = c := (rfl)

/-- `constDecisionRule c` is a valid randomized test whenever `c ∈ [0, 1]`. -/
theorem isRandomizedTest_constDecisionRule {Y : Type*} [MeasurableSpace Y]
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : IsRandomizedTest (constDecisionRule c : Y → ℝ) :=
  isRandomizedTest_const hc

/-- Convex combinations of randomized tests remain randomized tests. -/
theorem isRandomizedTest_affine_comb {Y : Type*} [MeasurableSpace Y]
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {δ₁ δ₂ : Y → ℝ}
    (hδ₁ : IsRandomizedTest δ₁) (hδ₂ : IsRandomizedTest δ₂) :
    IsRandomizedTest (fun y ↦ α * δ₁ y + (1 - α) * δ₂ y) := by
  rw [isRandomizedTest_iff]
  refine ⟨(hδ₁.measurable.const_mul α).add (hδ₂.measurable.const_mul (1 - α)), fun y ↦ ⟨?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg hα.1 (hδ₁.nonneg y))
      (mul_nonneg (sub_nonneg.mpr hα.2) (hδ₂.nonneg y))
  · calc α * δ₁ y + (1 - α) * δ₂ y
      _ ≤ α * 1 + (1 - α) * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (hδ₁.le_one y) hα.1)
          (mul_le_mul_of_nonneg_left (hδ₂.le_one y) (sub_nonneg.mpr hα.2))
      _ = 1 := by ring

/-- Power function `p(θ; δ) = ∫ δ(y) f_θ(y) dμ(y)` of a decision rule `δ` at parameter `θ`. -/
noncomputable def powerFun {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (δ : Y → ℝ) (θ : Θ) : ℝ :=
  ∫ y, δ y * f θ y ∂μ

/-- Unapplied definitional equality for `powerFun`. -/
theorem powerFun_def {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (δ : Y → ℝ) :
    powerFun μ f δ = fun θ ↦ ∫ y, δ y * f θ y ∂μ := (rfl)

/-- Evaluation of `powerFun`. -/
@[simp, grind =] theorem powerFun_apply {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (δ : Y → ℝ) (θ : Θ) :
    powerFun μ f δ θ = ∫ y, δ y * f θ y ∂μ := (rfl)

/-- Bridge equating `powerFun` with `ProbabilityTheory.testPower` under `obsMeasure`. -/
theorem IsDensityFamily.powerFun_eq_testPower {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (δ : Y → ℝ) (θ : Θ) :
    powerFun μ f δ θ = testPower δ (obsMeasure μ f θ) :=
  (testPower_withDensity_ofReal μ (hf.measurable θ) (hf.nonneg θ) δ).symm

/-- The power of `alwaysAcceptRule` vanishes at every parameter. -/
theorem powerFun_alwaysAcceptRule {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (θ : Θ) : powerFun μ f alwaysAcceptRule θ = 0 := by
  simp [powerFun_apply]

/-- The power function of `alwaysAcceptRule` is identically zero. -/
@[simp] theorem powerFun_alwaysAcceptRule_eq_zero {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) : powerFun μ f alwaysAcceptRule = 0 := by
  ext θ; simp

/-- The power of `alwaysRejectRule` equals `1` for any density family. -/
theorem IsDensityFamily.powerFun_alwaysRejectRule {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (θ : Θ) : powerFun μ f alwaysRejectRule θ = 1 := by
  simp [powerFun_apply, hf.integral_eq_one θ]

/-- The power of `constDecisionRule c` equals `c` for any density family. -/
theorem IsDensityFamily.powerFun_constDecisionRule {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (c : ℝ) (θ : Θ) :
    powerFun μ f (constDecisionRule c) θ = c := by
  simp [powerFun_apply, integral_const_mul, hf.integral_eq_one θ]

/-- Product integrability of `y ↦ δ y * f θ y` for any randomized test `δ`. -/
theorem IsDensityFamily.integrable_mul_of_isRandomizedTest {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (θ : Θ) :
    Integrable (fun y ↦ δ y * f θ y) μ := by
  refine (hf.integrable θ).mono' (hδ.measurable.mul (hf.measurable θ)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hδ.nonneg y) (hf.nonneg θ y))]
    exact mul_le_of_le_one_left (hf.nonneg θ y) (hδ.le_one y)

/-- Nonnegativity of the power function of a randomized test. -/
theorem IsDensityFamily.powerFun_nonneg {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (θ : Θ) :
    0 ≤ powerFun μ f δ θ := by
  rw [hf.powerFun_eq_testPower]; exact hδ.testPower_nonneg _

/-- Upper bound `powerFun μ f δ θ ≤ 1` for a randomized test. -/
theorem IsDensityFamily.powerFun_le_one {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (θ : Θ) :
    powerFun μ f δ θ ≤ 1 := by
  let _ := hf.isProbabilityMeasure_obsMeasure θ
  rw [hf.powerFun_eq_testPower]; exact hδ.testPower_le_one _

/-- Membership `powerFun μ f δ θ ∈ [0, 1]` for a randomized test. -/
theorem IsDensityFamily.powerFun_mem_Icc {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ) (θ : Θ) :
    powerFun μ f δ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨hf.powerFun_nonneg hδ θ, hf.powerFun_le_one hδ θ⟩

/-- Affine linearity of `powerFun` on combinations of randomized tests. -/
theorem IsDensityFamily.powerFun_affine_comb {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (α : ℝ) {δ₁ δ₂ : Y → ℝ}
    (hδ₁ : IsRandomizedTest δ₁) (hδ₂ : IsRandomizedTest δ₂) (θ : Θ) :
    powerFun μ f (fun y ↦ α * δ₁ y + (1 - α) * δ₂ y) θ =
      α * powerFun μ f δ₁ θ + (1 - α) * powerFun μ f δ₂ θ := by
  have h1 := (hf.integrable_mul_of_isRandomizedTest hδ₁ θ).const_mul α
  have h2 := (hf.integrable_mul_of_isRandomizedTest hδ₂ θ).const_mul (1 - α)
  simp only [powerFun_apply]
  have heq : (fun y ↦ (α * δ₁ y + (1 - α) * δ₂ y) * f θ y) =
      fun y ↦ α * (δ₁ y * f θ y) + (1 - α) * (δ₂ y * f θ y) := by ext y; ring
  rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- Almost-everywhere congruence of decision rules preserves `powerFun`. -/
theorem powerFun_congr_ae {Θ Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} {δ₁ δ₂ : Y → ℝ} (h : δ₁ =ᵐ[μ] δ₂) :
    powerFun μ f δ₁ = powerFun μ f δ₂ := by
  ext θ; exact integral_congr_ae (h.mono fun y hy ↦ by simp [hy])

/-- Measurability of `θ ↦ powerFun μ f δ θ` when `μ` is `σ`-finite and `δ` is measurable. -/
theorem IsDensityFamily.measurable_powerFun {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {f : Θ → Y → ℝ} (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : Measurable δ) :
    Measurable (powerFun μ f δ) :=
  ((hδ.comp measurable_snd).mul hf.measurable_uncurry).stronglyMeasurable.integral_prod_right
    |>.measurable

/-- Set `𝒫` of all realizable power functions `Θ → ℝ` generated by randomized tests. -/
def powerSet {Θ Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) : Set (Θ → ℝ) :=
  {p | ∃ δ, IsRandomizedTest δ ∧ p = powerFun μ f δ}

/-- Definitional unfolding of `powerSet`. -/
theorem powerSet_def {Θ Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (f : Θ → Y → ℝ) :
    powerSet μ f = {p | ∃ δ, IsRandomizedTest δ ∧ p = powerFun μ f δ} := (rfl)

/-- Membership characterization for `powerSet`. -/
@[simp, grind =] theorem mem_powerSet_iff {Θ Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} {p : Θ → ℝ} :
    p ∈ powerSet μ f ↔ ∃ δ, IsRandomizedTest δ ∧ p = powerFun μ f δ := (Iff.rfl)

/-- Set of realizable continuous power functions viewed as a subset of `C(Θ, ℝ)`. -/
def powerSetContinuous {Θ Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) : Set C(Θ, ℝ) :=
  {p | (p : Θ → ℝ) ∈ powerSet μ f}

/-- Definitional unfolding of `powerSetContinuous`. -/
theorem powerSetContinuous_def {Θ Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) :
    powerSetContinuous μ f = {p : C(Θ, ℝ) | (p : Θ → ℝ) ∈ powerSet μ f} := (rfl)

/-- Coercion-level membership equivalence between `powerSetContinuous` and `powerSet`. -/
theorem mem_powerSetContinuous_iff_coe {Θ Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Y]
    {μ : Measure Y} {f : Θ → Y → ℝ} {p : C(Θ, ℝ)} :
    p ∈ powerSetContinuous μ f ↔ (p : Θ → ℝ) ∈ powerSet μ f := (Iff.rfl)

/-- Membership characterization for `powerSetContinuous`. -/
@[simp, grind =] theorem mem_powerSetContinuous_iff {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} {p : C(Θ, ℝ)} :
    p ∈ powerSetContinuous μ f ↔ ∃ δ, IsRandomizedTest δ ∧ (p : Θ → ℝ) = powerFun μ f δ :=
  (Iff.rfl)

/-! ### 2. Total-Variation Continuity, Generalized Bayes Rules & Support Points -/

/-- Sequential `L¹(μ)` (total-variation) continuity of `θ ↦ f θ` paired with mutual absolute
continuity of `obsMeasure μ f θ`. -/
def HasTVContinuousMutuallyAbsCont {Θ Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) : Prop :=
  (∀ (θs : ℕ → Θ) (θ : Θ), Tendsto θs atTop (𝓝 θ) →
    Tendsto (fun n ↦ ∫ y, |f (θs n) y - f θ y| ∂μ) atTop (𝓝 0)) ∧
  ∀ θ θ' : Θ, obsMeasure μ f θ ≪ obsMeasure μ f θ'

/-- Definitional unfolding of `HasTVContinuousMutuallyAbsCont`. -/
theorem hasTVContinuousMutuallyAbsCont_def {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Y] (μ : Measure Y) (f : Θ → Y → ℝ) :
    HasTVContinuousMutuallyAbsCont μ f =
      ((∀ (θs : ℕ → Θ) (θ : Θ), Tendsto θs atTop (𝓝 θ) →
        Tendsto (fun n ↦ ∫ y, |f (θs n) y - f θ y| ∂μ) atTop (𝓝 0)) ∧
      ∀ θ θ' : Θ, obsMeasure μ f θ ≪ obsMeasure μ f θ') := (rfl)

/-- Characterization of `HasTVContinuousMutuallyAbsCont`. -/
@[simp, grind =] theorem hasTVContinuousMutuallyAbsCont_iff {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} :
    HasTVContinuousMutuallyAbsCont μ f ↔
      (∀ (θs : ℕ → Θ) (θ : Θ), Tendsto θs atTop (𝓝 θ) →
        Tendsto (fun n ↦ ∫ y, |f (θs n) y - f θ y| ∂μ) atTop (𝓝 0)) ∧
      ∀ θ θ' : Θ, obsMeasure μ f θ ≪ obsMeasure μ f θ' := (Iff.rfl)

/-- Sequential `L¹(μ)` continuity extracted from `HasTVContinuousMutuallyAbsCont`. -/
theorem HasTVContinuousMutuallyAbsCont.tendsto_l1 {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (h : HasTVContinuousMutuallyAbsCont μ f) {θs : ℕ → Θ} {θ : Θ}
    (hθ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n ↦ ∫ y, |f (θs n) y - f θ y| ∂μ) atTop (𝓝 0) := h.1 θs θ hθ

/-- Mutual absolute continuity extracted from `HasTVContinuousMutuallyAbsCont`. -/
theorem HasTVContinuousMutuallyAbsCont.absCont {Θ Y : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (h : HasTVContinuousMutuallyAbsCont μ f) (θ θ' : Θ) :
    obsMeasure μ f θ ≪ obsMeasure μ f θ' := h.2 θ θ'

/-- Generalized Bayes decision rule comparing integrated likelihoods under `πPos` and `πNeg` with
threshold `c` and tie-breaking randomization `γ`. -/
noncomputable def genBayesRule {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ) (y : Y) : ℝ :=
  if c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos then 1
  else if ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg then γ y
  else 0

/-- Unapplied definitional equality for `genBayesRule`. -/
theorem genBayesRule_def {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ) :
    genBayesRule f πPos πNeg c γ = fun y ↦
      if c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos then 1
      else if ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg then γ y
      else 0 := (rfl)

/-- Pointwise evaluation of `genBayesRule`. -/
@[simp, grind =] theorem genBayesRule_apply {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (πPos πNeg : Measure Θ) (c : ℝ) (γ : Y → ℝ) (y : Y) :
    genBayesRule f πPos πNeg c γ y =
      if c * ∫ θ, f θ y ∂πNeg < ∫ θ, f θ y ∂πPos then 1
      else if ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg then γ y
      else 0 := (rfl)

/-- Boundary set `ℬ(π⁺, π⁻, c)` of observations where the two integrated likelihoods tie. -/
def genBayesBoundary {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (πPos πNeg : Measure Θ) (c : ℝ) : Set Y :=
  {y | ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg}

/-- Definitional unfolding of `genBayesBoundary`. -/
theorem genBayesBoundary_def {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (πPos πNeg : Measure Θ) (c : ℝ) :
    genBayesBoundary f πPos πNeg c = {y | ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg} := (rfl)

/-- Membership characterization for `genBayesBoundary`. -/
@[simp, grind =] theorem mem_genBayesBoundary_iff {Θ Y : Type*} [MeasurableSpace Θ]
    {f : Θ → Y → ℝ} {πPos πNeg : Measure Θ} {c : ℝ} {y : Y} :
    y ∈ genBayesBoundary f πPos πNeg c ↔ ∫ θ, f θ y ∂πPos = c * ∫ θ, f θ y ∂πNeg := (Iff.rfl)

/-- Off `genBayesBoundary`, `genBayesRule` is independent of the tie-breaking function `γ`. -/
theorem genBayesRule_eq_of_notMem_boundary {Θ Y : Type*} [MeasurableSpace Θ]
    {f : Θ → Y → ℝ} {πPos πNeg : Measure Θ} {c : ℝ} (γ₁ γ₂ : Y → ℝ)
    {y : Y} (hy : y ∉ genBayesBoundary f πPos πNeg c) :
    genBayesRule f πPos πNeg c γ₁ y = genBayesRule f πPos πNeg c γ₂ y := by
  rw [mem_genBayesBoundary_iff] at hy; simp [genBayesRule_apply, hy]

/-- Measurability of the integrated likelihood `y ↦ ∫ θ, f θ y ∂π` for `σ`-finite `π`. -/
theorem IsDensityFamily.measurable_integral_left {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (π : Measure Θ) [SFinite π] :
    Measurable (fun y ↦ ∫ θ, f θ y ∂π) :=
  hf.measurable_uncurry.stronglyMeasurable.integral_prod_left.measurable

/-- Measurability of `genBayesBoundary` for `σ`-finite parameter measures. -/
theorem IsDensityFamily.measurableSet_genBayesBoundary {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (πPos πNeg : Measure Θ) [SFinite πPos] [SFinite πNeg] (c : ℝ) :
    MeasurableSet (genBayesBoundary f πPos πNeg c) :=
  measurableSet_eq_fun (hf.measurable_integral_left πPos)
    ((hf.measurable_integral_left πNeg).const_mul c)

/-- Every generalized Bayes rule with `σ`-finite priors and randomized tie-breaker `γ` is a valid
randomized test. -/
theorem IsDensityFamily.isRandomizedTest_genBayesRule {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (πPos πNeg : Measure Θ) [SFinite πPos] [SFinite πNeg]
    (c : ℝ) {γ : Y → ℝ} (hγ : IsRandomizedTest γ) :
    IsRandomizedTest (genBayesRule f πPos πNeg c γ) := by
  rw [isRandomizedTest_iff]
  have hmPos := hf.measurable_integral_left πPos
  have hmNeg := (hf.measurable_integral_left πNeg).const_mul c
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [genBayesRule_def]
    exact Measurable.ite (measurableSet_lt hmNeg hmPos) measurable_const
      (Measurable.ite (measurableSet_eq_fun hmPos hmNeg) hγ.measurable measurable_const)
  · rw [genBayesRule_apply]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hγ.mem_Icc y
    · exact ⟨le_rfl, zero_le_one⟩

/-- Support-point predicate on `ℱ ⊆ C(Θ, ℝ)` witnessed by a nonzero finite signed measure `ν`
via its Jordan decomposition `ν⁺ - ν⁻`. -/
def IsSupportPointSignedMeasure {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    (ℱ : Set C(Θ, ℝ)) (f : C(Θ, ℝ)) : Prop :=
  f ∈ ℱ ∧ ∃ ν : SignedMeasure Θ, ν ≠ 0 ∧
    ∀ h ∈ ℱ,
      ∫ θ, h θ ∂ν.toJordanDecomposition.posPart - ∫ θ, h θ ∂ν.toJordanDecomposition.negPart ≤
      ∫ θ, f θ ∂ν.toJordanDecomposition.posPart - ∫ θ, f θ ∂ν.toJordanDecomposition.negPart

/-- Definitional unfolding of `IsSupportPointSignedMeasure`. -/
theorem isSupportPointSignedMeasure_def {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    (ℱ : Set C(Θ, ℝ)) (f : C(Θ, ℝ)) :
    IsSupportPointSignedMeasure ℱ f =
      (f ∈ ℱ ∧ ∃ ν : SignedMeasure Θ, ν ≠ 0 ∧
        ∀ h ∈ ℱ,
          ∫ θ, h θ ∂ν.toJordanDecomposition.posPart -
            ∫ θ, h θ ∂ν.toJordanDecomposition.negPart ≤
          ∫ θ, f θ ∂ν.toJordanDecomposition.posPart -
            ∫ θ, f θ ∂ν.toJordanDecomposition.negPart) := (rfl)

/-- Characterization of `IsSupportPointSignedMeasure`. -/
@[simp, grind =] theorem isSupportPointSignedMeasure_iff {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] {ℱ : Set C(Θ, ℝ)} {f : C(Θ, ℝ)} :
    IsSupportPointSignedMeasure ℱ f ↔
      f ∈ ℱ ∧ ∃ ν : SignedMeasure Θ, ν ≠ 0 ∧
        ∀ h ∈ ℱ,
          ∫ θ, h θ ∂ν.toJordanDecomposition.posPart -
            ∫ θ, h θ ∂ν.toJordanDecomposition.negPart ≤
          ∫ θ, f θ ∂ν.toJordanDecomposition.posPart -
            ∫ θ, f θ ∂ν.toJordanDecomposition.negPart := (Iff.rfl)

/-! ### 3. Power Utilities, Prospect Weighting, Threshold Rules & Optimality -/

/-- Regularity predicate on a power utility `g : ℝ → ℝ`: continuity on `[0, 1]` and continuous
differentiability on `(0, 1)`. -/
def IsRegularUtility (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 1) ∧ ContDiffOn ℝ 1 g (Ioo 0 1)

/-- Definitional unfolding of `IsRegularUtility`. -/
theorem isRegularUtility_def (g : ℝ → ℝ) :
    IsRegularUtility g = (ContinuousOn g (Icc 0 1) ∧ ContDiffOn ℝ 1 g (Ioo 0 1)) := (rfl)

/-- Characterization of `IsRegularUtility`. -/
@[simp, grind =] theorem isRegularUtility_iff {g : ℝ → ℝ} :
    IsRegularUtility g ↔ ContinuousOn g (Icc 0 1) ∧ ContDiffOn ℝ 1 g (Ioo 0 1) := (Iff.rfl)

/-- Continuity on `[0, 1]` of a regular utility function. -/
theorem IsRegularUtility.continuousOn {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ContinuousOn g (Icc 0 1) := hg.1

/-- `C¹` smoothness on `(0, 1)` of a regular utility function. -/
theorem IsRegularUtility.contDiffOn {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ContDiffOn ℝ 1 g (Ioo 0 1) := hg.2

/-- Differentiability of a regular utility function at every point of `(0, 1)`. -/
theorem IsRegularUtility.differentiableAt {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ g t :=
  (hg.contDiffOn.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ht)

/-- `HasDerivAt` for a regular utility function on `(0, 1)`. -/
theorem IsRegularUtility.hasDerivAt {g : ℝ → ℝ} (hg : IsRegularUtility g)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt g (deriv g t) t :=
  (hg.differentiableAt ht).hasDerivAt

/-- Continuity of `deriv g` on `(0, 1)` for a regular utility function. -/
theorem IsRegularUtility.continuousOn_deriv {g : ℝ → ℝ} (hg : IsRegularUtility g) :
    ContinuousOn (deriv g) (Ioo 0 1) :=
  hg.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

/-- Strict positivity of the derivative `g'(t) > 0` across the open unit interval `(0, 1)`. -/
def HasPosDerivOnOpenUnit (g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv g t

/-- Definitional unfolding of `HasPosDerivOnOpenUnit`. -/
theorem hasPosDerivOnOpenUnit_def (g : ℝ → ℝ) :
    HasPosDerivOnOpenUnit g = ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv g t := (rfl)

/-- Characterization of `HasPosDerivOnOpenUnit`. -/
@[simp, grind =] theorem hasPosDerivOnOpenUnit_iff {g : ℝ → ℝ} :
    HasPosDerivOnOpenUnit g ↔ ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv g t := (Iff.rfl)

/-- A regular utility with strictly positive derivative on `(0, 1)` is strictly increasing on
`[0, 1]`. -/
theorem IsRegularUtility.strictMonoOn_of_hasPosDeriv {g : ℝ → ℝ}
    (hg : IsRegularUtility g) (hpos : HasPosDerivOnOpenUnit g) : StrictMonoOn g (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hg.continuousOn ?_
  rw [interior_Icc]; exact hpos

/-- The linear utility `t ↦ t` satisfies `IsRegularUtility`. -/
theorem isRegularUtility_id : IsRegularUtility (fun t ↦ t) := ⟨continuousOn_id, contDiffOn_id⟩

/-- The linear utility `t ↦ t` satisfies `HasPosDerivOnOpenUnit`. -/
theorem hasPosDerivOnOpenUnit_id : HasPosDerivOnOpenUnit (fun t ↦ t) := fun _ _ ↦ by simp

/-- Power utilities `t ↦ t ^ κ` with `κ > 0` satisfy `IsRegularUtility`. -/
theorem isRegularUtility_rpow {κ : ℝ} (hκ : 0 < κ) : IsRegularUtility (fun t ↦ t ^ κ) :=
  ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr hκ.le,
    contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ht.1.ne'⟩

/-- Power utilities `t ↦ t ^ κ` with `κ > 0` satisfy `HasPosDerivOnOpenUnit`. -/
theorem hasPosDerivOnOpenUnit_rpow {κ : ℝ} (hκ : 0 < κ) :
    HasPosDerivOnOpenUnit (fun t ↦ t ^ κ) := by
  intro t ht
  rw [(Real.hasDerivAt_rpow_const (p := κ) (Or.inl ht.1.ne')).deriv]
  exact mul_pos hκ (Real.rpow_pos_of_pos ht.1 _)

/-- Tversky–Kahneman prospect-theory probability weighting function
`ω_v(t) = t^v / (t^v + (1 - t)^v)^(1 / v)`. -/
noncomputable def prospectWeight (v t : ℝ) : ℝ :=
  t ^ v / (t ^ v + (1 - t) ^ v) ^ (1 / v)

/-- Unapplied definitional equality for `prospectWeight`. -/
theorem prospectWeight_def (v : ℝ) :
    prospectWeight v = fun t ↦ t ^ v / (t ^ v + (1 - t) ^ v) ^ (1 / v) := (rfl)

/-- Pointwise evaluation of `prospectWeight`. -/
@[simp, grind =] theorem prospectWeight_apply (v t : ℝ) :
    prospectWeight v t = t ^ v / (t ^ v + (1 - t) ^ v) ^ (1 / v) := (rfl)

/-- At `t = 0`, `prospectWeight v 0 = 0` for `v > 0`. -/
theorem prospectWeight_zero {v : ℝ} (hv : 0 < v) : prospectWeight v 0 = 0 := by
  simp [prospectWeight_apply, Real.zero_rpow hv.ne']

/-- At `t = 1`, `prospectWeight v 1 = 1` for `v > 0`. -/
theorem prospectWeight_one {v : ℝ} (hv : 0 < v) : prospectWeight v 1 = 1 := by
  simp [prospectWeight_apply, Real.zero_rpow hv.ne']

private lemma prospectWeight_sum_pos {v t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < t ^ v + (1 - t) ^ v := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg le_rfl v)
      (Real.rpow_pos_of_pos (by norm_num) v)
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ht_pos v)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) v)

/-- `prospectWeight v` satisfies `IsRegularUtility` for every `v > 0`. -/
theorem isRegularUtility_prospectWeight {v : ℝ} (hv : 0 < v) :
    IsRegularUtility (prospectWeight v) := by
  rw [isRegularUtility_iff, prospectWeight_def]
  have h_sum_cont : ContinuousOn (fun t : ℝ ↦ t ^ v + (1 - t) ^ v) (Icc 0 1) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hv.le).add
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hv.le)
  have h_den_cont : ContinuousOn (fun t : ℝ ↦ (t ^ v + (1 - t) ^ v) ^ (1 / v)) (Icc 0 1) :=
    h_sum_cont.rpow_const fun t ht ↦ Or.inl (prospectWeight_sum_pos ht).ne'
  have h_tv_diff : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ v) (Ioo 0 1) :=
    contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ht.1.ne'
  have h_1tv_diff : ContDiffOn ℝ 1 (fun t : ℝ ↦ (1 - t) ^ v) (Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun _ ht ↦ (sub_pos.mpr ht.2).ne'
  have h_den_diff : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t ^ v + (1 - t) ^ v) ^ (1 / v)) (Ioo 0 1) :=
    (h_tv_diff.add h_1tv_diff).rpow_const_of_ne fun _ ht ↦
      (prospectWeight_sum_pos (Ioo_subset_Icc_self ht)).ne'
  refine ⟨(continuousOn_id.rpow_const fun _ _ ↦ Or.inr hv.le).div h_den_cont fun _ ht ↦
      (Real.rpow_pos_of_pos (prospectWeight_sum_pos ht) _).ne',
    h_tv_diff.div h_den_diff fun _ ht ↦
      (Real.rpow_pos_of_pos (prospectWeight_sum_pos (Ioo_subset_Icc_self ht)) _).ne'⟩

/-- Explicit derivative formula for `prospectWeight v` on `(0, 1)`. -/
theorem deriv_prospectWeight {v t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (prospectWeight v) t =
      (t ^ v) ^ 2 / (t * (t ^ v + (1 - t) ^ v) * (t ^ v + (1 - t) ^ v) ^ (1 / v)) *
        ((v - 1) + v * ((1 - t) / t) ^ v + ((1 - t) / t) ^ (v - 1)) := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hS : 0 < t ^ v + (1 - t) ^ v := prospectWeight_sum_pos (Ioo_subset_Icc_self ht)
  have hD : 0 < (t ^ v + (1 - t) ^ v) ^ (1 / v) := Real.rpow_pos_of_pos hS _
  have hx : 0 < (1 - t) / t := div_pos ht1 ht0
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ v) (v * t ^ (v - 1)) t :=
    Real.hasDerivAt_rpow_const (x := t) (p := v) (Or.inl ht0.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ v) (-(v * (1 - t) ^ (v - 1))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    convert hsub.rpow_const (p := v) (Or.inl ht1.ne') using 1
    ring
  have hdS : HasDerivAt (fun s : ℝ ↦ s ^ v + (1 - s) ^ v)
      (v * t ^ (v - 1) - v * (1 - t) ^ (v - 1)) t := by
    convert HasDerivAt.add hd1 hd2 using 1
  have hdD : HasDerivAt (fun s : ℝ ↦ (s ^ v + (1 - s) ^ v) ^ (1 / v))
      ((t ^ v + (1 - t) ^ v) ^ (1 / v - 1) * (t ^ (v - 1) - (1 - t) ^ (v - 1))) t := by
    convert hdS.rpow_const (p := 1 / v) (Or.inl hS.ne') using 1
    have hv0 : v ≠ 0 := hv.ne'
    field_simp [hv0]
  have hdiv : HasDerivAt (fun s : ℝ ↦ s ^ v / (s ^ v + (1 - s) ^ v) ^ (1 / v))
      ((v * t ^ (v - 1) * (t ^ v + (1 - t) ^ v) ^ (1 / v) -
        t ^ v * ((t ^ v + (1 - t) ^ v) ^ (1 / v - 1) * (t ^ (v - 1) - (1 - t) ^ (v - 1)))) /
        ((t ^ v + (1 - t) ^ v) ^ (1 / v)) ^ 2) t :=
    hd1.div hdD hD.ne'
  rw [prospectWeight_def, hdiv.deriv]
  rw [Real.rpow_sub_one ht0.ne' v, Real.rpow_sub_one ht1.ne' v,
    Real.rpow_sub_one hS.ne' (1 / v), Real.rpow_sub_one hx.ne' v,
    Real.div_rpow ht1.le ht0.le v]
  have htv : t ^ v ≠ 0 := (Real.rpow_pos_of_pos ht0 v).ne'
  field_simp [ht0.ne', ht1.ne', hS.ne', hD.ne', htv]
  ring

/-- Counterexample showing `deriv (prospectWeight (1 / 5)) (1 / 21) < 0`. -/
theorem deriv_prospectWeight_one_fifth_neg :
    deriv (prospectWeight (1 / 5)) (1 / 21) < 0 := by
  have hv : (0 : ℝ) < 1 / 5 := by norm_num
  have ht : (1 / 21 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [deriv_prospectWeight hv ht]
  have hS : 0 < (1 / 21 : ℝ) ^ (1 / 5 : ℝ) + (1 - 1 / 21 : ℝ) ^ (1 / 5 : ℝ) :=
    prospectWeight_sum_pos (Ioo_subset_Icc_self ht)
  have hpref : 0 < ((1 / 21 : ℝ) ^ (1 / 5 : ℝ)) ^ 2 /
      ((1 / 21 : ℝ) * ((1 / 21 : ℝ) ^ (1 / 5 : ℝ) + (1 - 1 / 21 : ℝ) ^ (1 / 5 : ℝ)) *
        ((1 / 21 : ℝ) ^ (1 / 5 : ℝ) + (1 - 1 / 21 : ℝ) ^ (1 / 5 : ℝ)) ^ (1 / (1 / 5 : ℝ))) := by
    positivity
  have h20 : ((1 - 1 / 21 : ℝ) / (1 / 21 : ℝ)) = 20 := by norm_num
  have hbound : (20 : ℝ) ^ (1 / 5 : ℝ) < 16 / 5 := by
    have hlt : (20 : ℝ) < (16 / 5 : ℝ) ^ (5 : ℝ) := by norm_num
    have hpow := Real.rpow_lt_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 5)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16 / 5),
      show (5 : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hpow
  have hfac : (1 / 5 : ℝ) - 1 + (1 / 5 : ℝ) * ((1 - 1 / 21 : ℝ) / (1 / 21 : ℝ)) ^ (1 / 5 : ℝ) +
      ((1 - 1 / 21 : ℝ) / (1 / 21 : ℝ)) ^ ((1 / 5 : ℝ) - 1) < 0 := by
    rw [h20, Real.rpow_sub_one (by norm_num : (20 : ℝ) ≠ 0) (1 / 5 : ℝ)]
    linarith
  exact mul_neg_of_pos_of_neg hpref hfac

/-- `prospectWeight (1 / 5)` does not satisfy `HasPosDerivOnOpenUnit`. -/
theorem not_hasPosDerivOnOpenUnit_prospectWeight_one_fifth :
    ¬ HasPosDerivOnOpenUnit (prospectWeight (1 / 5)) := fun h ↦
  (not_lt_of_gt (h (1 / 21) (by constructor <;> norm_num))) deriv_prospectWeight_one_fifth_neg

/-- Sharp necessary and sufficient characterization of `HasPosDerivOnOpenUnit (prospectWeight v)`
for `v > 0`. -/
theorem hasPosDerivOnOpenUnit_prospectWeight_iff {v : ℝ} (hv : 0 < v) :
    HasPosDerivOnOpenUnit (prospectWeight v) ↔
      1 ≤ v ∨ (1 - v) ^ (2 - v) < v ^ (1 - 2 * v) := by
  constructor
  · intro hpos
    by_cases hv1 : 1 ≤ v
    · exact Or.inl hv1
    · right
      push Not at hv1
      have h1v : 0 < 1 - v := sub_pos.mpr hv1
      set x : ℝ := (1 - v) / v ^ 2
      have hx : 0 < x := div_pos h1v (sq_pos_of_pos hv)
      set t : ℝ := 1 / (1 + x)
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hxt : (1 - t) / t = x := by simp only [t]; field_simp; ring
      have hderiv := hpos t ht
      rw [deriv_prospectWeight hv ht, hxt] at hderiv
      have hS : 0 < t ^ v + (1 - t) ^ v := prospectWeight_sum_pos (Ioo_subset_Icc_self ht)
      have hpref : 0 < (t ^ v) ^ 2 / (t * (t ^ v + (1 - t) ^ v) *
          (t ^ v + (1 - t) ^ v) ^ (1 / v)) := by
        have : 0 < t ^ v := Real.rpow_pos_of_pos ht.1 v
        have : 0 < (t ^ v + (1 - t) ^ v) ^ (1 / v) := Real.rpow_pos_of_pos hS _
        have : 0 < t := ht.1
        positivity
      have hfac : 0 < (v - 1) + (v * x ^ v + x ^ (v - 1)) := by
        have := pos_of_mul_pos_right hderiv hpref.le
        linarith
      have hval : v * x ^ v + x ^ (v - 1) = v ^ (1 - 2 * v) / (1 - v) ^ (1 - v) := by
        rw [Real.rpow_sub_one hx.ne' v]
        have hxv : x ^ v = (1 - v) ^ v / (v ^ 2) ^ v := Real.div_rpow h1v.le (sq_nonneg v) v
        have hv2 : (v ^ 2) ^ v = v ^ (2 * v) := by
          rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le, Nat.cast_ofNat]
        have hxinv : v * x ^ v + x ^ v / x = x ^ v * (v / (1 - v)) := by
          simp only [x]; field_simp [hv.ne', h1v.ne', hx.ne']; ring
        rw [hxinv, hxv, hv2]
        have hnum : v / v ^ (2 * v) = v ^ (1 - 2 * v) := by
          rw [Real.rpow_sub hv, Real.rpow_one]
        have hden : (1 - v) ^ v / (1 - v) = 1 / (1 - v) ^ (1 - v) := by
          rw [Real.rpow_sub h1v, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos h1v v).ne']
        calc ((1 - v) ^ v / v ^ (2 * v)) * (v / (1 - v))
          _ = (v / v ^ (2 * v)) * ((1 - v) ^ v / (1 - v)) := by ring
          _ = v ^ (1 - 2 * v) * (1 / (1 - v) ^ (1 - v)) := by rw [hnum, hden]
          _ = v ^ (1 - 2 * v) / (1 - v) ^ (1 - v) := by ring
      rw [hval] at hfac
      have h1v_pow : 0 < (1 - v) ^ (1 - v) := Real.rpow_pos_of_pos h1v _
      have hmul : (1 - v) * (1 - v) ^ (1 - v) < v ^ (1 - 2 * v) :=
        (lt_div_iff₀ h1v_pow).mp (by linarith)
      have hexp : (1 - v) * (1 - v) ^ (1 - v) = (1 - v) ^ (2 - v) := by
        rw [show (2 : ℝ) - v = 1 + (1 - v) by ring, Real.rpow_add h1v, Real.rpow_one]
      rwa [hexp] at hmul
  · intro hcond t ht
    rw [deriv_prospectWeight hv ht]
    have hS : 0 < t ^ v + (1 - t) ^ v := prospectWeight_sum_pos (Ioo_subset_Icc_self ht)
    have hpref : 0 < (t ^ v) ^ 2 / (t * (t ^ v + (1 - t) ^ v) *
        (t ^ v + (1 - t) ^ v) ^ (1 / v)) := by
      have : 0 < t ^ v := Real.rpow_pos_of_pos ht.1 v
      have : 0 < (t ^ v + (1 - t) ^ v) ^ (1 / v) := Real.rpow_pos_of_pos hS _
      have : 0 < t := ht.1
      positivity
    set x : ℝ := (1 - t) / t
    have hx : 0 < x := div_pos (sub_pos.mpr ht.2) ht.1
    refine mul_pos hpref ?_
    rcases hcond with hv1 | hlt
    · have : 0 < v * x ^ v := mul_pos hv (Real.rpow_pos_of_pos hx v)
      have : 0 < x ^ (v - 1) := Real.rpow_pos_of_pos hx (v - 1)
      linarith
    · by_cases hv1 : 1 ≤ v
      · have : 0 < v * x ^ v := mul_pos hv (Real.rpow_pos_of_pos hx v)
        have : 0 < x ^ (v - 1) := Real.rpow_pos_of_pos hx (v - 1)
        linarith
      · push Not at hv1
        have h1v : 0 < 1 - v := sub_pos.mpr hv1
        set p₁ : ℝ := v / (1 - v) * x ^ v
        set p₂ : ℝ := 1 / v * x ^ (v - 1)
        have hp₁ : 0 < p₁ := mul_pos (div_pos hv h1v) (Real.rpow_pos_of_pos hx v)
        have hp₂ : 0 < p₂ := mul_pos (div_pos one_pos hv) (Real.rpow_pos_of_pos hx (v - 1))
        have hamgm := Real.geom_mean_le_arith_mean2_weighted h1v.le hv.le hp₁.le hp₂.le (by ring)
        have harith : (1 - v) * p₁ + v * p₂ = v * x ^ v + x ^ (v - 1) := by
          simp only [p₁, p₂]; field_simp [h1v.ne', hv.ne']
        have hgeom : p₁ ^ (1 - v) * p₂ ^ v = v ^ (1 - 2 * v) / (1 - v) ^ (1 - v) := by
          simp only [p₁, p₂]
          rw [Real.mul_rpow (div_nonneg hv.le h1v.le) (Real.rpow_nonneg hx.le v),
            Real.mul_rpow (div_nonneg zero_le_one hv.le) (Real.rpow_nonneg hx.le (v - 1)),
            Real.div_rpow hv.le h1v.le (1 - v), Real.div_rpow zero_le_one hv.le v,
            Real.one_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
          have hx0 : x ^ (v * (1 - v)) * x ^ ((v - 1) * v) = 1 := by
            rw [← Real.rpow_add hx, show v * (1 - v) + (v - 1) * v = 0 by ring, Real.rpow_zero]
          have hvv : v ^ (1 - v) / v ^ v = v ^ (1 - 2 * v) := by
            rw [← Real.rpow_sub hv, show 1 - v - v = 1 - 2 * v by ring]
          calc v ^ (1 - v) / (1 - v) ^ (1 - v) * x ^ (v * (1 - v)) *
                (1 / v ^ v * x ^ ((v - 1) * v))
            _ = (v ^ (1 - v) / v ^ v) / (1 - v) ^ (1 - v) *
                (x ^ (v * (1 - v)) * x ^ ((v - 1) * v)) := by ring
            _ = v ^ (1 - 2 * v) / (1 - v) ^ (1 - v) := by rw [hx0, hvv, mul_one]
        rw [harith, hgeom] at hamgm
        have h1v_pow : 0 < (1 - v) ^ (1 - v) := Real.rpow_pos_of_pos h1v _
        have hexp : (1 - v) ^ (2 - v) = (1 - v) * (1 - v) ^ (1 - v) := by
          rw [show (2 : ℝ) - v = 1 + (1 - v) by ring, Real.rpow_add h1v, Real.rpow_one]
        have hstrict : 1 - v < v ^ (1 - 2 * v) / (1 - v) ^ (1 - v) :=
          (lt_div_iff₀ h1v_pow).mpr (hexp ▸ hlt)
        linarith

/-- Sufficient condition: `prospectWeight v` has strictly positive derivative on `(0, 1)` for all
`v ≥ 1 / 2` (covering standard empirical prospect parameters such as `v = 0.69`). -/
theorem hasPosDerivOnOpenUnit_prospectWeight_of_half_le {v : ℝ} (hv : 1 / 2 ≤ v) :
    HasPosDerivOnOpenUnit (prospectWeight v) := by
  have hv0 : 0 < v := by linarith
  rw [hasPosDerivOnOpenUnit_prospectWeight_iff hv0]
  by_cases hv1 : 1 ≤ v
  · exact Or.inl hv1
  · right
    push Not at hv1
    exact (Real.rpow_lt_one (by linarith) (by linarith) (by linarith)).trans_le
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv0 hv1.le (by linarith))

/-- `HasPosDerivOnOpenUnit (prospectWeight v)` under the sharp parameter condition. -/
theorem hasPosDerivOnOpenUnit_prospectWeight {v : ℝ} (hv : 0 < v)
    (hv' : 1 ≤ v ∨ (1 - v) ^ (2 - v) < v ^ (1 - 2 * v)) :
    HasPosDerivOnOpenUnit (prospectWeight v) :=
  (hasPosDerivOnOpenUnit_prospectWeight_iff hv).mpr hv'

/-- Marginalized linearized alternative density
`H(y) = ∫_{Θ₁} g'(p(θ; δ)) f_θ(y) dΛ₁(θ)`. -/
noncomputable def weightedAltDensity {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₁ : Set Θ) (g : ℝ → ℝ)
    (Λ₁ : Measure Θ₁) (δ : Y → ℝ) (y : Y) : ℝ :=
  ∫ θ : Θ₁, deriv g (powerFun μ f δ θ) * f θ y ∂Λ₁

/-- Unapplied definitional equality for `weightedAltDensity`. -/
theorem weightedAltDensity_def {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₁ : Set Θ) (g : ℝ → ℝ)
    (Λ₁ : Measure Θ₁) (δ : Y → ℝ) :
    weightedAltDensity μ f Θ₁ g Λ₁ δ =
      fun y ↦ ∫ θ : Θ₁, deriv g (powerFun μ f δ θ) * f θ y ∂Λ₁ := (rfl)

/-- Pointwise evaluation of `weightedAltDensity`. -/
@[simp, grind =] theorem weightedAltDensity_apply {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) (δ : Y → ℝ) (y : Y) :
    weightedAltDensity μ f Θ₁ g Λ₁ δ y =
      ∫ θ : Θ₁, deriv g (powerFun μ f δ θ) * f θ y ∂Λ₁ := (rfl)

/-- Measurability of `weightedAltDensity` whenever `θ ↦ powerFun μ f δ θ` is measurable on `Θ₁`
and `Λ₁` is `σ`-finite. -/
theorem IsDensityFamily.measurable_weightedAltDensity_of_measurable_powerFun {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {Θ₁ : Set Θ} (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) [SFinite Λ₁]
    {δ : Y → ℝ} (hp : Measurable (fun θ : Θ₁ ↦ powerFun μ f δ θ)) :
    Measurable (weightedAltDensity μ f Θ₁ g Λ₁ δ) :=
  (((measurable_deriv g).comp (hp.comp measurable_fst)).mul
    (hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id)))
    |>.stronglyMeasurable.integral_prod_left.measurable

/-- Measurability of `weightedAltDensity` for `σ`-finite `μ` and `Λ₁` and measurable `δ`. -/
theorem IsDensityFamily.measurable_weightedAltDensity {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (Θ₁ : Set Θ) (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) [SFinite Λ₁]
    {δ : Y → ℝ} (hδ : Measurable δ) :
    Measurable (weightedAltDensity μ f Θ₁ g Λ₁ δ) :=
  hf.measurable_weightedAltDensity_of_measurable_powerFun g Λ₁
    ((hf.measurable_powerFun hδ).comp measurable_subtype_coe)

/-- Integrated composite-null density `f̃_{Θ₀}(y) = ∫_{Θ₀} f_θ(y) dΛ₀(θ)`. -/
noncomputable def integratedNullDensity {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) (y : Y) : ℝ :=
  ∫ θ : Θ₀, f θ y ∂Λ₀

/-- Unapplied definitional equality for `integratedNullDensity`. -/
theorem integratedNullDensity_def {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) :
    integratedNullDensity f Θ₀ Λ₀ = fun y ↦ ∫ θ : Θ₀, f θ y ∂Λ₀ := (rfl)

/-- Pointwise evaluation of `integratedNullDensity`. -/
@[simp, grind =] theorem integratedNullDensity_apply {Θ Y : Type*} [MeasurableSpace Θ]
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) (y : Y) :
    integratedNullDensity f Θ₀ Λ₀ y = ∫ θ : Θ₀, f θ y ∂Λ₀ := (rfl)

/-- Measurability of `integratedNullDensity` for `σ`-finite `Λ₀`. -/
theorem IsDensityFamily.measurable_integratedNullDensity {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) [SFinite Λ₀] :
    Measurable (integratedNullDensity f Θ₀ Λ₀) :=
  (hf.measurable_uncurry.comp (measurable_subtype_coe.prodMap measurable_id))
    |>.stronglyMeasurable.integral_prod_left'.measurable

/-- Nonnegativity of `integratedNullDensity`. -/
theorem IsDensityFamily.integratedNullDensity_nonneg {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) (Θ₀ : Set Θ) (Λ₀ : Measure Θ₀) (y : Y) :
    0 ≤ integratedNullDensity f Θ₀ Λ₀ y :=
  integral_nonneg fun θ ↦ hf.nonneg θ y

/-- Likelihood-threshold randomized decision rule comparing `H y` against `κ * f₀ y` with
tie-breaker `γ y`. -/
noncomputable def thresholdDensityRule {Y : Type*}
    (H f₀ : Y → ℝ) (κ : ℝ) (γ : Y → ℝ) (y : Y) : ℝ :=
  if κ * f₀ y < H y then 1
  else if H y = κ * f₀ y then γ y
  else 0

/-- Unapplied definitional equality for `thresholdDensityRule`. -/
theorem thresholdDensityRule_def {Y : Type*} (H f₀ : Y → ℝ) (κ : ℝ) (γ : Y → ℝ) :
    thresholdDensityRule H f₀ κ γ = fun y ↦
      if κ * f₀ y < H y then 1 else if H y = κ * f₀ y then γ y else 0 := (rfl)

/-- Pointwise evaluation of `thresholdDensityRule`. -/
@[simp, grind =] theorem thresholdDensityRule_apply {Y : Type*}
    (H f₀ : Y → ℝ) (κ : ℝ) (γ : Y → ℝ) (y : Y) :
    thresholdDensityRule H f₀ κ γ y =
      if κ * f₀ y < H y then 1 else if H y = κ * f₀ y then γ y else 0 := (rfl)

/-- Measurability of `thresholdDensityRule`. -/
theorem measurable_thresholdDensityRule {Y : Type*} [MeasurableSpace Y]
    {H f₀ : Y → ℝ} (hH : Measurable H) (hf₀ : Measurable f₀) (κ : ℝ)
    {γ : Y → ℝ} (hγ : Measurable γ) :
    Measurable (thresholdDensityRule H f₀ κ γ) := by
  rw [thresholdDensityRule_def]
  exact Measurable.ite (measurableSet_lt (hf₀.const_mul κ) hH) measurable_const
    (Measurable.ite (measurableSet_eq_fun hH (hf₀.const_mul κ)) hγ measurable_const)

/-- `thresholdDensityRule` is a valid randomized test when `H` and `f₀` are measurable and `γ` is
a randomized test. -/
theorem isRandomizedTest_thresholdDensityRule {Y : Type*} [MeasurableSpace Y]
    {H f₀ : Y → ℝ} (hH : Measurable H) (hf₀ : Measurable f₀) (κ : ℝ)
    {γ : Y → ℝ} (hγ : IsRandomizedTest γ) :
    IsRandomizedTest (thresholdDensityRule H f₀ κ γ) := by
  rw [isRandomizedTest_iff]
  refine ⟨measurable_thresholdDensityRule hH hf₀ κ hγ.measurable, fun y ↦ ?_⟩
  rw [thresholdDensityRule_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hγ.mem_Icc y
  · exact ⟨le_rfl, zero_le_one⟩

/-- Two-sided statistic decision rule rejecting outside `(ℓ, u)` in `EReal` with boundary
randomization `γ`. -/
noncomputable def twoSidedStatRule {Y : Type*}
    (T : Y → ℝ) (ℓ u : EReal) (γ : Y → ℝ) (y : Y) : ℝ :=
  if u < (T y : EReal) ∨ (T y : EReal) < ℓ then 1
  else if (T y : EReal) = ℓ ∨ (T y : EReal) = u then γ y
  else 0

/-- Unapplied definitional equality for `twoSidedStatRule`. -/
theorem twoSidedStatRule_def {Y : Type*} (T : Y → ℝ) (ℓ u : EReal) (γ : Y → ℝ) :
    twoSidedStatRule T ℓ u γ = fun y ↦
      if u < (T y : EReal) ∨ (T y : EReal) < ℓ then 1
      else if (T y : EReal) = ℓ ∨ (T y : EReal) = u then γ y else 0 := (rfl)

/-- Pointwise evaluation of `twoSidedStatRule`. -/
@[simp, grind =] theorem twoSidedStatRule_apply {Y : Type*}
    (T : Y → ℝ) (ℓ u : EReal) (γ : Y → ℝ) (y : Y) :
    twoSidedStatRule T ℓ u γ y =
      if u < (T y : EReal) ∨ (T y : EReal) < ℓ then 1
      else if (T y : EReal) = ℓ ∨ (T y : EReal) = u then γ y else 0 := (rfl)

/-- Deterministic two-sided statistic rule `1{T(y) ≥ u ∨ T(y) ≤ ℓ}`. -/
noncomputable def detTwoSidedStatRule {Y : Type*}
    (T : Y → ℝ) (ℓ u : EReal) (y : Y) : ℝ :=
  if u ≤ (T y : EReal) ∨ (T y : EReal) ≤ ℓ then 1 else 0

/-- Unapplied definitional equality for `detTwoSidedStatRule`. -/
theorem detTwoSidedStatRule_def {Y : Type*} (T : Y → ℝ) (ℓ u : EReal) :
    detTwoSidedStatRule T ℓ u = fun y ↦
      if u ≤ (T y : EReal) ∨ (T y : EReal) ≤ ℓ then 1 else 0 := (rfl)

/-- Pointwise evaluation of `detTwoSidedStatRule`. -/
@[simp, grind =] theorem detTwoSidedStatRule_apply {Y : Type*}
    (T : Y → ℝ) (ℓ u : EReal) (y : Y) :
    detTwoSidedStatRule T ℓ u y =
      if u ≤ (T y : EReal) ∨ (T y : EReal) ≤ ℓ then 1 else 0 := (rfl)

/-- `detTwoSidedStatRule` agrees identically with `twoSidedStatRule` specialized to
`alwaysRejectRule`. -/
theorem detTwoSidedStatRule_eq_twoSidedStatRule {Y : Type*} (T : Y → ℝ) (ℓ u : EReal) :
    detTwoSidedStatRule T ℓ u = twoSidedStatRule T ℓ u alwaysRejectRule := by
  ext y
  simp only [detTwoSidedStatRule_apply, twoSidedStatRule_apply, alwaysRejectRule_apply]
  by_cases hlt : u < (T y : EReal) ∨ (T y : EReal) < ℓ
  · simp [hlt, hlt.imp le_of_lt le_of_lt]
  · by_cases heq : (T y : EReal) = ℓ ∨ (T y : EReal) = u
    · have hle : u ≤ (T y : EReal) ∨ (T y : EReal) ≤ ℓ :=
        heq.elim (fun h1 ↦ Or.inr h1.le) (fun h2 ↦ Or.inl h2.ge)
      simp [hlt, heq, hle]
    · have hnle : ¬ (u ≤ (T y : EReal) ∨ (T y : EReal) ≤ ℓ) := by
        rintro (h1 | h2)
        · exact (lt_or_eq_of_le h1).elim (hlt ∘ Or.inl) (fun h ↦ heq (Or.inr h.symm))
        · exact (lt_or_eq_of_le h2).elim (hlt ∘ Or.inr) (heq ∘ Or.inl)
      simp [hlt, heq, hnle]

private lemma measurableSet_ereal_lt_coe {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (u : EReal) :
    MeasurableSet {y | u < (T y : EReal)} := by
  induction u using EReal.rec with
  | bot =>
    have : {y | (⊥ : EReal) < (T y : EReal)} = univ :=
      eq_univ_of_forall fun y ↦ EReal.bot_lt_coe (T y)
    rw [this]; exact MeasurableSet.univ
  | coe r =>
    have : {y | (r : EReal) < (T y : EReal)} = T ⁻¹' Ioi r := by ext y; simp
    rw [this]; exact hT measurableSet_Ioi
  | top =>
    have : {y | (⊤ : EReal) < (T y : EReal)} = ∅ := by simp
    rw [this]; exact MeasurableSet.empty

private lemma measurableSet_coe_lt_ereal {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (ℓ : EReal) :
    MeasurableSet {y | (T y : EReal) < ℓ} := by
  induction ℓ using EReal.rec with
  | bot =>
    have : {y | (T y : EReal) < (⊥ : EReal)} = ∅ := by simp
    rw [this]; exact MeasurableSet.empty
  | coe r =>
    have : {y | (T y : EReal) < (r : EReal)} = T ⁻¹' Iio r := by ext y; simp
    rw [this]; exact hT measurableSet_Iio
  | top =>
    have : {y | (T y : EReal) < (⊤ : EReal)} = univ :=
      eq_univ_of_forall fun y ↦ EReal.coe_lt_top (T y)
    rw [this]; exact MeasurableSet.univ

private lemma measurableSet_coe_eq_ereal {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (c : EReal) :
    MeasurableSet {y | (T y : EReal) = c} := by
  induction c using EReal.rec with
  | bot =>
    have : {y | (T y : EReal) = (⊥ : EReal)} = ∅ := by simp
    rw [this]; exact MeasurableSet.empty
  | coe r =>
    have : {y | (T y : EReal) = (r : EReal)} = T ⁻¹' {r} := by ext y; simp
    rw [this]; exact hT (measurableSet_singleton r)
  | top =>
    have : {y | (T y : EReal) = (⊤ : EReal)} = ∅ := by simp
    rw [this]; exact MeasurableSet.empty

/-- Measurability of `twoSidedStatRule`. -/
theorem measurable_twoSidedStatRule {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (ℓ u : EReal) {γ : Y → ℝ} (hγ : Measurable γ) :
    Measurable (twoSidedStatRule T ℓ u γ) := by
  rw [twoSidedStatRule_def]
  exact Measurable.ite
    ((measurableSet_ereal_lt_coe hT u).union (measurableSet_coe_lt_ereal hT ℓ)) measurable_const
    (Measurable.ite
      ((measurableSet_coe_eq_ereal hT ℓ).union (measurableSet_coe_eq_ereal hT u))
      hγ measurable_const)

/-- `twoSidedStatRule` is a valid randomized test when `T` is measurable and `γ` is a randomized
test. -/
theorem isRandomizedTest_twoSidedStatRule {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (ℓ u : EReal) {γ : Y → ℝ} (hγ : IsRandomizedTest γ) :
    IsRandomizedTest (twoSidedStatRule T ℓ u γ) := by
  rw [isRandomizedTest_iff]
  refine ⟨measurable_twoSidedStatRule hT ℓ u hγ.measurable, fun y ↦ ?_⟩
  rw [twoSidedStatRule_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hγ.mem_Icc y
  · exact ⟨le_rfl, zero_le_one⟩

/-- Measurability of `detTwoSidedStatRule`. -/
theorem measurable_detTwoSidedStatRule {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (ℓ u : EReal) :
    Measurable (detTwoSidedStatRule T ℓ u) := by
  rw [detTwoSidedStatRule_eq_twoSidedStatRule]
  exact measurable_twoSidedStatRule hT ℓ u isRandomizedTest_alwaysRejectRule.measurable

/-- `detTwoSidedStatRule` is a valid randomized test when `T` is measurable. -/
theorem isRandomizedTest_detTwoSidedStatRule {Y : Type*} [MeasurableSpace Y]
    {T : Y → ℝ} (hT : Measurable T) (ℓ u : EReal) :
    IsRandomizedTest (detTwoSidedStatRule T ℓ u) := by
  rw [detTwoSidedStatRule_eq_twoSidedStatRule]
  exact isRandomizedTest_twoSidedStatRule hT ℓ u isRandomizedTest_alwaysRejectRule

/-- Optimality of `δStar` for testing a simple null `θ₀` against a composite alternative `Θ₁`
weighted by `Λ₁` through utility `g` at false-alarm level `α`. -/
def IsOptimalSimpleNull {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Θ) (Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) : Prop :=
  IsRandomizedTest δStar ∧ powerFun μ f δStar θ₀ ≤ α ∧
    ∀ δ, IsRandomizedTest δ → powerFun μ f δ θ₀ ≤ α →
      ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁

/-- Definitional unfolding of `IsOptimalSimpleNull`. -/
theorem isOptimalSimpleNull_def {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (θ₀ : Θ) (Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) :
    IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar =
      (IsRandomizedTest δStar ∧ powerFun μ f δStar θ₀ ≤ α ∧
        ∀ δ, IsRandomizedTest δ → powerFun μ f δ θ₀ ≤ α →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁) := (rfl)

/-- Characterization of `IsOptimalSimpleNull`. -/
@[simp, grind =] theorem isOptimalSimpleNull_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} {θ₀ : Θ}
    {Θ₁ : Set Θ} {g : ℝ → ℝ} {Λ₁ : Measure Θ₁} {α : ℝ} {δStar : Y → ℝ} :
    IsOptimalSimpleNull μ f θ₀ Θ₁ g Λ₁ α δStar ↔
      IsRandomizedTest δStar ∧ powerFun μ f δStar θ₀ ≤ α ∧
        ∀ δ, IsRandomizedTest δ → powerFun μ f δ θ₀ ≤ α →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ := (Iff.rfl)

/-- Optimality of `δStar` for composite null `Θ₀` versus composite alternative `Θ₁` under
integrated false-alarm control `∫_{Θ₀} p(θ; δ) dΛ₀(θ) ≤ α`. -/
def IsOptimalCompositeAvg {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₀ Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) : Prop :=
  IsRandomizedTest δStar ∧ (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) ≤ α ∧
    ∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
      ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁

/-- Definitional unfolding of `IsOptimalCompositeAvg`. -/
theorem isOptimalCompositeAvg_def {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₀ Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₀ : Measure Θ₀) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) :
    IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar =
      (IsRandomizedTest δStar ∧ (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) ≤ α ∧
        ∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁) := (rfl)

/-- Characterization of `IsOptimalCompositeAvg`. -/
@[simp, grind =] theorem isOptimalCompositeAvg_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} {Θ₀ Θ₁ : Set Θ}
    {g : ℝ → ℝ} {Λ₀ : Measure Θ₀} {Λ₁ : Measure Θ₁} {α : ℝ} {δStar : Y → ℝ} :
    IsOptimalCompositeAvg μ f Θ₀ Θ₁ g Λ₀ Λ₁ α δStar ↔
      IsRandomizedTest δStar ∧ (∫ θ : Θ₀, powerFun μ f δStar θ ∂Λ₀) ≤ α ∧
        ∀ δ, IsRandomizedTest δ → (∫ θ : Θ₀, powerFun μ f δ θ ∂Λ₀) ≤ α →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ := (Iff.rfl)

/-- Optimality of `δStar` for composite null `Θ₀` versus composite alternative `Θ₁` under
supremum false-alarm control `∀ θ ∈ Θ₀, p(θ; δ) ≤ α`. -/
def IsOptimalCompositeSup {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₀ Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) : Prop :=
  IsRandomizedTest δStar ∧ (∀ θ ∈ Θ₀, powerFun μ f δStar θ ≤ α) ∧
    ∀ δ, IsRandomizedTest δ → (∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α) →
      ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁

/-- Definitional unfolding of `IsOptimalCompositeSup`. -/
theorem isOptimalCompositeSup_def {Θ Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Y]
    (μ : Measure Y) (f : Θ → Y → ℝ) (Θ₀ Θ₁ : Set Θ)
    (g : ℝ → ℝ) (Λ₁ : Measure Θ₁) (α : ℝ) (δStar : Y → ℝ) :
    IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar =
      (IsRandomizedTest δStar ∧ (∀ θ ∈ Θ₀, powerFun μ f δStar θ ≤ α) ∧
        ∀ δ, IsRandomizedTest δ → (∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α) →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁) := (rfl)

/-- Characterization of `IsOptimalCompositeSup`. -/
@[simp, grind =] theorem isOptimalCompositeSup_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ} {Θ₀ Θ₁ : Set Θ}
    {g : ℝ → ℝ} {Λ₁ : Measure Θ₁} {α : ℝ} {δStar : Y → ℝ} :
    IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar ↔
      IsRandomizedTest δStar ∧ (∀ θ ∈ Θ₀, powerFun μ f δStar θ ≤ α) ∧
        ∀ δ, IsRandomizedTest δ → (∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α) →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ := (Iff.rfl)

/-- Equivalence between `sSup (p '' Θ₀) ≤ α` and `∀ θ ∈ Θ₀, p θ ≤ α` on a nonempty `Θ₀` with
bounded-above image. -/
theorem csSup_image_le_iff_forall {Θ : Type*} {p : Θ → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    (hΘ₀ : Θ₀.Nonempty) (hbdd : BddAbove (p '' Θ₀)) :
    sSup (p '' Θ₀) ≤ α ↔ ∀ θ ∈ Θ₀, p θ ≤ α := by
  rw [csSup_le_iff hbdd (hΘ₀.image p)]
  exact ⟨fun h θ hθ ↦ h (p θ) (mem_image_of_mem p hθ),
    fun h y ⟨θ, hθ, hy⟩ ↦ hy ▸ h θ hθ⟩

/-- For a density family and randomized test `δ`, `sSup (powerFun μ f δ '' Θ₀) ≤ α` is equivalent
to `∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α` whenever `Θ₀` is nonempty. -/
theorem IsDensityFamily.csSup_powerFun_image_le_iff {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {δ : Y → ℝ} (hδ : IsRandomizedTest δ)
    {Θ₀ : Set Θ} (hΘ₀ : Θ₀.Nonempty) (α : ℝ) :
    sSup (powerFun μ f δ '' Θ₀) ≤ α ↔ ∀ θ ∈ Θ₀, powerFun μ f δ θ ≤ α :=
  csSup_image_le_iff_forall hΘ₀ ⟨1, fun _ ⟨θ, _, hy⟩ ↦ hy ▸ hf.powerFun_le_one hδ θ⟩

/-- Reformulation of `IsOptimalCompositeSup` using `sSup (powerFun μ f · '' Θ₀) ≤ α` on nonempty
`Θ₀`. -/
theorem IsDensityFamily.isOptimalCompositeSup_iff_csSup {Θ Y : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Y] {μ : Measure Y} {f : Θ → Y → ℝ}
    (hf : IsDensityFamily μ f) {Θ₀ Θ₁ : Set Θ} (hΘ₀ : Θ₀.Nonempty)
    {g : ℝ → ℝ} {Λ₁ : Measure Θ₁} {α : ℝ} {δStar : Y → ℝ} :
    IsOptimalCompositeSup μ f Θ₀ Θ₁ g Λ₁ α δStar ↔
      IsRandomizedTest δStar ∧ sSup (powerFun μ f δStar '' Θ₀) ≤ α ∧
        ∀ δ, IsRandomizedTest δ → sSup (powerFun μ f δ '' Θ₀) ≤ α →
          ∫ θ : Θ₁, g (powerFun μ f δ θ) ∂Λ₁ ≤ ∫ θ : Θ₁, g (powerFun μ f δStar θ) ∂Λ₁ := by
  rw [isOptimalCompositeSup_iff]
  refine ⟨fun ⟨hδStar, hle, hopt⟩ ↦
      ⟨hδStar, (hf.csSup_powerFun_image_le_iff hδStar hΘ₀ α).mpr hle,
        fun δ hδ hδle ↦ hopt δ hδ ((hf.csSup_powerFun_image_le_iff hδ hΘ₀ α).mp hδle)⟩,
    fun ⟨hδStar, hle, hopt⟩ ↦
      ⟨hδStar, (hf.csSup_powerFun_image_le_iff hδStar hΘ₀ α).mp hle,
        fun δ hδ hδle ↦ hopt δ hδ ((hf.csSup_powerFun_image_le_iff hδ hΘ₀ α).mpr hδle)⟩⟩

/-! ### 4. Single-Parameter Exponential Family -/

/-- Natural parameter domain `𝒟 = {θ ∈ ℝ | ∫ h(y) exp(θ T(y)) dμ(y) < ∞}` of a single-parameter
exponential family. -/
def expFamilyDomain {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) : Set ℝ :=
  {θ : ℝ | Integrable (fun y ↦ h y * Real.exp (θ * T y)) μ}

/-- Definitional unfolding of `expFamilyDomain`. -/
theorem expFamilyDomain_def {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (h T : Y → ℝ) :
    expFamilyDomain μ h T = {θ : ℝ | Integrable (fun y ↦ h y * Real.exp (θ * T y)) μ} := (rfl)

/-- Membership characterization for `expFamilyDomain`. -/
@[simp, grind =] theorem mem_expFamilyDomain_iff {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} {θ : ℝ} :
    θ ∈ expFamilyDomain μ h T ↔ Integrable (fun y ↦ h y * Real.exp (θ * T y)) μ := (Iff.rfl)

/-- Normalizing constant `c(θ) = (∫ h(y) exp(θ T(y)) dμ(y))⁻¹` of a single-parameter exponential
family. -/
noncomputable def expFamilyNormConst {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ : ℝ) : ℝ :=
  (∫ y, h y * Real.exp (θ * T y) ∂μ)⁻¹

/-- Unapplied definitional equality for `expFamilyNormConst`. -/
theorem expFamilyNormConst_def {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (h T : Y → ℝ) :
    expFamilyNormConst μ h T = fun θ ↦ (∫ y, h y * Real.exp (θ * T y) ∂μ)⁻¹ := (rfl)

/-- Evaluation of `expFamilyNormConst`. -/
@[simp, grind =] theorem expFamilyNormConst_apply {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ : ℝ) :
    expFamilyNormConst μ h T θ = (∫ y, h y * Real.exp (θ * T y) ∂μ)⁻¹ := (rfl)

/-- Single-parameter exponential family density `f_θ(y) = c(θ) h(y) exp(θ T(y))`. -/
noncomputable def expFamilyDensity {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ : ℝ) (y : Y) : ℝ :=
  expFamilyNormConst μ h T θ * h y * Real.exp (θ * T y)

/-- Unapplied definitional equality for `expFamilyDensity`. -/
theorem expFamilyDensity_def {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ : ℝ) :
    expFamilyDensity μ h T θ = fun y ↦ expFamilyNormConst μ h T θ * h y * Real.exp (θ * T y) :=
  (rfl)

/-- Pointwise evaluation of `expFamilyDensity`. -/
@[simp, grind =] theorem expFamilyDensity_apply {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) (θ : ℝ) (y : Y) :
    expFamilyDensity μ h T θ y = expFamilyNormConst μ h T θ * h y * Real.exp (θ * T y) := (rfl)

/-- Convexity of the natural parameter domain `expFamilyDomain μ h T`. -/
theorem convex_expFamilyDomain {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (h T : Y → ℝ) : Convex ℝ (expFamilyDomain μ h T) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_smul, zero_add] at hab ⊢; rwa [hab, one_smul]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_smul, add_zero] at hab ⊢; rwa [hab, one_smul]
  rw [mem_expFamilyDomain_iff] at hθ₁ hθ₂ ⊢
  simp only [smul_eq_mul]
  let F : ℝ × ℝ → ℝ := fun p ↦
    (max p.1 0) ^ a * (max p.2 0) ^ b - (max (-p.1) 0) ^ a * (max (-p.2) 0) ^ b
  have hF_cont : Continuous F :=
    (((continuous_fst.max continuous_const).rpow_const fun _ ↦ Or.inr ha).mul
      ((continuous_snd.max continuous_const).rpow_const fun _ ↦ Or.inr hb)).sub
      (((continuous_fst.neg.max continuous_const).rpow_const fun _ ↦ Or.inr ha).mul
        ((continuous_snd.neg.max continuous_const).rpow_const fun _ ↦ Or.inr hb))
  have hF_eq : (fun y ↦ h y * Real.exp ((a * θ₁ + b * θ₂) * T y)) =
      fun y ↦ F (h y * Real.exp (θ₁ * T y), h y * Real.exp (θ₂ * T y)) := by
    ext y; symm; simp only [F]
    have he₁ : 0 < Real.exp (θ₁ * T y) := Real.exp_pos _
    have he₂ : 0 < Real.exp (θ₂ * T y) := Real.exp_pos _
    have hexp : Real.exp (θ₁ * T y) ^ a * Real.exp (θ₂ * T y) ^ b =
        Real.exp ((a * θ₁ + b * θ₂) * T y) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    rcases le_or_gt 0 (h y) with hpos | hneg
    · rw [max_eq_left (mul_nonneg hpos he₁.le), max_eq_left (mul_nonneg hpos he₂.le),
        max_eq_right (neg_nonpos.mpr (mul_nonneg hpos he₁.le)),
        max_eq_right (neg_nonpos.mpr (mul_nonneg hpos he₂.le)),
        Real.zero_rpow ha_pos.ne', zero_mul, sub_zero,
        Real.mul_rpow hpos he₁.le, Real.mul_rpow hpos he₂.le]
      calc h y ^ a * Real.exp (θ₁ * T y) ^ a * (h y ^ b * Real.exp (θ₂ * T y) ^ b)
        _ = (h y ^ a * h y ^ b) * (Real.exp (θ₁ * T y) ^ a * Real.exp (θ₂ * T y) ^ b) := by ring
        _ = h y * Real.exp ((a * θ₁ + b * θ₂) * T y) := by
            rw [← Real.rpow_add_of_nonneg hpos ha hb, hab, Real.rpow_one, hexp]
    · have hnh : 0 ≤ -h y := neg_nonneg.mpr hneg.le
      rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hneg.le he₁.le),
        max_eq_right (mul_nonpos_of_nonpos_of_nonneg hneg.le he₂.le),
        Real.zero_rpow ha_pos.ne', zero_mul, zero_sub,
        show -(h y * Real.exp (θ₁ * T y)) = (-h y) * Real.exp (θ₁ * T y) by ring,
        show -(h y * Real.exp (θ₂ * T y)) = (-h y) * Real.exp (θ₂ * T y) by ring,
        max_eq_left (mul_nonneg hnh he₁.le), max_eq_left (mul_nonneg hnh he₂.le),
        Real.mul_rpow hnh he₁.le, Real.mul_rpow hnh he₂.le]
      calc -((-h y) ^ a * Real.exp (θ₁ * T y) ^ a * ((-h y) ^ b * Real.exp (θ₂ * T y) ^ b))
        _ = -(((-h y) ^ a * (-h y) ^ b) *
            (Real.exp (θ₁ * T y) ^ a * Real.exp (θ₂ * T y) ^ b)) := by ring
        _ = h y * Real.exp ((a * θ₁ + b * θ₂) * T y) := by
            rw [← Real.rpow_add_of_nonneg hnh ha hb, hab, Real.rpow_one, hexp]; ring
  have haesm : AEStronglyMeasurable
      (fun y ↦ h y * Real.exp ((a * θ₁ + b * θ₂) * T y)) μ := by
    rw [hF_eq]
    exact hF_cont.comp_aestronglyMeasurable
      (hθ₁.aestronglyMeasurable.prodMk hθ₂.aestronglyMeasurable)
  refine ((hθ₁.norm.const_mul a).add (hθ₂.norm.const_mul b)).mono' haesm ?_
  exact Filter.Eventually.of_forall fun y ↦ by
    have hexp_le : Real.exp ((a * θ₁ + b * θ₂) * T y) ≤
        a * Real.exp (θ₁ * T y) + b * Real.exp (θ₂ * T y) := by
      have hconv := convexOn_exp.2 (mem_univ (θ₁ * T y)) (mem_univ (θ₂ * T y)) ha hb hab
      simpa [smul_eq_mul, add_mul, mul_assoc] using hconv
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |h y| * Real.exp ((a * θ₁ + b * θ₂) * T y)
      _ ≤ |h y| * (a * Real.exp (θ₁ * T y) + b * Real.exp (θ₂ * T y)) :=
          mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
      _ = a * (|h y| * Real.exp (θ₁ * T y)) + b * (|h y| * Real.exp (θ₂ * T y)) := by ring

/-- Strict positivity of `expFamilyNormConst μ h T θ` when `h ≥ 0`, `{y | 0 < h y}` has positive
`μ`-measure, and `θ ∈ expFamilyDomain μ h T`. -/
theorem expFamilyNormConst_pos {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {θ : ℝ} (hθ : θ ∈ expFamilyDomain μ h T) :
    0 < expFamilyNormConst μ h T θ := by
  rw [expFamilyNormConst_apply, inv_pos]
  rw [mem_expFamilyDomain_iff] at hθ
  have hnonneg : 0 ≤ᵐ[μ] fun y ↦ h y * Real.exp (θ * T y) :=
    Filter.Eventually.of_forall fun y ↦ mul_nonneg (hh_nonneg y) (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hθ]
  have hsupp : Function.support (fun y ↦ h y * Real.exp (θ * T y)) = {y | 0 < h y} := by
    ext y
    change h y * Real.exp (θ * T y) ≠ 0 ↔ 0 < h y
    rw [mul_ne_zero_iff]
    exact ⟨fun ⟨hne, _⟩ ↦ lt_of_le_of_ne (hh_nonneg y) hne.symm,
      fun hpos ↦ ⟨hpos.ne', (Real.exp_pos _).ne'⟩⟩
  rw [hsupp]
  exact pos_iff_ne_zero.mpr hh_pos

/-- Nonnegativity of `expFamilyDensity` whenever `h ≥ 0`. -/
theorem expFamilyDensity_nonneg {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y) (θ : ℝ) (y : Y) :
    0 ≤ expFamilyDensity μ h T θ y := by
  rw [expFamilyDensity_apply, expFamilyNormConst_apply]
  have hint : 0 ≤ ∫ z, h z * Real.exp (θ * T z) ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg (hh_nonneg z) (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hint) (hh_nonneg y)) (Real.exp_pos _).le

/-- Unit total integral `∫ expFamilyDensity μ h T θ y dμ(y) = 1` on `expFamilyDomain`. -/
theorem integral_expFamilyDensity {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} {h T : Y → ℝ} (hh_nonneg : ∀ y, 0 ≤ h y)
    (hh_pos : μ {y | 0 < h y} ≠ 0) {θ : ℝ} (hθ : θ ∈ expFamilyDomain μ h T) :
    ∫ y, expFamilyDensity μ h T θ y ∂μ = 1 := by
  have hpos := expFamilyNormConst_pos hh_nonneg hh_pos hθ
  have heq : (fun y ↦ expFamilyDensity μ h T θ y) =
      fun y ↦ expFamilyNormConst μ h T θ * (h y * Real.exp (θ * T y)) := by
    ext y; simp [expFamilyDensity_apply, mul_assoc]
  rw [heq, integral_const_mul]
  rw [expFamilyNormConst_apply] at hpos ⊢
  exact inv_mul_cancel₀ (inv_pos.mp hpos).ne'

/-- Restriction of `expFamilyDensity μ h T` to any subset `Θ ⊆ expFamilyDomain μ h T` forms an
`IsDensityFamily` when `μ` is `σ`-finite, `h ≥ 0` and `T` are measurable, and `μ {h > 0} ≠ 0`. -/
theorem isDensityFamily_expFamilyDensity {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {h T : Y → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ y, 0 ≤ h y) (hT_meas : Measurable T) (hh_pos : μ {y | 0 < h y} ≠ 0)
    {Θ : Set ℝ} (hΘ : Θ ⊆ expFamilyDomain μ h T) :
    IsDensityFamily μ (fun θ : Θ ↦ expFamilyDensity μ h T θ) := by
  refine ⟨?_, fun θ y ↦ expFamilyDensity_nonneg hh_nonneg θ y,
    fun θ ↦ integral_expFamilyDensity hh_nonneg hh_pos (hΘ θ.2)⟩
  have hprod : Measurable (Function.uncurry fun (θ : ℝ) (y : Y) ↦ h y * Real.exp (θ * T y)) :=
    (hh_meas.comp measurable_snd).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.mul (hT_meas.comp measurable_snd)))
  have hnorm_meas : Measurable (expFamilyNormConst μ h T) :=
    hprod.stronglyMeasurable.integral_prod_right.measurable.inv
  change Measurable (fun p : Θ × Y ↦
    expFamilyNormConst μ h T p.1 * h p.2 * Real.exp ((p.1 : ℝ) * T p.2))
  exact ((hnorm_meas.comp (measurable_subtype_coe.comp measurable_fst)).mul
    (hh_meas.comp measurable_snd)).mul
    (Real.continuous_exp.measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).mul (hT_meas.comp measurable_snd)))

end Papers.arxiv_2505_17851
