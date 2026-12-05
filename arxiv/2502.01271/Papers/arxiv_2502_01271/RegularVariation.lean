module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victory Idowu,
"On tail dependence parameters for non-continuous and autocorrelated margins",
arXiv:2502.01271 (v1), https://arxiv.org/abs/2502.01271.
Original paper copyright (c) 2025 Victory Idowu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv-2502.01271/README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib

import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Tail Quantile Functions and Bivariate Regular Variation

This module formalizes the tail quantile function and non-standard / standard bivariate regular
variation definitions in Section 2 (`\label{def:c1b-non-standardBRV}`, `main.tex:120-132`) of
Victory Idowu, *On tail dependence parameters for non-continuous and autocorrelated margins*
(`arXiv:2502.01271v1`):

* `tailQuantile`: generalized inverse `U_μ(x) = inf { y ∈ ℝ | survivalFun μ y ≤ 1 / x }`, quantile
  bridge on `(1, ∞)`, monotonicity, nonnegativity on `[0, ∞)`-supported laws, eventual
  positivity, atomless inversion, and exact evaluation on `paretoMeasure 1 α`.
* `IsBivariateExponentMeasure`, `bivariateTailRescale`, `IsNonStandardBivariateRV`, and
  `IsStandardBivariateRV`: non-degenerate bivariate exponent measures on `ℝ₊² = NNReal × NNReal`,
  marginal tail-quantile rescaling, non-standard and standard bivariate regular variation, and
  their equivalence under identical marginal distributions.

## Main declarations

* `Papers.«arxiv-2502.01271».tailQuantile`, `Papers.«arxiv-2502.01271».tailQuantile_eq_quantile`,
  `Papers.«arxiv-2502.01271».monotoneOn_tailQuantile`,
  `Papers.«arxiv-2502.01271».tailQuantile_nonneg_of_Iio_zero_null`,
  `Papers.«arxiv-2502.01271».eventually_tailQuantile_pos`,
  `Papers.«arxiv-2502.01271».cdf_tailQuantile_of_noAtoms`,
  `Papers.«arxiv-2502.01271».survivalFun_tailQuantile_of_noAtoms`,
  `Papers.«arxiv-2502.01271».tailQuantile_paretoMeasure_one`: tail quantile function and Pareto
  benchmark.
* `Papers.«arxiv-2502.01271».IsBivariateExponentMeasure`,
  `Papers.«arxiv-2502.01271».bivariateTailRescale`,
  `Papers.«arxiv-2502.01271».IsNonStandardBivariateRV`,
  `Papers.«arxiv-2502.01271».IsStandardBivariateRV`,
  `Papers.«arxiv-2502.01271».isStandardBivariateRV_iff_isNonStandardBivariateRV`: exponent
  measures, non-standard vs. standard bivariate regular variation, and marginal-equality
  equivalence.

## Source correspondence

* Section 2 (`\label{sec:c1b-copulatheory-taildependence}`), Definition 4
  (`\label{def:c1b-non-standardBRV}`, `main.tex:120-127`) and Equation (4) (`main.tex:129-132`) of
  `arXiv:2502.01271v1`: `tailQuantile`, `tailQuantile_eq_quantile`, `monotoneOn_tailQuantile`,
  `tailQuantile_nonneg_of_Iio_zero_null`, `eventually_tailQuantile_pos`,
  `cdf_tailQuantile_of_noAtoms`, `survivalFun_tailQuantile_of_noAtoms`,
  `tailQuantile_paretoMeasure_one`, `IsBivariateExponentMeasure`, `bivariateTailRescale`,
  `IsNonStandardBivariateRV`, `IsStandardBivariateRV`, and
  `isStandardBivariateRV_iff_isNonStandardBivariateRV`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_01271

section BivariateRegularVariation

/-- The **tail quantile function** `U_μ(x) = inf { y ∈ ℝ | survivalFun μ y ≤ 1 / x }` of a real
measure `μ`. -/
def tailQuantile (μ : Measure ℝ) (x : ℝ) : ℝ := sInf {y : ℝ | survivalFun μ y ≤ 1 / x}

/-- Definitional unfolding of `tailQuantile`. -/
theorem tailQuantile_def (μ : Measure ℝ) (x : ℝ) :
    tailQuantile μ x = sInf {y : ℝ | survivalFun μ y ≤ 1 / x} := (rfl)

/-- For `1 < x`, the tail quantile `tailQuantile μ x` equals `μ.quantile (1 - 1 / x)`. -/
theorem tailQuantile_eq_quantile (μ : Measure ℝ) {x : ℝ} (hx : 1 < x) :
    tailQuantile μ x = μ.quantile (1 - 1 / x) := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have ht0 : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
  have ht1 : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx_pos)
  have hset : {y : ℝ | survivalFun μ y ≤ 1 / x} = Set.Ici (μ.quantile (1 - 1 / x)) := by
    rw [← μ.setOf_le_cdf_eq_Ici ht0 ht1]
    ext y
    simp only [Set.mem_ofPred_eq, survivalFun_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [tailQuantile_def, hset, csInf_Ici]

/-- Monotonicity of `tailQuantile μ` on `Set.Ioi 1`. -/
theorem monotoneOn_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MonotoneOn (tailQuantile μ) (Set.Ioi 1) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hx₁_pos : 0 < x₁ := zero_lt_one.trans hx₁
  have ht₁0 : 0 < 1 - 1 / x₁ := sub_pos.mpr ((div_lt_one hx₁_pos).mpr hx₁)
  have ht₁1 : 1 - 1 / x₁ < 1 := sub_lt_self 1 (one_div_pos.mpr hx₁_pos)
  have ht₂1 : 1 - 1 / x₂ < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hx₂))
  rw [tailQuantile_eq_quantile μ hx₁, tailQuantile_eq_quantile μ hx₂,
    μ.quantile_le_iff ht₁0 ht₁1, cdf_eq_real]
  exact (sub_le_sub_left (one_div_le_one_div_of_le hx₁_pos hle) 1).trans
    (cdf_eq_real μ _ ▸ μ.le_cdf_quantile ht₂1)

/-- For any probability measure `μ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) and `1 < x`,
`0 ≤ tailQuantile μ x`. -/
theorem tailQuantile_nonneg_of_Iio_zero_null {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : 1 < x) : 0 ≤ tailQuantile μ x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have ht0 : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx)
  have ht1 : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx_pos)
  have hae : ∀ᵐ y ∂μ, y ∈ Set.Ici (0 : ℝ) := by rw [ae_iff]; convert h0 using 2; ext y; simp
  rw [tailQuantile_eq_quantile μ hx]
  exact ordConnected_Ici.quantile_mem hae ht0 ht1

/-- If `cdf μ 0 < 1`, then `0 < tailQuantile μ x` eventually as `x → ∞`. -/
theorem eventually_tailQuantile_pos {μ : Measure ℝ}
    (h0 : cdf μ 0 < 1) : ∀ᶠ x in atTop, 0 < tailQuantile μ x := by
  have h1m : 0 < 1 - cdf μ 0 := sub_pos.mpr h0
  filter_upwards [eventually_gt_atTop (max 1 (1 / (1 - cdf μ 0)))] with x hx
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hdiv : 1 / x < 1 - cdf μ 0 := (one_div_lt hx_pos h1m).mpr ((le_max_right _ _).trans_lt hx)
  have ht0 : 0 < 1 - 1 / x := sub_pos.mpr ((div_lt_one hx_pos).mpr hx1)
  have ht1 : 1 - 1 / x < 1 := sub_lt_self 1 (one_div_pos.mpr hx_pos)
  rw [tailQuantile_eq_quantile μ hx1, Measure.lt_quantile_iff μ ht0 ht1]
  linarith

/-- For an atomless probability measure `μ` on `ℝ` and `1 < x`,
`cdf μ (tailQuantile μ x) = 1 - 1 / x`. -/
theorem cdf_tailQuantile_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {x : ℝ} (hx : 1 < x) :
    cdf μ (tailQuantile μ x) = 1 - 1 / x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  rw [tailQuantile_eq_quantile μ hx]
  exact μ.cdf_quantile_of_noAtoms (sub_pos.mpr ((div_lt_one hx_pos).mpr hx))
    (sub_lt_self 1 (one_div_pos.mpr hx_pos))

/-- For an atomless probability measure `μ` on `ℝ` and `1 < x`,
`survivalFun μ (tailQuantile μ x) = 1 / x`. -/
theorem survivalFun_tailQuantile_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {x : ℝ} (hx : 1 < x) :
    survivalFun μ (tailQuantile μ x) = 1 / x := by
  rw [survivalFun_def, cdf_tailQuantile_of_noAtoms μ hx]; ring

/-- **Pareto benchmark for `tailQuantile`**: for the unit-scale Pareto law `paretoMeasure 1 α`
(`0 < α`) and every `1 < x`, `tailQuantile (paretoMeasure 1 α) x = x ^ (1 / α)`. -/
theorem tailQuantile_paretoMeasure_one {α x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    tailQuantile (paretoMeasure 1 α) x = x ^ (1 / α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hu : 1 - 1 / x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hx_pos).mpr hx), sub_lt_self 1 (one_div_pos.mpr hx_pos)⟩
  have hnull : NullSingletonClass (paretoMeasure 1 α) := ⟨fun z ↦ by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton z),
      Measure.restrict_singleton' (μ := volume), lintegral_zero_measure]⟩
  have hcont : Continuous (cdf (paretoMeasure 1 α)) :=
    Measure.continuous_cdf_of_noAtoms (paretoMeasure 1 α)
  have hmono : StrictMonoOn (cdf (paretoMeasure 1 α)) (Set.Ici 1) := by
    intro a ha b hb hab
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα a,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα b,
      ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb), sub_lt_sub_iff_left]
    exact Real.rpow_lt_rpow (div_nonneg zero_le_one (zero_lt_one.trans_le hb).le)
      (one_div_lt_one_div_of_lt (zero_lt_one.trans_le ha) hab) hα
  rw [tailQuantile_eq_quantile (paretoMeasure 1 α) hx]
  refine ((paretoMeasure 1 α).quantile_eq_iff_of_ae_mem_of_strictMonoOn ordConnected_Ici
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α) hcont hmono hu).mpr ⟨?_, ?_⟩
  · exact Real.one_le_rpow hx.le (one_div_nonneg.mpr hα.le)
  · have hge1 : 1 ≤ x ^ (1 / α) := Real.one_le_rpow hx.le (one_div_nonneg.mpr hα.le)
    rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα (x ^ (1 / α)),
      ite_eq_right (not_lt.mpr hge1), sub_right_inj, one_div,
      Real.inv_rpow (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le,
      one_div_mul_cancel hα.ne', Real.rpow_one, one_div]

/-- Predicate asserting that `ν` is a non-degenerate bivariate exponent measure on
`ℝ₊² = NNReal × NNReal`: `ν ≠ 0`, `ν {(0, 0)} = 0`, and `ν B < ⊤` whenever `(0, 0) ∉ closure B`. -/
def IsBivariateExponentMeasure (ν : Measure (NNReal × NNReal)) : Prop :=
  ν ≠ 0 ∧ ν {(0, 0)} = 0 ∧ ∀ B : Set (NNReal × NNReal), (0 : NNReal × NNReal) ∉ closure B → ν B < ⊤

/-- Definitional unfolding of `IsBivariateExponentMeasure`. -/
theorem isBivariateExponentMeasure_def (ν : Measure (NNReal × NNReal)) :
    IsBivariateExponentMeasure ν = (ν ≠ 0 ∧ ν {(0, 0)} = 0 ∧
      ∀ B : Set (NNReal × NNReal), (0 : NNReal × NNReal) ∉ closure B → ν B < ⊤) := (rfl)

@[simp, grind =]
theorem isBivariateExponentMeasure_iff {ν : Measure (NNReal × NNReal)} :
    IsBivariateExponentMeasure ν ↔ ν ≠ 0 ∧ ν {(0, 0)} = 0 ∧
      ∀ B : Set (NNReal × NNReal), (0 : NNReal × NNReal) ∉ closure B → ν B < ⊤ := Iff.rfl

/-- Marginal tail-quantile rescaling `(X / U_X(x), Y / U_Y(x))` into `NNReal × NNReal`. -/
def bivariateTailRescale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (x : ℝ)
    (ω : Ω) : NNReal × NNReal :=
  (Real.toNNReal (X ω / tailQuantile (μ.map X) x), Real.toNNReal (Y ω / tailQuantile (μ.map Y) x))

/-- Definitional unfolding of `bivariateTailRescale`. -/
theorem bivariateTailRescale_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (x : ℝ) (ω : Ω) : bivariateTailRescale μ X Y x ω =
      (Real.toNNReal (X ω / tailQuantile (μ.map X) x),
        Real.toNNReal (Y ω / tailQuantile (μ.map Y) x)) := (rfl)

@[simp, grind =]
theorem bivariateTailRescale_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (x : ℝ) (ω : Ω) : bivariateTailRescale μ X Y x ω =
      (Real.toNNReal (X ω / tailQuantile (μ.map X) x),
        Real.toNNReal (Y ω / tailQuantile (μ.map Y) x)) := (rfl)

/-- **Non-Standard Bivariate Regular Variation**: `(X, Y)` is `μ`-a.e. nonnegative with eventually
positive marginal tail quantiles `U_X(x), U_Y(x) > 0`, `ν` is a non-degenerate bivariate exponent
measure on `ℝ₊²`, and `x * ℙ((X / U_X(x), Y / U_Y(x)) ∈ B) → ν(B)` as `x → ∞` for every Borel set
`B ⊆ ℝ₊²` bounded away from `(0, 0)` with `ν(∂B) = 0`. -/
def IsNonStandardBivariateRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (ν : Measure (NNReal × NNReal)) : Prop :=
  (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
    (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x ∧ 0 < tailQuantile (μ.map Y) x) ∧
    IsBivariateExponentMeasure ν ∧
    ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
      ν (frontier B) = 0 →
      Tendsto (fun x : ℝ ↦ x * μ.real {ω | bivariateTailRescale μ X Y x ω ∈ B})
        atTop (𝓝 (ν.real B))

/-- Definitional unfolding of `IsNonStandardBivariateRV`. -/
theorem isNonStandardBivariateRV_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (ν : Measure (NNReal × NNReal)) :
    IsNonStandardBivariateRV μ X Y ν =
      ((∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
        (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x ∧ 0 < tailQuantile (μ.map Y) x) ∧
        IsBivariateExponentMeasure ν ∧
        ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
          ν (frontier B) = 0 →
          Tendsto (fun x : ℝ ↦ x * μ.real {ω | bivariateTailRescale μ X Y x ω ∈ B})
            atTop (𝓝 (ν.real B))) := (rfl)

@[simp, grind =]
theorem isNonStandardBivariateRV_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {ν : Measure (NNReal × NNReal)} :
    IsNonStandardBivariateRV μ X Y ν ↔
      (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
        (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x ∧ 0 < tailQuantile (μ.map Y) x) ∧
        IsBivariateExponentMeasure ν ∧
        ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
          ν (frontier B) = 0 →
          Tendsto (fun x : ℝ ↦ x * μ.real {ω | bivariateTailRescale μ X Y x ω ∈ B})
            atTop (𝓝 (ν.real B)) := Iff.rfl

/-- **Standard Bivariate Regular Variation**: `X` and `Y` are identically distributed and
`μ`-a.e. nonnegative with eventually positive common tail quantile `U(x) = U_X(x) > 0`, `ν` is a
non-degenerate bivariate exponent measure on `ℝ₊²`, and
`x * ℙ((X / U(x), Y / U(x)) ∈ B) → ν(B)` as `x → ∞` for every Borel set `B ⊆ ℝ₊²` bounded away
from `(0, 0)` with `ν(∂B) = 0`. -/
def IsStandardBivariateRV {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ)
    (ν : Measure (NNReal × NNReal)) : Prop :=
  IdentDistrib X Y μ μ ∧
    (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
    (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x) ∧
    IsBivariateExponentMeasure ν ∧
    ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
      ν (frontier B) = 0 →
      Tendsto (fun x : ℝ ↦ x * μ.real {ω |
        (Real.toNNReal (X ω / tailQuantile (μ.map X) x),
          Real.toNNReal (Y ω / tailQuantile (μ.map X) x)) ∈ B})
        atTop (𝓝 (ν.real B))

/-- Definitional unfolding of `IsStandardBivariateRV`. -/
theorem isStandardBivariateRV_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (ν : Measure (NNReal × NNReal)) :
    IsStandardBivariateRV μ X Y ν =
      (IdentDistrib X Y μ μ ∧
        (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
        (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x) ∧
        IsBivariateExponentMeasure ν ∧
        ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
          ν (frontier B) = 0 →
          Tendsto (fun x : ℝ ↦ x * μ.real {ω |
            (Real.toNNReal (X ω / tailQuantile (μ.map X) x),
              Real.toNNReal (Y ω / tailQuantile (μ.map X) x)) ∈ B})
            atTop (𝓝 (ν.real B))) := (rfl)

@[simp, grind =]
theorem isStandardBivariateRV_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {ν : Measure (NNReal × NNReal)} :
    IsStandardBivariateRV μ X Y ν ↔
      IdentDistrib X Y μ μ ∧
        (∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω) ∧
        (∀ᶠ x in atTop, 0 < tailQuantile (μ.map X) x) ∧
        IsBivariateExponentMeasure ν ∧
        ∀ B : Set (NNReal × NNReal), MeasurableSet B → (0 : NNReal × NNReal) ∉ closure B →
          ν (frontier B) = 0 →
          Tendsto (fun x : ℝ ↦ x * μ.real {ω |
            (Real.toNNReal (X ω / tailQuantile (μ.map X) x),
              Real.toNNReal (Y ω / tailQuantile (μ.map X) x)) ∈ B})
            atTop (𝓝 (ν.real B)) := Iff.rfl

/-- Under identical marginal distributions `IdentDistrib X Y μ μ`, standard bivariate regular
variation (`IsStandardBivariateRV`) is equivalent to non-standard bivariate regular variation
(`IsNonStandardBivariateRV`). -/
theorem isStandardBivariateRV_iff_isNonStandardBivariateRV {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℝ} {ν : Measure (NNReal × NNReal)} (hid : IdentDistrib X Y μ μ) :
    IsStandardBivariateRV μ X Y ν ↔ IsNonStandardBivariateRV μ X Y ν := by
  have hmap : μ.map Y = μ.map X := hid.map_eq.symm
  simp only [isStandardBivariateRV_iff, isNonStandardBivariateRV_iff, bivariateTailRescale_apply,
    hmap, and_self]
  exact ⟨fun ⟨_, hae, hpos, hν, hlim⟩ ↦ ⟨hae, hpos, hν, hlim⟩,
    fun ⟨hae, hpos, hν, hlim⟩ ↦ ⟨hid, hae, hpos, hν, hlim⟩⟩

end BivariateRegularVariation

end Papers.arxiv_2502_01271
