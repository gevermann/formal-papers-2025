module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Selk, "Reweighting metric measure
   spaces and Onsager-Machlup", arXiv:2510.10591, https://arxiv.org/abs/2510.10591. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real

/-!
# Onsager–Machlup Functionals and Measure Reweighting on Metric Measure Spaces

This module formalizes the definition and foundational properties of Onsager–Machlup functionals on
metric measure spaces, their transformation under exponential reweighting of the measure with a
fixed metric, the invariance of polynomial and stretched-exponential small-ball asymptotics under
measure reweighting, and the canonical Euclidean and atomic examples, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10591.IsOnsagerMachlupOn`: predicate asserting that `OM : X → ℝ` is an
  Onsager–Machlup functional of `(X, d, μ)` on `Z ⊆ X` via small-ball measure ratios.
* `Papers.arxiv_2510_10591.IsOnsagerMachlupWith`: explicit-metric variant of
  `IsOnsagerMachlupOn` taking `d : MetricSpace X` as an argument.
* `Papers.arxiv_2510_10591.IsOnsagerMachlupOn.eventually_ball_pos_and_ne_top`: small balls around
  points of `Z` automatically have strictly positive, finite measure.
* `Papers.arxiv_2510_10591.isOnsagerMachlupOn_iff_ennreal`: equivalence between real-valued and
  `ℝ≥0∞`-valued small-ball ratio limits.
* `Papers.arxiv_2510_10591.IsOnsagerMachlupOn.exists_eq_add_const` and
  `Papers.arxiv_2510_10591.IsOnsagerMachlupOn.iff_exists_eq_add_const`: uniqueness of the
  Onsager–Machlup functional on `Z` up to an additive constant.
* `Papers.arxiv_2510_10591.reweightMeasure`: exponential measure reweighting `e^{-V} μ₀` defined
  via `Measure.withDensity`.
* `Papers.arxiv_2510_10591.IsOnsagerMachlupOn.reweightMeasure_of_continuousAt` and
  `Papers.arxiv_2510_10591.fixed_metric_onsagerMachlup`: transformation `OM = OM₀ + V` under
  exponential measure reweighting with fixed metric.
* `Papers.arxiv_2510_10591.isOnsagerMachlupOn_neg_log_singleton`: atomic finite measure example
  with Onsager–Machlup functional `x ↦ -log (μ {x})` on `{x | 0 < μ {x}}`.
* `Papers.arxiv_2510_10591.isOnsagerMachlupOn_euclidean_volume`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupOn_euclidean_reweight`,
  `Papers.arxiv_2510_10591.isOnsagerMachlupOn_euclidean_reweight_ae`, and
  `Papers.arxiv_2510_10591.tendsto_euclidean_volume_ball_ratio`: Euclidean Lebesgue measure,
  exponentially weighted Lebesgue measure `e^{-f} λ` (for continuous and locally integrable
  `e^{-f}`), and polynomial small-ball scaling `C^n`.

## Source correspondence

* Definition 1.1 (`eq:raio`) and additive-constant remark (`main.tex` lines 30–38):
  `IsOnsagerMachlupOn`, `IsOnsagerMachlupWith`, `isOnsagerMachlupOn_iff_ennreal`,
  `IsOnsagerMachlupOn.add_const`, `IsOnsagerMachlupOn.exists_eq_add_const`.
* Motivating examples (`main.tex` lines 39–40) and Euclidean small-ball scaling (Remark 1.4):
  `isOnsagerMachlupOn_neg_log_singleton`, `isOnsagerMachlupOn_euclidean_volume`,
  `isOnsagerMachlupOn_euclidean_reweight`, `isOnsagerMachlupOn_euclidean_reweight_ae`,
  `tendsto_euclidean_volume_ball_ratio`.
* Theorem 1.2 (`thm:fixed-metric`, `main.tex` lines 42–44): `reweightMeasure`,
  `IsOnsagerMachlupOn.reweightMeasure_of_continuousAt`, `fixed_metric_onsagerMachlup`.
* Fixed-metric small-ball transfer steps from Section 2 (`main.tex` lines 82–96, 112–126):
  `IsOnsagerMachlupOn.tendsto_ball_scaling_of_mem`,
  `tendsto_reweightMeasure_ball_scaling_of_continuousAt`,
  `IsOnsagerMachlupOn.tendsto_rpow_mul_log_ball_of_mem`,
  `tendsto_rpow_mul_log_reweightMeasure_ball_of_continuousAt`.
-/

public section

namespace Papers.arxiv_2510_10591

open Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Onsager–Machlup functionals on metric measure spaces -/

/-- A function `OM : X → ℝ` is an Onsager–Machlup functional of `(X, d, μ)` on `Z ⊆ X` if for all
`x, y ∈ Z`, the small-ball measure ratio `μ(B(r, x)) / μ(B(r, y))` converges to
`exp(OM(y) - OM(x))` as `r → 0⁺`. -/
@[nolint defsWithUnderscore]
def IsOnsagerMachlupOn {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Z : Set X) (OM : X → ℝ) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z,
    Filter.Tendsto (fun r ↦ μ.real (Metric.ball x r) / μ.real (Metric.ball y r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (OM y - OM x)))

/-- Explicit-metric variant of `IsOnsagerMachlupOn` taking `d : MetricSpace X` as an argument,
for comparing Onsager–Machlup functionals across conformally rescaled metrics on the same space. -/
@[nolint defsWithUnderscore]
def IsOnsagerMachlupWith {X : Type*} [MeasurableSpace X] (d : MetricSpace X)
    (μ : MeasureTheory.Measure X) (Z : Set X) (OM : X → ℝ) : Prop :=
  @IsOnsagerMachlupOn X d.toPseudoMetricSpace _ μ Z OM

/-- Unfolding characterization of `IsOnsagerMachlupOn`. -/
theorem isOnsagerMachlupOn_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Z : Set X) (OM : X → ℝ) :
    IsOnsagerMachlupOn μ Z OM ↔
      ∀ x ∈ Z, ∀ y ∈ Z,
        Filter.Tendsto (fun r ↦ μ.real (Metric.ball x r) / μ.real (Metric.ball y r))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (OM y - OM x))) := by
  rfl

/-- Unfolding characterization of `IsOnsagerMachlupWith`. -/
theorem isOnsagerMachlupWith_def {X : Type*} [MeasurableSpace X] (d : MetricSpace X)
    (μ : MeasureTheory.Measure X) (Z : Set X) (OM : X → ℝ) :
    IsOnsagerMachlupWith d μ Z OM ↔
      @IsOnsagerMachlupOn X d.toPseudoMetricSpace _ μ Z OM := by
  rfl

/-- Every function is vacuously an Onsager–Machlup functional on the empty set. -/
@[simp]
theorem isOnsagerMachlupOn_empty {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (OM : X → ℝ) :
    IsOnsagerMachlupOn μ ∅ OM := by
  simp [IsOnsagerMachlupOn]

/-- Every function is vacuously an Onsager–Machlup functional on the empty set for an explicit
metric `d`. -/
@[simp]
theorem isOnsagerMachlupWith_empty {X : Type*} [MeasurableSpace X] (d : MetricSpace X)
    (μ : MeasureTheory.Measure X) (OM : X → ℝ) :
    IsOnsagerMachlupWith d μ ∅ OM :=
  let _ := d; isOnsagerMachlupOn_empty μ OM

/-- At any point `z ∈ Z` where an Onsager–Machlup functional is defined, sufficiently small open
balls around `z` have strictly positive real-valued measure `μ.real (B(r, z)) > 0`. -/
theorem IsOnsagerMachlupOn.eventually_ball_real_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ}
    (h : IsOnsagerMachlupOn μ Z OM) {z : X} (hz : z ∈ Z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ.real (Metric.ball z r) := by
  have hlim := h z hz z hz
  rw [sub_self, Real.exp_zero] at hlim
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < μ.real (Metric.ball z r) / μ.real (Metric.ball z r) :=
    hlim.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hev] with r hr
  have hne : μ.real (Metric.ball z r) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hr
    exact lt_irrefl 0 hr
  exact lt_of_le_of_ne measureReal_nonneg hne.symm

/-- At any point `z ∈ Z` where an Onsager–Machlup functional is defined, sufficiently small open
balls around `z` have strictly positive and finite `ℝ≥0∞`-measure, ruling out `0 / 0` and
`∞ / ∞` degeneracies. -/
theorem IsOnsagerMachlupOn.eventually_ball_pos_and_ne_top {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ}
    (h : IsOnsagerMachlupOn μ Z OM) {z : X} (hz : z ∈ Z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball z r) ∧ μ (Metric.ball z r) ≠ ⊤ := by
  filter_upwards [h.eventually_ball_real_pos hz] with r hr
  have hne : (μ (Metric.ball z r)).toReal ≠ 0 := hr.ne'
  rw [ENNReal.toReal_ne_zero] at hne
  exact ⟨pos_iff_ne_zero.mpr hne.1, hne.2⟩

/-- Equivalence between `IsOnsagerMachlupOn` formulated via `μ.real` ratios in `ℝ` and the
corresponding small-ball ratio limit in `ℝ≥0∞`. -/
theorem isOnsagerMachlupOn_iff_ennreal {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (Z : Set X) (OM : X → ℝ) :
    IsOnsagerMachlupOn μ Z OM ↔
      ∀ x ∈ Z, ∀ y ∈ Z,
        Filter.Tendsto (fun r ↦ μ (Metric.ball x r) / μ (Metric.ball y r))
          (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp (OM y - OM x)))) := by
  constructor
  · intro h x hx y hy
    have hcont : Filter.Tendsto (fun r ↦ ENNReal.ofReal
          (μ.real (Metric.ball x r) / μ.real (Metric.ball y r)))
        (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal (Real.exp (OM y - OM x)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h x hx y hy)
    refine hcont.congr' ?_
    filter_upwards [h.eventually_ball_pos_and_ne_top hx,
      h.eventually_ball_pos_and_ne_top hy, h.eventually_ball_real_pos hy] with r hxr hyr hyreal
    rw [ENNReal.ofReal_div_of_pos hyreal, ofReal_measureReal hxr.2, ofReal_measureReal hyr.2]
  · intro h x hx y hy
    have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (h x hx y hy)
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at ht
    refine ht.congr (fun r ↦ ?_)
    simp [Measure.real, div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Positive rescaling `r ↦ c * r` maps `𝓝[>] 0` into `𝓝[>] 0`. -/
private theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous (fun r : ℝ ↦ c * r) := continuous_const.mul continuous_id'
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hc hr

/-- Precomposing the radius with multiplication by a positive constant `c > 0` preserves the
small-ball ratio limit of an Onsager–Machlup functional. -/
theorem IsOnsagerMachlupOn.tendsto_comp_mul_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ}
    (h : IsOnsagerMachlupOn μ Z OM) {x y : X} (hx : x ∈ Z) (hy : y ∈ Z)
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun r ↦ μ.real (Metric.ball x (c * r)) / μ.real (Metric.ball y (c * r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (OM y - OM x))) :=
  (h x hx y hy).comp (tendsto_const_mul_nhdsGT_zero hc)

/-- Adding a real constant `C` to an Onsager–Machlup functional yields another Onsager–Machlup
functional on the same set `Z`. -/
theorem IsOnsagerMachlupOn.add_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ}
    (h : IsOnsagerMachlupOn μ Z OM) (C : ℝ) :
    IsOnsagerMachlupOn μ Z (fun x ↦ OM x + C) := by
  intro x hx y hy
  simpa [add_sub_add_right_eq_sub] using h x hx y hy

/-- Adding a real constant `C` to an Onsager–Machlup functional for an explicit metric `d`
preserves `IsOnsagerMachlupWith`. -/
theorem IsOnsagerMachlupWith.add_const {X : Type*} [MeasurableSpace X] {d : MetricSpace X}
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ}
    (h : IsOnsagerMachlupWith d μ Z OM) (C : ℝ) :
    IsOnsagerMachlupWith d μ Z (fun x ↦ OM x + C) :=
  let _ := d; IsOnsagerMachlupOn.add_const h C

/-- Invariance of `IsOnsagerMachlupOn` under adding an arbitrary real constant `C`. -/
@[simp]
theorem isOnsagerMachlupOn_add_const_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ} (C : ℝ) :
    IsOnsagerMachlupOn μ Z (fun x ↦ OM x + C) ↔ IsOnsagerMachlupOn μ Z OM :=
  ⟨fun h ↦ by simpa using h.add_const (-C), fun h ↦ h.add_const C⟩

/-- Invariance of `IsOnsagerMachlupWith` under adding an arbitrary real constant `C`. -/
@[simp]
theorem isOnsagerMachlupWith_add_const_iff {X : Type*} [MeasurableSpace X] (d : MetricSpace X)
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM : X → ℝ} (C : ℝ) :
    IsOnsagerMachlupWith d μ Z (fun x ↦ OM x + C) ↔ IsOnsagerMachlupWith d μ Z OM :=
  let _ := d; isOnsagerMachlupOn_add_const_iff C

/-- `IsOnsagerMachlupOn` depends only on the values of `OM` on `Z`. -/
theorem IsOnsagerMachlupOn.congr_on {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM₁ OM₂ : X → ℝ}
    (hEq : Set.EqOn OM₁ OM₂ Z) :
    IsOnsagerMachlupOn μ Z OM₁ ↔ IsOnsagerMachlupOn μ Z OM₂ := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [← hEq hx, ← hEq hy]
    exact h x hx y hy
  · rw [hEq hx, hEq hy]
    exact h x hx y hy

/-- `IsOnsagerMachlupWith` depends only on the values of `OM` on `Z`. -/
theorem IsOnsagerMachlupWith.congr_on {X : Type*} [MeasurableSpace X] {d : MetricSpace X}
    {μ : MeasureTheory.Measure X} {Z : Set X} {OM₁ OM₂ : X → ℝ}
    (hEq : Set.EqOn OM₁ OM₂ Z) :
    IsOnsagerMachlupWith d μ Z OM₁ ↔ IsOnsagerMachlupWith d μ Z OM₂ :=
  let _ := d; IsOnsagerMachlupOn.congr_on hEq

/-- Restricting `Z` to a subset `Z' ⊆ Z` preserves `IsOnsagerMachlupOn`. -/
theorem IsOnsagerMachlupOn.mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Z Z' : Set X} {OM : X → ℝ}
    (hZ : Z' ⊆ Z) (h : IsOnsagerMachlupOn μ Z OM) :
    IsOnsagerMachlupOn μ Z' OM :=
  fun x hx y hy ↦ h x (hZ hx) y (hZ hy)

/-- Restricting `Z` to a subset `Z' ⊆ Z` preserves `IsOnsagerMachlupWith`. -/
theorem IsOnsagerMachlupWith.mono {X : Type*} [MeasurableSpace X] {d : MetricSpace X}
    {μ : MeasureTheory.Measure X} {Z Z' : Set X} {OM : X → ℝ}
    (hZ : Z' ⊆ Z) (h : IsOnsagerMachlupWith d μ Z OM) :
    IsOnsagerMachlupWith d μ Z' OM :=
  let _ := d; IsOnsagerMachlupOn.mono hZ h

/-- Any two Onsager–Machlup functionals for `(X, d, μ)` on the same set `Z` differ on `Z` by an
additive real constant. -/
theorem IsOnsagerMachlupOn.exists_eq_add_const {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Z : Set X} {OM₁ OM₂ : X → ℝ}
    (h₁ : IsOnsagerMachlupOn μ Z OM₁) (h₂ : IsOnsagerMachlupOn μ Z OM₂) :
    ∃ C : ℝ, ∀ z ∈ Z, OM₂ z = OM₁ z + C := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ hz ↦ False.elim hz⟩
  · refine ⟨OM₂ z₀ - OM₁ z₀, fun z hz ↦ ?_⟩
    have hexp : Real.exp (OM₂ z - OM₂ z₀) = Real.exp (OM₁ z - OM₁ z₀) :=
      tendsto_nhds_unique (h₂ z₀ hz₀ z hz) (h₁ z₀ hz₀ z hz)
    have hsub := Real.exp_injective hexp
    linarith

/-- Any two Onsager–Machlup functionals for `(X, d, μ)` on `Z` differ on `Z` by an additive
constant. -/
theorem IsOnsagerMachlupWith.exists_eq_add_const {X : Type*} [MeasurableSpace X]
    {d : MetricSpace X} {μ : MeasureTheory.Measure X} {Z : Set X} {OM₁ OM₂ : X → ℝ}
    (h₁ : IsOnsagerMachlupWith d μ Z OM₁) (h₂ : IsOnsagerMachlupWith d μ Z OM₂) :
    ∃ C : ℝ, ∀ z ∈ Z, OM₂ z = OM₁ z + C :=
  let _ := d; IsOnsagerMachlupOn.exists_eq_add_const h₁ h₂

/-- Given a reference Onsager–Machlup functional `OM₀` on `Z`, a function `OM` is an
Onsager–Machlup functional on `Z` if and only if `OM` agrees with `OM₀ + C` on `Z` for some
constant `C : ℝ`. -/
theorem IsOnsagerMachlupOn.iff_exists_eq_add_const {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : MeasureTheory.Measure X} {Z : Set X} {OM₀ OM : X → ℝ}
    (h₀ : IsOnsagerMachlupOn μ Z OM₀) :
    IsOnsagerMachlupOn μ Z OM ↔ ∃ C : ℝ, ∀ z ∈ Z, OM z = OM₀ z + C := by
  refine ⟨fun h ↦ h₀.exists_eq_add_const h, ?_⟩
  rintro ⟨C, hC⟩
  exact (IsOnsagerMachlupOn.congr_on (fun z hz ↦ (hC z hz).symm)).mp (h₀.add_const C)

/-- Explicit-metric version of `IsOnsagerMachlupOn.iff_exists_eq_add_const`. -/
theorem IsOnsagerMachlupWith.iff_exists_eq_add_const {X : Type*} [MeasurableSpace X]
    {d : MetricSpace X} {μ : MeasureTheory.Measure X} {Z : Set X} {OM₀ OM : X → ℝ}
    (h₀ : IsOnsagerMachlupWith d μ Z OM₀) :
    IsOnsagerMachlupWith d μ Z OM ↔ ∃ C : ℝ, ∀ z ∈ Z, OM z = OM₀ z + C :=
  let _ := d; IsOnsagerMachlupOn.iff_exists_eq_add_const h₀

/-! ### Exponential measure reweighting and fixed-metric transformation -/

/-- Exponentially reweighted measure `e^{-V} μ₀`, defined as the Radon–Nikodym density modification
`μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))`. -/
@[nolint defsWithUnderscore]
noncomputable def reweightMeasure {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (V : X → ℝ) : MeasureTheory.Measure X :=
  μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))

/-- Unfolding characterization of `reweightMeasure`. -/
theorem reweightMeasure_def {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (V : X → ℝ) :
    reweightMeasure μ₀ V =
      μ₀.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-V x))) := by
  rfl

/-- Evaluation of `reweightMeasure μ₀ V` on any measurable set `s` as a Lebesgue integral. -/
@[simp, grind =]
theorem reweightMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (V : X → ℝ) {s : Set X} (hs : MeasurableSet s) :
    reweightMeasure μ₀ V s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (-V x)) ∂μ₀ :=
  withDensity_apply _ hs

/-- Reweighting by the zero potential leaves the measure unchanged. -/
@[simp, grind =]
theorem reweightMeasure_zero {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) :
    reweightMeasure μ₀ 0 = μ₀ := by
  simp [reweightMeasure]

/-- Reweighting by a constant potential `c` scales the measure by `exp(-c)`. -/
theorem reweightMeasure_const {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) (c : ℝ) :
    reweightMeasure μ₀ (fun _ ↦ c) = ENNReal.ofReal (Real.exp (-c)) • μ₀ := by
  ext s _
  simp [reweightMeasure]

/-- Sequential exponential reweightings by a.e.-measurable potentials `V₁` and `V₂` compose
additively to reweighting by `V₁ + V₂`. -/
theorem reweightMeasure_add {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) {V₁ V₂ : X → ℝ}
    (hV₁ : AEMeasurable V₁ μ₀) (hV₂ : AEMeasurable V₂ μ₀) :
    reweightMeasure (reweightMeasure μ₀ V₁) V₂ = reweightMeasure μ₀ (V₁ + V₂) := by
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
  have hf₁ : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-V₁ x))) μ₀ :=
    hm.comp_aemeasurable hV₁
  have hf₂ : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-V₂ x))) μ₀ :=
    hm.comp_aemeasurable hV₂
  rw [reweightMeasure, reweightMeasure, ← withDensity_mul₀ hf₁ hf₂, reweightMeasure]
  congr 1 with x
  rw [Pi.mul_apply, Pi.add_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    neg_add]

/-- Reweighting by `V` followed by `-V` recovers `μ₀` when `V` is `μ₀`-a.e. measurable. -/
theorem reweightMeasure_neg_cancel {X : Type*} [MeasurableSpace X]
    (μ₀ : MeasureTheory.Measure X) {V : X → ℝ} (hV : AEMeasurable V μ₀) :
    reweightMeasure (reweightMeasure μ₀ V) (-V) = μ₀ := by
  rw [reweightMeasure_add μ₀ hV hV.neg, add_neg_cancel, reweightMeasure_zero]

/-- Lower bound on `(e^{-V} μ₀)(B(r, x))` when `|V(y) - V(x)| ≤ ε` on `B(r, x)`. -/
theorem le_reweightMeasure_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {r ε : ℝ}
    (hV : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε) :
    ENNReal.ofReal (Real.exp (-V x - ε)) * μ₀ (Metric.ball x r) ≤
      reweightMeasure μ₀ V (Metric.ball x r) := by
  rw [reweightMeasure_apply μ₀ V Metric.isOpen_ball.measurableSet,
    ← setLIntegral_const (Metric.ball x r)]
  refine setLIntegral_mono' Metric.isOpen_ball.measurableSet (fun y hy ↦ ?_)
  have hvy : V y - V x ≤ ε := (abs_sub_le_iff.mp (hV y hy)).1
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Upper bound on `(e^{-V} μ₀)(B(r, x))` when `|V(y) - V(x)| ≤ ε` on `B(r, x)`. -/
theorem reweightMeasure_ball_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {r ε : ℝ}
    (hV : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε) :
    reweightMeasure μ₀ V (Metric.ball x r) ≤
      ENNReal.ofReal (Real.exp (-V x + ε)) * μ₀ (Metric.ball x r) := by
  rw [reweightMeasure_apply μ₀ V Metric.isOpen_ball.measurableSet,
    ← setLIntegral_const (Metric.ball x r)]
  refine setLIntegral_mono' Metric.isOpen_ball.measurableSet (fun y hy ↦ ?_)
  have hvy : V x - V y ≤ ε := (abs_sub_le_iff.mp (hV y hy)).2
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- Two-sided `ℝ≥0∞` ball-measure sandwich for `reweightMeasure μ₀ V` under an oscillation bound
`|V(y) - V(x)| ≤ ε` on `B(r, x)`. -/
theorem reweightMeasure_ball_bounds {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {r ε : ℝ}
    (hV : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε) :
    ENNReal.ofReal (Real.exp (-V x - ε)) * μ₀ (Metric.ball x r) ≤
        reweightMeasure μ₀ V (Metric.ball x r) ∧
      reweightMeasure μ₀ V (Metric.ball x r) ≤
        ENNReal.ofReal (Real.exp (-V x + ε)) * μ₀ (Metric.ball x r) :=
  ⟨le_reweightMeasure_ball hV, reweightMeasure_ball_le hV⟩

/-- Real-valued lower bound on `(e^{-V} μ₀).real (B(r, x))` under `|V(y) - V(x)| ≤ ε` on
`B(r, x)`. Holds unconditionally, including when `μ₀(B(r, x)) = ⊤`. -/
theorem le_reweightMeasure_real_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {r ε : ℝ}
    (hV : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε) :
    Real.exp (-V x - ε) * μ₀.real (Metric.ball x r) ≤
      (reweightMeasure μ₀ V).real (Metric.ball x r) := by
  rcases eq_or_ne (μ₀ (Metric.ball x r)) ⊤ with htop | hfin
  · have hpos : ENNReal.ofReal (Real.exp (-V x - ε)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hrtop : reweightMeasure μ₀ V (Metric.ball x r) = ⊤ := by
      have hle := le_reweightMeasure_ball (μ₀ := μ₀) hV
      rw [htop, ENNReal.mul_top hpos] at hle
      exact top_unique hle
    simp [Measure.real, htop, hrtop]
  · have hrfin : reweightMeasure μ₀ V (Metric.ball x r) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (reweightMeasure_ball_le (μ₀ := μ₀) hV)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have hle := ENNReal.toReal_mono hrfin (le_reweightMeasure_ball (μ₀ := μ₀) hV)
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hle

/-- Real-valued upper bound on `(e^{-V} μ₀).real (B(r, x))` under `|V(y) - V(x)| ≤ ε` on
`B(r, x)`. Holds unconditionally, including when `μ₀(B(r, x)) = ⊤`. -/
theorem reweightMeasure_real_ball_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {r ε : ℝ}
    (hV : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε) :
    (reweightMeasure μ₀ V).real (Metric.ball x r) ≤
      Real.exp (-V x + ε) * μ₀.real (Metric.ball x r) := by
  rcases eq_or_ne (μ₀ (Metric.ball x r)) ⊤ with htop | hfin
  · have hpos : ENNReal.ofReal (Real.exp (-V x - ε)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have hrtop : reweightMeasure μ₀ V (Metric.ball x r) = ⊤ := by
      have hle := le_reweightMeasure_ball (μ₀ := μ₀) hV
      rw [htop, ENNReal.mul_top hpos] at hle
      exact top_unique hle
    simp [Measure.real, htop, hrtop]
  · have htop_rhs : ENNReal.ofReal (Real.exp (-V x + ε)) * μ₀ (Metric.ball x r) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    have hle := ENNReal.toReal_mono htop_rhs (reweightMeasure_ball_le (μ₀ := μ₀) hV)
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hle

/-- Squeeze helper for real limits: if `f` tends to `L` along `l` and `g` is eventually
sandwiched between `exp(-ε) * f` and `exp(ε) * f` for every `ε > 0`, then `g` also tends to `L`. -/
private theorem tendsto_of_eventually_exp_mul_sandwich {α : Type*} {l : Filter α}
    {f g : α → ℝ} {L : ℝ} (hf : Filter.Tendsto f l (𝓝 L))
    (hfg : ∀ ε > 0, ∀ᶠ r in l, Real.exp (-ε) * f r ≤ g r ∧ g r ≤ Real.exp ε * f r) :
    Filter.Tendsto g l (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hcont : Continuous (fun ε : ℝ ↦ Real.exp (-ε) * L) :=
      (Real.continuous_exp.comp continuous_neg).mul continuous_const
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (L - a) (sub_pos.mpr ha)
    let ε := δ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hd : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact half_lt_self hδ
    have hdist := hclose hd
    rw [Real.dist_eq, neg_zero, Real.exp_zero, one_mul] at hdist
    have haε : a < Real.exp (-ε) * L := by linarith [(abs_lt.mp hdist).1]
    have hflim : ∀ᶠ r in l, a < Real.exp (-ε) * f r :=
      (hf.const_mul (Real.exp (-ε))).eventually (Ioi_mem_nhds haε)
    filter_upwards [hflim, hfg ε hε_pos] with r hr₁ hr₂
    exact lt_of_lt_of_le hr₁ hr₂.1
  · have hcont : Continuous (fun ε : ℝ ↦ Real.exp ε * L) :=
      Real.continuous_exp.mul continuous_const
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (b - L) (sub_pos.mpr hb)
    let ε := δ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hd : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact half_lt_self hδ
    have hdist := hclose hd
    rw [Real.dist_eq, Real.exp_zero, one_mul] at hdist
    have hbε : Real.exp ε * L < b := by linarith [(abs_lt.mp hdist).2]
    have hflim : ∀ᶠ r in l, Real.exp ε * f r < b :=
      (hf.const_mul (Real.exp ε)).eventually (Iio_mem_nhds hbε)
    filter_upwards [hflim, hfg ε hε_pos] with r hr₁ hr₂
    exact lt_of_le_of_lt hr₂.2 hr₁

/-- If `OM₀` is an Onsager–Machlup functional for `(X, d, μ₀)` on `Z` and `V : X → ℝ` is
continuous at every point of `Z`, then `OM₀ + V` is an Onsager–Machlup functional for the
exponentially reweighted measure `e^{-V} μ₀` on `Z`. -/
theorem IsOnsagerMachlupOn.reweightMeasure_of_continuousAt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hV : ∀ z ∈ Z, ContinuousAt V z) :
    IsOnsagerMachlupOn (reweightMeasure μ₀ V) Z (OM₀ + V) := by
  intro x hx y hy
  let f : ℝ → ℝ := fun r ↦
    Real.exp (V y - V x) * (μ₀.real (Metric.ball x r) / μ₀.real (Metric.ball y r))
  have hf : Filter.Tendsto f (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp ((OM₀ y + V y) - (OM₀ x + V x)))) := by
    have h1 := (hOM₀ x hx y hy).const_mul (Real.exp (V y - V x))
    have heq : Real.exp (V y - V x) * Real.exp (OM₀ y - OM₀ x) =
        Real.exp ((OM₀ y + V y) - (OM₀ x + V x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [heq] at h1
  refine tendsto_of_eventually_exp_mul_sandwich hf (fun ε hε ↦ ?_)
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hx_osc⟩ := Metric.continuousAt_iff.mp (hV x hx) (ε / 2) hε2
  obtain ⟨δ₂, hδ₂, hy_osc⟩ := Metric.continuousAt_iff.mp (hV y hy) (ε / 2) hε2
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min δ₁ δ₂ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ₁ hδ₂))
  filter_upwards [hr_small, hOM₀.eventually_ball_real_pos hy] with r hr hy_pos
  have hbx : ∀ z ∈ Metric.ball x r, |V z - V x| ≤ ε / 2 := fun z hz ↦
    le_of_lt (hx_osc (lt_trans hz (lt_of_lt_of_le hr (min_le_left _ _))))
  have hby : ∀ z ∈ Metric.ball y r, |V z - V y| ≤ ε / 2 := fun z hz ↦
    le_of_lt (hy_osc (lt_trans hz (lt_of_lt_of_le hr (min_le_right _ _))))
  have hx_lo := le_reweightMeasure_real_ball (μ₀ := μ₀) hbx
  have hx_hi := reweightMeasure_real_ball_le (μ₀ := μ₀) hbx
  have hy_lo := le_reweightMeasure_real_ball (μ₀ := μ₀) hby
  have hy_hi := reweightMeasure_real_ball_le (μ₀ := μ₀) hby
  have hy_lo_pos : 0 < Real.exp (-V y - ε / 2) * μ₀.real (Metric.ball y r) :=
    mul_pos (Real.exp_pos _) hy_pos
  have hy_rew_pos : 0 < (reweightMeasure μ₀ V).real (Metric.ball y r) :=
    lt_of_lt_of_le hy_lo_pos hy_lo
  constructor
  · have hdiv :
        (Real.exp (-V x - ε / 2) * μ₀.real (Metric.ball x r)) /
            (Real.exp (-V y + ε / 2) * μ₀.real (Metric.ball y r)) ≤
          (reweightMeasure μ₀ V).real (Metric.ball x r) /
            (reweightMeasure μ₀ V).real (Metric.ball y r) :=
      div_le_div₀ measureReal_nonneg hx_lo hy_rew_pos hy_hi
    refine le_trans ?_ hdiv
    rw [mul_div_mul_comm, ← Real.exp_sub]
    refine le_of_eq ?_
    simp only [f, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have hdiv :
        (reweightMeasure μ₀ V).real (Metric.ball x r) /
            (reweightMeasure μ₀ V).real (Metric.ball y r) ≤
          (Real.exp (-V x + ε / 2) * μ₀.real (Metric.ball x r)) /
            (Real.exp (-V y - ε / 2) * μ₀.real (Metric.ball y r)) :=
      div_le_div₀ (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg) hx_hi hy_lo_pos hy_lo
    refine le_trans hdiv (le_of_eq ?_)
    rw [mul_div_mul_comm, ← Real.exp_sub]
    simp only [f, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- Specialization of `IsOnsagerMachlupOn.reweightMeasure_of_continuousAt` to globally continuous
potentials `V : X → ℝ`. -/
theorem IsOnsagerMachlupOn.reweightMeasure_of_continuous
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) (hV : Continuous V) :
    IsOnsagerMachlupOn (reweightMeasure μ₀ V) Z (OM₀ + V) :=
  hOM₀.reweightMeasure_of_continuousAt (fun _ _ ↦ hV.continuousAt)

/-- Fixed-metric measure reweighting formula: if `(X, d, μ₀)` has Onsager–Machlup functional `OM₀`
on `Z` and `V : X → ℝ` is locally uniformly continuous, then `(X, d, e^{-V} μ₀)` has
Onsager–Machlup functional `OM₀ + V` on `Z`. -/
theorem fixed_metric_onsagerMachlup
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ V : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀)
    (hV : ∀ x : X, ∃ s ∈ 𝓝 x, UniformContinuousOn V s) :
    IsOnsagerMachlupOn (reweightMeasure μ₀ V) Z (OM₀ + V) :=
  hOM₀.reweightMeasure_of_continuousAt fun z _ ↦
    let ⟨_, hs, huc⟩ := hV z
    huc.continuousOn.continuousAt hs

/-! ### Small-ball asymptotics under Onsager–Machlup equivalence and measure reweighting -/

/-- If `(X, d, μ₀)` has an Onsager–Machlup functional on `Z` and small balls at `q ∈ Z` satisfy
the scaling ratio limit `μ₀(B(Cr, q)) / μ₀(B(r, q)) → L` for `C > 0`, then the same small-ball
scaling ratio limit holds at every `z ∈ Z`. -/
theorem IsOnsagerMachlupOn.tendsto_ball_scaling_of_mem
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) {q z : X} (hq : q ∈ Z) (hz : z ∈ Z)
    {C L : ℝ} (hC : 0 < C)
    (hscale : Filter.Tendsto
      (fun r ↦ μ₀.real (Metric.ball q (C * r)) / μ₀.real (Metric.ball q r))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto
      (fun r ↦ μ₀.real (Metric.ball z (C * r)) / μ₀.real (Metric.ball z r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have h1 := hOM₀.tendsto_comp_mul_pos hz hq hC
  have h2 := hOM₀ q hq z hz
  have hprod := (h1.mul h2).mul hscale
  have hlim_eq :
      Real.exp (OM₀ q - OM₀ z) * Real.exp (OM₀ z - OM₀ q) * L = L := by
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, one_mul]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  have hqCr_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ₀.real (Metric.ball q (C * r)) :=
    (tendsto_const_mul_nhdsGT_zero hC).eventually (hOM₀.eventually_ball_real_pos hq)
  filter_upwards [hqCr_pos, hOM₀.eventually_ball_real_pos hq] with r hqCr hqr
  have h1ne : μ₀.real (Metric.ball q (C * r)) ≠ 0 := hqCr.ne'
  have h2ne : μ₀.real (Metric.ball q r) ≠ 0 := hqr.ne'
  field_simp

/-- Exponential measure reweighting `e^{-V} μ₀` preserves small-ball scaling limits
`μ(B(Cr, x)) / μ(B(r, x)) → L` at any point `x` where `V` is continuous. -/
theorem tendsto_reweightMeasure_ball_scaling_of_continuousAt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {x : X} {C L : ℝ}
    (hV : ContinuousAt V x) (hC : 0 < C)
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ₀.real (Metric.ball x r))
    (hscale : Filter.Tendsto
      (fun r ↦ μ₀.real (Metric.ball x (C * r)) / μ₀.real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto
      (fun r ↦ (reweightMeasure μ₀ V).real (Metric.ball x (C * r)) /
        (reweightMeasure μ₀ V).real (Metric.ball x r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  refine tendsto_of_eventually_exp_mul_sandwich hscale (fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hx_osc⟩ := Metric.continuousAt_iff.mp hV (ε / 2) (half_pos hε)
  have hr1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
  have hr2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), C * r < δ := by
    have hδC : 0 < δ / C := div_pos hδ hC
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδC)] with r (hr : r < δ / C)
    rwa [lt_div_iff₀' hC] at hr
  filter_upwards [hr1, hr2, hpos] with r hr_lt hCr_lt hx_pos
  have hb1 : ∀ y ∈ Metric.ball x r, |V y - V x| ≤ ε / 2 := fun y hy ↦
    le_of_lt (hx_osc (lt_trans hy hr_lt))
  have hbC : ∀ y ∈ Metric.ball x (C * r), |V y - V x| ≤ ε / 2 := fun y hy ↦
    le_of_lt (hx_osc (lt_trans hy hCr_lt))
  have h1_lo := le_reweightMeasure_real_ball (μ₀ := μ₀) hb1
  have h1_hi := reweightMeasure_real_ball_le (μ₀ := μ₀) hb1
  have hC_lo := le_reweightMeasure_real_ball (μ₀ := μ₀) hbC
  have hC_hi := reweightMeasure_real_ball_le (μ₀ := μ₀) hbC
  have h1_lo_pos : 0 < Real.exp (-V x - ε / 2) * μ₀.real (Metric.ball x r) :=
    mul_pos (Real.exp_pos _) hx_pos
  have h1_rew_pos : 0 < (reweightMeasure μ₀ V).real (Metric.ball x r) :=
    lt_of_lt_of_le h1_lo_pos h1_lo
  constructor
  · have hdiv := div_le_div₀ measureReal_nonneg hC_lo h1_rew_pos h1_hi
    refine le_trans (le_of_eq ?_) hdiv
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    ring
  · have hdiv := div_le_div₀ (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)
      hC_hi h1_lo_pos h1_lo
    refine le_trans hdiv (le_of_eq ?_)
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    ring

/-- If `(X, d, μ₀)` has an Onsager–Machlup functional on `Z` and small balls at `q ∈ Z` satisfy
the logarithmic small-ball asymptotic `r^α log μ₀(B(r, q)) → L` for `α > 0`, then the same
logarithmic small-ball asymptotic holds at every `z ∈ Z`. -/
theorem IsOnsagerMachlupOn.tendsto_rpow_mul_log_ball_of_mem
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {Z : Set X} {OM₀ : X → ℝ}
    (hOM₀ : IsOnsagerMachlupOn μ₀ Z OM₀) {q z : X} (hq : q ∈ Z) (hz : z ∈ Z)
    {α L : ℝ} (hα : 0 < α)
    (hest : Filter.Tendsto (fun r ↦ r ^ α * Real.log (μ₀.real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto (fun r ↦ r ^ α * Real.log (μ₀.real (Metric.ball z r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_ratio : Filter.Tendsto
      (fun r ↦ Real.log (μ₀.real (Metric.ball z r) / μ₀.real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (OM₀ q - OM₀ z)) := by
    simpa [Function.comp_def, Real.log_exp] using
      (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp (hOM₀ z hz q hq)
  have hsum := hest.add (hrpow.mul hlog_ratio)
  rw [zero_mul, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hOM₀.eventually_ball_real_pos hq, hOM₀.eventually_ball_real_pos hz]
    with r hqr hzr
  rw [Real.log_div hzr.ne' hqr.ne']
  ring

/-- Exponential measure reweighting `e^{-V} μ₀` preserves the logarithmic small-ball asymptotic
`r^α log μ(B(r, q)) → L` (for `α > 0`) at any point `q` where `V` is continuous. -/
theorem tendsto_rpow_mul_log_reweightMeasure_ball_of_continuousAt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ₀ : MeasureTheory.Measure X} {V : X → ℝ} {q : X} {α L : ℝ}
    (hV : ContinuousAt V q) (hα : 0 < α)
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ₀.real (Metric.ball q r))
    (hest : Filter.Tendsto (fun r ↦ r ^ α * Real.log (μ₀.real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto
      (fun r ↦ r ^ α * Real.log ((reweightMeasure μ₀ V).real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨δ, hδ, hq_osc⟩ := Metric.continuousAt_iff.mp hV 1 zero_lt_one
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    simpa [Real.zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlo_lim : Filter.Tendsto
      (fun r ↦ r ^ α * (-V q - 1) + r ^ α * Real.log (μ₀.real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using (hrpow.mul_const (-V q - 1)).add hest
  have hhi_lim : Filter.Tendsto
      (fun r ↦ r ^ α * (-V q + 1) + r ^ α * Real.log (μ₀.real (Metric.ball q r)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa using (hrpow.mul_const (-V q + 1)).add hest
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ), hpos]
      with r (hr : 0 < r) (hrδ : r < δ) hqr
    have hb : ∀ y ∈ Metric.ball q r, |V y - V q| ≤ 1 := fun y hy ↦
      le_of_lt (hq_osc (lt_trans hy hrδ))
    have hle := le_reweightMeasure_real_ball (μ₀ := μ₀) hb
    have hmul_pos : 0 < Real.exp (-V q - 1) * μ₀.real (Metric.ball q r) :=
      mul_pos (Real.exp_pos _) hqr
    have hlog_le := Real.log_le_log hmul_pos hle
    rw [Real.log_mul (Real.exp_pos _).ne' hqr.ne', Real.log_exp] at hlog_le
    have hrpow_nn : 0 ≤ r ^ α := Real.rpow_nonneg hr.le α
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hrpow_nn]
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ), hpos]
      with r (hr : 0 < r) (hrδ : r < δ) hqr
    have hb : ∀ y ∈ Metric.ball q r, |V y - V q| ≤ 1 := fun y hy ↦
      le_of_lt (hq_osc (lt_trans hy hrδ))
    have hlo := le_reweightMeasure_real_ball (μ₀ := μ₀) hb
    have hhi := reweightMeasure_real_ball_le (μ₀ := μ₀) hb
    have hre_pos : 0 < (reweightMeasure μ₀ V).real (Metric.ball q r) :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hqr) hlo
    have hlog_le := Real.log_le_log hre_pos hhi
    rw [Real.log_mul (Real.exp_pos _).ne' hqr.ne', Real.log_exp] at hlog_le
    have hrpow_nn : 0 ≤ r ^ α := Real.rpow_nonneg hr.le α
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hrpow_nn]

/-! ### Canonical examples: atomic finite measures and Euclidean Lebesgue measures -/

/-- For any finite Borel measure `μ` on a metric space `X`, the `ℝ≥0∞`-measure of the open ball
`B(r, x)` converges to the singleton mass `μ {x}` as `r → 0⁺`. -/
theorem tendsto_measure_ball_singleton
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (x : X) :
    Filter.Tendsto (fun r : ℝ ↦ μ (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 (μ {x})) := by
  have hinter : (⋂ r > (0 : ℝ), Metric.ball x r) = {x} := by
    ext y
    simp only [Set.mem_iInter, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hy r hr ↦ by simpa [hy] using hr⟩
    by_contra hne
    have hpos : 0 < dist y x := dist_pos.mpr hne
    exact lt_irrefl (dist y x) (h (dist y x) hpos)
  rw [← hinter]
  exact tendsto_measure_biInter_gt
    (fun r _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
    (fun _ _ _ hij ↦ Metric.ball_subset_ball hij)
    ⟨1, zero_lt_one, measure_ne_top μ _⟩

/-- Real-valued version of `tendsto_measure_ball_singleton`: `μ.real (B(r, x)) → μ.real {x}` as
`r → 0⁺` for any finite measure `μ` on a metric space `X` with measurable open sets. -/
theorem tendsto_measureReal_ball_singleton
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] (x : X) :
    Filter.Tendsto (fun r : ℝ ↦ μ.real (Metric.ball x r)) (𝓝[>] (0 : ℝ)) (𝓝 (μ.real {x})) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ {x})).comp (tendsto_measure_ball_singleton μ x)

/-- For any finite measure `μ` on a metric space `X` with measurable open sets, the negative
log singleton mass `x ↦ -log (μ.real {x})` is an Onsager–Machlup functional on the set of atoms
`{x : X | 0 < μ {x}}`. In particular, for a discrete probability measure, the Onsager–Machlup
functional on its support is the negative log probability mass function. -/
theorem isOnsagerMachlupOn_neg_log_singleton
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] :
    IsOnsagerMachlupOn μ {x : X | 0 < μ {x}} (fun x ↦ -Real.log (μ.real {x})) := by
  intro x hx y hy
  have hx_pos : 0 < μ.real {x} :=
    ENNReal.toReal_pos hx.ne' (measure_ne_top μ {x})
  have hy_pos : 0 < μ.real {y} :=
    ENNReal.toReal_pos hy.ne' (measure_ne_top μ {y})
  have hdiv := (tendsto_measureReal_ball_singleton μ x).div
    (tendsto_measureReal_ball_singleton μ y) hy_pos.ne'
  have hexp : Real.exp ((-Real.log (μ.real {y})) - (-Real.log (μ.real {x}))) =
      μ.real {x} / μ.real {y} := by
    rw [neg_sub_neg, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hy_pos]
  rwa [hexp]

/-- Every additive Haar measure `μ` on a finite-dimensional real normed vector space `E` has the
identically zero Onsager–Machlup functional `0` on `Set.univ`. -/
theorem isOnsagerMachlupOn_addHaar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
    [Measure.IsAddHaarMeasure μ] :
    IsOnsagerMachlupOn μ Set.univ 0 := by
  intro x _ y _
  simp only [Pi.zero_apply, sub_self, Real.exp_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Measure.addHaar_real_ball_center μ x r, Measure.addHaar_real_ball_center μ y r]
  have hpos : 0 < μ (Metric.ball (0 : E) r) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
  have hfin : μ (Metric.ball (0 : E) r) ≠ ⊤ := measure_ball_lt_top.ne
  have hreal_ne : μ.real (Metric.ball (0 : E) r) ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfin).ne'
  exact (div_self hreal_ne).symm

/-- Lebesgue volume on `EuclideanSpace ℝ (Fin n)` (for every dimension `n : ℕ`, including `n = 0`)
has Onsager–Machlup functional `0` on `Set.univ`. -/
theorem isOnsagerMachlupOn_euclidean_volume (n : ℕ) :
    IsOnsagerMachlupOn
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      Set.univ 0 :=
  isOnsagerMachlupOn_addHaar MeasureTheory.volume

/-- For any continuous potential `f : EuclideanSpace ℝ (Fin n) → ℝ` (and every dimension `n : ℕ`),
the exponentially weighted Lebesgue measure `e^{-f} λ` has Onsager–Machlup functional `f` on
`Set.univ`. -/
theorem isOnsagerMachlupOn_euclidean_reweight {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    IsOnsagerMachlupOn (reweightMeasure MeasureTheory.volume f) Set.univ f := by
  simpa using (isOnsagerMachlupOn_euclidean_volume n).reweightMeasure_of_continuous hf

/-- For any potential `f : EuclideanSpace ℝ (Fin n) → ℝ` such that `x ↦ Real.exp (-f x)` is locally
Lebesgue integrable, Lebesgue's differentiation theorem implies that `f` is an Onsager–Machlup
functional of the exponentially weighted Lebesgue measure `e^{-f} λ` on a full-measure set `Z`
(namely, the set of Lebesgue points of `e^{-f}`). -/
theorem isOnsagerMachlupOn_euclidean_reweight_ae {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyIntegrable (fun x ↦ Real.exp (-f x)) MeasureTheory.volume) :
    ∃ Z : Set (EuclideanSpace ℝ (Fin n)),
      MeasureTheory.volume Zᶜ = 0 ∧
      IsOnsagerMachlupOn (reweightMeasure MeasureTheory.volume f) Z f := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (-f x)
  let Z : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | Tendsto (fun r ↦ ⨍ z in Metric.closedBall x r, g z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (g x))}
  refine ⟨Z, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂μ, x ∈ Z := by
      filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := μ) hf 1] with x hx
      refine hx (fun _ ↦ x) id tendsto_id ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [Metric.mem_closedBall, hr.le]
    exact ae_iff.mp hae
  · intro x hx y hy
    have hball_avg : ∀ z ∈ Z,
        Tendsto (fun r ↦ ⨍ w in Metric.ball z r, g w ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (g z)) := by
      intro z hz
      refine hz.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hae_ball : Metric.ball z r =ᵐ[μ] Metric.closedBall z r := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨?_, ?_⟩
        · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
        · rw [Metric.closedBall_sdiff_ball]
          exact Measure.addHaar_sphere_of_ne_zero μ z hr.ne'
      rw [Measure.restrict_congr_set hae_ball]
    have hdiv := (hball_avg x hx).div (hball_avg y hy) (Real.exp_pos _).ne'
    have hexp : g x / g y = Real.exp (f y - f x) := by
      simp only [g, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hreal_eq : ∀ z : EuclideanSpace ℝ (Fin n),
        (reweightMeasure μ f).real (Metric.ball z r) =
          μ.real (Metric.ball z r) * ⨍ w in Metric.ball z r, g w ∂μ := by
      intro z
      have hint : IntegrableOn g (Metric.ball z r) μ :=
        (hf.integrableOn_isCompact (isCompact_closedBall z r)).mono_set
          Metric.ball_subset_closedBall
      have hmeas : (reweightMeasure μ f) (Metric.ball z r) =
          ENNReal.ofReal (∫ w in Metric.ball z r, g w ∂μ) := by
        rw [reweightMeasure_apply μ f Metric.isOpen_ball.measurableSet,
          ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
            Real.exp_nonneg _)]
      have hre : (reweightMeasure μ f).real (Metric.ball z r) =
          ∫ w in Metric.ball z r, g w ∂μ := by
        rw [Measure.real, hmeas,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
      rw [hre, setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀]
      have hpos : 0 < μ (Metric.ball z r) :=
        Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
      have hfin : μ (Metric.ball z r) ≠ ⊤ := measure_ball_lt_top.ne
      exact (ENNReal.toReal_pos hpos.ne' hfin).ne'
    have hvol_pos : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
    have hvol_fin : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hvol_ne : μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
      (ENNReal.toReal_pos hvol_pos.ne' hvol_fin).ne'
    rw [Pi.div_apply, hreal_eq x, hreal_eq y, Measure.addHaar_real_ball_center μ x r,
      Measure.addHaar_real_ball_center μ y r, mul_div_mul_left _ _ hvol_ne]

/-- Small-ball polynomial scaling for Euclidean Lebesgue measure: for every `n : ℕ`, every center
`x : EuclideanSpace ℝ (Fin n)`, and every `C > 0`, the ball volume ratio
`λ(B(Cr, x)) / λ(B(r, x))` converges to `C ^ (n : ℝ)` as `r → 0⁺` (and in fact equals `C ^ n`
identically for all `r > 0`). -/
theorem tendsto_euclidean_volume_ball_ratio (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto
      (fun r ↦
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).real
            (Metric.ball x (C * r)) /
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).real
            (Metric.ball x r))
      (𝓝[>] 0) (𝓝 (C ^ (n : ℝ))) := by
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)) := MeasureTheory.volume
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hmul : μ (Metric.ball x (C * r)) =
      ENNReal.ofReal (C ^ n) * μ (Metric.ball 0 r) := by
    simpa [finrank_euclideanSpace_fin] using μ.addHaar_ball_mul_of_pos x hC r
  have hmul_real : μ.real (Metric.ball x (C * r)) =
      C ^ n * μ.real (Metric.ball 0 r) := by
    simp [Measure.real, hmul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hC.le n)]
  have hpos : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hr)
  have hfin : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hreal_ne : μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfin).ne'
  rw [hmul_real, Measure.addHaar_real_ball_center μ x r, mul_div_cancel_right₀ _ hreal_ne,
    Real.rpow_natCast]

end Papers.arxiv_2510_10591

end
