/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalized Distance Functions, Volume Regularity, and $h$-Lebesgue Differentiability

Core definitions and analytical preliminaries for extending the Maa--Pearl--Bartoszyński
characterization of multivariate distributions via interpoint distance distributions to
non-homogeneous, non-translation-invariant distance functions.

## Main declarations

- `Papers.«arxiv-2511.04870».IsGenDist`, `Papers.«arxiv-2511.04870».hBall`,
  `Papers.«arxiv-2511.04870».hBallVolume`: generalized distance functions, $h$-balls, and ball
  volume functions (Definition 1).
- `Papers.«arxiv-2511.04870».volumeRatio`, `Papers.«arxiv-2511.04870».IsVolumeRegular`: volume
  ratios and volume-regular generalized distance functions (Definition 2).
- `Papers.«arxiv-2511.04870».IsAhlforsRegularDist`,
  `Papers.«arxiv-2511.04870».IsAhlforsRegularDist.isVolumeRegular`: Ahlfors $\alpha$-regularity of
  generalized distance functions and its implication of volume regularity (Definition 3).
- `Papers.«arxiv-2511.04870».IsHLebesgueDiffAt`,
  `Papers.«arxiv-2511.04870».lebesgue_diff_of_doubling_metric`: Lebesgue differentiability with
  respect to $h$ and the Lebesgue differentiation theorem on doubling metric measure spaces
  (Definition 4, Theorem 2).
- `Papers.«arxiv-2511.04870».centeredOsc`,
  `Papers.«arxiv-2511.04870».HasUnifBoundedCenteredOsc`: centered oscillation functional and
  uniformly bounded centered oscillations (Definition 5).
- `Papers.«arxiv-2511.04870».IsProbDensity`, `Papers.«arxiv-2511.04870».HasDensityLaw`,
  `Papers.«arxiv-2511.04870».prob_h_lt_eq_integral`,
  `Papers.«arxiv-2511.04870».prob_h_lt_div_phi_eq`,
  `Papers.«arxiv-2511.04870».tendsto_centered_osc_integral_zero`: probability density laws,
  interpoint ball-probability Fubini identity, centered decomposition, and dominated convergence.

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - `\label{def::gendist}`: `IsGenDist`, `hBall`, `hBallVolume`
  - `\label{def:volume_reg}`, `\label{eqn::Phi_limit}`, `\label{eqn::Phi_positive}`,
    `\label{eqn::Phi_uniform}`: `volumeRatio`, `IsVolumeRegular`
  - `\label{def::Ahlfors}`: `IsAhlforsRegularDist`, `IsAhlforsRegularDist.isVolumeRegular`
  - Definition (line 231) & `\label{thm::Lebesgue_Diff}`: `IsHLebesgueDiffAt`,
    `lebesgue_diff_of_doubling_metric`
  - Definition (line 255): `centeredOsc`, `HasUnifBoundedCenteredOsc`
  - Proof ingredients `\label{eqn::pre_limit}`, `\label{eq:pwc}`, `\label{eqn::dom_convergence}`:
    `prob_h_lt_eq_integral`, `prob_h_lt_div_phi_eq`, `tendsto_centered_osc_integral_zero`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section GeneralizedDistance

variable {X : Type*}

/-- A nonnegative function `h : X → X → ℝ` is a *generalized distance function* if it satisfies
the identity of indiscernibles `h x y = 0 ↔ x = y` (Definition 1, `\label{def::gendist}`). -/
@[expose] def IsGenDist (h : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ h x y) ∧ (∀ x y : X, h x y = 0 ↔ x = y)

/-- Definitional unfolding of `IsGenDist`. -/
theorem isGenDist_def (h : X → X → ℝ) :
    IsGenDist h = ((∀ x y : X, 0 ≤ h x y) ∧ (∀ x y : X, h x y = 0 ↔ x = y)) := rfl

/-- Characterization of `IsGenDist`. -/
@[simp, grind =]
theorem isGenDist_iff {h : X → X → ℝ} :
    IsGenDist h ↔ (∀ x y : X, 0 ≤ h x y) ∧ (∀ x y : X, h x y = 0 ↔ x = y) := Iff.rfl

/-- Nonnegativity of a generalized distance function. -/
theorem IsGenDist.nonneg {h : X → X → ℝ} (hh : IsGenDist h) (x y : X) : 0 ≤ h x y := hh.1 x y

/-- Zero-distance characterization of a generalized distance function. -/
theorem IsGenDist.eq_zero_iff {h : X → X → ℝ} (hh : IsGenDist h) (x y : X) :
    h x y = 0 ↔ x = y := hh.2 x y

/-- The right $h$-ball $B_t^{(h)}(x) := \{y \in X \mid h(x, y) < t\}$ centered at `x` with radius
`t` (Definition 1, `\label{def::gendist}`). -/
@[expose] def hBall (h : X → X → ℝ) (x : X) (t : ℝ) : Set X :=
  {y : X | h x y < t}

/-- Definitional unfolding of `hBall`. -/
theorem hBall_def (h : X → X → ℝ) (x : X) (t : ℝ) :
    hBall h x t = {y : X | h x y < t} := rfl

/-- Membership characterization for `hBall`. -/
@[simp, grind =]
theorem mem_hBall {h : X → X → ℝ} {x y : X} {t : ℝ} :
    y ∈ hBall h x t ↔ h x y < t := Iff.rfl

/-- Monotonicity of `hBall` in the radius `t`. -/
theorem hBall_mono {h : X → X → ℝ} (x : X) {s t : ℝ} (hst : s ≤ t) :
    hBall h x s ⊆ hBall h x t :=
  fun _ hy ↦ lt_of_lt_of_le hy hst

/-- The $h$-ball volume function $\Phi(x, t) := \mu(B_t^{(h)}(x))$ with respect to a reference
measure `μ` (Definition 1, `\label{def::gendist}`). -/
@[expose] noncomputable def hBallVolume [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ)
    (x : X) (t : ℝ) : ℝ :=
  (μ (hBall h x t)).toReal

/-- Definitional unfolding of `hBallVolume`. -/
theorem hBallVolume_def [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ) (x : X) (t : ℝ) :
    hBallVolume μ h x t = (μ (hBall h x t)).toReal := rfl

/-- Nonnegativity of `hBallVolume`. -/
theorem hBallVolume_nonneg [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ) (x : X) (t : ℝ) :
    0 ≤ hBallVolume μ h x t := ENNReal.toReal_nonneg

/-- Monotonicity of `hBallVolume` in the radius when the larger ball has finite measure. -/
theorem hBallVolume_mono [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ) (x : X)
    {s t : ℝ} (hst : s ≤ t) (ht : μ (hBall h x t) ≠ ⊤) :
    hBallVolume μ h x s ≤ hBallVolume μ h x t :=
  ENNReal.toReal_mono ht (measure_mono (hBall_mono x hst))

/-- The relative ball volume ratio $\delta_t(x, \xi) := \Phi(x, t) / \Phi(\xi, t)$
(Definition 2, `\label{eqn::Phi_uniform}`). -/
@[expose] noncomputable def volumeRatio [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ)
    (x ξ : X) (t : ℝ) : ℝ :=
  hBallVolume μ h x t / hBallVolume μ h ξ t

/-- Definitional unfolding of `volumeRatio`. -/
theorem volumeRatio_def [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ) (x ξ : X) (t : ℝ) :
    volumeRatio μ h x ξ t = hBallVolume μ h x t / hBallVolume μ h ξ t := rfl

/-- A generalized distance function `h` is *volume-regular* with respect to `μ` at reference point
`ξ` with asymptotic volume ratio `δ : X → X → ℝ` if small $h$-balls are measurable, have positive
finite measure a.e. and at `ξ`, shrink to zero volume as `t → 0⁺`, and satisfy uniform two-sided
volume-ratio bounds `c * δ x ξ ≤ δ_t(x, ξ) ≤ C * δ x ξ` for a.e. `x` and `0 < t < ε`
(Definition 2, `\label{def:volume_reg}`). -/
def IsVolumeRegular [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ)
    (δ : X → X → ℝ) (ξ : X) : Prop :=
  IsGenDist h ∧
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      (∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ t) ∧ μ (hBall h ξ t) < ⊤) ∧
      ∀ᵐ x ∂μ,
        Tendsto (fun t ↦ hBallVolume μ h x t) (𝓝[>] 0) (𝓝 0) ∧
        0 < δ x ξ ∧
        ∀ t ∈ Ioo (0 : ℝ) ε,
          0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ ∧
          c * δ x ξ ≤ volumeRatio μ h x ξ t ∧ volumeRatio μ h x ξ t ≤ C * δ x ξ

/-- Characterization of `IsVolumeRegular`. -/
@[simp, grind =]
theorem isVolumeRegular_iff [MeasurableSpace X] {μ : Measure X} {h : X → X → ℝ}
    {δ : X → X → ℝ} {ξ : X} :
    IsVolumeRegular μ h δ ξ ↔ (IsGenDist h ∧
      ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
        (∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t)) ∧
        (∀ t ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ t) ∧ μ (hBall h ξ t) < ⊤) ∧
        ∀ᵐ x ∂μ,
          Tendsto (fun t ↦ hBallVolume μ h x t) (𝓝[>] 0) (𝓝 0) ∧
          0 < δ x ξ ∧
          ∀ t ∈ Ioo (0 : ℝ) ε,
            0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ ∧
            c * δ x ξ ≤ volumeRatio μ h x ξ t ∧ volumeRatio μ h x ξ t ≤ C * δ x ξ) := Iff.rfl

/-- Extract generalized distance property from `IsVolumeRegular`. -/
theorem IsVolumeRegular.isGenDist [MeasurableSpace X] {μ : Measure X} {h : X → X → ℝ}
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ) : IsGenDist h := hreg.1

/-- Extract volume-regularity bounds and parameters from `IsVolumeRegular`. -/
theorem IsVolumeRegular.exists_bounds [MeasurableSpace X] {μ : Measure X} {h : X → X → ℝ}
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ) :
    ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧
      (∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t)) ∧
      (∀ t ∈ Ioo (0 : ℝ) ε, 0 < μ (hBall h ξ t) ∧ μ (hBall h ξ t) < ⊤) ∧
      ∀ᵐ x ∂μ,
        Tendsto (fun t ↦ hBallVolume μ h x t) (𝓝[>] 0) (𝓝 0) ∧
        0 < δ x ξ ∧
        ∀ t ∈ Ioo (0 : ℝ) ε,
          0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ ∧
          c * δ x ξ ≤ volumeRatio μ h x ξ t ∧ volumeRatio μ h x ξ t ≤ C * δ x ξ := hreg.2

/-- Measurability of the ball volume `x ↦ hBallVolume μ h x t` when `h` is jointly measurable
and `μ` is `SFinite`. -/
theorem aestronglyMeasurable_hBallVolume [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ hBallVolume μ h x t) μ := by
  have hset : MeasurableSet {p : X × X | h p.1 p.2 < t} := hh measurableSet_Iio
  have hm : Measurable (fun x : X ↦ (μ {y : X | h x y < t}).toReal) := by
    have hm_lint : Measurable (fun x : X ↦
        ∫⁻ y, Set.indicator {p : X × X | h p.1 p.2 < t} (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ) :=
      (measurable_const.indicator hset).lintegral_prod_right'
    have heq : (fun x : X ↦ (μ {y : X | h x y < t}).toReal) =
        (fun x : X ↦ (∫⁻ y, Set.indicator {p : X × X | h p.1 p.2 < t}
          (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂μ).toReal) := by
      ext x
      have hx_meas : MeasurableSet (hBall h x t) :=
        (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
      have hind :
          (fun y ↦ Set.indicator {p : X × X | h p.1 p.2 < t} (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            (hBall h x t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y; by_cases hy : h x y < t <;> simp [hBall, hy]
      rw [hind, lintegral_indicator hx_meas, setLIntegral_one]
      rfl
    rw [heq]
    exact ENNReal.measurable_toReal.comp hm_lint
  exact hm.aestronglyMeasurable

/-- Measurability of the volume ratio `x ↦ volumeRatio μ h x ξ t` when `h` is jointly measurable
and `μ` is `SFinite`. -/
theorem aestronglyMeasurable_volumeRatio [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) (ξ : X) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ volumeRatio μ h x ξ t) μ := by
  simpa [volumeRatio_def, div_eq_mul_inv] using
    (aestronglyMeasurable_hBallVolume hh t).mul_const (hBallVolume μ h ξ t)⁻¹

/-- Measurability of `x ↦ f x * ∫ y in hBall h x t, g y ∂μ` when `h` is jointly measurable, `μ` is
`SFinite`, and `f, g` are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_mul_ballIntegral [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h)) {f g : X → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ := by
  have hset : MeasurableSet {p : X × X | h p.1 p.2 < t} := hh measurableSet_Iio
  have hint : AEStronglyMeasurable (fun x ↦ ∫ y in hBall h x t, g y ∂μ) μ := by
    refine ((hg.comp_snd (μ := μ)).indicator hset).integral_prod_right'.congr ?_
    filter_upwards with x
    have hx_meas : MeasurableSet (hBall h x t) :=
      (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have hind : (fun y ↦ Set.indicator {p : X × X | h p.1 p.2 < t} (fun p ↦ g p.2) (x, y)) =
        (hBall h x t).indicator g := by
      ext y; by_cases hy : h x y < t <;> simp [hBall, hy]
    change (∫ y, Set.indicator {p : X × X | h p.1 p.2 < t} (fun p ↦ g p.2) (x, y) ∂μ) =
      ∫ y in hBall h x t, g y ∂μ
    rw [hind, integral_indicator hx_meas]
  exact hf.mul hint

/-- A generalized distance function `h` is *(locally) Ahlfors $\alpha$-regular* with respect to
`μ` if `α > 0` and `c * t ^ α ≤ μ(B_t^{(h)}(x)) ≤ C * t ^ α` for all `x : X` and `0 < t < ε`
(Definition 3, `\label{def::Ahlfors}`). -/
def IsAhlforsRegularDist [MeasurableSpace X] (μ : Measure X) (h : X → X → ℝ) (α : ℝ) : Prop :=
  IsGenDist h ∧ 0 < α ∧
    ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
      ∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t) ∧
        (t ∈ Ioo (0 : ℝ) ε →
          ENNReal.ofReal (c * t ^ α) ≤ μ (hBall h x t) ∧
          μ (hBall h x t) ≤ ENNReal.ofReal (C * t ^ α))

/-- Characterization of `IsAhlforsRegularDist`. -/
@[simp, grind =]
theorem isAhlforsRegularDist_iff [MeasurableSpace X] {μ : Measure X} {h : X → X → ℝ} {α : ℝ} :
    IsAhlforsRegularDist μ h α ↔ (IsGenDist h ∧ 0 < α ∧
      ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
        ∀ x : X, ∀ t ∈ Ico (0 : ℝ) ε, MeasurableSet (hBall h x t) ∧
          (t ∈ Ioo (0 : ℝ) ε →
            ENNReal.ofReal (c * t ^ α) ≤ μ (hBall h x t) ∧
            μ (hBall h x t) ≤ ENNReal.ofReal (C * t ^ α))) := Iff.rfl

/-- Positivity of the regularity exponent `α`. -/
theorem IsAhlforsRegularDist.pos [MeasurableSpace X] {μ : Measure X} {h : X → X → ℝ} {α : ℝ}
    (hAhl : IsAhlforsRegularDist μ h α) : 0 < α := hAhl.2.1

/-- Any locally Ahlfors $\alpha$-regular generalized distance function (`α > 0`) on a nonempty
space is volume-regular with unit asymptotic volume ratio `δ(x, ξ) = 1` (Section 2, line 227). -/
theorem IsAhlforsRegularDist.isVolumeRegular [MeasurableSpace X] {μ : Measure X}
    {h : X → X → ℝ} {α : ℝ} (hAhl : IsAhlforsRegularDist μ h α) (ξ : X) :
    IsVolumeRegular μ h (fun _ _ ↦ 1) ξ := by
  rcases hAhl with ⟨hh, hα, c, C, ε, hc, hC, hε, hbounds⟩
  refine ⟨hh, ε, c / C, C / c, hε, div_pos hc hC, div_pos hC hc,
    fun x t ht ↦ (hbounds x t ht).1, ?_, ?_⟩
  · intro t ht
    obtain ⟨hlo, hhi⟩ := (hbounds ξ t ⟨ht.1.le, ht.2⟩).2 ht
    have hpow : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
    exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpow) hlo,
      lt_of_le_of_lt hhi ENNReal.ofReal_lt_top⟩
  · filter_upwards with x
    refine ⟨?_, zero_lt_one, fun t ht ↦ ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ C * t ^ α) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hα.ne'] using
          (((continuous_id.rpow_const fun _ ↦ Or.inr hα.le).tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds).const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact hBallVolume_nonneg μ h x t
      · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
        obtain ⟨_, hhi⟩ := (hbounds x t ⟨ht.1.le, ht.2⟩).2 ht
        exact ENNReal.toReal_le_of_le_ofReal (mul_pos hC (Real.rpow_pos_of_pos ht.1 α)).le hhi
    · obtain ⟨hlox, hhix⟩ := (hbounds x t ⟨ht.1.le, ht.2⟩).2 ht
      obtain ⟨hloξ, hhiξ⟩ := (hbounds ξ t ⟨ht.1.le, ht.2⟩).2 ht
      have hpowx : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
      have hpowC : 0 ≤ C * t ^ α := (mul_pos hC (Real.rpow_pos_of_pos ht.1 α)).le
      have hfinx : μ (hBall h x t) < ⊤ := lt_of_le_of_lt hhix ENNReal.ofReal_lt_top
      have hfinξ : μ (hBall h ξ t) < ⊤ := lt_of_le_of_lt hhiξ ENNReal.ofReal_lt_top
      have hposx : 0 < μ (hBall h x t) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpowx) hlox
      have hposξ : 0 < μ (hBall h ξ t) := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpowx) hloξ
      have hr_lox : c * t ^ α ≤ hBallVolume μ h x t :=
        (ENNReal.ofReal_le_iff_le_toReal hfinx.ne).mp hlox
      have hr_hix : hBallVolume μ h x t ≤ C * t ^ α := ENNReal.toReal_le_of_le_ofReal hpowC hhix
      have hr_loξ : c * t ^ α ≤ hBallVolume μ h ξ t :=
        (ENNReal.ofReal_le_iff_le_toReal hfinξ.ne).mp hloξ
      have hr_hiξ : hBallVolume μ h ξ t ≤ C * t ^ α := ENNReal.toReal_le_of_le_ofReal hpowC hhiξ
      have hΦξ_pos : 0 < hBallVolume μ h ξ t := ENNReal.toReal_pos hposξ.ne' hfinξ.ne
      refine ⟨hposx, hfinx, ?_, ?_⟩
      · rw [volumeRatio_def, mul_one, div_le_div_iff₀ hC hΦξ_pos]
        calc c * hBallVolume μ h ξ t ≤ c * (C * t ^ α) := mul_le_mul_of_nonneg_left hr_hiξ hc.le
          _ = C * (c * t ^ α) := by ring
          _ ≤ C * hBallVolume μ h x t := mul_le_mul_of_nonneg_left hr_lox hC.le
          _ = hBallVolume μ h x t * C := mul_comm _ _
      · rw [volumeRatio_def, mul_one, div_le_div_iff₀ hΦξ_pos hc]
        calc hBallVolume μ h x t * c ≤ (C * t ^ α) * c := mul_le_mul_of_nonneg_right hr_hix hc.le
          _ = (c * t ^ α) * C := by ring
          _ ≤ hBallVolume μ h ξ t * C := mul_le_mul_of_nonneg_right hr_loξ hC.le
          _ = C * hBallVolume μ h ξ t := mul_comm _ _

end GeneralizedDistance

section DifferentiationAndOscillation

variable {X : Type*} [MeasurableSpace X]

/-- A function `f : X → ℝ` is *Lebesgue differentiable with respect to `h` at `x`* if
`(∫ y in B_t^{(h)}(x), |f y - f x| ∂μ) / Φ(x, t) → 0` as `t → 0⁺`
(Definition 4, line 231). -/
def IsHLebesgueDiffAt (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ) (x : X) : Prop :=
  Tendsto (fun t ↦ (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t)
    (𝓝[>] 0) (𝓝 0)

/-- Characterization of `IsHLebesgueDiffAt`. -/
theorem isHLebesgueDiffAt_iff (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ) (x : X) :
    IsHLebesgueDiffAt μ h f x ↔
      Tendsto (fun t ↦ (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t)
        (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Lebesgue differentiation theorem for a locally integrable function on a uniformly locally
doubling metric measure space (Theorem 2, `\label{thm::Lebesgue_Diff}`). -/
theorem lebesgue_diff_of_doubling_metric {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y}
    [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    {f : Y → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ (fun x y ↦ dist x y) f x := by
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := μ) hf 1
  obtain ⟨C, hC_ev⟩ := IsUnifLocDoublingMeasure.exists_measure_closedBall_le_mul (μ := μ)
  rw [Filter.eventually_iff_exists_mem] at hC_ev
  obtain ⟨S, hS_mem, hC_bound⟩ := hC_ev
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hS_mem
  filter_upwards [hdiff] with x hx
  obtain ⟨s, hs_nhds, hs_fin⟩ := μ.finiteAt_nhds x
  obtain ⟨u, hu_nhds, hu_int⟩ := hf x
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (Filter.inter_mem hs_nhds hu_nhds)
  have h1 := hx (fun _ : ℝ ↦ x) (fun t : ℝ ↦ t) tendsto_id
    (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Metric.mem_closedBall_self (by linarith))
  rw [IsHLebesgueDiffAt]
  have hlim : Tendsto (fun t : ℝ ↦
      (C : ℝ) * ⨍ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.const_mul (C : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hBallVolume_nonneg _ _ _ _)
  · filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hr₀) hr₁)] with t ht
    have ht_r0 : t < r₀ / 2 := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_r1 : t ≤ r₁ := (lt_of_lt_of_le ht.2 (min_le_right _ _)).le
    have hball : hBall (fun a b ↦ dist a b) x t = Metric.ball x t := by
      ext y; simp [hBall, Metric.mem_ball, dist_comm]
    rw [hball, hBallVolume, setAverage_eq, smul_eq_mul, Measure.real]
    have ht2 : t / 2 ∈ S := hr₀_sub ⟨half_pos ht.1, by linarith⟩
    have hsub1 : Metric.closedBall x (t / 2) ⊆ Metric.ball x t :=
      Metric.closedBall_subset_ball (half_lt_self ht.1)
    have hsub2 : Metric.ball x t ⊆ Metric.closedBall x t := Metric.ball_subset_closedBall
    have hcb_sub : Metric.closedBall x t ⊆ s ∩ u :=
      (Metric.closedBall_subset_closedBall ht_r1).trans hr₁_sub
    have hfin_cb : μ (Metric.closedBall x t) < ⊤ :=
      lt_of_le_of_lt (measure_mono (hcb_sub.trans Set.inter_subset_left)) hs_fin
    have hf_cb : IntegrableOn f (Metric.closedBall x t) μ :=
      hu_int.mono_set (hcb_sub.trans Set.inter_subset_right)
    have hfin_b : μ (Metric.ball x t) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub2) hfin_cb
    by_cases hμb : μ (Metric.ball x t) = 0
    · simp only [hball, hμb, ENNReal.toReal_zero, div_zero]
      positivity
    have hμb_pos : 0 < (μ (Metric.ball x t)).toReal := ENNReal.toReal_pos hμb hfin_b.ne
    have hdoub : μ (Metric.closedBall x t) ≤ (C : ℝ≥0∞) * μ (Metric.ball x t) := by
      calc μ (Metric.closedBall x t)
          = μ (Metric.closedBall x (2 * (t / 2))) := by
            congr 2; exact (mul_div_cancel₀ t two_ne_zero).symm
        _ ≤ (C : ℝ≥0∞) * μ (Metric.closedBall x (t / 2)) := hC_bound (t / 2) ht2 x
        _ ≤ (C : ℝ≥0∞) * μ (Metric.ball x t) := mul_le_mul_right (measure_mono hsub1) _
    have hdoub_real :
        (μ (Metric.closedBall x t)).toReal ≤ (C : ℝ) * (μ (Metric.ball x t)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin_b.ne) hdoub
      simpa [ENNReal.toReal_mul] using this
    have hint_le : ∫ y in Metric.ball x t, |f y - f x| ∂μ ≤
        ∫ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ := by
      simp only [Real.norm_eq_abs]
      exact setIntegral_mono_set
        ((hf_cb.sub (integrableOn_const hfin_cb.ne)).abs)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hsub2 h)
    have h_int_nn : 0 ≤ ∫ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [hball, div_le_iff₀ hμb_pos]
    calc ∫ y in Metric.ball x t, |f y - f x| ∂μ
        ≤ ∫ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ := hint_le
      _ ≤ (C : ℝ) * ((μ (Metric.ball x t)).toReal / (μ (Metric.closedBall x t)).toReal) *
            ∫ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ := by
          by_cases hcb0 : (μ (Metric.closedBall x t)).toReal = 0
          · have hcb_zero : μ (Metric.closedBall x t) = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp hcb0 |>.resolve_right hfin_cb.ne
            simp [Measure.restrict_eq_zero.mpr hcb_zero]
          · have hcb_pos : 0 < (μ (Metric.closedBall x t)).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hcb0)
            have h1_le : 1 ≤ (C : ℝ) * ((μ (Metric.ball x t)).toReal /
                (μ (Metric.closedBall x t)).toReal) := by
              rw [mul_div_assoc', one_le_div hcb_pos]
              exact hdoub_real
            nlinarith
      _ = (C : ℝ) * (((μ (Metric.closedBall x t)).toReal)⁻¹ *
            ∫ y in Metric.closedBall x t, ‖f y - f x‖ ∂μ) * (μ (Metric.ball x t)).toReal := by
          ring

/-- The *centered oscillation* functional $A_f^{(h)}(x, \epsilon)$ of `f` at `x` on scale `ε`
(Definition 5, line 255). -/
@[expose] noncomputable def centeredOsc (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ)
    (x : X) (ε : ℝ) : ℝ :=
  sSup ((fun t ↦ (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t) '' Ioo 0 ε)

/-- Evaluation of `centeredOsc`. -/
theorem centeredOsc_eq (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ) (x : X) (ε : ℝ) :
    centeredOsc μ h f x ε =
      sSup ((fun t ↦ (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t) '' Ioo 0 ε) :=
  rfl

/-- A function `f : X → ℝ` has *uniformly bounded centered oscillations* with respect to `h` if
there exist `ε > 0` and `C > 0` such that `(∫ y in B_t^{(h)}(x), |f y - f x| ∂μ) / Φ(x, t) ≤ C`
for a.e. `x` and all `0 < t < ε` (Definition 5, line 260). -/
def HasUnifBoundedCenteredOsc (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᵐ x ∂μ, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t ≤ C

/-- Characterization of `HasUnifBoundedCenteredOsc`. -/
theorem hasUnifBoundedCenteredOsc_iff (μ : Measure X) (h : X → X → ℝ) (f : X → ℝ) :
    HasUnifBoundedCenteredOsc μ h f ↔ (∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᵐ x ∂μ, ∀ t ∈ Ioo (0 : ℝ) ε,
      (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t ≤ C) := Iff.rfl

/-- Uniformly bounded centered oscillations imply `centeredOsc μ h f x ε < C + 1` a.e.
(Definition 5, line 262). -/
theorem HasUnifBoundedCenteredOsc.ae_centeredOsc_lt {μ : Measure X} {h : X → X → ℝ} {f : X → ℝ}
    (hf : HasUnifBoundedCenteredOsc μ h f) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᵐ x ∂μ, centeredOsc μ h f x ε < C := by
  rcases hf with ⟨ε, C, hε, hC, hbound⟩
  refine ⟨ε, C + 1, hε, by positivity, ?_⟩
  filter_upwards [hbound] with x hx
  have hne : ((fun t ↦ (∫ y in hBall h x t, |f y - f x| ∂μ) / hBallVolume μ h x t) ''
      Ioo 0 ε).Nonempty := ⟨_, ⟨ε / 2, ⟨half_pos hε, half_lt_self hε⟩, rfl⟩⟩
  have hle : centeredOsc μ h f x ε ≤ C := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hx t ht
  linarith

end DifferentiationAndOscillation

section ProbabilityAndFubini

variable {X : Type*} [MeasurableSpace X]

/-- Predicate asserting that `f : X → ℝ` is a probability density with respect to `μ`. -/
@[expose] def IsProbDensity (μ : Measure X) (f : X → ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ (∀ x : X, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1

/-- Definitional unfolding of `IsProbDensity`. -/
theorem isProbDensity_def (μ : Measure X) (f : X → ℝ) :
    IsProbDensity μ f =
      (AEStronglyMeasurable f μ ∧ (∀ x : X, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1) := rfl

/-- Characterization of `IsProbDensity`. -/
@[simp, grind =]
theorem isProbDensity_iff {μ : Measure X} {f : X → ℝ} :
    IsProbDensity μ f ↔
      AEStronglyMeasurable f μ ∧ (∀ x : X, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1 := Iff.rfl

/-- Predicate asserting that a random variable `Y : Ω → X` has `μ`-probability density `f`
under probability measure `P`. -/
@[expose] def HasDensityLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure X)
    (Y : Ω → X) (f : X → ℝ) : Prop :=
  IsProbDensity μ f ∧ ProbabilityTheory.HasLaw Y (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) P

/-- Definitional unfolding of `HasDensityLaw`. -/
theorem hasDensityLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : Measure X)
    (Y : Ω → X) (f : X → ℝ) :
    HasDensityLaw P μ Y f = (IsProbDensity μ f ∧
      ProbabilityTheory.HasLaw Y (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) P) := rfl

/-- Characterization of `HasDensityLaw`. -/
@[simp, grind =]
theorem hasDensityLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure X}
    {Y : Ω → X} {f : X → ℝ} :
    HasDensityLaw P μ Y f ↔ IsProbDensity μ f ∧
      ProbabilityTheory.HasLaw Y (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) P := Iff.rfl

private lemma isProbabilityMeasure_withDensity_of_isProbDensity {μ : Measure X} {f : X → ℝ}
    (hf : IsProbDensity μ f) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.2.2.1 (Filter.Eventually.of_forall hf.2.1),
      hf.2.2.2, ENNReal.ofReal_one]

/-- Fubini/Tonelli formula for the probability `ℙ(h(X₁, X₂) < t)` of two independent random
variables `X₁, X₂` with `μ`-densities `f, g`. -/
theorem prob_h_lt_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure X} [SFinite μ] {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {X₁ X₂ : Ω → X} (hindep : IndepFun X₁ X₂ P) {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ g) (t : ℝ)
    (hg_int : ∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ)
    (hfg_int : Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ) :
    (P {ω | h (X₁ ω) (X₂ ω) < t}).toReal = ∫ x, f x * (∫ y in hBall h x t, g y ∂μ) ∂μ := by
  let νf := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let νg := μ.withDensity (fun y ↦ ENNReal.ofReal (g y))
  have : IsProbabilityMeasure νf := isProbabilityMeasure_withDensity_of_isProbDensity hX₁.1
  have : IsProbabilityMeasure νg := isProbabilityMeasure_withDensity_of_isProbDensity hX₂.1
  have hprod : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = νf.prod νg := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hX₁.2.aemeasurable hX₂.2.aemeasurable
      (hX₁.2.map_eq ▸ inferInstance) (hX₂.2.map_eq ▸ inferInstance)).mp hindep,
      hX₁.2.map_eq, hX₂.2.map_eq]
  have hset : MeasurableSet {p : X × X | h p.1 p.2 < t} := hh measurableSet_Iio
  have hmap : P {ω | h (X₁ ω) (X₂ ω) < t} = (νf.prod νg) {p : X × X | h p.1 p.2 < t} := by
    rw [← hprod, Measure.map_apply_of_aemeasurable
      (hX₁.2.aemeasurable.prodMk hX₂.2.aemeasurable) hset]
    rfl
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hX₁.1.1.aemeasurable
  have hlint : (νf.prod νg) {p : X × X | h p.1 p.2 < t} =
      ENNReal.ofReal (∫ x, f x * (∫ y in hBall h x t, g y ∂μ) ∂μ) := by
    rw [Measure.prod_apply hset]
    have hinner : ∀ᵐ x ∂μ, νg {y | h x y < t} =
        ENNReal.ofReal (∫ y in hBall h x t, g y ∂μ) := by
      filter_upwards [hg_int] with x hgx
      have hx_meas : MeasurableSet (hBall h x t) :=
        (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
      change νg (hBall h x t) = ENNReal.ofReal (∫ y in hBall h x t, g y ∂μ)
      rw [withDensity_apply _ hx_meas,
        ← ofReal_integral_eq_lintegral_ofReal hgx
          (Filter.Eventually.of_forall fun y ↦ hX₂.1.2.1 y)]
    have hinner_aem : AEMeasurable
        (fun x ↦ ENNReal.ofReal (∫ y in hBall h x t, g y ∂μ)) μ :=
      AEMeasurable.ennreal_ofReal
        (((hX₂.1.1.comp_snd (μ := μ)).indicator hset).integral_prod_right'.aemeasurable.congr
          (Filter.Eventually.of_forall fun x ↦ by
            have hx_meas : MeasurableSet (hBall h x t) :=
              (hh.comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
            have hind :
                (fun y ↦ Set.indicator {p : X × X | h p.1 p.2 < t} (fun p ↦ g p.2) (x, y)) =
                  (hBall h x t).indicator g := by
              ext y; by_cases hy : h x y < t <;> simp [hBall, hy]
            dsimp only
            rw [hind, integral_indicator hx_meas]))
    change ∫⁻ x, νg {y | h x y < t} ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ENNReal.ofReal (∫ x, f x * (∫ y in hBall h x t, g y ∂μ) ∂μ)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hf_aem
      (hinner_aem.congr (Filter.EventuallyEq.symm hinner))]
    simp only [Pi.mul_apply]
    have hmul_ae : (fun x ↦ ENNReal.ofReal (f x) * νg {y | h x y < t}) =ᵐ[μ]
        (fun x ↦ ENNReal.ofReal (f x * ∫ y in hBall h x t, g y ∂μ)) := by
      filter_upwards [hinner] with x hx
      rw [hx, ← ENNReal.ofReal_mul (hX₁.1.2.1 x)]
    rw [lintegral_congr_ae hmul_ae,
      ← ofReal_integral_eq_lintegral_ofReal hfg_int
        (Filter.Eventually.of_forall fun x ↦ mul_nonneg (hX₁.1.2.1 x)
          (integral_nonneg fun y ↦ hX₂.1.2.1 y))]
  rw [hmap, hlint, ENNReal.toReal_ofReal
    (integral_nonneg fun x ↦ mul_nonneg (hX₁.1.2.1 x) (integral_nonneg fun y ↦ hX₂.1.2.1 y))]

/-- Centered ball-integral identity (`\label{eqn::pre_limit}`): splits `∫ y in B_t^{(h)}(x), g y`
into the centered fluctuation `∫ y in B_t^{(h)}(x), (g y - g x)` plus `g x * Φ(x, t)`. -/
theorem prob_h_lt_div_phi_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure X} [SFinite μ] {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {X₁ X₂ : Ω → X} (hindep : IndepFun X₁ X₂ P) {f g : X → ℝ}
    (hX₁ : HasDensityLaw P μ X₁ f) (hX₂ : HasDensityLaw P μ X₂ g) (ξ : X) (t : ℝ)
    (hΦξ : 0 < hBallVolume μ h ξ t)
    (hΦx : ∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤)
    (hg_int : ∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ)
    (hfg_int : Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ)
    (hosc_int : Integrable (fun x ↦
      f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ)
    (hprod_int : Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ) :
    (P {ω | h (X₁ ω) (X₂ ω) < t}).toReal / hBallVolume μ h ξ t =
      (∫ x, f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) +
      ∫ x, f x * g x * volumeRatio μ h x ξ t ∂μ := by
  rw [prob_h_lt_eq_integral hh hindep hX₁ hX₂ t hg_int hfg_int, ← integral_div,
    ← integral_add hosc_int hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [hΦx, hg_int] with x ⟨hx_pos, hx_fin⟩ hgx
  have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
  have hc_int : IntegrableOn (fun _ ↦ g x) (hBall h x t) μ :=
    integrableOn_const hx_fin.ne
  have hsub : ∫ y in hBall h x t, g y ∂μ =
      (∫ y in hBall h x t, (g y - g x) ∂μ) + g x * hBallVolume μ h x t := by
    rw [integral_sub hgx hc_int, setIntegral_const, Measure.real, smul_eq_mul, mul_comm,
      hBallVolume_def]
    ring
  rw [hsub, volumeRatio_def]
  field_simp [hΦξ.ne', hΦx_pos.ne']

/-- Dominated convergence limit (`\label{eqn::dom_convergence}`): under volume regularity, a.e.
$h$-Lebesgue differentiability of `g`, and uniformly bounded centered oscillations of `g`, the
weighted centered-oscillation integral converges to `0` as `t → 0⁺`. -/
theorem tendsto_centered_osc_integral_zero {μ : Measure X} {h : X → X → ℝ}
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ) {f g : X → ℝ}
    (hf_nonneg : ∀ x : X, 0 ≤ f x)
    (hfδ_int : Integrable (fun x ↦ f x * δ x ξ) μ)
    (hg_diff : ∀ᵐ x ∂μ, IsHLebesgueDiffAt μ h g x)
    (hg_osc : HasUnifBoundedCenteredOsc μ h g)
    (hmeas : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (fun x ↦
      f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ) :
    Tendsto (fun t ↦ ∫ x, f x * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rcases hreg with ⟨_, ε₁, c, C₁, hε₁, hc, hC₁, _, _, hae_reg⟩
  rcases hg_osc with ⟨ε₂, C₂, hε₂, hC₂, hae_osc⟩
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hbound_int : Integrable (fun x ↦ (C₁ * C₂) * (f x * δ x ξ)) μ :=
    hfδ_int.const_mul (C₁ * C₂)
  have htend := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : X ↦ (0 : ℝ)) (fun x ↦ (C₁ * C₂) * (f x * δ x ξ)) hmeas ?_ hbound_int ?_
  · simpa using htend
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
    have ht₂ : t ∈ Ioo 0 ε₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    filter_upwards [hae_reg, hae_osc] with x hx_reg hx_osc
    obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
    obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hvol t ht₁
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
      div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
    have havg_le : |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t| ≤ C₂ := by
      rw [abs_div, abs_of_pos hΦx_pos]
      calc |∫ y in hBall h x t, (g y - g x) ∂μ| / hBallVolume μ h x t
          ≤ (∫ y in hBall h x t, |g y - g x| ∂μ) / hBallVolume μ h x t :=
            div_le_div_of_nonneg_right abs_integral_le_integral_abs hΦx_pos.le
        _ ≤ C₂ := hx_osc t ht₂
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nonneg x), abs_of_nonneg hrat_nn]
    calc f x * volumeRatio μ h x ξ t *
          |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t|
        ≤ f x * (C₁ * δ x ξ) * C₂ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_hi (hf_nonneg x)) havg_le
            (abs_nonneg _) (mul_nonneg (hf_nonneg x) (mul_nonneg hC₁.le hδ_pos.le))
      _ = (C₁ * C₂) * (f x * δ x ξ) := by ring
  · filter_upwards [hae_reg, hg_diff] with x hx_reg hx_diff
    obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
    have havg0 : Tendsto (fun t ↦ (∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx_diff ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t _
        exact norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
        obtain ⟨hx_pos, hx_fin, _, _⟩ := hvol t ht
        have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hΦx_pos]
        exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hΦx_pos.le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using havg0.norm.const_mul (f x * (C₁ * δ x ξ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT hε₁] with t ht
      obtain ⟨_, _, _, hrat_hi⟩ := hvol t ht
      have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
        div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrat_hi (hf_nonneg x))
        (norm_nonneg ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t))
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg x), abs_of_nonneg hrat_nn,
        mul_assoc] using hmul

/-- Cauchy--Schwarz / AM-GM integrability of `f * g * δ(·, ξ)` from `f² * δ(·, ξ)` and
`g² * δ(·, ξ)` when `δ(·, ξ)` is `AEStronglyMeasurable`. -/
theorem integrable_mul_mul_of_sq_mul {μ : Measure X} {f g w : X → ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2w : Integrable (fun x ↦ f x ^ 2 * w x) μ)
    (hg2w : Integrable (fun x ↦ g x ^ 2 * w x) μ) :
    Integrable (fun x ↦ f x * g x * w x) μ := by
  refine ((hf2w.add hg2w).const_mul (1 / 2 : ℝ)).mono'
    ((hf_meas.mul hg_meas).mul hw_meas) ?_
  filter_upwards [hw_nn] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
  have habs : |f x * g x| ≤ (1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2) := by
    rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
    nlinarith [sq_nonneg (|f x| - |g x|)]
  calc |f x * g x| * w x ≤ ((1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2)) * w x :=
        mul_le_mul_of_nonneg_right habs hx
    _ = (1 / 2 : ℝ) * (f x ^ 2 * w x + g x ^ 2 * w x) := by ring

/-- Integrability of `f * g * volumeRatio μ h · ξ t` directly from `f² * δ(·, ξ)` and
`g² * δ(·, ξ)` without requiring a separate measurability assumption on `δ`. -/
theorem integrable_mul_volumeRatio_of_sq_mul {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {f g : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * δ x ξ) μ)
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * δ x ξ) μ) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ := by
  obtain ⟨ε, _, C, hε, _, hC, _, _, hae_reg⟩ := hreg.exists_bounds
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  refine ((hf2δ.add hg2δ).const_mul (C / 2)).mono'
    ((hf_meas.mul hg_meas).mul (aestronglyMeasurable_volumeRatio hh ξ t)) ?_
  filter_upwards [hae_reg] with x hx_reg
  obtain ⟨_, _, _, hrat_hi⟩ := hx_reg.2.2 t ht
  have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
    div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
  have habs : |f x * g x| ≤ (1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2) := by
    rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
    nlinarith [sq_nonneg (|f x| - |g x|)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn]
  calc |f x * g x| * volumeRatio μ h x ξ t
      ≤ ((1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2)) * (C * δ x ξ) :=
        mul_le_mul habs hrat_hi hrat_nn (by positivity)
    _ = (C / 2) * (f x ^ 2 * δ x ξ + g x ^ 2 * δ x ξ) := by ring

/-- Integrability of `f * g * volumeRatio μ h · ξ t` for `0 < t < ε` from integrability of
`|f * g| * δ(·, ξ)`. -/
theorem integrable_mul_volumeRatio {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {f g : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hfgδ : Integrable (fun x ↦ |f x * g x| * δ x ξ) μ) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ := by
  obtain ⟨ε, _, C, hε, _, hC, _, _, hae_reg⟩ := hreg.exists_bounds
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  refine (hfgδ.const_mul C).mono'
    ((hf_meas.mul hg_meas).mul (aestronglyMeasurable_volumeRatio hh ξ t)) ?_
  filter_upwards [hae_reg] with x hx_reg
  obtain ⟨_, _, _, hrat_hi⟩ := hx_reg.2.2 t ht
  have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
    div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn]
  calc |f x * g x| * volumeRatio μ h x ξ t
      ≤ |f x * g x| * (C * δ x ξ) := mul_le_mul_of_nonneg_left hrat_hi (abs_nonneg _)
    _ = C * (|f x * g x| * δ x ξ) := by ring

/-- Bounded centered oscillation of `g` plus integrability of `f * δ(·, ξ)` and `f * g * δ(·, ξ)`
gives all ball-integral integrability conditions needed for `prob_h_lt_div_phi_eq` on small radii
`0 < t < ε`. -/
theorem integrable_ball_data_of_osc {μ : Measure X} [SFinite μ]
    {h : X → X → ℝ} (hh : Measurable (Function.uncurry h))
    {δ : X → X → ℝ} {ξ : X} (hreg : IsVolumeRegular μ h δ ξ)
    {f g : X → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_nn : ∀ x : X, 0 ≤ f x)
    (hg_meas : AEStronglyMeasurable g μ) (hg_nn : ∀ x : X, 0 ≤ g x)
    (hg_int : Integrable g μ)
    (hfδ : Integrable (fun x ↦ f x * δ x ξ) μ)
    (hfgδ : Integrable (fun x ↦ f x * g x * δ x ξ) μ)
    (hg_osc : HasUnifBoundedCenteredOsc μ h g) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      (∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤) ∧
      (∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ) ∧
      Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ ∧
      Integrable (fun x ↦ f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ ∧
      Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ := by
  obtain ⟨ε₁, _, C₁, hε₁, _, hC₁, _, hξ_meas, hae_reg⟩ := hreg.exists_bounds
  obtain ⟨ε₂, C₂, hε₂, hC₂, hae_osc⟩ := hg_osc
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦ ?_⟩
  have ht₁ : t ∈ Ioo 0 ε₁ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht₂ : t ∈ Ioo 0 ε₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  have hΦx : ∀ᵐ x ∂μ, 0 < μ (hBall h x t) ∧ μ (hBall h x t) < ⊤ := by
    filter_upwards [hae_reg] with x hx
    exact ⟨(hx.2.2 t ht₁).1, (hx.2.2 t ht₁).2.1⟩
  have hgx_int : ∀ᵐ x ∂μ, IntegrableOn g (hBall h x t) μ :=
    Filter.Eventually.of_forall fun _ ↦ hg_int.integrableOn
  have hfg_rat : Integrable (fun x ↦ f x * g x * volumeRatio μ h x ξ t) μ := by
    refine (hfgδ.const_mul C₁).mono'
      ((hf_meas.mul hg_meas).mul (aestronglyMeasurable_volumeRatio hh ξ t)) ?_
    filter_upwards [hae_reg] with x hx_reg
    obtain ⟨_, _, _, hrat_hi⟩ := hx_reg.2.2 t ht₁
    have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
      div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrat_nn, abs_mul,
      abs_of_nonneg (hf_nn x), abs_of_nonneg (hg_nn x)]
    calc f x * g x * volumeRatio μ h x ξ t ≤ f x * g x * (C₁ * δ x ξ) :=
          mul_le_mul_of_nonneg_left hrat_hi (mul_nonneg (hf_nn x) (hg_nn x))
      _ = C₁ * (f x * g x * δ x ξ) := by ring
  have hosc_int : Integrable (fun x ↦ f x * volumeRatio μ h x ξ t *
      ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ := by
    have hae_m : AEStronglyMeasurable (fun x ↦ f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t)) μ := by
      have hint_sub : AEStronglyMeasurable
          (fun x ↦ ∫ y in hBall h x t, (g y - g x) ∂μ) μ := by
        have hm1 : AEStronglyMeasurable
            (fun x ↦ (∫ y in hBall h x t, g y ∂μ) - g x * hBallVolume μ h x t) μ :=
          ((aestronglyMeasurable_mul_ballIntegral hh
            (aestronglyMeasurable_const (b := (1 : ℝ))) hg_meas t).congr
            (Filter.Eventually.of_forall fun x ↦ by simp)).sub
            (hg_meas.mul (aestronglyMeasurable_hBallVolume hh t))
        refine hm1.congr ?_
        filter_upwards [hΦx, hgx_int] with x ⟨_, hx_fin⟩ hgx
        rw [integral_sub hgx (integrableOn_const hx_fin.ne), setIntegral_const, Measure.real,
          smul_eq_mul, mul_comm, hBallVolume_def]
      have hdiv_m : AEStronglyMeasurable
          (fun x ↦ (∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) μ :=
        (hint_sub.aemeasurable.div
          (aestronglyMeasurable_hBallVolume hh t).aemeasurable).aestronglyMeasurable
      exact (hf_meas.mul (aestronglyMeasurable_volumeRatio hh ξ t)).mul hdiv_m
    refine (hfδ.const_mul (C₁ * C₂)).mono' hae_m ?_
    filter_upwards [hae_reg, hae_osc] with x hx_reg hx_osc
    obtain ⟨_, hδ_pos, hvol⟩ := hx_reg
    obtain ⟨hx_pos, hx_fin, _, hrat_hi⟩ := hvol t ht₁
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hrat_nn : 0 ≤ volumeRatio μ h x ξ t :=
      div_nonneg (hBallVolume_nonneg μ h x t) (hBallVolume_nonneg μ h ξ t)
    have havg_le : |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t| ≤ C₂ := by
      rw [abs_div, abs_of_pos hΦx_pos]
      calc |∫ y in hBall h x t, (g y - g x) ∂μ| / hBallVolume μ h x t
          ≤ (∫ y in hBall h x t, |g y - g x| ∂μ) / hBallVolume μ h x t :=
            div_le_div_of_nonneg_right abs_integral_le_integral_abs hΦx_pos.le
        _ ≤ C₂ := hx_osc t ht₂
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn x), abs_of_nonneg hrat_nn]
    calc f x * volumeRatio μ h x ξ t *
          |(∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t|
        ≤ f x * (C₁ * δ x ξ) * C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrat_hi (hf_nn x)) havg_le
            (abs_nonneg _) (mul_nonneg (hf_nn x) (mul_nonneg hC₁.le hδ_pos.le))
      _ = C₁ * C₂ * (f x * δ x ξ) := by ring
  have hfg_int : Integrable (fun x ↦ f x * ∫ y in hBall h x t, g y ∂μ) μ := by
    have hΦξ_pos : 0 < hBallVolume μ h ξ t :=
      ENNReal.toReal_pos (hξ_meas t ht₁).1.ne' (hξ_meas t ht₁).2.ne
    have hsum : Integrable (fun x ↦ hBallVolume μ h ξ t * (f x * volumeRatio μ h x ξ t *
        ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) +
        f x * g x * volumeRatio μ h x ξ t)) μ :=
      (hosc_int.add hfg_rat).const_mul (hBallVolume μ h ξ t)
    refine hsum.mono' (aestronglyMeasurable_mul_ballIntegral hh hf_meas hg_meas t) ?_
    filter_upwards [hΦx, hgx_int] with x ⟨hx_pos, hx_fin⟩ hgx
    have hΦx_pos : 0 < hBallVolume μ h x t := ENNReal.toReal_pos hx_pos.ne' hx_fin.ne
    have hc_int : IntegrableOn (fun _ ↦ g x) (hBall h x t) μ := integrableOn_const hx_fin.ne
    have hsub : ∫ y in hBall h x t, g y ∂μ =
        (∫ y in hBall h x t, (g y - g x) ∂μ) + g x * hBallVolume μ h x t := by
      rw [integral_sub hgx hc_int, setIntegral_const, Measure.real, smul_eq_mul, mul_comm,
        hBallVolume_def]
      ring
    have heq : hBallVolume μ h ξ t * (f x * volumeRatio μ h x ξ t *
          ((∫ y in hBall h x t, (g y - g x) ∂μ) / hBallVolume μ h x t) +
        f x * g x * volumeRatio μ h x ξ t) =
        f x * ∫ y in hBall h x t, g y ∂μ := by
      rw [hsub, volumeRatio_def]
      field_simp [hΦξ_pos.ne', hΦx_pos.ne']
    rw [heq, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hf_nn x) (integral_nonneg fun y ↦ hg_nn y))]
  exact ⟨hΦx, hgx_int, hfg_int, hosc_int, hfg_rat⟩

end ProbabilityAndFubini

end Papers.arxiv_2511_04870
