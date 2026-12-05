module

/-
Source paper attribution (adapted work):
Adapted from Juha Kinnunen, Juha Lehrbäck, Antti V. Vähäkangas, and Dachun Yang,
"Self-improving properties of weighted norm inequalities on metric measure spaces",
arXiv:2501.17651 (v1), https://arxiv.org/abs/2501.17651 (Copyright © 2025 the authors),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties
per Section 5). Lean 4 formalization adapted by AI; no endorsement by the authors is implied.
See Papers/arxiv_2501_17651/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic
public import Papers.arxiv_2501_17651.Preliminaries

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal

/-!
# Muckenhoupt Weights on Metric Measure Spaces

This module formalizes the theory of metric weights, weighted measures, doubling weights, and
Muckenhoupt $A_p$ weights ($1 < p < \infty$) on metric measure spaces from Kinnunen, Lehrbäck,
Vähäkangas, and Yang (`arXiv:2501.17651v1`), establishing conjugate-exponent duality, the weighted
Hölder inequality for open-ball integral averages, and the open-ball doubling property of
Muckenhoupt weights.

## Main declarations

- `Papers.arxiv_2501_17651.IsMetricWeight`, `Papers.arxiv_2501_17651.isMetricWeight_def`,
  `Papers.arxiv_2501_17651.isMetricWeight_iff`, `Papers.arxiv_2501_17651.IsMetricWeight.measurable`,
  `Papers.arxiv_2501_17651.IsMetricWeight.integrableOn_ball`,
  `Papers.arxiv_2501_17651.IsMetricWeight.ae_pos`,
  `Papers.arxiv_2501_17651.IsMetricWeight.ae_nonneg`,
  `Papers.arxiv_2501_17651.isMetricWeight_const`,
  `Papers.arxiv_2501_17651.isMetricWeight_one`: measurable almost-everywhere positive real weights
  integrable on open balls of positive radius.
- `Papers.arxiv_2501_17651.metricWeightMeasure`,
  `Papers.arxiv_2501_17651.metricWeightMeasure_def`,
  `Papers.arxiv_2501_17651.metricWeightMeasure_apply`,
  `Papers.arxiv_2501_17651.metricWeightMeasure_one`,
  `Papers.arxiv_2501_17651.metricWeightMeasure_congr_ae`,
  `Papers.arxiv_2501_17651.lintegral_metricWeightMeasure`,
  `Papers.arxiv_2501_17651.setLIntegral_metricWeightMeasure`,
  `Papers.arxiv_2501_17651.IsMetricWeight.metricWeightMeasure_ball_eq_ofReal_integral`,
  `Papers.arxiv_2501_17651.IsMetricWeight.metricWeightMeasure_real_ball`,
  `Papers.arxiv_2501_17651.IsMetricWeight.metricWeightMeasure_ball_pos`,
  `Papers.arxiv_2501_17651.IsMetricWeight.setIntegral_ball_pos`,
  `Papers.arxiv_2501_17651.IsMetricWeight.metricWeightMeasure_ball_lt_top`,
  `Papers.arxiv_2501_17651.IsMetricWeight.sigmaFinite_metricWeightMeasure`,
  `Papers.arxiv_2501_17651.IsMetricWeight.ae_metricWeightMeasure_iff`,
  `Papers.arxiv_2501_17651.IsMetricWeight.aemeasurable_metricWeightMeasure_iff`,
  `Papers.arxiv_2501_17651.IsMetricWeight.aestronglyMeasurable_metricWeightMeasure_iff`: weighted
  measure $w(E) = \int_E w\,d\mu$, ball positivity/finiteness, $\sigma$-finiteness, and
  $\mu$-equivalence.
- `Papers.arxiv_2501_17651.IsDoublingWeightWith`,
  `Papers.arxiv_2501_17651.isDoublingWeightWith_def`,
  `Papers.arxiv_2501_17651.isDoublingWeightWith_iff`,
  `Papers.arxiv_2501_17651.IsDoublingMetricWeight`,
  `Papers.arxiv_2501_17651.isDoublingMetricWeight_def`,
  `Papers.arxiv_2501_17651.isDoublingMetricWeight_iff`,
  `Papers.arxiv_2501_17651.IsDoublingWeightWith.mono`,
  `Papers.arxiv_2501_17651.isDoublingWeightWith_iff_integral`,
  `Papers.arxiv_2501_17651.IsOpenBallDoubling.isDoublingWeightWith_one`,
  `Papers.arxiv_2501_17651.IsDoublingWeightWith.isDoublingMeasureWith_metricWeightMeasure`,
  `Papers.arxiv_2501_17651.IsDoublingWeightWith.isDoublingMetricMeasureWith_metricWeightMeasure`,
  `Papers.arxiv_2501_17651.IsDoublingWeightWith.isDoublingMetricMeasure_metricWeightMeasure`:
  open-ball doubling weights, Bochner-integral characterization, and closed-ball doubling bridges.
- `Papers.arxiv_2501_17651.apCharacteristic`, `Papers.arxiv_2501_17651.apCharacteristic_def`,
  `Papers.arxiv_2501_17651.apCharacteristic_congr_ae`,
  `Papers.arxiv_2501_17651.apCharacteristic_le_iff`,
  `Papers.arxiv_2501_17651.mul_rpow_setLAverage_le_apCharacteristic`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_def`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_iff`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.isMuckenhouptWeight`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_of_isMuckenhouptWeight`,
  `Papers.arxiv_2501_17651.one_le_apCharacteristic`,
  `Papers.arxiv_2501_17651.one_le_apCharacteristic_toReal`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_const`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_one`,
  `Papers.arxiv_2501_17651.apCharacteristic_const`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.integrableOn_dual_ball`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.mul_rpow_average_ball_le`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_iff_exists_real_bound`,
  `Papers.arxiv_2501_17651.apCharacteristic_anti_exponent`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.mono_exponent`: Muckenhoupt $A_p$ weights and
  $[w]_{A_p}$, real Bochner-average characterization, unit lower bound, and nestedness
  $A_p \subseteq A_q$.
- `Papers.arxiv_2501_17651.apCharacteristic_dual_eq`,
  `Papers.arxiv_2501_17651.isMuckenhouptApWeight_dual_iff`: conjugate-exponent duality
  $w \in A_p \iff w^{1 - p'} \in A_{p'}$ with $p' = p / (p - 1)$.
- `Papers.arxiv_2501_17651.setLAverage_le_apCharacteristic_mul_weighted`,
  `Papers.arxiv_2501_17651.average_le_apCharacteristic_toReal_mul_weighted`: weighted Hölder
  inequality for integral averages over open balls.
- `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.isDoublingWeightWith`,
  `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.isDoublingMetricWeight`: open-ball doubling of
  $w \in A_p$ with explicit constant $c_\mu^p [w]_{A_p}$.

## Source correspondence

- `arXiv:2501.17651v1`, Section 3 (`\label{s.muck}`):
  - Lines 436–450 (`\label{def.semilocal}`, `\eqref{e.w_meas}`):
    `Papers.arxiv_2501_17651.IsMetricWeight`, `Papers.arxiv_2501_17651.metricWeightMeasure`,
    `Papers.arxiv_2501_17651.IsDoublingWeightWith`,
    `Papers.arxiv_2501_17651.IsDoublingMetricWeight`,
    `Papers.arxiv_2501_17651.isDoublingWeightWith_iff_integral`.
  - Lines 453–463 (`\label{d.A_p}`, `\eqref{e.A_pd}`):
    `Papers.arxiv_2501_17651.apCharacteristic`, `Papers.arxiv_2501_17651.IsMuckenhouptApWeight`,
    `Papers.arxiv_2501_17651.isMuckenhouptApWeight_iff_exists_real_bound`.
  - Line 465 ($A_p \subseteq A_q$): `Papers.arxiv_2501_17651.apCharacteristic_anti_exponent`,
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.mono_exponent`.
  - Lines 480–516 (`\label{l.approp}`): `Papers.arxiv_2501_17651.apCharacteristic_dual_eq`,
    `Papers.arxiv_2501_17651.isMuckenhouptApWeight_dual_iff`.
  - Lines 522–545 (`\label{l.K_est}`):
    `Papers.arxiv_2501_17651.setLAverage_le_apCharacteristic_mul_weighted`,
    `Papers.arxiv_2501_17651.average_le_apCharacteristic_toReal_mul_weighted`.
  - Lines 552–570 (`\label{l.Ap_dbl}`):
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.isDoublingWeightWith`,
    `Papers.arxiv_2501_17651.IsMuckenhouptApWeight.isDoublingMetricWeight`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_17651

/-! ### 1. Metric Weights, Weighted Measures, and Doubling Weights -/

section MetricWeights

section Defs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A real-valued function `w : X → ℝ` on a pseudometric measure space `(X, μ)` is a *metric weight*
if `w` is measurable, Bochner integrable on every open ball `Metric.ball x r` (`0 < r`), and
strictly positive `μ`-almost everywhere. -/
def IsMetricWeight (μ : Measure X) (w : X → ℝ) : Prop :=
  Measurable w ∧ (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn w (Metric.ball x r) μ) ∧
    ∀ᵐ x ∂μ, 0 < w x

/-- Definitional unfolding of `MeasureTheory.IsMetricWeight`. -/
theorem isMetricWeight_def (μ : Measure X) (w : X → ℝ) :
    IsMetricWeight μ w =
      (Measurable w ∧ (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn w (Metric.ball x r) μ) ∧
        ∀ᵐ x ∂μ, 0 < w x) := rfl

/-- Logical characterization of `MeasureTheory.IsMetricWeight`. -/
@[simp, grind =]
theorem isMetricWeight_iff {μ : Measure X} {w : X → ℝ} :
    IsMetricWeight μ w ↔
      Measurable w ∧ (∀ (x : X) {r : ℝ}, 0 < r → IntegrableOn w (Metric.ball x r) μ) ∧
        ∀ᵐ x ∂μ, 0 < w x := Iff.rfl

namespace IsMetricWeight

variable {μ : Measure X} {w : X → ℝ}

/-- Every metric weight is measurable. -/
theorem measurable (hw : IsMetricWeight μ w) : Measurable w := hw.1

/-- Every metric weight is Bochner integrable on open balls of positive radius. -/
theorem integrableOn_ball (hw : IsMetricWeight μ w) (x : X) {r : ℝ} (hr : 0 < r) :
    IntegrableOn w (Metric.ball x r) μ := hw.2.1 x hr

/-- Every metric weight is strictly positive `μ`-almost everywhere. -/
theorem ae_pos (hw : IsMetricWeight μ w) : ∀ᵐ x ∂μ, 0 < w x := hw.2.2

/-- Every metric weight is nonnegative `μ`-almost everywhere. -/
theorem ae_nonneg (hw : IsMetricWeight μ w) : ∀ᵐ x ∂μ, 0 ≤ w x :=
  hw.ae_pos.mono fun _ hx ↦ hx.le

end IsMetricWeight

/-- Every strictly positive constant `0 < c` defines a metric weight on any opens-measurable
pseudometric space carrying a Borel-regular metric measure `μ`. -/
theorem isMetricWeight_const [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] {c : ℝ} (hc : 0 < c) :
    IsMetricWeight μ (fun _ ↦ c) :=
  ⟨measurable_const,
    fun x {_} hr ↦ integrableOn_const (IsBorelRegularMetricMeasure.measure_ball_ne_top μ x hr),
    .of_forall fun _ ↦ hc⟩

/-- The constant function `1` is a metric weight on any opens-measurable pseudometric space
carrying a Borel-regular metric measure `μ`. -/
theorem isMetricWeight_one [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] :
    IsMetricWeight μ (fun _ ↦ (1 : ℝ)) :=
  isMetricWeight_const zero_lt_one

end Defs

section WeightMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The weighted measure `w(E) = ∫_E w(x) dμ(x)` associated with a real density `w : X → ℝ`,
realized via `Measure.withDensity` of `x ↦ ENNReal.ofReal (w x)`. -/
noncomputable def metricWeightMeasure (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `MeasureTheory.metricWeightMeasure`. -/
theorem metricWeightMeasure_def (μ : Measure X) (w : X → ℝ) :
    metricWeightMeasure μ w = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

/-- Evaluation of `metricWeightMeasure` on a measurable set `E`. -/
@[simp, grind =]
theorem metricWeightMeasure_apply (μ : Measure X) (w : X → ℝ) {E : Set X} (hE : MeasurableSet E) :
    metricWeightMeasure μ w E = ∫⁻ x in E, ENNReal.ofReal (w x) ∂μ :=
  withDensity_apply _ hE

/-- The weighted measure associated with the unit weight `fun _ ↦ 1` is `μ` itself. -/
@[simp]
theorem metricWeightMeasure_one (μ : Measure X) : metricWeightMeasure μ (fun _ ↦ 1) = μ := by
  simp [metricWeightMeasure_def]

/-- Almost-everywhere congruence of `metricWeightMeasure`. -/
theorem metricWeightMeasure_congr_ae {μ : Measure X} {w₁ w₂ : X → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    metricWeightMeasure μ w₁ = metricWeightMeasure μ w₂ :=
  withDensity_congr_ae (h.mono fun _ hx ↦ by dsimp; rw [hx])

/-- Lower Lebesgue integration against `metricWeightMeasure μ w` for a measurable real function `w`
pulls back to multiplication by `ENNReal.ofReal (w x)` against `μ`, without measurability
hypotheses on the integrand `f`. -/
theorem lintegral_metricWeightMeasure {μ : Measure X} {w : X → ℝ} (hw : Measurable w)
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂metricWeightMeasure μ w = ∫⁻ x, ENNReal.ofReal (w x) * f x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable μ hw.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f

/-- Restricted lower Lebesgue integration over a measurable set `E` against
`metricWeightMeasure μ w` for a measurable real function `w`. -/
theorem setLIntegral_metricWeightMeasure {μ : Measure X} {w : X → ℝ} (hw : Measurable w)
    (f : X → ℝ≥0∞) {E : Set X} (hE : MeasurableSet E) :
    ∫⁻ x in E, f x ∂metricWeightMeasure μ w = ∫⁻ x in E, ENNReal.ofReal (w x) * f x ∂μ :=
  setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable μ hw.ennreal_ofReal f hE
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)

end WeightMeasure

namespace IsMetricWeight

section General

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}

/-- For any metric weight `w`, a property holds `metricWeightMeasure μ w`-almost everywhere if and
only if it holds `μ`-almost everywhere. -/
theorem ae_metricWeightMeasure_iff (hw : IsMetricWeight μ w) {P : X → Prop} :
    (∀ᵐ x ∂metricWeightMeasure μ w, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [metricWeightMeasure_def, ae_withDensity_iff hw.measurable.ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, hw.ae_pos] with x hx hpos
  exact hx (ENNReal.ofReal_pos.mpr hpos).ne'

/-- Almost-everywhere measurability with respect to `metricWeightMeasure μ w` is equivalent to
almost-everywhere measurability with respect to `μ` for any metric weight `w`. -/
theorem aemeasurable_metricWeightMeasure_iff {β : Type*} [MeasurableSpace β]
    (hw : IsMetricWeight μ w) {f : X → β} :
    AEMeasurable f (metricWeightMeasure μ w) ↔ AEMeasurable f μ :=
  ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, hw.ae_metricWeightMeasure_iff.mp hfg⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, hw.ae_metricWeightMeasure_iff.mpr hfg⟩⟩

/-- Almost-everywhere strong measurability with respect to `metricWeightMeasure μ w` is equivalent
to almost-everywhere strong measurability with respect to `μ` for any metric weight `w`. -/
theorem aestronglyMeasurable_metricWeightMeasure_iff {E : Type*} [TopologicalSpace E]
    (hw : IsMetricWeight μ w) {f : X → E} :
    AEStronglyMeasurable f (metricWeightMeasure μ w) ↔ AEStronglyMeasurable f μ :=
  ⟨fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, hw.ae_metricWeightMeasure_iff.mp hfg⟩,
    fun ⟨g, hg, hfg⟩ ↦ ⟨g, hg, hw.ae_metricWeightMeasure_iff.mpr hfg⟩⟩

end General

section OpensMeasurable

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {w : X → ℝ}

/-- On an opens-measurable pseudometric space, the weighted measure of an open ball of positive
radius equals `ENNReal.ofReal` of the Bochner integral of `w` over that ball. -/
theorem metricWeightMeasure_ball_eq_ofReal_integral (hw : IsMetricWeight μ w) (x : X) {r : ℝ}
    (hr : 0 < r) :
    metricWeightMeasure μ w (Metric.ball x r) =
      ENNReal.ofReal (∫ y in Metric.ball x r, w y ∂μ) := by
  rw [metricWeightMeasure_apply μ w Metric.isOpen_ball.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (hw.integrableOn_ball x hr)
      (ae_restrict_of_ae hw.ae_nonneg)]

/-- On an opens-measurable pseudometric space, the real-valued weighted measure
`(metricWeightMeasure μ w).real` of an open ball of positive radius equals the Bochner integral
`∫ y in Metric.ball x r, w y ∂μ`. -/
theorem metricWeightMeasure_real_ball (hw : IsMetricWeight μ w) (x : X) {r : ℝ} (hr : 0 < r) :
    (metricWeightMeasure μ w).real (Metric.ball x r) = ∫ y in Metric.ball x r, w y ∂μ := by
  rw [measureReal_def, hw.metricWeightMeasure_ball_eq_ofReal_integral x hr,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hw.ae_nonneg))]

/-- On an opens-measurable pseudometric space, every open ball of positive radius has finite
`metricWeightMeasure μ w` mass. -/
theorem metricWeightMeasure_ball_lt_top (hw : IsMetricWeight μ w) (x : X) {r : ℝ} (hr : 0 < r) :
    metricWeightMeasure μ w (Metric.ball x r) < ∞ := by
  rw [hw.metricWeightMeasure_ball_eq_ofReal_integral x hr]
  exact ENNReal.ofReal_lt_top

/-- On a nonempty opens-measurable pseudometric space, `metricWeightMeasure μ w` is $\sigma$-finite
for every metric weight `w`. -/
theorem sigmaFinite_metricWeightMeasure [Nonempty X] (hw : IsMetricWeight μ w) :
    SigmaFinite (metricWeightMeasure μ w) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨⟨⟨fun n : ℕ ↦ Metric.ball x₀ (n + 1 : ℝ), fun _ ↦ trivial,
    fun n ↦ hw.metricWeightMeasure_ball_lt_top x₀ (by positivity), ?_⟩⟩⟩
  ext y; simp only [mem_iUnion, Metric.mem_ball, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
  exact ⟨n, hn.trans_le (by exact_mod_cast Nat.le_succ n)⟩

/-- Under a Borel-regular metric measure `μ` (with open sets measurable), every open ball of
positive radius has strictly positive `metricWeightMeasure μ w` mass. -/
theorem metricWeightMeasure_ball_pos [IsBorelRegularMetricMeasure μ] (hw : IsMetricWeight μ w)
    (x : X) {r : ℝ} (hr : 0 < r) :
    0 < metricWeightMeasure μ w (Metric.ball x r) := by
  rw [metricWeightMeasure_def]
  exact withDensity_ball_pos hw.measurable.ennreal_ofReal.aemeasurable
    (hw.ae_pos.mono fun _ hx ↦ ENNReal.ofReal_pos.mpr hx)
    (IsBorelRegularMetricMeasure.measure_ball_pos μ x hr)

/-- Under a Borel-regular metric measure `μ` (with open sets measurable), the Bochner integral of a
metric weight `w` over any open ball of positive radius is strictly positive. -/
theorem setIntegral_ball_pos [IsBorelRegularMetricMeasure μ] (hw : IsMetricWeight μ w)
    (x : X) {r : ℝ} (hr : 0 < r) :
    0 < ∫ y in Metric.ball x r, w y ∂μ := by
  have hpos := hw.metricWeightMeasure_ball_pos x hr
  rwa [hw.metricWeightMeasure_ball_eq_ofReal_integral x hr, ENNReal.ofReal_pos] at hpos

end OpensMeasurable

end IsMetricWeight

section DoublingWeights

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A function `w : X → ℝ` is a *doubling weight with constant `cw`* (`1 ≤ cw`) on `(X, μ)` if `w`
is a metric weight and `metricWeightMeasure μ w (Metric.ball x (2 * r)) ≤
ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r)` for all `x : X` and `0 < r`. -/
def IsDoublingWeightWith (μ : Measure X) (cw : ℝ) (w : X → ℝ) : Prop :=
  IsMetricWeight μ w ∧ 1 ≤ cw ∧ ∀ (x : X) {r : ℝ}, 0 < r →
    metricWeightMeasure μ w (Metric.ball x (2 * r)) ≤
      ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r)

/-- Definitional unfolding of `MeasureTheory.IsDoublingWeightWith`. -/
theorem isDoublingWeightWith_def (μ : Measure X) (cw : ℝ) (w : X → ℝ) :
    IsDoublingWeightWith μ cw w =
      (IsMetricWeight μ w ∧ 1 ≤ cw ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        metricWeightMeasure μ w (Metric.ball x (2 * r)) ≤
          ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r)) := rfl

/-- Logical characterization of `MeasureTheory.IsDoublingWeightWith`. -/
@[simp, grind =]
theorem isDoublingWeightWith_iff {μ : Measure X} {cw : ℝ} {w : X → ℝ} :
    IsDoublingWeightWith μ cw w ↔
      IsMetricWeight μ w ∧ 1 ≤ cw ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        metricWeightMeasure μ w (Metric.ball x (2 * r)) ≤
          ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r) := Iff.rfl

/-- A function `w : X → ℝ` is a *doubling metric weight* on `(X, μ)` if it satisfies
`IsDoublingWeightWith μ cw w` for some constant `cw : ℝ`. -/
def IsDoublingMetricWeight (μ : Measure X) (w : X → ℝ) : Prop :=
  ∃ cw : ℝ, IsDoublingWeightWith μ cw w

/-- Definitional unfolding of `MeasureTheory.IsDoublingMetricWeight`. -/
theorem isDoublingMetricWeight_def (μ : Measure X) (w : X → ℝ) :
    IsDoublingMetricWeight μ w = ∃ cw : ℝ, IsDoublingWeightWith μ cw w := rfl

/-- Logical characterization of `MeasureTheory.IsDoublingMetricWeight`. -/
@[simp, grind =]
theorem isDoublingMetricWeight_iff {μ : Measure X} {w : X → ℝ} :
    IsDoublingMetricWeight μ w ↔ ∃ cw : ℝ, IsDoublingWeightWith μ cw w := Iff.rfl

namespace IsDoublingWeightWith

variable {μ : Measure X} {cw cw₁ cw₂ : ℝ} {w : X → ℝ}

/-- Every doubling weight is a metric weight. -/
theorem isMetricWeight (hw : IsDoublingWeightWith μ cw w) : IsMetricWeight μ w := hw.1

/-- The doubling constant of a doubling weight satisfies `1 ≤ cw`. -/
theorem one_le (hw : IsDoublingWeightWith μ cw w) : 1 ≤ cw := hw.2.1

/-- The doubling constant of a doubling weight is strictly positive (`0 < cw`). -/
theorem pos (hw : IsDoublingWeightWith μ cw w) : 0 < cw := zero_lt_one.trans_le hw.one_le

/-- Open-ball doubling inequality for `metricWeightMeasure μ w` in `ℝ≥0∞`. -/
theorem metricWeightMeasure_ball_two_mul_le (hw : IsDoublingWeightWith μ cw w) (x : X) {r : ℝ}
    (hr : 0 < r) :
    metricWeightMeasure μ w (Metric.ball x (2 * r)) ≤
      ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r) := hw.2.2 x hr

/-- Every `IsDoublingWeightWith μ cw w` witnesses `IsDoublingMetricWeight μ w`. -/
theorem isDoublingMetricWeight (hw : IsDoublingWeightWith μ cw w) :
    IsDoublingMetricWeight μ w := ⟨cw, hw⟩

/-- Monotonicity of `IsDoublingWeightWith` in the doubling constant (`cw₁ ≤ cw₂`). -/
theorem mono (hw : IsDoublingWeightWith μ cw₁ w) (hc : cw₁ ≤ cw₂) :
    IsDoublingWeightWith μ cw₂ w :=
  ⟨hw.isMetricWeight, hw.one_le.trans hc, fun x {_} hr ↦
    (hw.metricWeightMeasure_ball_two_mul_le x hr).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)⟩

/-- Every doubling weight with constant `cw` induces a globally closed-ball doubling measure
`metricWeightMeasure μ w` with `ℝ≥0` constant `Real.toNNReal cw ^ 2`. -/
theorem isDoublingMeasureWith_metricWeightMeasure (hw : IsDoublingWeightWith μ cw w) :
    IsDoublingMeasureWith (Real.toNNReal cw ^ 2) (metricWeightMeasure μ w) :=
  isDoublingMeasureWith_of_ball_two_mul_le fun x {_} hr ↦
    hw.metricWeightMeasure_ball_two_mul_le x hr

/-- Under a Borel-regular metric measure `μ` (with open sets measurable), every doubling weight
with constant `cw` makes `metricWeightMeasure μ w` globally closed-ball doubling with real constant
`cw ^ 2` (`IsDoublingMetricMeasureWith (cw ^ 2) (metricWeightMeasure μ w)`). -/
theorem isDoublingMetricMeasureWith_metricWeightMeasure [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hw : IsDoublingWeightWith μ cw w) :
    IsDoublingMetricMeasureWith (cw ^ 2) (metricWeightMeasure μ w) := by
  refine isDoublingMetricMeasureWith_iff.mpr ⟨one_le_pow₀ hw.one_le, fun x {r} hr ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (hw.isMetricWeight.metricWeightMeasure_ball_pos x (by positivity)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  · calc metricWeightMeasure μ w (Metric.closedBall x (2 * r))
      _ ≤ metricWeightMeasure μ w (Metric.ball x (2 * (2 * r))) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x (2 * r)) :=
          hw.metricWeightMeasure_ball_two_mul_le x (by positivity)
      _ ≤ ENNReal.ofReal cw * (ENNReal.ofReal cw * metricWeightMeasure μ w (Metric.ball x r)) :=
          mul_le_mul_right (hw.metricWeightMeasure_ball_two_mul_le x hr) _
      _ ≤ (ENNReal.ofReal cw * ENNReal.ofReal cw) *
            metricWeightMeasure μ w (Metric.closedBall x r) := by
          rw [← mul_assoc]
          exact mul_le_mul_right (measure_mono Metric.ball_subset_closedBall) _
      _ = ENNReal.ofReal (cw ^ 2) * metricWeightMeasure μ w (Metric.closedBall x r) := by
          rw [← ENNReal.ofReal_mul hw.pos.le, sq]
  · exact lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_ball (by linarith : r < 2 * r)))
      (hw.isMetricWeight.metricWeightMeasure_ball_lt_top x (by positivity))

/-- Under a Borel-regular metric measure `μ` (with open sets measurable), every doubling weight
makes `metricWeightMeasure μ w` a globally doubling metric measure (`IsDoublingMetricMeasure`). -/
theorem isDoublingMetricMeasure_metricWeightMeasure [OpensMeasurableSpace X]
    [IsBorelRegularMetricMeasure μ] (hw : IsDoublingWeightWith μ cw w) :
    IsDoublingMetricMeasure (metricWeightMeasure μ w) :=
  hw.isDoublingMetricMeasureWith_metricWeightMeasure.isDoublingMetricMeasure

end IsDoublingWeightWith

/-- Real Bochner-integral characterization of `IsDoublingWeightWith` on an opens-measurable
pseudometric space: `w` is doubling with constant `cw` if and only if `w` is a metric weight,
`1 ≤ cw`, and `∫ y in Metric.ball x (2 * r), w y ∂μ ≤ cw * ∫ y in Metric.ball x r, w y ∂μ` for
all `x : X` and `0 < r`. -/
theorem isDoublingWeightWith_iff_integral [OpensMeasurableSpace X] {μ : Measure X} {cw : ℝ}
    {w : X → ℝ} :
    IsDoublingWeightWith μ cw w ↔
      IsMetricWeight μ w ∧ 1 ≤ cw ∧ ∀ (x : X) {r : ℝ}, 0 < r →
        ∫ y in Metric.ball x (2 * r), w y ∂μ ≤ cw * ∫ y in Metric.ball x r, w y ∂μ := by
  rw [isDoublingWeightWith_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun hcw ↦
    forall_congr' fun x ↦ forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
  have hc0 : 0 ≤ cw := zero_le_one.trans hcw
  have h1 : 0 ≤ ∫ y in Metric.ball x r, w y ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae hw.ae_nonneg)
  rw [hw.metricWeightMeasure_ball_eq_ofReal_integral x (by positivity),
    hw.metricWeightMeasure_ball_eq_ofReal_integral x hr, ← ENNReal.ofReal_mul hc0,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 h1)]

/-- If `μ` is open-ball doubling with constant `cμ` and Borel regular (with open sets measurable),
then the unit weight `fun _ ↦ 1` satisfies `IsDoublingWeightWith μ cμ (fun _ ↦ 1)`. -/
theorem IsOpenBallDoubling.isDoublingWeightWith_one [OpensMeasurableSpace X] {cμ : ℝ}
    {μ : Measure X} [IsBorelRegularMetricMeasure μ] (hdoub : IsOpenBallDoubling cμ μ) :
    IsDoublingWeightWith μ cμ (fun _ ↦ 1) :=
  ⟨isMetricWeight_one, hdoub.one_le, fun x {_} hr ↦ by
    simpa using hdoub.measure_ball_two_mul_le x hr⟩

end DoublingWeights

end MetricWeights

/-! ### 2. Muckenhoupt $A_p$ Weights, Characteristic, and Exponent Monotonicity -/

section MuckenhouptAp

private lemma ofReal_rpow_dual_ae_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ}
    {w : X → ℝ} (hw : ∀ᵐ x ∂μ, 0 < w x) :
    (fun y ↦ ENNReal.ofReal ((w y) ^ (1 / (1 - p)))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) := by
  filter_upwards [hw] with y hy
  rw [ENNReal.ofReal_rpow_of_pos hy]
  congr 1
  rw [one_div, one_div, ← inv_neg, neg_sub]

private lemma setAverage_nonneg_of_ae_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {g : X → ℝ} (hg : 0 ≤ᵐ[μ.restrict s] g) :
    0 ≤ ⨍ y in s, g y ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg_of_ae hg)

section General

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Muckenhoupt $A_p$ characteristic `[w]_{A_p}` (valued in `ℝ≥0∞`) of a real function
`w : X → ℝ` with respect to `μ`, defined via `MeasureTheory.muckenhouptConst` of
`x ↦ ENNReal.ofReal (w x)`. -/
noncomputable def apCharacteristic (μ : Measure X) (p : ℝ) (w : X → ℝ) : ℝ≥0∞ :=
  muckenhouptConst μ p (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `MeasureTheory.apCharacteristic`. -/
theorem apCharacteristic_def (μ : Measure X) (p : ℝ) (w : X → ℝ) :
    apCharacteristic μ p w = muckenhouptConst μ p (fun x ↦ ENNReal.ofReal (w x)) := rfl

/-- Almost-everywhere congruence of `apCharacteristic`. -/
theorem apCharacteristic_congr_ae {μ : Measure X} {p : ℝ} {w₁ w₂ : X → ℝ} (h : w₁ =ᵐ[μ] w₂) :
    apCharacteristic μ p w₁ = apCharacteristic μ p w₂ := by
  rw [apCharacteristic_def, apCharacteristic_def]
  exact muckenhouptConst_congr_ae (h.mono fun _ hx ↦ by dsimp; rw [hx])

/-- Universal open-ball product characterization of `apCharacteristic μ p w ≤ K`. -/
theorem apCharacteristic_le_iff {μ : Measure X} {p : ℝ} {w : X → ℝ} {K : ℝ≥0∞} :
    apCharacteristic μ p w ≤ K ↔ ∀ (x : X) {r : ℝ}, 0 < r →
      (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ∂μ) *
        (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤ K := by
  rw [apCharacteristic_def, muckenhouptConst_le_iff]

/-- Every open ball `Metric.ball x r` (`0 < r`) has $A_p$ lower-average product bounded by
`apCharacteristic μ p w`. -/
theorem mul_rpow_setLAverage_le_apCharacteristic (μ : Measure X) (p : ℝ) (w : X → ℝ) (x : X)
    {r : ℝ} (hr : 0 < r) :
    (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ∂μ) *
      (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) ≤
      apCharacteristic μ p w := by
  rw [apCharacteristic_def]
  exact mul_rpow_setLAverage_le_muckenhouptConst μ p _ x hr

/-- A real function `w : X → ℝ` belongs to the Muckenhoupt class $A_p(\mu)$ if `w` is a metric
weight (`IsMetricWeight μ w`) and `apCharacteristic μ p w < ∞`. -/
def IsMuckenhouptApWeight (μ : Measure X) (p : ℝ) (w : X → ℝ) : Prop :=
  IsMetricWeight μ w ∧ apCharacteristic μ p w < ∞

/-- Definitional unfolding of `MeasureTheory.IsMuckenhouptApWeight`. -/
theorem isMuckenhouptApWeight_def (μ : Measure X) (p : ℝ) (w : X → ℝ) :
    IsMuckenhouptApWeight μ p w = (IsMetricWeight μ w ∧ apCharacteristic μ p w < ∞) := rfl

/-- Logical characterization of `MeasureTheory.IsMuckenhouptApWeight`. -/
@[simp, grind =]
theorem isMuckenhouptApWeight_iff {μ : Measure X} {p : ℝ} {w : X → ℝ} :
    IsMuckenhouptApWeight μ p w ↔ IsMetricWeight μ w ∧ apCharacteristic μ p w < ∞ := Iff.rfl

namespace IsMuckenhouptApWeight

variable {μ : Measure X} {p : ℝ} {w : X → ℝ}

/-- Every Muckenhoupt $A_p$ weight is a metric weight. -/
theorem isMetricWeight (hw : IsMuckenhouptApWeight μ p w) : IsMetricWeight μ w := hw.1

/-- Every Muckenhoupt $A_p$ weight has finite $A_p$ characteristic (`< ∞`). -/
theorem apCharacteristic_lt_top (hw : IsMuckenhouptApWeight μ p w) :
    apCharacteristic μ p w < ∞ := hw.2

/-- Every Muckenhoupt $A_p$ weight has non-infinite $A_p$ characteristic (`≠ ∞`). -/
theorem apCharacteristic_ne_top (hw : IsMuckenhouptApWeight μ p w) :
    apCharacteristic μ p w ≠ ∞ := hw.2.ne

/-- Bridge to `MeasureTheory.IsMuckenhouptWeight`: if `IsMuckenhouptApWeight μ p w`, then
`fun x ↦ ENNReal.ofReal (w x)` satisfies `IsMuckenhouptWeight μ p`. -/
theorem isMuckenhouptWeight (hw : IsMuckenhouptApWeight μ p w) :
    IsMuckenhouptWeight μ p (fun x ↦ ENNReal.ofReal (w x)) := by
  rw [isMuckenhouptWeight_iff, ← apCharacteristic_def]
  exact ⟨hw.isMetricWeight.measurable.ennreal_ofReal.aemeasurable,
    hw.isMetricWeight.ae_pos.mono fun _ hx ↦ ⟨ENNReal.ofReal_pos.mpr hx, ENNReal.ofReal_lt_top⟩,
    hw.apCharacteristic_lt_top⟩

end IsMuckenhouptApWeight

/-- Antitonicity of `apCharacteristic` in the exponent (`1 < p ≤ q`). -/
theorem apCharacteristic_anti_exponent (μ : Measure X) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (w : X → ℝ) :
    apCharacteristic μ q w ≤ apCharacteristic μ p w := by
  rw [apCharacteristic_def, apCharacteristic_def]
  exact muckenhouptConst_anti_exponent μ hp hpq _

/-- Nestedness of Muckenhoupt classes ($A_p \subseteq A_q$): if `1 < p ≤ q` and
`IsMuckenhouptApWeight μ p w`, then `IsMuckenhouptApWeight μ q w`. -/
theorem IsMuckenhouptApWeight.mono_exponent {μ : Measure X} {p q : ℝ} {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) (hp : 1 < p) (hpq : p ≤ q) :
    IsMuckenhouptApWeight μ q w :=
  ⟨hw.isMetricWeight,
    (apCharacteristic_anti_exponent μ hp hpq w).trans_lt hw.apCharacteristic_lt_top⟩

private lemma mul_rpow_setLAverage_ball_eq_ofReal {μ : Measure X} {p : ℝ} (hp : 1 < p)
    {w : X → ℝ} (hw : IsMetricWeight μ w) {x : X} {r : ℝ} (hr : 0 < r)
    (hσ_int : IntegrableOn (fun y ↦ (w y) ^ (1 / (1 - p))) (Metric.ball x r) μ) :
    (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ∂μ) *
      (⨍⁻ y in Metric.ball x r, ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) =
      ENNReal.ofReal ((⨍ y in Metric.ball x r, w y ∂μ) *
        (⨍ y in Metric.ball x r, (w y) ^ (1 / (1 - p)) ∂μ) ^ (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hσ_nn : 0 ≤ᵐ[μ.restrict (Metric.ball x r)] fun y ↦ (w y) ^ (1 / (1 - p)) :=
    (ae_restrict_of_ae hw.ae_pos).mono fun _ hy ↦ (Real.rpow_pos_of_pos hy _).le
  rw [← laverage_congr (ae_restrict_of_ae (ofReal_rpow_dual_ae_eq hw.ae_pos)),
    setLAverage_eq, setLAverage_eq,
    ← ofReal_setAverage (hw.integrableOn_ball x hr) (ae_restrict_of_ae hw.ae_nonneg),
    ← ofReal_setAverage hσ_int hσ_nn,
    ENNReal.ofReal_rpow_of_nonneg (setAverage_nonneg_of_ae_restrict hσ_nn) hp1.le,
    ← ENNReal.ofReal_mul (setAverage_nonneg_of_ae_restrict (ae_restrict_of_ae hw.ae_nonneg))]

end General

section BorelRegular

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

/-- Converse bridge from `MeasureTheory.IsMuckenhouptWeight` to `IsMuckenhouptApWeight`: under a
Borel-regular metric measure `μ` (with open sets measurable), any measurable `μ`-almost everywhere
positive real function `w` (`1 < p`) whose `ENNReal.ofReal` lift satisfies `IsMuckenhouptWeight` is
automatically Bochner integrable on open balls and hence satisfies `IsMuckenhouptApWeight μ p w`. -/
theorem isMuckenhouptApWeight_of_isMuckenhouptWeight {p : ℝ} {w : X → ℝ} (hw_meas : Measurable w)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hp : 1 < p)
    (hw_muck : IsMuckenhouptWeight μ p (fun x ↦ ENNReal.ofReal (w x))) :
    IsMuckenhouptApWeight μ p w := by
  refine ⟨⟨hw_meas, fun x {r} hr ↦ ?_, hw_pos⟩, ?_⟩
  · refine ⟨hw_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (fun y ↦ ‖w y‖ₑ) =ᵐ[μ.restrict (Metric.ball x r)]
        fun y ↦ ENNReal.ofReal (w y) :=
      (ae_restrict_of_ae hw_pos).mono fun y hy ↦ Real.eNorm_eq_ofReal hy.le
    rw [lintegral_congr_ae hen, ← withDensity_apply _ Metric.isOpen_ball.measurableSet]
    exact hw_muck.withDensity_ball_lt_top hp hr
      (IsBorelRegularMetricMeasure.measure_ball_lt_top μ x hr)
  · rw [apCharacteristic_def]
    exact (isMuckenhouptWeight_iff.mp hw_muck).2.2

/-- Unit lower bound `1 ≤ apCharacteristic μ p w` (`1 < p`) for any metric weight `w` on a nonempty
opens-measurable pseudometric space carrying a Borel-regular metric measure `μ`. -/
theorem one_le_apCharacteristic [Nonempty X] {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMetricWeight μ w) :
    1 ≤ apCharacteristic μ p w := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [apCharacteristic_def]
  exact one_le_muckenhouptConst hp hw.measurable.ennreal_ofReal.aemeasurable zero_lt_one
    (IsBorelRegularMetricMeasure.measure_ball_pos μ x₀ zero_lt_one)
    (IsBorelRegularMetricMeasure.measure_ball_lt_top μ x₀ zero_lt_one)
    (ae_restrict_of_ae (hw.ae_pos.mono fun _ hx ↦
      ⟨ENNReal.ofReal_pos.mpr hx, ENNReal.ofReal_lt_top⟩))

/-- Real-valued unit lower bound `1 ≤ (apCharacteristic μ p w).toReal` (`1 < p`) for any
`w ∈ A_p(μ)` on a nonempty opens-measurable space with a Borel-regular metric measure `μ`. -/
theorem one_le_apCharacteristic_toReal [Nonempty X] {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) :
    1 ≤ (apCharacteristic μ p w).toReal := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hw.apCharacteristic_ne_top
    (one_le_apCharacteristic hp hw.isMetricWeight)

/-- Every strictly positive constant `0 < c` defines a Muckenhoupt $A_p$ weight (`1 < p`) on any
opens-measurable pseudometric space with a Borel-regular metric measure `μ`. -/
theorem isMuckenhouptApWeight_const {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) :
    IsMuckenhouptApWeight μ p (fun _ ↦ c) := by
  refine ⟨isMetricWeight_const hc, ?_⟩
  rw [apCharacteristic_def]
  exact (isMuckenhouptWeight_iff.mp
    (isMuckenhouptWeight_const μ hp (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_lt_top)).2.2

/-- The constant function `1` belongs to $A_p(\mu)$ (`1 < p`) on any opens-measurable pseudometric
space with a Borel-regular metric measure `μ`. -/
theorem isMuckenhouptApWeight_one {p : ℝ} (hp : 1 < p) :
    IsMuckenhouptApWeight μ p (fun _ ↦ 1) :=
  isMuckenhouptApWeight_const hp zero_lt_one

/-- Every strictly positive constant `0 < c` has exact $A_p$ characteristic `1` (`1 < p`) on any
nonempty opens-measurable pseudometric space with a Borel-regular metric measure `μ`. -/
theorem apCharacteristic_const [Nonempty X] {p : ℝ} (hp : 1 < p) {c : ℝ} (hc : 0 < c) :
    apCharacteristic μ p (fun _ ↦ c) = 1 := by
  refine le_antisymm ?_ (one_le_apCharacteristic hp (isMetricWeight_const hc))
  rw [apCharacteristic_def, ← ENNReal.coe_one]
  exact muckenhouptConst_le_of_isMuckenhouptOneWith
    (isMuckenhouptOneWith_one_const μ (ENNReal.ofReal c))
    (.of_forall fun _ ↦ ⟨ENNReal.ofReal_pos.mpr hc, ENNReal.ofReal_lt_top⟩) hp

/-- For `w ∈ A_p(μ)` (`1 < p`) on an opens-measurable space with a Borel-regular metric measure `μ`,
the dual power `y ↦ (w y) ^ (1 / (1 - p))` is Bochner integrable on every open ball of positive
radius. -/
theorem IsMuckenhouptApWeight.integrableOn_dual_ball {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) (x : X) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y ↦ (w y) ^ (1 / (1 - p))) (Metric.ball x r) μ := by
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hwm := hw.isMuckenhouptWeight
  have hdual : IsMuckenhouptWeight μ (p / (p - 1))
      (fun y ↦ ENNReal.ofReal (w y) ^ (-(1 / (p - 1)))) :=
    (isMuckenhouptWeight_dual_iff hpq (isMuckenhouptWeight_iff.mp hwm).1
      (isMuckenhouptWeight_iff.mp hwm).2.1).mpr hwm
  refine ⟨(hw.isMetricWeight.measurable.pow_const _).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hen : (fun y ↦ ‖(w y) ^ (1 / (1 - p))‖ₑ) =ᵐ[μ.restrict (Metric.ball x r)]
      fun y ↦ ENNReal.ofReal (w y) ^ (-(1 / (p - 1))) := by
    filter_upwards [ae_restrict_of_ae hw.isMetricWeight.ae_pos,
      ae_restrict_of_ae (ofReal_rpow_dual_ae_eq (p := p) hw.isMetricWeight.ae_pos)] with y hy hpow
    rw [Real.eNorm_eq_ofReal (Real.rpow_pos_of_pos hy _).le, hpow]
  rw [lintegral_congr_ae hen, ← withDensity_apply _ Metric.isOpen_ball.measurableSet]
  exact hdual.withDensity_ball_lt_top hpq.symm.lt hr
    (IsBorelRegularMetricMeasure.measure_ball_lt_top μ x hr)

/-- Real Bochner-average $A_p$ bound on open balls (`1 < p`): for `w ∈ A_p(μ)`,
`(⨍ y in B, w y ∂μ) * (⨍ y in B, (w y) ^ (1 / (1 - p)) ∂μ) ^ (p - 1) ≤
(apCharacteristic μ p w).toReal` on every open ball `B = Metric.ball x r` (`0 < r`). -/
theorem IsMuckenhouptApWeight.mul_rpow_average_ball_le {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) (x : X) {r : ℝ} (hr : 0 < r) :
    (⨍ y in Metric.ball x r, w y ∂μ) *
      (⨍ y in Metric.ball x r, (w y) ^ (1 / (1 - p)) ∂μ) ^ (p - 1) ≤
      (apCharacteristic μ p w).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hw.apCharacteristic_ne_top).mp <|
    (mul_rpow_setLAverage_ball_eq_ofReal hp hw.isMetricWeight hr
      (hw.integrableOn_dual_ball hp x hr)).symm.trans_le
      (mul_rpow_setLAverage_le_apCharacteristic μ p w x hr)

/-- Real Bochner-average characterization of `IsMuckenhouptApWeight` (`1 < p`) on an
opens-measurable space with a Borel-regular metric measure `μ`: `w ∈ A_p(μ)` if and only if `w` is
a metric weight and there exists a uniform constant `C : ℝ` such that `w ^ (1 / (1 - p))` is
integrable on every open ball `B = Metric.ball x r` (`0 < r`) and
`(⨍_B w dμ) * (⨍_B w ^ (1 / (1 - p)) dμ) ^ (p - 1) ≤ C`. -/
theorem isMuckenhouptApWeight_iff_exists_real_bound {p : ℝ} (hp : 1 < p) {w : X → ℝ} :
    IsMuckenhouptApWeight μ p w ↔
      IsMetricWeight μ w ∧ ∃ C : ℝ, ∀ (x : X) {r : ℝ}, 0 < r →
        IntegrableOn (fun y ↦ (w y) ^ (1 / (1 - p))) (Metric.ball x r) μ ∧
        (⨍ y in Metric.ball x r, w y ∂μ) *
          (⨍ y in Metric.ball x r, (w y) ^ (1 / (1 - p)) ∂μ) ^ (p - 1) ≤ C := by
  refine ⟨fun hw ↦ ⟨hw.isMetricWeight, (apCharacteristic μ p w).toReal,
    fun x {_} hr ↦ ⟨hw.integrableOn_dual_ball hp x hr, hw.mul_rpow_average_ball_le hp x hr⟩⟩,
    fun ⟨hw, C, hC⟩ ↦ ⟨hw, ?_⟩⟩
  refine ((apCharacteristic_le_iff (K := ENNReal.ofReal C)).mpr fun x {_} hr ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  obtain ⟨hσ_int, hbound⟩ := hC x hr
  rw [mul_rpow_setLAverage_ball_eq_ofReal hp hw hr hσ_int]
  exact ENNReal.ofReal_le_ofReal hbound

end BorelRegular

end MuckenhouptAp

/-! ### 3. Conjugate-Exponent Duality of Muckenhoupt Weights -/

section Duality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Exact conjugate-exponent identity for `apCharacteristic` (`1 < p`, `p' = p / (p - 1)`):
for any `μ`-almost everywhere positive `w : X → ℝ`,
`apCharacteristic μ (p / (p - 1)) (fun x ↦ (w x) ^ (1 - p / (p - 1))) =
apCharacteristic μ p w ^ (1 / (p - 1))`. -/
theorem apCharacteristic_dual_eq {μ : Measure X} {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : ∀ᵐ x ∂μ, 0 < w x) :
    apCharacteristic μ (p / (p - 1)) (fun x ↦ (w x) ^ (1 - p / (p - 1))) =
      apCharacteristic μ p w ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hae : (fun x ↦ ENNReal.ofReal ((w x) ^ (1 - p / (p - 1)))) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (w x) ^ (-(1 / (p - 1))) := by
    filter_upwards [hw] with x hx
    rw [ENNReal.ofReal_rpow_of_pos hx]; congr 1
    rw [one_sub_div hp1.ne', sub_sub_cancel_left, neg_div]
  have hsub : p / (p - 1) - 1 = 1 / (p - 1) := by rw [div_sub_one hp1.ne']; ring
  rw [apCharacteristic_def, apCharacteristic_def, muckenhouptConst_congr_ae hae,
    muckenhouptConst_dual_eq hpq
      (hw.mono fun _ hx ↦ ⟨ENNReal.ofReal_pos.mpr hx, ENNReal.ofReal_lt_top⟩), hsub]

/-- **Conjugate-exponent duality for Muckenhoupt $A_p$ weights**: under a Borel-regular metric
measure `μ` (with open sets measurable), for `1 < p`, `p' = p / (p - 1)`, and any metric weight `w`,
`w ∈ A_p(μ)` if and only if `fun x ↦ (w x) ^ (1 - p / (p - 1))` belongs to $A_{p'}(\mu)$. -/
theorem isMuckenhouptApWeight_dual_iff [OpensMeasurableSpace X] {μ : Measure X}
    [IsBorelRegularMetricMeasure μ] {p : ℝ} (hp : 1 < p) {w : X → ℝ} (hw : IsMetricWeight μ w) :
    IsMuckenhouptApWeight μ p w ↔
      IsMuckenhouptApWeight μ (p / (p - 1)) (fun x ↦ (w x) ^ (1 - p / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let q : ℝ := p / (p - 1)
  let σ : X → ℝ := fun x ↦ (w x) ^ (1 - q)
  refine ⟨fun hAp ↦ ?_, fun hAq ↦ ⟨hw, ?_⟩⟩
  · have hwm := hAp.isMuckenhouptWeight
    have hdual : IsMuckenhouptWeight μ q (fun x ↦ ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) :=
      (isMuckenhouptWeight_dual_iff hpq (isMuckenhouptWeight_iff.mp hwm).1
        (isMuckenhouptWeight_iff.mp hwm).2.1).mpr hwm
    have hae : (fun x ↦ ENNReal.ofReal (w x) ^ (-(1 / (p - 1)))) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (σ x) := by
      filter_upwards [hw.ae_pos] with x hx
      dsimp [σ, q]; rw [ENNReal.ofReal_rpow_of_pos hx]; congr 1
      rw [one_sub_div hp1.ne', sub_sub_cancel_left, neg_div]
    exact isMuckenhouptApWeight_of_isMuckenhouptWeight (hw.measurable.pow_const _)
      (hw.ae_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _) hpq.symm.lt (hdual.congr_ae hae)
  · have hlt : apCharacteristic μ p w ^ (1 / (p - 1)) < ∞ :=
      apCharacteristic_dual_eq hp hw.ae_pos ▸ hAq.apCharacteristic_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp1)] at hlt
    exact lt_irrefl ∞ hlt

end Duality

/-! ### 4. Weighted Hölder Inequality on Balls and Doubling Property of $A_p$ Weights -/

section WeightedHolderAndDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsBorelRegularMetricMeasure μ]

private lemma mul_rpow_sub_one_eq_rpow {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

/-- **Weighted Hölder inequality for open-ball integral averages** (`ℝ≥0∞` form): for `1 < p`,
`w ∈ A_p(μ)`, an open ball `B = Metric.ball x r` (`0 < r`), and any `f ∈ L¹(B, μ)` that is
nonnegative on `B`, `ENNReal.ofReal (⨍_B f dμ)` is bounded above by
`[w]_{A_p}^{1 / p} * (w(B)⁻¹ * ∫⁻_B f^p d(w dμ))^{1 / p}` unconditionally (even if the weighted
$L^p$ integral is infinite). -/
theorem setLAverage_le_apCharacteristic_mul_weighted {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {x : X} {r : ℝ} (hr : 0 < r) {f : X → ℝ}
    (hf_int : IntegrableOn f (Metric.ball x r) μ) (hf_nn : ∀ y ∈ Metric.ball x r, 0 ≤ f y) :
    ENNReal.ofReal (⨍ y in Metric.ball x r, f y ∂μ) ≤
      apCharacteristic μ p w ^ (1 / p) *
        ((metricWeightMeasure μ w (Metric.ball x r))⁻¹ *
          ∫⁻ y in Metric.ball x r, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) ^
          (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let B := Metric.ball x r
  let u : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y)
  have hB0 : 0 < μ B := IsBorelRegularMetricMeasure.measure_ball_pos μ x hr
  have hBtop : μ B < ∞ := IsBorelRegularMetricMeasure.measure_ball_lt_top μ x hr
  have hwB0 : 0 < metricWeightMeasure μ w B := hw.isMetricWeight.metricWeightMeasure_ball_pos x hr
  have hwBtop : metricWeightMeasure μ w B < ∞ :=
    hw.isMetricWeight.metricWeightMeasure_ball_lt_top x hr
  have hf_ae_nn : 0 ≤ᵐ[μ.restrict B] f :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hf_nn
  let g₁ : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f y) * u y ^ (1 / p)
  let g₂ : X → ℝ≥0∞ := fun y ↦ u y ^ (-(1 / p))
  have hg₁_meas : AEMeasurable g₁ (μ.restrict B) :=
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mul
      (hw.isMetricWeight.measurable.ennreal_ofReal.pow_const _).aemeasurable.restrict
  have hg₂_meas : AEMeasurable g₂ (μ.restrict B) :=
    (hw.isMetricWeight.measurable.ennreal_ofReal.pow_const _).aemeasurable.restrict
  have hprod_ae : (fun y ↦ ENNReal.ofReal (f y)) =ᵐ[μ.restrict B] g₁ * g₂ := by
    filter_upwards [ae_restrict_of_ae hw.isMetricWeight.ae_pos] with y hy
    dsimp [g₁, g₂, u]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top,
      add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict B) hpq hg₁_meas hg₂_meas
  have hg₁_int : ∫⁻ y in B, g₁ y ^ p ∂μ =
      ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w := by
    rw [setLIntegral_metricWeightMeasure hw.isMetricWeight.measurable _
      Metric.isOpen_ball.measurableSet]
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp [g₁, u]; rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, mul_comm]
  have hg₂_pow : ∀ y, g₂ y ^ (p / (p - 1)) = u y ^ (-(1 / (p - 1))) := fun y ↦ by
    dsimp [g₂]; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp_pos.ne', hp1.ne']
  have hint_p : (∫⁻ y in B, ENNReal.ofReal (f y) ∂μ) ^ p ≤
      (∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) *
        (∫⁻ y in B, u y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
    calc (∫⁻ y in B, ENNReal.ofReal (f y) ∂μ) ^ p
      _ = (∫⁻ y in B, (g₁ * g₂) y ∂μ) ^ p := by rw [lintegral_congr_ae hprod_ae]
      _ ≤ ((∫⁻ y in B, g₁ y ^ p ∂μ) ^ (1 / p) *
            (∫⁻ y in B, g₂ y ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))) ^ p :=
        ENNReal.rpow_le_rpow hhold hp_pos.le
      _ = (∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) *
            (∫⁻ y in B, u y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1) := by
        simp_rw [hg₂_pow, one_div_div, hg₁_int]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', div_mul_cancel₀ _ hp_pos.ne', ENNReal.rpow_one]
  have havg_p : ENNReal.ofReal (⨍ y in B, f y ∂μ) ^ p ≤ apCharacteristic μ p w *
      ((metricWeightMeasure μ w B)⁻¹ *
        ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) := by
    have hwB_eq : metricWeightMeasure μ w B = μ B * ⨍⁻ y in B, u y ∂μ := by
      rw [metricWeightMeasure_apply μ w Metric.isOpen_ball.measurableSet,
        measure_mul_setLAverage _ hBtop.ne]
    have hBp_ne0 : μ B ^ p ≠ 0 := (ENNReal.rpow_pos hB0 hBtop.ne).ne'
    have hBp_top : μ B ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp_pos.le hBtop.ne
    rw [ofReal_setAverage hf_int hf_ae_nn, ENNReal.div_rpow_of_nonneg _ _ hp_pos.le,
      ENNReal.div_eq_inv_mul]
    calc (μ B ^ p)⁻¹ * (∫⁻ y in B, ENNReal.ofReal (f y) ∂μ) ^ p
      _ ≤ (μ B ^ p)⁻¹ * ((∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) *
            (∫⁻ y in B, u y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) := mul_le_mul_right hint_p _
      _ = ((μ B ^ p)⁻¹ * ((metricWeightMeasure μ w B * (metricWeightMeasure μ w B)⁻¹) *
            ((∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) *
              (∫⁻ y in B, u y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)))) := by
        rw [ENNReal.mul_inv_cancel hwB0.ne' hwBtop.ne, one_mul]
      _ = ((μ B ^ p)⁻¹ * μ B ^ p) *
            (((⨍⁻ y in B, u y ∂μ) * (⨍⁻ y in B, u y ^ (-(1 / (p - 1))) ∂μ) ^ (p - 1)) *
              ((metricWeightMeasure μ w B)⁻¹ *
                ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w)) := by
        nth_rw 1 [hwB_eq]
        rw [← measure_mul_setLAverage (fun y ↦ u y ^ (-(1 / (p - 1)))) hBtop.ne,
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
          ← mul_rpow_sub_one_eq_rpow hB0.ne' hBtop.ne p]; ring
      _ ≤ apCharacteristic μ p w * ((metricWeightMeasure μ w B)⁻¹ *
            ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) := by
        rw [ENNReal.inv_mul_cancel hBp_ne0 hBp_top, one_mul]
        exact mul_le_mul_left (mul_rpow_setLAverage_le_apCharacteristic μ p w x hr) _
  calc ENNReal.ofReal (⨍ y in B, f y ∂μ)
    _ = (ENNReal.ofReal (⨍ y in B, f y ∂μ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (apCharacteristic μ p w * ((metricWeightMeasure μ w B)⁻¹ *
          ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow havg_p (by positivity)
    _ = apCharacteristic μ p w ^ (1 / p) * ((metricWeightMeasure μ w B)⁻¹ *
          ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- **Weighted Hölder inequality for open-ball integral averages** (real Bochner companion): for
`1 < p`, `w ∈ A_p(μ)`, an open ball `B = Metric.ball x r` (`0 < r`), and any nonnegative
`f ∈ L¹(B, μ)` such that `y ↦ f y ^ p * w y` is Bochner integrable on `B`,
`⨍_B f dμ ≤ [w]_{A_p}^{1 / p} * ((∫_B f^p w dμ) / ∫_B w dμ)^{1 / p}`. -/
theorem average_le_apCharacteristic_toReal_mul_weighted {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) {x : X} {r : ℝ} (hr : 0 < r) {f : X → ℝ}
    (hf_int : IntegrableOn f (Metric.ball x r) μ) (hf_nn : ∀ y ∈ Metric.ball x r, 0 ≤ f y)
    (hfpw : IntegrableOn (fun y ↦ f y ^ p * w y) (Metric.ball x r) μ) :
    ⨍ y in Metric.ball x r, f y ∂μ ≤
      (apCharacteristic μ p w).toReal ^ (1 / p) *
        ((∫ y in Metric.ball x r, f y ^ p * w y ∂μ) /
          ∫ y in Metric.ball x r, w y ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let B := Metric.ball x r
  have hw_pos : 0 < ∫ y in B, w y ∂μ := hw.isMetricWeight.setIntegral_ball_pos x hr
  have hfpw_ae_nn : 0 ≤ᵐ[μ.restrict B] fun y ↦ f y ^ p * w y := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae hw.isMetricWeight.ae_nonneg] with y hyB hwy
    exact mul_nonneg (Real.rpow_nonneg (hf_nn y hyB) p) hwy
  have hfpw_nn : 0 ≤ ∫ y in B, f y ^ p * w y ∂μ := integral_nonneg_of_ae hfpw_ae_nn
  have hlint_eq : ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w =
      ENNReal.ofReal (∫ y in B, f y ^ p * w y ∂μ) := by
    rw [setLIntegral_metricWeightMeasure hw.isMetricWeight.measurable _
      Metric.isOpen_ball.measurableSet, ofReal_integral_eq_lintegral_ofReal hfpw hfpw_ae_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae hw.isMetricWeight.ae_nonneg] with y hyB _
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn y hyB) p),
      ENNReal.ofReal_rpow_of_nonneg (hf_nn y hyB) hp_pos.le, mul_comm]
  have hquot_eq : (metricWeightMeasure μ w B)⁻¹ *
      ∫⁻ y in B, ENNReal.ofReal (f y) ^ p ∂metricWeightMeasure μ w =
      ENNReal.ofReal ((∫ y in B, f y ^ p * w y ∂μ) / ∫ y in B, w y ∂μ) := by
    rw [hw.isMetricWeight.metricWeightMeasure_ball_eq_ofReal_integral x hr, hlint_eq,
      ENNReal.ofReal_div_of_pos hw_pos, ENNReal.div_eq_inv_mul, mul_comm]
  have hest := setLAverage_le_apCharacteristic_mul_weighted hp hw hr hf_int hf_nn
  rw [hquot_eq, ENNReal.ofReal_rpow_of_nonneg (div_nonneg hfpw_nn hw_pos.le) (by positivity)]
    at hest
  have hrhs_top : apCharacteristic μ p w ^ (1 / p) *
      ENNReal.ofReal (((∫ y in B, f y ^ p * w y ∂μ) / ∫ y in B, w y ∂μ) ^ (1 / p)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hw.apCharacteristic_ne_top)
      ENNReal.ofReal_ne_top
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hrhs_top).mp hest
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (div_nonneg hfpw_nn hw_pos.le) _)] at hreal

/-- **Doubling property of Muckenhoupt $A_p$ weights**: on a nonempty opens-measurable pseudometric
space carrying an open-ball doubling Borel-regular metric measure `μ` with constant `cμ`, every
`w ∈ A_p(μ)` (`1 < p`) is a doubling weight with explicit constant
`cμ ^ p * (apCharacteristic μ p w).toReal`. -/
theorem IsMuckenhouptApWeight.isDoublingWeightWith [Nonempty X] {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) :
    IsDoublingWeightWith μ (cμ ^ p * (apCharacteristic μ p w).toReal) w := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  refine ⟨hw.isMetricWeight, one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hdoub.one_le hp_pos.le) (one_le_apCharacteristic_toReal hp hw),
    fun x {r} hr ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  let B := Metric.ball x r; let B₂ := Metric.ball x (2 * r)
  have hB2_0 : 0 < μ B₂ := IsBorelRegularMetricMeasure.measure_ball_pos μ x h2r
  have hB2_top : μ B₂ < ∞ := IsBorelRegularMetricMeasure.measure_ball_lt_top μ x h2r
  have hc_ne0 : ENNReal.ofReal cμ ≠ 0 := (ENNReal.ofReal_pos.mpr hdoub.pos).ne'
  have hinv_le : (ENNReal.ofReal cμ)⁻¹ ≤ μ B / μ B₂ := by
    rw [ENNReal.div_eq_inv_mul]
    calc (ENNReal.ofReal cμ)⁻¹
      _ = (ENNReal.ofReal cμ)⁻¹ * ((μ B₂)⁻¹ * μ B₂) := by
          rw [ENNReal.inv_mul_cancel hB2_0.ne' hB2_top.ne, mul_one]
      _ ≤ (ENNReal.ofReal cμ)⁻¹ * ((μ B₂)⁻¹ * (ENNReal.ofReal cμ * μ B)) :=
          mul_le_mul_right (mul_le_mul_right (hdoub.measure_ball_two_mul_le x hr) _) _
      _ = (μ B₂)⁻¹ * μ B := by
          rw [show (ENNReal.ofReal cμ)⁻¹ * ((μ B₂)⁻¹ * (ENNReal.ofReal cμ * μ B)) =
            ((ENNReal.ofReal cμ)⁻¹ * ENNReal.ofReal cμ) * ((μ B₂)⁻¹ * μ B) by ring,
            ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hconc := hw.isMuckenhouptWeight.rpow_div_measure_mul_withDensity_ball_le hp h2r hB2_0
    hB2_top.ne Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (by linarith))
  rw [← metricWeightMeasure_def, ← apCharacteristic_def] at hconc
  have hratio : (ENNReal.ofReal cμ ^ p)⁻¹ ≤ (μ B / μ B₂) ^ p :=
    (ENNReal.inv_rpow _ _).symm.trans_le (ENNReal.rpow_le_rpow hinv_le hp_pos.le)
  have hc_pow_ne0 : ENNReal.ofReal cμ ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdoub.pos) ENNReal.ofReal_ne_top).ne'
  have hc_pow_top : ENNReal.ofReal cμ ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
  calc metricWeightMeasure μ w B₂
    _ = ENNReal.ofReal cμ ^ p * ((ENNReal.ofReal cμ ^ p)⁻¹ * metricWeightMeasure μ w B₂) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc_pow_ne0 hc_pow_top, one_mul]
    _ ≤ ENNReal.ofReal cμ ^ p * (apCharacteristic μ p w * metricWeightMeasure μ w B) :=
        mul_le_mul_right ((mul_le_mul_left hratio _).trans hconc) _
    _ = ENNReal.ofReal (cμ ^ p * (apCharacteristic μ p w).toReal) * metricWeightMeasure μ w B := by
        rw [← mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hdoub.pos.le p),
          ENNReal.ofReal_rpow_of_pos hdoub.pos, ENNReal.ofReal_toReal hw.apCharacteristic_ne_top]

/-- Every Muckenhoupt $A_p$ weight (`1 < p`) on a nonempty opens-measurable pseudometric space
carrying an open-ball doubling Borel-regular metric measure is a doubling metric weight. -/
theorem IsMuckenhouptApWeight.isDoublingMetricWeight [Nonempty X] {cμ : ℝ}
    (hdoub : IsOpenBallDoubling cμ μ) {p : ℝ} (hp : 1 < p) {w : X → ℝ}
    (hw : IsMuckenhouptApWeight μ p w) :
    IsDoublingMetricWeight μ w :=
  (hw.isDoublingWeightWith hdoub hp).isDoublingMetricWeight

end WeightedHolderAndDoubling

end Papers.arxiv_2501_17651
