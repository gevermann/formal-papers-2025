module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Measure.AddCircle
public import TauCeti.Probability.Cdf

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Circle Metric and Periodic Cumulative Distribution Function

This module formalizes the circle metric on `AddCircle (2 * π)`, the explicit identification with
the unit circle `Circle` (`Metric.sphere (0 : ℂ) 1`), the chart lift to `[0, 2 * π)`, the
Lebesgue-density circular measure constructor, and the periodic cumulative distribution function
`periodicCdf` from Section 2 and Section 2.1 of Otani and Matsuda,
*Wasserstein projection estimators for circular distributions* (`arXiv:2510.18367v2`).

All definitions and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_18367.liftCircleMeasure`: pushforward of a measure on `AddCircle (2 * π)`
  to `ℝ` via `AddCircle.equivIco (2 * π) 0 : AddCircle (2 * π) ≃ Ico (0 : ℝ) (2 * π)`.
* `Papers.arxiv_2510_18367.periodicCdf`: periodic extension `Q : ℝ → ℝ` of
  `cdf (liftCircleMeasure μ)` satisfying `Q(x + 2 * π) = Q(x) + 1`.
* `Papers.arxiv_2510_18367.addCircleToCircleEquiv` and
  `Papers.arxiv_2510_18367.addCircleToCircleHomeomorph`: explicit bijection and homeomorphism
  between `AddCircle (2 * π)` and `Circle` (`Metric.sphere (0 : ℂ) 1`).
* `Papers.arxiv_2510_18367.circleMeasureOfLebesgueDensity`: circular measure on
  `AddCircle (2 * π)` induced by a Lebesgue density `q : ℝ → ℝ` on `[0, 2 * π)`.

## Main statements

* `Papers.arxiv_2510_18367.dist_addCircle_le_pi`,
  `Papers.arxiv_2510_18367.dist_coe_addCircle_of_mem_Ico`, and
  `Papers.arxiv_2510_18367.dist_coe_addCircle_le_abs_sub_int`: characterization and bounds for the
  quotient metric on `AddCircle (2 * π)`.
* `Papers.arxiv_2510_18367.periodicCdf_add_two_pi`,
  `Papers.arxiv_2510_18367.periodicCdf_sub_two_pi`,
  `Papers.arxiv_2510_18367.monotone_periodicCdf`, and
  `Papers.arxiv_2510_18367.right_continuous_periodicCdf`: periodicity, monotonicity, and
  right-continuity of `periodicCdf`.
* `Papers.arxiv_2510_18367.periodicCdf_eq_integral_density`,
  `Papers.arxiv_2510_18367.periodicCdf_eq_integral_haarDensity`,
  `Papers.arxiv_2510_18367.periodicCdf_haarAddCircle_of_mem_Icc`, and
  `Papers.arxiv_2510_18367.periodicCdf_circleMeasureOfLebesgueDensity_eq_integral`: integral
  representations of `periodicCdf` for chart-lifted, Haar-density, and Lebesgue-density circular
  probability measures.
* `Papers.arxiv_2510_18367.isProbabilityMeasure_circleMeasureOfLebesgueDensity` and
  `Papers.arxiv_2510_18367.liftCircleMeasure_circleMeasureOfLebesgueDensity`: probability measure
  and chart-lift characterization of `circleMeasureOfLebesgueDensity`.

## Source correspondence

* Section 2 (`West_circle_arxiv_v2.tex`, lines 135–138): circle identification and metric on
  `[0, 2 * π)`.
* Section 2.1 (`West_circle_arxiv_v2.tex`, lines 140–147): periodic CDF `Q` and Lebesgue-density
  circular distributions.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosCircleMetric : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Circle metric on `AddCircle (2 * π)` -/

/-- The quotient metric on `AddCircle (2 * π)` is bounded above by `π`. -/
theorem dist_addCircle_le_pi (x y : AddCircle (2 * π)) : dist x y ≤ π := by
  rw [dist_eq_norm]
  calc ‖x - y‖ ≤ |2 * π| / 2 := AddCircle.norm_le_half_period (2 * π) Real.two_pi_pos.ne'
    _ = π := by
      rw [abs_of_pos Real.two_pi_pos]
      ring

/-- For representatives `x, y ∈ [0, 2 * π)`, the circle metric on `AddCircle (2 * π)` equals
`min |x - y| (2 * π - |x - y|)`. -/
theorem dist_coe_addCircle_of_mem_Ico {x y : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * π)
    (hy0 : 0 ≤ y) (hy2 : y < 2 * π) :
    dist (x : AddCircle (2 * π)) (y : AddCircle (2 * π)) =
      min |x - y| (2 * π - |x - y|) := by
  have h2pi : 0 < 2 * π := Real.two_pi_pos
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq' (2 * π) h2pi,
    abs_sub_round_eq_min, mul_min_of_nonneg _ _ h2pi.le]
  set t := (2 * π)⁻¹ * (x - y)
  have ht_gt : -1 < t := by
    rw [neg_lt_iff_pos_add]
    have h1 : 0 < (2 * π)⁻¹ * (x - y + 2 * π) :=
      mul_pos (inv_pos.mpr h2pi) (by linarith)
    calc (0 : ℝ) < (2 * π)⁻¹ * (x - y + 2 * π) := h1
      _ = (2 * π)⁻¹ * (x - y) + (2 * π)⁻¹ * (2 * π) := mul_add _ _ _
      _ = t + 1 := by rw [inv_mul_cancel₀ h2pi.ne']
  have ht_lt : t < 1 := by
    rw [inv_mul_lt_iff₀ h2pi]
    linarith
  have habs_t : (2 * π) * |t| = |x - y| := by
    calc (2 * π) * |t| = |2 * π| * |t| := by rw [abs_of_pos h2pi]
      _ = |(2 * π) * t| := (abs_mul _ _).symm
      _ = |x - y| := by
        have hmul : (2 * π) * t = x - y := mul_inv_cancel_left₀ h2pi.ne' (x - y)
        rw [hmul]
  rcases le_or_gt 0 t with ht0 | ht0
  · have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, ht_lt⟩
    rw [hfr, ← abs_of_nonneg ht0, mul_sub, mul_one, habs_t]
  · have hfl : ⌊t⌋ = -1 := by
      rw [Int.floor_eq_iff, Int.cast_neg, Int.cast_one, neg_add_cancel]
      exact ⟨ht_gt.le, ht0⟩
    have hfr : Int.fract t = t + 1 := by simp [Int.fract, hfl, sub_neg_eq_add]
    have habs_neg : |t| = -t := abs_of_neg ht0
    rw [hfr, min_comm]
    have h1 : (2 * π) * (1 - (t + 1)) = |x - y| := by
      calc (2 * π) * (1 - (t + 1)) = (2 * π) * (-t) := by ring
        _ = (2 * π) * |t| := by rw [habs_neg]
        _ = |x - y| := habs_t
    have h2 : (2 * π) * (t + 1) = 2 * π - |x - y| := by
      calc (2 * π) * (t + 1) = 2 * π - (2 * π) * (-t) := by ring
        _ = 2 * π - (2 * π) * |t| := by rw [habs_neg]
        _ = 2 * π - |x - y| := by rw [habs_t]
    rw [h1, h2]

/-- The quotient metric between `x` and `y` in `AddCircle (2 * π)` is bounded by
`|x - y - 2 * π * n|` for every integer `n`. -/
theorem dist_coe_addCircle_le_abs_sub_int (x y : ℝ) (n : ℤ) :
    dist (x : AddCircle (2 * π)) (y : AddCircle (2 * π)) ≤ |x - y - 2 * π * n| := by
  have hper : ((n • (2 * π) : ℝ) : AddCircle (2 * π)) = 0 :=
    (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨n, rfl⟩
  have hcoe : ((x - y - 2 * π * n : ℝ) : AddCircle (2 * π)) =
      (x : AddCircle (2 * π)) - (y : AddCircle (2 * π)) := by
    have hrew : x - y - 2 * π * n = (x - y) - (n • (2 * π) : ℝ) := by
      rw [zsmul_eq_mul]
      ring
    rw [hrew, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, hper, sub_zero]
  rw [dist_eq_norm, ← hcoe, AddCircle.norm_eq' (2 * π) Real.two_pi_pos]
  set z := x - y - 2 * π * n
  have hround : |(2 * π)⁻¹ * z - round ((2 * π)⁻¹ * z)| ≤ |(2 * π)⁻¹ * z| := by
    simpa using round_le ((2 * π)⁻¹ * z) 0
  calc (2 * π) * |(2 * π)⁻¹ * z - round ((2 * π)⁻¹ * z)|
      ≤ (2 * π) * |(2 * π)⁻¹ * z| := mul_le_mul_of_nonneg_left hround Real.two_pi_pos.le
    _ = |z| := by
      calc (2 * π) * |(2 * π)⁻¹ * z| = |2 * π| * |(2 * π)⁻¹ * z| := by
            rw [abs_of_pos Real.two_pi_pos]
        _ = |(2 * π) * ((2 * π)⁻¹ * z)| := (abs_mul _ _).symm
        _ = |z| := by rw [mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-! ### Chart lift and periodic cumulative distribution function -/

/-- Lift a measure on `AddCircle (2 * π)` to `ℝ` via the half-open chart
`AddCircle.equivIco (2 * π) 0 : AddCircle (2 * π) ≃ Ico (0 : ℝ) (2 * π)`. -/
def liftCircleMeasure (μ : Measure (AddCircle (2 * π))) : Measure ℝ :=
  μ.map (fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ))

/-- Defining pushforward formula for `liftCircleMeasure`. -/
theorem liftCircleMeasure_def (μ : Measure (AddCircle (2 * π))) :
    liftCircleMeasure μ = μ.map (fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) := by
  rw [liftCircleMeasure]

/-- Measurability of the chart embedding `AddCircle (2 * π) → ℝ` into `[0, 2 * π)`. -/
@[fun_prop]
theorem measurable_equivIco_addCircle :
    Measurable (fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) 0).measurable

instance instIsProbabilityMeasureLiftCircleMeasure (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (liftCircleMeasure μ) := by
  rw [liftCircleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    measurable_equivIco_addCircle.aemeasurable).mpr inferInstance

/-- The lifted chart measure is supported a.e. on `[0, 2 * π)`. -/
theorem ae_mem_Ico_liftCircleMeasure (μ : Measure (AddCircle (2 * π))) :
    ∀ᵐ x ∂liftCircleMeasure μ, x ∈ Ico (0 : ℝ) (2 * π) := by
  rw [liftCircleMeasure_def]
  refine (ae_map_iff measurable_equivIco_addCircle.aemeasurable measurableSet_Ico).mpr ?_
  refine Filter.Eventually.of_forall fun θ ↦ ?_
  have h := (AddCircle.equivIco (2 * π) 0 θ).2
  exact ⟨h.1, by linarith [h.2]⟩

/-- Projecting `liftCircleMeasure μ` back to `AddCircle (2 * π)` recovers `μ`. -/
@[simp]
theorem map_coe_liftCircleMeasure (μ : Measure (AddCircle (2 * π))) :
    (liftCircleMeasure μ).map ((↑) : ℝ → AddCircle (2 * π)) = μ := by
  rw [liftCircleMeasure_def, Measure.map_map AddCircle.measurable_mk'
    measurable_equivIco_addCircle]
  have hcomp : (((↑) : ℝ → AddCircle (2 * π)) ∘
      fun θ ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) = id := by
    funext θ
    exact AddCircle.coe_equivIco
  rw [hcomp, Measure.map_id]

/-- The CDF of `liftCircleMeasure μ` vanishes below `0`. -/
theorem cdf_liftCircleMeasure_of_lt_zero (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] {x : ℝ} (hx : x < 0) :
    cdf (liftCircleMeasure μ) x = 0 := by
  refine Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (liftCircleMeasure μ) ?_ hx
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_mem_Ico_liftCircleMeasure μ] with y hy
  exact not_lt.mpr hy.1

/-- The CDF of `liftCircleMeasure μ` equals `1` at and above `2 * π`. -/
theorem cdf_liftCircleMeasure_of_two_pi_le (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] {x : ℝ} (hx : 2 * π ≤ x) :
    cdf (liftCircleMeasure μ) x = 1 := by
  refine Measure.cdf_eq_one_of_ae_le (liftCircleMeasure μ) ?_
  filter_upwards [ae_mem_Ico_liftCircleMeasure μ] with y hy
  exact hy.2.le.trans hx

/-- Periodic cumulative distribution function `Q : ℝ → ℝ` of a circular measure `μ` on
`AddCircle (2 * π)`, extending `cdf (liftCircleMeasure μ)` from `[0, 2 * π)` via
`Q(x + 2 * π) = Q(x) + 1`. -/
def periodicCdf (μ : Measure (AddCircle (2 * π))) (x : ℝ) : ℝ :=
  (⌊x / (2 * π)⌋ : ℝ) + cdf (liftCircleMeasure μ) (x - 2 * π * ⌊x / (2 * π)⌋)

/-- Defining formula for `periodicCdf`. -/
theorem periodicCdf_def (μ : Measure (AddCircle (2 * π))) (x : ℝ) :
    periodicCdf μ x =
      (⌊x / (2 * π)⌋ : ℝ) + cdf (liftCircleMeasure μ) (x - 2 * π * ⌊x / (2 * π)⌋) := by
  rw [periodicCdf]

/-- On `[0, 2 * π)`, `periodicCdf μ` agrees with `cdf (liftCircleMeasure μ)`. -/
theorem periodicCdf_eq_cdf_of_mem_Ico (μ : Measure (AddCircle (2 * π))) {x : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x < 2 * π) :
    periodicCdf μ x = cdf (liftCircleMeasure μ) x := by
  have hfl : ⌊x / (2 * π)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hx0 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr hx2⟩
  simp [periodicCdf_def, hfl]

/-- Adding `2 * π` increases `periodicCdf` by `1`. -/
@[simp]
theorem periodicCdf_add_two_pi (μ : Measure (AddCircle (2 * π))) (x : ℝ) :
    periodicCdf μ (x + 2 * π) = periodicCdf μ x + 1 := by
  have hdiv : (x + 2 * π) / (2 * π) = x / (2 * π) + 1 := by
    rw [add_div, div_self Real.two_pi_pos.ne']
  have hfl : ⌊(x + 2 * π) / (2 * π)⌋ = ⌊x / (2 * π)⌋ + 1 := by
    rw [hdiv, Int.floor_add_one]
  rw [periodicCdf_def, periodicCdf_def, hfl, Int.cast_add, Int.cast_one]
  have harg : x + 2 * π - 2 * π * ((⌊x / (2 * π)⌋ : ℝ) + 1) = x - 2 * π * ⌊x / (2 * π)⌋ := by
    ring
  rw [harg]
  ring

/-- Subtracting `2 * π` decreases `periodicCdf` by `1`. -/
@[simp]
theorem periodicCdf_sub_two_pi (μ : Measure (AddCircle (2 * π))) (x : ℝ) :
    periodicCdf μ (x - 2 * π) = periodicCdf μ x - 1 := by
  have h := periodicCdf_add_two_pi μ (x - 2 * π)
  rw [sub_add_cancel] at h
  linarith

/-- Shifting by `k * (2 * π)` for `k : ℤ` shifts `periodicCdf` by `k`. -/
theorem periodicCdf_add_int_mul_two_pi (μ : Measure (AddCircle (2 * π))) (x : ℝ) (k : ℤ) :
    periodicCdf μ (x + k * (2 * π)) = periodicCdf μ x + k := by
  have hdiv : (x + k * (2 * π)) / (2 * π) = x / (2 * π) + k := by
    rw [add_div, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have hfl : ⌊(x + k * (2 * π)) / (2 * π)⌋ = ⌊x / (2 * π)⌋ + k := by
    rw [hdiv, Int.floor_add_intCast]
  rw [periodicCdf_def, periodicCdf_def, hfl, Int.cast_add]
  have harg : x + k * (2 * π) - 2 * π * ((⌊x / (2 * π)⌋ : ℝ) + k) =
      x - 2 * π * ⌊x / (2 * π)⌋ := by ring
  rw [harg]
  ring

/-- The periodic CDF of a circular measure is monotone non-decreasing on `ℝ`. -/
theorem monotone_periodicCdf (μ : Measure (AddCircle (2 * π))) :
    Monotone (periodicCdf μ) := by
  intro x y hxy
  have hfl : ⌊x / (2 * π)⌋ ≤ ⌊y / (2 * π)⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right hxy Real.two_pi_pos.le)
  rcases hfl.eq_or_lt with heq | hlt
  · rw [periodicCdf_def, periodicCdf_def, heq]
    gcongr
  · have hcast : (⌊x / (2 * π)⌋ : ℝ) + 1 ≤ ⌊y / (2 * π)⌋ := by
      exact_mod_cast Int.add_one_le_iff.mpr hlt
    have h1 : cdf (liftCircleMeasure μ) (x - 2 * π * ⌊x / (2 * π)⌋) ≤ 1 := cdf_le_one _ _
    have h2 : 0 ≤ cdf (liftCircleMeasure μ) (y - 2 * π * ⌊y / (2 * π)⌋) := cdf_nonneg _ _
    rw [periodicCdf_def, periodicCdf_def]
    linarith

/-- The periodic CDF of a circular measure is measurable. -/
@[fun_prop]
theorem measurable_periodicCdf (μ : Measure (AddCircle (2 * π))) :
    Measurable (periodicCdf μ) :=
  (monotone_periodicCdf μ).measurable

/-- The periodic CDF of a circular measure is right-continuous at every point. -/
theorem right_continuous_periodicCdf (μ : Measure (AddCircle (2 * π)))
    (x : ℝ) : ContinuousWithinAt (periodicCdf μ) (Ici x) x := by
  set k : ℤ := ⌊x / (2 * π)⌋
  have hk_le : (k : ℝ) ≤ x / (2 * π) := Int.floor_le _
  have hk_lt : x / (2 * π) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hx_lt : x < ((k : ℝ) + 1) * (2 * π) := (div_lt_iff₀ Real.two_pi_pos).mp hk_lt
  have hshift : ContinuousWithinAt
      (fun y : ℝ ↦ (k : ℝ) + cdf (liftCircleMeasure μ) (y - 2 * π * k)) (Ici x) x := by
    have hc : ContinuousWithinAt (cdf (liftCircleMeasure μ)) (Ici (x - 2 * π * k))
        (x - 2 * π * k) := (cdf (liftCircleMeasure μ)).right_continuous (x - 2 * π * k)
    have hsub : ContinuousWithinAt (fun y : ℝ ↦ y - 2 * π * k) (Ici x) x :=
      (continuous_id.sub continuous_const).continuousWithinAt
    have hmaps : MapsTo (fun y : ℝ ↦ y - 2 * π * k) (Ici x) (Ici (x - 2 * π * k)) := by
      intro y hy
      change x ≤ y at hy
      change x - 2 * π * k ≤ y - 2 * π * k
      linarith
    exact continuousWithinAt_const.add
      (ContinuousWithinAt.comp (g := cdf (liftCircleMeasure μ))
        (f := fun y : ℝ ↦ y - 2 * π * k) hc hsub hmaps)
  refine hshift.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem_nhdsWithin (Ici x) (Iio_mem_nhds hx_lt)] with y ⟨hy_ge, hy_lt⟩
    change x ≤ y at hy_ge
    change y < ((k : ℝ) + 1) * (2 * π) at hy_lt
    have hy_div_ge : (k : ℝ) ≤ y / (2 * π) :=
      hk_le.trans (div_le_div_of_nonneg_right hy_ge Real.two_pi_pos.le)
    have hy_div_lt : y / (2 * π) < (k : ℝ) + 1 :=
      (div_lt_iff₀ Real.two_pi_pos).mpr hy_lt
    have hy_fl : ⌊y / (2 * π)⌋ = k := Int.floor_eq_iff.mpr ⟨hy_div_ge, hy_div_lt⟩
    rw [periodicCdf_def, hy_fl]
  · rw [periodicCdf_def]

/-- At `0`, `periodicCdf μ 0` is non-negative. -/
theorem periodicCdf_zero_nonneg (μ : Measure (AddCircle (2 * π))) :
    0 ≤ periodicCdf μ 0 := by
  rw [periodicCdf_eq_cdf_of_mem_Ico μ le_rfl Real.two_pi_pos]
  exact cdf_nonneg _ _

/-- At `0`, `periodicCdf μ 0` is at most `1`. -/
theorem periodicCdf_zero_le_one (μ : Measure (AddCircle (2 * π))) :
    periodicCdf μ 0 ≤ 1 := by
  rw [periodicCdf_eq_cdf_of_mem_Ico μ le_rfl Real.two_pi_pos]
  exact cdf_le_one _ _

/-- At `2 * π`, `periodicCdf μ (2 * π) = periodicCdf μ 0 + 1`. -/
@[simp]
theorem periodicCdf_two_pi (μ : Measure (AddCircle (2 * π))) :
    periodicCdf μ (2 * π) = periodicCdf μ 0 + 1 := by
  simpa using periodicCdf_add_two_pi μ 0

/-- For `x ∈ [0, 2 * π)`, `periodicCdf μ x ∈ [0, 1]`. -/
theorem periodicCdf_mem_Icc_of_mem_Ico (μ : Measure (AddCircle (2 * π)))
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * π) :
    periodicCdf μ x ∈ Icc (0 : ℝ) 1 := by
  rw [periodicCdf_eq_cdf_of_mem_Ico μ hx0 hx2]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- For a circular probability measure `μ` whose chart lift has density `q` on `[0, 2 * π)`,
`periodicCdf μ x = ∫ z in (0 : ℝ)..x, q z` for `0 ≤ x < 2 * π`. -/
theorem periodicCdf_eq_integral_density (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    (hq_meas : AEMeasurable q (volume.restrict (Ico (0 : ℝ) (2 * π))))
    (hq_nn : 0 ≤ᵐ[volume.restrict (Ico (0 : ℝ) (2 * π))] q)
    (hμ : liftCircleMeasure μ =
      (volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity fun z ↦ ENNReal.ofReal (q z))
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * π) :
    periodicCdf μ x = ∫ z in (0 : ℝ)..x, q z := by
  rw [periodicCdf_eq_cdf_of_mem_Ico μ hx0 hx2, cdf_eq_real, hμ, Measure.real_def,
    withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hq_nn)
      hq_meas.aestronglyMeasurable.restrict,
    Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le hx0]
  have hinter : Iic x ∩ Ico (0 : ℝ) (2 * π) = Icc 0 x := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hx2⟩⟩
  rw [hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- For a circular probability measure `μ` with density `q` relative to normalized Haar measure
`AddCircle.haarAddCircle`, `periodicCdf μ x = (2 * π)⁻¹ * ∫ z in (0 : ℝ)..x, q z` on `[0, 2 * π)`
(`West_circle_arxiv_v2.tex`, line 144). -/
theorem periodicCdf_eq_integral_haarDensity (μ : Measure (AddCircle (2 * π)))
    [IsProbabilityMeasure μ] {q : AddCircle (2 * π) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ θ, 0 ≤ q θ)
    (hμ : μ = AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (q θ))
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * π) :
    periodicCdf μ x = (2 * π)⁻¹ * ∫ z in (0 : ℝ)..x, q (z : AddCircle (2 * π)) := by
  have hlift : liftCircleMeasure μ =
      (volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity
        fun z : ℝ ↦ ENNReal.ofReal ((2 * π)⁻¹ * q (z : AddCircle (2 * π))) := by
    rw [liftCircleMeasure_def, hμ,
      AddCircle.map_coe_equivIco_withDensity_haarAddCircle (T := 2 * π) 0, zero_add]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      ENNReal.ofReal_inv_of_pos Real.two_pi_pos]
  have hq_comp : AEMeasurable (fun z : ℝ ↦ (2 * π)⁻¹ * q (z : AddCircle (2 * π)))
      (volume.restrict (Ico (0 : ℝ) (2 * π))) :=
    (measurable_const.mul (hq_meas.comp AddCircle.measurable_mk')).aemeasurable
  have hq_comp_nn : 0 ≤ᵐ[volume.restrict (Ico (0 : ℝ) (2 * π))]
      fun z : ℝ ↦ (2 * π)⁻¹ * q (z : AddCircle (2 * π)) :=
    Filter.Eventually.of_forall fun z ↦
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (hq_nn _)
  rw [periodicCdf_eq_integral_density μ hq_comp hq_comp_nn hlift hx0 hx2,
    intervalIntegral.integral_const_mul]

/-- For normalized Haar measure `AddCircle.haarAddCircle`, `periodicCdf` equals `x / (2 * π)` on
`[0, 2 * π]`. -/
theorem periodicCdf_haarAddCircle_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * π) :
    periodicCdf AddCircle.haarAddCircle x = x / (2 * π) := by
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) =
      AddCircle.haarAddCircle.withDensity fun _ ↦ ENNReal.ofReal 1 := by
    simp only [ENNReal.ofReal_one]
    exact withDensity_one.symm
  rcases lt_or_eq_of_le hx2 with hlt | rfl
  · rw [periodicCdf_eq_integral_haarDensity AddCircle.haarAddCircle measurable_const
      (fun _ ↦ zero_le_one) hhaar hx0 hlt]
    simp [div_eq_inv_mul]
  · have h0 : periodicCdf AddCircle.haarAddCircle 0 = 0 := by
      rw [periodicCdf_eq_integral_haarDensity AddCircle.haarAddCircle measurable_const
        (fun _ ↦ zero_le_one) hhaar le_rfl Real.two_pi_pos]
      simp
    rw [periodicCdf_two_pi, h0, zero_add, div_self Real.two_pi_pos.ne']

/-! ### Explicit identification between `AddCircle (2 * π)` and `Circle` -/

private lemma surjective_toCircle_two_pi :
    Function.Surjective (AddCircle.toCircle (T := 2 * π)) := by
  intro z
  refine ⟨(AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm z, ?_⟩
  rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne', Homeomorph.apply_symm_apply]

/-- Explicit bijection between `AddCircle (2 * π)` and the unit circle
`Circle` (`Metric.sphere (0 : ℂ) 1`), sending `θ` to `exp (i θ)`
(`West_circle_arxiv_v2.tex`, line 137). -/
def addCircleToCircleEquiv : AddCircle (2 * π) ≃ Circle :=
  Equiv.ofBijective (AddCircle.toCircle (T := 2 * π))
    ⟨AddCircle.injective_toCircle Real.two_pi_pos.ne', surjective_toCircle_two_pi⟩

/-- Defining formula for `addCircleToCircleEquiv`. -/
theorem addCircleToCircleEquiv_def :
    (addCircleToCircleEquiv : AddCircle (2 * π) → Circle) =
      AddCircle.toCircle (T := 2 * π) := by
  rw [addCircleToCircleEquiv]
  rfl

/-- Evaluation of `addCircleToCircleEquiv` at an angle in `AddCircle (2 * π)`. -/
@[simp]
theorem addCircleToCircleEquiv_apply (θ : AddCircle (2 * π)) :
    addCircleToCircleEquiv θ = AddCircle.toCircle θ := by
  rw [addCircleToCircleEquiv_def]

/-- Evaluation of `addCircleToCircleEquiv` at a real angle representative `x : ℝ`, recovering
`(cos x, sin x)` on `Metric.sphere (0 : ℂ) 1`. -/
theorem addCircleToCircleEquiv_coe (x : ℝ) :
    (addCircleToCircleEquiv (x : AddCircle (2 * π)) : ℂ) =
      Complex.cos x + Complex.sin x * Complex.I := by
  rw [addCircleToCircleEquiv_apply, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_mul_I]

/-- Explicit homeomorphism between `AddCircle (2 * π)` and `Circle` (`Metric.sphere (0 : ℂ) 1`),
extending `addCircleToCircleEquiv` (`West_circle_arxiv_v2.tex`, line 137). -/
def addCircleToCircleHomeomorph : AddCircle (2 * π) ≃ₜ Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := addCircleToCircleEquiv) AddCircle.continuous_toCircle

/-- Defining formula for `addCircleToCircleHomeomorph`. -/
theorem addCircleToCircleHomeomorph_def :
    (addCircleToCircleHomeomorph : AddCircle (2 * π) → Circle) =
      AddCircle.toCircle (T := 2 * π) := by
  funext θ
  rw [addCircleToCircleHomeomorph]
  exact (congrArg (fun e : AddCircle (2 * π) ≃ Circle ↦ e θ)
    (Continuous.toEquiv_homeoOfEquivCompactToT2 (f := addCircleToCircleEquiv)
      AddCircle.continuous_toCircle)).trans (addCircleToCircleEquiv_apply θ)

/-- Evaluation of `addCircleToCircleHomeomorph` at an angle in `AddCircle (2 * π)`. -/
@[simp]
theorem addCircleToCircleHomeomorph_apply (θ : AddCircle (2 * π)) :
    addCircleToCircleHomeomorph θ = AddCircle.toCircle θ := by
  rw [addCircleToCircleHomeomorph_def]

/-! ### Lebesgue-density circular measure constructor -/

/-- Circular measure on `AddCircle (2 * π)` induced by a Lebesgue density `q : ℝ → ℝ` on
`[0, 2 * π)` (`West_circle_arxiv_v2.tex`, line 144). -/
def circleMeasureOfLebesgueDensity (q : ℝ → ℝ) : Measure (AddCircle (2 * π)) :=
  ((volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity fun z ↦ ENNReal.ofReal (q z)).map
    ((↑) : ℝ → AddCircle (2 * π))

/-- Defining formula for `circleMeasureOfLebesgueDensity`. -/
theorem circleMeasureOfLebesgueDensity_def (q : ℝ → ℝ) :
    circleMeasureOfLebesgueDensity q =
      ((volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity fun z ↦ ENNReal.ofReal (q z)).map
        ((↑) : ℝ → AddCircle (2 * π)) := by
  rw [circleMeasureOfLebesgueDensity]

/-- A measurable density `q` that is nonnegative on `[0, 2 * π)` and integrates to `1` over
`0..2 * π` defines a probability measure on `AddCircle (2 * π)`. -/
theorem isProbabilityMeasure_circleMeasureOfLebesgueDensity {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ z ∈ Ico (0 : ℝ) (2 * π), 0 ≤ q z)
    (hq_int : ∫ z in (0 : ℝ)..(2 * π), q z = 1) :
    IsProbabilityMeasure (circleMeasureOfLebesgueDensity q) := by
  rw [circleMeasureOfLebesgueDensity_def]
  set μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) (2 * π))
  have hq_ae_nn : 0 ≤ᵐ[μ] q :=
    (ae_restrict_mem measurableSet_Ico).mono fun z hz ↦ hq_nn z hz
  have hlint_toReal : (∫⁻ z, ENNReal.ofReal (q z) ∂μ).toReal = 1 := by
    rw [← integral_eq_lintegral_of_nonneg_ae hq_ae_nn hq_meas.aestronglyMeasurable]
    change ∫ z in Ico (0 : ℝ) (2 * π), q z = 1
    rw [Measure.restrict_congr_set (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm),
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le, hq_int]
  have hlint_ne_top : ∫⁻ z, ENNReal.ofReal (q z) ∂μ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hlint_toReal
    exact zero_ne_one hlint_toReal
  have hprob : IsProbabilityMeasure (μ.withDensity fun z ↦ ENNReal.ofReal (q z)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ENNReal.ofReal_toReal hlint_ne_top, hlint_toReal, ENNReal.ofReal_one]
  exact (Measure.isProbabilityMeasure_map_iff AddCircle.measurable_mk'.aemeasurable).mpr hprob

/-- Lifting `circleMeasureOfLebesgueDensity q` back to `ℝ` via `AddCircle.equivIco (2 * π) 0`
recovers `(volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity (ENNReal.ofReal ∘ q)`. -/
theorem liftCircleMeasure_circleMeasureOfLebesgueDensity (q : ℝ → ℝ) :
    liftCircleMeasure (circleMeasureOfLebesgueDensity q) =
      (volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity fun z ↦ ENNReal.ofReal (q z) := by
  rw [circleMeasureOfLebesgueDensity_def, liftCircleMeasure_def,
    Measure.map_map measurable_equivIco_addCircle AddCircle.measurable_mk']
  have hae : ∀ᵐ z ∂((volume.restrict (Ico (0 : ℝ) (2 * π))).withDensity
      fun z ↦ ENNReal.ofReal (q z)),
      ((fun θ : AddCircle (2 * π) ↦ (AddCircle.equivIco (2 * π) 0 θ : ℝ)) ∘
        ((↑) : ℝ → AddCircle (2 * π))) z = id z := by
    refine (withDensity_absolutelyContinuous _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    have hz' : z ∈ Ico (0 : ℝ) (0 + 2 * π) := by simpa only [zero_add] using hz
    simp only [Function.comp_apply, id_eq, AddCircle.equivIco_coe_eq hz']
  rw [Measure.map_congr hae, Measure.map_id]

/-- For a circular probability measure `circleMeasureOfLebesgueDensity q` with Lebesgue density
`q` on `[0, 2 * π)`, `periodicCdf (circleMeasureOfLebesgueDensity q) x = ∫ z in (0 : ℝ)..x, q z`
for `0 ≤ x < 2 * π` (`West_circle_arxiv_v2.tex`, line 144). -/
theorem periodicCdf_circleMeasureOfLebesgueDensity_eq_integral {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ z ∈ Ico (0 : ℝ) (2 * π), 0 ≤ q z)
    (hq_int : ∫ z in (0 : ℝ)..(2 * π), q z = 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * π) :
    periodicCdf (circleMeasureOfLebesgueDensity q) x = ∫ z in (0 : ℝ)..x, q z := by
  have : IsProbabilityMeasure (circleMeasureOfLebesgueDensity q) :=
    isProbabilityMeasure_circleMeasureOfLebesgueDensity hq_meas hq_nn hq_int
  exact periodicCdf_eq_integral_density (circleMeasureOfLebesgueDensity q)
    hq_meas.aemeasurable
    ((ae_restrict_mem measurableSet_Ico).mono fun z hz ↦ hq_nn z hz)
    (liftCircleMeasure_circleMeasureOfLebesgueDensity q) hx0 hx2

end Papers.arxiv_2510_18367
