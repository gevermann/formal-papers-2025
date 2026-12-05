module

/- Source paper attribution (adapted work):
   Adapted from: Wenqing Ai, Hanyu Cheng, and Wei Qi, "Optimizing Urban Electric Vehicle Charging
   and Battery Swapping Infrastructure: A Location-Inventory-Grid Model", arXiv:2511.14308 (v1),
   https://arxiv.org/abs/2511.14308v1 (submitted 2025-11-18),
   Transportation Research Part E 214 (2026), 104897, DOI: 10.1016/j.tre.2026.104897.
   Copyright (c) 2025 Wenqing Ai, Hanyu Cheng, and Wei Qi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or publisher is implied.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.Jacobian.Plane
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Continuous Approximation for Urban EV Charging and Swapping Districts

This module formalizes the Manhattan (`L¹`) diamond-district continuous approximation model for
urban electric vehicle battery charging and swapping infrastructure. A homogeneous local service
district of charging-station density `ρ_c > 0` (covering area `ρ_c⁻¹`) is modeled by the `L¹` ball
`diamondDistrict (districtRadius ρ_c)` of radius `1 / √(2 * ρ_c)` centered at the origin.

Via the 45-degree reflection-rotation `rotMap` (packaged as a continuous linear equivalence
`rotEquiv` on `ℝ × ℝ` with `|(fderiv ℝ rotMap w).det| = 1`) and two-dimensional change of variables
(`TauCeti.integral_image_eq_integral_of_eq_abs_det_smul`), the diamond district pulls back to the
axis-aligned square `[-a, a] × [-a, a]` with `a = R / √2`. Integrating `1` and `manhattanNorm`
yields area `2 * R ^ 2` (equal to `ρ_c⁻¹` at `R = districtRadius ρ_c`) and total Manhattan distance
`(4 / 3) * R ^ 3`, giving the average one-way Manhattan distance `√2 / (3 * √ρ_c)`, the radial
shell integral identity, one-way travel time, one-way transport cost, and round-trip plus charging
lead time.

## Main declarations

* `Papers.arxiv_2511_14308.manhattanNorm`: the `L¹` norm `|p.1| + |p.2|` on `ℝ × ℝ`.
* `Papers.arxiv_2511_14308.diamondDistrict`: the closed `L¹` disk `{ p | manhattanNorm p ≤ R }`.
* `Papers.arxiv_2511_14308.manhattanNorm_eq_norm_toLp`: equivalence of `manhattanNorm p` with
  the canonical `WithLp 1 (ℝ × ℝ)` norm `‖WithLp.toLp 1 p‖`.
* `Papers.arxiv_2511_14308.diamondDistrict_eq_preimage_closedBall`: identification of
  `diamondDistrict R` with `WithLp.toLp 1 ⁻¹' Metric.closedBall (0 : WithLp 1 (ℝ × ℝ)) R`.
* `Papers.arxiv_2511_14308.districtRadius`: the radius `1 / √(2 * ρ_c)` yielding area `ρ_c⁻¹`.
* `Papers.arxiv_2511_14308.avgManhattanDistance`: the average distance `√2 / (3 * √ρ_c)`.
* `Papers.arxiv_2511_14308.oneWayTravelTime`,
  `Papers.arxiv_2511_14308.oneWayTransportCost`,
  `Papers.arxiv_2511_14308.roundTripPlusChargeTime`: one-way travel time `T^T`, transport cost,
  and round-trip plus charging time `Δ = 2 * T^T + T^C`.
* `Papers.arxiv_2511_14308.rotMap`, `Papers.arxiv_2511_14308.rotEquiv`: the involutive
  orthogonal transformation identifying `[-a, a] × [-a, a]` with `diamondDistrict (√2 * a)`.
* `Papers.arxiv_2511_14308.volume_real_diamondDistrict_districtRadius`: district area equals
  `ρ_c⁻¹`.
* `Papers.arxiv_2511_14308.swappingStationsPerDistrict_eq`: expected swapping stations
  `ρ_s / ρ_c` served per charging-station district.
* `Papers.arxiv_2511_14308.setIntegral_manhattanNorm_diamondDistrict`: exact `L¹` integral
  `(4 / 3) * R ^ 3`.
* `Papers.arxiv_2511_14308.avgManhattanDistance_eq_setIntegral`: average distance as `ρ_c` times
  the district integral `∫ p in diamondDistrict (districtRadius ρ_c), manhattanNorm p`.
* `Papers.arxiv_2511_14308.radialShellIntegral_eq_avgManhattanDistance`: radial shell integral
  identity.
* `Papers.arxiv_2511_14308.beijing_continuousApproximation_witness`: concrete non-vacuity
  witness at `ρ_c = 1 / 8`, `q = 30`, `cT = 113 / 100`, `TC = 39 / 50`.

## Source correspondence

Formalizes Section 4.1 (`\label{sec:cont_approx}`, lines 290–296 of
`main.tex`, `arXiv:2511.14308v1`), together with the lead-time
definition `Δ = 2 T^T + T^C` (Table 2, line 234) and Beijing baseline parameters (Section 7.1,
line 527).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_14308

open MeasureTheory Set

/-! ### Manhattan norm and diamond districts -/

/-- The Manhattan (`L¹`) norm `|p.1| + |p.2|` on `ℝ × ℝ`. -/
def manhattanNorm (p : ℝ × ℝ) : ℝ := |p.1| + |p.2|

/-- Definitional expansion of `manhattanNorm`. -/
theorem manhattanNorm_def (p : ℝ × ℝ) : manhattanNorm p = |p.1| + |p.2| := by rfl

@[simp, grind =]
theorem manhattanNorm_apply (u v : ℝ) : manhattanNorm (u, v) = |u| + |v| := by rfl

@[simp]
theorem manhattanNorm_nonneg (p : ℝ × ℝ) : 0 ≤ manhattanNorm p :=
  add_nonneg (abs_nonneg p.1) (abs_nonneg p.2)

@[simp, grind =]
theorem manhattanNorm_neg (p : ℝ × ℝ) : manhattanNorm (-p) = manhattanNorm p := by
  simp [manhattanNorm_def, abs_neg]

private lemma continuous_manhattanNorm : Continuous manhattanNorm := by
  change Continuous fun p : ℝ × ℝ ↦ |p.1| + |p.2|
  fun_prop

/-- The diamond-shaped (rotated-square) district of `L¹` radius `R` centered at the origin. -/
def diamondDistrict (R : ℝ) : Set (ℝ × ℝ) := { p | manhattanNorm p ≤ R }

/-- Definitional characterization of `diamondDistrict`. -/
theorem diamondDistrict_def (R : ℝ) : diamondDistrict R = { p | manhattanNorm p ≤ R } := by rfl

@[simp, grind =]
theorem mem_diamondDistrict_iff {R : ℝ} {p : ℝ × ℝ} :
    p ∈ diamondDistrict R ↔ manhattanNorm p ≤ R :=
  Iff.rfl

private lemma isClosed_diamondDistrict (R : ℝ) : IsClosed (diamondDistrict R) :=
  isClosed_le continuous_manhattanNorm continuous_const

/-- A diamond district is Borel-measurable in `ℝ × ℝ`. -/
theorem measurableSet_diamondDistrict (R : ℝ) : MeasurableSet (diamondDistrict R) :=
  (isClosed_diamondDistrict R).measurableSet

/-- A diamond district is compact in `ℝ × ℝ`. -/
theorem isCompact_diamondDistrict (R : ℝ) : IsCompact (diamondDistrict R) := by
  have hbox : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_diamondDistrict R) ?_
  intro p hp
  rw [mem_diamondDistrict_iff, manhattanNorm_def] at hp
  have h1 : |p.1| ≤ R := le_trans (le_add_of_nonneg_right (abs_nonneg p.2)) hp
  have h2 : |p.2| ≤ R := le_trans (le_add_of_nonneg_left (abs_nonneg p.1)) hp
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- `manhattanNorm p` agrees with the canonical `L¹` product norm on `WithLp 1 (ℝ × ℝ)`. -/
theorem manhattanNorm_eq_norm_toLp (p : ℝ × ℝ) : manhattanNorm p = ‖WithLp.toLp 1 p‖ := by
  rw [manhattanNorm_def, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- `diamondDistrict R` is the preimage under `WithLp.toLp 1` of the closed ball of radius `R`
centered at `0` in `WithLp 1 (ℝ × ℝ)`. -/
theorem diamondDistrict_eq_preimage_closedBall (R : ℝ) :
    diamondDistrict R = WithLp.toLp 1 ⁻¹' Metric.closedBall (0 : WithLp 1 (ℝ × ℝ)) R := by
  ext p
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_diamondDistrict_iff,
    manhattanNorm_eq_norm_toLp]

/-! ### District radius, average Manhattan distance, and travel-time quantities -/

/-- The `L¹` radius `1 / √(2 * ρ_c)` of a diamond district having area `ρ_c⁻¹`. -/
noncomputable def districtRadius (ρ_c : ℝ) : ℝ := 1 / √(2 * ρ_c)

/-- Definitional formula for `districtRadius`. -/
theorem districtRadius_def (ρ_c : ℝ) : districtRadius ρ_c = 1 / √(2 * ρ_c) := by rfl

/-- For `ρ_c > 0`, the district radius `districtRadius ρ_c` is strictly positive. -/
theorem districtRadius_pos {ρ_c : ℝ} (hρ : 0 < ρ_c) : 0 < districtRadius ρ_c := by
  rw [districtRadius_def]
  positivity

@[simp]
theorem districtRadius_nonneg (ρ_c : ℝ) : 0 ≤ districtRadius ρ_c := by
  rw [districtRadius_def]
  positivity

/-- For `ρ_c > 0`, `(districtRadius ρ_c) ^ 2 * 2 = ρ_c⁻¹`. -/
theorem districtRadius_sq_mul_two {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    districtRadius ρ_c ^ 2 * 2 = ρ_c⁻¹ := by
  rw [districtRadius_def, one_div, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The average one-way Manhattan distance `√2 / (3 * √ρ_c)` from a swapping station to the
centralized charging station in a diamond district of density `ρ_c`. -/
noncomputable def avgManhattanDistance (ρ_c : ℝ) : ℝ := √2 / (3 * √ρ_c)

/-- Definitional formula for `avgManhattanDistance`. -/
theorem avgManhattanDistance_def (ρ_c : ℝ) : avgManhattanDistance ρ_c = √2 / (3 * √ρ_c) := by rfl

/-- For `ρ_c > 0`, `avgManhattanDistance ρ_c` is strictly positive. -/
theorem avgManhattanDistance_pos {ρ_c : ℝ} (hρ : 0 < ρ_c) : 0 < avgManhattanDistance ρ_c := by
  rw [avgManhattanDistance_def]
  positivity

@[simp]
theorem avgManhattanDistance_nonneg (ρ_c : ℝ) : 0 ≤ avgManhattanDistance ρ_c := by
  rw [avgManhattanDistance_def]
  positivity

/-- The one-way truck travel time `T^T = √2 / (3 * q * √ρ_c)` at truck speed `q`. -/
noncomputable def oneWayTravelTime (q ρ_c : ℝ) : ℝ := √2 / (3 * q * √ρ_c)

/-- Definitional formula for `oneWayTravelTime`. -/
theorem oneWayTravelTime_def (q ρ_c : ℝ) :
    oneWayTravelTime q ρ_c = √2 / (3 * q * √ρ_c) := by
  rfl

/-- `oneWayTravelTime q ρ_c` equals `avgManhattanDistance ρ_c / q`. -/
theorem oneWayTravelTime_eq_div (q ρ_c : ℝ) :
    oneWayTravelTime q ρ_c = avgManhattanDistance ρ_c / q := by
  rw [oneWayTravelTime_def, avgManhattanDistance_def, div_div]
  ring_nf

/-- For `q > 0` and `ρ_c > 0`, `oneWayTravelTime q ρ_c` is strictly positive. -/
theorem oneWayTravelTime_pos {q ρ_c : ℝ} (hq : 0 < q) (hρ : 0 < ρ_c) :
    0 < oneWayTravelTime q ρ_c := by
  rw [oneWayTravelTime_def]
  positivity

/-- The one-way battery transport cost `cT * (√2 / (3 * √ρ_c))` with unit distance cost `cT`. -/
noncomputable def oneWayTransportCost (cT ρ_c : ℝ) : ℝ := cT * (√2 / (3 * √ρ_c))

/-- Definitional formula for `oneWayTransportCost`. -/
theorem oneWayTransportCost_def (cT ρ_c : ℝ) :
    oneWayTransportCost cT ρ_c = cT * (√2 / (3 * √ρ_c)) := by
  rfl

/-- `oneWayTransportCost cT ρ_c` equals `cT * avgManhattanDistance ρ_c`. -/
theorem oneWayTransportCost_eq_mul (cT ρ_c : ℝ) :
    oneWayTransportCost cT ρ_c = cT * avgManhattanDistance ρ_c := by
  rfl

/-- The total round-trip transport and charging lead time `Δ = 2 * T^T + T^C`. -/
noncomputable def roundTripPlusChargeTime (q ρ_c TC : ℝ) : ℝ := 2 * oneWayTravelTime q ρ_c + TC

/-- Definitional formula for `roundTripPlusChargeTime`. -/
theorem roundTripPlusChargeTime_def (q ρ_c TC : ℝ) :
    roundTripPlusChargeTime q ρ_c TC = 2 * oneWayTravelTime q ρ_c + TC := by
  rfl

/-- For `q > 0`, `ρ_c > 0`, and `TC ≥ 0`, `roundTripPlusChargeTime q ρ_c TC` is positive. -/
theorem roundTripPlusChargeTime_pos {q ρ_c TC : ℝ} (hq : 0 < q) (hρ : 0 < ρ_c) (hTC : 0 ≤ TC) :
    0 < roundTripPlusChargeTime q ρ_c TC := by
  rw [roundTripPlusChargeTime_def]
  linarith [oneWayTravelTime_pos hq hρ]

/-! ### Rotated coordinate map and Jacobian determinant -/

/-- The 45-degree reflection-rotation sending `(u, v)` to `((u + v) / √2, (u - v) / √2)`. -/
noncomputable def rotMap (w : ℝ × ℝ) : ℝ × ℝ := ((w.1 + w.2) / √2, (w.1 - w.2) / √2)

/-- Definitional expansion of `rotMap`. -/
theorem rotMap_def (w : ℝ × ℝ) : rotMap w = ((w.1 + w.2) / √2, (w.1 - w.2) / √2) := by rfl

@[simp, grind =]
theorem rotMap_apply (u v : ℝ) : rotMap (u, v) = ((u + v) / √2, (u - v) / √2) := by rfl

@[simp]
theorem rotMap_involutive (w : ℝ × ℝ) : rotMap (rotMap w) = w := by
  rcases w with ⟨u, v⟩
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h2ne : (√2 : ℝ) ≠ 0 := by positivity
  ext <;> simp only [rotMap_apply] <;> field_simp <;> rw [h2] <;> ring

/-- `rotMap` bundled as an involutive continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)`. -/
noncomputable def rotEquiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun := rotMap
  invFun := rotMap
  map_add' w₁ w₂ := by
    ext <;> simp only [rotMap_def, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c w := by
    ext <;> simp only [rotMap_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      RingHom.id_apply] <;> ring
  left_inv := rotMap_involutive
  right_inv := rotMap_involutive
  continuous_toFun := by
    change Continuous fun w : ℝ × ℝ ↦ ((w.1 + w.2) / √2, (w.1 - w.2) / √2)
    fun_prop
  continuous_invFun := by
    change Continuous fun w : ℝ × ℝ ↦ ((w.1 + w.2) / √2, (w.1 - w.2) / √2)
    fun_prop

@[simp, grind =]
theorem rotEquiv_apply (w : ℝ × ℝ) : rotEquiv w = rotMap w := by rfl

@[simp, grind =]
theorem rotEquiv_symm_apply (w : ℝ × ℝ) : rotEquiv.symm w = rotMap w := by rfl

private lemma abs_add_add_abs_sub (u v : ℝ) : |u + v| + |u - v| = 2 * max |u| |v| := by
  simp only [abs, max_def]
  split_ifs <;> linarith

/-- Under `rotMap`, the Manhattan norm equals `√2` times the `L∞` norm `max |u| |v|`. -/
theorem manhattanNorm_rotMap (u v : ℝ) :
    manhattanNorm (rotMap (u, v)) = √2 * max |u| |v| := by
  have hsqrt_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsqrt_ne : (√2 : ℝ) ≠ 0 := by positivity
  rw [rotMap_apply, manhattanNorm_apply, abs_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < √2), ← add_div, abs_add_add_abs_sub]
  field_simp
  rw [hsqrt_sq, mul_comm]

/-- `rotMap` maps the square `Icc (-a) a ×ˢ Icc (-a) a` bijectively onto
`diamondDistrict (√2 * a)`. -/
theorem rotMap_image_Icc_prod (a : ℝ) :
    rotMap '' (Icc (-a) a ×ˢ Icc (-a) a) = diamondDistrict (√2 * a) := by
  ext p
  have hsqrt_pos : (0 : ℝ) < √2 := by positivity
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [mem_diamondDistrict_iff, manhattanNorm_rotMap]
    exact mul_le_mul_of_nonneg_left (max_le (abs_le.mpr hu) (abs_le.mpr hv)) hsqrt_pos.le
  · intro hp
    refine ⟨rotMap p, ?_, rotMap_involutive p⟩
    have hnorm : √2 * max |(rotMap p).1| |(rotMap p).2| ≤ √2 * a := by
      rw [← manhattanNorm_rotMap, Prod.mk.eta, rotMap_involutive]
      exact mem_diamondDistrict_iff.mp hp
    have hmax : max |(rotMap p).1| |(rotMap p).2| ≤ a :=
      (mul_le_mul_iff_right₀ hsqrt_pos).mp hnorm
    exact ⟨abs_le.mp (le_trans (le_max_left _ _) hmax),
      abs_le.mp (le_trans (le_max_right _ _) hmax)⟩

/-- The Jacobian determinant of `rotMap` has absolute value `1` everywhere. -/
theorem abs_det_fderiv_rotMap (w : ℝ × ℝ) : |(fderiv ℝ rotMap w).det| = 1 := by
  have hfd : fderiv ℝ rotMap w = rotEquiv.toContinuousLinearMap :=
    (rotEquiv.hasFDerivAt (x := w)).fderiv
  rw [hfd]
  have hcomp : (rotEquiv.toContinuousLinearMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp
      (rotEquiv.toContinuousLinearMap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id :=
    LinearMap.ext fun x ↦ rotMap_involutive x
  have hdet_sq :
      (rotEquiv.toContinuousLinearMap).det * (rotEquiv.toContinuousLinearMap).det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hsq : |(rotEquiv.toContinuousLinearMap).det| ^ 2 = 1 := by
    rw [sq_abs, sq, hdet_sq]
  nlinarith [abs_nonneg (rotEquiv.toContinuousLinearMap).det]

/-! ### Area and Manhattan-distance integrals over diamond districts -/

private lemma integral_rotMap_pullback (a : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ p in diamondDistrict (√2 * a), g p =
      ∫ w in Icc (-a) a ×ˢ Icc (-a) a, g (rotMap w) := by
  rw [← rotMap_image_Icc_prod a]
  refine TauCeti.integral_image_eq_integral_of_eq_abs_det_smul
    (measurableSet_Icc.prod measurableSet_Icc) rotEquiv.injective.injOn
    (fun w _ ↦ rotEquiv.differentiableAt) ?_
  intro w _
  rw [abs_det_fderiv_rotMap w, one_smul]

/-- The integral of `1` over `diamondDistrict R` equals `2 * R ^ 2` for `0 ≤ R`. -/
theorem setIntegral_one_diamondDistrict {R : ℝ} (hR : 0 ≤ R) :
    ∫ _ in diamondDistrict R, (1 : ℝ) = 2 * R ^ 2 := by
  have hsqrt_pos : (0 : ℝ) < √2 := by positivity
  have hR_eq : √2 * (R / √2) = R := mul_div_cancel₀ R hsqrt_pos.ne'
  rw [← hR_eq, integral_rotMap_pullback]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add]
  have h2a : 0 ≤ R / √2 + R / √2 := by positivity
  rw [← ENNReal.ofReal_mul h2a, ENNReal.toReal_ofReal (mul_nonneg h2a h2a)]
  have hsqrt_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsqrt_sq]
  ring

/-- The Lebesgue area `volume.real (diamondDistrict R)` equals `2 * R ^ 2` for `0 ≤ R`. -/
theorem volume_real_diamondDistrict {R : ℝ} (hR : 0 ≤ R) :
    volume.real (diamondDistrict R) = 2 * R ^ 2 := by
  simpa using setIntegral_one_diamondDistrict hR

/-- A diamond district of radius `districtRadius ρ_c` (`ρ_c > 0`) has area `ρ_c⁻¹`. -/
theorem volume_real_diamondDistrict_districtRadius {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    volume.real (diamondDistrict (districtRadius ρ_c)) = ρ_c⁻¹ := by
  rw [volume_real_diamondDistrict (districtRadius_pos hρ).le]
  linarith [districtRadius_sq_mul_two hρ]

/-- In a local district of area `ρ_c⁻¹` (`ρ_c > 0`) and swapping-station density `ρ_s`, a single
charging station serves `ρ_s / ρ_c` swapping stations. -/
theorem swappingStationsPerDistrict_eq {ρ_s ρ_c : ℝ} (hρc : 0 < ρ_c) :
    ρ_s * volume.real (diamondDistrict (districtRadius ρ_c)) = ρ_s / ρ_c := by
  rw [volume_real_diamondDistrict_districtRadius hρc, div_eq_mul_inv]

private lemma intervalIntegral_max_abs {a u : ℝ} (hu : |u| ≤ a) :
    ∫ v in (-a)..a, max |u| |v| = a ^ 2 + u ^ 2 := by
  have ha : 0 ≤ a := le_trans (abs_nonneg u) hu
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hsplit1 :
      ∫ v in (-a)..a, max |u| |v| =
        (∫ v in (-a)..0, max |u| |v|) + ∫ v in (0 : ℝ)..a, max |u| |v| := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have heven : ∫ v in (-a)..0, max |u| |v| = ∫ v in (0 : ℝ)..a, max |u| |v| := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (fun v ↦ max |u| |v|)
    simp only [neg_zero, abs_neg] at hcomp
    exact hcomp.symm
  have hpos_split :
      ∫ v in (0 : ℝ)..a, max |u| |v| =
        (∫ v in (0 : ℝ)..|u|, max |u| |v|) + ∫ v in |u|..a, max |u| |v| := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hleft : ∫ v in (0 : ℝ)..|u|, max |u| |v| = u ^ 2 := by
    have hcongr : ∫ v in (0 : ℝ)..|u|, max |u| |v| = ∫ _ in (0 : ℝ)..|u|, |u| := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu0] at hv
      rw [abs_of_nonneg hv.1, max_eq_left hv.2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← sq, sq_abs]
  have hright : ∫ v in |u|..a, max |u| |v| = (a ^ 2 - u ^ 2) / 2 := by
    have hcongr : ∫ v in |u|..a, max |u| |v| = ∫ v in |u|..a, v := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu] at hv
      have hv0 : 0 ≤ v := le_trans hu0 hv.1
      rw [abs_of_nonneg hv0, max_eq_right hv.1]
    rw [hcongr, integral_id, sq_abs]
  rw [hsplit1, heven, hpos_split, hleft, hright]
  ring

/-- The Bochner integral of `manhattanNorm` over `diamondDistrict R` equals `(4 / 3) * R ^ 3`
for `0 ≤ R`. -/
theorem setIntegral_manhattanNorm_diamondDistrict {R : ℝ} (hR : 0 ≤ R) :
    ∫ p in diamondDistrict R, manhattanNorm p = (4 / 3 : ℝ) * R ^ 3 := by
  have hsqrt_pos : (0 : ℝ) < √2 := by positivity
  let a : ℝ := R / √2
  have ha : 0 ≤ a := div_nonneg hR hsqrt_pos.le
  have hR_eq : √2 * a = R := mul_div_cancel₀ R hsqrt_pos.ne'
  rw [← hR_eq, integral_rotMap_pullback]
  have hcongr :
      ∫ w in Icc (-a) a ×ˢ Icc (-a) a, manhattanNorm (rotMap w) =
        ∫ w in Icc (-a) a ×ˢ Icc (-a) a, √2 * max |w.1| |w.2| := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) ?_
    rintro ⟨u, v⟩ _
    exact manhattanNorm_rotMap u v
  have hint :
      IntegrableOn (fun w : ℝ × ℝ ↦ max |w.1| |w.2|) (Icc (-a) a ×ˢ Icc (-a) a) := by
    have hcont : Continuous fun w : ℝ × ℝ ↦ max |w.1| |w.2| := by fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hcongr, integral_const_mul, Measure.volume_eq_prod, setIntegral_prod _ hint]
  have hinner :
      ∫ u in Icc (-a) a, ∫ v in Icc (-a) a, max |u| |v| =
        ∫ u in Icc (-a) a, (a ^ 2 + u ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral_max_abs (abs_le.mpr hu)
  rw [hinner, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_add (Continuous.intervalIntegrable continuous_const _ _)
      (Continuous.intervalIntegrable (continuous_pow 2) _ _),
    intervalIntegral.integral_const, smul_eq_mul, integral_pow]
  norm_num
  have hsqrt_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  rw [show √2 * ((a + a) * a ^ 2 + (a ^ 3 - (-a) ^ 3) / 3) = (8 * √2 / 3) * a ^ 3 by ring]
  dsimp only [a]
  field_simp
  rw [hsqrt_sq]
  ring

/-- Multiplying the diamond-district `L¹` integral at radius `districtRadius ρ_c` by `ρ_c`
gives `avgManhattanDistance ρ_c` for `ρ_c > 0`. -/
theorem avgManhattanDistance_eq_setIntegral {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    ρ_c * ∫ p in diamondDistrict (districtRadius ρ_c), manhattanNorm p =
      avgManhattanDistance ρ_c := by
  rw [setIntegral_manhattanNorm_diamondDistrict (districtRadius_pos hρ).le,
    districtRadius_def, avgManhattanDistance_def]
  have h2 : √(2 * ρ_c) = √2 * √ρ_c := Real.sqrt_mul (by positivity) ρ_c
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hsρ : √ρ_c ^ 2 = ρ_c := Real.sq_sqrt hρ.le
  rw [h2, div_pow, one_pow, mul_pow, show √2 ^ 3 = √2 ^ 2 * √2 by ring,
    show √ρ_c ^ 3 = √ρ_c ^ 2 * √ρ_c by ring, hs2, hsρ]
  field_simp
  rw [hs2]
  ring

/-- Dividing the diamond-district `L¹` integral by
`volume.real (diamondDistrict (districtRadius ρ_c))` yields `avgManhattanDistance ρ_c` for
`ρ_c > 0`. -/
theorem avgManhattanDistance_eq_setIntegral_div_volume {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    (∫ p in diamondDistrict (districtRadius ρ_c), manhattanNorm p) /
        volume.real (diamondDistrict (districtRadius ρ_c)) =
      avgManhattanDistance ρ_c := by
  rw [volume_real_diamondDistrict_districtRadius hρ, div_inv_eq_mul, mul_comm]
  exact avgManhattanDistance_eq_setIntegral hρ

/-- The radial shell integral `ρ_c * ∫ r in 0..((1 / 2) * √(1 / ρ_c)), √2 * r * (8 * r)` equals
`avgManhattanDistance ρ_c` for `ρ_c > 0`. -/
theorem radialShellIntegral_eq_avgManhattanDistance {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    ρ_c * ∫ r in (0 : ℝ)..((1 / 2) * √(1 / ρ_c)), √2 * r * (8 * r) =
      avgManhattanDistance ρ_c := by
  have hcongr :
      ∫ r in (0 : ℝ)..((1 / 2) * √(1 / ρ_c)), √2 * r * (8 * r) =
        ∫ r in (0 : ℝ)..((1 / 2) * √(1 / ρ_c)), (8 * √2) * r ^ 2 := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_pow, avgManhattanDistance_def]
  norm_num
  have hsρ : √ρ_c ^ 2 = ρ_c := Real.sq_sqrt hρ.le
  field_simp
  rw [hsρ]
  ring

/-- The radial shell integral equals the two-dimensional `L¹` integral over
`diamondDistrict (districtRadius ρ_c)` for `ρ_c > 0`. -/
theorem radialShellIntegral_eq_setIntegral_manhattanNorm {ρ_c : ℝ} (hρ : 0 < ρ_c) :
    ∫ r in (0 : ℝ)..((1 / 2) * √(1 / ρ_c)), √2 * r * (8 * r) =
      ∫ p in diamondDistrict (districtRadius ρ_c), manhattanNorm p := by
  have h := (radialShellIntegral_eq_avgManhattanDistance hρ).trans
    (avgManhattanDistance_eq_setIntegral hρ).symm
  exact mul_left_cancel₀ hρ.ne' h

/-! ### Beijing-scale concrete non-vacuity witness -/

/-- Concrete intended-domain non-vacuity check at the Beijing baseline parameters
`ρ_c = 1 / 8` (district area `8 km²`, radius `2 km`), truck speed `q = 30 km/h`, unit transport
cost `cT = 113 / 100 USD/km`, and charging time `TC = 39 / 50 h`. -/
theorem beijing_continuousApproximation_witness :
    districtRadius (1 / 8 : ℝ) = 2 ∧
      volume.real (diamondDistrict (districtRadius (1 / 8 : ℝ))) = 8 ∧
      (∫ p in diamondDistrict (districtRadius (1 / 8 : ℝ)), manhattanNorm p) = 32 / 3 ∧
      avgManhattanDistance (1 / 8 : ℝ) = 4 / 3 ∧
      oneWayTravelTime 30 (1 / 8 : ℝ) = 2 / 45 ∧
      oneWayTransportCost (113 / 100 : ℝ) (1 / 8 : ℝ) = 113 / 75 ∧
      roundTripPlusChargeTime 30 (1 / 8 : ℝ) (39 / 50 : ℝ) = 391 / 450 ∧
      (1 / 8 : ℝ) * ∫ r in (0 : ℝ)..((1 / 2) * √(1 / (1 / 8 : ℝ))), √2 * r * (8 * r) =
        4 / 3 := by
  have hρ : (0 : ℝ) < 1 / 8 := by norm_num
  have hrad : districtRadius (1 / 8 : ℝ) = 2 := by
    rw [districtRadius_def, show 2 * (1 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hvol : volume.real (diamondDistrict (districtRadius (1 / 8 : ℝ))) = 8 := by
    rw [volume_real_diamondDistrict_districtRadius hρ]
    norm_num
  have hint : (∫ p in diamondDistrict (districtRadius (1 / 8 : ℝ)), manhattanNorm p) = 32 / 3 := by
    rw [hrad, setIntegral_manhattanNorm_diamondDistrict (by norm_num)]
    norm_num
  have havg : avgManhattanDistance (1 / 8 : ℝ) = 4 / 3 := by
    rw [← avgManhattanDistance_eq_setIntegral hρ, hint]
    norm_num
  have htt : oneWayTravelTime 30 (1 / 8 : ℝ) = 2 / 45 := by
    rw [oneWayTravelTime_eq_div, havg]
    norm_num
  have hcost : oneWayTransportCost (113 / 100 : ℝ) (1 / 8 : ℝ) = 113 / 75 := by
    rw [oneWayTransportCost_eq_mul, havg]
    norm_num
  have hdelta : roundTripPlusChargeTime 30 (1 / 8 : ℝ) (39 / 50 : ℝ) = 391 / 450 := by
    rw [roundTripPlusChargeTime_def, htt]
    norm_num
  have hshell :
      (1 / 8 : ℝ) * ∫ r in (0 : ℝ)..((1 / 2) * √(1 / (1 / 8 : ℝ))), √2 * r * (8 * r) = 4 / 3 := by
    rw [radialShellIntegral_eq_avgManhattanDistance hρ, havg]
  exact ⟨hrad, hvol, hint, havg, htt, hcost, hdelta, hshell⟩

end Papers.arxiv_2511_14308
