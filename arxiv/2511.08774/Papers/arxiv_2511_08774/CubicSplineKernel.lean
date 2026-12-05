module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Bailo, Julie Binard, Pierre Degond,
   Pascal Noble, "A Particle method for stationary transport equations", arXiv:2511.08774,
   https://arxiv.org/abs/2511.08774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08774.DiscreteScheme

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Cubic Spline Smoothing Kernel and Literal Formula Erratum (Section 4.1)

Formalization in Lean with standard axioms of the two-dimensional cubic spline smoothing kernel
$\zeta^h$ from Section 4.1 of
R. Bailo, J. Binard, P. Degond, P. Noble, *A Particle method for stationary transport equations*,
including the literal-formula counterexample (`erratum_cubic_spline_literal`) and the repaired
normalized kernel `cubicSplineBase` / `cubicSplineKernel` with proofs of `IsRadialKernel` and
$C^2(\mathbb{R}^2)$ regularity.

## Main declarations

* `Papers.arxiv_2511_08774.monaghanLiteralCubicSpline`: literal piecewise formula from the paper.
* `Papers.arxiv_2511_08774.erratum_cubic_spline_literal`: counterexample proving negativity,
  non-support in `closedBall 0 h`, and discontinuity at `‖x‖ = 8h` of the literal formula.
* `Papers.arxiv_2511_08774.cubicSplineBase`, `Papers.arxiv_2511_08774.cubicSplineKernel`:
  repaired radial cubic B-spline kernel normalized to unit integral on `ℝ²` and supported in
  `closedBall 0 h`.
* `Papers.arxiv_2511_08774.isRadialKernel_cubicSplineBase`:
  `IsRadialKernel 2 cubicSplineBase`.
* `Papers.arxiv_2511_08774.contDiff_cubicSplineKernel`:
  $C^2(\mathbb{R}^2)$ regularity for `h > 0`.

## Source correspondence

Formalizes Section 4.1 (`\paragraph{The kernel function $\zeta^h$}`) of `arXiv:2511.08774v1`.

## Formalization Notes

Equations `(1290)-(1297)` of Section 4.1 write `q = |x| / (4h)` with prefactor `10 / (7π h²)` and
second branch `(1/4)(2 - q³)` for `1 ≤ q ≤ 2`. Literally this formula takes negative values (e.g.
at `‖x‖ = 6h`, `q = 3/2`), has support radius `8h` rather than `h`, jumps from `-15 / (7π h²)` to
`0` at `‖x‖ = 8h` (failing `C²(ℝ²)`), and fails unit normalization. The repaired radial profile
`cubicSplineBase` uses `q = 2‖x‖ / h` (`h_sph = h / 2`), prefactor `40 / (7π h²)`, and
`(1/4)(2 - q)³` on `1 ≤ q ≤ 2`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ContDiff Interval Real

namespace Papers.arxiv_2511_08774

open TauCeti

section CubicSplineKernel

private lemma norm_toCoord_zero (s : ℝ) :
    ‖toCoord (by norm_num : 2 ≤ 2) s (0 : CoordinateSpace 1)‖ = |s| := by
  have h := norm_sub_toCoord_zero_tailCoord (by norm_num : 2 ≤ 2)
    (toCoord (by norm_num : 2 ≤ 2) s (0 : CoordinateSpace 1))
  rw [tailCoord_toCoord (by norm_num : 2 ≤ 2), firstCoord_toCoord (by norm_num : 2 ≤ 2)] at h
  have h0 : toCoord (by norm_num : 2 ≤ 2) 0 (0 : CoordinateSpace 1) = 0 :=
    map_zero (coordEquiv (by norm_num : 2 ≤ 2))
  simpa [h0] using h

private lemma toCoord_sub_toCoord_zero (s t : ℝ) :
    toCoord (by norm_num : 2 ≤ 2) s (0 : CoordinateSpace 1) -
      toCoord (by norm_num : 2 ≤ 2) t (0 : CoordinateSpace 1) =
    toCoord (by norm_num : 2 ≤ 2) (s - t) (0 : CoordinateSpace 1) := by
  have h := map_sub (coordEquiv (by norm_num : 2 ≤ 2))
    (s, (0 : CoordinateSpace 1)) (t, (0 : CoordinateSpace 1))
  simpa [toCoord_def] using h.symm

/-- Literal cubic spline formula as printed in Section 4.1 (`(1290)-(1297)`), with
`q = ‖x‖ / (4h)` and `(1/4)(2 - q³)` on `1 ≤ q ≤ 2`. -/
def monaghanLiteralCubicSpline (h : ℝ) (x : CoordinateSpace 2) : ℝ :=
  let q := ‖x‖ / (4 * h)
  (10 / (7 * π * h ^ 2)) *
    if 0 ≤ q ∧ q ≤ 1 then 1 - (3 / 2 : ℝ) * q ^ 2 + (3 / 4 : ℝ) * q ^ 3
    else if 1 ≤ q ∧ q ≤ 2 then (1 / 4 : ℝ) * (2 - q ^ 3)
    else 0

@[simp]
lemma monaghanLiteralCubicSpline_apply (h : ℝ) (x : CoordinateSpace 2) :
    monaghanLiteralCubicSpline h x =
      (10 / (7 * π * h ^ 2)) *
        if 0 ≤ ‖x‖ / (4 * h) ∧ ‖x‖ / (4 * h) ≤ 1 then
          1 - (3 / 2 : ℝ) * (‖x‖ / (4 * h)) ^ 2 + (3 / 4 : ℝ) * (‖x‖ / (4 * h)) ^ 3
        else if 1 ≤ ‖x‖ / (4 * h) ∧ ‖x‖ / (4 * h) ≤ 2 then
          (1 / 4 : ℝ) * (2 - (‖x‖ / (4 * h)) ^ 3)
        else 0 := by
  unfold monaghanLiteralCubicSpline; rfl

lemma monaghanLiteralCubicSpline_def (h : ℝ) :
    monaghanLiteralCubicSpline h = fun x ↦
      (10 / (7 * π * h ^ 2)) *
        if 0 ≤ ‖x‖ / (4 * h) ∧ ‖x‖ / (4 * h) ≤ 1 then
          1 - (3 / 2 : ℝ) * (‖x‖ / (4 * h)) ^ 2 + (3 / 4 : ℝ) * (‖x‖ / (4 * h)) ^ 3
        else if 1 ≤ ‖x‖ / (4 * h) ∧ ‖x‖ / (4 * h) ≤ 2 then
          (1 / 4 : ℝ) * (2 - (‖x‖ / (4 * h)) ^ 3)
        else 0 := by
  ext x; exact monaghanLiteralCubicSpline_apply h x

/-- **Erratum counterexample for the literal cubic spline formula in Section 4.1**: for any
`h > 0`, `monaghanLiteralCubicSpline h` is strictly negative at `x₆ = (6h, 0)` (violating
positivity), is nonzero outside `closedBall 0 h` (`‖x₆‖ = 6h > h`), and is discontinuous at
`x₈ = (8h, 0)` (jumping from `-15 / (7π h²)` to `0`). -/
theorem erratum_cubic_spline_literal {h : ℝ} (hh : 0 < h) :
    let x₆ : CoordinateSpace 2 := toCoord (by norm_num : 2 ≤ 2) (6 * h) 0
    let x₈ : CoordinateSpace 2 := toCoord (by norm_num : 2 ≤ 2) (8 * h) 0
    monaghanLiteralCubicSpline h x₆ < 0 ∧
      (h < ‖x₆‖ ∧ monaghanLiteralCubicSpline h x₆ ≠ 0) ∧
      ¬ ContinuousAt (monaghanLiteralCubicSpline h) x₈ := by
  intro x₆ x₈
  have hpi : 0 < 7 * π * h ^ 2 := mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos hh)
  have hpref : 0 < 10 / (7 * π * h ^ 2) := div_pos (by norm_num) hpi
  have hx6_norm : ‖x₆‖ = 6 * h := by
    dsimp only [x₆]; rw [norm_toCoord_zero, abs_of_pos (by linarith)]
  have hq6 : ‖x₆‖ / (4 * h) = 3 / 2 := by
    rw [hx6_norm]; field_simp [hh.ne']; norm_num
  have hval6 : monaghanLiteralCubicSpline h x₆ = (10 / (7 * π * h ^ 2)) * (-11 / 32 : ℝ) := by
    rw [monaghanLiteralCubicSpline_apply, hq6]
    rw [ite_eq_right_iff.mpr (by intro h'; linarith [h'.2]),
      ite_eq_left_iff.mpr (by intro h'; exact False.elim (h' (by norm_num)))]
    norm_num
  have hneg6 : monaghanLiteralCubicSpline h x₆ < 0 := by
    rw [hval6]
    exact mul_neg_of_pos_of_neg hpref (by norm_num)
  have hx8_norm : ‖x₈‖ = 8 * h := by
    dsimp only [x₈]; rw [norm_toCoord_zero, abs_of_pos (by linarith)]
  have hq8 : ‖x₈‖ / (4 * h) = 2 := by
    rw [hx8_norm]; field_simp [hh.ne']; norm_num
  have hval8 : monaghanLiteralCubicSpline h x₈ = -(15 / (7 * π * h ^ 2)) := by
    rw [monaghanLiteralCubicSpline_apply, hq8]
    rw [ite_eq_right_iff.mpr (by intro h'; linarith [h'.2]),
      ite_eq_left_iff.mpr (by intro h'; exact False.elim (h' (by norm_num)))]
    ring
  refine ⟨hneg6, ⟨by linarith, hneg6.ne⟩, ?_⟩
  intro hcont
  let ε : ℝ := 1 / (7 * π * h ^ 2)
  have hε : 0 < ε := div_pos one_pos hpi
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let t : ℝ := min (δ / 2) h
  have ht0 : 0 < t := lt_min (half_pos hδ) hh
  let y : CoordinateSpace 2 := toCoord (by norm_num : 2 ≤ 2) (8 * h + t) 0
  have hy_dist : dist y x₈ < δ := by
    rw [dist_eq_norm]
    dsimp only [y, x₈]
    rw [toCoord_sub_toCoord_zero, show 8 * h + t - 8 * h = t by ring,
      norm_toCoord_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hy_norm : ‖y‖ = 8 * h + t := by
    dsimp only [y]; rw [norm_toCoord_zero, abs_of_pos (by linarith)]
  have hqy : 2 < ‖y‖ / (4 * h) := by
    rw [hy_norm, lt_div_iff₀ (by linarith)]
    linarith
  have hy_val : monaghanLiteralCubicSpline h y = 0 := by
    rw [monaghanLiteralCubicSpline_apply]
    split_ifs with h1 h2
    · exfalso; linarith [h1.2, hqy]
    · exfalso; linarith [h2.2, hqy]
    · rw [mul_zero]
  have hdiff := hdist hy_dist
  rw [Real.dist_eq, hy_val, hval8, zero_sub, neg_neg,
    abs_of_pos (div_pos (by norm_num) hpi)] at hdiff
  dsimp only [ε] at hdiff
  have hcontra : 15 / (7 * π * h ^ 2) - 1 / (7 * π * h ^ 2) = 14 / (7 * π * h ^ 2) := by ring
  linarith [div_pos (by norm_num : (0 : ℝ) < 14) hpi]

/-- Repaired radial cubic spline profile $\zeta(r)$ on $[0, +\infty)$, supported on $[0, 1]$ and
normalized so that $\int_{\mathbb{R}^2} \zeta(\|x\|)\, dx = 1$. -/
def cubicSplineBase (r : ℝ) : ℝ :=
  (40 / (7 * π)) * (2 * (max (1 - r) 0) ^ 3 - 8 * (max (1 / 2 - r) 0) ^ 3)

@[simp, grind =]
lemma cubicSplineBase_apply (r : ℝ) :
    cubicSplineBase r =
      (40 / (7 * π)) * (2 * (max (1 - r) 0) ^ 3 - 8 * (max (1 / 2 - r) 0) ^ 3) := by
  unfold cubicSplineBase; rfl

lemma cubicSplineBase_def :
    cubicSplineBase = fun r ↦
      (40 / (7 * π)) * (2 * (max (1 - r) 0) ^ 3 - 8 * (max (1 / 2 - r) 0) ^ 3) := by
  ext r; exact cubicSplineBase_apply r

/-- Repaired two-dimensional cubic spline kernel $\zeta^h(x) = h^{-2} \zeta(\|x\| / h)$ with
`q = 2‖x‖ / h`, supported on `closedBall 0 h`. -/
def cubicSplineKernel (h : ℝ) (x : CoordinateSpace 2) : ℝ :=
  scaledKernel 2 cubicSplineBase h x

@[simp, grind =]
lemma cubicSplineKernel_apply (h : ℝ) (x : CoordinateSpace 2) :
    cubicSplineKernel h x = scaledKernel 2 cubicSplineBase h x := by
  unfold cubicSplineKernel; rfl

lemma cubicSplineKernel_def (h : ℝ) :
    cubicSplineKernel h = scaledKernel 2 cubicSplineBase h := by
  ext x; exact cubicSplineKernel_apply h x

/-- Piecewise Monaghan cubic B-spline representation in terms of $q = 2r$. -/
lemma cubicSplineBase_piecewise (r : ℝ) :
    cubicSplineBase r =
      (40 / (7 * π)) *
        if 2 * r ≤ 1 then 1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3
        else if 2 * r ≤ 2 then (1 / 4 : ℝ) * (2 - 2 * r) ^ 3
        else 0 := by
  rw [cubicSplineBase_apply]
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Piecewise formula for `cubicSplineKernel h x` in terms of $q = 2\|x\| / h$ when `h > 0`. -/
lemma cubicSplineKernel_piecewise {h : ℝ} (hh : 0 < h) (x : CoordinateSpace 2) :
    let q := 2 * ‖x‖ / h
    cubicSplineKernel h x =
      (40 / (7 * π * h ^ 2)) *
        if q ≤ 1 then 1 - (3 / 2 : ℝ) * q ^ 2 + (3 / 4 : ℝ) * q ^ 3
        else if q ≤ 2 then (1 / 4 : ℝ) * (2 - q) ^ 3
        else 0 := by
  intro q
  rw [cubicSplineKernel_apply, scaledKernel_apply, cubicSplineBase_piecewise]
  have hq : 2 * (‖x‖ / h) = q := by dsimp only [q]; ring
  rw [hq]
  have hfac : h⁻¹ ^ 2 * (40 / (7 * π)) = 40 / (7 * π * h ^ 2) := by
    field_simp [hh.ne']
  rw [← mul_assoc, hfac]

lemma cubicSplineBase_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cubicSplineBase r := by
  rw [cubicSplineBase_piecewise]
  have hc : 0 ≤ 40 / (7 * π) := by positivity
  refine mul_nonneg hc ?_
  split_ifs with h1 h2
  · have hid : 1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3 =
        1 / 4 + (3 / 4) * (1 - 2 * r) * (1 + 2 * r * (1 - 2 * r)) := by ring
    rw [hid]
    have hp : 0 ≤ 1 - 2 * r := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * r) hp]
  · have hp : 0 ≤ 2 - 2 * r := by linarith
    positivity
  · exact le_rfl

lemma cubicSplineBase_pos_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < cubicSplineBase r := by
  rw [cubicSplineBase_piecewise]
  have hc : 0 < 40 / (7 * π) := by positivity
  refine mul_pos hc ?_
  split_ifs with h1 h2
  · have hid : 1 - (3 / 2 : ℝ) * (2 * r) ^ 2 + (3 / 4 : ℝ) * (2 * r) ^ 3 =
        1 / 4 + (3 / 4) * (1 - 2 * r) * (1 + 2 * r * (1 - 2 * r)) := by ring
    rw [hid]
    have hp : 0 ≤ 1 - 2 * r := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * r) hp]
  · have hp : 0 < 2 - 2 * r := by linarith
    positivity
  · linarith

lemma cubicSplineBase_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : cubicSplineBase r = 0 := by
  rw [cubicSplineBase_apply, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private def c2PlaneEquiv : ℂ ≃ₗᵢ[ℝ] CoordinateSpace 2 :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)

lemma integral_cubicSplineBase_eq_one :
    ∫ x : CoordinateSpace 2, cubicSplineBase ‖x‖ = 1 := by
  let eMeas : ℂ ≃ᵐ CoordinateSpace 2 :=
    c2PlaneEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hcomp : ∫ x : CoordinateSpace 2, cubicSplineBase ‖x‖ =
      ∫ z : ℂ, cubicSplineBase ‖z‖ := by
    have hmp : MeasurePreserving (⇑eMeas) volume volume := c2PlaneEquiv.measurePreserving
    rw [← hmp.integral_comp' (fun x : CoordinateSpace 2 ↦ cubicSplineBase ‖x‖)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change cubicSplineBase ‖c2PlaneEquiv z‖ = cubicSplineBase ‖z‖
    rw [c2PlaneEquiv.norm_map]
  have hset : ∫ z : ℂ, cubicSplineBase ‖z‖ =
      ∫ z in {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1}, cubicSplineBase ‖z‖ := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
    simp only [mem_ofPred_eq, sub_zero, norm_nonneg, true_and, not_le] at hz
    exact cubicSplineBase_eq_zero_of_one_le hz.le
  have hcont_r : Continuous cubicSplineBase := by
    rw [cubicSplineBase_def]
    fun_prop
  have hcont_c : Continuous (fun z : ℂ ↦ cubicSplineBase ‖z‖) :=
    hcont_r.comp continuous_norm
  have hpol := TauCeti.integral_annulus_eq_integral_circleMap
    (f := fun z : ℂ ↦ cubicSplineBase ‖z‖) (z₀ := 0) (a := 0) (b := 1)
    le_rfl zero_le_one hcont_c.continuousOn
  have htheta : ∀ r ∈ Icc (0 : ℝ) 1,
      r • (∫ θ in (-π)..π, cubicSplineBase ‖circleMap 0 r θ‖) =
        2 * π * r * cubicSplineBase r := by
    intro r hr
    have hconst : ∀ θ : ℝ, cubicSplineBase ‖circleMap 0 r θ‖ = cubicSplineBase r := fun θ ↦ by
      rw [norm_circleMap_zero, abs_of_nonneg hr.1]
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrad_congr :
      (∫ r in (0 : ℝ)..1, r • ∫ θ in (-π)..π, cubicSplineBase ‖circleMap 0 r θ‖) =
      ∫ r in (0 : ℝ)..1, 2 * π * r * cubicSplineBase r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    exact htheta r hr
  have hcont_int : Continuous (fun r : ℝ ↦ 2 * π * r * cubicSplineBase r) := by
    have : (fun r : ℝ ↦ 2 * π * r * cubicSplineBase r) =
        fun r : ℝ ↦ (2 * π) * r * cubicSplineBase r := rfl
    exact ((continuous_const.mul continuous_id).mul hcont_r)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := fun r : ℝ ↦ 2 * π * r * cubicSplineBase r) (a := 0) (b := 1 / 2) (c := 1)
    (hcont_int.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hcont_int.intervalIntegrable (μ := volume) (1 / 2) 1)
  have hpart1 :
      (∫ r in (0 : ℝ)..(1 / 2 : ℝ), 2 * π * r * cubicSplineBase r) = 11 / 14 := by
    have hfun : EqOn (fun r : ℝ ↦ 2 * π * r * cubicSplineBase r)
        (fun r : ℝ ↦ (80 / 7 : ℝ) * (r - 6 * r ^ 3 + 6 * r ^ 4)) (uIcc 0 (1 / 2)) := by
      intro r hr
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
      dsimp only
      rw [cubicSplineBase_piecewise,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith [hr.2])))]
      have hpi_ne : π ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
      ring
    rw [intervalIntegral.integral_congr hfun]
    let F1 : ℝ → ℝ := fun r ↦
      (80 / 7 : ℝ) * ((1 / 2 : ℝ) * r ^ 2 - (3 / 2 : ℝ) * r ^ 4 + (6 / 5 : ℝ) * r ^ 5)
    have hF1 : ∀ r ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt F1 ((80 / 7 : ℝ) * (r - 6 * r ^ 3 + 6 * r ^ 4)) r := by
      intro r _
      have hd := ((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 4 r).const_mul (3 / 2 : ℝ))).add
        ((hasDerivAt_pow 5 r).const_mul (6 / 5 : ℝ))).const_mul (80 / 7 : ℝ)
      exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F1]
    norm_num
  have hpart2 :
      (∫ r in (1 / 2 : ℝ)..1, 2 * π * r * cubicSplineBase r) = 3 / 14 := by
    have hfun : EqOn (fun r : ℝ ↦ 2 * π * r * cubicSplineBase r)
        (fun r : ℝ ↦ (160 / 7 : ℝ) * (r - 3 * r ^ 2 + 3 * r ^ 3 - r ^ 4))
        (uIcc (1 / 2) 1) := by
      intro r hr
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
      by_cases hr_half : r = 1 / 2
      · subst hr_half
        dsimp only
        rw [cubicSplineBase_piecewise]
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
        field_simp [Real.pi_ne_zero]
        norm_num
      · have hgt : 1 < 2 * r := by
          have : 1 / 2 < r := lt_of_le_of_ne hr.1 (Ne.symm hr_half)
          linarith
        dsimp only
        rw [cubicSplineBase_piecewise]
        split_ifs with h1 h2
        · exfalso; linarith
        · have hpi_ne : π ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
          ring
        · exfalso; linarith [hr.2]
    rw [intervalIntegral.integral_congr hfun]
    let F2 : ℝ → ℝ := fun r ↦
      (160 / 7 : ℝ) * ((1 / 2 : ℝ) * r ^ 2 - r ^ 3 + (3 / 4 : ℝ) * r ^ 4 - (1 / 5 : ℝ) * r ^ 5)
    have hF2 : ∀ r ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt F2 ((160 / 7 : ℝ) * (r - 3 * r ^ 2 + 3 * r ^ 3 - r ^ 4)) r := by
      intro r _
      have hd := (((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).sub
        (hasDerivAt_pow 3 r)).add
        ((hasDerivAt_pow 4 r).const_mul (3 / 4 : ℝ))).sub
        ((hasDerivAt_pow 5 r).const_mul (1 / 5 : ℝ))).const_mul (160 / 7 : ℝ)
      exact hd.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [F2]
    norm_num
  rw [hcomp, hset, hpol, hrad_congr, ← hsplit, hpart1, hpart2]
  norm_num

theorem isRadialKernel_cubicSplineBase : IsRadialKernel 2 cubicSplineBase where
  nonneg := fun _ hr ↦ cubicSplineBase_nonneg hr
  support_unit := fun _ hr ↦ cubicSplineBase_eq_zero_of_one_le hr.le
  integral_eq_one := integral_cubicSplineBase_eq_one

private lemma contDiff_max_sub_cube (c : ℝ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ (max (c - r) 0) ^ 3) := by
  let f : ℝ → ℝ := fun r ↦ (max (c - r) 0) ^ 3
  let f' : ℝ → ℝ := fun r ↦ -3 * (max (c - r) 0) ^ 2
  let f'' : ℝ → ℝ := fun r ↦ 6 * max (c - r) 0
  have hf_left : ∀ r ≤ c, HasDerivWithinAt f (f' r) (Iic c) r := by
    intro r hr
    have heq : EqOn f (fun s ↦ (c - s) ^ 3) (Iic c) := fun s hs ↦ by
      dsimp only [f]; rw [max_eq_left (sub_nonneg.mpr hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ (c - s) ^ 3) (f' r) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c - s) (-1) r := (hasDerivAt_id' r).const_sub c
      have h2 := (hasDerivAt_pow 3 (c - r)).comp r h1
      refine h2.congr_deriv ?_
      dsimp only [f']; rw [max_eq_left (sub_nonneg.mpr hr)]; ring
    exact hd.hasDerivWithinAt.congr heq (heq hr)
  have hf_right : ∀ r ≥ c, HasDerivWithinAt f (f' r) (Ici c) r := by
    intro r hr
    have heq : EqOn f (fun _ ↦ (0 : ℝ)) (Ici c) := fun s hs ↦ by
      dsimp only [f]; rw [max_eq_right (sub_nonpos.mpr hs)]; norm_num
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (f' r) r := by
      dsimp only [f']; rw [max_eq_right (sub_nonpos.mpr hr)]
      simpa using hasDerivAt_const r (0 : ℝ)
    exact hd.hasDerivWithinAt.congr heq (heq hr)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (f' r) r := by
    intro r
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · exact (hf_left r hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · have hun := (hf_left r le_rfl).union (hf_right r le_rfl)
      rw [Iic_union_Ici] at hun
      exact hasDerivWithinAt_univ.mp hun
    · exact (hf_right r hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hf'_left : ∀ r ≤ c, HasDerivWithinAt f' (f'' r) (Iic c) r := by
    intro r hr
    have heq : EqOn f' (fun s ↦ -3 * (c - s) ^ 2) (Iic c) := fun s hs ↦ by
      dsimp only [f']; rw [max_eq_left (sub_nonneg.mpr hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ -3 * (c - s) ^ 2) (f'' r) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c - s) (-1) r := (hasDerivAt_id' r).const_sub c
      have h2 := ((hasDerivAt_pow 2 (c - r)).comp r h1).const_mul (-3 : ℝ)
      refine h2.congr_deriv ?_
      dsimp only [f'']; rw [max_eq_left (sub_nonneg.mpr hr)]; ring
    exact hd.hasDerivWithinAt.congr heq (heq hr)
  have hf'_right : ∀ r ≥ c, HasDerivWithinAt f' (f'' r) (Ici c) r := by
    intro r hr
    have heq : EqOn f' (fun _ ↦ (0 : ℝ)) (Ici c) := fun s hs ↦ by
      dsimp only [f']; rw [max_eq_right (sub_nonpos.mpr hs)]; norm_num
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (f'' r) r := by
      dsimp only [f'']; rw [max_eq_right (sub_nonpos.mpr hr)]
      simpa using hasDerivAt_const r (0 : ℝ)
    exact hd.hasDerivWithinAt.congr heq (heq hr)
  have hf'_deriv : ∀ r : ℝ, HasDerivAt f' (f'' r) r := by
    intro r
    rcases lt_trichotomy r c with hlt | rfl | hgt
    · exact (hf'_left r hlt.le).hasDerivAt (Iic_mem_nhds hlt)
    · have hun := (hf'_left r le_rfl).union (hf'_right r le_rfl)
      rw [Iic_union_Ici] at hun
      exact hasDerivWithinAt_univ.mp hun
    · exact (hf'_right r hgt.le).hasDerivAt (Ici_mem_nhds hgt)
  have hf''_cont : Continuous f'' := by
    dsimp only [f'']; fun_prop
  have hf'_cd : ContDiff ℝ 1 f' := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hf'_deriv r).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv f' = f'' from funext fun r ↦ (hf'_deriv r).deriv]
    exact contDiff_zero.mpr hf''_cont
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hf_deriv r).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv f = f' from funext fun r ↦ (hf_deriv r).deriv]
  exact hf'_cd

theorem contDiff_cubicSplineBase : ContDiff ℝ 2 cubicSplineBase := by
  rw [cubicSplineBase_def]
  exact contDiff_const.mul
    ((contDiff_const.mul (contDiff_max_sub_cube 1)).sub
      (contDiff_const.mul (contDiff_max_sub_cube (1 / 2))))

theorem contDiff_cubicSplineBase_norm :
    ContDiff ℝ 2 (fun x : CoordinateSpace 2 ↦ cubicSplineBase ‖x‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h_inner : ContDiff ℝ 2 (fun y : CoordinateSpace 2 ↦
        (40 / (7 * π)) * (1 - 6 * ‖y‖ ^ 2 + 6 * ‖y‖ ^ (3 : ℝ))) := by
      have h2 : ContDiff ℝ 2 (fun y : CoordinateSpace 2 ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
      have h3 : ContDiff ℝ 2 (fun y : CoordinateSpace 2 ↦ ‖y‖ ^ (3 : ℝ)) :=
        TauCeti.contDiff_norm_rpow_of_lt (k := 2) (p := 3) (by norm_num)
      exact contDiff_const.mul
        ((contDiff_const.sub (contDiff_const.mul h2)).add (contDiff_const.mul h3))
    refine h_inner.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : CoordinateSpace 2) (by norm_num : (0 : ℝ) < 1 / 2)]
      with y hy
    rw [mem_ball_zero_iff] at hy
    rw [cubicSplineBase_piecewise,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith)))]
    have hr3 : ‖y‖ ^ (3 : ℝ) = ‖y‖ ^ (3 : ℕ) := Real.rpow_natCast ‖y‖ 3
    rw [hr3]
    ring
  · exact contDiff_cubicSplineBase.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem contDiff_cubicSplineKernel {h : ℝ} (hh : 0 < h) :
    ContDiff ℝ 2 (cubicSplineKernel h) := by
  have heq : cubicSplineKernel h = fun x : CoordinateSpace 2 ↦
      h⁻¹ ^ 2 * cubicSplineBase ‖h⁻¹ • x‖ := by
    ext x
    rw [cubicSplineKernel_apply, scaledKernel_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_eq_div]
  rw [heq]
  exact contDiff_const.mul (contDiff_cubicSplineBase_norm.comp (contDiff_id.const_smul h⁻¹))

lemma hasCompactSupport_cubicSplineKernel {h : ℝ} (hh : 0 < h) :
    HasCompactSupport (cubicSplineKernel h) := by
  rw [cubicSplineKernel_def]
  exact hasCompactSupport_scaledKernel isRadialKernel_cubicSplineBase hh

lemma cubicSplineKernel_pos_of_norm_lt {h : ℝ} (hh : 0 < h) {x : CoordinateSpace 2}
    (hx : ‖x‖ < h) : 0 < cubicSplineKernel h x := by
  rw [cubicSplineKernel_apply, scaledKernel_apply]
  exact mul_pos (pow_pos (inv_pos.mpr hh) 2)
    (cubicSplineBase_pos_of_lt_one (div_nonneg (norm_nonneg x) hh.le) ((div_lt_one hh).mpr hx))

end CubicSplineKernel

end Papers.arxiv_2511_08774
