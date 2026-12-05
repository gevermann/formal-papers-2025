module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2508_03554.SpiralBoundaryBridge

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.Complex.Wirtinger.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Distributional Curl on Prandtl Spirals, Weyl Bridge, and Conformal Green–Jacobian Identities

This module formalizes strip boundary trace projections, jump/matching reductions, the origin
decay bridge, canonical one-dimensional Hausdorff-measure (`μH[1]`) distributional curl equations
for single and multi-branch Prandtl logarithmic spirals, the arc-length integral identity along
`spiralCurve`, Weyl's lemma on the spiral complement and conformal vertical strip, and conformal
Jacobian and Green–Cauchy rectangle integral identities under standard Lean axioms.

## Source correspondence

In `Prandtl_conformal_508.tex` (arXiv:2508.03554v1):

* Section 1 (`\eqref{decay}`, `\eqref{skoki-nor}`, `\eqref{skoki-tan}`) & Section 3.1
  (`\eqref{eq-bound-1a}`–`\eqref{v-decay}`): `IsWeakSingleSpiralCurl`,
  `single_strip_trace_projections`, `single_strip_boundary_eqs_of_jump_matching`,
  `differentiableOn_conj_of_weakDivCurl_single`, `uniform_decay_stripTransformVel_single`.
* Section 6 (`\eqref{eq-bound-11}`–`\eqref{v-decay-2}`): `IsWeakMultiSpiralCurl`,
  `multi_strip_trace_projections`, `multi_strip_boundary_eqs_of_jump_matching`,
  `differentiableOn_conj_of_weakDivCurl_multi`, `uniform_decay_stripTransformVel_multi`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval ENNReal

namespace Papers.arxiv_2508_03554

noncomputable section

/-! ### Strip boundary trace projections, jump/matching reductions, and origin decay bridge -/

private lemma stripToSpiralMap_ne_zero' (a : ℝ) (ζ : ℂ) : stripToSpiralMap a ζ ≠ 0 := by
  rw [stripToSpiralMap_def]; exact Complex.exp_ne_zero _

private lemma neg_ofReal_add_mul_I_re (x y : ℝ) :
    (-(x : ℂ) + (y : ℂ) * Complex.I).re = -x := by
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma neg_ofReal_add_mul_I_im (x y : ℝ) :
    (-(x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma re_add_a_mul_im_add_spiralPeriod (a y : ℝ) :
    ((y : ℂ) * Complex.I + spiralPeriod a).re + a * ((y : ℂ) * Complex.I + spiralPeriod a).im =
      a * y := by
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, spiralPeriod_re, spiralPeriod_im,
    spiralStripWidth_def]
  field_simp; ring

private lemma line_pt_re_add_a_im (a θₘ y : ℝ) :
    (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).re +
      a * (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I).im =
      -(a * θₘ / (1 + a ^ 2)) + a * y := by
  rw [neg_ofReal_add_mul_I_re, neg_ofReal_add_mul_I_im]

/-- Strip boundary trace projections on `i y` and `i y + spiralPeriod a`. -/
theorem single_strip_trace_projections {a : ℝ} {R : Set ℂ} {w W : ℂ → ℂ} (y : ℝ)
    (hWL : W ((y : ℂ) * Complex.I) =
      spiralLeftLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ((y : ℂ) * Complex.I)))
    (hWR : W ((y : ℂ) * Complex.I + spiralPeriod a) =
      spiralRightLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ((y : ℂ) * Complex.I + spiralPeriod a))) :
    (W ((y : ℂ) * Complex.I)).re =
        Real.exp (a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪spiralLeftLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)),
            spiralUnitNormal a (stripToSpiralMap a ((y : ℂ) * Complex.I))⟫_ℝ ∧
      (W ((y : ℂ) * Complex.I)).im =
        Real.exp (a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪spiralLeftLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)),
            spiralUnitTangent a (stripToSpiralMap a ((y : ℂ) * Complex.I))⟫_ℝ ∧
      (W ((y : ℂ) * Complex.I + spiralPeriod a)).re =
        Real.exp (a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪spiralRightLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)),
            spiralUnitNormal a (stripToSpiralMap a ((y : ℂ) * Complex.I))⟫_ℝ ∧
      (W ((y : ℂ) * Complex.I + spiralPeriod a)).im =
        Real.exp (a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪spiralRightLim a R w (stripToSpiralMap a ((y : ℂ) * Complex.I)),
            spiralUnitTangent a (stripToSpiralMap a ((y : ℂ) * Complex.I))⟫_ℝ := by
  have hiy : ((y : ℂ) * Complex.I).re + a * ((y : ℂ) * Complex.I).im = a * y := by simp
  rw [hWL, hWR, mul_conj_deriv_stripToSpiralMap, mul_conj_deriv_stripToSpiralMap, hiy,
    re_add_a_mul_im_add_spiralPeriod, stripToSpiralMap_add_period]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_add, mul_one, sub_self, and_self]

/-- Strip boundary trace projections on a vertical line `Re ζ = -a θₘ / (1 + a^2)`. -/
theorem multi_strip_trace_projections {a θₘ : ℝ} {v : ℂ} (y : ℝ) :
    let ζ : ℂ := -((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
    (v * starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)).re =
        Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪v, spiralUnitNormal a (stripToSpiralMap a ζ)⟫_ℝ ∧
      (v * starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)).im =
        Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) * Real.sqrt (1 + a ^ 2) *
          ⟪v, spiralUnitTangent a (stripToSpiralMap a ζ)⟫_ℝ := by
  intro ζ
  rw [mul_conj_deriv_stripToSpiralMap, line_pt_re_add_a_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_add, mul_one, sub_self, and_self]

private lemma line_velocity_matching_re (a μ θₘ y : ℝ) {v : ℂ}
    (hmatch : ⟪v - (μ : ℂ) * stripToSpiralMap a
      (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I),
      spiralUnitNormal a (stripToSpiralMap a
        (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))⟫_ℝ = 0) :
    (v * starRingEnd ℂ (deriv (stripToSpiralMap a)
      (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))).re =
      μ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))) := by
  have hsqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  rw [(multi_strip_trace_projections y).1]
  rw [inner_sub_left, sub_eq_zero] at hmatch
  rw [hmatch, inner_mul_spiralUnitNormal a μ (stripToSpiralMap_ne_zero' a _),
    norm_stripToSpiralMap, line_pt_re_add_a_im]
  calc Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) * Real.sqrt (1 + a ^ 2) *
          (μ * Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) / Real.sqrt (1 + a ^ 2))
      = μ * (Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) *
          Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y)) := by field_simp [hsqrt]
    _ = μ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))) := by
          rw [← Real.exp_add]; congr 2; field_simp; ring

private lemma line_tangential_jump_im (a gₘ θₘ y : ℝ) {vR vL : ℂ}
    (hjump : ⟪vR - vL, spiralUnitTangent a (stripToSpiralMap a
      (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))⟫_ℝ =
      spiralVorticityDensity a gₘ (stripToSpiralMap a
        (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :
    (vR * starRingEnd ℂ (deriv (stripToSpiralMap a)
      (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))).im -
      (vL * starRingEnd ℂ (deriv (stripToSpiralMap a)
        (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I))).im =
      2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))) := by
  have hsqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← Complex.sub_im, ← sub_mul, (multi_strip_trace_projections y).2, hjump,
    spiralVorticityDensity_def, norm_stripToSpiralMap, line_pt_re_add_a_im]
  calc Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) * Real.sqrt (1 + a ^ 2) *
          (2 * a * gₘ / Real.sqrt (1 + a ^ 2) * Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y))
      = 2 * a * gₘ * (Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y) *
          Real.exp (-(a * θₘ / (1 + a ^ 2)) + a * y)) := by field_simp [hsqrt]
    _ = 2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))) := by
          rw [← Real.exp_add]; congr 2; ring

private lemma neg_stripWidth_add_im_eq_add_period (a t : ℝ) :
    -(spiralStripWidth a : ℂ) + ((t + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + spiralPeriod a := by
  rw [spiralPeriod_def]; push_cast; ring

/-- Periodicity of `deriv (stripToSpiralMap a)` under translation by `spiralPeriod a`. -/
theorem deriv_stripToSpiralMap_add_period (a : ℝ) (ζ : ℂ) :
    deriv (stripToSpiralMap a) (ζ + spiralPeriod a) = deriv (stripToSpiralMap a) ζ := by
  rw [deriv_stripToSpiralMap, deriv_stripToSpiralMap, stripToSpiralMap_add_period]

/-- Reduction of single-spiral tangential jump and velocity matching to the non-local boundary
conditions on `closure (singleStrip a)`. -/
theorem single_strip_boundary_eqs_of_jump_matching {a μ g : ℝ} {w W : ℂ → ℂ}
    (htan : HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a) w)
    (hvel : IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w)
    (hW : ∀ y : ℝ,
      W ((y : ℂ) * Complex.I) =
        spiralLeftLim a (singleSpiralComplement a) w
            (stripToSpiralMap a ((y : ℂ) * Complex.I)) *
          starRingEnd ℂ (deriv (stripToSpiralMap a) ((y : ℂ) * Complex.I)) ∧
      W ((y : ℂ) * Complex.I + spiralPeriod a) =
        spiralRightLim a (singleSpiralComplement a) w
            (stripToSpiralMap a ((y : ℂ) * Complex.I)) *
          starRingEnd ℂ (deriv (stripToSpiralMap a) ((y : ℂ) * Complex.I + spiralPeriod a))) :
    ∀ y : ℝ,
      (W ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
      (W (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) ∧
      (W (-(spiralStripWidth a : ℂ) +
          ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
        (W ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y) := by
  intro y
  have hz_mem : ∀ t : ℝ, stripToSpiralMap a ((t : ℂ) * Complex.I) ∈ singleSpiral a := fun t ↦ by
    rw [← stripToSpiralMap_rightEdge]; exact ⟨(t : ℂ) * Complex.I, by simp, rfl⟩
  have hzero_pt : ∀ t : ℝ, -((a * 0 / (1 + a ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I =
      (t : ℂ) * Complex.I := fun t ↦ by simp
  refine ⟨?_, ?_, ?_⟩
  · have hm := line_velocity_matching_re a μ 0 y (by rw [hzero_pt]; exact (hvel _ (hz_mem y)).1)
    rw [hzero_pt, zero_div, sub_zero] at hm; rwa [(hW y).1]
  · set y' : ℝ := y - 2 * Real.pi / (1 + a ^ 2)
    have hpt : -(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I =
        (y' : ℂ) * Complex.I + spiralPeriod a := by
      have h := neg_stripWidth_add_im_eq_add_period a y'; rwa [sub_add_cancel] at h
    have hm := line_velocity_matching_re a μ 0 y' (by rw [hzero_pt]; exact (hvel _ (hz_mem y')).2)
    rw [hzero_pt, zero_div, sub_zero] at hm
    rw [hpt, (hW y').2, deriv_stripToSpiralMap_add_period, hm]
  · have hj := line_tangential_jump_im a g 0 y (by rw [hzero_pt]; exact htan _ (hz_mem y))
    rw [hzero_pt, zero_div, sub_zero] at hj
    rw [neg_stripWidth_add_im_eq_add_period, (hW y).2, (hW y).1,
      deriv_stripToSpiralMap_add_period, hj]

/-- Reduction of multi-spiral tangential jumps and velocity matching to the interior jump and
outer boundary conditions on `closure (multiSubStrip a θ m)`. -/
theorem multi_strip_boundary_eqs_of_jump_matching {a μ : ℝ} {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) {w : ℂ → ℂ} {W : Fin M → ℂ → ℂ}
    (htan : ∀ m : Fin M, HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
      (Set.range (spiralCurve a (θ m))) w)
    (hvel : IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hWL : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ m.val →
      W m ζ = spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ))
    (hWR : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ (m.val + 1) →
      W m ζ = spiralRightLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)) :
    (∀ (m : Fin M) (hm : 0 < m.val) (y : ℝ),
      let mPrev : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm zero_lt_one) m.isLt⟩
      let ζ : ℂ := -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      (W mPrev ζ).re = μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) ∧
        (W m ζ).re = μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) ∧
        (W mPrev ζ).im - (W m ζ).im = 2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2)))) ∧
    (∀ y : ℝ,
      let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      (W ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y) ∧
        (W mLast (-(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I)).re =
          μ * Real.exp (2 * a * (y - 2 * Real.pi / (1 + a ^ 2))) ∧
        (W mLast (-(spiralStripWidth a : ℂ) +
            ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I)).im -
          (W ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im = 2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y)) := by
  have hz_mem : ∀ (m : Fin M) (t : ℝ),
      stripToSpiralMap a (-((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈
        Set.range (spiralCurve a (θ m)) := fun m t ↦ by
    rw [← stripToSpiralMap_stripLine]
    exact ⟨_, by rw [mem_stripLine_iff, neg_ofReal_add_mul_I_re], rfl⟩
  refine ⟨fun m hm y ↦ ?_, fun y ↦ ?_⟩
  · intro mPrev ζ
    have hre_m : ζ.re = stripAxisBound a θ m.val := by
      rw [stripAxisBound_of_lt a θ m.isLt]; exact neg_ofReal_add_mul_I_re _ _
    have hre_prev : ζ.re = stripAxisBound a θ (mPrev.val + 1) := by
      change ζ.re = stripAxisBound a θ (m.val - 1 + 1); rwa [Nat.sub_add_cancel hm]
    have hzm : stripToSpiralMap a ζ ∈ multiSpiral a θ :=
      mem_multiSpiral_iff.mpr ⟨m, hz_mem m y⟩
    rw [hWR mPrev ζ hre_prev, hWL m ζ hre_m]
    exact ⟨line_velocity_matching_re a μ (θ m) y (hvel _ hzm).2,
      line_velocity_matching_re a μ (θ m) y (hvel _ hzm).1,
      line_tangential_jump_im a (g m) (θ m) y (htan m _ (hz_mem m y))⟩
  · intro mLast
    have hzero_pt : ∀ t : ℝ, -((a * 0 / (1 + a ^ 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I =
        (t : ℂ) * Complex.I := fun t ↦ by simp
    have hz0 : ∀ t : ℝ, stripToSpiralMap a ((t : ℂ) * Complex.I) ∈
        Set.range (spiralCurve a (θ ⟨0, hM⟩)) := fun t ↦ by simpa [hθ₀] using hz_mem ⟨0, hM⟩ t
    have hre0 : ∀ t : ℝ, ((t : ℂ) * Complex.I).re = stripAxisBound a θ (⟨0, hM⟩ : Fin M).val :=
      fun t ↦ by rw [stripAxisBound_of_lt a θ hM, hθ₀]; simp
    have hreM : ∀ t : ℝ, ((t : ℂ) * Complex.I + spiralPeriod a).re =
        stripAxisBound a θ (mLast.val + 1) := fun t ↦ by
      change ((t : ℂ) * Complex.I + spiralPeriod a).re = stripAxisBound a θ (M - 1 + 1)
      rw [Nat.sub_add_cancel hM, stripAxisBound_of_le a θ le_rfl]; simp
    refine ⟨?_, ?_, ?_⟩
    · have hm := line_velocity_matching_re a μ 0 y (by
        rw [hzero_pt]; exact (hvel _ (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, hz0 y⟩)).1)
      rw [hzero_pt, zero_div, sub_zero] at hm; rwa [hWL ⟨0, hM⟩ _ (hre0 y)]
    · set y' : ℝ := y - 2 * Real.pi / (1 + a ^ 2)
      have hpt : -(spiralStripWidth a : ℂ) + (y : ℂ) * Complex.I =
          (y' : ℂ) * Complex.I + spiralPeriod a := by
        have h := neg_stripWidth_add_im_eq_add_period a y'; rwa [sub_add_cancel] at h
      have hm := line_velocity_matching_re a μ 0 y' (by
        rw [hzero_pt]; exact (hvel _ (mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, hz0 y'⟩)).2)
      rw [hzero_pt, zero_div, sub_zero] at hm
      rw [hpt, hWR mLast _ (hreM y'), stripToSpiralMap_add_period,
        deriv_stripToSpiralMap_add_period, hm]
    · have hj := line_tangential_jump_im a (g ⟨0, hM⟩) 0 y (by
        rw [hzero_pt]; exact htan ⟨0, hM⟩ _ (hz0 y))
      rw [hzero_pt, zero_div, sub_zero] at hj
      rw [neg_stripWidth_add_im_eq_add_period, hWR mLast _ (hreM y), hWL ⟨0, hM⟩ _ (hre0 y),
        stripToSpiralMap_add_period, deriv_stripToSpiralMap_add_period, hj]

private lemma uniform_decay_stripTransformVel_aux {a : ℝ} (ha : 0 < a) {S R : Set ℂ}
    (hS_sub : S ⊆ singleStrip a) (hmaps : MapsTo (stripToSpiralMap a) S R) {w : ℂ → ℂ}
    (hw : w =O[𝓝[R] 0] id) :
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ S, z.im ≤ Y →
      ‖stripTransformVel a w z * Real.exp (-a * z.im)‖ < ε) ∧
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ S, z.im ≤ Y → ‖stripTransformVel a w z‖ < ε) := by
  rcases hw.exists_pos with ⟨C, hC_pos, hCw⟩
  rw [Asymptotics.isBigOWith_iff] at hCw
  rcases Metric.mem_nhdsWithin_iff.mp hCw with ⟨δ, hδ_pos, hball⟩
  set K : ℝ := C * Real.sqrt (1 + a ^ 2)
  have hK_pos : 0 < K := mul_pos hC_pos (Real.sqrt_pos.mpr (by positivity))
  have hex_Y : ∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ S, z.im ≤ Y →
      ‖stripTransformVel a w z‖ < ε ∧
      ‖stripTransformVel a w z * Real.exp (-a * z.im)‖ < ε := fun ε hε ↦ by
    set η : ℝ := min 1 (min (δ / 2) (ε / (2 * K)))
    have hη : 0 < η :=
      lt_min zero_lt_one (lt_min (half_pos hδ_pos) (div_pos hε (mul_pos two_pos hK_pos)))
    refine ⟨Real.log η / a, fun z hz him ↦ ?_⟩
    have hexp_le : Real.exp (a * z.im) ≤ η := by
      rw [← Real.exp_log hη]; apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left him ha.le
      rwa [mul_div_cancel₀ _ ha.ne'] at hm
    have him0 : z.im ≤ 0 := by
      have ha_im := Real.exp_le_one_iff.mp (hexp_le.trans (min_le_left _ _))
      nlinarith
    have hz_re : z.re < 0 := (mem_singleStrip_iff.mp (hS_sub hz)).2
    set u := stripToSpiralMap a z
    have hu_norm : ‖u‖ < Real.exp (a * z.im) := by
      rw [norm_stripToSpiralMap]; exact Real.exp_lt_exp.mpr (by linarith)
    have hexp_δ : Real.exp (a * z.im) < δ :=
      lt_of_le_of_lt hexp_le
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_pos))
    have hwu : ‖w u‖ ≤ C * ‖u‖ := by
      have hb := hball ⟨by rw [mem_ball_zero_iff]; exact hu_norm.trans hexp_δ, hmaps hz⟩
      simpa only [mem_ofPred_eq, id_eq] using hb
    have hd_norm : ‖starRingEnd ℂ (deriv (stripToSpiralMap a) z)‖ =
        Real.sqrt (1 + a ^ 2) * ‖u‖ := by
      rw [Complex.norm_conj, deriv_stripToSpiralMap, norm_mul]
      congr 1
      rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
    have h1 : ‖stripTransformVel a w z‖ ≤ K * Real.exp (2 * a * z.im) := by
      rw [stripTransformVel_def, norm_mul, hd_norm]
      calc ‖w u‖ * (Real.sqrt (1 + a ^ 2) * ‖u‖)
          ≤ (C * ‖u‖) * (Real.sqrt (1 + a ^ 2) * ‖u‖) :=
            mul_le_mul_of_nonneg_right hwu (by positivity)
        _ = K * (‖u‖ * ‖u‖) := by dsimp [K]; ring
        _ ≤ K * (Real.exp (a * z.im) * Real.exp (a * z.im)) :=
            mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) hu_norm.le) hK_pos.le
        _ = K * Real.exp (2 * a * z.im) := by rw [← Real.exp_add]; congr 2; ring
    have he2 : Real.exp (2 * a * z.im) ≤ Real.exp (a * z.im) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hKη : K * Real.exp (a * z.im) < ε := by
      calc K * Real.exp (a * z.im)
          ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left
            (hexp_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hK_pos.le
        _ = ε / 2 := by field_simp [hK_pos.ne']
        _ < ε := half_lt_self hε
    refine ⟨(h1.trans (mul_le_mul_of_nonneg_left he2 hK_pos.le)).trans_lt hKη, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc ‖stripTransformVel a w z‖ * Real.exp (-a * z.im)
        ≤ K * Real.exp (2 * a * z.im) * Real.exp (-a * z.im) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = K * Real.exp (a * z.im) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ < ε := hKη
  exact ⟨fun ε hε ↦ let ⟨Y, hY⟩ := hex_Y ε hε; ⟨Y, fun z hz him ↦ (hY z hz him).2⟩,
    fun ε hε ↦ let ⟨Y, hY⟩ := hex_Y ε hε; ⟨Y, fun z hz him ↦ (hY z hz him).1⟩⟩

/-- Uniform lower-infinity decay of `stripTransformVel a w` on `singleStrip a` from
`w =O[𝓝[singleSpiralComplement a] 0] id`. -/
theorem uniform_decay_stripTransformVel_single {a : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hw : w =O[𝓝[singleSpiralComplement a] 0] id) :
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ singleStrip a, z.im ≤ Y →
      ‖stripTransformVel a w z * Real.exp (-a * z.im)‖ < ε) ∧
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ singleStrip a, z.im ≤ Y → ‖stripTransformVel a w z‖ < ε) :=
  uniform_decay_stripTransformVel_aux ha Subset.rfl
    (fun _ hz ↦ stripToSpiralMap_mem_singleSpiralComplement ha hz) hw

/-- Uniform lower-infinity decay of `stripTransformVel a w` on `multiStrip a θ` from
`w =O[𝓝[multiSpiralComplement a θ] 0] id`. -/
theorem uniform_decay_stripTransformVel_multi {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) {w : ℂ → ℂ}
    (hw : w =O[𝓝[multiSpiralComplement a θ] 0] id) :
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y →
      ‖stripTransformVel a w z * Real.exp (-a * z.im)‖ < ε) ∧
    (∀ ε > 0, ∃ Y : ℝ, ∀ z ∈ multiStrip a θ, z.im ≤ Y → ‖stripTransformVel a w z‖ < ε) :=
  uniform_decay_stripTransformVel_aux ha (fun _ hz ↦ (mem_multiStrip_iff.mp hz).1)
    (bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range).mapsTo hw

/-! ### Canonical Hausdorff `μH[1]` distributional curl and arc-length integral identity -/

/-- Distributional planar curl equation `curl w = γ(z) dμH[1]|_{singleSpiral a}` on `ℂ`. -/
def IsWeakSingleSpiralCurl (a g : ℝ) (w : ℂ → ℂ) : Prop :=
  LocallyIntegrable w volume ∧
    ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
        ∫ z in singleSpiral a, (φ : ℂ → ℝ) z * spiralVorticityDensity a g z ∂μH[1]

theorem isWeakSingleSpiralCurl_def (a g : ℝ) (w : ℂ → ℂ) :
    IsWeakSingleSpiralCurl a g w ↔
      LocallyIntegrable w volume ∧
        ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
          ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
            ∫ z in singleSpiral a, (φ : ℂ → ℝ) z * spiralVorticityDensity a g z ∂μH[1] := Iff.rfl

/-- Distributional planar curl equation for an `M`-branch logarithmic spiral vortex sheet. -/
def IsWeakMultiSpiralCurl (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (w : ℂ → ℂ) : Prop :=
  LocallyIntegrable w volume ∧
    ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
        ∑ k : Fin M, ∫ z in Set.range (spiralCurve a (θ k)),
          (φ : ℂ → ℝ) z * spiralVorticityDensity a (g k) z ∂μH[1]

theorem isWeakMultiSpiralCurl_def (a : ℝ) {M : ℕ} (θ g : Fin M → ℝ) (w : ℂ → ℂ) :
    IsWeakMultiSpiralCurl a θ g w ↔
      LocallyIntegrable w volume ∧
        ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
          ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume =
            ∑ k : Fin M, ∫ z in Set.range (spiralCurve a (θ k)),
              (φ : ℂ → ℝ) z * spiralVorticityDensity a (g k) z ∂μH[1] := Iff.rfl

/-- Specialization of `multiSpiral` at `M = 1` and angle `0` recovers `singleSpiral a`. -/
@[simp]
theorem multiSpiral_fin_one_zero (a : ℝ) :
    multiSpiral a (fun _ : Fin 1 ↦ (0 : ℝ)) = singleSpiral a := by
  ext z; simp [mem_multiSpiral_iff, spiralCurve_zero, singleSpiral_def]

/-- Specialization of `multiSpiralComplement` at `M = 1` and angle `0` recovers
`singleSpiralComplement a`. -/
@[simp]
theorem multiSpiralComplement_fin_one_zero (a : ℝ) :
    multiSpiralComplement a (fun _ : Fin 1 ↦ (0 : ℝ)) = singleSpiralComplement a := by
  ext z; simp [multiSpiralComplement_def, singleSpiralComplement_def]

/-- Equivalence between `IsWeakSingleSpiralCurl` and `IsWeakMultiSpiralCurl` at `M = 1`. -/
theorem isWeakSingleSpiralCurl_iff_multi (a g : ℝ) (w : ℂ → ℂ) :
    IsWeakSingleSpiralCurl a g w ↔
      IsWeakMultiSpiralCurl a (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ g) w := by
  simp [IsWeakSingleSpiralCurl, IsWeakMultiSpiralCurl, spiralCurve_zero, singleSpiral_def]

private lemma continuous_spiralCurve (a θₘ : ℝ) : Continuous (spiralCurve a θₘ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spiralCurve a θₘ t).continuousAt

/-- Restriction of one-dimensional Hausdorff measure `μH[1]` to `Set.range (spiralCurve a θₘ)`
equals the pushforward of `volume.withDensity (fun t ↦ ‖deriv (spiralCurve a θₘ) t‖ₑ)`. -/
theorem hausdorffMeasure_restrict_range_spiralCurve {a : ℝ} (ha : 0 < a) (θₘ : ℝ) :
    (μH[1] : Measure ℂ).restrict (Set.range (spiralCurve a θₘ)) =
      (volume.withDensity (fun t ↦ ‖deriv (spiralCurve a θₘ) t‖ₑ)).map (spiralCurve a θₘ) := by
  set γ := spiralCurve a θₘ
  have hcont : Continuous γ := continuous_spiralCurve a θₘ
  have hcont_d : Continuous (deriv γ) := by
    rw [funext (deriv_spiralCurve a θₘ)]; exact continuous_const.mul hcont
  have hemb : MeasurableEmbedding γ := hcont.measurableEmbedding (spiralCurve_injective ha.ne' θₘ)
  set μ_arc : Measure ℝ := volume.withDensity (fun t ↦ ‖deriv γ t‖ₑ)
  have heq : μ_arc = (μH[1] : Measure ℂ).comap γ := by
    refine μ_arc.ext_of_Icc' ((μH[1] : Measure ℂ).comap γ) (fun c d _ ↦ ?_) (fun c d hcd ↦ ?_)
    · rw [withDensity_apply _ measurableSet_Icc]
      exact (hcont_d.integrableOn_Icc (μ := volume)).hasFiniteIntegral.ne
    · have hac : AbsolutelyContinuousOnInterval γ c d :=
        hcont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
          countable_empty
          (fun t _ ↦ by rw [deriv_spiralCurve]; exact hasDerivAt_spiralCurve a θₘ t)
          (hcont_d.intervalIntegrable c d)
      calc μ_arc (Icc c d)
          = ∫⁻ t in Ioc c d, ‖deriv γ t‖ₑ ∂volume := by
            rw [withDensity_apply _ measurableSet_Icc, setLIntegral_congr Ioc_ae_eq_Icc.symm]
        _ = eVariationOn γ [[c, d]] := by
            rw [hac.eVariationOn_eq_lintegral_enorm_deriv, uIoc_of_le hcd]
        _ = ((μH[1] : Measure ℂ).comap γ) (Icc c d) := by
            rw [uIcc_of_le hcd, hcont.continuousOn.eVariationOn_eq_hausdorffMeasure_image
              (spiralCurve_injective ha.ne' θₘ).injOn, ← hemb.comap_apply]
  rw [← hemb.map_comap, ← heq]

/-- Arc-length integral formula for one-dimensional Hausdorff measure along `spiralCurve a θₘ`. -/
theorem setIntegral_spiralCurve_hausdorffMeasure {a : ℝ} (ha : 0 < a) (θₘ : ℝ) (F : ℂ → ℝ) :
    ∫ z in Set.range (spiralCurve a θₘ), F z ∂μH[1] =
      ∫ t : ℝ, F (spiralCurve a θₘ t) * ‖deriv (spiralCurve a θₘ) t‖ ∂volume := by
  set γ := spiralCurve a θₘ
  have hcont : Continuous γ := continuous_spiralCurve a θₘ
  have hcont_d : Continuous (deriv γ) := by
    rw [funext (deriv_spiralCurve a θₘ)]; exact continuous_const.mul hcont
  have hemb : MeasurableEmbedding γ := hcont.measurableEmbedding (spiralCurve_injective ha.ne' θₘ)
  rw [hausdorffMeasure_restrict_range_spiralCurve ha θₘ, hemb.integral_map,
    integral_withDensity_eq_integral_toReal_smul hcont_d.eNorm.measurable
      (Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [toReal_eNorm, smul_eq_mul, mul_comm]

/-- Strip-line parameterization of the Hausdorff vorticity integral along `spiralCurve a θₘ`. -/
theorem setIntegral_spiralCurve_vorticityDensity {a : ℝ} (ha : 0 < a) (θₘ gₘ : ℝ) (φ : ℂ → ℝ) :
    ∫ z in Set.range (spiralCurve a θₘ), φ z * spiralVorticityDensity a gₘ z ∂μH[1] =
      ∫ y : ℝ, φ (stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        (2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2)))) ∂volume := by
  have hsqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : 1 + a ^ 2 ≠ 0 := by positivity
  rw [setIntegral_spiralCurve_hausdorffMeasure ha θₘ]
  set c : ℝ := a ^ 2 * θₘ / (1 + a ^ 2)
  have hline : ∀ y : ℝ,
      stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        spiralCurve a θₘ (y + c) := fun y ↦ by
    rw [stripToSpiralMap_def, spiralCurve_def, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;>
      simp only [c, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] <;>
      field_simp <;> ring
  rw [← MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun t : ℝ ↦ φ (spiralCurve a θₘ t) * spiralVorticityDensity a gₘ (spiralCurve a θₘ t) *
      ‖deriv (spiralCurve a θₘ) t‖) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [spiralVorticityDensity_spiralCurve, norm_deriv_spiralCurve, ← hline y]
  have hexp : Real.exp (a * (y + c - θₘ)) * Real.exp (a * (y + c - θₘ)) =
      Real.exp (2 * a * (y - θₘ / (1 + a ^ 2))) := by
    rw [← Real.exp_add]; congr 1; dsimp [c]; field_simp; ring
  calc φ (stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          (2 * a * gₘ / Real.sqrt (1 + a ^ 2) * Real.exp (a * (y + c - θₘ))) *
          (Real.sqrt (1 + a ^ 2) * Real.exp (a * (y + c - θₘ)))
      = φ (stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          (2 * a * gₘ * (Real.exp (a * (y + c - θₘ)) * Real.exp (a * (y + c - θₘ)))) := by
        field_simp [hsqrt]
    _ = φ (stripToSpiralMap a (-((a * θₘ / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          (2 * a * gₘ * Real.exp (2 * a * (y - θₘ / (1 + a ^ 2)))) := by rw [hexp]

/-! ### Weyl's lemma bridge on spiral complements and conformal vertical strips -/

private lemma inner_gradient_eq_fderiv {Φ : ℂ → ℝ} (ζ v : ℂ) :
    ⟪∇ Φ ζ, v⟫_ℝ = fderiv ℝ Φ ζ v :=
  InnerProductSpace.toDual_symm_apply

private lemma differentiableOn_conj_of_weakDivCurl_open {R : Set ℂ} (hR : IsOpen R) {w : ℂ → ℂ}
    (hw_cont : ContinuousOn w R)
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ), tsupport (φ : ℂ → ℝ) ⊆ R →
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume = 0) :
    DifferentiableOn ℂ (starRingEnd ℂ ∘ w) R := by
  let Ω : Opens ℂ := ⟨R, hR⟩
  have hu_cont : ContinuousOn (starRingEnd ℂ ∘ w) Ω :=
    Complex.continuous_conj.comp_continuousOn hw_cont
  have hu_loc : LocallyIntegrableOn (starRingEnd ℂ ∘ w) Ω volume :=
    hu_cont.locallyIntegrableOn hR.measurableSet
  suffices hweak : TauCeti.HasWeakConjWirtingerDerivOn volume Ω (starRingEnd ℂ ∘ w) 0 from
    hweak.differentiableOn hu_cont
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance, hu_loc, locallyIntegrableOn_const 0, fun φ ↦ ?_⟩
  let φ_top : 𝓓((⊤ : Opens ℂ), ℝ) :=
    TestFunction.mk (φ : ℂ → ℝ) φ.contDiff φ.hasCompactSupport (subset_univ _)
  have h1_div : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, w z⟫_ℝ ∂volume = 0 := hdiv.2 φ_top
  have h1_curl : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume = 0 :=
    hcurl φ_top φ.tsupport_subset
  have hint1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ 1
  have hintI : Integrable
      (fun x ↦ Complex.I • (lineDeriv ℝ (φ : ℂ → ℝ) x Complex.I • (starRingEnd ℂ ∘ w) x)) volume :=
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ Complex.I).smul Complex.I
  rw [← integral_smul Complex.I, ← integral_add hint1 hintI]
  have hpt : ∀ z : ℂ,
      lineDeriv ℝ (φ : ℂ → ℝ) z 1 • (starRingEnd ℂ ∘ w) z +
        Complex.I • (lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I • (starRingEnd ℂ ∘ w) z) =
      (⟪∇ (φ : ℂ → ℝ) z, w z⟫_ℝ : ℂ) +
        (⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ : ℂ) * Complex.I := fun z ↦ by
    have hd : DifferentiableAt ℝ (φ : ℂ → ℝ) z :=
      (φ.contDiff.differentiable (by simp)) z
    have hld1 : lineDeriv ℝ (φ : ℂ → ℝ) z 1 = (∇ (φ : ℂ → ℝ) z).re := by
      rw [hd.lineDeriv_eq_fderiv, ← inner_gradient_eq_fderiv, Complex.inner]; simp
    have hldI : lineDeriv ℝ (φ : ℂ → ℝ) z Complex.I = (∇ (φ : ℂ → ℝ) z).im := by
      rw [hd.lineDeriv_eq_fderiv, ← inner_gradient_eq_fderiv, Complex.inner]; simp
    rw [hld1, hldI, Complex.inner, Complex.inner]
    apply Complex.ext <;>
      simp only [Function.comp_apply, Complex.real_smul, smul_eq_mul, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hsum_int : Integrable (fun z : ℂ ↦ (⟪∇ (φ : ℂ → ℝ) z, w z⟫_ℝ : ℂ) +
      (⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ : ℂ) * Complex.I) volume :=
    (hint1.add hintI).congr (Filter.Eventually.of_forall hpt)
  simp_rw [hpt, Pi.zero_apply, smul_zero, integral_zero, smul_zero]
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hsum_int]
    simpa only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.zero_re] using h1_div
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hsum_int]
    simpa only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add,
      Complex.zero_im] using h1_curl

private lemma differentiableOn_conj_stripTransformVel {a : ℝ} {S R : Set ℂ} {w : ℂ → ℂ}
    (hmaps : MapsTo (stripToSpiralMap a) S R)
    (hw_holo : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) R) :
    DifferentiableOn ℂ (starRingEnd ℂ ∘ stripTransformVel a w) S := by
  have heq : starRingEnd ℂ ∘ stripTransformVel a w =
      fun ζ ↦ (starRingEnd ℂ ∘ w) (stripToSpiralMap a ζ) *
        ((1 - (a : ℂ) * Complex.I) * stripToSpiralMap a ζ) := by
    ext ζ; simp [stripTransformVel_def, deriv_stripToSpiralMap, sub_eq_add_neg]
  rw [heq]
  exact (hw_holo.comp (differentiable_stripToSpiralMap a).differentiableOn hmaps).mul
    (((differentiable_stripToSpiralMap a).const_mul _).differentiableOn)

/-- Weyl's lemma bridge for a single Prandtl spiral: weak divergence-free + weak curl +
continuity on `singleSpiralComplement a` implies holomorphicity of `conj ∘ w` on
`singleSpiralComplement a` and of `conj ∘ stripTransformVel a w` on `singleStrip a`. -/
theorem differentiableOn_conj_of_weakDivCurl_single {a g : ℝ} (ha : 0 < a) {w : ℂ → ℂ}
    (hw_cont : ContinuousOn w (singleSpiralComplement a))
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w) :
    DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleSpiralComplement a) ∧
      DifferentiableOn ℂ (starRingEnd ℂ ∘ stripTransformVel a w) (singleStrip a) := by
  have hholo : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (singleSpiralComplement a) := by
    refine differentiableOn_conj_of_weakDivCurl_open (isOpen_singleSpiralComplement a) hw_cont
      hdiv fun φ hsupp ↦ ?_
    rw [hcurl.2 φ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ (hsupp hm).2 hz), zero_mul]
  exact ⟨hholo, differentiableOn_conj_stripTransformVel
    (fun _ hz ↦ stripToSpiralMap_mem_singleSpiralComplement ha hz) hholo⟩

/-- Weyl's lemma bridge for an `M`-branch Prandtl spiral: weak divergence-free + weak curl +
continuity on `multiSpiralComplement a θ` implies holomorphicity of `conj ∘ w` on
`multiSpiralComplement a θ` and of `conj ∘ stripTransformVel a w` on `multiStrip a θ`. -/
theorem differentiableOn_conj_of_weakDivCurl_multi {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0)
    (hθ_range : ∀ m : Fin M, 0 ≤ θ m ∧ θ m < 2 * Real.pi) {w : ℂ → ℂ}
    (hw_cont : ContinuousOn w (multiSpiralComplement a θ))
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w) :
    DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (multiSpiralComplement a θ) ∧
      DifferentiableOn ℂ (starRingEnd ℂ ∘ stripTransformVel a w) (multiStrip a θ) := by
  have hholo : DifferentiableOn ℂ (starRingEnd ℂ ∘ w) (multiSpiralComplement a θ) := by
    refine differentiableOn_conj_of_weakDivCurl_open (isOpen_multiSpiralComplement θ) hw_cont
      hdiv fun φ hsupp ↦ ?_
    rw [hcurl.2 φ]
    refine Finset.sum_eq_zero fun k _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ (hsupp hm).2 (mem_multiSpiral_iff.mpr ⟨k, hz⟩)), zero_mul]
  exact ⟨hholo, differentiableOn_conj_stripTransformVel
    (bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range).mapsTo hholo⟩

/-! ### Conformal Jacobian pullback and Green–Cauchy rectangle identity -/

/-- Injectivity of `stripToSpiralMap a` when `|ζ₁.re - ζ₂.re| < spiralStripWidth a`. -/
theorem eq_of_stripToSpiralMap_eq_of_abs_re_sub_lt {a : ℝ} (ha : 0 < a) {ζ₁ ζ₂ : ℂ}
    (hre : |ζ₁.re - ζ₂.re| < spiralStripWidth a)
    (heq : stripToSpiralMap a ζ₁ = stripToSpiralMap a ζ₂) : ζ₁ = ζ₂ := by
  rw [stripToSpiralMap_def, stripToSpiralMap_def, Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have hsub : (1 - (a : ℂ) * Complex.I) * (ζ₁ - ζ₂) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by rw [← sub_eq_zero, mul_sub, hk]; ring
  have h1 : (ζ₁.re - ζ₂.re) + a * (ζ₁.im - ζ₂.im) = 0 := by
    simpa [Complex.mul_re, Complex.sub_re, Complex.sub_im] using congrArg Complex.re hsub
  have h2 : (ζ₁.im - ζ₂.im) - a * (ζ₁.re - ζ₂.re) = 2 * Real.pi * (k : ℝ) := by
    have h := congrArg Complex.im hsub
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at h
    linarith
  have hden : 0 < 1 + a ^ 2 := by positivity
  have hdx : ζ₁.re - ζ₂.re = -(spiralStripWidth a) * (k : ℝ) := by
    rw [spiralStripWidth_def]; apply mul_right_cancel₀ hden.ne'; field_simp; nlinarith
  have hk_lt : |(k : ℝ)| < 1 := by
    rw [hdx, abs_mul, abs_neg, abs_of_pos (spiralStripWidth_pos ha)] at hre
    exact (mul_lt_iff_lt_one_right (spiralStripWidth_pos ha)).mp hre
  have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt)
  subst hk0; simp at hdx h1
  exact Complex.ext (by linarith) (by nlinarith)

/-- Distinct spiral branches with angles in `[0, 2 π)` are disjoint in `ℂ`. -/
theorem disjoint_range_spiralCurve {a : ℝ} (ha : 0 < a) {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁ ∧ θ₁ < 2 * Real.pi) (hθ₂ : 0 ≤ θ₂ ∧ θ₂ < 2 * Real.pi) (hne : θ₁ ≠ θ₂) :
    Disjoint (Set.range (spiralCurve a θ₁)) (Set.range (spiralCurve a θ₂)) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [← stripToSpiralMap_stripLine] at hz₁ hz₂
  rcases hz₁ with ⟨ζ₁, hζ₁, rfl⟩; rcases hz₂ with ⟨ζ₂, hζ₂, heq⟩
  rw [mem_stripLine_iff] at hζ₁ hζ₂
  have hden : 0 < 1 + a ^ 2 := by positivity
  have habs : |θ₂ - θ₁| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlt : |ζ₁.re - ζ₂.re| < spiralStripWidth a := by
    rw [hζ₁, hζ₂, spiralStripWidth_def, show -(a * θ₁ / (1 + a ^ 2)) - -(a * θ₂ / (1 + a ^ 2)) =
      a * (θ₂ - θ₁) / (1 + a ^ 2) by ring, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hden]
    exact div_lt_div_of_pos_right (by nlinarith) hden
  have hζ_eq := eq_of_stripToSpiralMap_eq_of_abs_re_sub_lt ha hlt heq.symm
  have hre_eq : -(a * θ₁ / (1 + a ^ 2)) = -(a * θ₂ / (1 + a ^ 2)) := by
    rw [← hζ₁, ← hζ₂, hζ_eq]
  exact hne (by field_simp [ha.ne', hden.ne'] at hre_eq; linarith)

/-- Measurability of the conformal image `stripToSpiralMap a '' U` for an injective measurable
domain `U ⊆ ℂ`. -/
theorem measurableSet_image_stripToSpiralMap (a : ℝ) {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : InjOn (stripToSpiralMap a) U) : MeasurableSet (stripToSpiralMap a '' U) :=
  measurable_image_of_fderivWithin hU
    (fun ζ _ ↦ ((differentiable_stripToSpiralMap a ζ).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt) hinj

/-- Conformal Jacobian change of variables for gradient inner products on
`stripToSpiralMap a '' U`. -/
theorem integral_image_stripToSpiralMap_grad (a : ℝ) {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : InjOn (stripToSpiralMap a) U) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (V : ℂ → ℂ) :
    ∫ z in stripToSpiralMap a '' U, ⟪∇ φ z, V z⟫_ℝ ∂volume =
      ∫ ζ in U, ⟪∇ (φ ∘ stripToSpiralMap a) ζ,
        V (stripToSpiralMap a ζ) * starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)⟫_ℝ ∂volume := by
  let f := stripToSpiralMap a
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
    ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv f ζ)).restrictScalars ℝ
  have hf' : ∀ ζ ∈ U, HasFDerivWithinAt f (f' ζ) U ζ := fun ζ _ ↦
    ((differentiable_stripToSpiralMap a ζ).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU hf' hinj]
  refine setIntegral_congr_fun hU fun ζ _ ↦ ?_
  have hdet : |(f' ζ).det| = ‖deriv f ζ‖ ^ 2 := by
    have hd : (f' ζ).det = ‖deriv f ζ‖ ^ 2 :=
      ContinuousLinearMap.det_restrictScalars_smulRight_one (deriv f ζ)
    rw [hd, abs_of_nonneg (sq_nonneg _)]
  change |(f' ζ).det| • ⟪∇ φ (f ζ), V (f ζ)⟫_ℝ = _
  rw [hdet, smul_eq_mul]
  have hd_φ : HasFDerivAt φ (fderiv ℝ φ (f ζ)) (f ζ) :=
    (hφ.differentiable one_ne_zero (f ζ)).hasFDerivAt
  have hd_f : HasFDerivAt f (f' ζ) ζ :=
    (differentiable_stripToSpiralMap a ζ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  set u := V (f ζ) * starRingEnd ℂ (deriv f ζ)
  have hu_mul : f' ζ u = (‖deriv f ζ‖ ^ 2 : ℝ) • V (f ζ) := by
    change u * deriv f ζ = (‖deriv f ζ‖ ^ 2 : ℝ) • V (f ζ)
    rw [Complex.real_smul]
    calc V (f ζ) * starRingEnd ℂ (deriv f ζ) * deriv f ζ
        = V (f ζ) * (deriv f ζ * starRingEnd ℂ (deriv f ζ)) := by ring
      _ = V (f ζ) * ((‖deriv f ζ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((‖deriv f ζ‖ ^ 2 : ℝ) : ℂ) * V (f ζ) := mul_comm _ _
  rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, (hd_φ.comp ζ hd_f).fderiv,
    ContinuousLinearMap.comp_apply, hu_mul, map_smul, smul_eq_mul]

/-- Green–Cauchy identity on `[a_x, b_x] ×ℂ [a_y, b_y]` for a `C^1` real weight `Φ` against a
field `W` continuous on the closed rectangle with `conj ∘ W` holomorphic on the open interior. -/
theorem integral_rect_grad_antiholomorphic {a_x b_x a_y b_y : ℝ} (hax : a_x ≤ b_x)
    (hay : a_y ≤ b_y) {Φ : ℂ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {W : ℂ → ℂ}
    (hW_cont : ContinuousOn W (Icc a_x b_x ×ℂ Icc a_y b_y))
    (hW_holo : DifferentiableOn ℂ (starRingEnd ℂ ∘ W) (Ioo a_x b_x ×ℂ Ioo a_y b_y)) :
    (∫ ζ in Ioo a_x b_x ×ℂ Ioo a_y b_y, ⟪∇ Φ ζ, W ζ⟫_ℝ ∂volume =
      (∫ y in a_y..b_y, Φ ((b_x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((b_x : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ y in a_y..b_y, Φ ((a_x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((a_x : ℂ) + (y : ℂ) * Complex.I)).re) -
        (∫ x in a_x..b_x, Φ ((x : ℂ) + (a_y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (a_y : ℂ) * Complex.I)).im) +
        (∫ x in a_x..b_x, Φ ((x : ℂ) + (b_y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (b_y : ℂ) * Complex.I)).im)) ∧
    (∫ ζ in Ioo a_x b_x ×ℂ Ioo a_y b_y, ⟪∇ Φ ζ, Complex.I * W ζ⟫_ℝ ∂volume =
      (∫ y in a_y..b_y, Φ ((a_x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((a_x : ℂ) + (y : ℂ) * Complex.I)).im) -
        (∫ y in a_y..b_y, Φ ((b_x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((b_x : ℂ) + (y : ℂ) * Complex.I)).im) -
        (∫ x in a_x..b_x, Φ ((x : ℂ) + (a_y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (a_y : ℂ) * Complex.I)).re) +
        (∫ x in a_x..b_x, Φ ((x : ℂ) + (b_y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (b_y : ℂ) * Complex.I)).re)) := by
  classical
  set U := Ioo a_x b_x ×ℂ Ioo a_y b_y
  set R_cl := Icc a_x b_x ×ℂ Icc a_y b_y
  have hU_sub : U ⊆ R_cl := fun _ hζ ↦ ⟨Ioo_subset_Icc_self hζ.1, Ioo_subset_Icc_self hζ.2⟩
  let H : ℂ → ℂ := starRingEnd ℂ ∘ W
  let f : ℂ → ℂ := fun ζ ↦ Φ ζ • H ζ
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦
    if ζ ∈ U then
      Φ ζ • (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv H ζ)).restrictScalars ℝ) +
        (fderiv ℝ Φ ζ).smulRight (H ζ)
    else (fderiv ℝ Φ ζ).smulRight (H ζ)
  set z₀ : ℂ := (a_x : ℂ) + (a_y : ℂ) * Complex.I
  set w₀ : ℂ := (b_x : ℂ) + (b_y : ℂ) * Complex.I
  have hz₀_re : z₀.re = a_x := by simp [z₀]
  have hz₀_im : z₀.im = a_y := by simp [z₀]
  have hw₀_re : w₀.re = b_x := by simp [w₀]
  have hw₀_im : w₀.im = b_y := by simp [w₀]
  have huIcc_x : [[z₀.re, w₀.re]] = Icc a_x b_x := by rw [hz₀_re, hw₀_re, uIcc_of_le hax]
  have huIcc_y : [[z₀.im, w₀.im]] = Icc a_y b_y := by rw [hz₀_im, hw₀_im, uIcc_of_le hay]
  have hdbar : ∀ ζ : ℂ, Complex.I • f' ζ 1 - f' ζ Complex.I =
      ((-⟪∇ Φ ζ, Complex.I * W ζ⟫_ℝ : ℝ) : ℂ) + ((⟪∇ Φ ζ, W ζ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    intro ζ
    have hcanc : Complex.I • f' ζ 1 - f' ζ Complex.I =
        Complex.I • ((fderiv ℝ Φ ζ 1) • H ζ) - (fderiv ℝ Φ ζ Complex.I) • H ζ := by
      dsimp only [f']
      split_ifs
      · simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.id_apply,
          Complex.real_smul, smul_eq_mul]
        ring
      · rfl
    have hg1 : fderiv ℝ Φ ζ 1 = (∇ Φ ζ).re := by
      rw [← inner_gradient_eq_fderiv, Complex.inner]; simp
    have hgI : fderiv ℝ Φ ζ Complex.I = (∇ Φ ζ).im := by
      rw [← inner_gradient_eq_fderiv, Complex.inner]; simp
    rw [hcanc, hg1, hgI, Complex.inner, Complex.inner]
    apply Complex.ext <;>
      simp only [H, Function.comp_apply, Complex.real_smul, smul_eq_mul, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  have hf_cont : ContinuousOn f R_cl :=
    hΦ.continuous.continuousOn.smul (Complex.continuous_conj.comp_continuousOn hW_cont)
  have hHc : ContinuousOn f ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := by
    rwa [huIcc_x, huIcc_y]
  have hHd : ∀ ζ ∈ Ioo (min z₀.re w₀.re) (max z₀.re w₀.re) ×ℂ
      Ioo (min z₀.im w₀.im) (max z₀.im w₀.im), HasFDerivAt f (f' ζ) ζ := by
    rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im, min_eq_left hax, max_eq_right hax,
      min_eq_left hay, max_eq_right hay]
    intro ζ (hζ : ζ ∈ U)
    have hdH : HasFDerivAt H
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv H ζ)).restrictScalars ℝ) ζ :=
      (hW_holo.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        hζ)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hdf := (hΦ.differentiable one_ne_zero ζ).hasFDerivAt.smul hdH
    have hf'ζ : f' ζ = Φ ζ • (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (deriv H ζ)).restrictScalars ℝ) + (fderiv ℝ Φ ζ).smulRight (H ζ) := by
      simp only [f', hζ, ↓reduceIte]
    rw [hf'ζ]; exact hdf
  have hgrad_cont : Continuous (∇ Φ) := hΦ.continuous_gradient one_ne_zero
  have hdbar_cont : ContinuousOn (fun ζ ↦ Complex.I • f' ζ 1 - f' ζ Complex.I) R_cl := by
    simp_rw [hdbar]
    have hc1 : ContinuousOn (fun ζ : ℂ ↦ -⟪∇ Φ ζ, Complex.I * W ζ⟫_ℝ) R_cl :=
      (hgrad_cont.continuousOn.inner (𝕜 := ℝ) (continuousOn_const.mul hW_cont)).neg
    have hc2 : ContinuousOn (fun ζ : ℂ ↦ ⟪∇ Φ ζ, W ζ⟫_ℝ) R_cl :=
      hgrad_cont.continuousOn.inner (𝕜 := ℝ) hW_cont
    exact (Complex.continuous_ofReal.comp_continuousOn hc1).add
      ((Complex.continuous_ofReal.comp_continuousOn hc2).mul continuousOn_const)
  have hHi_cl : IntegrableOn (fun ζ ↦ Complex.I • f' ζ 1 - f' ζ Complex.I) R_cl volume :=
    hdbar_cont.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
  have hrect := Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    f f' z₀ w₀ hHc hHd (by rwa [huIcc_x, huIcc_y])
  rw [hz₀_re, hw₀_re, hz₀_im, hw₀_im] at hrect
  have h2D : (∫ x : ℝ in a_x..b_x, ∫ y : ℝ in a_y..b_y,
      Complex.I • f' ((x : ℂ) + (y : ℂ) * Complex.I) 1 -
        f' ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) =
      ∫ ζ in U, (Complex.I • f' ζ 1 - f' ζ Complex.I) ∂volume := by
    set g2 := fun ζ : ℂ ↦ Complex.I • f' ζ 1 - f' ζ Complex.I
    have hg2_int : IntegrableOn g2 U volume := hHi_cl.mono_set hU_sub
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' U = Ioo a_x b_x ×ˢ Ioo a_y b_y := rfl
    have heq_mk : ∀ p : ℝ × ℝ,
        (Complex.measurableEquivRealProd.symm p : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I :=
      fun p ↦ by rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ g2 (Complex.measurableEquivRealProd.symm p))
        (Ioo a_x b_x ×ˢ Ioo a_y b_y) (Measure.prod volume volume) := by
      rw [← Measure.volume_eq_prod, ← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hg2_int
    rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) g2 U, hpre,
      Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod
        (fun p : ℝ × ℝ ↦ g2 (Complex.measurableEquivRealProd.symm p)) hprod_int]
    simp_rw [heq_mk, intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_of_le hay, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rfl
  rw [h2D] at hrect
  have hre_rhs : (∫ ζ in U, (Complex.I • f' ζ 1 - f' ζ Complex.I) ∂volume).re =
      -∫ ζ in U, ⟪∇ Φ ζ, Complex.I * W ζ⟫_ℝ ∂volume := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hHi_cl.mono_set hU_sub)]
    simp only [Complex.reCLM_apply, hdbar, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      integral_neg]
  have him_rhs : (∫ ζ in U, (Complex.I • f' ζ 1 - f' ζ Complex.I) ∂volume).im =
      ∫ ζ in U, ⟪∇ Φ ζ, W ζ⟫_ℝ ∂volume := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hHi_cl.mono_set hU_sub)]
    simp only [Complex.imCLM_apply, hdbar, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hseg_x : ∀ y ∈ Icc a_y b_y,
      (∫ x : ℝ in a_x..b_x, f ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ x : ℝ in a_x..b_x, Φ ((x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (y : ℂ) * Complex.I)).re) ∧
      (∫ x : ℝ in a_x..b_x, f ((x : ℂ) + (y : ℂ) * Complex.I)).im =
        -(∫ x : ℝ in a_x..b_x, Φ ((x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (y : ℂ) * Complex.I)).im) := fun y hy ↦ by
    have hi : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I))
        volume a_x b_x := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hax]
      exact hf_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun x hx ↦ ⟨by simpa using hx, by simpa using hy⟩)
    refine ⟨?_, ?_⟩
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [f, H, Complex.real_smul]
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hi,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [f, H, Complex.real_smul]
  have hseg_y : ∀ x ∈ Icc a_x b_x,
      (Complex.I • ∫ y : ℝ in a_y..b_y, f ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        (∫ y : ℝ in a_y..b_y, Φ ((x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (y : ℂ) * Complex.I)).im) ∧
      (Complex.I • ∫ y : ℝ in a_y..b_y, f ((x : ℂ) + (y : ℂ) * Complex.I)).im =
        (∫ y : ℝ in a_y..b_y, Φ ((x : ℂ) + (y : ℂ) * Complex.I) *
          (W ((x : ℂ) + (y : ℂ) * Complex.I)).re) := fun x hx ↦ by
    have hi : IntervalIntegrable (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I))
        volume a_y b_y := ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hay]
      exact hf_cont.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy ↦ ⟨by simpa using hx, by simpa using hy⟩)
    refine ⟨?_, ?_⟩
    · rw [smul_eq_mul, Complex.I_mul_re, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm hi, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [f, H, Complex.real_smul]
    · rw [smul_eq_mul, Complex.I_mul_im, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hi]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp [f, H, Complex.real_smul]
  have h_im := congrArg Complex.im hrect
  have h_re := congrArg Complex.re hrect
  simp only [Complex.sub_im, Complex.add_im, (hseg_x a_y ⟨le_rfl, hay⟩).2,
    (hseg_x b_y ⟨hay, le_rfl⟩).2, (hseg_y a_x ⟨le_rfl, hax⟩).2, (hseg_y b_x ⟨hax, le_rfl⟩).2,
    him_rhs] at h_im
  simp only [Complex.sub_re, Complex.add_re, (hseg_x a_y ⟨le_rfl, hay⟩).1,
    (hseg_x b_y ⟨hay, le_rfl⟩).1, (hseg_y a_x ⟨le_rfl, hax⟩).1, (hseg_y b_x ⟨hax, le_rfl⟩).1,
    hre_rhs] at h_re
  exact ⟨by linarith, by linarith⟩

end

end Papers.arxiv_2508_03554
