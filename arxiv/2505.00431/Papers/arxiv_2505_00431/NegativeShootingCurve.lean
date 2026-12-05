module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.NegativeMultiplicity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Forward and Backward Shooting Curves and Saddle-Ray Intersections for `λ < 0`

Defines the vertical initial/terminal shooting segments `initialSeg0` (`Γ₀`) and `initialSeg1`
(`Γ₁`), the autonomous forward and backward shooting flow maps `forwardShootingMap` and
`backwardShootingMap`, and the shooting curves `forwardShootingCurve` (`Γ_{0, (1-h)/2}^+`) and
`backwardShootingCurve` (`Γ_{1, (1+h)/2}^-`) in the negative spectral regime `λ < 0`, proved under
standard Lean axioms.

Establishes Gronwall Lipschitz continuity of the shooting flow with respect to initial velocity,
quadrant sign structure and turning-point characterization along `forwardShootingCurve`, the exact
horizontal-axis reflection law relating `backwardShootingCurve` and `forwardShootingCurve`, two
compiling counterexamples documenting typographical slips in Section 4 of the source preprint, and
the unique intersection of each shooting curve with the open unstable and stable rays
`W^u \ {(0, 0)}` and `W^s \ {(0, 0)}`.

## Main declarations

* **Shooting segments, flow maps, and curves**:
  `initialSeg0`, `initialSeg1`, `forwardShootingMap`, `backwardShootingMap`,
  `forwardShootingCurve`, `backwardShootingCurve`.
* **Gronwall Lipschitz continuity and quadrant geometry**:
  `dist_forwardShootingMap_le`, `continuousOn_forwardShootingMap`,
  `forwardShootingMap_quadrants`, `forwardShootingCurve_subset_rightHalfPlane`,
  `eq_halfTurnVel_of_forwardShootingMap_snd_eq_zero`,
  `existsUnique_vel_forwardShootingMap_snd_eq_zero`.
* **Reflection law and source-errata counterexamples**:
  `mem_backwardShootingCurve_iff`, `backwardShootingCurve_subset_rightHalfPlane`,
  `exists_mem_backwardShootingCurve_neg_fst_notMem`,
  `backwardShootingCurve_inter_forwardShootingCurve_posAxis`,
  `zero_mem_backward_inter_forward_ne_halfTurnPeak`.
* **Unique intersections with open saddle rays**:
  `strictAntiOn_nonlinearArcTime_unstable`,
  `existsUnique_mem_forwardShootingCurve_inter_unstableRay`,
  `existsUnique_mem_forwardShootingCurve_inter_stableRay`,
  `existsUnique_mem_backwardShootingCurve_inter_stableRay`,
  `existsUnique_mem_backwardShootingCurve_inter_unstableRay`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- Section 4 (`\label{sec4}`, lines 1258–1335, eq. `\label{d.4}`): `initialSeg0`, `initialSeg1`,
  `forwardShootingMap`, `backwardShootingMap`, `forwardShootingCurve`, `backwardShootingCurve`,
  `forwardShootingMap_quadrants`, `existsUnique_vel_forwardShootingMap_snd_eq_zero`,
  `strictAntiOn_nonlinearArcTime_unstable`,
  `existsUnique_mem_forwardShootingCurve_inter_unstableRay`,
  `existsUnique_mem_forwardShootingCurve_inter_stableRay`,
  `existsUnique_mem_backwardShootingCurve_inter_stableRay`,
  `existsUnique_mem_backwardShootingCurve_inter_unstableRay`.

## Formalization Notes

- `LGMHZ_25.tex` line 1321 prints
  `Γ_{1, (1+h)/2}^- = {(u, v) ∈ ℝ² : (-u, v) ∈ Γ_{0, (1-h)/2}^+}` instead of the horizontal-axis
  reflection `{(u, v) ∈ ℝ² : (u, -v) ∈ Γ_{0, (1-h)/2}^+}` (which matches line 1319 and Figure 5).
  Formalized in `mem_backwardShootingCurve_iff` together with the counterexample
  `exists_mem_backwardShootingCurve_neg_fst_notMem`.
- `LGMHZ_25.tex` line 1334 writes `Γ_{1, (1+h)/2}^- ∩ Γ_{0, (1-h)/2}^+ = {(u₁, 0)}`, omitting the
  equilibrium `(0, 0)` (and any off-axis symmetric crossings). Formalized via the positive-axis
  identity `backwardShootingCurve_inter_forwardShootingCurve_posAxis` and the counterexample
  `zero_mem_backward_inter_forward_ne_halfTurnPeak`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Shooting Segments, Flow Maps, and Curves -/

/-- Vertical initial shooting segment `{0} × [0, fullTurnVel p lam h]` at `x = 0`. -/
def initialSeg0 (p lam h : ℝ) : Set (ℝ × ℝ) :=
  {0} ×ˢ Icc 0 (fullTurnVel p lam h)

theorem initialSeg0_def (p lam h : ℝ) :
    initialSeg0 p lam h = {0} ×ˢ Icc 0 (fullTurnVel p lam h) := by rfl

@[simp, grind =]
theorem mem_initialSeg0_iff {p lam h : ℝ} {q : ℝ × ℝ} :
    q ∈ initialSeg0 p lam h ↔ q.1 = 0 ∧ q.2 ∈ Icc 0 (fullTurnVel p lam h) := by
  simp [initialSeg0_def]

/-- Vertical terminal shooting segment `{0} × [-fullTurnVel p lam h, 0]` at `x = 1`. -/
def initialSeg1 (p lam h : ℝ) : Set (ℝ × ℝ) :=
  {0} ×ˢ Icc (-fullTurnVel p lam h) 0

theorem initialSeg1_def (p lam h : ℝ) :
    initialSeg1 p lam h = {0} ×ˢ Icc (-fullTurnVel p lam h) 0 := by rfl

@[simp, grind =]
theorem mem_initialSeg1_iff {p lam h : ℝ} {q : ℝ × ℝ} :
    q ∈ initialSeg1 p lam h ↔ q.1 = 0 ∧ q.2 ∈ Icc (-fullTurnVel p lam h) 0 := by
  simp [initialSeg1_def]

/-- Autonomous forward nonlinear shooting map from `(0, v)` at `x = 0` evaluated at time `t`,
extended by `(0, 0)` for `v ≤ 0`. -/
def forwardShootingMap (p lam t v : ℝ) : ℝ × ℝ :=
  if 0 < v then
    let uPk := peakOfEnergy p lam (v ^ 2 / 2)
    (nonlinearOrbitByPeak p lam uPk t, nonlinearOrbitByPeakDeriv p lam uPk t)
  else (0, 0)

theorem forwardShootingMap_def (p lam t v : ℝ) :
    forwardShootingMap p lam t v =
      if 0 < v then
        let uPk := peakOfEnergy p lam (v ^ 2 / 2)
        (nonlinearOrbitByPeak p lam uPk t, nonlinearOrbitByPeakDeriv p lam uPk t)
      else (0, 0) := by rfl

@[simp, grind =]
theorem forwardShootingMap_of_nonpos {p lam t v : ℝ} (hv : v ≤ 0) :
    forwardShootingMap p lam t v = (0, 0) := by
  rw [forwardShootingMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)]

theorem forwardShootingMap_of_pos {p lam t v : ℝ} (hv : 0 < v) :
    forwardShootingMap p lam t v =
      (nonlinearOrbitByPeak p lam (peakOfEnergy p lam (v ^ 2 / 2)) t,
        nonlinearOrbitByPeakDeriv p lam (peakOfEnergy p lam (v ^ 2 / 2)) t) := by
  rw [forwardShootingMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Autonomous backward nonlinear shooting map from `(0, vNeg)` at `x = 1` evaluated at `t`,
extended by `(0, 0)` for `0 ≤ vNeg`. -/
def backwardShootingMap (p lam t vNeg : ℝ) : ℝ × ℝ :=
  if vNeg < 0 then
    let q := forwardShootingMap p lam (1 - t) (-vNeg)
    (q.1, -q.2)
  else (0, 0)

theorem backwardShootingMap_def (p lam t vNeg : ℝ) :
    backwardShootingMap p lam t vNeg =
      if vNeg < 0 then
        let q := forwardShootingMap p lam (1 - t) (-vNeg)
        (q.1, -q.2)
      else (0, 0) := by rfl

@[simp, grind =]
theorem backwardShootingMap_of_nonneg {p lam t vNeg : ℝ} (hv : 0 ≤ vNeg) :
    backwardShootingMap p lam t vNeg = (0, 0) := by
  rw [backwardShootingMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)]

theorem backwardShootingMap_of_neg {p lam t vNeg : ℝ} (hv : vNeg < 0) :
    backwardShootingMap p lam t vNeg =
      ((forwardShootingMap p lam (1 - t) (-vNeg)).1,
        -(forwardShootingMap p lam (1 - t) (-vNeg)).2) := by
  rw [backwardShootingMap_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Global time-reversal identity expressing `backwardShootingMap` via `forwardShootingMap`. -/
theorem backwardShootingMap_eq_reflect (p lam t vNeg : ℝ) :
    backwardShootingMap p lam t vNeg =
      ((forwardShootingMap p lam (1 - t) (-vNeg)).1,
        -(forwardShootingMap p lam (1 - t) (-vNeg)).2) := by
  rcases lt_or_ge vNeg 0 with hv | hv
  · exact backwardShootingMap_of_neg hv
  · rw [backwardShootingMap_of_nonneg hv, forwardShootingMap_of_nonpos (neg_nonpos.mpr hv)]
    simp

/-- Forward shooting curve obtained by evolving `[0, fullTurnVel p lam h]` under
`forwardShootingMap` to `x = (1 - h) / 2`. -/
def forwardShootingCurve (p lam h : ℝ) : Set (ℝ × ℝ) :=
  forwardShootingMap p lam ((1 - h) / 2) '' Icc 0 (fullTurnVel p lam h)

theorem forwardShootingCurve_def (p lam h : ℝ) :
    forwardShootingCurve p lam h =
      forwardShootingMap p lam ((1 - h) / 2) '' Icc 0 (fullTurnVel p lam h) := by rfl

@[simp, grind =]
theorem mem_forwardShootingCurve_iff {p lam h : ℝ} {q : ℝ × ℝ} :
    q ∈ forwardShootingCurve p lam h ↔
      ∃ v ∈ Icc 0 (fullTurnVel p lam h), forwardShootingMap p lam ((1 - h) / 2) v = q := by rfl

/-- Backward shooting curve obtained by evolving `[-fullTurnVel p lam h, 0]` under
`backwardShootingMap` from `x = 1` to `x = (1 + h) / 2`. -/
def backwardShootingCurve (p lam h : ℝ) : Set (ℝ × ℝ) :=
  backwardShootingMap p lam ((1 + h) / 2) '' Icc (-fullTurnVel p lam h) 0

theorem backwardShootingCurve_def (p lam h : ℝ) :
    backwardShootingCurve p lam h =
      backwardShootingMap p lam ((1 + h) / 2) '' Icc (-fullTurnVel p lam h) 0 := by rfl

@[simp, grind =]
theorem mem_backwardShootingCurve_image_iff {p lam h : ℝ} {q : ℝ × ℝ} :
    q ∈ backwardShootingCurve p lam h ↔
      ∃ vNeg ∈ Icc (-fullTurnVel p lam h) 0,
        backwardShootingMap p lam ((1 + h) / 2) vNeg = q := by rfl

/-! ### 2. Orbit Structure, Gronwall Lipschitz Continuity, and Quadrant Geometry -/

private lemma hasDerivAt_superlinearPow_negShoot {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (superlinearPow p) (p * |u| ^ (p - 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg : 0 < -u := neg_pos.mpr hu
    have hrp : HasDerivAt (fun x : ℝ ↦ -((-x) ^ p)) (p * (-u) ^ (p - 1)) u :=
      (((Real.hasDerivAt_rpow_const (p := p) (Or.inl hneg.ne')).comp u
        ((hasDerivAt_id u).neg)).neg).congr_deriv (by ring)
    have hev : superlinearPow p =ᶠ[𝓝 u] fun x ↦ -((-x) ^ p) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      rw [superlinearPow_def, abs_of_neg hx]
      have hxp : (-x) ^ p = (-x) ^ (p - 1) * (-x) := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add (neg_pos.mpr hx), Real.rpow_one]
      rw [hxp]; ring
    rw [abs_of_neg hu]; exact hrp.congr_of_eventuallyEq hev
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have heq : slope (superlinearPow p) 0 =ᶠ[𝓝[≠] 0] fun x ↦ |x| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, superlinearPow_zero, sub_zero, sub_zero, superlinearPow_def,
        mul_div_cancel_right₀ _ hx]
    rw [tendsto_congr' heq]
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).tendsto 0).mono_left
        nhdsWithin_le_nhds
  · rw [abs_of_pos hu]
    refine (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact superlinearPow_of_nonneg hp hx.le

private lemma abs_superlinearPow_sub_le_negShoot {p M u₁ u₂ : ℝ} (hp : 1 < p)
    (hu₁ : |u₁| ≤ M) (hu₂ : |u₂| ≤ M) :
    |superlinearPow p u₁ - superlinearPow p u₂| ≤ p * M ^ (p - 1) * |u₁ - u₂| := by
  have hbound : ∀ x ∈ Icc (-M) M, ‖p * |x| ^ (p - 1)‖ ≤ p * M ^ (p - 1) := fun x hx ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg x) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) (sub_pos.mpr hp).le) (by linarith)
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := superlinearPow p) (f' := fun x ↦ p * |x| ^ (p - 1)) (s := Icc (-M) M)
    (C := p * M ^ (p - 1)) (fun x _ ↦ (hasDerivAt_superlinearPow_negShoot hp x).hasDerivWithinAt)
    hbound (convex_Icc (-M) M) (abs_le.mp hu₂) (abs_le.mp hu₁)

private lemma gronwall_ode_pair {p lam M a c : ℝ} (hp : 1 < p) (hM : 0 ≤ M)
    {u₁ w₁ u₂ w₂ : ℝ → ℝ}
    (h₁ : ∀ s, HasDerivAt u₁ (w₁ s) s ∧ HasDerivAt w₁ (nonlinearForce p lam (u₁ s)) s)
    (h₂ : ∀ s, HasDerivAt u₂ (w₂ s) s ∧ HasDerivAt w₂ (nonlinearForce p lam (u₂ s)) s)
    (hb₁ : ∀ s ∈ Icc 0 a, |u₁ s| ≤ M) (hb₂ : ∀ s ∈ Icc 0 a, |u₂ s| ≤ M)
    (hinit : |u₁ 0 - u₂ 0| + |w₁ 0 - w₂ 0| ≤ c) :
    ∀ t ∈ Icc 0 a,
      |u₁ t - u₂ t| + |w₁ t - w₂ t| ≤
        c * Real.exp ((1 + |lam| + p * M ^ (p - 1)) * t) := by
  let K₀ : ℝ := |lam| + p * M ^ (p - 1)
  have hK₀_nn : 0 ≤ K₀ :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg hM _))
  have huc₁ : Continuous u₁ := continuous_iff_continuousAt.mpr fun s ↦ (h₁ s).1.continuousAt
  have hwc₁ : Continuous w₁ := continuous_iff_continuousAt.mpr fun s ↦ (h₁ s).2.continuousAt
  have huc₂ : Continuous u₂ := continuous_iff_continuousAt.mpr fun s ↦ (h₂ s).1.continuousAt
  have hwc₂ : Continuous w₂ := continuous_iff_continuousAt.mpr fun s ↦ (h₂ s).2.continuousAt
  let Φ : ℝ → ℝ := fun x ↦ |u₁ x - u₂ x| + |w₁ x - w₂ x|
  have hΦc : Continuous Φ :=
    (continuous_abs.comp (huc₁.sub huc₂)).add (continuous_abs.comp (hwc₁.sub hwc₂))
  have hΦ_bound : ∀ x ∈ Icc 0 a, Φ x ≤ c + (1 + K₀) * ∫ s in (0 : ℝ)..x, Φ s := fun x hx ↦ by
    have hu_ftc : (u₁ x - u₂ x) - (u₁ 0 - u₂ 0) = ∫ s in (0 : ℝ)..x, (w₁ s - w₂ s) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (huc₁.sub huc₂).continuousOn (fun s _ ↦ (h₁ s).1.sub (h₂ s).1)
        ((hwc₁.sub hwc₂).intervalIntegrable 0 x)).symm
    have hu_le : |u₁ x - u₂ x| ≤ |u₁ 0 - u₂ 0| + ∫ s in (0 : ℝ)..x, |w₁ s - w₂ s| := by
      have htri : |u₁ x - u₂ x| ≤ |u₁ 0 - u₂ 0| + |(u₁ x - u₂ x) - (u₁ 0 - u₂ 0)| := by
        simpa using abs_add_le (u₁ 0 - u₂ 0) ((u₁ x - u₂ x) - (u₁ 0 - u₂ 0))
      have hnorm : |(u₁ x - u₂ x) - (u₁ 0 - u₂ 0)| ≤ ∫ s in (0 : ℝ)..x, |w₁ s - w₂ s| := by
        rw [hu_ftc]
        exact intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
      linarith
    let f₁ : ℝ → ℝ := fun s ↦ nonlinearForce p lam (u₁ s)
    let f₂ : ℝ → ℝ := fun s ↦ nonlinearForce p lam (u₂ s)
    have hf₁_c : Continuous f₁ := (continuous_nonlinearForce hp.le lam).comp huc₁
    have hf₂_c : Continuous f₂ := (continuous_nonlinearForce hp.le lam).comp huc₂
    have hw_ftc : (w₁ x - w₂ x) - (w₁ 0 - w₂ 0) = ∫ s in (0 : ℝ)..x, (f₁ s - f₂ s) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hwc₁.sub hwc₂).continuousOn (fun s _ ↦ (h₁ s).2.sub (h₂ s).2)
        ((hf₁_c.sub hf₂_c).intervalIntegrable 0 x)).symm
    have hw_int_le : |∫ s in (0 : ℝ)..x, (f₁ s - f₂ s)| ≤ K₀ * ∫ s in (0 : ℝ)..x, |u₁ s - u₂ s| :=
      calc |∫ s in (0 : ℝ)..x, (f₁ s - f₂ s)|
          ≤ ∫ s in (0 : ℝ)..x, |f₁ s - f₂ s| :=
            intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hx.1
        _ ≤ ∫ s in (0 : ℝ)..x, K₀ * |u₁ s - u₂ s| := by
            refine intervalIntegral.integral_mono_on hx.1
              ((hf₁_c.sub hf₂_c).abs.intervalIntegrable 0 x)
              ((continuous_const.mul (continuous_abs.comp (huc₁.sub huc₂))).intervalIntegrable 0 x)
              fun s hs ↦ ?_
            have hs_a : s ∈ Icc 0 a := ⟨hs.1, hs.2.trans hx.2⟩
            have hlip := abs_superlinearPow_sub_le_negShoot hp (hb₁ s hs_a) (hb₂ s hs_a)
            change |nonlinearForce p lam (u₁ s) - nonlinearForce p lam (u₂ s)| ≤
              K₀ * |u₁ s - u₂ s|
            rw [nonlinearForce_apply, nonlinearForce_apply,
              show -(lam * u₁ s + superlinearPow p (u₁ s)) -
                  -(lam * u₂ s + superlinearPow p (u₂ s)) =
                -(lam * (u₁ s - u₂ s) + (superlinearPow p (u₁ s) - superlinearPow p (u₂ s))) by
                ring, abs_neg]
            calc |lam * (u₁ s - u₂ s) + (superlinearPow p (u₁ s) - superlinearPow p (u₂ s))|
                ≤ |lam * (u₁ s - u₂ s)| + |superlinearPow p (u₁ s) - superlinearPow p (u₂ s)| :=
                  abs_add_le _ _
              _ ≤ |lam| * |u₁ s - u₂ s| + p * M ^ (p - 1) * |u₁ s - u₂ s| := by
                  rw [abs_mul]; exact add_le_add_right hlip _
              _ = K₀ * |u₁ s - u₂ s| := by dsimp [K₀]; ring
        _ = K₀ * ∫ s in (0 : ℝ)..x, |u₁ s - u₂ s| := intervalIntegral.integral_const_mul _ _
    have hw_le : |w₁ x - w₂ x| ≤ |w₁ 0 - w₂ 0| + K₀ * ∫ s in (0 : ℝ)..x, |u₁ s - u₂ s| := by
      have htri : |w₁ x - w₂ x| ≤ |w₁ 0 - w₂ 0| + |(w₁ x - w₂ x) - (w₁ 0 - w₂ 0)| := by
        simpa using abs_add_le (w₁ 0 - w₂ 0) ((w₁ x - w₂ x) - (w₁ 0 - w₂ 0))
      have hnorm : |(w₁ x - w₂ x) - (w₁ 0 - w₂ 0)| ≤ K₀ * ∫ s in (0 : ℝ)..x, |u₁ s - u₂ s| := by
        rw [hw_ftc]; exact hw_int_le
      linarith
    have hui : IntervalIntegrable (fun s ↦ |u₁ s - u₂ s|) volume 0 x :=
      (continuous_abs.comp (huc₁.sub huc₂)).intervalIntegrable 0 x
    have hwi : IntervalIntegrable (fun s ↦ |w₁ s - w₂ s|) volume 0 x :=
      (continuous_abs.comp (hwc₁.sub hwc₂)).intervalIntegrable 0 x
    have h_iu := intervalIntegral.integral_mono_on hx.1 hui (hui.add hwi) fun _ _ ↦
      le_add_of_nonneg_right (abs_nonneg _)
    have h_iw := intervalIntegral.integral_mono_on hx.1 hwi (hui.add hwi) fun _ _ ↦
      le_add_of_nonneg_left (abs_nonneg _)
    calc Φ x
        ≤ (|u₁ 0 - u₂ 0| + |w₁ 0 - w₂ 0|) +
            ((∫ s in (0 : ℝ)..x, |w₁ s - w₂ s|) + K₀ * ∫ s in (0 : ℝ)..x, |u₁ s - u₂ s|) := by
          dsimp [Φ]; linarith [hu_le, hw_le]
      _ ≤ c + ((∫ s in (0 : ℝ)..x, Φ s) + K₀ * ∫ s in (0 : ℝ)..x, Φ s) :=
          add_le_add hinit (add_le_add h_iw (mul_le_mul_of_nonneg_left h_iu hK₀_nn))
      _ = c + (1 + K₀) * ∫ s in (0 : ℝ)..x, Φ s := by ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hΦc.continuousOn
    (by linarith : 0 ≤ 1 + K₀) hΦ_bound
  intro t ht
  simpa [Φ, K₀, add_assoc] using hgr t ht

private lemma nonlinearOrbitByPeak_deriv_symm {p lam u₀ : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) (x : ℝ) :
    let T := nonlinearHalfTime p lam u₀
    nonlinearOrbitByPeakDeriv p lam u₀ (2 * T - x) = -nonlinearOrbitByPeakDeriv p lam u₀ x := by
  dsimp only
  set T := nonlinearHalfTime p lam u₀
  obtain ⟨hode, _, _, _, _, _, _, hsym⟩ := nonlinearOrbitByPeak_properties hp hu₀ hdom
  have hd_lhs : HasDerivAt (fun t ↦ nonlinearOrbitByPeak p lam u₀ (2 * T - t))
      (-nonlinearOrbitByPeakDeriv p lam u₀ (2 * T - x)) x :=
    ((hode (2 * T - x)).1.comp x ((hasDerivAt_id x).const_sub (2 * T))).congr_deriv (by ring)
  have heq : (fun t ↦ nonlinearOrbitByPeak p lam u₀ (2 * T - t)) = nonlinearOrbitByPeak p lam u₀ :=
    funext hsym
  rw [heq] at hd_lhs
  linarith [hd_lhs.unique (hode x).1]

private lemma nonlinearHalfTime_pos_of_gt_homoclinicPeak {p lam u₀ : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu₀ : homoclinicPeak p lam < u₀) :
    0 < nonlinearHalfTime p lam u₀ := by
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀
  have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀_pos (Or.inr hu₀) le_rfl zero_le_one
  rw [nonlinearHalfTime_def]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun s hs ↦ ?_) zero_lt_one
  have hK : 0 < nonlinearKernel p lam u₀ s :=
    (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀))
      (by nlinarith [hs.1, hs.2])).trans_le
      (nonlinearKernel_lb_of_one_lt hp hu₀_pos (Ioo_subset_Icc_self hs))
  exact inv_pos.mpr (Real.sqrt_pos.mpr hK)

private lemma nonlinearOrbitByPeak_energy_eq_on_Icc {p lam u₀ : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu₀_ho : homoclinicPeak p lam < u₀) {x : ℝ}
    (hx : x ∈ Icc 0 (2 * nonlinearHalfTime p lam u₀)) :
    nonlinearEnergy p lam (nonlinearOrbitByPeak p lam u₀ x)
      (nonlinearOrbitByPeakDeriv p lam u₀ x) = nonlinearEnergy p lam u₀ 0 := by
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀_ho
  set T := nonlinearHalfTime p lam u₀
  have hT_pos : 0 < T := nonlinearHalfTime_pos_of_gt_homoclinicPeak hp hlam hu₀_ho
  obtain ⟨hode, _, _, huT, _, hdT, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr hu₀_ho)
  have hconst := nonlinearEnergy_eq_const_of_ode hp (a := 0) (b := 2 * T)
    (fun t ht ↦ by
      have hd2 := (hode t).2
      rw [nonlinearForce_apply, superlinearPow_of_nonneg hp (hpos_oo t ht).le] at hd2
      exact ⟨(hode t).1, by convert hd2 using 1; ring⟩)
    (continuous_iff_continuousAt.mpr fun t ↦ (hode t).1.continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.continuousAt).continuousOn
    x hx T ⟨hT_pos.le, by linarith⟩
  rwa [huT, hdT] at hconst

private lemma nonlinearOrbitByPeakDeriv_zero_eq_vel {p lam v : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hv : 0 < v) :
    nonlinearOrbitByPeakDeriv p lam (peakOfEnergy p lam (v ^ 2 / 2)) 0 = v := by
  have hE_pos : 0 < v ^ 2 / 2 := by positivity
  set uPk := peakOfEnergy p lam (v ^ 2 / 2)
  have huPk_ho : homoclinicPeak p lam < uPk := peakOfEnergy_gt_of_pos hp hlam hE_pos
  have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
  have huPk_E : nonlinearEnergy p lam uPk 0 = v ^ 2 / 2 := (peakOfEnergy_spec hp hlam hE_pos.le).2
  set T := nonlinearHalfTime p lam uPk
  have hT_pos : 0 < T := nonlinearHalfTime_pos_of_gt_homoclinicPeak hp hlam huPk_ho
  obtain ⟨hode, _, ho0, _, _, _, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
  have hE0 := nonlinearOrbitByPeak_energy_eq_on_Icc hp hlam huPk_ho ⟨le_rfl, by linarith⟩
  rw [ho0, huPk_E, nonlinearEnergy_apply, zero_pow two_ne_zero,
    Real.zero_rpow (by linarith : p + 1 ≠ 0)] at hE0
  simp only [mul_zero, zero_div, add_zero] at hE0
  have hsq : nonlinearOrbitByPeakDeriv p lam uPk 0 ^ 2 = v ^ 2 := by linarith
  have hnn : 0 ≤ nonlinearOrbitByPeakDeriv p lam uPk 0 := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hode 0).1).mono_left
      (nhdsWithin_mono 0 fun y (hy : y ∈ Ioo 0 (2 * T)) ↦ hy.1.ne')
    have hne : (𝓝[Ioo 0 (2 * T)] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * T)]; exact ⟨le_rfl, by linarith⟩)
    refine ge_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ho0, sub_zero, sub_zero]
    exact div_nonneg (hpos_oo y hy).le hy.1.le
  exact (sq_eq_sq₀ hnn hv.le).mp hsq

private lemma nonlinearOrbitByPeakDeriv_signs {p lam u₀ : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hu₀_ho : homoclinicPeak p lam < u₀) :
    let T := nonlinearHalfTime p lam u₀
    (∀ x ∈ Ico 0 T, 0 < nonlinearOrbitByPeakDeriv p lam u₀ x) ∧
    (∀ x ∈ Ioc T (2 * T), nonlinearOrbitByPeakDeriv p lam u₀ x < 0) ∧
    StrictMonoOn (nonlinearOrbitByPeak p lam u₀) (Icc 0 T) := by
  dsimp only
  have hu₀_pos : 0 < u₀ := (homoclinicPeak_pos hp hlam).trans hu₀_ho
  obtain ⟨hode, ho_mem, ho0, hoT, _, hdoT, hpos_oo, _⟩ :=
    nonlinearOrbitByPeak_properties hp hu₀_pos (Or.inr hu₀_ho)
  set T := nonlinearHalfTime p lam u₀
  have hT_pos : 0 < T := nonlinearHalfTime_pos_of_gt_homoclinicPeak hp hlam hu₀_ho
  set o := nonlinearOrbitByPeak p lam u₀
  set do_ := nonlinearOrbitByPeakDeriv p lam u₀
  have hE_u₀_pos : 0 < nonlinearEnergy p lam u₀ 0 := by
    have h0 := nonlinearEnergy_homoclinicPeak_zero hp hlam
    have hlt := strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam le_rfl hu₀_ho.le hu₀_ho
    linarith
  have h2E_pos : 0 < 2 * nonlinearEnergy p lam u₀ 0 := mul_pos zero_lt_two hE_u₀_pos
  set v := Real.sqrt (2 * nonlinearEnergy p lam u₀ 0) with hv_def
  have hv_pos : 0 < v := Real.sqrt_pos.mpr h2E_pos
  have hv_sq : v ^ 2 / 2 = nonlinearEnergy p lam u₀ 0 := by
    rw [hv_def, Real.sq_sqrt h2E_pos.le]; ring
  have hu₀_pk : peakOfEnergy p lam (v ^ 2 / 2) = u₀ :=
    eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam hu₀_ho.le hv_sq.symm
  have hdo0_pos : 0 < do_ 0 := by
    change 0 < nonlinearOrbitByPeakDeriv p lam u₀ 0
    rw [← hu₀_pk, nonlinearOrbitByPeakDeriv_zero_eq_vel hp hlam hv_pos]
    exact hv_pos
  have hdo_ne_zero : ∀ x ∈ Ico 0 T, do_ x ≠ 0 := fun x hx hzero ↦ by
    have hEx := nonlinearOrbitByPeak_energy_eq_on_Icc hp hlam hu₀_ho ⟨hx.1, by linarith [hx.2]⟩
    change nonlinearEnergy p lam (o x) (do_ x) = nonlinearEnergy p lam u₀ 0 at hEx
    rw [hzero] at hEx
    have hox_nn : 0 ≤ o x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [o, ho0]
      · exact (hpos_oo x ⟨hx_pos, by linarith [hx.2]⟩).le
    have hox_ho : homoclinicPeak p lam ≤ o x := by
      by_contra hlt_ho
      push Not at hlt_ho
      have hp1 : 0 < p + 1 := by linarith
      rcases eq_or_lt_of_le hox_nn with h0 | hpos
      · rw [← h0, nonlinearEnergy_apply, Real.zero_rpow hp1.ne'] at hEx
        have hEu₀ := hE_u₀_pos
        rw [← hEx] at hEu₀
        norm_num at hEu₀
      · have hpow : (o x) ^ (p + 1) = (o x) ^ 2 * (o x) ^ (p - 1) := by
          conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
          rw [Real.rpow_add hpos, Real.rpow_two]
        have hrp := Real.rpow_lt_rpow hpos.le hlt_ho (sub_pos.mpr hp)
        rw [homoclinicPeak_rpow_sub_one hp hlam] at hrp
        have hcoef : lam / 2 + (o x) ^ (p - 1) / (p + 1) < 0 := by
          have hdiv := div_lt_div_of_pos_right hrp hp1
          have hid : -lam * (p + 1) / 2 / (p + 1) = -lam / 2 := by field_simp [hp1.ne']
          linarith
        rw [nonlinearEnergy_apply, hpow,
          show 0 ^ 2 / 2 + lam * o x ^ 2 / 2 + o x ^ 2 * (o x) ^ (p - 1) / (p + 1) =
            o x ^ 2 * (lam / 2 + (o x) ^ (p - 1) / (p + 1)) by ring] at hEx
        nlinarith [sq_pos_of_pos hpos]
    have hox_eq : o x = u₀ := by
      have h1 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam hox_ho hEx
      have h2 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam hu₀_ho.le rfl
      exact h1.symm.trans h2
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hpos
      · linarith [ho0, hox_eq]
      · exact hpos
    -- Gronwall backward from x vs from T gives o (T - x) = o 0 = 0, contradicting T - x ∈ (0, 2T)
    let u₁ : ℝ → ℝ := fun s ↦ o (x - s)
    let w₁ : ℝ → ℝ := fun s ↦ -do_ (x - s)
    let u₂ : ℝ → ℝ := fun s ↦ o (T - s)
    let w₂ : ℝ → ℝ := fun s ↦ -do_ (T - s)
    have hode₁ : ∀ s, HasDerivAt u₁ (w₁ s) s ∧ HasDerivAt w₁ (nonlinearForce p lam (u₁ s)) s :=
      fun s ↦ ⟨((hode (x - s)).1.comp s ((hasDerivAt_id s).const_sub x)).congr_deriv
          (by dsimp [w₁]; ring),
        (((hode (x - s)).2.comp s ((hasDerivAt_id s).const_sub x)).neg).congr_deriv (by ring)⟩
    have hode₂ : ∀ s, HasDerivAt u₂ (w₂ s) s ∧ HasDerivAt w₂ (nonlinearForce p lam (u₂ s)) s :=
      fun s ↦ ⟨((hode (T - s)).1.comp s ((hasDerivAt_id s).const_sub T)).congr_deriv
          (by dsimp [w₂]; ring),
        (((hode (T - s)).2.comp s ((hasDerivAt_id s).const_sub T)).neg).congr_deriv (by ring)⟩
    have hinit0 : |u₁ 0 - u₂ 0| + |w₁ 0 - w₂ 0| ≤ 0 := by
      change |o (x - 0) - o (T - 0)| + |-do_ (x - 0) - -do_ (T - 0)| ≤ 0
      rw [sub_zero, sub_zero, hox_eq, hoT, hzero, hdoT]
      norm_num
    have hgr := gronwall_ode_pair (c := 0) hp hu₀_pos.le hode₁ hode₂
      (fun s _ ↦ abs_le.mpr (ho_mem (x - s))) (fun s _ ↦ abs_le.mpr (ho_mem (T - s)))
      hinit0 x ⟨hx_pos.le, le_rfl⟩
    rw [zero_mul] at hgr
    have heq_x : u₁ x = u₂ x := sub_eq_zero.mp <| abs_eq_zero.mp <|
      le_antisymm (by linarith [abs_nonneg (w₁ x - w₂ x)]) (abs_nonneg _)
    dsimp [u₁, u₂] at heq_x
    rw [sub_self, ho0] at heq_x
    linarith [hpos_oo (T - x) ⟨by linarith [hx.2], by linarith⟩, heq_x]
  have hdo_cont : Continuous do_ := continuous_iff_continuousAt.mpr fun t ↦ (hode t).2.continuousAt
  have hpos_left : ∀ x ∈ Ico 0 T, 0 < do_ x := fun x hx ↦ by
    by_contra hle
    push Not at hle
    obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hx.1 hdo_cont.continuousOn
      ⟨hle, hdo0_pos.le⟩
    exact hdo_ne_zero z ⟨hz_mem.1, hz_mem.2.trans_lt hx.2⟩ hz0
  have hneg_right : ∀ x ∈ Ioc T (2 * T), do_ x < 0 := fun x hx ↦ by
    have hsym := nonlinearOrbitByPeak_deriv_symm hp hu₀_pos (Or.inr hu₀_ho) x
    dsimp only at hsym
    have hmem : 2 * T - x ∈ Ico 0 T := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hpos := hpos_left (2 * T - x) hmem
    change do_ (2 * T - x) = -do_ x at hsym
    linarith
  have hmono : StrictMonoOn o (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (continuous_iff_continuousAt.mpr fun t ↦ (hode t).1.continuousAt).continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hode x).1.deriv]
    exact hpos_left x ⟨hx.1.le, hx.2⟩
  exact ⟨hpos_left, hneg_right, hmono⟩

private lemma forwardShootingMap_ode_and_bound {p lam v : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hv : 0 ≤ v) :
    let u := fun t ↦ (forwardShootingMap p lam t v).1
    let w := fun t ↦ (forwardShootingMap p lam t v).2
    u 0 = 0 ∧ w 0 = v ∧
      (∀ t, HasDerivAt u (w t) t ∧ HasDerivAt w (nonlinearForce p lam (u t)) t) ∧
      (∀ t, |u t| ≤ peakOfEnergy p lam (v ^ 2 / 2)) := by
  dsimp only
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · refine ⟨by simp, by simp, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [forwardShootingMap_of_nonpos le_rfl, nonlinearForce_apply, mul_zero,
        superlinearPow_zero, add_zero, neg_zero]
      exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
    · simp only [forwardShootingMap_of_nonpos le_rfl, abs_zero, zero_pow two_ne_zero, zero_div]
      exact (peakOfEnergy_pos hp hlam le_rfl).le
  · have hE_pos : 0 < v ^ 2 / 2 := by positivity
    set uPk := peakOfEnergy p lam (v ^ 2 / 2)
    have huPk_ho : homoclinicPeak p lam < uPk := peakOfEnergy_gt_of_pos hp hlam hE_pos
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    obtain ⟨hode, hmem, ho0, _, _, _, _, _⟩ :=
      nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
    simp only [forwardShootingMap_of_pos hv_pos]
    exact ⟨ho0, nonlinearOrbitByPeakDeriv_zero_eq_vel hp hlam hv_pos, hode,
      fun t ↦ abs_le.mpr (hmem t)⟩

/-- Explicit Gronwall Lipschitz estimate for `v ↦ forwardShootingMap p lam t v` on
`[0, fullTurnVel p lam h]` for `0 ≤ t`. -/
theorem dist_forwardShootingMap_le {p lam h t v₁ v₂ : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t)
    (hv₁ : v₁ ∈ Icc 0 (fullTurnVel p lam h)) (hv₂ : v₂ ∈ Icc 0 (fullTurnVel p lam h)) :
    let M := fullTurnPeak p lam h
    dist (forwardShootingMap p lam t v₁) (forwardShootingMap p lam t v₂) ≤
      |(forwardShootingMap p lam t v₁).1 - (forwardShootingMap p lam t v₂).1| +
        |(forwardShootingMap p lam t v₁).2 - (forwardShootingMap p lam t v₂).2| ∧
    |(forwardShootingMap p lam t v₁).1 - (forwardShootingMap p lam t v₂).1| +
        |(forwardShootingMap p lam t v₁).2 - (forwardShootingMap p lam t v₂).2| ≤
      |v₁ - v₂| * Real.exp ((1 + |lam| + p * M ^ (p - 1)) * t) := by
  dsimp only
  set M := fullTurnPeak p lam h
  have hM_pos : 0 < M := fullTurnPeak_pos hp hlam hh
  obtain ⟨hu₁0, hw₁0, hode₁, hb₁⟩ := forwardShootingMap_ode_and_bound hp hlam hv₁.1
  obtain ⟨hu₂0, hw₂0, hode₂, hb₂⟩ := forwardShootingMap_ode_and_bound hp hlam hv₂.1
  dsimp only at hu₁0 hw₁0 hu₂0 hw₂0
  have hpk_le : ∀ v ∈ Icc 0 (fullTurnVel p lam h), peakOfEnergy p lam (v ^ 2 / 2) ≤ M :=
    fun v hv ↦ by
      dsimp [M]
      rw [← peakOfEnergy_fullTurnVel hp hlam hh]
      refine (strictMonoOn_peakOfEnergy hp hlam).monotoneOn
        (show (0 : ℝ) ≤ v ^ 2 / 2 by positivity)
        (show (0 : ℝ) ≤ fullTurnVel p lam h ^ 2 / 2 by positivity) ?_
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hv.1 hv.2 2) zero_le_two
  have hgr := gronwall_ode_pair hp hM_pos.le hode₁ hode₂
    (fun s _ ↦ (hb₁ s).trans (hpk_le v₁ hv₁))
    (fun s _ ↦ (hb₂ s).trans (hpk_le v₂ hv₂))
    (by rw [hu₁0, hu₂0, sub_self, abs_zero, zero_add, hw₁0, hw₂0])
    t ⟨ht, le_rfl⟩
  refine ⟨?_, hgr⟩
  rw [Prod.dist_eq]
  simp only [Real.dist_eq]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

/-- Continuity of `v ↦ forwardShootingMap p lam t v` on `[0, fullTurnVel p lam h]` for `0 ≤ t`. -/
theorem continuousOn_forwardShootingMap {p lam h t : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    ContinuousOn (forwardShootingMap p lam t) (Icc 0 (fullTurnVel p lam h)) := by
  rw [Metric.continuousOn_iff]
  intro v₁ hv₁ ε hε
  let C := Real.exp ((1 + |lam| + p * fullTurnPeak p lam h ^ (p - 1)) * t)
  have hC_pos : 0 < C := Real.exp_pos _
  refine ⟨ε / C, div_pos hε hC_pos, fun v₂ hv₂ hdist ↦ ?_⟩
  obtain ⟨hd, hgr⟩ := dist_forwardShootingMap_le hp hlam hh ht hv₂ hv₁
  rw [Real.dist_eq] at hdist
  calc dist (forwardShootingMap p lam t v₂) (forwardShootingMap p lam t v₁)
      ≤ |v₂ - v₁| * C := hd.trans hgr
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hdist hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Quadrant sign decomposition and boundary values of `forwardShootingMap p lam ((1 - h) / 2)`
across `[0, fullTurnVel p lam h]`. -/
theorem forwardShootingMap_quadrants {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    let a := (1 - h) / 2
    let v₁ := halfTurnVel p lam h
    let v₀ := fullTurnVel p lam h
    forwardShootingMap p lam a 0 = (0, 0) ∧
    (∀ v ∈ Ioo 0 v₁,
      0 < (forwardShootingMap p lam a v).1 ∧ 0 < (forwardShootingMap p lam a v).2) ∧
    forwardShootingMap p lam a v₁ = (halfTurnPeak p lam h, 0) ∧
    (∀ v ∈ Ioo v₁ v₀,
      0 < (forwardShootingMap p lam a v).1 ∧ (forwardShootingMap p lam a v).2 < 0) ∧
    forwardShootingMap p lam a v₀ = (0, -v₀) := by
  dsimp only
  set a := (1 - h) / 2
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  obtain ⟨hv₁_pos, hv₁_sq⟩ := halfTurnVel_spec hp hlam hh
  obtain ⟨hv₀_pos, hv₀_sq⟩ := fullTurnVel_spec hp hlam hh
  obtain ⟨hu₁_ho, ht₁⟩ := halfTurnPeak_spec hp hlam hh
  obtain ⟨hu₀_ho, ht₀⟩ := fullTurnPeak_spec hp hlam hh
  refine ⟨forwardShootingMap_of_nonpos le_rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv_pos : 0 < v := hv.1
    rw [forwardShootingMap_of_pos hv_pos]
    have hE_pos : 0 < v ^ 2 / 2 := by positivity
    set uPk := peakOfEnergy p lam (v ^ 2 / 2)
    have huPk_ho : homoclinicPeak p lam < uPk := peakOfEnergy_gt_of_pos hp hlam hE_pos
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    have huPk_lt_u₁ : uPk < halfTurnPeak p lam h := by
      rw [← peakOfEnergy_halfTurnVel hp hlam hh]
      exact strictMonoOn_peakOfEnergy hp hlam hE_pos.le
        (show (0 : ℝ) ≤ halfTurnVel p lam h ^ 2 / 2 by positivity)
        (div_lt_div_of_pos_right (sq_lt_sq₀ hv_pos.le hv₁_pos.le |>.mpr hv.2) zero_lt_two)
    have ha_lt_T : a < nonlinearHalfTime p lam uPk := by
      rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from ht₁.symm]
      exact strictAntiOn_nonlinearHalfTime hp ⟨huPk_pos, Or.inr huPk_ho⟩
        ⟨halfTurnPeak_pos hp hlam hh, Or.inr hu₁_ho⟩ huPk_lt_u₁
    obtain ⟨_, _, _, _, _, _, hpos_oo, _⟩ :=
      nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
    obtain ⟨hd_pos, _, _⟩ := nonlinearOrbitByPeakDeriv_signs hp hlam huPk_ho
    exact ⟨hpos_oo a ⟨ha_pos, by linarith⟩, hd_pos a ⟨ha_pos.le, ha_lt_T⟩⟩
  · rw [forwardShootingMap_of_pos hv₁_pos, peakOfEnergy_halfTurnVel hp hlam hh]
    obtain ⟨_, _, _, huT, _, hdT, _, _⟩ :=
      nonlinearOrbitByPeak_properties hp (halfTurnPeak_pos hp hlam hh) (Or.inr hu₁_ho)
    rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from ht₁.symm, huT, hdT]
  · intro v hv
    have hv_pos : 0 < v := hv₁_pos.trans hv.1
    rw [forwardShootingMap_of_pos hv_pos]
    have hE_pos : 0 < v ^ 2 / 2 := by positivity
    set uPk := peakOfEnergy p lam (v ^ 2 / 2)
    have huPk_ho : homoclinicPeak p lam < uPk := peakOfEnergy_gt_of_pos hp hlam hE_pos
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    have hu₁_lt_uPk : halfTurnPeak p lam h < uPk := by
      rw [← peakOfEnergy_halfTurnVel hp hlam hh]
      exact strictMonoOn_peakOfEnergy hp hlam
        (show (0 : ℝ) ≤ halfTurnVel p lam h ^ 2 / 2 by positivity) hE_pos.le
        (div_lt_div_of_pos_right (sq_lt_sq₀ hv₁_pos.le hv_pos.le |>.mpr hv.1) zero_lt_two)
    have huPk_lt_u₀ : uPk < fullTurnPeak p lam h := by
      rw [← peakOfEnergy_fullTurnVel hp hlam hh]
      exact strictMonoOn_peakOfEnergy hp hlam hE_pos.le
        (show (0 : ℝ) ≤ fullTurnVel p lam h ^ 2 / 2 by positivity)
        (div_lt_div_of_pos_right (sq_lt_sq₀ hv_pos.le hv₀_pos.le |>.mpr hv.2) zero_lt_two)
    have hT_lt_a : nonlinearHalfTime p lam uPk < a := by
      rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from ht₁.symm]
      exact strictAntiOn_nonlinearHalfTime hp ⟨halfTurnPeak_pos hp hlam hh, Or.inr hu₁_ho⟩
        ⟨huPk_pos, Or.inr huPk_ho⟩ hu₁_lt_uPk
    have ha_lt_2T : a < 2 * nonlinearHalfTime p lam uPk := by
      have hlt_half := strictAntiOn_nonlinearHalfTime hp ⟨huPk_pos, Or.inr huPk_ho⟩
        ⟨fullTurnPeak_pos hp hlam hh, Or.inr hu₀_ho⟩ huPk_lt_u₀
      dsimp [a]; linarith [ht₀]
    obtain ⟨_, _, _, _, _, _, hpos_oo, _⟩ :=
      nonlinearOrbitByPeak_properties hp huPk_pos (Or.inr huPk_ho)
    obtain ⟨_, hd_neg, _⟩ := nonlinearOrbitByPeakDeriv_signs hp hlam huPk_ho
    exact ⟨hpos_oo a ⟨ha_pos, ha_lt_2T⟩, hd_neg a ⟨hT_lt_a, ha_lt_2T.le⟩⟩
  · rw [forwardShootingMap_of_pos hv₀_pos, peakOfEnergy_fullTurnVel hp hlam hh]
    obtain ⟨_, _, _, _, hu2T, _, _, _⟩ :=
      nonlinearOrbitByPeak_properties hp (fullTurnPeak_pos hp hlam hh) (Or.inr hu₀_ho)
    have hsym := nonlinearOrbitByPeak_deriv_symm hp (fullTurnPeak_pos hp hlam hh)
      (Or.inr hu₀_ho) 0
    dsimp only at hsym
    rw [sub_zero, ← peakOfEnergy_fullTurnVel hp hlam hh,
      nonlinearOrbitByPeakDeriv_zero_eq_vel hp hlam hv₀_pos,
      peakOfEnergy_fullTurnVel hp hlam hh] at hsym
    rw [show a = 2 * nonlinearHalfTime p lam (fullTurnPeak p lam h) from ht₀.symm, hu2T, hsym]

/-- Every point on `forwardShootingCurve p lam h` lies in the closed right half-plane `u ≥ 0`. -/
theorem forwardShootingCurve_subset_rightHalfPlane {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∀ q ∈ forwardShootingCurve p lam h, 0 ≤ q.1 := by
  rintro q ⟨v, hv, rfl⟩
  obtain ⟨_, hQ1, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  have hv₁_lt : halfTurnVel p lam h < fullTurnVel p lam h := halfTurnVel_lt_fullTurnVel hp hlam hh
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simp
  · rcases lt_trichotomy v (halfTurnVel p lam h) with hlt₁ | rfl | hgt₁
    · exact (hQ1 v ⟨hv_pos, hlt₁⟩).1.le
    · rw [hv₁_eq]; exact (halfTurnPeak_pos hp hlam hh).le
    · rcases eq_or_lt_of_le hv.2 with rfl | hlt₀
      · simp [hv₀_eq]
      · exact (hQ4 v ⟨hgt₁, hlt₀⟩).1.le

/-- Any positive velocity in `(0, fullTurnVel p lam h]` sent by
`forwardShootingMap p lam ((1 - h) / 2)` onto `w = 0` equals `halfTurnVel p lam h`. -/
theorem eq_halfTurnVel_of_forwardShootingMap_snd_eq_zero {p lam h v : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) (hv_mem : v ∈ Ioc 0 (fullTurnVel p lam h))
    (hz : (forwardShootingMap p lam ((1 - h) / 2) v).2 = 0) :
    v = halfTurnVel p lam h := by
  obtain ⟨_, hQ1, _, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  have hv₀_pos : 0 < fullTurnVel p lam h := (fullTurnVel_spec hp hlam hh).1
  rcases lt_trichotomy v (halfTurnVel p lam h) with hlt | rfl | hgt
  · linarith [(hQ1 v ⟨hv_mem.1, hlt⟩).2, hz]
  · rfl
  · rcases eq_or_lt_of_le hv_mem.2 with rfl | hlt₀
    · rw [hv₀_eq] at hz; linarith
    · linarith [(hQ4 v ⟨hgt, hlt₀⟩).2, hz]

/-- `halfTurnVel p lam h` is the unique positive velocity in `(0, fullTurnVel p lam h]` sent by
`forwardShootingMap p lam ((1 - h) / 2)` onto the horizontal axis `w = 0`. -/
theorem existsUnique_vel_forwardShootingMap_snd_eq_zero {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃! v : ℝ, v ∈ Ioc 0 (fullTurnVel p lam h) ∧
      (forwardShootingMap p lam ((1 - h) / 2) v).2 = 0 := by
  obtain ⟨_, _, hv₁_eq, _, _⟩ := forwardShootingMap_quadrants hp hlam hh
  refine ⟨halfTurnVel p lam h,
    ⟨⟨(halfTurnVel_spec hp hlam hh).1, (halfTurnVel_lt_fullTurnVel hp hlam hh).le⟩,
      by rw [hv₁_eq]⟩,
    fun v ⟨hv_mem, hz⟩ ↦ eq_halfTurnVel_of_forwardShootingMap_snd_eq_zero hp hlam hh hv_mem hz⟩

/-! ### 3. Horizontal-Axis Reflection and Source-Errata Counterexamples -/

/-- Exact horizontal-axis reflection law relating `backwardShootingCurve` and
`forwardShootingCurve`: `(u, w) ∈ backwardShootingCurve p lam h` if and only if
`(u, -w) ∈ forwardShootingCurve p lam h`. -/
theorem mem_backwardShootingCurve_iff {p lam h u w : ℝ} :
    (u, w) ∈ backwardShootingCurve p lam h ↔ (u, -w) ∈ forwardShootingCurve p lam h := by
  rw [mem_backwardShootingCurve_image_iff, mem_forwardShootingCurve_iff]
  have h1 : (1 : ℝ) - (1 + h) / 2 = (1 - h) / 2 := by ring
  constructor
  · rintro ⟨vNeg, hvNeg, heq⟩
    rw [backwardShootingMap_eq_reflect, h1] at heq
    refine ⟨-vNeg, ⟨by linarith [hvNeg.2], by linarith [hvNeg.1]⟩, ?_⟩
    exact Prod.ext (by simpa using congrArg Prod.fst heq)
      (by have hs := congrArg Prod.snd heq; dsimp only at hs; linarith)
  · rintro ⟨v, hv, heq⟩
    refine ⟨-v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    rw [backwardShootingMap_eq_reflect, h1, neg_neg, heq]
    simp

/-- Every point on `backwardShootingCurve p lam h` lies in the closed right half-plane `u ≥ 0`. -/
theorem backwardShootingCurve_subset_rightHalfPlane {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∀ q ∈ backwardShootingCurve p lam h, 0 ≤ q.1 := by
  rintro ⟨u, w⟩ hmem
  exact forwardShootingCurve_subset_rightHalfPlane hp hlam hh (u, -w)
    (mem_backwardShootingCurve_iff.mp hmem)

/-- Counterexample to the vertical-axis reflection formula printed on line 1321 of the source
preprint: `(halfTurnPeak p lam h, 0)` belongs to `backwardShootingCurve p lam h`, whereas
`(-halfTurnPeak p lam h, 0)` does not belong to `forwardShootingCurve p lam h`. -/
theorem exists_mem_backwardShootingCurve_neg_fst_notMem {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (halfTurnPeak p lam h, 0) ∈ backwardShootingCurve p lam h ∧
      (-halfTurnPeak p lam h, 0) ∉ forwardShootingCurve p lam h := by
  obtain ⟨_, _, hv₁_eq, _, _⟩ := forwardShootingMap_quadrants hp hlam hh
  have hv₁_mem : halfTurnVel p lam h ∈ Icc 0 (fullTurnVel p lam h) :=
    ⟨(halfTurnVel_spec hp hlam hh).1.le, (halfTurnVel_lt_fullTurnVel hp hlam hh).le⟩
  have hmem_fwd : (halfTurnPeak p lam h, 0) ∈ forwardShootingCurve p lam h :=
    ⟨halfTurnVel p lam h, hv₁_mem, hv₁_eq⟩
  refine ⟨mem_backwardShootingCurve_iff.mpr (by simpa using hmem_fwd), fun hneg ↦ ?_⟩
  have hnn := forwardShootingCurve_subset_rightHalfPlane hp hlam hh _ hneg
  linarith [halfTurnPeak_pos hp hlam hh, hnn]

/-- Along the positive horizontal axis `u > 0, w = 0`, `backwardShootingCurve` and
`forwardShootingCurve` intersect uniquely at `(halfTurnPeak p lam h, 0)`. -/
theorem backwardShootingCurve_inter_forwardShootingCurve_posAxis {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (backwardShootingCurve p lam h ∩ forwardShootingCurve p lam h) ∩
      { q : ℝ × ℝ | 0 < q.1 ∧ q.2 = 0 } = {(halfTurnPeak p lam h, 0)} := by
  obtain ⟨h0, _, hv₁_eq, _, _⟩ := forwardShootingMap_quadrants hp hlam hh
  have hv₁_mem : halfTurnVel p lam h ∈ Icc 0 (fullTurnVel p lam h) :=
    ⟨(halfTurnVel_spec hp hlam hh).1.le, (halfTurnVel_lt_fullTurnVel hp hlam hh).le⟩
  ext ⟨u, w⟩
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, ⟨v, hv_icc, hv_eq⟩⟩, hu_pos, rfl⟩
    have hv_pos : 0 < v := by
      rcases eq_or_lt_of_le hv_icc.1 with rfl | hpos
      · rw [h0] at hv_eq
        linarith [congrArg Prod.fst hv_eq]
      · exact hpos
    have hv_eq_v₁ : v = halfTurnVel p lam h :=
      eq_halfTurnVel_of_forwardShootingMap_snd_eq_zero hp hlam hh ⟨hv_pos, hv_icc.2⟩
        (by rw [hv_eq])
    rw [hv_eq_v₁, hv₁_eq] at hv_eq
    exact ⟨(congrArg Prod.fst hv_eq).symm, rfl⟩
  · rintro ⟨rfl, rfl⟩
    have hmem_fwd : (halfTurnPeak p lam h, 0) ∈ forwardShootingCurve p lam h :=
      ⟨halfTurnVel p lam h, hv₁_mem, hv₁_eq⟩
    exact ⟨⟨mem_backwardShootingCurve_iff.mpr (by simpa using hmem_fwd), hmem_fwd⟩,
      halfTurnPeak_pos hp hlam hh, rfl⟩

/-- Counterexample to the unrestricted singleton intersection formula printed on line 1334 of the
source preprint: `(0, 0)` belongs to `backwardShootingCurve p lam h ∩ forwardShootingCurve p lam h`
and is distinct from `(halfTurnPeak p lam h, 0)`. -/
theorem zero_mem_backward_inter_forward_ne_halfTurnPeak {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    (0, 0) ∈ backwardShootingCurve p lam h ∩ forwardShootingCurve p lam h ∧
      (0, 0) ≠ (halfTurnPeak p lam h, 0) := by
  have hmem_fwd : (0, 0) ∈ forwardShootingCurve p lam h :=
    ⟨0, ⟨le_rfl, (fullTurnVel_spec hp hlam hh).1.le⟩, forwardShootingMap_of_nonpos le_rfl⟩
  refine ⟨⟨mem_backwardShootingCurve_iff.mpr (by simpa using hmem_fwd), hmem_fwd⟩, fun heq ↦ ?_⟩
  linarith [halfTurnPeak_pos hp hlam hh, congrArg Prod.fst heq]

/-! ### 4. Unique Intersections with Open Saddle Rays -/

private lemma rpow_one_sub_lt_of_lt {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hlt : a < b) :
    b ^ (1 - p) < a ^ (1 - p) := by
  have hb : 0 < b := ha.trans hlt
  rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_lt_rpow ha.le hlt (sub_pos.mpr hp))

private lemma unstableRatio_strictMonoOn {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    let ρ := fun uPlus : ℝ ↦ ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1))
    (∀ u ∈ Ioi (homoclinicPeak p lam), ρ u ∈ Ioo 0 1) ∧
      StrictMonoOn ρ (Ioi (homoclinicPeak p lam)) := by
  dsimp only
  set ρ := fun uPlus : ℝ ↦ ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1))
  have hp1 : 0 < p + 1 := by linarith
  have hho_pos : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hbase_ho : (p + 1) * (lam / 2) * homoclinicPeak p lam ^ (1 - p) + 1 = 0 := by
    have hinv : homoclinicPeak p lam ^ (1 - p) = (homoclinicPeak p lam ^ (p - 1))⁻¹ := by
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hho_pos.le]
    rw [hinv, homoclinicPeak_rpow_sub_one hp hlam]
    field_simp [hlam.ne, hp1.ne']
    ring
  have hbase_ioo : ∀ u ∈ Ioi (homoclinicPeak p lam),
      (p + 1) * (lam / 2) * u ^ (1 - p) + 1 ∈ Ioo (0 : ℝ) 1 := fun u hu ↦ by
    have hu_pos : 0 < u := hho_pos.trans hu
    have hrp_lt : u ^ (1 - p) < homoclinicPeak p lam ^ (1 - p) :=
      rpow_one_sub_lt_of_lt hp hho_pos hu
    have hcoef_neg : (p + 1) * (lam / 2) < 0 := mul_neg_of_pos_of_neg hp1 (by linarith)
    have hgt : (p + 1) * (lam / 2) * homoclinicPeak p lam ^ (1 - p) <
        (p + 1) * (lam / 2) * u ^ (1 - p) :=
      mul_lt_mul_of_neg_left hrp_lt hcoef_neg
    have hneg_term : (p + 1) * (lam / 2) * u ^ (1 - p) < 0 :=
      mul_neg_of_neg_of_pos hcoef_neg (Real.rpow_pos_of_pos hu_pos _)
    exact ⟨by linarith [hbase_ho], by linarith⟩
  refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ hlt ↦ ?_⟩
  · obtain ⟨hb0, hb1⟩ := hbase_ioo u hu
    exact ⟨Real.rpow_pos_of_pos hb0 _, Real.rpow_lt_one hb0.le hb1 (by positivity)⟩
  · have hu₁_pos : 0 < u₁ := hho_pos.trans hu₁
    have hrp_lt : u₂ ^ (1 - p) < u₁ ^ (1 - p) :=
      rpow_one_sub_lt_of_lt hp hu₁_pos hlt
    have hcoef_neg : (p + 1) * (lam / 2) < 0 := mul_neg_of_pos_of_neg hp1 (by linarith)
    have hb₁_pos : 0 < (p + 1) * (lam / 2) * u₁ ^ (1 - p) + 1 := (hbase_ioo u₁ hu₁).1
    have hb_lt : (p + 1) * (lam / 2) * u₁ ^ (1 - p) + 1 <
        (p + 1) * (lam / 2) * u₂ ^ (1 - p) + 1 := by
      linarith [mul_lt_mul_of_neg_left hrp_lt hcoef_neg]
    exact Real.rpow_lt_rpow hb₁_pos.le hb_lt (div_pos one_pos hp1)

/-- Strict decrease with respect to the peak `uPlus > homoclinicPeak p lam` of the arc transit time
from the `unstableRay` crossing amplitude `uOmega(uPlus)` to `uPlus`. -/
theorem strictAntiOn_nonlinearArcTime_unstable {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    StrictAntiOn
      (fun uPlus ↦ nonlinearArcTime p lam uPlus
        (((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1)) * uPlus))
      (Ioi (homoclinicPeak p lam)) := by
  obtain ⟨hρ_ioo, hρ_mono⟩ := unstableRatio_strictMonoOn hp hlam
  set ρ := fun uPlus : ℝ ↦ ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1))
  have hho_pos : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only
  have hu₁_pos : 0 < u₁ := hho_pos.trans hu₁
  have hu₂_pos : 0 < u₂ := hho_pos.trans hu₂
  obtain ⟨hρ₁0, hρ₁1⟩ := hρ_ioo u₁ hu₁
  obtain ⟨hρ₂0, hρ₂1⟩ := hρ_ioo u₂ hu₂
  have hρ_lt : ρ u₁ < ρ u₂ := hρ_mono hu₁ hu₂ hlt
  rw [nonlinearArcTime_def, nonlinearArcTime_def, mul_div_cancel_right₀ _ hu₁_pos.ne',
    mul_div_cancel_right₀ _ hu₂_pos.ne']
  have hi₁_all := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₁_pos (Or.inr hu₁)
    hρ₁0.le hρ₁1.le
  have hi₂ := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₂_pos (Or.inr hu₂)
    hρ₂0.le hρ₂1.le
  have hsubA : uIcc (ρ u₁) (ρ u₂) ⊆ uIcc (ρ u₁) 1 := by
    rw [uIcc_of_le hρ_lt.le, uIcc_of_le hρ₁1.le]
    exact Icc_subset_Icc le_rfl hρ₂1.le
  have hsubB : uIcc (ρ u₂) 1 ⊆ uIcc (ρ u₁) 1 := by
    rw [uIcc_of_le hρ₂1.le, uIcc_of_le hρ₁1.le]
    exact Icc_subset_Icc hρ_lt.le le_rfl
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hi₁_all.mono_set hsubA) (hi₁_all.mono_set hsubB)).symm
  have hnn_left : 0 ≤ ∫ s in (ρ u₁)..(ρ u₂), (Real.sqrt (nonlinearKernel p lam u₁ s))⁻¹ :=
    intervalIntegral.integral_nonneg hρ_lt.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hlt_right : (∫ s in (ρ u₂)..1, (Real.sqrt (nonlinearKernel p lam u₂ s))⁻¹) <
      ∫ s in (ρ u₂)..1, (Real.sqrt (nonlinearKernel p lam u₁ s))⁻¹ := by
    rw [← sub_pos, ← intervalIntegral.integral_sub (hi₁_all.mono_set hsubB) hi₂]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hi₁_all.mono_set hsubB).sub hi₂) (fun s hs ↦ ?_) hρ₂1
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hρ₂0.trans hs.1, hs.2⟩
    have hK₁ : 0 < nonlinearKernel p lam u₁ s :=
      (mul_pos (nonlinearKernel_peak_coeff_pos hp hu₁_pos (Or.inr hu₁))
        (by nlinarith [hs01.1, hs01.2])).trans_le
        (nonlinearKernel_lb_of_one_lt hp hu₁_pos (Ioo_subset_Icc_self hs01))
    have hK_lt : nonlinearKernel p lam u₁ s < nonlinearKernel p lam u₂ s := by
      rw [nonlinearKernel_apply, nonlinearKernel_apply]
      have hpow : u₁ ^ (p - 1) < u₂ ^ (p - 1) :=
        Real.rpow_lt_rpow hu₁_pos.le hlt (sub_pos.mpr hp)
      have h1s : 0 < 1 - s ^ (p + 1) :=
        sub_pos.mpr (Real.rpow_lt_one hs01.1.le hs01.2 (by linarith))
      have hmul := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left hpow
          (div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < p + 1))) h1s
      linarith
    exact sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr hK₁) (Real.sqrt_lt_sqrt hK₁.le hK_lt))
  linarith

/-- `forwardShootingCurve p lam h` intersects `unstableRay lam \ {(0, 0)}` at a single point. -/
theorem existsUnique_mem_forwardShootingCurve_inter_unstableRay {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ × ℝ, q ∈ forwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}) := by
  set a := (1 - h) / 2
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  set μ := Real.sqrt (-lam)
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hv₁_pos : 0 < v₁ := (halfTurnVel_spec hp hlam hh).1
  have hv₁_lt_v₀ : v₁ < v₀ := halfTurnVel_lt_fullTurnVel hp hlam hh
  obtain ⟨h0, hQ1, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  have hcont_map : ContinuousOn (forwardShootingMap p lam a) (Icc 0 v₀) :=
    continuousOn_forwardShootingMap hp hlam hh ha_pos.le
  -- Step 1: Existence via Gronwall small-velocity estimate + IVT on [vSmall, v₁]
  let C := Real.exp ((1 + |lam| + p * fullTurnPeak p lam h ^ (p - 1)) * a)
  have hC_pos : 0 < C := Real.exp_pos _
  have hp1_pos : 0 < p + 1 := by linarith
  let vSmall := min (v₁ / 2) (((p + 1) / (4 * C ^ (p + 1))) ^ (1 / (p - 1)))
  have hvS_pos : 0 < vSmall := lt_min (half_pos hv₁_pos)
    (Real.rpow_pos_of_pos (div_pos hp1_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hC_pos _)))
      _)
  have hvS_lt_v₁ : vSmall < v₁ := (min_le_left _ _).trans_lt (half_lt_self hv₁_pos)
  let g : ℝ → ℝ := fun v ↦
    (forwardShootingMap p lam a v).2 - μ * (forwardShootingMap p lam a v).1
  have hg_cont : ContinuousOn g (Icc vSmall v₁) := by
    have hsub : Icc vSmall v₁ ⊆ Icc 0 v₀ := Icc_subset_Icc hvS_pos.le (hv₁_lt_v₀.le)
    exact (continuous_snd.comp_continuousOn (hcont_map.mono hsub)).sub
      (continuousOn_const.mul (continuous_fst.comp_continuousOn (hcont_map.mono hsub)))
  have hg_v₁ : g v₁ < 0 := by
    dsimp [g]; rw [hv₁_eq]; dsimp only
    linarith [mul_pos hμ_pos (halfTurnPeak_pos hp hlam hh)]
  have hg_vS : 0 < g vSmall := by
    obtain ⟨huS_pos, hwS_pos⟩ := hQ1 vSmall ⟨hvS_pos, hvS_lt_v₁⟩
    obtain ⟨_, hgr⟩ := dist_forwardShootingMap_le hp hlam hh ha_pos.le
      ⟨hvS_pos.le, (hvS_lt_v₁.trans hv₁_lt_v₀).le⟩ ⟨le_rfl, (hv₁_pos.trans hv₁_lt_v₀).le⟩
    rw [h0] at hgr
    simp only [sub_zero] at hgr
    have hu_le : (forwardShootingMap p lam a vSmall).1 ≤ vSmall * C := by
      rw [abs_of_pos huS_pos, abs_of_pos hvS_pos] at hgr
      linarith [abs_nonneg (forwardShootingMap p lam a vSmall).2]
    set uPkS := peakOfEnergy p lam (vSmall ^ 2 / 2)
    have huPkS_ho : homoclinicPeak p lam < uPkS :=
      peakOfEnergy_gt_of_pos hp hlam (by positivity)
    have ha_lt_TS : a < nonlinearHalfTime p lam uPkS := by
      have huPkS_lt : uPkS < halfTurnPeak p lam h := by
        rw [← peakOfEnergy_halfTurnVel hp hlam hh]
        exact strictMonoOn_peakOfEnergy hp hlam
          (show (0 : ℝ) ≤ vSmall ^ 2 / 2 by positivity)
          (show (0 : ℝ) ≤ halfTurnVel p lam h ^ 2 / 2 by positivity)
          (div_lt_div_of_pos_right (sq_lt_sq₀ hvS_pos.le hv₁_pos.le |>.mpr hvS_lt_v₁) zero_lt_two)
      rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from
        (halfTurnPeak_spec hp hlam hh).2.symm]
      exact strictAntiOn_nonlinearHalfTime hp
        ⟨(homoclinicPeak_pos hp hlam).trans huPkS_ho, Or.inr huPkS_ho⟩
        ⟨halfTurnPeak_pos hp hlam hh, Or.inr (halfTurnPeak_spec hp hlam hh).1⟩ huPkS_lt
    have hE_eq := nonlinearOrbitByPeak_energy_eq_on_Icc hp hlam huPkS_ho
      ⟨ha_pos.le, by linarith⟩
    rw [(peakOfEnergy_spec hp hlam (by positivity : (0 : ℝ) ≤ vSmall ^ 2 / 2)).2] at hE_eq
    have hmap_S := forwardShootingMap_of_pos (p := p) (lam := lam) (t := a) hvS_pos
    set uS := (forwardShootingMap p lam a vSmall).1
    set wS := (forwardShootingMap p lam a vSmall).2
    have hE_S : nonlinearEnergy p lam uS wS = vSmall ^ 2 / 2 := by
      dsimp [uS, wS]; rw [hmap_S]; exact hE_eq
    have hvS_rpow_le : vSmall ^ (p - 1) ≤ (p + 1) / (4 * C ^ (p + 1)) := by
      have hle := min_le_right (v₁ / 2) (((p + 1) / (4 * C ^ (p + 1))) ^ (1 / (p - 1)))
      have hr := Real.rpow_le_rpow hvS_pos.le hle (sub_pos.mpr hp).le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hp).ne',
        Real.rpow_one] at hr
    have huS_rpow_lt : uS ^ (p + 1) / (p + 1) < vSmall ^ 2 / 2 := by
      have h1 : uS ^ (p + 1) ≤ (vSmall * C) ^ (p + 1) :=
        Real.rpow_le_rpow huS_pos.le hu_le hp1_pos.le
      have hv_pow : vSmall ^ (p + 1) = vSmall ^ 2 * vSmall ^ (p - 1) := by
        conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
        rw [Real.rpow_add hvS_pos, Real.rpow_two]
      have h2 : (vSmall * C) ^ (p + 1) = vSmall ^ 2 * (vSmall ^ (p - 1) * C ^ (p + 1)) := by
        rw [Real.mul_rpow hvS_pos.le hC_pos.le, hv_pow]; ring
      have h3 : vSmall ^ (p - 1) * C ^ (p + 1) / (p + 1) ≤ 1 / 4 := by
        have hm := mul_le_mul_of_nonneg_right hvS_rpow_le (Real.rpow_nonneg hC_pos.le (p + 1))
        have hd := div_le_div_of_nonneg_right hm hp1_pos.le
        have hid : (p + 1) / (4 * C ^ (p + 1)) * C ^ (p + 1) / (p + 1) = 1 / 4 := by
          have hCp : C ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hC_pos _).ne'
          field_simp [hp1_pos.ne', hCp]
        rwa [hid] at hd
      calc uS ^ (p + 1) / (p + 1)
          ≤ vSmall ^ 2 * (vSmall ^ (p - 1) * C ^ (p + 1) / (p + 1)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (h1.trans_eq h2) hp1_pos.le
        _ ≤ vSmall ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ < vSmall ^ 2 / 2 := by nlinarith [sq_pos_of_pos hvS_pos]
    rw [nonlinearEnergy_apply] at hE_S
    have hw_sq_gt : (μ * uS) ^ 2 < wS ^ 2 := by
      have hμ_sq : (μ * uS) ^ 2 = -lam * uS ^ 2 := by
        dsimp [μ]; rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
      rw [hμ_sq]; linarith
    have hlt_w : μ * uS < wS :=
      (sq_lt_sq₀ (mul_nonneg hμ_pos.le huS_pos.le) hwS_pos.le).mp hw_sq_gt
    dsimp [g]; linarith
  obtain ⟨vEx, hvEx_mem, hg_zero⟩ := intermediate_value_Icc' hvS_lt_v₁.le hg_cont
    ⟨hg_v₁.le, hg_vS.le⟩
  have hvEx_lt_v₁ : vEx < v₁ := lt_of_le_of_ne hvEx_mem.2 fun heq ↦ by linarith [heq ▸ hg_zero]
  have hvEx_ioo : vEx ∈ Ioo 0 v₁ := ⟨hvS_pos.trans_le hvEx_mem.1, hvEx_lt_v₁⟩
  obtain ⟨huEx_pos, _⟩ := hQ1 vEx hvEx_ioo
  let qEx := forwardShootingMap p lam a vEx
  have hqEx_mem : qEx ∈ forwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}) := by
    rw [mem_inter_iff, Set.mem_sdiff, mem_unstableRay_iff]
    refine ⟨⟨vEx, ⟨hvEx_ioo.1.le, (hvEx_ioo.2.trans hv₁_lt_v₀).le⟩, rfl⟩,
      ⟨huEx_pos.le, ?_⟩, ?_⟩
    · dsimp [g, qEx, a] at hg_zero ⊢; linarith
    · simp only [mem_singleton_iff, Prod.ext_iff]
      intro h0_eq; dsimp [qEx, a] at h0_eq; linarith [h0_eq.1, huEx_pos]
  -- Step 2: Uniqueness via strictAntiOn_nonlinearVelTime_unstable
  have hvel_eq : ∀ q ∈ forwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}),
      0 < q.1 ∧ q.2 = μ * q.1 ∧ nonlinearVelTime p lam q.1 (μ * q.1) = a := by
    rintro ⟨u, w⟩ hq_mem
    rw [mem_inter_iff, Set.mem_sdiff, mem_unstableRay_iff] at hq_mem
    rcases hq_mem with ⟨⟨v, hv_icc, hv_eq⟩, ⟨hu_nn, hw_ray⟩, hne0⟩
    dsimp only at hu_nn hw_ray ⊢
    have hu_pos : 0 < u := lt_of_le_of_ne hu_nn fun hu0 ↦
      hne0 <| Prod.ext hu0.symm (by rw [hw_ray, ← hu0, mul_zero])
    have hw_pos : 0 < w := by rw [hw_ray]; exact mul_pos hμ_pos hu_pos
    have hv_ioo : v ∈ Ioo 0 v₁ := by
      rcases eq_or_lt_of_le hv_icc.1 with rfl | hv_pos
      · rw [h0] at hv_eq; linarith [congrArg Prod.fst hv_eq]
      · refine ⟨hv_pos, ?_⟩
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hv₁_eq] at hv_eq; linarith [congrArg Prod.snd hv_eq]
        · rcases eq_or_lt_of_le hv_icc.2 with rfl | hlt₀
          · rw [hv₀_eq] at hv_eq; linarith [congrArg Prod.fst hv_eq]
          · have hneg := (hQ4 v ⟨hgt, hlt₀⟩).2
            rw [hv_eq] at hneg; linarith
    set uPk := peakOfEnergy p lam (v ^ 2 / 2)
    have huPk_ho : homoclinicPeak p lam < uPk :=
      peakOfEnergy_gt_of_pos hp hlam (div_pos (sq_pos_of_pos hv_ioo.1) zero_lt_two)
    have ha_lt_T : a < nonlinearHalfTime p lam uPk := by
      have huPk_lt : uPk < halfTurnPeak p lam h := by
        rw [← peakOfEnergy_halfTurnVel hp hlam hh]
        exact strictMonoOn_peakOfEnergy hp hlam
          (show (0 : ℝ) ≤ v ^ 2 / 2 by positivity)
          (show (0 : ℝ) ≤ halfTurnVel p lam h ^ 2 / 2 by positivity)
          (div_lt_div_of_pos_right (sq_lt_sq₀ hv_ioo.1.le hv₁_pos.le |>.mpr hv_ioo.2) zero_lt_two)
      rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from
        (halfTurnPeak_spec hp hlam hh).2.symm]
      exact strictAntiOn_nonlinearHalfTime hp
        ⟨(homoclinicPeak_pos hp hlam).trans huPk_ho, Or.inr huPk_ho⟩
        ⟨halfTurnPeak_pos hp hlam hh, Or.inr (halfTurnPeak_spec hp hlam hh).1⟩ huPk_lt
    rw [forwardShootingMap_of_pos hv_ioo.1] at hv_eq
    have hu_orb : nonlinearOrbitByPeak p lam uPk a = u := congrArg Prod.fst hv_eq
    have hw_orb : nonlinearOrbitByPeakDeriv p lam uPk a = w := congrArg Prod.snd hv_eq
    have hE_a := nonlinearOrbitByPeak_energy_eq_on_Icc hp hlam huPk_ho
      ⟨ha_pos.le, by linarith⟩
    rw [hu_orb, hw_orb, hw_ray] at hE_a
    obtain ⟨uPlus, huPlus_ho, _, _, _, hE_om, huPlus_E, hu_lt_uPlus, _, _, heval_u, _⟩ :=
      unstableRay_orbit_decomposition hp hlam hu_pos
    have huPlus_eq : uPlus = uPk := by
      have h1 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam huPlus_ho.le huPlus_E
      have h2 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam huPk_ho.le (hE_a.symm.trans hE_om)
      exact h1.symm.trans h2
    rw [huPlus_eq] at heval_u hu_lt_uPlus huPlus_E
    obtain ⟨hxEll_mem, _, _⟩ := nonlinearOrbitByPeak_eval_at_velTime hp
      ((homoclinicPeak_pos hp hlam).trans huPk_ho) (Or.inr huPk_ho) hu_pos hu_lt_uPlus
      (mul_pos hμ_pos hu_pos) (hE_om.trans huPlus_E.symm)
    obtain ⟨_, _, hmono⟩ := nonlinearOrbitByPeakDeriv_signs hp hlam huPk_ho
    have ht_eq : nonlinearVelTime p lam u (μ * u) = a :=
      hmono.injOn ⟨hxEll_mem.1.le, hxEll_mem.2.le⟩ ⟨ha_pos.le, ha_lt_T.le⟩
        (heval_u.trans hu_orb.symm)
    exact ⟨hu_pos, hw_ray, ht_eq⟩
  refine ⟨qEx, hqEx_mem, fun q hq ↦ ?_⟩
  obtain ⟨hq1_pos, hq2_eq, hqt⟩ := hvel_eq q hq
  obtain ⟨hqEx1_pos, hqEx2_eq, hqExt⟩ := hvel_eq qEx hqEx_mem
  have hu_eq : q.1 = qEx.1 :=
    (strictAntiOn_nonlinearVelTime_unstable hp hlam).injOn hq1_pos hqEx1_pos
      (hqt.trans hqExt.symm)
  ext
  · exact hu_eq
  · rw [hq2_eq, hqEx2_eq, hu_eq]

/-- `forwardShootingCurve p lam h` intersects `stableRay lam \ {(0, 0)}` at a single point. -/
theorem existsUnique_mem_forwardShootingCurve_inter_stableRay {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ × ℝ, q ∈ forwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}) := by
  set a := (1 - h) / 2
  set v₁ := halfTurnVel p lam h
  set v₀ := fullTurnVel p lam h
  set μ := Real.sqrt (-lam)
  have ha_pos : 0 < a := by dsimp [a]; linarith [hh.2]
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hv₁_pos : 0 < v₁ := (halfTurnVel_spec hp hlam hh).1
  have hv₁_lt_v₀ : v₁ < v₀ := halfTurnVel_lt_fullTurnVel hp hlam hh
  have hv₀_pos : 0 < v₀ := hv₁_pos.trans hv₁_lt_v₀
  obtain ⟨h0, hQ1, hv₁_eq, hQ4, hv₀_eq⟩ := forwardShootingMap_quadrants hp hlam hh
  have hcont_map : ContinuousOn (forwardShootingMap p lam a) (Icc 0 v₀) :=
    continuousOn_forwardShootingMap hp hlam hh ha_pos.le
  -- Step 1: Existence via IVT on [v₁, v₀]
  let g : ℝ → ℝ := fun v ↦
    (forwardShootingMap p lam a v).2 + μ * (forwardShootingMap p lam a v).1
  have hg_cont : ContinuousOn g (Icc v₁ v₀) := by
    have hsub : Icc v₁ v₀ ⊆ Icc 0 v₀ := Icc_subset_Icc hv₁_pos.le le_rfl
    exact (continuous_snd.comp_continuousOn (hcont_map.mono hsub)).add
      (continuousOn_const.mul (continuous_fst.comp_continuousOn (hcont_map.mono hsub)))
  have hg_v₁ : 0 < g v₁ := by
    dsimp [g]; rw [hv₁_eq]; dsimp only
    linarith [mul_pos hμ_pos (halfTurnPeak_pos hp hlam hh)]
  have hg_v₀ : g v₀ < 0 := by
    dsimp [g]; rw [hv₀_eq]; dsimp only; linarith
  obtain ⟨vEx, hvEx_mem, hg_zero⟩ := intermediate_value_Icc' hv₁_lt_v₀.le hg_cont
    ⟨hg_v₀.le, hg_v₁.le⟩
  have hvEx_gt_v₁ : v₁ < vEx := lt_of_le_of_ne hvEx_mem.1 fun heq ↦ by linarith [heq ▸ hg_zero]
  have hvEx_lt_v₀ : vEx < v₀ := lt_of_le_of_ne hvEx_mem.2 fun heq ↦ by linarith [heq ▸ hg_zero]
  obtain ⟨huEx_pos, _⟩ := hQ4 vEx ⟨hvEx_gt_v₁, hvEx_lt_v₀⟩
  let qEx := forwardShootingMap p lam a vEx
  have hqEx_mem : qEx ∈ forwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}) := by
    rw [mem_inter_iff, Set.mem_sdiff, mem_stableRay_iff]
    refine ⟨⟨vEx, ⟨(hv₁_pos.trans hvEx_gt_v₁).le, hvEx_lt_v₀.le⟩, rfl⟩,
      ⟨huEx_pos.le, ?_⟩, ?_⟩
    · dsimp [g, qEx, a] at hg_zero ⊢; linarith
    · simp only [mem_singleton_iff, Prod.ext_iff]
      intro h0_eq; dsimp [qEx, a] at h0_eq; linarith [h0_eq.1, huEx_pos]
  -- Step 2: Uniqueness via strictAntiOn of nonlinearHalfTime + nonlinearArcTime
  let ρ := fun uPlus : ℝ ↦ ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1))
  let F := fun uPlus : ℝ ↦
    nonlinearHalfTime p lam uPlus + nonlinearArcTime p lam uPlus (ρ uPlus * uPlus)
  have hF_anti : StrictAntiOn F (Ioi (homoclinicPeak p lam)) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have h1 := strictAntiOn_nonlinearHalfTime (lam := lam) hp
      ⟨(homoclinicPeak_pos hp hlam).trans hx₁, Or.inr hx₁⟩
      ⟨(homoclinicPeak_pos hp hlam).trans hx₂, Or.inr hx₂⟩ hlt
    have h2 := strictAntiOn_nonlinearArcTime_unstable hp hlam hx₁ hx₂ hlt
    dsimp [F]; linarith
  have hpeak_eq : ∀ q ∈ forwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}),
      ∃ uPlus > homoclinicPeak p lam,
        q.1 = ρ uPlus * uPlus ∧ q.2 = -μ * q.1 ∧ F uPlus = a := by
    rintro ⟨u, w⟩ hq_mem
    rw [mem_inter_iff, Set.mem_sdiff, mem_stableRay_iff] at hq_mem
    rcases hq_mem with ⟨⟨v, hv_icc, hv_eq⟩, ⟨hu_nn, hw_ray⟩, hne0⟩
    dsimp only at hu_nn hw_ray ⊢
    have hu_pos : 0 < u := lt_of_le_of_ne hu_nn fun hu0 ↦
      hne0 <| Prod.ext hu0.symm (by rw [hw_ray, ← hu0, mul_zero])
    have hw_neg : w < 0 := by rw [hw_ray]; nlinarith [mul_pos hμ_pos hu_pos]
    have hv_ioo : v ∈ Ioo v₁ v₀ := by
      have hv_pos : 0 < v := by
        rcases eq_or_lt_of_le hv_icc.1 with rfl | hpos
        · rw [h0] at hv_eq; linarith [congrArg Prod.fst hv_eq]
        · exact hpos
      have hv_gt₁ : v₁ < v := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hv₁_eq] at hv_eq; linarith [congrArg Prod.snd hv_eq]
        · have hpos := (hQ1 v ⟨hv_pos, hlt⟩).2
          rw [hv_eq] at hpos; linarith
      have hv_lt₀ : v < v₀ := by
        rcases eq_or_lt_of_le hv_icc.2 with rfl | hlt
        · rw [hv₀_eq] at hv_eq; linarith [congrArg Prod.fst hv_eq]
        · exact hlt
      exact ⟨hv_gt₁, hv_lt₀⟩
    have hv_pos : 0 < v := hv₁_pos.trans hv_ioo.1
    set uPk := peakOfEnergy p lam (v ^ 2 / 2)
    have huPk_ho : homoclinicPeak p lam < uPk :=
      peakOfEnergy_gt_of_pos hp hlam (by positivity)
    have huPk_pos : 0 < uPk := (homoclinicPeak_pos hp hlam).trans huPk_ho
    have hT_lt_a : nonlinearHalfTime p lam uPk < a := by
      have hu₁_lt : halfTurnPeak p lam h < uPk := by
        rw [← peakOfEnergy_halfTurnVel hp hlam hh]
        exact strictMonoOn_peakOfEnergy hp hlam
          (show (0 : ℝ) ≤ halfTurnVel p lam h ^ 2 / 2 by positivity)
          (show (0 : ℝ) ≤ v ^ 2 / 2 by positivity)
          (div_lt_div_of_pos_right (sq_lt_sq₀ hv₁_pos.le hv_pos.le |>.mpr hv_ioo.1) zero_lt_two)
      rw [show a = nonlinearHalfTime p lam (halfTurnPeak p lam h) from
        (halfTurnPeak_spec hp hlam hh).2.symm]
      exact strictAntiOn_nonlinearHalfTime hp
        ⟨halfTurnPeak_pos hp hlam hh, Or.inr (halfTurnPeak_spec hp hlam hh).1⟩
        ⟨huPk_pos, Or.inr huPk_ho⟩ hu₁_lt
    have ha_lt_2T : a < 2 * nonlinearHalfTime p lam uPk := by
      have huPk_lt : uPk < fullTurnPeak p lam h := by
        rw [← peakOfEnergy_fullTurnVel hp hlam hh]
        exact strictMonoOn_peakOfEnergy hp hlam
          (show (0 : ℝ) ≤ v ^ 2 / 2 by positivity)
          (show (0 : ℝ) ≤ fullTurnVel p lam h ^ 2 / 2 by positivity)
          (div_lt_div_of_pos_right (sq_lt_sq₀ hv_pos.le hv₀_pos.le |>.mpr hv_ioo.2) zero_lt_two)
      have hlt_half := strictAntiOn_nonlinearHalfTime hp
        ⟨huPk_pos, Or.inr huPk_ho⟩
        ⟨fullTurnPeak_pos hp hlam hh, Or.inr (fullTurnPeak_spec hp hlam hh).1⟩ huPk_lt
      dsimp [a]; linarith [(fullTurnPeak_spec hp hlam hh).2]
    rw [forwardShootingMap_of_pos hv_pos] at hv_eq
    have hu_orb : nonlinearOrbitByPeak p lam uPk a = u := congrArg Prod.fst hv_eq
    have hw_orb : nonlinearOrbitByPeakDeriv p lam uPk a = w := congrArg Prod.snd hv_eq
    set T := nonlinearHalfTime p lam uPk
    let tOm := 2 * T - a
    have htOm_ioo : tOm ∈ Ioo 0 T := ⟨by dsimp [tOm]; linarith, by dsimp [tOm]; linarith⟩
    obtain ⟨_, _, _, _, _, _, _, hsym⟩ := nonlinearOrbitByPeak_properties hp huPk_pos
      (Or.inr huPk_ho)
    have hu_tOm : nonlinearOrbitByPeak p lam uPk tOm = u := by
      dsimp [tOm]; rw [hsym a, hu_orb]
    have hE_a := nonlinearOrbitByPeak_energy_eq_on_Icc hp hlam huPk_ho ⟨ha_pos.le, ha_lt_2T.le⟩
    rw [hu_orb, hw_orb, hw_ray] at hE_a
    have hE_om_eq : nonlinearEnergy p lam u (-μ * u) = nonlinearEnergy p lam u (μ * u) := by
      simp [nonlinearEnergy_apply]
    rw [hE_om_eq] at hE_a
    obtain ⟨uPlus, huPlus_ho, _, _, _, hE_om, huPlus_E, hu_lt_uPlus, hratio, hsplit,
      heval_u, _⟩ := unstableRay_orbit_decomposition hp hlam hu_pos
    have huPlus_eq : uPlus = uPk := by
      have h1 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam huPlus_ho.le huPlus_E
      have h2 := eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam huPk_ho.le (hE_a.symm.trans hE_om)
      exact h1.symm.trans h2
    rw [huPlus_eq] at huPlus_E hu_lt_uPlus hratio hsplit heval_u
    obtain ⟨hxEll_mem, _, _⟩ := nonlinearOrbitByPeak_eval_at_velTime hp huPk_pos (Or.inr huPk_ho)
      hu_pos hu_lt_uPlus (mul_pos hμ_pos hu_pos) (hE_om.trans huPlus_E.symm)
    obtain ⟨_, _, hmono⟩ := nonlinearOrbitByPeakDeriv_signs hp hlam huPk_ho
    have htOm_eq : nonlinearVelTime p lam u (μ * u) = tOm :=
      hmono.injOn ⟨hxEll_mem.1.le, hxEll_mem.2.le⟩ ⟨htOm_ioo.1.le, htOm_ioo.2.le⟩
        (heval_u.trans hu_tOm.symm)
    have hu_rho : u = ρ uPk * uPk := (div_eq_iff huPk_pos.ne').mp hratio
    refine ⟨uPk, huPk_ho, hu_rho, hw_ray, ?_⟩
    change nonlinearHalfTime p lam uPk + nonlinearArcTime p lam uPk (ρ uPk * uPk) = a
    rw [← hu_rho]
    change nonlinearVelTime p lam u (μ * u) + nonlinearArcTime p lam uPk u =
      nonlinearHalfTime p lam uPk at hsplit
    dsimp [tOm, T] at htOm_eq
    linarith [hsplit, htOm_eq]
  refine ⟨qEx, hqEx_mem, fun q hq ↦ ?_⟩
  obtain ⟨uP₁, huP₁_ho, hq1, hq2, hF₁⟩ := hpeak_eq q hq
  obtain ⟨uP₂, huP₂_ho, hqEx1, hqEx2, hF₂⟩ := hpeak_eq qEx hqEx_mem
  have huP_eq : uP₁ = uP₂ := hF_anti.injOn huP₁_ho huP₂_ho (hF₁.trans hF₂.symm)
  ext
  · rw [hq1, hqEx1, huP_eq]
  · rw [hq2, hqEx2, hq1, hqEx1, huP_eq]

/-- `backwardShootingCurve p lam h` intersects `stableRay lam \ {(0, 0)}` at a single point. -/
theorem existsUnique_mem_backwardShootingCurve_inter_stableRay {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ × ℝ, q ∈ backwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}) := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_mem_forwardShootingCurve_inter_unstableRay hp hlam hh
  have href : ∀ u w : ℝ,
      (u, w) ∈ backwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}) ↔
        (u, -w) ∈ forwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}) := fun u w ↦ by
    simp only [mem_inter_iff, mem_backwardShootingCurve_iff, Set.mem_sdiff, mem_stableRay_iff,
      mem_unstableRay_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hf, ⟨hu, hw⟩, hne⟩
      exact ⟨hf, ⟨hu, by linarith⟩, fun h0 ↦ hne ⟨h0.1, neg_eq_zero.mp h0.2⟩⟩
    · rintro ⟨hf, ⟨hu, hw⟩, hne⟩
      exact ⟨hf, ⟨hu, by linarith⟩, fun h0 ↦ hne ⟨h0.1, neg_eq_zero.mpr h0.2⟩⟩
  refine ⟨(q₀.1, -q₀.2), (href q₀.1 (-q₀.2)).mpr (by simpa using hq₀), fun ⟨u, w⟩ hmem ↦ ?_⟩
  have heq := huniq (u, -w) ((href u w).mp hmem)
  exact Prod.ext (by simpa using congrArg Prod.fst heq)
    (by have hs := congrArg Prod.snd heq; dsimp only at hs; linarith)

/-- `backwardShootingCurve p lam h` intersects `unstableRay lam \ {(0, 0)}` at a single point. -/
theorem existsUnique_mem_backwardShootingCurve_inter_unstableRay {p lam h : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ × ℝ, q ∈ backwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}) := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_mem_forwardShootingCurve_inter_stableRay hp hlam hh
  have href : ∀ u w : ℝ,
      (u, w) ∈ backwardShootingCurve p lam h ∩ (unstableRay lam \ {(0, 0)}) ↔
        (u, -w) ∈ forwardShootingCurve p lam h ∩ (stableRay lam \ {(0, 0)}) := fun u w ↦ by
    simp only [mem_inter_iff, mem_backwardShootingCurve_iff, Set.mem_sdiff, mem_stableRay_iff,
      mem_unstableRay_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hf, ⟨hu, hw⟩, hne⟩
      exact ⟨hf, ⟨hu, by linarith⟩, fun h0 ↦ hne ⟨h0.1, neg_eq_zero.mp h0.2⟩⟩
    · rintro ⟨hf, ⟨hu, hw⟩, hne⟩
      exact ⟨hf, ⟨hu, by linarith⟩, fun h0 ↦ hne ⟨h0.1, neg_eq_zero.mpr h0.2⟩⟩
  refine ⟨(q₀.1, -q₀.2), (href q₀.1 (-q₀.2)).mpr (by simpa using hq₀), fun ⟨u, w⟩ hmem ↦ ?_⟩
  have heq := huniq (u, -w) ((href u w).mp hmem)
  exact Prod.ext (by simpa using congrArg Prod.fst heq)
    (by have hs := congrArg Prod.snd heq; dsimp only at hs; linarith)

end Papers.arxiv_2505_00431
