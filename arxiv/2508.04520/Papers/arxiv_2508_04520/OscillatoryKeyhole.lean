module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.OscillatoryContour
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Winding

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Basic
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.Winding
import TauCeti.Analysis.Contour.Winding.Number.Translate
import TauCeti.Analysis.Contour.Winding.StarConvex

/-!
# Oscillatory-Region Keyhole Contour Cauchy Bridge and Tube Limits

Develops the positive-`ε` oscillatory keyhole contour integral `oscKeyholeIntegralEps` and its
slit-closed `ε = 0` limit `oscKeyholeIntegral`, constructs the boundary extensions and translated
half-disc cycles `oscKeyholeCycle`, and proves the compact-tube `δ → 0⁺` convergence
`tendsto_oscKeyholeCycle_integral` under standard Lean axioms. Slit integrability, `ε → 0⁺`
convergence, the keyhole Cauchy formula, `oscRemainderKernel`, and the geometric-series expansion
`oscKeyholeIntegral_div_sub_eq_sum` live in `OscillatoryKeyholeSeries.lean`.

## Source correspondence

* `arXiv:2508.04520v1` (`Jacobi-polynomials-leading-term.tex`): Section 3 (`\label{No:Gam0+}`,
  lines 1059–1168).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Interval Real Topology

namespace Papers.arxiv_2508_04520

/-! ### Section 1: Oscillatory Keyhole Contour Integrals -/

/-- Counterclockwise `ε`-regularized oscillatory keyhole contour integral `∮_{Γ_0^+(ε)} F(z) dz`
summing the four upper semicircles (`Γ_o^+`, `-Γ_{-1}^+`, `-Γ_x^+`, `-Γ_1^+`) and the four
upper-limit real-axis slit segments (`\label{No:Gam0+}`). -/
def oscKeyholeIntegralEps (γ ε : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) +
    (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - ε), oscUpperLimit F t) -
    (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscMinusOneArcParam ε) θ * F (oscMinusOneArcParam ε θ)) +
    (∫ t in (-1 + ε)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) -
    (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) +
    (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 - ε), oscUpperLimit F t) -
    (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscPlusOneArcParam ε) θ * F (oscPlusOneArcParam ε θ)) +
    (∫ t in (1 + ε)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t)

theorem oscKeyholeIntegralEps_def (γ ε : ℝ) (F : ℂ → ℂ) :
    oscKeyholeIntegralEps γ ε F =
      (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) +
        (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - ε), oscUpperLimit F t) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscMinusOneArcParam ε) θ * F (oscMinusOneArcParam ε θ)) +
        (∫ t in (-1 + ε)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) +
        (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 - ε), oscUpperLimit F t) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscPlusOneArcParam ε) θ * F (oscPlusOneArcParam ε θ)) +
        (∫ t in (1 + ε)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t) := by rfl

/-- Slit-closed (`ε = 0`) counterclockwise oscillatory keyhole contour integral `∮_{Γ_0^+} F(z) dz`
along `Γ_o^+`, `-Γ_x^+`, and the four slit intervals up to `±1`. -/
def oscKeyholeIntegral (γ : ℝ) (F : ℂ → ℂ) : ℂ :=
  (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) +
    (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ), oscUpperLimit F t) +
    (∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) -
    (∫ θ in (0 : ℝ)..Real.pi,
      deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) +
    (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ), oscUpperLimit F t) +
    (∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t)

theorem oscKeyholeIntegral_def (γ : ℝ) (F : ℂ → ℂ) :
    oscKeyholeIntegral γ F =
      (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ)) +
        (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 : ℝ), oscUpperLimit F t) +
        (∫ t in (-1 : ℝ)..(Real.cos γ - Real.sin γ ^ 2 / 8), oscUpperLimit F t) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ)) +
        (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 : ℝ), oscUpperLimit F t) +
        (∫ t in (1 : ℝ)..(Real.cos γ + 4 * Real.exp 1), oscUpperLimit F t) := by rfl

/-! ### Section 2: Continuous Boundary Extensions and Translated Half-Disc Cycles -/

/-- Nonzero constant `2 * π * i ≠ 0` in `ℂ`. -/
theorem two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- For `0 < γ ≤ π / 2`, `cos γ ∈ (-1, 1)`. -/
theorem osc_cos_mem_Ioo {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    Real.cos γ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  exact ⟨by linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩],
    by simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hγ0.le, hlt.le⟩ hγ0⟩

private theorem osc_cos_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    0 ≤ Real.cos γ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hγπ⟩

private theorem nhdsWithin_oscUpperHalf_neBot (t : ℝ) :
    (𝓝[oscUpperHalf] (t : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]; intro ε hε
  refine ⟨(t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I, by rw [mem_oscUpperHalf_iff]; simp [hε], ?_⟩
  rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
      -((ε / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, norm_neg, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hε).le]
  linarith

/-- Closed upper half-plane excluding the three slit branch points `-1`, `cos γ`, and `1`. -/
def oscSlitBar (γ : ℝ) : Set ℂ :=
  oscUpperHalf ∪ {z : ℂ | z.im = 0 ∧ z.re ≠ -1 ∧ z.re ≠ Real.cos γ ∧ z.re ≠ 1}

/-- Continuous extension of `oscW γ` to `oscSlitBar γ` using `oscWUpper γ` on `ℝ`. -/
def oscWExt (γ : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then oscW γ z else oscWUpper γ z.re

private def oscAmplitudeExt (α β γ : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then oscAmplitude α β γ z else oscAmplitudeUpper α β γ z.re

/-- On the open upper half-plane, `oscWExt γ` agrees with `oscW γ`. -/
theorem oscWExt_eq_of_im_pos {γ : ℝ} {z : ℂ} (hz : 0 < z.im) :
    oscWExt γ z = oscW γ z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

/-- On the real axis, `oscWExt γ` agrees with `oscWUpper γ`. -/
theorem oscWExt_eq_ofReal {γ t : ℝ} : oscWExt γ (t : ℂ) = oscWUpper γ t := by
  simp [oscWExt]

private theorem oscAmplitudeExt_eq_of_im_pos {α β γ : ℝ} {z : ℂ} (hz : 0 < z.im) :
    oscAmplitudeExt α β γ z = oscAmplitude α β γ z :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

private theorem oscAmplitudeExt_eq_ofReal {α β γ t : ℝ} :
    oscAmplitudeExt α β γ (t : ℂ) = oscAmplitudeUpper α β γ t := by
  simp [oscAmplitudeExt]

/-- Continuity of `oscWExt γ` on `oscSlitBar γ` for `0 < γ ≤ π / 2`. -/
theorem continuousOn_oscWExt {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2) :
    ContinuousOn (oscWExt γ) (oscSlitBar γ) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  intro z hz
  rcases hz with hz_up | ⟨hz_im, h1, hc, h2⟩
  · have hnhds : oscUpperHalf ∈ 𝓝 z := isOpen_oscUpperHalf.mem_nhds hz_up
    have heq : oscWExt γ =ᶠ[𝓝 z] oscW γ := by
      filter_upwards [hnhds] with w hw using oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hw)
    exact ((((differentiableOn_oscW hγ0 hlt).continuousOn.continuousAt hnhds).congr_of_eventuallyEq
      heq).continuousWithinAt)
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz_im
    rw [hz_eq, oscSlitBar, ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    have hval : oscWExt γ (z.re : ℂ) = oscWUpper γ z.re := oscWExt_eq_ofReal
    rw [hval]
    refine ⟨?_, ?_⟩
    · refine (tendsto_oscW_nhdsWithin_oscUpperHalf hγ0 hlt h1 hc h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (oscWExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hw)).symm
    · have hre_tend : Tendsto Complex.re (𝓝 (z.re : ℂ)) (𝓝 z.re) := by
        convert Complex.continuous_re.continuousAt.tendsto
      have hcont : Tendsto (fun w : ℂ ↦ oscWUpper γ w.re)
          (𝓝[{w : ℂ | w.im = 0 ∧ w.re ≠ -1 ∧ w.re ≠ Real.cos γ ∧ w.re ≠ 1}] (z.re : ℂ))
          (𝓝 (oscWUpper γ z.re)) :=
        ((continuousAt_oscWUpper hγ0 hlt h1 hc h2).tendsto.comp hre_tend).mono_left
          nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [oscWExt, hw.1]

private theorem continuousOn_oscAmplitudeExt (α β γ : ℝ) :
    ContinuousOn (oscAmplitudeExt α β γ) (oscSlitBar γ) := by
  intro z hz
  rcases hz with hz_up | ⟨hz_im, h1, hc, h2⟩
  · have hnhds : oscUpperHalf ∈ 𝓝 z := isOpen_oscUpperHalf.mem_nhds hz_up
    have heq : oscAmplitudeExt α β γ =ᶠ[𝓝 z] oscAmplitude α β γ := by
      filter_upwards [hnhds] with w hw using
        oscAmplitudeExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hw)
    exact ((((differentiableOn_oscAmplitude α β γ).continuousOn.continuousAt
      hnhds).congr_of_eventuallyEq heq).continuousWithinAt)
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hz_im
    rw [hz_eq, oscSlitBar, ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    have hval : oscAmplitudeExt α β γ (z.re : ℂ) = oscAmplitudeUpper α β γ z.re :=
      oscAmplitudeExt_eq_ofReal
    rw [hval]
    refine ⟨?_, ?_⟩
    · refine (tendsto_oscAmplitude_nhdsWithin_oscUpperHalf α β h1 hc h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (oscAmplitudeExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hw)).symm
    · have hre_tend : Tendsto Complex.re (𝓝 (z.re : ℂ)) (𝓝 z.re) := by
        convert Complex.continuous_re.continuousAt.tendsto
      have hcont : Tendsto (fun w : ℂ ↦ oscAmplitudeUpper α β γ w.re)
          (𝓝[{w : ℂ | w.im = 0 ∧ w.re ≠ -1 ∧ w.re ≠ Real.cos γ ∧ w.re ≠ 1}] (z.re : ℂ))
          (𝓝 (oscAmplitudeUpper α β γ z.re)) :=
        ((continuousAt_oscAmplitudeUpper α β h1 hc h2).tendsto.comp hre_tend).mono_left
          nhdsWithin_le_nhds
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [oscAmplitudeExt, hw.1]

/-- Along `ℝ \ {-1, cos γ, 1}`, `oscWUpper γ t` has nonzero imaginary part. -/
theorem oscWUpper_im_ne_zero {γ t : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) : (oscWUpper γ t).im ≠ 0 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hsq := oscWUpper_sq hγ0 hlt ht1 htc ht2
  have him_sq : 2 * (oscWUpper γ t).re * (oscWUpper γ t).im =
      ((if t < Real.cos γ then Real.pi else 0) + (if t < 1 then 0 else Real.pi) -
        (if t < -1 then Real.pi else 0) - (Real.pi - γ)) := by
    have h := congrArg Complex.im hsq
    simpa [sq, two_mul, add_mul, mul_add, mul_comm] using h
  intro him0; rw [him0, mul_zero] at him_sq
  split_ifs at him_sq <;> linarith

/-- In `oscUpperHalf`, `oscW γ z - u ≠ 0` whenever `z ≠ oscSteepestZ γ u`. -/
theorem oscW_sub_ne_zero_of_ne_steepest {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    {z : ℂ} (hz : z ∈ oscUpperHalf) {u : ℝ} (hne : z ≠ oscSteepestZ γ u) :
    oscW γ z - (u : ℂ) ≠ 0 := fun h0 ↦
  hne ((oscW_eq_ofReal_iff hγ0 hγπ hz u).mp (sub_eq_zero.mp h0))

private theorem oscW_ne_zero_of_ne_saddle {γ : ℝ} {z : ℂ} (hne : z ≠ oscSaddlePlus γ) :
    oscW γ z ≠ 0 := fun h0 ↦ hne ((oscW_eq_zero_iff γ z).mp h0)

private def shiftedHalfDisc (c R δ t : ℝ) : ℂ :=
  TauCeti.Contour.halfDiscBoundary R t + ((c : ℂ) + Complex.I * (δ : ℂ))

private theorem isPiecewiseC1On_shiftedHalfDisc (c : ℝ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    TauCeti.IsPiecewiseC1On (shiftedHalfDisc c R δ) (-R) (R + Real.pi) :=
  (TauCeti.Contour.isPwC1ImmersionOn_halfDiscBoundary hR).isPiecewiseC1On.add
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)

private theorem shiftedHalfDisc_closed (c : ℝ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    shiftedHalfDisc c R δ (-R) = shiftedHalfDisc c R δ (R + Real.pi) := by
  simp [shiftedHalfDisc, TauCeti.Contour.halfDiscBoundary_left hR.le,
    TauCeti.Contour.halfDiscBoundary_right R]

private def shiftedHalfDiscCurve (c : ℝ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    TauCeti.Contour.PiecewiseC1ClosedCurve :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of (shiftedHalfDisc c R δ)
    (isPiecewiseC1On_shiftedHalfDisc c hR δ) (shiftedHalfDisc_closed c hR δ)

private theorem shiftedHalfDisc_mem_im_ge (c : ℝ) {R : ℝ} (hR : 0 < R) {δ t : ℝ}
    (ht : t ∈ Set.uIcc (-R) (R + Real.pi)) : δ ≤ (shiftedHalfDisc c R δ t).im := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
  have him := TauCeti.Contour.im_halfDiscBoundary_nonneg hR.le ht.2
  simp only [shiftedHalfDisc, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  linarith

private theorem shiftedHalfDisc_mem_oscUpperHalf (c : ℝ) {R : ℝ} (hR : 0 < R) {δ : ℝ}
    (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Set.uIcc (-R) (R + Real.pi)) :
    shiftedHalfDisc c R δ t ∈ oscUpperHalf :=
  mem_oscUpperHalf_iff.mpr (hδ.trans_le (shiftedHalfDisc_mem_im_ge c hR ht))

private def arcParam (c R θ : ℝ) : ℂ :=
  (c : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

private theorem deriv_arcParam (c R θ : ℝ) :
    deriv (arcParam c R) θ = Complex.I * (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  have hd : HasDerivAt (arcParam c R)
      ((R : ℂ) * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I).cexp.const_mul
      (R : ℂ)).const_add (c : ℂ)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp only [arcParam, Complex.ofRealCLM_apply])).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring
  rw [hd.deriv]; ring

private theorem integral_shiftedHalfDiscCurve {c R δ : ℝ} (hR : 0 < R)
    {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S)
    (hS : ∀ t ∈ Set.uIcc (-R) (R + Real.pi), shiftedHalfDisc c R δ t ∈ S) :
    TauCeti.Contour.Cycle.integral F
        (FreeAbelianGroup.of (shiftedHalfDiscCurve c hR δ)) =
      (∫ x in (c - R)..(c + R), F ((x : ℂ) + Complex.I * (δ : ℂ))) +
        ∫ θ in (0 : ℝ)..Real.pi,
          deriv (arcParam c R) θ * F (arcParam c R θ + Complex.I * (δ : ℂ)) := by
  dsimp only [shiftedHalfDiscCurve]
  rw [TauCeti.Contour.Cycle.integral_of_raw]
  let s : ℂ := (c : ℂ) + Complex.I * (δ : ℂ)
  have hp : TauCeti.IsPiecewiseC1On (shiftedHalfDisc c R δ) (-R) (R + Real.pi) :=
    isPiecewiseC1On_shiftedHalfDisc c hR δ
  have hint_all : IntervalIntegrable
      (fun t ↦ deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t))
      volume (-R) (R + Real.pi) :=
    hp.intervalIntegrable_deriv_smul_comp_of_mapsTo hF hS
  have hint1 : IntervalIntegrable
      (fun t ↦ deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t)) volume (-R) R :=
    hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [Real.pi_pos]⟩)))
  have hint2 : IntervalIntegrable
      (fun t ↦ deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t))
      volume R (R + Real.pi) :=
    hint_all.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith [Real.pi_pos]⟩)) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hder_eq (t : ℝ) : deriv (shiftedHalfDisc c R δ) t =
      deriv (TauCeti.Contour.halfDiscBoundary R) t := by
    change deriv (fun x ↦ TauCeti.Contour.halfDiscBoundary R x + s) t = _
    exact deriv_add_const s
  have h1 : (∫ t in (-R)..R,
        deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t)) =
      ∫ x in (c - R)..(c + R), F ((x : ℂ) + Complex.I * (δ : ℂ)) := by
    have hae : (fun t ↦ deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t)) =ᵐ[
        volume.restrict (Set.uIoc (-R) R)]
        fun t ↦ F ((t : ℂ) + s) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton R)] with t ht htm
      rw [Set.uIoc_of_le (by linarith)] at htm
      have ht_lt : t < R := lt_of_le_of_ne htm.2 ht
      rw [smul_eq_mul, hder_eq, TauCeti.Contour.deriv_halfDiscBoundary_of_lt_radius ht_lt,
        show deriv (fun u : ℝ ↦ (u : ℂ)) t = 1 from Complex.ofRealCLM.hasDerivAt.deriv, one_mul,
        shiftedHalfDisc, TauCeti.Contour.halfDiscBoundary_of_le ht_lt.le]
    rw [intervalIntegral.integral_congr_ae_restrict hae]
    have hcov := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (δ : ℂ))) c (a := -R) (b := R)
    simpa [s, show -R + c = c - R by ring, show R + c = c + R by ring, Complex.ofReal_add,
      add_assoc] using hcov
  have h2 : (∫ t in R..(R + Real.pi),
        deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        deriv (arcParam c R) θ * F (arcParam c R θ + Complex.I * (δ : ℂ)) := by
    have hcongr1 : (∫ t in R..(R + Real.pi),
          deriv (shiftedHalfDisc c R δ) t • F (shiftedHalfDisc c R δ t)) =
        ∫ t in R..(R + Real.pi),
          F (TauCeti.Contour.halfDiscBoundary R t + s) *
            deriv (TauCeti.Contour.halfDiscBoundary R) t :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [smul_eq_mul, mul_comm, hder_eq]; rfl
    rw [hcongr1, TauCeti.Contour.integral_halfDiscBoundary_arc (fun w ↦ F (w + s)) R]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hder_cm : deriv (circleMap 0 R) θ = deriv (arcParam c R) θ := by
      rw [deriv_arcParam, (hasDerivAt_circleMap 0 R θ).deriv, circleMap_zero,
        mul_comm (θ : ℂ) Complex.I]
      ring
    rw [mul_comm, hder_cm]
    congr 2
    simp only [circleMap_zero, arcParam, s, mul_comm (θ : ℂ) Complex.I]
    ring
  rw [h1, h2]

/-- Sum of the four upper half-disc cycles forming the `ε`-regularized keyhole contour. -/
def oscKeyholeCycle (γ ε δ : ℝ) (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε0 : 0 < ε) : TauCeti.Contour.Cycle :=
  let hlt : γ < Real.pi := by linarith [Real.pi_pos]
  let hrx : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  FreeAbelianGroup.of (shiftedHalfDiscCurve (Real.cos γ) (by positivity : 0 < 4 * Real.exp 1) δ) -
    FreeAbelianGroup.of (shiftedHalfDiscCurve (-1) hε0 δ) -
    FreeAbelianGroup.of (shiftedHalfDiscCurve (Real.cos γ) hrx δ) -
    FreeAbelianGroup.of (shiftedHalfDiscCurve 1 hε0 δ)

/-- For `δ > 0`, `oscKeyholeCycle γ ε δ` lies in `oscUpperHalf`. -/
theorem oscKeyholeCycle_isIn {γ ε δ : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε0 : 0 < ε) (hδ : 0 < δ) :
    TauCeti.Contour.Cycle.IsIn (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) oscUpperHalf := by
  have hpiece (c : ℝ) {R : ℝ} (hR : 0 < R) :
      TauCeti.Contour.Cycle.IsIn
        (FreeAbelianGroup.of (shiftedHalfDiscCurve c hR δ)) oscUpperHalf := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.isIn_of_raw_iff]
    exact fun t ht ↦ shiftedHalfDisc_mem_oscUpperHalf c hR hδ ht
  rw [oscKeyholeCycle, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  refine TauCeti.Contour.Cycle.IsIn.add
    (TauCeti.Contour.Cycle.IsIn.add
      (TauCeti.Contour.Cycle.IsIn.add (hpiece _ _)
        ((TauCeti.Contour.Cycle.isIn_neg_iff).mpr (hpiece _ _)))
      ((TauCeti.Contour.Cycle.isIn_neg_iff).mpr (hpiece _ _)))
    ((TauCeti.Contour.Cycle.isIn_neg_iff).mpr (hpiece _ _))

/-- For `δ > 0`, `oscKeyholeCycle γ ε δ` is null-homologous in `oscUpperHalf`. -/
theorem oscKeyholeCycle_isNullHomologous {γ ε δ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hδ : 0 < δ) :
    TauCeti.Contour.Cycle.IsNullHomologous (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) oscUpperHalf :=
  TauCeti.Contour.Cycle.isNullHomologous_of_starConvex
    (convex_oscUpperHalf.starConvex (mem_oscUpperHalf_iff.mpr (by simp : (0 : ℝ) < Complex.I.im)))
    (oscKeyholeCycle_isIn hγ0 hγπ hε0 hδ)

/-- Winding number of `oscKeyholeCycle γ ε δ` around an interior point `z` equals `1`. -/
theorem windingNumber_oscKeyholeCycle_eq_one {γ ε δ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) {z : ℂ}
    (hz_im : δ < z.im) (hz_out : ‖z - (Real.cos γ + Complex.I * δ)‖ < 4 * Real.exp 1)
    (hz_cen : Real.sin γ ^ 2 / 8 < ‖z - (Real.cos γ + Complex.I * δ)‖)
    (hz_neg : ε < ‖z - (-1 + Complex.I * δ)‖)
    (hz_pos : ε < ‖z - (1 + Complex.I * δ)‖) :
    z ∉ TauCeti.Contour.Cycle.trace (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) ∧
      TauCeti.Contour.Cycle.windingNumber z (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) = 1 := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hrx : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hro : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  have hnot (c : ℝ) {R : ℝ} (hR : 0 < R) (hne : ‖z - ((c : ℂ) + Complex.I * δ)‖ ≠ R) :
      z ∉ TauCeti.Contour.Cycle.trace
        (FreeAbelianGroup.of (shiftedHalfDiscCurve c hR δ)) := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.trace_of_raw]
    rintro ⟨t, _, rfl⟩
    have hcases := TauCeti.Contour.halfDiscBoundary_im_eq_zero_or_norm_eq hR.le t
    rcases hcases with him0 | hnorm
    · have him : (shiftedHalfDisc c R δ t).im = δ := by
        simp [shiftedHalfDisc, him0]
      linarith
    · apply hne
      simpa [shiftedHalfDisc] using hnorm
  have htr : z ∉ TauCeti.Contour.Cycle.trace (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) := by
    intro hmem
    rw [oscKeyholeCycle, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg] at hmem
    rcases TauCeti.Contour.Cycle.trace_add_subset _ _ hmem with h1 | h4
    · rcases TauCeti.Contour.Cycle.trace_add_subset _ _ h1 with h2 | h3
      · rcases TauCeti.Contour.Cycle.trace_add_subset _ _ h2 with ha | hb
        · exact hnot (Real.cos γ) hro hz_out.ne ha
        · rw [TauCeti.Contour.Cycle.trace_neg] at hb
          exact hnot (-1) hε0 (by simpa using hz_neg.ne') hb
      · rw [TauCeti.Contour.Cycle.trace_neg] at h3
        exact hnot (Real.cos γ) hrx hz_cen.ne' h3
    · rw [TauCeti.Contour.Cycle.trace_neg] at h4
      exact hnot 1 hε0 (by simpa using hz_pos.ne') h4
  have hwind_tr (c R : ℝ) :
      TauCeti.Contour.windingNumber (shiftedHalfDisc c R δ) (-R) (R + Real.pi) z =
        TauCeti.Contour.windingNumber (TauCeti.Contour.halfDiscBoundary R) (-R) (R + Real.pi)
          (z - ((c : ℂ) + Complex.I * δ)) := by
    have h := TauCeti.Contour.windingNumber_translate (γ := TauCeti.Contour.halfDiscBoundary R)
      (a := -R) (b := R + Real.pi) (z₀ := z - ((c : ℂ) + Complex.I * δ))
      ((c : ℂ) + Complex.I * δ)
    rw [show (fun t ↦ TauCeti.Contour.halfDiscBoundary R t + ((c : ℂ) + Complex.I * δ)) =
        shiftedHalfDisc c R δ from rfl, sub_add_cancel] at h
    exact h
  have him_sub (c : ℝ) : 0 < (z - ((c : ℂ) + Complex.I * δ)).im := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    linarith
  have hw1 : TauCeti.Contour.Cycle.windingNumber z
      (FreeAbelianGroup.of (shiftedHalfDiscCurve (Real.cos γ) hro δ)) = 1 := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, hwind_tr]
    exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_one (him_sub (Real.cos γ)) hz_out
  have hw2 : TauCeti.Contour.Cycle.windingNumber z
      (FreeAbelianGroup.of (shiftedHalfDiscCurve (-1) hε0 δ)) = 0 := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, hwind_tr]
    exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hε0
      (by simpa using hz_neg)
  have hw3 : TauCeti.Contour.Cycle.windingNumber z
      (FreeAbelianGroup.of (shiftedHalfDiscCurve (Real.cos γ) hrx δ)) = 0 := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, hwind_tr]
    exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hrx hz_cen
  have hw4 : TauCeti.Contour.Cycle.windingNumber z
      (FreeAbelianGroup.of (shiftedHalfDiscCurve 1 hε0 δ)) = 0 := by
    dsimp only [shiftedHalfDiscCurve]
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, hwind_tr]
    exact TauCeti.Contour.windingNumber_halfDiscBoundary_eq_zero_of_lt_norm hε0
      (by simpa using hz_pos)
  refine ⟨htr, ?_⟩
  rw [oscKeyholeCycle, map_sub, map_sub, map_sub, hw1, hw2, hw3, hw4]; ring

private theorem cycle_integral_oscKeyholeCycle {γ ε δ : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S)
    (hS_diam : ∀ x ∈ Set.Icc (Real.cos γ - 4 * Real.exp 1) (Real.cos γ + 4 * Real.exp 1),
      (x : ℂ) + Complex.I * (δ : ℂ) ∈ S)
    (hS_arcs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      oscOuterArcParam γ θ + Complex.I * (δ : ℂ) ∈ S ∧
      oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ S ∧
      oscCenterArcParam γ θ + Complex.I * (δ : ℂ) ∈ S ∧
      oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ S) :
    TauCeti.Contour.Cycle.integral F (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) =
      (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ + Complex.I * (δ : ℂ))) +
        (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - ε), F ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscMinusOneArcParam ε) θ *
            F (oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ))) +
        (∫ t in (-1 + ε)..(Real.cos γ - Real.sin γ ^ 2 / 8),
          F ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ + Complex.I * (δ : ℂ))) +
        (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 - ε),
          F ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi,
          deriv (oscPlusOneArcParam ε) θ * F (oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ))) +
        (∫ t in (1 + ε)..(Real.cos γ + 4 * Real.exp 1), F ((t : ℂ) + Complex.I * (δ : ℂ))) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hrx : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hro : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hsqrt1c_pos : 0 < Real.sqrt (1 - Real.cos γ) := Real.sqrt_pos.mpr (by linarith [hcos.2])
  have hsqrtc1_pos : 0 < Real.sqrt (Real.cos γ + 1) := Real.sqrt_pos.mpr (by linarith [hcos.1])
  have hdiam_sub (c R : ℝ) (hR : 0 < R) (hlo : Real.cos γ - 4 * Real.exp 1 ≤ c - R)
      (hhi : c + R ≤ Real.cos γ + 4 * Real.exp 1)
      (harc_mem : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, arcParam c R θ + Complex.I * (δ : ℂ) ∈ S) :
      ∀ t ∈ Set.uIcc (-R) (R + Real.pi), shiftedHalfDisc c R δ t ∈ S := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rcases le_or_gt t R with htr | htr
    · rw [shiftedHalfDisc, TauCeti.Contour.halfDiscBoundary_of_le htr]
      have heq : ((t : ℂ) + ((c : ℂ) + Complex.I * (δ : ℂ))) =
          ((c + t : ℝ) : ℂ) + Complex.I * (δ : ℂ) := by push_cast; ring
      rw [heq]
      exact hS_diam (c + t) ⟨by linarith [ht.1], by linarith⟩
    · rw [shiftedHalfDisc, TauCeti.Contour.halfDiscBoundary_of_lt htr, circleMap_zero]
      have heq : (R : ℂ) * Complex.exp (((t - R : ℝ) : ℂ) * Complex.I) +
          ((c : ℂ) + Complex.I * (δ : ℂ)) =
          arcParam c R (t - R) + Complex.I * (δ : ℂ) := by
        rw [arcParam, mul_comm Complex.I ((t - R : ℝ) : ℂ)]; ring
      rw [heq]
      exact harc_mem (t - R) ⟨by linarith, by linarith [ht.2]⟩
  have hS_out := hdiam_sub (Real.cos γ) (4 * Real.exp 1) hro le_rfl le_rfl fun θ hθ ↦ by
    simpa [arcParam, oscOuterArcParam_def] using (hS_arcs θ hθ).1
  have hS_neg := hdiam_sub (-1) ε hε0 (by linarith [hord1.1, hord1.2])
    (by linarith [hord2.1, hord2.2, hrx, hro]) fun θ hθ ↦ by
      simpa [arcParam, oscMinusOneArcParam_def] using (hS_arcs θ hθ).2.1
  have hS_cen := hdiam_sub (Real.cos γ) (Real.sin γ ^ 2 / 8) hrx
    (by linarith [Real.sin_sq_le_one γ, Real.exp_one_gt_two])
    (by linarith [Real.sin_sq_le_one γ, Real.exp_one_gt_two]) fun θ hθ ↦ by
      simpa [arcParam, oscCenterArcParam_def] using (hS_arcs θ hθ).2.2.1
  have hS_pos := hdiam_sub 1 ε hε0 (by linarith [hord3.1, hord3.2, hrx, hro])
    (by linarith [hord4.1, hord4.2]) fun θ hθ ↦ by
      simpa [arcParam, oscPlusOneArcParam_def] using (hS_arcs θ hθ).2.2.2
  rw [oscKeyholeCycle, map_sub, map_sub, map_sub,
    integral_shiftedHalfDiscCurve hro hF hS_out,
    integral_shiftedHalfDiscCurve hε0 hF hS_neg,
    integral_shiftedHalfDiscCurve hrx hF hS_cen,
    integral_shiftedHalfDiscCurve hε0 hF hS_pos]
  let f : ℝ → ℂ := fun x ↦ F ((x : ℂ) + Complex.I * (δ : ℂ))
  have hf_cont : ContinuousOn f
      (Set.Icc (Real.cos γ - 4 * Real.exp 1) (Real.cos γ + 4 * Real.exp 1)) :=
    hF.comp (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + Complex.I * (δ : ℂ)).continuousOn
      hS_diam
  have hi (a b : ℝ) (ha : -4 * Real.exp 1 + Real.cos γ ≤ a) (hab : a ≤ b)
      (hb : b ≤ Real.cos γ + 4 * Real.exp 1) : IntervalIntegrable f volume a b :=
    (hf_cont.mono (by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (by linarith) hb)).intervalIntegrable
  have hs1 : (∫ x in (Real.cos γ - 4 * Real.exp 1)..(Real.cos γ + 4 * Real.exp 1), f x) =
      (∫ x in (-4 * Real.exp 1 + Real.cos γ)..(-1 - ε), f x) +
        (∫ x in (-1 - ε)..(-1 + ε), f x) +
        (∫ x in (-1 + ε)..(Real.cos γ - Real.sin γ ^ 2 / 8), f x) +
        (∫ x in (Real.cos γ - Real.sin γ ^ 2 / 8)..(Real.cos γ + Real.sin γ ^ 2 / 8), f x) +
        (∫ x in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 - ε), f x) +
        (∫ x in (1 - ε)..(1 + ε), f x) +
        (∫ x in (1 + ε)..(Real.cos γ + 4 * Real.exp 1), f x) := by
    have h_m1_lo : -4 * Real.exp 1 + Real.cos γ ≤ -1 - ε := by linarith [hord1.1, hord1.2]
    have h_m1_eps : -1 - ε ≤ -1 + ε := by linarith
    have h_m1_hi : -1 + ε ≤ Real.cos γ - Real.sin γ ^ 2 / 8 := by linarith [hord2.1, hord2.2]
    have h_cen : Real.cos γ - Real.sin γ ^ 2 / 8 ≤ Real.cos γ + Real.sin γ ^ 2 / 8 := by linarith
    have h_p1_lo : Real.cos γ + Real.sin γ ^ 2 / 8 ≤ 1 - ε := by linarith [hord3.1, hord3.2]
    have h_p1_eps : 1 - ε ≤ 1 + ε := by linarith
    have h_p1_hi : 1 + ε ≤ Real.cos γ + 4 * Real.exp 1 := by linarith [hord4.1, hord4.2]
    rw [show Real.cos γ - 4 * Real.exp 1 = -4 * Real.exp 1 + Real.cos γ by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ le_rfl h_m1_lo (by linarith))
        (hi _ _ h_m1_lo (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ h_m1_lo h_m1_eps (by linarith))
        (hi _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ (by linarith) h_m1_hi (by linarith))
        (hi _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ (by linarith) h_cen (by linarith))
        (hi _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ (by linarith) h_p1_lo (by linarith))
        (hi _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi _ _ (by linarith) h_p1_eps (by linarith))
        (hi _ _ (by linarith) h_p1_hi le_rfl)]
    ring
  have harc_out : (fun θ ↦ deriv (arcParam (Real.cos γ) (4 * Real.exp 1)) θ *
        F (arcParam (Real.cos γ) (4 * Real.exp 1) θ + Complex.I * (δ : ℂ))) =
      fun θ ↦ deriv (oscOuterArcParam γ) θ * F (oscOuterArcParam γ θ + Complex.I * (δ : ℂ)) := by
    funext θ; rw [deriv_arcParam, deriv_oscOuterArcParam, arcParam, oscOuterArcParam_def]
  have harc_neg : (fun θ ↦ deriv (arcParam (-1) ε) θ *
        F (arcParam (-1) ε θ + Complex.I * (δ : ℂ))) =
      fun θ ↦ deriv (oscMinusOneArcParam ε) θ *
        F (oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ)) := by
    funext θ; rw [deriv_arcParam, deriv_oscMinusOneArcParam, arcParam, oscMinusOneArcParam_def]
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
  have harc_cen : (fun θ ↦ deriv (arcParam (Real.cos γ) (Real.sin γ ^ 2 / 8)) θ *
        F (arcParam (Real.cos γ) (Real.sin γ ^ 2 / 8) θ + Complex.I * (δ : ℂ))) =
      fun θ ↦ deriv (oscCenterArcParam γ) θ * F (oscCenterArcParam γ θ + Complex.I * (δ : ℂ)) := by
    funext θ; rw [deriv_arcParam, deriv_oscCenterArcParam, arcParam, oscCenterArcParam_def]
  have harc_pos : (fun θ ↦ deriv (arcParam 1 ε) θ *
        F (arcParam 1 ε θ + Complex.I * (δ : ℂ))) =
      fun θ ↦ deriv (oscPlusOneArcParam ε) θ *
        F (oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ)) := by
    funext θ; rw [deriv_arcParam, deriv_oscPlusOneArcParam, arcParam, oscPlusOneArcParam_def]
    simp only [Complex.ofReal_one]
  change (∫ x in (Real.cos γ - 4 * Real.exp 1)..(Real.cos γ + 4 * Real.exp 1), f x) + _ -
      ((∫ x in (-1 - ε)..(-1 + ε), f x) + _) -
      ((∫ x in (Real.cos γ - Real.sin γ ^ 2 / 8)..(Real.cos γ + Real.sin γ ^ 2 / 8), f x) + _) -
      ((∫ x in (1 - ε)..(1 + ε), f x) + _) = _
  rw [hs1, harc_out, harc_neg, harc_cen, harc_pos]; ring

/-! ### Section 3: Compact Tube Convergence as `δ → 0⁺` -/

private theorem slit_endpoints_avoid_sing {γ ε : ℝ} (hγ0 : 0 < γ) (hγπ : γ ≤ Real.pi / 2)
    (hε0 : 0 < ε) (hε : ε < oscEpsBound γ) :
    ∀ t ∈ Set.Icc (-4 * Real.exp 1 + Real.cos γ) (-1 - ε) ∪
        Set.Icc (-1 + ε) (Real.cos γ - Real.sin γ ^ 2 / 8) ∪
        Set.Icc (Real.cos γ + Real.sin γ ^ 2 / 8) (1 - ε) ∪
        Set.Icc (1 + ε) (Real.cos γ + 4 * Real.exp 1),
      t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1 := by
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hs_pos : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  intro t ht
  rcases ht with ((ht1 | ht2) | ht3) | ht4
  · exact ⟨by linarith [ht1.2], by linarith [ht1.2, hcos.1], by linarith [ht1.2]⟩
  · exact ⟨by linarith [ht2.1], by linarith [ht2.2], by linarith [ht2.2, hcos.2]⟩
  · exact ⟨by linarith [ht3.1, hcos.1], by linarith [ht3.1], by linarith [ht3.2]⟩
  · exact ⟨by linarith [ht4.1], by linarith [ht4.1, hcos.2], by linarith [ht4.1]⟩

private theorem arc_add_im_mem_oscSlitBar {γ c R : ℝ}
    (hR : 0 < R) (hc0 : c + R ≠ -1 ∧ c + R ≠ Real.cos γ ∧ c + R ≠ 1)
    (hcpi : c - R ≠ -1 ∧ c - R ≠ Real.cos γ ∧ c - R ≠ 1)
    {θ δ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hδ : 0 ≤ δ) :
    (c : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (δ : ℂ) ∈
      oscSlitBar γ := by
  have him : ((c : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (δ : ℂ)).im =
      R * Real.sin θ + δ := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_re]; ring
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
    · right
      refine ⟨by rw [him, Real.sin_zero, mul_zero, zero_add], ?_⟩
      simpa [Complex.add_re] using hc0
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
      · right
        refine ⟨by rw [him, Real.sin_pi, mul_zero, zero_add], ?_⟩
        have hre : ((c : ℂ) + (R : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ)) +
            Complex.I * ((0 : ℝ) : ℂ)).re = c - R := by
          rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
          simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_neg, mul_one, Complex.add_re,
            Complex.ofReal_re, Complex.neg_re]; ring
        rw [hre]; exact hcpi
      · left; rw [mem_oscUpperHalf_iff, him, add_zero]
        exact mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
  · left; rw [mem_oscUpperHalf_iff, him]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    nlinarith

private theorem exists_tube_pos_lower_bound {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : Continuous g) {Q : ℂ → ℂ} {γ : ℝ} (hQ_cont : ContinuousOn Q (oscSlitBar γ))
    (hg_mem : ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      g t + Complex.I * (δ : ℂ) ∈ oscSlitBar γ)
    (hQ_ne : ∀ t ∈ Set.Icc a b, Q (g t) ≠ 0) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ c₀ > 0, ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      c₀ ≤ ‖Q (g t + Complex.I * (δ : ℂ))‖ := by
  let p : ℝ × ℝ → ℂ := fun x ↦ g x.1 + Complex.I * (x.2 : ℂ)
  have hp_cont : Continuous p := (hg.comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1
  have hQp_cont : ContinuousOn (fun x ↦ Q (p x)) K :=
    hQ_cont.comp hp_cont.continuousOn fun x hx ↦ hg_mem x.1 hx.1 x.2 hx.2
  have hQ0_cont : ContinuousOn (fun t ↦ ‖Q (g t)‖) (Set.Icc a b) := by
    have hsub : ContinuousOn (fun t ↦ Q (p (t, 0))) (Set.Icc a b) :=
      hQp_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, ⟨le_rfl, zero_le_one⟩⟩
    simpa [p] using hsub.norm
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩ hQ0_cont
  set c₀ : ℝ := ‖Q (g t₀)‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hQ_ne t₀ ht₀_mem)
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hQp_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bound⟩ := huc (c₀ / 2) (half_pos hc₀_pos)
  refine ⟨min 1 (δ₁ / 2), lt_min one_pos (half_pos hδ₁_pos), min_le_left _ _, c₀ / 2,
    half_pos hc₀_pos, fun t ht δ hδ ↦ ?_⟩
  have hdist : dist (t, δ) (t, (0 : ℝ)) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
      abs_of_nonneg hδ.1]
    linarith [hδ.2, min_le_right (1 : ℝ) (δ₁ / 2)]
  have hnorm := hδ₁_bound (t, δ) ⟨ht, ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩⟩
    (t, 0) ⟨ht, ⟨le_rfl, zero_le_one⟩⟩ hdist
  rw [dist_eq_norm] at hnorm
  have htri : ‖Q (g t)‖ - ‖Q (g t + Complex.I * (δ : ℂ))‖ ≤
      ‖Q (p (t, δ)) - Q (p (t, 0))‖ := by
    rw [norm_sub_rev]
    simpa [p] using norm_sub_norm_le (Q (p (t, 0))) (Q (p (t, δ)))
  have hc₀_le : c₀ ≤ ‖Q (g t)‖ := ht₀_min ht
  linarith

private theorem exists_delta_pos_ne_zero_tube {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : Continuous g) {Q : ℂ → ℂ} {γ : ℝ} (hQ_cont : ContinuousOn Q (oscSlitBar γ))
    (hg_mem : ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      g t + Complex.I * (δ : ℂ) ∈ oscSlitBar γ)
    (hQ_ne : ∀ t ∈ Set.Icc a b, Q (g t) ≠ 0) :
    ∃ δ₀ > 0, ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) δ₀,
      Q (g t + Complex.I * (δ : ℂ)) ≠ 0 := by
  obtain ⟨δ₀, hδ₀, _, _, hc, hlb⟩ :=
    exists_tube_pos_lower_bound hab hg hQ_cont hg_mem hQ_ne
  exact ⟨δ₀, hδ₀, fun t ht δ hδ ↦ norm_ne_zero_iff.mp (by linarith [hlb t ht δ hδ])⟩

private theorem tendsto_compact_tube_of_mem_oscSlitBar (α β γ : ℝ)
    {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ} (hg : Continuous g) (w : ℝ → ℂ) (hw : Continuous w)
    (Q : ℂ → ℂ) (hQ_cont : ContinuousOn Q (oscSlitBar γ))
    (hg_mem : ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      g t + Complex.I * (δ : ℂ) ∈ oscSlitBar γ)
    (hQ_ne : ∀ t ∈ Set.Icc a b, Q (g t) ≠ 0) :
    Tendsto (fun δ : ℝ ↦ ∫ t in a..b,
        w t * (oscAmplitudeExt α β γ (g t + Complex.I * (δ : ℂ)) /
          Q (g t + Complex.I * (δ : ℂ))))
      (𝓝[>] 0)
      (𝓝 (∫ t in a..b, w t * (oscAmplitudeExt α β γ (g t) / Q (g t)))) := by
  let p : ℝ × ℝ → ℂ := fun x ↦ g x.1 + Complex.I * (x.2 : ℂ)
  have hp_cont : Continuous p := (hg.comp continuous_fst).add
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, c₀, hc₀_pos, hQ_lb⟩ :=
    exists_tube_pos_lower_bound hab hg hQ_cont hg_mem hQ_ne
  let K₀ : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) δ₀
  have hF_cont : ContinuousOn (fun x ↦ w x.1 * (oscAmplitudeExt α β γ (p x) / Q (p x))) K₀ := by
    refine (hw.comp continuous_fst).continuousOn.mul
      (((continuousOn_oscAmplitudeExt α β γ).comp hp_cont.continuousOn
        fun x (hx : x ∈ K₀) ↦ hg_mem x.1 hx.1 x.2 ⟨hx.2.1, hx.2.2.trans hδ₀_le1⟩).div
        (hQ_cont.comp hp_cont.continuousOn
          fun x (hx : x ∈ K₀) ↦ hg_mem x.1 hx.1 x.2 ⟨hx.2.1, hx.2.2.trans hδ₀_le1⟩) ?_)
    intro x hx
    exact norm_ne_zero_iff.mp (by linarith [hQ_lb x.1 hx.1 x.2 hx.2])
  obtain ⟨⟨tm, δm⟩, _, hm_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(a, 0), ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hδ₀_pos.le⟩⟩⟩ hF_cont.norm
  set M : ℝ := ‖w tm * (oscAmplitudeExt α β γ (p (tm, δm)) / Q (p (tm, δm)))‖
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos), self_mem_nhdsWithin] with δ hδ_lt
      (hδ_pos : 0 < δ)
    have hcont : ContinuousOn (fun t : ℝ ↦
        w t * (oscAmplitudeExt α β γ (g t + Complex.I * (δ : ℂ)) /
          Q (g t + Complex.I * (δ : ℂ)))) (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab]
      exact (hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s (hs : s ∈ Set.Icc a b) ↦ ⟨hs, ⟨hδ_pos.le, (Set.mem_Iio.mp hδ_lt).le⟩⟩).mono
        Set.Ioc_subset_Icc_self
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos), self_mem_nhdsWithin] with δ hδ_lt
      (hδ_pos : 0 < δ)
    filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    exact hm_max (show (t, δ) ∈ K₀ from ⟨⟨ht.1.le, ht.2⟩, ⟨hδ_pos.le, (Set.mem_Iio.mp hδ_lt).le⟩⟩)
  · filter_upwards with t ht
    rw [Set.uIoc_of_le hab] at ht
    have hpt : (fun δ : ℝ ↦ w t * (oscAmplitudeExt α β γ (g t + Complex.I * (δ : ℂ)) /
        Q (g t + Complex.I * (δ : ℂ)))) =
        (fun x ↦ w x.1 * (oscAmplitudeExt α β γ (p x) / Q (p x))) ∘ (fun δ : ℝ ↦ (t, δ)) := by
      ext δ; simp [p]
    rw [hpt]
    have hlim0 := (hF_cont (t, 0) ⟨⟨ht.1.le, ht.2⟩, ⟨le_rfl, hδ₀_pos.le⟩⟩).tendsto
    have hcomp : Tendsto (fun δ : ℝ ↦ (t, δ)) (𝓝[>] 0) (𝓝[K₀] (t, (0 : ℝ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos), self_mem_nhdsWithin] with δ
          hδ_lt (hδ_pos : 0 < δ)
        exact ⟨⟨ht.1.le, ht.2⟩, ⟨hδ_pos.le, (Set.mem_Iio.mp hδ_lt).le⟩⟩
    simpa [p] using hlim0.comp hcomp

/-- Upper-half-plane boundary limit of `oscAmplitude α β γ z / Q z` at `t ∈ ℝ \ {-1, cos γ, 1}`
when `Q` converges to `Q_up ≠ 0`. -/
theorem oscUpperLimit_div_ofReal {α β γ t : ℝ}
    (ht1 : t ≠ -1) (htc : t ≠ Real.cos γ) (ht2 : t ≠ 1) {Q : ℂ → ℂ} {Q_up : ℂ}
    (hQ : Tendsto Q (𝓝[oscUpperHalf] (t : ℂ)) (𝓝 Q_up)) (hQ_ne : Q_up ≠ 0) :
    oscUpperLimit (fun z ↦ oscAmplitude α β γ z / Q z) t =
      oscAmplitudeUpper α β γ t / Q_up := by
  have _ := nhdsWithin_oscUpperHalf_neBot t
  rw [oscUpperLimit_def]
  exact ((tendsto_oscAmplitude_nhdsWithin_oscUpperHalf α β ht1 htc ht2).div hQ hQ_ne).limUnder_eq

/-- Compact-tube `δ → 0⁺` convergence of the translated `oscKeyholeCycle` integral of
`oscAmplitude α β γ z / Q z` to `oscKeyholeIntegralEps`. -/
theorem tendsto_oscKeyholeCycle_integral (α β : ℝ) {γ ε : ℝ} (hγ0 : 0 < γ)
    (hγπ : γ ≤ Real.pi / 2) (hε0 : 0 < ε) (hε : ε < oscEpsBound γ)
    {Q Q_ext : ℂ → ℂ} (hQ_cont : ContinuousOn Q_ext (oscSlitBar γ))
    (hQ_eq : ∀ z ∈ oscUpperHalf, Q_ext z = Q z)
    (hQ_strip : ∃ δ_z > 0, ∀ z ∈ oscUpperHalf, z.im < δ_z → Q z ≠ 0)
    (hQ_arc : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      Q_ext (oscOuterArcParam γ θ) ≠ 0 ∧ Q_ext (oscMinusOneArcParam ε θ) ≠ 0 ∧
      Q_ext (oscCenterArcParam γ θ) ≠ 0 ∧ Q_ext (oscPlusOneArcParam ε θ) ≠ 0)
    (hQ_slit : ∀ t : ℝ, t ≠ -1 → t ≠ Real.cos γ → t ≠ 1 → Q_ext (t : ℂ) ≠ 0) :
    Tendsto (fun δ : ℝ ↦
        if 0 < δ then
          TauCeti.Contour.Cycle.integral
            (fun z ↦ oscAmplitude α β γ z / Q z) (oscKeyholeCycle γ ε δ hγ0 hγπ hε0)
        else 0)
      (𝓝[>] 0)
      (𝓝 (oscKeyholeIntegralEps γ ε (fun z ↦ oscAmplitude α β γ z / Q z))) := by
  have hlt : γ < Real.pi := by linarith [Real.pi_pos]
  have hrx : 0 < Real.sin γ ^ 2 / 8 :=
    div_pos (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hγ0 hlt)) (by norm_num)
  have hro : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  have hcos := osc_cos_mem_Ioo hγ0 hγπ
  have hord1 := oscSlit_neg_one_outer_ordering hγ0 hγπ hε
  have hord2 := oscSlit_center_neg_one_ordering hγ0 hγπ hε
  have hord3 := oscSlit_one_center_ordering hγ0 hγπ hε
  have hord4 := oscSlit_outer_one_ordering hγ0 hγπ hε
  have hce_out0 : Real.cos γ + 4 * Real.exp 1 ≠ -1 ∧ Real.cos γ + 4 * Real.exp 1 ≠ Real.cos γ ∧
      Real.cos γ + 4 * Real.exp 1 ≠ 1 :=
    ⟨by linarith [hcos.1, Real.exp_one_gt_two], by linarith [Real.exp_one_gt_two],
      by linarith [hcos.1, Real.exp_one_gt_two]⟩
  have hce_outpi : Real.cos γ - 4 * Real.exp 1 ≠ -1 ∧ Real.cos γ - 4 * Real.exp 1 ≠ Real.cos γ ∧
      Real.cos γ - 4 * Real.exp 1 ≠ 1 :=
    ⟨by linarith [hcos.2, Real.exp_one_gt_two], by linarith [Real.exp_one_gt_two],
      by linarith [hcos.2, Real.exp_one_gt_two]⟩
  have hce_neg0 : -1 + ε ≠ -1 ∧ -1 + ε ≠ Real.cos γ ∧ -1 + ε ≠ 1 :=
    ⟨by linarith, by linarith [hord2.1, hord2.2, hrx], by linarith [hord2.1, hord2.2, hrx, hcos.2]⟩
  have hce_negpi : -1 - ε ≠ -1 ∧ -1 - ε ≠ Real.cos γ ∧ -1 - ε ≠ 1 :=
    ⟨by linarith, by linarith [hcos.1], by linarith⟩
  have hce_cen0 : Real.cos γ + Real.sin γ ^ 2 / 8 ≠ -1 ∧
      Real.cos γ + Real.sin γ ^ 2 / 8 ≠ Real.cos γ ∧ Real.cos γ + Real.sin γ ^ 2 / 8 ≠ 1 :=
    ⟨by linarith [hcos.1], by linarith, by linarith [hord3.1, hord3.2]⟩
  have hce_cenpi : Real.cos γ - Real.sin γ ^ 2 / 8 ≠ -1 ∧
      Real.cos γ - Real.sin γ ^ 2 / 8 ≠ Real.cos γ ∧ Real.cos γ - Real.sin γ ^ 2 / 8 ≠ 1 :=
    ⟨by linarith [hord2.1, hord2.2], by linarith, by linarith [hcos.2]⟩
  have hce_pos0 : 1 + ε ≠ -1 ∧ 1 + ε ≠ Real.cos γ ∧ 1 + ε ≠ 1 :=
    ⟨by linarith, by linarith [hcos.2], by linarith⟩
  have hce_pospi : 1 - ε ≠ -1 ∧ 1 - ε ≠ Real.cos γ ∧ 1 - ε ≠ 1 :=
    ⟨by linarith [hord3.1, hord3.2, hcos.1], by linarith [hord3.1, hord3.2, hrx], by linarith⟩
  have hc_arc (c R : ℝ) : Continuous (arcParam c R) := continuous_const.add
    (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp))
  have hm_arc (c R : ℝ) (hR : 0 < R) (hc0 : c + R ≠ -1 ∧ c + R ≠ Real.cos γ ∧ c + R ≠ 1)
      (hcpi : c - R ≠ -1 ∧ c - R ≠ Real.cos γ ∧ c - R ≠ 1) :
      ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
        arcParam c R θ + Complex.I * (δ : ℂ) ∈ oscSlitBar γ := fun θ hθ δ hδ ↦
    arc_add_im_mem_oscSlitBar hR hc0 hcpi hθ hδ.1
  obtain ⟨δ_out, hδ_out, hne_out⟩ := exists_delta_pos_ne_zero_tube Real.pi_pos.le
    (hc_arc _ _) hQ_cont (hm_arc _ _ hro hce_out0 hce_outpi) fun θ hθ ↦ by
      simpa [arcParam, oscOuterArcParam_def] using (hQ_arc θ hθ).1
  obtain ⟨δ_neg, hδ_neg, hne_neg⟩ := exists_delta_pos_ne_zero_tube Real.pi_pos.le
    (hc_arc _ _) hQ_cont (hm_arc _ _ hε0 hce_neg0 hce_negpi) fun θ hθ ↦ by
      simpa [arcParam, oscMinusOneArcParam_def] using (hQ_arc θ hθ).2.1
  obtain ⟨δ_cen, hδ_cen, hne_cen⟩ := exists_delta_pos_ne_zero_tube Real.pi_pos.le
    (hc_arc _ _) hQ_cont (hm_arc _ _ hrx hce_cen0 hce_cenpi) fun θ hθ ↦ by
      simpa [arcParam, oscCenterArcParam_def] using (hQ_arc θ hθ).2.2.1
  obtain ⟨δ_pos, hδ_pos, hne_pos⟩ := exists_delta_pos_ne_zero_tube Real.pi_pos.le
    (hc_arc _ _) hQ_cont (hm_arc _ _ hε0 hce_pos0 hce_pospi) fun θ hθ ↦ by
      simpa [arcParam, oscPlusOneArcParam_def] using (hQ_arc θ hθ).2.2.2
  obtain ⟨δ_z, hδ_z_pos, hQ_low⟩ := hQ_strip
  set δ_m : ℝ := min δ_z (min δ_out (min δ_neg (min δ_cen δ_pos)))
  have hδ_m_pos : 0 < δ_m :=
    lt_min hδ_z_pos (lt_min hδ_out (lt_min hδ_neg (lt_min hδ_cen hδ_pos)))
  let F : ℂ → ℂ := fun z ↦ oscAmplitude α β γ z / Q z
  let G : ℂ → ℂ := fun z ↦ oscAmplitudeExt α β γ z / Q_ext z
  have hFG : ∀ z ∈ oscUpperHalf, F z = G z := fun z hz ↦ by
    simp only [F, G, oscAmplitudeExt_eq_of_im_pos (mem_oscUpperHalf_iff.mp hz), hQ_eq z hz]
  let S : Set ℂ := {z : ℂ | z ∈ oscUpperHalf ∧ Q z ≠ 0}
  have hQ_cont_up : ContinuousOn Q oscUpperHalf := fun z hz ↦ by
    have hnhds := isOpen_oscUpperHalf.mem_nhds hz
    exact ((hQ_cont.continuousAt (Filter.mem_of_superset hnhds fun _ hw ↦
      Or.inl hw)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun w hw ↦ (hQ_eq w hw).symm)).continuousWithinAt
  have hF_cont : ContinuousOn F S :=
    ((differentiableOn_oscAmplitude α β γ).continuousOn.mono
      fun (_ : ℂ) (h : _ ∈ S) ↦ h.1).div
      (hQ_cont_up.mono fun (_ : ℂ) (h : _ ∈ S) ↦ h.1) fun (_ : ℂ) (h : _ ∈ S) ↦ h.2
  have hev_eq : ∀ᶠ δ in 𝓝[>] 0,
      (if 0 < δ then TauCeti.Contour.Cycle.integral F (oscKeyholeCycle γ ε δ hγ0 hγπ hε0) else 0) =
      (∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ *
          G (oscOuterArcParam γ θ + Complex.I * (δ : ℂ))) +
        (∫ t in (-4 * Real.exp 1 + Real.cos γ)..(-1 - ε), G ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi, deriv (oscMinusOneArcParam ε) θ *
          G (oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ))) +
        (∫ t in (-1 + ε)..(Real.cos γ - Real.sin γ ^ 2 / 8), G ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ *
          G (oscCenterArcParam γ θ + Complex.I * (δ : ℂ))) +
        (∫ t in (Real.cos γ + Real.sin γ ^ 2 / 8)..(1 - ε), G ((t : ℂ) + Complex.I * (δ : ℂ))) -
        (∫ θ in (0 : ℝ)..Real.pi, deriv (oscPlusOneArcParam ε) θ *
          G (oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ))) +
        (∫ t in (1 + ε)..(Real.cos γ + 4 * Real.exp 1), G ((t : ℂ) + Complex.I * (δ : ℂ))) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hδ_m_pos), self_mem_nhdsWithin] with δ
      hδ_lt (hδ_pos : 0 < δ)
    have hδ_lt' : δ < δ_m := hδ_lt
    have harc_up (c R : ℝ) (hR : 0 < R) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
        arcParam c R θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
      rw [mem_oscUpperHalf_iff, arcParam, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have him : ((c : ℂ) + (R : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) +
          Complex.I * (δ : ℂ)).im = R * Real.sin θ + δ := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_re]; ring
      rw [him]; nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2]
    have hS_diam : ∀ x ∈ Set.Icc (Real.cos γ - 4 * Real.exp 1) (Real.cos γ + 4 * Real.exp 1),
        (x : ℂ) + Complex.I * (δ : ℂ) ∈ S := fun x _ ↦ by
      have hup : (x : ℂ) + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        rw [mem_oscUpperHalf_iff]; simp [hδ_pos]
      exact ⟨hup, hQ_low _ hup (by simpa using hδ_lt'.trans_le (min_le_left _ _))⟩
    have hS_arcs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        oscOuterArcParam γ θ + Complex.I * (δ : ℂ) ∈ S ∧
        oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ S ∧
        oscCenterArcParam γ θ + Complex.I * (δ : ℂ) ∈ S ∧
        oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ S := fun θ hθ ↦ by
      have h1_up : oscOuterArcParam γ θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        simpa [arcParam, oscOuterArcParam_def] using
          harc_up (Real.cos γ) (4 * Real.exp 1) hro θ hθ
      have h2_up : oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        simpa [arcParam, oscMinusOneArcParam_def] using harc_up (-1) ε hε0 θ hθ
      have h3_up : oscCenterArcParam γ θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        simpa [arcParam, oscCenterArcParam_def] using
          harc_up (Real.cos γ) (Real.sin γ ^ 2 / 8) hrx θ hθ
      have h4_up : oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        simpa [arcParam, oscPlusOneArcParam_def] using harc_up 1 ε hε0 θ hθ
      refine ⟨⟨h1_up, ?_⟩, ⟨h2_up, ?_⟩, ⟨h3_up, ?_⟩, ⟨h4_up, ?_⟩⟩
      · rw [← hQ_eq _ h1_up]
        simpa [arcParam, oscOuterArcParam_def] using hne_out θ hθ δ ⟨hδ_pos.le,
          hδ_lt'.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      · rw [← hQ_eq _ h2_up]
        simpa [arcParam, oscMinusOneArcParam_def] using hne_neg θ hθ δ ⟨hδ_pos.le,
          hδ_lt'.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      · rw [← hQ_eq _ h3_up]
        simpa [arcParam, oscCenterArcParam_def] using hne_cen θ hθ δ ⟨hδ_pos.le,
          hδ_lt'.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))⟩
      · rw [← hQ_eq _ h4_up]
        simpa [arcParam, oscPlusOneArcParam_def] using hne_pos θ hθ δ ⟨hδ_pos.le,
          hδ_lt'.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))⟩
    have hslit_up (t : ℝ) : (t : ℂ) + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
      rw [mem_oscUpperHalf_iff]; simp [hδ_pos]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hδ_pos h,
      cycle_integral_oscKeyholeCycle hγ0 hγπ hε0 hε hF_cont hS_diam hS_arcs]
    have ha1 : (∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ *
          F (oscOuterArcParam γ θ + Complex.I * (δ : ℂ))) =
        ∫ θ in (0 : ℝ)..Real.pi, deriv (oscOuterArcParam γ) θ *
          G (oscOuterArcParam γ θ + Complex.I * (δ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hup : oscOuterArcParam γ θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        have := harc_up (Real.cos γ) (4 * Real.exp 1) hro θ hθ
        rwa [arcParam, ← oscOuterArcParam_def] at this
      rw [hFG _ hup]
    have ha2 : (∫ θ in (0 : ℝ)..Real.pi, deriv (oscMinusOneArcParam ε) θ *
          F (oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ))) =
        ∫ θ in (0 : ℝ)..Real.pi, deriv (oscMinusOneArcParam ε) θ *
          G (oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hup : oscMinusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        have := harc_up (-1) ε hε0 θ hθ
        rw [arcParam, Complex.ofReal_neg, Complex.ofReal_one, ← oscMinusOneArcParam_def] at this
        exact this
      rw [hFG _ hup]
    have ha3 : (∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ *
          F (oscCenterArcParam γ θ + Complex.I * (δ : ℂ))) =
        ∫ θ in (0 : ℝ)..Real.pi, deriv (oscCenterArcParam γ) θ *
          G (oscCenterArcParam γ θ + Complex.I * (δ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hup : oscCenterArcParam γ θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        have := harc_up (Real.cos γ) (Real.sin γ ^ 2 / 8) hrx θ hθ
        rwa [arcParam, ← oscCenterArcParam_def] at this
      rw [hFG _ hup]
    have ha4 : (∫ θ in (0 : ℝ)..Real.pi, deriv (oscPlusOneArcParam ε) θ *
          F (oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ))) =
        ∫ θ in (0 : ℝ)..Real.pi, deriv (oscPlusOneArcParam ε) θ *
          G (oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hup : oscPlusOneArcParam ε θ + Complex.I * (δ : ℂ) ∈ oscUpperHalf := by
        have := harc_up 1 ε hε0 θ hθ
        rw [arcParam, Complex.ofReal_one, ← oscPlusOneArcParam_def] at this
        exact this
      rw [hFG _ hup]
    rw [ha1, ha2, ha3, ha4]
    simp only [intervalIntegral.integral_congr fun t _ ↦ hFG _ (hslit_up t)]
  have harc_tend (c R : ℝ) (hR : 0 < R) (hc0 : c + R ≠ -1 ∧ c + R ≠ Real.cos γ ∧ c + R ≠ 1)
      (hcpi : c - R ≠ -1 ∧ c - R ≠ Real.cos γ ∧ c - R ≠ 1) (f : ℝ → ℂ)
      (hf_eq : ∀ θ, f θ = arcParam c R θ)
      (hf_mem : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, f θ ∈ oscUpperHalf)
      (hQ_ne : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, Q_ext (f θ) ≠ 0) :
      Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, deriv f θ * G (f θ + Complex.I * (δ : ℂ)))
        (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..Real.pi, deriv f θ * F (f θ))) := by
    have hf_fun : f = arcParam c R := funext hf_eq
    have hw_cont : Continuous (deriv f) := by
      rw [show deriv f = fun θ : ℝ ↦ Complex.I * (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) by
        funext θ; rw [hf_fun, deriv_arcParam] ]
      exact continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp)
    have ht := tendsto_compact_tube_of_mem_oscSlitBar α β γ Real.pi_pos.le (hc_arc c R)
      (deriv f) hw_cont Q_ext hQ_cont (hm_arc c R hR hc0 hcpi) fun θ hθ ↦ by
        rw [← hf_eq θ]; exact hQ_ne θ hθ
    have heq_f : (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi,
          deriv f θ * G (f θ + Complex.I * (δ : ℂ))) =
        fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, deriv f θ *
          (oscAmplitudeExt α β γ (arcParam c R θ + Complex.I * (δ : ℂ)) /
            Q_ext (arcParam c R θ + Complex.I * (δ : ℂ))) := by
      funext δ; simp only [G, hf_fun]
    have hcongr_lim : (∫ θ in (0 : ℝ)..Real.pi,
          deriv f θ * (oscAmplitudeExt α β γ (arcParam c R θ) / Q_ext (arcParam c R θ))) =
        ∫ θ in (0 : ℝ)..Real.pi, deriv f θ * F (f θ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton Real.pi)] with θ hθ_ne hθ_mem
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ_mem
      have hup := hf_mem θ ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
      rw [← hf_eq θ]
      exact congrArg (deriv f θ * ·) (hFG (f θ) hup).symm
    rw [heq_f, ← hcongr_lim]; exact ht
  have hslit_tend (a b : ℝ) (hab : a ≤ b)
      (h_avoid : ∀ t ∈ Set.Icc a b, t ≠ -1 ∧ t ≠ Real.cos γ ∧ t ≠ 1) :
      Tendsto (fun δ : ℝ ↦ ∫ t in a..b, G ((t : ℂ) + Complex.I * (δ : ℂ)))
        (𝓝[>] 0) (𝓝 (∫ t in a..b, oscUpperLimit F t)) := by
    have hg_mem : ∀ t ∈ Set.Icc a b, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
        (t : ℂ) + Complex.I * (δ : ℂ) ∈ oscSlitBar γ := fun t ht δ hδ ↦ by
      rcases eq_or_lt_of_le hδ.1 with rfl | hδp
      · right; refine ⟨by simp, ?_⟩; simpa using h_avoid t ht
      · left; rw [mem_oscUpperHalf_iff]; simp [hδp]
    have ht := tendsto_compact_tube_of_mem_oscSlitBar α β γ hab Complex.continuous_ofReal
      (fun _ ↦ (1 : ℂ)) continuous_const Q_ext hQ_cont hg_mem fun t ht ↦
        hQ_slit t (h_avoid t ht).1 (h_avoid t ht).2.1 (h_avoid t ht).2.2
    simp only [one_mul] at ht
    have hcongr_lim : (∫ t in a..b, G (t : ℂ)) = ∫ t in a..b, oscUpperLimit F t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht_mem
      rw [Set.uIoc_of_le hab] at ht_mem
      obtain ⟨ht1, htc, ht2⟩ := h_avoid t ⟨ht_mem.1.le, ht_mem.2⟩
      have hQ_lim : Tendsto Q (𝓝[oscUpperHalf] (t : ℂ)) (𝓝 (Q_ext (t : ℂ))) := by
        refine ((hQ_cont (t : ℂ) (Or.inr ⟨rfl, ht1, htc, ht2⟩)).mono_left
          (nhdsWithin_mono (t : ℂ) Set.subset_union_left)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw using hQ_eq w hw
      dsimp only [G]
      rw [oscAmplitudeExt_eq_ofReal,
        oscUpperLimit_div_ofReal ht1 htc ht2 hQ_lim (hQ_slit t ht1 htc ht2)]
    exact hcongr_lim ▸ ht
  have hav_all := slit_endpoints_avoid_sing hγ0 hγπ hε0 hε
  have ht_out := harc_tend (Real.cos γ) (4 * Real.exp 1) hro hce_out0 hce_outpi
    (oscOuterArcParam γ) (oscOuterArcParam_def γ) (fun _ hθ ↦ oscOuterArcParam_mem_oscUpperHalf hθ)
    fun θ hθ ↦ (hQ_arc θ hθ).1
  have ht_neg := harc_tend (-1) ε hε0 hce_neg0 hce_negpi
    (oscMinusOneArcParam ε) (fun θ ↦ by simp [oscMinusOneArcParam_def, arcParam])
    (fun _ hθ ↦ oscMinusOneArcParam_mem_oscUpperHalf hε0 hθ) fun θ hθ ↦ (hQ_arc θ hθ).2.1
  have ht_cen := harc_tend (Real.cos γ) (Real.sin γ ^ 2 / 8) hrx hce_cen0 hce_cenpi
    (oscCenterArcParam γ) (oscCenterArcParam_def γ)
    (fun _ hθ ↦ oscCenterArcParam_mem_oscUpperHalf hγ0 hlt hθ) fun θ hθ ↦ (hQ_arc θ hθ).2.2.1
  have ht_pos := harc_tend 1 ε hε0 hce_pos0 hce_pospi
    (oscPlusOneArcParam ε) (fun θ ↦ by simp [oscPlusOneArcParam_def, arcParam])
    (fun _ hθ ↦ oscPlusOneArcParam_mem_oscUpperHalf hε0 hθ) fun θ hθ ↦ (hQ_arc θ hθ).2.2.2
  have ht_s1 := hslit_tend (-4 * Real.exp 1 + Real.cos γ) (-1 - ε)
    (by linarith [hord1.1, hord1.2]) fun t ht ↦ hav_all t (Or.inl (Or.inl (Or.inl ht)))
  have ht_s2 := hslit_tend (-1 + ε) (Real.cos γ - Real.sin γ ^ 2 / 8)
    (by linarith [hord2.1, hord2.2]) fun t ht ↦ hav_all t (Or.inl (Or.inl (Or.inr ht)))
  have ht_s3 := hslit_tend (Real.cos γ + Real.sin γ ^ 2 / 8) (1 - ε)
    (by linarith [hord3.1, hord3.2]) fun t ht ↦ hav_all t (Or.inl (Or.inr ht))
  have ht_s4 := hslit_tend (1 + ε) (Real.cos γ + 4 * Real.exp 1)
    (by linarith [hord4.1, hord4.2]) fun t ht ↦ hav_all t (Or.inr ht)
  rw [oscKeyholeIntegralEps_def]
  exact (((((((ht_out.add ht_s1).sub ht_neg).add ht_s2).sub ht_cen).add ht_s3).sub
    ht_pos).add ht_s4).congr' (EventuallyEq.symm hev_eq)

end Papers.arxiv_2508_04520
end
end

