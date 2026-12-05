module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Lloyd N. Trefethen,
   "Quadrature formulas from rational approximations", arXiv:2507.14971,
   https://arxiv.org/abs/2507.14971, DOI: https://doi.org/10.1093/imanum/draf138. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Curve.Rectangle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Formalization Notes counterexamples and repaired theorems (`arXiv:2507.14971`)

This module formalizes compiling counterexamples on canonical complex contour cycles and circles,
together with sharp repaired theorems, for three statement discrepancies in the compiled source of
Horning and Trefethen, *Quadrature formulas from rational approximations* (`arXiv:2507.14971`).

## Main declarations

* `Papers.arxiv_2507_14971.cauchyTransform_unitCircle_eq_neg_indicator`,
  `Papers.arxiv_2507_14971.cauchyTransform_unitCircle_zero_eq_neg_one`,
  `Papers.arxiv_2507_14971.cauchyTransform_unitCircle_zero_ne_one`,
  `Papers.arxiv_2507_14971.twoCircle_cauchyJump_repaired`,
  `Papers.arxiv_2507_14971.twoCircle_cauchyJump_posSign_inv_eq_neg_one`: exact sign of the
  Cauchy transform of `(2πi)⁻¹` on the positively oriented unit circle and the resulting two-circle
  contour identity.
* `Papers.arxiv_2507_14971.hankelBoxCycle`,
  `Papers.arxiv_2507_14971.neg_one_not_mem_trace_hankelBoxCycle`,
  `Papers.arxiv_2507_14971.windingNumber_neg_one_hankelBoxCycle`,
  `Papers.arxiv_2507_14971.isNullHomologous_hankelBoxCycle_univ`,
  `Papers.arxiv_2507_14971.hankelBox_test_integrand_eq_neg_two_pi_I`,
  `Papers.arxiv_2507_14971.hankelBox_test_integrand_ne_one`,
  `Papers.arxiv_2507_14971.hankelBox_test_integrand_normalized_eq_neg_one`,
  `Papers.arxiv_2507_14971.hankelBox_test_integrand_normalized_ne_one`,
  `Papers.arxiv_2507_14971.rational_quadrature_hankel_test_identity`,
  `Papers.arxiv_2507_14971.rational_quadrature_hankel_test_onePole_eq_one`,
  `Papers.arxiv_2507_14971.hankelBox_repaired_clockwise_eq_one`: normalization and orientation
  sign in the Hankel contour integral and rational quadrature test problem.
* `Papers.arxiv_2507_14971.branchSqrtQuart`,
  `Papers.arxiv_2507_14971.branchSqrtQuart_sq`,
  `Papers.arxiv_2507_14971.branchSqrtQuart_unitCircle_integral_eq_quarter`,
  `Papers.arxiv_2507_14971.branchSqrtQuart_unitCircle_integral_ne_one`,
  `Papers.arxiv_2507_14971.branchSqrtQuart_scaled_unitCircle_integral_eq_one`: exact normalized
  unit-circle integral of the exterior branch of `-2√(z² - 1/4)`.

## Source correspondence

* `p.tex`, eq. `\eqref{cauchyjump}` (lines 938–944) and MATLAB code
  (lines 962–966): Cauchy transform sign on the positively oriented unit circle.
* `p.tex`, eq. `\eqref{hankel}` (lines 694–701) and numerical test
  (lines 740–755): Hankel contour normalization `(2πi)⁻¹` and orientation sign.
* `p.tex`, Section 9 (lines 976–983): unit-circle test integrand
  `f(z) = -2√(z² - 1/4)` and its normalized integral `1/4` versus `1`.

## Formalization Notes

1. With weight `w(z) = (2πi)⁻¹` on the positively oriented unit circle `S`, `\eqref{cauchytrans}`
   gives `C(s) = ∮_S (2πi)⁻¹ / (s - z) dz = -1` for `‖s‖ < 1` and `0` for `‖s‖ > 1` (matching
   line 964 of the paper's code), rather than `+1` inside `S` as displayed in `\eqref{cauchyjump}`.
2. Eq. `\eqref{hankel}` omits `(2πi)⁻¹`, and for a counterclockwise Hankel contour wrapping around
   `(-∞, 0]` (enclosing `-1` with winding number `+1`), `(2πi)⁻¹ ∫_γ e^z (-e¹/(1+z)) dz = -1`,
   while the rational quadrature sum `∑ c_k f(z_k) = e¹ r(-1) = +1` approximates the clockwise
   normalized integral `(2πi)⁻¹ ∫_{-γ} e^z f(z) dz`.
3. For the branch of `-2√(z² - 1/4)` analytic on `{z : ‖z‖ > 1/2}` and asymptotic to `-2z` at
   `+∞`, the Laurent series at `∞` is `-2z + 1/(4z) + O(z⁻³)`, so `(2πi)⁻¹ ∮_{|z|=1} f(z) dz`
   equals `1/4` rather than `1`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set

namespace Papers.arxiv_2507_14971

/-! ### 1. Cauchy transform sign on the positively oriented unit circle -/

/-- For `s` off the unit circle, the Cauchy transform of the weight `(2πi)⁻¹` on the positively
oriented unit circle evaluates to `-1` inside the unit disc and `0` outside. -/
theorem cauchyTransform_unitCircle_eq_neg_indicator {s : ℂ} (hs : ‖s‖ ≠ 1) :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ / (s - z))
        (TauCeti.Contour.circleCycle 0 1) =
      if ‖s‖ < 1 then -1 else 0 := by
  have hrew : (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ / (s - z)) =
      fun z : ℂ ↦ (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) * (z - s)⁻¹ := by
    funext z
    rw [div_eq_mul_inv, ← neg_sub z s, inv_neg]
    ring
  rw [TauCeti.Contour.Cycle.integral_circleCycle, hrew, circleIntegral.integral_const_mul]
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hmem : s ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hlt
    have hite : (if ‖s‖ < 1 then (-1 : ℂ) else 0) = -1 := by simp [hlt]
    rw [hite, circleIntegral.integral_sub_inv_of_mem_ball hmem, neg_mul,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · have hdist : (1 : ℝ) < dist s 0 := by simpa [dist_zero_right] using hgt
    have hite : (if ‖s‖ < 1 then (-1 : ℂ) else 0) = 0 := by simp [not_lt_of_gt hgt]
    rw [hite, TauCeti.Contour.circleIntegral_sub_inv_eq_zero_of_lt_dist zero_le_one hdist, mul_zero]

/-- At `s = 0`, the Cauchy transform of `(2πi)⁻¹` on the positively oriented unit circle equals
`-1`. -/
theorem cauchyTransform_unitCircle_zero_eq_neg_one :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ / ((0 : ℂ) - z))
        (TauCeti.Contour.circleCycle 0 1) = -1 := by
  have h := cauchyTransform_unitCircle_eq_neg_indicator (s := (0 : ℂ)) (by simp)
  simpa using h

/-- Counterexample at `s = 0`: the Cauchy transform of `(2πi)⁻¹` on the positively oriented unit
circle does not equal `+1`. -/
theorem cauchyTransform_unitCircle_zero_ne_one :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ / ((0 : ℂ) - z))
        (TauCeti.Contour.circleCycle 0 1) ≠ 1 := by
  rw [cauchyTransform_unitCircle_zero_eq_neg_one]
  norm_num

/-- Auxiliary homology deformation: for `f` holomorphic on an open neighborhood of the closed
annulus `{z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}`, the integral of `f` over `circleCycle 0 (1 / 2)`
equals its integral over `circleCycle 0 1`. -/
private lemma integral_halfCircle_eq_unitCircle {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ U) (hf : DifferentiableOn ℂ f U) :
    TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle 0 (1 / 2)) =
      TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle 0 1) := by
  have hIn : TauCeti.Contour.Cycle.IsIn
      (TauCeti.Contour.circleCycle 0 1 - TauCeti.Contour.circleCycle 0 (1 / 2)) U := by
    rw [sub_eq_add_neg]
    refine TauCeti.Contour.Cycle.IsIn.add ?_ (TauCeti.Contour.Cycle.isIn_neg_iff.mpr ?_)
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hz
      exact hsub ⟨by linarith, by linarith⟩
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by norm_num)] at hz
      exact hsub ⟨by linarith, by linarith⟩
  have hNull : TauCeti.Contour.Cycle.IsNullHomologous
      (TauCeti.Contour.circleCycle 0 1 - TauCeti.Contour.circleCycle 0 (1 / 2)) U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_notV : w ∉ {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun h ↦ hwU (hsub h)
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hw_notV
    rw [map_sub, sub_eq_zero]
    rcases hw_notV with hlt | hgt
    · rw [TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by simpa [dist_zero_right] using hlt.trans (by norm_num : (1 / 2 : ℝ) < 1)),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by simpa [dist_zero_right] using hlt)]
    · rw [TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
          (by simpa [dist_zero_right] using (by norm_num : (1 : ℝ) < 2).trans hgt),
        TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num)
          (by simpa [dist_zero_right] using (by norm_num : (1 / 2 : ℝ) < 2).trans hgt)]
  have hzero := TauCeti.Contour.Cycle.homologyCauchyTheorem hU hIn hf hNull
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- Integrating `f s * (if ‖s‖ < 1 then c else 0)` over the two-circle cycle
`circleCycle 0 2 - circleCycle 0 (1 / 2)` yields `-c` times the `circleCycle 0 (1 / 2)` integral
of `f`. -/
private lemma twoCircle_piecewiseConst_eq (f : ℂ → ℂ) (c : ℂ) :
    TauCeti.Contour.Cycle.integral
        (fun s ↦ f s * (if ‖s‖ < 1 then c else 0))
        (TauCeti.Contour.circleCycle 0 2 - TauCeti.Contour.circleCycle 0 (1 / 2)) =
      -c * TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle 0 (1 / 2)) := by
  rw [map_sub, TauCeti.Contour.Cycle.integral_circleCycle,
    TauCeti.Contour.Cycle.integral_circleCycle, TauCeti.Contour.Cycle.integral_circleCycle]
  have h2 : (∮ s in C(0, (2 : ℝ)), f s * (if ‖s‖ < 1 then c else 0)) = 0 := by
    have hcongr : EqOn (fun s ↦ f s * (if ‖s‖ < 1 then c else 0)) (fun _ ↦ 0) (sphere 0 2) := by
      intro s hs
      rw [mem_sphere_zero_iff_norm] at hs
      have hnot : ¬ (‖s‖ < 1) := by linarith
      simp [hnot]
    rw [circleIntegral.integral_congr (by norm_num) hcongr]
    simp [circleIntegral]
  have h12 : (∮ s in C(0, (1 / 2 : ℝ)), f s * (if ‖s‖ < 1 then c else 0)) =
      c * (∮ s in C(0, (1 / 2 : ℝ)), f s) := by
    have hcongr : EqOn (fun s ↦ f s * (if ‖s‖ < 1 then c else 0)) (fun s ↦ c * f s)
        (sphere 0 (1 / 2)) := by
      intro s hs
      rw [mem_sphere_zero_iff_norm] at hs
      have hlt : ‖s‖ < 1 := by linarith
      simp [hlt, mul_comm]
    rw [circleIntegral.integral_congr (by norm_num) hcongr, circleIntegral.integral_const_mul]
  rw [h2, h12]
  ring

/-- Repaired two-circle jump identity: integrating `f` against `-1_{‖s‖ < 1}` over
`circleCycle 0 2 - circleCycle 0 (1 / 2)` recovers the normalized unit-circle integral of `f` for
every `f` holomorphic on an open neighborhood of `{z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}`. -/
theorem twoCircle_cauchyJump_repaired {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ U) (hf : DifferentiableOn ℂ f U) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun s ↦ f s * (if ‖s‖ < 1 then (-1 : ℂ) else 0))
          (TauCeti.Contour.circleCycle 0 2 - TauCeti.Contour.circleCycle 0 (1 / 2)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle 0 1) := by
  rw [twoCircle_piecewiseConst_eq, integral_halfCircle_eq_unitCircle hU hsub hf]
  ring

/-- Using `+1` instead of `-1` on the interior circle negates the unit-circle integral. -/
theorem twoCircle_cauchyJump_posSign_eq_neg {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ U) (hf : DifferentiableOn ℂ f U) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun s ↦ f s * (if ‖s‖ < 1 then (1 : ℂ) else 0))
          (TauCeti.Contour.circleCycle 0 2 - TauCeti.Contour.circleCycle 0 (1 / 2)) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral f (TauCeti.Contour.circleCycle 0 1)) := by
  rw [twoCircle_piecewiseConst_eq, integral_halfCircle_eq_unitCircle hU hsub hf]
  ring

/-- Concrete counterexample at `f(z) = z⁻¹`: using `+1` in the interior of the unit circle yields
`-1` instead of `1` on the two-circle contour `circleCycle 0 2 - circleCycle 0 (1 / 2)`. -/
theorem twoCircle_cauchyJump_posSign_inv_eq_neg_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun s ↦ s⁻¹ * (if ‖s‖ < 1 then (1 : ℂ) else 0))
          (TauCeti.Contour.circleCycle 0 2 - TauCeti.Contour.circleCycle 0 (1 / 2)) = -1 := by
  have hsub : {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ⊆ {z : ℂ | z ≠ 0} := by
    intro z hz h0
    subst h0
    norm_num at hz
  have hf : DifferentiableOn ℂ (fun s : ℂ ↦ s⁻¹) {z : ℂ | z ≠ 0} :=
    fun z hz ↦ (differentiableAt_id.inv hz).differentiableWithinAt
  rw [twoCircle_cauchyJump_posSign_eq_neg isOpen_ne hsub hf,
    TauCeti.Contour.Cycle.integral_circleCycle]
  have hinv : (∮ z in C(0, (1 : ℝ)), z⁻¹) = 2 * Real.pi * Complex.I := by
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
  rw [hinv, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- Concrete counterexample at `f(z) = z⁻¹`: using `+1` in the interior fails to match the
normalized unit-circle integral `(2πi)⁻¹ ∮_{|z|=1} z⁻¹ dz = 1`. -/
theorem twoCircle_cauchyJump_posSign_inv_ne_unitCircle :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun s ↦ s⁻¹ * (if ‖s‖ < 1 then (1 : ℂ) else 0))
          (TauCeti.Contour.circleCycle 0 2 - TauCeti.Contour.circleCycle 0 (1 / 2)) ≠
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun s : ℂ ↦ s⁻¹) (TauCeti.Contour.circleCycle 0 1) := by
  rw [twoCircle_cauchyJump_posSign_inv_eq_neg_one, TauCeti.Contour.Cycle.integral_circleCycle]
  have hinv : (∮ z in C(0, (1 : ℝ)), z⁻¹) = 2 * Real.pi * Complex.I := by
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
  rw [hinv, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  norm_num

/-! ### 2. Normalization and orientation sign in the Hankel quadrature test -/

/-- Counterclockwise rectangular Hankel box cycle enclosing `z = -1` inside `[-R, 1] × [-1, 1]`
for `R > 1`. -/
def hankelBoxCycleParam (R : ℝ) : TauCeti.Contour.PiecewiseC1ClosedCurve :=
  TauCeti.Contour.PiecewiseC1ClosedCurve.of (Complex.rectBoundary (-R - Complex.I) (1 + Complex.I))
    (Complex.isPiecewiseC1On_rectBoundary _ _)
    ((Complex.rectBoundary_zero _ _).trans (Complex.rectBoundary_four _ _).symm)

/-- Counterclockwise rectangular Hankel box cycle enclosing `z = -1` inside `[-2, 1] × [-1, 1]`. -/
def hankelBoxCycle : TauCeti.Contour.Cycle :=
  (Complex.rectPolygon (-2 - Complex.I) (1 + Complex.I)).contourCycle

/-- The pole `z = -1` does not lie on the trace of `hankelBoxCycleParam R` for `1 < R`. -/
private lemma neg_one_not_mem_trace_hankelBoxParam {R : ℝ} (hR : 1 < R) :
    (-1 : ℂ) ∉ TauCeti.Contour.Cycle.trace (FreeAbelianGroup.of (hankelBoxCycleParam R)) := by
  rw [hankelBoxCycleParam, TauCeti.Contour.Cycle.trace_of_raw, Set.uIcc_of_le (by norm_num),
    Complex.image_rectBoundary, Complex.frontier_rectangle]
  simp only [sub_re, neg_re, ofReal_re, I_re, sub_zero, add_re, one_re, add_zero, sub_im, neg_im,
    ofReal_im, I_im, add_im, one_im, zero_add, mem_union, mem_reProdIm, mem_insert_iff,
    mem_singleton_iff]
  rintro (⟨_, h2 | h2⟩ | ⟨h1 | h1, _⟩) <;> linarith

/-- The pole `z = -1` does not lie on the trace of `hankelBoxCycle`. -/
theorem neg_one_not_mem_trace_hankelBoxCycle :
    (-1 : ℂ) ∉ TauCeti.Contour.Cycle.trace hankelBoxCycle := by
  rw [hankelBoxCycle, Polygon.trace_contourCycle, Complex.boundary_rectPolygon,
    Complex.frontier_rectangle]
  simp only [sub_re, neg_re, one_re, I_re, sub_zero, add_re, add_zero, sub_im, neg_im,
    one_im, I_im, add_im, zero_add, mem_union, mem_reProdIm, mem_insert_iff,
    mem_singleton_iff]
  norm_num

/-- The counterclockwise cycle `hankelBoxCycle` winds `+1` times around `z = -1`. -/
theorem windingNumber_neg_one_hankelBoxCycle :
    TauCeti.Contour.Cycle.windingNumber (-1 : ℂ) hankelBoxCycle = 1 := by
  rw [hankelBoxCycle, Polygon.contourCycle_def, Polygon.contourCurve_def,
    TauCeti.Contour.Cycle.windingNumber_of_raw, Nat.cast_ofNat, ← Complex.rectBoundary_def]
  refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
  simp only [mem_reProdIm, mem_Ioo, sub_re, neg_re, one_re, I_re, sub_zero, add_re,
    add_zero, sub_im, neg_im, one_im, I_im, add_im, zero_add]
  norm_num

/-- `hankelBoxCycle` is null-homologous in `ℂ`. -/
theorem isNullHomologous_hankelBoxCycle_univ :
    hankelBoxCycle.IsNullHomologous Set.univ :=
  TauCeti.Contour.Cycle.isNullHomologous_univ hankelBoxCycle

/-- Along any counterclockwise Hankel truncation rectangle `[-R, 1] × [-1, 1]` (`1 < R`), the test
integrand `e^z (-e¹/(1 + z))` integrates to `-2πi` independently of `R`. -/
theorem hankelBoxParam_test_integrand_eq_neg_two_pi_I {R : ℝ} (hR : 1 < R) :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z)))
        (FreeAbelianGroup.of (hankelBoxCycleParam R)) =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp z * (-Complex.exp 1)
  have hrew : (fun z : ℂ ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) =
      fun z ↦ g z / (z - (-1 : ℂ)) := by
    funext z; dsimp [g]; rw [mul_div_assoc, sub_neg_eq_add, add_comm 1 z]
  have hg : DifferentiableOn ℂ g Set.univ :=
    (Complex.differentiable_exp.mul_const (-Complex.exp 1)).differentiableOn
  have hIn : TauCeti.Contour.Cycle.IsIn (FreeAbelianGroup.of (hankelBoxCycleParam R)) Set.univ :=
    TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _)
  have hcif := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous isOpen_univ hg hIn
    (TauCeti.Contour.Cycle.isNullHomologous_univ _) (neg_one_not_mem_trace_hankelBoxParam hR)
  have hwind : TauCeti.Contour.Cycle.windingNumber (-1 : ℂ)
      (FreeAbelianGroup.of (hankelBoxCycleParam R)) = 1 := by
    rw [hankelBoxCycleParam, TauCeti.Contour.Cycle.windingNumber_of_raw]
    refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    simp only [mem_reProdIm, mem_Ioo, sub_re, neg_re, ofReal_re, I_re, sub_zero, add_re, one_re,
      add_zero, sub_im, neg_im, ofReal_im, I_im, add_im, one_im, zero_add]
    constructor <;> constructor <;> linarith
  rw [hrew, hcif, hwind]
  have hgval : g (-1) = -1 := by
    dsimp [g]
    rw [mul_neg, ← Complex.exp_add]
    norm_num
  rw [hgval]
  ring

/-- Along the counterclockwise `hankelBoxCycle`, the test integrand `e^z (-e¹/(1 + z))` integrates
to `-2πi`. -/
theorem hankelBox_test_integrand_eq_neg_two_pi_I :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) hankelBoxCycle =
      -(2 * (Real.pi : ℂ) * Complex.I) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp z * (-Complex.exp 1)
  have hrew : (fun z : ℂ ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) =
      fun z ↦ g z / (z - (-1 : ℂ)) := by
    funext z; dsimp [g]; rw [mul_div_assoc, sub_neg_eq_add, add_comm 1 z]
  have hg : DifferentiableOn ℂ g Set.univ :=
    (Complex.differentiable_exp.mul_const (-Complex.exp 1)).differentiableOn
  have hIn : TauCeti.Contour.Cycle.IsIn hankelBoxCycle Set.univ :=
    TauCeti.Contour.Cycle.isIn_iff.mpr (subset_univ _)
  have hcif := TauCeti.Contour.Cycle.cauchyIntegralFormula_nullHomologous isOpen_univ hg hIn
    isNullHomologous_hankelBoxCycle_univ neg_one_not_mem_trace_hankelBoxCycle
  rw [hrew, hcif, windingNumber_neg_one_hankelBoxCycle]
  have hgval : g (-1) = -1 := by
    dsimp [g]
    rw [mul_neg, ← Complex.exp_add]
    norm_num
  rw [hgval]
  ring

/-- Counterexample without the `(2πi)⁻¹` factor: the unnormalized Hankel box integral of
`e^z (-e¹/(1 + z))` is `-2πi ≠ 1`. -/
theorem hankelBox_test_integrand_ne_one :
    TauCeti.Contour.Cycle.integral
        (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) hankelBoxCycle ≠ 1 := by
  rw [hankelBox_test_integrand_eq_neg_two_pi_I]
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- With `(2πi)⁻¹` included, the counterclockwise `hankelBoxCycle` integral of `e^z (-e¹/(1 + z))`
equals `-1`. -/
theorem hankelBox_test_integrand_normalized_eq_neg_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) hankelBoxCycle = -1 := by
  rw [hankelBox_test_integrand_eq_neg_two_pi_I, mul_neg,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-- Counterexample to the positive-sign claim under counterclockwise orientation: the normalized
counterclockwise Hankel box integral is `-1 ≠ 1`. -/
theorem hankelBox_test_integrand_normalized_ne_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) hankelBoxCycle ≠ 1 := by
  rw [hankelBox_test_integrand_normalized_eq_neg_one]
  norm_num

/-- Algebraic rational-quadrature identity: for any rational function `r(s) = ∑ c_k / (s - z_k)`
with poles `z_k ≠ -1`, the quadrature sum `∑ c_k f(z_k)` at `f(z) = -e¹/(1 + z)` equals
`e¹ r(-1)`. -/
theorem rational_quadrature_hankel_test_identity {n : ℕ} (poles res : Fin n → ℂ)
    (hp : ∀ k, poles k ≠ -1) :
    ∑ k : Fin n, res k * (-Complex.exp 1 / (1 + poles k)) =
      Complex.exp 1 * (∑ k : Fin n, res k / ((-1 : ℂ) - poles k)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (1 : ℂ) + poles k ≠ 0 := by
    intro h
    exact hp k (eq_neg_of_add_eq_zero_right h)
  have h2 : (-1 : ℂ) - poles k ≠ 0 := by
    intro h
    exact hp k (eq_neg_of_add_eq_zero_right (by linear_combination -h))
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff h1 h2]
  ring

/-- Concrete one-pole witness (`n = 1`, `poles = ![0]`, `res = ![-e⁻¹]`): the rational quadrature
sum evaluates to `+1`. -/
theorem rational_quadrature_hankel_test_onePole_eq_one :
    ∑ k : Fin 1, (![-Complex.exp (-1)] : Fin 1 → ℂ) k *
        (-Complex.exp 1 / (1 + (![0] : Fin 1 → ℂ) k)) = 1 := by
  rw [rational_quadrature_hankel_test_identity ![0] ![-Complex.exp (-1)] (fun k ↦ by
    fin_cases k
    norm_num)]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, sub_zero, div_neg, div_one, neg_neg]
  rw [← Complex.exp_add]
  norm_num

/-- Repaired Hankel orientation and normalization: reversing orientation to the clockwise cycle
`-hankelBoxCycle` and multiplying by `(2πi)⁻¹` gives `+1`, matching the rational quadrature sum. -/
theorem hankelBox_repaired_clockwise_eq_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral
          (fun z ↦ Complex.exp z * (-Complex.exp 1 / (1 + z))) (-hankelBoxCycle) = 1 := by
  rw [map_neg, hankelBox_test_integrand_eq_neg_two_pi_I, neg_neg,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

/-! ### 3. Exact unit-circle integral of the exterior branch of `-2√(z² - 1/4)` -/

/-- Exterior branch of `-2√(z² - 1/4)` analytic on `{z : ℂ | 1 / 2 < ‖z‖}` and asymptotic to
`-2z` as `z → +∞`. -/
def branchSqrtQuart (z : ℂ) : ℂ :=
  -2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))

/-- Unfolding lemma for `branchSqrtQuart`. -/
theorem branchSqrtQuart_def (z : ℂ) :
    branchSqrtQuart z = -2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2)) := rfl

/-- Off `z = 0`, `branchSqrtQuart z` squares to `4 * (z ^ 2 - 1 / 4)`. -/
theorem branchSqrtQuart_sq {z : ℂ} (hz : z ≠ 0) :
    branchSqrtQuart z ^ 2 = 4 * (z ^ 2 - 1 / 4) := by
  rw [branchSqrtQuart_def, mul_pow, Complex.sq_sqrt]
  field_simp
  ring

/-- On `{z : ℂ | 1 / 2 < ‖z‖}`, `1 - 1 / (4 * z ^ 2)` has positive real part and lies in
`Complex.slitPlane`. -/
private lemma one_sub_quart_inv_mem_slitPlane {z : ℂ} (hz : (1 / 2 : ℝ) < ‖z‖) :
    1 - 1 / (4 * z ^ 2) ∈ Complex.slitPlane := by
  have hnorm_sq : (1 : ℝ) < 4 * ‖z‖ ^ 2 := by nlinarith
  have h4z2 : ‖(4 : ℂ) * z ^ 2‖ = 4 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
  have hnorm_inv : ‖1 / ((4 : ℂ) * z ^ 2)‖ < 1 := by
    rw [one_div, norm_inv, h4z2]
    exact inv_lt_one_of_one_lt₀ hnorm_sq
  have hre_lt : (1 / ((4 : ℂ) * z ^ 2)).re < 1 :=
    (le_abs_self _).trans_lt ((Complex.abs_re_le_norm _).trans_lt hnorm_inv)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  simpa using sub_pos.mpr hre_lt

/-- `branchSqrtQuart` is complex differentiable on `{z : ℂ | 1 / 2 < ‖z‖}`. -/
private lemma differentiableOn_branchSqrtQuart :
    DifferentiableOn ℂ branchSqrtQuart {z : ℂ | (1 / 2 : ℝ) < ‖z‖} := by
  intro z hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hz)
  have h4z2_ne : (4 : ℂ) * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz_ne)
  have hinner : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - 1 / (4 * w ^ 2)) z :=
    (differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id.pow 2).const_mul 4) h4z2_ne)
  have hsqrt : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sqrt (1 - 1 / (4 * w ^ 2))) z :=
    hinner.cpow_const (one_sub_quart_inv_mem_slitPlane hz)
  have hdiff : DifferentiableAt ℂ branchSqrtQuart z :=
    ((differentiableAt_id.const_mul (-2 : ℂ)).mul hsqrt)
  exact hdiff.differentiableWithinAt

/-- For every `R ≥ 1`, the circle integral of `branchSqrtQuart` on `C(0, R)` equals its integral on
the unit circle `C(0, 1)`. -/
private lemma circleIntegral_branchSqrtQuart_eq_unit {R : ℝ} (hR : 1 ≤ R) :
    (∮ z in C(0, R), branchSqrtQuart z) = ∮ z in C(0, 1), branchSqrtQuart z := by
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hIn : TauCeti.Contour.Cycle.IsIn
      (TauCeti.Contour.circleCycle 0 R - TauCeti.Contour.circleCycle 0 1) U := by
    rw [sub_eq_add_neg]
    refine TauCeti.Contour.Cycle.IsIn.add ?_ (TauCeti.Contour.Cycle.isIn_neg_iff.mpr ?_)
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos (zero_lt_one.trans_le hR)] at hz
      change (1 / 2 : ℝ) < ‖z‖
      linarith
    · rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
      intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos zero_lt_one] at hz
      change (1 / 2 : ℝ) < ‖z‖
      linarith
  have hNull : TauCeti.Contour.Cycle.IsNullHomologous
      (TauCeti.Contour.circleCycle 0 R - TauCeti.Contour.circleCycle 0 1) U := by
    rw [TauCeti.Contour.Cycle.isNullHomologous_iff]
    intro w hwU
    have hw_le : ‖w‖ ≤ 1 / 2 := not_lt.mp hwU
    rw [map_sub, sub_eq_zero,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right] using hw_le.trans_lt (by linarith : (1 / 2 : ℝ) < R)),
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
        (by simpa [dist_zero_right] using hw_le.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))]
  have hzero := TauCeti.Contour.Cycle.homologyCauchyTheorem hU hIn
    differentiableOn_branchSqrtQuart hNull
  rw [map_sub, sub_eq_zero, TauCeti.Contour.Cycle.integral_circleCycle,
    TauCeti.Contour.Cycle.integral_circleCycle] at hzero
  exact hzero

/-- Remainder bound on `‖z‖ = R ≥ 1`: `‖branchSqrtQuart z - (-2 * z + (4 * z)⁻¹)‖ ≤ (16 * R ^ 3)⁻¹`.
-/
private lemma norm_branchSqrtQuart_sub_laurent_le {R : ℝ} (hR : 1 ≤ R) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) :
    ‖branchSqrtQuart z - (-2 * z + (4 * z)⁻¹)‖ ≤ (16 * R ^ 3)⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ zero_lt_one.trans_le hR)
  let u : ℂ := Complex.sqrt (1 - 1 / (4 * z ^ 2))
  have hu_re : 1 ≤ (u + 1).re := by
    have hu0 : 0 ≤ u.re := Complex.sqrt_re_nonneg _
    simp only [add_re, one_re]
    linarith
  have hu_norm : 1 ≤ ‖u + 1‖ :=
    hu_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (u + 1)))
  have hu_ne : u + 1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hu_norm)
  have hu2 : u ^ 2 = 1 - 1 / (4 * z ^ 2) := Complex.sq_sqrt _
  have hid : (branchSqrtQuart z - (-2 * z + (4 * z)⁻¹)) * (16 * z ^ 3 * (u + 1) ^ 2) = 1 := by
    have hstep : (-2 * z * u - (-2 * z + (4 * z)⁻¹)) * (16 * z ^ 3 * (u + 1) ^ 2) =
        -32 * z ^ 4 * (u ^ 2 - 1) * (u + 1) - 4 * z ^ 2 * (u ^ 2 + 2 * u + 1) := by
      field_simp [hz_ne]
      ring
    rw [branchSqrtQuart_def]
    change (-2 * z * u - (-2 * z + (4 * z)⁻¹)) * (16 * z ^ 3 * (u + 1) ^ 2) = 1
    rw [hstep, hu2]
    field_simp [hz_ne]
    ring
  rw [eq_inv_of_mul_eq_one_left hid, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
    norm_pow, hz]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 : ℝ) ≤ ‖u + 1‖ ^ 2 := by nlinarith
  nlinarith [pow_pos (zero_lt_one.trans_le hR) 3]

/-- Normalized unit-circle integral of `branchSqrtQuart`: `(2πi)⁻¹ ∮_{|z|=1} f(z) dz = 1/4`. -/
theorem branchSqrtQuart_unitCircle_integral_eq_quarter :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (-2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) = 1 / 4 := by
  have hnorm_zero :
      ‖(∮ z in C(0, (1 : ℝ)), branchSqrtQuart z) - (2 * (Real.pi : ℂ) * Complex.I / 4)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let R : ℝ := Real.pi / (8 * ε) + 1
    have hR : 1 ≤ R := by
      have hpos : 0 < Real.pi / (8 * ε) := div_pos Real.pi_pos (by positivity)
      linarith
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hlaur : (∮ z in C(0, R), (-2 * z + (4 * z)⁻¹)) = 2 * (Real.pi : ℂ) * Complex.I / 4 := by
      have hi1 : CircleIntegrable (fun z : ℂ ↦ -2 * z) 0 R :=
        (continuous_const.mul continuous_id).continuousOn.circleIntegrable'
      have hi2 : CircleIntegrable (fun z : ℂ ↦ (4 * z)⁻¹) 0 R := by
        refine ContinuousOn.circleIntegrable hR0.le ?_
        refine (continuousOn_const.mul continuousOn_id).inv₀ fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        exact mul_ne_zero (by norm_num) (norm_pos_iff.mp (hz ▸ hR0))
      have hz1 : (∮ z in C(0, R), (-2 : ℂ) * z) = 0 := by
        have h1 := circleIntegral.integral_sub_zpow_of_ne (n := 1) (by decide) 0 0 R
        simp only [sub_zero, zpow_one] at h1
        rw [circleIntegral.integral_const_mul, h1, mul_zero]
      have hz2 : (∮ z in C(0, R), (4 * z)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I / 4 := by
        have hrew : (fun z : ℂ ↦ (4 * z)⁻¹) = fun z : ℂ ↦ (4 : ℂ)⁻¹ * (z - 0)⁻¹ := by
          funext z
          rw [sub_zero, mul_inv, mul_comm]
        rw [hrew, circleIntegral.integral_const_mul,
          circleIntegral.integral_sub_center_inv 0 hR0.ne']
        ring
      rw [circleIntegral.integral_add hi1 hi2, hz1, zero_add, hz2]
    have hsub_int :
        (∮ z in C(0, (1 : ℝ)), branchSqrtQuart z) - (2 * (Real.pi : ℂ) * Complex.I / 4) =
          ∮ z in C(0, R), (branchSqrtQuart z - (-2 * z + (4 * z)⁻¹)) := by
      rw [← circleIntegral_branchSqrtQuart_eq_unit hR, ← hlaur]
      have hcb1 : CircleIntegrable branchSqrtQuart 0 R := by
        refine ContinuousOn.circleIntegrable hR0.le ?_
        refine differentiableOn_branchSqrtQuart.continuousOn.mono fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        change (1 / 2 : ℝ) < ‖z‖
        linarith
      have hcb2 : CircleIntegrable (fun z : ℂ ↦ -2 * z + (4 * z)⁻¹) 0 R := by
        refine CircleIntegrable.add
          ((continuous_const.mul continuous_id).continuousOn.circleIntegrable') ?_
        refine ContinuousOn.circleIntegrable hR0.le ?_
        refine (continuousOn_const.mul continuousOn_id).inv₀ fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        exact mul_ne_zero (by norm_num) (norm_pos_iff.mp (hz ▸ hR0))
      exact (circleIntegral.integral_sub hcb1 hcb2).symm
    have hbound : ‖∮ z in C(0, R), (branchSqrtQuart z - (-2 * z + (4 * z)⁻¹))‖ ≤
        2 * Real.pi * R * (16 * R ^ 3)⁻¹ :=
      circleIntegral.norm_integral_le_of_norm_le_const hR0.le fun z hz ↦
        norm_branchSqrtQuart_sub_laurent_le hR hz
    have hcalc : 2 * Real.pi * R * (16 * R ^ 3)⁻¹ = Real.pi / (8 * R ^ 2) := by
      field_simp
      ring
    have hlt_eps : Real.pi / (8 * R ^ 2) ≤ ε := by
      have hR_le_sq : R ≤ R ^ 2 := by nlinarith
      have hpi8 : Real.pi / (8 * ε) < R := by simp [R]
      calc Real.pi / (8 * R ^ 2)
          ≤ Real.pi / (8 * R) := by gcongr
        _ ≤ Real.pi / (8 * (Real.pi / (8 * ε))) := by gcongr
        _ = ε := by field_simp
    rw [hsub_int]
    exact hbound.trans (hcalc ▸ hlt_eps)
  have hint : (∮ z in C(0, (1 : ℝ)), branchSqrtQuart z) = 2 * (Real.pi : ℂ) * Complex.I / 4 :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (-2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2)))
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ z in C(0, 1), branchSqrtQuart z := rfl
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I / 4) := by rw [hint]
    _ = 1 / 4 := by field_simp [Complex.two_pi_I_ne_zero]

/-- Counterexample showing that `-2√(z² - 1/4)` does not have normalized unit-circle integral
`1`. -/
theorem branchSqrtQuart_unitCircle_integral_ne_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (-2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) ≠ 1 := by
  rw [branchSqrtQuart_unitCircle_integral_eq_quarter]
  norm_num

/-- Scaled integrand `-8 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2)) = -8 * √(z² - 1/4)` whose
normalized unit-circle integral equals `1`. -/
theorem branchSqrtQuart_scaled_unitCircle_integral_eq_one :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (-8 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) = 1 := by
  have hrew : (fun z : ℂ ↦ -8 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) =
      fun z : ℂ ↦ (4 : ℂ) * (-2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) := by
    funext z
    ring
  rw [hrew, circleIntegral.integral_const_mul, ← mul_assoc, mul_comm _ (4 : ℂ), mul_assoc,
    branchSqrtQuart_unitCircle_integral_eq_quarter]
  norm_num

/-- For the opposite continuous exterior branch `+2 z √(1 - 1/(4z²))`, the normalized
unit-circle integral is `-1/4 ≠ 1`. -/
theorem branchSqrtQuart_opp_unitCircle_integral_eq_neg_quarter :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) = -1 / 4 := by
  have hrew : (fun z : ℂ ↦ 2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) =
      fun z : ℂ ↦ (-1 : ℂ) * (-2 * z * Complex.sqrt (1 - 1 / (4 * z ^ 2))) := by
    funext z; ring
  rw [hrew, circleIntegral.integral_const_mul, ← mul_assoc, mul_comm _ (-1 : ℂ), mul_assoc,
    branchSqrtQuart_unitCircle_integral_eq_quarter]
  norm_num

/-- Under the literal principal square root `-2 * Complex.sqrt (z ^ 2 - 1 / 4)`, the integrand is
even so its unit-circle integral vanishes (`0 ≠ 1`). -/
theorem principalSqrtQuart_unitCircle_integral_eq_zero :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ z in C(0, 1), (-2 * Complex.sqrt (z ^ 2 - 1 / 4)) = 0 := by
  let g : ℂ → ℂ := fun z ↦ -2 * Complex.sqrt (z ^ 2 - 1 / 4)
  let h : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 1) θ • g (circleMap 0 1 θ)
  have hsqrt_meas : Measurable Complex.sqrt := by
    have hfn : Complex.sqrt = fun a : ℂ ↦
        ((Real.sqrt ((‖a‖ + a.re) / 2) : ℝ) : ℂ) +
          (if 0 ≤ a.im then (1 : ℂ) else -1) *
            ((Real.sqrt ((‖a‖ - a.re) / 2) : ℝ) : ℂ) * Complex.I := by
      funext a
      exact Complex.sqrt_eq_real_add_ite
    rw [hfn]
    refine (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        ((continuous_norm.add continuous_re).div_const 2).measurable)).add ?_
    refine ((Measurable.ite (measurableSet_le measurable_const continuous_im.measurable)
      measurable_const measurable_const).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp
          ((continuous_norm.sub continuous_re).div_const 2).measurable))).mul measurable_const
  have hg_meas : Measurable g :=
    measurable_const.mul (hsqrt_meas.comp ((continuous_pow 2).sub continuous_const).measurable)
  have hh_meas : Measurable h := by
    have hder_eq : (fun θ : ℝ ↦ deriv (circleMap 0 1) θ) =
        fun θ : ℝ ↦ circleMap 0 1 θ * Complex.I := by
      funext θ
      simp [deriv_circleMap]
    change Measurable fun θ ↦ deriv (circleMap 0 1) θ * g (circleMap 0 1 θ)
    simp_rw [hder_eq]
    exact ((continuous_circleMap 0 1).measurable.mul measurable_const).mul
      (hg_meas.comp (continuous_circleMap 0 1).measurable)
  have hh_bd : ∀ θ : ℝ, ‖h θ‖ ≤ 4 := fun θ ↦ by
    have hz1 : ‖circleMap 0 1 θ‖ = 1 := by simp [circleMap]
    have hder_norm : ‖deriv (circleMap 0 1) θ‖ = 1 := by
      rw [deriv_circleMap, norm_mul, hz1, Complex.norm_I, mul_one]
    have hw : ‖circleMap 0 1 θ ^ 2 - 1 / 4‖ ≤ 4 := by
      calc ‖circleMap 0 1 θ ^ 2 - 1 / 4‖
          ≤ ‖circleMap 0 1 θ ^ 2‖ + ‖(1 / 4 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 4 := by
            rw [norm_pow, hz1]
            norm_num
    have hsq : ‖Complex.sqrt (circleMap 0 1 θ ^ 2 - 1 / 4)‖ ≤ 2 := by
      have hsq2 : ‖Complex.sqrt (circleMap 0 1 θ ^ 2 - 1 / 4)‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← norm_pow, Complex.sq_sqrt]
        exact hw.trans (by norm_num)
      nlinarith [norm_nonneg (Complex.sqrt (circleMap 0 1 θ ^ 2 - 1 / 4))]
    dsimp [h, g]
    rw [norm_mul, hder_norm, one_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    linarith
  have hint_ioc : IntegrableOn h (Set.Ioc 0 (2 * Real.pi)) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hh_meas.aestronglyMeasurable 4
      (ae_of_all _ fun θ ↦ hh_bd θ)
  have h1 : IntervalIntegrable h volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
      (hint_ioc.mono_set (Set.Ioc_subset_Ioc_right (by linarith [Real.pi_pos])))
  have h2 : IntervalIntegrable h volume Real.pi (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
      (hint_ioc.mono_set (Set.Ioc_subset_Ioc_left Real.pi_pos.le))
  have hsplit : (∮ z in C(0, (1 : ℝ)), g z) =
      (∫ θ in (0 : ℝ)..Real.pi, h θ) + ∫ θ in Real.pi..(2 * Real.pi), h θ := by
    rw [circleIntegral]
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hpi : ∫ θ in Real.pi..(2 * Real.pi), h θ = -∫ θ in (0 : ℝ)..Real.pi, h θ := by
    have hshift :
        ∫ θ in Real.pi..(2 * Real.pi), h θ = ∫ θ in (0 : ℝ)..Real.pi, h (θ + Real.pi) := by
      have hs := (intervalIntegral.integral_comp_add_right h Real.pi (a := 0) (b := Real.pi)).symm
      simpa only [zero_add, ← two_mul] using hs
    rw [hshift, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcm : circleMap 0 1 (θ + Real.pi) = -circleMap 0 1 θ := by
      simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add,
        Complex.exp_pi_mul_I, mul_neg, mul_one]
    have hder : deriv (circleMap 0 1) (θ + Real.pi) = -deriv (circleMap 0 1) θ := by
      simp only [deriv_circleMap]
      rw [hcm]
      simp only [circleMap, zero_add, ofReal_one, one_mul]
      ring
    have hg_even : g (-circleMap 0 1 θ) = g (circleMap 0 1 θ) := by
      dsimp [g]; rw [neg_sq]
    dsimp [h]
    rw [hcm, hder, hg_even]
    ring
  have hint : (∮ z in C(0, (1 : ℝ)), (-2 * Complex.sqrt (z ^ 2 - 1 / 4))) = 0 := by
    change (∮ z in C(0, (1 : ℝ)), g z) = 0
    rw [hsplit, hpi, add_neg_cancel]
  rw [hint, mul_zero]

end Papers.arxiv_2507_14971

end
