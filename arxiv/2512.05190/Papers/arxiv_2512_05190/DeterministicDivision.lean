module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Steady-State Cell-Size Distribution under Deterministic Division

Formalization of Section 3.1 (`\label{sec:det_size_dist}`, Eqs. 7–12) of Farshid Jafarpour,
"Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size Regulation"
(`arXiv:2512.05190v2`).

## Source correspondence

- `main.tex`, Section 3.1,
  `\label{eq:det_size_dist_dyn}` (Eq. 7), Eq. 8, `\label{eq:hom_sol}` (Eq. 9),
  `\label{eq:det_size_dist}` (Eqs. 10–11), and `\label{eq:pop_<s>_det}` (Eq. 12).
-/

namespace Papers.arxiv_2512_05190

open Filter MeasureTheory Real Set Topology
open scoped Asymptotics

public section

private lemma exp_neg_div_mul_exp (a b : ℝ) : Real.exp (-a / b) * Real.exp (a / b) = 1 := by
  rw [← Real.exp_add, show -a / b + a / b = 0 by ring, Real.exp_zero]

private lemma exp_neg_two_div (σ : ℝ) : Real.exp (-2 / σ ^ 2) = (Real.exp (-1 / σ ^ 2)) ^ 2 := by
  rw [show -2 / σ ^ 2 = -1 / σ ^ 2 + -1 / σ ^ 2 by ring, Real.exp_add]; ring

private lemma exp_cancel_mul {σ : ℝ} (hσ : σ ≠ 0) (c k X : ℝ) :
    (c * Real.exp (-k / σ ^ 2) / σ ^ 2) * (σ ^ 2 * X) * Real.exp (k / σ ^ 2) = c * X := by
  rw [show (c * Real.exp (-k / σ ^ 2) / σ ^ 2) * (σ ^ 2 * X) * Real.exp (k / σ ^ 2) =
    c * X * (Real.exp (-k / σ ^ 2) * Real.exp (k / σ ^ 2)) * (σ ^ 2 / σ ^ 2) by ring,
    exp_neg_div_mul_exp, div_self (pow_ne_zero 2 hσ), mul_one, mul_one]

private lemma exp_cancel_neg_mul {σ : ℝ} (hσ : σ ≠ 0) (k X : ℝ) :
    (-Real.exp (-k / σ ^ 2) / σ ^ 2) * (σ ^ 2 * X) * Real.exp (k / σ ^ 2) = -X := by
  simpa using exp_cancel_mul hσ (-1) k X

private lemma hasDerivAt_exp_div_sq (σ s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (u / σ ^ 2)) (Real.exp (s / σ ^ 2) / σ ^ 2) s := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id s).div_const (σ ^ 2)).exp

private lemma hasDerivAt_expIntegralE1_div_sq {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ Real.expIntegralE1 (u / σ ^ 2)) (-Real.exp (-s / σ ^ 2) / s) s := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / σ ^ 2) (1 / σ ^ 2) s := by
    simpa using (hasDerivAt_id s).div_const (σ ^ 2)
  refine ((Real.hasDerivAt_expIntegralE1
    (div_pos hs (sq_pos_of_pos hσ))).comp s hdiv).congr_deriv ?_
  rw [show -(s / σ ^ 2) = -s / σ ^ 2 by ring]; field_simp [hσ.ne', hs.ne']

/-! ### Homogeneous ODE Solutions (Eqs. 8–9) -/

/-- First homogeneous solution `v₁(s) = s * exp(s / σ²)`. -/
noncomputable def homSol1 (σ s : ℝ) : ℝ := s * Real.exp (s / σ ^ 2)

@[simp]
lemma homSol1_apply (σ s : ℝ) : homSol1 σ s = s * Real.exp (s / σ ^ 2) := by unfold homSol1; rfl

/-- Second homogeneous solution `v₂(s) = σ² - s * exp(s / σ²) * E₁(s / σ²)`. -/
noncomputable def homSol2 (σ s : ℝ) : ℝ :=
  σ ^ 2 - s * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)

@[simp]
lemma homSol2_apply (σ s : ℝ) : homSol2 σ s =
    σ ^ 2 - s * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2) := by unfold homSol2; rfl

/-- Equivalence of `homSol2` with `σ² + s * exp(s / σ²) * Ei(-s / σ²)` for `0 < σ, 0 < s`. -/
theorem homSol2_eq_cauchyExpIntegral {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    homSol2 σ s = σ ^ 2 + s * Real.exp (s / σ ^ 2) * Real.cauchyExpIntegral (-s / σ ^ 2) := by
  rw [homSol2_apply, show -s / σ ^ 2 = -(s / σ ^ 2) by ring,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (div_pos hs (sq_pos_of_pos hσ))]; ring

/-- First derivative of `homSol1 σ` with respect to `s`. -/
theorem hasDerivAt_homSol1 (σ s : ℝ) :
    HasDerivAt (homSol1 σ) ((1 + s / σ ^ 2) * Real.exp (s / σ ^ 2)) s := by
  refine ((hasDerivAt_id s).mul (hasDerivAt_exp_div_sq σ s)).congr_deriv ?_; dsimp only [id]; ring

/-- Second derivative of `homSol1 σ` with respect to `s`. -/
theorem hasDerivAt_deriv_homSol1 {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    HasDerivAt (deriv (homSol1 σ)) ((2 / σ ^ 2 + s / σ ^ 4) * Real.exp (s / σ ^ 2)) s := by
  rw [show deriv (homSol1 σ) = fun u : ℝ ↦ (1 + u / σ ^ 2) * Real.exp (u / σ ^ 2) from
    funext fun u ↦ (hasDerivAt_homSol1 σ u).deriv]
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u / σ ^ 2) (1 / σ ^ 2) s := by
    simpa using ((hasDerivAt_id s).div_const (σ ^ 2)).const_add 1
  refine (hlin.mul (hasDerivAt_exp_div_sq σ s)).congr_deriv ?_; field_simp [hσ]; ring

/-- Verification that `homSol1 σ` solves `σ² * s * v''(s) - s * v'(s) - v(s) = 0`. -/
theorem homSol1_ode {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    σ ^ 2 * s * deriv (deriv (homSol1 σ)) s - s * deriv (homSol1 σ) s - homSol1 σ s = 0 := by
  rw [(hasDerivAt_homSol1 σ s).deriv, (hasDerivAt_deriv_homSol1 hσ s).deriv, homSol1_apply]
  field_simp [hσ]; ring

/-- First derivative of `homSol2 σ` with respect to `s` for `0 < σ` and `0 < s`. -/
theorem hasDerivAt_homSol2 {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    HasDerivAt (homSol2 σ)
      (1 - (1 + s / σ ^ 2) * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)) s := by
  refine ((hasDerivAt_const s (σ ^ 2)).sub
    ((hasDerivAt_homSol1 σ s).mul (hasDerivAt_expIntegralE1_div_sq hσ hs))).congr_deriv ?_
  simp only [homSol1_apply]
  rw [show s * Real.exp (s / σ ^ 2) * (-Real.exp (-s / σ ^ 2) / s) =
    -(Real.exp (-s / σ ^ 2) * Real.exp (s / σ ^ 2)) * (s / s) by ring,
    exp_neg_div_mul_exp, div_self hs.ne']; ring

/-- Second derivative of `homSol2 σ` with respect to `s` for `0 < σ` and `0 < s`. -/
theorem hasDerivAt_deriv_homSol2 {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    HasDerivAt (deriv (homSol2 σ)) (1 / s + 1 / σ ^ 2 -
      (2 / σ ^ 2 + s / σ ^ 4) * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)) s := by
  have hev : deriv (homSol2 σ) =ᶠ[𝓝 s] fun u : ℝ ↦
      1 - (1 + u / σ ^ 2) * Real.exp (u / σ ^ 2) * Real.expIntegralE1 (u / σ ^ 2) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu using (hasDerivAt_homSol2 hσ hu).deriv
  have hcoeff : HasDerivAt (fun u : ℝ ↦ (1 + u / σ ^ 2) * Real.exp (u / σ ^ 2))
      ((2 / σ ^ 2 + s / σ ^ 4) * Real.exp (s / σ ^ 2)) s := by
    rw [← show deriv (homSol1 σ) = fun u : ℝ ↦ (1 + u / σ ^ 2) * Real.exp (u / σ ^ 2) from
      funext fun u ↦ (hasDerivAt_homSol1 σ u).deriv]
    exact hasDerivAt_deriv_homSol1 hσ.ne' s
  refine (((hasDerivAt_const s (1 : ℝ)).sub
    (hcoeff.mul (hasDerivAt_expIntegralE1_div_sq hσ hs))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show (1 + s / σ ^ 2) * Real.exp (s / σ ^ 2) * (-Real.exp (-s / σ ^ 2) / s) =
    -(Real.exp (-s / σ ^ 2) * Real.exp (s / σ ^ 2)) * ((1 + s / σ ^ 2) / s) by ring,
    exp_neg_div_mul_exp]; field_simp [hσ.ne', hs.ne']; ring

/-- Verification that `homSol2 σ` solves `σ² * s * v''(s) - s * v'(s) - v(s) = 0` for `0 < s`. -/
theorem homSol2_ode {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    σ ^ 2 * s * deriv (deriv (homSol2 σ)) s - s * deriv (homSol2 σ) s - homSol2 σ s = 0 := by
  rw [(hasDerivAt_homSol2 hσ hs).deriv, (hasDerivAt_deriv_homSol2 hσ hs).deriv, homSol2_apply]
  field_simp [hσ.ne', hs.ne']; ring

/-! ### Steady-State Density, Coefficients, Boundary & Normalization Conditions (Eqs. 10–11) -/

/-- Coefficient `A` in the steady-state cell-size distribution. -/
noncomputable def detCoeffA (σ s_b s_d : ℝ) : ℝ :=
  2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 - Real.exp (-s_d / σ ^ 2) / σ ^ 2 +
    2 * s_b / σ ^ 4 * (-Real.expIntegralE1 (s_b / σ ^ 2) + Real.expIntegralE1 (s_d / σ ^ 2))

@[simp]
lemma detCoeffA_apply (σ s_b s_d : ℝ) : detCoeffA σ s_b s_d =
    2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 - Real.exp (-s_d / σ ^ 2) / σ ^ 2 +
      2 * s_b / σ ^ 4 *
        (-Real.expIntegralE1 (s_b / σ ^ 2) + Real.expIntegralE1 (s_d / σ ^ 2)) := by
  unfold detCoeffA; rfl

/-- Coefficient `B` in the steady-state cell-size distribution. -/
noncomputable def detCoeffB (σ s_b s_d : ℝ) : ℝ :=
  -Real.exp (-s_d / σ ^ 2) / σ ^ 2 + 2 * s_b / σ ^ 4 * Real.expIntegralE1 (s_d / σ ^ 2)

@[simp]
lemma detCoeffB_apply (σ s_b s_d : ℝ) : detCoeffB σ s_b s_d =
    -Real.exp (-s_d / σ ^ 2) / σ ^ 2 + 2 * s_b / σ ^ 4 * Real.expIntegralE1 (s_d / σ ^ 2) := by
  unfold detCoeffB; rfl

/-- Coefficient `C = 2 * s_b / σ⁴`. -/
noncomputable def detCoeffC (σ s_b : ℝ) : ℝ := 2 * s_b / σ ^ 4

@[simp]
lemma detCoeffC_apply (σ s_b : ℝ) : detCoeffC σ s_b = 2 * s_b / σ ^ 4 := by unfold detCoeffC; rfl

/-- Boundary absorption probability mass `n_abs = A * σ²`. -/
noncomputable def detAbsMass (σ s_b s_d : ℝ) : ℝ := detCoeffA σ s_b s_d * σ ^ 2

@[simp]
lemma detAbsMass_apply (σ s_b s_d : ℝ) : detAbsMass σ s_b s_d = detCoeffA σ s_b s_d * σ ^ 2 := by
  unfold detAbsMass; rfl

/-- Continuous part of the steady-state cell-size density `n(s)`. -/
noncomputable def detSizeDensity (σ s_b s_d s : ℝ) : ℝ :=
  if s ≤ s_b then detCoeffA σ s_b s_d * Real.exp (s / σ ^ 2) else
    detCoeffB σ s_b s_d * Real.exp (s / σ ^ 2) +
      detCoeffC σ s_b * (σ ^ 2 / s - Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2))

@[simp]
lemma detSizeDensity_apply (σ s_b s_d s : ℝ) : detSizeDensity σ s_b s_d s =
    if s ≤ s_b then detCoeffA σ s_b s_d * Real.exp (s / σ ^ 2) else
      detCoeffB σ s_b s_d * Real.exp (s / σ ^ 2) +
        detCoeffC σ s_b *
          (σ ^ 2 / s - Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)) := by
  unfold detSizeDensity; rfl

lemma detSizeDensity_of_le {σ s_b s_d s : ℝ} (hs : s ≤ s_b) :
    detSizeDensity σ s_b s_d s = detCoeffA σ s_b s_d * Real.exp (s / σ ^ 2) := by
  simp [detSizeDensity_apply, hs]

lemma detSizeDensity_of_gt {σ s_b s_d s : ℝ} (hs : s_b < s) : detSizeDensity σ s_b s_d s =
    detCoeffB σ s_b s_d * Real.exp (s / σ ^ 2) + detCoeffC σ s_b *
      (σ ^ 2 / s - Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)) := by
  simp [detSizeDensity_apply, not_le.mpr hs]

/-- Net probability current `J(s) = s * n(s) - σ² * d/ds(s * n(s))`. -/
noncomputable def detFlux (σ s_b s_d s : ℝ) : ℝ :=
  let v := fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u; v s - σ ^ 2 * deriv v s

@[simp]
lemma detFlux_apply (σ s_b s_d s : ℝ) : detFlux σ s_b s_d s = s * detSizeDensity σ s_b s_d s -
    σ ^ 2 * deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) s := by unfold detFlux; rfl

private noncomputable def detDensityRight (σ s_b s_d s : ℝ) : ℝ :=
  detCoeffB σ s_b s_d * Real.exp (s / σ ^ 2) +
    detCoeffC σ s_b * (σ ^ 2 / s - Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2))

private noncomputable def detScaledLeft (σ s_b s_d s : ℝ) : ℝ := detCoeffA σ s_b s_d * homSol1 σ s

private noncomputable def detScaledRight (σ s_b s_d s : ℝ) : ℝ :=
  detCoeffB σ s_b s_d * homSol1 σ s + detCoeffC σ s_b * homSol2 σ s

private noncomputable def detFluxRight (σ s_b s_d s : ℝ) : ℝ :=
  -detCoeffB σ s_b s_d * σ ^ 2 * Real.exp (s / σ ^ 2) +
    detCoeffC σ s_b * σ ^ 2 * Real.exp (s / σ ^ 2) * Real.expIntegralE1 (s / σ ^ 2)

private lemma detCoeff_sub_left (σ s_b s_d : ℝ) :
    detCoeffA σ s_b s_d - detCoeffB σ s_b s_d + detCoeffC σ s_b * Real.expIntegralE1 (s_b / σ ^ 2) =
      2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 := by
  simp only [detCoeffA_apply, detCoeffB_apply, detCoeffC_apply]; ring

private lemma detCoeff_sub_right (σ s_b s_d : ℝ) :
    detCoeffB σ s_b s_d - detCoeffC σ s_b * Real.expIntegralE1 (s_d / σ ^ 2) =
      -Real.exp (-s_d / σ ^ 2) / σ ^ 2 := by
  simp only [detCoeffB_apply, detCoeffC_apply]; ring

private lemma detScaledLeft_eq {σ s_b s_d s : ℝ} (hs : s ≤ s_b) :
    s * detSizeDensity σ s_b s_d s = detScaledLeft σ s_b s_d s := by
  rw [detSizeDensity_of_le hs, detScaledLeft, homSol1_apply]; ring

private lemma detScaledRight_eq {σ s_b s_d s : ℝ} (hs0 : s ≠ 0) (hs : s_b < s) :
    s * detSizeDensity σ s_b s_d s = detScaledRight σ s_b s_d s := by
  rw [detSizeDensity_of_gt hs, detScaledRight, homSol1_apply, homSol2_apply]; field_simp [hs0]

private lemma hasDerivAt_detScaledLeft (σ s_b s_d s : ℝ) :
    HasDerivAt (detScaledLeft σ s_b s_d) (detCoeffA σ s_b s_d * deriv (homSol1 σ) s) s := by
  rw [(hasDerivAt_homSol1 σ s).deriv]; exact (hasDerivAt_homSol1 σ s).const_mul _

private lemma hasDerivAt_detScaledRight {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (s_b s_d : ℝ) :
    HasDerivAt (detScaledRight σ s_b s_d)
      (detCoeffB σ s_b s_d * deriv (homSol1 σ) s + detCoeffC σ s_b * deriv (homSol2 σ) s) s := by
  rw [(hasDerivAt_homSol1 σ s).deriv, (hasDerivAt_homSol2 hσ hs).deriv]
  exact ((hasDerivAt_homSol1 σ s).const_mul _).add ((hasDerivAt_homSol2 hσ hs).const_mul _)

private lemma hasDerivAt_scaled_left {σ s_b s_d s : ℝ} (hs : s < s_b) :
    HasDerivAt (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)
      (detCoeffA σ s_b s_d * deriv (homSol1 σ) s) s := by
  have hev : (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) =ᶠ[𝓝 s] detScaledLeft σ s_b s_d := by
    filter_upwards [Iio_mem_nhds hs] with _ (hu : _ < s_b) using detScaledLeft_eq hu.le
  exact (hasDerivAt_detScaledLeft σ s_b s_d s).congr_of_eventuallyEq hev

private lemma hasDerivAt_scaled_right {σ s_b s_d s : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b)
    (hs : s_b < s) : HasDerivAt (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)
      (detCoeffB σ s_b s_d * deriv (homSol1 σ) s + detCoeffC σ s_b * deriv (homSol2 σ) s) s := by
  have hev : (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) =ᶠ[𝓝 s] detScaledRight σ s_b s_d := by
    filter_upwards [Ioi_mem_nhds hs] with u (hu : s_b < u)
      using detScaledRight_eq (hsb.trans hu).ne' hu
  exact (hasDerivAt_detScaledRight hσ (hsb.trans hs) s_b s_d).congr_of_eventuallyEq hev

private lemma continuousAt_detDensityRight {σ s_b s_d s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    ContinuousAt (detDensityRight σ s_b s_d) s := by
  have hce : ContinuousAt (fun u : ℝ ↦ Real.exp (u / σ ^ 2)) s := by fun_prop
  have he1 := (hasDerivAt_expIntegralE1_div_sq hσ hs).differentiableAt.continuousAt
  exact (continuousAt_const.mul hce).add
    (continuousAt_const.mul ((continuousAt_const.div continuousAt_id hs.ne').sub (hce.mul he1)))

private lemma continuousAt_detFluxRight {σ s_b s_d s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    ContinuousAt (detFluxRight σ s_b s_d) s := by
  have hce : ContinuousAt (fun u : ℝ ↦ Real.exp (u / σ ^ 2)) s := by fun_prop
  exact (continuousAt_const.mul hce).add ((continuousAt_const.mul hce).mul
    (hasDerivAt_expIntegralE1_div_sq hσ hs).differentiableAt.continuousAt)

private lemma detFluxRight_sb_sub_left {σ : ℝ} (hσ : σ ≠ 0) (s_b s_d : ℝ) :
    detFluxRight σ s_b s_d s_b - (-detAbsMass σ s_b s_d * Real.exp (s_b / σ ^ 2)) = 2 := by
  have h := congrArg (fun x ↦ x * σ ^ 2 * Real.exp (s_b / σ ^ 2)) (detCoeff_sub_left σ s_b s_d)
  have he : (2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2) * σ ^ 2 * Real.exp (s_b / σ ^ 2) = 2 := by
    simpa [mul_assoc] using exp_cancel_mul hσ 2 s_b 1
  rw [he] at h; rw [← h]; simp only [detFluxRight, detAbsMass_apply]; ring

private lemma detFluxRight_sd {σ : ℝ} (hσ : σ ≠ 0) (s_b s_d : ℝ) :
    detFluxRight σ s_b s_d s_d = 1 := by
  have h := congrArg (fun x ↦ -x * σ ^ 2 * Real.exp (s_d / σ ^ 2)) (detCoeff_sub_right σ s_b s_d)
  have he : -(-Real.exp (-s_d / σ ^ 2) / σ ^ 2) * σ ^ 2 * Real.exp (s_d / σ ^ 2) = 1 := by
    have h0 := exp_cancel_neg_mul hσ s_d 1; linarith
  rw [he] at h; rw [← h]; simp only [detFluxRight]; ring

private lemma detSizeDensity_eqOn_Ioc_right {σ s_b s_d : ℝ} (hsbd : s_b ≤ s_d) :
    Set.EqOn (detSizeDensity σ s_b s_d) (detDensityRight σ s_b s_d) (uIoc s_b s_d) := by
  intro s hs; rw [uIoc_of_le hsbd] at hs; rw [detSizeDensity_of_gt hs.1]; rfl

/-- Exact continuity of the two piecewise expressions of `detSizeDensity` across `s = s_b`. -/
theorem detSizeDensity_left_eq_right {σ s_b s_d : ℝ} (hσ : σ ≠ 0) (hsb : s_b ≠ 0) :
    detCoeffA σ s_b s_d * Real.exp (s_b / σ ^ 2) =
      detCoeffB σ s_b s_d * Real.exp (s_b / σ ^ 2) + detCoeffC σ s_b *
        (σ ^ 2 / s_b - Real.exp (s_b / σ ^ 2) * Real.expIntegralE1 (s_b / σ ^ 2)) := by
  have h := congrArg (fun x ↦ x * Real.exp (s_b / σ ^ 2)) (detCoeff_sub_left σ s_b s_d)
  have he : 2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 * Real.exp (s_b / σ ^ 2) =
      detCoeffC σ s_b * (σ ^ 2 / s_b) := by
    simp only [detCoeffC_apply]
    rw [show 2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 * Real.exp (s_b / σ ^ 2) =
      2 / σ ^ 2 * (Real.exp (-s_b / σ ^ 2) * Real.exp (s_b / σ ^ 2)) by ring,
      exp_neg_div_mul_exp]; field_simp [hσ, hsb]
  linarith

/-- Left-hand limit of `s * detSizeDensity σ s_b s_d s` at `s_b` equals its value at `s_b`. -/
theorem tendsto_scaledDensity_nhdsLT_sb (σ s_b s_d : ℝ) :
    Tendsto (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) (𝓝[<] s_b)
      (𝓝 (s_b * detSizeDensity σ s_b s_d s_b)) := by
  have hev : (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) =ᶠ[𝓝[<] s_b] detScaledLeft σ s_b s_d :=
    eventually_nhdsWithin_of_forall fun _ (hs : _ < s_b) ↦ detScaledLeft_eq hs.le
  rw [detScaledLeft_eq le_rfl]
  exact ((hasDerivAt_detScaledLeft σ s_b s_d s_b).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' hev.symm

/-- Right-hand limit of `s * detSizeDensity σ s_b s_d s` at `s_b` equals its value at `s_b`. -/
theorem tendsto_scaledDensity_nhdsGT_sb {σ s_b : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) (s_d : ℝ) :
    Tendsto (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) (𝓝[>] s_b)
      (𝓝 (s_b * detSizeDensity σ s_b s_d s_b)) := by
  have hev : (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) =ᶠ[𝓝[>] s_b]
      detScaledRight σ s_b s_d :=
    eventually_nhdsWithin_of_forall fun s (hs : s_b < s) ↦ detScaledRight_eq (hsb.trans hs).ne' hs
  have hval : detScaledRight σ s_b s_d s_b = s_b * detSizeDensity σ s_b s_d s_b := by
    rw [detSizeDensity_of_le le_rfl, detScaledRight, homSol1_apply, homSol2_apply,
      detSizeDensity_left_eq_right (s_d := s_d) hσ.ne' hsb.ne']; field_simp [hsb.ne']
  rw [← hval]
  exact ((hasDerivAt_detScaledRight hσ hsb s_b s_d).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' hev.symm

/-- Steady-state Fokker–Planck ODE on `(0, s_b)`. -/
theorem detSizeDensity_ode_left {σ s_b s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (hsb : s < s_b) (s_d : ℝ) :
    -deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) s +
      σ ^ 2 * deriv (deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)) s -
      detSizeDensity σ s_b s_d s = 0 := by
  have hev : deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) =ᶠ[𝓝 s]
      fun u : ℝ ↦ detCoeffA σ s_b s_d * deriv (homSol1 σ) u := by
    filter_upwards [Iio_mem_nhds hsb] with u hu using (hasDerivAt_scaled_left hu).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)) s =
      detCoeffA σ s_b s_d * deriv (deriv (homSol1 σ)) s := by
    rw [hev.deriv_eq]; exact deriv_const_mul _ (hasDerivAt_deriv_homSol1 hσ.ne' s).differentiableAt
  rw [(hasDerivAt_scaled_left hsb).deriv, hd2, detSizeDensity_of_le hsb.le,
    ← mul_left_cancel_iff_of_pos hs, mul_zero]
  have hode := homSol1_ode hσ.ne' s; rw [homSol1_apply] at hode
  linear_combination detCoeffA σ s_b s_d * hode

/-- Steady-state Fokker–Planck ODE on `(s_b, s_d)`. -/
theorem detSizeDensity_ode_right {σ s_b s_d s : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) (hs : s_b < s) :
    -deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) s +
      σ ^ 2 * deriv (deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)) s -
      detSizeDensity σ s_b s_d s = 0 := by
  have hs0 : 0 < s := hsb.trans hs
  have hev : deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u) =ᶠ[𝓝 s]
      fun u : ℝ ↦ detCoeffB σ s_b s_d * deriv (homSol1 σ) u +
        detCoeffC σ s_b * deriv (homSol2 σ) u := by
    filter_upwards [Ioi_mem_nhds hs] with u hu using (hasDerivAt_scaled_right hσ hsb hu).deriv
  have hd2 : deriv (deriv (fun u : ℝ ↦ u * detSizeDensity σ s_b s_d u)) s =
      detCoeffB σ s_b s_d * deriv (deriv (homSol1 σ)) s +
        detCoeffC σ s_b * deriv (deriv (homSol2 σ)) s := by
    rw [hev.deriv_eq, (hasDerivAt_deriv_homSol1 hσ.ne' s).deriv,
      (hasDerivAt_deriv_homSol2 hσ hs0).deriv]
    exact (((hasDerivAt_deriv_homSol1 hσ.ne' s).const_mul _).add
      ((hasDerivAt_deriv_homSol2 hσ hs0).const_mul _)).deriv
  rw [(hasDerivAt_scaled_right hσ hsb hs).deriv, hd2, ← mul_left_cancel_iff_of_pos hs0, mul_zero,
    mul_sub, detScaledRight_eq hs0.ne' hs]
  have h1 := homSol1_ode hσ.ne' s; have h2 := homSol2_ode hσ hs0
  unfold detScaledRight; linear_combination detCoeffB σ s_b s_d * h1 + detCoeffC σ s_b * h2

/-- Absorbing boundary condition `v(s_d⁻) = 0` at `s_d = 2 * s_b`. -/
theorem detSizeDensity_absorbing_at_two_mul {σ s_b : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) :
    Tendsto (fun s : ℝ ↦ s * detSizeDensity σ s_b (2 * s_b) s) (𝓝[<] (2 * s_b)) (𝓝 0) := by
  have hev : (fun s : ℝ ↦ s * detSizeDensity σ s_b (2 * s_b) s) =ᶠ[𝓝[<] (2 * s_b)]
      detScaledRight σ s_b (2 * s_b) := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : s_b < 2 * s_b)] with s hs
      using detScaledRight_eq (hsb.trans hs.1).ne' hs.1
  have hzero : detScaledRight σ s_b (2 * s_b) (2 * s_b) = 0 := by
    have h1 : (detCoeffB σ s_b (2 * s_b) - detCoeffC σ s_b *
          Real.expIntegralE1 (2 * s_b / σ ^ 2)) * (2 * s_b * Real.exp (2 * s_b / σ ^ 2)) +
        detCoeffC σ s_b * σ ^ 2 = 0 := by
      rw [detCoeff_sub_right]; simp only [detCoeffC_apply]
      rw [show -Real.exp (-(2 * s_b) / σ ^ 2) / σ ^ 2 * (2 * s_b * Real.exp (2 * s_b / σ ^ 2)) +
        2 * s_b / σ ^ 4 * σ ^ 2 = (2 * s_b / σ ^ 2) *
          (1 - Real.exp (-(2 * s_b) / σ ^ 2) * Real.exp (2 * s_b / σ ^ 2)) by
        field_simp [hσ.ne']; ring, exp_neg_div_mul_exp, sub_self, mul_zero]
    rw [← h1]; simp only [detScaledRight, homSol1_apply, homSol2_apply]; ring
  rw [← hzero]
  exact ((hasDerivAt_detScaledRight hσ (by linarith) s_b (2 * s_b)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' hev.symm

private lemma detFlux_left_eq {σ s_b s_d s : ℝ} (hσ : σ ≠ 0) (hsb : s < s_b) :
    detFlux σ s_b s_d s = -detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2) := by
  rw [detFlux_apply, (hasDerivAt_scaled_left hsb).deriv, (hasDerivAt_homSol1 σ s).deriv,
    detSizeDensity_of_le hsb.le, detAbsMass_apply]; field_simp [hσ]; ring

private lemma detFlux_right_eq {σ s_b s_d s : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) (hs : s_b < s) :
    detFlux σ s_b s_d s = detFluxRight σ s_b s_d s := by
  have hs0 : 0 < s := hsb.trans hs
  rw [detFlux_apply, (hasDerivAt_scaled_right hσ hsb hs).deriv, (hasDerivAt_homSol1 σ s).deriv,
    (hasDerivAt_homSol2 hσ hs0).deriv, detSizeDensity_of_gt hs, detFluxRight]
  field_simp [hσ.ne', hs0.ne']; ring

/-- Boundary condition `v(0⁺) = 0` for `v(s) = s * n(s)` at the absorbing origin. -/
theorem tendsto_scaledDensity_nhdsGT_zero {s_b : ℝ} (hsb : 0 < s_b) (σ s_d : ℝ) :
    Tendsto (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun s : ℝ ↦ s * detSizeDensity σ s_b s_d s) =ᶠ[𝓝[>] 0] detScaledLeft σ s_b s_d :=
    by filter_upwards [Ioo_mem_nhdsGT hsb] with _ hs using detScaledLeft_eq hs.2.le
  have h0 : detScaledLeft σ s_b s_d 0 = 0 := by simp [detScaledLeft, homSol1_apply]
  have ht : Tendsto (detScaledLeft σ s_b s_d) (𝓝[>] 0) (𝓝 0) := by
    simpa [h0] using (hasDerivAt_detScaledLeft σ s_b s_d 0).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  exact ht.congr' hev.symm

/-- Absorbed probability flux `-J(0⁺) = n_abs = A * σ²` at the origin. -/
theorem tendsto_neg_detFlux_nhdsGT_zero {σ s_b : ℝ} (hσ : σ ≠ 0) (hsb : 0 < s_b) (s_d : ℝ) :
    Tendsto (fun s : ℝ ↦ -detFlux σ s_b s_d s) (𝓝[>] 0) (𝓝 (detAbsMass σ s_b s_d)) := by
  have hev : (fun s : ℝ ↦ -detFlux σ s_b s_d s) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT hsb] with s hs
    rw [detFlux_left_eq hσ hs.2]; ring
  have hcont : Continuous (fun s : ℝ ↦ detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2)) := by fun_prop
  have h0 : detAbsMass σ s_b s_d * Real.exp ((0 : ℝ) / σ ^ 2) = detAbsMass σ s_b s_d := by simp
  rw [← h0]
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Left-hand limit of the probability current `J(s_b⁻)` at `s_b`. -/
theorem tendsto_detFlux_nhdsLT_sb {σ : ℝ} (hσ : σ ≠ 0) (s_b s_d : ℝ) :
    Tendsto (detFlux σ s_b s_d) (𝓝[<] s_b)
      (𝓝 (-detAbsMass σ s_b s_d * Real.exp (s_b / σ ^ 2))) := by
  have hcont : Continuous (fun s : ℝ ↦ -detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2)) := by fun_prop
  have hev : detFlux σ s_b s_d =ᶠ[𝓝[<] s_b]
      fun s : ℝ ↦ -detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2) :=
    eventually_nhdsWithin_of_forall fun _ (hs : _ < s_b) ↦ detFlux_left_eq hσ hs
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Right-hand limit of the probability current `J(s_b⁺)` at `s_b`, showing the jump `+2`. -/
theorem tendsto_detFlux_nhdsGT_sb {σ s_b : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) (s_d : ℝ) :
    Tendsto (detFlux σ s_b s_d) (𝓝[>] s_b)
      (𝓝 (-detAbsMass σ s_b s_d * Real.exp (s_b / σ ^ 2) + 2)) := by
  have hev : detFlux σ s_b s_d =ᶠ[𝓝[>] s_b] detFluxRight σ s_b s_d :=
    eventually_nhdsWithin_of_forall fun _ (hs : s_b < _) ↦ detFlux_right_eq hσ hsb hs
  have hval : detFluxRight σ s_b s_d s_b = -detAbsMass σ s_b s_d * Real.exp (s_b / σ ^ 2) + 2 := by
    linarith [detFluxRight_sb_sub_left hσ.ne' s_b s_d]
  rw [← hval]
  exact ((continuousAt_detFluxRight hσ hsb).tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Left-hand limit of the probability current `J(s_d⁻)` at division equals `1`, matching
`2 * J(s_d⁻) = J(s_b⁺) - J(s_b⁻)`. -/
theorem tendsto_detFlux_nhdsLT_sd {σ s_b s_d : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) (hsd : s_b < s_d) :
    Tendsto (detFlux σ s_b s_d) (𝓝[<] s_d) (𝓝 1) := by
  have hev : detFlux σ s_b s_d =ᶠ[𝓝[<] s_d] detFluxRight σ s_b s_d := by
    filter_upwards [Ioo_mem_nhdsLT hsd] with _ hs using detFlux_right_eq hσ hsb hs.1
  rw [← detFluxRight_sd hσ.ne' s_b s_d]
  exact ((continuousAt_detFluxRight hσ (hsb.trans hsd)).tendsto.mono_left
    nhdsWithin_le_nhds).congr' hev.symm

/-- Total probability normalization `n_abs + ∫_0^{s_b} n(s) ds + ∫_{s_b}^{2 s_b} n(s) ds = 1`
via FTC on `n(s) = -J'(s)`. -/
theorem detSizeDensity_total_mass {σ s_b : ℝ} (hσ : 0 < σ) (hsb : 0 < s_b) :
    detAbsMass σ s_b (2 * s_b) + (∫ s in (0 : ℝ)..s_b, detSizeDensity σ s_b (2 * s_b) s) +
      (∫ s in s_b..(2 * s_b), detSizeDensity σ s_b (2 * s_b) s) = 1 := by
  let s_d : ℝ := 2 * s_b; let JL : ℝ → ℝ := fun s ↦ -detAbsMass σ s_b s_d * Real.exp (s / σ ^ 2)
  have hJL_deriv : ∀ s ∈ uIcc (0 : ℝ) s_b, HasDerivAt JL (-detSizeDensity σ s_b s_d s) s := by
    intro s hs; rw [uIcc_of_le hsb.le] at hs; rw [detSizeDensity_of_le hs.2]
    refine ((hasDerivAt_exp_div_sq σ s).const_mul (-detAbsMass σ s_b s_d)).congr_deriv ?_
    simp only [detAbsMass_apply]; field_simp [hσ.ne']
  have hint_L : ∫ s in (0 : ℝ)..s_b, detSizeDensity σ s_b s_d s = JL 0 - JL s_b := by
    have hcont : Continuous (fun s : ℝ ↦ -(detCoeffA σ s_b s_d * Real.exp (s / σ ^ 2))) := by
      fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hJL_deriv
      ((hcont.intervalIntegrable 0 s_b).congr fun s hs ↦ by
        rw [uIoc_of_le hsb.le] at hs; rw [detSizeDensity_of_le hs.2])
    rw [intervalIntegral.integral_neg] at h; linarith
  have hJR_deriv : ∀ s ∈ uIcc s_b s_d,
      HasDerivAt (detFluxRight σ s_b s_d) (-detDensityRight σ s_b s_d s) s := by
    intro s hs; rw [uIcc_of_le (by linarith : s_b ≤ s_d)] at hs
    have hs0 : 0 < s := hsb.trans_le hs.1
    refine (((hasDerivAt_exp_div_sq σ s).const_mul (-detCoeffB σ s_b s_d * σ ^ 2)).add
      (((hasDerivAt_exp_div_sq σ s).const_mul (detCoeffC σ s_b * σ ^ 2)).mul
        (hasDerivAt_expIntegralE1_div_sq hσ hs0))).congr_deriv ?_
    rw [show (detCoeffC σ s_b * σ ^ 2 * Real.exp (s / σ ^ 2)) * (-Real.exp (-s / σ ^ 2) / s) =
      -(Real.exp (-s / σ ^ 2) * Real.exp (s / σ ^ 2)) * (detCoeffC σ s_b * σ ^ 2 / s) by ring,
      exp_neg_div_mul_exp]; simp only [detDensityRight]; field_simp [hσ.ne', hs0.ne']; ring
  have hint_R : ∫ s in s_b..s_d, detSizeDensity σ s_b s_d s =
      detFluxRight σ s_b s_d s_b - detFluxRight σ s_b s_d s_d := by
    rw [intervalIntegral.integral_congr_ae
      (ae_of_all _ fun s hs ↦ detSizeDensity_eqOn_Ioc_right (by linarith) hs)]
    have hJR_int :
        IntervalIntegrable (fun s : ℝ ↦ -detDensityRight σ s_b s_d s) volume s_b s_d := by
      refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith : s_b ≤ s_d)] at hs
      exact (continuousAt_detDensityRight hσ (hsb.trans_le hs.1)).neg.continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hJR_deriv hJR_int
    rw [intervalIntegral.integral_neg] at h; linarith
  change detAbsMass σ s_b s_d + (∫ s in (0 : ℝ)..s_b, detSizeDensity σ s_b s_d s) +
    (∫ s in s_b..s_d, detSizeDensity σ s_b s_d s) = 1
  rw [hint_L, hint_R, detFluxRight_sd hσ.ne' s_b s_d]
  linarith [detFluxRight_sb_sub_left hσ.ne' s_b s_d, show JL 0 = -detAbsMass σ s_b s_d by simp [JL]]

/-! ### Exponential Moving Average & Deterministic `σ → 0⁺` Limit -/

/-- One-sided exponential moving average representation of `detSizeDensity` for `0 < s < 2 s_b`. -/
theorem detSizeDensity_eq_exp_moving_average {σ s_b s : ℝ}
    (hσ : 0 < σ) (hsb : 0 < s_b) (hs0 : 0 < s) (hsd : s < 2 * s_b) :
    detSizeDensity σ s_b (2 * s_b) s = (1 / σ ^ 2) *
      ∫ s' in (max s s_b)..(2 * s_b), (2 * s_b / s' ^ 2) * Real.exp ((s - s') / σ ^ 2) := by
  let a : ℝ := max s s_b; have ha_pos : 0 < a := lt_of_lt_of_le hs0 (le_max_left s s_b)
  have ha_le : a ≤ 2 * s_b := max_le hsd.le (by linarith)
  let F : ℝ → ℝ := fun u ↦ -Real.exp (-u / σ ^ 2) / u + (1 / σ ^ 2) * Real.expIntegralE1 (u / σ ^ 2)
  have hF_deriv : ∀ u ∈ uIcc a (2 * s_b), HasDerivAt F (Real.exp (-u / σ ^ 2) / u ^ 2) u := by
    intro u hu; rw [uIcc_of_le ha_le] at hu; have hu0 : 0 < u := ha_pos.trans_le hu.1
    have hneg : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t / σ ^ 2))
        (Real.exp (-u / σ ^ 2) / σ ^ 2) u := by
      have hdiv1 : HasDerivAt (fun t : ℝ ↦ -t / σ ^ 2) (-1 / σ ^ 2) u := by
        simpa using ((hasDerivAt_id u).neg.div_const (σ ^ 2))
      convert hdiv1.exp.neg using 1; ring
    refine ((hneg.div (hasDerivAt_id u) hu0.ne').add
      ((hasDerivAt_expIntegralE1_div_sq hσ hu0).const_mul (1 / σ ^ 2))).congr_deriv ?_
    dsimp only [id]; field_simp [hσ.ne', hu0.ne']; ring
  have hF_int :
      IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u / σ ^ 2) / u ^ 2) volume a (2 * s_b) := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_; rw [uIcc_of_le ha_le] at hu
    fun_prop (disch := first | exact pow_ne_zero 2 hσ.ne' |
      exact pow_ne_zero 2 (ha_pos.trans_le hu.1).ne')
  have hint_scale :
      (1 / σ ^ 2) * ∫ u in a..(2 * s_b), (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2) =
        (2 * s_b / σ ^ 2) * Real.exp (s / σ ^ 2) * (F (2 * s_b) - F a) := by
    simp_rw [show ∀ u : ℝ, (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2) =
      (2 * s_b * Real.exp (s / σ ^ 2)) * (Real.exp (-u / σ ^ 2) / u ^ 2) from fun u ↦ by
        rw [show (s - u) / σ ^ 2 = s / σ ^ 2 + -u / σ ^ 2 by ring, Real.exp_add]; ring]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int]; ring
  rw [hint_scale]
  by_cases hle : s ≤ s_b
  · rw [detSizeDensity_of_le hle, show a = s_b from max_eq_right hle]
    simp only [F, detCoeffA_apply]; field_simp [hσ.ne', hsb.ne']; ring
  · have hlt : s_b < s := not_le.mp hle
    rw [detSizeDensity_of_gt hlt, show a = s from max_eq_left hlt.le]
    simp only [F, detCoeffB_apply, detCoeffC_apply]
    have hinv : σ ^ 2 / s = σ ^ 2 / s * (Real.exp (-s / σ ^ 2) * Real.exp (s / σ ^ 2)) := by
      rw [exp_neg_div_mul_exp, mul_one]
    rw [hinv]; field_simp [hσ.ne', hsb.ne', hs0.ne']; ring

private lemma tendsto_inv_sq_nhdsGT_zero : Tendsto (fun σ : ℝ ↦ 1 / σ ^ 2) (𝓝[>] 0) atTop := by
  have h0 : ContinuousAt (fun σ : ℝ ↦ σ ^ 2) 0 := (continuous_pow 2).continuousAt
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ h ↦ sq_pos_of_pos h⟩
  simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsq

private lemma tendsto_exp_neg_div_sq_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-c / σ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <| ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)).comp
    tendsto_inv_sq_nhdsGT_zero).congr fun σ ↦ by dsimp; ring

private lemma tendsto_inv_sq_mul_exp_neg_div_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ (1 / σ ^ 2) * Real.exp (-c / σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2 / c) ^ 2)).div_atTop tendsto_inv_sq_nhdsGT_zero)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ mul_nonneg (by positivity) (Real.exp_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  let y : ℝ := 1 / σ ^ 2; have hy : 0 < y := one_div_pos.mpr (sq_pos_of_pos hσ)
  have h2 : (c * y / 2) ^ 2 ≤ Real.exp (c * y) := by
    calc (c * y / 2) ^ 2 ≤ (Real.exp (c * y / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * y / 2)]) 2
      _ = Real.exp (2 * (c * y / 2)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (c * y) := by ring_nf
  have hinv : Real.exp (-c * y) ≤ 1 / (c * y / 2) ^ 2 := by
    rw [show -c * y = -(c * y) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  calc (1 / σ ^ 2) * Real.exp (-c / σ ^ 2) = y * Real.exp (-c * y) := by
        dsimp [y]; rw [show -c * (1 / σ ^ 2) = -c / σ ^ 2 by ring]
    _ ≤ y * (1 / (c * y / 2) ^ 2) := mul_le_mul_of_nonneg_left hinv hy.le
    _ = (2 / c) ^ 2 / y := by field_simp [hy.ne', hc.ne']

/-- In the deterministic limit `σ → 0⁺`, `detSizeDensity σ s_b (2 * s_b) s` vanishes for
`0 < s < s_b`. -/
theorem tendsto_detSizeDensity_nhdsGT_zero_of_mem_Ioo_left {s_b s : ℝ}
    (hs0 : 0 < s) (hsb : s < s_b) :
    Tendsto (fun σ : ℝ ↦ detSizeDensity σ s_b (2 * s_b) s) (𝓝[>] 0) (𝓝 0) := by
  have hsb0 : 0 < s_b := hs0.trans hsb
  have hhigh : Tendsto (fun σ : ℝ ↦ 2 * ((1 / σ ^ 2) * Real.exp (-(s_b - s) / σ ^ 2)) +
      (1 / σ ^ 2) * Real.exp (-(2 * s_b - s) / σ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_inv_sq_mul_exp_neg_div_sq (sub_pos.mpr hsb)).const_mul 2).add
      (tendsto_inv_sq_mul_exp_neg_div_sq (by linarith : 0 < 2 * s_b - s))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [detSizeDensity_eq_exp_moving_average hσ hsb0 hs0 (by linarith)]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (max_le (by linarith)
      (by linarith)) fun u _ ↦ mul_nonneg (div_nonneg (by linarith) (sq_nonneg u))
      (Real.exp_nonneg _))
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [detSizeDensity_of_le hsb.le]
    have he1_pos := Real.expIntegralE1_pos (div_pos hsb0 (sq_pos_of_pos hσ))
    have he2_le := Real.expIntegralE1_le_exp_neg_div
      (div_pos (by linarith : 0 < 2 * s_b) (sq_pos_of_pos hσ))
    have hcomb : detCoeffA σ s_b (2 * s_b) ≤ 2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 +
        2 * s_b / σ ^ 4 * (Real.exp (-(2 * s_b / σ ^ 2)) / (2 * s_b / σ ^ 2)) := by
      simp only [detCoeffA_apply]
      have h1 : 0 ≤ Real.exp (-(2 * s_b) / σ ^ 2) / σ ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left (by linarith :
        -Real.expIntegralE1 (s_b / σ ^ 2) + Real.expIntegralE1 (2 * s_b / σ ^ 2) ≤
          Real.exp (-(2 * s_b / σ ^ 2)) / (2 * s_b / σ ^ 2))
        (by positivity : 0 ≤ 2 * s_b / σ ^ 4)]
    have hexp_a : Real.exp (-s_b / σ ^ 2) * Real.exp (s / σ ^ 2) =
        Real.exp (-(s_b - s) / σ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hexp_b : Real.exp (-(2 * s_b / σ ^ 2)) * Real.exp (s / σ ^ 2) =
        Real.exp (-(2 * s_b - s) / σ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    refine (mul_le_mul_of_nonneg_right hcomb (Real.exp_nonneg _)).trans_eq ?_
    rw [show (2 * Real.exp (-s_b / σ ^ 2) / σ ^ 2 +
        2 * s_b / σ ^ 4 * (Real.exp (-(2 * s_b / σ ^ 2)) / (2 * s_b / σ ^ 2))) *
        Real.exp (s / σ ^ 2) =
      2 * ((1 / σ ^ 2) * (Real.exp (-s_b / σ ^ 2) * Real.exp (s / σ ^ 2))) +
        ((2 * s_b / σ ^ 4) / (2 * s_b / σ ^ 2)) *
          (Real.exp (-(2 * s_b / σ ^ 2)) * Real.exp (s / σ ^ 2)) by ring, hexp_a, hexp_b]
    congr 2; field_simp [hσ.ne', hsb0.ne']

private lemma inv_sq_integral_exp_sub (σ s b : ℝ) :
    (1 / σ ^ 2) * ∫ u in s..b, Real.exp ((s - u) / σ ^ 2) = 1 - Real.exp (-(b - s) / σ ^ 2) := by
  have hderiv : ∀ u ∈ uIcc s b, HasDerivAt (fun t : ℝ ↦ -Real.exp ((s - t) / σ ^ 2))
      ((1 / σ ^ 2) * Real.exp ((s - u) / σ ^ 2)) u := fun u _ ↦ by
    have hdiv : HasDerivAt (fun t : ℝ ↦ (s - t) / σ ^ 2) (-1 / σ ^ 2) u := by
      simpa using ((hasDerivAt_const u s).sub (hasDerivAt_id u)).div_const (σ ^ 2)
    refine hdiv.exp.neg.congr_deriv ?_; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) s b)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, show (s - s) / σ ^ 2 = 0 by ring, Real.exp_zero,
    show (s - b) / σ ^ 2 = -(b - s) / σ ^ 2 by ring]; ring

private lemma inv_sq_integral_sub_mul_exp_sub_le {σ s b : ℝ} (hσ : 0 < σ) (hsb : s ≤ b) :
    (1 / σ ^ 2) * ∫ u in s..b, (u - s) * Real.exp ((s - u) / σ ^ 2) ≤ σ ^ 2 := by
  have hderiv : ∀ u ∈ uIcc s b,
      HasDerivAt (fun t : ℝ ↦ -(t - s + σ ^ 2) * Real.exp ((s - t) / σ ^ 2))
        ((1 / σ ^ 2) * ((u - s) * Real.exp ((s - u) / σ ^ 2))) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(t - s + σ ^ 2)) (-1) u :=
      (((hasDerivAt_id u).sub_const s).add_const (σ ^ 2)).neg
    have hdiv : HasDerivAt (fun t : ℝ ↦ (s - t) / σ ^ 2) (-1 / σ ^ 2) u := by
      simpa using ((hasDerivAt_const u s).sub (hasDerivAt_id u)).div_const (σ ^ 2)
    refine (hlin.mul hdiv.exp).congr_deriv ?_; field_simp [hσ.ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) s b)
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, show -(s - s + σ ^ 2) * Real.exp ((s - s) / σ ^ 2) = -σ ^ 2 by
    rw [show (s - s) / σ ^ 2 = 0 by ring, Real.exp_zero]; ring]
  linarith [mul_nonneg (by linarith [sq_nonneg σ] : 0 ≤ b - s + σ ^ 2)
    (Real.exp_nonneg ((s - b) / σ ^ 2))]

private lemma continuousOn_inv_sq_mul_exp {σ s_b s : ℝ} (hσ : 0 < σ) (hs0 : 0 < s)
    (hsd : s < 2 * s_b) :
    ContinuousOn (fun u : ℝ ↦ (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2))
      (uIcc s (2 * s_b)) := by
  intro u hu; rw [uIcc_of_le hsd.le] at hu
  fun_prop (disch := first | exact pow_ne_zero 2 hσ.ne' |
    exact pow_ne_zero 2 (hs0.trans_le hu.1).ne')

/-- In the deterministic limit `σ → 0⁺`, `detSizeDensity σ s_b (2 * s_b) s` converges to the
classical inverse-square law `2 * s_b / s²` for `s_b < s < 2 * s_b`. -/
theorem tendsto_detSizeDensity_nhdsGT_zero_of_mem_Ioo_right {s_b s : ℝ}
    (hsb0 : 0 < s_b) (hsb : s_b < s) (hsd : s < 2 * s_b) :
    Tendsto (fun σ : ℝ ↦ detSizeDensity σ s_b (2 * s_b) s) (𝓝[>] 0) (𝓝 (2 * s_b / s ^ 2)) := by
  have hs0 : 0 < s := hsb0.trans hsb; let M : ℝ := 8 * s_b ^ 2 / s ^ 4
  have hexp_lim : Tendsto (fun σ : ℝ ↦ (2 * s_b / s ^ 2) * (1 - Real.exp (-(2 * s_b - s) / σ ^ 2)))
      (𝓝[>] 0) (𝓝 (2 * s_b / s ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_exp_neg_div_sq_nhdsGT_zero (sub_pos.mpr hsd))).const_mul (2 * s_b / s ^ 2)
  have hlow : Tendsto
      (fun σ : ℝ ↦ (2 * s_b / s ^ 2) * (1 - Real.exp (-(2 * s_b - s) / σ ^ 2)) - M * σ ^ 2)
      (𝓝[>] 0) (𝓝 (2 * s_b / s ^ 2)) := by
    have h0 : ContinuousAt (fun σ : ℝ ↦ σ ^ 2) 0 := (continuous_pow 2).continuousAt
    have h0' : Tendsto (fun σ : ℝ ↦ M * σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h0.tendsto.mono_left nhdsWithin_le_nhds).const_mul M
    simpa using hexp_lim.sub h0'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hexp_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [detSizeDensity_eq_exp_moving_average hσ hsb0 hs0 hsd, max_eq_left hsb.le]
    have hmono :
        ∫ u in s..(2 * s_b), ((2 * s_b / s ^ 2 - M * (u - s)) * Real.exp ((s - u) / σ ^ 2)) ≤
          ∫ u in s..(2 * s_b), (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2) := by
      refine intervalIntegral.integral_mono_on hsd.le
        (Continuous.intervalIntegrable (by fun_prop) s (2 * s_b))
        (continuousOn_inv_sq_mul_exp hσ hs0 hsd).intervalIntegrable
        fun u hu ↦ mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      have hu0 : 0 < u := hs0.trans_le hu.1
      have hdiff_sq : 2 * s_b / s ^ 2 - 2 * s_b / u ^ 2 =
          (u - s) * (2 * s_b * (u + s) / (s ^ 2 * u ^ 2)) := by field_simp [hs0.ne', hu0.ne']; ring
      have hquot : 2 * s_b * (u + s) / (s ^ 2 * u ^ 2) ≤ M := by
        have hden : s ^ 4 ≤ s ^ 2 * u ^ 2 := by
          have := pow_le_pow_left₀ hs0.le hu.1 2; nlinarith [sq_nonneg s]
        exact (div_le_div_of_nonneg_right (by nlinarith [hu.2]) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      nlinarith [sub_nonneg.mpr hu.1]
    have hsplit : (1 / σ ^ 2) *
          ∫ u in s..(2 * s_b), ((2 * s_b / s ^ 2 - M * (u - s)) * Real.exp ((s - u) / σ ^ 2)) =
        (2 * s_b / s ^ 2) * ((1 / σ ^ 2) * ∫ u in s..(2 * s_b), Real.exp ((s - u) / σ ^ 2)) -
          M * ((1 / σ ^ 2) * ∫ u in s..(2 * s_b), (u - s) * Real.exp ((s - u) / σ ^ 2)) := by
      simp_rw [show ∀ u : ℝ, (2 * s_b / s ^ 2 - M * (u - s)) * Real.exp ((s - u) / σ ^ 2) =
        (2 * s_b / s ^ 2) * Real.exp ((s - u) / σ ^ 2) - M * ((u - s) * Real.exp ((s - u) / σ ^ 2))
        from fun u ↦ by ring]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) s (2 * s_b))
        (Continuous.intervalIntegrable (by fun_prop) s (2 * s_b)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hm := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2)
    rw [hsplit, inv_sq_integral_exp_sub] at hm
    nlinarith [inv_sq_integral_sub_mul_exp_sub_le hσ hsd.le, show 0 ≤ M by positivity]
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [detSizeDensity_eq_exp_moving_average hσ hsb0 hs0 hsd, max_eq_left hsb.le]
    have hmono : ∫ u in s..(2 * s_b), (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2) ≤
        ∫ u in s..(2 * s_b), (2 * s_b / s ^ 2) * Real.exp ((s - u) / σ ^ 2) :=
      intervalIntegral.integral_mono_on hsd.le
        (continuousOn_inv_sq_mul_exp hσ hs0 hsd).intervalIntegrable
        (Continuous.intervalIntegrable (by fun_prop) s (2 * s_b)) fun u hu ↦
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
            (by positivity) (pow_le_pow_left₀ hs0.le hu.1 2)) (Real.exp_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / σ ^ 2)
    rw [intervalIntegral.integral_const_mul] at hm
    calc (1 / σ ^ 2) * ∫ u in s..(2 * s_b), (2 * s_b / u ^ 2) * Real.exp ((s - u) / σ ^ 2)
        ≤ (2 * s_b / s ^ 2) * ((1 / σ ^ 2) * ∫ u in s..(2 * s_b), Real.exp ((s - u) / σ ^ 2)) := by
          linarith
      _ = (2 * s_b / s ^ 2) * (1 - Real.exp (-(2 * s_b - s) / σ ^ 2)) := by
          rw [inv_sq_integral_exp_sub]

/-! ### Small-`σ` Population Mean and Variance (`\label{eq:pop_<s>_det}`, Eq. 12) -/

/-- Steady-state population mean cell size `⟨s⟩_pop` at `s_b = 1, s_d = 2`. -/
noncomputable def detMeanSize (σ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, s * detSizeDensity σ 1 2 s) +
    (∫ s in (1 : ℝ)..2, s * detSizeDensity σ 1 2 s)

@[simp]
lemma detMeanSize_apply (σ : ℝ) : detMeanSize σ =
    (∫ s in (0 : ℝ)..1, s * detSizeDensity σ 1 2 s) +
      (∫ s in (1 : ℝ)..2, s * detSizeDensity σ 1 2 s) := by unfold detMeanSize; rfl

/-- Steady-state population second moment `⟨s²⟩_pop` at `s_b = 1, s_d = 2`. -/
noncomputable def detSecondMomentSize (σ : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, s ^ 2 * detSizeDensity σ 1 2 s) +
    (∫ s in (1 : ℝ)..2, s ^ 2 * detSizeDensity σ 1 2 s)

@[simp]
lemma detSecondMomentSize_apply (σ : ℝ) : detSecondMomentSize σ =
    (∫ s in (0 : ℝ)..1, s ^ 2 * detSizeDensity σ 1 2 s) +
      (∫ s in (1 : ℝ)..2, s ^ 2 * detSizeDensity σ 1 2 s) := by
  unfold detSecondMomentSize; rfl

/-- Steady-state population cell-size variance `Var(s)_pop = ⟨s²⟩_pop - ⟨s⟩_pop²`. -/
noncomputable def detVarSize (σ : ℝ) : ℝ := detSecondMomentSize σ - (detMeanSize σ) ^ 2

@[simp]
lemma detVarSize_apply (σ : ℝ) :
    detVarSize σ = detSecondMomentSize σ - (detMeanSize σ) ^ 2 := by unfold detVarSize; rfl

private lemma integral_pow_mul_detSizeDensity_eq {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    {p p' R : ℝ → ℝ} (hp : ∀ s, HasDerivAt p (p' s) s)
    (hode : ∀ s, σ ^ 2 * p' s + p s = σ ^ 2 * s ^ k)
    (hR_deriv : ∀ s ∈ uIcc (1 : ℝ) 2,
      HasDerivAt R (s ^ k * (detCoeffC σ 1 * (σ ^ 2 / s)) - detCoeffC σ 1 * p s / s) s) :
    (∫ s in (0 : ℝ)..1, s ^ k * detSizeDensity σ 1 2 s) +
        (∫ s in (1 : ℝ)..2, s ^ k * detSizeDensity σ 1 2 s) =
      2 * Real.exp (-1 / σ ^ 2) / σ ^ 2 * p 1 * Real.exp (1 / σ ^ 2) +
        (-Real.exp (-2 / σ ^ 2) / σ ^ 2) * p 2 * Real.exp (2 / σ ^ 2) -
        detCoeffA σ 1 2 * p 0 + (R 2 - R 1) := by
  let A := detCoeffA σ 1 2; let B := detCoeffB σ 1 2; let C := detCoeffC σ 1
  have hderivL : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ A * p u * Real.exp (u / σ ^ 2))
        (s ^ k * detSizeDensity σ 1 2 s) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs; rw [detSizeDensity_of_le hs.2]
    refine (((hp s).const_mul A).mul (hasDerivAt_exp_div_sq σ s)).congr_deriv ?_
    rw [show A * p' s * Real.exp (s / σ ^ 2) + A * p s * (Real.exp (s / σ ^ 2) / σ ^ 2) =
      A / σ ^ 2 * (σ ^ 2 * p' s + p s) * Real.exp (s / σ ^ 2) by field_simp [hσ.ne'], hode s]
    dsimp only [A]; field_simp [hσ.ne']
  have hintL : ∫ s in (0 : ℝ)..1, s ^ k * detSizeDensity σ 1 2 s =
      A * p 1 * Real.exp (1 / σ ^ 2) - A * p 0 := by
    have hcont : Continuous (fun s : ℝ ↦ s ^ k * (A * Real.exp (s / σ ^ 2))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivL
      ((hcont.intervalIntegrable 0 1).congr fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs; rw [detSizeDensity_of_le hs.2])
    simp only [zero_div, Real.exp_zero, mul_one] at hftc; exact hftc
  let F : ℝ → ℝ :=
    fun s ↦ (B - C * Real.expIntegralE1 (s / σ ^ 2)) * p s * Real.exp (s / σ ^ 2) + R s
  have hderivR : ∀ s ∈ uIcc (1 : ℝ) 2, HasDerivAt F (s ^ k * detDensityRight σ 1 2 s) s := by
    intro s hs1; have hs := (uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)) ▸ hs1
    have hs0 : 0 < s := zero_lt_one.trans_le hs.1
    have hcoeff : HasDerivAt (fun u : ℝ ↦ B - C * Real.expIntegralE1 (u / σ ^ 2))
        (C * Real.exp (-s / σ ^ 2) / s) s :=
      ((hasDerivAt_const s B).sub
        ((hasDerivAt_expIntegralE1_div_sq hσ hs0).const_mul C)).congr_deriv (by ring)
    refine (((hcoeff.mul (hp s)).mul (hasDerivAt_exp_div_sq σ s)).add
      (hR_deriv s hs1)).congr_deriv ?_
    dsimp only [Pi.mul_apply]
    have hpiece : (C * Real.exp (-s / σ ^ 2) / s * p s) * Real.exp (s / σ ^ 2) = C * p s / s := by
      rw [show (C * Real.exp (-s / σ ^ 2) / s * p s) * Real.exp (s / σ ^ 2) =
        (Real.exp (-s / σ ^ 2) * Real.exp (s / σ ^ 2)) * (C * p s / s) by ring,
        exp_neg_div_mul_exp, one_mul]
    rw [show (C * Real.exp (-s / σ ^ 2) / s * p s +
          (B - C * Real.expIntegralE1 (s / σ ^ 2)) * p' s) * Real.exp (s / σ ^ 2) +
          (B - C * Real.expIntegralE1 (s / σ ^ 2)) * p s * (Real.exp (s / σ ^ 2) / σ ^ 2) =
        (C * Real.exp (-s / σ ^ 2) / s * p s) * Real.exp (s / σ ^ 2) +
          ((B - C * Real.expIntegralE1 (s / σ ^ 2)) / σ ^ 2) *
            (σ ^ 2 * p' s + p s) * Real.exp (s / σ ^ 2) by field_simp [hσ.ne', hs0.ne']; ring,
      hpiece, hode s]; simp only [detDensityRight]; field_simp [hσ.ne', hs0.ne']; ring
  have hintR : ∫ s in (1 : ℝ)..2, s ^ k * detSizeDensity σ 1 2 s = F 2 - F 1 := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ s ^ k * detSizeDensity σ 1 2 s)
        (fun s : ℝ ↦ s ^ k * detDensityRight σ 1 2 s) (uIoc 1 2) := fun s hs ↦ by
      dsimp only; rw [detSizeDensity_eqOn_Ioc_right (by norm_num) hs]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderivR
      (ContinuousOn.intervalIntegrable fun s hs ↦ ?_)
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
    exact ((continuousAt_id.pow k).mul
      (continuousAt_detDensityRight hσ (zero_lt_one.trans_le hs.1))).continuousWithinAt
  have hAB := detCoeff_sub_left σ 1 2; have hBC := detCoeff_sub_right σ 1 2
  rw [hintL, hintR]; dsimp only [F, A, B, C] at *
  linear_combination p 1 * Real.exp (1 / σ ^ 2) * hAB + p 2 * Real.exp (2 / σ ^ 2) * hBC

/-- Exact closed-form evaluation of `detMeanSize σ` for `0 < σ` (cf. `\label{eq:exp_prefactor}`).
-/
theorem detMeanSize_eq {σ : ℝ} (hσ : 0 < σ) : detMeanSize σ =
    2 * Real.log 2 - 2 * Real.expIntegralE1 (1 / σ ^ 2) + 2 * Real.expIntegralE1 (2 / σ ^ 2) -
      σ ^ 2 * (1 - Real.exp (-1 / σ ^ 2)) ^ 2 := by
  let C := detCoeffC σ 1; let p : ℝ → ℝ := fun s ↦ σ ^ 2 * (s - σ ^ 2)
  have hp : ∀ s, HasDerivAt p (σ ^ 2) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).sub_const (σ ^ 2)).const_mul (σ ^ 2)
  have hode : ∀ s, σ ^ 2 * σ ^ 2 + p s = σ ^ 2 * s ^ 1 := fun s ↦ by dsimp [p]; ring
  have hR : ∀ s ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun u : ℝ ↦ C * σ ^ 4 * Real.log u)
      (s ^ 1 * (C * (σ ^ 2 / s)) - C * p s / s) s := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; have hs0 : 0 < s := zero_lt_one.trans_le hs.1
    refine ((hasDerivAt_log hs0.ne').const_mul (C * σ ^ 4)).congr_deriv ?_
    dsimp [p]; field_simp [hs0.ne']; ring
  have hint := integral_pow_mul_detSizeDensity_eq hσ 1 hp hode hR
  simp only [pow_one] at hint; rw [detMeanSize_apply, hint]; simp only [p, C, Real.log_one]
  rw [exp_cancel_mul hσ.ne' 2 1, exp_cancel_neg_mul hσ.ne' 2,
    detCoeffA_apply, detCoeffC_apply, exp_neg_two_div]
  field_simp [hσ.ne']; ring

/-- Exact closed-form evaluation of `detSecondMomentSize σ` for `0 < σ`. -/
theorem detSecondMomentSize_eq {σ : ℝ} (hσ : 0 < σ) : detSecondMomentSize σ =
    2 - 4 * Real.log 2 * σ ^ 2 +
      4 * σ ^ 2 * (Real.expIntegralE1 (1 / σ ^ 2) - Real.expIntegralE1 (2 / σ ^ 2)) +
      2 * σ ^ 4 * (1 - Real.exp (-1 / σ ^ 2)) ^ 2 := by
  let C := detCoeffC σ 1
  let p : ℝ → ℝ := fun s ↦ σ ^ 2 * (s ^ 2 - 2 * σ ^ 2 * s + 2 * σ ^ 4)
  let p' : ℝ → ℝ := fun s ↦ σ ^ 2 * (2 * s - 2 * σ ^ 2)
  have hp : ∀ s, HasDerivAt p (p' s) s := fun s ↦ by
    simpa [p'] using (((hasDerivAt_pow 2 s).sub
      ((hasDerivAt_id s).const_mul (2 * σ ^ 2))).add_const (2 * σ ^ 4)).const_mul (σ ^ 2)
  have hode : ∀ s, σ ^ 2 * p' s + p s = σ ^ 2 * s ^ 2 := fun s ↦ by dsimp [p, p']; ring
  let R : ℝ → ℝ := fun s ↦ 2 * C * σ ^ 4 * s - 2 * C * σ ^ 6 * Real.log s
  have hR : ∀ s ∈ uIcc (1 : ℝ) 2,
      HasDerivAt R (s ^ 2 * (C * (σ ^ 2 / s)) - C * p s / s) s := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs; have hs0 : 0 < s := zero_lt_one.trans_le hs.1
    refine (((hasDerivAt_id s).const_mul (2 * C * σ ^ 4)).sub
      ((hasDerivAt_log hs0.ne').const_mul (2 * C * σ ^ 6))).congr_deriv ?_
    dsimp [p]; field_simp [hs0.ne']; ring
  rw [detSecondMomentSize_apply, integral_pow_mul_detSizeDensity_eq hσ 2 hp hode hR]
  simp only [p, R, C, Real.log_one]
  rw [exp_cancel_mul hσ.ne' 2 1, exp_cancel_neg_mul hσ.ne' 2,
    detCoeffA_apply, detCoeffC_apply, exp_neg_two_div]
  field_simp [hσ.ne']; ring

/-- Exact closed-form evaluation of `detVarSize σ` for `0 < σ`. -/
theorem detVarSize_eq {σ : ℝ} (hσ : 0 < σ) : detVarSize σ = 2 - 4 * Real.log 2 * σ ^ 2 +
    4 * σ ^ 2 * (Real.expIntegralE1 (1 / σ ^ 2) - Real.expIntegralE1 (2 / σ ^ 2)) +
    2 * σ ^ 4 * (1 - Real.exp (-1 / σ ^ 2)) ^ 2 - (detMeanSize σ) ^ 2 := by
  rw [detVarSize_apply, detSecondMomentSize_eq hσ]

private lemma expIntegralE1_unit_bounds {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    0 < Real.expIntegralE1 (1 / σ ^ 2) ∧ Real.expIntegralE1 (1 / σ ^ 2) ≤ Real.exp (-1 / σ ^ 2) ∧
    0 < Real.expIntegralE1 (2 / σ ^ 2) ∧
      Real.expIntegralE1 (2 / σ ^ 2) ≤ Real.exp (-1 / σ ^ 2) := by
  have hsq_lt : σ ^ 2 < 1 := by nlinarith
  have he_le1 : Real.exp (-1 / σ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg σ))
  refine ⟨Real.expIntegralE1_pos (by positivity), ?_, Real.expIntegralE1_pos (by positivity), ?_⟩
  · have hle := Real.expIntegralE1_le_exp_neg_div (by positivity : 0 < 1 / σ ^ 2)
    rw [show Real.exp (-(1 / σ ^ 2)) / (1 / σ ^ 2) = σ ^ 2 * Real.exp (-1 / σ ^ 2) by
      rw [show -(1 / σ ^ 2) = -1 / σ ^ 2 by ring]; field_simp [hσ0.ne']] at hle
    nlinarith [Real.exp_pos (-1 / σ ^ 2)]
  · have hle := Real.expIntegralE1_le_exp_neg_div (by positivity : 0 < 2 / σ ^ 2)
    rw [show Real.exp (-(2 / σ ^ 2)) / (2 / σ ^ 2) = (σ ^ 2 / 2) * Real.exp (-2 / σ ^ 2) by
      rw [show -(2 / σ ^ 2) = -2 / σ ^ 2 by ring]; field_simp [hσ0.ne'], exp_neg_two_div] at hle
    nlinarith [Real.exp_pos (-1 / σ ^ 2)]

private lemma detMeanSize_rem_abs_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    |detMeanSize σ - (2 * Real.log 2 - σ ^ 2)| ≤ 7 * Real.exp (-1 / σ ^ 2) := by
  have hsq_lt : σ ^ 2 < 1 := by nlinarith
  have he_le1 : Real.exp (-1 / σ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg σ))
  obtain ⟨h1a, h1b, h2a, h2b⟩ := expIntegralE1_unit_bounds hσ0 hσ1
  have hrem : detMeanSize σ - (2 * Real.log 2 - σ ^ 2) =
      -2 * Real.expIntegralE1 (1 / σ ^ 2) + 2 * Real.expIntegralE1 (2 / σ ^ 2) +
        2 * σ ^ 2 * Real.exp (-1 / σ ^ 2) - σ ^ 2 * (Real.exp (-1 / σ ^ 2)) ^ 2 := by
    rw [detMeanSize_eq hσ0]; ring
  rw [hrem, abs_le]; constructor <;>
    nlinarith [Real.exp_pos (-1 / σ ^ 2), sq_nonneg (Real.exp (-1 / σ ^ 2))]

/-- Small-`σ` expansion of the steady-state mean cell size:
`⟨s⟩_pop = 2 ln 2 - σ² + O(exp(-1 / σ²))` as `σ → 0⁺`. -/
theorem isBigO_detMeanSize_sub :
    (fun σ : ℝ ↦ detMeanSize σ - (2 * Real.log 2 - σ ^ 2)) =O[𝓝[>] 0]
      (fun σ : ℝ ↦ Real.exp (-1 / σ ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 7 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact detMeanSize_rem_abs_le hσ.1 hσ.2

/-- Small-`σ` expansion of the steady-state cell-size variance:
`Var(s)_pop = 2 - 4 (ln 2)² + σ⁴ + O(exp(-1 / σ²))` as `σ → 0⁺`. -/
theorem isBigO_detVarSize_sub :
    (fun σ : ℝ ↦ detVarSize σ - (2 - 4 * (Real.log 2) ^ 2 + σ ^ 4)) =O[𝓝[>] 0]
      (fun σ : ℝ ↦ Real.exp (-1 / σ ^ 2)) := by
  refine Asymptotics.IsBigO.of_bound 105 ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
  have hσ0 := hσ.1; have hσ1 := hσ.2; have hsq_lt : σ ^ 2 < 1 := by nlinarith
  have h4_lt : σ ^ 4 < 1 := by nlinarith [sq_nonneg (σ ^ 2)]
  have he_le1 : Real.exp (-1 / σ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg σ))
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  obtain ⟨h1a, h1b, h2a, h2b⟩ := expIntegralE1_unit_bounds hσ0 hσ1
  let r := detMeanSize σ - (2 * Real.log 2 - σ ^ 2)
  have hr_abs : |r| ≤ 7 * Real.exp (-1 / σ ^ 2) := detMeanSize_rem_abs_le hσ0 hσ1
  have hr_le7 : |r| ≤ 7 := by nlinarith [Real.exp_pos (-1 / σ ^ 2)]
  let t1 := 4 * σ ^ 2 * (Real.expIntegralE1 (1 / σ ^ 2) - Real.expIntegralE1 (2 / σ ^ 2))
  let t2 := 2 * σ ^ 4 * (-2 * Real.exp (-1 / σ ^ 2) + (Real.exp (-1 / σ ^ 2)) ^ 2)
  let t3 := 2 * (2 * Real.log 2 - σ ^ 2) * r
  have hdecomp : detVarSize σ - (2 - 4 * (Real.log 2) ^ 2 + σ ^ 4) = t1 + t2 - t3 - r ^ 2 := by
    rw [detVarSize_eq hσ0, show detMeanSize σ = (2 * Real.log 2 - σ ^ 2) + r by dsimp [r]; ring]
    dsimp [t1, t2, t3]; ring
  have ht1 : |t1| ≤ 8 * Real.exp (-1 / σ ^ 2) := by rw [abs_le]; constructor <;> nlinarith
  have ht2 : |t2| ≤ 6 * Real.exp (-1 / σ ^ 2) := by
    rw [abs_le]; constructor <;>
      nlinarith [Real.exp_pos (-1 / σ ^ 2), sq_nonneg (σ ^ 2), sq_nonneg (Real.exp (-1 / σ ^ 2))]
  have ht3 : |t3| ≤ 42 * Real.exp (-1 / σ ^ 2) := by
    have hmid : |2 * Real.log 2 - σ ^ 2| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg σ]
    dsimp [t3]; rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; nlinarith [abs_nonneg r]
  have ht4 : |r ^ 2| ≤ 49 * Real.exp (-1 / σ ^ 2) := by rw [abs_pow]; nlinarith [abs_nonneg r]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_nonneg _), hdecomp]
  linarith [abs_sub (t1 + t2 - t3) (r ^ 2), abs_sub (t1 + t2) t3, abs_add_le t1 t2]

end

end Papers.arxiv_2512_05190
