module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Steady State Step Diffusion and Conservation on the Infinite Line (`arXiv:2505.15618v1`)

Formalization of Section 18 (`\section{Non-steady state situations: the case of the infinite line}`,
lines 1871–1907) of Bernard Derrida, *Lecture notes on large deviations in non-equilibrium diffusive
systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0), proved under standard Lean axioms.

## Main declarations

- **Step initial condition, scaled complementary error function, and 1D heat equation**:
  - `stepInitProfile`, `stepInitProfile_of_neg`, `stepInitProfile_of_pos`, `stepInitProfile_zero`.
  - `erfcScaled`, `erfcScaled_def`, `erfcScaled_apply`, `erfcScaled_eq_half_sub_intervalIntegral`,
    `erfcScaled_eq_erfc_div_two`, `hasDerivAt_erfcScaled`, `erfcScaled_zero`, `erfcScaled_neg`,
    `erfcScaled_pos`, `erfcScaled_lt_one`, `strictAnti_erfcScaled`, `tendsto_erfcScaled_atTop`,
    `tendsto_erfcScaled_atBot`, `erfcScaled_le_half_mul_exp`, `integrableOn_Ioi_erfcScaled`,
    `integral_Ioi_erfcScaled`.
  - `stepDiffDensity`, `stepDiffDensity_def`, `stepDiffDensity_apply`,
    `tendsto_stepDiffDensity_neg_nhdsGT_zero`, `tendsto_stepDiffDensity_pos_nhdsGT_zero`,
    `tendsto_stepDiffDensity_nhdsGT_zero`, `hasDerivAt_stepDiffDensity_t`,
    `hasDerivAt_stepDiffDensity_x`, `hasDerivAt_deriv_stepDiffDensity_x`,
    `stepDiffDensity_heat_equation`, `integrableOn_Ioi_stepDiffDensity_sub`,
    `integral_Ioi_stepDiffDensity_sub`, `integral_Ioi_stepDiffDensity_sub_stepInitProfile`,
    `hasDerivAt_integral_Ioi_stepDiffDensity_sub`.
- **Conservation identity for integrated current across the origin**:
  - `integral_current_origin_eq_integral_Ioi_sub`, `integral_current_origin_eq_mul_sqrt_iff`,
    `stepDiffCurrent`, `stepDiffCurrent_eq_neg_deriv_x`, `hasDerivAt_stepDiffCurrent_x`,
    `integral_stepDiffCurrent_origin`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`), Section 18 (lines 1871–1907):
  - Step initial density profile (`\label{rarb}`, lines 1875–1879): `stepInitProfile`,
    `tendsto_stepDiffDensity_neg_nhdsGT_zero`, `tendsto_stepDiffDensity_pos_nhdsGT_zero`,
    `tendsto_stepDiffDensity_nhdsGT_zero`.
  - Macroscopic diffusive density, heat equation $\partial_t \rho = \partial_{xx}^2 \rho$, average
    integrated current $\langle Q_t \rangle = (\rho_a - \rho_b)\sqrt{t / \pi}$, and $t^{-1/2}$
    instantaneous current scaling (lines 1889–1894): `stepDiffDensity`,
    `stepDiffDensity_heat_equation`, `integral_Ioi_stepDiffDensity_sub`,
    `hasDerivAt_integral_Ioi_stepDiffDensity_sub`.
  - Conservation identity equating integrated current through the origin to positive half-line mass
    increase (`\label{Iq1}`, lines 1896–1906):
    `integral_current_origin_eq_integral_Ioi_sub`, `integral_current_origin_eq_mul_sqrt_iff`,
    `integral_stepDiffCurrent_origin`.

## Formalization Notes

None in lines 1871–1907.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology NNReal

/-! ### 1. Step initial condition, scaled complementary error function, and 1D heat equation -/

/-- Step initial density profile equal to $\rho_a$ for $x < 0$, $\rho_b$ for $x > 0$, and the
midpoint $(\rho_a + \rho_b) / 2$ at $x = 0$. -/
def stepInitProfile (ρa ρb x : ℝ) : ℝ :=
  if x < 0 then ρa else if 0 < x then ρb else (ρa + ρb) / 2

/-- Definitional function equality for `stepInitProfile`. -/
theorem stepInitProfile_def :
    stepInitProfile = fun ρa ρb x : ℝ ↦
      if x < 0 then ρa else if 0 < x then ρb else (ρa + ρb) / 2 := rfl

@[grind =]
theorem stepInitProfile_apply (ρa ρb x : ℝ) :
    stepInitProfile ρa ρb x =
      if x < 0 then ρa else if 0 < x then ρb else (ρa + ρb) / 2 := rfl

/-- On the negative half-line $x < 0$, `stepInitProfile ρa ρb x` evaluates to `ρa`. -/
@[simp, grind =]
theorem stepInitProfile_of_neg (ρa ρb : ℝ) {x : ℝ} (hx : x < 0) :
    stepInitProfile ρa ρb x = ρa := by
  rw [stepInitProfile_apply]
  split_ifs
  rfl

/-- On the positive half-line $0 < x$, `stepInitProfile ρa ρb x` evaluates to `ρb`. -/
@[simp, grind =]
theorem stepInitProfile_of_pos (ρa ρb : ℝ) {x : ℝ} (hx : 0 < x) :
    stepInitProfile ρa ρb x = ρb := by
  rw [stepInitProfile_apply]
  split_ifs with hneg
  · linarith
  · rfl

/-- At the origin, `stepInitProfile ρa ρb 0` evaluates to `(ρa + ρb) / 2`. -/
@[simp, grind =]
theorem stepInitProfile_zero (ρa ρb : ℝ) :
    stepInitProfile ρa ρb 0 = (ρa + ρb) / 2 := by
  simp [stepInitProfile_apply]

/-- Scaled complementary error function
$\mathrm{erfcScaled}(u) = \pi^{-1/2} \int_u^\infty e^{-y^2}\,\mathrm{d}y$. -/
def erfcScaled (u : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * ∫ y in Set.Ioi u, Real.exp (-y ^ 2)

/-- Definitional function equality for `erfcScaled`. -/
theorem erfcScaled_def :
    erfcScaled = fun u : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * ∫ y in Set.Ioi u, Real.exp (-y ^ 2) := rfl

@[grind =]
theorem erfcScaled_apply (u : ℝ) :
    erfcScaled u = (Real.sqrt Real.pi)⁻¹ * ∫ y in Set.Ioi u, Real.exp (-y ^ 2) := rfl

/-- Interval-integral representation of `erfcScaled`:
$\mathrm{erfcScaled}(u) = \frac{1}{2} - \pi^{-1/2} \int_0^u e^{-y^2}\,\mathrm{d}y$. -/
theorem erfcScaled_eq_half_sub_intervalIntegral (u : ℝ) :
    erfcScaled u = 1 / 2 - (Real.sqrt Real.pi)⁻¹ * ∫ y in (0 : ℝ)..u, Real.exp (-y ^ 2) := by
  have hint : Integrable fun y : ℝ ↦ Real.exp (-y ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint.integrableOn
    hint.integrableOn (a := 0) (b := u)
  have h0 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [erfcScaled_apply, show ∫ y in Set.Ioi u, Real.exp (-y ^ 2) =
      Real.sqrt Real.pi / 2 - ∫ y in (0 : ℝ)..u, Real.exp (-y ^ 2) by linarith]
  field_simp

/-- Representation of `erfcScaled` as half of `TauCeti.Real.erfc`. -/
theorem erfcScaled_eq_erfc_div_two (u : ℝ) : erfcScaled u = TauCeti.Real.erfc u / 2 := by
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [erfcScaled_eq_half_sub_intervalIntegral, TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
  field_simp

/-- Derivative of `erfcScaled`:
$\frac{\mathrm{d}}{\mathrm{d}u}\mathrm{erfcScaled}(u) = -\pi^{-1/2} e^{-u^2}$. -/
theorem hasDerivAt_erfcScaled (u : ℝ) :
    HasDerivAt erfcScaled (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2)) u := by
  rw [show erfcScaled =
      fun x : ℝ ↦ 1 / 2 - (Real.sqrt Real.pi)⁻¹ * ∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2) from
    funext erfcScaled_eq_half_sub_intervalIntegral]
  have hcont : Continuous fun y : ℝ ↦ Real.exp (-y ^ 2) := by fun_prop
  refine (((hcont.integral_hasStrictDerivAt 0 u).hasDerivAt.const_mul
    (Real.sqrt Real.pi)⁻¹).const_sub (1 / 2 : ℝ)).congr_deriv (by ring)

/-- At the origin, `erfcScaled 0 = 1 / 2`. -/
@[simp, grind =]
theorem erfcScaled_zero : erfcScaled 0 = 1 / 2 := by
  simp [erfcScaled_eq_half_sub_intervalIntegral]

/-- Reflection identity `erfcScaled (-u) = 1 - erfcScaled u`. -/
theorem erfcScaled_neg (u : ℝ) : erfcScaled (-u) = 1 - erfcScaled u := by
  rw [erfcScaled_eq_erfc_div_two, erfcScaled_eq_erfc_div_two, TauCeti.Real.erfc_neg]; ring

/-- `erfcScaled` is strictly positive everywhere. -/
theorem erfcScaled_pos (u : ℝ) : 0 < erfcScaled u := by
  rw [erfcScaled_eq_erfc_div_two]; exact div_pos (TauCeti.Real.erfc_pos u) two_pos

/-- `erfcScaled` is strictly less than `1` everywhere. -/
theorem erfcScaled_lt_one (u : ℝ) : erfcScaled u < 1 := by
  rw [erfcScaled_eq_erfc_div_two]; linarith [TauCeti.Real.erfc_lt_two u]

/-- `erfcScaled` is strictly decreasing on `ℝ`. -/
theorem strictAnti_erfcScaled : StrictAnti erfcScaled := fun _ _ h ↦ by
  rw [erfcScaled_eq_erfc_div_two, erfcScaled_eq_erfc_div_two]
  exact div_lt_div_of_pos_right (TauCeti.Real.strictAnti_erfc h) two_pos

/-- `erfcScaled` tends to `0` as `u → +∞`. -/
theorem tendsto_erfcScaled_atTop : Tendsto erfcScaled atTop (𝓝 0) := by
  have h : Tendsto (fun u ↦ TauCeti.Real.erfc u / 2) atTop (𝓝 (0 / 2)) :=
    TauCeti.Real.tendsto_erfc_atTop.div_const 2
  rw [zero_div] at h; exact h.congr fun u ↦ (erfcScaled_eq_erfc_div_two u).symm

/-- `erfcScaled` tends to `1` as `u → -∞`. -/
theorem tendsto_erfcScaled_atBot : Tendsto erfcScaled atBot (𝓝 1) := by
  have h : Tendsto (fun u ↦ TauCeti.Real.erfc u / 2) atBot (𝓝 (2 / 2)) :=
    TauCeti.Real.tendsto_erfc_atBot.div_const 2
  norm_num at h; exact h.congr fun u ↦ (erfcScaled_eq_erfc_div_two u).symm

/-- Chernoff-type Gaussian tail bound for `erfcScaled`: for $0 \le u$,
$\mathrm{erfcScaled}(u) \le \frac{1}{2} e^{-u^2}$. -/
theorem erfcScaled_le_half_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    erfcScaled u ≤ (1 / 2) * Real.exp (-u ^ 2) := by
  have hint_pos : IntegrableOn (fun y : ℝ ↦ Real.exp (-y ^ 2)) (Set.Ioi u) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have hint_shift : IntegrableOn (fun y : ℝ ↦ Real.exp (-u ^ 2) * Real.exp (-(y - u) ^ 2))
      (Set.Ioi u) := by
    have h0 : Integrable fun y : ℝ ↦ Real.exp (-(y - u) ^ 2) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right u
    exact (h0.const_mul (Real.exp (-u ^ 2))).integrableOn
  have hle : ∫ y in Set.Ioi u, Real.exp (-y ^ 2) ≤
      ∫ y in Set.Ioi u, Real.exp (-u ^ 2) * Real.exp (-(y - u) ^ 2) := by
    refine setIntegral_mono_on hint_pos hint_shift measurableSet_Ioi fun y hy ↦ ?_
    rw [← Real.exp_add]
    gcongr
    have hyu : 0 < y - u := sub_pos.mpr hy
    nlinarith
  have hshift_eq : ∫ y in Set.Ioi u, Real.exp (-(y - u) ^ 2) = Real.sqrt Real.pi / 2 := by
    let F : ℝ → ℝ := fun y ↦ -erfcScaled (y - u)
    let F' : ℝ → ℝ := fun y ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(y - u) ^ 2)
    have hderiv : ∀ y ∈ Set.Ici u, HasDerivAt F (F' y) y := fun y _ ↦ by
      have hc := (hasDerivAt_erfcScaled (y - u)).comp y ((hasDerivAt_id y).sub_const u)
      exact hc.neg.congr_deriv (by dsimp [F']; ring)
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hsub : Tendsto (fun y : ℝ ↦ y - u) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-u) tendsto_id
      have hcomp : Tendsto (fun y : ℝ ↦ erfcScaled (y - u)) atTop (𝓝 0) :=
        tendsto_erfcScaled_atTop.comp hsub
      simpa [F] using hcomp.neg
    have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := u) (m := (0 : ℝ))
      hderiv
      (by simpa [F'] using (((integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right
        u).const_mul (Real.sqrt Real.pi)⁻¹).integrableOn)
      hlim
    change ∫ y in Set.Ioi u, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(y - u) ^ 2) = 0 - F u at heq
    rw [show F u = -(1 / 2 : ℝ) by simp [F], sub_neg_eq_add, zero_add] at heq
    have hpi : (Real.sqrt Real.pi)⁻¹ ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    rw [← integral_const_mul, heq]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [integral_const_mul, hshift_eq] at hle
  rw [erfcScaled_apply]
  have hpi : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
  calc (Real.sqrt Real.pi)⁻¹ * ∫ y in Set.Ioi u, Real.exp (-y ^ 2)
      ≤ (Real.sqrt Real.pi)⁻¹ * (Real.exp (-u ^ 2) * (Real.sqrt Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hle hpi
    _ = (1 / 2) * Real.exp (-u ^ 2) := by
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
        field_simp

/-- `erfcScaled` is integrable on $(0, \infty)$. -/
theorem integrableOn_Ioi_erfcScaled : IntegrableOn erfcScaled (Set.Ioi 0) := by
  have hbound : IntegrableOn (fun u : ℝ ↦ (1 / 2) * Real.exp (-u ^ 2)) (Set.Ioi 0) := by
    simpa using ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (1 / 2 : ℝ)).integrableOn
  have hcont : Continuous erfcScaled :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_erfcScaled u).continuousAt
  refine hbound.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (erfcScaled_pos u).le]; exact erfcScaled_le_half_mul_exp hu.le

private lemma tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos 1
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h0 : Tendsto (fun u : ℝ ↦ u ^ (1 : ℝ) * Real.exp (-1 * u ^ 2)) atTop (𝓝 0) :=
    ho.tendsto_zero_of_tendsto hexp
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _; simp [Real.rpow_one]

/-- The half-line integral of `erfcScaled` on $(0, \infty)$ equals $(2\sqrt{\pi})^{-1}$. -/
theorem integral_Ioi_erfcScaled :
    ∫ u in Set.Ioi (0 : ℝ), erfcScaled u = (2 * Real.sqrt Real.pi)⁻¹ := by
  have h_mul_exp : ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-u ^ 2) = 1 / 2 := by
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-z ^ 2)) (u * Real.exp (-u ^ 2)) u :=
      fun u _ ↦ (((hasDerivAt_pow 2 u).neg.exp).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by dsimp; ring)
    have hint : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u ^ 2)) (Set.Ioi 0) := by
      simpa using (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).integrableOn
    have hlim : Tendsto (fun z : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-z ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ ↦ Real.exp (-z ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
            |>.congr (by simp))
      simpa using h0.const_mul (-(1 / 2 : ℝ))
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have h_ibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (u := fun z : ℝ ↦ z) (u' := fun _ ↦ (1 : ℝ))
    (v := erfcScaled) (v' := fun z ↦ -(Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2))
    (fun z _ ↦ hasDerivAt_id z)
    (fun z _ ↦ hasDerivAt_erfcScaled z)
    (by
      have hbase := (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).const_mul
        (-(Real.sqrt Real.pi)⁻¹)
      refine (hbase.congr (.of_forall fun z ↦ ?_)).integrableOn
      change -(Real.sqrt Real.pi)⁻¹ * (z * Real.exp (-1 * z ^ 2)) =
        z * (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2))
      rw [show (-1 : ℝ) * z ^ 2 = -z ^ 2 by ring]; ring)
    (by simpa [Pi.mul_def] using integrableOn_Ioi_erfcScaled)
    (by
      have hc : Continuous fun z : ℝ ↦ z * erfcScaled z :=
        continuous_id.mul (continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_erfcScaled z).continuousAt)
      simpa [Pi.mul_def] using hc.continuousWithinAt.tendsto)
    (by
      have hlim : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * (z * Real.exp (-z ^ 2))) atTop (𝓝 0) := by
        simpa using tendsto_mul_exp_neg_sq_atTop.const_mul (1 / 2 : ℝ)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        exact mul_nonneg hz (erfcScaled_pos z).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        change z * erfcScaled z ≤ (1 / 2) * (z * Real.exp (-z ^ 2))
        calc z * erfcScaled z ≤ z * ((1 / 2) * Real.exp (-z ^ 2)) :=
              mul_le_mul_of_nonneg_left (erfcScaled_le_half_mul_exp hz) hz
          _ = (1 / 2) * (z * Real.exp (-z ^ 2)) := by ring)
  simp only [one_mul, zero_mul, sub_zero] at h_ibp
  have h_rhs : ∫ z in Set.Ioi (0 : ℝ), z * (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) =
      -(Real.sqrt Real.pi)⁻¹ * (1 / 2) := by
    rw [show (fun z : ℝ ↦ z * (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2))) =
        fun z ↦ -(Real.sqrt Real.pi)⁻¹ * (z * Real.exp (-z ^ 2)) by ext z; ring,
      integral_const_mul, h_mul_exp]
  rw [h_rhs] at h_ibp
  have h_res : ∫ u in Set.Ioi (0 : ℝ), erfcScaled u = (Real.sqrt Real.pi)⁻¹ * (1 / 2) := by
    linarith
  rw [h_res]; ring

/-- Macroscopic density profile solving the one-dimensional diffusion equation
$\partial_t \rho = \partial_{xx}^2 \rho$ with step initial densities $\rho_a$ on $(-\infty, 0)$
and $\rho_b$ on $(0, \infty)$:
$\rho(x, t) = \rho_b + (\rho_a - \rho_b)\,\mathrm{erfcScaled}\bigl(x / (2\sqrt{t})\bigr)$. -/
def stepDiffDensity (ρa ρb x t : ℝ) : ℝ :=
  ρb + (ρa - ρb) * erfcScaled (x / (2 * Real.sqrt t))

/-- Definitional function equality for `stepDiffDensity`. -/
theorem stepDiffDensity_def :
    stepDiffDensity = fun ρa ρb x t : ℝ ↦
      ρb + (ρa - ρb) * erfcScaled (x / (2 * Real.sqrt t)) := rfl

@[simp, grind =]
theorem stepDiffDensity_apply (ρa ρb x t : ℝ) :
    stepDiffDensity ρa ρb x t = ρb + (ρa - ρb) * erfcScaled (x / (2 * Real.sqrt t)) := rfl

private lemma tendsto_two_mul_sqrt_inv_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ (2 * Real.sqrt t)⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ?_ (eventually_mem_nhdsWithin.mono fun t ht ↦ mul_pos two_pos (Real.sqrt_pos.mpr ht)))
  simpa using (Real.continuous_sqrt.tendsto 0 |>.mono_left nhdsWithin_le_nhds).const_mul 2

/-- Short-time limit of `stepDiffDensity` for $x < 0$: $\lim_{t \to 0^+} \rho(x, t) = \rho_a$. -/
theorem tendsto_stepDiffDensity_neg_nhdsGT_zero {ρa ρb x : ℝ} (hx : x < 0) :
    Tendsto (fun t : ℝ ↦ stepDiffDensity ρa ρb x t) (𝓝[>] 0) (𝓝 ρa) := by
  have harg : Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt t)) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]; exact tendsto_two_mul_sqrt_inv_nhdsGT_zero.const_mul_atTop_of_neg hx
  have herfc := tendsto_erfcScaled_atBot.comp harg
  have hres : Tendsto (fun t : ℝ ↦ ρb + (ρa - ρb) * erfcScaled (x / (2 * Real.sqrt t)))
      (𝓝[>] 0) (𝓝 (ρb + (ρa - ρb) * 1)) :=
    tendsto_const_nhds.add (herfc.const_mul (ρa - ρb))
  simpa [stepDiffDensity_apply] using hres

/-- Short-time limit of `stepDiffDensity` for $0 < x$: $\lim_{t \to 0^+} \rho(x, t) = \rho_b$. -/
theorem tendsto_stepDiffDensity_pos_nhdsGT_zero {ρa ρb x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ stepDiffDensity ρa ρb x t) (𝓝[>] 0) (𝓝 ρb) := by
  have harg : Tendsto (fun t : ℝ ↦ x / (2 * Real.sqrt t)) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_two_mul_sqrt_inv_nhdsGT_zero.const_mul_atTop hx
  have herfc := tendsto_erfcScaled_atTop.comp harg
  have hres : Tendsto (fun t : ℝ ↦ ρb + (ρa - ρb) * erfcScaled (x / (2 * Real.sqrt t)))
      (𝓝[>] 0) (𝓝 (ρb + (ρa - ρb) * 0)) :=
    tendsto_const_nhds.add (herfc.const_mul (ρa - ρb))
  simpa [stepDiffDensity_apply] using hres

/-- Pointwise convergence of `stepDiffDensity` to `stepInitProfile` as $t \to 0^+$ for all
$x \in \mathbb{R}$. -/
theorem tendsto_stepDiffDensity_nhdsGT_zero (ρa ρb x : ℝ) :
    Tendsto (fun t : ℝ ↦ stepDiffDensity ρa ρb x t) (𝓝[>] 0) (𝓝 (stepInitProfile ρa ρb x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa [hx] using tendsto_stepDiffDensity_neg_nhdsGT_zero hx
  · have hconst : (fun t : ℝ ↦ stepDiffDensity ρa ρb 0 t) = fun _ ↦ (ρa + ρb) / 2 := by
      ext t; simp [stepDiffDensity_apply]; ring
    rw [hconst, stepInitProfile_zero]
    exact tendsto_const_nhds
  · simpa [hx] using tendsto_stepDiffDensity_pos_nhdsGT_zero hx

/-- Time derivative of `stepDiffDensity` for $0 < t$. -/
theorem hasDerivAt_stepDiffDensity_t (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ stepDiffDensity ρa ρb x τ)
      ((ρa - ρb) * x / (4 * Real.sqrt Real.pi * t * Real.sqrt t) *
        Real.exp (-x ^ 2 / (4 * t))) t := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h2s : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sqrt τ) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  have harg : HasDerivAt (fun τ : ℝ ↦ x / (2 * Real.sqrt τ)) (-x / (4 * t * Real.sqrt t)) t := by
    refine (h2s.inv (mul_ne_zero two_ne_zero hs_ne) |>.const_mul x).congr_deriv ?_
    field_simp; rw [hs_sq]; ring
  have hd : HasDerivAt (fun τ : ℝ ↦ erfcScaled (x / (2 * Real.sqrt τ)))
      (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-(x / (2 * Real.sqrt t)) ^ 2) *
        (-x / (4 * t * Real.sqrt t))) t := by
    have he := hasDerivAt_erfcScaled (x / (2 * Real.sqrt t))
    exact HasDerivAt.comp (h₂ := erfcScaled) (h := fun τ : ℝ ↦ x / (2 * Real.sqrt τ)) t he harg
  refine ((hd.const_mul (ρa - ρb)).const_add ρb).congr_deriv ?_
  rw [div_pow, show (2 * Real.sqrt t) ^ 2 = 4 * t by linear_combination 4 * hs_sq, neg_div]
  field_simp

/-- First spatial derivative of `stepDiffDensity` for $0 < t$. -/
theorem hasDerivAt_stepDiffDensity_x (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ : ℝ ↦ stepDiffDensity ρa ρb ξ t)
      (-(ρa - ρb) / (2 * Real.sqrt Real.pi * Real.sqrt t) * Real.exp (-x ^ 2 / (4 * t))) x := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hs_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have harg : HasDerivAt (fun ξ : ℝ ↦ ξ / (2 * Real.sqrt t)) (1 / (2 * Real.sqrt t)) x := by
    simpa using (hasDerivAt_id x).div_const (2 * Real.sqrt t)
  have hd : HasDerivAt (fun ξ : ℝ ↦ erfcScaled (ξ / (2 * Real.sqrt t)))
      (-(Real.sqrt Real.pi)⁻¹ * Real.exp (-(x / (2 * Real.sqrt t)) ^ 2) *
        (1 / (2 * Real.sqrt t))) x :=
    HasDerivAt.comp (h₂ := erfcScaled) (h := fun ξ : ℝ ↦ ξ / (2 * Real.sqrt t)) x
      (hasDerivAt_erfcScaled (x / (2 * Real.sqrt t))) harg
  refine ((hd.const_mul (ρa - ρb)).const_add ρb).congr_deriv ?_
  rw [div_pow, show (2 * Real.sqrt t) ^ 2 = 4 * t by linear_combination 4 * hs_sq, neg_div]
  field_simp

/-- Second spatial derivative of `stepDiffDensity` for $0 < t$. -/
theorem hasDerivAt_deriv_stepDiffDensity_x (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ : ℝ ↦ deriv (fun z : ℝ ↦ stepDiffDensity ρa ρb z t) ξ)
      ((ρa - ρb) * x / (4 * Real.sqrt Real.pi * t * Real.sqrt t) *
        Real.exp (-x ^ 2 / (4 * t))) x := by
  have hderiv_eq : (fun ξ : ℝ ↦ deriv (fun z : ℝ ↦ stepDiffDensity ρa ρb z t) ξ) =
      fun ξ : ℝ ↦ -(ρa - ρb) / (2 * Real.sqrt Real.pi * Real.sqrt t) *
        Real.exp (-ξ ^ 2 / (4 * t)) :=
    funext fun ξ ↦ (hasDerivAt_stepDiffDensity_x ρa ρb ξ ht).deriv
  rw [hderiv_eq]
  have hquad : HasDerivAt (fun ξ : ℝ ↦ -ξ ^ 2 / (4 * t)) (-x / (2 * t)) x :=
    (((hasDerivAt_pow 2 x).neg).div_const (4 * t)).congr_deriv (by ring)
  refine (hquad.exp.const_mul (-(ρa - ρb) / (2 * Real.sqrt Real.pi * Real.sqrt t))).congr_deriv ?_
  field_simp [ht.ne']; ring

/-- `stepDiffDensity` solves the one-dimensional heat equation
$\partial_t \rho = \partial_{xx}^2 \rho$ for all $x \in \mathbb{R}$ and $0 < t$. -/
theorem stepDiffDensity_heat_equation (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ : ℝ ↦ stepDiffDensity ρa ρb x τ) t =
      deriv (fun ξ : ℝ ↦ deriv (fun z : ℝ ↦ stepDiffDensity ρa ρb z t) ξ) x := by
  rw [(hasDerivAt_stepDiffDensity_t ρa ρb x ht).deriv,
    (hasDerivAt_deriv_stepDiffDensity_x ρa ρb x ht).deriv]

/-- Integrability of `stepDiffDensity ρa ρb x t - ρb` on $(0, \infty)$ for $0 < t$. -/
theorem integrableOn_Ioi_stepDiffDensity_sub (ρa ρb : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ stepDiffDensity ρa ρb x t - ρb) (Set.Ioi 0) := by
  have hs : 0 < (2 * Real.sqrt t)⁻¹ := by positivity
  have h1 : IntegrableOn (fun x : ℝ ↦ erfcScaled ((2 * Real.sqrt t)⁻¹ * x)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hs, mul_zero]; exact integrableOn_Ioi_erfcScaled
  have h2 : IntegrableOn (fun x : ℝ ↦ (ρa - ρb) * erfcScaled ((2 * Real.sqrt t)⁻¹ * x))
      (Set.Ioi 0) :=
    Integrable.const_mul h1 (ρa - ρb)
  refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [stepDiffDensity_apply, div_eq_inv_mul]

/-- Exact average integrated current across the origin: for $0 < t$,
$\int_0^\infty (\rho(x, t) - \rho_b)\,\mathrm{d}x = (\rho_a - \rho_b)\sqrt{t / \pi}$. -/
theorem integral_Ioi_stepDiffDensity_sub (ρa ρb : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), (stepDiffDensity ρa ρb x t - ρb) =
      (ρa - ρb) * (Real.sqrt t / Real.sqrt Real.pi) := by
  have hs : 0 < (2 * Real.sqrt t)⁻¹ := by positivity
  have hfun : ∀ x : ℝ, stepDiffDensity ρa ρb x t - ρb =
      (ρa - ρb) * erfcScaled ((2 * Real.sqrt t)⁻¹ * x) := fun x ↦ by
    simp [stepDiffDensity_apply, div_eq_inv_mul]
  simp_rw [hfun, integral_const_mul]
  rw [integral_comp_mul_left_Ioi erfcScaled 0 hs, mul_zero, integral_Ioi_erfcScaled]
  simp only [smul_eq_mul, inv_inv]; ring

/-- Average mass increase on $(0, \infty)$ relative to `stepInitProfile`: for $0 < t$,
$\int_0^\infty (\rho(x, t) - \rho(x, 0))\,\mathrm{d}x = (\rho_a - \rho_b)\sqrt{t / \pi}$. -/
theorem integral_Ioi_stepDiffDensity_sub_stepInitProfile (ρa ρb : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Set.Ioi (0 : ℝ), (stepDiffDensity ρa ρb x t - stepInitProfile ρa ρb x) =
      (ρa - ρb) * (Real.sqrt t / Real.sqrt Real.pi) := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [stepInitProfile_of_pos ρa ρb hx]]
  exact integral_Ioi_stepDiffDensity_sub ρa ρb ht

/-- Average instantaneous current across the origin: for $0 < t$,
$\frac{\mathrm{d}}{\mathrm{d}t} \int_0^\infty (\rho(x, t) - \rho_b)\,\mathrm{d}x =
\frac{\rho_a - \rho_b}{2\sqrt{\pi t}}$, exhibiting the $t^{-1/2}$ diffusive current scaling. -/
theorem hasDerivAt_integral_Ioi_stepDiffDensity_sub (ρa ρb : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), (stepDiffDensity ρa ρb x τ - ρb))
      ((ρa - ρb) / (2 * Real.sqrt (Real.pi * t))) t := by
  have heq : (fun τ : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), (stepDiffDensity ρa ρb x τ - ρb)) =ᶠ[𝓝 t]
      fun τ : ℝ ↦ (ρa - ρb) / Real.sqrt Real.pi * Real.sqrt τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [integral_Ioi_stepDiffDensity_sub ρa ρb hτ]
    ring
  have hd : HasDerivAt (fun τ : ℝ ↦ (ρa - ρb) / Real.sqrt Real.pi * Real.sqrt τ)
      ((ρa - ρb) / Real.sqrt Real.pi * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt ht.ne').const_mul ((ρa - ρb) / Real.sqrt Real.pi)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp

/-! ### 2. Conservation identity for integrated current across the origin -/

/-- Conservation identity on the positive half-line: if $\rho, j : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ satisfy $\partial_\tau \rho(x, \tau) = -\partial_x j(x, \tau)$ for $x > 0$ and
$\tau \in (0, t]$, with $\tau \mapsto \rho(x, \tau)$ continuous on $[0, t]$, $j(x, \tau) \to 0$
as $x \to +\infty$, and $\partial_x j$ integrable on $(0, \infty) \times (0, t]$, then the
integrated current across the origin equals the mass increase on $(0, \infty)$:
$\int_0^t j(0, \tau)\,\mathrm{d}\tau = \int_0^\infty (\rho(x, t) - \rho(x, 0))\,\mathrm{d}x$. -/
theorem integral_current_origin_eq_integral_Ioi_sub {ρ j : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hρ_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousOn (fun τ ↦ ρ x τ) (Set.Icc 0 t))
    (hj_diff : ∀ τ ∈ Set.Ioc 0 t, ∀ x ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun ξ ↦ j ξ τ) x)
    (hcons : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ τ ∈ Set.Ioc 0 t,
      HasDerivAt (fun s ↦ ρ x s) (-deriv (fun ξ ↦ j ξ τ) x) τ)
    (hj_decay : ∀ τ ∈ Set.Ioc 0 t, Tendsto (fun x ↦ j x τ) atTop (𝓝 0))
    (hint : Integrable (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ j ξ p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 t)))) :
    ∫ τ in (0 : ℝ)..t, j 0 τ = ∫ x in Set.Ioi (0 : ℝ), (ρ x t - ρ x 0) := by
  let μX : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μT : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let G : ℝ → ℝ → ℝ := fun x τ ↦ -deriv (fun ξ ↦ j ξ τ) x
  have hintG : Integrable (Function.uncurry G) (μX.prod μT) := hint.neg
  have hswap := MeasureTheory.integral_integral_swap hintG
  have hlhs : ∫ x, (∫ τ, G x τ ∂μT) ∂μX = ∫ x in Set.Ioi (0 : ℝ), (ρ x t - ρ x 0) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hintG.prod_right_ae] with x hx hx_int
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hρ_cont x hx)
      (fun τ hτ ↦ hcons x hx τ ⟨hτ.1, hτ.2.le⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hx_int)
  have hrhs : ∫ τ, (∫ x, G x τ ∂μX) ∂μT = ∫ τ in (0 : ℝ)..t, j 0 τ := by
    rw [intervalIntegral.integral_of_le ht]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hint.prod_left_ae] with τ hτ hτ_int
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := (0 : ℝ))
      (fun x hx ↦ (hj_diff τ hτ x hx).hasDerivAt) hτ_int (hj_decay τ hτ)
    dsimp [G, μX]
    rw [integral_neg, hftc]
    ring
  linarith

/-- Equivalence between the integrated-current constraint $\int_0^t j(0, \tau)\,\mathrm{d}\tau =
q\sqrt{t}$ and the final-time half-line mass condition
$\int_0^\infty (\rho(x, t) - \rho(x, 0))\,\mathrm{d}x = q\sqrt{t}$ under local conservation
$\partial_\tau \rho = -\partial_x j$ and vanishing flux at $+\infty$. -/
theorem integral_current_origin_eq_mul_sqrt_iff {ρ j : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (q : ℝ)
    (hρ_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousOn (fun τ ↦ ρ x τ) (Set.Icc 0 t))
    (hj_diff : ∀ τ ∈ Set.Ioc 0 t, ∀ x ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun ξ ↦ j ξ τ) x)
    (hcons : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ τ ∈ Set.Ioc 0 t,
      HasDerivAt (fun s ↦ ρ x s) (-deriv (fun ξ ↦ j ξ τ) x) τ)
    (hj_decay : ∀ τ ∈ Set.Ioc 0 t, Tendsto (fun x ↦ j x τ) atTop (𝓝 0))
    (hint : Integrable (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ j ξ p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 t)))) :
    ∫ τ in (0 : ℝ)..t, j 0 τ = q * Real.sqrt t ↔
      ∫ x in Set.Ioi (0 : ℝ), (ρ x t - ρ x 0) = q * Real.sqrt t := by
  rw [integral_current_origin_eq_integral_Ioi_sub ht hρ_cont hj_diff hcons hj_decay hint]

/-- Macroscopic Fickian diffusive current $j(x, t) = -\partial_x \rho(x, t)$ associated with
`stepDiffDensity` for unit diffusivity:
$j(x, t) = \frac{\rho_a - \rho_b}{2\sqrt{\pi t}} e^{-x^2 / (4t)}$. -/
def stepDiffCurrent (ρa ρb x t : ℝ) : ℝ :=
  (ρa - ρb) / (2 * Real.sqrt (Real.pi * t)) * Real.exp (-x ^ 2 / (4 * t))

/-- Definitional function equality for `stepDiffCurrent`. -/
theorem stepDiffCurrent_def :
    stepDiffCurrent = fun ρa ρb x t : ℝ ↦
      (ρa - ρb) / (2 * Real.sqrt (Real.pi * t)) * Real.exp (-x ^ 2 / (4 * t)) := rfl

@[simp, grind =]
theorem stepDiffCurrent_apply (ρa ρb x t : ℝ) :
    stepDiffCurrent ρa ρb x t =
      (ρa - ρb) / (2 * Real.sqrt (Real.pi * t)) * Real.exp (-x ^ 2 / (4 * t)) := rfl

/-- Fick's law $j(x, t) = -\partial_x \rho(x, t)$ relating `stepDiffCurrent` and
`stepDiffDensity` for $0 < t$. -/
theorem stepDiffCurrent_eq_neg_deriv_x (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    stepDiffCurrent ρa ρb x t = -deriv (fun ξ : ℝ ↦ stepDiffDensity ρa ρb ξ t) x := by
  rw [(hasDerivAt_stepDiffDensity_x ρa ρb x ht).deriv, stepDiffCurrent_apply,
    Real.sqrt_mul Real.pi_pos.le]
  ring

/-- Spatial derivative of `stepDiffCurrent` for $0 < t$. -/
theorem hasDerivAt_stepDiffCurrent_x (ρa ρb x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ : ℝ ↦ stepDiffCurrent ρa ρb ξ t)
      (-(ρa - ρb) * x / (4 * Real.sqrt Real.pi * t * Real.sqrt t) *
        Real.exp (-x ^ 2 / (4 * t))) x := by
  have hquad : HasDerivAt (fun ξ : ℝ ↦ -ξ ^ 2 / (4 * t)) (-x / (2 * t)) x :=
    (((hasDerivAt_pow 2 x).neg).div_const (4 * t)).congr_deriv (by ring)
  refine (hquad.exp.const_mul ((ρa - ρb) / (2 * Real.sqrt (Real.pi * t)))).congr_deriv ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  field_simp [ht.ne']; ring

/-- Direct instantiation of `integral_current_origin_eq_integral_Ioi_sub` on the discontinuous
step-initial-condition heat evolution, confirming that $\int_0^t j(0, \tau)\,\mathrm{d}\tau =
(\rho_a - \rho_b)\sqrt{t / \pi}$. -/
theorem integral_stepDiffCurrent_origin (ρa ρb : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, stepDiffCurrent ρa ρb 0 τ =
      (ρa - ρb) * (Real.sqrt t / Real.sqrt Real.pi) := by
  let ρ : ℝ → ℝ → ℝ := fun x τ ↦
    if 0 < τ then stepDiffDensity ρa ρb x τ else stepInitProfile ρa ρb x
  have hρ_cont : ∀ x ∈ Set.Ioi (0 : ℝ), ContinuousOn (fun τ ↦ ρ x τ) (Set.Icc 0 t) := by
    intro x hx τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Set.Icc_subset_Ici_self
      have hlim : Tendsto (fun s : ℝ ↦ stepDiffDensity ρa ρb x s) (𝓝[>] 0) (𝓝 (ρ x 0)) := by
        simpa [ρ, stepInitProfile_of_pos ρa ρb hx] using tendsto_stepDiffDensity_pos_nhdsGT_zero hx
      exact hlim.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ by
        have hs' : 0 < s := hs
        simp [ρ, hs'])
    · refine ContinuousAt.continuousWithinAt ?_
      refine (hasDerivAt_stepDiffDensity_t ρa ρb x hτ_pos).continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hτ_pos] with s hs
      have hs' : 0 < s := hs
      simp [ρ, hs']
  have hj_diff : ∀ τ ∈ Set.Ioc 0 t, ∀ x ∈ Set.Ici (0 : ℝ),
      DifferentiableAt ℝ (fun ξ ↦ stepDiffCurrent ρa ρb ξ τ) x :=
    fun τ hτ x _ ↦ (hasDerivAt_stepDiffCurrent_x ρa ρb x hτ.1).differentiableAt
  have hcons : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ τ ∈ Set.Ioc 0 t,
      HasDerivAt (fun s ↦ ρ x s) (-deriv (fun ξ ↦ stepDiffCurrent ρa ρb ξ τ) x) τ := by
    intro x _ τ hτ
    rw [(hasDerivAt_stepDiffCurrent_x ρa ρb x hτ.1).deriv]
    refine ((hasDerivAt_stepDiffDensity_t ρa ρb x hτ.1).congr_deriv ?_).congr_of_eventuallyEq ?_
    · ring
    · filter_upwards [Ioi_mem_nhds hτ.1] with s hs
      have hs' : 0 < s := hs
      simp [ρ, hs']
  have hj_decay : ∀ τ ∈ Set.Ioc 0 t,
      Tendsto (fun x ↦ stepDiffCurrent ρa ρb x τ) atTop (𝓝 0) := by
    intro τ hτ
    have hτ0 : 0 < 4 * τ := by linarith [hτ.1]
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (4 * τ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
          (neg_neg_of_pos (inv_pos.mpr hτ0))).congr fun x ↦ by ring)
    simpa [stepDiffCurrent_apply] using
      hexp.const_mul ((ρa - ρb) / (2 * Real.sqrt (Real.pi * τ)))
  have hint : Integrable (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ stepDiffCurrent ρa ρb ξ p.2) p.1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 t))) := by
    let μp := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 t))
    let F : ℝ × ℝ → ℝ := fun p ↦ -(ρa - ρb) * p.1 /
      (4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2) * Real.exp (-p.1 ^ 2 / (4 * p.2))
    have hF_ae : (fun p : ℝ × ℝ ↦ deriv (fun ξ ↦ stepDiffCurrent ρa ρb ξ p.2) p.1) =ᵐ[μp] F := by
      dsimp only [μp]
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      exact (hasDerivAt_stepDiffCurrent_x ρa ρb p.1 hp.2.1).deriv
    refine Integrable.congr ?_ hF_ae.symm
    have hF_meas : AEStronglyMeasurable F
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc 0 t))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioc)
      intro p hp
      have hp2 : p.2 ≠ 0 := hp.2.1.ne'
      have hden : 4 * Real.sqrt Real.pi * p.2 * Real.sqrt p.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by positivity) hp2) (Real.sqrt_pos.mpr hp.2.1).ne'
      have hden2 : 4 * p.2 ≠ 0 := mul_ne_zero (by norm_num) hp2
      exact (((continuousAt_const.mul continuousAt_fst).div
        (((continuousAt_const.mul continuousAt_snd).mul
          (Real.continuous_sqrt.continuousAt.comp continuousAt_snd))) hden).mul
        (Real.continuous_exp.continuousAt.comp
          (((continuousAt_fst.pow 2).neg).div (continuousAt_const.mul continuousAt_snd)
            hden2))).continuousWithinAt
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ0 : 0 < (4 * τ)⁻¹ := inv_pos.mpr (by linarith [hτ.1])
      have hbase := (integrable_mul_exp_neg_mul_sq (b := (4 * τ)⁻¹) hτ0).const_mul
        (-(ρa - ρb) / (4 * Real.sqrt Real.pi * τ * Real.sqrt τ))
      refine hbase.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp [F]
      rw [show -(4 * τ)⁻¹ * x ^ 2 = -x ^ 2 / (4 * τ) by ring]
      ring
    · have hrpow : IntegrableOn (fun τ : ℝ ↦
          |ρa - ρb| / (2 * Real.sqrt Real.pi) * τ ^ (-1 / 2 : ℝ)) (Set.Ioc 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -1 / 2)
            (by norm_num)).const_mul (|ρa - ρb| / (2 * Real.sqrt Real.pi))))
      refine hrpow.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
      have hτ_pos : 0 < τ := hτ.1
      have hgauss : ∫ x in Set.Ioi (0 : ℝ),
          x / (2 * τ) * Real.exp (-x ^ 2 / (4 * τ)) = 1 := by
        have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun z : ℝ ↦ -Real.exp (-z ^ 2 / (4 * τ)))
            (x / (2 * τ) * Real.exp (-x ^ 2 / (4 * τ))) x := fun x _ ↦ by
          have hq : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (4 * τ)) (-x / (2 * τ)) x :=
            (((hasDerivAt_pow 2 x).neg).div_const (4 * τ)).congr_deriv (by ring)
          exact hq.exp.neg.congr_deriv (by ring)
        have hi : IntegrableOn (fun x : ℝ ↦ x / (2 * τ) * Real.exp (-x ^ 2 / (4 * τ)))
            (Set.Ioi 0) := by
          have h0 := (integrable_mul_exp_neg_mul_sq (b := (4 * τ)⁻¹) (by positivity)).const_mul
            ((2 * τ)⁻¹)
          refine h0.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
          dsimp
          rw [show -(4 * τ)⁻¹ * x ^ 2 = -x ^ 2 / (4 * τ) by ring]
          ring
        have hl : Tendsto (fun z : ℝ ↦ -Real.exp (-z ^ 2 / (4 * τ))) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
              (neg_neg_of_pos (inv_pos.mpr (by positivity : 0 < 4 * τ)))).congr
              fun z ↦ by ring)).neg
        simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
      have hnorm : Set.EqOn (fun x : ℝ ↦ ‖F (x, τ)‖)
          (fun x : ℝ ↦ |ρa - ρb| / (2 * Real.sqrt Real.pi * Real.sqrt τ) *
            (x / (2 * τ) * Real.exp (-x ^ 2 / (4 * τ)))) (Set.Ioi 0) := by
        intro x hx
        have hx_pos : 0 < x := hx
        dsimp only
        rw [Real.norm_eq_abs]
        dsimp [F]
        rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos hx_pos,
          abs_of_pos (by positivity : 0 < 4 * Real.sqrt Real.pi * τ * Real.sqrt τ),
          abs_of_pos (Real.exp_pos _)]
        field_simp [hτ_pos.ne']; ring
      dsimp only
      rw [setIntegral_congr_fun measurableSet_Ioi hnorm, integral_const_mul, hgauss, mul_one,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hτ_pos.le, ← Real.sqrt_eq_rpow]
      field_simp [hτ_pos.ne']
  rw [integral_current_origin_eq_integral_Ioi_sub ht.le hρ_cont hj_diff hcons hj_decay hint]
  have hcongr : Set.EqOn (fun x : ℝ ↦ ρ x t - ρ x 0)
      (fun x : ℝ ↦ stepDiffDensity ρa ρb x t - stepInitProfile ρa ρb x) (Set.Ioi 0) := by
    intro x _; simp [ρ, ht]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_stepDiffDensity_sub_stepInitProfile ρa ρb ht]

end

end Papers.arxiv_2505_15618
