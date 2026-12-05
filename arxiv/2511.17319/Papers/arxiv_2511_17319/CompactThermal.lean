module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp

/-!
# Compact Thermal Model for 2.5D-IC Chiplet Placement

Self-contained Lean 4 formalization of the analytical compact thermal model from Section III.B of
Wang–Zhu–Jia–Lin–Wang–Huang (*ATMPlace*, `Doc/algo.tex`,
lines 11–76).

## Main declarations

* **Gaussian Laplace identity**:
  - `ChipletPlacement.inv_eq_two_div_sqrt_pi_mul_integral_exp_neg_sq`
  - `ChipletPlacement.inv_norm_sub_eq_gaussian_integral`
* **1D Gaussian rectangle kernel**:
  - `ChipletPlacement.thermalKernel1D`, `ChipletPlacement.integral_exp_neg_sq_eq_thermalKernel1D`,
    `ChipletPlacement.thermalKernel1D_symm`, `ChipletPlacement.thermalKernel1D_pos`,
    `ChipletPlacement.thermalKernel1D_le_center`, `ChipletPlacement.thermalKernel1D_le_width`
* **Ciftja auxiliary integral and closed-form evaluation**:
  - `ChipletPlacement.ciftjaIntegral`, `ChipletPlacement.ciftjaClosedForm`
  - `ChipletPlacement.integral_exp_div_mul_erf_eq_log`
  - `ChipletPlacement.hasDerivAt_ciftjaIntegral_b`,
    `ChipletPlacement.hasDerivAt_ciftjaClosedForm_b`,
    `ChipletPlacement.hasDerivAt_ciftjaClosedForm_c`
  - `ChipletPlacement.ciftjaIntegral_eq_ciftjaClosedForm`
  - `ChipletPlacement.ciftjaClosedForm_comm`, `ChipletPlacement.ciftjaClosedForm_neg_b`,
    `ChipletPlacement.ciftjaClosedForm_neg_c`, `ChipletPlacement.ciftjaClosedForm_zero_b`,
    `ChipletPlacement.ciftjaClosedForm_zero_c`
* **2D integral reduction and duplicate `u⁻²` factor non-integrability**:
  - `ChipletPlacement.two_div_sqrt_pi_mul_integral_thermalKernel1D_eq_four_ciftja`
  - `ChipletPlacement.not_integrableOn_div_sq_thermalKernel1D_prod`
* **Final compact thermal model**:
  - `ChipletPlacement.compactChipletThermal`, `ChipletPlacement.compactThermalField`
  - `ChipletPlacement.compactChipletThermal_symm_x`,
    `ChipletPlacement.compactChipletThermal_symm_y`,
    `ChipletPlacement.compactChipletThermal_pos`,
    `ChipletPlacement.compactChipletThermal_le_center`,
    `ChipletPlacement.compactChipletThermal_le_bound`,
    `ChipletPlacement.compactChipletThermal_strictAnti_x`
  - `ChipletPlacement.differentiable_compactThermalField_xi`,
    `ChipletPlacement.differentiable_compactThermalField_yi`

## Source correspondence

* `Doc/algo.tex` lines 30–32: Gaussian integral identity for
  `‖r - r'‖⁻¹` (`inv_norm_sub_eq_gaussian_integral`).
* `Doc/algo.tex` lines 40–43: 1D kernel `K(u, x, x_i, w_i)` evaluating the interval Gaussian
  integral (`thermalKernel1D`, `integral_exp_neg_sq_eq_thermalKernel1D`).
* `Doc/algo.tex` lines 50–63: Ciftja auxiliary function `F(a, b, c)` and
  its closed-form evaluation proved via Feynman differentiation under the integral sign
  (`ciftjaIntegral_eq_ciftjaClosedForm`).
* `Doc/algo.tex` lines 64–72: anisotropic length-normalized compact
  thermal model `T_c(x, y)` for a finite set of chiplets, with symmetry, positivity, center-peak
  bound, and differentiability in chiplet coordinates `(x_i, y_i)`.
  Note: the 3D heat-conduction PDE, Poisson reduction, 3D free-space Green's kernel,
  multi-chiplet box integral, and
  3D/2D Fubini + slab mean-value reduction are formalized in `ThermalPDE.lean`.

## Formalization Notes

* `Doc/algo.tex` line 47 displays `(√π t_i / 2) * ∫_0^∞ (exp(-u^2 a^2) / u^2) K(u, x, x_i, w_i)
  K(u, y, y_i, h_i) du`. Since each `K` already contains a factor `√π / (2 u)`, the combined
  prefactor `(2 / √π) * t_i` from `\eqref{eq:u_integral}` produces `(√π t_i / 2) / u^2` times the
  error-function factors alone; retaining `K * K` alongside `/ u^2` yields a `u^-4` integrand
  behaving like `w_i h_i / u^2` as `u → 0⁺`, which is not integrable on `(0, ∞)` when
  `w_i, h_i > 0` (`not_integrableOn_div_sq_thermalKernel1D_prod`).
* Minor typographical notation slips in `Doc/algo.tex`: line 34 omits `∫_{Ω_i}` on the left-hand
  side of `\eqref{eq:u_integral}`, and line 42 writes `w_i'` in place of `w_i`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace ChipletPlacement

/-! ### Helper estimates for Gaussians and the error function -/

private lemma abs_erf_le_two_div_sqrt_pi_mul_abs (y : ℝ) :
    |TauCeti.Real.erf y| ≤ (2 / √Real.pi) * |y| := by
  have hnonneg : ∀ z : ℝ, 0 ≤ z → TauCeti.Real.erf z ≤ (2 / √Real.pi) * z := by
    intro z hz
    rw [TauCeti.Real.erf_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)
        ≤ ∫ _ in (0 : ℝ)..z, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hz
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            intervalIntegrable_const fun t _ => Real.exp_le_one_iff.mpr (by nlinarith)
      _ = z := by simp
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg (TauCeti.Real.erf_nonneg hy), abs_of_nonneg hy]
    exact hnonneg y hy
  · rw [← abs_neg (TauCeti.Real.erf y), ← TauCeti.Real.erf_neg,
      abs_of_nonneg (TauCeti.Real.erf_nonneg (neg_nonneg.mpr hy.le)),
      abs_of_neg hy]
    exact hnonneg (-y) (neg_nonneg.mpr hy.le)

private lemma integrableOn_exp_neg_sq_Ioi {a : ℝ} (ha : a ≠ 0) :
    IntegrableOn (fun x : ℝ => Real.exp (-(a ^ 2 * x ^ 2))) (Ioi 0) := by
  have h : Integrable (fun x : ℝ => Real.exp (-(a ^ 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (sq_pos_of_ne_zero ha)
  exact h.integrableOn.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi

private lemma integrableOn_exp_div_mul_erf {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    IntegrableOn
      (fun x : ℝ => (Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) / x) * TauCeti.Real.erf (c * x))
      (Ioi 0) := by
  refine ((integrableOn_exp_neg_sq_Ioi ha).const_mul ((2 / √Real.pi) * |c|)).mono' ?_ ?_
  · have h1 : Measurable (fun x : ℝ => Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) / x) :=
      (Continuous.measurable (by fun_prop)).div measurable_id
    have h2 : Measurable (fun x : ℝ => TauCeti.Real.erf (c * x)) :=
      TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
    exact (h1.mul h2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hx]
    have hexp : Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) ≤ Real.exp (-(a ^ 2 * x ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg b, sq_nonneg x])
    have herf : |TauCeti.Real.erf (c * x)| ≤ (2 / √Real.pi) * |c| * x := by
      simpa [abs_mul, abs_of_pos hx, mul_assoc] using
        abs_erf_le_two_div_sqrt_pi_mul_abs (c * x)
    calc (Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) / x) * |TauCeti.Real.erf (c * x)|
        ≤ (Real.exp (-(a ^ 2 * x ^ 2)) / x) * ((2 / √Real.pi) * |c| * x) := by
          gcongr
      _ = (2 / √Real.pi) * |c| * Real.exp (-(a ^ 2 * x ^ 2)) := by
          field_simp [hx.ne']

private lemma integrableOn_ciftjaIntegrand {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    IntegrableOn
      (fun x : ℝ =>
        (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) *
          TauCeti.Real.erf (b * x) * TauCeti.Real.erf (c * x))
      (Ioi 0) := by
  refine ((integrableOn_exp_neg_sq_Ioi ha).const_mul ((4 / Real.pi) * |b| * |c|)).mono' ?_ ?_
  · have h1 : Measurable (fun x : ℝ => Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) :=
      (Continuous.measurable (by fun_prop)).div (measurable_id.pow_const 2)
    have h2 : Measurable (fun x : ℝ => TauCeti.Real.erf (b * x)) :=
      TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
    have h3 : Measurable (fun x : ℝ => TauCeti.Real.erf (c * x)) :=
      TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
    exact ((h1.mul h2).mul h3).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (sq_pos_of_pos hx)]
    have herfb : |TauCeti.Real.erf (b * x)| ≤ (2 / √Real.pi) * |b| * x := by
      simpa [abs_mul, abs_of_pos hx, mul_assoc] using
        abs_erf_le_two_div_sqrt_pi_mul_abs (b * x)
    have herfc : |TauCeti.Real.erf (c * x)| ≤ (2 / √Real.pi) * |c| * x := by
      simpa [abs_mul, abs_of_pos hx, mul_assoc] using
        abs_erf_le_two_div_sqrt_pi_mul_abs (c * x)
    calc (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) *
          |TauCeti.Real.erf (b * x)| * |TauCeti.Real.erf (c * x)|
        ≤ (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) *
            ((2 / √Real.pi) * |b| * x) * ((2 / √Real.pi) * |c| * x) := by
          gcongr
      _ = (4 / Real.pi) * |b| * |c| * Real.exp (-(a ^ 2 * x ^ 2)) := by
          have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          field_simp [hx.ne']
          rw [hsq]
          ring

private lemma add_sqrt_add_sq_pos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 < t + Real.sqrt (s + t ^ 2) := by
  have hlt : |t| < Real.sqrt (s + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  linarith [neg_le_abs t]

/-! ### 1. Gaussian Laplace identity -/

/-- The Gaussian Laplace identity for positive real scalars:
`r⁻¹ = (2 / √π) * ∫ u in Ioi 0, exp (-(u ^ 2 * r ^ 2))` for `0 < r`. -/
theorem inv_eq_two_div_sqrt_pi_mul_integral_exp_neg_sq {r : ℝ} (hr : 0 < r) :
    r⁻¹ = (2 / √Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2 * r ^ 2)) := by
  have heq :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2 * r ^ 2))) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 2) * u ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring_nf
  rw [heq, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
  have hπ : √Real.pi ≠ 0 := by positivity
  field_simp

/-- The 3D Coulomb–Gaussian Laplace identity: for distinct points `r ≠ r'` in `ℝ³`,
`‖r - r'‖⁻¹ = (2 / √π) * ∫ u in Ioi 0, exp (-(u ^ 2 * ‖r - r'‖ ^ 2))`. -/
theorem inv_norm_sub_eq_gaussian_integral {r r' : EuclideanSpace ℝ (Fin 3)} (h : r ≠ r') :
    ‖r - r'‖⁻¹ =
      (2 / √Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2 * ‖r - r'‖ ^ 2)) :=
  inv_eq_two_div_sqrt_pi_mul_integral_exp_neg_sq (norm_sub_pos_iff.mpr h)

/-! ### 2. 1D Gaussian rectangle kernel `K` -/

/-- The 1D Gaussian rectangle kernel
`K(u, x, x_i, w) = (√π / (2 * u)) *`
`(erf (u * (w / 2 - (x - x_i))) + erf (u * (w / 2 + (x - x_i))))`. -/
noncomputable def thermalKernel1D (u x xi w : ℝ) : ℝ :=
  (√Real.pi / (2 * u)) *
    (TauCeti.Real.erf (u * (w / 2 - (x - xi))) + TauCeti.Real.erf (u * (w / 2 + (x - xi))))

/-- Unfolding lemma for `ChipletPlacement.thermalKernel1D`. -/
theorem thermalKernel1D_def (u x xi w : ℝ) :
    thermalKernel1D u x xi w =
      (√Real.pi / (2 * u)) *
        (TauCeti.Real.erf (u * (w / 2 - (x - xi))) +
          TauCeti.Real.erf (u * (w / 2 + (x - xi)))) :=
  rfl

/-- `thermalKernel1D` vanishes at zero width `w = 0`. -/
@[simp]
theorem thermalKernel1D_zero_width (u x xi : ℝ) : thermalKernel1D u x xi 0 = 0 := by
  rw [thermalKernel1D_def]
  have h1 : u * (0 / 2 - (x - xi)) = -(u * (0 / 2 + (x - xi))) := by ring
  rw [h1, TauCeti.Real.erf_neg, neg_add_cancel, mul_zero]

/-- Reflection symmetry of `thermalKernel1D` about the chiplet center `xi`. -/
theorem thermalKernel1D_symm (u x xi w : ℝ) :
    thermalKernel1D u (2 * xi - x) xi w = thermalKernel1D u x xi w := by
  rw [thermalKernel1D_def, thermalKernel1D_def]
  have h1 : w / 2 - (2 * xi - x - xi) = w / 2 + (x - xi) := by ring
  have h2 : w / 2 + (2 * xi - x - xi) = w / 2 - (x - xi) := by ring
  rw [h1, h2, add_comm]

/-- Argument-swap symmetry `K(u, x_i, x, w) = K(u, x, x_i, w)` of `thermalKernel1D`. -/
theorem thermalKernel1D_swap (u x xi w : ℝ) :
    thermalKernel1D u xi x w = thermalKernel1D u x xi w := by
  rw [thermalKernel1D_def, thermalKernel1D_def]
  have h1 : w / 2 - (xi - x) = w / 2 + (x - xi) := by ring
  have h2 : w / 2 + (xi - x) = w / 2 - (x - xi) := by ring
  rw [h1, h2, add_comm]

/-- Closed-form evaluation of the 1D Gaussian integral over `[x_i - w / 2, x_i + w / 2]` in terms
of `thermalKernel1D` for `0 < u`. -/
theorem integral_exp_neg_sq_eq_thermalKernel1D {u x xi w : ℝ} (hu : 0 < u) :
    ∫ x' in (xi - w / 2)..(xi + w / 2), Real.exp (-(u ^ 2 * (x - x') ^ 2)) =
      thermalKernel1D u x xi w := by
  have hcongr :
      (∫ x' in (xi - w / 2)..(xi + w / 2), Real.exp (-(u ^ 2 * (x - x') ^ 2))) =
        ∫ x' in (xi - w / 2)..(xi + w / 2), Real.exp (-(u * x - u * x') ^ 2) := by
    refine intervalIntegral.integral_congr fun x' _ => ?_
    ring_nf
  rw [hcongr, intervalIntegral.integral_comp_sub_mul (fun t => Real.exp (-t ^ 2)) hu.ne' (u * x)]
  set A := u * (w / 2 - (x - xi))
  set B := u * (w / 2 + (x - xi))
  have hA : u * x - u * (xi + w / 2) = -A := by dsimp [A]; ring
  have hB : u * x - u * (xi - w / 2) = B := by dsimp [B]; ring
  rw [hA, hB]
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume (-A) 0 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 B :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : (∫ t in (-A)..0, Real.exp (-t ^ 2)) = ∫ t in (0 : ℝ)..A, Real.exp (-t ^ 2) := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := A)
      (fun t : ℝ => Real.exp (-t ^ 2))
    simpa only [neg_sq, neg_zero] using hc.symm
  have herf : ∀ z : ℝ,
      (∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)) = (√Real.pi / 2) * TauCeti.Real.erf z := by
    intro z
    rw [TauCeti.Real.erf_def]
    have hπ : √Real.pi ≠ 0 := by positivity
    field_simp
  have hscale :
      u⁻¹ * ((√Real.pi / 2) * TauCeti.Real.erf A + (√Real.pi / 2) * TauCeti.Real.erf B) =
        (√Real.pi / (2 * u)) * (TauCeti.Real.erf A + TauCeti.Real.erf B) := by ring
  rw [hneg, herf A, herf B, smul_eq_mul, thermalKernel1D_def, hscale]

/-- Positivity of `thermalKernel1D` for `0 < u` and `0 < w`. -/
theorem thermalKernel1D_pos {u x xi w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    0 < thermalKernel1D u x xi w := by
  rw [← integral_exp_neg_sq_eq_thermalKernel1D hu]
  refine intervalIntegral.integral_pos (by linarith)
    (Continuous.continuousOn (by fun_prop)) (fun _ _ => (Real.exp_pos _).le) ?_
  exact ⟨xi, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩

/-- Nonnegativity of `thermalKernel1D` for `0 < u` and `0 ≤ w`. -/
theorem thermalKernel1D_nonneg {u x xi w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    0 ≤ thermalKernel1D u x xi w := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp
  · exact (thermalKernel1D_pos hu hw_pos).le

private lemma thermalKernel1D_antitoneOn {u xi w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    AntitoneOn (fun d : ℝ => thermalKernel1D u (xi + d) xi w) (Ici 0) := by
  let f : ℝ → ℝ := fun d => thermalKernel1D u (xi + d) xi w
  let f' : ℝ → ℝ := fun d =>
    Real.exp (-(u * (w / 2 + d)) ^ 2) - Real.exp (-(u * (w / 2 - d)) ^ 2)
  have hderiv : ∀ d : ℝ, HasDerivAt f (f' d) d := by
    intro d
    have h1 : HasDerivAt (fun t : ℝ => u * (w / 2 - (xi + t - xi))) (-u) d := by
      have hd : HasDerivAt (fun t : ℝ => w / 2 - (xi + t - xi)) (-1) d := by
        simpa using ((hasDerivAt_id d).const_add xi |>.sub_const xi).const_sub (w / 2)
      simpa using hd.const_mul u
    have h2 : HasDerivAt (fun t : ℝ => u * (w / 2 + (xi + t - xi))) u d := by
      have hd : HasDerivAt (fun t : ℝ => w / 2 + (xi + t - xi)) 1 d := by
        simpa using ((hasDerivAt_id d).const_add xi |>.sub_const xi).const_add (w / 2)
      simpa using hd.const_mul u
    have he1 := (TauCeti.Real.hasDerivAt_erf (u * (w / 2 - (xi + d - xi)))).comp d h1
    have he2 := (TauCeti.Real.hasDerivAt_erf (u * (w / 2 + (xi + d - xi)))).comp d h2
    have hsum := (he1.add he2).const_mul (√Real.pi / (2 * u))
    convert hsum using 1
    · ext t; simp [f, thermalKernel1D_def]
    · dsimp [f']
      have hπ : √Real.pi ≠ 0 := by positivity
      have hsub1 : w / 2 - (xi + d - xi) = w / 2 - d := by ring
      have hadd1 : w / 2 + (xi + d - xi) = w / 2 + d := by ring
      rw [hsub1, hadd1]
      field_simp [hu.ne']
      ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun d =>
      (hderiv d).continuousAt))
    (fun d _ => (hderiv d).hasDerivWithinAt) fun d hd => ?_
  have hd0 : 0 ≤ d := mem_interior_iff_mem_nhds.mp hd |> mem_of_mem_nhds
  dsimp [f']
  rw [sub_nonpos, Real.exp_le_exp, neg_le_neg_iff, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg u)

/-- Peak-at-center inequality: for `0 < u` and `0 ≤ w`, `thermalKernel1D u x xi w` achieves its
maximum at the chiplet center `x = xi`. -/
theorem thermalKernel1D_le_center {u x xi w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    thermalKernel1D u x xi w ≤ thermalKernel1D u xi xi w := by
  have hant := thermalKernel1D_antitoneOn (xi := xi) hu hw
  rcases le_or_gt 0 (x - xi) with hx | hx
  · have h := hant (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simpa only [add_zero, add_sub_cancel] using h
  · have hneg : 0 ≤ xi - x := by linarith
    have h := hant (mem_Ici.mpr le_rfl) (mem_Ici.mpr hneg) hneg
    have hsym : thermalKernel1D u (xi + (xi - x)) xi w = thermalKernel1D u x xi w := by
      rw [show xi + (xi - x) = 2 * xi - x by ring, thermalKernel1D_symm]
    simpa only [add_zero, hsym] using h

/-- Width bound: for `0 < u` and `0 ≤ w`, `thermalKernel1D u x xi w ≤ w`. -/
theorem thermalKernel1D_le_width {u x xi w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) :
    thermalKernel1D u x xi w ≤ w := by
  rw [← integral_exp_neg_sq_eq_thermalKernel1D hu]
  calc ∫ x' in (xi - w / 2)..(xi + w / 2), Real.exp (-(u ^ 2 * (x - x') ^ 2))
      ≤ ∫ _ in (xi - w / 2)..(xi + w / 2), (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
          fun t _ => Real.exp_le_one_iff.mpr (by nlinarith)
    _ = w := by simp

/-! ### 3. Ciftja auxiliary integral `F(a, b, c)` and closed-form theorem -/

/-- The Ciftja auxiliary integral
`F(a, b, c) = ∫ x in Ioi 0, (exp (-(a ^ 2 * x ^ 2)) / x ^ 2) * erf (b * x) * erf (c * x)`. -/
noncomputable def ciftjaIntegral (a b c : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) * TauCeti.Real.erf (b * x) * TauCeti.Real.erf (c * x)

/-- Unfolding lemma for `ChipletPlacement.ciftjaIntegral`. -/
theorem ciftjaIntegral_def (a b c : ℝ) :
    ciftjaIntegral a b c =
      ∫ x in Set.Ioi (0 : ℝ),
        (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) *
          TauCeti.Real.erf (b * x) * TauCeti.Real.erf (c * x) :=
  rfl

/-- Symmetry of `ciftjaIntegral` in its second and third arguments. -/
theorem ciftjaIntegral_comm (a b c : ℝ) : ciftjaIntegral a b c = ciftjaIntegral a c b := by
  rw [ciftjaIntegral_def, ciftjaIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring

/-- `ciftjaIntegral` vanishes when `b = 0`. -/
@[simp]
theorem ciftjaIntegral_zero_b (a c : ℝ) : ciftjaIntegral a 0 c = 0 := by
  simp [ciftjaIntegral_def]

/-- `ciftjaIntegral` vanishes when `c = 0`. -/
@[simp]
theorem ciftjaIntegral_zero_c (a b : ℝ) : ciftjaIntegral a b 0 = 0 := by
  simp [ciftjaIntegral_def]

/-- Oddness of `ciftjaIntegral` in `b`. -/
@[simp]
theorem ciftjaIntegral_neg_b (a b c : ℝ) : ciftjaIntegral a (-b) c = -ciftjaIntegral a b c := by
  rw [ciftjaIntegral_def, ciftjaIntegral_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [neg_mul, TauCeti.Real.erf_neg]
  ring

/-- Oddness of `ciftjaIntegral` in `c`. -/
@[simp]
theorem ciftjaIntegral_neg_c (a b c : ℝ) : ciftjaIntegral a b (-c) = -ciftjaIntegral a b c := by
  rw [ciftjaIntegral_comm, ciftjaIntegral_neg_b, ciftjaIntegral_comm]

/-- Closed-form expression for Ciftja's auxiliary function:
`(2 / √π) * (b * log ((c + Δ) / √(a^2 + b^2)) + c * log ((b + Δ) / √(a^2 + c^2)) -
  a * arctan (b * c / (a * Δ)))`, where `Δ = √(a^2 + b^2 + c^2)`. -/
noncomputable def ciftjaClosedForm (a b c : ℝ) : ℝ :=
  let Δ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  (2 / √Real.pi) *
    (b * Real.log ((c + Δ) / Real.sqrt (a ^ 2 + b ^ 2)) +
     c * Real.log ((b + Δ) / Real.sqrt (a ^ 2 + c ^ 2)) -
     a * Real.arctan (b * c / (a * Δ)))

/-- Unfolding lemma for `ChipletPlacement.ciftjaClosedForm`. -/
theorem ciftjaClosedForm_def (a b c : ℝ) :
    ciftjaClosedForm a b c =
      let Δ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
      (2 / √Real.pi) *
        (b * Real.log ((c + Δ) / Real.sqrt (a ^ 2 + b ^ 2)) +
         c * Real.log ((b + Δ) / Real.sqrt (a ^ 2 + c ^ 2)) -
         a * Real.arctan (b * c / (a * Δ))) :=
  rfl

/-- Symmetry of `ciftjaClosedForm` in its second and third arguments. -/
theorem ciftjaClosedForm_comm (a b c : ℝ) : ciftjaClosedForm a b c = ciftjaClosedForm a c b := by
  rw [ciftjaClosedForm_def, ciftjaClosedForm_def]
  dsimp only
  have h1 : a ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + c ^ 2 + b ^ 2 := by ring
  have h2 : b * c = c * b := mul_comm b c
  rw [h1, h2]
  ring

/-- `ciftjaClosedForm` vanishes when `b = 0`. -/
@[simp]
theorem ciftjaClosedForm_zero_b (a c : ℝ) : ciftjaClosedForm a 0 c = 0 := by
  rw [ciftjaClosedForm_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul,
    zero_div, Real.arctan_zero, mul_zero, sub_zero]
  by_cases h : Real.sqrt (a ^ 2 + c ^ 2) = 0
  · simp [h]
  · simp [div_self h]

/-- `ciftjaClosedForm` vanishes when `c = 0`. -/
@[simp]
theorem ciftjaClosedForm_zero_c (a b : ℝ) : ciftjaClosedForm a b 0 = 0 := by
  rw [ciftjaClosedForm_comm, ciftjaClosedForm_zero_b]

/-- Oddness of `ciftjaClosedForm` in `b`. -/
@[simp]
theorem ciftjaClosedForm_neg_b (a b c : ℝ) :
    ciftjaClosedForm a (-b) c = -ciftjaClosedForm a b c := by
  rw [ciftjaClosedForm_def, ciftjaClosedForm_def]
  dsimp only
  set Δ := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hΔ : Real.sqrt (a ^ 2 + (-b) ^ 2 + c ^ 2) = Δ := by rw [neg_sq]
  have hsqb : Real.sqrt (a ^ 2 + (-b) ^ 2) = Real.sqrt (a ^ 2 + b ^ 2) := by rw [neg_sq]
  have harc : Real.arctan ((-b) * c / (a * Δ)) = -Real.arctan (b * c / (a * Δ)) := by
    rw [show (-b) * c / (a * Δ) = -(b * c / (a * Δ)) by ring, Real.arctan_neg]
  have hlog :
      c * Real.log ((-b + Δ) / Real.sqrt (a ^ 2 + c ^ 2)) =
        -(c * Real.log ((b + Δ) / Real.sqrt (a ^ 2 + c ^ 2))) := by
    by_cases hS : a ^ 2 + c ^ 2 = 0
    · have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
      simp [hc0]
    · have hS_pos : 0 < a ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hS)
      have hΔ_eq : Δ = Real.sqrt (a ^ 2 + c ^ 2 + b ^ 2) := by
        dsimp [Δ]; rw [show a ^ 2 + b ^ 2 + c ^ 2 = a ^ 2 + c ^ 2 + b ^ 2 by ring]
      have hpos1 : 0 < -b + Δ := by
        rw [hΔ_eq, ← neg_sq b]
        exact add_sqrt_add_sq_pos hS_pos (-b)
      have hpos2 : 0 < b + Δ := by
        rw [hΔ_eq]
        exact add_sqrt_add_sq_pos hS_pos b
      have hden : Real.sqrt (a ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
      have hinv : (-b + Δ) / Real.sqrt (a ^ 2 + c ^ 2) =
          ((b + Δ) / Real.sqrt (a ^ 2 + c ^ 2))⁻¹ := by
        have hΔsq : Δ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
        have hsqrt_sq : Real.sqrt (a ^ 2 + c ^ 2) ^ 2 = a ^ 2 + c ^ 2 :=
          Real.sq_sqrt hS_pos.le
        field_simp [hden, hpos2.ne']
        nlinarith [hΔsq, hsqrt_sq]
      rw [hinv, Real.log_inv]
      ring
  rw [hΔ, hsqb, harc, hlog]
  ring

/-- Oddness of `ciftjaClosedForm` in `c`. -/
@[simp]
theorem ciftjaClosedForm_neg_c (a b c : ℝ) :
    ciftjaClosedForm a b (-c) = -ciftjaClosedForm a b c := by
  rw [ciftjaClosedForm_comm, ciftjaClosedForm_neg_b, ciftjaClosedForm_comm]

/-- Intermediate logarithmic integral: for `0 < a`,
`∫ x in Ioi 0, (exp (-((a^2 + b^2) * x^2)) / x) * erf (c * x) =
  log ((c + √(a^2 + b^2 + c^2)) / √(a^2 + b^2))`. -/
theorem integral_exp_div_mul_erf_eq_log {a b c : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) / x) * TauCeti.Real.erf (c * x) =
      Real.log ((c + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) / Real.sqrt (a ^ 2 + b ^ 2)) := by
  set S : ℝ := a ^ 2 + b ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t x =>
    (Real.exp (-(S * x ^ 2)) / x) * TauCeti.Real.erf (t * x)
  let F' : ℝ → ℝ → ℝ := fun t x =>
    (2 / √Real.pi) * Real.exp (-((S + t ^ 2) * x ^ 2))
  let bound : ℝ → ℝ := fun x => (2 / √Real.pi) * Real.exp (-(a ^ 2 * x ^ 2))
  let rhs : ℝ → ℝ := fun t => Real.log ((t + Real.sqrt (S + t ^ 2)) / Real.sqrt S)
  have hF_deriv : ∀ t₀ : ℝ,
      HasDerivAt (fun t => ∫ x in Ioi (0 : ℝ), F t x) (Real.sqrt (S + t₀ ^ 2))⁻¹ t₀ := by
    intro t₀
    have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ :=
      Eventually.of_forall fun t => by
        have h1 : Measurable (fun x : ℝ => Real.exp (-(S * x ^ 2)) / x) :=
          (Continuous.measurable (by fun_prop)).div measurable_id
        have h2 : Measurable (fun x : ℝ => TauCeti.Real.erf (t * x)) :=
          TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
        exact (h1.mul h2).aestronglyMeasurable
    have hF_int : Integrable (F t₀) μ := integrableOn_exp_div_mul_erf ha.ne' b t₀
    have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by fun_prop
    have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), ‖F' t x‖ ≤ bound x := by
      refine ae_of_all _ fun x t _ => ?_
      rw [Real.norm_of_nonneg (by dsimp [F']; positivity)]
      dsimp [F', bound]
      gcongr
      nlinarith [sq_nonneg b, sq_nonneg t, sq_nonneg x]
    have hbound_int : Integrable bound μ := (integrableOn_exp_neg_sq_Ioi ha.ne').const_mul _
    have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · x) (F' t x) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t _
      have hmul : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa using (hasDerivAt_id t).mul_const x
      have herf : HasDerivAt (fun s : ℝ => TauCeti.Real.erf (s * x))
          ((2 / √Real.pi * Real.exp (-(t * x) ^ 2)) * x) t :=
        (TauCeti.Real.hasDerivAt_erf (t * x)).comp t hmul
      convert herf.const_mul (Real.exp (-(S * x ^ 2)) / x) using 1
      dsimp [F']
      have hexp : Real.exp (-(S * x ^ 2)) * Real.exp (-(t * x) ^ 2) =
          Real.exp (-((S + t ^ 2) * x ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      symm
      calc (Real.exp (-(S * x ^ 2)) / x) * ((2 / √Real.pi * Real.exp (-(t * x) ^ 2)) * x)
          = (2 / √Real.pi) * (Real.exp (-(S * x ^ 2)) * Real.exp (-(t * x) ^ 2)) := by
            field_simp [hx.ne']
        _ = (2 / √Real.pi) * Real.exp (-((S + t ^ 2) * x ^ 2)) := by rw [hexp]
    obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff
    have hint_val : ∫ x in Ioi (0 : ℝ), F' t₀ x = (Real.sqrt (S + t₀ ^ 2))⁻¹ := by
      have heq : (∫ x in Ioi (0 : ℝ), F' t₀ x) =
          (2 / √Real.pi) * ∫ x in Ioi (0 : ℝ), Real.exp (-(S + t₀ ^ 2) * x ^ 2) := by
        dsimp [F']
        rw [integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring_nf
      rw [heq, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le]
      have hπ : √Real.pi ≠ 0 := by positivity
      have hSt : Real.sqrt (S + t₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hπ, hSt]
    rwa [hint_val] at hmain
  have hrhs_deriv : ∀ t₀ : ℝ, HasDerivAt rhs (Real.sqrt (S + t₀ ^ 2))⁻¹ t₀ := by
    intro t₀
    have hSt_pos : 0 < S + t₀ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (S + t₀ ^ 2) := Real.sqrt_pos.mpr hSt_pos
    have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
    have hnum_pos : 0 < t₀ + Real.sqrt (S + t₀ ^ 2) := add_sqrt_add_sq_pos hS t₀
    have hinner : HasDerivAt (fun t : ℝ => t + Real.sqrt (S + t ^ 2))
        (1 + (2 * t₀) / (2 * Real.sqrt (S + t₀ ^ 2))) t₀ := by
      have hsq : HasDerivAt (fun t : ℝ => S + t ^ 2) (2 * t₀) t₀ := by
        simpa using ((hasDerivAt_pow 2 t₀).const_add S)
      exact (hasDerivAt_id t₀).fun_add (HasDerivAt.sqrt hsq hSt_pos.ne')
    have hquot := (hinner.div_const (Real.sqrt S)).log (div_pos hnum_pos hsqrtS_pos).ne'
    convert hquot using 1
    field_simp [hsqrtS_pos.ne', hsqrt_pos.ne', hnum_pos.ne']
    ring
  have hdiff_zero : ∀ t : ℝ, HasDerivAt (fun s => (∫ x in Ioi (0 : ℝ), F s x) - rhs s) 0 t := by
    intro t
    simpa only [sub_self] using (hF_deriv t).fun_sub (hrhs_deriv t)
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hdiff_zero t).differentiableAt)
    (fun t => (hdiff_zero t).deriv) c 0
  have h0_lhs : (∫ x in Ioi (0 : ℝ), F 0 x) = 0 := by simp [F]
  have h0_rhs : rhs 0 = 0 := by simp [rhs]
  linarith [hconst]

/-- Derivative of `t ↦ ciftjaIntegral a t c` with respect to `t` at `b` for `0 < a`. -/
theorem hasDerivAt_ciftjaIntegral_b {a b c : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => ciftjaIntegral a t c)
      ((2 / √Real.pi) *
        Real.log ((c + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) / Real.sqrt (a ^ 2 + b ^ 2)))
      b := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t x =>
    (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) * TauCeti.Real.erf (t * x) * TauCeti.Real.erf (c * x)
  let F' : ℝ → ℝ → ℝ := fun t x =>
    (2 / √Real.pi) * ((Real.exp (-((a ^ 2 + t ^ 2) * x ^ 2)) / x) * TauCeti.Real.erf (c * x))
  let bound : ℝ → ℝ := fun x => (4 / Real.pi * |c|) * Real.exp (-(a ^ 2 * x ^ 2))
  have hF_meas : ∀ᶠ t in 𝓝 b, AEStronglyMeasurable (F t) μ :=
    Eventually.of_forall fun t => by
      have h1 : Measurable (fun x : ℝ => Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) :=
        (Continuous.measurable (by fun_prop)).div (measurable_id.pow_const 2)
      have h2 : Measurable (fun x : ℝ => TauCeti.Real.erf (t * x)) :=
        TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
      have h3 : Measurable (fun x : ℝ => TauCeti.Real.erf (c * x)) :=
        TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
      exact ((h1.mul h2).mul h3).aestronglyMeasurable
  have hF_int : Integrable (F b) μ := integrableOn_ciftjaIntegrand ha.ne' b c
  have hF'_meas : AEStronglyMeasurable (F' b) μ := by
    have h1 : Measurable (fun x : ℝ => Real.exp (-((a ^ 2 + b ^ 2) * x ^ 2)) / x) :=
      (Continuous.measurable (by fun_prop)).div measurable_id
    have h2 : Measurable (fun x : ℝ => TauCeti.Real.erf (c * x)) :=
      TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)
    exact ((h1.mul h2).const_mul _).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), ‖F' t x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t _
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / √Real.pi),
      abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hx]
    have hexp : Real.exp (-((a ^ 2 + t ^ 2) * x ^ 2)) ≤ Real.exp (-(a ^ 2 * x ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t, sq_nonneg x])
    have herf : |TauCeti.Real.erf (c * x)| ≤ (2 / √Real.pi) * |c| * x := by
      simpa [abs_mul, abs_of_pos hx, mul_assoc] using
        abs_erf_le_two_div_sqrt_pi_mul_abs (c * x)
    have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc (2 / √Real.pi) * ((Real.exp (-((a ^ 2 + t ^ 2) * x ^ 2)) / x) *
          |TauCeti.Real.erf (c * x)|)
        ≤ (2 / √Real.pi) * ((Real.exp (-(a ^ 2 * x ^ 2)) / x) * ((2 / √Real.pi) * |c| * x)) := by
          gcongr
      _ = 4 / Real.pi * |c| * Real.exp (-(a ^ 2 * x ^ 2)) := by
          field_simp [hx.ne']
          rw [hsq]
          ring
  have hbound_int : Integrable bound μ := (integrableOn_exp_neg_sq_Ioi ha.ne').const_mul _
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t _
    have hmul : HasDerivAt (fun s : ℝ => s * x) x t := by simpa using (hasDerivAt_id t).mul_const x
    have herf : HasDerivAt (fun s : ℝ => TauCeti.Real.erf (s * x))
        ((2 / √Real.pi * Real.exp (-(t * x) ^ 2)) * x) t :=
      (TauCeti.Real.hasDerivAt_erf (t * x)).comp t hmul
    have hd := (herf.const_mul (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2)).mul_const
      (TauCeti.Real.erf (c * x))
    convert hd using 1
    dsimp [F']
    have hexp : Real.exp (-(a ^ 2 * x ^ 2)) * Real.exp (-(t * x) ^ 2) =
        Real.exp (-((a ^ 2 + t ^ 2) * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    symm
    calc (Real.exp (-(a ^ 2 * x ^ 2)) / x ^ 2) *
          ((2 / √Real.pi * Real.exp (-(t * x) ^ 2)) * x) * TauCeti.Real.erf (c * x)
        = (2 / √Real.pi) *
            ((Real.exp (-(a ^ 2 * x ^ 2)) * Real.exp (-(t * x) ^ 2) / x) *
              TauCeti.Real.erf (c * x)) := by
          field_simp [hx.ne']
      _ = (2 / √Real.pi) *
            ((Real.exp (-((a ^ 2 + t ^ 2) * x ^ 2)) / x) * TauCeti.Real.erf (c * x)) := by
          rw [hexp]
  obtain ⟨_, hmain⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hint_val : ∫ x in Ioi (0 : ℝ), F' b x =
      (2 / √Real.pi) *
        Real.log ((c + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) / Real.sqrt (a ^ 2 + b ^ 2)) := by
    dsimp [F']
    rw [integral_const_mul, integral_exp_div_mul_erf_eq_log ha]
  rwa [hint_val] at hmain

/-- Derivative of `t ↦ ciftjaClosedForm a t c` with respect to `t` at `b` for `0 < a`. -/
theorem hasDerivAt_ciftjaClosedForm_b {a b c : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => ciftjaClosedForm a t c)
      ((2 / √Real.pi) *
        Real.log ((c + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) / Real.sqrt (a ^ 2 + b ^ 2)))
      b := by
  set Δ : ℝ → ℝ := fun t => Real.sqrt (a ^ 2 + t ^ 2 + c ^ 2)
  set Δ₀ : ℝ := Δ b
  have hΔ_pos : ∀ t : ℝ, 0 < a ^ 2 + t ^ 2 + c ^ 2 := fun t => by positivity
  have hΔ₀_pos : 0 < Δ₀ := Real.sqrt_pos.mpr (hΔ_pos b)
  have hΔ_deriv : HasDerivAt Δ (b / Δ₀) b := by
    have hinner : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2 + c ^ 2) (2 * b) b := by
      simpa using (((hasDerivAt_pow 2 b).const_add (a ^ 2)).add_const (c ^ 2))
    convert HasDerivAt.sqrt hinner (hΔ_pos b).ne' using 1
    dsimp [Δ₀, Δ]
    field_simp [hΔ₀_pos.ne']
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hsqrt_ab_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hab_pos
  have hac_pos : 0 < a ^ 2 + c ^ 2 := by positivity
  have hsqrt_ac_pos : 0 < Real.sqrt (a ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hac_pos
  have hcΔ_pos : 0 < c + Δ₀ := by
    simpa [Δ₀, Δ, add_comm, add_left_comm, add_assoc] using add_sqrt_add_sq_pos hab_pos c
  have hbΔ_pos : 0 < b + Δ₀ := by
    simpa [Δ₀, Δ, add_comm, add_left_comm, add_assoc] using add_sqrt_add_sq_pos hac_pos b
  -- Term 1: `t * log ((c + Δ t) / √(a^2 + t^2))`
  let L₁ : ℝ → ℝ := fun t => Real.log ((c + Δ t) / Real.sqrt (a ^ 2 + t ^ 2))
  have hsqrt_ab_deriv :
      HasDerivAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) (b / Real.sqrt (a ^ 2 + b ^ 2)) b := by
    have hinner : HasDerivAt (fun t : ℝ => a ^ 2 + t ^ 2) (2 * b) b := by
      simpa using (hasDerivAt_pow 2 b).const_add (a ^ 2)
    convert HasDerivAt.sqrt hinner hab_pos.ne' using 1
    field_simp [hsqrt_ab_pos.ne']
  have hL₁_deriv : HasDerivAt L₁
      ((b / Δ₀ * Real.sqrt (a ^ 2 + b ^ 2) - (c + Δ₀) * (b / Real.sqrt (a ^ 2 + b ^ 2))) /
        (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 / ((c + Δ₀) / Real.sqrt (a ^ 2 + b ^ 2))) b :=
    ((hΔ_deriv.const_add c).div hsqrt_ab_deriv hsqrt_ab_pos.ne').log
      (div_pos hcΔ_pos hsqrt_ab_pos).ne'
  have hT₁_deriv : HasDerivAt (fun t : ℝ => t * L₁ t)
      (L₁ b + b * ((b / Δ₀ * Real.sqrt (a ^ 2 + b ^ 2) -
        (c + Δ₀) * (b / Real.sqrt (a ^ 2 + b ^ 2))) /
        (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 / ((c + Δ₀) / Real.sqrt (a ^ 2 + b ^ 2)))) b := by
    simpa using (hasDerivAt_id b).fun_mul hL₁_deriv
  -- Term 2: `c * log ((t + Δ t) / √(a^2 + c^2))`
  have hL₂_deriv : HasDerivAt (fun t : ℝ => Real.log ((t + Δ t) / Real.sqrt (a ^ 2 + c ^ 2)))
      (((1 + b / Δ₀) / Real.sqrt (a ^ 2 + c ^ 2)) /
        ((b + Δ₀) / Real.sqrt (a ^ 2 + c ^ 2))) b :=
    ((((hasDerivAt_id b).fun_add hΔ_deriv).div_const (Real.sqrt (a ^ 2 + c ^ 2))).log
      (div_pos hbΔ_pos hsqrt_ac_pos).ne')
  have hT₂_deriv := hL₂_deriv.const_mul c
  -- Term 3: `a * arctan (t * c / (a * Δ t))`
  have hu_deriv : HasDerivAt (fun t : ℝ => t * c / (a * Δ t))
      ((c * (a * Δ₀) - (b * c) * (a * (b / Δ₀))) / (a * Δ₀) ^ 2) b := by
    have hnum : HasDerivAt (fun t : ℝ => t * c) c b := by
      simpa using (hasDerivAt_id b).mul_const c
    have hden : HasDerivAt (fun t : ℝ => a * Δ t) (a * (b / Δ₀)) b := hΔ_deriv.const_mul a
    exact hnum.fun_div hden (mul_pos ha hΔ₀_pos).ne'
  have hT₃_deriv := (hu_deriv.arctan).const_mul a
  -- Combine all three terms and simplify the derivative algebraically
  have hfull := ((hT₁_deriv.fun_add hT₂_deriv).fun_sub hT₃_deriv).const_mul (2 / √Real.pi)
  have hΔsq : Δ₀ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt (hΔ_pos b).le
  have habsq : (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab_pos.le
  have harc_den : 1 + (b * c / (a * Δ₀)) ^ 2 ≠ 0 := by positivity
  have hT₁_simp :
      b * ((b / Δ₀ * Real.sqrt (a ^ 2 + b ^ 2) -
        (c + Δ₀) * (b / Real.sqrt (a ^ 2 + b ^ 2))) /
        (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 / ((c + Δ₀) / Real.sqrt (a ^ 2 + b ^ 2))) =
        -(b ^ 2 * c) / (Δ₀ * (a ^ 2 + b ^ 2)) := by
    field_simp [hΔ₀_pos.ne', hsqrt_ab_pos.ne', hcΔ_pos.ne', hab_pos.ne']
    rw [habsq]
    ring_nf
    rw [hΔsq]
    ring
  have hT₂_simp :
      c * ((1 + b / Δ₀) / Real.sqrt (a ^ 2 + c ^ 2) / ((b + Δ₀) / Real.sqrt (a ^ 2 + c ^ 2))) =
        c / Δ₀ := by
    field_simp [hΔ₀_pos.ne', hsqrt_ac_pos.ne', hbΔ_pos.ne']
    ring
  have hT₃_simp :
      a * (1 / (1 + (b * c / (a * Δ b)) ^ 2) *
        ((c * (a * Δ₀) - b * c * (a * (b / Δ₀))) / (a * Δ₀) ^ 2)) =
        a ^ 2 * c / (Δ₀ * (a ^ 2 + b ^ 2)) := by
    change a * (1 / (1 + (b * c / (a * Δ₀)) ^ 2) *
      ((c * (a * Δ₀) - b * c * (a * (b / Δ₀))) / (a * Δ₀) ^ 2)) = _
    have hfactor : a ^ 2 * Δ₀ ^ 2 + b ^ 2 * c ^ 2 = (a ^ 2 + b ^ 2) * (a ^ 2 + c ^ 2) := by
      rw [hΔsq]; ring
    field_simp [hΔ₀_pos.ne', ha.ne', harc_den, hab_pos.ne']
    rw [hfactor, hΔsq]
    ring
  have hcomb :
      (L₁ b + b * ((b / Δ₀ * Real.sqrt (a ^ 2 + b ^ 2) -
        (c + Δ₀) * (b / Real.sqrt (a ^ 2 + b ^ 2))) /
        (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 / ((c + Δ₀) / Real.sqrt (a ^ 2 + b ^ 2)))) +
        c * ((1 + b / Δ₀) / Real.sqrt (a ^ 2 + c ^ 2) / ((b + Δ₀) / Real.sqrt (a ^ 2 + c ^ 2))) -
        a * (1 / (1 + (b * c / (a * Δ b)) ^ 2) *
          ((c * (a * Δ₀) - b * c * (a * (b / Δ₀))) / (a * Δ₀) ^ 2)) =
        L₁ b := by
    rw [hT₁_simp, hT₂_simp, hT₃_simp]
    field_simp [hΔ₀_pos.ne', hab_pos.ne']
    ring
  convert hfull using 1
  · ext t; simp [ciftjaClosedForm_def, L₁, Δ]
  · change (2 / √Real.pi) * L₁ b = _
    rw [hcomb]

/-- Derivative of `t ↦ ciftjaClosedForm a b t` with respect to `t` at `c` for `0 < a`. -/
theorem hasDerivAt_ciftjaClosedForm_c {a b c : ℝ} (ha : 0 < a) :
    HasDerivAt (fun t => ciftjaClosedForm a b t)
      ((2 / √Real.pi) *
        Real.log ((b + Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)) / Real.sqrt (a ^ 2 + c ^ 2)))
      c := by
  have h := hasDerivAt_ciftjaClosedForm_b (a := a) (b := c) (c := b) ha
  convert h using 1
  · ext t; exact ciftjaClosedForm_comm a b t
  · ring_nf

/-- Closed-form evaluation of Ciftja's Gaussian error-function integral: for `0 < a` and arbitrary
`b, c : ℝ`, `ciftjaIntegral a b c = ciftjaClosedForm a b c`. -/
theorem ciftjaIntegral_eq_ciftjaClosedForm {a b c : ℝ} (ha : 0 < a) :
    ciftjaIntegral a b c = ciftjaClosedForm a b c := by
  have hdiff_zero :
      ∀ t : ℝ, HasDerivAt (fun s => ciftjaIntegral a s c - ciftjaClosedForm a s c) 0 t :=
    fun t => by
      simpa only [sub_self] using
        (hasDerivAt_ciftjaIntegral_b (a := a) (b := t) (c := c) ha).fun_sub
          (hasDerivAt_ciftjaClosedForm_b (a := a) (b := t) (c := c) ha)
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hdiff_zero t).differentiableAt)
    (fun t => (hdiff_zero t).deriv) b 0
  have h0 : ciftjaIntegral a 0 c - ciftjaClosedForm a 0 c = 0 := by simp
  linarith [hconst]

/-! ### 4. Exact 2D integral reduction and duplicate `u⁻²` factor non-integrability -/

/-- Exact 2D reduction of the Gaussian-weighted product of 1D thermal kernels into a sum of four
Ciftja integrals for `0 < a`. -/
theorem two_div_sqrt_pi_mul_integral_thermalKernel1D_eq_four_ciftja
    {a t x xi w y yi h : ℝ} (ha : 0 < a) :
    (2 / √Real.pi) * t * ∫ u in Set.Ioi (0 : ℝ),
      Real.exp (-(u ^ 2 * a ^ 2)) * thermalKernel1D u x xi w * thermalKernel1D u y yi h =
    (√Real.pi * t / 2) *
      (ciftjaIntegral a (w / 2 - (x - xi)) (h / 2 - (y - yi)) +
       ciftjaIntegral a (w / 2 - (x - xi)) (h / 2 + (y - yi)) +
       ciftjaIntegral a (w / 2 + (x - xi)) (h / 2 - (y - yi)) +
       ciftjaIntegral a (w / 2 + (x - xi)) (h / 2 + (y - yi))) := by
  set b₁ := w / 2 - (x - xi)
  set b₂ := w / 2 + (x - xi)
  set c₁ := h / 2 - (y - yi)
  set c₂ := h / 2 + (y - yi)
  let f : ℝ → ℝ → ℝ → ℝ := fun b c u =>
    (Real.exp (-(a ^ 2 * u ^ 2)) / u ^ 2) * TauCeti.Real.erf (b * u) * TauCeti.Real.erf (c * u)
  have hf₁₁ : IntegrableOn (f b₁ c₁) (Ioi 0) := integrableOn_ciftjaIntegrand ha.ne' b₁ c₁
  have hf₁₂ : IntegrableOn (f b₁ c₂) (Ioi 0) := integrableOn_ciftjaIntegrand ha.ne' b₁ c₂
  have hf₂₁ : IntegrableOn (f b₂ c₁) (Ioi 0) := integrableOn_ciftjaIntegrand ha.ne' b₂ c₁
  have hf₂₂ : IntegrableOn (f b₂ c₂) (Ioi 0) := integrableOn_ciftjaIntegrand ha.ne' b₂ c₂
  have heq :
      (∫ u in Ioi (0 : ℝ),
        Real.exp (-(u ^ 2 * a ^ 2)) * thermalKernel1D u x xi w * thermalKernel1D u y yi h) =
        (Real.pi / 4) * ∫ u in Ioi (0 : ℝ), (f b₁ c₁ u + f b₁ c₂ u + f b₂ c₁ u + f b₂ c₂ u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    rw [thermalKernel1D_def, thermalKernel1D_def]
    have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hb₁ : u * (w / 2 - (x - xi)) = b₁ * u := by dsimp [b₁]; ring
    have hb₂ : u * (w / 2 + (x - xi)) = b₂ * u := by dsimp [b₂]; ring
    have hc₁ : u * (h / 2 - (y - yi)) = c₁ * u := by dsimp [c₁]; ring
    have hc₂ : u * (h / 2 + (y - yi)) = c₂ * u := by dsimp [c₂]; ring
    have hexp : -(u ^ 2 * a ^ 2) = -(a ^ 2 * u ^ 2) := by ring
    rw [hb₁, hb₂, hc₁, hc₂, hexp]
    dsimp [f]
    field_simp [hu.ne']
    rw [hsq]
    ring
  have hsum_int :
      (∫ u in Ioi (0 : ℝ), (f b₁ c₁ u + f b₁ c₂ u + f b₂ c₁ u + f b₂ c₂ u)) =
        ciftjaIntegral a b₁ c₁ + ciftjaIntegral a b₁ c₂ +
          ciftjaIntegral a b₂ c₁ + ciftjaIntegral a b₂ c₂ := by
    have h12 : IntegrableOn (fun u => f b₁ c₁ u + f b₁ c₂ u) (Ioi 0) := hf₁₁.add hf₁₂
    have h123 : IntegrableOn (fun u => (f b₁ c₁ u + f b₁ c₂ u) + f b₂ c₁ u) (Ioi 0) :=
      h12.add hf₂₁
    rw [integral_add h123 hf₂₂, integral_add h12 hf₂₁, integral_add hf₁₁ hf₁₂]
    rfl
  rw [heq, hsum_int]
  have hπ : √Real.pi ≠ 0 := by positivity
  set S := ciftjaIntegral a b₁ c₁ + ciftjaIntegral a b₁ c₂ +
    ciftjaIntegral a b₂ c₁ + ciftjaIntegral a b₂ c₂
  have hconst : (2 / √Real.pi) * t * ((Real.pi / 4) * S) = (√Real.pi * t / 2) * S := by
    have hmul : (2 / √Real.pi) * (Real.pi / 4) = √Real.pi / 2 := by
      calc (2 / √Real.pi) * (Real.pi / 4)
          = (2 / √Real.pi) * ((√Real.pi * √Real.pi) / 4) := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
        _ = √Real.pi / 2 := by field_simp [hπ]; ring
    calc (2 / √Real.pi) * t * ((Real.pi / 4) * S)
        = ((2 / √Real.pi) * (Real.pi / 4)) * t * S := by ring
      _ = (√Real.pi / 2) * t * S := by rw [hmul]
      _ = (√Real.pi * t / 2) * S := by ring
  exact hconst

/-- For `0 < w` and `0 < h`, dividing `exp (-(u^2 * a^2)) * thermalKernel1D u x xi w *`
`thermalKernel1D u y yi h` by an extra `u^2` factor introduces a `u⁻²` singularity as `u → 0⁺`
(since `thermalKernel1D u x xi w → w > 0`), rendering the integrand non-integrable on `(0, ∞)`. -/
theorem not_integrableOn_div_sq_thermalKernel1D_prod
    {a x xi w y yi h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    ¬IntegrableOn
      (fun u : ℝ =>
        (Real.exp (-(u ^ 2 * a ^ 2)) / u ^ 2) *
          thermalKernel1D u x xi w * thermalKernel1D u y yi h)
      (Set.Ioi (0 : ℝ)) := by
  intro hint
  set Rx := |x - xi| + w / 2
  set Ry := |y - yi| + h / 2
  set δ : ℝ := (1 + |a| + Rx + Ry)⁻¹
  have hRx : 0 ≤ Rx := by dsimp [Rx]; linarith [abs_nonneg (x - xi)]
  have hRy : 0 ≤ Ry := by dsimp [Ry]; linarith [abs_nonneg (y - yi)]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_one : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg a])
  have hker_lb : ∀ {u z zi len : ℝ}, 0 < u → 0 < len → u * (|z - zi| + len / 2) ≤ 1 →
      len * Real.exp (-1) ≤ thermalKernel1D u z zi len := by
    intro u z zi len hu hlen hbound
    rw [← integral_exp_neg_sq_eq_thermalKernel1D hu]
    calc len * Real.exp (-1)
        = ∫ _ in (zi - len / 2)..(zi + len / 2), Real.exp (-1) := by simp
      _ ≤ ∫ z' in (zi - len / 2)..(zi + len / 2), Real.exp (-(u ^ 2 * (z - z') ^ 2)) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun z' hz' => ?_
          rw [Real.exp_le_exp, neg_le_neg_iff]
          have hdist : |z - z'| ≤ |z - zi| + len / 2 := by
            calc |z - z'| = |(z - zi) + (zi - z')| := by ring_nf
              _ ≤ |z - zi| + |zi - z'| := abs_add_le _ _
              _ ≤ |z - zi| + len / 2 := by
                  gcongr
                  rw [abs_le]
                  constructor <;> linarith [hz'.1, hz'.2]
          have hsq : u ^ 2 * (z - z') ^ 2 = (u * |z - z'|) ^ 2 := by rw [mul_pow, sq_abs]
          rw [hsq]
          have h1 : u * |z - z'| ≤ 1 := (mul_le_mul_of_nonneg_left hdist hu.le).trans hbound
          nlinarith [mul_nonneg hu.le (abs_nonneg (z - z'))]
  set C : ℝ := Real.exp (-3) * w * h
  have hC : 0 < C := by dsimp [C]; positivity
  have hf_sub : IntegrableOn
      (fun u : ℝ =>
        (Real.exp (-(u ^ 2 * a ^ 2)) / u ^ 2) *
          thermalKernel1D u x xi w * thermalKernel1D u y yi h)
      (Ioo 0 δ) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hminor : IntegrableOn (fun u : ℝ => C * u ^ (-2 : ℝ)) (Ioo 0 δ) := by
    refine hf_sub.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u (hu : u ∈ Ioo 0 δ)
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < δ := hu.2
    have hua : u * |a| ≤ 1 := by
      calc u * |a| ≤ δ * |a| := by gcongr
        _ ≤ δ * (1 + |a| + Rx + Ry) := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hux : u * Rx ≤ 1 := by
      calc u * Rx ≤ δ * Rx := by gcongr
        _ ≤ δ * (1 + |a| + Rx + Ry) := by gcongr; linarith [abs_nonneg a]
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have huy : u * Ry ≤ 1 := by
      calc u * Ry ≤ δ * Ry := by gcongr
        _ ≤ δ * (1 + |a| + Rx + Ry) := by gcongr; linarith [abs_nonneg a]
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hexp_a : Real.exp (-1) ≤ Real.exp (-(u ^ 2 * a ^ 2)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have hsq : u ^ 2 * a ^ 2 = (u * |a|) ^ 2 := by rw [mul_pow, sq_abs]
      rw [hsq]
      nlinarith [mul_nonneg hu_pos.le (abs_nonneg a)]
    have hkx : w * Real.exp (-1) ≤ thermalKernel1D u x xi w := hker_lb hu_pos hw hux
    have hky : h * Real.exp (-1) ≤ thermalKernel1D u y yi h := hker_lb hu_pos hh huy
    have hnorm : ‖C * u ^ (-2 : ℝ)‖ = C * u ^ (-2 : ℝ) :=
      Real.norm_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hu_pos.le _))
    rw [hnorm]
    have hurpow : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast]
    rw [hurpow]
    have hexp3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    calc C * (u ^ 2)⁻¹
        = (Real.exp (-1) / u ^ 2) * (w * Real.exp (-1)) * (h * Real.exp (-1)) := by
          dsimp [C]; rw [hexp3]; ring
      _ ≤ (Real.exp (-(u ^ 2 * a ^ 2)) / u ^ 2) *
            thermalKernel1D u x xi w * thermalKernel1D u y yi h := by
          gcongr
          exact mul_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg u))
            (thermalKernel1D_nonneg hu_pos hw.le)
  have hrpow : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioo 0 δ) := by
    have h := hminor.const_mul C⁻¹
    refine h.congr (ae_of_all _ fun u => ?_)
    dsimp only
    field_simp [hC.ne']
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hrpow
  linarith

/-! ### 5. Final compact thermal model `T_c(x, y)` -/

/-- Single-chiplet anisotropic compact thermal contribution, evaluated via `ciftjaClosedForm` with
length normalizations `lx, ly`, center `(xi, yi)`, dimensions `(w, h)`, and decay depth `a`. -/
noncomputable def compactChipletThermal (a lx ly xi yi w h x y : ℝ) : ℝ :=
  ciftjaClosedForm a ((w / 2 - (x - xi)) / lx) ((h / 2 - (y - yi)) / ly) +
    ciftjaClosedForm a ((w / 2 - (x - xi)) / lx) ((h / 2 + (y - yi)) / ly) +
    ciftjaClosedForm a ((w / 2 + (x - xi)) / lx) ((h / 2 - (y - yi)) / ly) +
    ciftjaClosedForm a ((w / 2 + (x - xi)) / lx) ((h / 2 + (y - yi)) / ly)

/-- Unfolding lemma for `ChipletPlacement.compactChipletThermal`. -/
theorem compactChipletThermal_def (a lx ly xi yi w h x y : ℝ) :
    compactChipletThermal a lx ly xi yi w h x y =
      ciftjaClosedForm a ((w / 2 - (x - xi)) / lx) ((h / 2 - (y - yi)) / ly) +
        ciftjaClosedForm a ((w / 2 - (x - xi)) / lx) ((h / 2 + (y - yi)) / ly) +
        ciftjaClosedForm a ((w / 2 + (x - xi)) / lx) ((h / 2 - (y - yi)) / ly) +
        ciftjaClosedForm a ((w / 2 + (x - xi)) / lx) ((h / 2 + (y - yi)) / ly) :=
  rfl

/-- `compactChipletThermal` vanishes when `w = 0`. -/
@[simp]
theorem compactChipletThermal_zero_width (a lx ly xi yi h x y : ℝ) :
    compactChipletThermal a lx ly xi yi 0 h x y = 0 := by
  rw [compactChipletThermal_def]
  have h1 : (0 / 2 + (x - xi)) / lx = -((0 / 2 - (x - xi)) / lx) := by ring
  rw [h1, ciftjaClosedForm_neg_b, ciftjaClosedForm_neg_b]
  ring

/-- `compactChipletThermal` vanishes when `h = 0`. -/
@[simp]
theorem compactChipletThermal_zero_height (a lx ly xi yi w x y : ℝ) :
    compactChipletThermal a lx ly xi yi w 0 x y = 0 := by
  rw [compactChipletThermal_def]
  have h1 : (0 / 2 + (y - yi)) / ly = -((0 / 2 - (y - yi)) / ly) := by ring
  rw [h1, ciftjaClosedForm_neg_c, ciftjaClosedForm_neg_c]
  ring

/-- Reflection symmetry of `compactChipletThermal` in `x` about the chiplet center `xi`. -/
theorem compactChipletThermal_symm_x (a lx ly xi yi w h x y : ℝ) :
    compactChipletThermal a lx ly xi yi w h (2 * xi - x) y =
      compactChipletThermal a lx ly xi yi w h x y := by
  rw [compactChipletThermal_def, compactChipletThermal_def]
  have h1 : (w / 2 - (2 * xi - x - xi)) / lx = (w / 2 + (x - xi)) / lx := by ring
  have h2 : (w / 2 + (2 * xi - x - xi)) / lx = (w / 2 - (x - xi)) / lx := by ring
  rw [h1, h2]
  ring

/-- Reflection symmetry of `compactChipletThermal` in `y` about the chiplet center `yi`. -/
theorem compactChipletThermal_symm_y (a lx ly xi yi w h x y : ℝ) :
    compactChipletThermal a lx ly xi yi w h x (2 * yi - y) =
      compactChipletThermal a lx ly xi yi w h x y := by
  rw [compactChipletThermal_def, compactChipletThermal_def]
  have h1 : (h / 2 - (2 * yi - y - yi)) / ly = (h / 2 + (y - yi)) / ly := by ring
  have h2 : (h / 2 + (2 * yi - y - yi)) / ly = (h / 2 - (y - yi)) / ly := by ring
  rw [h1, h2]
  ring

/-- Integral representation of `compactChipletThermal` in terms of `thermalKernel1D` for `0 < a`. -/
theorem compactChipletThermal_eq_integral {a : ℝ} (ha : 0 < a) (lx ly xi yi w h x y : ℝ) :
    compactChipletThermal a lx ly xi yi w h x y =
      (4 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(u ^ 2 * a ^ 2)) *
          thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
          thermalKernel1D u (y / ly) (yi / ly) (h / ly) := by
  rw [compactChipletThermal_def,
    ← ciftjaIntegral_eq_ciftjaClosedForm ha, ← ciftjaIntegral_eq_ciftjaClosedForm ha,
    ← ciftjaIntegral_eq_ciftjaClosedForm ha, ← ciftjaIntegral_eq_ciftjaClosedForm ha]
  have h1 : (w / 2 - (x - xi)) / lx = (w / lx) / 2 - (x / lx - xi / lx) := by ring
  have h2 : (w / 2 + (x - xi)) / lx = (w / lx) / 2 + (x / lx - xi / lx) := by ring
  have h3 : (h / 2 - (y - yi)) / ly = (h / ly) / 2 - (y / ly - yi / ly) := by ring
  have h4 : (h / 2 + (y - yi)) / ly = (h / ly) / 2 + (y / ly - yi / ly) := by ring
  rw [h1, h2, h3, h4]
  have hred := two_div_sqrt_pi_mul_integral_thermalKernel1D_eq_four_ciftja
    (t := (1 : ℝ)) (x := x / lx) (xi := xi / lx) (w := w / lx)
    (y := y / ly) (yi := yi / ly) (h := h / ly) ha
  have hπ : √Real.pi ≠ 0 := by positivity
  have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  simp only [mul_one] at hred
  set I : ℝ := ∫ u in Ioi (0 : ℝ),
    Real.exp (-(u ^ 2 * a ^ 2)) *
      thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
      thermalKernel1D u (y / ly) (yi / ly) (h / ly)
  calc
    ciftjaIntegral a ((w / lx) / 2 - (x / lx - xi / lx)) ((h / ly) / 2 - (y / ly - yi / ly)) +
      ciftjaIntegral a ((w / lx) / 2 - (x / lx - xi / lx)) ((h / ly) / 2 + (y / ly - yi / ly)) +
      ciftjaIntegral a ((w / lx) / 2 + (x / lx - xi / lx)) ((h / ly) / 2 - (y / ly - yi / ly)) +
      ciftjaIntegral a ((w / lx) / 2 + (x / lx - xi / lx)) ((h / ly) / 2 + (y / ly - yi / ly))
        = (2 / √Real.pi) * ((√Real.pi / 2) *
            (ciftjaIntegral a ((w / lx) / 2 - (x / lx - xi / lx))
              ((h / ly) / 2 - (y / ly - yi / ly)) +
             ciftjaIntegral a ((w / lx) / 2 - (x / lx - xi / lx))
              ((h / ly) / 2 + (y / ly - yi / ly)) +
             ciftjaIntegral a ((w / lx) / 2 + (x / lx - xi / lx))
              ((h / ly) / 2 - (y / ly - yi / ly)) +
             ciftjaIntegral a ((w / lx) / 2 + (x / lx - xi / lx))
              ((h / ly) / 2 + (y / ly - yi / ly)))) := by
          field_simp [hπ]
    _ = (2 / √Real.pi) * ((2 / √Real.pi) * I) := by rw [← hred]
    _ = (4 / Real.pi) * I := by
          field_simp [hπ]
          rw [hsq]
          ring

private lemma integrableOn_exp_mul_thermalKernel1D_prod
    {a : ℝ} (ha : 0 < a) (lx ly xi yi w h x y : ℝ) :
    IntegrableOn
      (fun u : ℝ =>
        Real.exp (-(u ^ 2 * a ^ 2)) *
          thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
          thermalKernel1D u (y / ly) (yi / ly) (h / ly))
      (Ioi 0) := by
  set b₁ := (w / lx) / 2 - (x / lx - xi / lx)
  set b₂ := (w / lx) / 2 + (x / lx - xi / lx)
  set c₁ := (h / ly) / 2 - (y / ly - yi / ly)
  set c₂ := (h / ly) / 2 + (y / ly - yi / ly)
  let f : ℝ → ℝ → ℝ → ℝ := fun b c u =>
    (Real.exp (-(a ^ 2 * u ^ 2)) / u ^ 2) * TauCeti.Real.erf (b * u) * TauCeti.Real.erf (c * u)
  have hsum :
      IntegrableOn (fun u => (Real.pi / 4) * (f b₁ c₁ u + f b₁ c₂ u + f b₂ c₁ u + f b₂ c₂ u))
        (Ioi 0) :=
    (((integrableOn_ciftjaIntegrand ha.ne' b₁ c₁).add
      (integrableOn_ciftjaIntegrand ha.ne' b₁ c₂)).add
      (integrableOn_ciftjaIntegrand ha.ne' b₂ c₁)).add
      (integrableOn_ciftjaIntegrand ha.ne' b₂ c₂) |>.const_mul _
  refine hsum.congr_fun (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
  rw [thermalKernel1D_def, thermalKernel1D_def]
  have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hb₁ : u * ((w / lx) / 2 - (x / lx - xi / lx)) = b₁ * u := by dsimp [b₁]; ring
  have hb₂ : u * ((w / lx) / 2 + (x / lx - xi / lx)) = b₂ * u := by dsimp [b₂]; ring
  have hc₁ : u * ((h / ly) / 2 - (y / ly - yi / ly)) = c₁ * u := by dsimp [c₁]; ring
  have hc₂ : u * ((h / ly) / 2 + (y / ly - yi / ly)) = c₂ * u := by dsimp [c₂]; ring
  have hexp : -(u ^ 2 * a ^ 2) = -(a ^ 2 * u ^ 2) := by ring
  rw [hb₁, hb₂, hc₁, hc₂, hexp]
  dsimp [f]
  field_simp [hu.ne']
  rw [hsq]
  ring

/-- Positivity of `compactChipletThermal` for `a > 0, lx > 0, ly > 0, w > 0, h > 0`. -/
theorem compactChipletThermal_pos {a lx ly xi yi w h x y : ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hly : 0 < ly) (hw : 0 < w) (hh : 0 < h) :
    0 < compactChipletThermal a lx ly xi yi w h x y := by
  rw [compactChipletThermal_eq_integral ha]
  refine mul_pos (by positivity) ?_
  let g : ℝ → ℝ := fun u =>
    Real.exp (-(u ^ 2 * a ^ 2)) *
      thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
      thermalKernel1D u (y / ly) (yi / ly) (h / ly)
  have hwl : 0 < w / lx := div_pos hw hlx
  have hhl : 0 < h / ly := div_pos hh hly
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_exp_mul_thermalKernel1D_prod ha lx ly xi yi w h x y
  have hg_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u hu => by
    have hkx := thermalKernel1D_pos (x := x / lx) (xi := xi / lx) hu hwl
    have hky := thermalKernel1D_pos (x := y / ly) (xi := yi / ly) hu hhl
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hkx.le) hky.le
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun u hu => zero_lt_one.trans hu.1
  have hle : ∫ u in Ioc (1 : ℝ) 2, g u ≤ ∫ u in Ioi (0 : ℝ), g u :=
    setIntegral_mono_set hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg)
      (Eventually.of_forall hsub)
  have hpos_ioc : 0 < ∫ u in Ioc (1 : ℝ) 2, g u := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine intervalIntegral.integral_pos (by norm_num) ?_
      (fun u hu => hg_nonneg u (zero_lt_one.trans hu.1)) ?_
    · refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_) ?_
      · refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
          (Continuous.continuousOn (by fun_prop)) fun u hu => ?_) ?_
        · exact mul_ne_zero two_ne_zero (zero_lt_one.trans_le hu.1).ne'
        · exact (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn.add
            (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn
      · refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
          (Continuous.continuousOn (by fun_prop)) fun u hu => ?_) ?_
        · exact mul_ne_zero two_ne_zero (zero_lt_one.trans_le hu.1).ne'
        · exact (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn.add
            (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn
    · refine ⟨1, ⟨le_rfl, by norm_num⟩, ?_⟩
      have hkx := thermalKernel1D_pos (u := 1) (x := x / lx) (xi := xi / lx) zero_lt_one hwl
      have hky := thermalKernel1D_pos (u := 1) (x := y / ly) (xi := yi / ly) zero_lt_one hhl
      exact mul_pos (mul_pos (Real.exp_pos _) hkx) hky
  exact hpos_ioc.trans_le hle

/-- Peak-at-center bound: for `a > 0, lx > 0, ly > 0, w ≥ 0, h ≥ 0`, the single-chiplet thermal
contribution is maximized at the chiplet center `(xi, yi)`. -/
theorem compactChipletThermal_le_center {a lx ly xi yi w h x y : ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hly : 0 < ly) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    compactChipletThermal a lx ly xi yi w h x y ≤
      compactChipletThermal a lx ly xi yi w h xi yi := by
  rw [compactChipletThermal_eq_integral ha, compactChipletThermal_eq_integral ha]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on
    (integrableOn_exp_mul_thermalKernel1D_prod ha lx ly xi yi w h x y)
    (integrableOn_exp_mul_thermalKernel1D_prod ha lx ly xi yi w h xi yi)
    measurableSet_Ioi fun u (hu : 0 < u) => ?_
  have hwl : 0 ≤ w / lx := div_nonneg hw hlx.le
  have hhl : 0 ≤ h / ly := div_nonneg hh hly.le
  have hky_nn : 0 ≤ thermalKernel1D u (y / ly) (yi / ly) (h / ly) :=
    thermalKernel1D_nonneg hu hhl
  have hkx := thermalKernel1D_le_center (x := x / lx) (xi := xi / lx) hu hwl
  have hky := thermalKernel1D_le_center (x := y / ly) (xi := yi / ly) hu hhl
  exact mul_le_mul (mul_le_mul_of_nonneg_left hkx (Real.exp_pos _).le) hky hky_nn
    (mul_nonneg (Real.exp_pos _).le (thermalKernel1D_nonneg hu hwl))

/-- Explicit Gaussian-width upper bound on `compactChipletThermal`: for `a > 0`, `lx > 0`, `ly > 0`,
`w ≥ 0`, and `h ≥ 0`,
`compactChipletThermal a lx ly xi yi w h x y ≤ (2 / (√π * a)) * (w / lx) * (h / ly)`. -/
theorem compactChipletThermal_le_bound {a lx ly xi yi w h x y : ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hly : 0 < ly) (hw : 0 ≤ w) (hh : 0 ≤ h) :
    compactChipletThermal a lx ly xi yi w h x y ≤
      (2 / (√Real.pi * a)) * (w / lx) * (h / ly) := by
  rw [compactChipletThermal_eq_integral ha]
  have hwl : 0 ≤ w / lx := div_nonneg hw hlx.le
  have hhl : 0 ≤ h / ly := div_nonneg hh hly.le
  have hg_int : IntegrableOn
      (fun u : ℝ => ((w / lx) * (h / ly)) * Real.exp (-(a ^ 2) * u ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (sq_pos_of_pos ha)).integrableOn).const_mul _
  have hmono :
      ∫ u in Ioi (0 : ℝ),
        Real.exp (-(u ^ 2 * a ^ 2)) *
          thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
          thermalKernel1D u (y / ly) (yi / ly) (h / ly) ≤
        ∫ u in Ioi (0 : ℝ), ((w / lx) * (h / ly)) * Real.exp (-(a ^ 2) * u ^ 2) := by
    refine setIntegral_mono_on
      (integrableOn_exp_mul_thermalKernel1D_prod ha lx ly xi yi w h x y)
      hg_int measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hkx := thermalKernel1D_le_width (x := x / lx) (xi := xi / lx) hu hwl
    have hky := thermalKernel1D_le_width (x := y / ly) (xi := yi / ly) hu hhl
    have hky_nn := thermalKernel1D_nonneg (x := y / ly) (xi := yi / ly) hu hhl
    have hkx_nn := thermalKernel1D_nonneg (x := x / lx) (xi := xi / lx) hu hwl
    have hprod :
        thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
          thermalKernel1D u (y / ly) (yi / ly) (h / ly) ≤ (w / lx) * (h / ly) :=
      mul_le_mul hkx hky hky_nn hwl
    have hexp : Real.exp (-(u ^ 2 * a ^ 2)) = Real.exp (-(a ^ 2) * u ^ 2) := by ring_nf
    calc Real.exp (-(u ^ 2 * a ^ 2)) *
            thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
            thermalKernel1D u (y / ly) (yi / ly) (h / ly)
        = Real.exp (-(a ^ 2) * u ^ 2) *
            (thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
              thermalKernel1D u (y / ly) (yi / ly) (h / ly)) := by rw [hexp, mul_assoc]
      _ ≤ Real.exp (-(a ^ 2) * u ^ 2) * ((w / lx) * (h / ly)) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = ((w / lx) * (h / ly)) * Real.exp (-(a ^ 2) * u ^ 2) := mul_comm _ _
  have heval :
      ∫ u in Ioi (0 : ℝ), ((w / lx) * (h / ly)) * Real.exp (-(a ^ 2) * u ^ 2) =
        ((w / lx) * (h / ly)) * (√Real.pi / (2 * a)) := by
    rw [integral_const_mul, integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_sq ha.le]
    have hπ : √Real.pi ≠ 0 := by positivity
    field_simp [ha.ne']
  calc (4 / Real.pi) * ∫ u in Ioi (0 : ℝ),
          Real.exp (-(u ^ 2 * a ^ 2)) *
            thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
            thermalKernel1D u (y / ly) (yi / ly) (h / ly)
      ≤ (4 / Real.pi) * (((w / lx) * (h / ly)) * (√Real.pi / (2 * a))) := by
          rw [← heval]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 / (√Real.pi * a)) * (w / lx) * (h / ly) := by
          have hπ : √Real.pi ≠ 0 := by positivity
          have hsq : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          field_simp [ha.ne', hπ]
          rw [hsq]
          ring

/-- Multi-chiplet compact thermal field `T_c(x, y)`:
`∑ i ∈ s, A * P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) x y + B`. -/
noncomputable def compactThermalField {ι : Type*} (s : Finset ι) (A a B : ℝ)
    (P lx ly xi yi w h : ι → ℝ) (x y : ℝ) : ℝ :=
  (∑ i ∈ s,
    A * P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) x y) + B

/-- Unfolding lemma for `ChipletPlacement.compactThermalField`. -/
theorem compactThermalField_def {ι : Type*} (s : Finset ι) (A a B : ℝ)
    (P lx ly xi yi w h : ι → ℝ) (x y : ℝ) :
    compactThermalField s A a B P lx ly xi yi w h x y =
      (∑ i ∈ s,
        A * P i * compactChipletThermal a (lx i) (ly i) (xi i) (yi i) (w i) (h i) x y) + B :=
  rfl

/-- An empty chiplet set produces the constant bias temperature `B`. -/
@[simp]
theorem compactThermalField_empty {ι : Type*} (A a B : ℝ)
    (P lx ly xi yi w h : ι → ℝ) (x y : ℝ) :
    compactThermalField (∅ : Finset ι) A a B P lx ly xi yi w h x y = B := by
  simp [compactThermalField_def]

private lemma differentiable_ciftjaClosedForm_b {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Differentiable ℝ (fun t : ℝ => ciftjaClosedForm a t c) := fun _ =>
  (hasDerivAt_ciftjaClosedForm_b ha).differentiableAt

private lemma differentiable_ciftjaClosedForm_c {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Differentiable ℝ (fun t : ℝ => ciftjaClosedForm a b t) := fun _ =>
  (hasDerivAt_ciftjaClosedForm_c ha).differentiableAt

/-- Differentiability of `compactChipletThermal` in the chiplet center `xi` for `0 < a`. -/
theorem differentiable_compactChipletThermal_xi {a : ℝ} (ha : 0 < a)
    (lx ly yi w h x y : ℝ) :
    Differentiable ℝ (fun t : ℝ => compactChipletThermal a lx ly t yi w h x y) := by
  have harg1 : Differentiable ℝ (fun t : ℝ => (w / 2 - (x - t)) / lx) := by fun_prop
  have harg2 : Differentiable ℝ (fun t : ℝ => (w / 2 + (x - t)) / lx) := by fun_prop
  simp only [compactChipletThermal_def]
  refine Differentiable.fun_add
    (Differentiable.fun_add (Differentiable.fun_add ?_ ?_) ?_) ?_
  · exact (differentiable_ciftjaClosedForm_b ha ((h / 2 - (y - yi)) / ly)).comp harg1
  · exact (differentiable_ciftjaClosedForm_b ha ((h / 2 + (y - yi)) / ly)).comp harg1
  · exact (differentiable_ciftjaClosedForm_b ha ((h / 2 - (y - yi)) / ly)).comp harg2
  · exact (differentiable_ciftjaClosedForm_b ha ((h / 2 + (y - yi)) / ly)).comp harg2

/-- Differentiability of `compactChipletThermal` in the chiplet center `yi` for `0 < a`. -/
theorem differentiable_compactChipletThermal_yi {a : ℝ} (ha : 0 < a)
    (lx ly xi w h x y : ℝ) :
    Differentiable ℝ (fun t : ℝ => compactChipletThermal a lx ly xi t w h x y) := by
  have harg1 : Differentiable ℝ (fun t : ℝ => (h / 2 - (y - t)) / ly) := by fun_prop
  have harg2 : Differentiable ℝ (fun t : ℝ => (h / 2 + (y - t)) / ly) := by fun_prop
  simp only [compactChipletThermal_def]
  refine Differentiable.fun_add
    (Differentiable.fun_add (Differentiable.fun_add ?_ ?_) ?_) ?_
  · exact (differentiable_ciftjaClosedForm_c ha ((w / 2 - (x - xi)) / lx)).comp harg1
  · exact (differentiable_ciftjaClosedForm_c ha ((w / 2 - (x - xi)) / lx)).comp harg2
  · exact (differentiable_ciftjaClosedForm_c ha ((w / 2 + (x - xi)) / lx)).comp harg1
  · exact (differentiable_ciftjaClosedForm_c ha ((w / 2 + (x - xi)) / lx)).comp harg2

/-- Differentiability of `compactThermalField` with respect to chiplet `j`'s `x`-coordinate
`xi j` for `0 < a`. -/
theorem differentiable_compactThermalField_xi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A a B : ℝ) (P lx ly xi yi w h : ι → ℝ) (x y : ℝ) (j : ι) (ha : 0 < a) :
    Differentiable ℝ (fun t : ℝ =>
      compactThermalField s A a B P lx ly (Function.update xi j t) yi w h x y) := by
  simp only [compactThermalField_def]
  refine (Differentiable.fun_sum fun i _ => ?_).add_const B
  by_cases hij : i = j
  · subst hij
    simpa only [Function.update_self] using
      (differentiable_compactChipletThermal_xi ha (lx i) (ly i) (yi i) (w i) (h i) x y).const_mul
        (A * P i)
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

/-- Differentiability of `compactThermalField` with respect to chiplet `j`'s `y`-coordinate
`yi j` for `0 < a`. -/
theorem differentiable_compactThermalField_yi {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (A a B : ℝ) (P lx ly xi yi w h : ι → ℝ) (x y : ℝ) (j : ι) (ha : 0 < a) :
    Differentiable ℝ (fun t : ℝ =>
      compactThermalField s A a B P lx ly xi (Function.update yi j t) w h x y) := by
  simp only [compactThermalField_def]
  refine (Differentiable.fun_sum fun i _ => ?_).add_const B
  by_cases hij : i = j
  · subst hij
    simpa only [Function.update_self] using
      (differentiable_compactChipletThermal_yi ha (lx i) (ly i) (xi i) (w i) (h i) x y).const_mul
        (A * P i)
  · simp only [Function.update_of_ne hij]
    exact differentiable_const _

private lemma thermalKernel1D_strictAntiOn {u xi w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    StrictAntiOn (fun d : ℝ => thermalKernel1D u (xi + d) xi w) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun d => thermalKernel1D u (xi + d) xi w
  let f' : ℝ → ℝ := fun d =>
    Real.exp (-(u * (w / 2 + d)) ^ 2) - Real.exp (-(u * (w / 2 - d)) ^ 2)
  have hderiv : ∀ d : ℝ, HasDerivAt f (f' d) d := by
    intro d
    have h1 : HasDerivAt (fun t : ℝ => u * (w / 2 - (xi + t - xi))) (-u) d := by
      have hd : HasDerivAt (fun t : ℝ => w / 2 - (xi + t - xi)) (-1) d := by
        simpa using ((hasDerivAt_id d).const_add xi |>.sub_const xi).const_sub (w / 2)
      simpa using hd.const_mul u
    have h2 : HasDerivAt (fun t : ℝ => u * (w / 2 + (xi + t - xi))) u d := by
      have hd : HasDerivAt (fun t : ℝ => w / 2 + (xi + t - xi)) 1 d := by
        simpa using ((hasDerivAt_id d).const_add xi |>.sub_const xi).const_add (w / 2)
      simpa using hd.const_mul u
    have he1 := (TauCeti.Real.hasDerivAt_erf (u * (w / 2 - (xi + d - xi)))).comp d h1
    have he2 := (TauCeti.Real.hasDerivAt_erf (u * (w / 2 + (xi + d - xi)))).comp d h2
    have hsum := (he1.add he2).const_mul (√Real.pi / (2 * u))
    convert hsum using 1
    · ext t; simp [f, thermalKernel1D_def]
    · dsimp [f']
      have hπ : √Real.pi ≠ 0 := by positivity
      have hsub1 : w / 2 - (xi + d - xi) = w / 2 - d := by ring
      have hadd1 : w / 2 + (xi + d - xi) = w / 2 + d := by ring
      rw [hsub1, hadd1]; field_simp [hu.ne']; ring
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun d => (hderiv d).continuousAt))
    fun d hd => ?_
  rw [interior_Ici] at hd
  have hd0 : 0 < d := Set.mem_Ioi.mp hd
  rw [(hderiv d).deriv]; dsimp [f']
  rw [sub_neg, Real.exp_lt_exp, neg_lt_neg_iff, mul_pow, mul_pow]
  exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_pos hu)

private lemma thermalKernel1D_strict_lt_of_abs_lt {u x₁ x₂ xi w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hdist : |x₁ - xi| < |x₂ - xi|) :
    thermalKernel1D u x₂ xi w < thermalKernel1D u x₁ xi w := by
  have hsym : ∀ x : ℝ, thermalKernel1D u x xi w = thermalKernel1D u (xi + |x - xi|) xi w := fun x =>
    (le_total xi x).elim (fun hx => by rw [abs_of_nonneg (sub_nonneg.mpr hx), add_sub_cancel])
      fun hx => by
        rw [abs_of_nonpos (sub_nonpos.mpr hx), show xi + -(x - xi) = 2 * xi - x by ring,
          thermalKernel1D_symm]
  rw [hsym x₁, hsym x₂]
  exact thermalKernel1D_strictAntiOn hu hw (Set.mem_Ici.mpr (abs_nonneg _))
    (Set.mem_Ici.mpr (abs_nonneg _)) hdist

/-- Strict radial decay of `compactChipletThermal` in horizontal distance `|x - xi|`: for
`a, lx, ly, w, h > 0`, moving farther from the chiplet center along `x` strictly decreases the
single-chiplet thermal contribution. -/
theorem compactChipletThermal_strictAnti_x {a lx ly xi yi w h x₁ x₂ y : ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hly : 0 < ly) (hw : 0 < w) (hh : 0 < h)
    (hdist : |x₁ - xi| < |x₂ - xi|) :
    compactChipletThermal a lx ly xi yi w h x₂ y <
      compactChipletThermal a lx ly xi yi w h x₁ y := by
  rw [compactChipletThermal_eq_integral ha, compactChipletThermal_eq_integral ha]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hwl : 0 < w / lx := div_pos hw hlx
  have hhl : 0 < h / ly := div_pos hh hly
  have hdist_l : |x₁ / lx - xi / lx| < |x₂ / lx - xi / lx| := by
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hlx]
    exact div_lt_div_of_pos_right hdist hlx
  let f₁ : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 * a ^ 2)) *
    thermalKernel1D u (x₁ / lx) (xi / lx) (w / lx) * thermalKernel1D u (y / ly) (yi / ly) (h / ly)
  let f₂ : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 * a ^ 2)) *
    thermalKernel1D u (x₂ / lx) (xi / lx) (w / lx) * thermalKernel1D u (y / ly) (yi / ly) (h / ly)
  have hlt_pt : ∀ u ∈ Set.Ioi (0 : ℝ), f₂ u < f₁ u := fun u hu =>
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (thermalKernel1D_strict_lt_of_abs_lt hu hwl hdist_l) (Real.exp_pos _))
      (thermalKernel1D_pos (x := y / ly) (xi := yi / ly) hu hhl)
  have hdiff_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ f₁ u - f₂ u := fun u hu =>
    sub_nonneg.mpr (hlt_pt u hu).le
  have hcont_k : ∀ z zi len : ℝ, ContinuousOn (fun u : ℝ => thermalKernel1D u z zi len)
      (Set.Icc 1 2) := fun z zi len =>
    ContinuousOn.mul
      (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun u hu =>
        mul_ne_zero two_ne_zero (zero_lt_one.trans_le hu.1).ne')
      ((TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn.add
        (TauCeti.Real.continuous_erf.comp (by fun_prop)).continuousOn)
  have hcont_f : ∀ x : ℝ, ContinuousOn (fun u : ℝ => Real.exp (-(u ^ 2 * a ^ 2)) *
      thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
      thermalKernel1D u (y / ly) (yi / ly) (h / ly)) (Set.Icc 1 2) := fun x =>
    ((Continuous.continuousOn (by fun_prop)).mul (hcont_k _ _ _)).mul (hcont_k _ _ _)
  have hpos_ioc : 0 < ∫ u in Set.Ioc (1 : ℝ) 2, (f₁ u - f₂ u) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact intervalIntegral.integral_pos (by norm_num) ((hcont_f x₁).sub (hcont_f x₂))
      (fun u hu => hdiff_nn u (zero_lt_one.trans hu.1))
      ⟨1, ⟨le_rfl, by norm_num⟩, sub_pos.mpr (hlt_pt 1 zero_lt_one)⟩
  have hint : ∀ x : ℝ, IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2 * a ^ 2)) *
      thermalKernel1D u (x / lx) (xi / lx) (w / lx) *
      thermalKernel1D u (y / ly) (yi / ly) (h / ly)) (Set.Ioi 0) := by
    intro x
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2 * a ^ 2)) * (w / lx) * (h / ly))
        (Set.Ioi 0) := by
      have hg0 : Integrable (fun u : ℝ => Real.exp (-(a ^ 2) * u ^ 2)) :=
        integrable_exp_neg_mul_sq (sq_pos_of_ne_zero ha.ne')
      have hg : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2 * a ^ 2))) (Set.Ioi 0) :=
        hg0.integrableOn.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
      exact (hg.mul_const (w / lx)).mul_const (h / ly)
    refine hdom.mono' ?_ ?_
    · have hmk : ∀ z zi len : ℝ, Measurable (fun u : ℝ => thermalKernel1D u z zi len) :=
        fun z zi len => (measurable_const.div (measurable_const.mul measurable_id)).mul
          ((TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)).add
            (TauCeti.Real.continuous_erf.measurable.comp (by fun_prop)))
      exact (((Continuous.measurable (by fun_prop)).mul (hmk _ _ _)).mul
        (hmk _ _ _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hkx0 := thermalKernel1D_nonneg (x := x / lx) (xi := xi / lx) hu hwl.le
      have hky0 := thermalKernel1D_nonneg (x := y / ly) (xi := yi / ly) hu hhl.le
      have hkx1 := thermalKernel1D_le_width (x := x / lx) (xi := xi / lx) hu hwl.le
      have hky1 := thermalKernel1D_le_width (x := y / ly) (xi := yi / ly) hu hhl.le
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hkx0) hky0)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hkx1 (Real.exp_pos _).le) hky1 hky0
        (mul_nonneg (Real.exp_pos _).le hwl.le)
  have hle_tot : ∫ u in Set.Ioc (1 : ℝ) 2, (f₁ u - f₂ u) ≤ ∫ u in Set.Ioi (0 : ℝ), (f₁ u - f₂ u) :=
    setIntegral_mono_set ((hint x₁).sub (hint x₂))
      (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn)
      (Eventually.of_forall fun u hu => zero_lt_one.trans hu.1)
  have hsub_int : ∫ u in Set.Ioi (0 : ℝ), (f₁ u - f₂ u) =
      (∫ u in Set.Ioi (0 : ℝ), f₁ u) - ∫ u in Set.Ioi (0 : ℝ), f₂ u :=
    integral_sub (hint x₁) (hint x₂)
  linarith

end ChipletPlacement

end

end

