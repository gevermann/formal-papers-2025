module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Pramanik, Timir Karmakar, "An
   investigation into the combined effect of steady and pulsatile flow within a wavy channel
   filled with an anisotropic porous medium", arXiv:2510.08729 (v1),
   https://arxiv.org/abs/2510.08729v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08729.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shear Stress Components, Time Averaging, and Pulsatile Boundary Layer Thickness

Formalization of Section 4 Table 1 (shear stress components and time averaging) and Section 4.3.1
(pulsatile boundary layer thickness, trig/radical equivalence, monotonicity, and clear-flow limit)
from Pramanik–Karmakar (`manuscript.tex:364-377, 548-569`) under standard Lean axioms.

## Main declarations

- `tauS`, `tauP`, `tauSP`, `tauAvg`, `tauAvgComplex`: dimensionless steady, pulsatile, combined,
  and time-averaged shear stress components (Table 1).
- `tauAvgComplex_eq_tauAvg`, `tauAvg_full_period`, `tauAvg_half_period`: equivalence of real and
  complex averaging formulas, full-period ($T = 2\pi/\Omega_p$) cancellation to `tauS`, and
  half-period ($T_p = \pi/\Omega_p$) average clarifying the period convention across Table 1 vs.
  Fig. 6 / Table 2 ($2T_p = 2\pi/\mathrm{Wo}$).
- `blDecayS`, `pulsBoundaryLayer`, `re_sqrt_puls_eq_blDecayS`, `blDecayS_eq_radical`: boundary
  layer decay rate $S$, thickness $\delta_{\mathrm{puls}} = 1 / S$, and equivalence with
  $\Re\sqrt{(i\,\mathrm{Wo} + \alpha^2)/M}$ and
  $\sqrt{(\sqrt{\alpha^4+\mathrm{Wo}^2}+\alpha^2)/(2M)}$.
- `pulsBoundaryLayer_strictAntiOn_wo`, `pulsBoundaryLayer_strictAntiOn_alpha`,
  `pulsBoundaryLayer_strictMonoOn_da`, `pulsBoundaryLayer_strictMonoOn_M`: strict monotonicity in
  $\mathrm{Wo}$, $\alpha$ (and $Da = \alpha^{-2}$), and viscosity ratio $M$.
- `tendsto_blDecayS_clearFlow`, `tendsto_pulsBoundaryLayer_clearFlow`,
  `tendsto_inv_re_sqrt_puls_clearFlow`: clear-flow limit
  $\delta_{\mathrm{puls}} \to \sqrt{2/\mathrm{Wo}}$ as $\alpha \to 0$ and $M = 1$.

## Source correspondence

- `manuscript.tex:364-377` (Section 4, Table 1: various shear stress components).
- `manuscript.tex:548-569` (Section 4.3.1: pulsatile boundary layer thickness).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter Real Set
open scoped Topology

/-! ### Section 4 Table 1: Shear Stress Components and Time Averaging -/

/-- Steady-state dimensionless shear stress component
$\tau_{xy}^s = \partial_y u^s + \delta^2 \partial_x v^s$ (`manuscript.tex:369`, Table 1). -/
def tauS (δ : ℝ) (us vs : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  partialY us x y + δ ^ 2 * partialX vs x y

theorem tauS_def (δ : ℝ) (us vs : ℝ → ℝ → ℝ) :
    tauS δ us vs = fun x y ↦ partialY us x y + δ ^ 2 * partialX vs x y := by rfl

@[simp]
theorem tauS_apply (δ : ℝ) (us vs : ℝ → ℝ → ℝ) (x y : ℝ) :
    tauS δ us vs x y = partialY us x y + δ ^ 2 * partialX vs x y := by rfl

/-- Pulsatile dimensionless shear stress component
$\tau_{xy}^p = (\partial_y u^p + \delta^2 \partial_x v^p) e^{i \Omega_p t}$
(`manuscript.tex:370`, Table 1). -/
def tauP (Ωp δ : ℝ) (up vp : ℝ → ℝ → ℂ) (x y t : ℝ) : ℂ :=
  (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y) *
    Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))

theorem tauP_def (Ωp δ : ℝ) (up vp : ℝ → ℝ → ℂ) :
    tauP Ωp δ up vp = fun x y t ↦
      (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y) *
        Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) := by rfl

@[simp]
theorem tauP_apply (Ωp δ : ℝ) (up vp : ℝ → ℝ → ℂ) (x y t : ℝ) :
    tauP Ωp δ up vp x y t =
      (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y) *
        Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) := by rfl

/-- Combined steady and pulsatile shear stress
$\tau_{xy}^{sp} = \Re(\tau_{xy}^s + \chi \tau_{xy}^p)$ (`manuscript.tex:371`, Table 1). -/
def tauSP (Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y t : ℝ) : ℝ :=
  tauS δ us vs x y + χ * (tauP Ωp δ up vp x y t).re

theorem tauSP_def (Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) :
    tauSP Ωp χ δ us vs up vp = fun x y t ↦
      tauS δ us vs x y + χ * (tauP Ωp δ up vp x y t).re := by rfl

@[simp]
theorem tauSP_apply (Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y t : ℝ) :
    tauSP Ωp χ δ us vs up vp x y t =
      tauS δ us vs x y + χ * (tauP Ωp δ up vp x y t).re := by rfl

/-- Equivalence of `tauSP` with the real part of the complex superposition
$\tau_{xy}^s + \chi \tau_{xy}^p$ in Table 1 (`manuscript.tex:371`). -/
theorem tauSP_eq_re_complex (Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ)
    (x y t : ℝ) :
    tauSP Ωp χ δ us vs up vp x y t =
      (((tauS δ us vs x y : ℝ) : ℂ) + (χ : ℂ) * tauP Ωp δ up vp x y t).re := by
  rw [tauSP_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Time-averaged shear stress over $[0, T]$ (`manuscript.tex:372`, Table 1). -/
def tauAvg (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, tauSP Ωp χ δ us vs up vp x y t

theorem tauAvg_def (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) :
    tauAvg T Ωp χ δ us vs up vp = fun x y ↦
      (1 / T) * ∫ t in (0 : ℝ)..T, tauSP Ωp χ δ us vs up vp x y t := by rfl

@[simp]
theorem tauAvg_apply (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    tauAvg T Ωp χ δ us vs up vp x y =
      (1 / T) * ∫ t in (0 : ℝ)..T, tauSP Ωp χ δ us vs up vp x y t := by rfl

/-- Literal complex-integral form of Table 1 time-averaged shear stress
$\Re\big(\frac{1}{T}\int_0^T (\tau_{xy}^s + \chi \tau_{xy}^p)\,dt\big)$
(`manuscript.tex:372`). -/
def tauAvgComplex (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) : ℝ :=
  ((1 / T : ℝ) • ∫ t in (0 : ℝ)..T,
    (((tauS δ us vs x y : ℝ) : ℂ) + (χ : ℂ) * tauP Ωp δ up vp x y t)).re

theorem tauAvgComplex_def (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) :
    tauAvgComplex T Ωp χ δ us vs up vp = fun x y ↦
      ((1 / T : ℝ) • ∫ t in (0 : ℝ)..T,
        (((tauS δ us vs x y : ℝ) : ℂ) + (χ : ℂ) * tauP Ωp δ up vp x y t)).re := by rfl

@[simp]
theorem tauAvgComplex_apply (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ)
    (x y : ℝ) :
    tauAvgComplex T Ωp χ δ us vs up vp x y =
      ((1 / T : ℝ) • ∫ t in (0 : ℝ)..T,
        (((tauS δ us vs x y : ℝ) : ℂ) + (χ : ℂ) * tauP Ωp δ up vp x y t)).re := by rfl

/-- Equivalence between `tauAvgComplex` and `tauAvg` via commutation of `Complex.reCLM` with
the interval Bochner integral. -/
theorem tauAvgComplex_eq_tauAvg (T Ωp χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ)
    (x y : ℝ) :
    tauAvgComplex T Ωp χ δ us vs up vp x y = tauAvg T Ωp χ δ us vs up vp x y := by
  let S : ℂ := partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y
  let f : ℝ → ℂ := fun t ↦
    ((tauS δ us vs x y : ℝ) : ℂ) + (χ : ℂ) * tauP Ωp δ up vp x y t
  have hf_eq : f = fun t ↦
      ((tauS δ us vs x y : ℝ) : ℂ) +
        (χ : ℂ) * (S * Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))) := by
    funext t; simp [f, S, tauP_apply]
  have hf_cont : Continuous f := by
    rw [hf_eq]
    refine continuous_const.add (continuous_const.mul (continuous_const.mul ?_))
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 T :=
    hf_cont.intervalIntegrable 0 T
  have hcomm : (∫ t in (0 : ℝ)..T, f t).re = ∫ t in (0 : ℝ)..T, (f t).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hf_int).symm
  have hre : (fun t ↦ (f t).re) = fun t ↦ tauSP Ωp χ δ us vs up vp x y t := by
    funext t; exact (tauSP_eq_re_complex Ωp χ δ us vs up vp x y t).symm
  rw [tauAvgComplex_apply, tauAvg_apply]
  change ((1 / T : ℝ) • ∫ t in (0 : ℝ)..T, f t).re =
    (1 / T) * ∫ t in (0 : ℝ)..T, tauSP Ωp χ δ us vs up vp x y t
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hcomm, hre]

/-- Trigonometric expansion of the real part of `tauP`. -/
theorem tauP_re_eq (Ωp δ : ℝ) (up vp : ℝ → ℝ → ℂ) (x y t : ℝ) :
    (tauP Ωp δ up vp x y t).re =
      (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).re * Real.cos (Ωp * t) -
        (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).im * Real.sin (Ωp * t) := by
  let S : ℂ := partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y
  have hexp : Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ)) =
      ((Real.cos (Ωp * t) : ℝ) : ℂ) + ((Real.sin (Ωp * t) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [tauP_apply]
  change (S * Complex.exp (Complex.I * ((Ωp * t : ℝ) : ℂ))).re =
    S.re * Real.cos (Ωp * t) - S.im * Real.sin (Ωp * t)
  rw [hexp]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Interval integral of `t ↦ cos (ω * t)` on `[0, T]` for `ω ≠ 0`. -/
theorem intervalIntegral_cos_mul {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.cos (ω * t) = Real.sin (ω * T) / ω := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hlin).div_const ω
    convert hsin using 1
    · rfl
    · field_simp [hω]
  have hint : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hint.intervalIntegrable 0 T)]
  simp

/-- Interval integral of `t ↦ sin (ω * t)` on `[0, T]` for `ω ≠ 0`. -/
theorem intervalIntegral_sin_mul {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.sin (ω * t) = (1 - Real.cos (ω * T)) / ω := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hcos := (((Real.hasDerivAt_cos (ω * t)).comp t hlin).neg).div_const ω
    convert hcos using 1
    · rfl
    · field_simp [hω]
  have hint : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hint.intervalIntegrable 0 T)]
  simp only [mul_zero, Real.cos_zero]
  ring

/-- Exact closed-form evaluation of `∫ t in 0..T, tauSP` in terms of `cos` and `sin` averages for
`Ωp ≠ 0`. -/
theorem integral_tauSP_eq {Ωp : ℝ} (hΩp : Ωp ≠ 0) (T χ δ : ℝ)
    (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    ∫ t in (0 : ℝ)..T, tauSP Ωp χ δ us vs up vp x y t =
      T * tauS δ us vs x y +
        χ * ((partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).re * (Real.sin (Ωp * T) / Ωp) -
          (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).im *
            ((1 - Real.cos (Ωp * T)) / Ωp)) := by
  let S : ℂ := partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y
  have hcos_int : IntervalIntegrable (fun t ↦ Real.cos (Ωp * t)) MeasureTheory.volume 0 T :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hsin_int : IntervalIntegrable (fun t ↦ Real.sin (Ωp * t)) MeasureTheory.volume 0 T :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hc_int : IntervalIntegrable (fun _ : ℝ ↦ tauS δ us vs x y) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have hosc_int : IntervalIntegrable
      (fun t ↦ χ * (S.re * Real.cos (Ωp * t) - S.im * Real.sin (Ωp * t)))
      MeasureTheory.volume 0 T :=
    ((hcos_int.const_mul S.re).sub (hsin_int.const_mul S.im)).const_mul χ
  have hcongr : (fun t ↦ tauSP Ωp χ δ us vs up vp x y t) =
      fun t ↦ tauS δ us vs x y + χ * (S.re * Real.cos (Ωp * t) - S.im * Real.sin (Ωp * t)) := by
    funext t; rw [tauSP_apply, tauP_re_eq]
  rw [hcongr, intervalIntegral.integral_add hc_int hosc_int, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hcos_int.const_mul S.re) (hsin_int.const_mul S.im),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_cos_mul hΩp T, intervalIntegral_sin_mul hΩp T]

/-- Full-period time average of Table 1 shear stress (`manuscript.tex:372`): over a complete
pulsation period $T = 2\pi / \Omega_p$ ($\Omega_p \neq 0$), the oscillatory component averages to
zero and $\tau_{\mathrm{avg}} = \tau_{xy}^s$. -/
theorem tauAvg_full_period {T Ωp : ℝ} (hΩp : Ωp ≠ 0) (hT : T = 2 * Real.pi / Ωp)
    (χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    tauAvg T Ωp χ δ us vs up vp x y = tauS δ us vs x y := by
  have harg : Ωp * T = 2 * Real.pi := by rw [hT]; field_simp [hΩp]
  rw [tauAvg_apply, integral_tauSP_eq hΩp T χ δ us vs up vp x y, harg, Real.sin_two_pi,
    Real.cos_two_pi, zero_div, sub_self, zero_div, mul_zero, mul_zero, sub_zero, mul_zero,
    add_zero, hT]
  field_simp [hΩp, Real.pi_ne_zero]

/-- Full-period cancellation for the complex-integral formulation `tauAvgComplex`. -/
theorem tauAvgComplex_full_period {T Ωp : ℝ} (hΩp : Ωp ≠ 0) (hT : T = 2 * Real.pi / Ωp)
    (χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    tauAvgComplex T Ωp χ δ us vs up vp x y = tauS δ us vs x y := by
  rw [tauAvgComplex_eq_tauAvg]
  exact tauAvg_full_period hΩp hT χ δ us vs up vp x y

/-- Half-period time average over $T_p = \pi / \Omega_p$ ($\Omega_p > 0$): the cosine integral
vanishes while the sine integral yields $2 / \Omega_p$, producing an additional imaginary-part
contribution $-\frac{2\chi}{\pi} \Im(\partial_y u^p + \delta^2 \partial_x v^p)$. This clarifies
that Table 1 $T_p$ denotes the full period $2\pi / \Omega_p$, whereas Fig. 6 and Table 2 write
$2 T_p = 2\pi / \mathrm{Wo}$. -/
theorem tauAvg_half_period {T Ωp : ℝ} (hΩp : 0 < Ωp) (hT : T = Real.pi / Ωp)
    (χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    tauAvg T Ωp χ δ us vs up vp x y =
      tauS δ us vs x y -
        (2 * χ / Real.pi) * (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).im := by
  have harg : Ωp * T = Real.pi := by rw [hT]; field_simp [hΩp.ne']
  rw [tauAvg_apply, integral_tauSP_eq hΩp.ne' T χ δ us vs up vp x y, harg, Real.sin_pi,
    Real.cos_pi, zero_div, mul_zero, zero_sub, hT]
  field_simp [hΩp.ne', Real.pi_ne_zero]
  ring

/-- Half-period time average for the complex-integral formulation `tauAvgComplex`. -/
theorem tauAvgComplex_half_period {T Ωp : ℝ} (hΩp : 0 < Ωp) (hT : T = Real.pi / Ωp)
    (χ δ : ℝ) (us vs : ℝ → ℝ → ℝ) (up vp : ℝ → ℝ → ℂ) (x y : ℝ) :
    tauAvgComplex T Ωp χ δ us vs up vp x y =
      tauS δ us vs x y -
        (2 * χ / Real.pi) * (partialY up x y + (δ ^ 2 : ℂ) * partialX vp x y).im := by
  rw [tauAvgComplex_eq_tauAvg]
  exact tauAvg_half_period hΩp hT χ δ us vs up vp x y

/-! ### Section 4.3.1: Pulsatile Boundary Layer Thickness -/

/-- Decay rate parameter $S = \frac{1}{\sqrt{M}} (\alpha^4 + \mathrm{Wo}^2)^{1/4}
\cos\big(\frac{1}{2} \arctan(\mathrm{Wo} / \alpha^2)\big)$ (`manuscript.tex:566`). -/
def blDecayS (M α Wo : ℝ) : ℝ :=
  (1 / Real.sqrt M) * (α ^ 4 + Wo ^ 2) ^ ((1 : ℝ) / 4) *
    Real.cos ((1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2))

theorem blDecayS_def (M α Wo : ℝ) :
    blDecayS M α Wo =
      (1 / Real.sqrt M) * (α ^ 4 + Wo ^ 2) ^ ((1 : ℝ) / 4) *
        Real.cos ((1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2)) := by rfl

@[simp]
theorem blDecayS_apply (M α Wo : ℝ) :
    blDecayS M α Wo =
      (1 / Real.sqrt M) * (α ^ 4 + Wo ^ 2) ^ ((1 : ℝ) / 4) *
        Real.cos ((1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2)) := by rfl

/-- Pulsatile boundary layer thickness $\delta_{\mathrm{puls}} = 1 / S$
(`manuscript.tex:564`). -/
def pulsBoundaryLayer (M α Wo : ℝ) : ℝ := 1 / blDecayS M α Wo

theorem pulsBoundaryLayer_def (M α Wo : ℝ) :
    pulsBoundaryLayer M α Wo = 1 / blDecayS M α Wo := by rfl

@[simp]
theorem pulsBoundaryLayer_apply (M α Wo : ℝ) :
    pulsBoundaryLayer M α Wo = 1 / blDecayS M α Wo := by rfl

/-- Algebraic radical formula for the real part of $\sqrt{(i\,\mathrm{Wo} + \alpha^2)/M}$
for any $M > 0$ and $\alpha, \mathrm{Wo} \in \mathbb{R}$. -/
theorem re_sqrt_puls_eq_radical {M : ℝ} (hM : 0 < M) (α Wo : ℝ) :
    (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (M : ℂ))).re =
      Real.sqrt ((Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2) / (2 * M)) := by
  set z : ℂ := (Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (M : ℂ)
  have hz_re : z.re = α ^ 2 / M := by
    simp only [z, Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz_im : z.im = Wo / M := by
    simp only [z, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnormSq : Complex.normSq z = (α ^ 4 + Wo ^ 2) / M ^ 2 := by
    rw [Complex.normSq_apply, hz_re, hz_im]
    ring
  have hnorm : ‖z‖ = Real.sqrt (α ^ 4 + Wo ^ 2) / M := by
    rw [Complex.norm_def, hnormSq, Real.sqrt_div (by positivity), Real.sqrt_sq hM.le]
  have hre_sqrt : (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
    rw [Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
    have him0 : ((if 0 ≤ z.im then (1 : ℂ) else -1) *
        (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * Complex.I).re = 0 := by
      split_ifs <;> simp
    rw [him0, add_zero]
  rw [hre_sqrt, hnorm, hz_re]
  congr 1
  field_simp [hM.ne']

/-- Radical identity for `blDecayS`: for $M > 0$ and $\alpha \neq 0$,
$S = \sqrt{(\sqrt{\alpha^4 + \mathrm{Wo}^2} + \alpha^2) / (2 M)}$. -/
theorem blDecayS_eq_radical {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) :
    blDecayS M α Wo = Real.sqrt ((Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2) / (2 * M)) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hα4 : 0 < α ^ 4 := by positivity
  have hR_pos : 0 < Real.sqrt (α ^ 4 + Wo ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hθ_mem := Real.arctan_mem_Ioo (Wo / α ^ 2)
  have hcos_half : Real.cos ((1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2)) =
      Real.sqrt ((1 + Real.cos (Real.arctan (Wo / α ^ 2))) / 2) := by
    have hdiv : (1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2) = Real.arctan (Wo / α ^ 2) / 2 := by ring
    rw [hdiv]
    exact Real.cos_half
      (by linarith [Real.pi_pos, hθ_mem.1]) (by linarith [Real.pi_pos, hθ_mem.2])
  have hsqrt1u : Real.sqrt (1 + (Wo / α ^ 2) ^ 2) = Real.sqrt (α ^ 4 + Wo ^ 2) / α ^ 2 := by
    have heq : 1 + (Wo / α ^ 2) ^ 2 = (α ^ 4 + Wo ^ 2) / (α ^ 2) ^ 2 := by
      field_simp [hα2.ne']
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hα2.le]
  have hcos_atan : Real.cos (Real.arctan (Wo / α ^ 2)) =
      α ^ 2 / Real.sqrt (α ^ 4 + Wo ^ 2) := by
    rw [Real.cos_arctan, hsqrt1u, one_div_div]
  have hcos_eq : Real.cos ((1 / 2 : ℝ) * Real.arctan (Wo / α ^ 2)) =
      Real.sqrt ((Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2) / (2 * Real.sqrt (α ^ 4 + Wo ^ 2))) := by
    rw [hcos_half, hcos_atan]
    congr 1
    field_simp [hR_pos.ne']
  have hrpow : (α ^ 4 + Wo ^ 2) ^ ((1 : ℝ) / 4) =
      Real.sqrt (Real.sqrt (α ^ 4 + Wo ^ 2)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  have h1M : (1 : ℝ) / Real.sqrt M = Real.sqrt (1 / M) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [blDecayS_apply, h1M, hrpow, hcos_eq,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hM.ne', hR_pos.ne']

/-- Main Section 4.3.1 identity (`manuscript.tex:562, 566`): for $M > 0$ and $\alpha \neq 0$,
$\Re\sqrt{(i\,\mathrm{Wo} + \alpha^2)/M} = S$. -/
theorem re_sqrt_puls_eq_blDecayS {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) :
    (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (M : ℂ))).re =
      blDecayS M α Wo := by
  rw [re_sqrt_puls_eq_radical hM α Wo, blDecayS_eq_radical hM hα Wo]

/-- Equivalence between Eq. (562) and Eq. (564) (`manuscript.tex:562-566`):
$1 / \Re\sqrt{(i\,\mathrm{Wo} + \alpha^2)/M} = \delta_{\mathrm{puls}}$. -/
theorem inv_re_sqrt_puls_eq_pulsBoundaryLayer {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) :
    1 / (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (M : ℂ))).re =
      pulsBoundaryLayer M α Wo := by
  rw [re_sqrt_puls_eq_blDecayS hM hα Wo, pulsBoundaryLayer_apply]

/-- Relation between the Section 4.3.1 boundary-layer decay rate and `xiParam` from
`Defs.lean`. -/
theorem blDecayS_eq_re_xiParam_div {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) :
    blDecayS M α Wo = (xiParam α Wo).re / Real.sqrt M := by
  rw [blDecayS_eq_radical hM hα Wo]
  have h1 : (xiParam α Wo).re =
      Real.sqrt ((Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2) / 2) := by
    have hre := re_sqrt_puls_eq_radical zero_lt_one α Wo
    have hcast : ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / ((1 : ℝ) : ℂ)) =
        (α ^ 2 : ℂ) + Complex.I * (Wo : ℂ) := by
      push_cast; ring
    rw [hcast, ← xiParam_def] at hre
    simpa using hre
  rw [h1, ← Real.sqrt_sq (Real.sqrt_nonneg M), ← Real.sqrt_div (by positivity)]
  congr 1
  rw [Real.sq_sqrt hM.le]
  ring

/-- Strict positivity of `blDecayS M α Wo` whenever $M > 0$ and $\alpha \neq 0$. -/
theorem blDecayS_pos {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) : 0 < blDecayS M α Wo := by
  rw [blDecayS_eq_radical hM hα Wo]
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  exact Real.sqrt_pos.mpr
    (div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hα2) (by linarith))

/-- Strict positivity of `pulsBoundaryLayer M α Wo` whenever $M > 0$ and $\alpha \neq 0$. -/
theorem pulsBoundaryLayer_pos {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) (Wo : ℝ) :
    0 < pulsBoundaryLayer M α Wo := by
  rw [pulsBoundaryLayer_apply]
  exact div_pos zero_lt_one (blDecayS_pos hM hα Wo)

/-! ### Monotonicity in `Wo`, `α` (`Da`), and `M` -/

/-- `blDecayS M α` is strictly increasing in the Womersley number $\mathrm{Wo} \ge 0$. -/
theorem blDecayS_strictMonoOn_wo {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) :
    StrictMonoOn (blDecayS M α) (Ici (0 : ℝ)) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [blDecayS_eq_radical hM hα w₁, blDecayS_eq_radical hM hα w₂]
  have hw1_nn : 0 ≤ w₁ := hw₁
  have hsq : w₁ ^ 2 < w₂ ^ 2 := by nlinarith
  have hrad : Real.sqrt (α ^ 4 + w₁ ^ 2) < Real.sqrt (α ^ 4 + w₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

/-- `pulsBoundaryLayer M α` is strictly decreasing in $\mathrm{Wo} \ge 0$. -/
theorem pulsBoundaryLayer_strictAntiOn_wo {M α : ℝ} (hM : 0 < M) (hα : α ≠ 0) :
    StrictAntiOn (pulsBoundaryLayer M α) (Ici (0 : ℝ)) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  rw [pulsBoundaryLayer_apply, pulsBoundaryLayer_apply]
  exact one_div_lt_one_div_of_lt (blDecayS_pos hM hα w₁)
    (blDecayS_strictMonoOn_wo hM hα hw₁ hw₂ hlt)

/-- `blDecayS M · Wo` is strictly increasing in $\alpha > 0$. -/
theorem blDecayS_strictMonoOn_alpha {M : ℝ} (hM : 0 < M) (Wo : ℝ) :
    StrictMonoOn (fun α : ℝ ↦ blDecayS M α Wo) (Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [blDecayS_eq_radical hM (ne_of_gt hα₁) Wo, blDecayS_eq_radical hM (ne_of_gt hα₂) Wo]
  have hsq2 : α₁ ^ 2 < α₂ ^ 2 := by nlinarith [mem_Ioi.mp hα₁]
  have hsq4 : α₁ ^ 4 < α₂ ^ 4 := by
    calc α₁ ^ 4 = (α₁ ^ 2) ^ 2 := by ring
      _ < (α₂ ^ 2) ^ 2 := by nlinarith [mem_Ioi.mp hα₁]
      _ = α₂ ^ 4 := by ring
  have hrad : Real.sqrt (α₁ ^ 4 + Wo ^ 2) < Real.sqrt (α₂ ^ 4 + Wo ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  exact div_lt_div_of_pos_right (add_lt_add hrad hsq2) (by linarith)

/-- `pulsBoundaryLayer M · Wo` is strictly decreasing in $\alpha > 0$. -/
theorem pulsBoundaryLayer_strictAntiOn_alpha {M : ℝ} (hM : 0 < M) (Wo : ℝ) :
    StrictAntiOn (fun α : ℝ ↦ pulsBoundaryLayer M α Wo) (Ioi (0 : ℝ)) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [pulsBoundaryLayer_apply, pulsBoundaryLayer_apply]
  exact one_div_lt_one_div_of_lt (blDecayS_pos hM (ne_of_gt hα₁) Wo)
    (blDecayS_strictMonoOn_alpha hM Wo hα₁ hα₂ hlt)

/-- Increasing Darcy number $Da = \alpha^{-2} > 0$ (higher permeability) strictly thickens the
pulsatile boundary layer $\delta_{\mathrm{puls}}$. -/
theorem pulsBoundaryLayer_strictMonoOn_da {M : ℝ} (hM : 0 < M) (Wo : ℝ) :
    StrictMonoOn (fun Da : ℝ ↦ pulsBoundaryLayer M (1 / Real.sqrt Da) Wo) (Ioi (0 : ℝ)) := by
  intro Da₁ hDa₁ Da₂ hDa₂ hlt
  have hs1 : 0 < Real.sqrt Da₁ := Real.sqrt_pos.mpr hDa₁
  have hs_lt : Real.sqrt Da₁ < Real.sqrt Da₂ := Real.sqrt_lt_sqrt (le_of_lt hDa₁) hlt
  have hα_lt : 1 / Real.sqrt Da₂ < 1 / Real.sqrt Da₁ := one_div_lt_one_div_of_lt hs1 hs_lt
  have hα2 : 0 < 1 / Real.sqrt Da₂ := div_pos zero_lt_one (Real.sqrt_pos.mpr hDa₂)
  have hα1 : 0 < 1 / Real.sqrt Da₁ := div_pos zero_lt_one hs1
  exact pulsBoundaryLayer_strictAntiOn_alpha hM Wo hα2 hα1 hα_lt

/-- `blDecayS · α Wo` is strictly decreasing in the viscosity ratio $M > 0$. -/
theorem blDecayS_strictAntiOn_M {α : ℝ} (hα : α ≠ 0) (Wo : ℝ) :
    StrictAntiOn (fun M : ℝ ↦ blDecayS M α Wo) (Ioi (0 : ℝ)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  dsimp only
  rw [blDecayS_eq_radical hM₁ hα Wo, blDecayS_eq_radical hM₂ hα Wo]
  have hnum_pos : 0 < Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sq_pos_of_ne_zero hα)
  refine Real.sqrt_lt_sqrt (div_nonneg hnum_pos.le (by linarith [mem_Ioi.mp hM₂])) ?_
  exact div_lt_div_of_pos_left hnum_pos (by linarith [mem_Ioi.mp hM₁])
    (by linarith [mem_Ioi.mp hM₁])

/-- `pulsBoundaryLayer · α Wo` is strictly increasing in the viscosity ratio $M > 0$. -/
theorem pulsBoundaryLayer_strictMonoOn_M {α : ℝ} (hα : α ≠ 0) (Wo : ℝ) :
    StrictMonoOn (fun M : ℝ ↦ pulsBoundaryLayer M α Wo) (Ioi (0 : ℝ)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  dsimp only
  rw [pulsBoundaryLayer_apply, pulsBoundaryLayer_apply]
  exact one_div_lt_one_div_of_lt (blDecayS_pos hM₂ hα Wo)
    (blDecayS_strictAntiOn_M hα Wo hM₁ hM₂ hlt)

/-! ### Clear-Flow Limit (`α → 0`, `M = 1`) -/

/-- At $\alpha = 0$ and $M = 1$, Lean's totalized division `Wo / 0 = 0` gives
`blDecayS 1 0 Wo = √Wo ≠ √(Wo / 2)` for $\mathrm{Wo} > 0$, explaining why the `arctan` formula
requires a punctured neighborhood `nhdsWithin 0 ({0}ᶜ)` for the clear-flow limit. -/
theorem blDecayS_one_zero {Wo : ℝ} (hWo : 0 ≤ Wo) : blDecayS 1 0 Wo = Real.sqrt Wo := by
  have hpow : ((0 : ℝ) ^ 4 + Wo ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt Wo := by
    have hsq : Wo ^ 2 = Wo ^ (2 : ℝ) := by norm_cast
    rw [zero_pow (by norm_num), zero_add, hsq, ← Real.rpow_mul hWo, Real.sqrt_eq_rpow]
    norm_num
  rw [blDecayS_apply, hpow]
  simp

/-- Unrestricted clear-flow limit of the Eq. (562) decay rate: for $\mathrm{Wo} > 0$ and
$M = 1$, $\Re\sqrt{(i\,\mathrm{Wo} + \alpha^2) / 1} \to \sqrt{\mathrm{Wo} / 2}$ on `nhds 0`. -/
theorem tendsto_re_sqrt_puls_clearFlow {Wo : ℝ} (hWo : 0 < Wo) :
    Tendsto
      (fun α : ℝ ↦
        (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (1 : ℂ))).re)
      (nhds 0) (nhds (Real.sqrt (Wo / 2))) := by
  let g : ℝ → ℝ := fun α ↦ Real.sqrt ((Real.sqrt (α ^ 4 + Wo ^ 2) + α ^ 2) / 2)
  have hg_cont : Continuous g := by
    refine Real.continuous_sqrt.comp (Continuous.div_const ?_ 2)
    exact (Real.continuous_sqrt.comp ((continuous_pow 4).add continuous_const)).add
      (continuous_pow 2)
  have hg_at0 : g 0 = Real.sqrt (Wo / 2) := by simp [g, Real.sqrt_sq hWo.le]
  have heq : (fun α : ℝ ↦
      (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (1 : ℂ))).re) = g := by
    funext α
    simpa [g] using re_sqrt_puls_eq_radical zero_lt_one α Wo
  rw [heq]
  exact hg_at0 ▸ hg_cont.tendsto 0

/-- Clear-flow limit of the decay rate parameter (`manuscript.tex:568`): as $\alpha \to 0$
($\alpha \neq 0$) with $M = 1$ and $\mathrm{Wo} > 0$, `blDecayS 1 α Wo` tends to
$\sqrt{\mathrm{Wo} / 2}$. -/
theorem tendsto_blDecayS_clearFlow {Wo : ℝ} (hWo : 0 < Wo) :
    Tendsto (fun α : ℝ ↦ blDecayS 1 α Wo)
      (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) (nhds (Real.sqrt (Wo / 2))) := by
  refine ((tendsto_re_sqrt_puls_clearFlow hWo).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact re_sqrt_puls_eq_blDecayS zero_lt_one hα Wo

/-- Clear-flow limit of the pulsatile boundary layer thickness (`manuscript.tex:568`): as
$\alpha \to 0$ ($\alpha \neq 0$) with $M = 1$ and $\mathrm{Wo} > 0$, `pulsBoundaryLayer 1 α Wo`
tends to $\sqrt{2 / \mathrm{Wo}}$. -/
theorem tendsto_pulsBoundaryLayer_clearFlow {Wo : ℝ} (hWo : 0 < Wo) :
    Tendsto (fun α : ℝ ↦ pulsBoundaryLayer 1 α Wo) (nhdsWithin 0 ({(0 : ℝ)}ᶜ))
      (nhds (Real.sqrt (2 / Wo))) := by
  have hlim_ne : Real.sqrt (Wo / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hdiv : (Real.sqrt (Wo / 2))⁻¹ = Real.sqrt (2 / Wo) := by
    rw [← one_div, Real.sqrt_div hWo.le, one_div_div, ← Real.sqrt_div (by norm_num)]
  simpa only [pulsBoundaryLayer_apply, one_div, hdiv] using
    (tendsto_blDecayS_clearFlow hWo).inv₀ hlim_ne

/-- Unrestricted clear-flow limit of the Eq. (562) complex square-root formula: for
$\mathrm{Wo} > 0$ and $M = 1$,
$1 / \Re\sqrt{(i\,\mathrm{Wo} + \alpha^2) / 1} \to \sqrt{2 / \mathrm{Wo}}$ on the full
neighborhood `nhds 0`. -/
theorem tendsto_inv_re_sqrt_puls_clearFlow {Wo : ℝ} (hWo : 0 < Wo) :
    Tendsto
      (fun α : ℝ ↦
        1 / (Complex.sqrt ((Complex.I * (Wo : ℂ) + ((α ^ 2 : ℝ) : ℂ)) / (1 : ℂ))).re)
      (nhds 0) (nhds (Real.sqrt (2 / Wo))) := by
  have hlim_ne : Real.sqrt (Wo / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hdiv : (Real.sqrt (Wo / 2))⁻¹ = Real.sqrt (2 / Wo) := by
    rw [← one_div, Real.sqrt_div hWo.le, one_div_div, ← Real.sqrt_div (by norm_num)]
  simpa only [one_div, hdiv] using (tendsto_re_sqrt_puls_clearFlow hWo).inv₀ hlim_ne

end Papers.arxiv_2510_08729

end
