module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofeng Cai, Linghui Kong, Dmitri Kuzmin,
   Li Shan, "Asymptotic-preserving conservative semi-Lagrangian discontinuous Galerkin schemes
   for the Vlasov-Poisson system in the quasi-neutral limit", arXiv:2510.15854v1 (submitted
   2025-10-17), https://arxiv.org/abs/2510.15854. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spatial and Phase-Space $L^2$ Norms and Asymptotic-Preserving Definitions

Single-time-slice velocity moments (`vpDensitySlice`, `vpMomentumSlice`, `vpMomentumTensorSlice`),
spatial $L^2(\Omega_x)$ and phase-space $L^2(\Omega)$ norms with their Cauchy–Schwarz / Minkowski
triangle inequalities and `MeasureTheory.eLpNorm` bridge, well-prepared quasi-neutral initial
conditions, and the formal definitions of strong and weak asymptotic-preserving (AP) schemes.

## Main declarations

- `Papers.arxiv_2510_15854.vpDensitySlice`, `Papers.arxiv_2510_15854.vpMomentumSlice`,
  `Papers.arxiv_2510_15854.vpMomentumTensorSlice`: single-time-slice velocity moments $\rho^n$,
  $(\rho u)^n$, and $S^n$.
- `Papers.arxiv_2510_15854.spatialL2Norm`, `Papers.arxiv_2510_15854.phaseL2Norm`: spatial
  $L^2(\Omega_x)$ and phase-space $L^2(\Omega)$ norms.
- `Papers.arxiv_2510_15854.spatialL2Norm_add_le`,
  `Papers.arxiv_2510_15854.spatialL2Norm_sub_le`,
  `Papers.arxiv_2510_15854.spatialL2Norm_const_mul`,
  `Papers.arxiv_2510_15854.spatialL2Norm_le_of_abs_le`,
  `Papers.arxiv_2510_15854.spatialL2Norm_eq_eLpNorm_toReal`: Minkowski inequality, scaling,
  uniform bound, and canonical `MeasureTheory.eLpNorm` bridge.
- `Papers.arxiv_2510_15854.IsQuasiNeutralWellPrepared`: well-prepared quasi-neutral initial data
  ($\rho^0 = 1$, $\partial_x(\rho u)^0 = 0$).
- `Papers.arxiv_2510_15854.IsAsymptoticPreservingOn`, `Papers.arxiv_2510_15854.IsStrongAP`,
  `Papers.arxiv_2510_15854.IsWeakAP`, `Papers.arxiv_2510_15854.IsStrongAP.to_isWeakAP`:
  strong and weak asymptotic-preserving definitions and their implication.

## Source correspondence

- `section4.tex` (`arXiv:2510.15854v1`):
  - Sec. 4.1 Notation and norms (lines 21–40): `spatialL2Norm`, `phaseL2Norm`.
  - Sec. 4.2 Definition 4.1 (Strong AP property, lines 44–48): `IsAsymptoticPreservingOn`,
    `IsStrongAP`.
  - Sec. 4.2 Definition 4.2 (Weak AP property, lines 49–50): `IsWeakAP`,
    `IsQuasiNeutralWellPrepared`, `IsStrongAP.to_isWeakAP`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2510_15854

/-! ### Single-time-slice velocity moments -/

/-- Electron number density of a single-time-slice distribution $f(x, v)$:
$\rho(x) = \int_{v_{\min}}^{v_{\max}} f(x, v) \, \mathrm{d}v$. -/
def vpDensitySlice (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) : ℝ :=
  ∫ v in vMin..vMax, f x v

theorem vpDensitySlice_def (f : ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpDensitySlice f vMin vMax = fun x ↦ ∫ v in vMin..vMax, f x v := by
  rfl

@[simp, grind =]
theorem vpDensitySlice_apply (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) :
    vpDensitySlice f vMin vMax x = ∫ v in vMin..vMax, f x v := by
  rfl

/-- Electron momentum of a single-time-slice distribution $f(x, v)$:
$(\rho u)(x) = \int_{v_{\min}}^{v_{\max}} v f(x, v) \, \mathrm{d}v$. -/
def vpMomentumSlice (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) : ℝ :=
  ∫ v in vMin..vMax, v * f x v

theorem vpMomentumSlice_def (f : ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpMomentumSlice f vMin vMax = fun x ↦ ∫ v in vMin..vMax, v * f x v := by
  rfl

@[simp, grind =]
theorem vpMomentumSlice_apply (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) :
    vpMomentumSlice f vMin vMax x = ∫ v in vMin..vMax, v * f x v := by
  rfl

/-- Second velocity moment (momentum flux tensor) of a single-time-slice distribution $f(x, v)$:
$S(x) = \int_{v_{\min}}^{v_{\max}} v^2 f(x, v) \, \mathrm{d}v$. -/
def vpMomentumTensorSlice (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) : ℝ :=
  ∫ v in vMin..vMax, v ^ 2 * f x v

theorem vpMomentumTensorSlice_def (f : ℝ → ℝ → ℝ) (vMin vMax : ℝ) :
    vpMomentumTensorSlice f vMin vMax = fun x ↦ ∫ v in vMin..vMax, v ^ 2 * f x v := by
  rfl

@[simp, grind =]
theorem vpMomentumTensorSlice_apply (f : ℝ → ℝ → ℝ) (vMin vMax x : ℝ) :
    vpMomentumTensorSlice f vMin vMax x = ∫ v in vMin..vMax, v ^ 2 * f x v := by
  rfl

/-! ### Spatial $L^2(\Omega_x)$ and phase-space $L^2(\Omega)$ norms -/

/-- Spatial $L^2(\Omega_x)$ norm on $[x_L, x_R]$:
$\|\rho\|_{L^2(\Omega_x)} = \left(\int_{x_L}^{x_R} |\rho(x)|^2 \, \mathrm{d}x\right)^{1/2}$. -/
def spatialL2Norm (xL xR : ℝ) (g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in xL..xR, |g x| ^ 2)

theorem spatialL2Norm_def (xL xR : ℝ) (g : ℝ → ℝ) :
    spatialL2Norm xL xR g = Real.sqrt (∫ x in xL..xR, |g x| ^ 2) := by
  rfl

@[simp, grind =]
theorem spatialL2Norm_apply (xL xR : ℝ) (g : ℝ → ℝ) :
    spatialL2Norm xL xR g = Real.sqrt (∫ x in xL..xR, |g x| ^ 2) := by
  rfl

/-- Phase-space $L^2(\Omega)$ norm on $[x_L, x_R] \times [v_{\min}, v_{\max}]$:
$\|f\|_{L^2(\Omega)} =
\left(\int_{x_L}^{x_R} \int_{v_{\min}}^{v_{\max}} |f(x, v)|^2 \, \mathrm{d}v \,
\mathrm{d}x\right)^{1/2}$. -/
def phaseL2Norm (xL xR vMin vMax : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in xL..xR, ∫ v in vMin..vMax, |f x v| ^ 2)

theorem phaseL2Norm_def (xL xR vMin vMax : ℝ) (f : ℝ → ℝ → ℝ) :
    phaseL2Norm xL xR vMin vMax f =
      Real.sqrt (∫ x in xL..xR, ∫ v in vMin..vMax, |f x v| ^ 2) := by
  rfl

@[simp, grind =]
theorem phaseL2Norm_apply (xL xR vMin vMax : ℝ) (f : ℝ → ℝ → ℝ) :
    phaseL2Norm xL xR vMin vMax f =
      Real.sqrt (∫ x in xL..xR, ∫ v in vMin..vMax, |f x v| ^ 2) := by
  rfl

/-- Nonnegativity of `spatialL2Norm`. -/
theorem spatialL2Norm_nonneg (xL xR : ℝ) (g : ℝ → ℝ) : 0 ≤ spatialL2Norm xL xR g :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `phaseL2Norm`. -/
theorem phaseL2Norm_nonneg (xL xR vMin vMax : ℝ) (f : ℝ → ℝ → ℝ) :
    0 ≤ phaseL2Norm xL xR vMin vMax f :=
  Real.sqrt_nonneg _

/-- The spatial $L^2$ norm of the zero function is zero. -/
theorem spatialL2Norm_zero (xL xR : ℝ) : spatialL2Norm xL xR (fun _ ↦ 0) = 0 := by
  simp [spatialL2Norm_apply]

/-- Negation invariance of `spatialL2Norm`. -/
theorem spatialL2Norm_neg (xL xR : ℝ) (g : ℝ → ℝ) :
    spatialL2Norm xL xR (fun x ↦ -g x) = spatialL2Norm xL xR g := by
  simp [spatialL2Norm_apply]

/-- Homogeneity of `spatialL2Norm` under scalar multiplication. -/
theorem spatialL2Norm_const_mul (xL xR c : ℝ) (g : ℝ → ℝ) :
    spatialL2Norm xL xR (fun x ↦ c * g x) = |c| * spatialL2Norm xL xR g := by
  rw [spatialL2Norm_apply, spatialL2Norm_apply]
  have heq : (fun x ↦ |c * g x| ^ 2) = fun x ↦ |c| ^ 2 * |g x| ^ 2 := by
    ext x
    rw [abs_mul, mul_pow]
  rw [heq, intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg |c|),
    Real.sqrt_sq (abs_nonneg c)]

/-- Squared spatial $L^2$ norm equals the squared-modulus integral when `xL ≤ xR`. -/
theorem spatialL2Norm_sq {xL xR : ℝ} (hx : xL ≤ xR) (g : ℝ → ℝ) :
    spatialL2Norm xL xR g ^ 2 = ∫ x in xL..xR, |g x| ^ 2 := by
  rw [spatialL2Norm_apply]
  exact Real.sq_sqrt (intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _)

/-- Cauchy–Schwarz inequality for interval integrals on `[xL, xR]` (`xL ≤ xR`). -/
theorem intervalIntegral_mul_le_spatialL2Norm {xL xR : ℝ} (hx : xL ≤ xR) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ |g x| ^ 2) volume xL xR)
    (hh : IntervalIntegrable (fun x ↦ |h x| ^ 2) volume xL xR)
    (hgh : IntervalIntegrable (fun x ↦ |g x| * |h x|) volume xL xR) :
    ∫ x in xL..xR, |g x| * |h x| ≤ spatialL2Norm xL xR g * spatialL2Norm xL xR h := by
  set a := ∫ x in xL..xR, |g x| ^ 2
  set b := ∫ x in xL..xR, |g x| * |h x|
  set c := ∫ x in xL..xR, |h x| ^ 2
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ b := intervalIntegral.integral_nonneg hx fun _ _ ↦ mul_nonneg (abs_nonneg _)
    (abs_nonneg _)
  have hc : 0 ≤ c := intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c := by
    intro t
    have hfun : (fun x ↦ (t * |g x| - |h x|) ^ 2) =
        fun x ↦ (t ^ 2 * |g x| ^ 2 - (2 * t) * (|g x| * |h x|)) + |h x| ^ 2 := by
      ext x; ring
    have hint1 : IntervalIntegrable (fun x ↦ t ^ 2 * |g x| ^ 2 - (2 * t) * (|g x| * |h x|))
        volume xL xR :=
      (hg.const_mul (t ^ 2)).sub (hgh.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x in xL..xR, (t * |g x| - |h x|) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _
    rw [hfun, intervalIntegral.integral_add hint1 hh,
      intervalIntegral.integral_sub (hg.const_mul (t ^ 2)) (hgh.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    dsimp only [a, b, c]
    linarith
  have hb2 : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * b * t + c := fun t ↦ by
        have := hquad t
        rw [ha0, zero_mul, zero_sub] at this
        linarith
      by_contra hgt
      push Not at hgt
      rw [ha0, zero_mul] at hgt
      have hb_pos : 0 < b := by nlinarith
      have hbad := hlin ((c + 1) / (2 * b))
      have hcalc : -2 * b * ((c + 1) / (2 * b)) + c = -1 := by
        have h2b : 2 * b ≠ 0 := by linarith
        field_simp [h2b]
        ring
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := hquad (b / a)
      have hcalc : a * (b / a) ^ 2 - 2 * b * (b / a) + c = (a * c - b ^ 2) / a := by
        field_simp [ha_pos.ne']
        ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ a * c - b ^ 2 := by
        have := mul_nonneg hmin ha_pos.le
        rwa [div_mul_cancel₀ _ ha_pos.ne'] at this
      linarith
  rw [spatialL2Norm_apply, spatialL2Norm_apply, ← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le hb2

/-- Minkowski triangle inequality for `spatialL2Norm` on `[xL, xR]` (`xL ≤ xR`). -/
theorem spatialL2Norm_add_le {xL xR : ℝ} (hx : xL ≤ xR) {g h : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ |g x| ^ 2) volume xL xR)
    (hh : IntervalIntegrable (fun x ↦ |h x| ^ 2) volume xL xR)
    (hgh : IntervalIntegrable (fun x ↦ |g x| * |h x|) volume xL xR)
    (hadd : IntervalIntegrable (fun x ↦ |g x + h x| ^ 2) volume xL xR) :
    spatialL2Norm xL xR (fun x ↦ g x + h x) ≤
      spatialL2Norm xL xR g + spatialL2Norm xL xR h := by
  have hcs := intervalIntegral_mul_le_spatialL2Norm hx hg hh hgh
  have hpt : ∀ x ∈ Icc xL xR, |g x + h x| ^ 2 ≤ |g x| ^ 2 + 2 * (|g x| * |h x|) + |h x| ^ 2 := by
    intro x _
    have habs : |g x + h x| ≤ |g x| + |h x| := abs_add_le _ _
    have hsq : |g x + h x| ^ 2 ≤ (|g x| + |h x|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hrhs_int : IntervalIntegrable (fun x ↦ |g x| ^ 2 + 2 * (|g x| * |h x|) + |h x| ^ 2)
      volume xL xR :=
    (hg.add (hgh.const_mul 2)).add hh
  have hint_le : ∫ x in xL..xR, |g x + h x| ^ 2 ≤
      (∫ x in xL..xR, |g x| ^ 2) + 2 * (∫ x in xL..xR, |g x| * |h x|) +
        (∫ x in xL..xR, |h x| ^ 2) := by
    calc
      ∫ x in xL..xR, |g x + h x| ^ 2
          ≤ ∫ x in xL..xR, (|g x| ^ 2 + 2 * (|g x| * |h x|) + |h x| ^ 2) :=
            intervalIntegral.integral_mono_on hx hadd hrhs_int hpt
      _ = (∫ x in xL..xR, |g x| ^ 2) + 2 * (∫ x in xL..xR, |g x| * |h x|) +
            (∫ x in xL..xR, |h x| ^ 2) := by
            rw [intervalIntegral.integral_add (hg.add (hgh.const_mul 2)) hh,
              intervalIntegral.integral_add hg (hgh.const_mul 2),
              intervalIntegral.integral_const_mul]
  rw [spatialL2Norm_apply]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (spatialL2Norm_nonneg _ _ _)
    (spatialL2Norm_nonneg _ _ _), ?_⟩
  have hg2 : spatialL2Norm xL xR g ^ 2 = ∫ x in xL..xR, |g x| ^ 2 := spatialL2Norm_sq hx g
  have hh2 : spatialL2Norm xL xR h ^ 2 = ∫ x in xL..xR, |h x| ^ 2 := spatialL2Norm_sq hx h
  nlinarith

/-- Triangle inequality for differences in `spatialL2Norm`. -/
theorem spatialL2Norm_sub_le {xL xR : ℝ} (hx : xL ≤ xR) {f g h : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun x ↦ |f x - g x| ^ 2) volume xL xR)
    (h2 : IntervalIntegrable (fun x ↦ |g x - h x| ^ 2) volume xL xR)
    (h12 : IntervalIntegrable (fun x ↦ |f x - g x| * |g x - h x|) volume xL xR)
    (h3 : IntervalIntegrable (fun x ↦ |f x - h x| ^ 2) volume xL xR) :
    spatialL2Norm xL xR (fun x ↦ f x - h x) ≤
      spatialL2Norm xL xR (fun x ↦ f x - g x) + spatialL2Norm xL xR (fun x ↦ g x - h x) := by
  have heq : (fun x ↦ f x - h x) = fun x ↦ (f x - g x) + (g x - h x) := by
    ext x; ring
  have h3' : IntervalIntegrable (fun x ↦ |(f x - g x) + (g x - h x)| ^ 2) volume xL xR := by
    refine h3.congr fun x _ ↦ ?_
    have hpt : f x - h x = (f x - g x) + (g x - h x) := by ring
    rw [hpt]
  rw [heq]
  exact spatialL2Norm_add_le hx h1 h2 h12 h3'

/-- Uniform pointwise bound implies an $L^2(\Omega_x)$ norm bound:
if `|g x| ≤ C` on `[xL, xR]` (`0 ≤ C`, `xL ≤ xR`), then
`spatialL2Norm xL xR g ≤ C * Real.sqrt (xR - xL)`. -/
theorem spatialL2Norm_le_of_abs_le {xL xR C : ℝ} (hx : xL ≤ xR) (hC : 0 ≤ C) {g : ℝ → ℝ}
    (hg : IntervalIntegrable (fun x ↦ |g x| ^ 2) volume xL xR)
    (hbnd : ∀ x ∈ Icc xL xR, |g x| ≤ C) :
    spatialL2Norm xL xR g ≤ C * Real.sqrt (xR - xL) := by
  rw [spatialL2Norm_apply]
  have hint : ∫ x in xL..xR, |g x| ^ 2 ≤ C ^ 2 * (xR - xL) := by
    calc
      ∫ x in xL..xR, |g x| ^ 2
          ≤ ∫ _ in xL..xR, C ^ 2 :=
            intervalIntegral.integral_mono_on hx hg continuousOn_const.intervalIntegrable
              fun x hxm ↦ pow_le_pow_left₀ (abs_nonneg _) (hbnd x hxm) 2
      _ = C ^ 2 * (xR - xL) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
  calc
    Real.sqrt (∫ x in xL..xR, |g x| ^ 2)
        ≤ Real.sqrt (C ^ 2 * (xR - xL)) := Real.sqrt_le_sqrt hint
    _ = C * Real.sqrt (xR - xL) := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- Canonical bridge to Mathlib's `MeasureTheory.eLpNorm`: for `xL ≤ xR`,
`AEStronglyMeasurable g`, and `IntegrableOn (fun x ↦ |g x| ^ 2) (Ioc xL xR) volume`,
`spatialL2Norm xL xR g` agrees with `(eLpNorm g 2 (volume.restrict (Ioc xL xR))).toReal`. -/
theorem spatialL2Norm_eq_eLpNorm_toReal {xL xR : ℝ} (hx : xL ≤ xR) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc xL xR)))
    (hg_int : IntegrableOn (fun x ↦ |g x| ^ 2) (Ioc xL xR) volume) :
    spatialL2Norm xL xR g = (eLpNorm g 2 (volume.restrict (Ioc xL xR))).toReal := by
  rw [spatialL2Norm_apply, intervalIntegral.integral_of_le hx]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hcast : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume.restrict (Ioc xL xR)) =
      ENNReal.ofReal (∫ x in Ioc xL xR, |g x| ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
  have hnn : 0 ≤ ∫ x in Ioc xL xR, |g x| ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rw [hcast, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), Real.sqrt_eq_rpow, one_div]

/-- Monotonicity of `phaseL2Norm` from inequality of double integrals of squared values. -/
theorem phaseL2Norm_le_of_integral_le {xL xR vMin vMax : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (hle : (∫ x in xL..xR, ∫ v in vMin..vMax, |f₁ x v| ^ 2) ≤
      ∫ x in xL..xR, ∫ v in vMin..vMax, |f₂ x v| ^ 2) :
    phaseL2Norm xL xR vMin vMax f₁ ≤ phaseL2Norm xL xR vMin vMax f₂ :=
  Real.sqrt_le_sqrt hle

/-! ### Well-prepared initial data and Strong / Weak AP definitions -/

/-- Well-prepared initial data for the quasi-neutral Vlasov–Poisson limit $P^0$:
$\rho^0(x) = 1$ and $\partial_x(\rho u)^0(x) = 0$ for all $x \in \mathbb{R}$. -/
def IsQuasiNeutralWellPrepared (vMin vMax : ℝ) (f0 : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, vpDensitySlice f0 vMin vMax x = 1) ∧
    (∀ x, deriv (vpMomentumSlice f0 vMin vMax) x = 0)

theorem isQuasiNeutralWellPrepared_def (vMin vMax : ℝ) (f0 : ℝ → ℝ → ℝ) :
    IsQuasiNeutralWellPrepared vMin vMax f0 =
      ((∀ x, vpDensitySlice f0 vMin vMax x = 1) ∧
        (∀ x, deriv (vpMomentumSlice f0 vMin vMax) x = 0)) := by
  rfl

@[simp, grind =]
theorem isQuasiNeutralWellPrepared_iff (vMin vMax : ℝ) (f0 : ℝ → ℝ → ℝ) :
    IsQuasiNeutralWellPrepared vMin vMax f0 ↔
      (∀ x, vpDensitySlice f0 vMin vMax x = 1) ∧
        (∀ x, deriv (vpMomentumSlice f0 vMin vMax) x = 0) := by
  rfl

/-- Asymptotic-preserving (AP) property on an admissible class `Admissible` of initial data:
for every admissible initial condition `u0`, the scheme is consistent with $RP^\lambda$ for every
$\lambda > 0$, admits a stability bound $C$ uniform across all $\lambda > 0$ and discretization
parameters $\delta$, and becomes consistent with the reduced quasi-neutral system $RP^0$ in the
limit $\lambda \to 0$. -/
def IsAsymptoticPreservingOn {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop)
    (Admissible : X → Prop) : Prop :=
  ∀ u0, Admissible u0 →
    (∀ lam > 0, ConsistentLam lam u0) ∧
    (∃ C : ℝ, ∀ lam > 0, ∀ δ : Δ, StableWithBound lam δ u0 C) ∧
    ConsistentLimit u0

theorem isAsymptoticPreservingOn_def {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop)
    (Admissible : X → Prop) :
    IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit Admissible =
      (∀ u0, Admissible u0 →
        (∀ lam > 0, ConsistentLam lam u0) ∧
        (∃ C : ℝ, ∀ lam > 0, ∀ δ : Δ, StableWithBound lam δ u0 C) ∧
        ConsistentLimit u0) := by
  rfl

@[simp, grind =]
theorem isAsymptoticPreservingOn_iff {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop)
    (Admissible : X → Prop) :
    IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit Admissible ↔
      ∀ u0, Admissible u0 →
        (∀ lam > 0, ConsistentLam lam u0) ∧
        (∃ C : ℝ, ∀ lam > 0, ∀ δ : Δ, StableWithBound lam δ u0 C) ∧
        ConsistentLimit u0 := by
  rfl

/-- Strong asymptotic-preserving (strong AP) property: the scheme is asymptotic preserving for
every initial condition `u0 : X`. -/
def IsStrongAP {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) : Prop :=
  IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit (fun _ ↦ True)

theorem isStrongAP_def {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) :
    IsStrongAP ConsistentLam StableWithBound ConsistentLimit =
      IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit (fun _ ↦ True) := by
  rfl

@[simp, grind =]
theorem isStrongAP_iff {X Δ : Type*}
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) :
    IsStrongAP ConsistentLam StableWithBound ConsistentLimit ↔
      ∀ u0, (∀ lam > 0, ConsistentLam lam u0) ∧
        (∃ C : ℝ, ∀ lam > 0, ∀ δ : Δ, StableWithBound lam δ u0 C) ∧
        ConsistentLimit u0 := by
  simp [IsStrongAP]

/-- Weak asymptotic-preserving (weak AP) property: the scheme is asymptotic preserving for all
initial data satisfying `WellPrepared`. -/
def IsWeakAP {X Δ : Type*}
    (WellPrepared : X → Prop)
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) : Prop :=
  IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit WellPrepared

theorem isWeakAP_def {X Δ : Type*}
    (WellPrepared : X → Prop)
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) :
    IsWeakAP WellPrepared ConsistentLam StableWithBound ConsistentLimit =
      IsAsymptoticPreservingOn ConsistentLam StableWithBound ConsistentLimit WellPrepared := by
  rfl

@[simp, grind =]
theorem isWeakAP_iff {X Δ : Type*}
    (WellPrepared : X → Prop)
    (ConsistentLam : ℝ → X → Prop)
    (StableWithBound : ℝ → Δ → X → ℝ → Prop)
    (ConsistentLimit : X → Prop) :
    IsWeakAP WellPrepared ConsistentLam StableWithBound ConsistentLimit ↔
      ∀ u0, WellPrepared u0 →
        (∀ lam > 0, ConsistentLam lam u0) ∧
        (∃ C : ℝ, ∀ lam > 0, ∀ δ : Δ, StableWithBound lam δ u0 C) ∧
        ConsistentLimit u0 := by
  rfl

/-- Every strongly AP scheme is weakly AP for any well-preparedness predicate. -/
theorem IsStrongAP.to_isWeakAP {X Δ : Type*} {WellPrepared : X → Prop}
    {ConsistentLam : ℝ → X → Prop} {StableWithBound : ℝ → Δ → X → ℝ → Prop}
    {ConsistentLimit : X → Prop}
    (hstrong : IsStrongAP ConsistentLam StableWithBound ConsistentLimit) :
    IsWeakAP WellPrepared ConsistentLam StableWithBound ConsistentLimit :=
  fun u0 _ ↦ hstrong u0 trivial

end Papers.arxiv_2510_15854

end
