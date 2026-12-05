module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabir Narayanan, Abigail Perryman, A. Shadi
   Tahvildar-Zadeh, "Asymptotic Momentum of Dirac Particles in One Space Dimension",
   arXiv:2512.21423 (v2), https://arxiv.org/abs/2512.21423v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2512_21423.Defs
public import TauCeti.LinearAlgebra.Matrix.Signature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sphere and Stereographic Oscillatory Integrals and Stationary Phase Geometry

Geometric and algebraic reductions in the stationary phase analysis of 1D free Dirac retarded
Bessel wave packets (`arXiv:2512.21423v2`, Appendix A, lines 671–837) under standard Lean axioms:
- Unit-sphere oscillatory integrals (`nptz_arxiv.tex:674–690`): `besselDelta`, `cutoffTheta0`,
  `cutoffTheta0_mem_Ioo`, `psiMinus_eq_sphere_integral`, `tildePsiPlus_eq_sphere_integral`.
- Stereographic planar oscillatory integrals (`\label{cov}`,
  `nptz_arxiv.tex:693–751`): `planarR`, `stereoRadius`, `planarPhase`,
  `planarAmpMinus`, `planarAmpPlus`, `psiMinus_eq_planar_integral`,
  `tildePsiPlus_eq_planar_integral`.
- Critical points, Hessian, signature, and exterior-disk inclusion (`\label{phasefun}`,
  `nptz_arxiv.tex:715–758`): `critYPlus`, `critYMinus`, `planarPhase_critical_iff`,
  `planarPhaseHessian`, `planarPhaseHessian_critYPlus`, `planarPhaseHessian_critYMinus`,
  `signature_planarPhaseHessian_critYPlus`, `signature_planarPhaseHessian_critYMinus`,
  `stereoRadius_lt_abs_critYPlus`, `stereoRadius_lt_abs_critYMinus`.
- Saddle-sum identities and rescaled Taylor kernel (`\label{SPA}`, `nptz_arxiv.tex:737–825`):
  `spaCriticalContrib`, `spaCriticalContrib_sum_planarAmpMinus`,
  `spaCriticalContrib_sum_planarAmpPlus`, `rescaledTaylorH`,
  `planarTildeH_shift_eq_rescaledTaylorH`. Source notes: None.
-/

public noncomputable section

namespace Papers.arxiv_2512_21423

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Matrix Real Topology

private lemma psiMinus_eq (w p₀ σ t s : ℝ) : psiMinus w p₀ σ t s = -(I * (w : ℂ) / 2) *
    ∫ σ' in (s - t)..(s + t), (Real.besselJ 0 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) : ℂ) *
      (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ)) := rfl
private lemma tildePsiPlus_eq (α β w p₀ σ t s : ℝ) : tildePsiPlus α β w p₀ σ t s =
    ((1 - α : ℝ) : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * ((t + s : ℝ) : ℂ)) *
      (gaussianAmp σ (t + s) : ℂ) - ((w / 2 : ℝ) : ℂ) * ∫ σ' in (s - t)..(s + t - 2 * t * β),
        ((Real.besselJ 1 (w * Real.sqrt (t ^ 2 - (s - σ') ^ 2)) /
            Real.sqrt (t ^ 2 - (s - σ') ^ 2) * (t - (s - σ')) : ℝ) : ℂ) *
          (gaussianAmp σ σ' : ℂ) * Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (σ' : ℂ)) := rfl
private lemma energy0_eq (p₀ : ℝ) : energy0 p₀ = Real.sqrt (1 + p₀ ^ 2) := rfl
private lemma vel0_eq (p₀ : ℝ) : vel0 p₀ = p₀ / Real.sqrt (1 + p₀ ^ 2) := rfl
private lemma phiPlusPacket_eq (w p₀ σ t s : ℝ) : phiPlusPacket w p₀ σ t s =
    (gaussianAmp σ (s + vel0 p₀ * t) : ℂ) *
      Complex.exp (I * (w : ℂ) * ((p₀ * s + energy0 p₀ * t : ℝ) : ℂ)) := rfl
private lemma phiMinusPacket_eq (w p₀ σ t s : ℝ) : phiMinusPacket w p₀ σ t s =
    (gaussianAmp σ (s - vel0 p₀ * t) : ℂ) *
      Complex.exp (I * (w : ℂ) * ((p₀ * s - energy0 p₀ * t : ℝ) : ℂ)) := rfl
private lemma spaU1Minus_eq (w p₀ σ t s : ℝ) : spaU1Minus w p₀ σ t s =
    (1 / (2 * (energy0 p₀ : ℂ))) * (phiMinusPacket w p₀ σ t s - phiPlusPacket w p₀ σ t s) := rfl
private lemma spaU1Plus_eq (w p₀ σ t s : ℝ) : spaU1Plus w p₀ σ t s =
    (1 / (2 * (energy0 p₀ : ℂ))) * (phiMinusPacket w p₀ σ t s * ((energy0 p₀ - p₀ : ℝ) : ℂ) +
      phiPlusPacket w p₀ σ t s * ((energy0 p₀ + p₀ : ℝ) : ℂ)) := rfl
private lemma continuous_gaussianAmp (σ : ℝ) : Continuous (gaussianAmp σ) := by
  rw [funext (gaussianAmp_def σ)]; fun_prop
private lemma abs_gaussianAmp_le (σ x : ℝ) :
    |gaussianAmp σ x| ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) := by
  rw [gaussianAmp_def]; have hc : 0 ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) := by positivity
  rw [abs_of_nonneg (mul_nonneg hc (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hc (Real.exp_zero ▸ Real.exp_le_exp.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

/-! ### 1. Cutoff Angle and Unit-Sphere Oscillatory Integral Representations -/

/-- Quarter-squared Bessel zero constant $\delta = j_0^2 / 4$. -/
@[expose] def besselDelta : ℝ := besselFirstZero ^ 2 / 4
lemma besselDelta_def : besselDelta = besselFirstZero ^ 2 / 4 := rfl
private lemma two_lt_besselFirstZero' : 2 < besselFirstZero := by
  rw [besselFirstZero_def, ← Real.besselJOrderZero_zero_one_eq_besselJZero]
  exact Real.two_lt_besselJOrderZero_zero_one
/-- Strict lower bound $1 < \delta = j_0^2 / 4$. -/
theorem one_lt_besselDelta : 1 < besselDelta := by
  rw [besselDelta_def]; nlinarith [two_lt_besselFirstZero']
/-- Strict positivity of `besselDelta`. -/
theorem besselDelta_pos : 0 < besselDelta := zero_lt_one.trans one_lt_besselDelta
/-- Spherical polar cutoff angle $\theta_0(w, t) = \arccos(2 \delta / (w t)^2 - 1)$. -/
@[expose] def cutoffTheta0 (w t : ℝ) : ℝ := Real.arccos (2 * besselDelta / (w * t) ^ 2 - 1)
lemma cutoffTheta0_def (w t : ℝ) :
    cutoffTheta0 w t = Real.arccos (2 * besselDelta / (w * t) ^ 2 - 1) := rfl
private lemma besselDelta_lt_sq_of_half_lt {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) :
    besselDelta < (w * t) ^ 2 := by rw [besselDelta_def]; nlinarith [two_lt_besselFirstZero']
private lemma cutoff_arg_bounds {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) :
    -1 < 2 * besselDelta / (w * t) ^ 2 - 1 ∧ 2 * besselDelta / (w * t) ^ 2 - 1 < 1 := by
  have hpos : 0 < (w * t) ^ 2 := besselDelta_pos.trans (besselDelta_lt_sq_of_half_lt hwt)
  have hlt2 := (div_lt_iff₀ hpos).mpr
    (by linarith [besselDelta_lt_sq_of_half_lt hwt] : 2 * besselDelta < 2 * (w * t) ^ 2)
  have hgt0 : 0 < 2 * besselDelta / (w * t) ^ 2 := div_pos (by linarith [besselDelta_pos]) hpos
  exact ⟨by linarith, by linarith⟩
/-- Whenever $w t > j_0 / 2$, the cutoff angle $\theta_0(w, t)$ lies strictly in $(0, \pi)$. -/
theorem cutoffTheta0_mem_Ioo {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) :
    cutoffTheta0 w t ∈ Set.Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (cutoff_arg_bounds hwt).2, Real.arccos_lt_pi.mpr (cutoff_arg_bounds hwt).1⟩
/-- Cosine of `cutoffTheta0 w t` when $w t > j_0 / 2$. -/
theorem cos_cutoffTheta0 {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) :
    Real.cos (cutoffTheta0 w t) = 2 * besselDelta / (w * t) ^ 2 - 1 :=
  Real.cos_arccos (cutoff_arg_bounds hwt).1.le (cutoff_arg_bounds hwt).2.le

private lemma ofReal_besselJ_int_eq_integral (n : ℤ) (x : ℝ) :
    (Real.besselJ n x : ℂ) = (2 * (π : ℂ))⁻¹ * ∫ φ in (-π)..π,
      Complex.exp (I * (n : ℂ) * (φ : ℂ)) * Complex.exp (-I * (x : ℂ) * (Real.sin φ : ℂ)) := by
  rw [Real.ofReal_besselJ_intCast n x, Complex.besselJ_int_eq_integral n (x : ℂ)]; congr 1
  have hneg := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun θ : ℝ ↦ Complex.exp (I * ((x : ℂ) * (Real.sin θ : ℂ) - (n : ℂ) * (θ : ℂ))))
  rw [neg_neg] at hneg; rw [← hneg]; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [Real.sin_neg, ofReal_neg, ofReal_neg, ← Complex.exp_add]; congr 1; ring
private lemma intervalIntegral_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : IntegrableOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Ioc a b ×ˢ Ioc c d) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint' : IntegrableOn (fun z : ℝ × ℝ ↦ F z.2 z.1) (Ioc c d ×ˢ Ioc a b) :=
    ((hF.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (setIntegral_prod _ hint).symm.trans
    ((setIntegral_prod_swap (Ioc a b) (Ioc c d) _).symm.trans (setIntegral_prod _ hint'))
private lemma subst_cos_sphere {s t θ₁ : ℝ} (ht : 0 < t) (h0 : 0 ≤ θ₁) (hpi : θ₁ ≤ π)
    (G : ℝ → ℂ) : (∫ σ' in (s - t)..(s - t * Real.cos θ₁), G σ') =
      ∫ θ in (0 : ℝ)..θ₁, ((t * Real.sin θ : ℝ) : ℂ) * G (s - t * Real.cos θ) := by
  have hg_d : ∀ θ ∈ Ioo (min 0 θ₁) (max 0 θ₁),
      HasDerivAt (fun θ ↦ s - t * Real.cos θ) (t * Real.sin θ) θ := fun θ _ ↦ by
    convert HasDerivAt.const_sub s ((Real.hasDerivAt_cos θ).const_mul t) using 1; ring
  have hg_nn : ∀ θ ∈ Ioo (min 0 θ₁) (max 0 θ₁), 0 ≤ t * Real.sin θ := by
    rw [min_eq_left h0, max_eq_right h0]
    exact fun θ hθ ↦ mul_nonneg ht.le (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans_le hpi⟩).le
  simpa [Real.cos_zero, Function.comp_def, real_smul] using
    (intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := G) (by fun_prop)
      hg_d hg_nn).symm
private lemma sqrt_lightCone_cos {s t θ : ℝ} (ht : 0 < t) (h0 : 0 ≤ θ) (hpi : θ ≤ π) :
    Real.sqrt (t ^ 2 - (s - (s - t * Real.cos θ)) ^ 2) = t * Real.sin θ := by
  rw [show t ^ 2 - (s - (s - t * Real.cos θ)) ^ 2 = (t * Real.sin θ) ^ 2 by
    linear_combination t ^ 2 * (Real.sin_sq_add_cos_sq θ).symm,
    Real.sqrt_sq (mul_nonneg ht.le (Real.sin_nonneg_of_mem_Icc ⟨h0, hpi⟩))]
private abbrev sphereExp (w p₀ s t θ φ : ℝ) : ℂ :=
  Complex.exp (I * (w : ℂ) * ((p₀ * (s - t * Real.cos θ) - t * Real.sin θ * Real.sin φ : ℝ) : ℂ))
private abbrev lineExp (w p₀ x : ℝ) : ℂ := Complex.exp (I * (p₀ : ℂ) * (w : ℂ) * (x : ℂ))
private lemma sphere_bessel_subst (n : ℤ) (w p₀ t s : ℝ) {θ₁ : ℝ} (h0 : 0 ≤ θ₁)
    {k : ℝ → ℂ} (hk : Continuous k) :
    (∫ θ in (0 : ℝ)..θ₁, k θ * (Real.besselJ n (w * (t * Real.sin θ)) : ℂ) *
        lineExp w p₀ (s - t * Real.cos θ)) =
      (2 * (π : ℂ))⁻¹ * ∫ φ in (-π)..π, ∫ θ in (0 : ℝ)..θ₁,
        k θ * Complex.exp (I * (n : ℂ) * (φ : ℂ)) * sphereExp w p₀ s t θ φ := by
  have hk1 : Continuous fun p : ℝ × ℝ ↦ k p.1 := hk.comp continuous_fst
  have hmul (θ : ℝ) (X : ℂ) : k θ * ((2 * (π : ℂ))⁻¹ * X) * lineExp w p₀ (s - t * Real.cos θ) =
      (2 * (π : ℂ))⁻¹ * ((k θ * lineExp w p₀ (s - t * Real.cos θ)) * X) := by ring
  rw [← intervalIntegral_swap h0 (by linarith [Real.pi_pos]) (by fun_prop),
    ← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [ofReal_besselJ_int_eq_integral, hmul, ← intervalIntegral.integral_const_mul]; congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  have hexp : lineExp w p₀ (s - t * Real.cos θ) *
      Complex.exp (-I * ((w * (t * Real.sin θ) : ℝ) : ℂ) * (Real.sin φ : ℂ)) =
      sphereExp w p₀ s t θ φ := by
    rw [← Complex.exp_add]; congr 1; simp only [ofReal_sub, ofReal_mul]; ring
  linear_combination k θ * Complex.exp (I * (n : ℂ) * (φ : ℂ)) * hexp

/-- Unit-sphere oscillatory integral representation of `psiMinus` for $t > 0$. -/
theorem psiMinus_eq_sphere_integral (w p₀ σ : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    psiMinus w p₀ σ t s = (-I * (w : ℂ) * (t : ℂ) / (4 * Real.pi)) *
      ∫ φ in (-Real.pi)..Real.pi, ∫ θ in (0 : ℝ)..Real.pi,
        (gaussianAmp σ (s - t * Real.cos θ) : ℂ) * Complex.exp (I * (w : ℂ) *
          ((p₀ * (s - t * Real.cos θ) - t * Real.sin θ * Real.sin φ : ℝ) : ℂ)) *
          (Real.sin θ : ℂ) := by
  rw [psiMinus_eq, show s + t = s - t * Real.cos π by simp,
    subst_cos_sphere ht Real.pi_pos.le le_rfl]
  let k : ℝ → ℂ := fun θ ↦ (gaussianAmp σ (s - t * Real.cos θ) : ℂ) * (Real.sin θ : ℂ)
  have hk : Continuous k :=
    (continuous_ofReal.comp ((continuous_gaussianAmp σ).comp (by fun_prop))).mul (by fun_prop)
  trans -(I * (w : ℂ) / 2) * ((t : ℂ) * ∫ θ in (0 : ℝ)..π,
    k θ * (Real.besselJ (0 : ℤ) (w * (t * Real.sin θ)) : ℂ) * lineExp w p₀ (s - t * Real.cos θ))
  · congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ; dsimp only [k]
    rw [sqrt_lightCone_cos ht hθ.1 hθ.2, ofReal_mul, Int.cast_zero]; ring
  · rw [sphere_bessel_subst 0 w p₀ t s Real.pi_pos.le hk]
    simp only [k, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    simp_rw [show ∀ φ θ : ℝ, (gaussianAmp σ (s - t * Real.cos θ) : ℂ) * (Real.sin θ : ℂ) *
      sphereExp w p₀ s t θ φ = (gaussianAmp σ (s - t * Real.cos θ) : ℂ) *
        sphereExp w p₀ s t θ φ * (Real.sin θ : ℂ) from fun _ _ ↦ by ring]; ring

private lemma one_sub_cos_div_sin_mul_sin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < π) :
    (1 - Real.cos θ) / Real.sin θ * Real.sin θ = 1 - Real.cos θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos; · simp
  exact div_mul_cancel₀ _ (Real.sin_pos_of_mem_Ioo ⟨hpos, hθpi⟩).ne'

/-- Unit-sphere oscillatory integral representation of `tildePsiPlus 1 (besselDelta / (w * t) ^ 2)`
when $t > 0$ and $w t > j_0 / 2$. -/
theorem tildePsiPlus_eq_sphere_integral {w : ℝ} (p₀ σ : ℝ) {t : ℝ} (ht : 0 < t)
    (hwt : besselFirstZero / 2 < w * t) (s : ℝ) :
    tildePsiPlus 1 (besselDelta / (w * t) ^ 2) w p₀ σ t s =
      (-(w : ℂ) * (t : ℂ) / (4 * Real.pi)) *
        ∫ φ in (-Real.pi)..Real.pi, ∫ θ in (0 : ℝ)..(cutoffTheta0 w t),
          (gaussianAmp σ (s - t * Real.cos θ) : ℂ) *
            (((1 - Real.cos θ) / Real.sin θ : ℝ) : ℂ) * Complex.exp (I * (φ : ℂ)) *
            Complex.exp (I * (w : ℂ) *
              ((p₀ * (s - t * Real.cos θ) - t * Real.sin θ * Real.sin φ : ℝ) : ℂ)) *
            (Real.sin θ : ℂ) := by
  have hθ₀ := cutoffTheta0_mem_Ioo hwt; rw [tildePsiPlus_eq]
  simp only [sub_self, ofReal_zero, zero_mul, zero_sub]
  rw [show s + t - 2 * t * (besselDelta / (w * t) ^ 2) = s - t * Real.cos (cutoffTheta0 w t) by
    rw [cos_cutoffTheta0 hwt]; ring, subst_cos_sphere ht hθ₀.1.le hθ₀.2.le]
  let k : ℝ → ℂ := fun θ ↦ (gaussianAmp σ (s - t * Real.cos θ) : ℂ) * ((1 - Real.cos θ : ℝ) : ℂ)
  have hk : Continuous k :=
    (continuous_ofReal.comp ((continuous_gaussianAmp σ).comp (by fun_prop))).mul (by fun_prop)
  have hpre (X : ℂ) : -(((w / 2 : ℝ) : ℂ) * ((t : ℂ) * ((2 * (π : ℂ))⁻¹ * X))) =
      (-(w : ℂ) * (t : ℂ) / (4 * π)) * X := by push_cast; ring
  trans -(((w / 2 : ℝ) : ℂ) * ((t : ℂ) * ∫ θ in (0 : ℝ)..(cutoffTheta0 w t),
    k θ * (Real.besselJ (1 : ℤ) (w * (t * Real.sin θ)) : ℂ) * lineExp w p₀ (s - t * Real.cos θ)))
  · congr 2; rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hθ₀.1.le,
      intervalIntegral.integral_of_le hθ₀.1.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans hθ₀.2⟩).ne'
    dsimp only [k]; rw [sqrt_lightCone_cos ht hθ.1.le (hθ.2.trans hθ₀.2).le, Int.cast_one]
    have hcan : (t * Real.sin θ) * (Real.besselJ 1 (w * (t * Real.sin θ)) / (t * Real.sin θ) *
        (t - (s - (s - t * Real.cos θ)))) =
        t * (1 - Real.cos θ) * Real.besselJ 1 (w * (t * Real.sin θ)) := by
      field_simp [ht.ne', hsin]; ring
    rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, hcan, ofReal_mul, ofReal_mul]; ring
  · rw [sphere_bessel_subst 1 w p₀ t s hθ₀.1.le hk, hpre]; congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hθ₀.1.le] at hθ; dsimp only [k]
    have hm := congrArg Complex.ofReal (one_sub_cos_div_sin_mul_sin hθ.1 (hθ.2.trans_lt hθ₀.2)).symm
    simp only [ofReal_mul, Int.cast_one, mul_one] at hm ⊢
    linear_combination (gaussianAmp σ (s - t * Real.cos θ) : ℂ) * Complex.exp (I * (φ : ℂ)) *
      sphereExp w p₀ s t θ φ * hm

/-! ### 2. Stereographic Projection and Planar Oscillatory Integrals -/

/-- Planar Euclidean radius $r(x, y) = \sqrt{x^2 + y^2}$ on $\mathbb{R}^2$. -/
@[expose] def planarR (q : ℝ × ℝ) : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
lemma planarR_def (q : ℝ × ℝ) : planarR q = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := rfl
@[simp, grind =] lemma planarR_sq (q : ℝ × ℝ) : planarR q ^ 2 = q.1 ^ 2 + q.2 ^ 2 :=
  Real.sq_sqrt (by positivity)
lemma planarR_nonneg (q : ℝ × ℝ) : 0 ≤ planarR q := Real.sqrt_nonneg _
/-- Planar polar angle $\varphi(x, y) = \mathrm{arg}(x + i y) \in (-\pi, \pi]$ on $\mathbb{R}^2$. -/
@[expose] def planarPhi (q : ℝ × ℝ) : ℝ := Complex.arg ((q.1 : ℂ) + (q.2 : ℂ) * I)
lemma planarPhi_def (q : ℝ × ℝ) : planarPhi q = Complex.arg ((q.1 : ℂ) + (q.2 : ℂ) * I) := rfl
/-- Stereographic polar angle $\theta(x, y) = 2 \arctan(1 / r(x, y))$ on $\mathbb{R}^2$. -/
@[expose] def stereoTheta (q : ℝ × ℝ) : ℝ := 2 * Real.arctan (1 / planarR q)
lemma stereoTheta_def (q : ℝ × ℝ) : stereoTheta q = 2 * Real.arctan (1 / planarR q) := rfl
/-- Cutoff radius $R(w, t) = \sqrt{\delta} / \sqrt{(w t)^2 - \delta}$ for `tildePsiPlus`. -/
@[expose] def stereoRadius (w t : ℝ) : ℝ :=
  Real.sqrt besselDelta / Real.sqrt ((w * t) ^ 2 - besselDelta)
lemma stereoRadius_def (w t : ℝ) :
    stereoRadius w t = Real.sqrt besselDelta / Real.sqrt ((w * t) ^ 2 - besselDelta) := rfl
/-- Strict positivity of `stereoRadius w t` when $w t > j_0 / 2$. -/
theorem stereoRadius_pos {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) : 0 < stereoRadius w t :=
  div_pos (Real.sqrt_pos.mpr besselDelta_pos)
    (Real.sqrt_pos.mpr (sub_pos.mpr (besselDelta_lt_sq_of_half_lt hwt)))
/-- Planar stationary-phase phase function
$\phi(x, y) = p_0 (s - t \frac{x^2 + y^2 - 1}{x^2 + y^2 + 1}) - t \frac{2 y}{x^2 + y^2 + 1}$. -/
@[expose] def planarPhase (p₀ s t : ℝ) (q : ℝ × ℝ) : ℝ :=
  p₀ * (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) -
    t * (2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + 1))
lemma planarPhase_def (p₀ s t : ℝ) (q : ℝ × ℝ) : planarPhase p₀ s t q =
    p₀ * (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) -
      t * (2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + 1)) := rfl
/-- Reduced parameter-separated phase $\tilde{\phi}(x, y; p_0) = p_0 + 2(y - p_0)/(x^2+y^2+1)$. -/
@[expose] def planarReducedPhase (p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  p₀ + 2 * (q.2 - p₀) / (q.1 ^ 2 + q.2 ^ 2 + 1)
lemma planarReducedPhase_def (p₀ : ℝ) (q : ℝ × ℝ) :
    planarReducedPhase p₀ q = p₀ + 2 * (q.2 - p₀) / (q.1 ^ 2 + q.2 ^ 2 + 1) := rfl
/-- Decomposition $\phi(x, y) = p_0 s - t \tilde{\phi}(x, y; p_0)$. -/
theorem planarPhase_eq_sub_mul_planarReducedPhase (p₀ s t : ℝ) (q : ℝ × ℝ) :
    planarPhase p₀ s t q = p₀ * s - t * planarReducedPhase p₀ q := by
  rw [planarPhase_def, planarReducedPhase_def]
  field_simp [(by positivity : q.1 ^ 2 + q.2 ^ 2 + 1 ≠ 0)]; ring
/-- Stereographic Jacobian factor $\tilde{g}_-(x, y) = 4 i (1 + x^2 + y^2)^{-2}$ for `psiMinus`. -/
@[expose] def planarTildeGMinus (q : ℝ × ℝ) : ℂ := ((4 / (1 + (q.1 ^ 2 + q.2 ^ 2)) ^ 2 : ℝ) : ℂ) * I
lemma planarTildeGMinus_def (q : ℝ × ℝ) :
    planarTildeGMinus q = ((4 / (1 + (q.1 ^ 2 + q.2 ^ 2)) ^ 2 : ℝ) : ℂ) * I := rfl
/-- Stereographic factor $\tilde{g}_+(x, y) = 4 (x + i y) / ((x^2 + y^2) (1 + x^2 + y^2)^2)$. -/
@[expose] def planarTildeGPlus (q : ℝ × ℝ) : ℂ :=
  4 * ((q.1 : ℂ) + I * (q.2 : ℂ)) / (((q.1 ^ 2 + q.2 ^ 2) * (1 + (q.1 ^ 2 + q.2 ^ 2)) ^ 2 : ℝ) : ℂ)
lemma planarTildeGPlus_def (q : ℝ × ℝ) : planarTildeGPlus q = 4 * ((q.1 : ℂ) + I * (q.2 : ℂ)) /
    (((q.1 ^ 2 + q.2 ^ 2) * (1 + (q.1 ^ 2 + q.2 ^ 2)) ^ 2 : ℝ) : ℂ) := rfl
/-- On $\mathbb{R}^2 \setminus \{0\}$, `planarTildeGPlus q` equals
$4 r^{-1} (1 + r^2)^{-2} e^{i\varphi(q)}$. -/
theorem planarTildeGPlus_eq_exp_planarPhi {q : ℝ × ℝ} (hq : q ≠ 0) :
    planarTildeGPlus q = ((4 / (planarR q * (1 + planarR q ^ 2) ^ 2) : ℝ) : ℂ) *
      Complex.exp (I * (planarPhi q : ℂ)) := by
  have hr2 : 0 < q.1 ^ 2 + q.2 ^ 2 := by
    by_contra! h; exact hq (Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.2])
      (sq_nonneg _))) (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q.1]) (sq_nonneg _))))
  let z : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * I
  have hz : (planarR q : ℂ) * Complex.exp (I * (planarPhi q : ℂ)) = (q.1 : ℂ) + I * (q.2 : ℂ) := by
    rw [show planarR q = ‖z‖ by rw [planarR_def, Complex.norm_def, Complex.normSq_add_mul_I],
      planarPhi_def, mul_comm I, exp_mul_I, norm_mul_cos_add_sin_mul_I]; dsimp [z]; ring
  rw [planarTildeGPlus_def, ← hz, ← planarR_sq]
  have hr_ne : (planarR q : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr2).ne'
  have hd_ne : ((1 + planarR q ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [hr_ne, hd_ne]
/-- Planar oscillatory-integral amplitude $g_-(x, y)$ for `psiMinus`. -/
@[expose] def planarAmpMinus (σ t s : ℝ) (q : ℝ × ℝ) : ℂ :=
  (gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) : ℂ) *
    planarTildeGMinus q
lemma planarAmpMinus_def (σ t s : ℝ) (q : ℝ × ℝ) : planarAmpMinus σ t s q =
    (gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) : ℂ) *
      planarTildeGMinus q := rfl
/-- Planar oscillatory-integral amplitude $g_+(x, y)$ for `tildePsiPlus`. -/
@[expose] def planarAmpPlus (σ t s : ℝ) (q : ℝ × ℝ) : ℂ :=
  (gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) : ℂ) *
    planarTildeGPlus q
lemma planarAmpPlus_def (σ t s : ℝ) (q : ℝ × ℝ) : planarAmpPlus σ t s q =
    (gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) : ℂ) *
      planarTildeGPlus q := rfl

private def cotInvAngle (r : ℝ) : ℝ := 2 * Real.arctan (1 / r)
private lemma cotInvAngle_mem_Ioo {r : ℝ} (hr : 0 < r) : cotInvAngle r ∈ Ioo 0 π :=
  ⟨by rw [cotInvAngle]; linarith [Real.arctan_pos.mpr (one_div_pos.mpr hr)],
    by rw [cotInvAngle]; linarith [Real.arctan_lt_pi_div_two (1 / r)]⟩
private lemma cos_cotInvAngle {r : ℝ} (hr : 0 < r) :
    Real.cos (cotInvAngle r) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
  rw [cotInvAngle, Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan,
    show 1 + (1 / r) ^ 2 = (r ^ 2 + 1) / r ^ 2 by field_simp [hr.ne'], div_pow, div_pow,
    Real.sq_sqrt (by positivity)]; field_simp [hr.ne', (by positivity : r ^ 2 + 1 ≠ 0)]
private lemma sin_cotInvAngle {r : ℝ} (hr : 0 < r) :
    Real.sin (cotInvAngle r) = 2 * r / (r ^ 2 + 1) := by
  rw [cotInvAngle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
    show 1 + (1 / r) ^ 2 = (r ^ 2 + 1) / r ^ 2 by field_simp [hr.ne'],
    Real.mul_self_sqrt (by positivity)]; field_simp [hr.ne', (by positivity : r ^ 2 + 1 ≠ 0)]
/-- On $\mathbb{R}^2 \setminus \{0\}$, $\cos(\mathrm{stereoTheta}(q)) = (r^2 - 1) / (r^2 + 1)$ and
$\sin(\mathrm{stereoTheta}(q)) = 2 r / (r^2 + 1)$. -/
theorem cos_sin_stereoTheta {q : ℝ × ℝ} (hr : 0 < planarR q) :
    Real.cos (stereoTheta q) = (planarR q ^ 2 - 1) / (planarR q ^ 2 + 1) ∧
      Real.sin (stereoTheta q) = 2 * planarR q / (planarR q ^ 2 + 1) :=
  ⟨cos_cotInvAngle hr, sin_cotInvAngle hr⟩
/-- Stereographic correspondence $2 \arctan(1 / R(w, t)) = \theta_0(w, t)$ for $w t > j_0 / 2$. -/
theorem two_mul_arctan_inv_stereoRadius {w t : ℝ} (hwt : besselFirstZero / 2 < w * t) :
    2 * Real.arctan (1 / stereoRadius w t) = cutoffTheta0 w t := by
  have hR := stereoRadius_pos hwt; have hmem := cotInvAngle_mem_Ioo hR
  have hsub : 0 < (w * t) ^ 2 - besselDelta := sub_pos.mpr (besselDelta_lt_sq_of_half_lt hwt)
  have hcos : Real.cos (cotInvAngle (stereoRadius w t)) = 2 * besselDelta / (w * t) ^ 2 - 1 := by
    rw [cos_cotInvAngle hR, stereoRadius_def, div_pow, Real.sq_sqrt besselDelta_pos.le,
      Real.sq_sqrt hsub.le, div_add_one hsub.ne', div_sub_one hsub.ne',
      div_div_div_cancel_right₀ hsub.ne',
      show besselDelta + ((w * t) ^ 2 - besselDelta) = (w * t) ^ 2 by ring,
      show besselDelta - ((w * t) ^ 2 - besselDelta) = 2 * besselDelta - (w * t) ^ 2 by ring,
      sub_div, div_self (besselDelta_pos.trans (besselDelta_lt_sq_of_half_lt hwt)).ne']
  rw [← cotInvAngle, ← Real.arccos_cos hmem.1.le hmem.2.le, hcos, cutoffTheta0_def]

private lemma hasDerivAt_cotInvAngle {r : ℝ} (hr : 0 < r) :
    HasDerivAt cotInvAngle (-2 / (r ^ 2 + 1)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / r ^ 2)) r := by
    simpa [one_div] using hasDerivAt_inv hr.ne'
  refine ((Real.hasDerivAt_arctan (1 / r)).comp r h1 |>.const_mul 2).congr_deriv ?_
  rw [show 1 + (1 / r) ^ 2 = (r ^ 2 + 1) / r ^ 2 by field_simp [hr.ne']]
  field_simp [hr.ne', (by positivity : r ^ 2 + 1 ≠ 0)]
private lemma strictAntiOn_cotInvAngle : StrictAntiOn cotInvAngle (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (ContinuousOn.const_mul (Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx)) 2) fun r hr ↦ ?_
  rw [interior_Ioi] at hr; rw [(hasDerivAt_cotInvAngle hr).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
private lemma image_cotInvAngle_Ioi_zero : cotInvAngle '' Ioi 0 = Ioo 0 π := by
  ext θ; refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ cotInvAngle_mem_Ioo hr, fun hθ ↦ ?_⟩
  have hhalf : θ / 2 ∈ Ioo 0 (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨(Real.tan (θ / 2))⁻¹,
    inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2), ?_⟩
  rw [cotInvAngle, one_div, inv_inv,
    Real.arctan_tan (by linarith [hhalf.1, Real.pi_pos]) hhalf.2]; ring
private lemma image_cotInvAngle_Ioi_of_pos {R : ℝ} (hR : 0 < R) :
    cotInvAngle '' Ioi R = Ioo 0 (cotInvAngle R) := by
  ext θ; refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨(cotInvAngle_mem_Ioo (hR.trans hr)).1,
    strictAntiOn_cotInvAngle hR (hR.trans hr) hr⟩, fun hθ ↦ ?_⟩
  obtain ⟨r, hr0, rfl⟩ : θ ∈ cotInvAngle '' Ioi 0 :=
    image_cotInvAngle_Ioi_zero ▸ ⟨hθ.1, hθ.2.trans (cotInvAngle_mem_Ioo hR).2⟩
  refine ⟨r, ?_, rfl⟩; by_contra hnot; rw [mem_Ioi, not_lt] at hnot
  rcases eq_or_lt_of_le hnot with rfl | hlt
  · exact hθ.2.false
  · exact (hθ.2.trans (strictAntiOn_cotInvAngle hr0 hR hlt)).false
private lemma integrableOn_four_mul_div_sq_Ioi :
    IntegrableOn (fun r : ℝ ↦ 4 * r / (r ^ 2 + 1) ^ 2) (Ioi 0) volume := by
  have hsin : IntegrableOn (fun θ : ℝ ↦ Real.sin θ) (cotInvAngle '' Ioi 0) volume :=
    image_cotInvAngle_Ioi_zero ▸ (Real.continuous_sin.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun r hr ↦ (hasDerivAt_cotInvAngle hr).hasDerivWithinAt) strictAntiOn_cotInvAngle.injOn]
      at hsin
  refine hsin.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only; rw [smul_eq_mul, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity)),
    sin_cotInvAngle hr]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring
private lemma continuous_planarPhase (p₀ s t : ℝ) : Continuous (planarPhase p₀ s t) := by
  rw [funext (planarPhase_def p₀ s t)]
  exact Continuous.sub (continuous_const.mul (continuous_const.sub (continuous_const.mul
    (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity))))
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity))

private lemma polar_iioi_eq_sphere {R θ₁ C : ℝ} (hR : 0 ≤ R) (hθ₁ : 0 ≤ θ₁)
    (him : cotInvAngle '' Ioi R = Ioo 0 θ₁) (F : ℝ × ℝ → ℂ) (hF : Continuous F)
    (hbnd : ∀ r φ, R < r → ‖F (r, φ)‖ ≤ C * (4 * r / (r ^ 2 + 1) ^ 2)) (G : ℝ → ℝ → ℂ)
    (heq : ∀ r φ, R < r → ((2 / (r ^ 2 + 1) : ℝ) : ℂ) * G φ (cotInvAngle r) = F (r, φ)) :
    (∫ p in Ioi R ×ˢ Ioo (-π) π, F p) = ∫ φ in (-π)..π, ∫ θ in (0 : ℝ)..θ₁, G φ θ := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  have hdom : IntegrableOn (fun z : ℝ × ℝ ↦ C * (4 * z.2 / (z.2 ^ 2 + 1) ^ 2))
      (Ioo (-π) π ×ˢ Ioi R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_const (by simp)).mul_prod
      (integrableOn_four_mul_div_sq_Ioi.mono_set (Ioi_subset_Ioi hR))
  have hF_swap : IntegrableOn (fun z : ℝ × ℝ ↦ F z.swap)
      (Ioo (-π) π ×ˢ Ioi R) (volume.prod volume) :=
    hdom.mono' (Measure.volume_eq_prod ℝ ℝ ▸
      ((hF.comp continuous_swap).continuousOn.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioi)))
      (eventually_of_mem (self_mem_ae_restrict (measurableSet_Ioo.prod measurableSet_Ioi))
        fun ⟨φ, r⟩ ⟨_, hr⟩ ↦ hbnd r φ hr)
  rw [← setIntegral_prod_swap (Ioi R) (Ioo (-π) π) F,
    setIntegral_prod (fun z : ℝ × ℝ ↦ F z.swap) hF_swap, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hθ₁, integral_Ioc_eq_integral_Ioo, ← him,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r hr ↦ (hasDerivAt_cotInvAngle (hR.trans_lt hr)).hasDerivWithinAt)
      (strictAntiOn_cotInvAngle.injOn.mono (Ioi_subset_Ioi hR)) (G φ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  simp only [Prod.swap_prod_mk]
  rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity)), neg_div, neg_neg,
    real_smul, heq r φ hr]

private lemma polar_sq (r φ : ℝ) : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm I, norm_exp_ofReal_mul_I]
private abbrev planarExp (w p₀ s t : ℝ) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (I * (w : ℂ) * (planarPhase p₀ s t q : ℂ))
private lemma norm_planarExp (w p₀ s t : ℝ) (q : ℝ × ℝ) : ‖planarExp w p₀ s t q‖ = 1 := by
  rw [planarExp, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]
private lemma planarPhase_polar {r : ℝ} (hr : 0 < r) (p₀ s t φ : ℝ) :
    planarPhase p₀ s t (polarCoord.symm (r, φ)) =
      p₀ * (s - t * Real.cos (cotInvAngle r)) - t * Real.sin (cotInvAngle r) * Real.sin φ := by
  rw [planarPhase_def, polarCoord_symm_apply, polar_sq, cos_cotInvAngle hr, sin_cotInvAngle hr]
  ring
private def stereoPolarBase (w p₀ σ t s : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((gaussianAmp σ (s - t * ((p.1 ^ 2 - 1) / (p.1 ^ 2 + 1))) * (4 / (p.1 ^ 2 + 1) ^ 2) : ℝ) : ℂ) *
    planarExp w p₀ s t (polarCoord.symm p)
private lemma continuous_stereoPolarBase (w p₀ σ t s : ℝ) :
    Continuous (stereoPolarBase w p₀ σ t s) := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ gaussianAmp σ (s - t * ((p.1 ^ 2 - 1) / (p.1 ^ 2 + 1))) :=
    (continuous_gaussianAmp σ).comp (continuous_const.sub (continuous_const.mul
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)))
  have h2 : Continuous fun p : ℝ × ℝ ↦ 4 / (p.1 ^ 2 + 1) ^ 2 :=
    Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity
  have h3 := (continuous_planarPhase p₀ s t).comp continuous_polarCoord_symm
  unfold stereoPolarBase planarExp; fun_prop
private lemma norm_stereoPolarBase_le (w p₀ σ t s r φ : ℝ) :
    ‖stereoPolarBase w p₀ σ t s (r, φ)‖ ≤
      (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * (4 / (r ^ 2 + 1) ^ 2) := by
  rw [stereoPolarBase, norm_mul, norm_planarExp, mul_one, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 4 / (r ^ 2 + 1) ^ 2)]
  have h := abs_gaussianAmp_le σ (s - t * ((r ^ 2 - 1) / (r ^ 2 + 1))); gcongr
private lemma stereoPolarBase_eq {r : ℝ} (hr : 0 < r) (w p₀ σ t s φ : ℝ) :
    stereoPolarBase w p₀ σ t s (r, φ) =
      (gaussianAmp σ (s - t * Real.cos (cotInvAngle r)) : ℂ) * ((4 / (r ^ 2 + 1) ^ 2 : ℝ) : ℂ) *
        sphereExp w p₀ s t (cotInvAngle r) φ := by
  rw [stereoPolarBase, planarExp, planarPhase_polar hr, ← cos_cotInvAngle hr, ofReal_mul]

/-- Stereographic planar oscillatory integral representation of `psiMinus` for $t > 0$. -/
theorem psiMinus_eq_planar_integral (w p₀ σ : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    psiMinus w p₀ σ t s = (-I * (w : ℂ) * (t : ℂ) / (4 * Real.pi)) *
      ∫ q : ℝ × ℝ,
        ((gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) *
            (4 / (q.1 ^ 2 + q.2 ^ 2 + 1) ^ 2) : ℝ) : ℂ) *
          Complex.exp (I * (w : ℂ) * (planarPhase p₀ s t q : ℂ)) := by
  rw [psiMinus_eq_sphere_integral w p₀ σ ht s]; congr 1; symm
  let f : ℝ × ℝ → ℂ := fun q ↦
    ((gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) *
        (4 / (q.1 ^ 2 + q.2 ^ 2 + 1) ^ 2) : ℝ) : ℂ) * planarExp w p₀ s t q
  change ∫ q : ℝ × ℝ, f q = _; rw [← integral_comp_polarCoord_symm f, polarCoord_target]
  have hpolar : ∀ p : ℝ × ℝ, p.1 • f (polarCoord.symm p) =
      (p.1 : ℂ) * stereoPolarBase w p₀ σ t s p := fun ⟨r, φ⟩ ↦ by
    simp only [f, stereoPolarBase, real_smul, polarCoord_symm_apply, polar_sq]
  simp_rw [hpolar]; have hcont := continuous_stereoPolarBase w p₀ σ t s
  refine polar_iioi_eq_sphere (C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4)) le_rfl Real.pi_pos.le
    image_cotInvAngle_Ioi_zero _ (by fun_prop) (fun r φ hr ↦ ?_) _ fun r φ hr ↦ ?_
  · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖stereoPolarBase w p₀ σ t s (r, φ)‖
        ≤ r * ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * (4 / (r ^ 2 + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left (norm_stereoPolarBase_le w p₀ σ t s r φ) hr.le
      _ = (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * (4 * r / (r ^ 2 + 1) ^ 2) := by ring
  · rw [stereoPolarBase_eq hr]
    have hc := congrArg Complex.ofReal (show (2 / (r ^ 2 + 1)) * Real.sin (cotInvAngle r) =
      r * (4 / (r ^ 2 + 1) ^ 2) by
      rw [sin_cotInvAngle hr]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring)
    simp only [ofReal_mul] at hc ⊢
    linear_combination (gaussianAmp σ (s - t * Real.cos (cotInvAngle r)) : ℂ) *
      sphereExp w p₀ s t (cotInvAngle r) φ * hc

/-- Amplitude-form planar oscillatory integral representation of `psiMinus` for $t > 0$. -/
theorem psiMinus_eq_planarAmpMinus_integral (w p₀ σ : ℝ) {t : ℝ} (ht : 0 < t) (s : ℝ) :
    psiMinus w p₀ σ t s = (-(w : ℂ) * (t : ℂ) / (4 * Real.pi)) *
      ∫ q : ℝ × ℝ,
        planarAmpMinus σ t s q * Complex.exp (I * (w : ℂ) * (planarPhase p₀ s t q : ℂ)) := by
  rw [psiMinus_eq_planar_integral w p₀ σ ht s]
  simp_rw [show ∀ q, planarAmpMinus σ t s q * planarExp w p₀ s t q =
    I * (((gaussianAmp σ (s - t * ((q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))) *
      (4 / (q.1 ^ 2 + q.2 ^ 2 + 1) ^ 2) : ℝ) : ℂ) * planarExp w p₀ s t q) from fun q ↦ by
    rw [planarAmpMinus_def, planarTildeGMinus_def, add_comm 1 (q.1 ^ 2 + q.2 ^ 2), ofReal_mul]
    ring]
  rw [integral_const_mul]; ring

/-- Stereographic planar oscillatory integral representation of `tildePsiPlus` over the exterior
disk `{q | stereoRadius w t ≤ planarR q}` when $t > 0$ and $w t > j_0 / 2$. -/
theorem tildePsiPlus_eq_planar_integral {w : ℝ} (p₀ σ : ℝ) {t : ℝ} (ht : 0 < t)
    (hwt : besselFirstZero / 2 < w * t) (s : ℝ) :
    tildePsiPlus 1 (besselDelta / (w * t) ^ 2) w p₀ σ t s =
      (-(w : ℂ) * (t : ℂ) / (4 * Real.pi)) *
        ∫ q in {q : ℝ × ℝ | stereoRadius w t ≤ planarR q},
          planarAmpPlus σ t s q * Complex.exp (I * (w : ℂ) * (planarPhase p₀ s t q : ℂ)) := by
  have hR := stereoRadius_pos hwt; have hθ₀ := cutoffTheta0_mem_Ioo hwt
  rw [tildePsiPlus_eq_sphere_integral p₀ σ ht hwt s]; congr 1; symm
  let R : ℝ := stereoRadius w t; let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | R ≤ planarR q}
  let g : ℝ × ℝ → ℂ := fun q ↦ planarAmpPlus σ t s q * planarExp w p₀ s t q
  have hD : MeasurableSet D := (isClosed_le continuous_const
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).measurableSet
  change ∫ q in D, g q = _
  rw [← integral_indicator hD, ← integral_comp_polarCoord_symm (D.indicator g), polarCoord_target]
  let F : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (I * (p.2 : ℂ)) * stereoPolarBase w p₀ σ t s p
  trans ∫ p in Ioi R ×ˢ Ioo (-π) π, F p
  · trans ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, {p : ℝ × ℝ | R ≤ p.1}.indicator F p
    · refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        fun ⟨r, φ⟩ ⟨hr, _⟩ ↦ ?_
      have hmem : polarCoord.symm (r, φ) ∈ D ↔ R ≤ r := by
        change R ≤ planarR _ ↔ R ≤ r
        rw [planarR_def, polarCoord_symm_apply, polar_sq, Real.sqrt_sq hr.le]
      by_cases hRr : R ≤ r
      · rw [indicator_of_mem (hmem.mpr hRr), indicator_of_mem hRr]
        simp only [F, stereoPolarBase, g, real_smul, planarAmpPlus_def, planarTildeGPlus_def,
          polarCoord_symm_apply, polar_sq]
        rw [show ((r * Real.cos φ : ℝ) : ℂ) + I * ((r * Real.sin φ : ℝ) : ℂ) =
          (r : ℂ) * Complex.exp (I * (φ : ℂ)) by
          rw [show I * (φ : ℂ) = (φ : ℂ) * I by ring, exp_mul_I]; push_cast; ring,
          add_comm 1 (r ^ 2)]
        have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
        have hd_ne : ((r ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
        push_cast; field_simp [hr_ne, hd_ne]
      · rw [indicator_of_notMem (mt hmem.mp hRr), smul_zero, indicator_of_notMem hRr]
    · have hset : (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) ∩ {p : ℝ × ℝ | R ≤ p.1} = Ici R ×ˢ Ioo (-π) π := by
        ext ⟨r, φ⟩; simp only [mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo, mem_ofPred_eq, mem_Ici]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hR.trans_le h.1, h.2⟩, h.1⟩⟩
      rw [setIntegral_indicator (isClosed_le continuous_const continuous_fst).measurableSet, hset,
        show (volume : Measure (ℝ × ℝ)).restrict (Ici R ×ˢ Ioo (-π) π) =
          (volume : Measure (ℝ × ℝ)).restrict (Ioi R ×ˢ Ioo (-π) π) by
          rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, ← Measure.prod_restrict,
            restrict_Ioi_eq_restrict_Ici]]
  · have hcont := continuous_stereoPolarBase w p₀ σ t s
    have hF_cont : Continuous F := by dsimp [F]; fun_prop
    refine polar_iioi_eq_sphere (C := (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) / R) hR.le hθ₀.1.le
      (two_mul_arctan_inv_stereoRadius hwt ▸ image_cotInvAngle_Ioi_of_pos hR) F hF_cont
      (fun r φ hrR ↦ ?_) _ fun r φ hrR ↦ ?_
    · dsimp only [F]; rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
      calc ‖stereoPolarBase w p₀ σ t s (r, φ)‖
          ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * (4 / (r ^ 2 + 1) ^ 2) :=
            norm_stereoPolarBase_le w p₀ σ t s r φ
        _ ≤ (2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) * ((r / R) * (4 / (r ^ 2 + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
              ((one_le_div hR).mpr hrR.le)) (by positivity)
        _ = ((2 * π * σ ^ 2) ^ (-(1 : ℝ) / 4) / R) * (4 * r / (r ^ 2 + 1) ^ 2) := by ring
    · have hr : 0 < r := hR.trans hrR
      dsimp only [F]; rw [stereoPolarBase_eq hr]
      have hc := congrArg Complex.ofReal (show (2 / (r ^ 2 + 1)) *
          ((1 - Real.cos (cotInvAngle r)) / Real.sin (cotInvAngle r) * Real.sin (cotInvAngle r)) =
          4 / (r ^ 2 + 1) ^ 2 by
        rw [one_sub_cos_div_sin_mul_sin (cotInvAngle_mem_Ioo hr).1.le (cotInvAngle_mem_Ioo hr).2,
          cos_cotInvAngle hr]; field_simp [(by positivity : r ^ 2 + 1 ≠ 0)]; ring)
      simp only [ofReal_mul] at hc ⊢
      linear_combination (gaussianAmp σ (s - t * Real.cos (cotInvAngle r)) : ℂ) *
        Complex.exp (I * (φ : ℂ)) * sphereExp w p₀ s t (cotInvAngle r) φ * hc

/-! ### 3. Critical Points, Gradient, Hessian, Signature, and Domain Inclusion -/

/-- Exact first partial derivative $\partial_x \phi(x, y)$ of `planarPhase`. -/
theorem deriv_planarPhase_fst (p₀ s t x y : ℝ) :
    deriv (fun x' ↦ planarPhase p₀ s t (x', y)) x =
      -4 * t * (p₀ - y) * x / (x ^ 2 + y ^ 2 + 1) ^ 2 := by
  rw [funext fun x' ↦ planarPhase_eq_sub_mul_planarReducedPhase p₀ s t (x', y)]
  simp only [planarReducedPhase_def]
  have hd : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 + y ^ 2 + 1) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const 1
  have hd_ne : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  refine (HasDerivAt.const_sub (p₀ * s) (((hasDerivAt_const x p₀).fun_add
    ((hasDerivAt_const x (2 * (y - p₀))).fun_div hd hd_ne)).const_mul t) |>.congr_deriv ?_).deriv
  field_simp [hd_ne]; ring

/-- Exact first partial derivative $\partial_y \phi(x, y)$ of `planarPhase`. -/
theorem deriv_planarPhase_snd (p₀ s t x y : ℝ) :
    deriv (fun y' ↦ planarPhase p₀ s t (x, y')) y =
      -2 * t * (x ^ 2 - y ^ 2 + 2 * p₀ * y + 1) / (x ^ 2 + y ^ 2 + 1) ^ 2 := by
  rw [funext fun y' ↦ planarPhase_eq_sub_mul_planarReducedPhase p₀ s t (x, y')]
  simp only [planarReducedPhase_def]
  have hn : HasDerivAt (fun y' : ℝ ↦ 2 * (y' - p₀)) 2 y := by
    simpa using ((hasDerivAt_id y).sub_const p₀).const_mul 2
  have hd : HasDerivAt (fun y' : ℝ ↦ x ^ 2 + y' ^ 2 + 1) (2 * y) y := by
    simpa using ((hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)).add_const 1
  have hd_ne : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  refine (HasDerivAt.const_sub (p₀ * s)
    (((hasDerivAt_const y p₀).fun_add (hn.fun_div hd hd_ne)).const_mul t) |>.congr_deriv ?_).deriv
  field_simp [hd_ne]; ring

/-- Upper critical ordinate $y_+(p_0) = p_0 + \sqrt{p_0^2 + 1} > 0$ of `planarPhase`. -/
@[expose] def critYPlus (p₀ : ℝ) : ℝ := p₀ + Real.sqrt (p₀ ^ 2 + 1)
lemma critYPlus_def (p₀ : ℝ) : critYPlus p₀ = p₀ + Real.sqrt (p₀ ^ 2 + 1) := rfl
/-- Lower critical ordinate $y_-(p_0) = p_0 - \sqrt{p_0^2 + 1} < 0$ of `planarPhase`. -/
@[expose] def critYMinus (p₀ : ℝ) : ℝ := p₀ - Real.sqrt (p₀ ^ 2 + 1)
lemma critYMinus_def (p₀ : ℝ) : critYMinus p₀ = p₀ - Real.sqrt (p₀ ^ 2 + 1) := rfl
private lemma abs_lt_sqrt_sq_add_one (p₀ : ℝ) : |p₀| < Real.sqrt (p₀ ^ 2 + 1) :=
  Real.sqrt_sq_eq_abs p₀ ▸ Real.sqrt_lt_sqrt (sq_nonneg p₀) (by linarith)
/-- Strict sign separation $y_-(p_0) < 0 < y_+(p_0)$ for every $p_0 \in \mathbb{R}$. -/
theorem critYMinus_lt_zero_lt_critYPlus (p₀ : ℝ) : critYMinus p₀ < 0 ∧ 0 < critYPlus p₀ := by
  have h := abs_lt.mp (abs_lt_sqrt_sq_add_one p₀)
  exact ⟨by rw [critYMinus_def]; linarith, by rw [critYPlus_def]; linarith⟩
/-- Positivity of `critYPlus p₀`. -/
theorem critYPlus_pos (p₀ : ℝ) : 0 < critYPlus p₀ := (critYMinus_lt_zero_lt_critYPlus p₀).2
/-- Negativity of `critYMinus p₀`. -/
theorem critYMinus_neg (p₀ : ℝ) : critYMinus p₀ < 0 := (critYMinus_lt_zero_lt_critYPlus p₀).1
/-- Reciprocal relation $y_+(p_0) y_-(p_0) = -1$. -/
theorem critYPlus_mul_critYMinus (p₀ : ℝ) : critYPlus p₀ * critYMinus p₀ = -1 := by
  rw [critYPlus_def, critYMinus_def]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p₀ ^ 2 + 1)]
private lemma critYMinus_eq_neg_critYPlus_neg (p₀ : ℝ) : critYMinus p₀ = -critYPlus (-p₀) := by
  rw [critYMinus_def, critYPlus_def, neg_sq]; ring
private lemma critYPlus_sq_sub (p₀ : ℝ) : critYPlus p₀ ^ 2 - 2 * p₀ * critYPlus p₀ - 1 = 0 := by
  rw [critYPlus_def]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p₀ ^ 2 + 1)]
private lemma critYMinus_sq_sub (p₀ : ℝ) : critYMinus p₀ ^ 2 - 2 * p₀ * critYMinus p₀ - 1 = 0 := by
  rw [critYMinus_def]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ p₀ ^ 2 + 1)]
private lemma critYPlus_sq_add_one (p₀ : ℝ) :
    critYPlus p₀ ^ 2 + 1 = 2 * Real.sqrt (p₀ ^ 2 + 1) * critYPlus p₀ := by
  have h := critYPlus_sq_sub p₀; rw [critYPlus_def] at h ⊢; nlinarith
private lemma critYMinus_sq_add_one (p₀ : ℝ) :
    critYMinus p₀ ^ 2 + 1 = -2 * Real.sqrt (p₀ ^ 2 + 1) * critYMinus p₀ := by
  have h := critYMinus_sq_sub p₀; rw [critYMinus_def] at h ⊢; nlinarith
private lemma one_add_critY_sq_sq (p₀ : ℝ) :
    (1 + critYPlus p₀ ^ 2) ^ 2 = 4 * (1 + p₀ ^ 2) * critYPlus p₀ ^ 2 ∧
      (1 + critYMinus p₀ ^ 2) ^ 2 = 4 * (1 + p₀ ^ 2) * critYMinus p₀ ^ 2 := by
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ p₀ ^ 2 + 1)
  exact ⟨by rw [add_comm, critYPlus_sq_add_one]; nlinarith,
    by rw [add_comm, critYMinus_sq_add_one]; nlinarith⟩

/-- For $t \neq 0$, both first partial derivatives of `planarPhase p₀ s t` vanish at $(x, y)$ if
and only if $(x, y) = (0, y_+(p_0))$ or $(x, y) = (0, y_-(p_0))$. -/
theorem planarPhase_critical_iff (p₀ s : ℝ) {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    (deriv (fun x' ↦ planarPhase p₀ s t (x', y)) x = 0 ∧
        deriv (fun y' ↦ planarPhase p₀ s t (x, y')) y = 0) ↔
      (x = 0 ∧ y = critYPlus p₀) ∨ (x = 0 ∧ y = critYMinus p₀) := by
  rw [deriv_planarPhase_fst, deriv_planarPhase_snd, div_eq_zero_iff, div_eq_zero_iff]
  simp only [(by positivity : (x ^ 2 + y ^ 2 + 1) ^ 2 ≠ 0), or_false]
  refine ⟨fun ⟨hx1, hy1⟩ ↦ ?_, ?_⟩
  · have hq : x ^ 2 - y ^ 2 + 2 * p₀ * y + 1 = 0 :=
      (mul_eq_zero.mp hy1).resolve_left (by intro h; exact ht (by linarith))
    have hx0 : x = 0 := by
      by_contra hx_ne; have hx' := (mul_eq_zero.mp hx1).resolve_right hx_ne
      have hyp : p₀ - y = 0 :=
        (mul_eq_zero.mp hx').resolve_left (by intro h; exact ht (by linarith))
      have hy_eq : y = p₀ := by linarith
      subst hy_eq; nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (y - p₀) ^ 2 = Real.sqrt (p₀ ^ 2 + 1) ^ 2 by
      rw [Real.sq_sqrt (by positivity)]; linarith) with hp | hm
    · exact Or.inl ⟨rfl, by rw [critYPlus_def]; linarith⟩
    · exact Or.inr ⟨rfl, by rw [critYMinus_def]; linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by ring, by linear_combination 2 * t * critYPlus_sq_sub p₀⟩
    · exact ⟨by ring, by linear_combination 2 * t * critYMinus_sq_sub p₀⟩

private lemma critY_ratio (p₀ : ℝ) :
    (critYPlus p₀ ^ 2 - 1) / (critYPlus p₀ ^ 2 + 1) = vel0 p₀ ∧
      (critYMinus p₀ ^ 2 - 1) / (critYMinus p₀ ^ 2 + 1) = -vel0 p₀ := by
  have h1 : ∀ p₀, (critYPlus p₀ ^ 2 - 1) / (critYPlus p₀ ^ 2 + 1) = vel0 p₀ := fun p₀ ↦ by
    have hE : Real.sqrt (p₀ ^ 2 + 1) = Real.sqrt (1 + p₀ ^ 2) := by ring_nf
    rw [critYPlus_sq_add_one, show critYPlus p₀ ^ 2 - 1 = 2 * p₀ * critYPlus p₀ by
      linarith [critYPlus_sq_sub p₀], vel0_eq, ← hE]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < p₀ ^ 2 + 1)).ne', (critYPlus_pos p₀).ne']
  refine ⟨h1 p₀, ?_⟩
  rw [critYMinus_eq_neg_critYPlus_neg, neg_sq, h1 (-p₀), vel0_eq, vel0_eq, neg_sq]; ring

/-- Polar and spherical coordinates of `(0, critYPlus p₀)` and `(0, critYMinus p₀)`. -/
theorem critical_polar_and_cos_stereoTheta (p₀ : ℝ) :
    planarPhi (0, critYPlus p₀) = Real.pi / 2 ∧ planarPhi (0, critYMinus p₀) = -(Real.pi / 2) ∧
      Real.cos (stereoTheta (0, critYPlus p₀)) = vel0 p₀ ∧
      Real.cos (stereoTheta (0, critYMinus p₀)) = -vel0 p₀ := by
  have hy_pos := critYPlus_pos p₀; have hy_neg := critYMinus_neg p₀
  have hr_p : 0 < planarR (0, critYPlus p₀) := Real.sqrt_pos.mpr (by positivity)
  have hr_m : 0 < planarR (0, critYMinus p₀) :=
    Real.sqrt_pos.mpr (by linarith [sq_pos_of_ne_zero hy_neg.ne])
  refine ⟨by rw [planarPhi_def, ofReal_zero, zero_add, arg_eq_pi_div_two_iff]; simp [hy_pos],
    by rw [planarPhi_def, ofReal_zero, zero_add, arg_eq_neg_pi_div_two_iff]; simp [hy_neg],
    by rw [(cos_sin_stereoTheta hr_p).1, planarR_sq, zero_pow two_ne_zero, zero_add]
       exact (critY_ratio p₀).1,
    by rw [(cos_sin_stereoTheta hr_m).1, planarR_sq, zero_pow two_ne_zero, zero_add]
       exact (critY_ratio p₀).2⟩

/-- Phase values $\phi(0, y_\pm) = p_0 s \mp E_0(p_0) t$ at the two critical points. -/
theorem planarPhase_critY (p₀ s t : ℝ) :
    planarPhase p₀ s t (0, critYPlus p₀) = p₀ * s - energy0 p₀ * t ∧
      planarPhase p₀ s t (0, critYMinus p₀) = p₀ * s + energy0 p₀ * t := by
  have h1 : ∀ p₀ s t, planarPhase p₀ s t (0, critYPlus p₀) = p₀ * s - energy0 p₀ * t := by
    intro p₀ s t; have hy_pos : critYPlus p₀ ≠ 0 := (critYPlus_pos p₀).ne'
    have hE : Real.sqrt (p₀ ^ 2 + 1) = energy0 p₀ := by rw [energy0_eq]; ring_nf
    have hE_ne : Real.sqrt (p₀ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul := critYPlus_mul_critYMinus p₀
    rw [planarPhase_eq_sub_mul_planarReducedPhase, planarReducedPhase_def]
    simp only [zero_pow two_ne_zero, zero_add]
    rw [critYPlus_sq_add_one, show critYPlus p₀ - p₀ = Real.sqrt (p₀ ^ 2 + 1) by
        rw [critYPlus_def]; ring,
      show 2 * Real.sqrt (p₀ ^ 2 + 1) / (2 * Real.sqrt (p₀ ^ 2 + 1) * critYPlus p₀) =
        1 / critYPlus p₀ by field_simp [hE_ne, hy_pos],
      show 1 / critYPlus p₀ = -critYMinus p₀ by field_simp [hy_pos]; linarith, critYMinus_def, ← hE]
    ring
  refine ⟨h1 p₀ s t, ?_⟩
  rw [show planarPhase p₀ s t (0, critYMinus p₀) = planarPhase (-p₀) (-s) (-t) (0, critYPlus (-p₀))
    by rw [critYMinus_eq_neg_critYPlus_neg, planarPhase_def, planarPhase_def]; ring,
    h1, energy0_eq, neg_sq, ← energy0_eq]; ring

/-- Genuine $2 \times 2$ Hessian matrix of `planarPhase p₀ s t` at `q = (x, y)` from iterated
partial derivatives. -/
@[expose] def planarPhaseHessian (p₀ s t : ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![deriv (fun x' ↦ deriv (fun x'' ↦ planarPhase p₀ s t (x'', q.2)) x') q.1,
      deriv (fun y' ↦ deriv (fun x' ↦ planarPhase p₀ s t (x', y')) q.1) q.2],
    ![deriv (fun x' ↦ deriv (fun y' ↦ planarPhase p₀ s t (x', y')) q.2) q.1,
      deriv (fun y' ↦ deriv (fun y'' ↦ planarPhase p₀ s t (q.1, y'')) y') q.2]]
lemma planarPhaseHessian_def (p₀ s t : ℝ) (q : ℝ × ℝ) : planarPhaseHessian p₀ s t q =
    Matrix.of ![![deriv (fun x' ↦ deriv (fun x'' ↦ planarPhase p₀ s t (x'', q.2)) x') q.1,
        deriv (fun y' ↦ deriv (fun x' ↦ planarPhase p₀ s t (x', y')) q.1) q.2],
      ![deriv (fun x' ↦ deriv (fun y' ↦ planarPhase p₀ s t (x', y')) q.2) q.1,
        deriv (fun y' ↦ deriv (fun y'' ↦ planarPhase p₀ s t (q.1, y'')) y') q.2]] := rfl

private lemma deriv_div_sq_fst {N : ℝ → ℝ} {N' x y : ℝ} (hN : HasDerivAt N N' x) :
    deriv (fun x' ↦ N x' / (x' ^ 2 + y ^ 2 + 1) ^ 2) x =
      (N' * (x ^ 2 + y ^ 2 + 1) - 4 * x * N x) / (x ^ 2 + y ^ 2 + 1) ^ 3 := by
  have hd : HasDerivAt (fun x' : ℝ ↦ (x' ^ 2 + y ^ 2 + 1) ^ 2)
      (2 * (x ^ 2 + y ^ 2 + 1) * (2 * x)) x :=
    ((((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const 1).pow 2).congr_deriv (by ring)
  have hu : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  rw [(hN.fun_div hd (pow_ne_zero 2 hu)).deriv]; field_simp [hu]; ring
private lemma deriv_div_sq_snd {N : ℝ → ℝ} {N' x y : ℝ} (hN : HasDerivAt N N' y) :
    deriv (fun y' ↦ N y' / (x ^ 2 + y' ^ 2 + 1) ^ 2) y =
      (N' * (x ^ 2 + y ^ 2 + 1) - 4 * y * N y) / (x ^ 2 + y ^ 2 + 1) ^ 3 := by
  have hd : HasDerivAt (fun y' : ℝ ↦ (x ^ 2 + y' ^ 2 + 1) ^ 2)
      (2 * (x ^ 2 + y ^ 2 + 1) * (2 * y)) y :=
    ((((hasDerivAt_const y (x ^ 2)).fun_add (hasDerivAt_pow 2 y)).add_const 1).pow 2).congr_deriv
      (by ring)
  have hu : x ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  rw [(hN.fun_div hd (pow_ne_zero 2 hu)).deriv]; field_simp [hu]; ring

/-- Closed-form matrix expression for `planarPhaseHessian p₀ s t (x, y)` at every $(x, y)$. -/
theorem planarPhaseHessian_eq (p₀ s t x y : ℝ) :
    planarPhaseHessian p₀ s t (x, y) = (-4 * t / (x ^ 2 + y ^ 2 + 1) ^ 3) •
      Matrix.of ![![(p₀ - y) * (-3 * x ^ 2 + y ^ 2 + 1), -x * (x ^ 2 - 3 * y ^ 2 + 1 + 4 * p₀ * y)],
        ![-x * (x ^ 2 - 3 * y ^ 2 + 1 + 4 * p₀ * y),
          (p₀ - y) * (x ^ 2 + y ^ 2 + 1) - 2 * y * (x ^ 2 - y ^ 2 + 2 * p₀ * y + 1)]] := by
  have h00 : deriv (fun x' ↦ deriv (fun x'' ↦ planarPhase p₀ s t (x'', y)) x') x =
      (-4 * t / (x ^ 2 + y ^ 2 + 1) ^ 3) * ((p₀ - y) * (-3 * x ^ 2 + y ^ 2 + 1)) := by
    simp_rw [deriv_planarPhase_fst]
    rw [deriv_div_sq_fst ((hasDerivAt_id' x).const_mul (-4 * t * (p₀ - y)))]; ring
  have h01 : deriv (fun y' ↦ deriv (fun x' ↦ planarPhase p₀ s t (x', y')) x) y =
      (-4 * t / (x ^ 2 + y ^ 2 + 1) ^ 3) * (-x * (x ^ 2 - 3 * y ^ 2 + 1 + 4 * p₀ * y)) := by
    simp_rw [deriv_planarPhase_fst]
    rw [deriv_div_sq_snd (N' := 4 * t * x) ((((hasDerivAt_const y p₀).fun_sub
      (hasDerivAt_id' y)).const_mul (-4 * t)).mul_const x |>.congr_deriv (by ring))]; ring
  have h10 : deriv (fun x' ↦ deriv (fun y' ↦ planarPhase p₀ s t (x', y')) y) x =
      (-4 * t / (x ^ 2 + y ^ 2 + 1) ^ 3) * (-x * (x ^ 2 - 3 * y ^ 2 + 1 + 4 * p₀ * y)) := by
    simp_rw [deriv_planarPhase_snd]
    have hq : HasDerivAt (fun x' : ℝ ↦ x' ^ 2 - y ^ 2 + 2 * p₀ * y + 1) (2 * x) x := by
      simpa using (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).add_const (2 * p₀ * y)).add_const 1
    rw [deriv_div_sq_fst (hq.const_mul (-2 * t))]; ring
  have h11 : deriv (fun y' ↦ deriv (fun y'' ↦ planarPhase p₀ s t (x, y'')) y') y =
      (-4 * t / (x ^ 2 + y ^ 2 + 1) ^ 3) *
        ((p₀ - y) * (x ^ 2 + y ^ 2 + 1) - 2 * y * (x ^ 2 - y ^ 2 + 2 * p₀ * y + 1)) := by
    simp_rw [deriv_planarPhase_snd]
    have hq : HasDerivAt (fun y' : ℝ ↦ x ^ 2 - y' ^ 2 + 2 * p₀ * y' + 1) (-2 * y + 2 * p₀) y :=
      ((((hasDerivAt_const y (x ^ 2)).fun_sub (hasDerivAt_pow 2 y)).fun_add
        ((hasDerivAt_id' y).const_mul (2 * p₀))).add_const 1).congr_deriv (by ring)
    rw [deriv_div_sq_snd (hq.const_mul (-2 * t))]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarPhaseHessian_def, h00, h01, h10, h11]

/-- Evaluation of `planarPhaseHessian` at `(0, critYPlus p₀)`. -/
theorem planarPhaseHessian_critYPlus (p₀ s t : ℝ) :
    planarPhaseHessian p₀ s t (0, critYPlus p₀) =
      (t / (Real.sqrt (p₀ ^ 2 + 1) * critYPlus p₀ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [planarPhaseHessian_eq]
  have hy_ne : critYPlus p₀ ≠ 0 := (critYPlus_pos p₀).ne'
  have hE_ne : Real.sqrt (p₀ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd : (-4 * t / (0 ^ 2 + critYPlus p₀ ^ 2 + 1) ^ 3) *
      ((p₀ - critYPlus p₀) * (-3 * 0 ^ 2 + critYPlus p₀ ^ 2 + 1)) =
      t / (Real.sqrt (p₀ ^ 2 + 1) * critYPlus p₀ ^ 2) := by
    simp only [zero_pow two_ne_zero, mul_zero, zero_add]
    rw [critYPlus_sq_add_one, show p₀ - critYPlus p₀ = -Real.sqrt (p₀ ^ 2 + 1) by
      rw [critYPlus_def]; ring]; field_simp [hE_ne, hy_ne]; ring
  have hq0 : 0 ^ 2 - critYPlus p₀ ^ 2 + 2 * p₀ * critYPlus p₀ + 1 = 0 := by
    linarith [critYPlus_sq_sub p₀]
  ext i j; fin_cases i <;> fin_cases j
  · simpa using hd
  · simp
  · simp
  · simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      hq0, mul_zero, sub_zero]; simpa using hd

/-- Evaluation of `planarPhaseHessian` at `(0, critYMinus p₀)`. -/
theorem planarPhaseHessian_critYMinus (p₀ s t : ℝ) :
    planarPhaseHessian p₀ s t (0, critYMinus p₀) =
      (-t / (Real.sqrt (p₀ ^ 2 + 1) * critYMinus p₀ ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hsym : planarPhaseHessian p₀ s t (0, critYMinus p₀) =
      planarPhaseHessian (-p₀) s (-t) (0, critYPlus (-p₀)) := by
    rw [critYMinus_eq_neg_critYPlus_neg, planarPhaseHessian_eq, planarPhaseHessian_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsym, planarPhaseHessian_critYPlus, critYMinus_eq_neg_critYPlus_neg, neg_sq, neg_sq]

/-- Hessian determinant at `(0, critYPlus p₀)` and strict positivity when $t \neq 0$. -/
theorem det_planarPhaseHessian_critYPlus (p₀ s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det =
      t ^ 2 / ((p₀ ^ 2 + 1) * critYPlus p₀ ^ 4) ∧
      0 < (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det := by
  have hdet : (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det =
      t ^ 2 / ((p₀ ^ 2 + 1) * critYPlus p₀ ^ 4) := by
    rw [planarPhaseHessian_critYPlus, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact ⟨hdet, hdet ▸ div_pos (sq_pos_of_ne_zero ht)
    (mul_pos (by positivity) (pow_pos (critYPlus_pos p₀) 4))⟩

/-- Hessian determinant at `(0, critYMinus p₀)` and strict positivity when $t \neq 0$. -/
theorem det_planarPhaseHessian_critYMinus (p₀ s : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det =
      t ^ 2 / ((p₀ ^ 2 + 1) * critYMinus p₀ ^ 4) ∧
      0 < (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det := by
  have hdet : (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det =
      t ^ 2 / ((p₀ ^ 2 + 1) * critYMinus p₀ ^ 4) := by
    rw [planarPhaseHessian_critYMinus, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      div_pow, neg_sq, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hy4 : 0 < critYMinus p₀ ^ 4 := by
    rw [critYMinus_eq_neg_critYPlus_neg, Even.neg_pow ⟨2, rfl⟩]; exact pow_pos (critYPlus_pos _) 4
  exact ⟨hdet, hdet ▸ div_pos (sq_pos_of_ne_zero ht) (mul_pos (by positivity) hy4)⟩

private lemma signature_one_fin_two : Matrix.signature (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
  rw [← Matrix.diagonal_one, Matrix.signature_diagonal]; simp
/-- For $t > 0$, the Hessian of `planarPhase` at `(0, critYPlus p₀)` has signature $+2$. -/
theorem signature_planarPhaseHessian_critYPlus (p₀ s : ℝ) {t : ℝ} (ht : 0 < t) :
    Matrix.signature (planarPhaseHessian p₀ s t (0, critYPlus p₀)) = 2 := by
  rw [planarPhaseHessian_critYPlus, Matrix.signature_smul_of_pos
    (div_pos ht (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (critYPlus_pos p₀) 2))),
    signature_one_fin_two]
/-- For $t > 0$, the Hessian of `planarPhase` at `(0, critYMinus p₀)` has signature $-2$. -/
theorem signature_planarPhaseHessian_critYMinus (p₀ s : ℝ) {t : ℝ} (ht : 0 < t) :
    Matrix.signature (planarPhaseHessian p₀ s t (0, critYMinus p₀)) = -2 := by
  rw [planarPhaseHessian_critYMinus, neg_div, neg_smul, Matrix.signature_neg,
    Matrix.signature_smul_of_pos (div_pos ht (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (sq_pos_of_ne_zero (critYMinus_neg p₀).ne))), signature_one_fin_two]

/-- When $w t > j_0 \sqrt{1 + p_0^2}$, `(0, critYPlus p₀)` lies strictly outside the disk of radius
`stereoRadius w t`. -/
theorem stereoRadius_lt_abs_critYPlus {w t : ℝ} (p₀ : ℝ)
    (hwt : besselFirstZero * Real.sqrt (1 + p₀ ^ 2) < w * t) :
    stereoRadius w t < |critYPlus p₀| := by
  have hj : 0 < besselFirstZero := by linarith [two_lt_besselFirstZero']
  have hE_ge : 1 ≤ Real.sqrt (1 + p₀ ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p₀])
  have hsub : 0 < (w * t) ^ 2 - besselDelta :=
    sub_pos.mpr (besselDelta_lt_sq_of_half_lt (by nlinarith))
  have hy_pos := critYPlus_pos p₀
  have hwt_sq : besselFirstZero ^ 2 * (1 + p₀ ^ 2) < (w * t) ^ 2 := by
    have h1 : (besselFirstZero * Real.sqrt (1 + p₀ ^ 2)) ^ 2 < (w * t) ^ 2 := by
      nlinarith [mul_pos hj (zero_lt_one.trans_le hE_ge)]
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hlt : critYPlus p₀ ^ 2 + 1 < 4 * (1 + p₀ ^ 2) * critYPlus p₀ ^ 2 := by
    rw [add_comm, ← (one_add_critY_sq_sq p₀).1]; nlinarith [sq_pos_of_pos hy_pos]
  rw [stereoRadius_def, abs_of_pos hy_pos, div_lt_iff₀ (Real.sqrt_pos.mpr hsub),
    ← Real.sqrt_sq hy_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_lt_sqrt besselDelta_pos.le
    (by rw [besselDelta_def] at *; nlinarith [sq_pos_of_pos hj, sq_pos_of_pos hy_pos])

/-- When $w t > j_0 \sqrt{1 + p_0^2}$, `(0, critYMinus p₀)` lies strictly outside the disk of
radius `stereoRadius w t`. -/
theorem stereoRadius_lt_abs_critYMinus {w t : ℝ} (p₀ : ℝ)
    (hwt : besselFirstZero * Real.sqrt (1 + p₀ ^ 2) < w * t) :
    stereoRadius w t < |critYMinus p₀| := by
  rw [critYMinus_eq_neg_critYPlus_neg, abs_neg]
  exact stereoRadius_lt_abs_critYPlus (-p₀) (by rwa [neg_sq])

/-- For $p_0 > 0$ and $j_0 \le w t \le j_0 \sqrt{(1 + p_0^2)/2}$, `(0, critYPlus p₀)` lies outside
the disk of radius `stereoRadius w t` while `(0, critYMinus p₀)` lies strictly inside it. -/
theorem stereoRadius_between_critY_of_pos {w t p₀ : ℝ} (hp : 0 < p₀)
    (hwt1 : besselFirstZero ≤ w * t)
    (hwt2 : w * t ≤ besselFirstZero * Real.sqrt ((1 + p₀ ^ 2) / 2)) :
    stereoRadius w t < |critYPlus p₀| ∧ |critYMinus p₀| < stereoRadius w t := by
  have hj : 0 < besselFirstZero := by linarith [two_lt_besselFirstZero']
  have hwt_pos : 0 < w * t := hj.trans_le hwt1
  have hsub : 0 < (w * t) ^ 2 - besselDelta :=
    sub_pos.mpr (besselDelta_lt_sq_of_half_lt (by linarith))
  have hwt_lo : 4 * besselDelta ≤ (w * t) ^ 2 := by
    rw [besselDelta_def]; nlinarith
  have hE1 : 1 < Real.sqrt (p₀ ^ 2 + 1) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hy_pos := critYPlus_pos p₀
  have hy_gt1 : 1 < critYPlus p₀ := by rw [critYPlus_def]; linarith
  have hy_sq_gt1 : 1 < critYPlus p₀ ^ 2 := by nlinarith
  have hgt : stereoRadius w t < |critYPlus p₀| := by
    have h4 : 4 * besselDelta * critYPlus p₀ ^ 2 ≤ (w * t) ^ 2 * critYPlus p₀ ^ 2 :=
      mul_le_mul_of_nonneg_right hwt_lo (sq_nonneg _)
    rw [stereoRadius_def, abs_of_pos hy_pos, div_lt_iff₀ (Real.sqrt_pos.mpr hsub),
      ← Real.sqrt_sq hy_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_lt_sqrt besselDelta_pos.le (by nlinarith [besselDelta_pos])
  have hwt_hi : (w * t) ^ 2 ≤ 2 * besselDelta * (1 + p₀ ^ 2) := by
    have h1 := pow_le_pow_left₀ hwt_pos.le hwt2 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
    rw [besselDelta_def]; linarith
  have hE_eq : Real.sqrt (1 + p₀ ^ 2) = Real.sqrt (p₀ ^ 2 + 1) := by ring_nf
  have hlt_sq : (w * t) ^ 2 < 2 * besselDelta * Real.sqrt (1 + p₀ ^ 2) * critYPlus p₀ := by
    have hE_lt : Real.sqrt (1 + p₀ ^ 2) < critYPlus p₀ := by rw [hE_eq, critYPlus_def]; linarith
    have h2 : 2 * besselDelta * (1 + p₀ ^ 2) =
        2 * besselDelta * Real.sqrt (1 + p₀ ^ 2) * Real.sqrt (1 + p₀ ^ 2) := by
      linear_combination 2 * besselDelta * (Real.mul_self_sqrt (by positivity : 0 ≤
        1 + p₀ ^ 2)).symm
    have h3 : 2 * besselDelta * Real.sqrt (1 + p₀ ^ 2) * Real.sqrt (1 + p₀ ^ 2) <
        2 * besselDelta * Real.sqrt (1 + p₀ ^ 2) * critYPlus p₀ :=
      mul_lt_mul_of_pos_left hE_lt
        (mul_pos (mul_pos zero_lt_two besselDelta_pos) (Real.sqrt_pos.mpr (by positivity)))
    linarith
  have hlt_m : (w * t) ^ 2 * critYMinus p₀ ^ 2 < besselDelta * (critYMinus p₀ ^ 2 + 1) := by
    have hprod : critYPlus p₀ ^ 2 * critYMinus p₀ ^ 2 = 1 := by
      linear_combination (critYPlus p₀ * critYMinus p₀ - 1) * critYPlus_mul_critYMinus p₀
    have hsum : critYPlus p₀ ^ 2 * (critYMinus p₀ ^ 2 + 1) =
        2 * Real.sqrt (1 + p₀ ^ 2) * critYPlus p₀ := by
      rw [hE_eq]; linear_combination critYPlus_sq_add_one p₀ + hprod
    have hmul : critYPlus p₀ ^ 2 * ((w * t) ^ 2 * critYMinus p₀ ^ 2) <
        critYPlus p₀ ^ 2 * (besselDelta * (critYMinus p₀ ^ 2 + 1)) := by
      calc critYPlus p₀ ^ 2 * ((w * t) ^ 2 * critYMinus p₀ ^ 2)
          = (w * t) ^ 2 * (critYPlus p₀ ^ 2 * critYMinus p₀ ^ 2) := by ring
        _ = (w * t) ^ 2 := by rw [hprod, mul_one]
        _ < 2 * besselDelta * Real.sqrt (1 + p₀ ^ 2) * critYPlus p₀ := hlt_sq
        _ = besselDelta * (2 * Real.sqrt (1 + p₀ ^ 2) * critYPlus p₀) := by ring
        _ = critYPlus p₀ ^ 2 * (besselDelta * (critYMinus p₀ ^ 2 + 1)) := by rw [← hsum]; ring
    exact lt_of_mul_lt_mul_left hmul (sq_nonneg _)
  have hym_neg := critYMinus_neg p₀
  have hlt : |critYMinus p₀| < stereoRadius w t := by
    rw [stereoRadius_def, abs_of_neg hym_neg, lt_div_iff₀ (Real.sqrt_pos.mpr hsub),
      ← Real.sqrt_sq (neg_nonneg.mpr hym_neg.le), ← Real.sqrt_mul (sq_nonneg _), neg_sq]
    exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) hsub.le) (by linarith)
  exact ⟨hgt, hlt⟩

/-- For $p_0 < 0$ and $j_0 \le w t \le j_0 \sqrt{(1 + p_0^2)/2}$, `(0, critYMinus p₀)` lies outside
the disk of radius `stereoRadius w t` while `(0, critYPlus p₀)` lies strictly inside it. -/
theorem stereoRadius_between_critY_of_neg {w t p₀ : ℝ} (hp : p₀ < 0)
    (hwt1 : besselFirstZero ≤ w * t)
    (hwt2 : w * t ≤ besselFirstZero * Real.sqrt ((1 + p₀ ^ 2) / 2)) :
    stereoRadius w t < |critYMinus p₀| ∧ |critYPlus p₀| < stereoRadius w t := by
  have h := stereoRadius_between_critY_of_pos (neg_pos.mpr hp) hwt1 (by rwa [neg_sq])
  rwa [critYMinus_eq_neg_critYPlus_neg, abs_neg,
    show critYPlus p₀ = -critYMinus (-p₀) by rw [critYMinus_eq_neg_critYPlus_neg, neg_neg, neg_neg],
    abs_neg]

/-! ### 4. Stationary Phase Saddle-Sum Identities and Rescaled Taylor Function -/

/-- Single-saddle leading stationary phase contribution
$g_0 e^{i w \phi_0} \frac{e^{i\,\mathrm{sgn}(H)\,\pi / 4}}{\sqrt{|\det H|}} \frac{2\pi}{w}$. -/
@[expose] def spaCriticalContrib (g₀ : ℂ) (φ₀ detH sgnH w : ℝ) : ℂ :=
  g₀ * Complex.exp (I * (w : ℂ) * (φ₀ : ℂ)) *
    (Complex.exp (I * (sgnH : ℂ) * (Real.pi / 4)) / (Real.sqrt |detH| : ℂ)) *
    ((2 * Real.pi / w : ℝ) : ℂ)
lemma spaCriticalContrib_def (g₀ : ℂ) (φ₀ detH sgnH w : ℝ) :
    spaCriticalContrib g₀ φ₀ detH sgnH w = g₀ * Complex.exp (I * (w : ℂ) * (φ₀ : ℂ)) *
      (Complex.exp (I * (sgnH : ℂ) * (Real.pi / 4)) / (Real.sqrt |detH| : ℂ)) *
      ((2 * Real.pi / w : ℝ) : ℂ) := rfl

private lemma sqrt_det_eq {p₀ t y₀ d : ℝ} (ht : 0 < t)
    (hd : d = t ^ 2 / ((p₀ ^ 2 + 1) * y₀ ^ 4) ∧ 0 < d) :
    Real.sqrt |d| = t / (energy0 p₀ * y₀ ^ 2) := by
  have hE_eq : Real.sqrt (p₀ ^ 2 + 1) = energy0 p₀ := by rw [energy0_eq]; ring_nf
  have hE_pos : 0 < energy0 p₀ := hE_eq ▸ Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos hd.2, hd.1, show (p₀ ^ 2 + 1) * y₀ ^ 4 = (energy0 p₀ * y₀ ^ 2) ^ 2 by
    rw [mul_pow, ← hE_eq, Real.sq_sqrt (by positivity), ← pow_mul], ← div_pow,
    Real.sqrt_sq (div_nonneg ht.le (mul_nonneg hE_pos.le (sq_nonneg _)))]

private lemma saddle_eval_aux {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (p₀ s φ₀ y₀ : ℝ) (hy : y₀ ≠ 0)
    (sgn : ℤ) (cs g₀ : ℂ) (hφ : planarPhase p₀ s t (0, y₀) = φ₀)
    (hd : (planarPhaseHessian p₀ s t (0, y₀)).det = t ^ 2 / ((p₀ ^ 2 + 1) * y₀ ^ 4) ∧
      0 < (planarPhaseHessian p₀ s t (0, y₀)).det)
    (hsgn : (planarPhaseHessian p₀ s t (0, y₀)).signature = sgn)
    (hcs : Complex.exp (I * ((sgn : ℝ) : ℂ) * (Real.pi / 4)) = cs) :
    ((-(w * t) / (4 * Real.pi) : ℝ) : ℂ) * spaCriticalContrib g₀
        (planarPhase p₀ s t (0, y₀)) (planarPhaseHessian p₀ s t (0, y₀)).det
        (((planarPhaseHessian p₀ s t (0, y₀)).signature : ℤ) : ℝ) w =
      (-cs / 2) * g₀ * (energy0 p₀ : ℂ) * (y₀ : ℂ) ^ 2 *
        Complex.exp (I * (w : ℂ) * (φ₀ : ℂ)) := by
  have hw_c : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  have ht_c : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hpi_c : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hE_c : (energy0 p₀ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (energy0_eq p₀ ▸ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hy_c : (y₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  rw [spaCriticalContrib_def, hφ, sqrt_det_eq ht hd, hsgn, hcs]
  simp only [ofReal_div, ofReal_mul, ofReal_neg, ofReal_pow, ofReal_ofNat]
  field_simp [hw_c, ht_c, hpi_c, hE_c, hy_c]; ring
private lemma exp_sgn_two : Complex.exp (I * (((2 : ℤ) : ℝ) : ℂ) * (Real.pi / 4)) = I ∧
    Complex.exp (I * (((-2 : ℤ) : ℝ) : ℂ) * (Real.pi / 4)) = -I :=
  ⟨by rw [show I * (((2 : ℤ) : ℝ) : ℂ) * (π / 4) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I]; simp,
   by rw [show I * (((-2 : ℤ) : ℝ) : ℂ) * (π / 4) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
        exp_ofReal_mul_I]; simp⟩
private lemma saddle_sum_eval {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (p₀ s : ℝ) (g : ℝ × ℝ → ℂ) :
    ((-(w * t) / (4 * Real.pi) : ℝ) : ℂ) *
        (spaCriticalContrib (g (0, critYPlus p₀)) (planarPhase p₀ s t (0, critYPlus p₀))
            (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYPlus p₀)) : ℤ) : ℝ) w +
          spaCriticalContrib (g (0, critYMinus p₀)) (planarPhase p₀ s t (0, critYMinus p₀))
            (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYMinus p₀)) : ℤ) : ℝ) w) =
      (-I / 2) * g (0, critYPlus p₀) * (energy0 p₀ : ℂ) * (critYPlus p₀ : ℂ) ^ 2 *
          Complex.exp (I * (w : ℂ) * ((p₀ * s - energy0 p₀ * t : ℝ) : ℂ)) +
        (I / 2) * g (0, critYMinus p₀) * (energy0 p₀ : ℂ) * (critYMinus p₀ : ℂ) ^ 2 *
          Complex.exp (I * (w : ℂ) * ((p₀ * s + energy0 p₀ * t : ℝ) : ℂ)) := by
  rw [mul_add,
    saddle_eval_aux hw ht p₀ s _ _ (critYPlus_pos p₀).ne' 2 I _ (planarPhase_critY p₀ s t).1
      (det_planarPhaseHessian_critYPlus p₀ s ht.ne')
      (signature_planarPhaseHessian_critYPlus p₀ s ht) exp_sgn_two.1,
    saddle_eval_aux hw ht p₀ s _ _ (critYMinus_neg p₀).ne (-2) (-I) _ (planarPhase_critY p₀ s t).2
      (det_planarPhaseHessian_critYMinus p₀ s ht.ne')
      (signature_planarPhaseHessian_critYMinus p₀ s ht) exp_sgn_two.2, neg_neg]
private lemma amp_gauss_critY (p₀ σ t s : ℝ) :
    gaussianAmp σ (s - t * ((0 ^ 2 + critYPlus p₀ ^ 2 - 1) / (0 ^ 2 + critYPlus p₀ ^ 2 + 1))) =
      gaussianAmp σ (s - vel0 p₀ * t) ∧
    gaussianAmp σ (s - t * ((0 ^ 2 + critYMinus p₀ ^ 2 - 1) / (0 ^ 2 + critYMinus p₀ ^ 2 + 1))) =
      gaussianAmp σ (s + vel0 p₀ * t) := by
  simp only [zero_pow two_ne_zero, zero_add, (critY_ratio p₀).1, (critY_ratio p₀).2]
  exact ⟨by ring_nf, by ring_nf⟩

/-- For $w > 0$ and $t > 0$, summing `(-(w * t) / (4 * π)) * spaCriticalContrib` over the two
critical points for `planarAmpMinus` reproduces `spaU1Minus w p₀ σ t s` identically. -/
theorem spaCriticalContrib_sum_planarAmpMinus {w : ℝ} (hw : 0 < w) (p₀ σ : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    ((-(w * t) / (4 * Real.pi) : ℝ) : ℂ) *
        (spaCriticalContrib (planarAmpMinus σ t s (0, critYPlus p₀))
            (planarPhase p₀ s t (0, critYPlus p₀)) (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYPlus p₀)) : ℤ) : ℝ) w +
          spaCriticalContrib (planarAmpMinus σ t s (0, critYMinus p₀))
            (planarPhase p₀ s t (0, critYMinus p₀))
            (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYMinus p₀)) : ℤ) : ℝ) w) =
      spaU1Minus w p₀ σ t s := by
  rw [saddle_sum_eval hw ht p₀ s (planarAmpMinus σ t s), planarAmpMinus_def, planarAmpMinus_def,
    (amp_gauss_critY p₀ σ t s).1, (amp_gauss_critY p₀ σ t s).2, planarTildeGMinus_def,
    planarTildeGMinus_def, spaU1Minus_eq, phiMinusPacket_eq, phiPlusPacket_eq]
  have hE2 : 1 + p₀ ^ 2 = energy0 p₀ ^ 2 := by rw [energy0_eq, Real.sq_sqrt (by positivity)]
  have hE_c : (energy0 p₀ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (energy0_eq p₀ ▸ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hyp_c : (critYPlus p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (critYPlus_pos p₀).ne'
  have hym_c : (critYMinus p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (critYMinus_neg p₀).ne
  simp only [zero_pow two_ne_zero, zero_add, (one_add_critY_sq_sq p₀).1, (one_add_critY_sq_sq p₀).2,
    hE2, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
  field_simp [hE_c, hyp_c, hym_c]; ring_nf; simp only [I_sq]; ring

/-- For $w > 0$ and $t > 0$, summing `(-(w * t) / (4 * π)) * spaCriticalContrib` over the two
critical points for `planarAmpPlus` reproduces `spaU1Plus w p₀ σ t s` identically. -/
theorem spaCriticalContrib_sum_planarAmpPlus {w : ℝ} (hw : 0 < w) (p₀ σ : ℝ) {t : ℝ}
    (ht : 0 < t) (s : ℝ) :
    ((-(w * t) / (4 * Real.pi) : ℝ) : ℂ) *
        (spaCriticalContrib (planarAmpPlus σ t s (0, critYPlus p₀))
            (planarPhase p₀ s t (0, critYPlus p₀)) (planarPhaseHessian p₀ s t (0, critYPlus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYPlus p₀)) : ℤ) : ℝ) w +
          spaCriticalContrib (planarAmpPlus σ t s (0, critYMinus p₀))
            (planarPhase p₀ s t (0, critYMinus p₀))
            (planarPhaseHessian p₀ s t (0, critYMinus p₀)).det
            ((Matrix.signature (planarPhaseHessian p₀ s t (0, critYMinus p₀)) : ℤ) : ℝ) w) =
      spaU1Plus w p₀ σ t s := by
  rw [saddle_sum_eval hw ht p₀ s (planarAmpPlus σ t s), planarAmpPlus_def, planarAmpPlus_def,
    (amp_gauss_critY p₀ σ t s).1, (amp_gauss_critY p₀ σ t s).2, planarTildeGPlus_def,
    planarTildeGPlus_def, spaU1Plus_eq, phiMinusPacket_eq, phiPlusPacket_eq]
  have hE_eq : Real.sqrt (p₀ ^ 2 + 1) = energy0 p₀ := by rw [energy0_eq]; ring_nf
  have hE2 : 1 + p₀ ^ 2 = energy0 p₀ ^ 2 := by rw [energy0_eq, Real.sq_sqrt (by positivity)]
  have hE_c : (energy0 p₀ : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (hE_eq ▸ (Real.sqrt_pos.mpr (by positivity)).ne')
  have hyp_r : critYPlus p₀ ≠ 0 := (critYPlus_pos p₀).ne'
  have hym_r : critYMinus p₀ ≠ 0 := (critYMinus_neg p₀).ne
  have hyp_c : (critYPlus p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hyp_r
  have hym_c : (critYMinus p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hym_r
  have hm := critYPlus_mul_critYMinus p₀
  have he_sub : energy0 p₀ - p₀ = 1 / critYPlus p₀ := by
    rw [show energy0 p₀ - p₀ = -critYMinus p₀ by rw [critYMinus_def, hE_eq]; ring]
    field_simp [hyp_r]; linarith
  have he_add : energy0 p₀ + p₀ = -1 / critYMinus p₀ := by
    rw [show energy0 p₀ + p₀ = critYPlus p₀ by rw [critYPlus_def, hE_eq]; ring]
    field_simp [hym_r]; linarith
  simp only [ofReal_zero, zero_add, zero_pow two_ne_zero, he_sub, he_add,
    (one_add_critY_sq_sq p₀).1, (one_add_critY_sq_sq p₀).2, hE2, ofReal_div, ofReal_mul,
    ofReal_neg, ofReal_pow, ofReal_one, ofReal_ofNat]
  field_simp [hE_c, hyp_c, hym_c]; ring_nf; simp only [I_sq]; ring

/-- Stereographic profile $\tilde{h}(x, y) = 1 - 2 / (x^2 + y^2 + 1)$. -/
@[expose] def planarTildeH (q : ℝ × ℝ) : ℝ := 1 - 2 / (q.1 ^ 2 + q.2 ^ 2 + 1)
lemma planarTildeH_def (q : ℝ × ℝ) : planarTildeH q = 1 - 2 / (q.1 ^ 2 + q.2 ^ 2 + 1) := rfl
/-- Rescaled Taylor denominator kernel
$H(\xi, \eta; a, b) = (\xi^2 + \eta^2 + 2 a \eta + b)^{-1}$ centered at a critical point. -/
@[expose] def rescaledTaylorH (a b ξ η : ℝ) : ℝ := 1 / (ξ ^ 2 + η ^ 2 + 2 * a * η + b)
lemma rescaledTaylorH_def (a b ξ η : ℝ) :
    rescaledTaylorH a b ξ η = 1 / (ξ ^ 2 + η ^ 2 + 2 * a * η + b) := rfl

/-- Exact rescaling identity
$1 - 2 / (x^2 + (y_0 + \tilde{y})^2 + 1) = 1 - (2 / u^2) H(\xi, \eta; a, b)$ for $u \neq 0$,
with $\xi = x / u$, $\eta = \tilde{y} / u$, $a = y_0 / u$, and $b = (y_0^2 + 1) / u^2$. -/
theorem planarTildeH_shift_eq_rescaledTaylorH (y₀ x yTilde : ℝ) {u : ℝ} (hu : u ≠ 0) :
    1 - 2 / (x ^ 2 + (y₀ + yTilde) ^ 2 + 1) = 1 - (2 / u ^ 2) *
      rescaledTaylorH (y₀ / u) ((y₀ ^ 2 + 1) / u ^ 2) (x / u) (yTilde / u) := by
  rw [rescaledTaylorH_def, show (x / u) ^ 2 + (yTilde / u) ^ 2 + 2 * (y₀ / u) * (yTilde / u) +
    (y₀ ^ 2 + 1) / u ^ 2 = (x ^ 2 + (y₀ + yTilde) ^ 2 + 1) / u ^ 2 by field_simp [hu]; ring]
  field_simp [pow_ne_zero 2 hu, (by positivity : x ^ 2 + (y₀ + yTilde) ^ 2 + 1 ≠ 0)]

/-- Exact two-sided $O(1)$ bounds on $a = y_+(p_0) / (2 p_0)$ and
$b = (y_+(p_0)^2 + 1) / (2 p_0)^2$ for $p_0 > 0$:
$1 < a \le 1 + 1 / (4 p_0^2)$ and $1 < b \le 1 + 1 / p_0^2$. -/
theorem rescaledParams_large_critYPlus {p₀ : ℝ} (hp : 0 < p₀) :
    1 < critYPlus p₀ / (2 * p₀) ∧ critYPlus p₀ / (2 * p₀) ≤ 1 + 1 / (4 * p₀ ^ 2) ∧
      1 < (critYPlus p₀ ^ 2 + 1) / (2 * p₀) ^ 2 ∧
      (critYPlus p₀ ^ 2 + 1) / (2 * p₀) ^ 2 ≤ 1 + 1 / p₀ ^ 2 := by
  have hgt : p₀ < Real.sqrt (p₀ ^ 2 + 1) := by
    have h := abs_lt_sqrt_sq_add_one p₀; rwa [abs_of_pos hp] at h
  have hle : Real.sqrt (p₀ ^ 2 + 1) ≤ p₀ + 1 / (2 * p₀) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by positivity), show (p₀ + 1 / (2 * p₀)) ^ 2 =
      p₀ ^ 2 + 1 + 1 / (4 * p₀ ^ 2) by field_simp [hp.ne']; ring]
    linarith [show 0 ≤ 1 / (4 * p₀ ^ 2) by positivity]
  refine ⟨(one_lt_div (by positivity)).mpr (by rw [critYPlus_def]; linarith), ?_,
    (one_lt_div (by positivity)).mpr (by rw [critYPlus_sq_add_one, critYPlus_def]; nlinarith), ?_⟩
  · rw [div_le_iff₀ (by positivity), critYPlus_def]
    linarith [show (1 + 1 / (4 * p₀ ^ 2)) * (2 * p₀) = 2 * p₀ + 1 / (2 * p₀) by
      field_simp [hp.ne']; ring]
  · rw [div_le_iff₀ (by positivity), critYPlus_sq_add_one, critYPlus_def]
    nlinarith [show (1 + 1 / p₀ ^ 2) * (2 * p₀) ^ 2 = 4 * p₀ ^ 2 + 4 by field_simp [hp.ne']; ring,
      sq_nonneg (p₀ - Real.sqrt (p₀ ^ 2 + 1)), Real.sq_sqrt (by positivity : 0 ≤ p₀ ^ 2 + 1)]

/-- Symmetric two-sided $O(1)$ bounds on $a = y_-(p_0) / (2 p_0)$ and
$b = (y_-(p_0)^2 + 1) / (2 p_0)^2$ for $p_0 < 0$. -/
theorem rescaledParams_large_critYMinus {p₀ : ℝ} (hp : p₀ < 0) :
    1 < critYMinus p₀ / (2 * p₀) ∧ critYMinus p₀ / (2 * p₀) ≤ 1 + 1 / (4 * p₀ ^ 2) ∧
      1 < (critYMinus p₀ ^ 2 + 1) / (2 * p₀) ^ 2 ∧
      (critYMinus p₀ ^ 2 + 1) / (2 * p₀) ^ 2 ≤ 1 + 1 / p₀ ^ 2 := by
  have h := rescaledParams_large_critYPlus (neg_pos.mpr hp); rw [neg_sq] at h
  rwa [show critYMinus p₀ / (2 * p₀) = critYPlus (-p₀) / (2 * -p₀) by
    rw [critYMinus_eq_neg_critYPlus_neg]; ring, show (critYMinus p₀ ^ 2 + 1) / (2 * p₀) ^ 2 =
    (critYPlus (-p₀) ^ 2 + 1) / (2 * -p₀) ^ 2 by rw [critYMinus_eq_neg_critYPlus_neg]; ring]

/-- Exact two-sided bounds at $y_-(p_0)$ under $u = 1 / (2 p_0)$ for $p_0 > 0$:
$-1 < a \le -1 / (1 + 1 / (4 p_0^2))$ and $4 p_0^2 < b < 4 p_0^2 + 1$. -/
theorem rescaledParams_small_critYMinus {p₀ : ℝ} (hp : 0 < p₀) :
    -1 < critYMinus p₀ / (1 / (2 * p₀)) ∧
      critYMinus p₀ / (1 / (2 * p₀)) ≤ -1 / (1 + 1 / (4 * p₀ ^ 2)) ∧
      4 * p₀ ^ 2 < (critYMinus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 ∧
      (critYMinus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 < 4 * p₀ ^ 2 + 1 := by
  have hlarge := rescaledParams_large_critYPlus hp; have hy_pos := critYPlus_pos p₀
  have ha_inv : critYMinus p₀ / (1 / (2 * p₀)) = -1 / (critYPlus p₀ / (2 * p₀)) := by
    have hm := critYPlus_mul_critYMinus p₀; field_simp [hp.ne', hy_pos.ne']; linarith
  have ha_gt : -1 < critYMinus p₀ / (1 / (2 * p₀)) := by
    rw [ha_inv, lt_div_iff₀ (zero_lt_one.trans hlarge.1)]; linarith [hlarge.1]
  have ha_le : critYMinus p₀ / (1 / (2 * p₀)) ≤ -1 / (1 + 1 / (4 * p₀ ^ 2)) := by
    rw [ha_inv, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (zero_lt_one.trans hlarge.1) hlarge.2.1
  have hb_eq : (critYMinus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 =
      4 * p₀ ^ 2 + (critYMinus p₀ / (1 / (2 * p₀))) ^ 2 := by field_simp [hp.ne']; ring
  have hym_sq_pos : 0 < (critYMinus p₀ / (1 / (2 * p₀))) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (critYMinus_neg p₀).ne (by positivity))
  have hym_sq_lt : (critYMinus p₀ / (1 / (2 * p₀))) ^ 2 < 1 := by
    nlinarith [div_neg_of_neg_of_pos (critYMinus_neg p₀) (by positivity : 0 < 1 / (2 * p₀))]
  exact ⟨ha_gt, ha_le, by linarith, by linarith⟩

/-- Symmetric two-sided bounds at $y_+(p_0)$ under $u = 1 / (2 p_0)$ for $p_0 < 0$. -/
theorem rescaledParams_small_critYPlus {p₀ : ℝ} (hp : p₀ < 0) :
    -1 < critYPlus p₀ / (1 / (2 * p₀)) ∧
      critYPlus p₀ / (1 / (2 * p₀)) ≤ -1 / (1 + 1 / (4 * p₀ ^ 2)) ∧
      4 * p₀ ^ 2 < (critYPlus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 ∧
      (critYPlus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 < 4 * p₀ ^ 2 + 1 := by
  have hsym : critYPlus p₀ = -critYMinus (-p₀) := by
    rw [critYPlus_def, critYMinus_def, neg_sq]; ring
  have h := rescaledParams_small_critYMinus (neg_pos.mpr hp); rw [neg_sq] at h
  rwa [show critYPlus p₀ / (1 / (2 * p₀)) = critYMinus (-p₀) / (1 / (2 * -p₀)) by rw [hsym]; ring,
    show (critYPlus p₀ ^ 2 + 1) / (1 / (2 * p₀)) ^ 2 =
      (critYMinus (-p₀) ^ 2 + 1) / (1 / (2 * -p₀)) ^ 2 by rw [hsym]; ring]

end Papers.arxiv_2512_21423
