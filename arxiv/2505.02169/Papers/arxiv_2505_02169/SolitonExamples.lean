module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02169.SolitonSymmetries

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 6 Soliton Examples 1, 3, and 4

This module formalizes Examples 1, 3, and 4 of Section 6 of Vladislav V. Kravchenko, *Spectral
parameter power series for Zakharov-Shabat direct and inverse scattering problems*
(`arXiv:2505.02169v1`), under standard Lean axioms:

1. **Example 1 (`qEx1 μ x = μ sech(μ x)`)**: `L_{1,1}` moments, exact Jost solutions,
   `a(ρ) = (2 i ρ + μ) / (2 i ρ - μ)`, `b(r) = 0`, single eigenvalue `ρ₁ = i μ / 2`, norming
   constant `-1`, and specializations at `μ = 1, π` and `x = log 2`.
2. **Example 3 (`qEx3`)**: piecewise-`C¹` regularity, integrability, and `L_{1,1}` moments.
3. **Example 4 (`qEx4`)**: spatial-translation and negation reduction to `-qEx1 (2 √2)` shifted by
   `log(√2 - 1) / (2 √2)`, exact scattering coefficients, and single eigenvalue `ρ₁ = i √2`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex
open scoped Topology

/-! ### 1. Section 6 Example 1: reflectionless soliton `q(x) = μ sech(μ x)` -/

/-- Section 6 Example 1 potential `q(x) = μ sech(μ x)`. -/
@[nolint defsWithUnderscore]
noncomputable def qEx1 (μ x : ℝ) : ℝ := μ / Real.cosh (μ * x)
theorem qEx1_def : qEx1 = fun μ x ↦ μ / Real.cosh (μ * x) := by rfl
@[simp] theorem qEx1_apply (μ x : ℝ) : qEx1 μ x = μ / Real.cosh (μ * x) := by rfl

theorem hasDerivAt_qEx1 (μ x : ℝ) :
    HasDerivAt (qEx1 μ) (-μ ^ 2 * Real.tanh (μ * x) / Real.cosh (μ * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * t) μ x := by simpa using (hasDerivAt_id x).const_mul μ
  have h := ((Real.hasDerivAt_inv_cosh (μ * x)).comp x hlin).const_mul μ
  have hfn : (fun t : ℝ ↦ μ * ((fun y ↦ (Real.cosh y)⁻¹) ∘ HMul.hMul μ) t) = qEx1 μ :=
    funext fun t ↦ by simp [qEx1_apply, div_eq_mul_inv]
  rw [← hfn]; exact h.congr_deriv (by ring)

theorem isPiecewiseC1Real_qEx1 (μ : ℝ) : IsPiecewiseC1Real (qEx1 μ) :=
  IsPiecewiseC1Real.of_contDiff (contDiff_const.div
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)) fun _ ↦ (Real.cosh_pos _).ne')

private theorem qEx1_abs_le {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |qEx1 μ x| ≤ 2 * μ * Real.exp (-μ * |x|) := by
  rw [qEx1_apply, div_eq_mul_inv, abs_mul, abs_of_pos hμ,
    abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  calc μ * (Real.cosh (μ * x))⁻¹
      ≤ μ * (2 * Real.exp (-|μ * x|)) :=
        mul_le_mul_of_nonneg_left (inv_cosh_le_two_exp_neg_abs _) hμ.le
    _ = 2 * μ * Real.exp (-μ * |x|) := by rw [abs_mul, abs_of_pos hμ]; ring_nf

theorem integrable_qEx1 {μ : ℝ} (hμ : 0 < μ) : Integrable (qEx1 μ) volume :=
  (integrable_of_le_exp_neg_abs (isPiecewiseC1Real_qEx1 μ).continuous hμ (qEx1_abs_le hμ)).1

theorem integrable_moment_sq_qEx1 {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) * (qEx1 μ x) ^ 2) volume :=
  integrable_sq_moment_of_le_exp_neg_abs (isPiecewiseC1Real_qEx1 μ).continuous hμ
    (qEx1_abs_le hμ)

theorem integrable_moment_deriv_qEx1 {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv (qEx1 μ) x|) volume := by
  have hd : deriv (qEx1 μ) = fun x ↦ -μ ^ 2 * Real.tanh (μ * x) / Real.cosh (μ * x) :=
    funext fun x ↦ (hasDerivAt_qEx1 μ x).deriv
  have hcont : Continuous (deriv (qEx1 μ)) := by
    rw [hd]; fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  refine (integrable_of_le_exp_neg_abs hcont (C := 2 * μ ^ 2) hμ fun x ↦ ?_).2
  rw [hd, abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg μ),
    abs_of_pos (Real.cosh_pos _), div_eq_mul_inv]
  calc μ ^ 2 * |Real.tanh (μ * x)| * (Real.cosh (μ * x))⁻¹
      ≤ (μ ^ 2 * 1) * (2 * Real.exp (-|μ * x|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_tanh_lt_one _).le (sq_nonneg μ))
          (inv_cosh_le_two_exp_neg_abs _) (inv_nonneg.mpr (Real.cosh_pos _).le) (by positivity)
    _ = 2 * μ ^ 2 * Real.exp (-μ * |x|) := by rw [abs_mul, abs_of_pos hμ]; ring_nf

private theorem two_I_mul_sub_ne_zero {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    2 * I * ρ - (μ : ℂ) ≠ 0 := by
  intro h
  have hre : (2 * I * ρ - (μ : ℂ)).re = 0 := by rw [h, zero_re]
  simp only [mul_assoc, sub_re, mul_re, re_ofNat, im_ofNat, I_re, I_im, zero_mul, sub_zero,
    one_mul, ofReal_re] at hre
  linarith

theorem zsJostPhi_qEx1 {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPhi (qEx1 μ) ρ x = Complex.exp (-I * ρ * (x : ℂ)) •
      ((2 * I * ρ + (μ : ℂ) * (Real.tanh (μ * x) : ℂ)) / (2 * I * ρ - (μ : ℂ)),
       (μ : ℂ) / (Real.cosh (μ * x) : ℂ) / (2 * I * ρ - (μ : ℂ))) := by
  let D : ℂ := 2 * I * ρ - (μ : ℂ)
  have hD : D ≠ 0 := two_I_mul_sub_ne_zero hμ hρ
  let n : ℝ → ℂ × ℂ := fun t ↦ Complex.exp (-I * ρ * (t : ℂ)) •
    ((2 * I * ρ + (μ : ℂ) * (Real.tanh (μ * t) : ℂ)) / D,
     (μ : ℂ) / (Real.cosh (μ * t) : ℂ) / D)
  suffices h : n = zsJostPhi (qEx1 μ) ρ from (congr_fun h x).symm
  refine eq_zsJostPhi_of_isZSSolution (isPiecewiseC1Real_qEx1 μ).continuous
    (integrable_qEx1 hμ) hρ (isZSSolution_iff.mpr fun t ↦ ?_) ?_
  · have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by simpa using (hasDerivAt_id t).const_mul μ
    have htanh_c : HasDerivAt (fun s : ℝ ↦ (Real.tanh (μ * s) : ℂ))
        (((1 / Real.cosh (μ * t) ^ 2 * μ : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasDerivAt.scomp t
        ((Real.hasDerivAt_tanh (μ * t)).comp t hlin)).congr_deriv (by simp [Complex.real_smul])
    have hf1 : HasDerivAt (fun s : ℝ ↦ (2 * I * ρ + (μ : ℂ) * (Real.tanh (μ * s) : ℂ)) / D)
        (((μ : ℂ) * ((1 / Real.cosh (μ * t) ^ 2 * μ : ℝ) : ℂ)) / D) t :=
      ((htanh_c.const_mul (μ : ℂ)).const_add (2 * I * ρ)).div_const D
    have hcosh_c : HasDerivAt (fun s : ℝ ↦ (((Real.cosh (μ * s))⁻¹ : ℝ) : ℂ))
        (((-Real.tanh (μ * t) * (Real.cosh (μ * t))⁻¹ * μ : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasDerivAt.scomp t
        ((Real.hasDerivAt_inv_cosh (μ * t)).comp t hlin)).congr_deriv
        (by simp [Complex.real_smul])
    have hf2 : HasDerivAt (fun s : ℝ ↦ (μ : ℂ) / (Real.cosh (μ * s) : ℂ) / D)
        (((μ : ℂ) * ((-Real.tanh (μ * t) * (Real.cosh (μ * t))⁻¹ * μ : ℝ) : ℂ)) / D) t := by
      simpa only [div_eq_mul_inv, Complex.ofReal_inv] using
        (hcosh_c.const_mul (μ : ℂ)).div_const D
    have hlin_c : HasDerivAt (fun s : ℝ ↦ -I * ρ * (s : ℂ)) (-I * ρ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-I * ρ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * ρ * (s : ℂ)))
        (-I * ρ * Complex.exp (-I * ρ * (t : ℂ))) t := by
      simpa [mul_comm] using hlin_c.cexp
    have hcosh_ne : (Real.cosh (μ * t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    refine ⟨?_, ?_⟩
    · convert hexp.mul hf1 using 1
      simp only [n, qEx1_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_div,
        ofReal_mul, ofReal_one, ofReal_pow]
      field_simp [hD, hcosh_ne]
    · convert hexp.mul hf2 using 1
      simp only [n, qEx1_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_div,
        ofReal_mul, ofReal_neg, ofReal_inv]
      field_simp [hD, hcosh_ne]; ring
  · have hcancel : (fun t : ℝ ↦ Complex.exp (I * ρ * (t : ℂ)) • n t) = fun t : ℝ ↦
        ((2 * I * ρ + (μ : ℂ) * (Real.tanh (μ * t) : ℂ)) / D,
         (μ : ℂ) / (Real.cosh (μ * t) : ℂ) / D) := by
      ext t <;> simp only [n, smul_smul, ← Complex.exp_add,
        show I * ρ * (t : ℂ) + -I * ρ * (t : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
    rw [hcancel]
    have htanh : Tendsto (fun t : ℝ ↦ Real.tanh (μ * t)) atBot (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hμ)
    have hcosh : Tendsto (fun t : ℝ ↦ (Real.cosh (μ * t))⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot hμ))
    have htanh' : Tendsto (fun t : ℝ ↦ (Real.tanh (μ * t) : ℂ)) atBot (𝓝 (-1)) := by
      rw [← ofReal_one, ← ofReal_neg]
      exact continuous_ofReal.continuousAt.tendsto.comp htanh
    have hcosh' : Tendsto (fun t : ℝ ↦ (((Real.cosh (μ * t))⁻¹ : ℝ) : ℂ)) atBot (𝓝 0) := by
      rw [← ofReal_zero]
      exact continuous_ofReal.continuousAt.tendsto.comp hcosh
    refine Tendsto.prodMk_nhds ?_ ?_
    · have h1 := (((tendsto_const_nhds (x := 2 * I * ρ)).add
        ((tendsto_const_nhds (x := (μ : ℂ))).mul htanh')).div_const D)
      simpa only [mul_neg_one, ← sub_eq_add_neg, D, div_self hD] using h1
    · have h2 := ((tendsto_const_nhds (x := (μ : ℂ))).mul hcosh').div_const D
      simpa only [div_eq_mul_inv, ofReal_inv, mul_zero, zero_mul] using h2

theorem zsJostPsi_qEx1 {μ : ℝ} (_hμ : 0 < μ) {ρ : ℂ} (_hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsJostPsi (qEx1 μ) ρ x = ((zsJostPhi (qEx1 μ) ρ (-x)).2, (zsJostPhi (qEx1 μ) ρ (-x)).1) := by
  have heven : (fun s : ℝ ↦ qEx1 μ (-s)) = qEx1 μ := funext fun s ↦ by
    simp [qEx1_apply, mul_neg, Real.cosh_neg]
  rw [zsJostPsi_apply, heven]

theorem scatteringA_qEx1 {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA (qEx1 μ) ρ = (2 * I * ρ + (μ : ℂ)) / (2 * I * ρ - (μ : ℂ)) := by
  have hD := two_I_mul_sub_ne_zero hμ hρ
  rw [scatteringA_apply, zsJostPsi_qEx1 hμ hρ]; simp only [neg_zero]
  rw [zsJostPhi_qEx1 hμ hρ]
  simp only [zsWronskian_apply, ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    Real.tanh_zero, Real.cosh_zero, ofReal_one, div_one]
  field_simp [hD]; ring

theorem scatteringB_qEx1 {μ : ℝ} (hμ : 0 < μ) (r : ℝ) : scatteringB (qEx1 μ) r = 0 := by
  have h1 := zsJostPhi_qEx1 hμ (by simp : 0 ≤ (r : ℂ).im) 0
  have h2 := zsJostPsi_qEx1 hμ (by simp : 0 ≤ (-(r : ℂ)).im) 0
  have h3 := zsJostPhi_qEx1 hμ (by simp : 0 ≤ (-(r : ℂ)).im) 0
  rw [scatteringB_apply, zsWronskian_apply, zsTilde_apply, h2]; simp only [neg_zero]
  rw [h3, h1]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Real.tanh_zero, Real.cosh_zero,
    ofReal_one, div_one, add_zero]
  have hD1 := two_I_mul_sub_ne_zero hμ (by simp : 0 ≤ (r : ℂ).im)
  have hD2 := two_I_mul_sub_ne_zero hμ (by simp : 0 ≤ (-(r : ℂ)).im)
  field_simp [hD1, hD2]; ring

theorem isZSEigenvalue_qEx1_iff {μ : ℝ} (hμ : 0 < μ) {ρ : ℂ} :
    IsZSEigenvalue (qEx1 μ) ρ ↔ ρ = I * (μ : ℂ) / 2 := by
  rw [isZSEigenvalue_iff]
  constructor
  · rintro ⟨hρ, ha⟩
    rw [scatteringA_qEx1 hμ hρ.le, div_eq_zero_iff] at ha
    rcases ha with hnum | hden
    · have h2 : 2 * I * ρ = -(μ : ℂ) := by linear_combination hnum
      calc ρ = (-I / 2) * (2 * I * ρ) := by ring_nf; simp [I_sq]
        _ = (-I / 2) * (-(μ : ℂ)) := by rw [h2]
        _ = I * (μ : ℂ) / 2 := by ring
    · exact absurd hden (two_I_mul_sub_ne_zero hμ hρ.le)
  · rintro rfl
    refine ⟨by simp; linarith, ?_⟩
    rw [scatteringA_qEx1 hμ (by simp; linarith), div_eq_zero_iff]
    left; ring_nf; simp [I_sq]

theorem normingConstant_qEx1 {μ : ℝ} (hμ : 0 < μ) :
    normingConstant (qEx1 μ) (I * (μ : ℂ) / 2) = -1 := by
  have hρ : 0 ≤ (I * (μ : ℂ) / 2).im := by simp; linarith
  have hφ := zsJostPhi_qEx1 hμ hρ 0
  have hψ := zsJostPsi_qEx1 hμ hρ 0
  simp only [neg_zero, ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Real.tanh_zero,
    Real.cosh_zero, ofReal_one, div_one, add_zero] at hφ hψ
  have hD : 2 * I * (I * (μ : ℂ) / 2) - (μ : ℂ) = -2 * (μ : ℂ) := by
    ring_nf; simp [I_sq]; ring
  have hnum : 2 * I * (I * (μ : ℂ) / 2) = -(μ : ℂ) := by ring_nf; simp [I_sq]
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ.ne'
  rw [normingConstant_apply, hψ, hφ, hD, hnum]
  rw [ite_eq_left_iff.mpr (by simp [div_eq_zero_iff, hμc])]
  field_simp [hμc]

theorem zsJostPhi_qEx1_one_half_I (x : ℝ) :
    zsJostPhi (qEx1 1) (I / 2) x = Complex.exp ((x / 2 : ℝ) : ℂ) •
      ((((1 - Real.tanh x) / 2 : ℝ) : ℂ), ((-(1 / (2 * Real.cosh x)) : ℝ) : ℂ)) := by
  rw [zsJostPhi_qEx1 zero_lt_one (by simp) x]
  have hexp : -I * (I / 2) * (x : ℂ) = ((x / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [I_sq]; ring
  have hD : 2 * I * (I / 2) - ((1 : ℝ) : ℂ) = -2 := by ring_nf; simp [I_sq]; norm_num
  have h2I : 2 * I * (I / 2) = -1 := by ring_nf; simp [I_sq]
  rw [hexp, hD, h2I]; ext <;> simp <;> ring

theorem zsJostPhi_qEx1_one_zero (x : ℝ) :
    zsJostPhi (qEx1 1) 0 x = ((-Real.tanh x : ℂ), -((Real.cosh x : ℂ)⁻¹)) := by
  rw [zsJostPhi_qEx1 zero_lt_one le_rfl x]; ext <;> simp [div_neg]

private theorem cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num

private theorem tanh_log_two : Real.tanh (Real.log 2) = 3 / 5 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.exp_neg, Real.exp_log zero_lt_two,
    cosh_log_two]; norm_num

theorem zsJostPhi_qEx1_one_half_I_log_two :
    zsJostPhi (qEx1 1) (I / 2) (Real.log 2) =
      (Real.sqrt 2 : ℂ) • ((1 / 5 : ℂ), -(2 / 5 : ℂ)) := by
  rw [zsJostPhi_qEx1_one_half_I, cosh_log_two, tanh_log_two]
  have hexp : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  rw [← Complex.ofReal_exp, hexp]; ext <;> simp <;> norm_num

theorem zsJostPhi_qEx1_one_zero_log_two :
    zsJostPhi (qEx1 1) 0 (Real.log 2) = (-(3 / 5 : ℂ), -(4 / 5 : ℂ)) := by
  rw [zsJostPhi_qEx1_one_zero, tanh_log_two, cosh_log_two]; ext <;> simp

theorem scatteringB_qEx1_pi (r : ℝ) : scatteringB (qEx1 Real.pi) r = 0 :=
  scatteringB_qEx1 Real.pi_pos r

theorem isZSEigenvalue_qEx1_pi_iff {ρ : ℂ} :
    IsZSEigenvalue (qEx1 Real.pi) ρ ↔ ρ = I * (Real.pi : ℂ) / 2 :=
  isZSEigenvalue_qEx1_iff Real.pi_pos

/-! ### 2. Section 6 Example 3: non-soliton decaying potential `qEx3` -/

/-- Section 6 Example 3 potential `q(x) = (π / 7) / (cosh x)^{π/3} - exp(-(x - 2)^2)`. -/
@[nolint defsWithUnderscore]
noncomputable def qEx3 (x : ℝ) : ℝ :=
  (Real.pi / 7) / (Real.cosh x) ^ (Real.pi / 3) - Real.exp (-(x - 2) ^ 2)
theorem qEx3_def : qEx3 = fun x ↦
    (Real.pi / 7) / (Real.cosh x) ^ (Real.pi / 3) - Real.exp (-(x - 2) ^ 2) := by rfl
@[simp] theorem qEx3_apply (x : ℝ) :
    qEx3 x = (Real.pi / 7) / (Real.cosh x) ^ (Real.pi / 3) - Real.exp (-(x - 2) ^ 2) := by rfl

private theorem qEx3_piecewise_and_deriv :
    ContDiff ℝ 1 qEx3 ∧ ∀ x : ℝ, deriv qEx3 x =
      -(Real.pi / 7) * (Real.pi / 3) * (Real.cosh x) ^ (-(Real.pi / 3) - 1) * Real.sinh x +
        2 * (x - 2) * Real.exp (-(x - 2) ^ 2) := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ ↦ (Real.pi / 7) * (Real.cosh x) ^ (-(Real.pi / 3))) :=
    contDiff_const.mul ((Real.contDiff_cosh (n := 1)).rpow_const_of_ne
      fun x ↦ (Real.cosh_pos x).ne')
  have h2 : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-(x - 2) ^ 2)) :=
    Real.contDiff_exp.comp (((contDiff_id.sub contDiff_const).pow 2).neg)
  have hcd : ContDiff ℝ 1 qEx3 := by
    convert h1.sub h2 using 1; ext x
    simp [qEx3_apply, div_eq_mul_inv, Real.rpow_neg (Real.cosh_pos x).le]
  refine ⟨hcd, fun x ↦ ?_⟩
  have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 7) * (Real.cosh t) ^ (-(Real.pi / 3)))
      ((Real.pi / 7) * (-(Real.pi / 3) * (Real.cosh x) ^ (-(Real.pi / 3) - 1) * Real.sinh x))
      x := by
    have h := ((Real.hasDerivAt_rpow_const (Or.inl (Real.cosh_pos x).ne')
      (p := -(Real.pi / 3))).comp x (Real.hasDerivAt_cosh x)).const_mul (Real.pi / 7)
    refine h.congr_deriv ?_; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - 2) ^ 2))
      (Real.exp (-(x - 2) ^ 2) * -(2 * (x - 2))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t - 2) ^ 2) (-(2 * (x - 2))) x := by
      have h := ((hasDerivAt_id x).sub_const 2).pow 2 |>.neg
      convert h using 1
      · ext t; simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
      · simp only [Nat.cast_ofNat, id_eq]; ring
    exact h1.exp
  have hd : HasDerivAt (fun t ↦ (Real.pi / 7) * (Real.cosh t) ^ (-(Real.pi / 3)) -
      Real.exp (-(t - 2) ^ 2)) _ x := hd1.sub hd2
  have hfn : (fun t ↦ (Real.pi / 7) * (Real.cosh t) ^ (-(Real.pi / 3)) -
      Real.exp (-(t - 2) ^ 2)) = qEx3 := by
    ext t; simp [qEx3_apply, div_eq_mul_inv, Real.rpow_neg (Real.cosh_pos t).le]
  rw [hfn] at hd; rw [hd.deriv]; ring

theorem isPiecewiseC1Real_qEx3 : IsPiecewiseC1Real qEx3 :=
  IsPiecewiseC1Real.of_contDiff qEx3_piecewise_and_deriv.1

private theorem cosh_rpow_neg_pi_div_three_le (x : ℝ) :
    (Real.cosh x) ^ (-(Real.pi / 3)) ≤ 2 ^ (Real.pi / 3) * Real.exp (-|x| / 2) := by
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := by linarith [two_le_exp_abs_add_neg x]
  have hp : 0 < Real.pi / 3 := by positivity [Real.pi_pos]
  calc (Real.cosh x) ^ (-(Real.pi / 3))
      ≤ (Real.exp |x| / 2) ^ (-(Real.pi / 3)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    _ = 2 ^ (Real.pi / 3) * Real.exp (-(Real.pi / 3) * |x|) := by
        rw [Real.div_rpow (Real.exp_pos _).le zero_le_two, Real.rpow_neg zero_le_two,
          div_eq_mul_inv, inv_inv, ← Real.exp_mul, mul_comm (2 ^ (Real.pi / 3))]; ring_nf
    _ ≤ 2 ^ (Real.pi / 3) * Real.exp (-|x| / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hpi3 : 1 / 2 ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
        nlinarith [abs_nonneg x]

private theorem qEx3_abs_le (x : ℝ) :
    |qEx3 x| ≤ ((Real.pi / 7) * 2 ^ (Real.pi / 3) + Real.exp 3) * Real.exp (-(1 / 2) * |x|) := by
  have hx3 : |x| ≤ (x - 2) ^ 2 + 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x - 3 / 2)],
    by nlinarith [sq_nonneg (x - 5 / 2)]⟩
  have hexp_bd : Real.exp (-(x - 2) ^ 2) ≤ Real.exp 3 * Real.exp (-|x| / 2) :=
    calc Real.exp (-(x - 2) ^ 2)
        ≤ Real.exp (3 - |x| / 2) := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
      _ = Real.exp 3 * Real.exp (-|x| / 2) := by rw [sub_eq_add_neg, Real.exp_add, neg_div]
  rw [qEx3_apply]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by positivity [Real.pi_pos]),
    abs_of_pos (Real.rpow_pos_of_pos (Real.cosh_pos x) _),
    abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.rpow_neg (Real.cosh_pos x).le]
  calc (Real.pi / 7) * (Real.cosh x) ^ (-(Real.pi / 3)) + Real.exp (-(x - 2) ^ 2)
      ≤ (Real.pi / 7) * (2 ^ (Real.pi / 3) * Real.exp (-|x| / 2)) +
          Real.exp 3 * Real.exp (-|x| / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (cosh_rpow_neg_pi_div_three_le x) (by positivity))
          hexp_bd
    _ = ((Real.pi / 7) * 2 ^ (Real.pi / 3) + Real.exp 3) * Real.exp (-(1 / 2) * |x|) := by ring_nf

theorem integrable_qEx3 : Integrable qEx3 volume :=
  (integrable_of_le_exp_neg_abs isPiecewiseC1Real_qEx3.continuous (c := 1 / 2) (by norm_num)
    qEx3_abs_le).1

theorem integrable_moment_sq_qEx3 :
    Integrable (fun x : ℝ ↦ (1 + |x|) * (qEx3 x) ^ 2) volume :=
  integrable_sq_moment_of_le_exp_neg_abs isPiecewiseC1Real_qEx3.continuous (c := 1 / 2)
    (by norm_num) qEx3_abs_le

theorem integrable_moment_deriv_qEx3 :
    Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv qEx3 x|) volume := by
  have hcont : Continuous (deriv qEx3) := qEx3_piecewise_and_deriv.1.continuous_deriv le_rfl
  refine (integrable_of_le_exp_neg_abs hcont
    (C := (Real.pi / 7 * (Real.pi / 3)) * 2 ^ (Real.pi / 3) + 2 * Real.exp (3 / 2))
    (c := 1 / 2) (by norm_num) fun x ↦ ?_).2
  rw [qEx3_piecewise_and_deriv.2]
  have hx3 : |x| ≤ (x - 2) ^ 2 + 3 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x - 3 / 2)],
    by nlinarith [sq_nonneg (x - 5 / 2)]⟩
  have hsc : |Real.sinh x| ≤ Real.cosh x := by
    have : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq x]
    rw [← sq_abs (Real.sinh x), ← sq_abs (Real.cosh x)] at this
    nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x, abs_of_pos (Real.cosh_pos x)]
  have h1 : (Real.cosh x) ^ (-(Real.pi / 3) - 1) * |Real.sinh x| ≤
      2 ^ (Real.pi / 3) * Real.exp (-|x| / 2) := by
    calc (Real.cosh x) ^ (-(Real.pi / 3) - 1) * |Real.sinh x|
        ≤ (Real.cosh x) ^ (-(Real.pi / 3) - 1) * (Real.cosh x) ^ (1 : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hsc (Real.rpow_nonneg (Real.cosh_pos x).le _)
      _ = (Real.cosh x) ^ (-(Real.pi / 3)) := by rw [← Real.rpow_add (Real.cosh_pos x)]; simp
      _ ≤ 2 ^ (Real.pi / 3) * Real.exp (-|x| / 2) := cosh_rpow_neg_pi_div_three_le x
  have h2 : |x - 2| * Real.exp (-(x - 2) ^ 2) ≤ Real.exp (3 / 2) * Real.exp (-|x| / 2) := by
    have hsq : |x - 2| ≤ Real.exp ((x - 2) ^ 2 / 2) :=
      (by nlinarith [sq_nonneg (1 - |x - 2|), sq_abs (x - 2)] :
        |x - 2| ≤ (x - 2) ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
    calc |x - 2| * Real.exp (-(x - 2) ^ 2)
        ≤ Real.exp ((x - 2) ^ 2 / 2) * Real.exp (-(x - 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = Real.exp (-(x - 2) ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (3 / 2 - |x| / 2) := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
      _ = Real.exp (3 / 2) * Real.exp (-|x| / 2) := by rw [sub_eq_add_neg, Real.exp_add, neg_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity [Real.pi_pos]),
    abs_of_pos (by positivity [Real.pi_pos]),
    abs_of_pos (Real.rpow_pos_of_pos (Real.cosh_pos x) _),
    abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.exp_pos _), mul_assoc]
  calc (Real.pi / 7 * (Real.pi / 3)) * ((Real.cosh x) ^ (-(Real.pi / 3) - 1) * |Real.sinh x|) +
        2 * |x - 2| * Real.exp (-(x - 2) ^ 2)
      ≤ (Real.pi / 7 * (Real.pi / 3)) * (2 ^ (Real.pi / 3) * Real.exp (-|x| / 2)) +
          2 * (Real.exp (3 / 2) * Real.exp (-|x| / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          ((mul_assoc (2 : ℝ) _ _).trans_le (mul_le_mul_of_nonneg_left h2 zero_le_two))
    _ = ((Real.pi / 7 * (Real.pi / 3)) * 2 ^ (Real.pi / 3) + 2 * Real.exp (3 / 2)) *
          Real.exp (-(1 / 2) * |x|) := by ring_nf

/-! ### 3. Section 6 Example 4: asymmetric reflectionless soliton `qEx4` -/

/-- Section 6 Example 4 potential. -/
@[nolint defsWithUnderscore]
noncomputable def qEx4 (x : ℝ) : ℝ :=
  -4 * Real.sqrt 2 * (Real.sqrt 2 - 1) /
    ((Real.sqrt 2 - 1) ^ 2 * Real.exp (-2 * Real.sqrt 2 * x) + Real.exp (2 * Real.sqrt 2 * x))
theorem qEx4_def : qEx4 = fun x ↦ -4 * Real.sqrt 2 * (Real.sqrt 2 - 1) /
    ((Real.sqrt 2 - 1) ^ 2 * Real.exp (-2 * Real.sqrt 2 * x) + Real.exp (2 * Real.sqrt 2 * x)) :=
  by rfl
@[simp] theorem qEx4_apply (x : ℝ) : qEx4 x = -4 * Real.sqrt 2 * (Real.sqrt 2 - 1) /
    ((Real.sqrt 2 - 1) ^ 2 * Real.exp (-2 * Real.sqrt 2 * x) + Real.exp (2 * Real.sqrt 2 * x)) :=
  by rfl

theorem qEx4_eq_neg_qEx1_shift (x : ℝ) :
    qEx4 x = -qEx1 (2 * Real.sqrt 2) (x - Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hα : 0 < Real.sqrt 2 - 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    linarith
  have harg : 2 * Real.sqrt 2 * (x - Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2)) =
      2 * Real.sqrt 2 * x - Real.log (Real.sqrt 2 - 1) := by field_simp [hs2.ne']
  rw [qEx1_apply, harg, Real.cosh_eq, sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log hα, neg_add_rev, Real.exp_add, neg_neg, Real.exp_log hα, qEx4_apply]
  have hden : (Real.sqrt 2 - 1) ^ 2 * Real.exp (-2 * Real.sqrt 2 * x) +
      Real.exp (2 * Real.sqrt 2 * x) ≠ 0 := by positivity
  field_simp [hα.ne', hden]; ring

theorem isPiecewiseC1Real_qEx4 : IsPiecewiseC1Real qEx4 := by
  let c := Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2)
  have heq : qEx4 = fun x ↦ -(qEx1 (2 * Real.sqrt 2) (x - c)) :=
    funext qEx4_eq_neg_qEx1_shift
  rw [heq, isPiecewiseC1Real_iff]; intro a b
  simpa [c, sub_eq_add_neg] using ((isPiecewiseC1Real_iff.mp
    (isPiecewiseC1Real_qEx1 (2 * Real.sqrt 2)) (a - c) (b - c)).comp_add_const (-c)).const_smul
    (-1 : ℝ)

theorem integrable_qEx4 : Integrable qEx4 volume := by
  have heq : qEx4 = fun x ↦
      -(qEx1 (2 * Real.sqrt 2) (x - Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2))) :=
    funext qEx4_eq_neg_qEx1_shift
  rw [heq]
  exact ((integrable_qEx1 (by positivity : 0 < 2 * Real.sqrt 2)).comp_sub_right _).neg

theorem scatteringA_qEx4 {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA qEx4 ρ =
      (2 * I * ρ + (2 * Real.sqrt 2 : ℝ)) / (2 * I * ρ - (2 * Real.sqrt 2 : ℝ)) := by
  have heq : qEx4 = -(fun x ↦
      qEx1 (2 * Real.sqrt 2) (x - Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2))) :=
    funext qEx4_eq_neg_qEx1_shift
  have hμ : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  rw [heq, scatteringA_neg_potential, scatteringA_comp_sub (isPiecewiseC1Real_qEx1 _).continuous
    (integrable_qEx1 hμ) _ hρ, scatteringA_qEx1 hμ hρ]

theorem scatteringB_qEx4 (r : ℝ) : scatteringB qEx4 r = 0 := by
  have heq : qEx4 = -(fun x ↦
      qEx1 (2 * Real.sqrt 2) (x - Real.log (Real.sqrt 2 - 1) / (2 * Real.sqrt 2))) :=
    funext qEx4_eq_neg_qEx1_shift
  have hμ : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  rw [heq, scatteringB_neg_potential, scatteringB_comp_sub (isPiecewiseC1Real_qEx1 _).continuous
    (integrable_qEx1 hμ) _ r, scatteringB_qEx1 hμ r, mul_zero, neg_zero]

theorem isZSEigenvalue_qEx4_iff {ρ : ℂ} :
    IsZSEigenvalue qEx4 ρ ↔ ρ = I * (Real.sqrt 2 : ℝ) := by
  have hμ : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  rw [isZSEigenvalue_iff]
  constructor
  · rintro ⟨hρ, ha⟩
    rw [scatteringA_qEx4 hρ.le, div_eq_zero_iff] at ha
    rcases ha with hnum | hden
    · have h2 : 2 * I * ρ = -(2 * Real.sqrt 2 : ℝ) := by linear_combination hnum
      calc ρ = (-I / 2) * (2 * I * ρ) := by ring_nf; simp [I_sq]
        _ = (-I / 2) * -(2 * Real.sqrt 2 : ℝ) := by rw [h2]
        _ = I * (Real.sqrt 2 : ℝ) := by push_cast; ring
    · exact absurd hden (two_I_mul_sub_ne_zero hμ hρ.le)
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [scatteringA_qEx4 (by simp), div_eq_zero_iff]
    left; push_cast; ring_nf; simp [I_sq]

end Papers.arxiv_2505_02169
