module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.Quasiasymptotics

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fractional Fourier Transform, Symmetric Fourier Identities, and Distributional Modulation

This module collects the shared fractional Fourier transform (`ℱ_α`), symmetric `(2π)^{-1/2}`
Fourier (`fourierSymm`), distributional modulation (`distModulate`), and Lizorkin quasiasymptotic
at infinity (`HasLizorkinQuasiasymptoticAtTop`) infrastructure for `arXiv:2509.17909v1` under
standard Lean axioms.

## Main declarations

* `frftCot_neg`, `frftCsc_neg`, `frftCsc_ne_zero`, `one_add_frftCot_sq`,
  `frftConst_mul_sqrt_two_pi`, `frftConst_neg`, `frftConst_mul_neg`,
  `frftConst_mul_abs_sin_neg`, `frftConst_ne_zero`, `frftConst_ne_zero_all`,
  `frftKernel_mul_neg`, `frftConst_pi_div_two`, `frftKernel_pi_div_two`:
  trigonometric, normalization, and kernel identities for `K_α`.
* `fourierSymm_eq_fourier`, `fourierSymmInv_eq_fourierInv`,
  `integrable_fourier_of_integrable_fourierSymm`, `fourierSymmInv_fourierSymm_eq`,
  `fourierSymmCLM_eq_fourier`, `fourierSymmCLM_fourierSymmCLM_apply`,
  `fourierSymmCLM_dilateCLM`, `integral_fourierSymmCLM_mul_star`,
  `integral_fourierSymmInvCLM_mul_eq`, `fourierSymmCLM_compSubConst_dilate`:
  identities and Plancherel/Parseval relations for `fourierSymm` and `fourierSymmCLM`.
* `frftCLM`, `frftCLE`, `frftFullCLM`: continuous linear fractional Fourier transform on
  `𝓢(ℝ, ℂ)` for `sin α ≠ 0` (together with its inverse `frftCLM (-α)`) and full-range
  extension for all `α : ℝ` including the `2nπ` and `(2n+1)π` cases of `\eqref{kernel}`.
* `distModulate`, `HasLizorkinQuasiasymptoticAtTop`: distributional modulation on `𝓢'(ℝ, ℂ)`
  and Lizorkin quasiasymptotic behavior as `λ → +∞`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 1 (`\eqref{kernel}`, lines 97–109), Section 2.2 (lines 179–183), and Section 3.1–4.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Trigonometric, FRFT parameter, and kernel identities -/

@[simp]
theorem frftCot_neg (α : ℝ) : frftCot (-α) = -frftCot α := by
  simp only [frftCot_def, Real.cos_neg, Real.sin_neg, div_neg]

@[simp]
theorem frftCsc_neg (α : ℝ) : frftCsc (-α) = -frftCsc α := by
  simp only [frftCsc_def, Real.sin_neg, inv_neg]

theorem frftCsc_ne_zero {α : ℝ} (hα : Real.sin α ≠ 0) : frftCsc α ≠ 0 := by
  rw [frftCsc_def]
  exact inv_ne_zero hα

theorem one_add_frftCot_sq {α : ℝ} (hα : Real.sin α ≠ 0) :
    1 + frftCot α ^ 2 = frftCsc α ^ 2 := by
  rw [frftCot_def, frftCsc_def]
  field_simp [hα]
  exact Real.sin_sq_add_cos_sq α

/-- Relation `frftConst α * √(2π) = (1 - i cot α)^{1/2}` for all `α : ℝ`. -/
theorem frftConst_mul_sqrt_two_pi (α : ℝ) :
    frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (1 - Complex.I * (frftCot α : ℂ)) ^ (1 / 2 : ℂ) := by
  let z : ℂ := 1 - Complex.I * (frftCot α : ℂ)
  have hz_re : (0 : ℝ) < z.re := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz_re
    exact hz_re.false
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinv_pos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr h2pi_pos
  have hlog : Complex.log (z / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.log z - (Real.log (2 * Real.pi) : ℂ) := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.log_mul_ofReal _ hinv_pos z hz_ne,
      Real.log_inv]
    push_cast
    ring
  have hsqrt : Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ)) *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = 1 := by
    have hsqrt_exp : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        Complex.exp ((Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi_pos, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hsqrt_exp, ← Complex.exp_add]
    have h0 : -(Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ) +
        (Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hdiv_ne : z / ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero hz_ne (Complex.ofReal_ne_zero.mpr h2pi_pos.ne')
  rw [frftConst_def]
  change (z / ((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = z ^ (1 / 2 : ℂ)
  rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero hz_ne, hlog, sub_mul,
    Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  calc Complex.exp (Complex.log z * (1 / 2 : ℂ)) *
        Complex.exp (-((Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ))) *
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
      = Complex.exp (Complex.log z * (1 / 2 : ℂ)) *
        (Complex.exp (-(Real.log (2 * Real.pi) : ℂ) * (1 / 2 : ℂ)) *
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by rw [neg_mul]; ring
    _ = Complex.exp (Complex.log z * (1 / 2 : ℂ)) * 1 := by rw [hsqrt]
    _ = Complex.exp (Complex.log z * (1 / 2 : ℂ)) := mul_one _

/-- Conjugation symmetry `frftConst (-α) = conj (frftConst α)`. -/
@[simp]
theorem frftConst_neg (α : ℝ) : frftConst (-α) = (starRingEnd ℂ) (frftConst α) := by
  let w : ℂ := (1 - Complex.I * (frftCot α : ℂ)) / ((2 * Real.pi : ℝ) : ℂ)
  have hw_re : (0 : ℝ) < w.re := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    simp only [w]
    rw [Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    exact div_pos one_pos h2pi
  have hw_arg : w.arg ≠ Real.pi := by
    have hlt : w.arg < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff).mpr (Or.inl hw_re)
    linarith [Real.pi_pos]
  have hw_conj : (starRingEnd ℂ) w =
      (1 - Complex.I * (frftCot (-α) : ℂ)) / ((2 * Real.pi : ℝ) : ℂ) := by
    simp only [w, frftCot_neg, map_div₀, map_sub, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [frftConst_def, frftConst_def, ← hw_conj, Complex.conj_cpow w (1 / 2 : ℂ) hw_arg]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal (1 / 2 : ℝ)
  rw [hhalf]

/-- Product identity `C_α * C_{-α} = |csc α| / (2π)` for `sin α ≠ 0`. -/
theorem frftConst_mul_neg {α : ℝ} (hα : Real.sin α ≠ 0) :
    frftConst α * frftConst (-α) = ((|frftCsc α| / (2 * Real.pi) : ℝ) : ℂ) := by
  let w : ℂ := (1 - Complex.I * (frftCot α : ℂ)) / ((2 * Real.pi : ℝ) : ℂ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hw_re : (0 : ℝ) < w.re := by
    simp only [w]
    rw [Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    exact div_pos one_pos h2pi
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hw_re
    exact hw_re.false
  have hnorm_sq : frftConst α * frftConst (-α) = ((‖frftConst α‖ ^ 2 : ℝ) : ℂ) := by
    rw [frftConst_neg, Complex.mul_conj', Complex.ofReal_pow]
  have hnorm_cpow : ‖frftConst α‖ = Real.sqrt ‖w‖ := by
    rw [frftConst_def]
    change ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
    have hre : (Complex.log w * (1 / 2 : ℂ)).re = Real.log ‖w‖ / 2 := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, mul_comm, Complex.re_ofReal_mul, Complex.log_re]
      ring
    rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw_ne)]
    ring_nf
  have hnorm_w : ‖w‖ = |frftCsc α| / (2 * Real.pi) := by
    simp only [w, norm_div, Complex.norm_real, Real.norm_of_nonneg h2pi.le]
    congr 1
    have hnum : (1 : ℂ) - Complex.I * (frftCot α : ℂ) =
        ((1 : ℝ) : ℂ) + (-(frftCot α) : ℝ) * Complex.I := by
      push_cast
      ring
    rw [hnum, Complex.norm_add_mul_I, one_pow, neg_sq, one_add_frftCot_sq hα,
      Real.sqrt_sq_eq_abs]
  rw [hnorm_sq, hnorm_cpow, Real.sq_sqrt (norm_nonneg _), hnorm_w]

/-- Product identity `|sin α| * C_α * C_{-α} = (2π)⁻¹` for `sin α ≠ 0`. -/
theorem frftConst_mul_abs_sin_neg {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ((|Real.sin α| : ℝ) : ℂ) * frftConst α * frftConst (-α) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
  rw [mul_assoc, frftConst_mul_neg hsin]
  have hs_ne : |Real.sin α| ≠ 0 := abs_ne_zero.mpr hsin
  have hreal : |Real.sin α| * (|frftCsc α| / (2 * Real.pi)) = (2 * Real.pi)⁻¹ := by
    rw [frftCsc_def, abs_inv]
    field_simp [hs_ne, Real.pi_ne_zero]
  exact_mod_cast hreal

/-- Nonvanishing of `frftConst α` for all `α : ℝ`. -/
theorem frftConst_ne_zero_all (α : ℝ) : frftConst α ≠ 0 := by
  rw [frftConst_def, Complex.cpow_ne_zero_iff]
  left
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (by positivity))
  intro h0
  have hre := congrArg Complex.re h0
  simp [Complex.mul_re] at hre

/-- Nonvanishing of `frftConst α` when `sin α ≠ 0`. -/
theorem frftConst_ne_zero {α : ℝ} (hα : Real.sin α ≠ 0) : frftConst α ≠ 0 := by
  intro h0
  have h := frftConst_mul_neg hα
  rw [h0, zero_mul] at h
  have hpos : (0 : ℝ) < |frftCsc α| / (2 * Real.pi) :=
    div_pos (abs_pos.mpr (frftCsc_ne_zero hα)) (by positivity)
  have hne : ((|frftCsc α| / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  exact hne h.symm

/-- Kernel product identity for `K_α(s, ξ) * K_{-α}(t, ξ)` when `sin α ≠ 0`. -/
theorem frftKernel_mul_neg {α : ℝ} (hsin : Real.sin α ≠ 0) (s t ξ : ℝ) :
    ((|Real.sin α| : ℝ) : ℂ) * frftKernel α s ξ * frftKernel (-α) t ξ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * chirpFun (frftCot α) s * chirpFun (-frftCot α) t *
        Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * ((t : ℂ) - (s : ℂ))) := by
  simp only [frftKernel_def, frftCot_neg, frftCsc_neg, chirpFun_apply]
  have hc := frftConst_mul_abs_sin_neg hsin
  have hexp :
      Complex.exp (Complex.I *
          (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (frftCot α : ℂ) * (s : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * ((t : ℂ) - (s : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc ((|Real.sin α| : ℝ) : ℂ) *
        (frftConst α * Complex.exp (Complex.I *
          (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ))) *
        (frftConst (-α) * Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ)))
      = (((|Real.sin α| : ℝ) : ℂ) * frftConst α * frftConst (-α)) *
        (Complex.exp (Complex.I *
          (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ))) := by
          ring
    _ = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        (Complex.exp (Complex.I * (frftCot α : ℂ) * (s : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * ((t : ℂ) - (s : ℂ)))) := by
        rw [hc, ← Complex.ofReal_inv, hexp]
    _ = _ := by ring

/-- Value of `frftConst` at `α = π / 2`. -/
theorem frftConst_pi_div_two :
    frftConst (Real.pi / 2) = ((Real.sqrt (2 * Real.pi) : ℝ)⁻¹ : ℂ) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have h := frftConst_mul_sqrt_two_pi (Real.pi / 2)
  rw [hcot, Complex.ofReal_zero, mul_zero, sub_zero, Complex.one_cpow] at h
  exact eq_inv_of_mul_eq_one_left h

/-- At `α = π / 2`, `frftKernel` reduces to the symmetric Fourier kernel. -/
theorem frftKernel_pi_div_two (t ξ : ℝ) :
    frftKernel (Real.pi / 2) t ξ =
      ((Real.sqrt (2 * Real.pi) : ℝ)⁻¹ : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  have hcot : frftCot (Real.pi / 2) = 0 := by
    simp [frftCot_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcsc : frftCsc (Real.pi / 2) = 1 := by
    simp [frftCsc_def, Real.sin_pi_div_two]
  rw [frftKernel_def, frftConst_pi_div_two, hcot, hcsc]
  congr 2
  push_cast
  ring

/-! ### 2. Symmetric `(2π)^{-1/2}` Fourier transform identities -/

theorem fourierSymm_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSymm f ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 f (ξ / (2 * Real.pi)) := by
  rw [fourierSymm_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, mul_comm (f x)]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem fourierSymmInv_eq_fourierInv (f : ℝ → ℂ) (x : ℝ) :
    fourierSymmInv f x =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕⁻ f (x / (2 * Real.pi)) := by
  rw [fourierSymmInv_def, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (f ξ)]
  congr 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem integrable_fourier_of_integrable_fourierSymm {f : ℝ → ℂ}
    (hf : Integrable (fourierSymm f) volume) : Integrable (𝓕 f) volume := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrew : 𝓕 f = fun w : ℝ ↦
      (Real.sqrt (2 * Real.pi) : ℂ) * fourierSymm f ((2 * Real.pi) * w) := by
    ext w
    rw [fourierSymm_eq_fourier]
    have hdiv : (2 * Real.pi * w) / (2 * Real.pi) = w := by field_simp [Real.pi_ne_zero]
    rw [hdiv]
    have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hs]
  rw [hrew]
  exact (hf.comp_mul_left' h2pi_ne).const_mul _

theorem fourierSymmInv_fourierSymm_eq {f : ℝ → ℂ} {t : ℝ}
    (hf_int : Integrable f volume) (hF_int : Integrable (fourierSymm f) volume)
    (hf_cont : ContinuousAt f t) :
    fourierSymmInv (fourierSymm f) t = f t := by
  have hF_int' : Integrable (𝓕 f) volume := integrable_fourier_of_integrable_fourierSymm hF_int
  have hinv := hf_int.fourierInv_fourier_eq hF_int' hf_cont
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc fourierSymmInv (fourierSymm f) t
      = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          ∫ ξ : ℝ, (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 f (ξ / (2 * Real.pi))) *
            Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) := by
          rw [fourierSymmInv_def]
          congr 1
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [fourierSymm_eq_fourier]
    _ = (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
          ∫ ξ : ℝ, 𝓕 f (ξ / (2 * Real.pi)) *
            Complex.exp (Complex.I * (t : ℂ) * (ξ : ℂ)) := by
          simp_rw [mul_assoc, integral_const_mul]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ((2 * Real.pi : ℝ) •
            ∫ η : ℝ, 𝓕 f η * Complex.exp (Complex.I * (2 * Real.pi * t : ℝ) * η)) := by
          have hsq : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) =
              ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2pi_pos.le]
          rw [hsq]
          congr 1
          have hcomp := Measure.integral_comp_div
            (fun η : ℝ ↦ 𝓕 f η * Complex.exp (Complex.I * (2 * Real.pi * t : ℝ) * η))
            (2 * Real.pi)
          rw [abs_of_pos h2pi_pos] at hcomp
          rw [← hcomp]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    _ = ∫ η : ℝ, 𝓕 f η * Complex.exp (Complex.I * (2 * Real.pi * t : ℝ) * η) := by
          rw [Complex.real_smul, ← mul_assoc,
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'), one_mul]
    _ = 𝓕⁻ (𝓕 f) t := by
          rw [Real.fourierInv_eq']
          refine integral_congr_ae (.of_forall fun η ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm (𝓕 f η)]
          congr 2
          push_cast
          ring
    _ = f t := hinv

theorem fourierSymmCLM_eq_fourier (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    fourierSymmCLM f w = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • w) := by
  rw [fourierSymmCLM_apply, fourierSymm_eq_fourier, smul_eq_mul, SchwartzMap.fourier_coe]
  rw [show w / (2 * Real.pi) = (2 * Real.pi)⁻¹ * w by ring]

theorem fourierSymmCLM_fourierSymmCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    fourierSymmCLM (fourierSymmCLM f) x = f (-x) := by
  have heq : fourierSymmCLM (fourierSymmCLM f) x =
      fourierSymmInvCLM (fourierSymmCLM f) (-x) := by
    rw [fourierSymmCLM_apply, fourierSymmInvCLM_apply, fourierSymm_def, fourierSymmInv_def]
    congr 1
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    push_cast
    ring_nf
  rw [heq, fourierSymmInvCLM_fourierSymmCLM]

theorem fourierSymmCLM_dilateCLM {ε : ℝ} (hε : ε ≠ 0) (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    fourierSymmCLM (dilateCLM ε hε f) w =
      ((|ε|⁻¹ : ℝ) : ℂ) * fourierSymmCLM f (ε⁻¹ * w) := by
  rw [fourierSymmCLM_apply, fourierSymmCLM_apply, fourierSymm_def, fourierSymm_def]
  have hsub : (fun x : ℝ ↦ dilateCLM ε hε f x *
      Complex.exp (-Complex.I * (x : ℂ) * (w : ℂ))) =
      fun x : ℝ ↦ f (ε * x) *
        Complex.exp (-Complex.I * ((ε * x : ℝ) : ℂ) * ((ε⁻¹ * w : ℝ) : ℂ)) := by
    ext x
    simp only [dilateCLM_apply, dilateFun_apply]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hε]
  rw [hsub, Measure.integral_comp_mul_left
    (fun y : ℝ ↦ f y * Complex.exp (-Complex.I * (y : ℂ) * ((ε⁻¹ * w : ℝ) : ℂ))) ε]
  simp only [Complex.real_smul, abs_inv]
  ring

theorem integral_fourierSymmCLM_mul_star (f g : 𝓢(ℝ, ℂ)) :
    ∫ w : ℝ, fourierSymmCLM f w * star (fourierSymmCLM g w) = ∫ t : ℝ, f t * star (g t) := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have h1 : (fun w : ℝ ↦ fourierSymmCLM f w * star (fourierSymmCLM g w)) =
      fun w : ℝ ↦ (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ ^ 2) *
        ((starRingEnd ℂ) (𝓕 g ((2 * Real.pi)⁻¹ * w)) * 𝓕 f ((2 * Real.pi)⁻¹ * w)) := by
    ext w
    rw [fourierSymmCLM_eq_fourier f w, fourierSymmCLM_eq_fourier g w]
    simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, smul_eq_mul]
    ring
  rw [h1, integral_const_mul]
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ (starRingEnd ℂ) (𝓕 g u) * 𝓕 f u) (2 * Real.pi)⁻¹
  simp only [inv_inv, Complex.real_smul, abs_of_pos hpi_pos] at hscale
  rw [hscale]
  let M : ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ :=
    { toFun z := (starRingEnd ℂ z) • ContinuousLinearMap.id ℂ ℂ
      map_add' z₁ z₂ := by ext1; simp
      map_smul' c z := by ext1; simp [mul_smul]
      cont := Complex.continuous_conj.smul continuous_const }
  have hplanch := SchwartzMap.integral_sesq_fourier_fourier g f M
  have hM_left : (∫ u : ℝ, M (𝓕 g u) (𝓕 f u)) =
      ∫ u : ℝ, (starRingEnd ℂ) (𝓕 g u) * 𝓕 f u := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    change ((starRingEnd ℂ) (𝓕 g u) • ContinuousLinearMap.id ℂ ℂ) (𝓕 f u) = _
    simp [smul_eq_mul]
  have hM_right : (∫ t : ℝ, M (g t) (f t)) = ∫ t : ℝ, f t * star (g t) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    change ((starRingEnd ℂ) (g t) • ContinuousLinearMap.id ℂ ℂ) (f t) = _
    simp [smul_eq_mul, mul_comm]
  rw [← hM_left, hplanch, hM_right]
  have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ ^ 2 * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow,
      Real.sq_sqrt hpi_pos.le, inv_mul_cancel₀ hpi_ne, Complex.ofReal_one]
  rw [← mul_assoc, hsqrt, one_mul]

theorem integral_fourierSymmInvCLM_mul_eq (f g : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, fourierSymmInvCLM f x * g x = ∫ w : ℝ, f w * fourierSymmInvCLM g w := by
  have heq1 : (∫ x : ℝ, fourierSymmInvCLM f x * g x) =
      ∫ x : ℝ, fourierSymmInvCLM f x * star (conjSchwartz g x) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp
  have heq2 : (∫ w : ℝ, f w * fourierSymmInvCLM g w) =
      ∫ w : ℝ, fourierSymmCLM (fourierSymmInvCLM f) w *
        star (fourierSymmCLM (conjSchwartz g) w) := by
    rw [fourierSymmCLM_fourierSymmInvCLM]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    congr 1
    rw [fourierSymmCLM_apply, fourierSymmInvCLM_apply, fourierSymm_def, fourierSymmInv_def,
      Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
      ← integral_conj (f := fun t : ℝ ↦
        conjSchwartz g t * Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)))]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [conjSchwartz_apply, Complex.star_def, starRingEnd_self_apply,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    congr 2
    ring
  rw [heq1, heq2, integral_fourierSymmCLM_mul_star]

theorem fourierSymmCLM_compSubConst_dilate (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0)
    (w : ℝ) :
    fourierSymmCLM (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ) g)) w =
      ((|ξ| : ℝ) : ℂ) * Complex.exp (-Complex.I * (x : ℂ) * (w : ℂ)) *
        fourierSymmCLM g (ξ * w) := by
  rw [fourierSymmCLM_apply, fourierSymmCLM_apply, fourierSymm_def, fourierSymm_def]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun s : ℝ ↦ (g (ξ⁻¹ * s)) * Complex.exp (-Complex.I * ((s + x : ℝ) : ℂ) * (w : ℂ))) x
  have h1 : (∫ t : ℝ, SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ) g) t *
      Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ))) =
      ∫ s : ℝ, g (ξ⁻¹ * s) * Complex.exp (-Complex.I * ((s + x : ℝ) : ℂ) * (w : ℂ)) := by
    rw [← hshift]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply]
  rw [h1]
  have h2 : (fun s : ℝ ↦ g (ξ⁻¹ * s) * Complex.exp (-Complex.I * ((s + x : ℝ) : ℂ) * (w : ℂ))) =
      fun s : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (w : ℂ)) *
        (g (ξ⁻¹ * s) * Complex.exp (-Complex.I * ((ξ⁻¹ * s : ℝ) : ℂ) * ((ξ * w : ℝ) : ℂ))) := by
    ext s
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hξ]
    ring
  rw [h2, integral_const_mul]
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ g u * Complex.exp (-Complex.I * (u : ℂ) * ((ξ * w : ℝ) : ℂ))) ξ⁻¹
  simp only [inv_inv, Complex.real_smul] at hscale
  rw [hscale]
  ring

/-! ### 3. Fractional Fourier transform on `𝓢(ℝ, ℂ)` (`\eqref{kernel}`) -/

/-- Continuous linear fractional Fourier transform `ℱ_α : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` for
`Real.sin α ≠ 0`. -/
def frftCLM (α : ℝ) (hα : Real.sin α ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
    ((chirpCLM (frftCot α)).comp
      ((dilateCLM (frftCsc α) (frftCsc_ne_zero hα)).comp
        (fourierSymmCLM.comp (chirpCLM (frftCot α)))))

theorem frftCLM_def (α : ℝ) (hα : Real.sin α ≠ 0) :
    frftCLM α hα =
      (frftConst α * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) •
        ((chirpCLM (frftCot α)).comp
          ((dilateCLM (frftCsc α) (frftCsc_ne_zero hα)).comp
            (fourierSymmCLM.comp (chirpCLM (frftCot α))))) := by
  rfl

@[simp]
theorem frftCLM_apply (α : ℝ) (hα : Real.sin α ≠ 0) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    frftCLM α hα f ξ = frftFun α f ξ := by
  rw [frftCLM_def]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, chirpCLM_apply,
    dilateCLM_apply, dilateFun_apply, fourierSymmCLM_apply, fourierSymm_def, frftFun_def,
    frftKernel_def]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  have hconst_ne : frftConst α * chirpFun (frftCot α) ξ ≠ 0 := by
    refine mul_ne_zero (frftConst_ne_zero hα) ?_
    rw [chirpFun_apply]
    exact Complex.exp_ne_zero _
  have hinner : ∫ x : ℝ, (chirpFun (frftCot α) x * f x) *
      Complex.exp (-Complex.I * (x : ℂ) * ((frftCsc α * ξ : ℝ) : ℂ)) =
      (frftConst α * chirpFun (frftCot α) ξ)⁻¹ *
        ∫ x : ℝ, f x * (frftConst α * Complex.exp (Complex.I *
          (((x ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - x * ξ * frftCsc α : ℝ) : ℂ))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hexp : chirpFun (frftCot α) ξ *
        (chirpFun (frftCot α) x *
          Complex.exp (-Complex.I * (x : ℂ) * ((frftCsc α * ξ : ℝ) : ℂ))) =
        Complex.exp (Complex.I *
          (((x ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - x * ξ * frftCsc α : ℝ) : ℂ)) := by
      simp only [chirpFun_apply, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [eq_inv_mul_iff_mul_eq₀ hconst_ne]
    calc (frftConst α * chirpFun (frftCot α) ξ) * ((chirpFun (frftCot α) x * f x) *
          Complex.exp (-Complex.I * (x : ℂ) * ((frftCsc α * ξ : ℝ) : ℂ)))
        = f x * (frftConst α * (chirpFun (frftCot α) ξ * (chirpFun (frftCot α) x *
            Complex.exp (-Complex.I * (x : ℂ) * ((frftCsc α * ξ : ℝ) : ℂ))))) := by ring
      _ = _ := by rw [hexp]
  rw [hinner]
  have hpre : frftConst α * (Real.sqrt (2 * Real.pi) : ℂ) * chirpFun (frftCot α) ξ *
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (frftConst α * chirpFun (frftCot α) ξ)⁻¹ = 1 := by
    calc frftConst α * (Real.sqrt (2 * Real.pi) : ℂ) * chirpFun (frftCot α) ξ *
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (frftConst α * chirpFun (frftCot α) ξ)⁻¹
        = ((Real.sqrt (2 * Real.pi) : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
            ((frftConst α * chirpFun (frftCot α) ξ) *
              (frftConst α * chirpFun (frftCot α) ξ)⁻¹) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hs, mul_inv_cancel₀ hconst_ne]
      _ = 1 := one_mul 1
  rw [← mul_assoc (frftConst α * (Real.sqrt (2 * Real.pi) : ℂ)) (chirpFun (frftCot α) ξ),
    ← mul_assoc (frftConst α * (Real.sqrt (2 * Real.pi) : ℂ) * chirpFun (frftCot α) ξ)
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ),
    ← mul_assoc _ (frftConst α * chirpFun (frftCot α) ξ)⁻¹, hpre, one_mul]

/-- Fractional Fourier inversion: `ℱ_{-α} (ℱ_α f) = f` on `𝓢(ℝ, ℂ)`. -/
@[simp]
theorem frftCLM_comp_neg (α : ℝ) (hα : Real.sin α ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    frftCLM (-α) (by simpa [Real.sin_neg] using neg_ne_zero.mpr hα) (frftCLM α hα f) = f := by
  have hcsc_ne : frftCsc α ≠ 0 := frftCsc_ne_zero hα
  ext ξ
  rw [frftCLM_def, frftCLM_def]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, map_smul,
    chirpCLM_apply, dilateCLM_apply, dilateFun_apply]
  have hcancel1 : chirpCLM (frftCot (-α)) (chirpCLM (frftCot α)
      (dilateCLM (frftCsc α) hcsc_ne (fourierSymmCLM (chirpCLM (frftCot α) f)))) =
      dilateCLM (frftCsc α) hcsc_ne (fourierSymmCLM (chirpCLM (frftCot α) f)) := by
    ext t
    simp only [chirpCLM_apply, frftCot_neg, ← mul_assoc]
    rw [mul_comm (chirpFun (-frftCot α) t) (chirpFun (frftCot α) t),
      chirpFun_mul_chirpFun_neg, one_mul]
  rw [hcancel1, fourierSymmCLM_dilateCLM hcsc_ne, fourierSymmCLM_fourierSymmCLM_apply]
  have harg : -((frftCsc α)⁻¹ * (frftCsc (-α) * ξ)) = ξ := by
    rw [frftCsc_neg]
    field_simp [hcsc_ne]
  rw [harg, chirpCLM_apply]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc_abs : ((|frftCsc α| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hcsc_ne)
  have hscalar : (frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ)) *
      ((frftConst α * (Real.sqrt (2 * Real.pi) : ℂ)) * ((|frftCsc α|⁻¹ : ℝ) : ℂ)) = 1 := by
    have hsqrt_sq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpi_pos.le]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
    calc (frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((frftConst α * (Real.sqrt (2 * Real.pi) : ℂ)) * ((|frftCsc α|⁻¹ : ℝ) : ℂ))
        = (frftConst α * frftConst (-α)) *
            ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) *
            (((|frftCsc α| : ℝ) : ℂ)⁻¹) := by
          rw [Complex.ofReal_inv]
          ring
      _ = ((|frftCsc α| / (2 * Real.pi) : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) *
            (((|frftCsc α| : ℝ) : ℂ)⁻¹) := by
          rw [frftConst_mul_neg hα, hsqrt_sq]
      _ = 1 := by
          push_cast
          field_simp [hpiC, hc_abs]
  calc (frftConst α * (Real.sqrt (2 * Real.pi) : ℂ)) *
        ((frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ)) *
          (chirpFun (frftCot (-α)) ξ *
            (((|frftCsc α|⁻¹ : ℝ) : ℂ) * (chirpFun (frftCot α) ξ * f ξ))))
      = ((frftConst (-α) * (Real.sqrt (2 * Real.pi) : ℂ)) *
          ((frftConst α * (Real.sqrt (2 * Real.pi) : ℂ)) * ((|frftCsc α|⁻¹ : ℝ) : ℂ))) *
          (chirpFun (frftCot (-α)) ξ * chirpFun (frftCot α) ξ) * f ξ := by ring
    _ = 1 * 1 * f ξ := by
        rw [hscalar, frftCot_neg, mul_comm (chirpFun (-frftCot α) ξ), chirpFun_mul_chirpFun_neg]
    _ = f ξ := by ring

/-- Continuous linear equivalence `ℱ_α : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)` for `Real.sin α ≠ 0`. -/
def frftCLE (α : ℝ) (hα : Real.sin α ≠ 0) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (frftCLM α hα)
    (frftCLM (-α) (by simpa [Real.sin_neg] using neg_ne_zero.mpr hα))
    (frftCLM_comp_neg α hα)
    (fun f ↦ by
      have hneg : Real.sin (-α) ≠ 0 := by simpa [Real.sin_neg] using neg_ne_zero.mpr hα
      simpa using frftCLM_comp_neg (-α) hneg f)

@[simp]
theorem frftCLE_apply (α : ℝ) (hα : Real.sin α ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    frftCLE α hα f = frftCLM α hα f := by
  rfl

@[simp]
theorem frftCLE_symm_apply (α : ℝ) (hα : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ)) :
    (frftCLE α hα).symm g =
      frftCLM (-α) (by simpa [Real.sin_neg] using neg_ne_zero.mpr hα) g := by
  rfl

/-- Full-range continuous linear fractional Fourier transform `ℱ_α : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`
covering all `α : ℝ` per `\eqref{kernel}`: nondegenerate `frftCLM α hα` for `sin α ≠ 0`,
identity for `α = 2nπ` (`0 < cos α`), and parity reflection `f ↦ (ξ ↦ f (-ξ))` for
`α = (2n + 1)π`. -/
def frftFullCLM (α : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  if hα : Real.sin α ≠ 0 then frftCLM α hα
  else if 0 < Real.cos α then ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)
  else SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

theorem frftFullCLM_def (α : ℝ) :
    frftFullCLM α =
      if hα : Real.sin α ≠ 0 then frftCLM α hα
      else if 0 < Real.cos α then ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)
      else SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) := by
  rfl

@[simp]
theorem frftFullCLM_of_sin_ne_zero {α : ℝ} (hα : Real.sin α ≠ 0) :
    frftFullCLM α = frftCLM α hα := by
  rw [frftFullCLM_def]
  split_ifs
  rfl

@[simp]
theorem frftFullCLM_even_pi {α : ℝ} (hsin : Real.sin α = 0) (hcos : 0 < Real.cos α)
    (f : 𝓢(ℝ, ℂ)) :
    frftFullCLM α f = f := by
  rw [frftFullCLM_def]
  split_ifs with h1
  · exact absurd hsin h1
  · rfl

@[simp]
theorem frftFullCLM_odd_pi {α : ℝ} (hsin : Real.sin α = 0) (hcos : Real.cos α < 0)
    (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    frftFullCLM α f ξ = f (-ξ) := by
  rw [frftFullCLM_def]
  split_ifs with h1 h2
  · exact absurd hsin h1
  · exact absurd hcos (not_lt.mpr h2.le)
  · simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

theorem frftFullCLM_int_mul_two_pi (n : ℤ) (f : 𝓢(ℝ, ℂ)) :
    frftFullCLM ((n : ℝ) * (2 * Real.pi)) f = f := by
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [← mul_assoc, ← Int.cast_ofNat, ← Int.cast_mul, mul_comm n 2]
    exact Real.sin_int_mul_pi (2 * n)
  have hcos : 0 < Real.cos ((n : ℝ) * (2 * Real.pi)) := by
    rw [Real.cos_int_mul_two_pi]
    exact one_pos
  exact frftFullCLM_even_pi hsin hcos f

theorem frftFullCLM_int_mul_two_pi_add_pi (n : ℤ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    frftFullCLM ((n : ℝ) * (2 * Real.pi) + Real.pi) f ξ = f (-ξ) := by
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi) + Real.pi) = 0 := by
    rw [Real.sin_add_pi, ← mul_assoc, ← Int.cast_ofNat, ← Int.cast_mul, mul_comm n 2,
      Real.sin_int_mul_pi, neg_zero]
  have hcos : Real.cos ((n : ℝ) * (2 * Real.pi) + Real.pi) < 0 := by
    rw [Real.cos_int_mul_two_pi_add_pi]
    norm_num
  exact frftFullCLM_odd_pi hsin hcos f ξ

/-! ### 4. Distributional modulation and Lizorkin quasiasymptotics at `+∞` -/

/-- Distributional modulation `(M_a u) φ = u (M_a φ)` on `𝓢'(ℝ, ℂ)`. -/
def distModulate (a : ℝ) (u : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ
    (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) u

theorem distModulate_def (a : ℝ) (u : 𝓢'(ℝ, ℂ)) :
    distModulate a u =
      TemperedDistribution.smulLeftCLM ℂ
        (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) u := by
  rfl

@[simp]
theorem distModulate_apply (a : ℝ) (u : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    distModulate a u φ = u (modulateCLM a φ) := by
  rw [distModulate_def, TemperedDistribution.smulLeftCLM_apply_apply, ← modulateCLM_def]

/-- Quasiasymptotic behavior at `+∞` as `λ → +∞` in `𝓢₀'(ℝ)`:
`f(λ x) ~ λ^m L(λ) u(x)` weakly in `𝓢₀'(ℝ)`. -/
def HasLizorkinQuasiasymptoticAtTop
    (f u : TemperedDistribution.LizorkinDistribution ℝ ℂ) (m : ℝ) (L : ℝ → ℝ) : Prop :=
  Asymptotics.IsSlowlyVarying L ∧
    ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, Tendsto
      (fun lam : ℝ ↦
        if hlam : lam = 0 then 0
        else (((lam ^ m * L lam * |lam|)⁻¹ : ℝ) : ℂ) *
          f ⟨dilateCLM lam⁻¹ (inv_ne_zero hlam) (φ : 𝓢(ℝ, ℂ)),
            dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hlam) φ.2⟩)
      atTop (𝓝 (u φ))

@[simp]
theorem hasLizorkinQuasiasymptoticAtTop_iff
    (f u : TemperedDistribution.LizorkinDistribution ℝ ℂ) (m : ℝ) (L : ℝ → ℝ) :
    HasLizorkinQuasiasymptoticAtTop f u m L ↔
      Asymptotics.IsSlowlyVarying L ∧
        ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, Tendsto
          (fun lam : ℝ ↦
            if hlam : lam = 0 then 0
            else (((lam ^ m * L lam * |lam|)⁻¹ : ℝ) : ℂ) *
              f ⟨dilateCLM lam⁻¹ (inv_ne_zero hlam) (φ : 𝓢(ℝ, ℂ)),
                dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hlam) φ.2⟩)
          atTop (𝓝 (u φ)) := by
  rfl

end Papers.arxiv_2509_17909
