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

public import Papers.arxiv_2509_17909.FractionalFourier

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fractional Stockwell Transform: Special Angles and Reconstruction (`\eqref{reconstructionf}`)

This module formalizes Section 3.1 of `arXiv:2509.17909v1` on functions and Schwartz signals
under standard Lean axioms:

1. **Special-angle identities**: specialization of `frstFun`, `frstDist`, and `frstTestSchwartz`
   at `α = π / 2` to `stockwellFun`, `stockwellDist`, and `stockwellTestSchwartz`
   (`frstFun_pi_div_two`, `frstDist_pi_div_two`, `stockwellTestSchwartz_eq_frstTestSchwartz`),
   and vanishing of `frstSynthFun` when `sin α = 0` (`frstSynthFun_zero_sin`).
2. **FRST reconstruction (`\eqref{reconstructionf}`)**: pointwise reconstruction for iterated
   integrals (`frst_reconstruction_iterated_integrable`, `frst_reconstruction_iterated_schwartz`)
   and 2D product integrals (`frst_reconstruction_integrable_of_integrable`,
   `frst_reconstruction_integrable`, `frst_reconstruction_schwartz`).

Synthesis-window existence, seminorm estimates, rapid-decay pairing bounds, and distributional
FRST reconstruction live in `Papers.arxiv_2509_17909.FractionalStockwellEstimates`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 3.1 (lines 202–228).

## Formalization Notes

* The 2D product synthesis integral `frstSynthFun` requires `fourierSymm g (-frftCsc α) = 0` and
  first-moment integrability `hF_mom` for joint `ℝ × ℝ` integrability when `f ∈ L¹` has
  `fourierSymm F ∈ L¹`, whereas the iterated integral converges without `hF_mom` or
  `fourierSymm g (-frftCsc α) = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Special-angle FRST identities (Section 3.1) -/

/-- At `α = π / 2`, `frstFun` reduces to the classical Stockwell transform `stockwellFun`. -/
@[simp]
theorem frstFun_pi_div_two : frstFun (Real.pi / 2) = stockwellFun := by
  ext g f x ξ
  rw [frstFun_def, stockwellFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [frstKernel_def, frftKernel_pi_div_two, div_eq_mul_inv, mul_sub]
  ring

/-- At `α = π / 2`, `frstDist` reduces to the classical Stockwell transform `stockwellDist`. -/
@[simp]
theorem frstDist_pi_div_two : frstDist (Real.pi / 2) = stockwellDist := by
  ext g f x ξ
  rw [frstDist_def, stockwellDist_def]
  congr 1; ext t
  rw [frstTestSchwartz_apply, stockwellTestSchwartz_apply, frstKernel_def, frftKernel_pi_div_two,
    div_eq_mul_inv, mul_sub]
  ring

/-- At `α = π / 2`, `frstTestSchwartz` agrees with `stockwellTestSchwartz`. -/
theorem stockwellTestSchwartz_eq_frstTestSchwartz (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    stockwellTestSchwartz g x ξ = frstTestSchwartz (Real.pi / 2) g x ξ := by
  ext t
  rw [stockwellTestSchwartz_apply, frstTestSchwartz_apply, frstKernel_def, frftKernel_pi_div_two,
    div_eq_mul_inv]
  ring

/-- When `sin α = 0`, the fractional Stockwell synthesis operator vanishes identically. -/
theorem frstSynthFun_zero_sin {α : ℝ} (hsin : Real.sin α = 0) (g : ℝ → ℂ)
    (F : ℝ × ℝ → ℂ) (t : ℝ) :
    frstSynthFun α g F t = 0 := by
  simp [frstSynthFun_def, hsin]

/-! ### 2. FRST reconstruction formula (`\eqref{reconstructionf}`) -/

private theorem continuous_frftKernel_t (α t : ℝ) : Continuous (fun ξ : ℝ ↦ frftKernel α t ξ) := by
  simp_rw [frftKernel_def]; fun_prop

private theorem norm_frftKernel_eq (α t ξ : ℝ) : ‖frftKernel α t ξ‖ = ‖frftConst α‖ := by
  rw [frftKernel_def, norm_mul,
    show Complex.I * (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ) =
      Complex.I * _ from rfl,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem integrable_dilate_sub (h : 𝓢(ℝ, ℂ)) (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Integrable (fun x : ℝ ↦ h (ξ * (t - x))) volume := by
  have heq : (fun x : ℝ ↦ h (ξ * (t - x))) = fun x : ℝ ↦ (h : ℝ → ℂ) ((x - t) / (-ξ⁻¹)) := by
    ext x; congr 1; field_simp [hξ]; ring
  rw [heq]
  exact ((h.integrable (μ := volume)).comp_div (neg_ne_zero.mpr (inv_ne_zero hξ))).comp_sub_right t

private theorem integral_norm_dilate_sub (h : 𝓢(ℝ, ℂ)) (t : ℝ) (ξ : ℝ) :
    ∫ x : ℝ, ‖h (ξ * (t - x))‖ = |ξ|⁻¹ * ∫ u : ℝ, ‖h u‖ := by
  rw [integral_sub_left_eq_self (fun y : ℝ ↦ ‖h (ξ * y)‖) volume t,
    Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖h u‖) ξ, smul_eq_mul, abs_inv]

private theorem continuous_fourierSymm {F : ℝ → ℂ} (hF : Integrable F volume) :
    Continuous (fourierSymm F) := by
  have hrew : fourierSymm F = fun w : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ s : ℝ, F s * Complex.exp (-Complex.I * (s : ℂ) * (w : ℂ)) := funext (fourierSymm_def F)
  rw [hrew]
  refine continuous_const.mul (continuous_of_dominated
    (fun w ↦ hF.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun w ↦ .of_forall fun s ↦ ?_) hF.norm (.of_forall fun s ↦ by fun_prop))
  rw [norm_mul, show -Complex.I * (s : ℂ) * (w : ℂ) = Complex.I * ((-(s * w) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem integral_comp_inv_sq_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ → E) :
    ∫ x : ℝ, (x ^ 2)⁻¹ • h x⁻¹ = ∫ w : ℝ, h w := by
  have hs : MeasurableSet (({0} : Set ℝ)ᶜ) :=
    (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.measurableSet
  have hderiv : ∀ x ∈ ({0} : Set ℝ)ᶜ,
      HasDerivWithinAt Inv.inv (-(x ^ 2)⁻¹) ({0} : Set ℝ)ᶜ x :=
    fun x hx ↦ (hasDerivAt_inv hx).hasDerivWithinAt
  have himg : Inv.inv '' ({0} : Set ℝ)ᶜ = ({0} : Set ℝ)ᶜ := by
    ext y; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ inv_ne_zero hx, fun hy ↦ ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    hs hderiv inv_injective.injOn h
  rw [himg] at hcov
  have hae : ({0} : Set ℝ)ᶜ =ᵐ[volume] (univ : Set ℝ) := by rw [ae_eq_set]; simp
  calc ∫ x : ℝ, (x ^ 2)⁻¹ • h x⁻¹
      = ∫ x in (univ : Set ℝ), (x ^ 2)⁻¹ • h x⁻¹ := setIntegral_univ.symm
    _ = ∫ x in ({0} : Set ℝ)ᶜ, (x ^ 2)⁻¹ • h x⁻¹ := (setIntegral_congr_set hae).symm
    _ = ∫ x in ({0} : Set ℝ)ᶜ, |-(x ^ 2)⁻¹| • h x⁻¹ := by
        refine setIntegral_congr_fun hs fun x _ ↦ ?_
        rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]
    _ = ∫ x in ({0} : Set ℝ)ᶜ, h x := hcov.symm
    _ = ∫ x in (univ : Set ℝ), h x := setIntegral_congr_set hae
    _ = ∫ w : ℝ, h w := setIntegral_univ

private theorem integral_scale_inv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (h : ℝ → E) :
    ∫ ξ : ℝ, (|a| / ξ ^ 2) • h (a / ξ) = ∫ w : ℝ, h w := by
  have h1 : (fun ξ : ℝ ↦ (|a| / ξ ^ 2) • h (a / ξ)) =
      fun ξ : ℝ ↦ |a|⁻¹ • (((ξ / a) ^ 2)⁻¹ • h (ξ / a)⁻¹) := by
    ext ξ; rw [smul_smul, inv_div (a := ξ), div_pow, inv_div]
    congr 1; have := abs_ne_zero.mpr ha; field_simp; rw [sq_abs]
  rw [h1, integral_smul, Measure.integral_comp_div (fun y : ℝ ↦ (y ^ 2)⁻¹ • h y⁻¹) a,
    smul_smul, inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_smul]
  exact integral_comp_inv_sq_mul h

private theorem frstFun_eq_integral_fourier {α : ℝ} (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ}
    (hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume)
    (x : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    frstFun α g f x ξ =
      frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        ∫ ζ : ℝ,
          fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) (ζ + frftCsc α * ξ) *
            star (fourierSymm g (ζ / ξ)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦ f s * chirpFun (frftCot α) s
  let ghat : 𝓢(ℝ, ℂ) := fourierSymmCLM g
  let s2p : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
  have hsC : s2p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_star (u : ℝ) : star (g u) =
      s2p⁻¹ * ∫ η : ℝ, star (ghat η) * Complex.exp (-Complex.I * (u : ℂ) * (η : ℂ)) := by
    have hinv : g u = fourierSymmInv (ghat : ℝ → ℂ) u := by
      rw [← fourierSymmInvCLM_apply, fourierSymmInvCLM_fourierSymmCLM]
    rw [hinv, fourierSymmInv_def, star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      mul_comm _ s2p⁻¹]
    congr 1; rw [← integral_conj]; refine integral_congr_ae (.of_forall fun η ↦ ?_)
    change (starRingEnd ℂ) (ghat η * Complex.exp (Complex.I * (u : ℂ) * (η : ℂ))) = _
    rw [map_mul, ← Complex.exp_conj]
    congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  let G : ℝ → ℝ → ℂ := fun s η ↦ F s * star (ghat η) *
    Complex.exp (-Complex.I * (s : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ))
  have hker (s : ℝ) : f s * frstKernel α g x ξ s =
      (frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        ((|ξ| : ℝ) : ℂ) * s2p⁻¹) * ∫ η : ℝ, G s η := by
    rw [frstKernel_def, frftKernel_def, hg_star (ξ * (s - x))]
    have hexp (η : ℝ) : Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        Complex.exp (Complex.I * (frftCot α : ℂ) * (s : ℂ) ^ 2 / 2) *
        Complex.exp (-Complex.I * (s : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ)) =
        Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ)) *
        Complex.exp (Complex.I *
          (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc f s * (((|ξ| : ℝ) : ℂ) * (s2p⁻¹ * ∫ η : ℝ, star (ghat η) *
            Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ))) *
          (frftConst α * Complex.exp (Complex.I *
            (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ))))
        = (frftConst α * ((|ξ| : ℝ) : ℂ) * s2p⁻¹) *
            ((f s * Complex.exp (Complex.I *
              (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ))) *
              ∫ η : ℝ, star (ghat η) *
                Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ))) := by ring
      _ = (frftConst α * ((|ξ| : ℝ) : ℂ) * s2p⁻¹) *
            ∫ η : ℝ, f s * (star (ghat η) *
              Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ)) *
              Complex.exp (Complex.I *
                (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ))) := by
            rw [← integral_const_mul]
            refine congrArg _ (integral_congr_ae (.of_forall fun η ↦ by dsimp only; ring))
      _ = (frftConst α * ((|ξ| : ℝ) : ℂ) * s2p⁻¹) *
            ∫ η : ℝ, Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) * G s η := by
            refine congrArg _ (integral_congr_ae (.of_forall fun η ↦ ?_))
            dsimp only [G, F]; rw [chirpFun_apply]
            calc f s * (star (ghat η) *
                  Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ)) *
                  Complex.exp (Complex.I *
                    (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ)))
                = (f s * star (ghat η)) *
                    (Complex.exp (-Complex.I * ((ξ * (s - x) : ℝ) : ℂ) * (η : ℂ)) *
                    Complex.exp (Complex.I *
                      (((s ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - s * ξ * frftCsc α : ℝ) : ℂ))) := by
                  ring
              _ = (f s * star (ghat η)) *
                    (Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
                      Complex.exp (Complex.I * (frftCot α : ℂ) * (s : ℂ) ^ 2 / 2) *
                      Complex.exp (-Complex.I * (s : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ)) *
                      Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ))) := by
                  rw [← hexp η]
              _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hsg : Integrable (fun p : ℝ × ℝ ↦ F p.1 * star (ghat p.2)) (volume.prod volume) :=
      (hf_int.mul_prod ((conjSchwartz ghat).integrable (μ := volume))).congr
        (.of_forall fun p ↦ by simp [F])
    have hmeas : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
      ((hf_int.aestronglyMeasurable.comp_fst).mul
        (ghat.continuous.star.aestronglyMeasurable.comp_snd)).mul
        (Continuous.aestronglyMeasurable (by fun_prop)) |>.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    refine hsg.norm.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp [G, Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul,
      show -Complex.I * (p.1 : ℂ) * ((ξ * (p.2 + frftCsc α) : ℝ) : ℂ) =
        Complex.I * ((-(p.1 * (ξ * (p.2 + frftCsc α))) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one,
      show Complex.I * (x : ℂ) * (ξ : ℂ) * (p.2 : ℂ) =
        Complex.I * ((x * ξ * p.2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [frstFun_def, integral_congr_ae (.of_forall hker), integral_const_mul,
    MeasureTheory.integral_integral_swap hG_int]
  have hη (η : ℝ) : ∫ s : ℝ, G s η = s2p *
      (fourierSymm F (ξ * (η + frftCsc α)) * star (ghat η) *
        Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ))) := by
    have hpull : (fun s : ℝ ↦ G s η) = fun s : ℝ ↦
        (star (ghat η) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ))) *
          (F s * Complex.exp (-Complex.I * (s : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ))) := by
      ext s; dsimp [G]; ring
    rw [hpull, integral_const_mul, fourierSymm_def]
    calc star (ghat η) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ)) *
          ∫ a : ℝ, F a * Complex.exp (-Complex.I * (a : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ))
        = (s2p * s2p⁻¹) * (star (ghat η) * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ)) *
            ∫ a : ℝ, F a *
              Complex.exp (-Complex.I * (a : ℂ) * ((ξ * (η + frftCsc α) : ℝ) : ℂ))) := by
          rw [mul_inv_cancel₀ hsC, one_mul]
      _ = _ := by ring
  simp_rw [hη, integral_const_mul]
  have hmatch : (fun η : ℝ ↦ fourierSymm F (ξ * (η + frftCsc α)) * star (ghat η) *
        Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ) * (η : ℂ))) =
      fun η : ℝ ↦ fourierSymm F (ξ * η + frftCsc α * ξ) *
        star (fourierSymm g (ξ * η / ξ)) * Complex.exp (Complex.I * (x : ℂ) * ((ξ * η : ℝ) : ℂ)) :=
    by
      ext η; simp only [ghat, fourierSymmCLM_apply]
      rw [show ξ * (η + frftCsc α) = ξ * η + frftCsc α * ξ by ring, mul_div_cancel_left₀ η hξ]
      congr 2; push_cast; ring
  rw [hmatch, Measure.integral_comp_mul_left (fun ζ : ℝ ↦ fourierSymm F (ζ + frftCsc α * ξ) *
      star (fourierSymm g (ζ / ξ)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))) ξ,
    Complex.real_smul, abs_inv, Complex.ofReal_inv]
  have hxi : ((|ξ| : ℝ) : ℂ) * ((|ξ| : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hξ))
  set I := ∫ ζ : ℝ, fourierSymm F (ζ + frftCsc α * ξ) *
    star (fourierSymm g (ζ / ξ)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))
  calc (frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
          ((|ξ| : ℝ) : ℂ) * s2p⁻¹) * (s2p * (((|ξ| : ℝ) : ℂ)⁻¹ * I))
      = frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
          ((((|ξ| : ℝ) : ℂ) * ((|ξ| : ℝ) : ℂ)⁻¹) * (s2p⁻¹ * s2p)) * I := by ring
    _ = _ := by rw [hxi, inv_mul_cancel₀ hsC, mul_one, mul_one]

private theorem integral_frstFun_mul_synth_x {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ}
    (hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume)
    (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ((|Real.sin α| : ℝ) : ℂ) *
        ∫ x : ℝ, frstFun α g f x ξ * ψ (ξ * (t - x)) * frftKernel (-α) t ξ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * chirpFun (-frftCot α) t *
        ∫ u : ℝ, fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) u *
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          (fourierSymm ψ (u / ξ - frftCsc α) *
            star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun s ↦ f s * chirpFun (frftCot α) s
  let H : ℝ → ℂ := fun ζ ↦ fourierSymm F (ζ + frftCsc α * ξ) * star (fourierSymm g (ζ / ξ))
  let s2p : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
  have hsC : s2p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hF_bdd (w : ℝ) : ‖fourierSymm F w‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, ‖F s‖ := by
    rw [fourierSymm_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun s ↦ ?_))) (by positivity)
    dsimp only; rw [norm_mul, show -Complex.I * (s : ℂ) * (w : ℂ) =
      Complex.I * ((-(s * w) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hg_int : Integrable (fun ζ : ℝ ↦ star (fourierSymm g (ζ / ξ))) volume := by
    have heq : (fun ζ : ℝ ↦ star (fourierSymm g (ζ / ξ))) =
        fun ζ : ℝ ↦ conjSchwartz (fourierSymmCLM g) (ζ / ξ) := by ext ζ; simp
    rw [heq]; exact ((conjSchwartz (fourierSymmCLM g)).integrable (μ := volume)).comp_div hξ
  have hH_int : Integrable H volume := by
    have hmeas : AEStronglyMeasurable H volume :=
      (((continuous_fourierSymm hf_int).comp
        (continuous_id.add continuous_const)).aestronglyMeasurable).mul hg_int.aestronglyMeasurable
    refine (hg_int.norm.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, ‖F s‖)).mono'
      hmeas (.of_forall fun ζ ↦ ?_)
    dsimp [H]; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF_bdd _) (norm_nonneg _)
  let M : ℝ → ℝ → ℂ :=
    fun x ζ ↦ ψ (ξ * (t - x)) * (H ζ * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ)))
  have hM_int : Integrable (Function.uncurry M) (volume.prod volume) := by
    have hΨ := integrable_dilate_sub ψ t hξ
    have hmeas : AEStronglyMeasurable (Function.uncurry M) (volume.prod volume) :=
      (hΨ.aestronglyMeasurable.comp_fst).mul ((hH_int.aestronglyMeasurable.comp_snd).mul
        (Continuous.aestronglyMeasurable (by fun_prop)))
    refine (hΨ.mul_prod hH_int).norm.mono' hmeas (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, M]
    rw [norm_mul, norm_mul (H p.2), show Complex.I * (p.1 : ℂ) * (p.2 : ℂ) =
      Complex.I * ((p.1 * p.2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, ← norm_mul]
  have hx_inner (ζ : ℝ) : ∫ x : ℝ, M x ζ =
      H ζ * (s2p / ((|ξ| : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) * fourierSymm ψ (ζ / ξ)) := by
    have heq_m : (fun x : ℝ ↦ M x ζ) =
        fun x : ℝ ↦ H ζ * (ψ (ξ * (t - x)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))) := by
      ext x; dsimp [M]; ring
    rw [heq_m, integral_const_mul]; congr 1
    have hshift : ∫ x : ℝ, ψ (ξ * (t - x)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) *
          ∫ y : ℝ, ψ (ξ * y) * Complex.exp (-Complex.I * (y : ℂ) * (ζ : ℂ)) := by
      rw [← integral_sub_left_eq_self (μ := volume)
        (fun y : ℝ ↦ ψ (ξ * y) * Complex.exp (-Complex.I * (y : ℂ) * (ζ : ℂ))) t,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
      have hexp : Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) *
          Complex.exp (-Complex.I * ((t - x : ℝ) : ℂ) * (ζ : ℂ)) =
          Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ψ (ξ * (t - x)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))
          = ψ (ξ * (t - x)) * (Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) *
              Complex.exp (-Complex.I * ((t - x : ℝ) : ℂ) * (ζ : ℂ))) := by rw [hexp]
        _ = _ := by ring
    have hmatch : (fun y : ℝ ↦ ψ (ξ * y) * Complex.exp (-Complex.I * (y : ℂ) * (ζ : ℂ))) =
        fun y : ℝ ↦ ψ (ξ * y) *
          Complex.exp (-Complex.I * ((ξ * y : ℝ) : ℂ) * ((ζ / ξ : ℝ) : ℂ)) := by
      ext y; congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hξ]
    rw [hshift, hmatch, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ψ u * Complex.exp (-Complex.I * (u : ℂ) * ((ζ / ξ : ℝ) : ℂ))) ξ,
      Complex.real_smul, abs_inv, Complex.ofReal_inv, fourierSymm_def]
    set J := ∫ u : ℝ, ψ u * Complex.exp (-Complex.I * (u : ℂ) * ((ζ / ξ : ℝ) : ℂ))
    calc Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) * (((|ξ| : ℝ) : ℂ)⁻¹ * J)
        = (s2p * s2p⁻¹) *
            (Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) * (((|ξ| : ℝ) : ℂ)⁻¹ * J)) := by
          rw [mul_inv_cancel₀ hsC, one_mul]
      _ = _ := by ring
  have hfrst (x : ℝ) : frstFun α g f x ξ * ψ (ξ * (t - x)) * frftKernel (-α) t ξ =
      frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        frftKernel (-α) t ξ * ∫ ζ : ℝ, M x ζ := by
    rw [frstFun_eq_integral_fourier g hf_int x hξ]
    have hpull : (∫ ζ : ℝ, H ζ * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))) *
        ψ (ξ * (t - x)) = ∫ ζ : ℝ, M x ζ := by rw [mul_comm, ← integral_const_mul]
    rw [mul_assoc (frftConst α * _ * _), mul_assoc (frftConst α * _), ← hpull]; ring
  rw [integral_congr_ae (.of_forall hfrst), integral_const_mul,
    MeasureTheory.integral_integral_swap hM_int]
  simp_rw [hx_inner]
  have hkernel_prod : ((|Real.sin α| : ℝ) : ℂ) *
      (frftConst α * Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        frftKernel (-α) t ξ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * chirpFun (-frftCot α) t *
        Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) := by
    rw [frftKernel_def, frftCot_neg, frftCsc_neg, chirpFun_apply]
    have hexp : Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((|Real.sin α| : ℝ) : ℂ) * (frftConst α *
          Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) * (frftConst (-α) *
          Complex.exp (Complex.I *
            (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ))))
        = (((|Real.sin α| : ℝ) : ℂ) * frftConst α * frftConst (-α)) *
            (Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
              Complex.exp (Complex.I *
                (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ))) := by
          ring
      _ = _ := by rw [frftConst_mul_abs_sin_neg hsin, hexp]; push_cast; ring
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpref : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * s2p = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1; have hs_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
    calc (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi)
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi) := by
          rw [Real.mul_self_sqrt h2pi_pos.le]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by field_simp [hs_ne]
  have hintegrand : (fun ζ : ℝ ↦ H ζ * (s2p / ((|ξ| : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) * fourierSymm ψ (ζ / ξ))) =
      fun ζ : ℝ ↦ s2p * Complex.exp (-Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) *
        (fourierSymm F (ζ + frftCsc α * ξ) *
          Complex.exp (Complex.I * (t : ℂ) * ((ζ + frftCsc α * ξ : ℝ) : ℂ)) *
          (fourierSymm ψ ((ζ + frftCsc α * ξ) / ξ - frftCsc α) *
            star (fourierSymm g ((ζ + frftCsc α * ξ) / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))) := by
    ext ζ
    have hexp_t : Complex.exp (Complex.I * (t : ℂ) * (ζ : ℂ)) =
        Complex.exp (-Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * ((ζ + frftCsc α * ξ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [H]; rw [show (ζ + frftCsc α * ξ) / ξ - frftCsc α = ζ / ξ by field_simp [hξ]; ring,
      hexp_t]; ring
  rw [← mul_assoc, hkernel_prod, hintegrand, integral_const_mul, integral_add_right_eq_self
    (fun u : ℝ ↦ fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
      (fourierSymm ψ (u / ξ - frftCsc α) *
        star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))) (frftCsc α * ξ)]
  have hexp_cancel : Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ) +
      -Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
  set J := ∫ u : ℝ, fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
    (fourierSymm ψ (u / ξ - frftCsc α) *
      star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))
  calc (((2 * Real.pi : ℝ) : ℂ)⁻¹ * chirpFun (-frftCot α) t *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))) *
        (s2p * Complex.exp (-Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) * J)
      = (((2 * Real.pi : ℝ) : ℂ)⁻¹ * s2p) * chirpFun (-frftCot α) t *
          (Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))) * J := by ring
    _ = _ := by rw [hpref, hexp_cancel, mul_one]

/-- **Iterated FRST reconstruction formula** (`\eqref{reconstructionf}`) for integrable functions
`f : ℝ → ℂ` whose chirp-modulated transform `F(s) = f(s) exp(i cot(α) s² / 2)` has `F, ℱ F ∈ L¹`
and which is continuous at `t`. -/
theorem frst_reconstruction_iterated_integrable {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} {t : ℝ}
    (hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume)
    (hF_int : Integrable (fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s)) volume)
    (hf_cont : ContinuousAt f t)
    (hadm : Integrable (fun w : ℝ ↦
      fourierSymm ψ (frftCsc α * (w - 1)) *
        star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)) volume) :
    ((|Real.sin α| : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ x : ℝ, frstFun α g f x ξ * ψ (ξ * (t - x)) * frftKernel (-α) t ξ =
      frstAdmissibilityConst g ψ (frftCsc α) * f t := by
  let F : ℝ → ℂ := fun s ↦ f s * chirpFun (frftCot α) s
  let h : ℝ → ℂ := fun w ↦
    fourierSymm ψ (frftCsc α * (w - 1)) *
      star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)
  let K : ℝ → ℝ → ℂ := fun ξ u ↦
    if ξ = 0 then 0
    else fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
      (fourierSymm ψ (u / ξ - frftCsc α) *
        star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))
  have hc₂ : frftCsc α ≠ 0 := frftCsc_ne_zero hsin
  have hcomp : ({0} : Set ℝ)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have h_ae : (fun ξ : ℝ ↦ ((|Real.sin α| : ℝ) : ℂ) *
        ∫ x : ℝ, frstFun α g f x ξ * ψ (ξ * (t - x)) * frftKernel (-α) t ξ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * chirpFun (-frftCot α) t *
        ∫ u : ℝ, K ξ u := by
    filter_upwards [hcomp] with ξ hξ
    have hξ0 : ξ ≠ 0 := by simpa using hξ
    rw [integral_frstFun_mul_synth_x hsin g ψ hf_int t hξ0]
    simp [K, F, hξ0]
  rw [← integral_const_mul, integral_congr_ae h_ae, integral_const_mul]
  have hF_cont : Continuous (fourierSymm F) := continuous_fourierSymm hf_int
  have hψ_cont : Continuous (fourierSymm ψ) := continuous_fourierSymm (ψ.integrable (μ := volume))
  have hg_cont : Continuous (fourierSymm g) := continuous_fourierSymm (g.integrable (μ := volume))
  let g0 : ℝ × ℝ → ℂ := fun p ↦
    fourierSymm F p.2 * Complex.exp (Complex.I * (t : ℂ) * (p.2 : ℂ)) *
      (fourierSymm ψ (p.2 / p.1 - frftCsc α) *
        star (fourierSymm g (p.2 / p.1 - frftCsc α)) / ((|p.1| : ℝ) : ℂ))
  have hg0_meas : Measurable g0 := by
    have hm_div : Measurable (fun p : ℝ × ℝ ↦ p.2 / p.1 - frftCsc α) :=
      (measurable_snd.div measurable_fst).sub measurable_const
    exact (((hF_cont.measurable.comp measurable_snd).mul
      (Complex.continuous_exp.comp (by fun_prop)).measurable).mul
      (((hψ_cont.measurable.comp hm_div).mul (hg_cont.star.measurable.comp hm_div)).div
      (Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp measurable_fst))))
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
    have hK_ind : (Function.uncurry K) = ({p : ℝ × ℝ | p.1 ≠ 0}).indicator g0 := by
      ext ⟨ξ, u⟩; by_cases hξ : ξ = 0 <;> simp [K, g0, hξ]
    rw [hK_ind]
    exact (hg0_meas.indicator
      (isClosed_singleton.isOpen_compl.preimage continuous_fst).measurableSet).aestronglyMeasurable
  have hK_norm_eq {u ξ : ℝ} (hu : u ≠ 0) (hξ : ξ ≠ 0) :
      ‖K ξ u‖ = ‖fourierSymm F u‖ * (|u / frftCsc α| / ξ ^ 2) * ‖h (u / frftCsc α / ξ)‖ := by
    simp only [K, hξ, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_abs, h]
    rw [show Complex.I * (t : ℂ) * (u : ℂ) = Complex.I * ((t * u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one,
      show frftCsc α * (u / frftCsc α / ξ - 1) = u / ξ - frftCsc α by field_simp [hc₂, hξ],
      abs_div (u / frftCsc α) ξ, abs_div u (frftCsc α), ← sq_abs ξ]
    field_simp [abs_ne_zero.mpr hu, abs_ne_zero.mpr hc₂, abs_ne_zero.mpr hξ]
  have hK_prod_int : Integrable (Function.uncurry K) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [hcomp] with u hu
      have hu0 : u ≠ 0 := by simpa using hu
      have ha_ne : u / frftCsc α ≠ 0 := div_ne_zero hu0 hc₂
      have hint_scale : Integrable
          (fun ξ : ℝ ↦ (|u / frftCsc α| / ξ ^ 2) * ‖h (u / frftCsc α / ξ)‖) volume := by
        have hs_meas : MeasurableSet (({0} : Set ℝ)ᶜ) :=
          (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.measurableSet
        have hcov := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hs_meas
          (fun ξ hξ ↦ by simpa [div_eq_mul_inv, mul_neg] using
            ((hasDerivAt_inv hξ).const_mul (u / frftCsc α)).hasDerivWithinAt)
          (fun x _ y _ hxy ↦ inv_injective (mul_left_cancel₀ ha_ne
            (by simpa [div_eq_mul_inv] using hxy)))
          (fun w : ℝ ↦ ‖h w‖)).mp (by
            have himg : (fun y : ℝ ↦ u * (frftCsc α)⁻¹ * y⁻¹) '' ({0} : Set ℝ)ᶜ =
                ({0} : Set ℝ)ᶜ := by
              ext w; simp only [mem_image, mem_compl_iff, mem_singleton_iff]
              exact ⟨fun ⟨x, hx, hxw⟩ ↦
                  hxw ▸ mul_ne_zero (mul_ne_zero hu0 (inv_ne_zero hc₂)) (inv_ne_zero hx),
                fun hw ↦ ⟨u * (frftCsc α)⁻¹ / w,
                  div_ne_zero (mul_ne_zero hu0 (inv_ne_zero hc₂)) hw,
                  by field_simp [hu0, hc₂, hw]⟩⟩
            rw [himg]
            exact hadm.norm.integrableOn)
        have hae_set : ({0} : Set ℝ)ᶜ =ᵐ[volume] (univ : Set ℝ) := by rw [ae_eq_set]; simp
        exact integrableOn_univ.mp ((integrableOn_congr_set_ae hae_set).mp (hcov.congr_fun
          (fun ξ _ ↦ by
            dsimp only
            rw [abs_neg, abs_mul (u * (frftCsc α)⁻¹), abs_inv, abs_of_nonneg (sq_nonneg ξ),
              smul_eq_mul]
            simp_rw [div_eq_mul_inv])
          hs_meas))
      have hm_u : AEStronglyMeasurable (fun ξ : ℝ ↦ K ξ u) volume := by
        have hm1 : Measurable (fun ξ : ℝ ↦ u / ξ - frftCsc α) :=
          ((measurable_const : Measurable fun _ : ℝ ↦ u).div measurable_id).sub measurable_const
        have hm_fn : Measurable (fun ξ : ℝ ↦ fourierSymm F u *
            Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * (fourierSymm ψ (u / ξ - frftCsc α) *
              star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))) :=
          measurable_const.mul (((hψ_cont.measurable.comp hm1).mul
            (hg_cont.star.measurable.comp hm1)).div
            (Complex.continuous_ofReal.measurable.comp
              (continuous_abs : Continuous fun x : ℝ ↦ |x|).measurable))
        rw [show (fun ξ : ℝ ↦ K ξ u) = ({0} : Set ℝ)ᶜ.indicator (fun ξ : ℝ ↦
            fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
              (fourierSymm ψ (u / ξ - frftCsc α) *
                star (fourierSymm g (u / ξ - frftCsc α)) / ((|ξ| : ℝ) : ℂ))) from by
          ext ξ; by_cases hξ : ξ = 0 <;> simp [K, hξ]]
        exact (hm_fn.indicator isClosed_singleton.isOpen_compl.measurableSet).aestronglyMeasurable
      refine (hint_scale.const_mul ‖fourierSymm F u‖).mono' hm_u ?_
      filter_upwards [hcomp] with ξ hξ
      change ‖K ξ u‖ ≤ _; rw [hK_norm_eq hu0 (by simpa using hξ), mul_assoc]
    · have hnorm_ae : (fun u : ℝ ↦ ∫ ξ : ℝ, ‖K ξ u‖) =ᵐ[volume]
          fun u : ℝ ↦ (∫ w : ℝ, ‖h w‖) * ‖fourierSymm F u‖ := by
        filter_upwards [hcomp] with u hu
        have hu0 : u ≠ 0 := by simpa using hu
        have hae_ξ : (fun ξ : ℝ ↦ ‖K ξ u‖) =ᵐ[volume] fun ξ : ℝ ↦
            ‖fourierSymm F u‖ * ((|u / frftCsc α| / ξ ^ 2) * ‖h (u / frftCsc α / ξ)‖) := by
          filter_upwards [hcomp] with ξ hξ
          rw [hK_norm_eq hu0 (by simpa using hξ), mul_assoc]
        rw [integral_congr_ae hae_ξ, integral_const_mul,
          show (fun ξ : ℝ ↦ (|u / frftCsc α| / ξ ^ 2) * ‖h (u / frftCsc α / ξ)‖) =
            fun ξ : ℝ ↦ (|u / frftCsc α| / ξ ^ 2) • ‖h (u / frftCsc α / ξ)‖ from rfl,
          integral_scale_inv_eq (div_ne_zero hu0 hc₂) (fun w : ℝ ↦ ‖h w‖), mul_comm]
      exact (hF_int.norm.const_mul (∫ w : ℝ, ‖h w‖)).congr hnorm_ae.symm
  rw [MeasureTheory.integral_integral_swap hK_prod_int]
  have hinner_u : (fun u : ℝ ↦ ∫ ξ : ℝ, K ξ u) =ᵐ[volume]
      fun u : ℝ ↦ (fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) *
        frstAdmissibilityConst g ψ (frftCsc α) := by
    filter_upwards [hcomp] with u hu
    have hu0 : u ≠ 0 := by simpa using hu
    have hae_ξ : (fun ξ : ℝ ↦ K ξ u) =ᵐ[volume] fun ξ : ℝ ↦
        (fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) *
          (((|u / frftCsc α| / ξ ^ 2 : ℝ) : ℂ) * h (u / frftCsc α / ξ)) := by
      filter_upwards [hcomp] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      simp only [K, hξ0, ↓reduceIte, h]; congr 1
      rw [show frftCsc α * (u / frftCsc α / ξ - 1) = u / ξ - frftCsc α by field_simp [hc₂, hξ0],
        abs_div (u / frftCsc α) ξ, abs_div u (frftCsc α)]
      push_cast
      have hξ2C : (ξ : ℂ) ^ 2 = ((|ξ| : ℝ) : ℂ) * ((|ξ| : ℝ) : ℂ) := by
        norm_cast; rw [← sq, sq_abs]
      rw [hξ2C]; field_simp [Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hu0),
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hc₂),
        Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hξ0)]
    rw [integral_congr_ae hae_ξ, integral_const_mul]; congr 1
    rw [show (fun ξ : ℝ ↦ (((|u / frftCsc α| / ξ ^ 2 : ℝ) : ℂ) * h (u / frftCsc α / ξ))) =
        fun ξ : ℝ ↦ (|u / frftCsc α| / ξ ^ 2) • h (u / frftCsc α / ξ) from by
      ext ξ; simp [Complex.real_smul],
      integral_scale_inv_eq (div_ne_zero hu0 hc₂) h, frstAdmissibilityConst_def]
  rw [integral_congr_ae hinner_u, integral_mul_const]
  have hinv_F : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ u : ℝ, fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) = F t := by
    rw [← fourierSymmInv_def]
    exact fourierSymmInv_fourierSymm_eq hf_int hF_int
      (hf_cont.mul ((hasTemperateGrowth_chirpFun (frftCot α)).1.continuous.continuousAt))
  calc ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * chirpFun (-frftCot α) t *
        ((∫ u : ℝ, fourierSymm F u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) *
          frstAdmissibilityConst g ψ (frftCsc α))
      = frstAdmissibilityConst g ψ (frftCsc α) * chirpFun (-frftCot α) t * F t := by
        rw [← hinv_F]; ring
    _ = frstAdmissibilityConst g ψ (frftCsc α) * f t := by
        dsimp [F]; rw [mul_assoc, mul_left_comm (chirpFun (-frftCot α) t),
          mul_comm (chirpFun (-frftCot α) t), chirpFun_mul_chirpFun_neg, mul_one]

/-- **Iterated FRST reconstruction formula** (`\eqref{reconstructionf}`) for `f g ψ : 𝓢(ℝ, ℂ)`. -/
theorem frst_reconstruction_iterated_schwartz {α : ℝ} (hsin : Real.sin α ≠ 0)
    (f g ψ : 𝓢(ℝ, ℂ)) (t : ℝ)
    (hadm : Integrable (fun w : ℝ ↦
      fourierSymm ψ (frftCsc α * (w - 1)) *
        star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)) volume) :
    ((|Real.sin α| : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ x : ℝ, frstFun α g f x ξ * ψ (ξ * (t - x)) * frftKernel (-α) t ξ =
      frstAdmissibilityConst g ψ (frftCsc α) * f t := by
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  have hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume :=
    (F.integrable (μ := volume)).congr (.of_forall fun s ↦ by simp [F, chirpCLM_apply, mul_comm])
  have hF_int : Integrable (fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s)) volume := by
    rw [show fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) =
        fun w ↦ fourierSymmCLM F w by
      ext w; rw [fourierSymmCLM_apply, fourierSymm_def, fourierSymm_def]; congr 1
      exact integral_congr_ae (.of_forall fun s ↦ by simp [F, chirpCLM_apply, mul_comm])]
    exact (fourierSymmCLM F).integrable (μ := volume)
  exact frst_reconstruction_iterated_integrable hsin g ψ hf_int hF_int
    f.continuous.continuousAt hadm

/-- **2D product FRST reconstruction formula** (`\eqref{reconstructionf}`) via `frstSynthFun`,
assuming joint `ℝ × ℝ` integrability of the synthesis integrand. -/
theorem frst_reconstruction_integrable_of_integrable {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} {t : ℝ}
    (hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume)
    (hF_int : Integrable (fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s)) volume)
    (hf_cont : ContinuousAt f t)
    (hadm : Integrable (fun w : ℝ ↦
      fourierSymm ψ (frftCsc α * (w - 1)) *
        star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)) volume)
    (h2d : Integrable (fun p : ℝ × ℝ ↦
      frstFun α g f p.1 p.2 * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2) volume) :
    frstSynthFun α ψ (fun p ↦ frstFun α g f p.1 p.2) t =
      frstAdmissibilityConst g ψ (frftCsc α) * f t := by
  rw [frstSynthFun_def, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integral_prod_symm _ h2d]
  exact frst_reconstruction_iterated_integrable hsin g ψ hf_int hF_int hf_cont hadm

private theorem norm_sub_point_le_of_schwartz (h : 𝓢(ℝ, ℂ)) {c : ℝ} (hc : h c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, ‖h y‖ ≤ C * |y - c| := by
  refine ⟨SchwartzMap.seminorm ℂ 0 1 h, apply_nonneg _ _, fun y ↦ ?_⟩
  have hmvt := (convex_Icc (min c y) (max c y)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiableAt)
    (fun z _ ↦ by
      rw [← norm_deriv_eq_norm_fderiv, ← iteratedDeriv_one]
      simpa using h.le_seminorm' ℂ 0 1 z)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  rwa [hc, sub_zero, Real.norm_eq_abs] at hmvt

private theorem integrable_admissibility_of_fourierSymm_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) (hg0 : fourierSymm g (-frftCsc α) = 0) :
    Integrable (fun w : ℝ ↦
      fourierSymm ψ (frftCsc α * (w - 1)) *
        star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)) volume := by
  have hc₂ : frftCsc α ≠ 0 := frftCsc_ne_zero hsin
  let gh : 𝓢(ℝ, ℂ) := fourierSymmCLM g
  let ψhat : 𝓢(ℝ, ℂ) := fourierSymmCLM ψ
  obtain ⟨C₁, hC₁, hmv⟩ := norm_sub_point_le_of_schwartz gh
    (by simpa [gh, fourierSymmCLM_apply] using hg0)
  have hint_sub : Integrable (fun η : ℝ ↦ ‖fourierSymm g η‖ / |η + frftCsc α|) volume := by
    have htail : Integrable (fun η : ℝ ↦ ‖gh η‖) volume := (gh.integrable (μ := volume)).norm
    have hbox : Integrable (fun η : ℝ ↦ if |η + frftCsc α| ≤ 1 then C₁ else ‖gh η‖) volume := by
      have hiff (η : ℝ) :
          |η + frftCsc α| ≤ 1 ↔ η ∈ Icc (-frftCsc α - 1) (-frftCsc α + 1) := by
        rw [show η + frftCsc α = η - (-frftCsc α) by ring, abs_sub_le_iff, mem_Icc]
        exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
      rw [show (fun η : ℝ ↦ if |η + frftCsc α| ≤ 1 then C₁ else ‖gh η‖) =
          (Icc (-frftCsc α - 1) (-frftCsc α + 1)).indicator (fun _ ↦ C₁) +
            (fun η : ℝ ↦ if |η + frftCsc α| ≤ 1 then 0 else ‖gh η‖) from by
        ext η; rw [Pi.add_apply]; by_cases h : |η + frftCsc α| ≤ 1
        · simp [h, (hiff η).mp h]
        · simp [h, show η ∉ Icc (-frftCsc α - 1) (-frftCsc α + 1)
            from fun hm ↦ h ((hiff η).mpr hm)]]
      exact ((integrableOn_const (s := Icc (-frftCsc α - 1) (-frftCsc α + 1)) (C := C₁)
        isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc).add
        (htail.mono' (Measurable.aestronglyMeasurable (Measurable.ite
          (measurableSet_le (continuous_abs.comp (continuous_id.add continuous_const)).measurable
            measurable_const) measurable_const gh.continuous.norm.measurable))
          (.of_forall fun η ↦ by by_cases h : |η + frftCsc α| ≤ 1 <;> simp [h]))
    refine hbox.mono' ?_ (.of_forall fun η ↦ ?_)
    · rw [show (fun η : ℝ ↦ ‖fourierSymm g η‖ / |η + frftCsc α|) =
        fun η ↦ ‖gh η‖ / |η + frftCsc α| from funext fun _ ↦ by simp [gh]]
      exact (gh.continuous.norm.measurable.div
        (continuous_abs.comp (continuous_id.add continuous_const)).measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _)),
        show ‖fourierSymm g η‖ = ‖gh η‖ by simp [gh]]
      by_cases h1 : |η + frftCsc α| ≤ 1
      · simp only [h1, ↓reduceIte]
        by_cases h0 : η = -frftCsc α
        · subst h0; simp [hC₁]
        · exact (div_le_iff₀ (abs_pos.mpr (by intro h; apply h0; linarith))).mpr
            (by simpa [sub_neg_eq_add] using hmv η)
      · simp only [h1, ↓reduceIte]
        exact div_le_self (norm_nonneg _) (lt_of_not_ge h1).le
  have hint_g :
      Integrable (fun w : ℝ ↦ ‖fourierSymm g (frftCsc α * (w - 1))‖ / |w|) volume := by
    rw [show (fun w : ℝ ↦ ‖fourierSymm g (frftCsc α * (w - 1))‖ / |w|) =
        fun w : ℝ ↦ |frftCsc α| * (‖fourierSymm g (frftCsc α * w - frftCsc α)‖ /
          |frftCsc α * w - frftCsc α + frftCsc α|) from by
      ext w; rw [show frftCsc α * (w - 1) = frftCsc α * w - frftCsc α by ring,
        sub_add_cancel, abs_mul]; field_simp [abs_ne_zero.mpr hc₂]]
    exact ((hint_sub.comp_sub_right (frftCsc α)).comp_mul_left' hc₂).const_mul _
  have hmeas : AEStronglyMeasurable (fun w : ℝ ↦
      fourierSymm ψ (frftCsc α * (w - 1)) *
        star (fourierSymm g (frftCsc α * (w - 1))) / ((|w| : ℝ) : ℂ)) volume :=
    (((continuous_fourierSymm (ψ.integrable (μ := volume))).comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
      ((continuous_fourierSymm (g.integrable (μ := volume))).star.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).measurable.div
      (Complex.continuous_ofReal.measurable.comp continuous_abs.measurable) |>.aestronglyMeasurable
  refine (hint_g.const_mul (SchwartzMap.seminorm ℂ 0 0 ψhat)).mono' hmeas (.of_forall fun w ↦ ?_)
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_abs, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by simpa [ψhat] using ψhat.norm_le_seminorm ℂ _) (norm_nonneg _))
    (abs_nonneg _)

/-- **2D product FRST reconstruction formula** (`\eqref{reconstructionf}`) for integrable `f`
assuming the analyzing window satisfies `fourierSymm g (-frftCsc α) = 0` and first-moment
integrability `hF_mom` of `fourierSymm (f * chirpFun (frftCot α))`. -/
theorem frst_reconstruction_integrable {α : ℝ} (hsin : Real.sin α ≠ 0)
    (g ψ : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ} {t : ℝ}
    (hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume)
    (hF_int : Integrable (fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s)) volume)
    (hF_mom : Integrable (fun w : ℝ ↦
      |w| * ‖fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) w‖) volume)
    (hf_cont : ContinuousAt f t)
    (hg0 : fourierSymm g (-frftCsc α) = 0) :
    frstSynthFun α ψ (fun p ↦ frstFun α g f p.1 p.2) t =
      frstAdmissibilityConst g ψ (frftCsc α) * f t := by
  have hadm := integrable_admissibility_of_fourierSymm_zero hsin g ψ hg0
  let F : ℝ → ℂ := fun s ↦ f s * chirpFun (frftCot α) s
  have hf_meas : AEStronglyMeasurable f volume := by
    rw [show f = fun s ↦ F s * chirpFun (-frftCot α) s from by
      ext s; dsimp [F]; rw [mul_assoc, chirpFun_mul_chirpFun_neg, mul_one]]
    exact hf_int.aestronglyMeasurable.mul
      (hasTemperateGrowth_chirpFun (-frftCot α)).1.continuous.aestronglyMeasurable
  have hf_norm_int : Integrable (fun s : ℝ ↦ ‖f s‖) volume := by
    rw [show (fun s ↦ ‖f s‖) = fun s ↦ ‖F s‖ from by ext s; simp [F, norm_chirpFun]]
    exact hf_int.norm
  have hker_le (x ξ s : ℝ) :
      ‖frstKernel α g x ξ s‖ ≤ |ξ| * SchwartzMap.seminorm ℂ 0 0 g * ‖frftConst α‖ := by
    rw [frstKernel_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      norm_star, norm_frftKernel_eq]
    have := g.norm_le_seminorm ℂ (ξ * (s - x)); gcongr
  have hcont_ker : ∀ p : ℝ × ℝ, Continuous (frstKernel α g p.1 p.2) := fun p ↦ by
    have hfun : frstKernel α g p.1 p.2 = fun s : ℝ ↦
        ((|p.2| : ℝ) : ℂ) * star (g (p.2 * (s - p.1))) * frftKernel α s p.2 :=
      funext (frstKernel_def α g p.1 p.2)
    rw [hfun]; simp_rw [frftKernel_def]; fun_prop
  have hcont_ker_p : ∀ s : ℝ, Continuous (fun p : ℝ × ℝ ↦ frstKernel α g p.1 p.2 s) := fun s ↦ by
    have hfun : (fun p : ℝ × ℝ ↦ frstKernel α g p.1 p.2 s) = fun p : ℝ × ℝ ↦
        ((|p.2| : ℝ) : ℂ) * star (g (p.2 * (s - p.1))) * frftKernel α s p.2 :=
      funext fun p ↦ frstKernel_def α g p.1 p.2 s
    rw [hfun]; simp_rw [frftKernel_def]; fun_prop
  have hfrst_cont : Continuous (fun p : ℝ × ℝ ↦ frstFun α g f p.1 p.2) := by
    rw [continuous_iff_continuousAt]; intro p₀; simp_rw [frstFun_def]
    refine continuousAt_of_dominated
      (F := fun (p : ℝ × ℝ) (s : ℝ) ↦ f s * frstKernel α g p.1 p.2 s)
      (bound := fun s : ℝ ↦ (|p₀.2| + 1) * SchwartzMap.seminorm ℂ 0 0 g * ‖frftConst α‖ * ‖f s‖)
      (.of_forall fun p ↦ hf_meas.mul (hcont_ker p).aestronglyMeasurable)
      ?_ (hf_norm_int.const_mul _) (.of_forall fun s ↦
        (continuous_const.mul (hcont_ker_p s)).continuousAt)
    filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    refine .of_forall fun s ↦ ?_
    have hp2 : |p.2| ≤ |p₀.2| + 1 := by
      have h0 : |p.2 - p₀.2| ≤ 1 := by
        simpa [Real.dist_eq] using (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans
          (Metric.mem_ball.mp hp).le
      linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]
    rw [norm_mul, mul_comm ‖f s‖]
    exact mul_le_mul_of_nonneg_right ((hker_le p.1 p.2 s).trans (by gcongr)) (norm_nonneg _)
  let Φ : ℝ × ℝ → ℂ := fun p ↦ frstFun α g f p.1 p.2 * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2
  have hΦ_cont : Continuous Φ :=
    (hfrst_cont.mul
      (ψ.continuous.comp (continuous_snd.mul (continuous_const.sub continuous_fst)))).mul
      ((continuous_frftKernel_t (-α) t).comp continuous_snd)
  obtain ⟨C₁, hC₁0, hmv⟩ := norm_sub_point_le_of_schwartz (fourierSymmCLM g)
    (by simpa [fourierSymmCLM_apply] using hg0)
  let A : ℝ := ‖frftConst (-α)‖ * ‖frftConst α‖ * SchwartzMap.seminorm ℂ 0 0 ψ *
    (∫ s : ℝ, ‖f s‖) * ∫ u : ℝ, ‖g u‖
  let B : ℝ := ‖frftConst (-α)‖ * ‖frftConst α‖ * C₁ * (∫ w : ℝ, |w| * ‖fourierSymm F w‖) *
    ∫ u : ℝ, ‖ψ u‖
  have hae0 : ({0} : Set ℝ)ᶜ ∈ ae volume :=
    mem_ae_iff.mpr (by rw [compl_compl]; exact measure_singleton 0)
  have h2d : Integrable Φ volume := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integrable_prod_iff' hΦ_cont.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae0] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      have hfrst_bd (x : ℝ) : ‖frstFun α g f x ξ‖ ≤
          |ξ| * SchwartzMap.seminorm ℂ 0 0 g * ‖frftConst α‖ * ∫ s : ℝ, ‖f s‖ := by
        rw [frstFun_def]; refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hf_norm_int.const_mul _) (.of_forall fun s ↦ ?_)
        dsimp only; rw [norm_mul, mul_comm ‖f s‖]
        exact mul_le_mul_of_nonneg_right (hker_le x ξ s) (norm_nonneg _)
      refine ((integrable_dilate_sub ψ t hξ0).norm.const_mul
        ((|ξ| * SchwartzMap.seminorm ℂ 0 0 g * ‖frftConst α‖ * ∫ s : ℝ, ‖f s‖) *
          ‖frftConst (-α)‖)).mono'
        (hΦ_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      dsimp [Φ]; rw [norm_mul, norm_mul, norm_frftKernel_eq, mul_right_comm ‖frstFun α g f x ξ‖]
      gcongr; exact hfrst_bd x
    · refine (integrable_inv_one_add_sq.const_mul (2 * A + 2 * B)).mono'
        hΦ_cont.aestronglyMeasurable.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [hae0] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      by_cases hle1 : |ξ| ≤ 1
      · have hprod_gs : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * (|ξ| * ‖g (ξ * (p.2 - p.1))‖))
            (volume.prod volume) := by
          have hmeas_gs : AEStronglyMeasurable
              (fun p : ℝ × ℝ ↦ ‖f p.2‖ * (|ξ| * ‖g (ξ * (p.2 - p.1))‖)) (volume.prod volume) :=
            (hf_norm_int.aestronglyMeasurable.comp_snd).mul
              (Continuous.aestronglyMeasurable (continuous_const.mul
                (g.continuous.norm.comp
                  (continuous_const.mul (continuous_snd.sub continuous_fst)))))
          rw [MeasureTheory.integrable_prod_iff' hmeas_gs]
          refine ⟨.of_forall fun s ↦ (((integrable_dilate_sub g s hξ0).norm).const_mul
              (‖f s‖ * |ξ|)).congr (.of_forall fun x ↦ by ring), ?_⟩
          have heq_s : (fun s : ℝ ↦ ∫ x : ℝ, ‖‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖)‖) =
              fun s : ℝ ↦ (∫ u : ℝ, ‖g u‖) * ‖f s‖ := by
            ext s
            rw [show (fun x : ℝ ↦ ‖‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖)‖) =
              fun x : ℝ ↦ (‖f s‖ * |ξ|) * ‖g (ξ * (s - x))‖ from by
                ext x; rw [Real.norm_of_nonneg (by positivity)]; ring,
              integral_const_mul, integral_norm_dilate_sub g s ξ, mul_assoc, ← mul_assoc |ξ|,
              mul_inv_cancel₀ (abs_ne_zero.mpr hξ0), one_mul, mul_comm]
          rw [heq_s]; exact hf_norm_int.const_mul _
        have h_int_A : ∫ x : ℝ, ‖Φ (x, ξ)‖ ≤ A := by
          have hinner_int (x : ℝ) :
              Integrable (fun s : ℝ ↦ ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖)) volume :=
            (hf_norm_int.const_mul (|ξ| * SchwartzMap.seminorm ℂ 0 0 g)).mono'
              (hf_norm_int.aestronglyMeasurable.mul
                (Continuous.aestronglyMeasurable (by fun_prop)))
              (.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (by positivity), mul_comm (|ξ| * _)]
                gcongr; exact g.norm_le_seminorm ℂ _)
          refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((hprod_gs.integral_prod_left.const_mul (‖frftConst (-α)‖ * ‖frftConst α‖ *
              SchwartzMap.seminorm ℂ 0 0 ψ)))
            (.of_forall fun x ↦ ?_)).trans_eq ?_
          · dsimp [Φ]; rw [norm_mul, norm_mul, norm_frftKernel_eq]
            have hfr : ‖frstFun α g f x ξ‖ ≤
                ‖frftConst α‖ * ∫ s : ℝ, ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖) := by
              rw [frstFun_def]; refine (norm_integral_le_integral_norm _).trans ?_
              rw [← integral_const_mul]
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                ((hinner_int x).const_mul _) (.of_forall fun s ↦ ?_)
              dsimp only; rw [norm_mul, frstKernel_def, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_abs, norm_star, norm_frftKernel_eq]
              ring_nf; rfl
            have hψ_le := ψ.norm_le_seminorm ℂ (ξ * (t - x))
            calc ‖frstFun α g f x ξ‖ * ‖ψ (ξ * (t - x))‖ * ‖frftConst (-α)‖
                ≤ (‖frftConst α‖ * ∫ s : ℝ, ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖)) *
                    SchwartzMap.seminorm ℂ 0 0 ψ * ‖frftConst (-α)‖ := by gcongr
              _ = (‖frftConst (-α)‖ * ‖frftConst α‖ * SchwartzMap.seminorm ℂ 0 0 ψ) *
                    ∫ s : ℝ, ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖) := by ring
          · rw [integral_const_mul,
              MeasureTheory.integral_integral_swap
                (f := fun x s ↦ ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖)) hprod_gs]
            have hinner_s (s : ℝ) : ∫ x : ℝ, ‖f s‖ * (|ξ| * ‖g (ξ * (s - x))‖) =
                ‖f s‖ * ∫ u : ℝ, ‖g u‖ := by
              rw [integral_const_mul, integral_const_mul, integral_norm_dilate_sub g s ξ,
                mul_inv_cancel_left₀ (abs_ne_zero.mpr hξ0)]
            simp_rw [hinner_s, integral_mul_const]; dsimp [A]; ring
        have h12 : (1 : ℝ) ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div (by positivity)]
          have : ξ ^ 2 ≤ 1 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
          linarith
        have hA0 : 0 ≤ A := by positivity
        have hB0 : 0 ≤ B := by positivity
        calc ∫ x : ℝ, ‖Φ (x, ξ)‖ ≤ A * 1 := by simpa using h_int_A
          _ ≤ A * (2 * (1 + ξ ^ 2)⁻¹) := by gcongr
          _ ≤ (2 * A + 2 * B) * (1 + ξ ^ 2)⁻¹ := by
              nlinarith [inv_pos.mpr (by positivity : 0 < 1 + ξ ^ 2)]
      · have hgt1 : 1 < |ξ| := lt_of_not_ge hle1
        have hfrst_fourier (x : ℝ) : ‖frstFun α g f x ξ‖ ≤
            (‖frftConst α‖ * C₁ * ∫ w : ℝ, |w| * ‖fourierSymm F w‖) / |ξ| := by
          rw [frstFun_eq_integral_fourier g hf_int x hξ0, norm_mul, norm_mul,
            show Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2 =
              Complex.I * ((frftCot α * ξ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal, mul_one]
          have hrew_int : (∫ ζ : ℝ, fourierSymm F (ζ + frftCsc α * ξ) *
                star (fourierSymm g (ζ / ξ)) * Complex.exp (Complex.I * (x : ℂ) * (ζ : ℂ))) =
              ∫ w : ℝ, fourierSymm F w * star (fourierSymm g (w / ξ - frftCsc α)) *
                Complex.exp (Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ)) := by
            rw [← integral_add_right_eq_self (fun w : ℝ ↦
              fourierSymm F w * star (fourierSymm g (w / ξ - frftCsc α)) *
                Complex.exp (Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ)))
              (frftCsc α * ξ)]
            refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
            dsimp only
            rw [show (ζ + frftCsc α * ξ) / ξ - frftCsc α = ζ / ξ by field_simp [hξ0]; ring,
              add_sub_cancel_right]
          rw [hrew_int]
          have hpt (w : ℝ) :
              ‖fourierSymm F w * star (fourierSymm g (w / ξ - frftCsc α)) *
                  Complex.exp (Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ))‖ ≤
                (C₁ / |ξ|) * (|w| * ‖fourierSymm F w‖) := by
            rw [norm_mul, norm_mul, norm_star,
              show Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ) =
                Complex.I * ((x * (w - frftCsc α * ξ) : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_exp_I_mul_ofReal, mul_one]
            have hmv_w := hmv (w / ξ - frftCsc α)
            rw [fourierSymmCLM_apply, show (w / ξ - frftCsc α) - -frftCsc α = w / ξ by ring,
              abs_div] at hmv_w
            calc ‖fourierSymm F w‖ * ‖fourierSymm g (w / ξ - frftCsc α)‖
                ≤ ‖fourierSymm F w‖ * (C₁ * (|w| / |ξ|)) := by gcongr
              _ = (C₁ / |ξ|) * (|w| * ‖fourierSymm F w‖) := by ring
          calc ‖frftConst α‖ *
                ‖∫ w : ℝ, fourierSymm F w * star (fourierSymm g (w / ξ - frftCsc α)) *
                  Complex.exp (Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ))‖
              ≤ ‖frftConst α‖ *
                  ∫ w : ℝ, ‖fourierSymm F w * star (fourierSymm g (w / ξ - frftCsc α)) *
                    Complex.exp (Complex.I * (x : ℂ) * ((w - frftCsc α * ξ : ℝ) : ℂ))‖ :=
                mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
            _ ≤ ‖frftConst α‖ * ∫ w : ℝ, (C₁ / |ξ|) * (|w| * ‖fourierSymm F w‖) :=
                mul_le_mul_of_nonneg_left
                  (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                    (hF_mom.const_mul (C₁ / |ξ|)) (.of_forall hpt))
                  (norm_nonneg _)
            _ = _ := by rw [integral_const_mul]; ring
        have h_int_B : ∫ x : ℝ, ‖Φ (x, ξ)‖ ≤ B / ξ ^ 2 := by
          let K_B : ℝ := ((‖frftConst α‖ * C₁ * ∫ w : ℝ, |w| * ‖fourierSymm F w‖) / |ξ|) *
            ‖frftConst (-α)‖
          refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_dilate_sub ψ t hξ0).norm.const_mul K_B) (.of_forall fun x ↦ ?_)).trans_eq
            ?_
          · dsimp [Φ]
            rw [norm_mul, norm_mul, norm_frftKernel_eq, mul_right_comm ‖frstFun α g f x ξ‖]
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfrst_fourier x)
              (norm_nonneg _)) (norm_nonneg _)).trans_eq (by dsimp [K_B])
          · rw [integral_const_mul, integral_norm_dilate_sub ψ t ξ, ← sq_abs ξ]
            dsimp [K_B, B]; ring
        have h12 : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
          rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero hξ0) (by positivity)]
          have : 1 ≤ ξ ^ 2 := by rw [← sq_abs ξ]; nlinarith [abs_nonneg ξ]
          linarith
        have hA0 : 0 ≤ A := by positivity
        have hB0 : 0 ≤ B := by positivity
        calc ∫ x : ℝ, ‖Φ (x, ξ)‖ ≤ B * (ξ ^ 2)⁻¹ := by simpa [div_eq_mul_inv] using h_int_B
          _ ≤ B * (2 * (1 + ξ ^ 2)⁻¹) := by gcongr
          _ ≤ (2 * A + 2 * B) * (1 + ξ ^ 2)⁻¹ := by
              nlinarith [inv_pos.mpr (by positivity : 0 < 1 + ξ ^ 2)]
  exact frst_reconstruction_integrable_of_integrable hsin g ψ hf_int hF_int hf_cont hadm h2d

/-- **2D product FRST reconstruction formula** (`\eqref{reconstructionf}`) for `f g ψ : 𝓢(ℝ, ℂ)`
assuming `fourierSymm g (-frftCsc α) = 0`. -/
theorem frst_reconstruction_schwartz {α : ℝ} (hsin : Real.sin α ≠ 0)
    (f g ψ : 𝓢(ℝ, ℂ)) (t : ℝ) (hg0 : fourierSymm g (-frftCsc α) = 0) :
    frstSynthFun α ψ (fun p ↦ frstFun α g f p.1 p.2) t =
      frstAdmissibilityConst g ψ (frftCsc α) * f t := by
  let F : 𝓢(ℝ, ℂ) := chirpCLM (frftCot α) f
  have hf_int : Integrable (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) volume :=
    (F.integrable (μ := volume)).congr (.of_forall fun s ↦ by simp [F, chirpCLM_apply, mul_comm])
  have hF_eq : fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) =
      fun w : ℝ ↦ fourierSymmCLM F w := by
    ext w; rw [fourierSymmCLM_apply, fourierSymm_def, fourierSymm_def]; congr 1
    exact integral_congr_ae (.of_forall fun s ↦ by simp [F, chirpCLM_apply, mul_comm])
  have hF_int : Integrable (fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s)) volume := by
    rw [hF_eq]; exact (fourierSymmCLM F).integrable (μ := volume)
  have hF_mom : Integrable (fun w : ℝ ↦
      |w| * ‖fourierSymm (fun s : ℝ ↦ f s * chirpFun (frftCot α) s) w‖) volume := by
    rw [hF_eq]; simpa [Real.norm_eq_abs] using (fourierSymmCLM F).integrable_pow_mul volume 1
  exact frst_reconstruction_integrable hsin g ψ hf_int hF_int hF_mom f.continuous.continuousAt hg0

end Papers.arxiv_2509_17909
