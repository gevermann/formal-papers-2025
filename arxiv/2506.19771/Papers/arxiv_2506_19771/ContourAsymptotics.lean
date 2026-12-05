/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.ThermodynamicCharges
public import PaperLib.Analysis.Complex.StripResidue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex Strip-Contour Asymptotics for Cutoff-Cosh Fredholm Integrals

This module develops the general Fourier-inversion and complex strip-contour residue machinery
evaluating `∫ x, cutoffCosh Λ x * f x` as `Λ → +∞` for even `L¹(ℝ)` Fredholm solutions `f` whose
Fourier transform has the meromorphic form
`N(ω) / (2 * sinh ((π - u) * ω) * cosh (u * ω))` with `π / 3 < u < π / 2`.

## Main declarations

* `Papers.arxiv_2506_19771.continuous_fredholmSolve`: continuity of `fredholmSolve u F` for
  continuous integrable sources `F`.
* `Papers.arxiv_2506_19771.integral_cutoffCosh_mul_eq_fourier`: Plancherel/Fubini pairing
  converting `∫ x, cutoffCosh Λ x * f x` into `(2π)⁻¹ ∫ ω, ctildeExact Λ ω * g ω`.
* `Papers.arxiv_2506_19771.stripContour_cutoffCosh_bound`,
  `Papers.arxiv_2506_19771.stripContour_cutoffCosh_bound_real`: explicit
  `O(e^{-Λ} + e^{Λ(1 - η)})` bounds extracting the `ω = i` UV residue and `ω = iγ`
  soliton-mass residue.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology TauCeti.Contour
open scoped FourierTransform Convolution

namespace Papers.arxiv_2506_19771

private lemma norm_cexp_I_mul_CA (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (y : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma norm_cexp_neg_I_mul_CA (x y : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
  simpa [neg_mul, mul_neg] using norm_cexp_I_mul_CA x (-y)

private lemma one_le_norm_one_add_I_mul_CA (y : ℝ) : 1 ≤ ‖1 + Complex.I * (y : ℂ)‖ := by
  rw [show 1 + Complex.I * (y : ℂ) = (1 : ℝ) + (y : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_add_mul_I]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y])

private lemma one_add_I_mul_ne_zero_CA (y : ℝ) : 1 + Complex.I * (y : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

private lemma re_one_add_I_mul_CA (x y : ℝ) :
    (1 + Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)).re = 1 - y := by
  simp [Complex.mul_re]; ring

private lemma im_one_add_I_mul_CA (x y : ℝ) :
    (1 + Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)).im = x := by
  simp [Complex.mul_im]

private lemma re_mul_one_add_I_mul_CA (Λ x y : ℝ) :
    ((Λ : ℂ) * (1 + Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I))).re = Λ * (1 - y) := by
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im]
  ring

/-- Continuity of `fredholmSolve u F` whenever `F` is continuous and integrable on `ℝ`. -/
theorem continuous_fredholmSolve {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_int : Integrable F) :
    Continuous (fredholmSolve u F) := by
  have hconv_eq : (fun x : ℝ ↦
      (Fourier.hyperbolicResolventKernel u ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x) =
      fun x : ℝ ↦ ∫ y : ℝ, Fourier.hyperbolicResolventKernel u (x - y) * F y := by
    ext x
    simp only [MeasureTheory.convolution_mul]
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun t : ℝ ↦ Fourier.hyperbolicResolventKernel u t * F (x - t)) volume x]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
  rw [show fredholmSolve u F = fun x : ℝ ↦ (4 * Real.pi)⁻¹ * F x +
      ∫ y : ℝ, Fourier.hyperbolicResolventKernel u (x - y) * F y by
    ext x; rw [fredholmSolve_def, ← congrFun hconv_eq x]]
  refine (continuous_const.mul hF_cont).add ?_
  obtain ⟨M, δ, hM, hδ, hle⟩ := Fourier.abs_hyperbolicResolventKernel_le_exp hu0 hupi
  refine MeasureTheory.continuous_of_dominated (bound := fun y : ℝ ↦ M * ‖F y‖)
    (fun x ↦ ((Fourier.continuous_hyperbolicResolventKernel hu0 hupi).comp
      (continuous_const.sub continuous_id) |>.mul hF_cont).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_) (hF_int.norm.const_mul M)
    (Filter.Eventually.of_forall fun y ↦
      ((Fourier.continuous_hyperbolicResolventKernel hu0 hupi).comp
        (continuous_id.sub continuous_const)).mul continuous_const)
  have hexp : Real.exp (-(δ * |x - y|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (abs_nonneg _)))
  calc ‖Fourier.hyperbolicResolventKernel u (x - y) * F y‖
      = |Fourier.hyperbolicResolventKernel u (x - y)| * ‖F y‖ := by
        rw [norm_mul, Real.norm_eq_abs]
    _ ≤ (M * Real.exp (-(δ * |x - y|))) * ‖F y‖ :=
        mul_le_mul_of_nonneg_right (hle (x - y)) (norm_nonneg _)
    _ ≤ (M * 1) * ‖F y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hM.le) (norm_nonneg _)
    _ = M * ‖F y‖ := by ring

/-- Pairing `cutoffCosh Λ` with an even continuous `L¹(ℝ)` function `f` in Fourier space. -/
theorem integral_cutoffCosh_mul_eq_fourier {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_even : ∀ ω : ℝ, g (-ω) = g ω)
    (hg_eq : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) = g ω) :
    ∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ ω : ℝ, ctildeExact Λ ω * g ω := by
  have hft_cont : Continuous (fun ω : ℝ ↦
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ)) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun x : ℝ ↦ ‖f x‖)
      (fun ω ↦ (((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp).mul
        (Complex.continuous_ofReal.comp hf_cont)).aestronglyMeasurable)
      (fun ω ↦ Filter.Eventually.of_forall fun x ↦ ?_) hf_int.norm
      (Filter.Eventually.of_forall fun x ↦
        ((continuous_const.mul Complex.continuous_ofReal).cexp).mul continuous_const)
    rw [norm_mul, norm_cexp_I_mul_CA, one_mul, Complex.norm_real]
  have hg_all : ∀ ω : ℝ,
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) = g ω :=
    fun ω ↦ congrFun (hft_cont.ext_on (dense_compl_singleton (0 : ℝ)) hg_cont hg_eq) ω
  have hF_eq : 𝓕 (fun x : ℝ ↦ (f x : ℂ)) = fun ξ : ℝ ↦ g (-2 * Real.pi * ξ) := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← hg_all (-2 * Real.pi * ξ)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul]
    congr 2; push_cast; ring
  have hF_int : Integrable (𝓕 (fun x : ℝ ↦ (f x : ℂ))) := by
    rw [hF_eq, show (fun ξ : ℝ ↦ g (-2 * Real.pi * ξ)) = fun ξ : ℝ ↦ g (-(2 * Real.pi) * ξ) by
      ext ξ; ring_nf]
    exact (MeasureTheory.integrable_comp_mul_left_iff g
      (neg_ne_zero.mpr Real.two_pi_pos.ne')).mpr hg_int
  have hinv := Continuous.fourierInv_fourier_eq (Complex.continuous_ofReal.comp hf_cont)
    hf_int.ofReal hF_int
  have hfx : ∀ x : ℝ, (f x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ ω : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω := by
    intro x
    have hx0 : (𝓕⁻ (𝓕 (fun t : ℝ ↦ (f t : ℂ)))) x = (f x : ℂ) := congrFun hinv x
    rw [Real.fourierInv_eq_fourier_comp_neg, Real.fourier_real_eq_integral_exp_smul, hF_eq] at hx0
    have hsub : (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) •
        g (-2 * Real.pi * -ξ)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ ω : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω := by
      have hscale := MeasureTheory.Measure.integral_comp_mul_left (fun ω : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) (2 * Real.pi)
      rw [abs_inv, abs_of_pos Real.two_pi_pos, Complex.real_smul, Complex.ofReal_inv] at hscale
      rw [show (∫ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) •
          g (-2 * Real.pi * -ξ)) =
          ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ)) *
            g (2 * Real.pi * ξ) by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp only [smul_eq_mul, show -2 * Real.pi * -ξ = 2 * Real.pi * ξ by ring]
        congr 2; push_cast; ring, hscale, one_div]
      congr 1; push_cast; rfl
    exact hx0.symm.trans hsub
  have hprod_int : Integrable (Function.uncurry fun x ω : ℝ ↦
      (cutoffCosh Λ x : ℂ) * (Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω)) := by
    have ha : AEStronglyMeasurable (Function.uncurry fun x ω : ℝ ↦
        (cutoffCosh Λ x : ℂ) * (Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω))
        (volume.prod volume) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦ (cutoffCosh Λ p.1 : ℂ)) :=
        Measurable.comp Complex.continuous_ofReal.measurable
          ((Real.continuous_cosh.measurable.indicator measurableSet_Icc).comp measurable_fst)
      have h2 : Continuous (fun p : ℝ × ℝ ↦
          Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) * g p.2) :=
        (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)).cexp).mul
          (hg_cont.comp continuous_snd)
      exact (h1.mul h2.measurable).aestronglyMeasurable
    refine ((integrable_cutoffCosh Λ).abs.mul_prod hg_int.norm).mono ha
      (Filter.Eventually.of_forall fun ⟨x, ω⟩ ↦ ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    rw [norm_cexp_neg_I_mul_CA, one_mul]
  calc ∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)
      = ∫ x : ℝ, (1 / (2 * (Real.pi : ℂ))) *
          ((cutoffCosh Λ x : ℂ) *
            ∫ ω : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [hfx x]; ring
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ x : ℝ, (cutoffCosh Λ x : ℂ) *
          ∫ ω : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω :=
        MeasureTheory.integral_const_mul _ _
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ x : ℝ,
          ∫ ω : ℝ, (cutoffCosh Λ x : ℂ) *
            (Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) := by
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        exact (MeasureTheory.integral_const_mul _ _).symm
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ ω : ℝ,
          ∫ x : ℝ, (cutoffCosh Λ x : ℂ) *
            (Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω) := by
        congr 1
        exact MeasureTheory.integral_integral_swap hprod_int
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ ω : ℝ, ctildeExact Λ (-ω) * g ω := by
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [show (fun x : ℝ ↦ (cutoffCosh Λ x : ℂ) *
              (Complex.exp (-Complex.I * (x : ℂ) * (ω : ℂ)) * g ω)) =
            fun x : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ) * ((-ω : ℝ) : ℂ)) *
              (cutoffCosh Λ x : ℂ)) * g ω by
          ext x
          rw [Complex.ofReal_neg,
            show -Complex.I * (x : ℂ) * (ω : ℂ) = Complex.I * (x : ℂ) * -(ω : ℂ) by ring]
          ring,
          MeasureTheory.integral_mul_const (g ω) _, integral_cexp_mul_cutoffCosh hΛ (-ω)]
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ ω : ℝ, ctildeExact Λ ω * g ω := by
        congr 1
        rw [← integral_neg_eq_self (fun ω : ℝ ↦ ctildeExact Λ ω * g ω) volume]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [hg_even ω]

private lemma ctildeExact_split_CA (Λ ω : ℝ) :
    ctildeExact Λ ω =
      (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) / (2 * (1 + Complex.I * (ω : ℂ))) +
       Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) / (2 * (1 - Complex.I * (ω : ℂ)))) -
      (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) / (2 * (1 - Complex.I * (ω : ℂ))) +
       Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) / (2 * (1 + Complex.I * (ω : ℂ)))) := by
  rw [ctildeExact_def,
    show (Λ : ℂ) * (1 + Complex.I * (ω : ℂ)) = (Λ : ℂ) + Complex.I * (Λ : ℂ) * (ω : ℂ) by ring,
    show (Λ : ℂ) * (1 - Complex.I * (ω : ℂ)) = (Λ : ℂ) + (-Complex.I * (Λ : ℂ) * (ω : ℂ)) by ring,
    show -(Λ : ℂ) * (1 - Complex.I * (ω : ℂ)) = -(Λ : ℂ) + Complex.I * (Λ : ℂ) * (ω : ℂ) by ring,
    show -(Λ : ℂ) * (1 + Complex.I * (ω : ℂ)) = -(Λ : ℂ) + (-Complex.I * (Λ : ℂ) * (ω : ℂ)) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  ring

private lemma integral_ctildeExact_even_fold {g : ℝ → ℂ} (hg_int : Integrable g)
    (hg_even : ∀ ω : ℝ, g (-ω) = g ω) (Λ : ℝ) :
    (∫ ω : ℝ, ctildeExact Λ ω * g ω) =
      (∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (1 + Complex.I * (ω : ℂ))) * g ω) -
      (∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (1 - Complex.I * (ω : ℂ))) * g ω) := by
  have h1p_int : Integrable (fun ω : ℝ ↦
      (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) := by
    have hcont : Continuous (fun ω : ℝ ↦
        Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) / (2 * (1 + Complex.I * (ω : ℂ)))) :=
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal))).cexp).div
        (continuous_const.mul (continuous_const.add
          (continuous_const.mul Complex.continuous_ofReal)))
        fun ω ↦ mul_ne_zero two_ne_zero (one_add_I_mul_ne_zero_CA ω)
    refine hg_int.bdd_mul (c := Real.exp Λ / 2) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_div, Complex.norm_exp, norm_mul, Complex.norm_ofNat,
      show ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))).re = Λ by simp]
    have hden : (2 : ℝ) ≤ 2 * ‖1 + Complex.I * (ω : ℂ)‖ := by
      linarith [one_le_norm_one_add_I_mul_CA ω]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos hden
  have h1m_int : Integrable (fun ω : ℝ ↦
      (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) := by
    have heq : (fun ω : ℝ ↦ (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) =
        fun ω : ℝ ↦ (Complex.exp ((Λ : ℂ) * (1 + Complex.I * ((-ω : ℝ) : ℂ))) /
          (2 * (1 + Complex.I * ((-ω : ℝ) : ℂ)))) * g (-ω) := by
      ext ω
      rw [hg_even ω, show (Λ : ℂ) * (1 - Complex.I * (ω : ℂ)) =
        (Λ : ℂ) * (1 + Complex.I * ((-ω : ℝ) : ℂ)) by push_cast; ring,
        show 1 - Complex.I * (ω : ℂ) = 1 + Complex.I * ((-ω : ℝ) : ℂ) by push_cast; ring]
    rw [heq]; exact h1p_int.comp_neg
  have h2m_int : Integrable (fun ω : ℝ ↦
      (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) := by
    have hcont : Continuous (fun ω : ℝ ↦
        Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) / (2 * (1 - Complex.I * (ω : ℂ)))) :=
      ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul Complex.continuous_ofReal))).cexp).div
        (continuous_const.mul (continuous_const.sub
          (continuous_const.mul Complex.continuous_ofReal)))
        fun ω ↦ mul_ne_zero two_ne_zero (by
          simpa [sub_eq_add_neg, mul_neg] using one_add_I_mul_ne_zero_CA (-ω))
    refine hg_int.bdd_mul (c := Real.exp (-Λ) / 2) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_div, Complex.norm_exp, norm_mul, Complex.norm_ofNat,
      show (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))).re = -Λ by simp]
    have hden : (2 : ℝ) ≤ 2 * ‖1 - Complex.I * (ω : ℂ)‖ := by
      have h1 := one_le_norm_one_add_I_mul_CA (-ω)
      rw [show 1 + Complex.I * ((-ω : ℝ) : ℂ) = 1 - Complex.I * (ω : ℂ) by push_cast; ring] at h1
      linarith
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le two_pos hden
  have h2p_int : Integrable (fun ω : ℝ ↦
      (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) := by
    have heq : (fun ω : ℝ ↦ (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) =
        fun ω : ℝ ↦ (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * ((-ω : ℝ) : ℂ))) /
          (2 * (1 - Complex.I * ((-ω : ℝ) : ℂ)))) * g (-ω) := by
      ext ω
      rw [hg_even ω, show -(Λ : ℂ) * (1 + Complex.I * (ω : ℂ)) =
        -(Λ : ℂ) * (1 - Complex.I * ((-ω : ℝ) : ℂ)) by push_cast; ring,
        show 1 + Complex.I * (ω : ℂ) = 1 - Complex.I * ((-ω : ℝ) : ℂ) by push_cast; ring]
    rw [heq]; exact h2m_int.comp_neg
  have hfold1 : (∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
      (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) =
      ∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω := by
    rw [← integral_neg_eq_self _ volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hg_even ω, show (Λ : ℂ) * (1 - Complex.I * ((-ω : ℝ) : ℂ)) =
      (Λ : ℂ) * (1 + Complex.I * (ω : ℂ)) by push_cast; ring,
      show 1 - Complex.I * ((-ω : ℝ) : ℂ) = 1 + Complex.I * (ω : ℂ) by push_cast; ring]
  have hfold2 : (∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
      (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) =
      ∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω := by
    rw [← integral_neg_eq_self _ volume]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hg_even ω, show -(Λ : ℂ) * (1 + Complex.I * ((-ω : ℝ) : ℂ)) =
      -(Λ : ℂ) * (1 - Complex.I * (ω : ℂ)) by push_cast; ring,
      show 1 + Complex.I * ((-ω : ℝ) : ℂ) = 1 - Complex.I * (ω : ℂ) by push_cast; ring]
  have hsum1 : (∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
      (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) +
      (∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) =
      ∫ ω : ℝ, (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (1 + Complex.I * (ω : ℂ))) * g ω := by
    rw [hfold1, ← MeasureTheory.integral_add h1p_int h1p_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    field_simp [one_add_I_mul_ne_zero_CA ω]; ring
  have hsum2 : (∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
      (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) +
      (∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) =
      ∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (1 - Complex.I * (ω : ℂ))) * g ω := by
    rw [hfold2, ← MeasureTheory.integral_add h2m_int h2m_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1m : 1 - Complex.I * (ω : ℂ) ≠ 0 := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_I_mul_ne_zero_CA (-ω)
    field_simp [h1m]; ring
  have hA : Integrable (fun ω : ℝ ↦
      (Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω +
      (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) :=
    h1p_int.add h1m_int
  have hB : Integrable (fun ω : ℝ ↦
      (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
        (2 * (1 - Complex.I * (ω : ℂ)))) * g ω +
      (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
        (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) :=
    h2m_int.add h2p_int
  rw [show (fun ω : ℝ ↦ ctildeExact Λ ω * g ω) = fun ω : ℝ ↦
      ((Complex.exp ((Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
          (2 * (1 + Complex.I * (ω : ℂ)))) * g ω +
       (Complex.exp ((Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
          (2 * (1 - Complex.I * (ω : ℂ)))) * g ω) -
      ((Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
          (2 * (1 - Complex.I * (ω : ℂ)))) * g ω +
       (Complex.exp (-(Λ : ℂ) * (1 + Complex.I * (ω : ℂ))) /
          (2 * (1 + Complex.I * (ω : ℂ)))) * g ω) by
    ext ω; rw [ctildeExact_split_CA]; ring,
    MeasureTheory.integral_sub hA hB,
    MeasureTheory.integral_add h1p_int h1m_int,
    MeasureTheory.integral_add h2m_int h2p_int, hsum1, hsum2]

private lemma normSq_sinh_eq_CA (a b : ℝ) :
    ‖Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh a ^ 2 + Real.sin b ^ 2 := by
  have hs : Complex.sinh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]

private lemma normSq_cosh_eq_CA (a b : ℝ) :
    ‖Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh a ^ 2 + Real.cos b ^ 2 := by
  have hc : Complex.cosh ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_add_cos_sq b]

private lemma abs_sinh_re_le_norm_sinh_CA (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.sinh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_sinh_eq_CA]
    linarith [sq_nonneg (Real.sin z.im)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_sinh_re_le_norm_cosh_CA (z : ℂ) : |Real.sinh z.re| ≤ ‖Complex.cosh z‖ := by
  have hsq : Real.sinh z.re ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_cosh_eq_CA]
    linarith [sq_nonneg (Real.cos z.im)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_sin_im_le_norm_sinh_CA (z : ℂ) : |Real.sin z.im| ≤ ‖Complex.sinh z‖ := by
  have hsq : Real.sin z.im ^ 2 ≤ ‖Complex.sinh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_sinh_eq_CA]
    linarith [sq_nonneg (Real.sinh z.re)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_cos_im_le_norm_cosh_CA (z : ℂ) : |Real.cos z.im| ≤ ‖Complex.cosh z‖ := by
  have hsq : Real.cos z.im ^ 2 ≤ ‖Complex.cosh z‖ ^ 2 := by
    conv_rhs => rw [← Complex.re_add_im z, normSq_cosh_eq_CA]
    linarith [sq_nonneg (Real.sinh z.re)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma sinh_ge_mul_exp_of_le {r t : ℝ} (hrt : r ≤ t) :
    ((1 - Real.exp (-2 * r)) / 2) * Real.exp t ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-t) ≤ Real.exp (-2 * r) * Real.exp t := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma cos_neg_of_Ioo_CA {θ : ℝ} (h1 : Real.pi / 2 < θ) (h2 : θ < 3 * Real.pi / 2) :
    Real.cos θ < 0 := by
  have hsub : θ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hpos : 0 < Real.cos (θ - Real.pi) := Real.cos_pos_of_mem_Ioo hsub
  rw [Real.cos_sub_pi] at hpos
  linarith

private lemma denom_ge_of_abs_re_ge_one {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    ∃ c > 0, ∀ z : ℂ, 1 ≤ |z.re| →
      c * Real.exp (Real.pi * |z.re|) ≤
        ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ := by
  have hpu : 0 < Real.pi - u := sub_pos.mpr hupi
  let c₁ : ℝ := (1 - Real.exp (-2 * (Real.pi - u))) / 2
  let c₂ : ℝ := (1 - Real.exp (-2 * u)) / 2
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (Real.pi - u) < 0)]
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * u < 0)]
  refine ⟨2 * c₁ * c₂, by positivity, fun z hz ↦ ?_⟩
  have hre1 : (((Real.pi - u : ℝ) : ℂ) * z).re = (Real.pi - u) * z.re := by simp
  have hre2 : ((u : ℂ) * z).re = u * z.re := by simp
  have hs1 : c₁ * Real.exp ((Real.pi - u) * |z.re|) ≤
      ‖Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z)‖ := by
    have h1 : c₁ * Real.exp ((Real.pi - u) * |z.re|) ≤ Real.sinh ((Real.pi - u) * |z.re|) :=
      sinh_ge_mul_exp_of_le (by nlinarith : Real.pi - u ≤ (Real.pi - u) * |z.re|)
    have h2 := abs_sinh_re_le_norm_sinh_CA (((Real.pi - u : ℝ) : ℂ) * z)
    rw [hre1] at h2
    rcases le_total 0 z.re with hzr | hzr
    · rw [abs_of_nonneg hzr] at h1 ⊢
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hpu.le hzr))] at h2
      exact le_trans h1 h2
    · rw [abs_of_nonpos hzr] at h1 ⊢
      rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hpu.le hzr)),
        ← Real.sinh_neg, show -((Real.pi - u) * z.re) = (Real.pi - u) * -z.re by ring] at h2
      exact le_trans h1 h2
  have hs2 : c₂ * Real.exp (u * |z.re|) ≤ ‖Complex.cosh ((u : ℂ) * z)‖ := by
    have h1 : c₂ * Real.exp (u * |z.re|) ≤ Real.sinh (u * |z.re|) :=
      sinh_ge_mul_exp_of_le (by nlinarith : u ≤ u * |z.re|)
    have h2 := abs_sinh_re_le_norm_cosh_CA ((u : ℂ) * z)
    rw [hre2] at h2
    rcases le_total 0 z.re with hzr | hzr
    · rw [abs_of_nonneg hzr] at h1 ⊢
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hu0.le hzr))] at h2
      exact le_trans h1 h2
    · rw [abs_of_nonpos hzr] at h1 ⊢
      rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hu0.le hzr)),
        ← Real.sinh_neg, show -(u * z.re) = u * -z.re by ring] at h2
      exact le_trans h1 h2
  have hexp : Real.exp (Real.pi * |z.re|) =
      Real.exp ((Real.pi - u) * |z.re|) * Real.exp (u * |z.re|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc 2 * c₁ * c₂ * Real.exp (Real.pi * |z.re|)
      = 2 * (c₁ * Real.exp ((Real.pi - u) * |z.re|)) * (c₂ * Real.exp (u * |z.re|)) := by
        rw [hexp]; ring
    _ ≤ 2 * ‖Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z)‖ * ‖Complex.cosh ((u : ℂ) * z)‖ := by
        gcongr
    _ = ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]

private lemma denom_ge_top_line {u η : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (hη1 : 0 < (Real.pi - u) * η) (hη2 : (Real.pi - u) * η < Real.pi)
    (hη3 : Real.pi / 2 < u * η) (hη4 : u * η < 3 * Real.pi / 2) :
    ∃ c > 0, ∀ x : ℝ,
      c * Real.exp (Real.pi * |x|) ≤
        ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I)) *
          Complex.cosh ((u : ℂ) * ((x : ℂ) + (η : ℂ) * Complex.I))‖ := by
  obtain ⟨c_re, hc_re, h_re⟩ := denom_ge_of_abs_re_ge_one hu0 hupi
  have hsin_pos : 0 < Real.sin ((Real.pi - u) * η) := Real.sin_pos_of_pos_of_lt_pi hη1 hη2
  have hcos_neg : Real.cos (u * η) < 0 := cos_neg_of_Ioo_CA hη3 hη4
  have hcos_pos : 0 < -Real.cos (u * η) := neg_pos.mpr hcos_neg
  let c₀ : ℝ := 2 * Real.sin ((Real.pi - u) * η) * (-Real.cos (u * η)) * Real.exp (-Real.pi)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨min c₀ c_re, lt_min hc₀ hc_re, fun x ↦ ?_⟩
  let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
  change min c₀ c_re * Real.exp (Real.pi * |x|) ≤
    ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖
  rcases le_total 1 |x| with hx | hx
  · have hzx : z.re = x := by simp [z]
    calc min c₀ c_re * Real.exp (Real.pi * |x|)
        ≤ c_re * Real.exp (Real.pi * |z.re|) := by
          rw [hzx]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ ≤ _ := h_re z (by rwa [hzx])
  · have him1 : (((Real.pi - u : ℝ) : ℂ) * z).im = (Real.pi - u) * η := by simp [z]
    have him2 : ((u : ℂ) * z).im = u * η := by simp [z]
    have hs1 : Real.sin ((Real.pi - u) * η) ≤ ‖Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z)‖ := by
      have h := abs_sin_im_le_norm_sinh_CA (((Real.pi - u : ℝ) : ℂ) * z)
      rwa [him1, abs_of_pos hsin_pos] at h
    have hs2 : -Real.cos (u * η) ≤ ‖Complex.cosh ((u : ℂ) * z)‖ := by
      have h := abs_cos_im_le_norm_cosh_CA ((u : ℂ) * z)
      rwa [him2, abs_of_neg hcos_neg] at h
    have hexp : Real.exp (Real.pi * |x|) ≤ Real.exp Real.pi :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    calc min c₀ c_re * Real.exp (Real.pi * |x|)
        ≤ c₀ * Real.exp Real.pi :=
          mul_le_mul (min_le_left _ _) hexp (Real.exp_pos _).le hc₀.le
      _ = 2 * Real.sin ((Real.pi - u) * η) * (-Real.cos (u * η)) := by
          dsimp [c₀]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 2 * ‖Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z)‖ * ‖Complex.cosh ((u : ℂ) * z)‖ := by
          gcongr
      _ = ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]

private def stripMReg (u : ℝ) (N : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope N 0 z /
    (2 * dslope (fun w : ℂ ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)) 0 z *
      Complex.cosh ((u : ℂ) * z))

private lemma stripMReg_ne_zero {u : ℝ} {N : ℂ → ℂ} (hN0 : N 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    stripMReg u N z =
      N z / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)) := by
  let h_sinh : ℂ → ℂ := fun w ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)
  have h1 : dslope N 0 z = N z / z := by
    rw [dslope_of_ne N hz, slope_def_field, hN0, sub_zero, sub_zero, div_eq_inv_mul]
  have h2 : dslope h_sinh 0 z = h_sinh z / z := by
    rw [dslope_of_ne h_sinh hz, slope_def_field, show h_sinh 0 = 0 by simp [h_sinh],
      sub_zero, sub_zero, div_eq_inv_mul]
  change dslope N 0 z / (2 * dslope h_sinh 0 z * Complex.cosh ((u : ℂ) * z)) =
    N z / (2 * h_sinh z * Complex.cosh ((u : ℂ) * z))
  rw [h1, h2]
  by_cases hden : h_sinh z * Complex.cosh ((u : ℂ) * z) = 0
  · have hden1 : 2 * (h_sinh z / z) * Complex.cosh ((u : ℂ) * z) = 0 := by
      calc 2 * (h_sinh z / z) * Complex.cosh ((u : ℂ) * z)
          = 2 * (h_sinh z * Complex.cosh ((u : ℂ) * z)) / z := by ring
        _ = 0 := by rw [hden, mul_zero, zero_div]
    have hden2 : 2 * h_sinh z * Complex.cosh ((u : ℂ) * z) = 0 := by
      calc 2 * h_sinh z * Complex.cosh ((u : ℂ) * z)
          = 2 * (h_sinh z * Complex.cosh ((u : ℂ) * z)) := by ring
        _ = 0 := by rw [hden, mul_zero]
    rw [hden1, hden2, div_zero, div_zero]
  · obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hden
    field_simp [hz, ha, hb]

private lemma stripMReg_even {u : ℝ} {N : ℂ → ℂ} (hN_odd : ∀ z : ℂ, N (-z) = -N z) (ω : ℝ) :
    stripMReg u N ((-ω : ℝ) : ℂ) = stripMReg u N (ω : ℂ) := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hN0 : N 0 = 0 := by
      have h : N 0 = -N 0 := by simpa using hN_odd 0
      exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * N 0 = 0)).resolve_left two_ne_zero
    have h1 : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have h2 : ((-ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hω)
    rw [stripMReg_ne_zero hN0 h2, stripMReg_ne_zero hN0 h1]
    rw [Complex.ofReal_neg, mul_neg, mul_neg, hN_odd (ω : ℂ), Complex.sinh_neg,
      Complex.cosh_neg]
    ring

private lemma stripMReg_analyticAt {u : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {N : ℂ → ℂ} (hN_an : ∀ z : ℂ, AnalyticAt ℂ N z) (hN0 : N 0 = 0) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ ε > 0,
      (∀ z : ℂ, -ε < z.im → z.im < η + ε → z ≠ 0 →
        Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) ≠ 0) ∧
      (∀ z : ℂ, -ε < z.im → z.im < η + ε → z ≠ ((γ : ℝ) : ℂ) * Complex.I →
        Complex.cosh ((u : ℂ) * z) ≠ 0) ∧
      (∀ z : ℂ, -ε < z.im → z.im < η + ε → z ≠ ((γ : ℝ) : ℂ) * Complex.I →
        AnalyticAt ℂ (stripMReg u N) z) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  have hpu : 0 < Real.pi - u := sub_pos.mpr hupi
  have hγ_mem : 1 < γ ∧ γ < 3 / 2 := scalingGamma_mem_Ioo hu1 hu2
  have hγ_lt_η : γ < η := by dsimp [η]; linarith [hγ_mem.2]
  have hη_lt_32 : η < 3 / 2 := by dsimp [η]; linarith [hγ_mem.2]
  have hη_pos : 0 < η := lt_trans zero_lt_one (lt_trans hγ_mem.1 hγ_lt_η)
  have h32_lt_pu : (3 / 2 : ℝ) < Real.pi / (Real.pi - u) := by
    rw [lt_div_iff₀ hpu]; nlinarith [Real.pi_pos]
  have h32_lt_3u : (3 / 2 : ℝ) < 3 * Real.pi / (2 * u) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hη_lt_pu : η < Real.pi / (Real.pi - u) := lt_trans hη_lt_32 h32_lt_pu
  have hη_lt_3u : η < 3 * Real.pi / (2 * u) := lt_trans hη_lt_32 h32_lt_3u
  let ε : ℝ := min ((η - γ) / 2)
    (min ((Real.pi / (Real.pi - u) - η) / 2) ((3 * Real.pi / (2 * u) - η) / 2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hh_sinh_ne : ∀ z : ℂ, -ε < z.im → z.im < η + ε → z ≠ 0 →
      Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) ≠ 0 := by
    intro z hzlo hzhi hz0 hsz
    have hε2 : ε ≤ (Real.pi / (Real.pi - u) - η) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have him_lo : -Real.pi < (Real.pi - u) * z.im := by
      have h1 : (Real.pi - u) * ε ≤ (Real.pi - u) * ((Real.pi / (Real.pi - u) - η) / 2) :=
        mul_le_mul_of_nonneg_left hε2 hpu.le
      have heq : (Real.pi - u) * ((Real.pi / (Real.pi - u) - η) / 2) =
          (Real.pi - (Real.pi - u) * η) / 2 := by field_simp [hpu.ne']
      have h2 : (Real.pi - u) * η < Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ hpu).mp hη_lt_pu
      nlinarith
    have him_hi : (Real.pi - u) * z.im < Real.pi := by
      have h1 : (Real.pi - u) * (η + ε) ≤
          (Real.pi - u) * (η + (Real.pi / (Real.pi - u) - η) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hpu.le
      have heq : (Real.pi - u) * (η + (Real.pi / (Real.pi - u) - η) / 2) =
          ((Real.pi - u) * η + Real.pi) / 2 := by field_simp [hpu.ne']; ring
      have h2 : (Real.pi - u) * η < Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ hpu).mp hη_lt_pu
      nlinarith
    have hzim0 : z.im = 0 := by
      by_contra hzim
      have hsin_ne : Real.sin ((Real.pi - u) * z.im) ≠ 0 := by
        rcases lt_or_gt_of_ne hzim with hlt | hgt
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) him_lo).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) him_hi).ne'
      have him_eq : (((Real.pi - u : ℝ) : ℂ) * z).im = (Real.pi - u) * z.im := by simp
      have hnorm := abs_sin_im_le_norm_sinh_CA (((Real.pi - u : ℝ) : ℂ) * z)
      rw [him_eq, hsz, norm_zero] at hnorm
      exact hsin_ne (abs_eq_zero.mp (le_antisymm hnorm (abs_nonneg _)))
    have hzre0 : z.re = 0 := by
      have hre_eq : (((Real.pi - u : ℝ) : ℂ) * z).re = (Real.pi - u) * z.re := by simp
      have hnorm := abs_sinh_re_le_norm_sinh_CA (((Real.pi - u : ℝ) : ℂ) * z)
      rw [hre_eq, hsz, norm_zero] at hnorm
      exact (mul_eq_zero.mp (Real.sinh_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm hnorm (abs_nonneg _))))).resolve_left hpu.ne'
    exact hz0 (Complex.ext hzre0 hzim0)
  have hcosh_ne : ∀ z : ℂ, -ε < z.im → z.im < η + ε → z ≠ ((γ : ℝ) : ℂ) * Complex.I →
      Complex.cosh ((u : ℂ) * z) ≠ 0 := by
    intro z hzlo hzhi hzz2 hcz
    have hε3 : ε ≤ (3 * Real.pi / (2 * u) - η) / 2 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hγu : γ * u = Real.pi / 2 := by
      dsimp [γ]; rw [scalingGamma_def]; field_simp [hu0.ne']
    have him_lo : -(Real.pi / 2) < u * z.im := by
      have h1 : u * ε ≤ u * ((3 * Real.pi / (2 * u) - η) / 2) :=
        mul_le_mul_of_nonneg_left hε3 hu0.le
      have heq : u * ((3 * Real.pi / (2 * u) - η) / 2) =
          (3 * Real.pi / 2 - u * η) / 2 := by field_simp [hu0.ne']
      nlinarith
    have him_hi : u * z.im < 3 * Real.pi / 2 := by
      have h1 : u * (η + ε) ≤ u * (η + (3 * Real.pi / (2 * u) - η) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hu0.le
      have heq : u * (η + (3 * Real.pi / (2 * u) - η) / 2) =
          (u * η + 3 * Real.pi / 2) / 2 := by field_simp [hu0.ne']; ring
      have h2 : u * η < 3 * Real.pi / 2 := by
        have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * u)).mp hη_lt_3u; linarith
      nlinarith
    have hzim_eq : z.im = γ := by
      by_contra hzim
      have huzim_ne : u * z.im ≠ Real.pi / 2 := by
        intro heq; apply hzim; dsimp [γ]; rw [scalingGamma_def]; field_simp [hu0.ne']; linarith
      have hcos_ne : Real.cos (u * z.im) ≠ 0 := by
        rcases lt_or_gt_of_ne huzim_ne with hlt | hgt
        · exact (Real.cos_pos_of_mem_Ioo ⟨him_lo, hlt⟩).ne'
        · exact (cos_neg_of_Ioo_CA hgt him_hi).ne
      have him_eq : ((u : ℂ) * z).im = u * z.im := by simp
      have hnorm := abs_cos_im_le_norm_cosh_CA ((u : ℂ) * z)
      rw [him_eq, hcz, norm_zero] at hnorm
      exact hcos_ne (abs_eq_zero.mp (le_antisymm hnorm (abs_nonneg _)))
    have hzre0 : z.re = 0 := by
      have hre_eq : ((u : ℂ) * z).re = u * z.re := by simp
      have hnorm := abs_sinh_re_le_norm_cosh_CA ((u : ℂ) * z)
      rw [hre_eq, hcz, norm_zero] at hnorm
      exact (mul_eq_zero.mp (Real.sinh_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm hnorm (abs_nonneg _))))).resolve_left hu0.ne'
    exact hzz2 (Complex.ext (by simp [hzre0]) (by simp [hzim_eq]))
  refine ⟨ε, hε, hh_sinh_ne, hcosh_ne, fun z hzlo hzhi hzz2 ↦ ?_⟩
  let h_sinh : ℂ → ℂ := fun w ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)
  have hh_sinh_an : ∀ w : ℂ, AnalyticAt ℂ h_sinh w := fun w ↦
    Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : AnalyticAt ℂ (dslope N 0) 0 := (hN_an 0).dslope 0
    have h2 : AnalyticAt ℂ (dslope h_sinh 0) 0 := (hh_sinh_an 0).dslope 0
    have h3 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cosh ((u : ℂ) * w)) 0 :=
      Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)
    have hd2 : dslope h_sinh 0 0 ≠ 0 := by
      rw [dslope_same]
      have hd : HasDerivAt h_sinh
          (((Real.pi - u : ℝ) : ℂ) * Complex.cosh (((Real.pi - u : ℝ) : ℂ) * 0)) 0 :=
        HasDerivAt.congr_deriv ((Complex.hasDerivAt_sinh _).comp (0 : ℂ)
          ((hasDerivAt_id (0 : ℂ)).const_mul (((Real.pi - u : ℝ) : ℂ)))) (by ring)
      rw [hd.deriv, mul_zero, Complex.cosh_zero, mul_one]
      exact Complex.ofReal_ne_zero.mpr hpu.ne'
    have hd3 : Complex.cosh ((u : ℂ) * 0) ≠ 0 := by simp
    exact h1.div ((analyticAt_const.mul h2).mul h3) (mul_ne_zero (mul_ne_zero two_ne_zero hd2) hd3)
  · have h_ev : stripMReg u N =ᶠ[𝓝 z]
        fun w ↦ N w / (2 * h_sinh w * Complex.cosh ((u : ℂ) * w)) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw ↦ stripMReg_ne_zero hN0 hw
    refine AnalyticAt.congr ?_ h_ev.symm
    exact (hN_an z).div
      ((analyticAt_const.mul (hh_sinh_an z)).mul
        (Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)))
      (mul_ne_zero (mul_ne_zero two_ne_zero (hh_sinh_ne z hzlo hzhi hz0))
        (hcosh_ne z hzlo hzhi hzz2))

private lemma stripMReg_bounds {u : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {N : ℂ → ℂ} (hN0 : N 0 = 0)
    (hM_bot_an : ∀ x : ℝ, AnalyticAt ℂ (stripMReg u N) (x : ℂ))
    {C_strip δ : ℝ} (hC_strip : 0 ≤ C_strip) (hδ : 0 < δ)
    (hN_bound : ∀ x y : ℝ, 0 ≤ y → y ≤ (scalingGamma u + 3 / 2) / 2 →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_strip * Real.exp ((Real.pi - δ) * |x|)) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ C_bot ≥ 0, ∃ C_top ≥ 0, ∃ c_re > 0,
      (∀ x : ℝ, ‖stripMReg u N (x : ℂ)‖ ≤ C_bot * Real.exp (-(δ * |x|))) ∧
      (∀ x : ℝ, ‖stripMReg u N ((x : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        C_top * Real.exp (-(δ * |x|))) ∧
      (∀ z : ℂ, 1 ≤ |z.re| → c_re * Real.exp (Real.pi * |z.re|) ≤
        ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  have hpu : 0 < Real.pi - u := sub_pos.mpr hupi
  have hγ_mem : 1 < γ ∧ γ < 3 / 2 := scalingGamma_mem_Ioo hu1 hu2
  have hγ_lt_η : γ < η := by dsimp [η]; linarith [hγ_mem.2]
  have hη_lt_32 : η < 3 / 2 := by dsimp [η]; linarith [hγ_mem.2]
  have hη_pos : 0 < η := lt_trans zero_lt_one (lt_trans hγ_mem.1 hγ_lt_η)
  have h32_lt_pu : (3 / 2 : ℝ) < Real.pi / (Real.pi - u) := by
    rw [lt_div_iff₀ hpu]; nlinarith [Real.pi_pos]
  have h32_lt_3u : (3 / 2 : ℝ) < 3 * Real.pi / (2 * u) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hη_lt_pu : η < Real.pi / (Real.pi - u) := lt_trans hη_lt_32 h32_lt_pu
  have hη_lt_3u : η < 3 * Real.pi / (2 * u) := lt_trans hη_lt_32 h32_lt_3u
  have hη1 : 0 < (Real.pi - u) * η := mul_pos hpu hη_pos
  have hη2 : (Real.pi - u) * η < Real.pi := by rw [mul_comm]; exact (lt_div_iff₀ hpu).mp hη_lt_pu
  have hη3 : Real.pi / 2 < u * η := by
    have hγu : γ * u = Real.pi / 2 := by
      dsimp [γ]; rw [scalingGamma_def]; field_simp [hu0.ne']
    nlinarith
  have hη4 : u * η < 3 * Real.pi / 2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * u)).mp hη_lt_3u; linarith
  obtain ⟨c_re, hc_re, h_re⟩ := denom_ge_of_abs_re_ge_one hu0 hupi
  have hcont_bot : Continuous (fun x : ℝ ↦ stripMReg u N (x : ℂ)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hM_bot_an x).continuousAt.comp Complex.continuous_ofReal.continuousAt
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image
    (f := fun x : ℝ ↦ ‖stripMReg u N (x : ℂ)‖) hcont_bot.norm.continuousOn
  let B₀' : ℝ := max B₀ 0
  have hB₀'_nonneg : 0 ≤ B₀' := le_max_right _ _
  let C_bot : ℝ := max (B₀' * Real.exp δ) (C_strip / c_re)
  obtain ⟨c_top, hc_top, h_top⟩ := denom_ge_top_line hu0 hupi hη1 hη2 hη3 hη4
  let C_top : ℝ := C_strip / c_top
  refine ⟨C_bot, by positivity, C_top, by positivity, c_re, hc_re, fun x ↦ ?_, fun x ↦ ?_, h_re⟩
  · rcases le_total |x| 1 with hx | hx
    · have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
      have h1 : ‖stripMReg u N (x : ℂ)‖ ≤ B₀' :=
        le_trans (hB₀ (Set.mem_image_of_mem _ hxIcc)) (le_max_left _ _)
      have h2 : 1 ≤ Real.exp δ * Real.exp (-(δ * |x|)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖stripMReg u N (x : ℂ)‖
          ≤ B₀' * 1 := by linarith
        _ ≤ B₀' * (Real.exp δ * Real.exp (-(δ * |x|))) :=
            mul_le_mul_of_nonneg_left h2 hB₀'_nonneg
        _ = (B₀' * Real.exp δ) * Real.exp (-(δ * |x|)) := by ring
        _ ≤ C_bot * Real.exp (-(δ * |x|)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hx0 : x ≠ 0 := by
        intro h; rw [h, abs_zero] at hx; linarith
      rw [stripMReg_ne_zero hN0 (Complex.ofReal_ne_zero.mpr hx0), norm_div]
      have hnum : ‖N (x : ℂ)‖ ≤ C_strip * Real.exp ((Real.pi - δ) * |x|) := by
        simpa using hN_bound x 0 le_rfl hη_pos.le
      have hden : c_re * Real.exp (Real.pi * |x|) ≤
          ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (x : ℂ)) *
            Complex.cosh ((u : ℂ) * (x : ℂ))‖ := by
        simpa using h_re (x : ℂ) (by simpa using hx)
      calc ‖N (x : ℂ)‖ /
            ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (x : ℂ)) *
              Complex.cosh ((u : ℂ) * (x : ℂ))‖
          ≤ (C_strip * Real.exp ((Real.pi - δ) * |x|)) / (c_re * Real.exp (Real.pi * |x|)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (C_strip / c_re) * Real.exp (-(δ * |x|)) := by
            rw [show (Real.pi - δ) * |x| = Real.pi * |x| + -(δ * |x|) by ring, Real.exp_add]
            field_simp [hc_re.ne', (Real.exp_pos (Real.pi * |x|)).ne']
        _ ≤ C_bot * Real.exp (-(δ * |x|)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
    have hz0 : z ≠ 0 := fun h ↦ hη_pos.ne' (by simpa [z] using congrArg Complex.im h)
    change ‖stripMReg u N z‖ ≤ C_top * Real.exp (-(δ * |x|))
    rw [stripMReg_ne_zero hN0 hz0, norm_div]
    have hnum : ‖N z‖ ≤ C_strip * Real.exp ((Real.pi - δ) * |x|) := hN_bound x η hη_pos.le le_rfl
    have hden : c_top * Real.exp (Real.pi * |x|) ≤
        ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ :=
      h_top x
    calc ‖N z‖ / ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖
        ≤ (C_strip * Real.exp ((Real.pi - δ) * |x|)) / (c_top * Real.exp (Real.pi * |x|)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = C_top * Real.exp (-(δ * |x|)) := by
          dsimp [C_top]
          rw [show (Real.pi - δ) * |x| = Real.pi * |x| + -(δ * |x|) by ring, Real.exp_add]
          field_simp [hc_top.ne', (Real.exp_pos (Real.pi * |x|)).ne']

/-- **General strip-contour evaluation for cutoff-cosh Fredholm integrals.**
For `π / 3 < u < π / 2` and any even `L¹(ℝ)` function `f` whose Fourier transform away from `0`
has the meromorphic form `N(ω) / (2 * sinh ((π - u) * ω) * cosh (u * ω))` with `N` entire, odd,
and exponentially bounded by `C_strip * exp ((π - δ) * |x|)` on `0 ≤ Im(z) ≤ (γ + 3/2) / 2`,
the cutoff-cosh pairing equals
`-(i N(i) / (2 sin u cos u)) - (γi / (π(γ - 1) cos(πγ))) e^{Λ(1 - γ)} N(γi)`
up to a uniform `K * (exp (-Λ) + exp (Λ * (1 - η)))` remainder. -/
theorem stripContour_cutoffCosh_bound {u : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {N : ℂ → ℂ} (hN_an : ∀ z : ℂ, AnalyticAt ℂ N z) (hN_odd : ∀ z : ℂ, N (-z) = -N z)
    {C_strip δ : ℝ} (hC_strip : 0 ≤ C_strip) (hδ : 0 < δ)
    (hN_bound : ∀ x y : ℝ, 0 ≤ y → y ≤ (scalingGamma u + 3 / 2) / 2 →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_strip * Real.exp ((Real.pi - δ) * |x|))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_ft : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) =
        N (ω : ℂ) / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) *
          Complex.cosh ((u : ℂ) * (ω : ℂ)))) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      ‖(∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)) -
        (-(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) -
          (((γ : ℂ) * Complex.I) /
            ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
            Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) *
            N ((γ : ℂ) * Complex.I))‖ ≤
        K * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  have hu0 : 0 < u := lt_trans (by positivity) hu1
  have hupi : u < Real.pi := lt_trans hu2 (by linarith [Real.pi_pos])
  have hγ_mem : 1 < γ ∧ γ < 3 / 2 := scalingGamma_mem_Ioo hu1 hu2
  have hγ_lt_η : γ < η := by dsimp [η]; linarith [hγ_mem.2]
  have h1_lt_η : 1 < η := lt_trans hγ_mem.1 hγ_lt_η
  have hη_pos : 0 < η := lt_trans zero_lt_one h1_lt_η
  have hηm1_pos : 0 < η - 1 := sub_pos.mpr h1_lt_η
  have hN0 : N 0 = 0 := by
    have h : N 0 = -N 0 := by simpa using hN_odd 0
    exact (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * N 0 = 0)).resolve_left two_ne_zero
  obtain ⟨ε, hε, hh_sinh_ne, _, hM_analytic⟩ := stripMReg_analyticAt hu1 hu2 hN_an hN0
  let U : Set ℂ := {z : ℂ | -ε < z.im ∧ z.im < η + ε}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hstrip : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ η → z ∈ U := fun z h1 h2 ↦
    ⟨by linarith, by linarith⟩
  let z₁ : ℂ := Complex.I
  let z₂ : ℂ := ((γ : ℝ) : ℂ) * Complex.I
  have hz₁_im : z₁.im = 1 := by simp [z₁]
  have hz₂_im : z₂.im = γ := by simp [z₂]
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hγ_mem.1.ne (by simpa [hz₁_im, hz₂_im] using congrArg Complex.im h)
  have hM_bot_an : ∀ x : ℝ, AnalyticAt ℂ (stripMReg u N) (x : ℂ) := fun x ↦
    hM_analytic (x : ℂ) (by simpa using hε) (by simp; linarith [hη_pos])
      (fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith [hγ_mem.1])
  obtain ⟨C_bot, hC_bot, C_top, hC_top, c_re, hc_re, hM_bot, hM_top, h_re⟩ :=
    stripMReg_bounds hu1 hu2 hN0 hM_bot_an hC_strip hδ hN_bound
  have hM_bot_cont : Continuous (fun ω : ℝ ↦ stripMReg u N (ω : ℂ)) :=
    continuous_iff_continuousAt.mpr fun ω ↦
      (hM_bot_an ω).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hM_bot_int : Integrable (fun ω : ℝ ↦ stripMReg u N (ω : ℂ)) :=
    ((TauCeti.integrable_exp_neg_mul_abs hδ).const_mul C_bot).mono
      hM_bot_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hC_bot (Real.exp_pos _).le)]
        exact hM_bot ω)
  have hf_eq_M : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) = stripMReg u N (ω : ℂ) := by
    intro ω hω
    rw [hf_ft ω hω, stripMReg_ne_zero hN0 (Complex.ofReal_ne_zero.mpr hω)]
  let K₁ : ℝ := (1 / (2 * Real.pi)) * (C_bot * (2 / δ))
  let K₂ : ℝ := (1 / (2 * Real.pi)) * ((C_top / (η - 1)) * (2 / δ))
  refine ⟨K₁ + K₂, by positivity, fun Λ hΛ ↦ ?_⟩
  let F : ℂ → ℂ := fun z ↦
    (Complex.exp ((Λ : ℂ) * (1 + Complex.I * z)) / (1 + Complex.I * z)) * stripMReg u N z
  have h1iz_ne : ∀ z : ℂ, z ≠ z₁ → 1 + Complex.I * z ≠ 0 := by
    intro z hzz1 heq
    apply hzz1
    calc z = -Complex.I * (Complex.I * z) := by
          rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * (-1) := by rw [eq_neg_of_add_eq_zero_right heq]
      _ = z₁ := by simp [z₁]
  have hF_an_pt : ∀ z ∈ U, z ≠ z₁ → z ≠ z₂ → AnalyticAt ℂ F z := by
    intro z hzU hzz1 hzz2
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦
        Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) / (1 + Complex.I * w)) z :=
      ((analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (h1iz_ne z hzz1)
    exact ha1.mul (hM_analytic z hzU.1 hzU.2 hzz2)
  have hF_diff : DifferentiableOn ℂ F (U \ (({z₁, z₂} : Finset ℂ) : Set ℂ)) := by
    intro z hz
    have hzz1 : z ≠ z₁ := fun h ↦ hz.2 (by simp [h])
    have hzz2 : z ≠ z₂ := fun h ↦ hz.2 (by simp [h])
    exact (hF_an_pt z hz.1 hzz1 hzz2).differentiableAt.differentiableWithinAt
  have hF_mero : ∀ s ∈ ({z₁, z₂} : Finset ℂ), MeromorphicAt F s := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · have hg : AnalyticAt ℂ (fun w : ℂ ↦
          Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) * stripMReg u N w) z₁ :=
        ((analyticAt_const.mul
          (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp).mul
          (hM_analytic z₁ (by simp [z₁]; linarith) (by simp [z₁]; linarith) hz₁₂)
      have hh : AnalyticAt ℂ (fun w : ℂ ↦ 1 + Complex.I * w) z₁ :=
        analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      simpa [F, div_mul_eq_mul_div] using Complex.meromorphicAt_div_of_analyticAt hg hh
    · let h_sinh : ℂ → ℂ := fun w ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)
      have hh_sinh_an : ∀ w : ℂ, AnalyticAt ℂ h_sinh w := fun w ↦
        Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)
      have h1iz₂ : 1 + Complex.I * z₂ ≠ 0 := h1iz_ne z₂ hz₁₂.symm
      have hz₂0 : z₂ ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h; simp [z₂] at him; linarith [hγ_mem.1]
      have hM_part : AnalyticAt ℂ (fun w : ℂ ↦ dslope N 0 w / (2 * dslope h_sinh 0 w)) z₂ := by
        have h_ev : (fun w : ℂ ↦ dslope N 0 w / (2 * dslope h_sinh 0 w)) =ᶠ[𝓝 z₂]
            fun w ↦ N w / (2 * h_sinh w) := by
          refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hz₂0) fun w hw ↦ ?_
          dsimp only
          rw [dslope_of_ne N hw, dslope_of_ne h_sinh hw, slope_def_field, slope_def_field,
            hN0, show h_sinh 0 = 0 by simp [h_sinh]]
          simp only [sub_zero]
          by_cases hsw : h_sinh w = 0
          · simp [hsw]
          · rw [← mul_div_assoc, div_div_div_cancel_right₀ hw]
        refine AnalyticAt.congr ?_ h_ev.symm
        exact (hN_an z₂).div
          (analyticAt_const.mul (hh_sinh_an z₂))
          (mul_ne_zero two_ne_zero
            (hh_sinh_ne z₂ (by simp [z₂]; linarith [hγ_mem.1]) (by simp [z₂]; linarith) hz₂0))
      have hg : AnalyticAt ℂ (fun w : ℂ ↦
          (Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) / (1 + Complex.I * w)) *
            (dslope N 0 w / (2 * dslope h_sinh 0 w))) z₂ :=
        (((analyticAt_const.mul
          (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp).div
          (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) h1iz₂).mul hM_part
      have hh : AnalyticAt ℂ (fun w : ℂ ↦ Complex.cosh ((u : ℂ) * w)) z₂ :=
        Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)
      have hF_eq_div : F = fun w ↦
          ((Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) / (1 + Complex.I * w)) *
            (dslope N 0 w / (2 * dslope h_sinh 0 w))) / Complex.cosh ((u : ℂ) * w) := by
        ext w; dsimp only [F, stripMReg, h_sinh]; ring
      rw [hF_eq_div]
      exact Complex.meromorphicAt_div_of_analyticAt hg hh
  have hF_bot_int : Integrable (fun x : ℝ ↦ F (x : ℂ)) := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.exp ((Λ : ℂ) * (1 + Complex.I * (x : ℂ))) / (1 + Complex.I * (x : ℂ))) :=
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul Complex.continuous_ofReal))).cexp).div
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
        one_add_I_mul_ne_zero_CA
    refine hM_bot_int.bdd_mul (c := Real.exp Λ) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_div, Complex.norm_exp, show ((Λ : ℂ) * (1 + Complex.I * (x : ℂ))).re = Λ by simp]
    exact div_le_self (Real.exp_pos _).le (one_le_norm_one_add_I_mul_CA x)
  have hF_top_int : Integrable (fun x : ℝ ↦ F ((x : ℂ) + (η : ℂ) * Complex.I)) := by
    have hcont : Continuous (fun x : ℝ ↦ F ((x : ℂ) + (η : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      let z : ℂ := (x : ℂ) + (η : ℂ) * Complex.I
      have hzz1 : z ≠ z₁ := fun h ↦ h1_lt_η.ne' (by simpa [z, z₁] using congrArg Complex.im h)
      have hzz2 : z ≠ z₂ := fun h ↦ hγ_lt_η.ne' (by simpa [z, z₂] using congrArg Complex.im h)
      exact ContinuousAt.comp (g := F) (f := fun x : ℝ ↦ (x : ℂ) + (η : ℂ) * Complex.I)
        (hF_an_pt z (hstrip z (by simpa [z] using hη_pos.le) (by simp [z]))
          hzz1 hzz2).continuousAt
        (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
    have hbd : Integrable (fun x : ℝ ↦
        (Real.exp (Λ * (1 - η)) / (η - 1)) * (C_top * Real.exp (-(δ * |x|)))) :=
      ((TauCeti.integrable_exp_neg_mul_abs hδ).const_mul C_top).const_mul _
    refine hbd.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le hηm1_pos.le)
      (mul_nonneg hC_top (Real.exp_pos _).le))]
    dsimp only [F]
    rw [norm_mul, norm_div, Complex.norm_exp, re_mul_one_add_I_mul_CA]
    have hden : η - 1 ≤ ‖1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)‖ := by
      calc η - 1 = |1 - η| := by rw [abs_of_neg (sub_neg.mpr h1_lt_η)]; ring
        _ = |(1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)).re| := by
            rw [re_one_add_I_mul_CA]
        _ ≤ ‖1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    exact mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le hηm1_pos hden)
      (hM_top x) (norm_nonneg _) (div_nonneg (Real.exp_pos _).le hηm1_pos.le)
  let V : ℝ → ℝ := fun R ↦ Real.exp Λ * (C_strip / c_re) * Real.exp (-(δ * R))
  have hV : Tendsto V atTop (𝓝 0) := by
    have hneg : Tendsto (fun R : ℝ ↦ -(δ * R)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hδ tendsto_id)
    simpa [V, mul_zero] using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg))
  have hvert_bd : ∀ (R s : ℝ), 1 ≤ R → |s| = R → ∀ y ∈ Set.Icc (0 : ℝ) η,
      ‖F ((s : ℂ) + (y : ℂ) * Complex.I)‖ ≤ V R := by
    intro R s hR1 hs y hy
    let z : ℂ := (s : ℂ) + (y : ℂ) * Complex.I
    have hz0 : z ≠ 0 := fun h ↦ by
      have : s = 0 := by simpa [z] using congrArg Complex.re h
      rw [this, abs_zero] at hs
      linarith
    have hexp_le : Real.exp (Λ * (1 - y)) ≤ Real.exp Λ :=
      Real.exp_le_exp.mpr (by nlinarith [hy.1])
    have hden1 : (1 : ℝ) ≤ ‖1 + Complex.I * z‖ := by
      have him : (1 + Complex.I * z).im = s := by dsimp [z]; exact im_one_add_I_mul_CA s y
      calc (1 : ℝ) ≤ R := hR1
        _ = |s| := hs.symm
        _ = |(1 + Complex.I * z).im| := by rw [him]
        _ ≤ ‖1 + Complex.I * z‖ := Complex.abs_im_le_norm _
    have hnum : ‖N z‖ ≤ C_strip * Real.exp ((Real.pi - δ) * R) := by
      simpa [z, hs] using hN_bound s y hy.1 hy.2
    have hden2 : c_re * Real.exp (Real.pi * R) ≤
        ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖ := by
      simpa [z, hs] using h_re z (by simpa [z, hs] using hR1)
    have hM_bd : ‖stripMReg u N z‖ ≤ (C_strip / c_re) * Real.exp (-(δ * R)) := by
      rw [stripMReg_ne_zero hN0 hz0, norm_div]
      calc ‖N z‖ / ‖2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z) * Complex.cosh ((u : ℂ) * z)‖
          ≤ (C_strip * Real.exp ((Real.pi - δ) * R)) / (c_re * Real.exp (Real.pi * R)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden2
        _ = (C_strip / c_re) * Real.exp (-(δ * R)) := by
            rw [show (Real.pi - δ) * R = Real.pi * R + -(δ * R) by ring, Real.exp_add]
            field_simp [hc_re.ne', (Real.exp_pos (Real.pi * R)).ne']
    change ‖(Complex.exp ((Λ : ℂ) * (1 + Complex.I * z)) / (1 + Complex.I * z)) *
        stripMReg u N z‖ ≤ V R
    rw [norm_mul, norm_div, Complex.norm_exp]
    dsimp [z]
    rw [re_mul_one_add_I_mul_CA]
    calc (Real.exp (Λ * (1 - y)) / ‖1 + Complex.I * ((s : ℂ) + (y : ℂ) * Complex.I)‖) *
          ‖stripMReg u N ((s : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (Real.exp Λ / 1) * ((C_strip / c_re) * Real.exp (-(δ * R))) :=
          mul_le_mul (div_le_div₀ (Real.exp_pos _).le hexp_le zero_lt_one hden1)
            hM_bd (norm_nonneg _) (by positivity)
      _ = V R := by dsimp [V]; ring
  have hbound_right : ∀ᶠ (R : ℝ) in atTop, ∀ y ∈ Set.Icc (0 : ℝ) η,
      ‖F ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ V R :=
    eventually_atTop.mpr ⟨1, fun R hR y hy ↦ hvert_bd R R hR (abs_of_nonneg (by linarith)) y hy⟩
  let F_left : ℂ → ℂ := fun z ↦ F (((-z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)
  have hbound_left : ∀ᶠ (R : ℝ) in atTop, ∀ y ∈ Set.Icc (0 : ℝ) η,
      ‖F_left ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ V R :=
    eventually_atTop.mpr ⟨1, fun R hR y hy ↦ by
      have hre_z : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
      have him_z : ((R : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      simp only [F_left, hre_z, him_z]
      exact hvert_bd R (-R) hR (by rw [abs_neg, abs_of_nonneg (by linarith)]) y hy⟩
  have hf_right := Complex.tendsto_vertical_integral_of_norm_le hη_pos.le hV hbound_right
  have hf_left : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..η, F ((-R : ℝ) + y * Complex.I))
      atTop (𝓝 0) := by
    refine (Complex.tendsto_vertical_integral_of_norm_le hη_pos.le hV hbound_left).congr fun R ↦ ?_
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp [F_left]
  have hS_in : ∀ s ∈ ({z₁, z₂} : Finset ℂ), 0 < s.im ∧ s.im < η := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨by simp [z₁], by simpa [z₁] using h1_lt_η⟩
    · exact ⟨by simpa [z₂] using zero_lt_one.trans hγ_mem.1, by simpa [z₂] using hγ_lt_η⟩
  have hcontour := Complex.strip_contour_shift_residue hη_pos hU hstrip hS_in
    hF_diff hF_mero hF_bot_int hF_top_int hf_right hf_left
  have hres1 : residue F z₁ =
      -Complex.I * (N Complex.I / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * Complex.I) *
        Complex.cosh ((u : ℂ) * Complex.I))) := by
    let g₁ : ℂ → ℂ := fun w ↦ Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) * stripMReg u N w
    let h₁ : ℂ → ℂ := fun w ↦ 1 + Complex.I * w
    have hg₁ : AnalyticAt ℂ g₁ z₁ :=
      ((analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp).mul
        (hM_analytic z₁ (by simp [z₁]; linarith) (by simp [z₁]; linarith) hz₁₂)
    have hh₁ : AnalyticAt ℂ h₁ z₁ := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hh₁0 : h₁ z₁ = 0 := by simp [h₁, z₁]
    have hh₁d : deriv h₁ z₁ = Complex.I := by
      have hd : HasDerivAt h₁ Complex.I z₁ := by
        simpa [h₁] using (hasDerivAt_id z₁).const_mul Complex.I |>.const_add 1
      exact hd.deriv
    have hF_eq1 : F = fun w ↦ g₁ w / h₁ w := by ext w; dsimp [F, g₁, h₁]; ring
    rw [hF_eq1, Complex.residue_div_simple_zero hg₁ hh₁ hh₁0 (hh₁d ▸ Complex.I_ne_zero), hh₁d]
    dsimp [g₁, z₁]
    rw [show 1 + Complex.I * Complex.I = 0 by simp, mul_zero, Complex.exp_zero, one_mul,
      stripMReg_ne_zero hN0 Complex.I_ne_zero, div_eq_inv_mul, inv_I]
  have hres1_simp : 2 * (Real.pi : ℂ) * Complex.I * residue F z₁ =
      2 * (Real.pi : ℂ) *
        (-(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ)))) := by
    rw [hres1]
    have hs_pu : Complex.sinh (((Real.pi - u : ℝ) : ℂ) * Complex.I) =
        Complex.I * (Real.sin u : ℂ) := by
      rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_sub]; ring
    have hc_u : Complex.cosh ((u : ℂ) * Complex.I) = (Real.cos u : ℂ) := by
      rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
    rw [hs_pu, hc_u]
    have hsin_ne : (Real.sin u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hu0 hupi).ne'
    have hcos_ne : (Real.cos u : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hu2⟩).ne'
    field_simp [Complex.I_ne_zero, hsin_ne, hcos_ne]
  have hres2 : residue F z₂ =
      (Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) / (1 - (γ : ℂ))) *
        (N z₂ / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z₂))) *
        (1 / ((u : ℂ) * Complex.I)) := by
    let h_sinh : ℂ → ℂ := fun w ↦ Complex.sinh (((Real.pi - u : ℝ) : ℂ) * w)
    have hh_sinh_an : ∀ w : ℂ, AnalyticAt ℂ h_sinh w := fun w ↦
      Complex.analyticAt_sinh.comp (analyticAt_const.mul analyticAt_id)
    let g₂ : ℂ → ℂ := fun w ↦
      (Complex.exp ((Λ : ℂ) * (1 + Complex.I * w)) / (1 + Complex.I * w)) *
        (dslope N 0 w / (2 * dslope h_sinh 0 w))
    let h₂ : ℂ → ℂ := fun w ↦ Complex.cosh ((u : ℂ) * w)
    have h1iz₂ : 1 + Complex.I * z₂ ≠ 0 := h1iz_ne z₂ hz₁₂.symm
    have hz₂0 : z₂ ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h; simp [z₂] at him; linarith [hγ_mem.1]
    have hM_part : AnalyticAt ℂ (fun w : ℂ ↦ dslope N 0 w / (2 * dslope h_sinh 0 w)) z₂ := by
      have h_ev : (fun w : ℂ ↦ dslope N 0 w / (2 * dslope h_sinh 0 w)) =ᶠ[𝓝 z₂]
          fun w ↦ N w / (2 * h_sinh w) := by
        refine Filter.eventually_of_mem (isOpen_ne.mem_nhds hz₂0) fun w hw ↦ ?_
        dsimp only
        rw [dslope_of_ne N hw, dslope_of_ne h_sinh hw, slope_def_field, slope_def_field,
          hN0, show h_sinh 0 = 0 by simp [h_sinh]]
        simp only [sub_zero]
        by_cases hsw : h_sinh w = 0
        · simp [hsw]
        · rw [← mul_div_assoc, div_div_div_cancel_right₀ hw]
      refine AnalyticAt.congr ?_ h_ev.symm
      exact (hN_an z₂).div
        (analyticAt_const.mul (hh_sinh_an z₂))
        (mul_ne_zero two_ne_zero
          (hh_sinh_ne z₂ (by simp [z₂]; linarith [hγ_mem.1]) (by simp [z₂]; linarith) hz₂0))
    have hg₂ : AnalyticAt ℂ g₂ z₂ :=
      (((analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) h1iz₂).mul hM_part
    have hh₂ : AnalyticAt ℂ h₂ z₂ :=
      Complex.analyticAt_cosh.comp (analyticAt_const.mul analyticAt_id)
    have huz₂ : (u : ℂ) * z₂ = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [z₂, γ]; rw [scalingGamma_def]; push_cast; field_simp [hu0.ne']
    have hh₂0 : h₂ z₂ = 0 := by
      dsimp [h₂]; rw [huz₂, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two,
        Complex.ofReal_zero]
    have hh₂d : deriv h₂ z₂ = (u : ℂ) * Complex.I := by
      have hd : HasDerivAt h₂ ((u : ℂ) * Complex.sinh ((u : ℂ) * z₂)) z₂ :=
        HasDerivAt.congr_deriv
          ((Complex.hasDerivAt_cosh _).comp z₂ ((hasDerivAt_id z₂).const_mul (u : ℂ)))
          (by ring)
      rw [hd.deriv, huz₂, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two,
        Complex.ofReal_one]
      ring
    have hF_eq2 : F = fun w ↦ g₂ w / h₂ w := by ext w; dsimp [F, g₂, h₂, stripMReg, h_sinh]; ring
    rw [hF_eq2, Complex.residue_div_simple_zero hg₂ hh₂ hh₂0
      (by rw [hh₂d]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne') Complex.I_ne_zero),
      hh₂d]
    dsimp [g₂]
    have hds1 : dslope N 0 z₂ = N z₂ / z₂ := by
      rw [dslope_of_ne N hz₂0, slope_def_field, hN0, sub_zero, sub_zero, div_eq_inv_mul]
    have hds2 : dslope h_sinh 0 z₂ = h_sinh z₂ / z₂ := by
      rw [dslope_of_ne h_sinh hz₂0, slope_def_field,
        show h_sinh 0 = 0 by simp [h_sinh], sub_zero, sub_zero, div_eq_inv_mul]
    have h1iz2_eq : 1 + Complex.I * z₂ = 1 - (γ : ℂ) := by
      dsimp [z₂]
      calc 1 + Complex.I * ((γ : ℂ) * Complex.I)
          = 1 + (γ : ℂ) * (Complex.I * Complex.I) := by ring
        _ = 1 - (γ : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hds1, hds2, h1iz2_eq]
    have hsz2_ne : h_sinh z₂ ≠ 0 :=
      hh_sinh_ne z₂ (by simp [z₂]; linarith [hγ_mem.1]) (by simp [z₂]; linarith) hz₂0
    dsimp [h_sinh]
    field_simp [hz₂0, hsz2_ne, Complex.ofReal_ne_zero.mpr hu0.ne', Complex.I_ne_zero]
  have hres2_simp : 2 * (Real.pi : ℂ) * Complex.I * residue F z₂ =
      2 * (Real.pi : ℂ) *
        (-((((γ : ℂ) * Complex.I) /
          ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
          Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) *
          N ((γ : ℂ) * Complex.I))) := by
    rw [hres2]
    have hs_pu : Complex.sinh (((Real.pi - u : ℝ) : ℂ) * z₂) =
        -Complex.I * (Real.cos (Real.pi * γ) : ℂ) := by
      have harg : (Real.pi - u) * γ = Real.pi * γ - Real.pi / 2 := by
        dsimp [γ]; rw [scalingGamma_def]; field_simp [hu0.ne']
      dsimp [z₂]
      rw [← mul_assoc, ← Complex.ofReal_mul, harg, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        Real.sin_sub_pi_div_two]
      push_cast; ring
    rw [hs_pu]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hγ_mem.1).ne'
    have hγm1_ne : (γ : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ_mem.1.ne')
    have h1mγ_ne : 1 - (γ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hγ_mem.1.ne)
    have hcos_ne : (Real.cos (Real.pi * γ) : ℂ) ≠ 0 := by
      have harg : Real.pi * γ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by nlinarith [hγ_mem.1, Real.pi_pos], by nlinarith [hγ_mem.2, Real.pi_pos]⟩
      have hneg : Real.cos (Real.pi * γ) < 0 := by
        have hpos := Real.cos_pos_of_mem_Ioo harg
        rw [Real.cos_sub_pi] at hpos
        linarith
      exact Complex.ofReal_ne_zero.mpr hneg.ne
    have hu_eq : (u : ℂ) = (Real.pi : ℂ) / (2 * (γ : ℂ)) := by
      dsimp [γ]; rw [scalingGamma_def]; push_cast
      field_simp [hγ_ne, Complex.ofReal_ne_zero.mpr hu0.ne']
    dsimp [z₂]
    rw [hu_eq]
    field_simp [hpi_ne, hγ_ne, hγm1_ne, h1mγ_ne, hcos_ne, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq]
    ring
  let R_target : ℂ :=
    -(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) -
      (((γ : ℂ) * Complex.I) /
        ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
        Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) *
        N ((γ : ℂ) * Complex.I)
  have hbot_eq : (∫ x : ℝ, F (x : ℂ)) =
      2 * (Real.pi : ℂ) * R_target + ∫ x : ℝ, F ((x : ℂ) + (η : ℂ) * Complex.I) := by
    have hsum_res : (∑ s ∈ ({z₁, z₂} : Finset ℂ), residue F s) = residue F z₁ + residue F z₂ :=
      Finset.sum_pair hz₁₂
    rw [hsum_res, mul_add, hres1_simp, hres2_simp] at hcontour
    have hR : 2 * (Real.pi : ℂ) *
        (-(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ)))) +
        2 * (Real.pi : ℂ) * (-((((γ : ℂ) * Complex.I) /
          ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
          Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) *
          N ((γ : ℂ) * Complex.I))) = 2 * (Real.pi : ℂ) * R_target := by
      dsimp [R_target]; ring
    rw [hR] at hcontour
    exact eq_add_of_sub_eq hcontour
  let I_rem : ℂ := ∫ ω : ℝ, (Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
    (1 - Complex.I * (ω : ℂ))) * stripMReg u N (ω : ℂ)
  let I_top : ℂ := ∫ x : ℝ, F ((x : ℂ) + (η : ℂ) * Complex.I)
  have hpair : (∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)) - R_target =
      (1 / (2 * (Real.pi : ℂ))) * (I_top - I_rem) := by
    rw [integral_cutoffCosh_mul_eq_fourier hΛ hf_cont hf_int hM_bot_cont hM_bot_int
        (stripMReg_even hN_odd) hf_eq_M,
      integral_ctildeExact_even_fold hM_bot_int (stripMReg_even hN_odd) Λ]
    change (1 / (2 * (Real.pi : ℂ))) * ((∫ x : ℝ, F (x : ℂ)) - I_rem) - R_target =
      (1 / (2 * (Real.pi : ℂ))) * (I_top - I_rem)
    rw [hbot_eq]
    have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi_ne]
    ring
  have hnorm_rem : ‖I_rem‖ ≤ Real.exp (-Λ) * (C_bot * (2 / δ)) := by
    calc ‖I_rem‖
        ≤ ∫ ω : ℝ, ‖(Complex.exp (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))) /
            (1 - Complex.I * (ω : ℂ))) * stripMReg u N (ω : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ω : ℝ, Real.exp (-Λ) * (C_bot * Real.exp (-(δ * |ω|))) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((TauCeti.integrable_exp_neg_mul_abs hδ).const_mul C_bot |>.const_mul _)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [norm_mul, norm_div, Complex.norm_exp,
            show (-(Λ : ℂ) * (1 - Complex.I * (ω : ℂ))).re = -Λ by simp]
          have hden : (1 : ℝ) ≤ ‖1 - Complex.I * (ω : ℂ)‖ := by
            have h1 := one_le_norm_one_add_I_mul_CA (-ω)
            rwa [show 1 + Complex.I * ((-ω : ℝ) : ℂ) = 1 - Complex.I * (ω : ℂ) by
              simp only [Complex.ofReal_neg]; ring] at h1
          exact mul_le_mul (div_le_self (Real.exp_pos _).le hden) (hM_bot ω)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-Λ) * (C_bot * ∫ ω : ℝ, Real.exp (-(δ * |ω|))) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = Real.exp (-Λ) * (C_bot * (2 / δ)) := by
          rw [TauCeti.integral_exp_neg_mul_abs hδ]
  have hnorm_top : ‖I_top‖ ≤ Real.exp (Λ * (1 - η)) * ((C_top / (η - 1)) * (2 / δ)) := by
    calc ‖I_top‖
        ≤ ∫ x : ℝ, ‖F ((x : ℂ) + (η : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (Real.exp (Λ * (1 - η)) / (η - 1)) * (C_top * Real.exp (-(δ * |x|))) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((TauCeti.integrable_exp_neg_mul_abs hδ).const_mul C_top |>.const_mul _)
            (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only [F]
          rw [norm_mul, norm_div, Complex.norm_exp, re_mul_one_add_I_mul_CA]
          have hden : η - 1 ≤ ‖1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)‖ := by
            calc η - 1 = |1 - η| := by rw [abs_of_neg (sub_neg.mpr h1_lt_η)]; ring
              _ = |(1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)).re| := by
                  rw [re_one_add_I_mul_CA]
              _ ≤ ‖1 + Complex.I * ((x : ℂ) + (η : ℂ) * Complex.I)‖ :=
                  Complex.abs_re_le_norm _
          exact mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le hηm1_pos hden)
            (hM_top x) (norm_nonneg _) (div_nonneg (Real.exp_pos _).le hηm1_pos.le)
      _ = Real.exp (Λ * (1 - η)) * ((C_top / (η - 1)) * ∫ x : ℝ, Real.exp (-(δ * |x|))) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; ring
      _ = Real.exp (Λ * (1 - η)) * ((C_top / (η - 1)) * (2 / δ)) := by
          rw [TauCeti.integral_exp_neg_mul_abs hδ]
  have hpi_norm : ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le, one_div]
  change ‖(∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)) - R_target‖ ≤
    (K₁ + K₂) * (Real.exp (-Λ) + Real.exp (Λ * (1 - η)))
  rw [hpair, norm_mul, hpi_norm]
  calc (1 / (2 * Real.pi)) * ‖I_top - I_rem‖
      ≤ (1 / (2 * Real.pi)) * (‖I_top‖ + ‖I_rem‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le I_top I_rem) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) *
          (Real.exp (Λ * (1 - η)) * ((C_top / (η - 1)) * (2 / δ)) +
            Real.exp (-Λ) * (C_bot * (2 / δ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm_top hnorm_rem) (by positivity)
    _ = K₁ * Real.exp (-Λ) + K₂ * Real.exp (Λ * (1 - η)) := by dsimp [K₁, K₂]; ring
    _ ≤ (K₁ + K₂) * Real.exp (-Λ) + (K₁ + K₂) * Real.exp (Λ * (1 - η)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Real.exp_pos _).le)
    _ = (K₁ + K₂) * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by ring

/-- Real-valued version of `stripContour_cutoffCosh_bound` when the target is real. -/
theorem stripContour_cutoffCosh_bound_real {u : ℝ} (hu1 : Real.pi / 3 < u) (hu2 : u < Real.pi / 2)
    {N : ℂ → ℂ} (hN_an : ∀ z : ℂ, AnalyticAt ℂ N z) (hN_odd : ∀ z : ℂ, N (-z) = -N z)
    {C_strip δ : ℝ} (hC_strip : 0 ≤ C_strip) (hδ : 0 < δ)
    (hN_bound : ∀ x y : ℝ, 0 ≤ y → y ≤ (scalingGamma u + 3 / 2) / 2 →
      ‖N ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_strip * Real.exp ((Real.pi - δ) * |x|))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_ft : ∀ ω : ℝ, ω ≠ 0 →
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ) =
        N (ω : ℂ) / (2 * Complex.sinh (((Real.pi - u : ℝ) : ℂ) * (ω : ℂ)) *
          Complex.cosh ((u : ℂ) * (ω : ℂ))))
    {r₀ r₁ : ℝ}
    (hr₀ : -(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) = (r₀ : ℂ))
    (hr₁ : -(((scalingGamma u : ℂ) * Complex.I) /
      ((Real.pi : ℂ) * ((scalingGamma u : ℂ) - 1) *
        (Real.cos (Real.pi * scalingGamma u) : ℂ))) *
      N ((scalingGamma u : ℂ) * Complex.I) = (r₁ : ℂ)) :
    let γ : ℝ := scalingGamma u
    let η : ℝ := (γ + 3 / 2) / 2
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Λ : ℝ, 0 ≤ Λ →
      |(∫ x : ℝ, cutoffCosh Λ x * f x) - (r₀ + r₁ * Real.exp (Λ * (1 - γ)))| ≤
        K * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) := by
  intro γ η
  obtain ⟨K, hK, hbd⟩ := stripContour_cutoffCosh_bound hu1 hu2 hN_an hN_odd hC_strip hδ
    hN_bound hf_cont hf_int hf_ft
  refine ⟨K, hK, fun Λ hΛ ↦ ?_⟩
  have hint_eq : (∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)) =
      ((∫ x : ℝ, cutoffCosh Λ x * f x : ℝ) : ℂ) := by
    have hmul_int : Integrable (fun x : ℝ ↦ cutoffCosh Λ x * f x) := by
      have hfn : (fun x : ℝ ↦ cutoffCosh Λ x * f x) =
          Set.indicator (Set.Icc (-Λ) Λ) (fun x : ℝ ↦ Real.cosh x * f x) := by
        ext x; by_cases hx : x ∈ Set.Icc (-Λ) Λ <;> simp [cutoffCosh_def, hx]
      rw [hfn]
      exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        ((Real.continuous_cosh.mul hf_cont).continuousOn.integrableOn_Icc)
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hmul_int
  have hspec := hbd Λ hΛ
  have hexp_eq : Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) = ((Real.exp (Λ * (1 - γ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_exp]
  change ‖(∫ x : ℝ, (cutoffCosh Λ x : ℂ) * (f x : ℂ)) -
      (-(Complex.I * N Complex.I / (2 * (Real.sin u : ℂ) * (Real.cos u : ℂ))) -
        (((γ : ℂ) * Complex.I) /
          ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
          Complex.exp ((Λ : ℂ) * (1 - (γ : ℂ))) *
          N ((γ : ℂ) * Complex.I))‖ ≤
    K * (Real.exp (-Λ) + Real.exp (Λ * (1 - η))) at hspec
  have hterm : -((((γ : ℂ) * Complex.I) /
      ((Real.pi : ℂ) * ((γ : ℂ) - 1) * (Real.cos (Real.pi * γ) : ℂ))) *
      ((Real.exp (Λ * (1 - γ)) : ℝ) : ℂ) * N ((γ : ℂ) * Complex.I)) =
      (r₁ : ℂ) * ((Real.exp (Λ * (1 - γ)) : ℝ) : ℂ) := by
    linear_combination ((Real.exp (Λ * (1 - γ)) : ℝ) : ℂ) * hr₁
  rw [hint_eq, hr₀, hexp_eq, sub_eq_add_neg (r₀ : ℂ), hterm,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hspec
  exact hspec

end Papers.arxiv_2506_19771

end
