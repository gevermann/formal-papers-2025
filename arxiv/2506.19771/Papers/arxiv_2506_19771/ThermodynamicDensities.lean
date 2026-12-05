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

public import Papers.arxiv_2506_19771.Defs
public import PaperLib.Analysis.Fourier.HyperbolicKernel
public import PaperLib.Analysis.Fourier.HyperbolicResolvent
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Thermodynamic Bethe root densities, total charges, and `MaxC` validity

This module solves the even `L¹(ℝ)` Fredholm equations for bulk, boundary, boundary field,
soliton hole, and short boundary-string density shifts in the Massive Thirring model
(`arXiv:2506.19771v1`, Appendix B), evaluates their exact Fourier transforms and zero-frequency
charges, proves the universal `MaxC` validity criterion across the Trivial phase and mid-gap
sub-phases `A₁`–`A₄`, and proves repairs for three sign/factor discrepancies in `PRB.tex`.

## Main declarations

* `cutoffCosh`, `ctildeExact`, `ctildePaperApprox`, `integral_cexp_mul_cutoffCosh`,
  `norm_ctildeExact_sub_approx_le`: exact cutoff-cosh Fourier transform and `O(e^{-Λ})` bound.
* `rhoBulk`, `rhoBoundarySmooth`, `rhoTrivialField`, `rhoTopNegField`, `rhoTopPosField`,
  `deltaRhoHoleSmooth`, `deltaRhoBoundStateSmooth`, `deltaRhoBoundStateNeg`: Fredholm solutions.
* `bulkTotalCharge`, `maxAllowedCharge`, `abs_bulkTotalCharge_sub_maxAllowedCharge_le`:
  bulk root count and `MaxC` bound.
* `trivialCC_below_maxC_iff`, `trivialOrig_below_maxC_iff`, `addBS_ketPosOne_below_maxC_iff`,
  `addBS_ketNegOne_below_maxC_iff`, `subPhase_maxC_classification`, `ket_charges_at_zero`: `MaxC`.
* `denba2_posOne_literal_ne`, `gsdenbsa2l_literal_ne`, `maxC_missing_factors`: literal disproofs.

## Source correspondence

`PRB.tex`: Appendix B, lines 610–1181 (`arXiv:2506.19771v1`), Eqs. (\ref{FTforms}),
(\ref{denbulk})–(\ref{denbtr}), (\ref{denhole}), (\ref{denbtop-}), (\ref{denbtop+}),
(\ref{denphi}), (\ref{denba2-1}), (\ref{denba2+1}) (line 1020), (\ref{gsdenbsa2l}) (line 1063 vs.
1067), and (\ref{MaxC}) (line 686). `bulkSource` uses `2 * |m₀|` so `rhoBulk ≥ 0` for all `m₀`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped Convolution

namespace Papers.arxiv_2506_19771

open Fourier (hyperbolicPoissonKernel hyperbolicPoissonSymbol hyperbolicFredholmDenom
  hyperbolicFredholmDenom_of_ne hyperbolicFredholmDenom_zero hyperbolicPoissonKernel_neg
  hyperbolicPoissonSymbol_of_ne integral_cexp_mul_hyperbolicPoissonKernel
  integral_hyperbolicPoissonKernel)

/-! ### 1. Exact Cutoff-Cosh Transform -/

/-- Indicator-truncated hyperbolic cosine on `ℝ`. -/
@[expose] def cutoffCosh (Λ α : ℝ) : ℝ := Set.indicator (Set.Icc (-Λ) Λ) Real.cosh α

/-- Unfolding lemma for `cutoffCosh`. -/
theorem cutoffCosh_def (Λ α : ℝ) :
    cutoffCosh Λ α = Set.indicator (Set.Icc (-Λ) Λ) Real.cosh α := rfl

/-- Evaluation lemma for `cutoffCosh`. -/
theorem cutoffCosh_apply (Λ α : ℝ) :
    cutoffCosh Λ α = if -Λ ≤ α ∧ α ≤ Λ then Real.cosh α else 0 := by
  rw [cutoffCosh_def, Set.indicator_apply]; simp only [Set.mem_Icc]

/-- Symmetry of `cutoffCosh` in the rapidity variable. -/
@[simp] theorem cutoffCosh_even (Λ α : ℝ) : cutoffCosh Λ (-α) = cutoffCosh Λ α := by
  simp only [cutoffCosh_apply, Real.cosh_neg, neg_le_neg_iff, neg_le, and_comm]

/-- Integrability of `cutoffCosh Λ` on `ℝ`. -/
theorem integrable_cutoffCosh (Λ : ℝ) : Integrable (cutoffCosh Λ) :=
  (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    Real.continuous_cosh.continuousOn.integrableOn_Icc

/-- Exact Fourier transform of `cutoffCosh Λ`. -/
@[expose] def ctildeExact (Λ ω : ℝ) : ℂ :=
  (Complex.exp Λ / (2 * (1 + Complex.I * ω)) -
    Complex.exp (-Λ) / (2 * (1 - Complex.I * ω))) * Complex.exp (Complex.I * Λ * ω) +
  (Complex.exp Λ / (2 * (1 - Complex.I * ω)) -
    Complex.exp (-Λ) / (2 * (1 + Complex.I * ω))) * Complex.exp (-Complex.I * Λ * ω)

/-- Unfolding lemma for `ctildeExact`. -/
theorem ctildeExact_def (Λ ω : ℝ) :
    ctildeExact Λ ω =
      (Complex.exp Λ / (2 * (1 + Complex.I * ω)) -
        Complex.exp (-Λ) / (2 * (1 - Complex.I * ω))) * Complex.exp (Complex.I * Λ * ω) +
      (Complex.exp Λ / (2 * (1 - Complex.I * ω)) -
        Complex.exp (-Λ) / (2 * (1 + Complex.I * ω))) * Complex.exp (-Complex.I * Λ * ω) := rfl

/-- Exact value of `ctildeExact` at zero frequency. -/
@[simp] theorem ctildeExact_zero (Λ : ℝ) :
    ctildeExact Λ 0 = (Real.exp Λ - Real.exp (-Λ) : ℂ) := by
  simp [ctildeExact_def]; ring

/-- Large-cutoff asymptotic approximation of the cutoff-cosh transform. -/
@[expose] def ctildePaperApprox (Λ ω : ℝ) : ℂ :=
  (Complex.exp Λ / 2) * (Complex.exp (Complex.I * Λ * ω) / (1 + Complex.I * ω) +
    Complex.exp (-Complex.I * Λ * ω) / (1 - Complex.I * ω))

/-- Unfolding lemma for `ctildePaperApprox`. -/
theorem ctildePaperApprox_def (Λ ω : ℝ) :
    ctildePaperApprox Λ ω = (Complex.exp Λ / 2) *
      (Complex.exp (Complex.I * Λ * ω) / (1 + Complex.I * ω) +
        Complex.exp (-Complex.I * Λ * ω) / (1 - Complex.I * ω)) := rfl

private lemma one_add_I_mul_ne_zero (y : ℝ) : 1 + Complex.I * (y : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

private lemma one_le_norm_one_add_I_mul (y : ℝ) : 1 ≤ ‖1 + Complex.I * (y : ℂ)‖ := by
  rw [show 1 + Complex.I * (y : ℂ) = (1 : ℝ) + (y : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_add_mul_I]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y])

private lemma norm_cexp_I_mul (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (x : ℂ) * (y : ℂ)).re = 0 by simp, Real.exp_zero]

/-- Exact Fourier integral of `cutoffCosh Λ` for nonnegative cutoff `Λ`. -/
theorem integral_cexp_mul_cutoffCosh {Λ : ℝ} (hΛ : 0 ≤ Λ) (ω : ℝ) :
    ∫ α : ℝ, Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) * (cutoffCosh Λ α : ℂ) =
      ctildeExact Λ ω := by
  rw [show (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) * (cutoffCosh Λ α : ℂ)) =
      Set.indicator (Set.Icc (-Λ) Λ)
        (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) * Complex.cosh (α : ℂ)) by
      ext α; by_cases hα : α ∈ Set.Icc (-Λ) Λ <;> simp [cutoffCosh_def, hα, Complex.ofReal_cosh],
    MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  let a₁ : ℂ := 1 + Complex.I * (ω : ℂ)
  let a₂ : ℂ := -(1 - Complex.I * (ω : ℂ))
  have ha₁ : a₁ ≠ 0 := one_add_I_mul_ne_zero ω
  have ha₂ : a₂ ≠ 0 :=
    neg_ne_zero.mpr (by simpa [sub_eq_add_neg] using one_add_I_mul_ne_zero (-ω))
  let F : ℝ → ℂ := fun α ↦
    Complex.exp (a₁ * (α : ℂ)) / (2 * a₁) + Complex.exp (a₂ * (α : ℂ)) / (2 * a₂)
  have hderiv : ∀ α ∈ Set.uIcc (-Λ) Λ, HasDerivAt F
      (Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) * Complex.cosh (α : ℂ)) α := fun α _ ↦ by
    have hof := Complex.ofRealCLM.hasDerivAt (x := α)
    have hval : Complex.exp (a₁ * α) * (a₁ * 1) / (2 * a₁) +
        Complex.exp (a₂ * α) * (a₂ * 1) / (2 * a₂) =
        Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) * Complex.cosh (α : ℂ) := by
      have hc : Complex.cosh (α : ℂ) = (Complex.exp α + Complex.exp (-α)) / 2 :=
        (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by rw [mul_comm, Complex.two_cosh])
      rw [show a₁ * (α : ℂ) = Complex.I * α * ω + α by dsimp [a₁]; ring,
        show a₂ * (α : ℂ) = Complex.I * α * ω + (-α) by dsimp [a₂]; ring,
        Complex.exp_add, Complex.exp_add, hc]
      field_simp [ha₁, ha₂]
    exact hval ▸ (((Complex.hasDerivAt_exp (a₁ * α)).comp α (hof.const_mul a₁)).div_const
      (2 * a₁)).add (((Complex.hasDerivAt_exp (a₂ * α)).comp α (hof.const_mul a₂)).div_const
      (2 * a₂))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp).mul
      (Complex.continuous_cosh.comp Complex.continuous_ofReal)).intervalIntegrable _ _)]
  dsimp only [F, a₁, a₂]
  rw [ctildeExact_def,
    show (1 + Complex.I * (ω : ℂ)) * (Λ : ℂ) = (Λ : ℂ) + Complex.I * Λ * ω by ring,
    show (1 + Complex.I * (ω : ℂ)) * ((-Λ : ℝ) : ℂ) =
      -(Λ : ℂ) + -Complex.I * Λ * ω by push_cast; ring,
    show -(1 - Complex.I * (ω : ℂ)) * (Λ : ℂ) = -(Λ : ℂ) + Complex.I * Λ * ω by ring,
    show -(1 - Complex.I * (ω : ℂ)) * ((-Λ : ℝ) : ℂ) =
      (Λ : ℂ) + -Complex.I * Λ * ω by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    mul_neg, div_neg, div_neg]
  ring

/-- Uniform exponential error bound between `ctildeExact` and `ctildePaperApprox`. -/
theorem norm_ctildeExact_sub_approx_le (Λ ω : ℝ) :
    ‖ctildeExact Λ ω - ctildePaperApprox Λ ω‖ ≤ Real.exp (-Λ) := by
  have h1m : 1 - Complex.I * (ω : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using one_add_I_mul_ne_zero (-ω)
  have hdiff : ctildeExact Λ ω - ctildePaperApprox Λ ω = -(Complex.exp (-Λ) / 2) *
      (Complex.exp (Complex.I * Λ * ω) / (1 - Complex.I * ω) +
        Complex.exp (-Complex.I * Λ * ω) / (1 + Complex.I * ω)) := by
    rw [ctildeExact_def, ctildePaperApprox_def]; field_simp [one_add_I_mul_ne_zero ω, h1m]; ring
  have hsum : ‖Complex.exp (Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 - Complex.I * (ω : ℂ)) +
      Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ)) / (1 + Complex.I * (ω : ℂ))‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_cexp_I_mul Λ ω,
      show ‖Complex.exp (-Complex.I * (Λ : ℂ) * (ω : ℂ))‖ = 1 by
        simpa [neg_mul, mul_neg] using norm_cexp_I_mul Λ (-ω)]
    linarith [one_div_le_one_div_of_le one_pos (show 1 ≤ ‖1 - Complex.I * (ω : ℂ)‖ by
        simpa [sub_eq_add_neg, mul_neg] using one_le_norm_one_add_I_mul (-ω)),
      one_div_le_one_div_of_le one_pos (one_le_norm_one_add_I_mul ω)]
  rw [hdiff, norm_mul, norm_neg, norm_div, ← Complex.ofReal_neg, Complex.norm_exp,
    Complex.ofReal_re, Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-! ### 2. Smooth `L¹(ℝ)` Fredholm Sources and Solutions -/

/-- Canonical `L¹(ℝ)` solution operator for the symmetrized hyperbolic Fredholm equation. -/
@[expose] def fredholmSolve (u : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * F x +
    (Fourier.hyperbolicResolventKernel u ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x

/-- Unfolding lemma for `fredholmSolve`. -/
theorem fredholmSolve_def (u : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    fredholmSolve u F x = (4 * Real.pi)⁻¹ * F x +
      (Fourier.hyperbolicResolventKernel u ⋆[ContinuousLinearMap.mul ℝ ℝ] F) x := rfl

private lemma fredholmSolve_props {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) (hFeven : ∀ x : ℝ, F (-x) = F x) :
    Integrable (fredholmSolve u F) ∧
      (∀ x : ℝ, fredholmSolve u F (-x) = fredholmSolve u F x) ∧
      (∀ x : ℝ, 4 * Real.pi * fredholmSolve u F x +
        ∫ γ : ℝ, (hyperbolicPoissonKernel (2 * u) (x - γ) +
          hyperbolicPoissonKernel (2 * u) (x + γ)) * fredholmSolve u F γ = F x) ∧
      (∀ ω : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (fredholmSolve u F x : ℂ) =
        ((hyperbolicFredholmDenom u ω)⁻¹ : ℂ) *
          ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (F x : ℂ)) :=
  Fourier.hyperbolicFredholm_even_exists hu0 hupi hF hFeven

private lemma fredholmSolve_int {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) (hFe : ∀ x, F (-x) = F x) :
    Integrable (fredholmSolve u F) := (fredholmSolve_props hu0 hupi hF hFe).1

private lemma fredholmSolve_even {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) (hFe : ∀ x, F (-x) = F x) (x : ℝ) :
  fredholmSolve u F (-x) = fredholmSolve u F x := (fredholmSolve_props hu0 hupi hF hFe).2.1 x

private lemma fredholmSolve_eq {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F : ℝ → ℝ} (hF : Integrable F) (hFe : ∀ x, F (-x) = F x) (x : ℝ) :
    4 * Real.pi * fredholmSolve u F x +
      ∫ γ : ℝ, (hyperbolicPoissonKernel (2 * u) (x - γ) +
        hyperbolicPoissonKernel (2 * u) (x + γ)) * fredholmSolve u F γ = F x :=
  (fredholmSolve_props hu0 hupi hF hFe).2.2.1 x

/-- Uniqueness of even `L¹(ℝ)` solutions to the symmetrized hyperbolic Fredholm equation. -/
theorem fredholmSolve_unique {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F ρ : ℝ → ℝ} (hF : Integrable F) (hFeven : ∀ x : ℝ, F (-x) = F x)
    (hρ_int : Integrable ρ) (hρ_even : ∀ x : ℝ, ρ (-x) = ρ x)
    (heq : ∀ x : ℝ, 4 * Real.pi * ρ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * ρ γ = F x) :
    ∀ x : ℝ, ρ x = fredholmSolve u F x := by
  let K := hyperbolicPoissonKernel (2 * u)
  have hcos := Fourier.cos_lt_one_of_mem_Ioo (y := 2 * u) (by linarith) (by linarith)
  have hconv : ∀ (g : ℝ → ℝ), Integrable g → (∀ γ : ℝ, g (-γ) = g γ) → ∀ x : ℝ,
      ∫ γ : ℝ, (K (x - γ) + K (x + γ)) * g γ =
        2 * (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
    intro g hg_int hg_even x
    have hi (s : ℝ → ℝ) (hs : Continuous s) : Integrable (fun γ : ℝ ↦ K (s γ) * g γ) :=
      hg_int.bdd_mul
        ((Fourier.continuous_hyperbolicPoissonKernel hcos).comp hs).aestronglyMeasurable
        (Filter.Eventually.of_forall fun γ ↦ by
          simpa [Real.norm_eq_abs] using Fourier.abs_hyperbolicPoissonKernel_le hcos (s γ))
    have h1 : (∫ γ : ℝ, K (x - γ) * g γ) = (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
      simp only [MeasureTheory.convolution_mul]
      rw [← MeasureTheory.integral_sub_left_eq_self (fun t : ℝ ↦ K t * g (x - t)) volume x]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by ring_nf)
    have h2 : (∫ γ : ℝ, K (x + γ) * g γ) = (K ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
      rw [← integral_neg_eq_self (fun γ : ℝ ↦ K (x + γ) * g γ) volume, ← h1]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun γ ↦ by dsimp; rw [hg_even γ]; ring_nf)
    rw [show (fun γ : ℝ ↦ (K (x - γ) + K (x + γ)) * g γ) =
        fun γ : ℝ ↦ K (x - γ) * g γ + K (x + γ) * g γ by ext γ; ring,
      MeasureTheory.integral_add (hi (fun γ ↦ x - γ) (continuous_const.sub continuous_id))
        (hi (fun γ ↦ x + γ) (continuous_const.add continuous_id)), h1, h2]; ring
  have hsol := fredholmSolve_props hu0 hupi hF hFeven
  exact Fourier.hyperbolicFredholm_unique (F := F) hu0 hupi hρ_int hsol.1
    (fun x ↦ by rw [← hconv ρ hρ_int hρ_even x]; exact heq x)
    (fun x ↦ by rw [← hconv (fredholmSolve u F) hsol.1 hsol.2.1 x]; exact hsol.2.2.1 x)

private lemma regionI_neg {u φ : ℝ} (h : InRegionI u φ) : InRegionI u (-φ) := by
  have hI := (inRegionI_iff u φ).mp h; exact (inRegionI_iff u (-φ)).mpr ⟨by linarith, by linarith⟩

private lemma sinh_add_sinh_eq (a b : ℝ) :
    Real.sinh a + Real.sinh b = 2 * Real.sinh ((a + b) / 2) * Real.cosh ((a - b) / 2) := by
  apply Complex.ofReal_injective; push_cast
  have ha : Complex.sinh (a : ℂ) =
      Complex.sinh (((a : ℂ) + b) / 2 + ((a : ℂ) - b) / 2) := congrArg Complex.sinh (by ring)
  have hb : Complex.sinh (b : ℂ) =
      Complex.sinh (((a : ℂ) + b) / 2 - ((a : ℂ) - b) / 2) := congrArg Complex.sinh (by ring)
  rw [ha, hb, Complex.sinh_add, Complex.sinh_sub]; ring

private lemma sinh_pi_ne {ω : ℝ} (hω : ω ≠ 0) : Real.sinh (Real.pi * ω) ≠ 0 :=
  Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hω)

private lemma sinh_pi_add_sinh_sub_ne_zero {u ω : ℝ} (hupi : u < Real.pi) (hω : ω ≠ 0) :
    Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω) ≠ 0 := by
  have hpos := Fourier.hyperbolicFredholmDenom_pos hupi ω
  rw [hyperbolicFredholmDenom_of_ne u hω] at hpos; intro h0; simp [h0] at hpos

private lemma integrable_poisson (y : ℝ) (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) :
    Integrable (hyperbolicPoissonKernel y) :=
  Fourier.integrable_hyperbolicPoissonKernel (Fourier.cos_lt_one_of_mem_Ioo hy0 hy2)

private lemma integrable_cexp_mul_ofReal {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (f x : ℂ)) :=
  hf.ofReal.bdd_mul (c := 1)
    ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).cexp
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ by rw [norm_cexp_I_mul])

private lemma integrable_cexp_poisson (y : ℝ) (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) (ω : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
      (hyperbolicPoissonKernel y x : ℂ)) :=
  integrable_cexp_mul_ofReal (integrable_poisson y hy0 hy2) ω

private lemma integral_ofReal_cexp_zero {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ x : ℝ, (f x : ℂ) = ((∫ x : ℝ, f x : ℝ) : ℂ) := by
  simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf

private lemma integral_add_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : ℝ → E} (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    ∫ x : ℝ, (f x + g x - h x) = (∫ x : ℝ, f x) + (∫ x : ℝ, g x) - ∫ x : ℝ, h x :=
  calc ∫ x : ℝ, (f x + g x - h x) = ∫ x : ℝ, (f + g) x - h x := rfl
    _ = (∫ x : ℝ, (f + g) x) - ∫ x : ℝ, h x := MeasureTheory.integral_sub (hf.add hg) hh
    _ = (∫ x : ℝ, f x) + (∫ x : ℝ, g x) - ∫ x : ℝ, h x := by
      rw [show (∫ x : ℝ, (f + g) x) = ∫ x : ℝ, f x + g x from rfl,
        MeasureTheory.integral_add hf hg]

private lemma fredholmSolve_scale_fourier {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F g : ℝ → ℝ} (c : ℝ) (hFdef : ∀ x, F x = c * g x) (hF : Integrable F)
    (hFeven : ∀ x : ℝ, F (-x) = F x) {ω : ℝ} {v r : ℂ}
    (hsrc : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (g x : ℂ) = v)
    (hr : ((hyperbolicFredholmDenom u ω)⁻¹ : ℂ) * ((c : ℂ) * v) = r) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (fredholmSolve u F x : ℂ) = r := by
  have hF_eq : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (F x : ℂ) =
      (c : ℂ) * v := by
    simp_rw [hFdef, Complex.ofReal_mul, mul_left_comm _ (c : ℂ)]
    rw [MeasureTheory.integral_const_mul, hsrc]
  rw [(fredholmSolve_props hu0 hupi hF hFeven).2.2.2 ω, hF_eq, hr]

private lemma fredholmSolve_scale_fourier_real {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F g : ℝ → ℝ} (c : ℝ) (hFdef : ∀ x, F x = c * g x) (hF : Integrable F)
    (hFeven : ∀ x : ℝ, F (-x) = F x) {ω s r : ℝ}
    (hsrc : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (g x : ℂ) = (s : ℂ))
    (hr : (hyperbolicFredholmDenom u ω)⁻¹ * (c * s) = r) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (fredholmSolve u F x : ℂ) =
      (r : ℂ) :=
  fredholmSolve_scale_fourier hu0 hupi c hFdef hF hFeven hsrc
    (by rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hr])

private lemma fredholmSolve_scale_integral {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    {F g : ℝ → ℝ} (c : ℝ) (hFdef : ∀ x, F x = c * g x) (hF : Integrable F)
    (hFeven : ∀ x : ℝ, F (-x) = F x) {v : ℝ} (hv : ∫ x : ℝ, g x = v) :
    ∫ x : ℝ, fredholmSolve u F x = (8 * (Real.pi - u))⁻¹ * (c * v) := by
  have hsol := fredholmSolve_props hu0 hupi hF hFeven
  have hft := hsol.2.2.2 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hyperbolicFredholmDenom_zero] at hft
  have hFg : ∫ x : ℝ, F x = c * v := by
    rw [show F = fun x ↦ c * g x from funext hFdef, MeasureTheory.integral_const_mul, hv]
  rw [integral_ofReal_cexp_zero hsol.1, integral_ofReal_cexp_zero hF, hFg,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hft
  exact Complex.ofReal_injective hft

private lemma integral_cexp_poisson_shift (y θ ω : ℝ) (hy0 : 0 < y) (hy2 : y < 2 * Real.pi) :
    ∫ α : ℝ, Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) *
      (hyperbolicPoissonKernel y (α - θ) : ℂ) =
      Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)) * (hyperbolicPoissonSymbol y ω : ℂ) := by
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (hyperbolicPoissonKernel y x : ℂ)
  rw [show (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) *
        (hyperbolicPoissonKernel y (α - θ) : ℂ)) =
      fun α : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)) * f (α - θ) by
      ext α; dsimp [f]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self f θ,
    integral_cexp_mul_hyperbolicPoissonKernel (y := y) hy0 hy2 ω]

/-- Bulk Fredholm source `2 |m₀| cutoffCosh Λ`. -/
@[expose] def bulkSource (m₀ Λ α : ℝ) : ℝ := 2 * |m₀| * cutoffCosh Λ α

/-- Unfolding lemma for `bulkSource`. -/
theorem bulkSource_def (m₀ Λ α : ℝ) : bulkSource m₀ Λ α = 2 * |m₀| * cutoffCosh Λ α := rfl

/-- Integrability of `bulkSource`. -/
theorem integrable_bulkSource (m₀ Λ : ℝ) : Integrable (bulkSource m₀ Λ) :=
  (integrable_cutoffCosh Λ).const_mul (2 * |m₀|)

/-- Evenness of `bulkSource`. -/
@[simp] theorem bulkSource_even (m₀ Λ α : ℝ) :
    bulkSource m₀ Λ (-α) = bulkSource m₀ Λ α := by simp [bulkSource_def]

/-- Bulk root density solving the Fredholm equation for `bulkSource`. -/
@[expose] def rhoBulk (m₀ u Λ : ℝ) : ℝ → ℝ := fredholmSolve u (bulkSource m₀ Λ)

/-- Unfolding lemma for `rhoBulk`. -/
theorem rhoBulk_def (m₀ u Λ : ℝ) : rhoBulk m₀ u Λ = fredholmSolve u (bulkSource m₀ Λ) := rfl

/-- Integrability of `rhoBulk`. -/
theorem rhoBulk_integrable {m₀ u Λ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    Integrable (rhoBulk m₀ u Λ) :=
  fredholmSolve_int hu0 hupi (integrable_bulkSource m₀ Λ) (bulkSource_even m₀ Λ)

/-- Evenness of `rhoBulk`. -/
@[simp] theorem rhoBulk_even {m₀ u Λ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (x : ℝ) :
    rhoBulk m₀ u Λ (-x) = rhoBulk m₀ u Λ x :=
  fredholmSolve_even hu0 hupi (integrable_bulkSource m₀ Λ) (bulkSource_even m₀ Λ) x

/-- Pointwise Fredholm equation satisfied by `rhoBulk`. -/
theorem rhoBulk_fredholm_eq {m₀ u Λ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (x : ℝ) :
    4 * Real.pi * rhoBulk m₀ u Λ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * rhoBulk m₀ u Λ γ =
      bulkSource m₀ Λ x :=
  fredholmSolve_eq hu0 hupi (integrable_bulkSource m₀ Λ) (bulkSource_even m₀ Λ) x

/-- Exact Fourier transform of `rhoBulk` away from zero frequency. -/
theorem rhoBulk_fourier_of_ne {m₀ u Λ ω : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (hΛ : 0 ≤ Λ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoBulk m₀ u Λ x : ℂ) =
      (((|m₀| / (2 * Real.pi) : ℝ) : ℂ) *
        ((Real.sinh (Real.pi * ω) /
          (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ)) *
        ctildeExact Λ ω := by
  refine (rhoBulk_def m₀ u Λ) ▸ fredholmSolve_scale_fourier hu0 hupi (2 * |m₀|)
    (bulkSource_def m₀ Λ) (integrable_bulkSource m₀ Λ) (bulkSource_even m₀ Λ)
    (integral_cexp_mul_cutoffCosh hΛ ω) ?_
  rw [hyperbolicFredholmDenom_of_ne u hω]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (sinh_pi_ne hω),
    Complex.ofReal_ne_zero.mpr (sinh_pi_add_sinh_sub_ne_zero hupi hω)]; ring

/-- Exponential error bound between the exact Fourier transform of `rhoBulk` and its
large-cutoff approximation. -/
theorem rhoBulk_fourier_approx_sub_norm_le {m₀ u Λ ω : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (hΛ : 0 ≤ Λ) (hω : ω ≠ 0) :
    ‖(∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoBulk m₀ u Λ x : ℂ)) -
        (((|m₀| / (4 * Real.pi) : ℝ) : ℂ) *
          ((Real.sinh (Real.pi * ω) /
            (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ)) *
          (Complex.exp Λ * (Complex.exp (Complex.I * Λ * ω) / (1 + Complex.I * ω) +
            Complex.exp (-Complex.I * Λ * ω) / (1 - Complex.I * ω)))‖ ≤
      (|m₀| / (2 * Real.pi)) *
        |Real.sinh (Real.pi * ω) /
          (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω))| *
        Real.exp (-Λ) := by
  rw [rhoBulk_fourier_of_ne hu0 hupi hΛ hω]
  set S := Real.sinh (Real.pi * ω) / (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω))
  rw [show (((|m₀| / (2 * Real.pi) : ℝ) : ℂ) * (S : ℂ)) * ctildeExact Λ ω -
      (((|m₀| / (4 * Real.pi) : ℝ) : ℂ) * (S : ℂ)) *
        (Complex.exp Λ * (Complex.exp (Complex.I * Λ * ω) / (1 + Complex.I * ω) +
          Complex.exp (-Complex.I * Λ * ω) / (1 - Complex.I * ω))) =
      (((|m₀| / (2 * Real.pi) * S : ℝ) : ℂ)) * (ctildeExact Λ ω - ctildePaperApprox Λ ω) by
      rw [ctildePaperApprox_def]; push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_ctildeExact_sub_approx_le Λ ω) (by positivity)

/-- Exact zero-frequency integral of `rhoBulk`. -/
theorem rhoBulk_integral {m₀ u Λ : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (hΛ : 0 ≤ Λ) :
    ∫ x : ℝ, rhoBulk m₀ u Λ x = |m₀| * Real.sinh Λ / (2 * (Real.pi - u)) := by
  have hg : ∫ x : ℝ, cutoffCosh Λ x = Real.exp Λ - Real.exp (-Λ) := by
    apply Complex.ofReal_injective
    have hc := integral_cexp_mul_cutoffCosh hΛ 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, ctildeExact_zero,
      ← Complex.ofReal_sub] at hc
    rwa [← integral_ofReal_cexp_zero (integrable_cutoffCosh Λ)]
  rw [rhoBulk_def, fredholmSolve_scale_integral hu0 hupi (2 * |m₀|) (bulkSource_def m₀ Λ)
    (integrable_bulkSource m₀ Λ) (bulkSource_even m₀ Λ) hg, Real.sinh_eq]
  field_simp [sub_ne_zero.mpr hupi.ne']; ring

/-- Smooth boundary Fredholm source `(1/L)(K_{2u} + K_u - K_{π - u})`. -/
@[expose] def boundarySmoothSource (u L α : ℝ) : ℝ :=
  (1 / L) * (Fourier.hyperbolicPoissonKernel (2 * u) α +
    Fourier.hyperbolicPoissonKernel u α - Fourier.hyperbolicPoissonKernel (Real.pi - u) α)

/-- Unfolding lemma for `boundarySmoothSource`. -/
theorem boundarySmoothSource_def (u L α : ℝ) :
    boundarySmoothSource u L α = (1 / L) * (Fourier.hyperbolicPoissonKernel (2 * u) α +
      Fourier.hyperbolicPoissonKernel u α -
      Fourier.hyperbolicPoissonKernel (Real.pi - u) α) := rfl

/-- Integrability of `boundarySmoothSource`. -/
theorem integrable_boundarySmoothSource {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (L : ℝ) :
    Integrable (boundarySmoothSource u L) :=
  (((integrable_poisson (2 * u) (by linarith) (by linarith)).add
    (integrable_poisson u hu0 (by linarith))).sub
    (integrable_poisson (Real.pi - u) (by linarith) (by linarith))).const_mul (1 / L)

/-- Evenness of `boundarySmoothSource`. -/
@[simp] theorem boundarySmoothSource_even (u L α : ℝ) :
    boundarySmoothSource u L (-α) = boundarySmoothSource u L α := by
  simp [boundarySmoothSource_def]

/-- Smooth boundary density solving the Fredholm equation for `boundarySmoothSource`. -/
@[expose] def rhoBoundarySmooth (u L : ℝ) : ℝ → ℝ := fredholmSolve u (boundarySmoothSource u L)

/-- Unfolding lemma for `rhoBoundarySmooth`. -/
theorem rhoBoundarySmooth_def (u L : ℝ) :
    rhoBoundarySmooth u L = fredholmSolve u (boundarySmoothSource u L) := rfl

/-- Integrability of `rhoBoundarySmooth`. -/
theorem rhoBoundarySmooth_integrable {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (L : ℝ) :
    Integrable (rhoBoundarySmooth u L) :=
  fredholmSolve_int hu0 (by linarith) (integrable_boundarySmoothSource hu0 hu2 L)
    (boundarySmoothSource_even u L)

/-- Evenness of `rhoBoundarySmooth`. -/
@[simp] theorem rhoBoundarySmooth_even {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (L x : ℝ) :
    rhoBoundarySmooth u L (-x) = rhoBoundarySmooth u L x :=
  fredholmSolve_even hu0 (by linarith) (integrable_boundarySmoothSource hu0 hu2 L)
    (boundarySmoothSource_even u L) x

/-- Pointwise Fredholm equation satisfied by `rhoBoundarySmooth`. -/
theorem rhoBoundarySmooth_fredholm_eq {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (L x : ℝ) :
    4 * Real.pi * rhoBoundarySmooth u L x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * rhoBoundarySmooth u L γ =
      boundarySmoothSource u L x :=
  fredholmSolve_eq hu0 (by linarith) (integrable_boundarySmoothSource hu0 hu2 L)
    (boundarySmoothSource_even u L) x

/-- Exact Fourier transform of the boundary density away from zero frequency. -/
theorem rhoBoundarySmooth_fourier_of_ne {u L ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hω : ω ≠ 0) :
    -(1 / (2 * (L : ℂ))) +
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoBoundarySmooth u L x : ℂ) =
      (((1 / (2 * L)) *
        (Real.sinh ((Real.pi - u) * ω) - Real.sinh (u * ω) - Real.sinh (Real.pi * ω)) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  have hupi : u < Real.pi := by linarith
  have hsrc : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        ((hyperbolicPoissonKernel (2 * u) x + hyperbolicPoissonKernel u x -
          hyperbolicPoissonKernel (Real.pi - u) x : ℝ) : ℂ) =
      ((hyperbolicPoissonSymbol (2 * u) ω + hyperbolicPoissonSymbol u ω -
        hyperbolicPoissonSymbol (Real.pi - u) ω : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sub, Complex.ofReal_add, mul_sub, mul_add]
    rw [integral_add_sub (integrable_cexp_poisson (2 * u) (by linarith) (by linarith) ω)
        (integrable_cexp_poisson u hu0 (by linarith) ω)
        (integrable_cexp_poisson (Real.pi - u) (by linarith) (by linarith) ω),
      integral_cexp_mul_hyperbolicPoissonKernel (y := 2 * u) (by linarith) (by linarith) ω,
      integral_cexp_mul_hyperbolicPoissonKernel (y := u) hu0 (by linarith) ω,
      integral_cexp_mul_hyperbolicPoissonKernel (y := Real.pi - u) (by linarith) (by linarith) ω]
  rw [rhoBoundarySmooth_def, fredholmSolve_scale_fourier_real hu0 hupi (1 / L)
      (boundarySmoothSource_def u L) (integrable_boundarySmoothSource hu0 hu2 L)
      (boundarySmoothSource_even u L) hsrc rfl,
    show -(1 / (2 * (L : ℂ))) = ((-(1 / (2 * L)) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_add]
  congr 1
  rw [hyperbolicPoissonSymbol_of_ne hω, hyperbolicPoissonSymbol_of_ne hω,
    hyperbolicPoissonSymbol_of_ne hω, hyperbolicFredholmDenom_of_ne u hω,
    show Real.pi - (Real.pi - u) = u by ring]
  by_cases hL : L = 0 <;> [simp [hL];
    (set D := Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)
     have hD : D ≠ 0 := sinh_pi_add_sinh_sub_ne_zero hupi hω
     field_simp [hL, Real.pi_ne_zero, sinh_pi_ne hω, hD]; dsimp only [D]; ring)]

/-- Zero-frequency integral of `rhoBoundarySmooth`. -/
theorem rhoBoundarySmooth_integral {u : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2) (L : ℝ) :
    ∫ x : ℝ, rhoBoundarySmooth u L x = (Real.pi - 2 * u) / (2 * L * (Real.pi - u)) := by
  have hupi : u < Real.pi := by linarith
  have hv : ∫ x : ℝ, (hyperbolicPoissonKernel (2 * u) x +
      hyperbolicPoissonKernel u x - hyperbolicPoissonKernel (Real.pi - u) x) =
      4 * Real.pi - 8 * u := by
    rw [integral_add_sub (integrable_poisson (2 * u) (by linarith) (by linarith))
        (integrable_poisson u hu0 (by linarith))
        (integrable_poisson (Real.pi - u) (by linarith) (by linarith)),
      integral_hyperbolicPoissonKernel (y := 2 * u) (by linarith) (by linarith),
      integral_hyperbolicPoissonKernel (y := u) hu0 (by linarith),
      integral_hyperbolicPoissonKernel (y := Real.pi - u) (by linarith) (by linarith)]; ring
  rw [rhoBoundarySmooth_def, fredholmSolve_scale_integral hu0 hupi (1 / L)
    (boundarySmoothSource_def u L) (integrable_boundarySmoothSource hu0 hu2 L)
    (boundarySmoothSource_even u L) hv]
  by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring)]

/-- Trivial-phase boundary field Fredholm source. -/
@[expose] def trivialFieldSource (u L φ α : ℝ) : ℝ :=
  -(1 / L) * Fourier.hyperbolicAltKernel (u - φ) α

/-- Unfolding lemma for `trivialFieldSource`. -/
theorem trivialFieldSource_def (u L φ α : ℝ) :
    trivialFieldSource u L φ α = -(1 / L) * Fourier.hyperbolicAltKernel (u - φ) α := rfl

/-- Integrability of `trivialFieldSource`. -/
theorem integrable_trivialFieldSource {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (trivialFieldSource u L φ) := by
  have hI := (inRegionI_iff u φ).mp hφ
  have hcos := Fourier.cos_lt_one_of_mem_Ioo (y := Real.pi - (u - φ)) (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at hcos
  exact (Fourier.integrable_hyperbolicAltKernel (by linarith)).const_mul (-(1 / L))

/-- Evenness of `trivialFieldSource`. -/
@[simp] theorem trivialFieldSource_even (u L φ α : ℝ) :
    trivialFieldSource u L φ (-α) = trivialFieldSource u L φ α := by simp [trivialFieldSource_def]

/-- Trivial-phase boundary field density solving the Fredholm equation. -/
@[expose] def rhoTrivialField (u L φ : ℝ) : ℝ → ℝ := fredholmSolve u (trivialFieldSource u L φ)

/-- Unfolding lemma for `rhoTrivialField`. -/
theorem rhoTrivialField_def (u L φ : ℝ) :
    rhoTrivialField u L φ = fredholmSolve u (trivialFieldSource u L φ) := rfl

/-- Integrability of `rhoTrivialField`. -/
theorem rhoTrivialField_integrable {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (rhoTrivialField u L φ) :=
  fredholmSolve_int hu0 (by linarith) (integrable_trivialFieldSource hu0 hu2 hφ L)
    (trivialFieldSource_even u L φ)

/-- Evenness of `rhoTrivialField`. -/
theorem rhoTrivialField_even {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    rhoTrivialField u L φ (-x) = rhoTrivialField u L φ x :=
  fredholmSolve_even hu0 (by linarith) (integrable_trivialFieldSource hu0 hu2 hφ L)
    (trivialFieldSource_even u L φ) x

/-- Pointwise Fredholm equation satisfied by `rhoTrivialField`. -/
theorem rhoTrivialField_fredholm_eq {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    4 * Real.pi * rhoTrivialField u L φ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * rhoTrivialField u L φ γ =
      trivialFieldSource u L φ x :=
  fredholmSolve_eq hu0 (by linarith) (integrable_trivialFieldSource hu0 hu2 hφ L)
    (trivialFieldSource_even u L φ) x

/-- Exact Fourier transform of `rhoTrivialField` away from zero frequency. -/
theorem rhoTrivialField_fourier_of_ne {u L φ ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTrivialField u L φ x : ℂ) =
      (((1 / (2 * L)) * Real.sinh ((u - φ) * ω) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u φ).mp hφ
  refine (rhoTrivialField_def u L φ) ▸ fredholmSolve_scale_fourier_real hu0 hupi (-(1 / L))
    (trivialFieldSource_def u L φ) (integrable_trivialFieldSource hu0 hu2 hφ L)
    (trivialFieldSource_even u L φ)
    (Fourier.integral_cexp_mul_hyperbolicAltKernel (y := u - φ) (by linarith) (by linarith) ω) ?_
  rw [Fourier.hyperbolicAltSymbol_def, ite_eq_right_iff.mpr fun h ↦ absurd h hω,
    hyperbolicFredholmDenom_of_ne u hω]
  field_simp [Real.pi_ne_zero, sinh_pi_ne hω, sinh_pi_add_sinh_sub_ne_zero hupi hω]; ring

/-- Zero-frequency integral of `rhoTrivialField`. -/
theorem rhoTrivialField_integral {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) :
    ∫ x : ℝ, rhoTrivialField u L φ x = (u - φ) / (4 * L * (Real.pi - u)) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u φ).mp hφ
  rw [rhoTrivialField_def, fredholmSolve_scale_integral hu0 hupi (-(1 / L))
    (trivialFieldSource_def u L φ) (integrable_trivialFieldSource hu0 hu2 hφ L)
    (trivialFieldSource_even u L φ)
    (Fourier.integral_hyperbolicAltKernel (y := u - φ) (by linarith) (by linarith))]
  by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring)]

/-- Mid-gap `|-1⟩` boundary field Fredholm source. -/
@[expose] def topNegFieldSource (u L φ α : ℝ) : ℝ :=
  -(1 / L) * Fourier.hyperbolicPoissonKernel (φ + u) α

/-- Unfolding lemma for `topNegFieldSource`. -/
theorem topNegFieldSource_def (u L φ α : ℝ) :
    topNegFieldSource u L φ α = -(1 / L) * Fourier.hyperbolicPoissonKernel (φ + u) α := rfl

/-- Integrability of `topNegFieldSource`. -/
theorem integrable_topNegFieldSource {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (topNegFieldSource u L φ) := by
  have hI := (inRegionI_iff u φ).mp hφ
  exact (integrable_poisson (φ + u) (by linarith) (by linarith)).const_mul (-(1 / L))

/-- Evenness of `topNegFieldSource`. -/
@[simp] theorem topNegFieldSource_even (u L φ α : ℝ) :
    topNegFieldSource u L φ (-α) = topNegFieldSource u L φ α := by simp [topNegFieldSource_def]

/-- Mid-gap `|+1⟩` boundary field Fredholm source. -/
@[expose] def topPosFieldSource (u L φ α : ℝ) : ℝ := topNegFieldSource u L (-φ) α

/-- Unfolding lemma for `topPosFieldSource`. -/
theorem topPosFieldSource_def (u L φ α : ℝ) :
    topPosFieldSource u L φ α = topNegFieldSource u L (-φ) α := rfl

/-- Integrability of `topPosFieldSource`. -/
theorem integrable_topPosFieldSource {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (topPosFieldSource u L φ) :=
  integrable_topNegFieldSource hu0 hu2 (regionI_neg hφ) L

/-- Evenness of `topPosFieldSource`. -/
@[simp] theorem topPosFieldSource_even (u L φ α : ℝ) :
    topPosFieldSource u L φ (-α) = topPosFieldSource u L φ α := by simp [topPosFieldSource_def]

/-- Mid-gap `|-1⟩` boundary field density solving the Fredholm equation. -/
@[expose] def rhoTopNegField (u L φ : ℝ) : ℝ → ℝ := fredholmSolve u (topNegFieldSource u L φ)

/-- Unfolding lemma for `rhoTopNegField`. -/
theorem rhoTopNegField_def (u L φ : ℝ) :
    rhoTopNegField u L φ = fredholmSolve u (topNegFieldSource u L φ) := rfl

/-- Integrability of `rhoTopNegField`. -/
theorem rhoTopNegField_integrable {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (rhoTopNegField u L φ) :=
  fredholmSolve_int hu0 (by linarith) (integrable_topNegFieldSource hu0 hu2 hφ L)
    (topNegFieldSource_even u L φ)

/-- Evenness of `rhoTopNegField`. -/
theorem rhoTopNegField_even {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    rhoTopNegField u L φ (-x) = rhoTopNegField u L φ x :=
  fredholmSolve_even hu0 (by linarith) (integrable_topNegFieldSource hu0 hu2 hφ L)
    (topNegFieldSource_even u L φ) x

/-- Pointwise Fredholm equation satisfied by `rhoTopNegField`. -/
theorem rhoTopNegField_fredholm_eq {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    4 * Real.pi * rhoTopNegField u L φ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * rhoTopNegField u L φ γ =
      topNegFieldSource u L φ x :=
  fredholmSolve_eq hu0 (by linarith) (integrable_topNegFieldSource hu0 hu2 hφ L)
    (topNegFieldSource_even u L φ) x

/-- Exact Fourier transform of `rhoTopNegField` away from zero frequency. -/
theorem rhoTopNegField_fourier_of_ne {u L φ ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopNegField u L φ x : ℂ) =
      ((-(1 / (2 * L)) * Real.sinh ((Real.pi - (φ + u)) * ω) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u φ).mp hφ
  refine (rhoTopNegField_def u L φ) ▸ fredholmSolve_scale_fourier_real hu0 hupi (-(1 / L))
    (topNegFieldSource_def u L φ) (integrable_topNegFieldSource hu0 hu2 hφ L)
    (topNegFieldSource_even u L φ)
    (integral_cexp_mul_hyperbolicPoissonKernel (y := φ + u) (by linarith) (by linarith) ω) ?_
  rw [hyperbolicPoissonSymbol_of_ne hω, hyperbolicFredholmDenom_of_ne u hω]
  field_simp [Real.pi_ne_zero, sinh_pi_ne hω, sinh_pi_add_sinh_sub_ne_zero hupi hω]; ring

/-- Zero-frequency integral of `rhoTopNegField`. -/
theorem rhoTopNegField_integral {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) :
    ∫ x : ℝ, rhoTopNegField u L φ x = -(Real.pi - (φ + u)) / (4 * L * (Real.pi - u)) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u φ).mp hφ
  rw [rhoTopNegField_def, fredholmSolve_scale_integral hu0 hupi (-(1 / L))
    (topNegFieldSource_def u L φ) (integrable_topNegFieldSource hu0 hu2 hφ L)
    (topNegFieldSource_even u L φ)
    (integral_hyperbolicPoissonKernel (y := φ + u) (by linarith) (by linarith))]
  by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring)]

/-- Mid-gap `|+1⟩` boundary field density solving the Fredholm equation. -/
@[expose] def rhoTopPosField (u L φ : ℝ) : ℝ → ℝ := rhoTopNegField u L (-φ)

/-- Unfolding lemma for `rhoTopPosField`. -/
theorem rhoTopPosField_def (u L φ : ℝ) : rhoTopPosField u L φ = rhoTopNegField u L (-φ) := rfl

/-- Integrability of `rhoTopPosField`. -/
theorem rhoTopPosField_integrable {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) : Integrable (rhoTopPosField u L φ) :=
  rhoTopNegField_integrable hu0 hu2 (regionI_neg hφ) L

/-- Evenness of `rhoTopPosField`. -/
theorem rhoTopPosField_even {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    rhoTopPosField u L φ (-x) = rhoTopPosField u L φ x :=
  rhoTopNegField_even hu0 hu2 (regionI_neg hφ) L x

/-- Pointwise Fredholm equation satisfied by `rhoTopPosField`. -/
theorem rhoTopPosField_fredholm_eq {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L x : ℝ) :
    4 * Real.pi * rhoTopPosField u L φ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * rhoTopPosField u L φ γ =
      topPosFieldSource u L φ x :=
  rhoTopNegField_fredholm_eq hu0 hu2 (regionI_neg hφ) L x

/-- Exact Fourier transform of `rhoTopPosField` away from zero frequency. -/
theorem rhoTopPosField_fourier_of_ne {u L φ ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (rhoTopPosField u L φ x : ℂ) =
      ((-(1 / (2 * L)) * Real.sinh ((Real.pi - (u - φ)) * ω) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  simpa [rhoTopPosField_def, sub_eq_add_neg, add_comm] using
    rhoTopNegField_fourier_of_ne hu0 hu2 (regionI_neg hφ) hω

/-- Zero-frequency integral of `rhoTopPosField`. -/
theorem rhoTopPosField_integral {u φ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hφ : InRegionI u φ) (L : ℝ) :
    ∫ x : ℝ, rhoTopPosField u L φ x = -(Real.pi - (u - φ)) / (4 * L * (Real.pi - u)) := by
  simpa [rhoTopPosField_def, sub_eq_add_neg, add_comm] using
    rhoTopNegField_integral hu0 hu2 (regionI_neg hφ) L

/-- Smooth soliton-hole Fredholm source. -/
@[expose] def holeSmoothSource (u L θ α : ℝ) : ℝ :=
  (1 / L) * (Fourier.hyperbolicPoissonKernel (2 * u) (α - θ) +
    Fourier.hyperbolicPoissonKernel (2 * u) (α + θ))

/-- Unfolding lemma for `holeSmoothSource`. -/
theorem holeSmoothSource_def (u L θ α : ℝ) :
    holeSmoothSource u L θ α = (1 / L) * (Fourier.hyperbolicPoissonKernel (2 * u) (α - θ) +
      Fourier.hyperbolicPoissonKernel (2 * u) (α + θ)) := rfl

/-- Integrability of `holeSmoothSource`. -/
theorem integrable_holeSmoothSource {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (L θ : ℝ) :
    Integrable (holeSmoothSource u L θ) := by
  have hK := integrable_poisson (2 * u) (by linarith) (by linarith)
  exact ((hK.comp_sub_right θ).add (hK.comp_add_right θ)).const_mul (1 / L)

/-- Evenness of `holeSmoothSource`. -/
@[simp] theorem holeSmoothSource_even (u L θ α : ℝ) :
    holeSmoothSource u L θ (-α) = holeSmoothSource u L θ α := by
  simp only [holeSmoothSource_def, show (-α) - θ = -(α + θ) by ring,
    show (-α) + θ = -(α - θ) by ring, hyperbolicPoissonKernel_neg]; ring

/-- Smooth soliton-hole shift density solving the Fredholm equation. -/
@[expose] def deltaRhoHoleSmooth (u L θ : ℝ) : ℝ → ℝ :=
  fredholmSolve u (holeSmoothSource u L θ)

/-- Unfolding lemma for `deltaRhoHoleSmooth`. -/
theorem deltaRhoHoleSmooth_def (u L θ : ℝ) :
    deltaRhoHoleSmooth u L θ = fredholmSolve u (holeSmoothSource u L θ) := rfl

/-- Integrability of `deltaRhoHoleSmooth`. -/
theorem deltaRhoHoleSmooth_integrable {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (L θ : ℝ) :
    Integrable (deltaRhoHoleSmooth u L θ) :=
  fredholmSolve_int hu0 hupi (integrable_holeSmoothSource hu0 hupi L θ)
    (holeSmoothSource_even u L θ)

/-- Evenness of `deltaRhoHoleSmooth`. -/
@[simp] theorem deltaRhoHoleSmooth_even {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (L θ x : ℝ) :
    deltaRhoHoleSmooth u L θ (-x) = deltaRhoHoleSmooth u L θ x :=
  fredholmSolve_even hu0 hupi (integrable_holeSmoothSource hu0 hupi L θ)
    (holeSmoothSource_even u L θ) x

/-- Pointwise Fredholm equation satisfied by `deltaRhoHoleSmooth`. -/
theorem deltaRhoHoleSmooth_fredholm_eq {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (L θ x : ℝ) :
    4 * Real.pi * deltaRhoHoleSmooth u L θ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * deltaRhoHoleSmooth u L θ γ =
      holeSmoothSource u L θ x :=
  fredholmSolve_eq hu0 hupi (integrable_holeSmoothSource hu0 hupi L θ)
    (holeSmoothSource_even u L θ) x

/-- Exact Fourier transform of the full soliton-hole density shift away from zero frequency. -/
theorem deltaRhoHole_fourier_of_ne {u L θ ω : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi)
    (hω : ω ≠ 0) :
    -((1 / (2 * (L : ℂ))) *
        (Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)) +
          Complex.exp (-Complex.I * (θ : ℂ) * (ω : ℂ)))) +
      ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) * (deltaRhoHoleSmooth u L θ x : ℂ) =
      ((-(1 / (2 * L)) * (Real.sinh (Real.pi * ω) * Real.cos (θ * ω)) /
        (Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω)) : ℝ) : ℂ) := by
  have hK := integrable_poisson (2 * u) (by linarith) (by linarith)
  have hcos_eq : Complex.exp (Complex.I * (θ : ℂ) * (ω : ℂ)) +
      Complex.exp (-Complex.I * (θ : ℂ) * (ω : ℂ)) = ((2 * Real.cos (θ * ω) : ℝ) : ℂ) := by
    rw [show Complex.I * (θ : ℂ) * (ω : ℂ) = ((θ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (θ : ℂ) * (ω : ℂ) = -((θ * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.two_cos]; push_cast; rfl
  have hsrc : ∫ α : ℝ, Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) *
        ((hyperbolicPoissonKernel (2 * u) (α - θ) +
          hyperbolicPoissonKernel (2 * u) (α + θ) : ℝ) : ℂ) =
      ((2 * Real.cos (θ * ω) * hyperbolicPoissonSymbol (2 * u) ω : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_add, mul_add]
    rw [MeasureTheory.integral_add (integrable_cexp_mul_ofReal (hK.comp_sub_right θ) ω)
        (integrable_cexp_mul_ofReal (hK.comp_add_right θ) ω),
      integral_cexp_poisson_shift (2 * u) θ ω (by linarith) (by linarith),
      show ∫ α : ℝ, Complex.exp (Complex.I * (α : ℂ) * (ω : ℂ)) *
          (hyperbolicPoissonKernel (2 * u) (α + θ) : ℂ) =
          Complex.exp (-Complex.I * (θ : ℂ) * (ω : ℂ)) * (hyperbolicPoissonSymbol (2 * u) ω : ℂ)
        by simpa [sub_neg_eq_add, neg_mul] using
          integral_cexp_poisson_shift (2 * u) (-θ) ω (by linarith) (by linarith),
      ← add_mul, hcos_eq]; push_cast; rfl
  rw [deltaRhoHoleSmooth_def, fredholmSolve_scale_fourier_real hu0 hupi (1 / L)
      (holeSmoothSource_def u L θ) (integrable_holeSmoothSource hu0 hupi L θ)
      (holeSmoothSource_even u L θ) hsrc rfl, hcos_eq,
    show -((1 / (2 * (L : ℂ))) * ((2 * Real.cos (θ * ω) : ℝ) : ℂ)) =
      ((-(1 / (2 * L) * (2 * Real.cos (θ * ω))) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_add]
  congr 1; rw [hyperbolicPoissonSymbol_of_ne hω, hyperbolicFredholmDenom_of_ne u hω]
  have hsum : Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω) =
      2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) := by
    simpa [show (Real.pi * ω + (Real.pi - 2 * u) * ω) / 2 = (Real.pi - u) * ω by ring,
      show (Real.pi * ω - (Real.pi - 2 * u) * ω) / 2 = u * ω by ring] using
      sinh_add_sinh_eq (Real.pi * ω) ((Real.pi - 2 * u) * ω)
  have hSu : Real.sinh ((Real.pi - u) * ω) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hupi.ne') hω)
  rw [hsum, show Real.sinh ((Real.pi - 2 * u) * ω) =
      2 * Real.sinh ((Real.pi - u) * ω) * Real.cosh (u * ω) - Real.sinh (Real.pi * ω) by linarith]
  by_cases hL : L = 0 <;>
    [simp [hL]; (field_simp [hL, Real.pi_ne_zero, sinh_pi_ne hω, hSu,
      (Real.cosh_pos (u * ω)).ne']; ring)]

/-- Zero-frequency integral of `deltaRhoHoleSmooth`. -/
theorem deltaRhoHoleSmooth_integral {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) (L θ : ℝ) :
    ∫ x : ℝ, deltaRhoHoleSmooth u L θ x = (Real.pi - 2 * u) / (2 * L * (Real.pi - u)) := by
  have hK := integrable_poisson (2 * u) (by linarith) (by linarith)
  have hv : ∫ x : ℝ, (hyperbolicPoissonKernel (2 * u) (x - θ) +
      hyperbolicPoissonKernel (2 * u) (x + θ)) = 4 * (Real.pi - 2 * u) := by
    rw [MeasureTheory.integral_add (hK.comp_sub_right θ) (hK.comp_add_right θ),
      MeasureTheory.integral_sub_right_eq_self _ θ, MeasureTheory.integral_add_right_eq_self _ θ,
      integral_hyperbolicPoissonKernel (y := 2 * u) (by linarith) (by linarith)]; ring
  rw [deltaRhoHoleSmooth_def, fredholmSolve_scale_integral hu0 hupi (1 / L)
    (holeSmoothSource_def u L θ) (integrable_holeSmoothSource hu0 hupi L θ)
    (holeSmoothSource_even u L θ) hv]
  by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring)]

/-- Short boundary-string Fredholm source. -/
@[expose] def bsSmoothSource (u L ψ α : ℝ) : ℝ :=
  -(1 / L) * (Fourier.hyperbolicPoissonKernel (3 * u - ψ) α +
    Fourier.hyperbolicPoissonKernel (u + ψ) α)

/-- Unfolding lemma for `bsSmoothSource`. -/
theorem bsSmoothSource_def (u L ψ α : ℝ) :
    bsSmoothSource u L ψ α = -(1 / L) * (Fourier.hyperbolicPoissonKernel (3 * u - ψ) α +
      Fourier.hyperbolicPoissonKernel (u + ψ) α) := rfl

/-- Integrability of `bsSmoothSource`. -/
theorem integrable_bsSmoothSource {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) : Integrable (bsSmoothSource u L ψ) := by
  have hI := (inRegionI_iff u ψ).mp hψ
  exact ((integrable_poisson (3 * u - ψ) (by linarith) (by linarith)).add
    (integrable_poisson (u + ψ) (by linarith) (by linarith))).const_mul (-(1 / L))

/-- Evenness of `bsSmoothSource`. -/
@[simp] theorem bsSmoothSource_even (u L ψ α : ℝ) :
    bsSmoothSource u L ψ (-α) = bsSmoothSource u L ψ α := by simp [bsSmoothSource_def]

/-- Opposite-sign boundary-string source corresponding to the sign typo in the paper. -/
@[expose] def bsNegFieldSource (u L ψ α : ℝ) : ℝ := bsSmoothSource u L (-ψ) α

/-- Unfolding lemma for `bsNegFieldSource`. -/
theorem bsNegFieldSource_def (u L ψ α : ℝ) :
    bsNegFieldSource u L ψ α = bsSmoothSource u L (-ψ) α := rfl

/-- Integrability of `bsNegFieldSource`. -/
theorem integrable_bsNegFieldSource {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) : Integrable (bsNegFieldSource u L ψ) :=
  integrable_bsSmoothSource hu0 hu2 (regionI_neg hψ) L

/-- Evenness of `bsNegFieldSource`. -/
@[simp] theorem bsNegFieldSource_even (u L ψ α : ℝ) :
    bsNegFieldSource u L ψ (-α) = bsNegFieldSource u L ψ α := by simp [bsNegFieldSource_def]

/-- Boundary-string density shift solving the Fredholm equation for `bsSmoothSource`. -/
@[expose] def deltaRhoBoundStateSmooth (u L ψ : ℝ) : ℝ → ℝ :=
  fredholmSolve u (bsSmoothSource u L ψ)

/-- Unfolding lemma for `deltaRhoBoundStateSmooth`. -/
theorem deltaRhoBoundStateSmooth_def (u L ψ : ℝ) :
    deltaRhoBoundStateSmooth u L ψ = fredholmSolve u (bsSmoothSource u L ψ) := rfl

/-- Integrability of `deltaRhoBoundStateSmooth`. -/
theorem deltaRhoBoundStateSmooth_integrable {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) : Integrable (deltaRhoBoundStateSmooth u L ψ) :=
  fredholmSolve_int hu0 (by linarith) (integrable_bsSmoothSource hu0 hu2 hψ L)
    (bsSmoothSource_even u L ψ)

/-- Evenness of `deltaRhoBoundStateSmooth`. -/
theorem deltaRhoBoundStateSmooth_even {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L x : ℝ) :
    deltaRhoBoundStateSmooth u L ψ (-x) = deltaRhoBoundStateSmooth u L ψ x :=
  fredholmSolve_even hu0 (by linarith) (integrable_bsSmoothSource hu0 hu2 hψ L)
    (bsSmoothSource_even u L ψ) x

/-- Pointwise Fredholm equation satisfied by `deltaRhoBoundStateSmooth`. -/
theorem deltaRhoBoundStateSmooth_fredholm_eq {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L x : ℝ) :
    4 * Real.pi * deltaRhoBoundStateSmooth u L ψ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * deltaRhoBoundStateSmooth u L ψ γ =
      bsSmoothSource u L ψ x :=
  fredholmSolve_eq hu0 (by linarith) (integrable_bsSmoothSource hu0 hu2 hψ L)
    (bsSmoothSource_even u L ψ) x

/-- Exact Fourier transform of `deltaRhoBoundStateSmooth` away from zero frequency. -/
theorem deltaRhoBoundState_fourier_of_ne {u L ψ ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (deltaRhoBoundStateSmooth u L ψ x : ℂ) =
      ((-(1 / L) * (Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u - ψ) * ω)) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u ψ).mp hψ
  have hsrc : ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        ((hyperbolicPoissonKernel (3 * u - ψ) x + hyperbolicPoissonKernel (u + ψ) x : ℝ) : ℂ) =
      ((hyperbolicPoissonSymbol (3 * u - ψ) ω + hyperbolicPoissonSymbol (u + ψ) ω : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_add, mul_add]
    rw [MeasureTheory.integral_add
        (integrable_cexp_poisson (3 * u - ψ) (by linarith) (by linarith) ω)
        (integrable_cexp_poisson (u + ψ) (by linarith) (by linarith) ω),
      integral_cexp_mul_hyperbolicPoissonKernel (y := 3 * u - ψ) (by linarith) (by linarith) ω,
      integral_cexp_mul_hyperbolicPoissonKernel (y := u + ψ) (by linarith) (by linarith) ω]
  refine (deltaRhoBoundStateSmooth_def u L ψ) ▸ fredholmSolve_scale_fourier_real hu0 hupi
    (-(1 / L)) (bsSmoothSource_def u L ψ) (integrable_bsSmoothSource hu0 hu2 hψ L)
    (bsSmoothSource_even u L ψ) hsrc ?_
  rw [hyperbolicPoissonSymbol_of_ne hω, hyperbolicPoissonSymbol_of_ne hω,
    hyperbolicFredholmDenom_of_ne u hω]
  have hsinh_sum : Real.sinh ((Real.pi - (3 * u - ψ)) * ω) +
      Real.sinh ((Real.pi - (u + ψ)) * ω) =
      2 * Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u - ψ) * ω) := by
    simpa [show ((Real.pi - (3 * u - ψ)) * ω + (Real.pi - (u + ψ)) * ω) / 2 =
        (Real.pi - 2 * u) * ω by ring,
      show ((Real.pi - (3 * u - ψ)) * ω - (Real.pi - (u + ψ)) * ω) / 2 = -((u - ψ) * ω) by ring,
      Real.cosh_neg] using
      sinh_add_sinh_eq ((Real.pi - (3 * u - ψ)) * ω) ((Real.pi - (u + ψ)) * ω)
  rw [show Real.sinh ((Real.pi - (3 * u - ψ)) * ω) =
      2 * Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u - ψ) * ω) -
        Real.sinh ((Real.pi - (u + ψ)) * ω) by linarith]
  field_simp [Real.pi_ne_zero, sinh_pi_ne hω, sinh_pi_add_sinh_sub_ne_zero hupi hω]; ring

/-- Zero-frequency integral of `deltaRhoBoundStateSmooth`. -/
theorem deltaRhoBoundStateSmooth_integral {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) :
    ∫ x : ℝ, deltaRhoBoundStateSmooth u L ψ x = -(Real.pi - 2 * u) / (2 * L * (Real.pi - u)) := by
  have hupi : u < Real.pi := by linarith
  have hI := (inRegionI_iff u ψ).mp hψ
  have hv : ∫ x : ℝ, (hyperbolicPoissonKernel (3 * u - ψ) x +
      hyperbolicPoissonKernel (u + ψ) x) = 4 * Real.pi - 8 * u := by
    rw [MeasureTheory.integral_add (integrable_poisson (3 * u - ψ) (by linarith) (by linarith))
        (integrable_poisson (u + ψ) (by linarith) (by linarith)),
      integral_hyperbolicPoissonKernel (y := 3 * u - ψ) (by linarith) (by linarith),
      integral_hyperbolicPoissonKernel (y := u + ψ) (by linarith) (by linarith)]; ring
  rw [deltaRhoBoundStateSmooth_def, fredholmSolve_scale_integral hu0 hupi (-(1 / L))
    (bsSmoothSource_def u L ψ) (integrable_bsSmoothSource hu0 hu2 hψ L)
    (bsSmoothSource_even u L ψ) hv]
  by_cases hL : L = 0 <;> [simp [hL]; (field_simp [hL, sub_ne_zero.mpr hupi.ne']; ring)]

/-- Opposite-sign boundary-string shift density `deltaRhoBoundStateSmooth u L (-ψ)`. -/
@[expose] def deltaRhoBoundStateNeg (u L ψ : ℝ) : ℝ → ℝ :=
  deltaRhoBoundStateSmooth u L (-ψ)

/-- Unfolding lemma for `deltaRhoBoundStateNeg`. -/
theorem deltaRhoBoundStateNeg_def (u L ψ : ℝ) :
    deltaRhoBoundStateNeg u L ψ = deltaRhoBoundStateSmooth u L (-ψ) := rfl

/-- Integrability of `deltaRhoBoundStateNeg`. -/
theorem deltaRhoBoundStateNeg_integrable {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) : Integrable (deltaRhoBoundStateNeg u L ψ) :=
  deltaRhoBoundStateSmooth_integrable hu0 hu2 (regionI_neg hψ) L

/-- Evenness of `deltaRhoBoundStateNeg`. -/
theorem deltaRhoBoundStateNeg_even {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L x : ℝ) :
    deltaRhoBoundStateNeg u L ψ (-x) = deltaRhoBoundStateNeg u L ψ x :=
  deltaRhoBoundStateSmooth_even hu0 hu2 (regionI_neg hψ) L x

/-- Pointwise Fredholm equation satisfied by `deltaRhoBoundStateNeg`. -/
theorem deltaRhoBoundStateNeg_fredholm_eq {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L x : ℝ) :
    4 * Real.pi * deltaRhoBoundStateNeg u L ψ x +
      ∫ γ : ℝ, (Fourier.hyperbolicPoissonKernel (2 * u) (x - γ) +
        Fourier.hyperbolicPoissonKernel (2 * u) (x + γ)) * deltaRhoBoundStateNeg u L ψ γ =
      bsNegFieldSource u L ψ x :=
  deltaRhoBoundStateSmooth_fredholm_eq hu0 hu2 (regionI_neg hψ) L x

/-- Exact Fourier transform of `deltaRhoBoundStateNeg` away from zero frequency. -/
theorem deltaRhoBoundStateNeg_fourier_of_ne {u L ψ ω : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (hω : ω ≠ 0) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ω : ℂ)) *
        (deltaRhoBoundStateNeg u L ψ x : ℂ) =
      ((-(1 / L) * (Real.sinh ((Real.pi - 2 * u) * ω) * Real.cosh ((u + ψ) * ω)) /
        (Real.sinh (Real.pi * ω) + Real.sinh ((Real.pi - 2 * u) * ω)) : ℝ) : ℂ) := by
  simpa [deltaRhoBoundStateNeg_def, sub_neg_eq_add] using
    deltaRhoBoundState_fourier_of_ne hu0 hu2 (regionI_neg hψ) hω

/-- Zero-frequency integral of `deltaRhoBoundStateNeg`. -/
theorem deltaRhoBoundStateNeg_integral {u ψ : ℝ} (hu0 : 0 < u) (hu2 : u < Real.pi / 2)
    (hψ : InRegionI u ψ) (L : ℝ) :
    ∫ x : ℝ, deltaRhoBoundStateNeg u L ψ x = -(Real.pi - 2 * u) / (2 * L * (Real.pi - u)) :=
  deltaRhoBoundStateSmooth_integral hu0 hu2 (regionI_neg hψ) L


end Papers.arxiv_2506_19771

end
