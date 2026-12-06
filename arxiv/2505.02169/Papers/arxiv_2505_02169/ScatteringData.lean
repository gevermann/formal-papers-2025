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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2505_02169.JostSolutions

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Zakharov-Shabat Scattering Coefficients, Eigenvalues, and Scattering Data

This module formalizes the Jost Wronskian normalizations `W[φ̃, φ] = W[ψ̃, ψ] = 1`, unit Euclidean
norms on `ℝ`, linear independence, scattering coefficients `a(ρ)` and `b(ρ)`, unitarity on `ℝ`,
reflection and transmission coefficients `R(ρ)` and `T(ρ)`, discrete eigenvalues `IsZSEigenvalue`,
norming constants `normingConstant`, the `ScatteringData` container, and free-potential evaluations
from Section 2 of Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat
direct and inverse scattering problems* (`arXiv:2505.02169v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex
open scoped Topology

/-! ### 4. Wronskian normalizations, scattering coefficients, and scattering data -/

/-- Wronskian normalization `W[φ̃(r, x); φ(r, x)] = 1` for `r : ℝ`. -/
theorem zsWronskian_zsTilde_zsJostPhi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    zsWronskian (zsTilde (zsJostPhi q) r x) (zsJostPhi q r x) = 1 := by
  have hsol_phi : IsZSSolution q r (zsJostPhi q r) :=
    isZSSolution_zsJostPhi hq_cont hq_int (by simp)
  have hsol_tilde : IsZSSolution q r (zsTilde (zsJostPhi q) r) :=
    isZSSolution_zsTilde_iff.mp (isZSSolution_zsJostPhi hq_cont hq_int (by simp))
  have hconst : ∀ y : ℝ, zsWronskian (zsTilde (zsJostPhi q) r y) (zsJostPhi q r y) =
      zsWronskian (zsTilde (zsJostPhi q) r x) (zsJostPhi q r x) := fun y ↦
    zsWronskian_eq_const hsol_tilde hsol_phi y x
  have hlim1 := tendsto_zsJostPhi_atBot hq_cont hq_int (ρ := (r : ℂ)) (by simp)
  have hlim2' : Tendsto
      (fun y : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (y : ℂ)) • zsJostPhi q (-(r : ℂ)) y)
      atBot (𝓝 ((1 : ℂ), (0 : ℂ))) :=
    (tendsto_zsJostPhi_atBot hq_cont hq_int (ρ := -(r : ℂ)) (by simp)).congr fun y ↦ by
      congr 2; ring
  have hw_cont : Continuous (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ zsWronskian (p.1.2, -p.1.1) p.2) := by
    simp only [zsWronskian_apply]; fun_prop
  have hcomp : Tendsto _ atBot (𝓝 (zsWronskian ((0 : ℂ), -(1 : ℂ)) ((1 : ℂ), (0 : ℂ)))) :=
    hw_cont.continuousAt.tendsto.comp (hlim2'.prodMk_nhds hlim1)
  have h1 : zsWronskian ((0 : ℂ), -(1 : ℂ)) ((1 : ℂ), (0 : ℂ)) = 1 := by simp
  rw [h1] at hcomp
  have hlim_eq : Tendsto
      (fun _y : ℝ ↦ zsWronskian (zsTilde (zsJostPhi q) r x) (zsJostPhi q r x)) atBot (𝓝 1) := by
    refine hcomp.congr fun y ↦ ?_
    rw [← hconst y]
    simp only [Function.comp_apply, zsWronskian_apply, zsTilde_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    have hexp : Complex.exp (-Complex.I * (r : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * (r : ℂ) * (y : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination ((zsJostPhi q (-(r : ℂ)) y).2 * (zsJostPhi q r y).2 +
      (zsJostPhi q (-(r : ℂ)) y).1 * (zsJostPhi q r y).1) * hexp
  exact tendsto_nhds_unique tendsto_const_nhds hlim_eq

/-- Unit Euclidean norm `‖φ₁(r, x)‖² + ‖φ₂(r, x)‖² = 1` for `r : ℝ`. -/
theorem norm_zsJostPhi_sq_add_sq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    ‖(zsJostPhi q r x).1‖ ^ 2 + ‖(zsJostPhi q r x).2‖ ^ 2 = 1 := by
  have hre := congr_arg Complex.re (zsWronskian_zsTilde_zsJostPhi hq_cont hq_int r x)
  rw [zsWronskian_apply, zsTilde_apply, zsJostPhi_neg_real] at hre
  simp only [Complex.star_def, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re] at hre
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; linarith

/-- Unit Euclidean norm `‖ψ₁(r, x)‖² + ‖ψ₂(r, x)‖² = 1` for `r : ℝ`. -/
theorem norm_zsJostPsi_sq_add_sq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    ‖(zsJostPsi q r x).1‖ ^ 2 + ‖(zsJostPsi q r x).2‖ ^ 2 = 1 := by
  rw [zsJostPsi_apply, add_comm]
  exact norm_zsJostPhi_sq_add_sq (hq_cont.comp continuous_neg) hq_int.comp_neg r (-x)

/-- Wronskian normalization `W[ψ̃(r, x); ψ(r, x)] = 1` for `r : ℝ`. -/
theorem zsWronskian_zsTilde_zsJostPsi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    zsWronskian (zsTilde (zsJostPsi q) r x) (zsJostPsi q r x) = 1 := by
  rw [zsWronskian_apply, zsTilde_apply, zsJostPsi_neg_real]
  have hnorm := norm_zsJostPsi_sq_add_sq hq_cont hq_int r x
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnorm
  apply Complex.ext
  · simp only [Complex.star_def, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.one_re]; linarith
  · simp only [Complex.star_def, Complex.sub_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re, Complex.conj_im, Complex.one_im]; ring

/-- Linear independence of `φ̃(r, ·)` and `φ(r, ·)` for `r : ℝ`. -/
theorem linearIndependent_zsTilde_zsJostPhi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    LinearIndependent ℂ ![zsTilde (zsJostPhi q) r, zsJostPhi q r] :=
  linearIndependent_of_zsWronskian_ne_zero (x₀ := 0)
    (by rw [zsWronskian_zsTilde_zsJostPhi hq_cont hq_int r 0]; exact one_ne_zero)

/-- Linear independence of `ψ̃(r, ·)` and `ψ(r, ·)` for `r : ℝ`. -/
theorem linearIndependent_zsTilde_zsJostPsi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    LinearIndependent ℂ ![zsTilde (zsJostPsi q) r, zsJostPsi q r] :=
  linearIndependent_of_zsWronskian_ne_zero (x₀ := 0)
    (by rw [zsWronskian_zsTilde_zsJostPsi hq_cont hq_int r 0]; exact one_ne_zero)

/-- Scattering coefficient `a(ρ) = W[φ(ρ, 0); ψ(ρ, 0)]` for `ρ` in the closed upper half-plane. -/
@[nolint defsWithUnderscore]
noncomputable def scatteringA (q : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  zsWronskian (zsJostPhi q ρ 0) (zsJostPsi q ρ 0)
theorem scatteringA_def :
    scatteringA = fun q ρ ↦ zsWronskian (zsJostPhi q ρ 0) (zsJostPsi q ρ 0) := by rfl
theorem scatteringA_apply (q : ℝ → ℝ) (ρ : ℂ) :
    scatteringA q ρ = zsWronskian (zsJostPhi q ρ 0) (zsJostPsi q ρ 0) := by rfl

/-- Constancy in `x`: `W[φ(ρ, x); ψ(ρ, x)] = a(ρ)` for all `x ∈ ℝ` and `0 ≤ Im ρ`. -/
theorem zsWronskian_zsJostPhi_zsJostPsi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) :
    zsWronskian (zsJostPhi q ρ x) (zsJostPsi q ρ x) = scatteringA q ρ :=
  zsWronskian_eq_const (isZSSolution_zsJostPhi hq_cont hq_int hρ)
    (isZSSolution_zsJostPsi hq_cont hq_int hρ) x 0

/-- Conjugation parity of `a`: `a(-conj ρ) = conj a(ρ)`. -/
theorem scatteringA_neg_star (q : ℝ → ℝ) (ρ : ℂ) :
    scatteringA q (-star ρ) = star (scatteringA q ρ) := by
  rw [scatteringA_apply, scatteringA_apply, zsJostPhi_neg_star, zsJostPsi_neg_star]
  simp [zsWronskian_apply]

/-- Scattering coefficient `b(ρ) = W[ψ̃(ρ, 0); φ(ρ, 0)]` for real spectral parameter `ρ ∈ ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def scatteringB (q : ℝ → ℝ) (ρ : ℝ) : ℂ :=
  zsWronskian (zsTilde (zsJostPsi q) ρ 0) (zsJostPhi q ρ 0)
theorem scatteringB_def :
    scatteringB = fun q (ρ : ℝ) ↦ zsWronskian (zsTilde (zsJostPsi q) ρ 0) (zsJostPhi q ρ 0) := by
  rfl
theorem scatteringB_apply (q : ℝ → ℝ) (ρ : ℝ) :
    scatteringB q ρ = zsWronskian (zsTilde (zsJostPsi q) ρ 0) (zsJostPhi q ρ 0) := by rfl

/-- Constancy in `x`: `W[ψ̃(r, x); φ(r, x)] = b(r)` for all `x ∈ ℝ` and `r ∈ ℝ`. -/
theorem zsWronskian_zsTilde_zsJostPsi_zsJostPhi {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    zsWronskian (zsTilde (zsJostPsi q) r x) (zsJostPhi q r x) = scatteringB q r :=
  zsWronskian_eq_const
    (isZSSolution_zsTilde_iff.mp (isZSSolution_zsJostPsi hq_cont hq_int (by simp)))
    (isZSSolution_zsJostPhi hq_cont hq_int (by simp)) x 0

/-- Conjugation parity of `b`: `b(-r) = conj b(r)` for `r ∈ ℝ`. -/
theorem scatteringB_neg (q : ℝ → ℝ) (r : ℝ) :
    scatteringB q (-r) = star (scatteringB q r) := by
  rw [scatteringB_apply, scatteringB_apply]
  simp only [zsWronskian_apply, zsTilde_apply, ofReal_neg, neg_neg]
  rw [zsJostPhi_neg_real, zsJostPsi_neg_real]; simp

/-- Scattering expansion `φ(r, x) = b(r) ψ(r, x) + a(r) ψ̃(r, x)` on `ℝ`. -/
theorem zsJostPhi_eq_scattering_comb {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    zsJostPhi q r x =
      scatteringB q r • zsJostPsi q r x + scatteringA q r • zsTilde (zsJostPsi q) r x := by
  have hθ : IsZSSolution q r (zsTilde (zsJostPsi q) r) :=
    isZSSolution_zsTilde_iff.mp (isZSSolution_zsJostPsi hq_cont hq_int (by simp))
  have hω : IsZSSolution q r (zsJostPsi q r) := isZSSolution_zsJostPsi hq_cont hq_int (by simp)
  have hη : IsZSSolution q r (zsJostPhi q r) := isZSSolution_zsJostPhi hq_cont hq_int (by simp)
  rw [eq_wronskian_comb_of_isZSSolution hθ hω hη
    (zsWronskian_zsTilde_zsJostPsi hq_cont hq_int r 0) x,
    ← scatteringA_apply, ← scatteringB_apply, add_comm]

/-- Scattering expansion `ψ(r, x) = -a(r) φ̃(r, x) + b(-r) φ(r, x)` on `ℝ`. -/
theorem zsJostPsi_eq_scattering_comb {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) (x : ℝ) :
    zsJostPsi q r x =
      (-scatteringA q r) • zsTilde (zsJostPhi q) r x + scatteringB q (-r) • zsJostPhi q r x := by
  have hθ : IsZSSolution q r (zsTilde (zsJostPhi q) r) :=
    isZSSolution_zsTilde_iff.mp (isZSSolution_zsJostPhi hq_cont hq_int (by simp))
  have hω : IsZSSolution q r (zsJostPhi q r) := isZSSolution_zsJostPhi hq_cont hq_int (by simp)
  have hη : IsZSSolution q r (zsJostPsi q r) := isZSSolution_zsJostPsi hq_cont hq_int (by simp)
  rw [eq_wronskian_comb_of_isZSSolution hθ hω hη
    (zsWronskian_zsTilde_zsJostPhi hq_cont hq_int r 0) x,
    zsWronskian_swap (zsJostPsi q r 0) (zsJostPhi q r 0), ← scatteringA_apply]
  congr 2; rw [scatteringB_apply]; simp [zsWronskian_apply, zsTilde_apply, ofReal_neg]; ring

/-- Unitarity relation `‖a(r)‖² + ‖b(r)‖² = 1` for all `r ∈ ℝ`. -/
theorem norm_scatteringA_sq_add_norm_scatteringB_sq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    ‖scatteringA q r‖ ^ 2 + ‖scatteringB q r‖ ^ 2 = 1 := by
  have hφ := norm_zsJostPhi_sq_add_sq hq_cont hq_int r 0
  have hψ := norm_zsJostPsi_sq_add_sq hq_cont hq_int r 0
  rw [scatteringA_apply, scatteringB_apply, zsWronskian_apply, zsWronskian_apply, zsTilde_apply,
    zsJostPsi_neg_real]
  simp only [← Complex.normSq_eq_norm_sq] at hφ hψ ⊢
  have hbf : Complex.normSq ((zsJostPhi q r 0).1 * (zsJostPsi q r 0).2 -
        (zsJostPhi q r 0).2 * (zsJostPsi q r 0).1) +
      Complex.normSq (star (zsJostPsi q r 0).2 * (zsJostPhi q r 0).2 -
        -star (zsJostPsi q r 0).1 * (zsJostPhi q r 0).1) =
      (Complex.normSq (zsJostPhi q r 0).1 + Complex.normSq (zsJostPhi q r 0).2) *
        (Complex.normSq (zsJostPsi q r 0).1 + Complex.normSq (zsJostPsi q r 0).2) := by
    simp only [Complex.star_def, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im]; ring
  rw [hbf, hφ, hψ, mul_one]

/-- Reflection coefficient `R(ρ) = b(ρ) / a(ρ)` for `ρ ∈ ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def reflectionCoeff (q : ℝ → ℝ) (ρ : ℝ) : ℂ := scatteringB q ρ / scatteringA q ρ
theorem reflectionCoeff_def :
    reflectionCoeff = fun q ρ ↦ scatteringB q ρ / scatteringA q ρ := by rfl
@[simp] theorem reflectionCoeff_apply (q : ℝ → ℝ) (ρ : ℝ) :
    reflectionCoeff q ρ = scatteringB q ρ / scatteringA q ρ := by rfl

/-- Transmission coefficient `T(ρ) = 1 / a(ρ)`. -/
@[nolint defsWithUnderscore]
noncomputable def transmissionCoeff (q : ℝ → ℝ) (ρ : ℂ) : ℂ := (scatteringA q ρ)⁻¹
theorem transmissionCoeff_def : transmissionCoeff = fun q ρ ↦ (scatteringA q ρ)⁻¹ := by rfl
@[simp] theorem transmissionCoeff_apply (q : ℝ → ℝ) (ρ : ℂ) :
    transmissionCoeff q ρ = (scatteringA q ρ)⁻¹ := by rfl

/-- Discrete eigenvalue predicate in the open upper half-plane: `Im ρ > 0` and `a(ρ) = 0`. -/
@[nolint defsWithUnderscore]
def IsZSEigenvalue (q : ℝ → ℝ) (ρ : ℂ) : Prop := 0 < ρ.im ∧ scatteringA q ρ = 0
theorem isZSEigenvalue_def : IsZSEigenvalue = fun q ρ ↦ 0 < ρ.im ∧ scatteringA q ρ = 0 := by rfl
@[simp] theorem isZSEigenvalue_iff {q : ℝ → ℝ} {ρ : ℂ} :
    IsZSEigenvalue q ρ ↔ 0 < ρ.im ∧ scatteringA q ρ = 0 := by rfl

/-- Eigenvalue symmetry across the imaginary axis: `ρ` is an eigenvalue iff `-conj ρ` is. -/
theorem isZSEigenvalue_neg_star_iff {q : ℝ → ℝ} {ρ : ℂ} :
    IsZSEigenvalue q (-star ρ) ↔ IsZSEigenvalue q ρ := by
  rw [isZSEigenvalue_iff, isZSEigenvalue_iff, scatteringA_neg_star, star_eq_zero]; simp

/-- Norming constant `c(ρ)` linking `φ(ρ, x) = c(ρ) ψ(ρ, x)` when `a(ρ) = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def normingConstant (q : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  if (zsJostPsi q ρ 0).1 ≠ 0 then (zsJostPhi q ρ 0).1 / (zsJostPsi q ρ 0).1
  else (zsJostPhi q ρ 0).2 / (zsJostPsi q ρ 0).2
theorem normingConstant_def :
    normingConstant = fun q ρ ↦
      if (zsJostPsi q ρ 0).1 ≠ 0 then (zsJostPhi q ρ 0).1 / (zsJostPsi q ρ 0).1
      else (zsJostPhi q ρ 0).2 / (zsJostPsi q ρ 0).2 := by rfl
theorem normingConstant_apply (q : ℝ → ℝ) (ρ : ℂ) :
    normingConstant q ρ =
      if (zsJostPsi q ρ 0).1 ≠ 0 then (zsJostPhi q ρ 0).1 / (zsJostPsi q ρ 0).1
      else (zsJostPhi q ρ 0).2 / (zsJostPsi q ρ 0).2 := by rfl

/-- When `ψ₁(ρ, 0) ≠ 0`, `normingConstant q ρ = φ₁(ρ, 0) / ψ₁(ρ, 0)`. -/
theorem normingConstant_eq_fst_div {q : ℝ → ℝ} {ρ : ℂ} (hψ₁ : (zsJostPsi q ρ 0).1 ≠ 0) :
    normingConstant q ρ = (zsJostPhi q ρ 0).1 / (zsJostPsi q ρ 0).1 := by
  rw [normingConstant_apply, ite_eq_left_iff.mpr fun h ↦ absurd hψ₁ h]

/-- Conjugation parity of the norming constant: `c(-conj ρ) = conj c(ρ)`. -/
theorem normingConstant_neg_star (q : ℝ → ℝ) (ρ : ℂ) :
    normingConstant q (-star ρ) = star (normingConstant q ρ) := by
  rw [normingConstant_apply, normingConstant_apply, zsJostPhi_neg_star, zsJostPsi_neg_star]
  simp only [star_ne_zero]; split_ifs <;> simp

/-- Whenever `0 ≤ Im ρ` and `a(ρ) = 0`, `φ(ρ, x) = c(ρ) ψ(ρ, x)` for all `x ∈ ℝ` and `c(ρ) ≠ 0`. -/
theorem zsJostPhi_eq_normingConstant_smul {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (ha : scatteringA q ρ = 0) :
    normingConstant q ρ ≠ 0 ∧
      ∀ x : ℝ, zsJostPhi q ρ x = normingConstant q ρ • zsJostPsi q ρ x := by
  have hφ0_ne := zsJostPhi_ne_zero hq_cont hq_int hρ 0
  have hψ0_ne := zsJostPsi_ne_zero hq_cont hq_int hρ 0
  rw [scatteringA_apply, zsWronskian_apply, sub_eq_zero] at ha
  have h0_eq : zsJostPhi q ρ 0 = normingConstant q ρ • zsJostPsi q ρ 0 := by
    rw [normingConstant_apply]; by_cases hψ1 : (zsJostPsi q ρ 0).1 ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hψ1 h]; ext
      · simp [div_mul_cancel₀ _ hψ1]
      · simp only [Prod.smul_snd, smul_eq_mul]
        apply mul_right_cancel₀ hψ1; rw [mul_right_comm, div_mul_cancel₀ _ hψ1, ha]
    · push Not at hψ1
      have hψ2 : (zsJostPsi q ρ 0).2 ≠ 0 := fun hψ2 ↦ hψ0_ne (Prod.ext hψ1 hψ2)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hψ1 h]
      have hφ1 : (zsJostPhi q ρ 0).1 = 0 := by
        rw [hψ1, mul_zero] at ha; exact (mul_eq_zero.mp ha).resolve_right hψ2
      ext <;> simp [hφ1, hψ1, div_mul_cancel₀ _ hψ2]
  have hc_ne : normingConstant q ρ ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_smul] at h0_eq; exact hφ0_ne h0_eq
  exact ⟨hc_ne, (isZSSolution_zsJostPhi hq_cont hq_int hρ).eq_of_apply_eq hq_cont
    ((isZSSolution_zsJostPsi hq_cont hq_int hρ).smul (normingConstant q ρ)) h0_eq⟩

/-- Nonvanishing of the norming constant at any zero of `a(ρ)` in `0 ≤ Im ρ`. -/
theorem normingConstant_ne_zero {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) (ha : scatteringA q ρ = 0) :
    normingConstant q ρ ≠ 0 :=
  (zsJostPhi_eq_normingConstant_smul hq_cont hq_int hρ ha).1

/-- Zeros of `a(ρ)` in `0 ≤ Im ρ` correspond to proportionality of `φ(ρ, ·)` and `ψ(ρ, ·)`. -/
theorem scatteringA_eq_zero_iff {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {ρ : ℂ} (hρ : 0 ≤ ρ.im) :
    scatteringA q ρ = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ x : ℝ, zsJostPhi q ρ x = c • zsJostPsi q ρ x := by
  refine ⟨fun ha ↦ ⟨normingConstant q ρ, zsJostPhi_eq_normingConstant_smul hq_cont hq_int hρ ha⟩,
    fun ⟨c, _, hc⟩ ↦ ?_⟩
  rw [scatteringA_apply, hc 0, zsWronskian_smul_left, zsWronskian_self, mul_zero]

/-- Discrete eigenvalue and norming-constant pair `(ρ_m, c_m)` in the open upper half-plane. -/
@[ext]
structure DiscreteEigenpair where
  /-- Spectral parameter `ρ_m` in the open upper half-plane. -/
  eigenvalue : ℂ
  /-- Norming constant `c(ρ_m)` at `ρ_m`. -/
  norming : ℂ

attribute [nolint defsWithUnderscore] DiscreteEigenpair.eigenvalue DiscreteEigenpair.norming

/-- Zakharov-Shabat scattering data `SD = {a(ρ), b(ρ) (ρ ∈ ℝ); {(ρ_m, c(ρ_m))}}` satisfying
real-axis unitarity and upper half-plane discrete spectrum conditions. -/
@[ext]
structure ScatteringData where
  /-- Transmission-denominator scattering coefficient `a(ρ)` on `ℝ`. -/
  coeffA : ℝ → ℂ
  /-- Reflection-numerator scattering coefficient `b(ρ)` on `ℝ`. -/
  coeffB : ℝ → ℂ
  /-- Real-line unitarity `‖a(r)‖² + ‖b(r)‖² = 1`. -/
  unitarity : ∀ r : ℝ, ‖coeffA r‖ ^ 2 + ‖coeffB r‖ ^ 2 = 1
  /-- Set of discrete upper half-plane eigenpairs `(ρ_m, c(ρ_m))`. -/
  discrete : Set DiscreteEigenpair
  /-- Every discrete eigenvalue lies strictly in the upper half-plane. -/
  im_pos : ∀ p ∈ discrete, 0 < p.eigenvalue.im
  /-- Every norming constant is nonzero. -/
  norming_ne_zero : ∀ p ∈ discrete, p.norming ≠ 0

attribute [nolint defsWithUnderscore]
  ScatteringData.coeffA ScatteringData.coeffB ScatteringData.discrete

/-- Direct Zakharov-Shabat scattering data associated to a continuous `L¹` real potential `q`. -/
@[nolint defsWithUnderscore]
noncomputable def directScatteringData (q : ℝ → ℝ) (hq_cont : Continuous q)
    (hq_int : Integrable q volume) : ScatteringData where
  coeffA := fun r : ℝ ↦ scatteringA q r
  coeffB := scatteringB q
  unitarity := norm_scatteringA_sq_add_norm_scatteringB_sq hq_cont hq_int
  discrete := {p : DiscreteEigenpair |
    IsZSEigenvalue q p.eigenvalue ∧ p.norming = normingConstant q p.eigenvalue}
  im_pos := fun _ hp ↦ hp.1.1
  norming_ne_zero := fun _ hp ↦
    hp.2 ▸ normingConstant_ne_zero hq_cont hq_int hp.1.1.le hp.1.2

@[simp] theorem directScatteringData_coeffA (q : ℝ → ℝ) (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    (directScatteringData q hq_cont hq_int).coeffA r = scatteringA q r := by rfl
@[simp] theorem directScatteringData_coeffB (q : ℝ → ℝ) (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    (directScatteringData q hq_cont hq_int).coeffB r = scatteringB q r := by rfl
theorem directScatteringData_discrete (q : ℝ → ℝ) (hq_cont : Continuous q)
    (hq_int : Integrable q volume) :
    (directScatteringData q hq_cont hq_int).discrete = {p : DiscreteEigenpair |
      IsZSEigenvalue q p.eigenvalue ∧ p.norming = normingConstant q p.eigenvalue} := by rfl
@[simp] theorem mem_directScatteringData_discrete_iff {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {p : DiscreteEigenpair} :
    p ∈ (directScatteringData q hq_cont hq_int).discrete ↔
      IsZSEigenvalue q p.eigenvalue ∧ p.norming = normingConstant q p.eigenvalue := by rfl

/-- For the zero potential, `a(ρ) = 1` for all `ρ ∈ ℂ`. -/
@[simp] theorem scatteringA_zero (ρ : ℂ) : scatteringA 0 ρ = 1 := by
  rw [scatteringA_apply, zsJostPhi_zero, zsJostPsi_zero]; simp

/-- For the zero potential, `b(r) = 0` for all `r ∈ ℝ`. -/
@[simp] theorem scatteringB_zero (r : ℝ) : scatteringB 0 r = 0 := by
  rw [scatteringB_apply, zsTilde_apply, zsJostPhi_zero, zsJostPsi_zero]; simp

/-- The zero potential has no discrete Zakharov-Shabat eigenvalues. -/
theorem not_isZSEigenvalue_zero (ρ : ℂ) : ¬ IsZSEigenvalue 0 ρ := by simp

end Papers.arxiv_2505_02169
