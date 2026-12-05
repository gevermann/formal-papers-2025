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

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Analysis.Distribution.Lizorkin
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Definitions for Distributional Fractional Stockwell and Wavelet Transforms

This module defines the operators, test function spaces, distribution spaces, and quasiasymptotic
notions for the formalization of Snježana Maksimović, *Asymptotic results for the distributional
fractional Stockwell and fractional wavelet transforms* (`arXiv:2509.17909v1`) under standard Lean
axioms.

## Main declarations

* `modulateFun`, `dilateFun`, `chirpFun`, `modulateCLM`, `dilateCLM`, `chirpCLM`, `conjSchwartz`:
  modulation, dilation, chirp multiplication, and conjugation on functions and `𝓢(ℝ, ℂ)`.
* `fourierSymm`, `fourierSymmInv`, `fourierSymmCLM`, `fourierSymmInvCLM`: symmetric
  `(2π)^{-1/2}` Fourier transform and inverse on `𝓢(ℝ, ℂ)`.
* `frftCot`, `frftCsc`, `frftConst`, `frftKernel`, `frftFun`: fractional Fourier kernel
  `K_α` and transform `ℱ_α`.
* `stockwellFun`, `stockwellDist`, `frstKernel`, `frstFun`, `frstSynthFun`, `frstDist`:
  classical Stockwell and fractional Stockwell transform `S_g^α` and synthesis operator on
  functions and `𝓢'(ℝ, ℂ)`.
* `waveletFun`, `waveletDist`, `frwtFun`, `frwtSynthFun`, `frwtKernelDist`: classical wavelet
  and fractional wavelet transform `W_g^α` and synthesis operator.
* `ySpace`, `schwartzYSubmodule`, `SchwartzHalfPlane`, `schwartzYPlusSubmodule`,
  `chirpLizorkinSubmodule`: test function spaces `𝓢(𝕐)`, `𝓢(ℝ × ℝ⁺)`, `𝓢₊(𝕐)`, and `𝓢_{0,α}(ℝ)`.
* `distDilate`, `distShift`, `HasQuasiasymptoticAtZero`, `HasLizorkinQuasiasymptoticAtZero`,
  `HasQuasiasymptoticAtTop`, `exists_tempered_extension_of_lizorkin`: distributional scaling,
  translation, quasiasymptotics at `0⁺` and `+∞`, and Hahn–Banach extension.

## Source correspondence

Corresponds to `Asymptotic_results_FRST_and_FRWT.tex`
(`arXiv:2509.17909v1`), Sections 1–4.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2509_17909/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Basic function and Schwartz operators -/

/-- Modulation operator `M_a f (x) = exp (i a x) f (x)` on complex functions on `ℝ`. -/
def modulateFun (a : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) * f x

theorem modulateFun_def (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    modulateFun a f x = Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) * f x := by
  rfl

@[simp]
theorem modulateFun_apply (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    modulateFun a f x = Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) * f x := by
  rfl

/-- Dilation operator `f_ε (x) = f (ε x)` on complex functions on `ℝ`. -/
def dilateFun (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := f (ε * x)

theorem dilateFun_def (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dilateFun ε f x = f (ε * x) := by
  rfl

@[simp]
theorem dilateFun_apply (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    dilateFun ε f x = f (ε * x) := by
  rfl

/-- Quadratic chirp multiplier `x ↦ exp (i c x² / 2)`. -/
def chirpFun (c : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * ((x : ℂ) ^ 2) / 2)

theorem chirpFun_def (c : ℝ) (x : ℝ) :
    chirpFun c x = Complex.exp (Complex.I * (c : ℂ) * ((x : ℂ) ^ 2) / 2) := by
  rfl

theorem chirpFun_apply (c : ℝ) (x : ℝ) :
    chirpFun c x = Complex.exp (Complex.I * (c : ℂ) * ((x : ℂ) ^ 2) / 2) := by
  rfl

@[simp]
theorem norm_chirpFun (c x : ℝ) : ‖chirpFun c x‖ = 1 := by
  rw [chirpFun_apply]
  have hz : Complex.I * (c : ℂ) * ((x : ℂ) ^ 2) / 2 =
      Complex.I * (((c * x ^ 2 / 2 : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hz, Complex.norm_exp_I_mul_ofReal]

@[simp]
theorem chirpFun_zero (x : ℝ) : chirpFun 0 x = 1 := by
  simp [chirpFun_apply]

@[simp]
theorem chirpFun_mul_chirpFun_neg (c x : ℝ) :
    chirpFun c x * chirpFun (-c) x = 1 := by
  simp only [chirpFun_apply, ← Complex.exp_add]
  have h : Complex.I * (c : ℂ) * (x : ℂ) ^ 2 / 2 +
      Complex.I * ((-c : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2 = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero]

@[simp]
theorem star_chirpFun (c x : ℝ) : (starRingEnd ℂ) (chirpFun c x) = chirpFun (-c) x := by
  rw [chirpFun_apply, chirpFun_apply, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_pow, map_ofNat]
  push_cast; ring

/-- Complex conjugation on `ℝ → ℂ` as an `ℝ`-linear map, preserving Schwartz class. -/
def conjSchwartz (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g

theorem conjSchwartz_def (g : 𝓢(ℝ, ℂ)) :
    conjSchwartz g =
      SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap g := by
  rfl

@[simp]
theorem conjSchwartz_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjSchwartz g x = star (g x) := by
  rfl

@[simp]
theorem conjSchwartz_conjSchwartz (g : 𝓢(ℝ, ℂ)) :
    conjSchwartz (conjSchwartz g) = g := by
  ext x; simp

/-- Smoothness and polynomial derivative representation for `x ↦ exp (i P(x))`. -/
private theorem iteratedDeriv_cexp_I_mul_poly (p : Polynomial ℝ) :
    ∀ n : ℕ, ∃ q : Polynomial ℂ, ∀ x : ℝ,
      iteratedDeriv n (fun t : ℝ ↦ Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ))) x =
        q.eval (x : ℂ) * Complex.exp (Complex.I * ((p.eval x : ℝ) : ℂ))
  | 0 => ⟨1, fun x ↦ by simp⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := iteratedDeriv_cexp_I_mul_poly p n
    refine ⟨q.derivative +
      Polynomial.C Complex.I * (p.derivative.map Complex.ofRealHom) * q, fun x ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ))) =
        fun t : ℝ ↦ q.eval (t : ℂ) * Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ)) :=
      funext hq
    rw [hfun]
    have hpoly_deriv : HasDerivAt (fun t : ℝ ↦ q.eval (t : ℂ))
        (q.derivative.eval (x : ℂ)) x := by
      simpa using (q.hasDerivAt (x : ℂ)).comp_ofReal
    have hexp_deriv : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((p.eval x : ℝ) : ℂ)) *
          (Complex.I * ((p.derivative.eval x : ℝ) : ℂ))) x := by
      let pC : Polynomial ℂ := p.map Complex.ofRealHom
      have hp_eval : ∀ r : ℝ, pC.eval (r : ℂ) = ((p.eval r : ℝ) : ℂ) := fun r ↦ by
        simp [pC, Polynomial.eval_eq_sum_range]
      have hp'_eval : (p.derivative.map Complex.ofRealHom).eval (x : ℂ) =
          ((p.derivative.eval x : ℝ) : ℂ) := by
        simp [Polynomial.eval_eq_sum_range]
      have hp0 : HasDerivAt (fun t : ℝ ↦ ((p.eval t : ℝ) : ℂ))
          ((p.derivative.eval x : ℝ) : ℂ) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ pC.eval (t : ℂ)) (pC.derivative.eval (x : ℂ)) x := by
          simpa using (pC.hasDerivAt (x : ℂ)).comp_ofReal
        have hfun_eq : (fun t : ℝ ↦ pC.eval (t : ℂ)) = fun t : ℝ ↦ ((p.eval t : ℝ) : ℂ) :=
          funext hp_eval
        have hval_eq : pC.derivative.eval (x : ℂ) = ((p.derivative.eval x : ℝ) : ℂ) := by
          simpa [pC, Polynomial.derivative_map] using hp'_eval
        rwa [hfun_eq, hval_eq] at h1
      exact (hp0.const_mul Complex.I).cexp
    have hp'_eval : (p.derivative.map Complex.ofRealHom).eval (x : ℂ) =
        ((p.derivative.eval x : ℝ) : ℂ) := by
      simp [Polynomial.eval_eq_sum_range]
    have hprod : HasDerivAt
        (fun t : ℝ ↦ q.eval (t : ℂ) * Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ))) _ x :=
      hpoly_deriv.mul hexp_deriv
    rw [hprod.deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hp'_eval]
    ring

private theorem contDiff_cexp_I_mul_poly (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ))) := by
  have heval : (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i :=
    funext fun t ↦ p.eval_eq_sum_range t
  have hp_real : ContDiff ℝ ∞ (fun t : ℝ ↦ p.eval t) := by
    rw [heval]
    fun_prop
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.I * ((p.eval t : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hp_real)
  exact hp.cexp

/-- Any phase exponential `x ↦ exp (i P(x))` for a real polynomial `P` has temperate growth. -/
theorem hasTemperateGrowth_cexp_I_mul_poly (p : Polynomial ℝ) :
    Function.HasTemperateGrowth
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((p.eval t : ℝ) : ℂ))) := by
  refine ⟨contDiff_cexp_I_mul_poly p, fun n ↦ ?_⟩
  obtain ⟨q, hq⟩ := iteratedDeriv_cexp_I_mul_poly p n
  obtain ⟨C, _, hqbound⟩ : ∃ C ≥ 0, ∀ z : ℂ, ‖q.eval z‖ ≤ C * (1 + ‖z‖) ^ q.natDegree := by
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i‖,
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun z ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := by gcongr; linarith
      _ ≤ (1 + ‖z‖) ^ q.natDegree :=
        pow_le_pow_right₀ (by linarith [norm_nonneg z]) hi_le
  refine ⟨q.natDegree, C, fun x ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hq x, norm_mul,
    Complex.norm_exp_I_mul_ofReal, mul_one]
  simpa using hqbound (x : ℂ)

/-- Modulation `x ↦ exp (i a x)` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_modulate (a : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) := by
  have h := hasTemperateGrowth_cexp_I_mul_poly (Polynomial.C a * Polynomial.X)
  have heq : (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (((Polynomial.C a * Polynomial.X).eval x : ℝ) : ℂ)) := by
    ext x
    simp [mul_assoc]
  rw [heq]
  exact h

/-- Quadratic chirp `x ↦ exp (i c x² / 2)` has temperate growth on `ℝ`. -/
theorem hasTemperateGrowth_chirpFun (c : ℝ) :
    Function.HasTemperateGrowth (chirpFun c) := by
  have h := hasTemperateGrowth_cexp_I_mul_poly (Polynomial.C (c / 2) * Polynomial.X ^ 2)
  have heq : chirpFun c = fun x : ℝ ↦
      Complex.exp (Complex.I * (((Polynomial.C (c / 2) * Polynomial.X ^ 2).eval x : ℝ) : ℂ)) := by
    ext x
    simp only [chirpFun_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    push_cast; ring_nf
  rw [heq]
  exact h

/-- Continuous linear modulation `M_a : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`. -/
def modulateCLM (a : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))

theorem modulateCLM_def (a : ℝ) :
    modulateCLM a =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) := by
  rfl

@[simp]
theorem modulateCLM_apply (a : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modulateCLM a g x = modulateFun a g x := by
  rw [modulateCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate a)]
  rfl

/-- Continuous linear dilation `g ↦ (x ↦ g (ε x))` on `𝓢(ℝ, ℂ)` for `ε ≠ 0`. -/
def dilateCLM (ε : ℝ) (hε : ε ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε))

theorem dilateCLM_def (ε : ℝ) (hε : ε ≠ 0) :
    dilateCLM ε hε =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε)) := by
  rfl

@[simp]
theorem dilateCLM_apply (ε : ℝ) (hε : ε ≠ 0) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilateCLM ε hε g x = dilateFun ε g x := by
  rfl

/-- Continuous linear chirp multiplication `g ↦ chirpFun c * g` on `𝓢(ℝ, ℂ)`. -/
def chirpCLM (c : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (chirpFun c)

theorem chirpCLM_def (c : ℝ) :
    chirpCLM c = SchwartzMap.smulLeftCLM ℂ (chirpFun c) := by
  rfl

@[simp]
theorem chirpCLM_apply (c : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    chirpCLM c g x = chirpFun c x * g x := by
  rw [chirpCLM_def, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpFun c)]
  rfl

/-! ### 2. Symmetric `(2π)^{-1/2}` Fourier transform -/

/-- Symmetric `(2π)^{-1/2}` Fourier transform `ℱ f ξ = (2π)^{-1/2} ∫ x, f x * exp (-i x ξ) dx`. -/
def fourierSymm (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))

theorem fourierSymm_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSymm f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ x : ℝ, f x * Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rfl

/-- Symmetric `(2π)^{-1/2}` inverse Fourier transform
`ℱ⁻¹ f x = (2π)^{-1/2} ∫ ξ, f ξ * exp (i x ξ) dξ`. -/
def fourierSymmInv (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ∫ ξ : ℝ, f ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))

theorem fourierSymmInv_def (f : ℝ → ℂ) (x : ℝ) :
    fourierSymmInv f x = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ ξ : ℝ, f ξ * Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  rfl

/-- Continuous linear symmetric Fourier transform on `𝓢(ℝ, ℂ)`. -/
def fourierSymmCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) • SchwartzMap.fourierPhysCLM ℝ ℂ

/-- Continuous linear symmetric inverse Fourier transform on `𝓢(ℝ, ℂ)`. -/
def fourierSymmInvCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (Real.sqrt (2 * Real.pi) : ℂ) • SchwartzMap.fourierPhysInvCLM ℝ ℂ

@[simp]
theorem fourierSymmCLM_apply (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fourierSymmCLM f ξ = fourierSymm f ξ := by
  simp only [fourierSymmCLM, smul_apply, smul_eq_mul,
    SchwartzMap.fourierPhysCLM_apply_eq_integral, fourierSymm_def]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring_nf

@[simp]
theorem fourierSymmInvCLM_apply (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    fourierSymmInvCLM g x = fourierSymmInv g x := by
  simp only [fourierSymmInvCLM, smul_apply, smul_eq_mul,
    SchwartzMap.fourierPhysInvCLM_apply_eq_integral, fourierSymmInv_def,
    Module.finrank_self, pow_one, Complex.real_smul]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    calc Real.sqrt (2 * Real.pi) * (2 * Real.pi)⁻¹
        = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi))⁻¹ := by
            rw [Real.mul_self_sqrt hpi_pos.le]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by field_simp [hs]
  rw [← mul_assoc, hsqrt]
  congr 1
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring_nf

@[simp]
theorem fourierSymmInvCLM_fourierSymmCLM (f : 𝓢(ℝ, ℂ)) :
    fourierSymmInvCLM (fourierSymmCLM f) = f := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  simp only [fourierSymmInvCLM, fourierSymmCLM, smul_apply, map_smul,
    SchwartzMap.fourierPhysInvCLM_fourierPhysCLM, smul_smul]
  rw [inv_mul_cancel₀ hs, one_smul]

@[simp]
theorem fourierSymmCLM_fourierSymmInvCLM (g : 𝓢(ℝ, ℂ)) :
    fourierSymmCLM (fourierSymmInvCLM g) = g := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpi_pos).ne'
  simp only [fourierSymmInvCLM, fourierSymmCLM, smul_apply, map_smul,
    SchwartzMap.fourierPhysCLM_fourierPhysInvCLM, smul_smul]
  rw [mul_inv_cancel₀ hs, one_smul]

/-! ### 3. Fractional Fourier, Stockwell, and Wavelet operators -/

/-- Fractional Fourier parameter `c₁(α) = cot α`. -/
def frftCot (α : ℝ) : ℝ := Real.cos α / Real.sin α

theorem frftCot_def (α : ℝ) : frftCot α = Real.cos α / Real.sin α := by rfl

/-- Fractional Fourier parameter `c₂(α) = csc α`. -/
def frftCsc (α : ℝ) : ℝ := (Real.sin α)⁻¹

theorem frftCsc_def (α : ℝ) : frftCsc α = (Real.sin α)⁻¹ := by rfl

/-- Normalization constant `C_α = √((1 - i c₁(α)) / (2π))` for `sin α ≠ 0`. -/
def frftConst (α : ℝ) : ℂ :=
  ((1 - Complex.I * (frftCot α : ℂ)) / ((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

theorem frftConst_def (α : ℝ) :
    frftConst α =
      ((1 - Complex.I * (frftCot α : ℂ)) / ((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
  rfl

/-- Non-degenerate fractional Fourier kernel `K_α(x, ξ)` for `α ∉ πℤ`. -/
def frftKernel (α x ξ : ℝ) : ℂ :=
  frftConst α * Complex.exp (Complex.I *
    (((x ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - x * ξ * frftCsc α : ℝ) : ℂ))

theorem frftKernel_def (α x ξ : ℝ) :
    frftKernel α x ξ = frftConst α * Complex.exp (Complex.I *
      (((x ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - x * ξ * frftCsc α : ℝ) : ℂ)) := by
  rfl

/-- Fractional Fourier transform `ℱ_α f (ξ) = ∫ x, f x * K_α(x, ξ) dx`. -/
def frftFun (α : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * frftKernel α x ξ

theorem frftFun_def (α : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    frftFun α f ξ = ∫ x : ℝ, f x * frftKernel α x ξ := by
  rfl

/-- Classical Stockwell transform
`S_g f (x, ξ) = (|ξ| / √(2π)) ∫ t, f t * conj(g(ξ(t-x))) * exp(-i ξ t) dt`. -/
def stockwellFun (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  (((|ξ| : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
    ∫ t : ℝ, f t * star (g (ξ * (t - x))) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))

theorem stockwellFun_def (g f : ℝ → ℂ) (x ξ : ℝ) :
    stockwellFun g f x ξ = (((|ξ| : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
      ∫ t : ℝ, f t * star (g (ξ * (t - x))) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rfl

/-- Fractional Stockwell test kernel `t ↦ |ξ| * conj(g (ξ * (t - x))) * K_α(t, ξ)`. -/
def frstKernel (α : ℝ) (g : ℝ → ℂ) (x ξ t : ℝ) : ℂ :=
  ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) * frftKernel α t ξ

theorem frstKernel_def (α : ℝ) (g : ℝ → ℂ) (x ξ t : ℝ) :
    frstKernel α g x ξ t = ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) * frftKernel α t ξ := by
  rfl

/-- Fractional Stockwell transform `S_g^α f (x, ξ)` on functions `f : ℝ → ℂ`. -/
def frstFun (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ∫ t : ℝ, f t * frstKernel α g x ξ t

theorem frstFun_def (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) :
    frstFun α g f x ξ = ∫ t : ℝ, f t * frstKernel α g x ξ t := by
  rfl

/-- Fractional Stockwell synthesis operator `(S_g^α)* F (t)` on functions `F : ℝ × ℝ → ℂ`. -/
def frstSynthFun (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ((|Real.sin α| : ℝ) : ℂ) * ∫ p : ℝ × ℝ, F p * g (p.2 * (t - p.1)) * frftKernel (-α) t p.2

theorem frstSynthFun_def (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) :
    frstSynthFun α g F t =
      ((|Real.sin α| : ℝ) : ℂ) *
        ∫ p : ℝ × ℝ, F p * g (p.2 * (t - p.1)) * frftKernel (-α) t p.2 := by
  rfl

/-- Classical wavelet transform `W_g f (x, ξ) = ξ^{-1/2} ∫ t, f t * conj(g((t - x)/ξ)) dt`. -/
def waveletFun (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ((Real.sqrt ξ)⁻¹ : ℂ) * ∫ t : ℝ, f t * star (g ((t - x) / ξ))

theorem waveletFun_def (g f : ℝ → ℂ) (x ξ : ℝ) :
    waveletFun g f x ξ = ((Real.sqrt ξ)⁻¹ : ℂ) * ∫ t : ℝ, f t * star (g ((t - x) / ξ)) := by
  rfl

/-- Fractional wavelet transform `W_g^α f (x, ξ)` on functions `f : ℝ → ℂ`. -/
def frwtFun (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  ((Real.sqrt ξ)⁻¹ : ℂ) *
    ∫ t : ℝ, f t * star (g ((t - x) / ξ)) * chirpFun (frftCot α) t * chirpFun (-frftCot α) x

theorem frwtFun_def (α : ℝ) (g f : ℝ → ℂ) (x ξ : ℝ) :
    frwtFun α g f x ξ = ((Real.sqrt ξ)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * star (g ((t - x) / ξ)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) x := by
  rfl

/-- Fractional wavelet synthesis operator `(W_g^α)* F (t)` on functions `F : ℝ × ℝ → ℂ`. -/
def frwtSynthFun (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
    ∫ p : ℝ × ℝ, (if 0 < p.2 then
      F p * g ((t - p.1) / p.2) * chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 *
        ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
    else 0)

theorem frwtSynthFun_def (α : ℝ) (g : ℝ → ℂ) (F : ℝ × ℝ → ℂ) (t : ℝ) :
    frwtSynthFun α g F t = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ p : ℝ × ℝ, (if 0 < p.2 then
        F p * g ((t - p.1) / p.2) * chirpFun (-frftCot α) t * chirpFun (frftCot α) p.1 *
          ((p.2 ^ 2 : ℝ)⁻¹ : ℂ)
      else 0) := by
  rfl

/-! ### 4. Test function spaces `𝓢(𝕐)`, `𝓢(ℝ × ℝ⁺)`, `𝓢₊(𝕐)`, `𝓢_{0,α}(ℝ)` -/

/-- The punctured time-frequency domain `𝕐 = ℝ × (ℝ \ {0})`. -/
def ySpace : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≠ 0}

@[simp]
theorem mem_ySpace_iff (p : ℝ × ℝ) : p ∈ ySpace ↔ p.2 ≠ 0 := by rfl

/-- The upper half-plane `ℝ × ℝ⁺`. -/
def halfPlane : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2}

@[simp]
theorem mem_halfPlane_iff (p : ℝ × ℝ) : p ∈ halfPlane ↔ 0 < p.2 := by rfl

/-- Canonical space `𝓢(𝕐)`: Schwartz functions on `ℝ × ℝ` flat on the frequency axis `ξ = 0`. -/
def schwartzYSubmodule : Submodule ℂ 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.flatSubmodule ℂ {p : ℝ × ℝ | p.2 = 0}

theorem schwartzYSubmodule_def :
    schwartzYSubmodule = SchwartzMap.flatSubmodule ℂ {p : ℝ × ℝ | p.2 = 0} := by
  rfl

@[simp]
theorem mem_schwartzYSubmodule_iff {F : 𝓢(ℝ × ℝ, ℂ)} :
    F ∈ schwartzYSubmodule ↔ ∀ (n : ℕ) (x : ℝ), iteratedFDeriv ℝ n F (x, 0) = 0 := by
  rw [schwartzYSubmodule_def, SchwartzMap.mem_flatSubmodule_iff]
  refine ⟨fun h n x ↦ h n (x, 0) rfl, fun h n p hp ↦ ?_⟩
  rcases p with ⟨x, ξ⟩
  change ξ = 0 at hp
  subst hp
  exact h n x

/-- Repaired upper half-plane Schwartz space `𝓢₊(𝕐)`: functions in `𝓢(ℝ × ℝ, ℂ)` flat on
`{p | p.2 ≤ 0}` (equivalently smooth functions on `ℝ × ℝ⁺` rapidly decaying as `|x| → ∞`,
`ξ → ∞`, and `ξ → 0⁺`). -/
def schwartzYPlusSubmodule : Submodule ℂ 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.flatSubmodule ℂ {p : ℝ × ℝ | p.2 ≤ 0}

theorem schwartzYPlusSubmodule_def :
    schwartzYPlusSubmodule = SchwartzMap.flatSubmodule ℂ {p : ℝ × ℝ | p.2 ≤ 0} := by
  rfl

@[simp]
theorem mem_schwartzYPlusSubmodule_iff {F : 𝓢(ℝ × ℝ, ℂ)} :
    F ∈ schwartzYPlusSubmodule ↔
      ∀ (n : ℕ) (p : ℝ × ℝ), p.2 ≤ 0 → iteratedFDeriv ℝ n F p = 0 := by
  rw [schwartzYPlusSubmodule_def]
  exact SchwartzMap.mem_flatSubmodule_iff

/-- Dual space `𝓢'(𝕐)` of distributions on `schwartzYSubmodule`. -/
abbrev SchwartzYDual := schwartzYSubmodule →L[ℂ] ℂ

/-- Dual space `𝓢₊'(𝕐)` of distributions on `schwartzYPlusSubmodule`. -/
abbrev SchwartzYPlusDual := schwartzYPlusSubmodule →L[ℂ] ℂ

/-- The paper's original half-plane test space `𝓢(ℝ × ℝ⁺)`: smooth functions on `ℝ × ℝ⁺`
whose partial derivatives satisfy `sup_{(x,ξ) ∈ ℝ × ℝ⁺} ξ^s |x^r ∂_ξ^l ∂_x^m F(x, ξ)| < ∞`
for all `m, l, s, r ∈ ℕ`. -/
structure SchwartzHalfPlane where
  /-- Underlying function `ℝ × ℝ → ℂ` (used on `halfPlane`). -/
  toFun : ℝ × ℝ → ℂ
  /-- Smoothness on the open half-plane `ℝ × ℝ⁺`. -/
  smoothOn_halfPlane : ContDiffOn ℝ ∞ toFun halfPlane
  /-- Polynomial decay in `x` and `ξ → +∞` (note: no `ξ^{-s}` weight at `ξ → 0⁺`). -/
  decay : ∀ (m l s r : ℕ), ∃ C : ℝ, ∀ x ξ : ℝ, 0 < ξ →
    ξ ^ s * |x| ^ r * ‖iteratedDeriv l (fun η ↦ iteratedDeriv m (fun y ↦ toFun (y, η)) x) ξ‖ ≤ C

instance : FunLike SchwartzHalfPlane (ℝ × ℝ) ℂ where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

/-- Chirp-Lizorkin test space `𝓢_{0,α}(ℝ)`: functions `φ ∈ 𝓢(ℝ, ℂ)` such that
`t ↦ exp (i cot(α) t² / 2) φ(t)` belongs to `lizorkinSubmodule ℝ`. -/
def chirpLizorkinSubmodule (α : ℝ) : Submodule ℂ 𝓢(ℝ, ℂ) where
  carrier := {φ : 𝓢(ℝ, ℂ) | chirpCLM (frftCot α) φ ∈ SchwartzMap.lizorkinSubmodule ℝ}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ := by
    change chirpCLM (frftCot α) (φ + ψ) ∈ SchwartzMap.lizorkinSubmodule ℝ
    rw [map_add]
    exact (SchwartzMap.lizorkinSubmodule ℝ).add_mem hφ hψ
  smul_mem' c {φ} hφ := by
    change chirpCLM (frftCot α) (c • φ) ∈ SchwartzMap.lizorkinSubmodule ℝ
    rw [map_smul]
    exact (SchwartzMap.lizorkinSubmodule ℝ).smul_mem c hφ

@[simp]
theorem mem_chirpLizorkinSubmodule_iff {α : ℝ} {φ : 𝓢(ℝ, ℂ)} :
    φ ∈ chirpLizorkinSubmodule α ↔
      chirpCLM (frftCot α) φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rfl

/-- Dual space `𝓢'_{0,α}(ℝ)` of continuous linear functionals on `chirpLizorkinSubmodule α`. -/
abbrev ChirpLizorkinDual (α : ℝ) := chirpLizorkinSubmodule α →L[ℂ] ℂ

/-! ### 5. Distributional scaling, translation, and quasiasymptotics -/

/-- Distributional dilation `(f(ε ·)) φ = |ε|⁻¹ * f (φ(· / ε))` for `ε ≠ 0`. -/
def distDilate (ε : ℝ) (hε : ε ≠ 0) (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  (((|ε| : ℝ)⁻¹ : ℝ) : ℂ) •
    PointwiseConvergenceCLM.precomp ℂ (dilateCLM ε⁻¹ (inv_ne_zero hε)) f

theorem distDilate_def (ε : ℝ) (hε : ε ≠ 0) (f : 𝓢'(ℝ, ℂ)) :
    distDilate ε hε f = (((|ε| : ℝ)⁻¹ : ℝ) : ℂ) •
      PointwiseConvergenceCLM.precomp ℂ (dilateCLM ε⁻¹ (inv_ne_zero hε)) f := by
  rfl

@[simp]
theorem distDilate_apply (ε : ℝ) (hε : ε ≠ 0) (f : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    distDilate ε hε f φ = (((|ε| : ℝ)⁻¹ : ℝ) : ℂ) * f (dilateCLM ε⁻¹ (inv_ne_zero hε) φ) := by
  rw [distDilate_def, smul_apply, smul_eq_mul]
  rfl

/-- Distributional translation `(f(x₀ + ·)) φ = f (φ(· - x₀))`. -/
def distShift (x₀ : ℝ) (f : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ x₀) f

theorem distShift_def (x₀ : ℝ) (f : 𝓢'(ℝ, ℂ)) :
    distShift x₀ f =
      PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ x₀) f := by
  rfl

@[simp]
theorem distShift_apply (x₀ : ℝ) (f : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    distShift x₀ f φ = f (SchwartzMap.compSubConstCLM ℂ x₀ φ) := by
  rfl

/-- Dilation preserves `SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem dilateCLM_mem_lizorkinSubmodule {ε : ℝ} (hε : ε ≠ 0) {φ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    dilateCLM ε hε φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff] at hφ ⊢
  intro n v
  let a : ℝ := ∏ i, v i
  have hprod (x : ℝ) : (∏ i, (⟪x, v i⟫ : ℂ)) = (a : ℂ) * (x : ℂ) ^ n := by
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, a, Complex.ofReal_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp_rw [hprod, dilateCLM_apply, dilateFun_apply, mul_assoc]
  rw [integral_const_mul]
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hsub : ∫ x : ℝ, (x : ℂ) ^ n * φ (ε * x) =
      (((ε ^ n * |ε|)⁻¹ : ℝ) : ℂ) * ∫ y : ℝ, (y : ℂ) ^ n * φ y := by
    have hinv : (fun x : ℝ ↦ (x : ℂ) ^ n * φ (ε * x)) =
        fun x : ℝ ↦ ((ε⁻¹ ^ n : ℝ) : ℂ) * ((ε * x : ℝ) : ℂ) ^ n * φ (ε * x) := by
      ext x
      simp only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_mul, mul_pow]
      have hpow : (ε : ℂ)⁻¹ ^ n * (ε : ℂ) ^ n = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n hεC)]
      calc (x : ℂ) ^ n * φ (ε * x)
          = ((ε : ℂ)⁻¹ ^ n * (ε : ℂ) ^ n) * (x : ℂ) ^ n * φ (ε * x) := by rw [hpow, one_mul]
        _ = (ε : ℂ)⁻¹ ^ n * ((ε : ℂ) ^ n * (x : ℂ) ^ n) * φ (ε * x) := by ring
    simp_rw [hinv, mul_assoc, integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun y : ℝ ↦ (y : ℂ) ^ n * φ y) ε]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      abs_inv]
    ring
  have h0 : ∫ y : ℝ, (y : ℂ) ^ n * φ y = 0 := by
    have hv0 := hφ n (fun _ ↦ 1)
    simpa [RCLike.inner_apply] using hv0
  rw [hsub, h0, mul_zero, mul_zero]

/-- Translation preserves `SchwartzMap.lizorkinSubmodule ℝ`. -/
theorem compSubConstCLM_mem_lizorkinSubmodule (x₀ : ℝ) {φ : 𝓢(ℝ, ℂ)}
    (hφ : φ ∈ SchwartzMap.lizorkinSubmodule ℝ) :
    SchwartzMap.compSubConstCLM ℂ x₀ φ ∈ SchwartzMap.lizorkinSubmodule ℝ := by
  rw [SchwartzMap.mem_lizorkinSubmodule_iff] at hφ ⊢
  intro n v
  let a : ℝ := ∏ i, v i
  have hprod (x : ℝ) : (∏ i, (⟪x, v i⟫ : ℂ)) = (a : ℂ) * (x : ℂ) ^ n := by
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, a, Complex.ofReal_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp_rw [hprod, SchwartzMap.compSubConstCLM_apply, mul_assoc]
  rw [integral_const_mul]
  have hsub : ∫ x : ℝ, (x : ℂ) ^ n * φ (x - x₀) =
      ∫ y : ℝ, ((y : ℂ) + (x₀ : ℂ)) ^ n * φ y := by
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ ↦ ((y : ℂ) + (x₀ : ℂ)) ^ n * φ y) x₀
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hshift
    push_cast
    ring_nf
  have hbin : (fun y : ℝ ↦ ((y : ℂ) + (x₀ : ℂ)) ^ n * φ y) =
      fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (x₀ : ℂ) ^ (n - k)) * ((y : ℂ) ^ k * φ y) := by
    ext y
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint (k : ℕ) : Integrable (fun y : ℝ ↦ (y : ℂ) ^ k * φ y) volume := by
    have htg : (fun y : ℝ ↦ (y : ℂ) ^ k).HasTemperateGrowth := by fun_prop
    exact ((SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ) ^ k) φ).integrable
      (μ := volume)).congr (.of_forall fun y ↦ by
        simp [SchwartzMap.smulLeftCLM_apply_apply htg])
  have h0 (k : ℕ) : ∫ y : ℝ, (y : ℂ) ^ k * φ y = 0 := by
    simpa [RCLike.inner_apply] using hφ k (fun _ ↦ 1)
  have hsum : ∀ s : Finset ℕ,
      Integrable (fun y : ℝ ↦ ∑ k ∈ s,
        ((n.choose k : ℂ) * (x₀ : ℂ) ^ (n - k)) * ((y : ℂ) ^ k * φ y)) volume ∧
      ∫ y : ℝ, ∑ k ∈ s,
        ((n.choose k : ℂ) * (x₀ : ℂ) ^ (n - k)) * ((y : ℂ) ^ k * φ y) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine ⟨((hint k).const_mul _).add ih.1, ?_⟩
      rw [integral_add ((hint k).const_mul _) ih.1]
      simp [integral_const_mul, h0, ih.2]
  rw [hsub, hbin, (hsum (Finset.range (n + 1))).2, mul_zero]

/-- Quasiasymptotic behavior at `x₀` as `ε → 0⁺` in `𝓢'(ℝ, ℂ)`:
`f(x₀ + ε x) ~ ε^m L(ε) u(x)` weakly in `𝓢'(ℝ, ℂ)`. -/
def HasQuasiasymptoticAtZero (f u : 𝓢'(ℝ, ℂ)) (x₀ m : ℝ) (L : ℝ → ℝ) : Prop :=
  Asymptotics.IsSlowlyVaryingAtZero L ∧
    ∀ ψ : 𝓢(ℝ, ℂ), Tendsto
      (fun ε : ℝ ↦
        if hε : ε = 0 then 0
        else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * distDilate ε hε (distShift x₀ f) ψ)
      (𝓝[>] (0 : ℝ)) (𝓝 (u ψ))

@[simp]
theorem hasQuasiasymptoticAtZero_iff (f u : 𝓢'(ℝ, ℂ)) (x₀ m : ℝ) (L : ℝ → ℝ) :
    HasQuasiasymptoticAtZero f u x₀ m L ↔
      Asymptotics.IsSlowlyVaryingAtZero L ∧
        ∀ ψ : 𝓢(ℝ, ℂ), Tendsto
          (fun ε : ℝ ↦
            if hε : ε = 0 then 0
            else (((ε ^ m * L ε)⁻¹ : ℝ) : ℂ) * distDilate ε hε (distShift x₀ f) ψ)
          (𝓝[>] (0 : ℝ)) (𝓝 (u ψ)) := by
  rfl

/-- Quasiasymptotic behavior at `x₀` as `ε → 0⁺` in `𝓢₀'(ℝ)`:
`f(x₀ + ε x) ~ ε^m L(ε) u(x)` weakly in `𝓢₀'(ℝ)`. -/
def HasLizorkinQuasiasymptoticAtZero (f u : TemperedDistribution.LizorkinDistribution ℝ ℂ)
    (x₀ m : ℝ) (L : ℝ → ℝ) : Prop :=
  Asymptotics.IsSlowlyVaryingAtZero L ∧
    ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, Tendsto
      (fun ε : ℝ ↦
        if hε : ε = 0 then 0
        else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
          f ⟨SchwartzMap.compSubConstCLM ℂ x₀
            (dilateCLM ε⁻¹ (inv_ne_zero hε) (φ : 𝓢(ℝ, ℂ))),
            compSubConstCLM_mem_lizorkinSubmodule x₀
              (dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hε) φ.2)⟩)
      (𝓝[>] (0 : ℝ)) (𝓝 (u φ))

@[simp]
theorem hasLizorkinQuasiasymptoticAtZero_iff
    (f u : TemperedDistribution.LizorkinDistribution ℝ ℂ) (x₀ m : ℝ) (L : ℝ → ℝ) :
    HasLizorkinQuasiasymptoticAtZero f u x₀ m L ↔
      Asymptotics.IsSlowlyVaryingAtZero L ∧
        ∀ φ : SchwartzMap.lizorkinSubmodule ℝ, Tendsto
          (fun ε : ℝ ↦
            if hε : ε = 0 then 0
            else (((ε ^ m * L ε * |ε|)⁻¹ : ℝ) : ℂ) *
              f ⟨SchwartzMap.compSubConstCLM ℂ x₀
                (dilateCLM ε⁻¹ (inv_ne_zero hε) (φ : 𝓢(ℝ, ℂ))),
                compSubConstCLM_mem_lizorkinSubmodule x₀
                  (dilateCLM_mem_lizorkinSubmodule (inv_ne_zero hε) φ.2)⟩)
          (𝓝[>] (0 : ℝ)) (𝓝 (u φ)) := by
  rfl

/-- Quasiasymptotic behavior at `+∞` as `λ → +∞` in `𝓢'(ℝ, ℂ)`:
`f(λ x) ~ λ^m L(λ) u(x)` weakly in `𝓢'(ℝ, ℂ)`. -/
def HasQuasiasymptoticAtTop (f u : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) : Prop :=
  Asymptotics.IsSlowlyVarying L ∧
    ∀ ψ : 𝓢(ℝ, ℂ), Tendsto
      (fun lam : ℝ ↦
        if hlam : lam = 0 then 0
        else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * distDilate lam hlam f ψ)
      atTop (𝓝 (u ψ))

@[simp]
theorem hasQuasiasymptoticAtTop_iff (f u : 𝓢'(ℝ, ℂ)) (m : ℝ) (L : ℝ → ℝ) :
    HasQuasiasymptoticAtTop f u m L ↔
      Asymptotics.IsSlowlyVarying L ∧
        ∀ ψ : 𝓢(ℝ, ℂ), Tendsto
          (fun lam : ℝ ↦
            if hlam : lam = 0 then 0
            else (((lam ^ m * L lam)⁻¹ : ℝ) : ℂ) * distDilate lam hlam f ψ)
          atTop (𝓝 (u ψ)) := by
  rfl

/-! ### 6. Distributional kernel pairings and admissibility constants -/

/-- Classical Stockwell test Schwartz function
`t ↦ (|ξ| / √(2π)) * conj(g(ξ(t - x))) * exp(-i ξ t)` in `𝓢(ℝ, ℂ)`. -/
def stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : 𝓢(ℝ, ℂ) :=
  if hξ : ξ = 0 then 0
  else
    (((|ξ| : ℝ) / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
      modulateCLM (-ξ)
        (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g)))

theorem stockwellTestSchwartz_apply (g : 𝓢(ℝ, ℂ)) (x ξ t : ℝ) :
    stockwellTestSchwartz g x ξ t =
      (((|ξ| : ℝ) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) *
        star (g (ξ * (t - x))) * Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [stockwellTestSchwartz]
  · simp only [stockwellTestSchwartz, hξ, ↓reduceDIte, smul_apply, smul_eq_mul,
      modulateCLM_apply, modulateFun_apply, SchwartzMap.compSubConstCLM_apply,
      dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
    push_cast
    ring_nf

/-- Distributional classical Stockwell transform `S_g f (x, ξ)` on `f : 𝓢'(ℝ, ℂ)`. -/
def stockwellDist (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) : ℂ :=
  f (stockwellTestSchwartz g x ξ)

theorem stockwellDist_def (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) :
    stockwellDist g f x ξ = f (stockwellTestSchwartz g x ξ) := by
  rfl

/-- Fractional Stockwell test Schwartz function
`t ↦ |ξ| * conj(g(ξ(t - x))) * K_α(t, ξ)` in `𝓢(ℝ, ℂ)`. -/
def frstTestSchwartz (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : 𝓢(ℝ, ℂ) :=
  if hξ : ξ = 0 then 0
  else
    (((‖ξ‖ : ℝ) : ℂ) * frftConst α * chirpFun (frftCot α) ξ) •
      chirpCLM (frftCot α)
        (modulateCLM (-ξ * frftCsc α)
          (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g))))

theorem frstTestSchwartz_apply (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x ξ t : ℝ) :
    frstTestSchwartz α g x ξ t = frstKernel α g x ξ t := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [frstTestSchwartz, frstKernel_def]
  · simp only [frstTestSchwartz, hξ, ↓reduceDIte, smul_apply, smul_eq_mul,
      chirpCLM_apply, modulateCLM_apply, modulateFun_apply,
      SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply,
      conjSchwartz_apply, Real.norm_eq_abs, frstKernel_def, frftKernel_def, chirpFun_apply]
    have hexp : Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
        (Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
          Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (((|ξ| : ℝ) : ℂ) * frftConst α *
            Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2)) *
          (Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
            (Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ)) *
              star (g (ξ * (t - x)))))
        = ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) *
          (frftConst α *
            (Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
              (Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
                Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ))))) := by ring
      _ = ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) *
          (frftConst α * Complex.exp (Complex.I *
            (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ))) := by
          rw [hexp]

/-- Distributional fractional Stockwell transform `S_g^α f (x, ξ)` on `f : 𝓢'(ℝ, ℂ)`. -/
def frstDist (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) : ℂ :=
  f (frstTestSchwartz α g x ξ)

theorem frstDist_def (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) :
    frstDist α g f x ξ = f (frstTestSchwartz α g x ξ) := by
  rfl

/-- Classical wavelet test Schwartz function
`t ↦ ξ^{-1/2} * conj(g((t - x) / ξ))` in `𝓢(ℝ, ℂ)` (defined to be `0` for `ξ ≤ 0`). -/
def waveletTestSchwartz (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : 𝓢(ℝ, ℂ) :=
  if hξ : 0 < ξ then
    (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) •
      SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ.ne') (conjSchwartz g))
  else 0

theorem waveletTestSchwartz_apply_of_pos (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (t : ℝ) :
    waveletTestSchwartz g x ξ t =
      (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * star (g ((t - x) / ξ)) := by
  simp only [waveletTestSchwartz, hξ, ↓reduceDIte, smul_apply, smul_eq_mul,
    SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
  rw [div_eq_inv_mul]

/-- Distributional classical wavelet transform `W_g f (x, ξ)` on `f : 𝓢'(ℝ, ℂ)`. -/
def waveletDist (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) : ℂ :=
  f (waveletTestSchwartz g x ξ)

theorem waveletDist_def (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) :
    waveletDist g f x ξ = f (waveletTestSchwartz g x ξ) := by
  rfl

/-- Fractional wavelet test Schwartz function
`t ↦ ξ^{-1/2} * conj(g((t - x) / ξ)) * exp(i cot(α) (t² - x²) / 2)` in `𝓢(ℝ, ℂ)`
(defined to be `0` for `ξ ≤ 0`). -/
def frwtKernelSchwartz (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x ξ : ℝ) : 𝓢(ℝ, ℂ) :=
  if hξ : 0 < ξ then
    ((((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * chirpFun (-frftCot α) x) •
      chirpCLM (frftCot α)
        (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ⁻¹ (inv_ne_zero hξ.ne') (conjSchwartz g)))
  else 0

theorem frwtKernelSchwartz_apply_of_pos (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ)
    (t : ℝ) :
    frwtKernelSchwartz α g x ξ t =
      (((Real.sqrt ξ)⁻¹ : ℝ) : ℂ) * star (g ((t - x) / ξ)) *
        chirpFun (frftCot α) t * chirpFun (-frftCot α) x := by
  simp only [frwtKernelSchwartz, hξ, ↓reduceDIte, smul_apply, smul_eq_mul, chirpCLM_apply,
    SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply, conjSchwartz_apply]
  rw [div_eq_inv_mul]
  ring

/-- Kernel-pairing distributional fractional wavelet transform
`W_g^α f (x, ξ) = ⟨f(t), ξ^{-1/2} conj(g((t - x)/ξ)) e^{i c₁ (t² - x²)/2}⟩` on `f : 𝓢'(ℝ, ℂ)`. -/
def frwtKernelDist (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) : ℂ :=
  f (frwtKernelSchwartz α g x ξ)

theorem frwtKernelDist_def (α : ℝ) (g : 𝓢(ℝ, ℂ)) (f : 𝓢'(ℝ, ℂ)) (x ξ : ℝ) :
    frwtKernelDist α g f x ξ = f (frwtKernelSchwartz α g x ξ) := by
  rfl

/-- Admissibility constant `C_{g, ψ, c₂} = ∫ w, ℱ ψ (c₂ (w - 1)) * conj(ℱ g (c₂ (w - 1))) / |w|`
for the fractional Stockwell reconstruction formula (`\eqref{reconstructionf}`). -/
def frstAdmissibilityConst (g ψ : ℝ → ℂ) (c₂ : ℝ) : ℂ :=
  ∫ w : ℝ, fourierSymm ψ (c₂ * (w - 1)) * star (fourierSymm g (c₂ * (w - 1))) / ((|w| : ℝ) : ℂ)

theorem frstAdmissibilityConst_def (g ψ : ℝ → ℂ) (c₂ : ℝ) :
    frstAdmissibilityConst g ψ c₂ =
      ∫ w : ℝ, fourierSymm ψ (c₂ * (w - 1)) *
        star (fourierSymm g (c₂ * (w - 1))) / ((|w| : ℝ) : ℂ) := by
  rfl

/-- Wavelet admissibility constant `C_g = ∫ w, ‖ℱ g w‖² / |w|` (`\eqref{reconstructionfw}`). -/
def waveletAdmissibilityConst (g : ℝ → ℂ) : ℝ :=
  ∫ w : ℝ, ‖fourierSymm g w‖ ^ 2 / |w|

theorem waveletAdmissibilityConst_def (g : ℝ → ℂ) :
    waveletAdmissibilityConst g = ∫ w : ℝ, ‖fourierSymm g w‖ ^ 2 / |w| := by
  rfl

/-- Locally convex Hahn–Banach extension of a `LizorkinDistribution ℝ ℂ` (`𝓢₀'(ℝ)`) to `𝓢'(ℝ, ℂ)`
(`StrongDual.exists_extension`). -/
theorem exists_tempered_extension_of_lizorkin
    (f : TemperedDistribution.LizorkinDistribution ℝ ℂ) :
    ∃ F : 𝓢'(ℝ, ℂ), TemperedDistribution.toLizorkin F = f := by
  have hpoly : PolynormableSpace ℂ 𝓢(ℝ, ℂ) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  obtain ⟨G, hG⟩ := StrongDual.exists_extension (SchwartzMap.lizorkinSubmodule ℝ) f
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ G, ?_⟩
  ext φ
  exact hG φ

/-- Locally convex Hahn–Banach extension of a `ChirpLizorkinDual α` (`𝓢'_{0,α}(ℝ)`) to
`𝓢'(ℝ, ℂ)`. -/
theorem exists_tempered_extension_of_chirpLizorkin {α : ℝ} (f : ChirpLizorkinDual α) :
    ∃ F : 𝓢'(ℝ, ℂ), ∀ φ : chirpLizorkinSubmodule α, F (φ : 𝓢(ℝ, ℂ)) = f φ := by
  have hpoly : PolynormableSpace ℂ 𝓢(ℝ, ℂ) :=
    (schwartz_withSeminorms ℂ ℝ ℂ).toPolynormableSpace
  obtain ⟨G, hG⟩ := StrongDual.exists_extension (chirpLizorkinSubmodule α) f
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(ℝ, ℂ) ℂ G, hG⟩

end Papers.arxiv_2509_17909
