module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Yang, "Sharp Time Estimates for
   Some Nonlocal Evolution Equations", arXiv:2512.12700, https://arxiv.org/abs/2512.12700.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Fourier.Continuous

/-!
# Preliminaries, Cauchy Problem, and Upper Bound for Nonlocal Evolution Equations

This module formalizes the kernel hypothesis, tempered-distribution Fourier inversion, centered
normal kernel construction, the Cauchy problem for the nonlocal evolution equation
`u_t(t, x) = d (J * u)(t, x) - u(t, x)`, and the exponential upper time bound.

## Main declarations

* `Papers.arxiv_2512_12700.IsKernelH1`: continuous probability density kernel condition.
* `Papers.arxiv_2512_12700.kernelFourier`: Fourier transform of a real kernel `J`.
* `Papers.arxiv_2512_12700.fourierInv_fourier_tempered_rn`,
  `Papers.arxiv_2512_12700.fourierInv_fourier_tempered`: Fourier inversion on `𝓢'(ℝⁿ, ℂ)` and
  `𝓢'(ℝ, ℂ)`.
* `Papers.arxiv_2512_12700.centeredNormal`: centered normal density `J_σ` with `σ > 0`.
* `Papers.arxiv_2512_12700.exists_centeredNormal_fourier_gt`: existence of an even continuous
  probability density whose Fourier transform is radially decreasing and exceeds `1 - ε` at `ξ₀`.
* `Papers.arxiv_2512_12700.IsNonlocalCauchySolution`: genuine PDE + tempered-distribution
  initial-data solution predicate for `u_t = d (J * u) - u`.
* `Papers.arxiv_2512_12700.nonlocalEvolutionSol`: Fourier-analytic solution `u(t, x)`.
* `Papers.arxiv_2512_12700.nonlocalEvolutionSol_isNonlocalCauchySolution`,
  `Papers.arxiv_2512_12700.eq_nonlocalEvolutionSol_of_isNonlocalCauchySolution`: existence and
  uniqueness for spatially bounded continuous solutions.
* `Papers.arxiv_2512_12700.nonlocalEvolutionSol_norm_le`,
  `Papers.arxiv_2512_12700.theorem_one_upper`: sharp exponential upper bound
  `‖u(t, x)‖ ≤ ‖û₀‖_{L¹} * exp ((d - 1) * t)`.

## Source correspondence

* `sharptime.tex`:
  - Eq. `(1)` and `(H1)`: `IsNonlocalCauchySolution`, `IsKernelH1`.
  - Definition 1 and Lemma 1: `fourierInv_fourier_tempered_rn`,
    `fourierInv_fourier_tempered`.
  - Lemma 3: `centeredNormal`, `kernelFourier_centeredNormal`,
    `exists_centeredNormal_fourier_gt`.
  - Theorem 1 upper bound: `nonlocalEvolutionSol`,
    `nonlocalEvolutionSol_norm_le`, `theorem_one_upper`.

## Formalization Notes

None for the preliminaries and upper-bound section.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap Topology ContDiff

namespace Papers.arxiv_2512_12700

/-! ### Kernel Condition `(H1)` and Fourier Transform -/

/-- The kernel condition for a continuous nonnegative probability density on `ℝ`. -/
def IsKernelH1 (J : ℝ → ℝ) : Prop :=
  Continuous J ∧ (∀ x, 0 ≤ J x) ∧ Integrable J ∧ ∫ x, J x = 1

/-- Unfolding lemma for `IsKernelH1`. -/
theorem isKernelH1_iff (J : ℝ → ℝ) :
    IsKernelH1 J ↔ Continuous J ∧ (∀ x, 0 ≤ J x) ∧ Integrable J ∧ ∫ x, J x = 1 :=
  Iff.rfl

/-- Continuity extracted from `IsKernelH1`. -/
theorem IsKernelH1.continuous {J : ℝ → ℝ} (hJ : IsKernelH1 J) : Continuous J := hJ.1

/-- Pointwise nonnegativity extracted from `IsKernelH1`. -/
theorem IsKernelH1.nonneg {J : ℝ → ℝ} (hJ : IsKernelH1 J) (x : ℝ) : 0 ≤ J x := hJ.2.1 x

/-- Integrability extracted from `IsKernelH1`. -/
theorem IsKernelH1.integrable {J : ℝ → ℝ} (hJ : IsKernelH1 J) : Integrable J := hJ.2.2.1

/-- Normalization `∫ x, J x = 1` extracted from `IsKernelH1`. -/
theorem IsKernelH1.integral_eq_one {J : ℝ → ℝ} (hJ : IsKernelH1 J) : ∫ x, J x = 1 := hJ.2.2.2

/-- The Fourier transform of a real-valued kernel `J : ℝ → ℝ`. -/
def kernelFourier (J : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  𝓕 (fun x ↦ (J x : ℂ)) ξ

/-- Defining integral formula for `kernelFourier`. -/
theorem kernelFourier_def (J : ℝ → ℝ) (ξ : ℝ) :
    kernelFourier J ξ = 𝓕 (fun x ↦ (J x : ℂ)) ξ :=
  rfl

/-- Complexified integrability of an `IsKernelH1` kernel. -/
theorem IsKernelH1.integrable_ofReal {J : ℝ → ℝ} (hJ : IsKernelH1 J) :
    Integrable (fun x ↦ (J x : ℂ)) :=
  hJ.integrable.ofReal

/-- Under `IsKernelH1`, the Fourier transform `kernelFourier J` is continuous. -/
theorem IsKernelH1.continuous_kernelFourier {J : ℝ → ℝ} (hJ : IsKernelH1 J) :
    Continuous (kernelFourier J) :=
  hJ.integrable_ofReal.continuous_fourier

/-- Under `IsKernelH1`, the Fourier transform at `0` equals `1`. -/
@[simp]
theorem IsKernelH1.kernelFourier_zero {J : ℝ → ℝ} (hJ : IsKernelH1 J) :
    kernelFourier J 0 = 1 := by
  rw [kernelFourier_def, Real.fourier_eq]
  simp_rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [show (fun x : ℝ ↦ (J x : ℂ)) = fun x ↦ Complex.ofRealCLM (J x) from rfl,
    Complex.ofRealCLM.integral_comp_comm hJ.integrable, Complex.ofRealCLM_apply,
    hJ.integral_eq_one, ofReal_one]

/-- Under `IsKernelH1`, `‖kernelFourier J ξ‖ ≤ 1` for all `ξ : ℝ`. -/
theorem IsKernelH1.norm_kernelFourier_le_one {J : ℝ → ℝ} (hJ : IsKernelH1 J) (ξ : ℝ) :
    ‖kernelFourier J ξ‖ ≤ 1 := by
  rw [kernelFourier_def]
  refine (Real.norm_fourier_le_integral_norm (fun x ↦ (J x : ℂ)) ξ).trans_eq ?_
  have hnorm : (fun x : ℝ ↦ ‖(J x : ℂ)‖) = J := by
    funext x
    rw [Complex.norm_real, Real.norm_of_nonneg (hJ.nonneg x)]
  rw [hnorm, hJ.integral_eq_one]

/-- Under `IsKernelH1`, `(kernelFourier J ξ).re ≤ 1` for all `ξ : ℝ`. -/
theorem IsKernelH1.re_kernelFourier_le_one {J : ℝ → ℝ} (hJ : IsKernelH1 J) (ξ : ℝ) :
    (kernelFourier J ξ).re ≤ 1 :=
  (Complex.re_le_norm (kernelFourier J ξ)).trans (hJ.norm_kernelFourier_le_one ξ)

/-! ### Tempered-Distribution Fourier Inversion -/

/-- Fourier inversion for tempered distributions on `ℝⁿ`. -/
theorem fourierInv_fourier_tempered_rn (n : ℕ)
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓕⁻ (𝓕 u) = u :=
  FourierTransform.fourierInv_fourier_eq u

/-- Fourier inversion for tempered distributions on `ℝ`. -/
theorem fourierInv_fourier_tempered (u : 𝓢'(ℝ, ℂ)) : 𝓕⁻ (𝓕 u) = u :=
  FourierTransform.fourierInv_fourier_eq u

/-! ### Centered Normal Density -/

/-- Centered normal probability density `J_σ(x) = (√(2π) * σ)⁻¹ * exp (-x^2 / (2 * σ^2))`. -/
def centeredNormal (σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2))

/-- Defining formula for `centeredNormal`. -/
theorem centeredNormal_def (σ x : ℝ) :
    centeredNormal σ x = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- `centeredNormal σ` is even. -/
@[simp]
theorem centeredNormal_neg (σ x : ℝ) : centeredNormal σ (-x) = centeredNormal σ x := by
  simp [centeredNormal_def]

/-- `centeredNormal σ` is strictly positive when `0 < σ`. -/
theorem centeredNormal_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < centeredNormal σ x := by
  rw [centeredNormal_def]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- `centeredNormal σ` satisfies `IsKernelH1` whenever `0 < σ`. -/
theorem isKernelH1_centeredNormal {σ : ℝ} (hσ : 0 < σ) : IsKernelH1 (centeredNormal σ) := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hrew : centeredNormal σ =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-((2 * σ ^ 2)⁻¹) * x ^ 2) := by
    funext x
    rw [centeredNormal_def]
    ring_nf
  refine ⟨?_, fun x ↦ (centeredNormal_pos hσ x).le, ?_, ?_⟩
  · simp only [hrew]
    fun_prop
  · rw [hrew]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [hrew, integral_const_mul, integral_gaussian ((2 * σ ^ 2)⁻¹)]
    rw [show Real.pi / (2 * σ ^ 2)⁻¹ = (2 * Real.pi) * σ ^ 2 by field_simp [hσ.ne']]
    rw [Real.sqrt_mul (by positivity) (σ ^ 2), Real.sqrt_sq hσ.le]
    field_simp [hpi.ne', hσ.ne']

/-- Exact Fourier transform of `centeredNormal σ` for `0 < σ`:
`kernelFourier (centeredNormal σ) ξ = exp (-2 * π^2 * σ^2 * ξ^2)`. -/
theorem kernelFourier_centeredNormal {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    kernelFourier (centeredNormal σ) ξ = (Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ξ ^ 2) : ℂ) := by
  let bR : ℝ := (2 * Real.pi * σ ^ 2)⁻¹
  let b : ℂ := (bR : ℂ)
  have hb_pos : 0 < bR := by dsimp only [bR]; positivity
  have hb_re : 0 < b.re := by simpa [b] using hb_pos
  have hfn : (fun x : ℝ ↦ (centeredNormal σ x : ℂ)) =
      (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) •
        fun x : ℝ ↦ Complex.exp (-↑Real.pi * b * (x : ℂ) ^ 2) := by
    funext x
    simp only [centeredNormal_def, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_inv,
      ofReal_exp, ofReal_neg, ofReal_div, ofReal_pow, ofReal_ofNat, b, bR]
    congr 2
    field_simp [Real.pi_ne_zero, hσ.ne']
  rw [kernelFourier_def, hfn, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussian_pi hb_re]
  have hsqrt : b ^ (1 / 2 : ℂ) = (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) := by
    dsimp only [b]
    rw [← ofReal_one, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cpow hb_pos.le, ← Real.sqrt_eq_rpow]
    congr 1
    dsimp only [bR]
    rw [Real.sqrt_inv, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpref_ne : (((Real.sqrt (2 * Real.pi) * σ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have hsqrt_pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact ofReal_ne_zero.mpr (inv_ne_zero (mul_pos hsqrt_pi hσ).ne')
  dsimp only
  rw [hsqrt, one_div, ← mul_assoc, mul_inv_cancel₀ hpref_ne, one_mul, ofReal_exp]
  congr 1
  dsimp only [b, bR]
  push_cast
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, ofReal_ne_zero.mpr hσ.ne']

/-- Existence of an even continuous probability density whose Fourier transform is radially
decreasing and exceeds `1 - ε` at a nonzero frequency `ξ₀`. -/
theorem exists_centeredNormal_fourier_gt {ε : ℝ} (hε : 0 < ε) {ξ₀ : ℝ} (hξ₀ : ξ₀ ≠ 0) :
    ∃ J : ℝ → ℝ, IsKernelH1 J ∧ (∀ x, J (-x) = J x) ∧
      (∀ ξ, 0 < (kernelFourier J ξ).re ∧ (kernelFourier J ξ).im = 0) ∧
      StrictAntiOn (fun ξ ↦ (kernelFourier J ξ).re) (Ici 0) ∧
      (∀ ξ, (kernelFourier J (-ξ)).re = (kernelFourier J ξ).re) ∧
      1 - ε < (kernelFourier J ξ₀).re := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨centeredNormal 1, isKernelH1_centeredNormal one_pos,
      centeredNormal_neg 1, ?_, ?_, ?_, ?_⟩
    · intro ξ
      rw [kernelFourier_centeredNormal one_pos ξ, ofReal_re, ofReal_im]
      exact ⟨Real.exp_pos _, rfl⟩
    · intro x hx y hy hxy
      dsimp only
      rw [kernelFourier_centeredNormal one_pos x, kernelFourier_centeredNormal one_pos y,
        ofReal_re, ofReal_re, Real.exp_lt_exp]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
      have hpi2 : 0 < 2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 := by positivity
      nlinarith
    · intro ξ
      rw [kernelFourier_centeredNormal one_pos (-ξ), kernelFourier_centeredNormal one_pos ξ,
        ofReal_re, ofReal_re, neg_sq]
    · rw [kernelFourier_centeredNormal one_pos ξ₀, ofReal_re]
      linarith [Real.exp_pos (-2 * Real.pi ^ 2 * 1 ^ 2 * ξ₀ ^ 2)]
  · push Not at hε1
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hlog : Real.log (1 - ε) < 0 := Real.log_neg h1ε (by linarith)
    set c : ℝ := -Real.log (1 - ε) / (4 * Real.pi ^ 2 * ξ₀ ^ 2)
    have hc_pos : 0 < c := by
      have hden : 0 < 4 * Real.pi ^ 2 * ξ₀ ^ 2 := by positivity
      exact div_pos (neg_pos.mpr hlog) hden
    set σ : ℝ := Real.sqrt c
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hc_pos
    have hσ2 : σ ^ 2 = c := Real.sq_sqrt hc_pos.le
    refine ⟨centeredNormal σ, isKernelH1_centeredNormal hσ_pos,
      centeredNormal_neg σ, ?_, ?_, ?_, ?_⟩
    · intro ξ
      rw [kernelFourier_centeredNormal hσ_pos ξ, ofReal_re, ofReal_im]
      exact ⟨Real.exp_pos _, rfl⟩
    · intro x hx y hy hxy
      dsimp only
      rw [kernelFourier_centeredNormal hσ_pos x, kernelFourier_centeredNormal hσ_pos y,
        ofReal_re, ofReal_re, Real.exp_lt_exp]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
      have hpi2 : 0 < 2 * Real.pi ^ 2 * σ ^ 2 := by positivity
      nlinarith
    · intro ξ
      rw [kernelFourier_centeredNormal hσ_pos (-ξ), kernelFourier_centeredNormal hσ_pos ξ,
        ofReal_re, ofReal_re, neg_sq]
    · rw [kernelFourier_centeredNormal hσ_pos ξ₀, ofReal_re, hσ2]
      have hexp : -2 * Real.pi ^ 2 * c * ξ₀ ^ 2 = Real.log (1 - ε) / 2 := by
        dsimp only [c]
        field_simp [Real.pi_ne_zero, hξ₀]
        ring
      rw [hexp]
      have hl : Real.exp (Real.log (1 - ε)) < Real.exp (Real.log (1 - ε) / 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      rwa [Real.exp_log h1ε] at hl

/-! ### Nonlocal Cauchy Problem and Upper Time Estimate -/

/-- Frequency-space evolution multiplier `exp (t * (d * Ĵ(ξ) - 1))`. -/
def nonlocalEvolutionSymbol (d : ℝ) (J : ℝ → ℝ) (t ξ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * ((d : ℂ) * kernelFourier J ξ - 1))

/-- Defining formula for `nonlocalEvolutionSymbol`. -/
theorem nonlocalEvolutionSymbol_def (d : ℝ) (J : ℝ → ℝ) (t ξ : ℝ) :
    nonlocalEvolutionSymbol d J t ξ =
      Complex.exp ((t : ℂ) * ((d : ℂ) * kernelFourier J ξ - 1)) :=
  rfl

/-- At `t = 0`, `nonlocalEvolutionSymbol d J 0 ξ = 1`. -/
@[simp]
theorem nonlocalEvolutionSymbol_zero (d : ℝ) (J : ℝ → ℝ) (ξ : ℝ) :
    nonlocalEvolutionSymbol d J 0 ξ = 1 := by
  simp [nonlocalEvolutionSymbol_def]

/-- Norm identity for `nonlocalEvolutionSymbol`. -/
theorem norm_nonlocalEvolutionSymbol (d : ℝ) (J : ℝ → ℝ) (t ξ : ℝ) :
    ‖nonlocalEvolutionSymbol d J t ξ‖ = Real.exp (t * (d * (kernelFourier J ξ).re - 1)) := by
  rw [nonlocalEvolutionSymbol_def, Complex.norm_exp]
  congr 1
  simp

/-- Under `IsKernelH1 J`, `0 ≤ d`, and `0 ≤ t`,
`‖nonlocalEvolutionSymbol d J t ξ‖ ≤ exp ((d - 1) * t)`. -/
theorem norm_nonlocalEvolutionSymbol_le {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    {J : ℝ → ℝ} (hJ : IsKernelH1 J) (ξ : ℝ) :
    ‖nonlocalEvolutionSymbol d J t ξ‖ ≤ Real.exp ((d - 1) * t) := by
  rw [norm_nonlocalEvolutionSymbol, Real.exp_le_exp]
  have hre : d * (kernelFourier J ξ).re - 1 ≤ d - 1 := by
    linarith [mul_le_of_le_one_right hd (hJ.re_kernelFourier_le_one ξ)]
  calc t * (d * (kernelFourier J ξ).re - 1)
      ≤ t * (d - 1) := mul_le_mul_of_nonneg_left hre ht
    _ = (d - 1) * t := mul_comm _ _

/-- General norm bound for `nonlocalEvolutionSymbol` for arbitrary `t : ℝ`. -/
theorem norm_nonlocalEvolutionSymbol_le_abs {d : ℝ} {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    (t ξ : ℝ) :
    ‖nonlocalEvolutionSymbol d J t ξ‖ ≤ Real.exp (|t| * (|d| + 1)) := by
  rw [norm_nonlocalEvolutionSymbol, Real.exp_le_exp]
  have hre : |(kernelFourier J ξ).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hJ.norm_kernelFourier_le_one ξ)
  have h1 : |d * (kernelFourier J ξ).re - 1| ≤ |d| + 1 := by
    calc |d * (kernelFourier J ξ).re - 1|
        ≤ |d * (kernelFourier J ξ).re| + |(1 : ℝ)| := abs_sub _ _
      _ = |d| * |(kernelFourier J ξ).re| + 1 := by rw [abs_mul, abs_one]
      _ ≤ |d| * 1 + 1 := by gcongr
      _ = |d| + 1 := by ring
  calc t * (d * (kernelFourier J ξ).re - 1)
      ≤ |t * (d * (kernelFourier J ξ).re - 1)| := le_abs_self _
    _ = |t| * |d * (kernelFourier J ξ).re - 1| := abs_mul _ _
    _ ≤ |t| * (|d| + 1) := by gcongr

/-- Continuity of `ξ ↦ nonlocalEvolutionSymbol d J t ξ` under `IsKernelH1 J`. -/
theorem IsKernelH1.continuous_nonlocalEvolutionSymbol {d : ℝ} {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    (t : ℝ) : Continuous (nonlocalEvolutionSymbol d J t) := by
  rw [show nonlocalEvolutionSymbol d J t =
    fun ξ ↦ Complex.exp ((t : ℂ) * ((d : ℂ) * kernelFourier J ξ - 1)) from rfl]
  exact Complex.continuous_exp.comp
    (continuous_const.mul ((continuous_const.mul hJ.continuous_kernelFourier).sub continuous_const))

/-- Integrability of `ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ` when `u0hat ∈ L¹` and
`IsKernelH1 J`. -/
theorem integrable_nonlocalEvolutionSymbol_mul {d : ℝ} {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (t : ℝ) :
    Integrable (fun ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ) := by
  refine (hu0.norm.const_mul (Real.exp (|t| * (|d| + 1)))).mono'
    ((hJ.continuous_nonlocalEvolutionSymbol t).aestronglyMeasurable.mul hu0.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_nonlocalEvolutionSymbol_le_abs hJ t ξ) (norm_nonneg _)

/-- Fourier-analytic solution `u(t, x) = 𝓕⁻ (exp (t * (d * Ĵ - 1)) * u0hat) x` of the
nonlocal evolution Cauchy problem. -/
def nonlocalEvolutionSol (d : ℝ) (J : ℝ → ℝ) (u0hat : ℝ → ℂ) (t x : ℝ) : ℂ :=
  𝓕⁻ (fun ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ) x

/-- Defining formula for `nonlocalEvolutionSol`. -/
theorem nonlocalEvolutionSol_def (d : ℝ) (J : ℝ → ℝ) (u0hat : ℝ → ℂ) (t x : ℝ) :
    nonlocalEvolutionSol d J u0hat t x =
      𝓕⁻ (fun ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ) x :=
  rfl

/-- At `t = 0`, `nonlocalEvolutionSol d J u0hat 0 x = 𝓕⁻ u0hat x`. -/
@[simp]
theorem nonlocalEvolutionSol_zero (d : ℝ) (J : ℝ → ℝ) (u0hat : ℝ → ℂ) (x : ℝ) :
    nonlocalEvolutionSol d J u0hat 0 x = 𝓕⁻ u0hat x := by
  rw [nonlocalEvolutionSol_def]
  simp

/-- Predicate expressing that `u : ℝ → ℝ → ℂ` solves the nonlocal evolution Cauchy problem
`u_t(t, x) = d (J * u)(t, x) - u(t, x)` for `t > 0, x ∈ ℝ` with initial data `u₀ ∈ 𝓢'(ℝ, ℂ)`
in `L^∞_loc([0, ∞); C_b(ℝ))`. -/
def IsNonlocalCauchySolution (d : ℝ) (J : ℝ → ℝ) (u0 : 𝓢'(ℝ, ℂ)) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ t ≥ 0, Continuous (u t)) ∧
  (∀ T ≥ 0, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M) ∧
  (∀ x : ℝ, ContinuousOn (fun t ↦ u t x) (Ici 0)) ∧
  (∀ t > 0, ∀ x : ℝ,
    HasDerivAt (fun s ↦ u s x) ((d : ℂ) * (∫ y, (J (x - y) : ℂ) * u t y) - u t x) t) ∧
  (∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x * u 0 x = u0 φ)

/-- Unfolding lemma for `IsNonlocalCauchySolution`. -/
theorem isNonlocalCauchySolution_iff (d : ℝ) (J : ℝ → ℝ) (u0 : 𝓢'(ℝ, ℂ)) (u : ℝ → ℝ → ℂ) :
    IsNonlocalCauchySolution d J u0 u ↔
      (∀ t ≥ 0, Continuous (u t)) ∧
      (∀ T ≥ 0, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ M) ∧
      (∀ x : ℝ, ContinuousOn (fun t ↦ u t x) (Ici 0)) ∧
      (∀ t > 0, ∀ x : ℝ,
        HasDerivAt (fun s ↦ u s x) ((d : ℂ) * (∫ y, (J (x - y) : ℂ) * u t y) - u t x) t) ∧
      (∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x * u 0 x = u0 φ) :=
  Iff.rfl

private lemma norm_fourierInv_le_integral_norm (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕⁻ f x‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm f (-x)

/-- Spatial continuity and uniform boundedness of `nonlocalEvolutionSol d J u0hat t`. -/
theorem nonlocalEvolutionSol_continuous_and_bounded (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (t : ℝ) :
    Continuous (nonlocalEvolutionSol d J u0hat t) ∧
      ∃ C, ∀ x, ‖nonlocalEvolutionSol d J u0hat t x‖ ≤ C := by
  have hint := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0 t
  refine ⟨hint.continuous_fourierInv, ∫ ξ, ‖nonlocalEvolutionSymbol d J t ξ * u0hat ξ‖, fun x ↦ ?_⟩
  rw [nonlocalEvolutionSol_def]
  exact norm_fourierInv_le_integral_norm _ x

/-- Time derivative of `nonlocalEvolutionSol` at every `t : ℝ` and `x : ℝ` via differentiation
under the Fourier integral. -/
theorem hasDerivAt_nonlocalEvolutionSol (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (t x : ℝ) :
    HasDerivAt (fun s ↦ nonlocalEvolutionSol d J u0hat s x)
      (𝓕⁻ (fun ξ ↦ ((d : ℂ) * kernelFourier J ξ - 1) *
        (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)) x) t := by
  let F : ℝ → ℝ → ℂ := fun s ξ ↦
    𝐞 (inner ℝ ξ x) • (nonlocalEvolutionSymbol d J s ξ * u0hat ξ)
  let F' : ℝ → ℝ → ℂ := fun s ξ ↦
    𝐞 (inner ℝ ξ x) •
      (((d : ℂ) * kernelFourier J ξ - 1) * (nonlocalEvolutionSymbol d J s ξ * u0hat ξ))
  let bound : ℝ → ℝ := fun ξ ↦
    (|d| + 1) * Real.exp ((|t| + 1) * (|d| + 1)) * ‖u0hat ξ‖
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦ by
      have hint := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0 s
      have hc : Continuous fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) :=
        Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
      exact hc.aestronglyMeasurable.smul hint.aestronglyMeasurable
  have hF_int : Integrable (F t) volume := by
    have hint := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0 t
    have hcont_inner : Continuous fun p : ℝ × ℝ ↦ (-innerₗ ℝ) p.1 p.2 := by
      simp only [LinearMap.neg_apply, innerₗ_apply_apply]
      fun_prop
    simpa only [F, LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using
      (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        hcont_inner x).2 hint
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hint := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0 t
    have hcont : Continuous fun ξ : ℝ ↦ (d : ℂ) * kernelFourier J ξ - 1 :=
      (continuous_const.mul hJ.continuous_kernelFourier).sub continuous_const
    have hc : Continuous fun ξ : ℝ ↦ 𝐞 (inner ℝ ξ x) :=
      Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
    exact hc.aestronglyMeasurable.smul
      (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable)
  have hF_bound : ∀ᵐ ξ : ℝ, ∀ s ∈ Metric.ball t 1, ‖F' s ξ‖ ≤ bound ξ := by
    refine Eventually.of_forall fun ξ s hs ↦ ?_
    have hs_abs : |s| ≤ |t| + 1 := by
      have hdist : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have h1 := abs_sub_abs_le_abs_sub s t
      linarith
    have hk_le : ‖(d : ℂ) * kernelFourier J ξ - 1‖ ≤ |d| + 1 := by
      calc ‖(d : ℂ) * kernelFourier J ξ - 1‖
          ≤ ‖(d : ℂ) * kernelFourier J ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = |d| * ‖kernelFourier J ξ‖ + 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
        _ ≤ |d| * 1 + 1 := by gcongr; exact hJ.norm_kernelFourier_le_one ξ
        _ = |d| + 1 := by ring
    have hsym_le : ‖nonlocalEvolutionSymbol d J s ξ‖ ≤ Real.exp ((|t| + 1) * (|d| + 1)) :=
      (norm_nonlocalEvolutionSymbol_le_abs hJ s ξ).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs_abs (by positivity)))
    dsimp only [F', bound]
    rw [Circle.norm_smul, norm_mul, norm_mul]
    calc ‖(d : ℂ) * kernelFourier J ξ - 1‖ * (‖nonlocalEvolutionSymbol d J s ξ‖ * ‖u0hat ξ‖)
        ≤ (|d| + 1) * (Real.exp ((|t| + 1) * (|d| + 1)) * ‖u0hat ξ‖) := by gcongr
      _ = (|d| + 1) * Real.exp ((|t| + 1) * (|d| + 1)) * ‖u0hat ξ‖ := by ring
  have hbound_int : Integrable bound volume := hu0.norm.const_mul _
  have hF_deriv : ∀ᵐ ξ : ℝ, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun r ↦ F r ξ) (F' s ξ) s := by
    refine Eventually.of_forall fun ξ s _ ↦ ?_
    have hlin : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * ((d : ℂ) * kernelFourier J ξ - 1))
        ((d : ℂ) * kernelFourier J ξ - 1) s := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const ((d : ℂ) * kernelFourier J ξ - 1)
    have hexp : HasDerivAt (fun r : ℝ ↦ nonlocalEvolutionSymbol d J r ξ)
        (((d : ℂ) * kernelFourier J ξ - 1) * nonlocalEvolutionSymbol d J s ξ) s := by
      simpa only [nonlocalEvolutionSymbol_def, mul_comm] using hlin.cexp
    have hmul := (hexp.mul_const (u0hat ξ)).const_mul (𝐞 (inner ℝ ξ x) : ℂ)
    refine hmul.congr_deriv ?_
    dsimp only [F']
    rw [Circle.smul_def]
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    hF_meas hF_int hF'_meas hF_bound hbound_int hF_deriv).2
  convert hmain using 1
  · funext s
    rw [nonlocalEvolutionSol_def, Real.fourierInv_eq]
  · rw [Real.fourierInv_eq]

/-- Convolution identity for the inverse Fourier transform of an integrable function against `J`:
`∫ y, J (x - y) * 𝓕⁻ g y = 𝓕⁻ (kernelFourier J * g) x`. -/
theorem integral_kernel_mul_fourierInv {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {g : ℝ → ℂ} (hg : Integrable g) (x : ℝ) :
    ∫ y, (J (x - y) : ℂ) * 𝓕⁻ g y = 𝓕⁻ (fun ξ ↦ kernelFourier J ξ * g ξ) x := by
  have hintegrand_eq : ∀ y ξ : ℝ,
      (J (x - y) : ℂ) * (𝐞 (inner ℝ ξ y) • g ξ) =
        ((𝐞 (inner ℝ ξ x) : ℂ) * g ξ) * (𝐞 (-inner ℝ (x - y) ξ) • (J (x - y) : ℂ)) := by
    intro y ξ
    rw [Circle.smul_def, Circle.smul_def]
    have hchar : (𝐞 (inner ℝ ξ y) : ℂ) =
        (𝐞 (inner ℝ ξ x) : ℂ) * (𝐞 (-inner ℝ (x - y) ξ) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
      have hsub : inner ℝ ξ y = inner ℝ ξ x + (-inner ℝ (x - y) ξ) := by
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [hsub]
    rw [hchar]
    ring
  have hprod_int : Integrable (Function.uncurry fun y ξ : ℝ ↦
      (J (x - y) : ℂ) * (𝐞 (inner ℝ ξ y) • g ξ)) (volume.prod volume) := by
    have hJsub : Integrable (fun y : ℝ ↦ (J (x - y) : ℂ)) :=
      hJ.integrable_ofReal.comp_sub_left x
    have hmeas : AEStronglyMeasurable (Function.uncurry fun y ξ : ℝ ↦
        (J (x - y) : ℂ) * (𝐞 (inner ℝ ξ y) • g ξ)) (volume.prod volume) := by
      have hc : Continuous fun p : ℝ × ℝ ↦
          (J (x - p.1) : ℂ) * (𝐞 (inner ℝ p.2 p.1) : ℂ) := by
        refine (Complex.continuous_ofReal.comp
          (hJ.continuous.comp (continuous_const.sub continuous_fst))).mul ?_
        exact continuous_subtype_val.comp
          (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst))
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          ((J (x - p.1) : ℂ) * (𝐞 (inner ℝ p.2 p.1) : ℂ)) * g p.2) (volume.prod volume) :=
        hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
      refine hm.congr (Eventually.of_forall fun p ↦ ?_)
      change (J (x - p.1) : ℂ) * (𝐞 (inner ℝ p.2 p.1) : ℂ) * g p.2 =
        (J (x - p.1) : ℂ) * (𝐞 (inner ℝ p.2 p.1) • g p.2)
      rw [Circle.smul_def, mul_assoc]
      rfl
    refine (hJsub.norm.mul_prod hg.norm).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    change ‖(J (x - p.1) : ℂ) * (𝐞 (inner ℝ p.2 p.1) • g p.2)‖ ≤ ‖(J (x - p.1) : ℂ)‖ * ‖g p.2‖
    rw [norm_mul, Circle.norm_smul]
  calc ∫ y, (J (x - y) : ℂ) * 𝓕⁻ g y
      = ∫ y, (J (x - y) : ℂ) * ∫ ξ, 𝐞 (inner ℝ ξ y) • g ξ := by
        simp only [Real.fourierInv_eq]
    _ = ∫ y, ∫ ξ, (J (x - y) : ℂ) * (𝐞 (inner ℝ ξ y) • g ξ) := by
        congr 1; ext y; exact (integral_const_mul _ _).symm
    _ = ∫ ξ, ∫ y, (J (x - y) : ℂ) * (𝐞 (inner ℝ ξ y) • g ξ) :=
        integral_integral_swap hprod_int
    _ = ∫ ξ, 𝐞 (inner ℝ ξ x) • (kernelFourier J ξ * g ξ) := by
        congr 1; ext ξ
        simp_rw [hintegrand_eq]
        rw [integral_const_mul]
        have hsub : ∫ y : ℝ, 𝐞 (-inner ℝ (x - y) ξ) • (J (x - y) : ℂ) =
            kernelFourier J ξ := by
          rw [integral_sub_left_eq_self
            (fun z : ℝ ↦ 𝐞 (-inner ℝ z ξ) • (J z : ℂ)) volume x,
            kernelFourier_def, Real.fourier_eq]
        rw [hsub, Circle.smul_def]
        ring
    _ = 𝓕⁻ (fun ξ ↦ kernelFourier J ξ * g ξ) x := by
        rw [Real.fourierInv_eq]

/-- `nonlocalEvolutionSol d J u0hat` satisfies the nonlocal evolution PDE everywhere on `ℝ × ℝ`. -/
theorem hasDerivAt_nonlocalEvolutionSol_eq_convolution (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (t x : ℝ) :
    HasDerivAt (fun s ↦ nonlocalEvolutionSol d J u0hat s x)
      ((d : ℂ) * (∫ y, (J (x - y) : ℂ) * nonlocalEvolutionSol d J u0hat t y) -
        nonlocalEvolutionSol d J u0hat t x) t := by
  have hderiv := hasDerivAt_nonlocalEvolutionSol d hJ hu0 t x
  have hint : Integrable (fun ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ) :=
    integrable_nonlocalEvolutionSymbol_mul hJ hu0 t
  have hconv : ∫ y, (J (x - y) : ℂ) * nonlocalEvolutionSol d J u0hat t y =
      𝓕⁻ (fun ξ ↦ kernelFourier J ξ * (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)) x :=
    integral_kernel_mul_fourierInv hJ hint x
  have hdiff : ((d : ℂ) * (∫ y, (J (x - y) : ℂ) * nonlocalEvolutionSol d J u0hat t y) -
      nonlocalEvolutionSol d J u0hat t x) =
      𝓕⁻ (fun ξ ↦ ((d : ℂ) * kernelFourier J ξ - 1) *
        (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)) x := by
    rw [hconv, nonlocalEvolutionSol_def]
    simp only [Real.fourierInv_eq, ← integral_const_mul]
    have hcont_inner : Continuous fun p : ℝ × ℝ ↦ (-innerₗ ℝ) p.1 p.2 := by
      simp only [LinearMap.neg_apply, innerₗ_apply_apply]
      fun_prop
    have hkf : Integrable (fun ξ ↦ kernelFourier J ξ *
        (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)) := by
      refine (hint.norm.const_mul 1).mono'
        (hJ.continuous_kernelFourier.aestronglyMeasurable.mul hint.aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [norm_mul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hJ.norm_kernelFourier_le_one ξ)
    have h1 : Integrable (fun ξ ↦ (d : ℂ) * (𝐞 (inner ℝ ξ x) •
        (kernelFourier J ξ * (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)))) := by
      have hconv_int := (VectorFourier.fourierIntegral_convergent_iff
        Real.continuous_fourierChar hcont_inner x).2 hkf
      have hconv_int' : Integrable (fun ξ ↦ 𝐞 (inner ℝ ξ x) •
          (kernelFourier J ξ * (nonlocalEvolutionSymbol d J t ξ * u0hat ξ))) := by
        simpa only [LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using hconv_int
      exact hconv_int'.const_mul (d : ℂ)
    have h2 : Integrable (fun ξ ↦ 𝐞 (inner ℝ ξ x) •
        (nonlocalEvolutionSymbol d J t ξ * u0hat ξ)) := by
      simpa only [LinearMap.neg_apply, neg_neg, innerₗ_apply_apply] using
        (VectorFourier.fourierIntegral_convergent_iff
          Real.continuous_fourierChar hcont_inner x).2 hint
    rw [← integral_sub h1 h2]
    congr 1; ext ξ
    simp only [Circle.smul_def]
    ring
  rwa [hdiff]

/-- `nonlocalEvolutionSol d J u0hat` is uniformly bounded on `[0, T] × ℝ` for every `T : ℝ`. -/
theorem nonlocalEvolutionSol_boundedOn_Icc (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (T : ℝ) :
    ∃ M, ∀ t ∈ Icc 0 T, ∀ x, ‖nonlocalEvolutionSol d J u0hat t x‖ ≤ M := by
  refine ⟨Real.exp (T * (|d| + 1)) * ∫ ξ, ‖u0hat ξ‖, fun s hs y ↦ ?_⟩
  rw [nonlocalEvolutionSol_def]
  refine (norm_fourierInv_le_integral_norm _ y).trans ?_
  have hint_s := integrable_nonlocalEvolutionSymbol_mul (d := d) hJ hu0 s
  calc ∫ ξ, ‖nonlocalEvolutionSymbol d J s ξ * u0hat ξ‖
      ≤ ∫ ξ, Real.exp (T * (|d| + 1)) * ‖u0hat ξ‖ := by
        refine integral_mono hint_s.norm (hu0.norm.const_mul _) fun ξ ↦ ?_
        rw [norm_mul]
        have hle : |s| * (|d| + 1) ≤ T * (|d| + 1) := by
          rw [abs_of_nonneg hs.1]
          exact mul_le_mul_of_nonneg_right hs.2 (by positivity)
        exact mul_le_mul_of_nonneg_right
          ((norm_nonlocalEvolutionSymbol_le_abs hJ s ξ).trans (Real.exp_le_exp.mpr hle))
          (norm_nonneg _)
    _ = Real.exp (T * (|d| + 1)) * ∫ ξ, ‖u0hat ξ‖ := integral_const_mul _ _

/-- `nonlocalEvolutionSol d J u0hat` is a genuine solution of `IsNonlocalCauchySolution` for
initial data `u0 : 𝓢'(ℝ, ℂ)` satisfying `𝓕 u0 = u0hat` in `𝓢'(ℝ, ℂ)`. -/
theorem nonlocalEvolutionSol_isNonlocalCauchySolution (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) {u0 : 𝓢'(ℝ, ℂ)}
    (hu0_eq : 𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ))) :
    IsNonlocalCauchySolution d J u0 (nonlocalEvolutionSol d J u0hat) := by
  have hu0_mem : MemLp u0hat 1 volume := memLp_one_iff_integrable.mpr hu0
  refine ⟨fun t _ ↦ (nonlocalEvolutionSol_continuous_and_bounded d hJ hu0 t).1,
    fun T _ ↦ nonlocalEvolutionSol_boundedOn_Icc d hJ hu0 T,
    fun x ↦ ?_,
    fun t _ x ↦ hasDerivAt_nonlocalEvolutionSol_eq_convolution d hJ hu0 t x, fun φ ↦ ?_⟩
  · exact Continuous.continuousOn
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_nonlocalEvolutionSol d hJ hu0 s x).continuousAt)
  · have hu0_inv : u0 = 𝓕⁻ (hu0_mem.toLp u0hat : 𝓢'(ℝ, ℂ)) := by
      rw [← hu0_eq, fourierInv_fourier_tempered]
    rw [hu0_inv, MeasureTheory.Lp.fourierInv_toTemperedDistribution_apply
      (hu0_mem.toLp u0hat) hu0 hu0_mem.coeFn_toLp φ]
    congr 1; ext x
    rw [nonlocalEvolutionSol_zero, smul_eq_mul]

private lemma integrable_kernel_mul_bounded {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {f : ℝ → ℂ} (hf_cont : Continuous f) {C : ℝ} (hf_bdd : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    Integrable (fun y ↦ (J (x - y) : ℂ) * f y) := by
  have hJsub : Integrable (fun y : ℝ ↦ (J (x - y) : ℂ)) := hJ.integrable_ofReal.comp_sub_left x
  refine (hJsub.norm.const_mul C).mono'
    ((Complex.continuous_ofReal.comp
      (hJ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
      hf_cont.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf_bdd y) (norm_nonneg _)

private lemma norm_integral_kernel_mul_le {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {f : ℝ → ℂ} {C : ℝ} (hf_bdd : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    ‖∫ y, (J (x - y) : ℂ) * f y‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (hf_bdd 0)
  calc ‖∫ y, (J (x - y) : ℂ) * f y‖
      ≤ ∫ y, ‖(J (x - y) : ℂ) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, J (x - y) * C := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hJ.integrable.comp_sub_left x).mul_const C) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hJ.nonneg (x - y))]
        exact mul_le_mul_of_nonneg_left (hf_bdd y) (hJ.nonneg (x - y))
    _ = C := by
        rw [integral_mul_const, integral_sub_left_eq_self J volume x, hJ.integral_eq_one, one_mul]

/-- Uniqueness of locally bounded continuous solutions to the nonlocal Cauchy problem: any
solution `u` of `IsNonlocalCauchySolution d J u0 u` agrees with `nonlocalEvolutionSol d J u0hat`
for all `t ≥ 0` and `x : ℝ`. -/
theorem eq_nonlocalEvolutionSol_of_isNonlocalCauchySolution (d : ℝ) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) {u0 : 𝓢'(ℝ, ℂ)}
    (hu0_eq : 𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ)))
    {u : ℝ → ℝ → ℂ} (hu : IsNonlocalCauchySolution d J u0 u) :
    ∀ t ≥ 0, ∀ x : ℝ, u t x = nonlocalEvolutionSol d J u0hat t x := by
  have hsol := nonlocalEvolutionSol_isNonlocalCauchySolution d hJ hu0 hu0_eq
  let w : ℝ → ℝ → ℂ := fun t x ↦ u t x - nonlocalEvolutionSol d J u0hat t x
  have hw0 : ∀ x : ℝ, w 0 x = 0 := by
    have hcont0 : Continuous (w 0) :=
      (hu.1 0 le_rfl).sub (hsol.1 0 le_rfl)
    have hpair0 : ∀ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        ∫ x : ℝ, ψ x • w 0 x = 0 := by
      intro ψ hψ_diff hsupp
      have hψc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsupp.comp_left rfl
      have hψs : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ ψ) :=
        Complex.ofRealCLM.contDiff.comp hψ_diff
      let φ : 𝓢(ℝ, ℂ) := hψc.toSchwartzMap hψs
      have h1 : ∫ x, φ x * u 0 x = u0 φ := hu.2.2.2.2 φ
      have h2 : ∫ x, φ x * nonlocalEvolutionSol d J u0hat 0 x = u0 φ := hsol.2.2.2.2 φ
      have hint1 : Integrable (fun x ↦ φ x * u 0 x) := by
        obtain ⟨C, hC⟩ := hu.2.1 0 le_rfl
        refine (φ.integrable.norm.mul_const C).mono'
          (φ.continuous.aestronglyMeasurable.mul (hu.1 0 le_rfl).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC 0 (left_mem_Icc.mpr le_rfl) x) (norm_nonneg _)
      have hint2 : Integrable (fun x ↦ φ x * nonlocalEvolutionSol d J u0hat 0 x) := by
        obtain ⟨C, hC⟩ := hsol.2.1 0 le_rfl
        refine (φ.integrable.norm.mul_const C).mono'
          (φ.continuous.aestronglyMeasurable.mul (hsol.1 0 le_rfl).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC 0 (left_mem_Icc.mpr le_rfl) x) (norm_nonneg _)
      have hsub : ∫ x, φ x * w 0 x = 0 := by
        simp_rw [w, mul_sub]
        rw [integral_sub hint1 hint2, h1, h2, sub_self]
      simpa only [φ, HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply,
        Complex.ofRealCLM_apply, Complex.real_smul] using hsub
    have hae : w 0 =ᵐ[volume] 0 :=
      ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont0.locallyIntegrable hpair0
    have hfun : w 0 = (0 : ℝ → ℂ) :=
      (hcont0.ae_eq_iff_eq volume continuous_zero).mp hae
    intro x
    exact congrFun hfun x
  intro t ht x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact sub_eq_zero.mp (hw0 x)
  · obtain ⟨M₁, hM₁⟩ := hu.2.1 t ht_pos.le
    obtain ⟨M₂, hM₂⟩ := nonlocalEvolutionSol_boundedOn_Icc d hJ hu0 t
    let M : ℝ := max (M₁ + M₂) 0
    let C : ℝ := |d| + 1
    have hC_pos : 0 < C := by positivity
    have hw_iter : ∀ n : ℕ, ∀ s ∈ Icc 0 t, ∀ y : ℝ,
        ‖w s y‖ ≤ M * (C * s) ^ n / ((Nat.factorial n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro s hs y
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        calc ‖w s y‖ ≤ ‖u s y‖ + ‖nonlocalEvolutionSol d J u0hat s y‖ := norm_sub_le _ _
          _ ≤ M₁ + M₂ := add_le_add (hM₁ s hs y) (hM₂ s hs y)
          _ ≤ M := le_max_left _ _
      | succ n ih =>
        intro s hs y
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rw [hw0 y, norm_zero]
          positivity
        · have hw_diff : ∀ r ∈ Ioo 0 s,
              HasDerivAt (fun τ ↦ w τ y)
                ((d : ℂ) * (∫ z, (J (y - z) : ℂ) * w r z) - w r y) r := by
            intro r hr
            have hrIcc : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le.trans hs.2⟩
            have hu_int := integrable_kernel_mul_bounded hJ (hu.1 r hr.1.le)
              (hM₁ r hrIcc) y
            have hs_int := integrable_kernel_mul_bounded hJ (hsol.1 r hr.1.le)
              (hM₂ r hrIcc) y
            have hsub := (hu.2.2.2.1 r hr.1 y).sub (hsol.2.2.2.1 r hr.1 y)
            refine hsub.congr_deriv ?_
            simp_rw [w, mul_sub]
            rw [integral_sub hu_int hs_int]
            ring
          let B : ℝ → ℝ := fun τ ↦ M * (C * τ) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ)
          let B' : ℝ → ℝ := fun τ ↦ C * M * (C * τ) ^ n / ((Nat.factorial n : ℕ) : ℝ)
          have hB_deriv : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := by
            intro τ
            have hlin : HasDerivAt (fun z : ℝ ↦ C * z) C τ := by
              simpa using (hasDerivAt_id τ).const_mul C
            have hpow := ((hlin.pow (n + 1)).const_mul M).div_const
              ((Nat.factorial (n + 1) : ℕ) : ℝ)
            refine hpow.congr_deriv ?_
            dsimp only [B']
            rw [Nat.add_sub_cancel, Nat.factorial_succ]
            push_cast
            field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
          have hbound_deriv : ∀ r ∈ Ioo 0 s,
              ‖(d : ℂ) * (∫ z, (J (y - z) : ℂ) * w r z) - w r y‖ ≤ B' r := by
            intro r hr
            have hrIcc : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le.trans hs.2⟩
            have hconv_le := norm_integral_kernel_mul_le hJ (ih r hrIcc) y
            have hself_le := ih r hrIcc y
            dsimp only [B']
            calc ‖(d : ℂ) * (∫ z, (J (y - z) : ℂ) * w r z) - w r y‖
                ≤ ‖(d : ℂ) * (∫ z, (J (y - z) : ℂ) * w r z)‖ + ‖w r y‖ := norm_sub_le _ _
              _ = |d| * ‖∫ z, (J (y - z) : ℂ) * w r z‖ + ‖w r y‖ := by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |d| * (M * (C * r) ^ n / ((Nat.factorial n : ℕ) : ℝ)) +
                    (M * (C * r) ^ n / ((Nat.factorial n : ℕ) : ℝ)) := by
                  gcongr
              _ = C * M * (C * r) ^ n / ((Nat.factorial n : ℕ) : ℝ) := by dsimp only [C]; ring
          have hw_cont : ContinuousOn (fun τ ↦ w τ y) (Icc 0 s) :=
            ((hu.2.2.1 y).sub (hsol.2.2.1 y)).mono (fun _ hτ ↦ hτ.1)
          have hw_le_delta : ∀ δ ∈ Ioo 0 s, ‖w s y‖ ≤ B s - B δ + ‖w δ y‖ := by
            intro δ hδ
            have hfence := image_norm_le_of_norm_deriv_right_le_deriv_boundary
              (f := fun τ ↦ w τ y - w δ y)
              (f' := fun τ ↦ (d : ℂ) * (∫ z, (J (y - z) : ℂ) * w τ z) - w τ y)
              (a := δ) (b := s)
              ((hw_cont.mono (Icc_subset_Icc_left hδ.1.le)).sub continuousOn_const)
              (fun r hr ↦ by
                have hrIoo : r ∈ Ioo 0 s := ⟨hδ.1.trans_le hr.1, hr.2⟩
                exact ((hw_diff r hrIoo).sub_const (w δ y)).hasDerivWithinAt)
              (B := fun τ ↦ B τ - B δ) (B' := B')
              (by simp)
              (fun τ ↦ (hB_deriv τ).sub_const (B δ))
              (fun r hr ↦ hbound_deriv r ⟨hδ.1.trans_le hr.1, hr.2⟩)
              (right_mem_Icc.mpr hδ.2.le)
            have htri : ‖w s y‖ - ‖w δ y‖ ≤ ‖w s y - w δ y‖ := norm_sub_norm_le _ _
            linarith
          have hlim_r : Tendsto (fun δ : ℝ ↦ B s - B δ + ‖w δ y‖) (𝓝[>] 0) (𝓝 (B s)) := by
            have hB_cont : Continuous B := by
              dsimp only [B]
              fun_prop
            have hB0 : B 0 = 0 := by
              dsimp only [B]
              simp
            have hB_lim : Tendsto (fun δ : ℝ ↦ B s - B δ) (𝓝[>] 0) (𝓝 (B s)) := by
              have hc : Tendsto (fun δ : ℝ ↦ B s - B δ) (𝓝 0) (𝓝 (B s - B 0)) :=
                tendsto_const_nhds.sub hB_cont.continuousAt.tendsto
              rw [hB0, sub_zero] at hc
              exact hc.mono_left nhdsWithin_le_nhds
            have hcw : ContinuousWithinAt (fun δ ↦ w δ y) (Ici 0) 0 :=
              (hu.2.2.1 y 0 le_rfl).sub (hsol.2.2.1 y 0 le_rfl)
            have hw_lim : Tendsto (fun δ : ℝ ↦ ‖w δ y‖) (𝓝[>] 0) (𝓝 0) := by
              have hn := (hcw.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).norm
              simpa [hw0 y] using hn
            simpa using hB_lim.add hw_lim
          have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖w s y‖ ≤ B s - B δ + ‖w δ y‖ := by
            filter_upwards [Ioo_mem_nhdsGT hs_pos] with δ hδ
            exact hw_le_delta δ hδ
          exact ge_of_tendsto hlim_r hev
    have hzero : Tendsto (fun n : ℕ ↦ M * (C * t) ^ n / ((Nat.factorial n : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have h1 := (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero.const_mul M
      simpa [mul_div_assoc, mul_zero] using h1
    have hle0 : ‖w t x‖ ≤ 0 := ge_of_tendsto hzero
      (Eventually.of_forall fun n ↦ hw_iter n t (right_mem_Icc.mpr ht_pos.le) x)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Exponential upper bound for `nonlocalEvolutionSol`: under `IsKernelH1 J`, `0 ≤ d`, and
`0 ≤ t`, `‖nonlocalEvolutionSol d J u0hat t x‖ ≤ (∫ ξ, ‖u0hat ξ‖) * exp ((d - 1) * t)`. -/
theorem nonlocalEvolutionSol_norm_le {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t)
    {J : ℝ → ℝ} (hJ : IsKernelH1 J) {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) (x : ℝ) :
    ‖nonlocalEvolutionSol d J u0hat t x‖ ≤ (∫ ξ, ‖u0hat ξ‖) * Real.exp ((d - 1) * t) := by
  rw [nonlocalEvolutionSol_def]
  have h1 := norm_fourierInv_le_integral_norm
    (fun ξ ↦ nonlocalEvolutionSymbol d J t ξ * u0hat ξ) x
  refine h1.trans ?_
  have h2 : ∫ ξ, ‖nonlocalEvolutionSymbol d J t ξ * u0hat ξ‖ ≤
      ∫ ξ, Real.exp ((d - 1) * t) * ‖u0hat ξ‖ := by
    refine integral_mono (integrable_nonlocalEvolutionSymbol_mul hJ hu0 t).norm
      (hu0.norm.const_mul _) fun ξ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_nonlocalEvolutionSymbol_le hd ht hJ ξ) (norm_nonneg _)
  rwa [integral_const_mul, mul_comm (Real.exp _)] at h2

/-- Exponential upper time estimate for any locally bounded continuous solution of the
nonlocal evolution Cauchy problem with `u₀ ∈ 𝓢'(ℝ, ℂ)` and `û₀ ∈ L¹(ℝ)`. -/
theorem theorem_one_upper {d : ℝ} (hd : 0 ≤ d) {J : ℝ → ℝ} (hJ : IsKernelH1 J)
    {u0hat : ℝ → ℂ} (hu0 : Integrable u0hat) {u0 : 𝓢'(ℝ, ℂ)}
    (hu0_eq : 𝓕 u0 = ((memLp_one_iff_integrable.mpr hu0).toLp u0hat : 𝓢'(ℝ, ℂ)))
    {u : ℝ → ℝ → ℂ} (hu : IsNonlocalCauchySolution d J u0 u)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ‖u t x‖ ≤ (∫ ξ, ‖u0hat ξ‖) * Real.exp ((d - 1) * t) := by
  rw [eq_nonlocalEvolutionSol_of_isNonlocalCauchySolution d hJ hu0 hu0_eq hu t ht x]
  exact nonlocalEvolutionSol_norm_le hd ht hJ hu0 x

end Papers.arxiv_2512_12700

