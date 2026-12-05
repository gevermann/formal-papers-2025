module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Ferraro, Christian Grilletta,
   Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan, "Synchronization and chaos in
   complex ecological communities with delayed interactions", arXiv:2503.21551 (v1),
   https://arxiv.org/abs/2503.21551v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2503_21551.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-!
# Delayed Intraspecific Interactions, Spectral Instability, and Delay-Induced Chaos

Hopf bifurcation equations for delayed intraspecific interactions `u ≠ 0`, linearized fluctuation
power spectrum `δC(ω) = B(ω) / (1 - σ² B(ω))`, the `u = 0` vs `u < 0` spectral contrast,
delay-induced chaos at nonzero maximizing frequency `ω_max > 0` for `-1 < u < 0`, and the
delay-independent `σ = √2` UFP–MA transition, proved under standard Lean axioms.

## Main declarations

- `intraCosFactor`, `intraSinFactor`, `intraDelayHopfEigenvalueEq`,
  `intra_delay_hopf_real_imag_iff`, `intra_delay_hopf_phase_amplitude`,
  `intraCriticalAmplitude`, `intraCriticalPhase`, `intra_delay_critical_integral_equations`:
  Hopf bifurcation equations and Gaussian self-consistency integrals for `u ≠ 0`.
- `chaosResponseDenom`, `chaosResponseDenom_eq_normSq`, `chaosResponseDenom_nonneg`,
  `chaosResponseDenom_pos`, `chaosResponseB`, `chaosResponseB_nonneg`, `chaosResponseB_even`:
  linearized fluctuation denominator and Gaussian response integral `B(ω)`.
- `fluctuation_spectrum_self_consistent`, `fluctuation_spectrum_instability_iff`:
  self-consistent fluctuation power spectrum `δC(ω)` and instability criterion `σ² B(ω) = 1`.
- `chaosResponseB_zero_le_zero`, `chaosResponseB_zero_lt_zero`, `chaosResponseB_zero_zero`,
  `ufp_ma_transition_sigma_sqrt_two`: `u = 0` zero-frequency maximization of `B(ω)` and the
  delay-independent `σ = √2` UFP–MA transition.
- `continuous_chaosResponseB`, `tendsto_chaosResponseB_cocompact`,
  `tendsto_chaosResponseB_pi_div_tau_atTop`, `delay_induced_chaos_critical_point`:
  continuity, high-frequency decay, large-delay enhancement `B(π / τ) > B(0)`, and existence of a
  positive global-maximizer frequency `ω_max > 0` and critical heterogeneity
  `σ_c = 1 / √(B(ω_max)) < 1 / √(B(0))` for `-1 < u < 0`.

## Source correspondence

- `2_results.tex`: lines 86, 233–236.
- `4_MM.tex`: lines 105–142.
- `SI.tex`: lines 113–119 (`σ = √2` UFP–MA transition).
- `arXiv:2503.21551v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ## Delayed Intraspecific Interactions (`u ≠ 0`) Hopf Criticality -/

/-- Intraspecific cosine factor `C_u(θ) = 1 - u cos θ` in the `u ≠ 0` Hopf equations. -/
@[expose] noncomputable def intraCosFactor (u θ : ℝ) : ℝ := 1 - u * Real.cos θ

@[simp] lemma intraCosFactor_apply (u θ : ℝ) : intraCosFactor u θ = 1 - u * Real.cos θ := rfl
lemma intraCosFactor_def (u : ℝ) : intraCosFactor u = fun θ ↦ 1 - u * Real.cos θ := rfl

/-- Intraspecific sine factor `S_u(θ) = u sin θ` in the `u ≠ 0` Hopf equations. -/
@[expose] noncomputable def intraSinFactor (u θ : ℝ) : ℝ := u * Real.sin θ

@[simp] lemma intraSinFactor_apply (u θ : ℝ) : intraSinFactor u θ = u * Real.sin θ := rfl
lemma intraSinFactor_def (u : ℝ) : intraSinFactor u = fun θ ↦ u * Real.sin θ := rfl

/-- Characteristic eigenvalue equation with delayed intraspecific interactions `u`:
`λ = x^*(z) [-1 + u e^{-λ τ} + (μ + σ z) A(z)⁻¹ e^{-i φ(z)} e^{-λ τ}]`. -/
@[expose] def intraDelayHopfEigenvalueEq (μ σ z u τ xStar A φ : ℝ) (lam : ℂ) : Prop :=
  lam = (xStar : ℂ) * (-1 + (u : ℂ) * Complex.exp (-lam * τ) +
    ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ * Complex.exp (-Complex.I * φ) * Complex.exp (-lam * τ))

lemma intraDelayHopfEigenvalueEq_iff (μ σ z u τ xStar A φ : ℝ) (lam : ℂ) :
    intraDelayHopfEigenvalueEq μ σ z u τ xStar A φ lam ↔
      lam = (xStar : ℂ) * (-1 + (u : ℂ) * Complex.exp (-lam * τ) +
        ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ * Complex.exp (-Complex.I * φ) *
          Complex.exp (-lam * τ)) := Iff.rfl

private lemma exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]; simp [sub_eq_add_neg]

private lemma exp_neg_I_mul_prod (ω τ : ℝ) :
    Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
  have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = -Complex.I * ((ω * τ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, exp_neg_I_mul_real]

private lemma intra_delay_hopf_rhs_re_im (μ σ z u τ xStar A φ ω : ℝ) :
    let rhs : ℂ := (xStar : ℂ) * (-1 + (u : ℂ) * Complex.exp (-(Complex.I * ω) * τ) +
      ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ * Complex.exp (-Complex.I * φ) *
        Complex.exp (-(Complex.I * ω) * τ))
    rhs.re = xStar * (-intraCosFactor u (ω * τ) + (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ)) ∧
      rhs.im = -xStar * (intraSinFactor u (ω * τ) + (μ + σ * z) * A⁻¹ * Real.sin (φ + ω * τ)) := by
  dsimp only
  have hexp2 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))
      = (Real.cos (φ + ω * τ) : ℂ) - (Real.sin (φ + ω * τ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add]
    have hsum : -Complex.I * (φ : ℂ) + -(Complex.I * (ω : ℂ)) * (τ : ℂ) =
        -Complex.I * ((φ + ω * τ : ℝ) : ℂ) := by push_cast; ring
    rw [hsum, exp_neg_I_mul_real]
  have hassoc : ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ * Complex.exp (-Complex.I * (φ : ℂ)) *
      Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) = (((μ + σ * z) * A⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))) := by
    push_cast; ring
  rw [hassoc, hexp2, exp_neg_I_mul_prod]
  simp only [intraCosFactor_apply, intraSinFactor_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- Separating real and imaginary parts of the delayed intraspecific eigenvalue equation at
`λ = i ω` (`x^* > 0`) yields `(μ + σ z) A⁻¹ cos(φ + ω τ) = C_u(ω τ)` and
`(μ + σ z) A⁻¹ sin(φ + ω τ) = -(ω / x^* + S_u(ω τ))`. -/
theorem intra_delay_hopf_real_imag_iff {μ σ z u τ xStar A φ ω : ℝ}
    (hxStar : 0 < xStar) :
    intraDelayHopfEigenvalueEq μ σ z u τ xStar A φ (Complex.I * ω) ↔
      (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ) = intraCosFactor u (ω * τ) ∧
        (μ + σ * z) * A⁻¹ * Real.sin (φ + ω * τ) = -(ω / xStar + intraSinFactor u (ω * τ)) := by
  rw [intraDelayHopfEigenvalueEq_iff, Complex.ext_iff]
  obtain ⟨hre, him⟩ := intra_delay_hopf_rhs_re_im μ σ z u τ xStar A φ ω
  have hlhs_re : (Complex.I * (ω : ℂ)).re = 0 := by simp
  have hlhs_im : (Complex.I * (ω : ℂ)).im = ω := by simp
  rw [hlhs_re, hlhs_im, hre, him]
  have hx_ne : xStar ≠ 0 := hxStar.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -intraCosFactor u (ω * τ) + (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h <;> [exact absurd h hx_ne; exact h]
    have h2' : ω / xStar = -(intraSinFactor u (ω * τ) + (μ + σ * z) * A⁻¹ * Real.sin (φ + ω * τ)) :=
      by rw [div_eq_iff hx_ne]; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; ring, ?_⟩
    rw [h2]; field_simp [hx_ne]; ring

private lemma cos_sin_neg_arctan_div {C Y : ℝ} (hC : 0 < C) :
    Real.cos (-Real.arctan (Y / C)) = C / Real.sqrt (C ^ 2 + Y ^ 2) ∧
      Real.sin (-Real.arctan (Y / C)) = -Y / Real.sqrt (C ^ 2 + Y ^ 2) := by
  have h1 : 1 + (Y / C) ^ 2 = (C ^ 2 + Y ^ 2) / C ^ 2 := by field_simp [hC.ne']
  have hsqrt : Real.sqrt (1 + (Y / C) ^ 2) = Real.sqrt (C ^ 2 + Y ^ 2) / C := by
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hC.le]
  have hsqrt_pos : 0 < Real.sqrt (C ^ 2 + Y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨by rw [Real.cos_neg, Real.cos_arctan, hsqrt]; field_simp [hC.ne', hsqrt_pos.ne'],
    by rw [Real.sin_neg, Real.sin_arctan, hsqrt]; field_simp [hC.ne', hsqrt_pos.ne']⟩

/-- On `-π / 2 < φ + ω τ < π / 2` with `0 < C_u(ω τ)`, `x^* > 0`, `A ≠ 0`, and `μ + σ z ≠ 0`,
the delayed intraspecific Hopf equation at `λ = i ω` holds if and only if
`φ = -ω τ - arctan((ω / x^* + S_u(ω τ)) / C_u(ω τ))` and
`A = (μ + σ z) / √(C_u(ω τ)² + (ω / x^* + S_u(ω τ))²)`. -/
theorem intra_delay_hopf_phase_amplitude {μ σ z u τ xStar A φ ω : ℝ}
    (hxStar : 0 < xStar) (hA : A ≠ 0) (hcoupling : μ + σ * z ≠ 0)
    (hC : 0 < intraCosFactor u (ω * τ))
    (hbranch : -Real.pi / 2 < φ + ω * τ ∧ φ + ω * τ < Real.pi / 2) :
    intraDelayHopfEigenvalueEq μ σ z u τ xStar A φ (Complex.I * ω) ↔
      φ = -ω * τ -
          Real.arctan ((ω / xStar + intraSinFactor u (ω * τ)) / intraCosFactor u (ω * τ)) ∧
        A = (μ + σ * z) / Real.sqrt ((intraCosFactor u (ω * τ)) ^ 2 +
            (ω / xStar + intraSinFactor u (ω * τ)) ^ 2) := by
  rw [intra_delay_hopf_real_imag_iff hxStar]
  set θ : ℝ := φ + ω * τ
  set C : ℝ := intraCosFactor u (ω * τ)
  set Y : ℝ := ω / xStar + intraSinFactor u (ω * τ)
  have hsqrt_pos : 0 < Real.sqrt (C ^ 2 + Y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨hcos_eq, hsin_eq⟩
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hbranch.1], hbranch.2⟩
    have htan : Real.tan θ = -(Y / C) := by
      rw [Real.tan_eq_sin_div_cos]
      have hr_ne : (μ + σ * z) * A⁻¹ ≠ 0 := mul_ne_zero hcoupling (inv_ne_zero hA)
      have hsin_val : Real.sin θ * C = -Y * Real.cos θ := mul_left_cancel₀ hr_ne
        (by linear_combination C * hsin_eq + Y * hcos_eq)
      field_simp [hcos_pos.ne', hC.ne']; linarith
    have hθ_eq : θ = -Real.arctan (Y / C) := by
      have harctan := congrArg Real.arctan htan
      rwa [Real.arctan_tan (by linarith [hbranch.1]) hbranch.2, Real.arctan_neg] at harctan
    have hcos_val : Real.cos θ = C / Real.sqrt (C ^ 2 + Y ^ 2) := by
      rw [hθ_eq]; exact (cos_sin_neg_arctan_div hC).1
    have hAC : A * C = ((μ + σ * z) / Real.sqrt (C ^ 2 + Y ^ 2)) * C := by
      calc A * C = A * ((μ + σ * z) * A⁻¹ * Real.cos θ) := by rw [hcos_eq]
        _ = (μ + σ * z) * Real.cos θ := by field_simp [hA]
        _ = ((μ + σ * z) / Real.sqrt (C ^ 2 + Y ^ 2)) * C := by rw [hcos_val]; ring
    exact ⟨by dsimp only [θ] at hθ_eq; linarith, mul_right_cancel₀ hC.ne' hAC⟩
  · rintro ⟨hφ_eq, hA_eq⟩
    have hθ_eq : θ = -Real.arctan (Y / C) := by dsimp only [θ]; linarith
    obtain ⟨hcos_val, hsin_val⟩ := cos_sin_neg_arctan_div hC
    rw [← hθ_eq] at hcos_val hsin_val
    exact ⟨by rw [hA_eq, hcos_val]; field_simp [hcoupling, hsqrt_pos.ne'],
      by rw [hA_eq, hsin_val]; field_simp [hcoupling, hsqrt_pos.ne']⟩

/-- Species-dependent critical amplitude `A(z)` for delayed intraspecific interactions `u`,
vanishing when `x^*_u(z) = 0`. -/
@[expose] noncomputable def intraCriticalAmplitude (μ σ u mStar τ ω z : ℝ) : ℝ :=
  let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
  if xStar = 0 then 0 else (μ + σ * z) /
    Real.sqrt ((intraCosFactor u (ω * τ)) ^ 2 + (ω / xStar + intraSinFactor u (ω * τ)) ^ 2)

@[simp] lemma intraCriticalAmplitude_apply (μ σ u mStar τ ω z : ℝ) :
    intraCriticalAmplitude μ σ u mStar τ ω z =
      let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
      if xStar = 0 then 0 else (μ + σ * z) / Real.sqrt ((intraCosFactor u (ω * τ)) ^ 2 +
        (ω / xStar + intraSinFactor u (ω * τ)) ^ 2) := rfl

lemma intraCriticalAmplitude_def (μ σ u mStar τ ω : ℝ) :
    intraCriticalAmplitude μ σ u mStar τ ω = fun z ↦
      let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
      if xStar = 0 then 0 else (μ + σ * z) / Real.sqrt ((intraCosFactor u (ω * τ)) ^ 2 +
        (ω / xStar + intraSinFactor u (ω * τ)) ^ 2) := rfl

/-- Species-dependent critical phase shift `φ(z)` for delayed intraspecific interactions `u`,
vanishing when `x^*_u(z) = 0`. -/
@[expose] noncomputable def intraCriticalPhase (μ σ u mStar τ ω z : ℝ) : ℝ :=
  let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
  if xStar = 0 then 0 else
    -ω * τ - Real.arctan ((ω / xStar + intraSinFactor u (ω * τ)) / intraCosFactor u (ω * τ))

@[simp] lemma intraCriticalPhase_apply (μ σ u mStar τ ω z : ℝ) :
    intraCriticalPhase μ σ u mStar τ ω z =
      let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
      if xStar = 0 then 0 else -ω * τ - Real.arctan ((ω / xStar + intraSinFactor u (ω * τ)) /
        intraCosFactor u (ω * τ)) := rfl

lemma intraCriticalPhase_def (μ σ u mStar τ ω : ℝ) :
    intraCriticalPhase μ σ u mStar τ ω = fun z ↦
      let xStar := quenchedEquilibriumWithIntra μ σ u mStar z
      if xStar = 0 then 0 else -ω * τ - Real.arctan ((ω / xStar + intraSinFactor u (ω * τ)) /
        intraCosFactor u (ω * τ)) := rfl

private lemma intra_critical_integrand_re_im {μ σ u mStar τ ω : ℝ}
    (hC : 0 < intraCosFactor u (ω * τ)) (z : ℝ) :
    let term : ℂ := (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ) *
      Complex.exp (Complex.I * intraCriticalPhase μ σ u mStar τ ω z) *
      Complex.exp (Complex.I * (ω * τ))
    let xStar : ℝ := quenchedEquilibriumWithIntra μ σ u mStar z
    let C : ℝ := intraCosFactor u (ω * τ)
    let Y : ℝ := ω / xStar + intraSinFactor u (ω * τ)
    term.re = (if xStar = 0 then 0 else (μ + σ * z) * C / (C ^ 2 + Y ^ 2)) ∧
      term.im = -(if xStar = 0 then 0 else (μ + σ * z) * Y / (C ^ 2 + Y ^ 2)) := by
  dsimp only
  set xStar := quenchedEquilibriumWithIntra μ σ u mStar z
  set C := intraCosFactor u (ω * τ)
  set Y := ω / xStar + intraSinFactor u (ω * τ)
  by_cases hx0 : xStar = 0
  · have hA0 : intraCriticalAmplitude μ σ u mStar τ ω z = 0 := by
      simp only [intraCriticalAmplitude_apply, xStar, hx0, ↓reduceIte]
    rw [hA0]; simp [hx0]
  · have hA : intraCriticalAmplitude μ σ u mStar τ ω z =
        (μ + σ * z) / Real.sqrt (C ^ 2 + Y ^ 2) := by
      simp only [intraCriticalAmplitude_apply, xStar, hx0, ↓reduceIte, C, Y]
    have hφ : intraCriticalPhase μ σ u mStar τ ω z + ω * τ = -Real.arctan (Y / C) := by
      simp only [intraCriticalPhase_apply, xStar, hx0, ↓reduceIte, C, Y]; ring
    have hexp : Complex.exp (Complex.I * (intraCriticalPhase μ σ u mStar τ ω z : ℂ)) *
        Complex.exp (Complex.I * ((ω : ℂ) * (τ : ℂ))) =
        (Real.cos (-Real.arctan (Y / C)) : ℂ) +
          (Real.sin (-Real.arctan (Y / C)) : ℂ) * Complex.I := by
      rw [← Complex.exp_add]
      have harg : Complex.I * (intraCriticalPhase μ σ u mStar τ ω z : ℂ) +
          Complex.I * ((ω : ℂ) * (τ : ℂ)) = ((-Real.arctan (Y / C) : ℝ) : ℂ) * Complex.I := by
        have hφc : ((intraCriticalPhase μ σ u mStar τ ω z : ℂ) + (ω : ℂ) * (τ : ℂ)) =
            ((-Real.arctan (Y / C) : ℝ) : ℂ) := by exact_mod_cast hφ
        linear_combination Complex.I * hφc
      rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [mul_assoc (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ), hexp, hA]
    obtain ⟨hcos, hsin⟩ := cos_sin_neg_arctan_div (Y := Y) hC
    rw [hcos, hsin]
    have hsq : Real.sqrt (C ^ 2 + Y ^ 2) ^ 2 = C ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
    have hsqrt_ne : Real.sqrt (C ^ 2 + Y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hden_ne : C ^ 2 + Y ^ 2 ≠ 0 := by positivity
    simp only [hx0, ↓reduceIte, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    exact ⟨by field_simp [hsqrt_ne, hden_ne]; rw [hsq]; ring,
      by field_simp [hsqrt_ne, hden_ne]; rw [hsq]; ring⟩

/-- Gaussian self-consistency equations at the Hopf bifurcation with delayed intraspecific
interactions `u` (`0 < C_u(ω τ)`): if `∫ z, A(z) e^{i φ(z)} Dz = 1`, then separating real and
imaginary parts after multiplying by `e^{i ω τ}` yields the `cos(ω τ)` and `sin(ω τ)` equations
(with `0` where `x^*_u(z) = 0`). -/
theorem intra_delay_critical_integral_equations {μ σ u mStar τ ω : ℝ}
    (hC : 0 < intraCosFactor u (ω * τ))
    (hint : Integrable (fun z : ℝ ↦ (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ) *
      Complex.exp (Complex.I * intraCriticalPhase μ σ u mStar τ ω z)) (gaussianReal 0 1))
    (havg : ∫ z : ℝ, (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ) *
      Complex.exp (Complex.I * intraCriticalPhase μ σ u mStar τ ω z) ∂(gaussianReal 0 1) = 1) :
    Real.cos (ω * τ) =
        ∫ z : ℝ, (if quenchedEquilibriumWithIntra μ σ u mStar z = 0 then 0 else
          (μ + σ * z) * intraCosFactor u (ω * τ) / ((intraCosFactor u (ω * τ)) ^ 2 +
            (ω / quenchedEquilibriumWithIntra μ σ u mStar z +
              intraSinFactor u (ω * τ)) ^ 2)) ∂(gaussianReal 0 1) ∧
      Real.sin (ω * τ) =
        -∫ z : ℝ, (if quenchedEquilibriumWithIntra μ σ u mStar z = 0 then 0 else
          (μ + σ * z) * (ω / quenchedEquilibriumWithIntra μ σ u mStar z +
            intraSinFactor u (ω * τ)) / ((intraCosFactor u (ω * τ)) ^ 2 +
            (ω / quenchedEquilibriumWithIntra μ σ u mStar z +
              intraSinFactor u (ω * τ)) ^ 2)) ∂(gaussianReal 0 1) := by
  let c : ℂ := Complex.exp (Complex.I * (ω * τ))
  have hint_mul : Integrable (fun z : ℝ ↦ (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ) *
      Complex.exp (Complex.I * intraCriticalPhase μ σ u mStar τ ω z) * c) (gaussianReal 0 1) :=
    hint.mul_const c
  have hmul_eq : (∫ z : ℝ, (intraCriticalAmplitude μ σ u mStar τ ω z : ℂ) *
      Complex.exp (Complex.I * intraCriticalPhase μ σ u mStar τ ω z) * c ∂(gaussianReal 0 1)) =
      c := by rw [integral_mul_const, havg, one_mul]
  have hc_expr : c = (Real.cos (ω * τ) : ℂ) + (Real.sin (ω * τ) : ℂ) * Complex.I := by
    dsimp only [c]; rw [← Complex.ofReal_mul, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hc_re : c.re = Real.cos (ω * τ) := by
    rw [hc_expr]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero]
  have hc_im : c.im = Real.sin (ω * τ) := by
    rw [hc_expr]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
  constructor
  · have hre := congrArg Complex.re hmul_eq
    have hcomm := Complex.reCLM.integral_comp_comm hint_mul
    dsimp only [Complex.reCLM_apply] at hre hcomm
    rw [hc_re, ← hcomm] at hre; rw [← hre]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [c]; exact (intra_critical_integrand_re_im hC z).1
  · have him := congrArg Complex.im hmul_eq
    have hcomm := Complex.imCLM.integral_comp_comm hint_mul
    dsimp only [Complex.imCLM_apply] at him hcomm
    rw [hc_im, ← hcomm] at him; rw [← him, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [c]; exact (intra_critical_integrand_re_im hC z).2

/-! ## Linearized Fluctuation Power Spectrum and Delay-Induced Chaos -/

/-- Denominator `ω² + 2 x u ω sin(ω τ) + x² (1 - 2 u cos(ω τ) + u²)` in the linearized
response integral `B(ω)` for delayed intraspecific interaction `u`. -/
@[expose] noncomputable def chaosResponseDenom (u τ ω x : ℝ) : ℝ :=
  ω ^ 2 + 2 * x * u * ω * Real.sin (ω * τ) + x ^ 2 * (1 - 2 * u * Real.cos (ω * τ) + u ^ 2)

@[simp] lemma chaosResponseDenom_apply (u τ ω x : ℝ) :
    chaosResponseDenom u τ ω x = ω ^ 2 + 2 * x * u * ω * Real.sin (ω * τ) +
      x ^ 2 * (1 - 2 * u * Real.cos (ω * τ) + u ^ 2) := rfl

lemma chaosResponseDenom_def (u τ ω : ℝ) :
    chaosResponseDenom u τ ω = fun x ↦ ω ^ 2 + 2 * x * u * ω * Real.sin (ω * τ) +
      x ^ 2 * (1 - 2 * u * Real.cos (ω * τ) + u ^ 2) := rfl

/-- Exact real-and-imaginary sum-of-squares decomposition
`chaosResponseDenom u τ ω x = (x (1 - u cos(ω τ)))² + (ω + x u sin(ω τ))²`. -/
private lemma chaosResponseDenom_eq_add_sq (u τ ω x : ℝ) :
    chaosResponseDenom u τ ω x =
      (x * (1 - u * Real.cos (ω * τ))) ^ 2 + (ω + x * u * Real.sin (ω * τ)) ^ 2 := by
  rw [chaosResponseDenom_apply]
  linear_combination -(x ^ 2 * u ^ 2 * Real.cos_sq_add_sin_sq (ω * τ))

/-- Exact complex squared-modulus representation
`chaosResponseDenom u τ ω x = ‖x (1 - u e^{-i ω τ}) + i ω‖²`. -/
theorem chaosResponseDenom_eq_normSq (u τ ω x : ℝ) :
    chaosResponseDenom u τ ω x = Complex.normSq
      ((x : ℂ) * (1 - (u : ℂ) * Complex.exp (-Complex.I * ω * τ)) + Complex.I * ω) := by
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using exp_neg_I_mul_prod ω τ
  rw [hexp, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, chaosResponseDenom_apply]
  linear_combination -(x ^ 2 * u ^ 2 * Real.cos_sq_add_sin_sq (ω * τ))

/-- Nonnegativity of `chaosResponseDenom u τ ω x` for all parameters. -/
theorem chaosResponseDenom_nonneg (u τ ω x : ℝ) : 0 ≤ chaosResponseDenom u τ ω x := by
  rw [chaosResponseDenom_eq_normSq]; exact Complex.normSq_nonneg _

/-- Strict positivity of `chaosResponseDenom u τ ω x` for `|u| ≤ 1` whenever `ω ≠ 0` or
`x ≠ 0 ∧ u ≠ 1`. -/
theorem chaosResponseDenom_pos {u τ ω x : ℝ} (hu : |u| ≤ 1) (h : ω ≠ 0 ∨ (x ≠ 0 ∧ u ≠ 1)) :
    0 < chaosResponseDenom u τ ω x := by
  rw [chaosResponseDenom_eq_normSq, Complex.normSq_pos]
  intro hz
  have hexp : Complex.exp (-Complex.I * (ω : ℂ) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - (Real.sin (ω * τ) : ℂ) * Complex.I := by
    simpa [mul_assoc] using exp_neg_I_mul_prod ω τ
  have hre := congrArg Complex.re hz; have him := congrArg Complex.im hz
  rw [hexp] at hre him
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
  have hre' : x * (1 - u * Real.cos (ω * τ)) = 0 := by linarith
  have him' : x * u * Real.sin (ω * τ) + ω = 0 := by linarith
  by_cases hx0 : x = 0
  · subst hx0; simp only [zero_mul, zero_add] at him'
    rcases h with hω | ⟨hxne, _⟩ <;> [exact hω him'; exact hxne rfl]
  · have huc : u * Real.cos (ω * τ) = 1 := by
      rcases mul_eq_zero.mp hre' with hx | h1 <;> [exact absurd hx hx0; linarith]
    have habs_cos : |Real.cos (ω * τ)| = 1 := le_antisymm (Real.abs_cos_le_one _) <| by
      calc 1 = |u * Real.cos (ω * τ)| := by rw [huc, abs_one]
        _ = |u| * |Real.cos (ω * τ)| := abs_mul _ _
        _ ≤ 1 * |Real.cos (ω * τ)| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
        _ = |Real.cos (ω * τ)| := one_mul _
    have hsin0 : Real.sin (ω * τ) = 0 := by
      have hsq : Real.cos (ω * τ) ^ 2 = 1 := by rw [← sq_abs, habs_cos, one_pow]
      exact sq_eq_zero_iff.mp (by linarith [Real.cos_sq_add_sin_sq (ω * τ)])
    have hω0 : ω = 0 := by rw [hsin0, mul_zero, zero_add] at him'; exact him'
    have hu1 : u = 1 := by rw [hω0, zero_mul, Real.cos_zero, mul_one] at huc; exact huc
    rcases h with hω | ⟨_, hu_ne⟩ <;> [exact hω hω0; exact hu_ne hu1]

/-- Linearized frequency-response integral `B(ω)` governing `δC(ω) = B(ω) / (1 - σ² B(ω))`. -/
@[expose] noncomputable def chaosResponseB (μ σ u τ mStar ω : ℝ) : ℝ :=
  ∫ z : ℝ, (if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
    (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
      (quenchedEquilibriumWithIntra μ σ u mStar z) else 0) ∂(gaussianReal 0 1)

@[simp] lemma chaosResponseB_apply (μ σ u τ mStar ω : ℝ) :
    chaosResponseB μ σ u τ mStar ω = ∫ z : ℝ, (if 0 < quenchedEquilibriumWithIntra μ σ u mStar z
      then (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
        (quenchedEquilibriumWithIntra μ σ u mStar z) else 0) ∂(gaussianReal 0 1) := rfl

lemma chaosResponseB_def (μ σ u τ mStar : ℝ) :
    chaosResponseB μ σ u τ mStar = fun ω ↦ ∫ z : ℝ, (if 0 < quenchedEquilibriumWithIntra μ σ u
      mStar z then (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
        (quenchedEquilibriumWithIntra μ σ u mStar z) else 0) ∂(gaussianReal 0 1) := rfl

/-- Nonnegativity of `chaosResponseB μ σ u τ mStar ω`. -/
theorem chaosResponseB_nonneg (μ σ u τ mStar ω : ℝ) : 0 ≤ chaosResponseB μ σ u τ mStar ω := by
  rw [chaosResponseB_apply]
  refine integral_nonneg fun z ↦ ?_
  split_ifs
  · exact div_nonneg (sq_nonneg _) (chaosResponseDenom_nonneg _ _ _ _)
  · exact le_rfl

/-- Evenness `B(-ω) = B(ω)` of the frequency-response integral `chaosResponseB`. -/
theorem chaosResponseB_even (μ σ u τ mStar ω : ℝ) :
    chaosResponseB μ σ u τ mStar (-ω) = chaosResponseB μ σ u τ mStar ω := by
  simp only [chaosResponseB_apply]
  congr 1; funext z
  have hden : chaosResponseDenom u τ (-ω) (quenchedEquilibriumWithIntra μ σ u mStar z) =
      chaosResponseDenom u τ ω (quenchedEquilibriumWithIntra μ σ u mStar z) := by
    simp only [chaosResponseDenom_apply, neg_mul, Real.sin_neg, Real.cos_neg]; ring
  rw [hden]

/-- Self-consistent fluctuation power spectrum `δC(ω) = B(ω) / (1 - σ² B(ω))` solved from
`δC(ω) = B(ω) (σ² δC(ω) + 1)` for `B(ω) = chaosResponseB μ σ u τ mStar ω` away from the spectral
instability locus `1 - σ² B(ω) = 0` (`4_MM.tex` `\label{eq:gamma-C}`). -/
theorem fluctuation_spectrum_self_consistent {μ σ u τ mStar ω δC : ℝ}
    (hself : δC = chaosResponseB μ σ u τ mStar ω * (σ ^ 2 * δC + 1))
    (hden : 1 - σ ^ 2 * chaosResponseB μ σ u τ mStar ω ≠ 0) :
    δC = chaosResponseB μ σ u τ mStar ω / (1 - σ ^ 2 * chaosResponseB μ σ u τ mStar ω) := by
  rw [eq_div_iff hden]; linarith

/-- Spectral instability threshold for `chaosResponseB`: the denominator of `δC(ω)` vanishes if
and only if `σ² B(ω) = 1` (`4_MM.tex` `\label{eq:gamma-instability}`). -/
theorem fluctuation_spectrum_instability_iff (μ σ u τ mStar ω : ℝ) :
    1 - σ ^ 2 * chaosResponseB μ σ u τ mStar ω = 0 ↔
      σ ^ 2 * chaosResponseB μ σ u τ mStar ω = 1 :=
  sub_eq_zero.trans eq_comm

/-! ### Unstructured (`u = 0`) Zero-Frequency Maximization and `σ = √2` Transition -/

private lemma measurableSet_survivingWithIntra (μ σ u mStar : ℝ) :
    MeasurableSet {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z} := by
  have hcont : Continuous (fun z : ℝ ↦ quenchedEquilibriumWithIntra μ σ u mStar z) := by
    simp only [quenchedEquilibriumWithIntra_apply]
    exact continuous_const.max
      ((continuous_const.add ((continuous_const.add (continuous_const.mul continuous_id)).mul
        continuous_const)).div_const _)
  exact (isOpen_Ioi.preimage hcont).measurableSet

private lemma aemeasurable_chaosIntegrand (μ σ u τ mStar ω : ℝ) :
    AEStronglyMeasurable
      (fun z : ℝ ↦ if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
        (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
          (quenchedEquilibriumWithIntra μ σ u mStar z) else 0)
      (gaussianReal 0 1) := by
  have hq : Continuous (fun z : ℝ ↦ quenchedEquilibriumWithIntra μ σ u mStar z) := by
    simp only [quenchedEquilibriumWithIntra_apply]
    exact continuous_const.max
      ((continuous_const.add ((continuous_const.add (continuous_const.mul continuous_id)).mul
        continuous_const)).div_const _)
  have hden : Measurable (fun z : ℝ ↦
      chaosResponseDenom u τ ω (quenchedEquilibriumWithIntra μ σ u mStar z)) := by
    simp only [chaosResponseDenom_apply]
    fun_prop
  have hquot : Measurable (fun z : ℝ ↦
      (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 /
        chaosResponseDenom u τ ω (quenchedEquilibriumWithIntra μ σ u mStar z)) :=
    (hq.measurable.pow_const 2).div hden
  exact (Measurable.ite (measurableSet_survivingWithIntra μ σ u mStar)
    hquot measurable_const).aestronglyMeasurable

private lemma norm_chaosIntegrand_le {μ σ u τ mStar : ℝ} (hu : |u| < 1) (ω z : ℝ) :
    ‖if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
      (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
        (quenchedEquilibriumWithIntra μ σ u mStar z) else 0‖ ≤ ((1 - |u|) ^ 2)⁻¹ := by
  have h1u : 0 < 1 - |u| := sub_pos.mpr hu
  rw [Real.norm_eq_abs]
  split_ifs with hx
  · set x := quenchedEquilibriumWithIntra μ σ u mStar z
    have hcos_le : u * Real.cos (ω * τ) ≤ |u| := by
      calc u * Real.cos (ω * τ) ≤ |u * Real.cos (ω * τ)| := le_abs_self _
        _ = |u| * |Real.cos (ω * τ)| := abs_mul _ _
        _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |u| := mul_one _
    have hden_ge : x ^ 2 * (1 - |u|) ^ 2 ≤ chaosResponseDenom u τ ω x := by
      rw [chaosResponseDenom_eq_add_sq]
      have hsq : (x * (1 - |u|)) ^ 2 ≤ (x * (1 - u * Real.cos (ω * τ))) ^ 2 :=
        sq_le_sq' (by nlinarith) (mul_le_mul_of_nonneg_left (by linarith) hx.le)
      nlinarith [sq_nonneg (ω + x * u * Real.sin (ω * τ))]
    have hden_pos : 0 < chaosResponseDenom u τ ω x := lt_of_lt_of_le (by positivity) hden_ge
    rw [abs_of_nonneg (div_nonneg (sq_nonneg x) hden_pos.le)]
    calc x ^ 2 / chaosResponseDenom u τ ω x
        ≤ x ^ 2 / (x ^ 2 * (1 - |u|) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) hden_ge
      _ = ((1 - |u|) ^ 2)⁻¹ := by field_simp [hx.ne', h1u.ne']
  · rw [abs_zero]; positivity

private lemma integrable_chaosIntegrand_of_abs_lt_one {μ σ u τ mStar ω : ℝ} (hu : |u| < 1) :
    Integrable
      (fun z : ℝ ↦ if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
        (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ ω
          (quenchedEquilibriumWithIntra μ σ u mStar z) else 0)
      (gaussianReal 0 1) :=
  Integrable.mono' (integrable_const ((1 - |u|) ^ 2)⁻¹)
    (aemeasurable_chaosIntegrand μ σ u τ mStar ω)
    (Filter.Eventually.of_forall (norm_chaosIntegrand_le hu ω))

/-- At `u = 0` and `ω = 0`, `chaosResponseB` reduces to the surviving-species fraction
`P(x^*(z) > 0)` under `gaussianReal 0 1`, independently of the delay `τ`. -/
theorem chaosResponseB_zero_zero (μ σ τ mStar : ℝ) :
    chaosResponseB μ σ 0 τ mStar 0 =
      (gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibrium μ σ mStar z} := by
  rw [chaosResponseB_apply]
  set s : Set ℝ := {z : ℝ | 0 < quenchedEquilibrium μ σ mStar z}
  have hs_meas : MeasurableSet s := by
    simpa [s, quenchedEquilibriumWithIntra_apply, quenchedEquilibrium_apply] using
      measurableSet_survivingWithIntra μ σ 0 mStar
  have h_eq :
      (fun z : ℝ ↦
        if 0 < quenchedEquilibriumWithIntra μ σ 0 mStar z then
          (quenchedEquilibriumWithIntra μ σ 0 mStar z) ^ 2 /
            chaosResponseDenom 0 τ 0 (quenchedEquilibriumWithIntra μ σ 0 mStar z)
        else 0) = s.indicator (1 : ℝ → ℝ) := by
    funext z
    have hq : quenchedEquilibriumWithIntra μ σ 0 mStar z = quenchedEquilibrium μ σ mStar z := by
      simp [quenchedEquilibriumWithIntra_apply, quenchedEquilibrium_apply]
    have hd : chaosResponseDenom 0 τ 0 (quenchedEquilibrium μ σ mStar z) =
        (quenchedEquilibrium μ σ mStar z) ^ 2 := by simp [chaosResponseDenom_apply]
    rw [hq, hd]
    by_cases hz : z ∈ s
    · have hpos : 0 < quenchedEquilibrium μ σ mStar z := hz
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), Set.indicator_of_mem hz,
        div_self (pow_ne_zero 2 hpos.ne'), Pi.one_apply]
    · rw [ite_eq_right_iff.mpr (fun (h : 0 < quenchedEquilibrium μ σ mStar z) ↦ absurd h hz),
        Set.indicator_of_notMem hz]
  rw [h_eq, integral_indicator_one hs_meas]

/-- Without delayed intraspecific interactions (`u = 0`), `chaosResponseB` is globally maximized at
zero frequency `ω = 0` for every delay `τ`. -/
theorem chaosResponseB_zero_le_zero (μ σ τ mStar ω : ℝ) :
    chaosResponseB μ σ 0 τ mStar ω ≤ chaosResponseB μ σ 0 τ mStar 0 := by
  rw [chaosResponseB_apply, chaosResponseB_apply]
  refine integral_mono (integrable_chaosIntegrand_of_abs_lt_one (by norm_num))
    (integrable_chaosIntegrand_of_abs_lt_one (by norm_num)) fun z ↦ ?_
  split_ifs with hx
  · set x := quenchedEquilibriumWithIntra μ σ 0 mStar z
    have h1 : x ^ 2 ≤ chaosResponseDenom 0 τ ω x := by
      simp only [chaosResponseDenom_apply]; nlinarith [sq_nonneg ω]
    have h2 : chaosResponseDenom 0 τ 0 x = x ^ 2 := by simp [chaosResponseDenom_apply]
    rw [h2]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos hx) h1
  · exact le_rfl

/-- Strict zero-frequency peak for `u = 0`: whenever `ω ≠ 0` and the surviving locus has positive
Gaussian measure, `chaosResponseB μ σ 0 τ mStar ω < chaosResponseB μ σ 0 τ mStar 0`. -/
theorem chaosResponseB_zero_lt_zero {μ σ τ mStar ω : ℝ} (hω : ω ≠ 0)
    (hsurv : 0 < (gaussianReal 0 1) {z : ℝ | 0 < quenchedEquilibrium μ σ mStar z}) :
    chaosResponseB μ σ 0 τ mStar ω < chaosResponseB μ σ 0 τ mStar 0 := by
  rw [← sub_pos, chaosResponseB_apply, chaosResponseB_apply,
    ← integral_sub (integrable_chaosIntegrand_of_abs_lt_one (by norm_num))
      (integrable_chaosIntegrand_of_abs_lt_one (by norm_num))]
  refine (integral_pos_iff_support_of_nonneg (fun z ↦ ?_)
    ((integrable_chaosIntegrand_of_abs_lt_one (by norm_num)).sub
      (integrable_chaosIntegrand_of_abs_lt_one (by norm_num)))).mpr ?_
  · simp only [Pi.zero_apply, Pi.sub_apply]
    split_ifs with hx
    · set x := quenchedEquilibriumWithIntra μ σ 0 mStar z
      have h1 : x ^ 2 ≤ chaosResponseDenom 0 τ ω x := by
        simp only [chaosResponseDenom_apply]; nlinarith [sq_nonneg ω]
      have h2 : chaosResponseDenom 0 τ 0 x = x ^ 2 := by simp [chaosResponseDenom_apply]
      rw [h2]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos hx) h1)
    · simp
  · refine lt_of_lt_of_le hsurv (measure_mono fun z (hz : 0 < quenchedEquilibrium μ σ mStar z) ↦ ?_)
    rw [Function.mem_support, Pi.sub_apply]
    have hq : quenchedEquilibriumWithIntra μ σ 0 mStar z = quenchedEquilibrium μ σ mStar z := by
      simp [quenchedEquilibriumWithIntra_apply, quenchedEquilibrium_apply]
    simp only [hq, hz, ↓reduceIte]
    set x := quenchedEquilibrium μ σ mStar z
    have h1 : x ^ 2 < chaosResponseDenom 0 τ ω x := by
      simp only [chaosResponseDenom_apply]; nlinarith [sq_pos_of_ne_zero hω]
    have h2 : chaosResponseDenom 0 τ 0 x = x ^ 2 := by simp [chaosResponseDenom_apply]
    rw [h2]
    exact (sub_pos.mpr (div_lt_div_of_pos_left (sq_pos_of_pos hz) (sq_pos_of_pos hz) h1)).ne'

/-- Delay-independent UFP–MA transition threshold `σ = √2` (`u = 0`, `ω = 0`): when the
surviving-species fraction equals `1 / 2`, `σ² B(0) = 1` yields `σ = √2` for `σ > 0`. -/
theorem ufp_ma_transition_sigma_sqrt_two {μ σ τ mStar : ℝ} (hσ : 0 < σ)
    (hfrac : (gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibrium μ σ mStar z} = 1 / 2)
    (hinstab : σ ^ 2 * chaosResponseB μ σ 0 τ mStar 0 = 1) : σ = Real.sqrt 2 := by
  rw [chaosResponseB_zero_zero, hfrac] at hinstab
  have hsq : σ ^ 2 = 2 := by linarith
  rw [← hsq, Real.sqrt_sq hσ.le]

/-! ### Negative Intraspecific Delay (`-1 < u < 0`) and Delay-Induced Chaos (`4_MM.tex:142`) -/

/-- Continuity of `ω ↦ chaosResponseB μ σ u τ mStar ω` for `|u| < 1`. -/
theorem continuous_chaosResponseB {μ σ u τ mStar : ℝ} (hu : |u| < 1) :
    Continuous (chaosResponseB μ σ u τ mStar) := by
  rw [chaosResponseB_def]
  refine continuous_of_dominated (bound := fun _ : ℝ ↦ ((1 - |u|) ^ 2)⁻¹)
    (fun ω ↦ aemeasurable_chaosIntegrand μ σ u τ mStar ω)
    (fun ω ↦ Filter.Eventually.of_forall (norm_chaosIntegrand_le hu ω))
    (integrable_const ((1 - |u|) ^ 2)⁻¹)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hx : 0 < quenchedEquilibriumWithIntra μ σ u mStar z
  · simp only [hx, ↓reduceIte]
    refine Continuous.div continuous_const ?_ fun ω ↦ ?_
    · simp only [chaosResponseDenom_apply]; fun_prop
    · exact (chaosResponseDenom_pos hu.le (Or.inr ⟨hx.ne', fun hu1 ↦ by
        rw [hu1, abs_one] at hu; exact lt_irrefl 1 hu⟩)).ne'
  · simp only [hx, ↓reduceIte]; exact continuous_const

/-- High-frequency decay `chaosResponseB μ σ u τ mStar ω → 0` as `|ω| → ∞` (`cocompact ℝ`) for
`|u| < 1`. -/
theorem tendsto_chaosResponseB_cocompact {μ σ u τ mStar : ℝ} (hu : |u| < 1) :
    Tendsto (chaosResponseB μ σ u τ mStar) (cocompact ℝ) (nhds 0) := by
  have hlim_top : Tendsto (chaosResponseB μ σ u τ mStar) atTop (nhds 0) := by
    have h_tend :
        Tendsto (chaosResponseB μ σ u τ mStar) atTop
          (nhds (∫ _ : ℝ, (0 : ℝ) ∂(gaussianReal 0 1))) := by
      rw [chaosResponseB_def]
      refine tendsto_integral_filter_of_norm_le_const (l := (atTop : Filter ℝ))
        (Filter.Eventually.of_forall fun ω ↦ aemeasurable_chaosIntegrand μ σ u τ mStar ω)
        ⟨((1 - |u|) ^ 2)⁻¹, Filter.Eventually.of_forall fun ω ↦
          Filter.Eventually.of_forall (norm_chaosIntegrand_le hu ω)⟩
        (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hx : 0 < quenchedEquilibriumWithIntra μ σ u mStar z
      · simp only [hx, ↓reduceIte]
        set x := quenchedEquilibriumWithIntra μ σ u mStar z
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := x ^ 2)).div_atTop
            ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
              (tendsto_id.atTop_add (tendsto_const_nhds (x := -(x * |u|))))))
        filter_upwards [eventually_gt_atTop (x * |u|)] with ω hω
        have hsin_ge : -(x * |u|) ≤ x * u * Real.sin (ω * τ) := by
          have habs : |x * u * Real.sin (ω * τ)| ≤ x * |u| := by
            rw [abs_mul, abs_mul, abs_of_pos hx]
            calc x * |u| * |Real.sin (ω * τ)| ≤ x * |u| * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
              _ = x * |u| := mul_one _
          exact neg_le_of_abs_le habs
        have hden_ge : (ω + -(x * |u|)) ^ 2 ≤ chaosResponseDenom u τ ω x := by
          rw [chaosResponseDenom_eq_add_sq]
          have hsq : (ω + -(x * |u|)) ^ 2 ≤ (ω + x * u * Real.sin (ω * τ)) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg (x * (1 - u * Real.cos (ω * τ)))]
        have hpos_sub : 0 < ω + -(x * |u|) := by linarith
        have hden_pos : 0 < chaosResponseDenom u τ ω x := lt_of_lt_of_le (by positivity) hden_ge
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg x) hden_pos.le)]
        exact div_le_div_of_nonneg_left (sq_nonneg x) (sq_pos_of_pos hpos_sub) hden_ge
      · simp only [hx, ↓reduceIte]; exact tendsto_const_nhds
    simpa using h_tend
  have hlim_bot : Tendsto (chaosResponseB μ σ u τ mStar) atBot (nhds 0) := by
    have hcomp := hlim_top.comp tendsto_neg_atBot_atTop
    refine hcomp.congr fun ω ↦ ?_
    exact chaosResponseB_even μ σ u τ mStar ω
  rw [cocompact_eq_atBot_atTop]
  exact hlim_bot.sup hlim_top

/-- Zero-frequency evaluation of `chaosResponseB`: for `u ≠ 1`,
`B(0) = P(x^*_u(z) > 0) / (1 - u)²`. -/
theorem chaosResponseB_at_zero {μ σ u τ mStar : ℝ} (hu : u ≠ 1) :
    chaosResponseB μ σ u τ mStar 0 =
      (gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z} /
        (1 - u) ^ 2 := by
  rw [chaosResponseB_apply]
  set s : Set ℝ := {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z}
  have hs_meas : MeasurableSet s := measurableSet_survivingWithIntra μ σ u mStar
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h_eq :
      (fun z : ℝ ↦ if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
        (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ 0
          (quenchedEquilibriumWithIntra μ σ u mStar z) else 0) =
        fun z : ℝ ↦ ((1 - u) ^ 2)⁻¹ * s.indicator (1 : ℝ → ℝ) z := by
    funext z
    set x := quenchedEquilibriumWithIntra μ σ u mStar z
    have hd : chaosResponseDenom u τ 0 x = x ^ 2 * (1 - u) ^ 2 := by
      simp only [chaosResponseDenom_apply, zero_mul, Real.sin_zero, Real.cos_zero]; ring
    by_cases hz : z ∈ s
    · have hx : 0 < x := hz
      simp only [hx, ↓reduceIte, Set.indicator_of_mem hz, Pi.one_apply, mul_one, hd]
      field_simp [hx.ne', h1u]
    · have hx : ¬ 0 < x := hz
      simp [hx, Set.indicator_of_notMem hz]
  rw [h_eq, integral_const_mul, integral_indicator_one hs_meas, div_eq_inv_mul]

/-- Large-delay limit of `chaosResponseB` at the half-period frequency `ω = π / τ`: as `τ → ∞`,
`B(π / τ) → P(x^*_u(z) > 0) / (1 + u)²`. -/
theorem tendsto_chaosResponseB_pi_div_tau_atTop {μ σ u mStar : ℝ} (hu : -1 < u) :
    Tendsto (fun τ : ℝ ↦ chaosResponseB μ σ u τ mStar (Real.pi / τ)) atTop
      (nhds ((gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z} /
        (1 + u) ^ 2)) := by
  have h1u : 0 < 1 + u := by linarith
  set s : Set ℝ := {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z}
  have hs_meas : MeasurableSet s := measurableSet_survivingWithIntra μ σ u mStar
  have htarget :
      (gaussianReal 0 1).real s / (1 + u) ^ 2 =
        ∫ z : ℝ, ((1 + u) ^ 2)⁻¹ * s.indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    rw [integral_const_mul, integral_indicator_one hs_meas, div_eq_inv_mul]
  rw [htarget]
  simp only [chaosResponseB_apply]
  refine tendsto_integral_filter_of_norm_le_const (l := (atTop : Filter ℝ))
    ?_ ⟨((1 + u) ^ 2)⁻¹, ?_⟩ ?_
  · exact eventually_gt_atTop (0 : ℝ) |>.mono fun τ _ ↦
      aemeasurable_chaosIntegrand μ σ u τ mStar (Real.pi / τ)
  · refine eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ Filter.Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs]
    split_ifs with hx
    · set x := quenchedEquilibriumWithIntra μ σ u mStar z
      have hprod : Real.pi / τ * τ = Real.pi := div_mul_cancel₀ Real.pi hτ.ne'
      have hd : chaosResponseDenom u τ (Real.pi / τ) x =
          (Real.pi / τ) ^ 2 + x ^ 2 * (1 + u) ^ 2 := by
        simp only [chaosResponseDenom_apply, hprod, Real.sin_pi, Real.cos_pi]; ring
      have hden_ge : x ^ 2 * (1 + u) ^ 2 ≤ chaosResponseDenom u τ (Real.pi / τ) x := by
        rw [hd]; linarith [sq_nonneg (Real.pi / τ)]
      have hden_pos : 0 < chaosResponseDenom u τ (Real.pi / τ) x :=
        lt_of_lt_of_le (by positivity) hden_ge
      rw [abs_of_nonneg (div_nonneg (sq_nonneg x) hden_pos.le)]
      calc x ^ 2 / chaosResponseDenom u τ (Real.pi / τ) x
          ≤ x ^ 2 / (x ^ 2 * (1 + u) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) hden_ge
        _ = ((1 + u) ^ 2)⁻¹ := by field_simp [hx.ne', h1u.ne']
    · rw [abs_zero]; positivity
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ s
    · have hx : 0 < quenchedEquilibriumWithIntra μ σ u mStar z := hz
      rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      set x := quenchedEquilibriumWithIntra μ σ u mStar z
      have hlim_den :
          Tendsto (fun τ : ℝ ↦ (Real.pi / τ) ^ 2 + x ^ 2 * (1 + u) ^ 2) atTop
            (nhds (0 ^ 2 + x ^ 2 * (1 + u) ^ 2)) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add tendsto_const_nhds
      have hlim_div :
          Tendsto (fun τ : ℝ ↦ x ^ 2 / ((Real.pi / τ) ^ 2 + x ^ 2 * (1 + u) ^ 2)) atTop
            (nhds (((1 + u) ^ 2)⁻¹)) := by
        have hEq : x ^ 2 / (0 ^ 2 + x ^ 2 * (1 + u) ^ 2) = ((1 + u) ^ 2)⁻¹ := by
          field_simp [hx.ne', h1u.ne']; ring
        exact hEq ▸ tendsto_const_nhds.div hlim_den (by positivity)
      refine hlim_div.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_)
      have hprod : Real.pi / τ * τ = Real.pi := div_mul_cancel₀ Real.pi hτ.ne'
      simp only [hx, ↓reduceIte, chaosResponseDenom_apply, hprod, Real.sin_pi, Real.cos_pi]
      congr 1; ring
    · simp only [Set.indicator_of_notMem hz, mul_zero]
      have hx_not : ¬ 0 < quenchedEquilibriumWithIntra μ σ u mStar z := hz
      have hfn : (fun τ : ℝ ↦ if 0 < quenchedEquilibriumWithIntra μ σ u mStar z then
          (quenchedEquilibriumWithIntra μ σ u mStar z) ^ 2 / chaosResponseDenom u τ (Real.pi / τ)
            (quenchedEquilibriumWithIntra μ σ u mStar z) else 0) = fun _ ↦ 0 := by
        funext τ; simp only [hx_not, ↓reduceIte]
      rw [hfn]; exact tendsto_const_nhds

/-- Delay-induced chaos instability theorem (`4_MM.tex` line 142, `2_results.tex` lines 235–236):
for negative delayed intraspecific interactions `-1 < u < 0` and positive surviving measure, there
exists a threshold delay `τ₀ > 0` such that for every `τ ≥ τ₀`, `chaosResponseB` attains its
strictly positive global maximum at a nonzero frequency `ω_max > 0` with `B(ω_max) > B(0)` and
defines a unique critical heterogeneity `σ_c = 1 / √(B(ω_max)) < 1 / √(B(0))` solving the spectral
instability equation `σ_c² B(ω_max) = 1`. -/
theorem delay_induced_chaos_critical_point {μ σ u mStar : ℝ}
    (hu_gt : -1 < u) (hu_lt : u < 0)
    (hsurv : 0 < (gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z}) :
    ∃ τ₀ > 0, ∀ τ ≥ τ₀,
      ∃ ωMax > 0, ∃ σCrit > 0,
        (∀ ω : ℝ, chaosResponseB μ σ u τ mStar ω ≤ chaosResponseB μ σ u τ mStar ωMax) ∧
        chaosResponseB μ σ u τ mStar 0 < chaosResponseB μ σ u τ mStar ωMax ∧
        σCrit ^ 2 * chaosResponseB μ σ u τ mStar ωMax = 1 ∧
        σCrit < 1 / Real.sqrt (chaosResponseB μ σ u τ mStar 0) := by
  have habs_u : |u| < 1 := abs_lt.mpr ⟨hu_gt, by linarith⟩
  have hu_ne_one : u ≠ 1 := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  set Psurv := (gaussianReal 0 1).real {z : ℝ | 0 < quenchedEquilibriumWithIntra μ σ u mStar z}
  have hsq_lt : (1 + u) ^ 2 < (1 - u) ^ 2 := by nlinarith
  have hlim_gt : Psurv / (1 - u) ^ 2 < Psurv / (1 + u) ^ 2 :=
    div_lt_div_of_pos_left hsurv (sq_pos_of_pos h1u_pos) hsq_lt
  have htend := tendsto_chaosResponseB_pi_div_tau_atTop (μ := μ) (σ := σ) (mStar := mStar) hu_gt
  have hev : ∀ᶠ τ in atTop, Psurv / (1 - u) ^ 2 < chaosResponseB μ σ u τ mStar (Real.pi / τ) :=
    (tendsto_order.mp htend).1 _ hlim_gt
  obtain ⟨τ₁, hτ₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max τ₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun τ hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hτ
  have hB0_eq : chaosResponseB μ σ u τ mStar 0 = Psurv / (1 - u) ^ 2 :=
    chaosResponseB_at_zero hu_ne_one
  have hB0_pos : 0 < chaosResponseB μ σ u τ mStar 0 := by
    rw [hB0_eq]; exact div_pos hsurv (sq_pos_of_pos h1mu_pos)
  have hB_pi_gt : chaosResponseB μ σ u τ mStar 0 < chaosResponseB μ σ u τ mStar (Real.pi / τ) := by
    rw [hB0_eq]; exact hτ₁ τ (le_trans (le_max_left _ _) hτ)
  have hcont : Continuous (chaosResponseB μ σ u τ mStar) := continuous_chaosResponseB habs_u
  have hcocomp : ∀ᶠ ω in cocompact ℝ,
      chaosResponseB μ σ u τ mStar ω ≤ chaosResponseB μ σ u τ mStar (Real.pi / τ) := by
    have hlt_pi : 0 < chaosResponseB μ σ u τ mStar (Real.pi / τ) := lt_trans hB0_pos hB_pi_gt
    exact ((tendsto_order.mp (tendsto_chaosResponseB_cocompact habs_u)).2 _ hlt_pi).mono
      fun _ h ↦ h.le
  obtain ⟨ω₀, hω₀_max⟩ := hcont.exists_forall_ge' (Real.pi / τ) hcocomp
  have hB_max_gt_zero : chaosResponseB μ σ u τ mStar 0 < chaosResponseB μ σ u τ mStar ω₀ :=
    lt_of_lt_of_le hB_pi_gt (hω₀_max (Real.pi / τ))
  have hω₀_ne : ω₀ ≠ 0 := fun h0 ↦ by rw [h0] at hB_max_gt_zero; exact lt_irrefl _ hB_max_gt_zero
  set ωMax : ℝ := |ω₀|
  have hωMax_pos : 0 < ωMax := abs_pos.mpr hω₀_ne
  have hB_ωMax : chaosResponseB μ σ u τ mStar ωMax = chaosResponseB μ σ u τ mStar ω₀ := by
    dsimp only [ωMax]
    rcases le_or_gt 0 ω₀ with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt, chaosResponseB_even]
  have hBMax_pos : 0 < chaosResponseB μ σ u τ mStar ωMax :=
    lt_trans hB0_pos (hB_ωMax ▸ hB_max_gt_zero)
  set σCrit : ℝ := 1 / Real.sqrt (chaosResponseB μ σ u τ mStar ωMax)
  have hσCrit_pos : 0 < σCrit := one_div_pos.mpr (Real.sqrt_pos.mpr hBMax_pos)
  refine ⟨ωMax, hωMax_pos, σCrit, hσCrit_pos, fun ω ↦ hB_ωMax ▸ hω₀_max ω,
    hB_ωMax ▸ hB_max_gt_zero, ?_, ?_⟩
  · dsimp only [σCrit]
    rw [div_pow, one_pow, Real.sq_sqrt hBMax_pos.le, one_div_mul_cancel hBMax_pos.ne']
  · dsimp only [σCrit]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hB0_pos)
      (Real.sqrt_lt_sqrt hB0_pos.le (hB_ωMax ▸ hB_max_gt_zero))

end Papers.arxiv_2503_21551
