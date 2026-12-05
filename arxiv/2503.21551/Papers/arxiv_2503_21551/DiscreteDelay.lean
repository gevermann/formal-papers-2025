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

public import Papers.arxiv_2503_21551.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Discrete-Delay Hopf Bifurcation and Neutral Critical Curve

Formalization of the linear stability analysis, Hopf bifurcation condition, species-resolved
oscillation phase shifts and amplitudes, Gaussian self-consistency equations, and neutral
critical delay curve for low-heterogeneity generalized Lotka–Volterra dynamics with discrete
interaction delay `τ`, proved under standard Lean axioms.

## Main declarations

- `zero_equilibrium_delay_independent_stability`: delay-independent linear stability of an
  extinct equilibrium `x^*(z) = 0` (`1 + (μ + σ z) m^* < 0`), whose linearized eigenvalue
  `λ = 1 + (μ + σ z) m^* < 0` is independent of `τ > 0`.
- `discreteHopfEigenvalueEq`: characteristic eigenvalue equation around a positive quenched
  equilibrium `x^*(z)` with species-dependent relative amplitude `A(z)` and phase shift `φ(z)`.
- `discrete_hopf_real_imag_iff`: equivalence between purely imaginary eigenvalues `λ = i ω` and
  the separated real and imaginary Hopf conditions.
- `discrete_hopf_phase_amplitude_unique`: unique determination of the phase shift `φ(z)` and
  amplitude `A(z)` on `-π / 2 < φ + ω τ < π / 2`.
- `phaseShiftOfAbundance`, `strictMonoOn_phaseShiftOfAbundance`: strict monotonicity of the
  oscillation phase shift with respect to positive equilibrium abundance `x^*` for `ω > 0`.
- `amplitudeOfAbundance`, `amplitude_eq_amplitudeOfAbundance`,
  `amplitudeOfAbundance_intermediate_peak`: abundance parameterization of oscillation amplitude
  and vanishing at both rare (`x^* → 0^+`) and dominant (`x^* = 1`) limits with positive
  intermediate-abundance response.
- `discreteCriticalAmplitude`, `discreteCriticalPhase`, `discrete_critical_integral_equations`:
  Gaussian self-consistency integral equations determining the critical delay `τ` and frequency
  `ω`.
- `discreteNeutralCriticalFreq`, `discreteNeutralCriticalDelay`, `discrete_neutral_critical_iff`,
  `discrete_neutral_critical_delay_gt_pi_div_two`, `tendsto_discreteNeutralCriticalDelay_atBot`:
  exact neutral (`σ = 0`) critical curve `ω = √((μ + 1) / (μ - 1))`,
  `τ = ω⁻¹ arccos(1 / μ)`, lower bound `τ > π / 2`, and asymptotic limit `τ → π / 2` as
  `μ → -∞`.

## Source correspondence

- `2_results.tex`: line 99 (zero-equilibrium stability retention), and qualitative abundance
  scaling of phase shifts and
  amplitudes.
- `4_MM.tex`: `\label{eq:MM-discrete-eigenvalue}` and critical
  equations for discrete delay and its neutral limit.
- `arXiv:2503.21551v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter

/-- Stability retention of the zero equilibrium `x^*(z) = 0` across all delays `τ`
(`2_results.tex` line 99): because the per-capita growth rate `1 - x + (μ + σ z) m_{t - τ}` is
multiplied by `x` in `x (1 - x + (μ + σ z) m_{t - τ})`, the derivative with respect to `(x, m)`
at `x = 0, m = m^*` vanishes in the delayed mean `m` and equals `1 + (μ + σ z) m^*` in `x`,
forcing every root `λ` of its characteristic equation to have `λ.re < 0` whenever
`1 + (μ + σ z) m^* < 0`, independently of `τ`. -/
theorem zero_equilibrium_delay_independent_stability {μ σ z mStar : ℝ}
    (hstab0 : 1 + (μ + σ * z) * mStar < 0) (τ : ℝ) :
    quenchedEquilibrium μ σ mStar z = 0 ∧
      HasDerivAt (fun x : ℝ ↦ x * (1 - x + (μ + σ * z) * mStar))
        (1 + (μ + σ * z) * mStar) 0 ∧
      HasDerivAt (fun m : ℝ ↦ (0 : ℝ) * (1 - (0 : ℝ) + (μ + σ * z) * m)) 0 mStar ∧
      ∀ (cMean : ℂ) (lam : ℂ),
        lam = ((1 + (μ + σ * z) * mStar : ℝ) : ℂ) +
            (0 : ℂ) * cMean * Complex.exp (-lam * τ) →
          lam.re < 0 := by
  refine ⟨by simp [quenchedEquilibrium_apply, max_eq_left hstab0.le], ?_, ?_, ?_⟩
  · have hfac : HasDerivAt (fun x : ℝ ↦ 1 - x + (μ + σ * z) * mStar) (-1) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))).add_const
        ((μ + σ * z) * mStar)
    exact ((hasDerivAt_id' (0 : ℝ)).fun_mul hfac).congr_deriv (by ring)
  · simpa using hasDerivAt_const mStar (0 : ℝ)
  · intro cMean lam hlam
    simp only [zero_mul, add_zero] at hlam
    rw [hlam, Complex.ofReal_re]
    exact hstab0

/-- Characteristic eigenvalue equation for perturbations `δx(z, t) = c(z) e^{λ t}` around a
positive quenched equilibrium `x^*(z)`, normalized by `A(z) e^{i φ(z)} = c(z) / ⟨c(z)⟩`:
`λ = x^*(z) [-1 + (μ + σ z) A(z)⁻¹ e^{-i φ(z)} e^{-λ τ}]`. -/
def discreteHopfEigenvalueEq (μ σ z τ xStar A φ : ℝ) (lam : ℂ) : Prop :=
  lam = (xStar : ℂ) * (-1 + ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ *
    Complex.exp (-Complex.I * φ) * Complex.exp (-lam * τ))

lemma discreteHopfEigenvalueEq_iff (μ σ z τ xStar A φ : ℝ) (lam : ℂ) :
    discreteHopfEigenvalueEq μ σ z τ xStar A φ lam ↔
      lam = (xStar : ℂ) * (-1 + ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ *
        Complex.exp (-Complex.I * φ) * Complex.exp (-lam * τ)) :=
  Iff.rfl

private lemma exp_neg_I_mul_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I]
  simp [sub_eq_add_neg]

private lemma discrete_hopf_rhs_re_im (μ σ z τ xStar A φ ω : ℝ) :
    let rhs : ℂ := (xStar : ℂ) * (-1 + ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ *
      Complex.exp (-Complex.I * φ) * Complex.exp (-(Complex.I * ω) * τ))
    rhs.re = xStar * (-1 + (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ)) ∧
      rhs.im = -xStar * ((μ + σ * z) * A⁻¹ * Real.sin (φ + ω * τ)) := by
  dsimp only
  have hexp :
      Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (Real.cos (φ + ω * τ) : ℂ) - (Real.sin (φ + ω * τ) : ℂ) * Complex.I := by
    rw [← Complex.exp_add]
    have hsum :
        -Complex.I * (φ : ℂ) + -(Complex.I * (ω : ℂ)) * (τ : ℂ) =
          -Complex.I * ((φ + ω * τ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsum, exp_neg_I_mul_real]
  have hassoc :
      ((μ + σ * z : ℝ) : ℂ) * (A : ℂ)⁻¹ *
          Complex.exp (-Complex.I * (φ : ℂ)) *
          Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
        (((μ + σ * z) * A⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (φ : ℂ)) *
            Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_assoc]
  rw [hassoc, hexp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

/-- Separating real and imaginary parts of the discrete-delay eigenvalue equation at a purely
imaginary Hopf mode `λ = i ω` (`x^* > 0`) yields
`(μ + σ z) A⁻¹ cos(φ + ω τ) = 1` and `(μ + σ z) A⁻¹ sin(φ + ω τ) = -ω / x^*`. -/
theorem discrete_hopf_real_imag_iff {μ σ z τ xStar A φ ω : ℝ}
    (hxStar : 0 < xStar) :
    discreteHopfEigenvalueEq μ σ z τ xStar A φ (Complex.I * ω) ↔
      (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ) = 1 ∧
        (μ + σ * z) * A⁻¹ * Real.sin (φ + ω * τ) = -ω / xStar := by
  rw [discreteHopfEigenvalueEq_iff, Complex.ext_iff]
  obtain ⟨hre, him⟩ := discrete_hopf_rhs_re_im μ σ z τ xStar A φ ω
  have hlhs_re : (Complex.I * (ω : ℂ)).re = 0 := by simp
  have hlhs_im : (Complex.I * (ω : ℂ)).im = ω := by simp
  rw [hlhs_re, hlhs_im, hre, him]
  have hx_ne : xStar ≠ 0 := hxStar.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : -1 + (μ + σ * z) * A⁻¹ * Real.cos (φ + ω * τ) = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h hx_ne
      · exact h
    refine ⟨by linarith, ?_⟩
    rw [eq_div_iff hx_ne]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      ring
    · rw [h2]
      field_simp [hx_ne]

private lemma rpow_neg_half_one_add_sq (y : ℝ) :
    (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + y ^ 2))⁻¹ := by
  have hpos : 0 ≤ 1 + y ^ 2 := by positivity
  rw [Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]

/-- On the principal branch `-π / 2 < φ + ω τ < π / 2` with `x^* > 0`, `A ≠ 0`, and
`μ + σ z ≠ 0`, a purely imaginary eigenvalue `λ = i ω` uniquely determines the phase shift and
relative amplitude:
`φ = -ω τ - arctan(ω / x^*)` and `A = (1 + (ω / x^*)^2)^{-1/2} (μ + σ z)`. -/
theorem discrete_hopf_phase_amplitude_unique {μ σ z τ xStar A φ ω : ℝ}
    (hxStar : 0 < xStar) (hA : A ≠ 0) (hcoupling : μ + σ * z ≠ 0)
    (hbranch : -Real.pi / 2 < φ + ω * τ ∧ φ + ω * τ < Real.pi / 2) :
    discreteHopfEigenvalueEq μ σ z τ xStar A φ (Complex.I * ω) ↔
      φ = -ω * τ - Real.arctan (ω / xStar) ∧
        A = (1 + (ω / xStar) ^ 2) ^ (-(1 / 2 : ℝ)) * (μ + σ * z) := by
  rw [discrete_hopf_real_imag_iff hxStar]
  set θ : ℝ := φ + ω * τ
  set y : ℝ := ω / xStar
  constructor
  · rintro ⟨hcos_eq, hsin_eq⟩
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hbranch.1], hbranch.2⟩
    have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
    have htan : Real.tan θ = -y := by
      rw [Real.tan_eq_sin_div_cos]
      have hmul : ((μ + σ * z) * A⁻¹) * Real.sin θ = ((μ + σ * z) * A⁻¹) * (-y * Real.cos θ) := by
        have hy_eq : -ω / xStar = -y * 1 := by dsimp only [y]; ring
        rw [hsin_eq, hy_eq, ← hcos_eq]
        ring
      have hr_ne : (μ + σ * z) * A⁻¹ ≠ 0 := by
        intro hr0
        rw [hr0, zero_mul] at hcos_eq
        exact zero_ne_one hcos_eq
      have hsin_val : Real.sin θ = -y * Real.cos θ := mul_left_cancel₀ hr_ne hmul
      rw [hsin_val]
      field_simp [hcos_ne]
    have hθ_eq : θ = -Real.arctan y := by
      have harctan := congrArg Real.arctan htan
      rw [Real.arctan_tan (by linarith [hbranch.1]) hbranch.2, Real.arctan_neg] at harctan
      exact harctan
    have hφ_eq : φ = -ω * τ - Real.arctan y := by
      dsimp only [θ] at hθ_eq
      linarith
    have hcos_val : Real.cos θ = (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [hθ_eq, Real.cos_neg, Real.cos_arctan, one_div, rpow_neg_half_one_add_sq]
    have hA_eq : A = (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) * (μ + σ * z) := by
      rw [← hcos_val]
      calc
        A = A * ((μ + σ * z) * A⁻¹ * Real.cos θ) := by rw [hcos_eq, mul_one]
        _ = Real.cos θ * (μ + σ * z) := by field_simp [hA]
    exact ⟨hφ_eq, hA_eq⟩
  · rintro ⟨hφ_eq, hA_eq⟩
    have hθ_eq : θ = -Real.arctan y := by
      dsimp only [θ]
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := hsqrt_pos.ne'
    have hA_val : A = (Real.sqrt (1 + y ^ 2))⁻¹ * (μ + σ * z) := by
      rw [hA_eq, rpow_neg_half_one_add_sq]
    have hcos_val : Real.cos θ = (Real.sqrt (1 + y ^ 2))⁻¹ := by
      rw [hθ_eq, Real.cos_neg, Real.cos_arctan, one_div]
    have hsin_val : Real.sin θ = -y * (Real.sqrt (1 + y ^ 2))⁻¹ := by
      rw [hθ_eq, Real.sin_neg, Real.sin_arctan]
      ring
    constructor
    · rw [hA_val, hcos_val]
      field_simp [hcoupling, hsqrt_ne]
    · rw [hA_val, hsin_val]
      dsimp only [y]
      field_simp [hcoupling, hsqrt_ne, hxStar.ne']

/-- Oscillation phase shift `φ(x^*) = -ω τ - arctan(ω / x^*)` parameterized by positive
equilibrium abundance `x^* > 0`. -/
@[expose] noncomputable def phaseShiftOfAbundance (ω τ xStar : ℝ) : ℝ :=
  -ω * τ - Real.arctan (ω / xStar)

@[simp]
lemma phaseShiftOfAbundance_apply (ω τ xStar : ℝ) :
    phaseShiftOfAbundance ω τ xStar = -ω * τ - Real.arctan (ω / xStar) :=
  rfl

/-- For `ω > 0`, the oscillation phase shift `φ(x^*)` is strictly increasing with respect to
positive equilibrium abundance `x^* > 0`: more abundant species lead in oscillation phase. -/
theorem strictMonoOn_phaseShiftOfAbundance {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    StrictMonoOn (phaseShiftOfAbundance ω τ) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  simp only [phaseShiftOfAbundance_apply, sub_lt_sub_iff_left]
  exact Real.arctan_strictMono (div_lt_div_of_pos_left hω hx₁ hx₁₂)

/-- Relative oscillation amplitude `A(x^*) = ((x^* - 1) / m^*) (x^* / √(x^{*2} + ω^2))`
parameterized by positive equilibrium abundance `x^* > 0` for non-zero mean abundance
`m^* ≠ 0`. -/
@[expose] noncomputable def amplitudeOfAbundance (mStar ω xStar : ℝ) : ℝ :=
  ((xStar - 1) / mStar) * (xStar / Real.sqrt (xStar ^ 2 + ω ^ 2))

@[simp]
lemma amplitudeOfAbundance_apply (mStar ω xStar : ℝ) :
    amplitudeOfAbundance mStar ω xStar =
      ((xStar - 1) / mStar) * (xStar / Real.sqrt (xStar ^ 2 + ω ^ 2)) :=
  rfl

/-- For a non-extinct species `x^*(z) = quenchedEquilibrium μ σ mStar z > 0` with `m^* ≠ 0`,
the critical amplitude `(1 + (ω / x^*(z))^2)^{-1/2} (μ + σ z)` equals
`amplitudeOfAbundance mStar ω (x^*(z))`. -/
theorem amplitude_eq_amplitudeOfAbundance {μ σ mStar ω z : ℝ}
    (hmStar : mStar ≠ 0) (hxPos : 0 < quenchedEquilibrium μ σ mStar z) :
    (1 + (ω / quenchedEquilibrium μ σ mStar z) ^ 2) ^ (-(1 / 2 : ℝ)) * (μ + σ * z) =
      amplitudeOfAbundance mStar ω (quenchedEquilibrium μ σ mStar z) := by
  set xStar : ℝ := quenchedEquilibrium μ σ mStar z
  have hx_eq : xStar = 1 + (μ + σ * z) * mStar := by
    dsimp only [xStar] at hxPos ⊢
    rw [quenchedEquilibrium_apply] at hxPos ⊢
    rcases lt_max_iff.mp hxPos with h0 | h1
    · exact absurd h0 (lt_irrefl 0)
    · exact max_eq_right h1.le
  have hcoupling : μ + σ * z = (xStar - 1) / mStar := by
    rw [eq_div_iff hmStar]
    linarith
  have hx_ne : xStar ≠ 0 := hxPos.ne'
  have h1 : 1 + (ω / xStar) ^ 2 = (xStar ^ 2 + ω ^ 2) / xStar ^ 2 := by
    field_simp [hx_ne]
  have hsqrt_div :
      Real.sqrt ((xStar ^ 2 + ω ^ 2) / xStar ^ 2) =
        Real.sqrt (xStar ^ 2 + ω ^ 2) / xStar := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hxPos.le]
  rw [rpow_neg_half_one_add_sq, h1, hsqrt_div, hcoupling, amplitudeOfAbundance_apply]
  field_simp [hx_ne]

/-- Intermediate-abundance non-monotonicity of the oscillation amplitude: for `m^* > 0` and
`ω > 0`, `|amplitudeOfAbundance mStar ω x^*| > 0` for all intermediate abundances `0 < x^* < 1`,
while `|amplitudeOfAbundance mStar ω x^*| → 0` as `x^* → 0^+` and vanishes at `x^* = 1`. -/
theorem amplitudeOfAbundance_intermediate_peak {mStar ω : ℝ}
    (hmStar : 0 < mStar) (hω : 0 < ω) :
    (∀ xStar ∈ Set.Ioo (0 : ℝ) 1, 0 < |amplitudeOfAbundance mStar ω xStar|) ∧
      Tendsto (fun xStar : ℝ ↦ |amplitudeOfAbundance mStar ω xStar|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      amplitudeOfAbundance mStar ω 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro xStar ⟨hx0, hx1⟩
    rw [abs_pos, amplitudeOfAbundance_apply]
    have h1 : (xStar - 1) / mStar ≠ 0 := div_ne_zero (by linarith) hmStar.ne'
    have h2 : xStar / Real.sqrt (xStar ^ 2 + ω ^ 2) ≠ 0 :=
      div_ne_zero hx0.ne' (Real.sqrt_pos.mpr (by positivity)).ne'
    exact mul_ne_zero h1 h2
  · have hcont : ContinuousAt (fun xStar : ℝ ↦ |amplitudeOfAbundance mStar ω xStar|) 0 := by
      refine ContinuousAt.abs ?_
      refine ContinuousAt.mul ?_ ?_
      · exact ((continuous_id.sub continuous_const).div_const mStar).continuousAt
      · refine ContinuousAt.div continuousAt_id ?_ ?_
        · exact (Real.continuous_sqrt.comp
            ((continuous_pow 2).add continuous_const)).continuousAt
        · exact (Real.sqrt_pos.mpr (by positivity)).ne'
    have hval : |amplitudeOfAbundance mStar ω 0| = 0 := by
      simp [amplitudeOfAbundance_apply]
    have htend : Tendsto (fun xStar : ℝ ↦ |amplitudeOfAbundance mStar ω xStar|)
        (nhds 0) (nhds 0) := by
      simpa [hval] using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  · simp [amplitudeOfAbundance_apply]

/-- Species-dependent critical amplitude `A(z)`, vanishing on extinct species `x^*(z) = 0` and
equal to `(1 + (ω / x^*(z))^2)^{-1/2} (μ + σ z)` when `x^*(z) > 0`. -/
@[expose] noncomputable def discreteCriticalAmplitude (μ σ mStar ω z : ℝ) : ℝ :=
  let xStar := quenchedEquilibrium μ σ mStar z
  if xStar = 0 then 0 else (1 + (ω / xStar) ^ 2) ^ (-(1 / 2 : ℝ)) * (μ + σ * z)

@[simp]
lemma discreteCriticalAmplitude_apply (μ σ mStar ω z : ℝ) :
    discreteCriticalAmplitude μ σ mStar ω z =
      let xStar := quenchedEquilibrium μ σ mStar z
      if xStar = 0 then 0 else (1 + (ω / xStar) ^ 2) ^ (-(1 / 2 : ℝ)) * (μ + σ * z) :=
  rfl

/-- Species-dependent critical phase shift `φ(z)`, vanishing on extinct species `x^*(z) = 0`
and equal to `-ω τ - arctan(ω / x^*(z))` when `x^*(z) > 0`. -/
@[expose] noncomputable def discreteCriticalPhase (μ σ mStar τ ω z : ℝ) : ℝ :=
  let xStar := quenchedEquilibrium μ σ mStar z
  if xStar = 0 then 0 else -ω * τ - Real.arctan (ω / xStar)

@[simp]
lemma discreteCriticalPhase_apply (μ σ mStar τ ω z : ℝ) :
    discreteCriticalPhase μ σ mStar τ ω z =
      let xStar := quenchedEquilibrium μ σ mStar z
      if xStar = 0 then 0 else -ω * τ - Real.arctan (ω / xStar) :=
  rfl

private lemma discrete_critical_integrand_re_im (μ σ mStar τ ω z : ℝ) :
    let term : ℂ := (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
      Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) *
      Complex.exp (Complex.I * (ω * τ))
    term.re = (μ + σ * z) * (quenchedEquilibrium μ σ mStar z) ^ 2 /
        (ω ^ 2 + (quenchedEquilibrium μ σ mStar z) ^ 2) ∧
      term.im = -((μ + σ * z) * ω * quenchedEquilibrium μ σ mStar z /
        (ω ^ 2 + (quenchedEquilibrium μ σ mStar z) ^ 2)) := by
  dsimp only
  set xStar : ℝ := quenchedEquilibrium μ σ mStar z
  by_cases hx0 : xStar = 0
  · have hx0' : quenchedEquilibrium μ σ mStar z = 0 := hx0
    have hA0 : discreteCriticalAmplitude μ σ mStar ω z = 0 := by
      dsimp only [discreteCriticalAmplitude]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx0' h)]
    rw [hA0]
    simp [hx0]
  · have hx_nonneg : 0 ≤ xStar := by
      dsimp only [xStar]
      rw [quenchedEquilibrium_apply]
      exact le_max_left 0 _
    have hx_pos : 0 < xStar := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
    have hA :
        discreteCriticalAmplitude μ σ mStar ω z =
          (Real.sqrt (1 + (ω / xStar) ^ 2))⁻¹ * (μ + σ * z) := by
      dsimp only [discreteCriticalAmplitude]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
      exact (rpow_neg_half_one_add_sq (ω / xStar)).symm ▸ rfl
    have hφ :
        discreteCriticalPhase μ σ mStar τ ω z + ω * τ = -Real.arctan (ω / xStar) := by
      dsimp only [discreteCriticalPhase]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx0)]
      ring
    have hexp :
        Complex.exp (Complex.I * (discreteCriticalPhase μ σ mStar τ ω z : ℂ)) *
            Complex.exp (Complex.I * ((ω : ℂ) * (τ : ℂ))) =
          (Real.cos (Real.arctan (ω / xStar)) : ℂ) -
            (Real.sin (Real.arctan (ω / xStar)) : ℂ) * Complex.I := by
      rw [← Complex.exp_add]
      have harg :
          Complex.I * (discreteCriticalPhase μ σ mStar τ ω z : ℂ) +
              Complex.I * ((ω : ℂ) * (τ : ℂ)) =
            -Complex.I * ((Real.arctan (ω / xStar) : ℝ) : ℂ) := by
        calc
          Complex.I * (discreteCriticalPhase μ σ mStar τ ω z : ℂ) +
              Complex.I * ((ω : ℂ) * (τ : ℂ))
            = Complex.I * ((discreteCriticalPhase μ σ mStar τ ω z + ω * τ : ℝ) : ℂ) := by
                push_cast
                ring
          _ = Complex.I * ((-Real.arctan (ω / xStar) : ℝ) : ℂ) := by rw [hφ]
          _ = -Complex.I * ((Real.arctan (ω / xStar) : ℝ) : ℂ) := by
                push_cast
                ring
      rw [harg, exp_neg_I_mul_real]
    rw [mul_assoc, hexp, hA]
    set s : ℝ := Real.sqrt (1 + (ω / xStar) ^ 2)
    have hs_sq : s * s = 1 + (ω / xStar) ^ 2 := Real.mul_self_sqrt (by positivity)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hdenom_ne : ω ^ 2 + xStar ^ 2 ≠ 0 := by positivity
    have h1_ne : 1 + (ω / xStar) ^ 2 ≠ 0 := by positivity
    have hcos : Real.cos (Real.arctan (ω / xStar)) = s⁻¹ := by
      rw [Real.cos_arctan, one_div]
    have hsin : Real.sin (Real.arctan (ω / xStar)) = (ω / xStar) * s⁻¹ := by
      rw [Real.sin_arctan, div_eq_mul_inv]
    rw [hcos, hsin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have hsinv_sq : s⁻¹ * s⁻¹ = (1 + (ω / xStar) ^ 2)⁻¹ := by
      rw [← mul_inv, hs_sq]
    constructor
    · have hre_s :
          s⁻¹ * (μ + σ * z) * (s⁻¹ - (ω / xStar * s⁻¹ * 0 - 0 * 1)) -
            0 * (0 - (ω / xStar * s⁻¹ * 1 + 0 * 0)) =
          (μ + σ * z) * (1 + (ω / xStar) ^ 2)⁻¹ := by
        rw [← hsinv_sq]
        ring
      rw [hre_s]
      field_simp [hx0, hdenom_ne, h1_ne]
      ring
    · have him_s :
          s⁻¹ * (μ + σ * z) * (0 - (ω / xStar * s⁻¹ * 1 + 0 * 0)) +
            0 * (s⁻¹ - (ω / xStar * s⁻¹ * 0 - 0 * 1)) =
          -((μ + σ * z) * (ω / xStar) * (1 + (ω / xStar) ^ 2)⁻¹) := by
        rw [← hsinv_sq]
        ring
      rw [him_s]
      field_simp [hx0, hdenom_ne, h1_ne]
      ring

/-- Gaussian self-consistency equations at the discrete-delay Hopf bifurcation: if
`∫ z, A(z) e^{i φ(z)} Dz = 1`, then multiplying by `e^{i ω τ}` and separating real and
imaginary parts yields
`cos(ω τ) = ∫ z, (μ + σ z) x^*(z)^2 / (ω^2 + x^*(z)^2) Dz` and
`sin(ω τ) = -∫ z, (μ + σ z) ω x^*(z) / (ω^2 + x^*(z)^2) Dz`. -/
theorem discrete_critical_integral_equations {μ σ mStar τ ω : ℝ}
    (hint : Integrable (fun z : ℝ ↦
      (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
        Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z)) (gaussianReal 0 1))
    (havg : ∫ z : ℝ,
      (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
        Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) ∂(gaussianReal 0 1) = 1) :
    Real.cos (ω * τ) =
        ∫ z : ℝ, (μ + σ * z) * (quenchedEquilibrium μ σ mStar z) ^ 2 /
          (ω ^ 2 + (quenchedEquilibrium μ σ mStar z) ^ 2) ∂(gaussianReal 0 1) ∧
      Real.sin (ω * τ) =
        -∫ z : ℝ, (μ + σ * z) * ω * quenchedEquilibrium μ σ mStar z /
          (ω ^ 2 + (quenchedEquilibrium μ σ mStar z) ^ 2) ∂(gaussianReal 0 1) := by
  set c : ℂ := Complex.exp (Complex.I * ((ω * τ : ℝ) : ℂ))
  have hint_mul : Integrable (fun z : ℝ ↦
      (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
        Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c)
      (gaussianReal 0 1) :=
    hint.mul_const c
  have hmul_eq :
      (∫ z : ℝ, (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
        Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c ∂(gaussianReal 0 1)) =
        c := by
    rw [integral_mul_const, havg, one_mul]
  have hc_expr : c = (Real.cos (ω * τ) : ℂ) + (Real.sin (ω * τ) : ℂ) * Complex.I := by
    dsimp only [c]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hc_re : c.re = Real.cos (ω * τ) := by
    rw [hc_expr]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hc_im : c.im = Real.sin (ω * τ) := by
    rw [hc_expr]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  constructor
  · have hre :
        Real.cos (ω * τ) =
          ∫ z : ℝ, ((discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
            Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c).re
            ∂(gaussianReal 0 1) := by
      calc
        Real.cos (ω * τ) = c.re := hc_re.symm
        _ = (∫ z : ℝ, (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
              Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c
              ∂(gaussianReal 0 1)).re := congrArg Complex.re hmul_eq.symm
        _ = ∫ z : ℝ, ((discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
              Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c).re
              ∂(gaussianReal 0 1) := (Complex.reCLM.integral_comp_comm hint_mul).symm
    rw [hre]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hre_z := (discrete_critical_integrand_re_im μ σ mStar τ ω z).1
    dsimp only [c]
    rw [Complex.ofReal_mul]
    exact hre_z
  · have him :
        Real.sin (ω * τ) =
          ∫ z : ℝ, ((discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
            Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c).im
            ∂(gaussianReal 0 1) := by
      calc
        Real.sin (ω * τ) = c.im := hc_im.symm
        _ = (∫ z : ℝ, (discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
              Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c
              ∂(gaussianReal 0 1)).im := congrArg Complex.im hmul_eq.symm
        _ = ∫ z : ℝ, ((discreteCriticalAmplitude μ σ mStar ω z : ℂ) *
              Complex.exp (Complex.I * discreteCriticalPhase μ σ mStar τ ω z) * c).im
              ∂(gaussianReal 0 1) := (Complex.imCLM.integral_comp_comm hint_mul).symm
    rw [him, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have him_z := (discrete_critical_integrand_re_im μ σ mStar τ ω z).2
    dsimp only [c]
    rw [Complex.ofReal_mul]
    exact him_z

/-- Critical Hopf oscillation frequency `ω_c(μ) = √((μ + 1) / (μ - 1))` in the neutral limit
`σ = 0` (`μ < -1`). -/
@[expose] noncomputable def discreteNeutralCriticalFreq (μ : ℝ) : ℝ :=
  Real.sqrt ((μ + 1) / (μ - 1))

@[simp]
lemma discreteNeutralCriticalFreq_apply (μ : ℝ) :
    discreteNeutralCriticalFreq μ = Real.sqrt ((μ + 1) / (μ - 1)) :=
  rfl

/-- Critical delay `τ_c(μ) = ω_c(μ)⁻¹ arccos(1 / μ)` in the neutral limit `σ = 0` (`μ < -1`). -/
@[expose] noncomputable def discreteNeutralCriticalDelay (μ : ℝ) : ℝ :=
  (discreteNeutralCriticalFreq μ)⁻¹ * Real.arccos (1 / μ)

@[simp]
lemma discreteNeutralCriticalDelay_apply (μ : ℝ) :
    discreteNeutralCriticalDelay μ =
      (discreteNeutralCriticalFreq μ)⁻¹ * Real.arccos (1 / μ) :=
  rfl

/-- Exact neutral (`σ = 0`) criticality characterization: for `μ < 1`, `x^* = 1 / (1 - μ)`,
`ω > 0`, and `0 < ω τ < π`, the neutral criticality equations
`cos(ω τ) = μ x^{*2} / (ω^2 + x^{*2})` and `sin(ω τ) = -μ ω x^* / (ω^2 + x^{*2})` hold if and
only if `μ < -1`, `ω = discreteNeutralCriticalFreq μ`, and `τ = discreteNeutralCriticalDelay μ`. -/
theorem discrete_neutral_critical_iff {μ xStar ω τ : ℝ}
    (hμ1 : μ < 1) (hxStar : xStar = 1 / (1 - μ))
    (hω : 0 < ω) (hbranch : 0 < ω * τ ∧ ω * τ < Real.pi) :
    (Real.cos (ω * τ) = μ * xStar ^ 2 / (ω ^ 2 + xStar ^ 2) ∧
        Real.sin (ω * τ) = -μ * ω * xStar / (ω ^ 2 + xStar ^ 2)) ↔
      μ < -1 ∧ ω = discreteNeutralCriticalFreq μ ∧ τ = discreteNeutralCriticalDelay μ := by
  have h1μ_pos : 0 < 1 - μ := by linarith
  have h1μ_ne : 1 - μ ≠ 0 := h1μ_pos.ne'
  have hx_pos : 0 < xStar := by
    rw [hxStar]
    exact div_pos zero_lt_one h1μ_pos
  have hx_ne : xStar ≠ 0 := hx_pos.ne'
  have hdenom_pos : 0 < ω ^ 2 + xStar ^ 2 := by positivity
  have hdenom_ne : ω ^ 2 + xStar ^ 2 ≠ 0 := hdenom_pos.ne'
  constructor
  · rintro ⟨hcos, hsin⟩
    have hpyth := Real.cos_sq_add_sin_sq (ω * τ)
    rw [hcos, hsin] at hpyth
    have hquad : ω ^ 2 + xStar ^ 2 = μ ^ 2 * xStar ^ 2 := by
      have hnum : (μ * xStar ^ 2) ^ 2 + (-μ * ω * xStar) ^ 2 = (ω ^ 2 + xStar ^ 2) ^ 2 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hdenom_ne)] at hpyth
        exact hpyth
      have hfac :
          (ω ^ 2 + xStar ^ 2) * (μ ^ 2 * xStar ^ 2 - (ω ^ 2 + xStar ^ 2)) = 0 := by
        linear_combination hnum
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd h0 hdenom_ne
      · linarith
    have hω_sq : ω ^ 2 = (μ + 1) / (μ - 1) := by
      have h1 : ω ^ 2 = (μ ^ 2 - 1) * xStar ^ 2 := by linarith
      rw [h1, hxStar]
      field_simp [h1μ_ne, (sub_ne_zero.mpr hμ1.ne)]
      ring
    have hμ_lt : μ < -1 := by
      have hratio_pos : 0 < (μ + 1) / (μ - 1) := by
        rw [← hω_sq]
        positivity
      have hμ_sub_neg : μ - 1 < 0 := by linarith
      by_contra hnot
      push Not at hnot
      have hμ_add_nonneg : 0 ≤ μ + 1 := by linarith
      have hratio_nonpos : (μ + 1) / (μ - 1) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hμ_add_nonneg hμ_sub_neg.le
      linarith
    have hω_eq : ω = discreteNeutralCriticalFreq μ := by
      rw [discreteNeutralCriticalFreq_apply, ← hω_sq, Real.sqrt_sq hω.le]
    have hμ_ne : μ ≠ 0 := by linarith
    have hcos_inv : Real.cos (ω * τ) = 1 / μ := by
      rw [hcos, hquad]
      field_simp [hμ_ne, hx_ne]
    have harccos_eq : ω * τ = Real.arccos (1 / μ) := by
      rw [← hcos_inv, Real.arccos_cos hbranch.1.le hbranch.2.le]
    have hτ_eq : τ = discreteNeutralCriticalDelay μ := by
      rw [discreteNeutralCriticalDelay_apply, ← hω_eq, ← harccos_eq]
      field_simp [hω.ne']
    exact ⟨hμ_lt, hω_eq, hτ_eq⟩
  · rintro ⟨hμ_lt, hω_eq, hτ_eq⟩
    have hμ_ne : μ ≠ 0 := by linarith
    have hμ_sub_neg : μ - 1 < 0 := by linarith
    have hμ_add_neg : μ + 1 < 0 := by linarith
    have hratio_pos : 0 < (μ + 1) / (μ - 1) :=
      div_pos_of_neg_of_neg hμ_add_neg hμ_sub_neg
    have hω_sq : ω ^ 2 = (μ + 1) / (μ - 1) := by
      rw [hω_eq, discreteNeutralCriticalFreq_apply, Real.sq_sqrt hratio_pos.le]
    have hquad : ω ^ 2 + xStar ^ 2 = μ ^ 2 * xStar ^ 2 := by
      rw [hω_sq, hxStar]
      field_simp [h1μ_ne, hμ_sub_neg.ne]
      ring
    have hprod : ω * τ = Real.arccos (1 / μ) := by
      rw [hτ_eq, discreteNeutralCriticalDelay_apply, ← hω_eq]
      field_simp [hω.ne']
    have hinv_lo : -1 ≤ 1 / μ := by
      rw [le_div_iff_of_neg (by linarith)]
      linarith
    have hinv_hi : 1 / μ ≤ 1 := by
      rw [div_le_iff_of_neg (by linarith)]
      linarith
    constructor
    · rw [hprod, Real.cos_arccos hinv_lo hinv_hi, hquad]
      field_simp [hμ_ne, hx_ne]
    · rw [hprod, Real.sin_arccos, hquad]
      have hsin_rad : 1 - (1 / μ) ^ 2 = (μ ^ 2 - 1) / (-μ) ^ 2 := by
        field_simp [hμ_ne]
      have hω_div_x : ω / xStar = Real.sqrt (μ ^ 2 - 1) := by
        rw [← Real.sqrt_sq (div_nonneg hω.le hx_pos.le)]
        congr 1
        calc
          (ω / xStar) ^ 2 = ω ^ 2 / xStar ^ 2 := div_pow ω xStar 2
          _ = ((μ + 1) / (μ - 1)) / (1 / (1 - μ)) ^ 2 := by rw [hω_sq, hxStar]
          _ = μ ^ 2 - 1 := by
              field_simp [h1μ_ne, hμ_sub_neg.ne]
              ring
      have hnum_nonneg : 0 ≤ μ ^ 2 - 1 := by nlinarith
      have hω_repr : ω = (ω / xStar) * xStar := (div_mul_cancel₀ ω hx_ne).symm
      rw [hsin_rad, Real.sqrt_div hnum_nonneg, Real.sqrt_sq (by linarith : 0 ≤ -μ),
        ← hω_div_x, hω_repr, hxStar]
      field_simp [hμ_ne, neg_ne_zero.mpr hμ_ne, h1μ_ne]

/-- In the neutral limit `σ = 0`, the critical delay exceeds `π / 2` for every competitive
interaction strength `μ < -1`. -/
theorem discrete_neutral_critical_delay_gt_pi_div_two {μ : ℝ} (hμ : μ < -1) :
    Real.pi / 2 < discreteNeutralCriticalDelay μ := by
  have hμ_sub_neg : μ - 1 < 0 := by linarith
  have hμ_add_neg : μ + 1 < 0 := by linarith
  have hratio_pos : 0 < (μ + 1) / (μ - 1) := div_pos_of_neg_of_neg hμ_add_neg hμ_sub_neg
  have hratio_lt_one : (μ + 1) / (μ - 1) < 1 := by
    rw [div_lt_iff_of_neg hμ_sub_neg]
    linarith
  have hω_pos : 0 < discreteNeutralCriticalFreq μ := Real.sqrt_pos.mpr hratio_pos
  have hω_lt_one : discreteNeutralCriticalFreq μ < 1 := by
    rw [discreteNeutralCriticalFreq_apply]
    calc
      Real.sqrt ((μ + 1) / (μ - 1)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt hratio_pos.le hratio_lt_one
      _ = 1 := Real.sqrt_one
  have hω_inv_gt_one : 1 < (discreteNeutralCriticalFreq μ)⁻¹ :=
    (one_lt_inv₀ hω_pos).mpr hω_lt_one
  have hinv_gt_neg_one : -1 < 1 / μ := by
    rw [lt_div_iff_of_neg (by linarith)]
    linarith
  have hinv_neg : 1 / μ < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
  have harccos_gt : Real.pi / 2 < Real.arccos (1 / μ) := by
    rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos hinv_gt_neg_one.le hinv_neg zero_le_one
  rw [discreteNeutralCriticalDelay_apply]
  calc
    Real.pi / 2 < Real.arccos (1 / μ) := harccos_gt
    _ = 1 * Real.arccos (1 / μ) := (one_mul _).symm
    _ < (discreteNeutralCriticalFreq μ)⁻¹ * Real.arccos (1 / μ) :=
        mul_lt_mul_of_pos_right hω_inv_gt_one (by linarith [Real.pi_pos])

/-- As competition grows infinitely strong (`μ → -∞`), the neutral critical delay approaches
`π / 2`. -/
theorem tendsto_discreteNeutralCriticalDelay_atBot :
    Tendsto discreteNeutralCriticalDelay atBot (nhds (Real.pi / 2)) := by
  have hinv_sub : Tendsto (fun μ : ℝ ↦ (μ - 1)⁻¹) atBot (nhds 0) :=
    tendsto_inv_atBot_zero.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := -1)))
  have hratio_alt : Tendsto (fun μ : ℝ ↦ 1 + 2 * (μ - 1)⁻¹) atBot (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv_sub)
  have hratio : Tendsto (fun μ : ℝ ↦ (μ + 1) / (μ - 1)) atBot (nhds 1) := by
    refine hratio_alt.congr' ?_
    filter_upwards [eventually_lt_atBot (1 : ℝ)] with μ hμ
    have hμ_ne : μ - 1 ≠ 0 := by linarith
    field_simp [hμ_ne]
    ring
  have hfreq : Tendsto discreteNeutralCriticalFreq atBot (nhds 1) := by
    have hsqrt : Tendsto (fun μ : ℝ ↦ Real.sqrt ((μ + 1) / (μ - 1))) atBot (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hratio
    rwa [Real.sqrt_one] at hsqrt
  have hfreq_inv : Tendsto (fun μ : ℝ ↦ (discreteNeutralCriticalFreq μ)⁻¹) atBot (nhds 1) := by
    have hinv := (continuousAt_inv₀ (one_ne_zero (α := ℝ))).tendsto.comp hfreq
    rwa [inv_one] at hinv
  have hinv_μ : Tendsto (fun μ : ℝ ↦ 1 / μ) atBot (nhds 0) := by
    simpa [one_div] using (tendsto_inv_atBot_zero (𝕜 := ℝ))
  have harccos : Tendsto (fun μ : ℝ ↦ Real.arccos (1 / μ)) atBot (nhds (Real.pi / 2)) := by
    have hc : Tendsto (fun μ : ℝ ↦ Real.arccos (1 / μ)) atBot (nhds (Real.arccos 0)) :=
      (Real.continuous_arccos.continuousAt.tendsto).comp hinv_μ
    rwa [Real.arccos_zero] at hc
  have hmul := hfreq_inv.mul harccos
  rw [one_mul] at hmul
  exact hmul

end Papers.arxiv_2503_21551
