module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, E. P. Yukalova, D. Sornette,
   "Self-Similar Bridge between Regular and Critical Regions", arXiv:2503.23386 (v1),
   https://arxiv.org/abs/2503.23386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.DiscreteScaleInvariance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Log-Periodic Renormalization Group and Discrete Scale Invariance

Formalization under standard Lean axioms of the renormalization-group and discrete-scale
invariance foundations in Section 4 (Equations `\label{1}`–`\label{4}` and `\label{6}`–`\label{23}`)
of Yukalov, Yukalova, and Sornette, *"Self-Similar Bridge between Regular and Critical Regions"*
(`arXiv:2503.23386v1`), developing the renormalization-group decimation equations, log-periodic
bilateral Fourier expansions, Gell-Mann–Low complex logarithmic differential equation, dimensionless
critical variables and normalized observables, and discrete scale invariance factorization.

## Main declarations

- `rgDecimationMap`, `rgDecimationMap_def`, `rgDecimationMap_apply`, `iterate_rgDecimationMap`,
  `freeEnergy_telescoping_decimation`, `freeEnergy_eq_tsum_decimation`,
  `freeEnergy_approx_decimation_bound`: renormalization-group decimation map, finite telescoping
  identity, infinite series solution, and critical-vicinity approximate decimation error bound.
- `logPeriodAlpha`, `logPeriodAlpha_def`, `logPeriodAlpha_apply`, `logPeriodAlpha_pos`,
  `logPeriodOmega`, `logPeriodOmega_def`, `logPeriodOmega_apply`, `logPeriodOmega_pos`,
  `cpow_I_mul_omega`, `re_oneSidedLogSeries_eq_bilateral`, `erratum_4_counterexample`: critical
  exponent and log-frequency, Euler identity for imaginary powers, repaired bilateral Fourier
  series identity, and counterexample to the un-conjugated bilateral coefficient formula.
- `HasLogDerivAt`, `hasLogDerivAt_def`, `hasLogDerivAt_iff_hasDerivAt`,
  `gellMannLow_powerLaw_logPeriodic`: logarithmic derivative `dF / d(ln x)` on `(0, ∞)`,
  equivalence with `x * F'(x)`, and exact solution of the linear Gell-Mann–Low equation by complex
  power laws.
- `relativeCriticalVar`, `relativeCriticalVar_def`, `relativeCriticalVar_apply`,
  `relativeCriticalVar_zero`, `relativeCriticalVar_self`, `relativeCriticalVar_mem_Icc_iff`,
  `one_sub_relativeCriticalVar_mem_Icc_iff`, `normalizedObservable`, `normalizedObservable_def`,
  `normalizedObservable_apply`, `normalizedObservable_zero`, `normalizedObservable_nonneg`,
  `normalizedExcess`, `normalizedExcess_def`, `normalizedExcess_apply`, `normalizedExcess_zero`,
  `normalizedObservable_eq_one_add`: relative dimensionless critical variable on `[0, 1]` and
  normalized observable decomposition.
- `discreteSpectrum_scaling`, `dsi_logPeriodic_factorization`, `fourierMode_exp_eq_cpow`,
  `fourierMode_exp_log_eq_cpow`, `star_bilateralLogFourierCoeff`, `dsi_tendsto_zero_critical`,
  `criticalObservable_dsi_form`, `criticalObservable_tendsto_one`: integer discrete-spectrum
  scaling, `1`-periodic log-profile factorization, Fourier mode rewriting, Hermitian coefficient
  symmetry, and critical-region limits.

## Source correspondence

- `self_sim_bridge_Arxiv.tex` (`arXiv:2503.23386v1`, Section 4):
  - Decimation map and `\label{1}`–`\label{2}`: `rgDecimationMap`, `iterate_rgDecimationMap`,
    `freeEnergy_telescoping_decimation`, `freeEnergy_eq_tsum_decimation`,
    `freeEnergy_approx_decimation_bound`.
  - `\label{3}`–`\label{4}` (note `\label{5}` is unused in the source): `logPeriodAlpha`,
    `logPeriodOmega`, `cpow_I_mul_omega`, `re_oneSidedLogSeries_eq_bilateral`,
    `erratum_4_counterexample`.
  - `\label{6}`: `HasLogDerivAt`, `hasLogDerivAt_iff_hasDerivAt`,
    `gellMannLow_powerLaw_logPeriodic`.
  - `\label{7}`–`\label{13}`: `relativeCriticalVar`, `relativeCriticalVar_zero`,
    `relativeCriticalVar_self`, `relativeCriticalVar_mem_Icc_iff`,
    `one_sub_relativeCriticalVar_mem_Icc_iff`, `normalizedObservable`,
    `normalizedObservable_zero`, `normalizedObservable_nonneg`, `normalizedExcess`,
    `normalizedExcess_zero`, `normalizedObservable_eq_one_add`.
  - `\label{14}`–`\label{23}`: `discreteSpectrum_scaling`, `dsi_logPeriodic_factorization`,
    `fourierMode_exp_eq_cpow`, `fourierMode_exp_log_eq_cpow`, `star_bilateralLogFourierCoeff`,
    `dsi_tendsto_zero_critical`, `criticalObservable_dsi_form`, `criticalObservable_tendsto_one`.

## Formalization Notes

- **Equation `\label{4}` (`arXiv:2503.23386v1`, lines 515–525)**: The source writes
  `\mathrm{Re}\sum_{n=0}^\infty A_n x^{i n \omega} = \sum_{n=-\infty}^\infty B_n x^{i n \omega}`
  with `B_0 = A_0` and `B_n = B_{-n} = A_n / 2` for `n ≥ 1`, omitting Hermitian conjugation on
  negative indices (`B_{-n} = A_n^* / 2`) and the real-part projection `B_0 = \mathrm{Re}\, A_0`.
  Repaired via `Real.bilateralLogFourierCoeff` in `re_oneSidedLogSeries_eq_bilateral`, with
  explicit counterexample `erratum_4_counterexample` (`A_0 = 0`, `A_1 = i`, `A_{n+2} = 0`,
  `\omega = 1`, `x = \exp(\pi / 2)`).
-/

@[expose] public section

open scoped Topology Real

namespace Papers.arxiv_2503_23386

section RenormalizationGroupDecimation

/-- Renormalization-group decimation map `x ↦ lam * x` rescaling the relative coupling `x` by
the decimation factor `lam`. -/
def rgDecimationMap (lam x : ℝ) : ℝ :=
  lam * x

/-- Definitional equality for `rgDecimationMap`. -/
theorem rgDecimationMap_def (lam x : ℝ) :
    rgDecimationMap lam x = lam * x :=
  rfl

/-- Simp lemma unfolding `rgDecimationMap`. -/
@[simp, grind =]
theorem rgDecimationMap_apply (lam x : ℝ) :
    rgDecimationMap lam x = lam * x :=
  rfl

/-- Iterating the renormalization-group decimation map `n` times scales `x` by `lam ^ n`. -/
@[simp]
theorem iterate_rgDecimationMap (lam : ℝ) (n : ℕ) (x : ℝ) :
    (rgDecimationMap lam)^[n] x = lam ^ n * x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, rgDecimationMap_apply]
    ring

/-- Finite telescoping identity for the inhomogeneous free-energy decimation equation
`f x = h₀ x + mu⁻¹ * f (rgDecimationMap lam x)` on `(0, ∞)`. -/
theorem freeEnergy_telescoping_decimation {lam mu : ℝ} {f h₀ : ℝ → ℝ}
    (hrec : ∀ x : ℝ, 0 < x → f x = h₀ x + mu⁻¹ * f (rgDecimationMap lam x))
    (hlam : 0 < lam) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    f x = (∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ ((rgDecimationMap lam)^[n] x)) +
      mu⁻¹ ^ N * f ((rgDecimationMap lam)^[N] x) := by
  simp_rw [iterate_rgDecimationMap]
  exact Real.rgDecimation_telescoping hrec hlam N hx

/-- Infinite series solution for the free-energy renormalization-group decimation equation when
the decimation series is summable and the remainder `mu⁻¹ ^ N * f ((rgDecimationMap lam)^[N] x)`
vanishes as `N → ∞`. -/
theorem freeEnergy_eq_tsum_decimation {lam mu : ℝ} {f h₀ : ℝ → ℝ}
    (hrec : ∀ x : ℝ, 0 < x → f x = h₀ x + mu⁻¹ * f (rgDecimationMap lam x))
    (hlam : 0 < lam) {x : ℝ} (hx : 0 < x)
    (hsumm : Summable (fun n : ℕ ↦ mu⁻¹ ^ n * h₀ ((rgDecimationMap lam)^[n] x)))
    (htail : Filter.Tendsto (fun N : ℕ ↦ mu⁻¹ ^ N * f ((rgDecimationMap lam)^[N] x))
      Filter.atTop (𝓝 0)) :
    f x = ∑' n : ℕ, mu⁻¹ ^ n * h₀ ((rgDecimationMap lam)^[n] x) := by
  simp_rw [iterate_rgDecimationMap] at hsumm htail ⊢
  exact Real.rgDecimation_eq_tsum hrec hlam hx hsumm htail

/-- Critical-vicinity approximate decimation error bound: if
`|f u - (h₀ u + mu⁻¹ * f (rgDecimationMap lam u))| ≤ C * u ^ β` for all `u > 0`, then the
`N`-step decimation defect at `x > 0` is bounded by `C * x ^ β * ∑ n < N, (lam ^ β / mu) ^ n`. -/
theorem freeEnergy_approx_decimation_bound {lam mu C β : ℝ} {f h₀ : ℝ → ℝ}
    (happrox : ∀ u : ℝ, 0 < u →
      |f u - (h₀ u + mu⁻¹ * f (rgDecimationMap lam u))| ≤ C * u ^ β)
    (hlam : 0 < lam) (hmu : 0 < mu) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |f x - ((∑ n ∈ Finset.range N, mu⁻¹ ^ n * h₀ ((rgDecimationMap lam)^[n] x)) +
        mu⁻¹ ^ N * f ((rgDecimationMap lam)^[N] x))| ≤
      C * x ^ β * ∑ n ∈ Finset.range N, (lam ^ β / mu) ^ n := by
  simp_rw [iterate_rgDecimationMap]
  exact Real.rgDecimation_asymptotic_error happrox hlam hmu N hx

end RenormalizationGroupDecimation

section ComplexPowerAndBilateralFourier

/-- Critical power-law exponent `α = log mu / log lam` associated to discrete scaling ratios
`lam` and `mu`. -/
noncomputable def logPeriodAlpha (lam mu : ℝ) : ℝ :=
  Real.dsiExponent lam mu

/-- Definitional equality for `logPeriodAlpha`. -/
theorem logPeriodAlpha_def (lam mu : ℝ) :
    logPeriodAlpha lam mu = Real.dsiExponent lam mu :=
  rfl

/-- Unfolding lemma for `logPeriodAlpha` in terms of `Real.log`. -/
@[simp, grind =]
theorem logPeriodAlpha_apply (lam mu : ℝ) :
    logPeriodAlpha lam mu = Real.log mu / Real.log lam :=
  rfl

/-- Strict positivity of `logPeriodAlpha lam mu` when `1 < lam` and `1 < mu`. -/
theorem logPeriodAlpha_pos {lam mu : ℝ} (hlam : 1 < lam) (hmu : 1 < mu) :
    0 < logPeriodAlpha lam mu :=
  Real.dsiExponent_pos hlam hmu

/-- Log-frequency `ω = 2 * π / log lam` associated to a discrete scaling factor `lam`. -/
noncomputable def logPeriodOmega (lam : ℝ) : ℝ :=
  Real.logFreq lam

/-- Definitional equality for `logPeriodOmega`. -/
theorem logPeriodOmega_def (lam : ℝ) :
    logPeriodOmega lam = Real.logFreq lam :=
  rfl

/-- Unfolding lemma for `logPeriodOmega` in terms of `Real.log`. -/
@[simp, grind =]
theorem logPeriodOmega_apply (lam : ℝ) :
    logPeriodOmega lam = 2 * Real.pi / Real.log lam :=
  rfl

/-- Strict positivity of `logPeriodOmega lam` when `1 < lam`. -/
theorem logPeriodOmega_pos {lam : ℝ} (hlam : 1 < lam) :
    0 < logPeriodOmega lam :=
  Real.logFreq_pos hlam

/-- Euler identity for imaginary powers on `(0, ∞)`:
`(x : ℂ) ^ (I * ω) = cos (ω * log x) + I * sin (ω * log x)`. -/
theorem cpow_I_mul_omega {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) ^ (Complex.I * ω) =
      Complex.cos (ω * Real.log x) + Complex.I * Complex.sin (ω * Real.log x) :=
  Complex.cpow_I_mul_logFreq hx ω

/-- Repaired bilateral Fourier representation of the one-sided complex log-periodic series:
using Hermitian-conjugated coefficients `Real.bilateralLogFourierCoeff A`, the real part of the
one-sided sum over `ℕ` equals the real part of the bilateral sum over `ℤ`. -/
theorem re_oneSidedLogSeries_eq_bilateral {x : ℝ} (hx : 0 < x) (α ω : ℝ) (h₀ : ℝ → ℝ)
    (A : ℕ → ℂ)
    (hsumm : Summable (fun n : ℕ ↦ A n * (x : ℂ) ^ (Complex.I * n * ω))) :
    h₀ x + x ^ α * (Complex.re (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω))) =
      h₀ x + x ^ α *
        (∑' n : ℤ, Real.bilateralLogFourierCoeff A n * (x : ℂ) ^ (Complex.I * n * ω)).re := by
  have hre :
      Complex.re (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)) =
        (∑' n : ℤ, Real.bilateralLogFourierCoeff A n * (x : ℂ) ^ (Complex.I * n * ω)).re := by
    have h := congrArg Complex.re (Complex.re_tsum_cpow_eq_bilateral hx ω A hsumm)
    simpa only [Complex.ofReal_re] using h
  rw [hre]

/-- Counterexample showing that the un-conjugated bilateral formula `B 0 = A 0`,
`B n = B (-n) = A n / 2` (`n ≥ 1`) disagrees with `Re ∑_{n ≥ 0} A n x ^ (I * n * ω)`: for
`A 0 = 0`, `A 1 = I`, `A (n + 2) = 0`, `ω = 1`, and `x = exp (π / 2) > 0`, the naive bilateral
series sums to `0`, whereas the one-sided real part equals `-1`. -/
theorem erratum_4_counterexample :
    let A : ℕ → ℂ := fun n ↦ if n = 1 then Complex.I else 0
    let B : ℤ → ℂ := fun n ↦ if n = 0 then A 0 else A n.natAbs / 2
    let ω : ℝ := 1
    let x : ℝ := Real.exp (Real.pi / 2)
    0 < x ∧
      (∑' n : ℤ, B n * (x : ℂ) ^ (Complex.I * n * ω)).re = 0 ∧
      (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)).re = -1 ∧
      (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)).re ≠
        (∑' n : ℤ, B n * (x : ℂ) ^ (Complex.I * n * ω)).re := by
  intro A B ω x
  have hx : 0 < x := Real.exp_pos (Real.pi / 2)
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlogx : Real.log x = Real.pi / 2 := Real.log_exp (Real.pi / 2)
  have hx_pos_pow : (x : ℂ) ^ (Complex.I * ((1 : ℤ) : ℂ) * (ω : ℂ)) = Complex.I := by
    have h := cpow_I_mul_omega hx ω
    rw [hlogx] at h
    have h1 : (x : ℂ) ^ (Complex.I * ((1 : ℤ) : ℂ) * (ω : ℂ)) = (x : ℂ) ^ (Complex.I * ω) := by
      simp
    rw [h1, h]
    simp [ω]
  have hx_neg_pow : (x : ℂ) ^ (Complex.I * ((-1 : ℤ) : ℂ) * (ω : ℂ)) = -Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
    have harg :
        (Real.log x : ℂ) * (Complex.I * ((-1 : ℤ) : ℂ) * (ω : ℂ)) =
          ((-(Real.log x) : ℝ) : ℂ) * Complex.I := by
      simp only [ω]
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, hlogx]
    simp [Complex.cos_neg, Complex.sin_neg]
  have hA_tsum : (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)) = -1 := by
    have hsingle : (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)) =
        A 1 * (x : ℂ) ^ (Complex.I * ((1 : ℕ) : ℂ) * (ω : ℂ)) := by
      refine tsum_eq_single 1 ?_
      intro n hn
      simp [A, hn]
    rw [hsingle]
    have h1 : (x : ℂ) ^ (Complex.I * ((1 : ℕ) : ℂ) * (ω : ℂ)) =
        (x : ℂ) ^ (Complex.I * ((1 : ℤ) : ℂ) * (ω : ℂ)) := by
      simp
    rw [h1, hx_pos_pow]
    simp [A]
  have hB_tsum : (∑' n : ℤ, B n * (x : ℂ) ^ (Complex.I * n * ω)) = 0 := by
    let g : ℤ → ℂ := fun n ↦ B n * (x : ℂ) ^ (Complex.I * n * ω)
    have hsupp : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → g n = 0 := by
      intro n hn1 hn2
      have hnat : n.natAbs ≠ 1 := by omega
      by_cases hn0 : n = 0
      · simp [g, B, A, hn0]
      · simp [g, B, A, hn0, hnat]
    have hfin : (∑' n : ℤ, g n) = ∑ n ∈ ({1, -1} : Finset ℤ), g n := by
      refine tsum_eq_sum ?_
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact hsupp n hn.1 hn.2
    have hpair : (∑ n ∈ ({1, -1} : Finset ℤ), g n) = g 1 + g (-1) := by
      rw [Finset.sum_pair (by decide)]
    change (∑' n : ℤ, g n) = 0
    rw [hfin, hpair]
    have hg1 : g 1 = (Complex.I / 2) * Complex.I := by
      dsimp [g, B, A]
      rw [hx_pos_pow]
    have hgn1 : g (-1) = (Complex.I / 2) * (-Complex.I) := by
      dsimp [g, B, A]
      rw [hx_neg_pow]
    rw [hg1, hgn1]
    ring
  have hA_re : (∑' n : ℕ, A n * (x : ℂ) ^ (Complex.I * n * ω)).re = -1 := by
    rw [hA_tsum]
    simp
  have hB_re : (∑' n : ℤ, B n * (x : ℂ) ^ (Complex.I * n * ω)).re = 0 := by
    rw [hB_tsum]
    simp
  refine ⟨hx, hB_re, hA_re, ?_⟩
  rw [hA_re, hB_re]
  norm_num

end ComplexPowerAndBilateralFourier

section GellMannLowEquation

/-- Logarithmic derivative `dF / d(ln x) = v` for a complex-valued function `F : ℝ → ℂ` at
`x > 0`, defined via the exponential chart `t ↦ F (Real.exp t)` at `t = Real.log x`. -/
def HasLogDerivAt (F : ℝ → ℂ) (v : ℂ) (x : ℝ) : Prop :=
  HasDerivAt (fun t : ℝ ↦ F (Real.exp t)) v (Real.log x)

/-- Definitional equality for `HasLogDerivAt`. -/
theorem hasLogDerivAt_def (F : ℝ → ℂ) (v : ℂ) (x : ℝ) :
    HasLogDerivAt F v x = HasDerivAt (fun t : ℝ ↦ F (Real.exp t)) v (Real.log x) :=
  rfl

/-- On `(0, ∞)`, `dF / d(ln x) = v` is equivalent to `x * F'(x) = v`. -/
theorem hasLogDerivAt_iff_hasDerivAt {F : ℝ → ℂ} {v : ℂ} {x : ℝ} (hx : 0 < x) :
    HasLogDerivAt F v x ↔ ∃ f' : ℂ, HasDerivAt F f' x ∧ (x : ℂ) * f' = v := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [hasLogDerivAt_def] at h
    refine ⟨(x⁻¹ : ℂ) * v, ?_, ?_⟩
    · have hcomp : HasDerivAt (fun u : ℝ ↦ F (Real.exp (Real.log u))) ((x⁻¹ : ℝ) • v) x :=
        h.scomp x (Real.hasDerivAt_log hx.ne')
      have hsmul : ((x⁻¹ : ℝ) • v) = (x⁻¹ : ℂ) * v := by
        rw [Complex.real_smul, Complex.ofReal_inv]
      rw [hsmul] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with u hu
      rw [Real.exp_log hu]
    · calc
        (x : ℂ) * ((x⁻¹ : ℂ) * v) = ((x : ℂ) * (x : ℂ)⁻¹) * v := by ring
        _ = 1 * v := by rw [mul_inv_cancel₀ hx_ne]
        _ = v := one_mul v
  · rintro ⟨f', hf', hxf'⟩
    rw [← Real.exp_log hx] at hf'
    have hcomp :
        HasDerivAt (fun t : ℝ ↦ F (Real.exp t)) (Real.exp (Real.log x) • f') (Real.log x) :=
      hf'.scomp (Real.log x) (Real.hasDerivAt_exp (Real.log x))
    have hsmul : Real.exp (Real.log x) • f' = v := by
      rw [Real.exp_log hx, Complex.real_smul, hxf']
    rwa [hsmul] at hcomp

/-- Complex power-law log-periodic function `F x = h₀ + A * (x : ℂ) ^ (α + I * ω)` satisfies the
linear Gell-Mann–Low renormalization-group equation
`dF / d(ln x) = (α + I * ω) * (F x - h₀)` for every `x > 0`. -/
theorem gellMannLow_powerLaw_logPeriodic (h₀ A : ℂ) (α ω : ℝ) {x : ℝ} (hx : 0 < x) :
    let F : ℝ → ℂ := fun u ↦ h₀ + A * (u : ℂ) ^ ((α : ℂ) + Complex.I * ω)
    HasLogDerivAt F (((α : ℂ) + Complex.I * ω) * (F x - h₀)) x := by
  intro F
  let p : ℂ := (α : ℂ) + Complex.I * ω
  have hchart_eq :
      (fun t : ℝ ↦ F (Real.exp t)) = fun t : ℝ ↦ h₀ + A * Complex.exp (p * (t : ℂ)) := by
    ext t
    have het : 0 < Real.exp t := Real.exp_pos t
    have het_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr het.ne'
    dsimp [F]
    rw [Complex.cpow_def_of_ne_zero het_ne, ← Complex.ofReal_log het.le, Real.log_exp t]
    have hmul : (t : ℂ) * p = p * (t : ℂ) := mul_comm _ _
    rw [hmul]
  have ht_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
    intro t
    change HasDerivAt (fun s : ℝ ↦ (s : ℂ)) ((1 : ℝ) : ℂ) t
    exact Complex.ofRealCLM.hasDerivAt (x := t)
  have hlin_deriv : HasDerivAt (fun s : ℝ ↦ p * (s : ℂ)) p (Real.log x) := by
    simpa only [mul_one] using (ht_deriv (Real.log x)).const_mul p
  have hexp_deriv :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (p * (s : ℂ)))
        (Complex.exp (p * (Real.log x : ℂ)) * p) (Real.log x) :=
    hlin_deriv.cexp
  have hfull_deriv :
      HasDerivAt (fun s : ℝ ↦ h₀ + A * Complex.exp (p * (s : ℂ)))
        (A * (Complex.exp (p * (Real.log x : ℂ)) * p)) (Real.log x) := by
    have hsum := (hasDerivAt_const (Real.log x) h₀).add (hexp_deriv.const_mul A)
    rw [zero_add] at hsum
    exact hsum
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hval :
      A * (Complex.exp (p * (Real.log x : ℂ)) * p) = p * (F x - h₀) := by
    have hpow : Complex.exp (p * (Real.log x : ℂ)) = (x : ℂ) ^ p := by
      rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
      have hmul : (Real.log x : ℂ) * p = p * (Real.log x : ℂ) := mul_comm _ _
      rw [hmul]
    rw [hpow]
    dsimp [F, p]
    ring
  rw [hasLogDerivAt_def, hchart_eq, ← hval]
  exact hfull_deriv

end GellMannLowEquation

section CriticalVariablesAndNormalizedObservable

/-- Relative dimensionless critical variable `x = 1 - u / u_c`, which equals `1` at the
initial point `u = 0` and `0` at the critical point `u = u_c`. -/
noncomputable def relativeCriticalVar (u u_c : ℝ) : ℝ :=
  1 - u / u_c

/-- Definitional equality for `relativeCriticalVar`. -/
theorem relativeCriticalVar_def (u u_c : ℝ) :
    relativeCriticalVar u u_c = 1 - u / u_c :=
  rfl

/-- Simp lemma unfolding `relativeCriticalVar`. -/
@[simp, grind =]
theorem relativeCriticalVar_apply (u u_c : ℝ) :
    relativeCriticalVar u u_c = 1 - u / u_c :=
  rfl

/-- At `u = 0`, the relative critical variable equals `1`. -/
theorem relativeCriticalVar_zero (u_c : ℝ) :
    relativeCriticalVar 0 u_c = 1 := by
  simp [relativeCriticalVar]

/-- At the critical point `u = u_c` (`u_c ≠ 0`), the relative critical variable equals `0`. -/
theorem relativeCriticalVar_self {u_c : ℝ} (hu_c : u_c ≠ 0) :
    relativeCriticalVar u_c u_c = 0 := by
  simp [relativeCriticalVar, div_self hu_c]

/-- For `u_c > 0`, the physical range `0 ≤ u ≤ u_c` corresponds to `0 ≤ x ≤ 1` for
`x = relativeCriticalVar u u_c`. -/
theorem relativeCriticalVar_mem_Icc_iff {u u_c : ℝ} (hu_c : 0 < u_c) :
    (0 ≤ u ∧ u ≤ u_c) ↔ (0 ≤ relativeCriticalVar u u_c ∧ relativeCriticalVar u u_c ≤ 1) := by
  rw [relativeCriticalVar_apply, sub_nonneg, div_le_one hu_c, sub_le_self_iff,
    div_nonneg_iff]
  constructor
  · rintro ⟨hu0, hu1⟩
    exact ⟨hu1, Or.inl ⟨hu0, hu_c.le⟩⟩
  · rintro ⟨hu1, ⟨hu0, _⟩ | ⟨_, hneg⟩⟩
    · exact ⟨hu0, hu1⟩
    · linarith

/-- Normalized physical variable `1 - x = u / u_c` lies in `[0, 1]` whenever `0 ≤ u ≤ u_c`
and `u_c > 0`. -/
theorem one_sub_relativeCriticalVar_mem_Icc_iff {u u_c : ℝ} (hu_c : 0 < u_c) :
    (0 ≤ u ∧ u ≤ u_c) ↔
      (0 ≤ 1 - relativeCriticalVar u u_c ∧ 1 - relativeCriticalVar u u_c ≤ 1) := by
  rw [relativeCriticalVar_mem_Icc_iff hu_c]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Normalized dimensionless observable `f x = I x / I 0`. -/
noncomputable def normalizedObservable (I : ℝ → ℝ) (x : ℝ) : ℝ :=
  I x / I 0

/-- Definitional equality for `normalizedObservable`. -/
theorem normalizedObservable_def (I : ℝ → ℝ) (x : ℝ) :
    normalizedObservable I x = I x / I 0 :=
  rfl

/-- Simp lemma unfolding `normalizedObservable`. -/
@[simp, grind =]
theorem normalizedObservable_apply (I : ℝ → ℝ) (x : ℝ) :
    normalizedObservable I x = I x / I 0 :=
  rfl

/-- Normalization condition `f 0 = 1` whenever `I 0 ≠ 0`. -/
theorem normalizedObservable_zero {I : ℝ → ℝ} (hI : I 0 ≠ 0) :
    normalizedObservable I 0 = 1 :=
  div_self hI

/-- Non-negativity `0 ≤ f x` whenever `0 ≤ I x` and `0 ≤ I 0`. -/
theorem normalizedObservable_nonneg {I : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ I x) (h0 : 0 ≤ I 0) :
    0 ≤ normalizedObservable I x :=
  div_nonneg hx h0

/-- Critical excess `g x = (I x - I 0) / I 0` relative to the critical value `I 0`. -/
noncomputable def normalizedExcess (I : ℝ → ℝ) (x : ℝ) : ℝ :=
  (I x - I 0) / I 0

/-- Definitional equality for `normalizedExcess`. -/
theorem normalizedExcess_def (I : ℝ → ℝ) (x : ℝ) :
    normalizedExcess I x = (I x - I 0) / I 0 :=
  rfl

/-- Simp lemma unfolding `normalizedExcess`. -/
@[simp, grind =]
theorem normalizedExcess_apply (I : ℝ → ℝ) (x : ℝ) :
    normalizedExcess I x = (I x - I 0) / I 0 :=
  rfl

/-- Boundary condition `g 0 = 0` at the critical point `x = 0`. -/
theorem normalizedExcess_zero (I : ℝ → ℝ) :
    normalizedExcess I 0 = 0 := by
  simp [normalizedExcess]

/-- Additive critical-excess decomposition `normalizedObservable I x = 1 + normalizedExcess I x`
when `I 0 ≠ 0`. -/
theorem normalizedObservable_eq_one_add {I : ℝ → ℝ} (hI : I 0 ≠ 0) (x : ℝ) :
    normalizedObservable I x = 1 + normalizedExcess I x := by
  rw [normalizedObservable_apply, normalizedExcess_apply]
  field_simp
  ring

end CriticalVariablesAndNormalizedObservable

section DiscreteScaleInvarianceAndFourierModes

/-- Discrete spectrum scaling `g (lam ^ n * x) = mu ^ n * g x` for all integers `n : ℤ` and
`x > 0` under discrete scale invariance `g (lam * x) = mu * g x`. -/
theorem discreteSpectrum_scaling {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsDiscreteScaleInvariant lam mu g) (hlam : 0 < lam) (hmu : mu ≠ 0) (n : ℤ)
    {x : ℝ} (hx : 0 < x) :
    g (lam ^ n * x) = mu ^ n * g x :=
  hg.apply_zpow_mul hlam hmu n hx

/-- Log-periodic factorization on `(0, ∞)`: any solution `g` of `g (lam * x) = mu * g x` with
`lam > 0`, `lam ≠ 1`, and `mu > 0` factors as
`g x = x ^ logPeriodAlpha lam mu * F (log x / log lam)` for a `1`-periodic function `F : ℝ → ℝ`.
-/
theorem dsi_logPeriodic_factorization {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsDiscreteScaleInvariant lam mu g) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hmu_pos : 0 < mu) :
    ∃ F : ℝ → ℝ, Function.Periodic F 1 ∧
      ∀ x : ℝ, 0 < x →
        g x = x ^ logPeriodAlpha lam mu * F (Real.log x / Real.log lam) :=
  (Real.isDiscreteScaleInvariant_iff_exists_periodic hlam_pos hlam_ne hmu_pos g).mp hg

/-- Fourier mode exponential rewriting: for `x > 0` and `lam > 1`, the `n`-th complex exponential
mode `B n * exp (2 * π * I * n * (log x / log lam))` equals
`B n * (x : ℂ) ^ (I * n * logPeriodOmega lam)`. -/
theorem fourierMode_exp_eq_cpow {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) (B : ℤ → ℂ) (n : ℤ) :
    B n * Complex.exp (2 * Real.pi * Complex.I * n * ((Real.log x / Real.log lam : ℝ) : ℂ)) =
      B n * (x : ℂ) ^ (Complex.I * n * logPeriodOmega lam) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlog_lam : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  congr 1
  rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le, logPeriodOmega_apply]
  congr 1
  push_cast
  field_simp

/-- Log-frequency exponential rewriting: for `x > 0`,
`B n * exp (I * n * ω * log x) = B n * (x : ℂ) ^ (I * n * ω)`. -/
theorem fourierMode_exp_log_eq_cpow {x : ℝ} (hx : 0 < x) (ω : ℝ) (B : ℤ → ℂ) (n : ℤ) :
    B n * Complex.exp (Complex.I * n * ω * (Real.log x : ℂ)) =
      B n * (x : ℂ) ^ (Complex.I * n * ω) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  congr 1
  rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
  ring_nf

/-- Hermitian symmetry `star (B n) = B (-n)` of the bilateral log-periodic Fourier coefficients
associated to a one-sided sequence `A : ℕ → ℂ`. -/
theorem star_bilateralLogFourierCoeff (A : ℕ → ℂ) (n : ℤ) :
    star (Real.bilateralLogFourierCoeff A n) = Real.bilateralLogFourierCoeff A (-n) := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      simp only [Int.ofNat_eq_natCast, CharP.cast_eq_zero, neg_zero,
        Real.bilateralLogFourierCoeff_zero]
      exact Complex.conj_ofReal (A 0).re
    | succ m =>
      have hpos : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
      have hneg : (-((m : ℤ) + 1)) = -((m : ℤ) + 1) := rfl
      rw [Int.ofNat_eq_natCast, hpos, hneg, Real.bilateralLogFourierCoeff_nat_succ,
        Real.bilateralLogFourierCoeff_neg_nat_succ, star_div₀]
      norm_num
  | negSucc m =>
    have hpos : (-(Int.negSucc m : ℤ)) = (m : ℤ) + 1 := by omega
    have hneg : (Int.negSucc m : ℤ) = -((m : ℤ) + 1) := by omega
    rw [hpos, hneg, Real.bilateralLogFourierCoeff_neg_nat_succ,
      Real.bilateralLogFourierCoeff_nat_succ, star_div₀, star_star]
    norm_num

/-- Critical-region vanishing: if `1 < lam`, `1 < mu`, and `g` is continuous on `(0, ∞)` and
discretely scale invariant, then `g x → 0` as `x → 0⁺`. -/
theorem dsi_tendsto_zero_critical {lam mu : ℝ} (hlam : 1 < lam) (hmu : 1 < mu) {g : ℝ → ℝ}
    (hg_dsi : Real.IsDiscreteScaleInvariant lam mu g) (hg_cont : ContinuousOn g (Set.Ioi 0)) :
    Filter.Tendsto g (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_nhdsWithin_zero_of_isDiscreteScaleInvariant_of_continuousOn
    hlam hmu hg_dsi hg_cont

/-- Critical-region representation `1 + g x = 1 + x ^ logPeriodAlpha lam mu * y x` on `(0, ∞)`
with `1`-periodic log-modulation `y x = F (log x / log lam)`. -/
theorem criticalObservable_dsi_form {lam mu : ℝ} {g : ℝ → ℝ}
    (hg : Real.IsDiscreteScaleInvariant lam mu g) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)
    (hmu_pos : 0 < mu) :
    ∃ F : ℝ → ℝ, Function.Periodic F 1 ∧
      ∀ x : ℝ, 0 < x →
        1 + g x = 1 + x ^ logPeriodAlpha lam mu * F (Real.log x / Real.log lam) := by
  obtain ⟨F, hF_per, hF_eq⟩ := dsi_logPeriodic_factorization hg hlam_pos hlam_ne hmu_pos
  exact ⟨F, hF_per, fun x hx ↦ by rw [hF_eq x hx]⟩

/-- In the supercritical regime `1 < lam` and `1 < mu` with `g` continuous on `(0, ∞)`,
`1 + g x → 1` as `x → 0⁺`. -/
theorem criticalObservable_tendsto_one {lam mu : ℝ} (hlam : 1 < lam) (hmu : 1 < mu)
    {g : ℝ → ℝ} (hg_dsi : Real.IsDiscreteScaleInvariant lam mu g)
    (hg_cont : ContinuousOn g (Set.Ioi 0)) :
    Filter.Tendsto (fun x : ℝ ↦ 1 + g x) (𝓝[>] 0) (𝓝 1) := by
  simpa only [add_zero] using
    tendsto_const_nhds.add (dsi_tendsto_zero_critical hlam hmu hg_dsi hg_cont)

end DiscreteScaleInvarianceAndFourierModes

end Papers.arxiv_2503_23386
