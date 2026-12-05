module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrew Qing He, Wei Cai, "Learning Neural Pushforward Samplers for Distributions from
Fokker-Planck Equations by Weak Adversarial Training", arXiv:2509.14575,
https://arxiv.org/abs/2509.14575. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2509_14575.SteadyOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Dependent Fokker–Planck Equations, Weak Formulation, and Temporal Plane Waves

This module formalizes the time-dependent Fokker–Planck initial value problem on `[0, T] × ℝⁿ`,
its space-time weak formulation via Lebesgue differentiation under the integral sign and spatial
integration by parts, the Brownian `√t`-scaled pushforward parametrization enforcing initial
condition `ρ(0, ·) = ρ₀`, space-time sinusoidal plane-wave test functions and their explicit
partial derivatives, and the three-term Monte Carlo residual and population minimax loss
functionals from Section 2.3 of He and Cai (`arXiv:2509.14575`).

## Main declarations

- `Papers.arxiv_2509_14575.timeFpeStrongOp`, `Papers.arxiv_2509_14575.timeFpeWeakOp`:
  strong time-dependent Fokker–Planck operator and spatial weak operator `ℒ f(t, ·)`.
- `Papers.arxiv_2509_14575.IsTimeFPEStrongSolution`,
  `Papers.arxiv_2509_14575.IsTimeFPEWeakMeasureSolution`: classical differentiable PDE solution
  on `[0, T] × ℝⁿ` (`T > 0`) with initial condition `ρ(0, ·) = ρ₀` and integrability-guarded
  measure-valued weak solution identity
  `E_{μ_T}[f(T, ·)] - E_{μ₀}[f(0, ·)] - ∫₀^T E_{μ_t}[∂_t f - ℒ f] dt = 0`.
- `Papers.arxiv_2509_14575.timeSpaceWeakDuality_of_strong`: space-time integration-by-parts and
  dominated-differentiation theorem showing every strong probability-density solution induces a
  weak measure solution.
- `Papers.arxiv_2509_14575.brownianScaledPushforward`,
  `Papers.arxiv_2509_14575.brownianScaledPushforward_zero`,
  `Papers.arxiv_2509_14575.map_brownianScaledPushforward_zero`: the Brownian-scaled pushforward
  map `F_ϑ(t, x₀, r) = x₀ + √t F̃_ϑ(t, r)` and exact initial-distribution enforcement at `t = 0`.
- `Papers.arxiv_2509_14575.TemporalPlaneWaveParam`,
  `Papers.arxiv_2509_14575.temporalSinPlaneWave`,
  `Papers.arxiv_2509_14575.temporalSinPlaneWaveFamily`: space-time sinusoidal test functions
  `f(t, x) = sin(w · x + κ t + β)` and their exact derivatives `∂_t f`, `∂_{x_i} f`,
  `∂_{x_i} ∂_{x_j} f`, `ℒ f`, and `∂_t f - ℒ f`.
- `Papers.arxiv_2509_14575.terminalEmpiricalMean`,
  `Papers.arxiv_2509_14575.initialEmpiricalMean`,
  `Papers.arxiv_2509_14575.interiorEmpiricalMean`,
  `Papers.arxiv_2509_14575.interiorEmpiricalMean_eq_closedForm`,
  `Papers.arxiv_2509_14575.timeResidual`, `Papers.arxiv_2509_14575.timeTotalLoss`,
  `Papers.arxiv_2509_14575.timeTotalLoss_nonneg`,
  `Papers.arxiv_2509_14575.timeTotalLoss_eq_zero_iff`,
  `Papers.arxiv_2509_14575.timePopulationWeakResidual`,
  `Papers.arxiv_2509_14575.timePopulationWeakLoss`,
  `Papers.arxiv_2509_14575.timePopulationWeakLoss_nonneg`,
  `Papers.arxiv_2509_14575.worstCaseTimePopulationWeakLoss`,
  `Papers.arxiv_2509_14575.worstCaseTimePopulationWeakLoss_eq_zero_iff`,
  `Papers.arxiv_2509_14575.isMinOn_worstCaseTimePopulationWeakLoss_of_weakSolution`:
  the three-term Monte Carlo discretization, closed-form AD-free interior evaluation, empirical
  squared loss, and `ℝ≥0∞` population minimax optimality.

## Source correspondence

From `main.tex` (Section 2.3):
- Eq. (10): `timeFpeStrongOp`, `IsTimeFPEStrongSolution`.
- Eqs. (11)–(12): `timeFpeWeakOp`, `IsTimeFPEWeakMeasureSolution`,
  `timeSpaceWeakDuality_of_strong`.
- Section 2.3.2, Eq. (13): `brownianScaledPushforward`, `brownianScaledPushforward_zero`,
  `map_brownianScaledPushforward_zero`.
- Section 2.3.3, Eqs. (14)–(17): `TemporalPlaneWaveParam`, `temporalSinPlaneWave`,
  `deriv_temporalSinPlaneWave_time`, `coordPartial_temporalSinPlaneWave`,
  `coordPartial_coordPartial_temporalSinPlaneWave`, `timeFpeWeakOp_temporalSinPlaneWave`,
  `timeMinusWeakOp_temporalSinPlaneWave`.
- Section 2.3.4, Eqs. (18)–(23): `terminalEmpiricalMean`, `initialEmpiricalMean`,
  `interiorEmpiricalMean`, `interiorEmpiricalMean_eq_closedForm`, `timeResidual`, `timeTotalLoss`,
  `timeTotalLoss_nonneg`, `timeTotalLoss_eq_zero_iff`, `timePopulationWeakResidual`,
  `timePopulationWeakLoss`, `timePopulationWeakLoss_nonneg`, `worstCaseTimePopulationWeakLoss`,
  `worstCaseTimePopulationWeakLoss_eq_zero_iff`,
  `isMinOn_worstCaseTimePopulationWeakLoss_of_weakSolution`.

## Formalization Notes

See `README.md#formalization-notes` (Entry 2): with the sign convention
`ℒ f = -(1/2) ∑ a_{ij} ∂_i ∂_j f - ∑ b_i ∂_i f` (so `∫ ρ ℒ f = ∫ (ℒ† ρ) f`), integrating
`∂_t ρ + ℒ† ρ = 0` by parts yields `E_T[f] - E_0[f] - ∫₀^T E_t[∂_t f - ℒ f] dt = 0` rather than
`∂_t f + ℒ f` as written in Eq. (11) and Eq. (20) (witnessed on a
strictly elliptic smooth Ornstein–Uhlenbeck evolution and sinusoidal plane wave in
`TimeBenchmarks.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14575

open ProbabilityTheory MeasureTheory Matrix intervalIntegral
open scoped BigOperators ENNReal

/-! ### Time-Dependent Fokker–Planck Operators and Space-Time Weak Formulation -/

section TimeDependentOperators

variable {n : ℕ}

/-- Spatial weak operator `ℒ f(t, ·)(x)` for time-dependent coefficients `b(t, x)` and `a(t, x)`. -/
noncomputable def timeFpeWeakOp (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  fpeWeakOp (b t) (a t) (f t) x

lemma timeFpeWeakOp_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) :
    timeFpeWeakOp b a f = fun t x ↦ fpeWeakOp (b t) (a t) (f t) x := rfl

@[simp, grind =]
lemma timeFpeWeakOp_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    timeFpeWeakOp b a f t x = fpeWeakOp (b t) (a t) (f t) x := rfl

/-- Strong time-dependent Fokker–Planck residual operator at `(t, x)`:
`∂_t ρ(t, x) - (1/2) ∑_{i,j} ∂_{x_i} ∂_{x_j}(a_{ij}(t, x) ρ(t, x)) +
  ∑_i ∂_{x_i}(b_i(t, x) ρ(t, x))`. -/
noncomputable def timeFpeStrongOp (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s ↦ ρ s x) t + fpeStrongOp (b t) (a t) (ρ t) x

lemma timeFpeStrongOp_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ → (Fin n → ℝ) → ℝ) :
    timeFpeStrongOp b a ρ = fun t x ↦ deriv (fun s ↦ ρ s x) t + fpeStrongOp (b t) (a t) (ρ t) x :=
  rfl

@[simp, grind =]
lemma timeFpeStrongOp_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ρ : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    timeFpeStrongOp b a ρ t x = deriv (fun s ↦ ρ s x) t + fpeStrongOp (b t) (a t) (ρ t) x := rfl

/-- Classical differentiable solution predicate for the time-dependent Fokker–Planck initial value
problem on `[0, T] × ℝⁿ` (`0 < T`) with initial density `ρ₀`: `ρ(t, ·)` is a probability density
on `[0, T]`, `ρ(0, ·) = ρ₀`, `s ↦ ρ(s, x)` is differentiable on `(0, T)` and continuous on
`[0, T]`, all spatial drift/diffusion fluxes are differentiable on `[0, T] × ℝⁿ`, and
`timeFpeStrongOp b a ρ t x = 0` on `(0, T) × ℝⁿ`. -/
def IsTimeFPEStrongSolution (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (ρ₀ : (Fin n → ℝ) → ℝ) (ρ : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  0 < T ∧
    (∀ t ∈ Set.Icc 0 T, IsProbabilityDensity (ρ t)) ∧
    (∀ x, ρ 0 x = ρ₀ x) ∧
    (∀ x, ContinuousOn (fun s ↦ ρ s x) (Set.Icc 0 T)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i, Differentiable ℝ (fun x ↦ b t x i * ρ t x)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j, Differentiable ℝ (fun x ↦ a t x i j * ρ t x)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ i j,
      Differentiable ℝ (coordPartial j (fun y ↦ a t y i j * ρ t y))) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x, timeFpeStrongOp b a ρ t x = 0

@[simp, grind =]
lemma isTimeFPEStrongSolution_iff (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (ρ₀ : (Fin n → ℝ) → ℝ) (ρ : ℝ → (Fin n → ℝ) → ℝ) :
    IsTimeFPEStrongSolution b a T ρ₀ ρ ↔
      0 < T ∧
        (∀ t ∈ Set.Icc 0 T, IsProbabilityDensity (ρ t)) ∧
        (∀ x, ρ 0 x = ρ₀ x) ∧
        (∀ x, ContinuousOn (fun s ↦ ρ s x) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ i, Differentiable ℝ (fun x ↦ b t x i * ρ t x)) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ i j, Differentiable ℝ (fun x ↦ a t x i j * ρ t x)) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ i j,
          Differentiable ℝ (coordPartial j (fun y ↦ a t y i j * ρ t y))) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ x, timeFpeStrongOp b a ρ t x = 0 := Iff.rfl

/-- Measure-valued weak formulation of the time-dependent Fokker–Planck IVP on `[0, T]` (`0 < T`)
against a class `ℱ` of space-time test functions `f : ℝ → (Fin n → ℝ) → ℝ`: all terminal, initial,
interior spatial, and `[0, T]` interval integrals are well-defined and
`∫ f(T, ·) dμ(T) - ∫ f(0, ·) dμ₀ - ∫₀^T (∫ (∂_t f - ℒ f) dμ(t)) dt = 0`. -/
def IsTimeFPEWeakMeasureSolution (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (ℱ : Set (ℝ → (Fin n → ℝ) → ℝ))
    (μ : ℝ → Measure (Fin n → ℝ)) : Prop :=
  0 < T ∧
    (∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (μ t)) ∧
    μ 0 = μ₀ ∧
    ∀ f ∈ ℱ,
      Integrable (f T) (μ T) ∧
      Integrable (f 0) μ₀ ∧
      (∀ t ∈ Set.Ioo 0 T,
        Integrable (fun x ↦ deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) (μ t)) ∧
      IntervalIntegrable
        (fun t ↦ ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t))
        volume 0 T ∧
      (∫ x, f T x ∂(μ T)) - (∫ x, f 0 x ∂μ₀) -
        ∫ t in (0 : ℝ)..T,
          (∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t)) = 0

@[simp, grind =]
lemma isTimeFPEWeakMeasureSolution_iff (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (ℱ : Set (ℝ → (Fin n → ℝ) → ℝ))
    (μ : ℝ → Measure (Fin n → ℝ)) :
    IsTimeFPEWeakMeasureSolution b a T μ₀ ℱ μ ↔
      0 < T ∧
        (∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (μ t)) ∧
        μ 0 = μ₀ ∧
        ∀ f ∈ ℱ,
          Integrable (f T) (μ T) ∧
          Integrable (f 0) μ₀ ∧
          (∀ t ∈ Set.Ioo 0 T,
            Integrable (fun x ↦ deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) (μ t)) ∧
          IntervalIntegrable
            (fun t ↦ ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t))
            volume 0 T ∧
          (∫ x, f T x ∂(μ T)) - (∫ x, f 0 x ∂μ₀) -
            ∫ t in (0 : ℝ)..T,
              (∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t)) = 0 := Iff.rfl

/-- Antitonicity of `IsTimeFPEWeakMeasureSolution` under shrinking `ℱ`. -/
theorem IsTimeFPEWeakMeasureSolution.mono {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {μ₀ : Measure (Fin n → ℝ)} {ℱ₁ ℱ₂ : Set (ℝ → (Fin n → ℝ) → ℝ)}
    {μ : ℝ → Measure (Fin n → ℝ)}
    (h : IsTimeFPEWeakMeasureSolution b a T μ₀ ℱ₂ μ) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsTimeFPEWeakMeasureSolution b a T μ₀ ℱ₁ μ :=
  ⟨h.1, h.2.1, h.2.2.1, fun f hf ↦ h.2.2.2 f (hsub hf)⟩

/-- Space-time integration-by-parts and dominated-differentiation duality: every classical
solution `ρ` of `IsTimeFPEStrongSolution b a T ρ₀ ρ` satisfying uniform `L¹(ℝⁿ)` domination of
`ρ(t, x) f(t, x)` on `[0, T]` and local `L¹(ℝⁿ)` domination of `∂_t(ρ f)` on `(0, T)` induces a
measure-valued weak solution `μ(t) = ρ(t, ·) dx`. -/
theorem timeSpaceWeakDuality_of_strong
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ) (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} {ρ₀ : (Fin n → ℝ) → ℝ} {ρ : ℝ → (Fin n → ℝ) → ℝ}
    {ℱ : Set (ℝ → (Fin n → ℝ) → ℝ)}
    (hρ_meas : ∀ t ∈ Set.Icc 0 T, Measurable (ρ t))
    (hρ_sol : IsTimeFPEStrongSolution b a T ρ₀ ρ)
    (hℱ : ∀ f ∈ ℱ,
      (∀ t ∈ Set.Icc 0 T, Measurable (f t)) ∧
      (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (f t)) ∧
      (∀ x, ContinuousOn (fun s ↦ f s x) (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ f s x) t) ∧
      (∃ B₀ : (Fin n → ℝ) → ℝ, Integrable B₀ volume ∧
        ∀ t ∈ Set.Icc 0 T, ∀ x, ‖ρ t x * f t x‖ ≤ B₀ x) ∧
      (∀ t₀ ∈ Set.Ioo 0 T, ∃ δ > 0, ∃ B₁ : (Fin n → ℝ) → ℝ, Integrable B₁ volume ∧
        Metric.ball t₀ δ ⊆ Set.Ioo 0 T ∧
        ∀ t ∈ Metric.ball t₀ δ, ∀ x,
          ‖deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t‖ ≤ B₁ x) ∧
      (∀ t ∈ Set.Ioo 0 T, Integrable (fun x ↦ ρ t x * deriv (fun s ↦ f s x) t) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, Integrable (fun x ↦ deriv (fun s ↦ ρ s x) t * f t x) volume) ∧
      IntervalIntegrable
        (fun t ↦ ∫ x, (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t))
        volume 0 T ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i, Integrable (fun x ↦ (b t x i * ρ t x) * f t x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i,
        Integrable (fun x ↦ coordPartial i (fun y ↦ b t y i * ρ t y) x * f t x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i,
        Integrable (fun x ↦ (b t x i * ρ t x) * coordPartial i (f t) x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j,
        Integrable (fun x ↦ (a t x i j * ρ t x) * coordPartial i (f t) x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
        (fun x ↦ coordPartial j (fun y ↦ a t y i j * ρ t y) x * f t x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
        (fun x ↦ coordPartial i (coordPartial j (fun y ↦ a t y i j * ρ t y)) x * f t x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
        (fun x ↦ coordPartial j (fun y ↦ a t y i j * ρ t y) x * coordPartial i (f t) x) volume) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ i j, Integrable
        (fun x ↦ (a t x i j * ρ t x) * coordPartial j (coordPartial i (f t)) x) volume)) :
    IsTimeFPEWeakMeasureSolution b a T
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) ℱ
      (fun t ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))) := by
  obtain ⟨hT_pos, hρ_pdf, hρ_init, hρ_cont, hρ_tdiff, hdiff_b, hdiff_a, hdiff_da, hρ_pde⟩ := hρ_sol
  have hT_nn : 0 ≤ T := hT_pos.le
  refine ⟨hT_pos, fun t ht ↦ isProbabilityMeasure_withDensity_of_isProbabilityDensity (hρ_pdf t ht),
    ?_, ?_⟩
  · have hρ0 : (fun x ↦ ENNReal.ofReal (ρ 0 x)) = fun x ↦ ENNReal.ofReal (ρ₀ x) :=
      funext fun x ↦ congrArg ENNReal.ofReal (hρ_init x)
    exact congrArg volume.withDensity hρ0
  · intro f hf
    obtain ⟨hf_meas, hf2, hf_cont, hf_tdiff, ⟨B₀, hB₀_int, hB₀_bd⟩, hloc_B₁,
      hint_dtf, hint_dtρ, hint_ivl_rhs,
      hbf, hdbf, hbdf, haf, hdaf, hddaf, hdadf, haddf⟩ := hℱ f hf
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT_nn, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_nn⟩
    have hint_ρf : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ ρ t x * f t x) volume := fun t ht ↦
      hB₀_int.mono' (((hρ_meas t ht).mul (hf_meas t ht)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ hB₀_bd t ht x)
    have hmeas_ρ0 : Measurable ρ₀ := by
      have h0eq : ρ₀ = ρ 0 := funext fun x ↦ (hρ_init x).symm
      rw [h0eq]; exact hρ_meas 0 h0_mem
    have hint_T : Integrable (f T)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ T x))) := by
      rw [integrable_withDensity_iff (Measurable.ennreal_ofReal (hρ_meas T hT_mem))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hint_ρf T hT_mem).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal ((hρ_pdf T hT_mem).1 x), mul_comm]
    have hint_0 : Integrable (f 0)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) := by
      rw [integrable_withDensity_iff (Measurable.ennreal_ofReal hmeas_ρ0)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (hint_ρf 0 h0_mem).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← hρ_init x, ENNReal.toReal_ofReal ((hρ_pdf 0 h0_mem).1 x), mul_comm]
    have h_end_T : ∫ x, f T x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ T x))) =
        ∫ x, ρ T x * f T x := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (hρ_meas T hT_mem))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal ((hρ_pdf T hT_mem).1 x), smul_eq_mul]
    have h_end_0 : ∫ x, f 0 x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x))) =
        ∫ x, ρ 0 x * f 0 x := by
      rw [integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal hmeas_ρ0)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← hρ_init x, ENNReal.toReal_ofReal ((hρ_pdf 0 h0_mem).1 x), smul_eq_mul]
    have hint_wf : ∀ t ∈ Set.Ioo 0 T,
        Integrable (fun x ↦ ρ t x * timeFpeWeakOp b a f t x) volume := by
      intro t ht
      have hcomm := coordPartial_comm_of_contDiff (hf2 t ht)
      have hlhs_a : ∀ i j : Fin n,
          Integrable (fun x ↦ ρ t x * (a t x i j * coordPartial i (coordPartial j (f t)) x))
            volume := fun i j ↦
        (haddf t ht i j).congr (ae_of_all _ fun x ↦ by dsimp only; rw [hcomm i j x]; ring)
      have hlhs_b : ∀ i : Fin n,
          Integrable (fun x ↦ -(ρ t x * (b t x i * coordPartial i (f t) x))) volume := fun i ↦
        (hbdf t ht i).neg.congr (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)
      have hrew : (fun x ↦ ρ t x * timeFpeWeakOp b a f t x) =
          fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
              ρ t x * (a t x i j * coordPartial i (coordPartial j (f t)) x) +
            ∑ i : Fin n, -(ρ t x * (b t x i * coordPartial i (f t) x)) := funext fun x ↦ by
        rw [timeFpeWeakOp_apply, fpeWeakOp_apply]
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      rw [hrew]
      exact ((integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hlhs_a i j).const_mul _).add
        (integrable_finsetSum _ fun i _ ↦ hlhs_b i)
    have hint_inner_meas : ∀ t ∈ Set.Ioo 0 T,
        Integrable (fun x ↦ deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)
          (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))) := by
      intro t ht
      have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      rw [integrable_withDensity_iff (Measurable.ennreal_ofReal (hρ_meas t ht_cc))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((hint_dtf t ht).sub (hint_wf t ht)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [ENNReal.toReal_ofReal ((hρ_pdf t ht_cc).1 x)]
      ring
    have h_inner : ∀ t ∈ Set.Ioo 0 T,
        ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)
            ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))) =
          ∫ x, (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t) := by
      intro t ht
      have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
      rw [integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal (hρ_meas t ht_cc))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hrew : (fun x ↦ (ENNReal.ofReal (ρ t x)).toReal •
            (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)) =
          fun x ↦ ρ t x * deriv (fun s ↦ f s x) t - ρ t x * timeFpeWeakOp b a f t x :=
        funext fun x ↦ by
          rw [ENNReal.toReal_ofReal ((hρ_pdf t ht_cc).1 x), smul_eq_mul, mul_sub]
      rw [hrew, integral_sub (hint_dtf t ht) (hint_wf t ht)]
      have hibp := integral_mul_fpeWeakOp_eq_integral_fpeStrongOp_mul (b t) (a t)
        (hf2 t ht) (hdiff_b t ht) (hdiff_a t ht) (hdiff_da t ht)
        (hbf t ht) (hdbf t ht) (hbdf t ht) (haf t ht) (hdaf t ht)
        (hddaf t ht) (hdadf t ht) (haddf t ht)
      change (∫ x, ρ t x * deriv (fun s ↦ f s x) t) - ∫ x, ρ t x * fpeWeakOp (b t) (a t) (f t) x =
        ∫ x, deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t
      rw [hibp, integral_add (hint_dtρ t ht) (hint_dtf t ht)]
      have hstrong : ∫ x, fpeStrongOp (b t) (a t) (ρ t) x * f t x =
          -∫ x, deriv (fun s ↦ ρ s x) t * f t x := by
        have hzero : (fun x ↦ fpeStrongOp (b t) (a t) (ρ t) x * f t x) =
            fun x ↦ -(deriv (fun s ↦ ρ s x) t * f t x) := funext fun x ↦ by
          have hpde := hρ_pde t ht x
          rw [timeFpeStrongOp_apply] at hpde
          have heq : fpeStrongOp (b t) (a t) (ρ t) x = -deriv (fun s ↦ ρ s x) t := by linarith
          rw [heq]; ring
        rw [hzero, MeasureTheory.integral_neg]
      rw [hstrong]
      ring
    -- Continuity of `t ↦ ∫ x, ρ t x * f t x` on `[0, T]` via `continuousOn_of_dominated`
    have hG_cont : ContinuousOn (fun t ↦ ∫ x, ρ t x * f t x) (Set.Icc 0 T) :=
      continuousOn_of_dominated
        (fun t ht ↦ ((hρ_meas t ht).mul (hf_meas t ht)).aestronglyMeasurable)
        (fun t ht ↦ ae_of_all _ fun x ↦ hB₀_bd t ht x)
        hB₀_int
        (ae_of_all _ fun x ↦ (hρ_cont x).mul (hf_cont x))
    -- Interior derivative of `t ↦ ∫ x, ρ t x * f t x` on `(0, T)` via dominated differentiation
    have hG_deriv : ∀ t₀ ∈ Set.Ioo 0 T,
        HasDerivAt (fun t ↦ ∫ x, ρ t x * f t x)
          (∫ x, (deriv (fun s ↦ ρ s x) t₀ * f t₀ x + ρ t₀ x * deriv (fun s ↦ f s x) t₀)) t₀ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ_pos, B₁, hB₁_int, hball_sub, hB₁_bd⟩ := hloc_B₁ t₀ ht₀
      have hs_nhds : Metric.ball t₀ δ ∈ nhds t₀ := Metric.ball_mem_nhds t₀ hδ_pos
      have hmeas_ev : ∀ᶠ t in nhds t₀,
          AEStronglyMeasurable (fun x ↦ ρ t x * f t x) volume := by
        filter_upwards [hs_nhds] with t ht_ball
        have ht_cc := Set.Ioo_subset_Icc_self (hball_sub ht_ball)
        exact ((hρ_meas t ht_cc).mul (hf_meas t ht_cc)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable
          (fun x ↦ deriv (fun s ↦ ρ s x) t₀ * f t₀ x + ρ t₀ x * deriv (fun s ↦ f s x) t₀)
          volume :=
        ((hint_dtρ t₀ ht₀).add (hint_dtf t₀ ht₀)).aestronglyMeasurable
      have hpt_deriv : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ δ,
          HasDerivAt (fun s ↦ ρ s x * f s x)
            (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t) t :=
        ae_of_all _ fun x t ht_ball ↦ by
          have ht_oo := hball_sub ht_ball
          exact (hρ_tdiff t ht_oo x).hasDerivAt.mul (hf_tdiff t ht_oo x).hasDerivAt
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hmeas_ev
        (hint_ρf t₀ (Set.Ioo_subset_Icc_self ht₀)) hF'_meas
        (ae_of_all _ fun x t ht_ball ↦ hB₁_bd t ht_ball x) hB₁_int hpt_deriv).2
    -- Almost-everywhere equality of the two interval integrands on `uIoc 0 T = Ioc 0 T`
    have hae_ivl :
        (fun t ↦ ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)
            ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))))
          =ᵐ[volume.restrict (Set.uIoc 0 T)]
          fun t ↦ ∫ x, (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t) := by
      change ∀ᵐ t ∂(volume.restrict (Set.uIoc 0 T)), _ = _
      rw [Set.uIoc_of_le hT_nn, ae_restrict_iff' measurableSet_Ioc]
      have hT_null : ∀ᵐ t ∂volume, t ≠ T := by
        rw [ae_iff]; simp
      filter_upwards [hT_null] with t ht_ne ht_ioc
      exact h_inner t ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 ht_ne⟩
    have hint_ivl_lhs : IntervalIntegrable
        (fun t ↦ ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)
          ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))))
        volume 0 T :=
      hint_ivl_rhs.congr_ae (Filter.EventuallyEq.symm hae_ivl)
    have h_ivl_eq :
        (∫ t in (0 : ℝ)..T, ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x)
            ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ρ t x)))) =
          ∫ t in (0 : ℝ)..T,
            ∫ x, (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t) :=
      intervalIntegral.integral_congr_ae_restrict hae_ivl
    have h_ftc :
        (∫ t in (0 : ℝ)..T,
            ∫ x, (deriv (fun s ↦ ρ s x) t * f t x + ρ t x * deriv (fun s ↦ f s x) t)) =
          (∫ x, ρ T x * f T x) - ∫ x, ρ 0 x * f 0 x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT_nn hG_cont hG_deriv hint_ivl_rhs
    refine ⟨hint_T, hint_0, hint_inner_meas, hint_ivl_lhs, ?_⟩
    rw [h_end_T, h_end_0, h_ivl_eq, h_ftc]
    ring

end TimeDependentOperators

/-! ### Brownian-Scaled Time-Parameterized Pushforward Map -/

section BrownianPushforward

variable {d n : ℕ}

/-- Brownian-scaled time-parameterized pushforward map:
`F_ϑ(t, x₀, r) = x₀ + √t · F̃_ϑ(t, r)`. -/
noncomputable def brownianScaledPushforward (F_tilde : ℝ → (Fin d → ℝ) → Fin n → ℝ)
    (t : ℝ) (x₀ : Fin n → ℝ) (r : Fin d → ℝ) : Fin n → ℝ :=
  x₀ + Real.sqrt t • F_tilde t r

lemma brownianScaledPushforward_def (F_tilde : ℝ → (Fin d → ℝ) → Fin n → ℝ) :
    brownianScaledPushforward F_tilde = fun t x₀ r ↦ x₀ + Real.sqrt t • F_tilde t r := rfl

@[simp, grind =]
lemma brownianScaledPushforward_apply (F_tilde : ℝ → (Fin d → ℝ) → Fin n → ℝ)
    (t : ℝ) (x₀ : Fin n → ℝ) (r : Fin d → ℝ) :
    brownianScaledPushforward F_tilde t x₀ r = x₀ + Real.sqrt t • F_tilde t r := rfl

/-- Exact initial condition enforcement at `t = 0`: `F_ϑ(0, x₀, r) = x₀`. -/
theorem brownianScaledPushforward_zero (F_tilde : ℝ → (Fin d → ℝ) → Fin n → ℝ)
    (x₀ : Fin n → ℝ) (r : Fin d → ℝ) :
    brownianScaledPushforward F_tilde 0 x₀ r = x₀ := by
  simp [brownianScaledPushforward]

/-- At `t = 0`, the pushforward of any product law `μ₀ ⊗ μ_base` under `brownianScaledPushforward`
equals `μ₀` exactly, enforcing `ρ(0, ·) = ρ₀` by architecture. -/
theorem map_brownianScaledPushforward_zero
    (μ₀ : Measure (Fin n → ℝ)) (μ_base : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ_base]
    (F_tilde : ℝ → (Fin d → ℝ) → Fin n → ℝ) :
    (μ₀.prod μ_base).map (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
        brownianScaledPushforward F_tilde 0 p.1 p.2) = μ₀ := by
  have hfun : (fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
      brownianScaledPushforward F_tilde 0 p.1 p.2) = Prod.fst :=
    funext fun p ↦ brownianScaledPushforward_zero F_tilde p.1 p.2
  rw [hfun, Measure.map_fst_prod]
  simp

end BrownianPushforward

/-! ### Space-Time Plane-Wave Test Functions and Explicit Derivatives -/

section TemporalPlaneWaves

variable {n : ℕ}

/-- Parameters `(w, κ, β) ∈ ℝⁿ × ℝ × ℝ` for a temporal sinusoidal plane-wave test function
`f(t, x) = sin(w · x + κ t + β)`. -/
@[ext]
structure TemporalPlaneWaveParam (n : ℕ) where
  /-- Spatial wavevector `w ∈ ℝⁿ`. -/
  weight : Fin n → ℝ
  /-- Temporal frequency `κ ∈ ℝ`. -/
  freq : ℝ
  /-- Phase bias `β ∈ ℝ`. -/
  bias : ℝ

/-- Space-time sinusoidal plane-wave test function `f(t, x) = sin(w · x + κ t + β)`. -/
noncomputable def temporalSinPlaneWave (η : TemporalPlaneWaveParam n) (t : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.sin (dotProduct η.weight x + η.freq * t + η.bias)

lemma temporalSinPlaneWave_def (η : TemporalPlaneWaveParam n) :
    temporalSinPlaneWave η = fun t x ↦ Real.sin (dotProduct η.weight x + η.freq * t + η.bias) := rfl

@[simp, grind =]
lemma temporalSinPlaneWave_apply (η : TemporalPlaneWaveParam n) (t : ℝ) (x : Fin n → ℝ) :
    temporalSinPlaneWave η t x = Real.sin (dotProduct η.weight x + η.freq * t + η.bias) := rfl

/-- Family of all space-time sinusoidal plane-wave test functions on `ℝ × (Fin n → ℝ)`. -/
def temporalSinPlaneWaveFamily (n : ℕ) : Set (ℝ → (Fin n → ℝ) → ℝ) :=
  {f | ∃ η : TemporalPlaneWaveParam n, f = temporalSinPlaneWave η}

@[simp, grind =]
lemma mem_temporalSinPlaneWaveFamily_iff (f : ℝ → (Fin n → ℝ) → ℝ) :
    f ∈ temporalSinPlaneWaveFamily n ↔
      ∃ η : TemporalPlaneWaveParam n, f = temporalSinPlaneWave η := Iff.rfl

/-- Every `temporalSinPlaneWave η` belongs to `temporalSinPlaneWaveFamily n`. -/
lemma temporalSinPlaneWave_mem_family (η : TemporalPlaneWaveParam n) :
    temporalSinPlaneWave η ∈ temporalSinPlaneWaveFamily n := ⟨η, rfl⟩

/-- For fixed `t`, `temporalSinPlaneWave η t` is a shifted spatial sinusoidal plane wave. -/
lemma temporalSinPlaneWave_eq_sinPlaneWave (η : TemporalPlaneWaveParam n) (t : ℝ) :
    temporalSinPlaneWave η t = sinPlaneWave η.weight (η.freq * t + η.bias) := by
  ext x; simp [add_assoc]

/-- Explicit time derivative of `temporalSinPlaneWave`:
`∂_t f(t, x) = κ cos(w · x + κ t + β)`. -/
theorem deriv_temporalSinPlaneWave_time (η : TemporalPlaneWaveParam n) (t : ℝ)
    (x : Fin n → ℝ) :
    deriv (fun s ↦ temporalSinPlaneWave η s x) t =
      η.freq * Real.cos (dotProduct η.weight x + η.freq * t + η.bias) := by
  have hphase : HasDerivAt (fun s : ℝ ↦ dotProduct η.weight x + η.freq * s + η.bias)
      η.freq t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ η.freq * s) η.freq t := by
      simpa using (hasDerivAt_id t).const_mul η.freq
    have h2 := ((h1.const_add (dotProduct η.weight x)).add_const η.bias).congr_deriv (by ring)
    simpa only [add_assoc] using h2
  have hsin := (Real.hasDerivAt_sin (dotProduct η.weight x + η.freq * t + η.bias)).comp t hphase
  have hfun : (fun s ↦ temporalSinPlaneWave η s x) =
      Real.sin ∘ (fun s ↦ dotProduct η.weight x + η.freq * s + η.bias) := rfl
  rw [hfun, hsin.deriv, mul_comm]

/-- Explicit first spatial derivative of `temporalSinPlaneWave`:
`∂_{x_i} f(t, x) = w_i cos(w · x + κ t + β)`. -/
theorem coordPartial_temporalSinPlaneWave (η : TemporalPlaneWaveParam n) (i : Fin n)
    (t : ℝ) (x : Fin n → ℝ) :
    coordPartial i (temporalSinPlaneWave η t) x =
      η.weight i * Real.cos (dotProduct η.weight x + η.freq * t + η.bias) := by
  rw [temporalSinPlaneWave_eq_sinPlaneWave]
  change coordPartial i (planeWave Real.sin η.weight (η.freq * t + η.bias)) x = _
  rw [coordPartial_planeWave _ _ i x Real.differentiableAt_sin, Real.deriv_sin, add_assoc]

/-- Explicit second spatial derivative of `temporalSinPlaneWave`:
`∂_{x_i} ∂_{x_j} f(t, x) = -w_i w_j sin(w · x + κ t + β)`. -/
theorem coordPartial_coordPartial_temporalSinPlaneWave (η : TemporalPlaneWaveParam n)
    (i j : Fin n) (t : ℝ) (x : Fin n → ℝ) :
    coordPartial i (coordPartial j (temporalSinPlaneWave η t)) x =
      -(η.weight i * η.weight j) * Real.sin (dotProduct η.weight x + η.freq * t + η.bias) := by
  rw [temporalSinPlaneWave_eq_sinPlaneWave]
  change coordPartial i (coordPartial j (planeWave Real.sin η.weight (η.freq * t + η.bias))) x = _
  have hd2 : deriv (deriv Real.sin) = fun u ↦ -Real.sin u := by
    rw [Real.deriv_sin]; exact funext fun u ↦ (Real.hasDerivAt_cos u).deriv
  rw [coordPartial_coordPartial_planeWave _ _ i j x Real.differentiable_sin
    (Real.deriv_sin ▸ Real.differentiableAt_cos), hd2, add_assoc]
  ring

/-- Closed-form evaluation of `timeFpeWeakOp` on `temporalSinPlaneWave` without automatic
differentiation. -/
theorem timeFpeWeakOp_temporalSinPlaneWave (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (η : TemporalPlaneWaveParam n) (t : ℝ) (x : Fin n → ℝ) :
    timeFpeWeakOp b a (temporalSinPlaneWave η) t x =
      -(∑ i : Fin n, b t x i * η.weight i) *
          Real.cos (dotProduct η.weight x + η.freq * t + η.bias) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a t x i j * η.weight i * η.weight j) *
          Real.sin (dotProduct η.weight x + η.freq * t + η.bias) := by
  rw [timeFpeWeakOp_apply, temporalSinPlaneWave_eq_sinPlaneWave, fpeWeakOp_sinPlaneWave]
  have hphase : dotProduct η.weight x + (η.freq * t + η.bias) =
      dotProduct η.weight x + η.freq * t + η.bias := by ring
  rw [hphase]

/-- Closed-form space-time weak integrand `∂_t f - ℒ f` for a temporal sinusoidal plane-wave
test function without automatic differentiation. -/
theorem timeMinusWeakOp_temporalSinPlaneWave (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (η : TemporalPlaneWaveParam n) (t : ℝ) (x : Fin n → ℝ) :
    deriv (fun s ↦ temporalSinPlaneWave η s x) t -
        timeFpeWeakOp b a (temporalSinPlaneWave η) t x =
      (η.freq + ∑ i : Fin n, b t x i * η.weight i) *
          Real.cos (dotProduct η.weight x + η.freq * t + η.bias) -
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, a t x i j * η.weight i * η.weight j) *
          Real.sin (dotProduct η.weight x + η.freq * t + η.bias) := by
  rw [deriv_temporalSinPlaneWave_time, timeFpeWeakOp_temporalSinPlaneWave]
  ring

end TemporalPlaneWaves

/-! ### Three-Term Monte Carlo Discretization and Time-Dependent Adversarial Loss -/

section TimeDependentLoss

variable {d n : ℕ}

/-- Terminal empirical mean at `t = T`:
`Ê_T^{(k)} = (1 / M_T) ∑_{m=1}^{M_T} f^{(k)}(T, F_ϑ(T, x₀, r))`. -/
noncomputable def terminalEmpiricalMean {M_T : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ) (T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) : ℝ :=
  (1 / (M_T : ℝ)) * ∑ m : Fin M_T, temporalSinPlaneWave η T (F T (x0T m) (rT m))

lemma terminalEmpiricalMean_def {M_T : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ) (T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ) :
    terminalEmpiricalMean F T x0T rT =
      fun η ↦ (1 / (M_T : ℝ)) * ∑ m : Fin M_T, temporalSinPlaneWave η T (F T (x0T m) (rT m)) := rfl

@[simp, grind =]
lemma terminalEmpiricalMean_apply {M_T : ℕ}
    (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ) (T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) :
    terminalEmpiricalMean F T x0T rT η =
      (1 / (M_T : ℝ)) * ∑ m : Fin M_T, temporalSinPlaneWave η T (F T (x0T m) (rT m)) := rfl

/-- Initial-condition empirical mean at `t = 0`:
`Ê_0^{(k)} = (1 / M_0) ∑_{m=1}^{M_0} f^{(k)}(0, x₀)`. -/
noncomputable def initialEmpiricalMean {M_0 : ℕ}
    (x00 : Fin M_0 → Fin n → ℝ) (η : TemporalPlaneWaveParam n) : ℝ :=
  (1 / (M_0 : ℝ)) * ∑ m : Fin M_0, temporalSinPlaneWave η 0 (x00 m)

lemma initialEmpiricalMean_def {M_0 : ℕ} (x00 : Fin M_0 → Fin n → ℝ) :
    initialEmpiricalMean x00 =
      fun η ↦ (1 / (M_0 : ℝ)) * ∑ m : Fin M_0, temporalSinPlaneWave η 0 (x00 m) := rfl

@[simp, grind =]
lemma initialEmpiricalMean_apply {M_0 : ℕ}
    (x00 : Fin M_0 → Fin n → ℝ) (η : TemporalPlaneWaveParam n) :
    initialEmpiricalMean x00 η =
      (1 / (M_0 : ℝ)) * ∑ m : Fin M_0, temporalSinPlaneWave η 0 (x00 m) := rfl

/-- Interior space-time empirical integral over `[ε, T]`:
`Ê^{(k)} = ((T - ε) / M) ∑_{m=1}^M [∂_t f^{(k)} - ℒ f^{(k)}](t_m, F_ϑ(t_m, x₀, r))`. -/
noncomputable def interiorEmpiricalMean (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ) (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) : ℝ :=
  ((T - ε) / (M : ℝ)) * ∑ m : Fin M,
    (deriv (fun s ↦ temporalSinPlaneWave η s (F (tSamples m) (x0 m) (r m))) (tSamples m) -
      timeFpeWeakOp b a (temporalSinPlaneWave η) (tSamples m) (F (tSamples m) (x0 m) (r m)))

lemma interiorEmpiricalMean_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ) (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ) :
    interiorEmpiricalMean b a F ε T tSamples x0 r = fun η ↦
      ((T - ε) / (M : ℝ)) * ∑ m : Fin M,
        (deriv (fun s ↦ temporalSinPlaneWave η s (F (tSamples m) (x0 m) (r m))) (tSamples m) -
          timeFpeWeakOp b a (temporalSinPlaneWave η) (tSamples m) (F (tSamples m) (x0 m) (r m))) :=
  rfl

@[simp, grind =]
lemma interiorEmpiricalMean_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ) (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) :
    interiorEmpiricalMean b a F ε T tSamples x0 r η =
      ((T - ε) / (M : ℝ)) * ∑ m : Fin M,
        (deriv (fun s ↦ temporalSinPlaneWave η s (F (tSamples m) (x0 m) (r m))) (tSamples m) -
          timeFpeWeakOp b a (temporalSinPlaneWave η) (tSamples m) (F (tSamples m) (x0 m) (r m))) :=
  rfl

/-- Explicit automatic-differentiation-free evaluation of `interiorEmpiricalMean` via the
closed-form trigonometric derivatives of `temporalSinPlaneWave`. -/
theorem interiorEmpiricalMean_eq_closedForm (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ) (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) :
    interiorEmpiricalMean b a F ε T tSamples x0 r η =
      ((T - ε) / (M : ℝ)) * ∑ m : Fin M,
        let xm := F (tSamples m) (x0 m) (r m)
        let phase := dotProduct η.weight xm + η.freq * tSamples m + η.bias
        ((η.freq + ∑ i : Fin n, b (tSamples m) xm i * η.weight i) * Real.cos phase -
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
            a (tSamples m) xm i j * η.weight i * η.weight j) * Real.sin phase) := by
  rw [interiorEmpiricalMean_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact timeMinusWeakOp_temporalSinPlaneWave b a η (tSamples m) (F (tSamples m) (x0 m) (r m))

/-- Three-term weak-form empirical residual for test function `η`:
`R^{(k)} = Ê_T^{(k)} - Ê_0^{(k)} - Ê^{(k)}`. -/
noncomputable def timeResidual (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) : ℝ :=
  terminalEmpiricalMean F T x0T rT η - initialEmpiricalMean x00 η -
    interiorEmpiricalMean b a F ε T tSamples x0 r η

lemma timeResidual_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ) :
    timeResidual b a F ε T x0T rT x00 tSamples x0 r = fun η ↦
      terminalEmpiricalMean F T x0T rT η - initialEmpiricalMean x00 η -
        interiorEmpiricalMean b a F ε T tSamples x0 r η := rfl

@[simp, grind =]
lemma timeResidual_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : TemporalPlaneWaveParam n) :
    timeResidual b a F ε T x0T rT x00 tSamples x0 r η =
      terminalEmpiricalMean F T x0T rT η - initialEmpiricalMean x00 η -
        interiorEmpiricalMean b a F ε T tSamples x0 r η := rfl

/-- Total time-dependent empirical adversarial loss across `K` space-time plane-wave test
functions: `ℒ_total = (1/K) ∑_{k=1}^K (R^{(k)})^2`. -/
noncomputable def timeTotalLoss (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M K : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : Fin K → TemporalPlaneWaveParam n) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    (timeResidual b a F ε T x0T rT x00 tSamples x0 r (η k)) ^ 2

lemma timeTotalLoss_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M K : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ) :
    timeTotalLoss b a F ε T x0T rT x00 tSamples x0 r = fun η : Fin K → TemporalPlaneWaveParam n ↦
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (timeResidual b a F ε T x0T rT x00 tSamples x0 r (η k)) ^ 2 := rfl

@[simp, grind =]
lemma timeTotalLoss_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M K : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : Fin K → TemporalPlaneWaveParam n) :
    timeTotalLoss b a F ε T x0T rT x00 tSamples x0 r η =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (timeResidual b a F ε T x0T rT x00 tSamples x0 r (η k)) ^ 2 := rfl

/-- The time-dependent empirical adversarial loss is always nonnegative. -/
theorem timeTotalLoss_nonneg (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M K : ℕ} (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : Fin K → TemporalPlaneWaveParam n) :
    0 ≤ timeTotalLoss b a F ε T x0T rT x00 tSamples x0 r η := by
  rw [timeTotalLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `K > 0`, `timeTotalLoss = 0` iff every residual `R^{(k)} = 0`. -/
theorem timeTotalLoss_eq_zero_iff (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {M_T M_0 M K : ℕ} (hK : 0 < K) (F : ℝ → (Fin n → ℝ) → (Fin d → ℝ) → Fin n → ℝ)
    (ε T : ℝ)
    (x0T : Fin M_T → Fin n → ℝ) (rT : Fin M_T → Fin d → ℝ)
    (x00 : Fin M_0 → Fin n → ℝ)
    (tSamples : Fin M → ℝ) (x0 : Fin M → Fin n → ℝ) (r : Fin M → Fin d → ℝ)
    (η : Fin K → TemporalPlaneWaveParam n) :
    timeTotalLoss b a F ε T x0T rT x00 tSamples x0 r η = 0 ↔
      ∀ k : Fin K, timeResidual b a F ε T x0T rT x00 tSamples x0 r (η k) = 0 := by
  rw [timeTotalLoss_apply]
  have hKpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  rw [mul_eq_zero, or_iff_right hKpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- Population-level weak residual on `[0, T]` for a measure trajectory
`μ : ℝ → Measure (Fin n → ℝ)`, initial measure `μ₀`, and temporal plane-wave parameter `η`. -/
noncomputable def timePopulationWeakResidual (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (η : TemporalPlaneWaveParam n) : ℝ :=
  (∫ x, temporalSinPlaneWave η T x ∂(μ T)) -
    (∫ x, temporalSinPlaneWave η 0 x ∂μ₀) -
    ∫ t in (0 : ℝ)..T,
      (∫ x, (deriv (fun s ↦ temporalSinPlaneWave η s x) t -
        timeFpeWeakOp b a (temporalSinPlaneWave η) t x) ∂(μ t))

lemma timePopulationWeakResidual_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ)) :
    timePopulationWeakResidual b a T μ₀ μ = fun η ↦
      (∫ x, temporalSinPlaneWave η T x ∂(μ T)) -
        (∫ x, temporalSinPlaneWave η 0 x ∂μ₀) -
        ∫ t in (0 : ℝ)..T,
          (∫ x, (deriv (fun s ↦ temporalSinPlaneWave η s x) t -
            timeFpeWeakOp b a (temporalSinPlaneWave η) t x) ∂(μ t)) := rfl

@[simp, grind =]
lemma timePopulationWeakResidual_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (η : TemporalPlaneWaveParam n) :
    timePopulationWeakResidual b a T μ₀ μ η =
      (∫ x, temporalSinPlaneWave η T x ∂(μ T)) -
        (∫ x, temporalSinPlaneWave η 0 x ∂μ₀) -
        ∫ t in (0 : ℝ)..T,
          (∫ x, (deriv (fun s ↦ temporalSinPlaneWave η s x) t -
            timeFpeWeakOp b a (temporalSinPlaneWave η) t x) ∂(μ t)) := rfl

/-- Population-level squared time-dependent adversarial loss across `K` temporal plane-wave
modes. -/
noncomputable def timePopulationWeakLoss (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (η : Fin K → TemporalPlaneWaveParam n) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, (timePopulationWeakResidual b a T μ₀ μ (η k)) ^ 2

lemma timePopulationWeakLoss_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ)) :
    timePopulationWeakLoss b a T μ₀ μ = fun η : Fin K → TemporalPlaneWaveParam n ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, (timePopulationWeakResidual b a T μ₀ μ (η k)) ^ 2 := rfl

@[simp, grind =]
lemma timePopulationWeakLoss_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (η : Fin K → TemporalPlaneWaveParam n) :
    timePopulationWeakLoss b a T μ₀ μ η =
      (1 / (K : ℝ)) * ∑ k : Fin K, (timePopulationWeakResidual b a T μ₀ μ (η k)) ^ 2 := rfl

/-- The population-level squared time-dependent adversarial loss is always nonnegative. -/
theorem timePopulationWeakLoss_nonneg (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (η : Fin K → TemporalPlaneWaveParam n) :
    0 ≤ timePopulationWeakLoss b a T μ₀ μ η := by
  rw [timePopulationWeakLoss_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Extended-real (`ℝ≥0∞`) worst-case time-dependent population adversarial loss across all `K`
temporal plane-wave parameters. -/
noncomputable def worstCaseTimePopulationWeakLoss (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ η : Fin K → TemporalPlaneWaveParam n,
    ENNReal.ofReal (timePopulationWeakLoss b a T μ₀ μ η)

lemma worstCaseTimePopulationWeakLoss_def (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) :
    worstCaseTimePopulationWeakLoss b a K T μ₀ = fun μ ↦
      ⨆ η : Fin K → TemporalPlaneWaveParam n,
        ENNReal.ofReal (timePopulationWeakLoss b a T μ₀ μ η) := rfl

@[simp, grind =]
lemma worstCaseTimePopulationWeakLoss_apply (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ) (T : ℝ) (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ)) :
    worstCaseTimePopulationWeakLoss b a K T μ₀ μ =
      ⨆ η : Fin K → TemporalPlaneWaveParam n,
        ENNReal.ofReal (timePopulationWeakLoss b a T μ₀ μ η) := rfl

/-- Any weak measure solution `μ` against `temporalSinPlaneWaveFamily n` achieves zero population
time-dependent loss on every `K`-tuple of temporal plane-wave modes. -/
theorem timePopulationWeakLoss_eq_zero_of_weakSolution
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ} {a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {μ₀ : Measure (Fin n → ℝ)} {μ : ℝ → Measure (Fin n → ℝ)}
    (hsol : IsTimeFPEWeakMeasureSolution b a T μ₀ (temporalSinPlaneWaveFamily n) μ)
    {K : ℕ} (η : Fin K → TemporalPlaneWaveParam n) :
    timePopulationWeakLoss b a T μ₀ μ η = 0 := by
  rw [timePopulationWeakLoss_apply]
  have hz : ∀ k : Fin K, (timePopulationWeakResidual b a T μ₀ μ (η k)) ^ 2 = 0 := fun k ↦ by
    have hk :=
      (hsol.2.2.2 (temporalSinPlaneWave (η k)) (temporalSinPlaneWave_mem_family (η k))).2.2.2.2
    rw [timePopulationWeakResidual_apply, hk, zero_pow two_ne_zero]
  rw [Finset.sum_eq_zero fun k _ ↦ hz k, mul_zero]

/-- For `K > 0`, `T > 0`, and any probability-measure trajectory `μ` starting at `μ 0 = μ₀` with
integrable temporal plane-wave terms, `worstCaseTimePopulationWeakLoss b a K T μ₀ μ = 0` if and
only if `μ` satisfies `IsTimeFPEWeakMeasureSolution` against `temporalSinPlaneWaveFamily n`. -/
theorem worstCaseTimePopulationWeakLoss_eq_zero_iff
    (b : ℝ → (Fin n → ℝ) → Fin n → ℝ) (a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : 0 < K) {T : ℝ} (hT : 0 < T)
    (μ₀ : Measure (Fin n → ℝ)) (μ : ℝ → Measure (Fin n → ℝ))
    (hprob : ∀ t ∈ Set.Icc 0 T, IsProbabilityMeasure (μ t)) (hinit : μ 0 = μ₀)
    (hint : ∀ f ∈ temporalSinPlaneWaveFamily n,
      Integrable (f T) (μ T) ∧
      Integrable (f 0) μ₀ ∧
      (∀ t ∈ Set.Ioo 0 T,
        Integrable (fun x ↦ deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) (μ t)) ∧
      IntervalIntegrable
        (fun t ↦ ∫ x, (deriv (fun s ↦ f s x) t - timeFpeWeakOp b a f t x) ∂(μ t))
        volume 0 T) :
    worstCaseTimePopulationWeakLoss b a K T μ₀ μ = 0 ↔
      IsTimeFPEWeakMeasureSolution b a T μ₀ (temporalSinPlaneWaveFamily n) μ := by
  rw [worstCaseTimePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]
  refine ⟨fun h ↦ ⟨hT, hprob, hinit, fun f hf ↦ ?_⟩, fun hsol η ↦ ?_⟩
  · obtain ⟨hT_int, h0_int, hoo_int, hivl_int⟩ := hint f hf
    refine ⟨hT_int, h0_int, hoo_int, hivl_int, ?_⟩
    obtain ⟨η₀, rfl⟩ := hf
    let η : Fin K → TemporalPlaneWaveParam n := fun _ ↦ η₀
    have h0 : timePopulationWeakLoss b a T μ₀ μ η = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp (h η))
        (timePopulationWeakLoss_nonneg b a T μ₀ μ η)
    rw [timePopulationWeakLoss_apply] at h0
    have hKpos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    rw [mul_eq_zero, or_iff_right hKpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
    have hk := sq_eq_zero_iff.mp (h0 ⟨0, hK⟩ (Finset.mem_univ _))
    rwa [timePopulationWeakResidual_apply] at hk
  · rw [timePopulationWeakLoss_eq_zero_of_weakSolution hsol η, ENNReal.ofReal_zero]

/-- Global minimax optimality in `ℝ≥0∞` for time-dependent weak Fokker–Planck solutions: any weak
solution `μ_sol` achieves `worstCaseTimePopulationWeakLoss = 0` and therefore minimizes the
worst-case adversarial objective over all measure trajectories. -/
theorem isMinOn_worstCaseTimePopulationWeakLoss_of_weakSolution
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ} {a : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {T : ℝ} {μ₀ : Measure (Fin n → ℝ)} {μ_sol : ℝ → Measure (Fin n → ℝ)}
    (hsol : IsTimeFPEWeakMeasureSolution b a T μ₀ (temporalSinPlaneWaveFamily n) μ_sol)
    (K : ℕ) :
    IsMinOn (worstCaseTimePopulationWeakLoss b a K T μ₀) Set.univ μ_sol := by
  intro μ _
  change worstCaseTimePopulationWeakLoss b a K T μ₀ μ_sol ≤
    worstCaseTimePopulationWeakLoss b a K T μ₀ μ
  have h0 : worstCaseTimePopulationWeakLoss b a K T μ₀ μ_sol = 0 := by
    rw [worstCaseTimePopulationWeakLoss_apply, ENNReal.iSup_eq_zero]
    intro η
    rw [timePopulationWeakLoss_eq_zero_of_weakSolution hsol η, ENNReal.ofReal_zero]
  rw [h0]
  exact zero_le

end TimeDependentLoss

end Papers.arxiv_2509_14575
