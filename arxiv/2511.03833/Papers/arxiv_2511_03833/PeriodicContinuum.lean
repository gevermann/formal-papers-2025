module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic Continuum Limit, Circular Inverse CDF, and Kuramoto Linearization

This module formalizes the periodic phase-space continuum-limit reduction and the spectral analysis
of the linearized homogeneous Kuramoto operator around the incoherent equilibrium $\frac{1}{2\pi}$
from Section 2 of Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an
Unstable Manifold in the Continuum Limit"* (`arXiv:2511.03833v1`). All declarations live in
`namespace Papers.«arxiv-2511.03833»`.

## Main declarations

* `circularCdfFrom`, `circularCdf`: circular cumulative distribution function
  $F_{\mu,a}(x) = \int_a^x f(y)\,\mathrm{d}y$ and its $a = 0$ specialization.
* `IsPeriodicProbDensity`: strictly positive continuous $2\pi$-periodic probability
  densities normalized on $[0, 2\pi]$, instantiated on both $\frac{1}{2\pi}$ and
  $\frac{1}{2\pi}(1 + \frac{1}{2}\cos\theta)$.
* `circularCdfQuotient`, `circularCdfHomeomorph`: induced circle map and
  homeomorphism $\mathbb{R}/2\pi\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$.
* `circularInvCdf`: global strictly monotone continuous inverse $F^{-1} : \mathbb{R} \to
  \mathbb{R}$ satisfying $F^{-1}(\xi + 1) = F^{-1}(\xi) + 2\pi$ and pushforward integration.
* `periodicBoundaryDrift`, `periodicShiftedInvCdf`: boundary-flux correction
  $C(t) = \int_a^t f_s(0)\int_0^{2\pi}\phi(0,y)f_s(y)\,\mathrm{d}y\,\mathrm{d}s$ and shifted
  quantile trajectory $\tilde{x}_t(\xi) = F_t^{-1}(\xi + C(t))$.
* `IsPeriodicMeanFieldSolution`, `periodicShiftedInvCdf_solves_continuumLimit`:
  classical, almost-everywhere on $[0, T]$, and distributional (`TauCeti.HasWeakLineDerivOn`)
  continuum-limit evolution of $\tilde{x}_t(\xi)$.
* `kuramotoLinearizedOp`, `kuramotoLinearizedCLM`: linearization operator
  $(L_{\frac{1}{2\pi}} g)(\theta) = \frac{1}{2\pi}\int_0^{2\pi}\cos(\theta - \varphi)g(\varphi)\,
  \mathrm{d}\varphi$, its realization as a self-adjoint bounded linear operator on
  $L^2([0, 2\pi])$, its 2-dimensional unstable eigenspace at eigenvalue $\frac{1}{2}$, and its
  infinite-dimensional central kernel.

## Source correspondence

* Circular cumulative distribution function (`main_result.tex`, lines 89–96):
  `circularCdfFrom`, `circularCdf`, `circularCdfQuotient`, `circularCdfHomeomorph`,
  `circularInvCdf`.
* Shifted inverse CDF solves the periodic continuum limit (`\label{prop2}`, `main_result.tex`,
  lines 98–112): `periodicBoundaryDrift`, `periodicShiftedInvCdf`,
  `hasDerivAt_circularCdf_sub_periodicBoundaryDrift`,
  `hasWeakLineDerivOn_circularCdf_sub_periodicBoundaryDrift`,
  `periodicShiftedInvCdf_solves_continuumLimit`.
* Linearization of `\eqref{hom-MFL-Kura}` at $\frac{1}{2\pi}$ and trigonometric spectrum
  (`main_result.tex`, lines 161–167): `kuramotoLinearizedOp`, `hasDerivAt_kuramotoLinearizedOp`,
  `kuramotoLinearizedOp_sin`, `kuramotoLinearizedOp_cos`, `kuramotoLinearizedOp_one`,
  `kuramotoLinearizedOp_sin_mul`, `kuramotoLinearizedOp_cos_mul`, `kuramotoLinearizedCLM`,
  `finrank_eigenspace_kuramotoLinearizedCLM`, `not_finiteDimensional_ker_kuramotoLinearizedCLM`.
-/

public section

namespace Papers.arxiv_2511_03833

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped Real InnerProductSpace Topology ENNReal

/-! ### Circular cumulative distribution function and periodic inverse -/

/-- Circular cumulative distribution function starting from `a`:
$F_{f,a}(x) = \int_a^x f(y)\,\mathrm{d}y$. -/
noncomputable def circularCdfFrom (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in a..x, f y

/-- Explicit integral formula for `circularCdfFrom`. -/
theorem circularCdfFrom_def (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    circularCdfFrom a f x = ∫ y in a..x, f y := by rfl

@[simp, grind =]
theorem circularCdfFrom_self (a : ℝ) (f : ℝ → ℝ) : circularCdfFrom a f a = 0 := by
  simp [circularCdfFrom_def]

/-- Circular cumulative distribution function starting at `0`:
$F_f(x) = \int_0^x f(y)\,\mathrm{d}y$. -/
noncomputable def circularCdf (f : ℝ → ℝ) (x : ℝ) : ℝ := circularCdfFrom 0 f x

/-- Explicit formula for `circularCdf` in terms of `circularCdfFrom 0`. -/
theorem circularCdf_def (f : ℝ → ℝ) (x : ℝ) : circularCdf f x = circularCdfFrom 0 f x := by rfl

/-- Explicit integral formula for `circularCdf`. -/
theorem circularCdf_eq_integral (f : ℝ → ℝ) (x : ℝ) :
    circularCdf f x = ∫ y in (0 : ℝ)..x, f y := by rfl

@[simp, grind =]
theorem circularCdf_zero (f : ℝ → ℝ) : circularCdf f 0 = 0 := circularCdfFrom_self 0 f

/-- For continuous `f`, `circularCdfFrom a f` has classical derivative `f x` at every `x : ℝ`. -/
theorem hasDerivAt_circularCdfFrom {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (circularCdfFrom a f) (f x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable a x)
    (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt).hasDerivAt

/-- For continuous `f`, `circularCdf f` has classical derivative `f x` at every `x : ℝ`. -/
theorem hasDerivAt_circularCdf {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (circularCdf f) (f x) x :=
  hasDerivAt_circularCdfFrom hf 0 x

/-- Pointwise derivative of `circularCdfFrom a f` for continuous `f`. -/
theorem deriv_circularCdfFrom {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    deriv (circularCdfFrom a f) x = f x :=
  (hasDerivAt_circularCdfFrom hf a x).deriv

/-- Pointwise derivative of `circularCdf f` for continuous `f`. -/
theorem deriv_circularCdf {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    deriv (circularCdf f) x = f x :=
  (hasDerivAt_circularCdf hf x).deriv

/-- Continuity of `circularCdfFrom a f` for continuous `f`. -/
theorem continuous_circularCdfFrom {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (circularCdfFrom a f) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_circularCdfFrom hf a x).differentiableAt

/-- Continuity of `circularCdf f` for continuous `f`. -/
theorem continuous_circularCdf {f : ℝ → ℝ} (hf : Continuous f) : Continuous (circularCdf f) :=
  continuous_circularCdfFrom hf 0

/-- Quasi-periodicity of `circularCdfFrom`: shifting by $2\pi$ adds $1$ when $f$ is continuous,
$2\pi$-periodic, and has unit integral over $[0, 2\pi]$. -/
theorem circularCdfFrom_add_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (a x : ℝ) :
    circularCdfFrom a f (x + 2 * π) = circularCdfFrom a f x + 1 := by
  rw [circularCdfFrom_def, circularCdfFrom_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable a x)
      (hf_cont.intervalIntegrable x (x + 2 * π))]
  have hshift := hf_per.intervalIntegral_add_eq x 0
  simp only [zero_add] at hshift
  rw [hshift, hf_int]

/-- Over a full period $[a, a + 2\pi]$, `circularCdfFrom` evaluates to $1$. -/
theorem circularCdfFrom_self_add_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (a : ℝ) :
    circularCdfFrom a f (a + 2 * π) = 1 := by
  rw [circularCdfFrom_add_two_pi hf_cont hf_per hf_int a a, circularCdfFrom_self, zero_add]

/-- Quasi-periodicity of `circularCdf`: shifting by $2\pi$ increases `circularCdf f` by $1$. -/
theorem circularCdf_add_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (x : ℝ) :
    circularCdf f (x + 2 * π) = circularCdf f x + 1 :=
  circularCdfFrom_add_two_pi hf_cont hf_per hf_int 0 x

/-- Over $[0, 2\pi]$, `circularCdf f` evaluates to $1$ for normalized $2\pi$-periodic continuous
densities. -/
theorem circularCdf_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) :
    circularCdf f (2 * π) = 1 := by
  rw [circularCdf_def]
  simpa using circularCdfFrom_self_add_two_pi hf_cont hf_per hf_int 0

/-- Shifting `circularCdfFrom` by an integer multiple of $2\pi$ adds that integer. -/
theorem circularCdfFrom_add_int_mul_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1)
    (a x : ℝ) (k : ℤ) :
    circularCdfFrom a f (x + (k : ℝ) * (2 * π)) = circularCdfFrom a f x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
      push_cast at ih ⊢
      rw [show x + ((i : ℝ) + 1) * (2 * π) = (x + (i : ℝ) * (2 * π)) + 2 * π by ring,
        circularCdfFrom_add_two_pi hf_cont hf_per hf_int, ih]
      ring
  | pred i ih =>
      push_cast at ih ⊢
      have hstep := circularCdfFrom_add_two_pi hf_cont hf_per hf_int a
        (x + (-(i : ℝ) - 1) * (2 * π))
      rw [show x + (-(i : ℝ) - 1) * (2 * π) + 2 * π = x + -(i : ℝ) * (2 * π) by ring, ih] at hstep
      linarith

/-- Shifting `circularCdf` by an integer multiple of $2\pi$ adds that integer. -/
theorem circularCdf_add_int_mul_two_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1)
    (x : ℝ) (k : ℤ) :
    circularCdf f (x + (k : ℝ) * (2 * π)) = circularCdf f x + k :=
  circularCdfFrom_add_int_mul_two_pi hf_cont hf_per hf_int 0 x k

/-- Predicate characterizing a continuous, strictly positive, $2\pi$-periodic probability density
normalized to $\int_0^{2\pi} f(y)\,\mathrm{d}y = 1$. -/
def IsPeriodicProbDensity (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Function.Periodic f (2 * π) ∧ (∀ x, 0 < f x) ∧ ∫ y in (0 : ℝ)..(2 * π), f y = 1

/-- Explicit characterization of `IsPeriodicProbDensity`. -/
theorem isPeriodicProbDensity_def (f : ℝ → ℝ) :
    IsPeriodicProbDensity f ↔
      Continuous f ∧ Function.Periodic f (2 * π) ∧ (∀ x, 0 < f x) ∧
        ∫ y in (0 : ℝ)..(2 * π), f y = 1 := by rfl

@[simp, grind =]
theorem isPeriodicProbDensity_iff {f : ℝ → ℝ} :
    IsPeriodicProbDensity f ↔
      Continuous f ∧ Function.Periodic f (2 * π) ∧ (∀ x, 0 < f x) ∧
        ∫ y in (0 : ℝ)..(2 * π), f y = 1 := by rfl

/-- Continuity extracted from `IsPeriodicProbDensity`. -/
theorem IsPeriodicProbDensity.continuous {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    Continuous f := hf.1

/-- $2\pi$-periodicity extracted from `IsPeriodicProbDensity`. -/
theorem IsPeriodicProbDensity.periodic {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    Function.Periodic f (2 * π) := hf.2.1

/-- Strict positivity extracted from `IsPeriodicProbDensity`. -/
theorem IsPeriodicProbDensity.pos {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (x : ℝ) :
    0 < f x := hf.2.2.1 x

/-- Non-vanishing extracted from `IsPeriodicProbDensity`. -/
theorem IsPeriodicProbDensity.ne_zero {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (x : ℝ) :
    f x ≠ 0 := (hf.pos x).ne'

/-- Unit normalization over $[0, 2\pi]$ extracted from `IsPeriodicProbDensity`. -/
theorem IsPeriodicProbDensity.integral_eq_one {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    ∫ y in (0 : ℝ)..(2 * π), f y = 1 := hf.2.2.2

/-- The uniform incoherent density $\theta \mapsto (2\pi)^{-1}$ is a periodic probability
density. -/
theorem isPeriodicProbDensity_const_inv_two_pi :
    IsPeriodicProbDensity (fun _ ↦ (2 * π)⁻¹) := by
  refine ⟨continuous_const, fun _ ↦ rfl, fun _ ↦ by positivity, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_inv_cancel₀ (by positivity)]

/-- The non-constant modulated cosine density
$\theta \mapsto (2\pi)^{-1}(1 + \frac{1}{2}\cos\theta)$ is a strictly positive $2\pi$-periodic
probability density. -/
theorem isPeriodicProbDensity_inv_two_pi_mul_one_add_half_cos :
    IsPeriodicProbDensity (fun θ ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos θ)) := by
  refine ⟨by fun_prop, fun θ ↦ by simp [Real.cos_add_two_pi], fun θ ↦ ?_, ?_⟩
  · have hpos : 0 < 1 + (1 / 2 : ℝ) * Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    positivity
  · have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * π) :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.cos x) volume 0 (2 * π) :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    have hcos0 : ∫ x in (0 : ℝ)..(2 * π), Real.cos x = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _)]
      simp
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hcos0]
    simp only [mul_zero, add_zero, smul_eq_mul, sub_zero, mul_one]
    exact inv_mul_cancel₀ (by positivity)

/-- Strict monotonicity of `circularCdfFrom a f` for a periodic probability density `f`. -/
theorem strictMono_circularCdfFrom {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (a : ℝ) :
    StrictMono (circularCdfFrom a f) :=
  strictMono_of_deriv_pos fun x ↦ (deriv_circularCdfFrom hf.continuous a x).symm ▸ hf.pos x

/-- Bijectivity of `circularCdfFrom a f` on $\mathbb{R}$ for a periodic probability density `f`. -/
theorem bijective_circularCdfFrom {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (a : ℝ) :
    Function.Bijective (circularCdfFrom a f) := by
  refine ⟨(strictMono_circularCdfFrom hf a).injective, fun ξ ↦ ?_⟩
  let c := circularCdfFrom a f 0
  let k₁ : ℤ := ⌊ξ - c⌋ - 1
  let k₂ : ℤ := ⌈ξ - c⌉ + 1
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := by
    push_cast [k₁, k₂]; linarith [Int.floor_le (ξ - c), Int.le_ceil (ξ - c)]
  have hx₁₂ : (k₁ : ℝ) * (2 * π) ≤ (k₂ : ℝ) * (2 * π) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  have hshift := fun k : ℤ ↦
    circularCdfFrom_add_int_mul_two_pi hf.continuous hf.periodic hf.integral_eq_one a 0 k
  have h₁ : circularCdfFrom a f ((k₁ : ℝ) * (2 * π)) ≤ ξ := by
    have hs := hshift k₁; simp only [zero_add] at hs; rw [hs]
    push_cast [k₁]; linarith [Int.floor_le (ξ - c)]
  have h₂ : ξ ≤ circularCdfFrom a f ((k₂ : ℝ) * (2 * π)) := by
    have hs := hshift k₂; simp only [zero_add] at hs; rw [hs]
    push_cast [k₂]; linarith [Int.le_ceil (ξ - c)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hx₁₂
    (continuous_circularCdfFrom hf.continuous a).continuousOn ⟨h₁, h₂⟩
  exact ⟨x, hx⟩

/-- Strict monotonicity of `circularCdf f` for a periodic probability density `f`. -/
theorem strictMono_circularCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    StrictMono (circularCdf f) := strictMono_circularCdfFrom hf 0

/-- Bijectivity of `circularCdf f` on $\mathbb{R}$ for a periodic probability density `f`. -/
theorem bijective_circularCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    Function.Bijective (circularCdf f) := bijective_circularCdfFrom hf 0

private lemma periodic_coe_circularCdfFrom {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (a : ℝ) :
    Function.Periodic (fun x ↦ (circularCdfFrom a f x : AddCircle (1 : ℝ))) (2 * π) :=
  fun x ↦ by simp only [circularCdfFrom_add_two_pi hf_cont hf_per hf_int, AddCircle.coe_add_period]

/-- Circle-valued cumulative distribution function
$F_{f,a} : \mathbb{R}/2\pi\mathbb{Z} \to \mathbb{R}/\mathbb{Z}$ induced by `circularCdfFrom a f`
via periodic lifting, totalized to `0` when the lift modulo $1$ is not $2\pi$-periodic. -/
noncomputable def circularCdfQuotient (a : ℝ) (f : ℝ → ℝ) :
    AddCircle (2 * π) → AddCircle (1 : ℝ) :=
  @dite _ (Function.Periodic (fun x ↦ (circularCdfFrom a f x : AddCircle (1 : ℝ))) (2 * π))
    (Classical.dec _) (fun h ↦ h.lift) (fun _ ↦ 0)

/-- Explicit conditional definition of `circularCdfQuotient`. -/
theorem circularCdfQuotient_def (a : ℝ) (f : ℝ → ℝ) :
    circularCdfQuotient a f =
      @dite _ (Function.Periodic (fun x ↦ (circularCdfFrom a f x : AddCircle (1 : ℝ))) (2 * π))
        (Classical.dec _) (fun h ↦ h.lift) (fun _ ↦ 0) := by rfl

/-- Evaluation of `circularCdfQuotient` on the quotient class of a real phase `x`. -/
theorem circularCdfQuotient_coe_of_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (a x : ℝ) :
    circularCdfQuotient a f (x : AddCircle (2 * π)) =
      (circularCdfFrom a f x : AddCircle (1 : ℝ)) := by
  have hper := periodic_coe_circularCdfFrom hf_cont hf_per hf_int a
  rw [circularCdfQuotient_def]
  simp only [hper, ↓reduceDIte, Function.Periodic.lift_coe]

/-- Evaluation of `circularCdfQuotient a f` on `(x : AddCircle (2 * π))` for a periodic probability
density `f`. -/
theorem circularCdfQuotient_coe {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (a x : ℝ) :
    circularCdfQuotient a f (x : AddCircle (2 * π)) =
      (circularCdfFrom a f x : AddCircle (1 : ℝ)) :=
  circularCdfQuotient_coe_of_periodic hf.continuous hf.periodic hf.integral_eq_one a x

/-- Continuity of the circle cumulative distribution map `circularCdfQuotient a f`. -/
theorem continuous_circularCdfQuotient {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * π)) (hf_int : ∫ y in (0 : ℝ)..(2 * π), f y = 1) (a : ℝ) :
    Continuous (circularCdfQuotient a f) := by
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff,
    show circularCdfQuotient a f ∘ ((↑) : ℝ → AddCircle (2 * π)) =
      fun x ↦ (circularCdfFrom a f x : AddCircle (1 : ℝ)) from
      funext (circularCdfQuotient_coe_of_periodic hf_cont hf_per hf_int a)]
  exact continuous_quotient_mk'.comp (continuous_circularCdfFrom hf_cont a)

/-- Bijectivity of `circularCdfQuotient a f` between `AddCircle (2 * π)` and `AddCircle 1` for a
periodic probability density `f`. -/
theorem bijective_circularCdfQuotient {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (a : ℝ) :
    Function.Bijective (circularCdfQuotient a f) := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
    rw [circularCdfQuotient_coe hf, circularCdfQuotient_coe hf] at huv
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 huv)
    have hshift : circularCdfFrom a f y = circularCdfFrom a f (x + (k : ℝ) * (2 * π)) := by
      rw [circularCdfFrom_add_int_mul_two_pi hf.continuous hf.periodic hf.integral_eq_one]
      have hk' : (k : ℝ) * 1 = -circularCdfFrom a f x + circularCdfFrom a f y := by
        simpa [zsmul_eq_mul] using hk
      linarith
    rw [(bijective_circularCdfFrom hf a).1 hshift, AddCircle.coe_add, ← zsmul_eq_mul,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨x, hx⟩ := (bijective_circularCdfFrom hf a).2 ξ
    exact ⟨(x : AddCircle (2 * π)), by rw [circularCdfQuotient_coe hf, hx]⟩

/-- Homeomorphism $\mathbb{R}/2\pi\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ induced by the
circular cumulative distribution function `circularCdfFrom a f`. -/
noncomputable def circularCdfHomeomorph (a : ℝ) {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    AddCircle (2 * π) ≃ₜ AddCircle (1 : ℝ) :=
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  (continuous_circularCdfQuotient hf.continuous hf.periodic hf.integral_eq_one
    a).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (circularCdfQuotient a f) (bijective_circularCdfQuotient hf a))

/-- Underlying function characterization of `circularCdfHomeomorph`. -/
theorem circularCdfHomeomorph_def (a : ℝ) {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    (circularCdfHomeomorph a hf : AddCircle (2 * π) → AddCircle (1 : ℝ)) =
      circularCdfQuotient a f := by rfl

@[simp, grind =]
theorem circularCdfHomeomorph_apply (a : ℝ) {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f)
    (z : AddCircle (2 * π)) :
    circularCdfHomeomorph a hf z = circularCdfQuotient a f z := by rfl

/-- Global inverse $F_f^{-1} : \mathbb{R} \to \mathbb{R}$ of `circularCdf f`, totalized to
$2\pi\xi$ when `circularCdf f` is not bijective. -/
noncomputable def circularInvCdf (f : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  @dite _ (Function.Bijective (circularCdf f)) (Classical.dec _)
    (fun h ↦ Function.surjInv h.2 ξ) (fun _ ↦ 2 * π * ξ)

/-- Explicit conditional definition of `circularInvCdf`. -/
theorem circularInvCdf_def (f : ℝ → ℝ) (ξ : ℝ) :
    circularInvCdf f ξ =
      @dite _ (Function.Bijective (circularCdf f)) (Classical.dec _)
        (fun h ↦ Function.surjInv h.2 ξ) (fun _ ↦ 2 * π * ξ) := by rfl

/-- Right-inverse identity $F_f(F_f^{-1}(\xi)) = \xi$ for a periodic probability density `f`. -/
theorem circularCdf_circularInvCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (ξ : ℝ) :
    circularCdf f (circularInvCdf f ξ) = ξ := by
  have hbij := bijective_circularCdf hf
  rw [circularInvCdf_def]
  simp only [hbij, ↓reduceDIte]
  exact Function.surjInv_eq hbij.2 ξ

/-- Left-inverse identity $F_f^{-1}(F_f(x)) = x$ for a periodic probability density `f`. -/
theorem circularInvCdf_circularCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (x : ℝ) :
    circularInvCdf f (circularCdf f x) = x :=
  (bijective_circularCdf hf).1 (by rw [circularCdf_circularInvCdf hf])

/-- `circularInvCdf f` maps quantile `0` to phase `0`. -/
theorem circularInvCdf_zero {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    circularInvCdf f 0 = 0 := by
  simpa using circularInvCdf_circularCdf hf 0

/-- `circularInvCdf f` maps quantile `1` to phase $2\pi$. -/
theorem circularInvCdf_one {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    circularInvCdf f 1 = 2 * π := by
  have h := circularInvCdf_circularCdf hf (2 * π)
  rwa [circularCdf_two_pi hf.continuous hf.periodic hf.integral_eq_one] at h

/-- Quasi-periodicity of `circularInvCdf`: shifting the quantile label by $1$ shifts the phase by
$2\pi$. -/
theorem circularInvCdf_add_one {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (ξ : ℝ) :
    circularInvCdf f (ξ + 1) = circularInvCdf f ξ + 2 * π :=
  (bijective_circularCdf hf).1 <| by
    rw [circularCdf_circularInvCdf hf,
      circularCdf_add_two_pi hf.continuous hf.periodic hf.integral_eq_one,
      circularCdf_circularInvCdf hf]

/-- Shifting the quantile label by an integer `k` shifts `circularInvCdf f` by $2\pi k$. -/
theorem circularInvCdf_add_int {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (ξ : ℝ) (k : ℤ) :
    circularInvCdf f (ξ + k) = circularInvCdf f ξ + (k : ℝ) * (2 * π) :=
  (bijective_circularCdf hf).1 <| by
    rw [circularCdf_circularInvCdf hf,
      circularCdf_add_int_mul_two_pi hf.continuous hf.periodic hf.integral_eq_one,
      circularCdf_circularInvCdf hf]

private noncomputable def circularCdfOrderIso {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (circularCdf f) (strictMono_circularCdf hf)
    (bijective_circularCdf hf).2

private lemma circularInvCdf_eq_orderIso_symm {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    circularInvCdf f = (circularCdfOrderIso hf).symm := by
  ext ξ
  exact (bijective_circularCdf hf).1 <| by
    rw [circularCdf_circularInvCdf hf]; exact ((circularCdfOrderIso hf).apply_symm_apply ξ).symm

/-- Strict monotonicity of `circularInvCdf f` for a periodic probability density `f`. -/
theorem strictMono_circularInvCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    StrictMono (circularInvCdf f) := by
  rw [circularInvCdf_eq_orderIso_symm hf]; exact (circularCdfOrderIso hf).symm.strictMono

/-- Continuity of `circularInvCdf f` for a periodic probability density `f`. -/
theorem continuous_circularInvCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) :
    Continuous (circularInvCdf f) := by
  rw [circularInvCdf_eq_orderIso_symm hf]
  exact (circularCdfOrderIso hf).symm.toHomeomorph.continuous

/-- Inverse-function derivative formula for `circularInvCdf f`. -/
theorem hasDerivAt_circularInvCdf {f : ℝ → ℝ} (hf : IsPeriodicProbDensity f) (ξ : ℝ) :
    HasDerivAt (circularInvCdf f) (f (circularInvCdf f ξ))⁻¹ ξ :=
  HasDerivAt.of_local_left_inverse (continuous_circularInvCdf hf).continuousAt
    (hasDerivAt_circularCdf hf.continuous (circularInvCdf f ξ))
    (hf.ne_zero (circularInvCdf f ξ)) (Eventually.of_forall (circularCdf_circularInvCdf hf))

/-- Pushforward change-of-variables formula identifying expectation over $\xi \in [0, 1]$ under
`circularInvCdf f` with weighted phase integration against `f` over $[0, 2\pi]$. -/
theorem integral_comp_circularInvCdf {f g : ℝ → ℝ} (hf : IsPeriodicProbDensity f)
    (hg : Continuous g) :
    ∫ z in (0 : ℝ)..1, g (circularInvCdf f z) = ∫ y in (0 : ℝ)..(2 * π), g y * f y := by
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := 2 * π)
    (f := circularCdf f) (f' := f) (g := fun z ↦ g (circularInvCdf f z))
    (fun y _ ↦ hasDerivAt_circularCdf hf.continuous y) hf.continuous.continuousOn
    (hg.comp (continuous_circularInvCdf hf))
  rw [circularCdf_zero, circularCdf_two_pi hf.continuous hf.periodic hf.integral_eq_one] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    simp [smul_eq_mul, circularInvCdf_circularCdf hf, mul_comm]

/-! ### Shifted periodic inverse CDF and the continuum-limit PDE -/

/-- Boundary-flux correction $C(t) = \int_a^t f_s(0)\int_0^{2\pi}\phi(0,y)f_s(y)\,\mathrm{d}y\,
\mathrm{d}s$ cancelling the $x = 0$ boundary term when integrating the periodic transport PDE. -/
noncomputable def periodicBoundaryDrift (a : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..t, f s 0 * ∫ y in (0 : ℝ)..(2 * π), φ 0 y * f s y

/-- Explicit integral formula for `periodicBoundaryDrift`. -/
theorem periodicBoundaryDrift_def (a : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    periodicBoundaryDrift a φ f t =
      ∫ s in a..t, f s 0 * ∫ y in (0 : ℝ)..(2 * π), φ 0 y * f s y := by rfl

@[simp, grind =]
theorem periodicBoundaryDrift_self (a : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    periodicBoundaryDrift a φ f a = 0 := by simp [periodicBoundaryDrift_def]

/-- Classical time derivative of `periodicBoundaryDrift` for continuous `φ` and `f`. -/
theorem hasDerivAt_periodicBoundaryDrift (a : ℝ) {φ f : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (hf : Continuous (Function.uncurry f)) (t : ℝ) :
    HasDerivAt (periodicBoundaryDrift a φ f)
      (f t 0 * ∫ y in (0 : ℝ)..(2 * π), φ 0 y * f t y) t := by
  have hprod : Continuous (fun p : ℝ × ℝ ↦ φ 0 p.2 * f p.1 p.2) :=
    (hφ.comp (continuous_const.prodMk continuous_snd)).mul hf
  have hflux : Continuous (fun s ↦ f s 0 * ∫ y in (0 : ℝ)..(2 * π), φ 0 y * f s y) :=
    (hf.comp (continuous_id.prodMk continuous_const)).mul
      (contDiff_zero.2 hprod).parametric_intervalIntegral.continuous
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hflux.intervalIntegrable a t)
    (hflux.stronglyMeasurableAtFilter volume (𝓝 t)) hflux.continuousAt).hasDerivAt

/-- Continuity of `periodicBoundaryDrift a φ f` for continuous `φ` and `f`. -/
theorem continuous_periodicBoundaryDrift (a : ℝ) {φ f : ℝ → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) (hf : Continuous (Function.uncurry f)) :
    Continuous (periodicBoundaryDrift a φ f) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_periodicBoundaryDrift a hφ hf t).differentiableAt

/-- Shifted periodic quantile trajectory
$\tilde{x}_t(\xi) = F_t^{-1}(\xi + C(t))$ associated with a periodic density evolution `f`. -/
noncomputable def periodicShiftedInvCdf (a : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (t ξ : ℝ) : ℝ :=
  circularInvCdf (f t) (ξ + periodicBoundaryDrift a φ f t)

/-- Explicit formula for `periodicShiftedInvCdf`. -/
theorem periodicShiftedInvCdf_def (a : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t ξ : ℝ) :
    periodicShiftedInvCdf a φ f t ξ =
      circularInvCdf (f t) (ξ + periodicBoundaryDrift a φ f t) := by rfl

/-- Shifting the label $\xi$ by $1$ shifts `periodicShiftedInvCdf` by $2\pi$. -/
theorem periodicShiftedInvCdf_add_one (a : ℝ) (φ : ℝ → ℝ → ℝ) {f : ℝ → ℝ → ℝ} {t : ℝ}
    (hft : IsPeriodicProbDensity (f t)) (ξ : ℝ) :
    periodicShiftedInvCdf a φ f t (ξ + 1) = periodicShiftedInvCdf a φ f t ξ + 2 * π := by
  rw [periodicShiftedInvCdf_def, periodicShiftedInvCdf_def, add_right_comm,
    circularInvCdf_add_one hft]

/-- Predicate characterizing a classical $2\pi$-periodic solution $f_t(x)$ on $[0, T]$ of the
mean-field continuity equation
$\partial_t f_t(x) + \partial_x\bigl(f_t(x)\int_0^{2\pi}\phi(x,y)f_t(y)\,\mathrm{d}y\bigr) = 0$. -/
def IsPeriodicMeanFieldSolution (T : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ Continuous (Function.uncurry φ) ∧
    (∀ x y, φ (x + 2 * π) y = φ x y ∧ φ x (y + 2 * π) = φ x y) ∧
    ContDiff ℝ 1 (Function.uncurry f) ∧ (∀ t ∈ Icc 0 T, IsPeriodicProbDensity (f t)) ∧
    (∀ t ∈ Icc 0 T,
      Differentiable ℝ (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y)) ∧
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ f s x)
        (-deriv (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y) x) t

/-- Explicit characterization of `IsPeriodicMeanFieldSolution`. -/
theorem isPeriodicMeanFieldSolution_def (T : ℝ) (φ : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) :
    IsPeriodicMeanFieldSolution T φ f ↔
      0 < T ∧ Continuous (Function.uncurry φ) ∧
        (∀ x y, φ (x + 2 * π) y = φ x y ∧ φ x (y + 2 * π) = φ x y) ∧
        ContDiff ℝ 1 (Function.uncurry f) ∧ (∀ t ∈ Icc 0 T, IsPeriodicProbDensity (f t)) ∧
        (∀ t ∈ Icc 0 T,
          Differentiable ℝ (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y)) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun s ↦ f s x)
            (-deriv (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y) x) t := by rfl

@[simp, grind =]
theorem isPeriodicMeanFieldSolution_iff {T : ℝ} {φ f : ℝ → ℝ → ℝ} :
    IsPeriodicMeanFieldSolution T φ f ↔
      0 < T ∧ Continuous (Function.uncurry φ) ∧
        (∀ x y, φ (x + 2 * π) y = φ x y ∧ φ x (y + 2 * π) = φ x y) ∧
        ContDiff ℝ 1 (Function.uncurry f) ∧ (∀ t ∈ Icc 0 T, IsPeriodicProbDensity (f t)) ∧
        (∀ t ∈ Icc 0 T,
          Differentiable ℝ (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y)) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun s ↦ f s x)
            (-deriv (fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y) x) t := by rfl

private lemma isPeriodicProbDensity_translating_cos_wave (t : ℝ) :
    IsPeriodicProbDensity (fun x ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (x - t))) := by
  refine ⟨by fun_prop, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · dsimp only
    rw [show x + 2 * π - t = (x - t) + 2 * π by ring, Real.cos_add_two_pi]
  · have hpos : 0 < 1 + (1 / 2 : ℝ) * Real.cos (x - t) := by linarith [Real.neg_one_le_cos (x - t)]
    positivity
  · have hsub := intervalIntegral.integral_comp_sub_right
      (fun u ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos u)) t (a := (0 : ℝ)) (b := 2 * π)
    have hper := isPeriodicProbDensity_inv_two_pi_mul_one_add_half_cos.periodic
    have hshift := hper.intervalIntegral_add_eq (-t) 0
    simp only [zero_add] at hshift
    rw [hsub, show 2 * π - t = -t + 2 * π by ring, zero_sub, hshift]
    exact isPeriodicProbDensity_inv_two_pi_mul_one_add_half_cos.integral_eq_one

/-- Concrete non-stationary periodic mean-field solution: the translating cosine wave
$f_t(x) = \frac{1}{2\pi}(1 + \frac{1}{2}\cos(x - t))$ under constant unit drift $\phi(x, y) = 1$,
which genuinely advects in time with non-zero `periodicBoundaryDrift`. -/
theorem isPeriodicMeanFieldSolution_translating_cos_wave {T : ℝ} (hT : 0 < T) :
    IsPeriodicMeanFieldSolution T (fun _ _ ↦ 1)
      (fun t x ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (x - t))) := by
  refine ⟨hT, continuous_const, fun _ _ ↦ ⟨rfl, rfl⟩, ?_,
    fun t _ ↦ isPeriodicProbDensity_translating_cos_wave t, fun t _ ↦ ?_, fun t _ x ↦ ?_⟩
  · change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (p.2 - p.1)))
    fun_prop
  · have hint : (∫ y in (0 : ℝ)..(2 * π),
        (1 : ℝ) * ((2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (y - t)))) = 1 := by
      simpa using (isPeriodicProbDensity_translating_cos_wave t).integral_eq_one
    simp_rw [hint, mul_one]; fun_prop
  · have hint : (∫ y in (0 : ℝ)..(2 * π),
        (1 : ℝ) * ((2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (y - t)))) = 1 := by
      simpa using (isPeriodicProbDensity_translating_cos_wave t).integral_eq_one
    simp_rw [hint, mul_one]
    have hdx : HasDerivAt (fun z ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (z - t)))
        ((2 * π)⁻¹ * ((1 / 2) * (-Real.sin (x - t) * 1))) x :=
      ((((hasDerivAt_id x).sub_const t).cos.const_mul (1 / 2 : ℝ)).const_add 1).const_mul (2 * π)⁻¹
    have hdt : HasDerivAt (fun s ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (x - s)))
        ((2 * π)⁻¹ * ((1 / 2) * (-Real.sin (x - t) * (0 - 1)))) t :=
      (((((hasDerivAt_const t x).sub (hasDerivAt_id t)).cos).const_mul (1 / 2 : ℝ)).const_add
        1).const_mul (2 * π)⁻¹
    rw [hdx.deriv]
    exact hdt.congr_deriv (by ring)

/-- The translating cosine wave witness has strictly positive boundary drift on `(0, ∞)`. -/
theorem periodicBoundaryDrift_translating_cos_wave_pos {t : ℝ} (ht : 0 < t) :
    0 < periodicBoundaryDrift 0 (fun _ _ ↦ 1)
      (fun s x ↦ (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (x - s))) t := by
  rw [periodicBoundaryDrift_def]
  have hflux_eq : ∀ s : ℝ,
      (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (0 - s)) *
        (∫ y in (0 : ℝ)..(2 * π), (1 : ℝ) * ((2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (y - s)))) =
      (2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (0 - s)) := fun s ↦ by
    have hint : (∫ y in (0 : ℝ)..(2 * π),
        (1 : ℝ) * ((2 * π)⁻¹ * (1 + (1 / 2) * Real.cos (y - s)))) = 1 := by
      simpa using (isPeriodicProbDensity_translating_cos_wave s).integral_eq_one
    rw [hint, mul_one]
  simp_rw [hflux_eq]
  refine intervalIntegral.integral_pos ht (by fun_prop)
    (fun s _ ↦ ((isPeriodicProbDensity_translating_cos_wave s).pos 0).le)
    ⟨0, left_mem_Icc.2 ht.le, (isPeriodicProbDensity_translating_cos_wave 0).pos 0⟩

private lemma hasDerivAt_f_time {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (s y : ℝ) : HasDerivAt (fun r ↦ f r y) (fderiv ℝ (Function.uncurry f) (s, y) (1, 0)) s := by
  have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (s, y))
      ((fun r : ℝ ↦ (r, y)) s) := (hf.differentiable one_ne_zero (s, y)).hasFDerivAt
  have hemb : HasFDerivAt (fun r : ℝ ↦ (r, y))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
  simpa [Function.comp_def] using (hfd.comp s hemb).hasDerivAt

private lemma hasDerivAt_circularCdf_param {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x t : ℝ) :
    HasDerivAt (fun s ↦ circularCdf (f s) x)
      (∫ y in (0 : ℝ)..x, fderiv ℝ (Function.uncurry f) (t, y) (1, 0)) t := by
  let F' : ℝ → ℝ → ℝ := fun s y ↦ fderiv ℝ (Function.uncurry f) (s, y) (1, 0)
  have hF'_cont : Continuous (Function.uncurry F') :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have hf_cont : Continuous (Function.uncurry f) := hf.continuous
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hf_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 x)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y hy s hs ↦ hC (s, y) ⟨hs, uIoc_subset_uIcc hy⟩)
    (continuous_const.intervalIntegrable 0 x)
    (Eventually.of_forall fun y _ s _ ↦ hasDerivAt_f_time hf s y)).2

private lemma continuous_circularCdf_param {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x : ℝ) :
    Continuous (fun s ↦ circularCdf (f s) x) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_circularCdf_param hf x t).differentiableAt

/-- Time derivative of the shifted circular CDF $\tilde{F}_t(x) = F_t(x) - C(t)$ along a periodic
mean-field solution: $\partial_t \tilde{F}_t(x) = -f_t(x)\int_0^1 \phi(x, F_t^{-1}(\xi))\,
\mathrm{d}\xi$. -/
theorem hasDerivAt_circularCdf_sub_periodicBoundaryDrift {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a x : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s ↦ circularCdf (f s) x - periodicBoundaryDrift a φ f s)
      (-f t x * ∫ ξ in (0 : ℝ)..1, φ x (circularInvCdf (f t) ξ)) t := by
  have ⟨_, hφ_cont, _, hf_cdiff, hdens, hJ_diff, hpde⟩ := hsol
  let J : ℝ → ℝ := fun z ↦ f t z * ∫ y in (0 : ℝ)..(2 * π), φ z y * f t y
  let F't : ℝ → ℝ := fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0)
  have hF't_cont : Continuous F't :=
    ((hf_cdiff.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have hF't_eq : ∀ y, F't y = -deriv J y := fun y ↦
    (hasDerivAt_f_time hf_cdiff t y).unique (hpde t ht y)
  have hJ'_cont : Continuous (deriv J) := by
    rw [show deriv J = fun y ↦ -F't y from funext fun y ↦ by linarith [hF't_eq y]]
    exact hF't_cont.neg
  have hint_ftc : ∫ y in (0 : ℝ)..x, F't y = -(J x - J 0) := by
    simp_rw [hF't_eq]
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ ↦ (hJ_diff t ht z).hasDerivAt) (hJ'_cont.intervalIntegrable 0 x)]
  have hpush := integral_comp_circularInvCdf (g := fun y ↦ φ x y) (hdens t ht)
    (hφ_cont.comp (continuous_const.prodMk continuous_id))
  refine ((hasDerivAt_circularCdf_param hf_cdiff x t).sub
    (hasDerivAt_periodicBoundaryDrift a hφ_cont hf_cdiff.continuous t)).congr_deriv ?_
  change (∫ y in (0 : ℝ)..x, F't y) - J 0 =
    -f t x * ∫ ξ in (0 : ℝ)..1, φ x (circularInvCdf (f t) ξ)
  rw [hpush, hint_ftc]; dsimp [J]; ring

/-- Scalar distributional time derivative on `(0, T)` of the shifted circular CDF
$\tilde{F}_t(x) = F_t(x) - C(t)$. -/
theorem hasWeakLineDerivOn_circularCdf_sub_periodicBoundaryDrift {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a x : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ circularCdf (f t) x - periodicBoundaryDrift a φ f t)
      (fun t ↦ -f t x * ∫ ξ in (0 : ℝ)..1, φ x (circularInvCdf (f t) ξ)) 1 := by
  have ⟨_, hφ_cont, _, hf_cdiff, hdens, _, _⟩ := hsol
  have hu_cont : Continuous (fun t ↦ circularCdf (f t) x - periodicBoundaryDrift a φ f t) :=
    (continuous_circularCdf_param hf_cdiff x).sub
      (continuous_periodicBoundaryDrift a hφ_cont hf_cdiff.continuous)
  have hprod : Continuous (fun p : ℝ × ℝ ↦ φ x p.2 * f p.1 p.2) :=
    (hφ_cont.comp (continuous_const.prodMk continuous_snd)).mul hf_cdiff.continuous
  have hrhs_cont : Continuous (fun t ↦ -f t x * ∫ y in (0 : ℝ)..(2 * π), φ x y * f t y) :=
    (hf_cdiff.continuous.comp (continuous_id.prodMk continuous_const)).neg.mul
      (contDiff_zero.2 hprod).parametric_intervalIntegral.continuous
  have hrhs_eq : EqOn (fun t ↦ -f t x * ∫ ξ in (0 : ℝ)..1, φ x (circularInvCdf (f t) ξ))
      (fun t ↦ -f t x * ∫ y in (0 : ℝ)..(2 * π), φ x y * f t y) (Ioo 0 T) := fun t ht ↦ by
    dsimp only
    rw [integral_comp_circularInvCdf (g := fun y ↦ φ x y) (hdens t (Ioo_subset_Icc_self ht))
      (hφ_cont.comp (continuous_const.prodMk continuous_id))]
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hu_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
    ((hrhs_cont.continuousOn.congr hrhs_eq).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_
  have hd := hasDerivAt_circularCdf_sub_periodicBoundaryDrift hsol a x (Ioo_subset_Icc_self ht)
  simpa using hd.hasFDerivAt.hasLineDerivAt 1

private lemma continuousAt_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a ξ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContinuousAt (fun s ↦ periodicShiftedInvCdf a φ f s ξ) t := by
  have ⟨_, hφ_cont, _, hf_cdiff, hdens, _, _⟩ := hsol
  let x : ℝ → ℝ := fun s ↦ periodicShiftedInvCdf a φ f s ξ
  let G : ℝ → ℝ → ℝ := fun s z ↦ circularCdf (f s) z - periodicBoundaryDrift a φ f s
  have hG_cont : ∀ z, Continuous (fun s ↦ G s z) := fun z ↦
    (continuous_circularCdf_param hf_cdiff z).sub
      (continuous_periodicBoundaryDrift a hφ_cont hf_cdiff.continuous)
  have hG_id : ∀ s ∈ Ioo 0 T, G s (x s) = ξ := fun s hs ↦ by
    dsimp [G, x]
    rw [periodicShiftedInvCdf_def, circularCdf_circularInvCdf (hdens s (Ioo_subset_Icc_self hs))]
    ring
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlt1 : G t (x t - ε / 2) < ξ := by
    rw [← hG_id t ht]; dsimp [G]
    linarith [strictMono_circularCdf (hdens t (Ioo_subset_Icc_self ht))
      (show x t - ε / 2 < x t by linarith)]
  have hlt2 : ξ < G t (x t + ε / 2) := by
    rw [← hG_id t ht]; dsimp [G]
    linarith [strictMono_circularCdf (hdens t (Ioo_subset_Icc_self ht))
      (show x t < x t + ε / 2 by linarith)]
  have hev := Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2)
    (Filter.inter_mem
      ((hG_cont (x t - ε / 2)).continuousAt.eventually (gt_mem_nhds hlt1))
      ((hG_cont (x t + ε / 2)).continuousAt.eventually (lt_mem_nhds hlt2)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩
  obtain ⟨hsI, hs1, hs2⟩ := hball hs
  rw [← hG_id s hsI] at hs1 hs2
  dsimp [G] at hs1 hs2
  have hmono := strictMono_circularCdf (hdens s (Ioo_subset_Icc_self hsI))
  have hx1 : x t - ε / 2 < x s := by
    by_contra! hle; linarith [hmono.monotone hle]
  have hx2 : x s < x t + ε / 2 := by
    by_contra! hge; linarith [hmono.monotone hge]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Classical pointwise continuum-limit ODE satisfied by `periodicShiftedInvCdf` at every interior
time $t \in (0, T)$. -/
theorem hasDerivAt_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a ξ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ periodicShiftedInvCdf a φ f s ξ)
      (∫ z in (0 : ℝ)..1,
        φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) t := by
  have hx_cont := continuousAt_periodicShiftedInvCdf hsol a ξ ht
  have ⟨_, hφ_cont, hφ_per, hf_cdiff, hdens, _, _⟩ := hsol
  let x : ℝ → ℝ := fun s ↦ periodicShiftedInvCdf a φ f s ξ
  let x₀ : ℝ := x t
  let G : ℝ → ℝ → ℝ := fun s z ↦ circularCdf (f s) z - periodicBoundaryDrift a φ f s
  have hG_deriv := hasDerivAt_circularCdf_sub_periodicBoundaryDrift hsol a x₀
    (Ioo_subset_Icc_self ht)
  let A : ℝ → ℝ := fun s ↦ if x s = x₀ then f s x₀ else (∫ y in x₀..x s, f s y) / (x s - x₀)
  have hA_mul : ∀ s, (x s - x₀) * A s = G s (x s) - G s x₀ := fun s ↦ by
    have hfs : Continuous (f s) := hf_cdiff.continuous.comp (continuous_const.prodMk continuous_id)
    have hG_sub : G s (x s) - G s x₀ = ∫ y in x₀..x s, f s y := by
      dsimp [G]
      rw [sub_sub_sub_cancel_right, circularCdf_eq_integral, circularCdf_eq_integral,
        intervalIntegral.integral_interval_sub_left (hfs.intervalIntegrable 0 (x s))
          (hfs.intervalIntegrable 0 x₀)]
    rw [hG_sub]; dsimp [A]; split_ifs with hxs
    · simp [hxs]
    · exact mul_div_cancel₀ _ (sub_ne_zero.2 hxs)
  have hA_tendsto : Tendsto A (𝓝 t) (𝓝 (f t x₀)) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.1
      (hf_cdiff.continuous.continuousAt (x := (t, x₀))) (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.1 hx_cont δ₁ hδ₁
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {s} hs ↦ ?_⟩
    have hs₁ : dist s t < δ₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs₂ : dist (x s) x₀ < δ₁ := hball₂ (lt_of_lt_of_le hs (min_le_right _ _))
    dsimp [A]; split_ifs with hxs
    · have hp : dist (s, x₀) (t, x₀) < δ₁ := by
        rw [Prod.dist_eq]; exact max_lt hs₁ (by simp [hδ₁])
      exact lt_of_lt_of_le (hball₁ hp) (half_le_self hε.le)
    · have hfs : Continuous (f s) :=
        hf_cdiff.continuous.comp (continuous_const.prodMk continuous_id)
      have hsub_ne : x s - x₀ ≠ 0 := sub_ne_zero.2 hxs
      rw [Real.dist_eq, show (∫ y in x₀..x s, f s y) / (x s - x₀) - f t x₀ =
        (∫ y in x₀..x s, (f s y - f t x₀)) / (x s - x₀) by
          rw [intervalIntegral.integral_sub (hfs.intervalIntegrable x₀ (x s))
            (continuous_const.intervalIntegrable x₀ (x s)), intervalIntegral.integral_const,
            smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hsub_ne], abs_div]
      have hbound_y : ∀ y ∈ uIoc x₀ (x s), ‖f s y - f t x₀‖ ≤ ε / 2 := fun y hy ↦ by
        have hy_dist : dist y x₀ < δ₁ := by
          rw [Real.dist_eq, abs_lt] at hs₂ ⊢
          rcases mem_uIcc.1 (uIoc_subset_uIcc hy) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith, by linarith⟩
        have hp : dist (s, y) (t, x₀) < δ₁ := by
          rw [Prod.dist_eq]; exact max_lt hs₁ hy_dist
        exact (hball₁ hp).le
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_y
      rw [Real.norm_eq_abs] at hint_le
      exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.2 hsub_ne)).2 hint_le) (half_lt_self hε)
  have hft_pos : 0 < f t x₀ := (hdens t (Ioo_subset_Icc_self ht)).pos x₀
  have hA_ne : ∀ᶠ s in 𝓝 t, A s ≠ 0 := hA_tendsto.eventually (isOpen_ne.mem_nhds hft_pos.ne')
  have hslope_eq : slope x t =ᶠ[𝓝[≠] t] fun s ↦ -(slope (fun r ↦ G r x₀) t s) / A s := by
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2) hA_ne)]
      with s ⟨hsI, hAs⟩
    have hGs : G s (x s) = ξ := by
      dsimp [G, x]
      rw [periodicShiftedInvCdf_def, circularCdf_circularInvCdf (hdens s (Ioo_subset_Icc_self hsI))]
      ring
    have hGt : G t x₀ = ξ := by
      dsimp [G, x₀, x]
      rw [periodicShiftedInvCdf_def, circularCdf_circularInvCdf (hdens t (Ioo_subset_Icc_self ht))]
      ring
    have hx_sub : x s - x₀ = -(G s x₀ - G t x₀) / A s :=
      eq_div_of_mul_eq hAs (by linarith [hA_mul s, hGs, hGt])
    simp only [slope_def_field, x₀]; rw [hx_sub]; ring
  have hslope_lim : Tendsto (slope x t) (𝓝[≠] t)
      (𝓝 (-(-f t x₀ * ∫ z in (0 : ℝ)..1, φ x₀ (circularInvCdf (f t) z)) / f t x₀)) :=
    Tendsto.congr' hslope_eq.symm <|
      ((hasDerivAt_iff_tendsto_slope.1 hG_deriv).neg).div
        (hA_tendsto.mono_left nhdsWithin_le_nhds) hft_pos.ne'
  have htarget_eq :
      -(-f t x₀ * ∫ z in (0 : ℝ)..1, φ x₀ (circularInvCdf (f t) z)) / f t x₀ =
        ∫ z in (0 : ℝ)..1, φ x₀ (periodicShiftedInvCdf a φ f t z) := by
    rw [show -(-f t x₀ * ∫ z in (0 : ℝ)..1, φ x₀ (circularInvCdf (f t) z)) / f t x₀ =
      ∫ z in (0 : ℝ)..1, φ x₀ (circularInvCdf (f t) z) by field_simp [hft_pos.ne']]
    let g : ℝ → ℝ := fun u ↦ φ x₀ (circularInvCdf (f t) u)
    have hg_per : Function.Periodic g 1 := fun u ↦ by
      dsimp [g]; rw [circularInvCdf_add_one (hdens t (Ioo_subset_Icc_self ht)), (hφ_per x₀ _).2]
    have hshift := intervalIntegral.integral_comp_add_right g (periodicBoundaryDrift a φ f t)
      (a := (0 : ℝ)) (b := 1)
    have hper_int := hg_per.intervalIntegral_add_eq (periodicBoundaryDrift a φ f t) 0
    simp only [zero_add, add_comm (1 : ℝ)] at hshift hper_int
    dsimp [g, periodicShiftedInvCdf] at hshift ⊢; linarith
  rw [← htarget_eq]; exact hasDerivAt_iff_tendsto_slope.2 hslope_lim

/-- Almost-everywhere continuum-limit ODE on `[0, T]` satisfied by `periodicShiftedInvCdf`. -/
theorem ae_hasDerivAt_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a ξ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ periodicShiftedInvCdf a φ f s ξ)
        (∫ z in (0 : ℝ)..1,
          φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun t ht ↦ hasDerivAt_periodicShiftedInvCdf hsol a ξ ht

/-- Scalar distributional continuum-limit ODE on `(0, T)` satisfied by `periodicShiftedInvCdf`. -/
theorem hasWeakLineDerivOn_periodicShiftedInvCdf {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a ξ : ℝ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ periodicShiftedInvCdf a φ f t ξ)
      (fun t ↦ ∫ z in (0 : ℝ)..1,
        φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) 1 := by
  have ⟨_, hφ_cont, hφ_per, hf_cdiff, hdens, _, _⟩ := hsol
  let x : ℝ → ℝ := fun t ↦ periodicShiftedInvCdf a φ f t ξ
  have hx_contOn : ContinuousOn x (Ioo 0 T) := fun t ht ↦
    (continuousAt_periodicShiftedInvCdf hsol a ξ ht).continuousWithinAt
  have hprod : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ φ p.1.1 p.2 * f p.1.2 p.2) :=
    (hφ_cont.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hf_cdiff.continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  have hV_contOn : ContinuousOn (fun t ↦ ∫ y in (0 : ℝ)..(2 * π), φ (x t) y * f t y) (Ioo 0 T) :=
    (contDiff_zero.2 hprod).parametric_intervalIntegral.continuous.comp_continuousOn
      (hx_contOn.prodMk continuousOn_id)
  have hV_eq : EqOn (fun t ↦ ∫ z in (0 : ℝ)..1, φ (x t) (periodicShiftedInvCdf a φ f t z))
      (fun t ↦ ∫ y in (0 : ℝ)..(2 * π), φ (x t) y * f t y) (Ioo 0 T) := fun t ht ↦ by
    dsimp only
    let g : ℝ → ℝ := fun u ↦ φ (x t) (circularInvCdf (f t) u)
    have hg_per : Function.Periodic g 1 := fun u ↦ by
      dsimp [g]; rw [circularInvCdf_add_one (hdens t (Ioo_subset_Icc_self ht)), (hφ_per (x t) _).2]
    have hshift := intervalIntegral.integral_comp_add_right g (periodicBoundaryDrift a φ f t)
      (a := (0 : ℝ)) (b := 1)
    have hper_int := hg_per.intervalIntegral_add_eq (periodicBoundaryDrift a φ f t) 0
    simp only [zero_add, add_comm (1 : ℝ)] at hshift hper_int
    have hpush := integral_comp_circularInvCdf (g := fun y ↦ φ (x t) y)
      (hdens t (Ioo_subset_Icc_self ht)) (hφ_cont.comp (continuous_const.prodMk continuous_id))
    dsimp [g, periodicShiftedInvCdf] at hshift ⊢; linarith
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hx_contOn.locallyIntegrableOn measurableSet_Ioo)
    ((hV_contOn.congr hV_eq).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ ?_
  simpa using (hasDerivAt_periodicShiftedInvCdf hsol a ξ ht).hasFDerivAt.hasLineDerivAt 1

/-- Given a $2\pi$-periodic mean-field solution `f` on `[0, T]`, the shifted quantile map
$\tilde{x}_t(\xi) = F_t^{-1}(\xi + C(t))$ solves the continuum-limit integro-differential equation
$\partial_t \tilde{x}(t, \xi) = \int_0^1 \phi(\tilde{x}(t, \xi), \tilde{x}(t, z))\,\mathrm{d}z$
pointwise on `(0, T)`, almost everywhere on `[0, T]`, and in the scalar distributional sense on
`(0, T)`. -/
theorem periodicShiftedInvCdf_solves_continuumLimit {T : ℝ} {φ f : ℝ → ℝ → ℝ}
    (hsol : IsPeriodicMeanFieldSolution T φ f) (a ξ : ℝ) :
    (∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ periodicShiftedInvCdf a φ f s ξ)
        (∫ z in (0 : ℝ)..1,
          φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ periodicShiftedInvCdf a φ f s ξ)
        (∫ z in (0 : ℝ)..1,
          φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) t) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ periodicShiftedInvCdf a φ f t ξ)
      (fun t ↦ ∫ z in (0 : ℝ)..1,
        φ (periodicShiftedInvCdf a φ f t ξ) (periodicShiftedInvCdf a φ f t z)) 1 :=
  ⟨fun _ ht ↦ hasDerivAt_periodicShiftedInvCdf hsol a ξ ht,
    ae_hasDerivAt_periodicShiftedInvCdf hsol a ξ,
    hasWeakLineDerivOn_periodicShiftedInvCdf hsol a ξ⟩

/-! ### Linearization operator $L_{\frac{1}{2\pi}}$ and exact spectrum on $L^2([0, 2\pi])$ -/

/-- Linearization operator $(L_{\frac{1}{2\pi}} g)(\theta) = \frac{1}{2\pi}\int_0^{2\pi}
\cos(\theta - \varphi)g(\varphi)\,\mathrm{d}\varphi$ of the homogeneous Kuramoto mean-field PDE
around the incoherent equilibrium $\frac{1}{2\pi}$. -/
noncomputable def kuramotoLinearizedOp (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Real.cos (θ - φ) * g φ

/-- Explicit integral formula for `kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_def (g : ℝ → ℝ) (θ : ℝ) :
    kuramotoLinearizedOp g θ =
      (2 * π)⁻¹ * ∫ φ in (0 : ℝ)..(2 * π), Real.cos (θ - φ) * g φ := by rfl

@[simp, grind =]
theorem kuramotoLinearizedOp_zero : kuramotoLinearizedOp 0 = 0 := by
  ext θ; simp [kuramotoLinearizedOp_def]

/-- Scalar-multiplication linearity of `kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_smul (c : ℝ) (g : ℝ → ℝ) :
    kuramotoLinearizedOp (c • g) = c • kuramotoLinearizedOp g := by
  ext θ
  simp only [kuramotoLinearizedOp_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun φ ↦ Real.cos (θ - φ) * (c * g φ)) = fun φ ↦ c * (Real.cos (θ - φ) * g φ) from
    funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]
  ring

/-- Additivity of `kuramotoLinearizedOp` on interval-integrable functions on `[0, 2π]`. -/
theorem kuramotoLinearizedOp_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 (2 * π)) (hg₂ : IntervalIntegrable g₂ volume 0 (2 * π)) :
    kuramotoLinearizedOp (g₁ + g₂) = kuramotoLinearizedOp g₁ + kuramotoLinearizedOp g₂ := by
  ext θ
  have hc : Continuous (fun φ ↦ Real.cos (θ - φ)) := by fun_prop
  simp only [kuramotoLinearizedOp_def, Pi.add_apply, mul_add]
  rw [intervalIntegral.integral_add (hg₁.continuousOn_mul hc.continuousOn)
    (hg₂.continuousOn_mul hc.continuousOn), mul_add]

/-- First-harmonic trigonometric decomposition of `kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_eq_cos_sin {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 (2 * π)) (θ : ℝ) :
    kuramotoLinearizedOp g θ =
      (2 * π)⁻¹ * ((∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * g φ) * Real.cos θ +
        (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * g φ) * Real.sin θ) := by
  have hcos := hg.continuousOn_mul Real.continuous_cos.continuousOn
  have hsin := hg.continuousOn_mul Real.continuous_sin.continuousOn
  rw [kuramotoLinearizedOp_def, show (fun φ ↦ Real.cos (θ - φ) * g φ) =
      fun φ ↦ Real.cos θ * (Real.cos φ * g φ) + Real.sin θ * (Real.sin φ * g φ) from
    funext fun φ ↦ by rw [Real.cos_sub]; ring,
    intervalIntegral.integral_add (hcos.const_mul _) (hsin.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma cint {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 (2 * π) :=
  hg.intervalIntegrable 0 (2 * π)

private lemma integral_cos_int_mul_two_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * φ) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * φ)) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) φ := by
      simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
    exact (h1.sin.div_const (k : ℝ)).congr_deriv (by field_simp [hk0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cint (by fun_prop))]
  have hsin : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
    have hp := Real.sin_periodic.int_mul k 0
    simpa [zsmul_eq_mul] using hp
  simp [hsin]

private lemma integral_sin_int_mul_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * φ) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun x ↦ -Real.cos ((k : ℝ) * x) / (k : ℝ)) (Real.sin ((k : ℝ) * φ)) φ := by
      intro φ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) φ := by
        simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
      exact (h1.cos.neg.div_const (k : ℝ)).congr_deriv (by field_simp [hk0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cint (by fun_prop))]
    have hcos : Real.cos ((k : ℝ) * (2 * π)) = 1 := by
      have hp := Real.cos_periodic.int_mul k 0
      rwa [zero_add, Real.cos_zero] at hp
    simp [hcos]

private lemma half_integral_cos_int_mul (m : ℤ) :
    (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * φ)) =
      if m = 0 then π else 0 := by
  split_ifs with hm
  · rw [hm]; simp
  · rw [integral_cos_int_mul_two_pi hm, mul_zero]

private lemma integral_cos_int_mul_cos_int {j k : ℤ} :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ) =
      (if j = k then π else 0) + (if j + k = 0 then π else 0) := by
  have heq : (fun φ : ℝ ↦ Real.cos ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.cos (((j - k : ℤ) : ℝ) * φ) +
        (1 / 2 : ℝ) * Real.cos (((j + k : ℤ) : ℝ) * φ) := funext fun φ ↦ by
    push_cast
    rw [show ((j : ℝ) - (k : ℝ)) * φ = (j : ℝ) * φ - (k : ℝ) * φ by ring,
      show ((j : ℝ) + (k : ℝ)) * φ = (j : ℝ) * φ + (k : ℝ) * φ by ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [heq, intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    half_integral_cos_int_mul, half_integral_cos_int_mul]
  simp only [sub_eq_zero]

private lemma integral_sin_int_mul_cos_int (j k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ) = 0 := by
  have heq : (fun φ : ℝ ↦ Real.sin ((j : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.sin (((j + k : ℤ) : ℝ) * φ) +
        (1 / 2 : ℝ) * Real.sin (((j - k : ℤ) : ℝ) * φ) := funext fun φ ↦ by
    push_cast
    rw [show ((j : ℝ) + (k : ℝ)) * φ = (j : ℝ) * φ + (k : ℝ) * φ by ring,
      show ((j : ℝ) - (k : ℝ)) * φ = (j : ℝ) * φ - (k : ℝ) * φ by ring, Real.sin_add, Real.sin_sub]
    ring
  rw [heq, intervalIntegral.integral_add (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_int_mul_two_pi, integral_sin_int_mul_two_pi]
  simp

private lemma integral_sin_int_mul_sin_int {j k : ℤ} :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ) =
      (if j = k then π else 0) - (if j + k = 0 then π else 0) := by
  have heq : (fun φ : ℝ ↦ Real.sin ((j : ℝ) * φ) * Real.sin ((k : ℝ) * φ)) =
      fun φ ↦ (1 / 2 : ℝ) * Real.cos (((j - k : ℤ) : ℝ) * φ) -
        (1 / 2 : ℝ) * Real.cos (((j + k : ℤ) : ℝ) * φ) := funext fun φ ↦ by
    push_cast
    rw [show ((j : ℝ) - (k : ℝ)) * φ = (j : ℝ) * φ - (k : ℝ) * φ by ring,
      show ((j : ℝ) + (k : ℝ)) * φ = (j : ℝ) * φ + (k : ℝ) * φ by ring, Real.cos_sub, Real.cos_add]
    ring
  rw [heq, intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    half_integral_cos_int_mul, half_integral_cos_int_mul]
  simp only [sub_eq_zero]

private lemma integral_cos_sq_two_pi : ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.cos φ = π := by
  simpa using integral_cos_int_mul_cos_int (j := 1) (k := 1)

private lemma integral_sin_sq_two_pi : ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.sin φ = π := by
  simpa using integral_sin_int_mul_sin_int (j := 1) (k := 1)

private lemma integral_cos_mul_sin_two_pi :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.sin φ = 0 := by
  have h := integral_sin_int_mul_cos_int 1 1
  simpa [mul_comm] using h

/-- $\sin\theta$ is an unstable eigenfunction of `kuramotoLinearizedOp` with eigenvalue
$\frac{1}{2}$. -/
theorem kuramotoLinearizedOp_sin : kuramotoLinearizedOp Real.sin = (1 / 2 : ℝ) • Real.sin := by
  ext θ
  rw [kuramotoLinearizedOp_eq_cos_sin (cint Real.continuous_sin),
    integral_cos_mul_sin_two_pi, integral_sin_sq_two_pi]
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, zero_add]
  field_simp [Real.pi_ne_zero]

/-- $\cos\theta$ is an unstable eigenfunction of `kuramotoLinearizedOp` with eigenvalue
$\frac{1}{2}$. -/
theorem kuramotoLinearizedOp_cos : kuramotoLinearizedOp Real.cos = (1 / 2 : ℝ) • Real.cos := by
  ext θ
  rw [kuramotoLinearizedOp_eq_cos_sin (cint Real.continuous_cos), integral_cos_sq_two_pi,
    show (fun φ ↦ Real.sin φ * Real.cos φ) = fun φ ↦ Real.cos φ * Real.sin φ from
      funext fun _ ↦ mul_comm _ _, integral_cos_mul_sin_two_pi]
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
  field_simp [Real.pi_ne_zero]

/-- The constant mode $1$ lies in the central kernel of `kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_one : kuramotoLinearizedOp (fun _ ↦ 1) = 0 := by
  ext θ
  rw [kuramotoLinearizedOp_eq_cos_sin (cint continuous_const)]
  have hc : (∫ φ in (0 : ℝ)..(2 * π), Real.cos φ) = 0 := by
    simpa using integral_cos_int_mul_two_pi (k := 1) one_ne_zero
  have hs : (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ) = 0 := by
    simpa using integral_sin_int_mul_two_pi 1
  simp [hc, hs]

/-- Higher sine modes $\theta \mapsto \sin(n\theta)$ for $n \ge 2$ lie in the kernel of
`kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_sin_mul {n : ℕ} (hn : 2 ≤ n) :
    kuramotoLinearizedOp (fun θ ↦ Real.sin ((n : ℝ) * θ)) = 0 := by
  ext θ
  rw [kuramotoLinearizedOp_eq_cos_sin (cint (by fun_prop))]
  have hc : (∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.sin ((n : ℝ) * φ)) = 0 := by
    have h := integral_sin_int_mul_cos_int n 1
    simpa [mul_comm] using h
  have hs : (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.sin ((n : ℝ) * φ)) = 0 := by
    have h := integral_sin_int_mul_sin_int (j := 1) (k := n)
    have hne1 : (1 : ℤ) ≠ (n : ℤ) := by omega
    have hne2 : (1 : ℤ) + (n : ℤ) ≠ 0 := by omega
    simpa [hne1, hne2] using h
  rw [hc, hs]; simp

/-- Higher cosine modes $\theta \mapsto \cos(n\theta)$ for $n \ge 2$ lie in the kernel of
`kuramotoLinearizedOp`. -/
theorem kuramotoLinearizedOp_cos_mul {n : ℕ} (hn : 2 ≤ n) :
    kuramotoLinearizedOp (fun θ ↦ Real.cos ((n : ℝ) * θ)) = 0 := by
  ext θ
  rw [kuramotoLinearizedOp_eq_cos_sin (cint (by fun_prop))]
  have hc : (∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * Real.cos ((n : ℝ) * φ)) = 0 := by
    have h := integral_cos_int_mul_cos_int (j := 1) (k := n)
    have hne1 : (1 : ℤ) ≠ (n : ℤ) := by omega
    have hne2 : (1 : ℤ) + (n : ℤ) ≠ 0 := by omega
    simpa [hne1, hne2] using h
  have hs : (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * Real.cos ((n : ℝ) * φ)) = 0 := by
    simpa using integral_sin_int_mul_cos_int 1 n
  rw [hc, hs]; simp

/-- Linearization derivative identity at the incoherent equilibrium $\frac{1}{2\pi}$:
differentiating the homogeneous Kuramoto transport term along $\frac{1}{2\pi} + \varepsilon h$
at $\varepsilon = 0$ yields `kuramotoLinearizedOp h`. -/
theorem hasDerivAt_kuramotoLinearizedOp {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (θ : ℝ) :
    HasDerivAt (fun ε ↦ deriv (fun x ↦ ((2 * π)⁻¹ + ε * h x) *
      ∫ φ in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ + ε * h φ) * Real.sin (x - φ)) θ)
      (kuramotoLinearizedOp h θ) 0 := by
  have hh_cont : Continuous h := hh.continuous
  let A : ℝ := ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * h φ
  let B : ℝ := ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * h φ
  let S : ℝ → ℝ := fun x ↦ A * Real.sin x - B * Real.cos x
  have hsin_zero : ∀ x : ℝ, ∫ φ in (0 : ℝ)..(2 * π), (2 * π)⁻¹ * Real.sin (x - φ) = 0 := by
    intro x
    have hc1 : (∫ φ in (0 : ℝ)..(2 * π), Real.cos φ) = 0 := by
      simpa using integral_cos_int_mul_two_pi (k := 1) one_ne_zero
    have hs1 : (∫ φ in (0 : ℝ)..(2 * π), Real.sin φ) = 0 := by
      simpa using integral_sin_int_mul_two_pi 1
    rw [show (fun φ : ℝ ↦ (2 * π)⁻¹ * Real.sin (x - φ)) =
        fun φ ↦ ((2 * π)⁻¹ * Real.sin x) * Real.cos φ -
          ((2 * π)⁻¹ * Real.cos x) * Real.sin φ from funext fun φ ↦ by rw [Real.sin_sub]; ring,
      intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc1, hs1]
    simp
  have hS_eq : ∀ x : ℝ, ∫ φ in (0 : ℝ)..(2 * π), h φ * Real.sin (x - φ) = S x := fun x ↦ by
    rw [show (fun φ ↦ h φ * Real.sin (x - φ)) =
        fun φ ↦ Real.sin x * (Real.cos φ * h φ) - Real.cos x * (Real.sin φ * h φ) from
      funext fun φ ↦ by rw [Real.sin_sub]; ring,
      intervalIntegral.integral_sub (cint (by fun_prop)) (cint (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [S, A, B]; ring
  have hinner : ∀ ε x : ℝ,
      (∫ φ in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ + ε * h φ) * Real.sin (x - φ)) = ε * S x := by
    intro ε x
    have h1 : IntervalIntegrable (fun φ ↦ (2 * π)⁻¹ * Real.sin (x - φ)) volume 0 (2 * π) :=
      cint (by fun_prop)
    have h2 : IntervalIntegrable (fun φ ↦ ε * (h φ * Real.sin (x - φ))) volume 0 (2 * π) :=
      cint (by fun_prop)
    rw [show (fun φ ↦ ((2 * π)⁻¹ + ε * h φ) * Real.sin (x - φ)) =
        fun φ ↦ (2 * π)⁻¹ * Real.sin (x - φ) + ε * (h φ * Real.sin (x - φ)) from
      funext fun _ ↦ by ring,
      intervalIntegral.integral_add h1 h2, hsin_zero x, zero_add,
      intervalIntegral.integral_const_mul, hS_eq x]
  have hderiv_eval : ∀ ε : ℝ,
      deriv (fun x ↦ ((2 * π)⁻¹ + ε * h x) *
        ∫ φ in (0 : ℝ)..(2 * π), ((2 * π)⁻¹ + ε * h φ) * Real.sin (x - φ)) θ =
      ε * kuramotoLinearizedOp h θ +
        (ε * ε) * (deriv h θ * S θ + h θ * (A * Real.cos θ + B * Real.sin θ)) := by
    intro ε
    simp_rw [hinner ε]
    have hf1 : HasDerivAt (fun x ↦ (2 * π)⁻¹ + ε * h x) (ε * deriv h θ) θ := by
      simpa using (((hh.differentiable one_ne_zero θ).hasDerivAt).const_mul ε).const_add (2 * π)⁻¹
    have hf2 : HasDerivAt (fun x ↦ ε * S x) (ε * (A * Real.cos θ + B * Real.sin θ)) θ :=
      (((Real.hasDerivAt_sin θ).const_mul A).sub ((Real.hasDerivAt_cos θ).const_mul B)
        |>.congr_deriv (by ring)).const_mul ε
    have hmul : HasDerivAt (fun x ↦ ((2 * π)⁻¹ + ε * h x) * (ε * S x))
        (ε * deriv h θ * (ε * S θ) +
          ((2 * π)⁻¹ + ε * h θ) * (ε * (A * Real.cos θ + B * Real.sin θ))) θ := hf1.mul hf2
    rw [hmul.deriv, kuramotoLinearizedOp_eq_cos_sin (cint hh_cont) θ]
    dsimp [A, B]; ring
  simp_rw [hderiv_eval]
  let C₂ : ℝ := deriv h θ * S θ + h θ * (A * Real.cos θ + B * Real.sin θ)
  have hp1 : HasDerivAt (fun ε : ℝ ↦ ε * kuramotoLinearizedOp h θ)
      (kuramotoLinearizedOp h θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (kuramotoLinearizedOp h θ)
  have hp2 : HasDerivAt (fun ε : ℝ ↦ (ε * ε) * C₂) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const C₂).congr_deriv
      (by dsimp; ring)
  exact ((hp1.add hp2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (add_zero _)

/-- Zero-mean $2\pi$-periodic continuous perturbations of $\frac{1}{2\pi}$ that remain strictly
positive define genuine periodic probability densities. -/
theorem isPeriodicProbDensity_inv_two_pi_add_perturbation {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h (2 * π)) (hh_mean : ∫ φ in (0 : ℝ)..(2 * π), h φ = 0) {ε : ℝ}
    (hpos : ∀ θ, 0 < (2 * π)⁻¹ + ε * h θ) :
    IsPeriodicProbDensity (fun θ ↦ (2 * π)⁻¹ + ε * h θ) := by
  refine ⟨continuous_const.add (continuous_const.mul hh_cont), fun θ ↦ by simp [hh_per θ], hpos, ?_⟩
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (2 * π)⁻¹) volume 0 (2 * π) := cint continuous_const
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ ε * h θ) volume 0 (2 * π) :=
    cint (continuous_const.mul hh_cont)
  dsimp only
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hh_mean]
  simp only [smul_eq_mul, sub_zero, mul_zero, add_zero]
  exact mul_inv_cancel₀ (by positivity)

private lemma memLp_two_Icc_two_pi {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Icc 0 (2 * π))) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

/-- The $L^2([0, 2\pi])$ representative of $\cos\theta$. -/
noncomputable def kuramotoCosLp : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) :=
  (memLp_two_Icc_two_pi Real.continuous_cos).toLp Real.cos

/-- The $L^2([0, 2\pi])$ representative of $\sin\theta$. -/
noncomputable def kuramotoSinLp : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) :=
  (memLp_two_Icc_two_pi Real.continuous_sin).toLp Real.sin

private lemma inner_toLp_eq_intervalIntegral {u : ℝ → ℝ} (hu : Continuous u)
    (v : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π)))) :
    ⟪(memLp_two_Icc_two_pi hu).toLp u, v⟫_ℝ =
      ∫ φ in (0 : ℝ)..(2 * π), u φ * (v : ℝ → ℝ) φ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le (by positivity),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_Icc_two_pi hu).coeFn_toLp] with φ hφ
  simp [RCLike.inner_apply, hφ, mul_comm]

private lemma inner_toLp_toLp {u w : ℝ → ℝ} (hu : Continuous u) (hw : Continuous w) :
    ⟪(memLp_two_Icc_two_pi hu).toLp u, (memLp_two_Icc_two_pi hw).toLp w⟫_ℝ =
      ∫ φ in (0 : ℝ)..(2 * π), u φ * w φ := by
  rw [inner_toLp_eq_intervalIntegral hu, intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_Icc_two_pi hw).coeFn_toLp] with φ hφ
  rw [hφ]

/-- Bounded continuous linear realization of `kuramotoLinearizedOp` on the real Hilbert space
$L^2([0, 2\pi])$. -/
noncomputable def kuramotoLinearizedCLM :
    Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) →L[ℝ] Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) :=
  (2 * π)⁻¹ • (InnerProductSpace.rankOne ℝ kuramotoCosLp kuramotoCosLp +
    InnerProductSpace.rankOne ℝ kuramotoSinLp kuramotoSinLp)

/-- Explicit rank-two inner-product formula for `kuramotoLinearizedCLM`. -/
theorem kuramotoLinearizedCLM_def (g : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π)))) :
    kuramotoLinearizedCLM g =
      (2 * π)⁻¹ • (⟪kuramotoCosLp, g⟫_ℝ • kuramotoCosLp +
        ⟪kuramotoSinLp, g⟫_ℝ • kuramotoSinLp) := by
  simp [kuramotoLinearizedCLM, InnerProductSpace.rankOne_apply]

/-- On $L^2([0, 2\pi])$, `kuramotoLinearizedCLM g` represents `kuramotoLinearizedOp g` almost
everywhere with respect to Lebesgue measure on $[0, 2\pi]$. -/
theorem kuramotoLinearizedCLM_coeFn_ae (g : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π)))) :
    (kuramotoLinearizedCLM g : ℝ → ℝ) =ᵐ[volume.restrict (Icc 0 (2 * π))]
      kuramotoLinearizedOp g := by
  have hg_int : IntervalIntegrable g volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
    let oneFn : ℝ → ℝ := fun _ ↦ 1
    have honeMem : MemLp oneFn 2 (volume.restrict (Icc 0 (2 * π))) :=
      memLp_two_Icc_two_pi continuous_const
    have hone := L2.integrable_inner (𝕜 := ℝ) (honeMem.toLp oneFn) g
    refine hone.congr ?_
    filter_upwards [honeMem.coeFn_toLp] with φ hφ
    rw [RCLike.inner_apply, hφ]
    simp [oneFn]
  have hcos_in : ⟪kuramotoCosLp, g⟫_ℝ = ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * g φ :=
    inner_toLp_eq_intervalIntegral Real.continuous_cos g
  have hsin_in : ⟪kuramotoSinLp, g⟫_ℝ = ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * g φ :=
    inner_toLp_eq_intervalIntegral Real.continuous_sin g
  rw [kuramotoLinearizedCLM_def, hcos_in, hsin_in]
  let ac := ∫ φ in (0 : ℝ)..(2 * π), Real.cos φ * g φ
  let as := ∫ φ in (0 : ℝ)..(2 * π), Real.sin φ * g φ
  filter_upwards [Lp.coeFn_smul ((2 * π)⁻¹ : ℝ) (ac • kuramotoCosLp + as • kuramotoSinLp),
    Lp.coeFn_add (ac • kuramotoCosLp) (as • kuramotoSinLp),
    Lp.coeFn_smul ac kuramotoCosLp, Lp.coeFn_smul as kuramotoSinLp,
    (memLp_two_Icc_two_pi Real.continuous_cos).coeFn_toLp,
    (memLp_two_Icc_two_pi Real.continuous_sin).coeFn_toLp] with θ e1 e2 e3 e4 ec es
  rw [e1, Pi.smul_apply, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply,
    show kuramotoCosLp = (memLp_two_Icc_two_pi Real.continuous_cos).toLp Real.cos from rfl,
    show kuramotoSinLp = (memLp_two_Icc_two_pi Real.continuous_sin).toLp Real.sin from rfl,
    ec, es, kuramotoLinearizedOp_eq_cos_sin hg_int θ]
  simp [smul_eq_mul, ac, as]

private lemma inner_kuramotoCosLp_self : ⟪kuramotoCosLp, kuramotoCosLp⟫_ℝ = π := by
  rw [kuramotoCosLp, inner_toLp_toLp Real.continuous_cos Real.continuous_cos,
    integral_cos_sq_two_pi]

private lemma inner_kuramotoSinLp_self : ⟪kuramotoSinLp, kuramotoSinLp⟫_ℝ = π := by
  rw [kuramotoSinLp, inner_toLp_toLp Real.continuous_sin Real.continuous_sin,
    integral_sin_sq_two_pi]

private lemma inner_kuramotoCosLp_sinLp : ⟪kuramotoCosLp, kuramotoSinLp⟫_ℝ = 0 := by
  rw [kuramotoCosLp, kuramotoSinLp, inner_toLp_toLp Real.continuous_cos Real.continuous_sin,
    integral_cos_mul_sin_two_pi]

private lemma inner_kuramotoSinLp_cosLp : ⟪kuramotoSinLp, kuramotoCosLp⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_kuramotoCosLp_sinLp]

private lemma kuramotoLinearizedCLM_cosLp :
    kuramotoLinearizedCLM kuramotoCosLp = (1 / 2 : ℝ) • kuramotoCosLp := by
  rw [kuramotoLinearizedCLM_def, inner_kuramotoCosLp_self, inner_kuramotoSinLp_cosLp, zero_smul,
    add_zero, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero]

private lemma kuramotoLinearizedCLM_sinLp :
    kuramotoLinearizedCLM kuramotoSinLp = (1 / 2 : ℝ) • kuramotoSinLp := by
  rw [kuramotoLinearizedCLM_def, inner_kuramotoCosLp_sinLp, inner_kuramotoSinLp_self, zero_smul,
    zero_add, smul_smul]
  congr 1; field_simp [Real.pi_ne_zero]

/-- `kuramotoLinearizedCLM` satisfies $L^2 = \frac{1}{2} L$, i.e., $2L$ is an orthogonal
projection. -/
theorem kuramotoLinearizedCLM_comp_self :
    kuramotoLinearizedCLM.comp kuramotoLinearizedCLM = (1 / 2 : ℝ) • kuramotoLinearizedCLM := by
  ext g : 1
  change kuramotoLinearizedCLM (kuramotoLinearizedCLM g) = (1 / 2 : ℝ) • kuramotoLinearizedCLM g
  nth_rw 2 [kuramotoLinearizedCLM_def]
  rw [map_smul, map_add, map_smul, map_smul, kuramotoLinearizedCLM_cosLp,
    kuramotoLinearizedCLM_sinLp, kuramotoLinearizedCLM_def]
  module

/-- Self-adjointness of `kuramotoLinearizedCLM` on the Hilbert space $L^2([0, 2\pi])$. -/
theorem isSelfAdjoint_kuramotoLinearizedCLM : IsSelfAdjoint kuramotoLinearizedCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']; simp [kuramotoLinearizedCLM]

private lemma eigenspace_kuramotoLinearizedCLM_eq_span :
    Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
      (Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))))) (1 / 2 : ℝ) =
      Submodule.span ℝ (Set.range ![kuramotoCosLp, kuramotoSinLp]) := by
  apply le_antisymm
  · intro g hg
    rw [Module.End.mem_eigenspace_iff] at hg
    have hg_eq : g = (2 : ℝ) • kuramotoLinearizedCLM g := by
      change kuramotoLinearizedCLM g = (1 / 2 : ℝ) • g at hg
      rw [hg, smul_smul]; norm_num
    rw [hg_eq, kuramotoLinearizedCLM_def, smul_smul, smul_add, smul_smul, smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]; exact kuramotoLinearizedCLM_cosLp
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]; exact kuramotoLinearizedCLM_sinLp

private lemma linearIndependent_kuramotoCosLp_sinLp :
    LinearIndependent ℝ ![kuramotoCosLp, kuramotoSinLp] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  fin_cases i
  · have h := congr_arg (fun v ↦ ⟪kuramotoCosLp, v⟫_ℝ) hc
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
      inner_kuramotoCosLp_self, inner_kuramotoCosLp_sinLp] at h
    exact (mul_eq_zero.1 (by linarith : c 0 * π = 0)).resolve_right Real.pi_ne_zero
  · have h := congr_arg (fun v ↦ ⟪kuramotoSinLp, v⟫_ℝ) hc
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
      inner_kuramotoSinLp_cosLp, inner_kuramotoSinLp_self] at h
    exact (mul_eq_zero.1 (by linarith : c 1 * π = 0)).resolve_right Real.pi_ne_zero

/-- Finite-dimensionality of the unstable eigenspace of `kuramotoLinearizedCLM` at eigenvalue
$\frac{1}{2}$. -/
theorem finiteDimensional_eigenspace_kuramotoLinearizedCLM :
    FiniteDimensional ℝ (Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
      (Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))))) (1 / 2 : ℝ)) := by
  rw [eigenspace_kuramotoLinearizedCLM_eq_span]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range ![kuramotoCosLp, kuramotoSinLp])

/-- The unstable eigenspace of `kuramotoLinearizedCLM` at eigenvalue $\frac{1}{2}$ has dimension
$2$, spanned by $\cos\theta$ and $\sin\theta$. -/
theorem finrank_eigenspace_kuramotoLinearizedCLM :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoLinearizedCLM : Module.End ℝ
      (Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))))) (1 / 2 : ℝ)) = 2 := by
  rw [eigenspace_kuramotoLinearizedCLM_eq_span,
    finrank_span_eq_card linearIndependent_kuramotoCosLp_sinLp]
  simp

/-- The central kernel of `kuramotoLinearizedCLM` on $L^2([0, 2\pi])$ is infinite-dimensional,
containing all higher Fourier cosine modes $\cos((k + 2)\theta)$ for $k \in \mathbb{N}$. -/
theorem not_finiteDimensional_ker_kuramotoLinearizedCLM :
    ¬ FiniteDimensional ℝ (LinearMap.ker (kuramotoLinearizedCLM :
      Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) →ₗ[ℝ]
        Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))))) := by
  let kerSub := LinearMap.ker (kuramotoLinearizedCLM :
    Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))))
  have modeCont (k : ℕ) :
      Continuous (fun θ : ℝ ↦ Real.cos ((((k : ℤ) + 2 : ℤ) : ℝ) * θ)) := by fun_prop
  let mode (k : ℕ) : Lp ℝ 2 (volume.restrict (Icc 0 (2 * π))) :=
    (memLp_two_Icc_two_pi (modeCont k)).toLp (fun θ ↦ Real.cos ((((k : ℤ) + 2 : ℤ) : ℝ) * θ))
  have hmem_ker : ∀ k : ℕ, mode k ∈ kerSub := fun k ↦ by
    rw [LinearMap.mem_ker]; change kuramotoLinearizedCLM (mode k) = 0
    rw [kuramotoLinearizedCLM_def]
    have hc : ⟪kuramotoCosLp, mode k⟫_ℝ = 0 := by
      dsimp [kuramotoCosLp, mode]
      rw [inner_toLp_toLp Real.continuous_cos (modeCont k)]
      have h := integral_cos_int_mul_cos_int (j := 1) (k := (k : ℤ) + 2)
      have hne1 : (1 : ℤ) ≠ (k : ℤ) + 2 := by omega
      have hne2 : (1 : ℤ) + ((k : ℤ) + 2) ≠ 0 := by omega
      simpa [hne1, hne2] using h
    have hs : ⟪kuramotoSinLp, mode k⟫_ℝ = 0 := by
      dsimp [kuramotoSinLp, mode]
      rw [inner_toLp_toLp Real.continuous_sin (modeCont k)]
      simpa using integral_sin_int_mul_cos_int 1 ((k : ℤ) + 2)
    rw [hc, hs]; simp
  have hinner_mode : ∀ j k : ℕ, ⟪mode j, mode k⟫_ℝ = if j = k then π else 0 := fun j k ↦ by
    dsimp [mode]
    rw [inner_toLp_toLp (modeCont j) (modeCont k)]
    have h := integral_cos_int_mul_cos_int (j := (j : ℤ) + 2) (k := (k : ℤ) + 2)
    have hsum : ((j : ℤ) + 2) + ((k : ℤ) + 2) ≠ 0 := by omega
    have heq_iff : ((j : ℤ) + 2 = (k : ℤ) + 2) ↔ j = k := by omega
    rw [h]; simp [hsum, heq_iff]
  let kerMode : ℕ → kerSub := fun k ↦ ⟨mode k, hmem_ker k⟩
  have hli : LinearIndependent ℝ kerMode := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hval : ∑ j ∈ s, c j • mode j = 0 := by simpa using congr_arg Subtype.val hc
    have hin : ⟪mode i, ∑ j ∈ s, c j • mode j⟫_ℝ = 0 := by rw [hval, inner_zero_right]
    rw [inner_sum] at hin
    have hterm : ∀ j ∈ s, ⟪mode i, c j • mode j⟫_ℝ = if i = j then c i * π else 0 := fun j _ ↦ by
      rw [inner_smul_right, hinner_mode i j]; split_ifs with hij <;> simp [hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i] at hin
    simp only [hi, ↓reduceIte] at hin
    exact (mul_eq_zero.1 hin).resolve_right Real.pi_ne_zero
  intro hfin
  have : Module.Finite ℝ kerSub := hfin
  exact Module.Finite.not_linearIndependent_of_infinite kerMode hli

end Papers.arxiv_2511_03833

end
