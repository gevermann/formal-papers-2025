module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions and Stability Hierarchy for Parabolic Equations in Non-Cylindrical Domains

This module defines the moving-boundary domains, parabolic initial-boundary value problems,
weighted degenerate norm, and the three $L^\infty$-stability notions (exponential, subexponential,
and polynomial stability) from Section 1 and Section 3.1 of Lingyang Liu,
*"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`), and
proves the strict implication hierarchy among them.

## Main declarations

- `Papers.arxiv_2511_05783.movingBoundary`: the moving right boundary `l(t) = L₀ (1 + k t)^γ`.
- `Papers.arxiv_2511_05783.spatialSlice`,
  `Papers.arxiv_2511_05783.nonCylindricalDomain`,
  `Papers.arxiv_2511_05783.nonCylindricalRegion`,
  `Papers.arxiv_2511_05783.closedNonCylindricalDomain`,
  `Papers.arxiv_2511_05783.parabolicBoundary`: non-cylindrical space-time domains and their
  parabolic boundaries.
- `Papers.arxiv_2511_05783.cylindricalDomain`,
  `Papers.arxiv_2511_05783.cylindricalParabolicBoundary`,
  `Papers.arxiv_2511_05783.weightedDegenerateNormSq`,
  `Papers.arxiv_2511_05783.weightedDegenerateNorm`,
  `Papers.arxiv_2511_05783.not_integrableOn_inv_rpow_of_one_le`: cylindrical domain, weighted
  Sobolev norm `‖u‖_ℬ`, and trace-threshold integrability breakdown for `α ≥ 1`.
- `Papers.arxiv_2511_05783.IsNoncylindricalParabolicSol`,
  `Papers.arxiv_2511_05783.IsCylindricalDegenerateSol`,
  `Papers.arxiv_2511_05783.IsSystemSolution`: solution predicates for the moving-boundary
  and cylindrical parabolic systems.
- `Papers.arxiv_2511_05783.IsExponentiallyStable`,
  `Papers.arxiv_2511_05783.IsSubexponentiallyStable`,
  `Papers.arxiv_2511_05783.IsPolynomiallyStable`,
  `Papers.arxiv_2511_05783.IsLInftyStable`: stability definitions and hierarchy theorems.

## Source correspondence

- `Manuscript.tex`, Section 1:
  - Equation `\eqref{e1}` (lines 310–319): `movingBoundary`, `spatialSlice`,
    `nonCylindricalRegion`, `IsSystemSolution`.
  - Definition 1.1 (lines 325–339): `IsExponentiallyStable`, `IsSubexponentiallyStable`,
    `IsPolynomiallyStable`.
  - Remark 1.1 (lines 340–342): `IsExponentiallyStable.toIsSubexponentiallyStable`,
    `IsSubexponentiallyStable.toIsPolynomiallyStable`, `IsPolynomiallyStable.toIsLInftyStable`.
- `Manuscript.tex`, Section 2:
  - Equation `\eqref{e2.1}` (lines 392–404): `nonCylindricalDomain`, `parabolicBoundary`,
    `IsNoncylindricalParabolicSol`.
- `Manuscript.tex`, Section 3:
  - Equation `\eqref{e4.1}` (lines 721–729): `cylindricalDomain`, `cylindricalParabolicBoundary`,
    `IsCylindricalDegenerateSol`.
  - Definition 3.1 (lines 732–741): `weightedDegenerateNormSq`, `weightedDegenerateNorm`.
  - Remark `\ref{t}` (lines 744–746): `not_integrableOn_inv_rpow_of_one_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2511_05783

/-! ### Moving-Boundary and Cylindrical Space-Time Domains -/

/-- The moving right boundary `l(t) = L₀ (1 + k t)^γ` for `t ≥ 0`. -/
noncomputable def movingBoundary (L₀ k γ t : ℝ) : ℝ :=
  L₀ * (1 + k * t) ^ γ

theorem movingBoundary_def (L₀ k γ t : ℝ) :
    movingBoundary L₀ k γ t = L₀ * (1 + k * t) ^ γ :=
  rfl

@[simp]
theorem movingBoundary_zero (L₀ k γ : ℝ) :
    movingBoundary L₀ k γ 0 = L₀ := by
  simp [movingBoundary]

theorem movingBoundary_pos {L₀ k γ t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t) :
    0 < movingBoundary L₀ k γ t := by
  rw [movingBoundary_def]
  have h1 : 0 < 1 + k * t := by nlinarith
  exact mul_pos hL₀ (rpow_pos_of_pos h1 γ)

theorem movingBoundary_le_initial {L₀ k γ t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : γ ≤ 0)
    (ht : 0 ≤ t) :
    movingBoundary L₀ k γ t ≤ L₀ := by
  rw [movingBoundary_def]
  have h1 : 1 ≤ 1 + k * t := by nlinarith
  have hrpow : (1 + k * t) ^ γ ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 hγ
  nlinarith

theorem initial_le_movingBoundary {L₀ k γ t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 ≤ γ)
    (ht : 0 ≤ t) :
    L₀ ≤ movingBoundary L₀ k γ t := by
  rw [movingBoundary_def]
  have h1 : 1 ≤ 1 + k * t := by nlinarith
  have hrpow : 1 ≤ (1 + k * t) ^ γ := one_le_rpow h1 hγ
  nlinarith

theorem movingBoundary_le_movingBoundary {L₀ k γ₁ γ₂ t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ : γ₁ ≤ γ₂) (ht : 0 ≤ t) :
    movingBoundary L₀ k γ₁ t ≤ movingBoundary L₀ k γ₂ t := by
  rw [movingBoundary_def, movingBoundary_def]
  have h1 : 1 ≤ 1 + k * t := by nlinarith
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1 hγ) hL₀.le

theorem differentiableAt_movingBoundary {L₀ k γ t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    DifferentiableAt ℝ (movingBoundary L₀ k γ) t := by
  have h1 : 0 < 1 + k * t := by nlinarith
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add 1
  have hrpow := hbase.rpow_const (p := γ) (Or.inl h1.ne')
  exact (hrpow.const_mul L₀).differentiableAt

theorem deriv_movingBoundary {L₀ k γ t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    deriv (movingBoundary L₀ k γ) t = L₀ * γ * k * (1 + k * t) ^ (γ - 1) := by
  have h1 : 0 < 1 + k * t := by nlinarith
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add 1
  have hrpow := hbase.rpow_const (p := γ) (Or.inl h1.ne')
  unfold movingBoundary
  rw [(hrpow.const_mul L₀).deriv]
  ring

/-- The spatial interval `Ω_t = (0, l(t))` at time `t`. -/
def spatialSlice (l : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  Ioo 0 (l t)

/-- The finite-horizon open non-cylindrical space-time domain
`Q_T^l = {(x, t) : x ∈ (0, l(t)), t ∈ (0, T)}`. -/
def nonCylindricalDomain (l : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo 0 T ∧ p.1 ∈ Ioo 0 (l p.2)}

/-- The infinite-horizon open non-cylindrical space-time domain
`Q_t = {(x, s) : x ∈ (0, l(s)), s ∈ (0, ∞)}`. -/
def nonCylindricalRegion (l : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.2 ∧ p.1 ∈ Ioo 0 (l p.2)}

/-- The closed finite-horizon non-cylindrical domain
`\overline{Q_T^l} = {(x, t) : x ∈ [0, l(t)], t ∈ [0, T]}`. -/
def closedNonCylindricalDomain (l : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (l p.2)}

/-- The parabolic boundary `Γ_T = ([0, l(0)] × {0}) ∪ ({0} × [0, T]) ∪ {(l(t), t) : t ∈ [0, T]}`
of `Q_T^l`. -/
def parabolicBoundary (l : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 (l 0) ×ˢ {0}) ∪ ((fun t ↦ ((0 : ℝ), t)) '' Icc 0 T) ∪ ((fun t ↦ (l t, t)) '' Icc 0 T)

/-- The open cylindrical space-time domain `Q_T = (0, 1) × (0, T)`. -/
def cylindricalDomain (T : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo 0 T

/-- The parabolic boundary `∂_p Q_T = ([0, 1] × {0}) ∪ ({0, 1} × [0, T])` of `Q_T`. -/
def cylindricalParabolicBoundary (T : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ {0}) ∪ ({0, 1} ×ˢ Icc 0 T)

/-! ### Weighted Space `ℬ` and Trace Threshold -/

/-- The squared weighted norm `∬_{Q_T} a(x, t) (|u|^2 + |u_x|^2) dx dt` defining the space `ℬ`
in Definition 3.1. -/
noncomputable def weightedDegenerateNormSq (a : ℝ → ℝ → ℝ) (T : ℝ) (u ux : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in cylindricalDomain T, a p.1 p.2 * (u p.1 p.2 ^ 2 + ux p.1 p.2 ^ 2)

/-- The weighted norm `‖u‖_ℬ = (∬_{Q_T} a(x, t) (|u|^2 + |u_x|^2) dx dt)^{1/2}` from
Definition 3.1. -/
noncomputable def weightedDegenerateNorm (a : ℝ → ℝ → ℝ) (T : ℝ) (u ux : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (weightedDegenerateNormSq a T u ux)

/-- Trace threshold remark (`Remark \ref{t}`): for `α ≥ 1`, `x ↦ x ^ (-α)` fails to be integrable on
`(0, 1)`, explaining why boundary traces at `x = 0` exist for `0 ≤ α < 1` and break down for
`α ≥ 1`. -/
theorem not_integrableOn_inv_rpow_of_one_le {α : ℝ} (hα : 1 ≤ α) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo 0 1) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  linarith

/-! ### Classical and System Solution Predicates -/

/-- A classical solution `y(x, t)` to the nondegenerate parabolic system (2.1),
`y_t - (a y_x)_x = 0` on `Q_T^l`, with continuous extension to `\overline{Q_T^l}`,
square-integrable spatial derivative on each time slice, and the homogeneous-Dirichlet energy
dissipation identity `d/dt ∫_0^{l(t)} y(x, t)^2 dx = -2 ∫_0^{l(t)} a(x, t) y_x(x, t)^2 dx`
matching system (2.1). -/
def IsNoncylindricalParabolicSol (l : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (T : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain l T) ∧
  (∀ p ∈ nonCylindricalDomain l T,
    ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
    DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
    DifferentiableAt ℝ (fun x ↦ a x p.2 * deriv (fun ξ ↦ y ξ p.2) x) p.1 ∧
    deriv (fun t ↦ y p.1 t) p.2 - deriv (fun x ↦ a x p.2 * deriv (fun ξ ↦ y ξ p.2) x) p.1 = 0) ∧
  (∀ t ∈ Ioo 0 T,
    IntegrableOn (fun x ↦ deriv (fun ξ ↦ y ξ t) x) (Ioo 0 (l t)) ∧
    IntegrableOn (fun x ↦ deriv (fun ξ ↦ y ξ t) x ^ 2) (Ioo 0 (l t))) ∧
  (∀ t ∈ Ioo 0 T,
    DifferentiableAt ℝ (fun s ↦ ∫ x in Ioo 0 (l s), y x s ^ 2) t ∧
    deriv (fun s ↦ ∫ x in Ioo 0 (l s), y x s ^ 2) t =
      -2 * ∫ x in Ioo 0 (l t), a x t * deriv (fun ξ ↦ y ξ t) x ^ 2)

/-- A solution `u(x, t)` to the cylindrical degenerate parabolic problem
`u_t - (p(t) x^α u_x)_x + q(t) x u_x = 0` on `Q_T = (0, 1) × (0, T)` with homogeneous Dirichlet
boundary conditions `u(0, t) = u(1, t) = 0`. -/
def IsCylindricalDegenerateSol (α : ℝ) (p q : ℝ → ℝ) (T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (Icc 0 1 ×ˢ Icc 0 T) ∧
  (∀ t ∈ Icc 0 T, u 0 t = 0 ∧ u 1 t = 0) ∧
  (∀ z ∈ cylindricalDomain T,
    ContDiffAt ℝ 2 (fun x ↦ u x z.2) z.1 ∧
    DifferentiableAt ℝ (fun t ↦ u z.1 t) z.2 ∧
    DifferentiableAt ℝ (fun x ↦ p z.2 * x ^ α * deriv (fun ξ ↦ u ξ z.2) x) z.1 ∧
    deriv (fun t ↦ u z.1 t) z.2 -
      deriv (fun x ↦ p z.2 * x ^ α * deriv (fun ξ ↦ u ξ z.2) x) z.1 +
      q z.2 * z.1 * deriv (fun ξ ↦ u ξ z.2) z.1 = 0) ∧
  (∀ t ∈ Ioo 0 T,
    IntegrableOn (fun x ↦ x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2) (Ioo 0 1)) ∧
  (∀ t ∈ Ioo 0 T,
    DifferentiableAt ℝ (fun s ↦ ∫ x in Ioo 0 1, u x s ^ 2) t ∧
    deriv (fun s ↦ ∫ x in Ioo 0 1, u x s ^ 2) t =
      -2 * p t * (∫ x in Ioo 0 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2) +
        q t * (∫ x in Ioo 0 1, u x t ^ 2))

/-- A global-in-time solution `y(x, t)` to the moving-boundary parabolic system `\eqref{e1}` with
diffusion coefficient `a(x) = x^α` (`0 ≤ α < 1`), moving boundary `l(t) = L₀ (1 + k t)^γ`,
homogeneous Dirichlet conditions `y(0, t) = y(l(t), t) = 0`, and initial datum `y₀ ∈ L²(0, L₀)`:
- for every `t > 0`, `y` is continuous on `{(x, s) : 0 < s ≤ t, 0 ≤ x ≤ l(s)}`, vanishes at the
  lateral boundaries `x = 0` and `x = l(s)`, solves `y_s - (x^α y_x)_x = 0` classically on
  `{(x, s) : s > 0, 0 < x < l(s)}`, and satisfies the energy dissipation law and initial `L²` bound
  `∫ x in Ioo 0 (l s), y x s ^ 2 ≤ ‖y₀‖ ^ 2`;
- whenever `y₀` has a continuous representative `g` on `[0, L₀]` satisfying the Dirichlet
  compatibility conditions `g 0 = 0` and `g L₀ = 0`, `y` extends continuously to `s = 0` with
  `y x 0 = g x` for all `x ∈ [0, L₀]`. -/
def IsSystemSolution (α L₀ k γ : ℝ)
    (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ) : Prop :=
  let l := movingBoundary L₀ k γ
  (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ →
    ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      {p | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (l p.2)}) ∧
  (∀ t : ℝ, 0 < t → y 0 t = 0 ∧ y (l t) t = 0) ∧
  (∀ p ∈ nonCylindricalRegion l,
    ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
    DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
    DifferentiableAt ℝ (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 ∧
    deriv (fun t ↦ y p.1 t) p.2 - deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 = 0) ∧
  (∀ t : ℝ, 0 < t →
    IntegrableOn (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ t) x ^ 2) (Ioo 0 (l t)) ∧
    DifferentiableAt ℝ (fun s ↦ ∫ x in Ioo 0 (l s), y x s ^ 2) t ∧
    deriv (fun s ↦ ∫ x in Ioo 0 (l s), y x s ^ 2) t =
      -2 * ∫ x in Ioo 0 (l t), x ^ α * deriv (fun ξ ↦ y ξ t) x ^ 2) ∧
  (∀ t : ℝ, 0 < t → ∫ x in Ioo 0 (l t), y x t ^ 2 ≤ ‖y₀‖ ^ 2) ∧
  (∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 L₀) → g 0 = 0 → g L₀ = 0 →
    (y₀ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L₀)] g →
    (∀ T : ℝ, 0 < T →
      ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2) (closedNonCylindricalDomain l T)) ∧
    ∀ x ∈ Icc 0 L₀, y x 0 = g x)

/-! ### $L^\infty$-Stability Definitions (Definition 1.1) and Hierarchy (Remark 1.1) -/

/-- Spatial `L∞` supremum `sup_{x ∈ (0, l(t))} |y(x, t)|`. -/
noncomputable def spatialSupNorm (l : ℝ → ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ x : Ioo 0 (l t), |y x.1 t|

/-- **Definition 1.1 (1)**: system `\eqref{e1}` is *exponentially stable* in the `L∞`-sense if
there exist `C > 0`, `C̃ > 0`, `t₀ > 0`, and `ε ≥ 1` such that for every `y₀ ∈ L²(0, L₀)` and
every `t ≥ t₀`, `‖y(·, t)‖_{L∞(Ω_t)} ≤ C ‖y₀‖_{L²(Ω_0)} exp(-C̃ t^ε)`. -/
def IsExponentiallyStable (α L₀ k γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Ctilde : ℝ, 0 < Ctilde ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ eps : ℝ, 1 ≤ eps ∧
    ∀ (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
      IsSystemSolution α L₀ k γ y₀ y →
      ∀ t ≥ t₀,
        spatialSupNorm (movingBoundary L₀ k γ) y t ≤ C * ‖y₀‖ * Real.exp (-Ctilde * t ^ eps)

/-- **Definition 1.1 (2)**: system `\eqref{e1}` is *subexponentially stable* in the `L∞`-sense if
there exist `C > 0`, `C̃ > 0`, `t₀ > 0`, and `0 < σ < 1` such that for every `y₀ ∈ L²(0, L₀)` and
every `t ≥ t₀`, `‖y(·, t)‖_{L∞(Ω_t)} ≤ C ‖y₀‖_{L²(Ω_0)} exp(-C̃ t^σ)`. -/
def IsSubexponentiallyStable (α L₀ k γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ Ctilde : ℝ, 0 < Ctilde ∧ ∃ t₀ : ℝ, 0 < t₀ ∧
    ∃ σ ∈ Ioo (0 : ℝ) 1,
    ∀ (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
      IsSystemSolution α L₀ k γ y₀ y →
      ∀ t ≥ t₀,
        spatialSupNorm (movingBoundary L₀ k γ) y t ≤ C * ‖y₀‖ * Real.exp (-Ctilde * t ^ σ)

/-- **Definition 1.1 (3)**: system `\eqref{e1}` is *polynomially stable* in the `L∞`-sense if
there exist `C > 0`, `τ > 0`, `t₀ > 0`, and a nonconstant polynomial `ψ : ℝ[X]` positive for
`t ≥ t₀` (so `ψ(t) → ∞` as `t → ∞`) such that for every `y₀ ∈ L²(0, L₀)` and every `t ≥ t₀`,
`‖y(·, t)‖_{L∞(Ω_t)} ≤ C ‖y₀‖_{L²(Ω_0)} (ψ(t))^{-τ}`. -/
def IsPolynomiallyStable (α L₀ k γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ ψ : ℝ[X],
    0 < ψ.natDegree ∧ (∀ t ≥ t₀, 0 < ψ.eval t) ∧
    ∀ (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
      IsSystemSolution α L₀ k γ y₀ y →
      ∀ t ≥ t₀,
        spatialSupNorm (movingBoundary L₀ k γ) y t ≤ C * ‖y₀‖ * (ψ.eval t) ^ (-τ)

/-- Uniform `L∞` stability of system `\eqref{e1}`: for every `y₀ ∈ L²(0, L₀)` and every solution
`y`, `‖y(·, t)‖_{L∞(Ω_t)} → 0` as `t → ∞`. -/
def IsLInftyStable (α L₀ k γ : ℝ) : Prop :=
  ∀ (y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))) (y : ℝ → ℝ → ℝ),
    IsSystemSolution α L₀ k γ y₀ y →
    Tendsto (spatialSupNorm (movingBoundary L₀ k γ) y) atTop (𝓝 0)

/-- **Remark 1.1 (part 1)**: exponential stability implies subexponential stability. -/
theorem IsExponentiallyStable.toIsSubexponentiallyStable {α L₀ k γ : ℝ}
    (h : IsExponentiallyStable α L₀ k γ) :
    IsSubexponentiallyStable α L₀ k γ := by
  obtain ⟨C, hC, Ctilde, hCtilde, t₀, ht₀, eps, heps, hbound⟩ := h
  refine ⟨C, hC, Ctilde, hCtilde, max t₀ 1, by positivity, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro y₀ y hsol t ht
  have ht1 : 1 ≤ t := (le_max_right t₀ 1).trans ht
  have hpow : t ^ ((1 : ℝ) / 2) ≤ t ^ eps :=
    rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hexp : Real.exp (-Ctilde * t ^ eps) ≤ Real.exp (-Ctilde * t ^ ((1 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc spatialSupNorm (movingBoundary L₀ k γ) y t
      ≤ C * ‖y₀‖ * Real.exp (-Ctilde * t ^ eps) :=
        hbound y₀ y hsol t ((le_max_left t₀ 1).trans ht)
    _ ≤ C * ‖y₀‖ * Real.exp (-Ctilde * t ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Remark 1.1 (part 2)**: subexponential stability implies polynomial stability. -/
theorem IsSubexponentiallyStable.toIsPolynomiallyStable {α L₀ k γ : ℝ}
    (h : IsSubexponentiallyStable α L₀ k γ) :
    IsPolynomiallyStable α L₀ k γ := by
  obtain ⟨C, hC, Ctilde, hCtilde, t₀, ht₀, σ, hσ, hbound⟩ := h
  refine ⟨C / Ctilde, div_pos hC hCtilde, σ, hσ.1, max t₀ 1, by positivity, X,
    by simp,
    fun t ht ↦ ?_, ?_⟩
  · simpa using lt_of_lt_of_le zero_lt_one ((le_max_right t₀ 1).trans ht)
  · intro y₀ y hsol t ht
    have ht1 : 1 ≤ t := (le_max_right t₀ 1).trans ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have htσ : 0 < t ^ σ := rpow_pos_of_pos htpos σ
    have hexp_ge : Ctilde * t ^ σ ≤ Real.exp (Ctilde * t ^ σ) := by
      linarith [Real.add_one_le_exp (Ctilde * t ^ σ)]
    have hexp_inv : Real.exp (-Ctilde * t ^ σ) ≤ (1 / Ctilde) * t ^ (-σ) := by
      have h1 : Real.exp (-Ctilde * t ^ σ) = (Real.exp (Ctilde * t ^ σ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1, rpow_neg htpos.le, one_div, ← mul_inv]
      exact inv_anti₀ (by positivity) hexp_ge
    calc spatialSupNorm (movingBoundary L₀ k γ) y t
        ≤ C * ‖y₀‖ * Real.exp (-Ctilde * t ^ σ) :=
          hbound y₀ y hsol t ((le_max_left t₀ 1).trans ht)
      _ ≤ C * ‖y₀‖ * ((1 / Ctilde) * t ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (C / Ctilde) * ‖y₀‖ * (X.eval t) ^ (-σ) := by
          simp only [eval_X]; ring

/-- Polynomial stability implies uniform `L∞` convergence to `0` as `t → ∞`. -/
theorem IsPolynomiallyStable.toIsLInftyStable {α L₀ k γ : ℝ}
    (h : IsPolynomiallyStable α L₀ k γ) :
    IsLInftyStable α L₀ k γ := by
  obtain ⟨C, hC, τ, hτ, t₀, ht₀, ψ, hψ_deg, hψ_pos, hbound⟩ := h
  have hdeg : 0 < ψ.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hψ_deg
  have habs : Tendsto (fun t ↦ |ψ.eval t|) atTop atTop :=
    Polynomial.abs_tendsto_atTop hdeg
  have hψ_tendsto : Tendsto (fun t ↦ ψ.eval t) atTop atTop := by
    refine habs.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact abs_of_pos (hψ_pos t ht)
  intro y₀ y hsol
  have hupper : Tendsto (fun t ↦ C * ‖y₀‖ * (ψ.eval t) ^ (-τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hτ).comp hψ_tendsto).const_mul (C * ‖y₀‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun t ↦ Real.iSup_nonneg fun x ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact hbound y₀ y hsol t ht

end Papers.arxiv_2511_05783
