module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amelie Porfetye, Zhuyan Tang, Shaoshuai
   Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová, "New Fully Discrete Active Flux Methods
   with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction", arXiv:2512.16359,
   https://arxiv.org/abs/2512.16359v1, DOI: https://doi.org/10.1007/s10915-026-03446-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.Simpson
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Linear Acoustic Equations, Benchmark Solutions, and Finite Volume Fluxes

Formalization of Section 1 and Section 2 of
Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`):

1. **Two-Dimensional Linear Acoustic System**: classical differential formulation
   `IsClassicalAcousticSol`, spatial/temporal partial derivatives `spdX`, `spdY`, `pdX`, `pdY`,
   `pdT`, scalar vorticity `acousticVorticity`, linearity/superposition, steady vorticity
   conservation for $C^2$ solutions, and the exact velocity time-integration identities.
2. **Exact Benchmark Solutions (`\label{ex:1}`–`\label{ex:4}`)**:
   - `example1P`, `example1U`, `example1V`: smooth time-periodic irrotational wave (`Example 2.1`),
   - `example2P`, `example2U`, `example2V`: smooth time-periodic rotational wave (`Example 2.2`,
     including the smooth joint-hypothesis witness `example2_contDiff_and_sol`),
   - `example3VortexProfile`, `example3VortexU`, `example3VortexV`: stationary Gresho-type radial
     vortex (`Example 2.3`, verified on inner, middle, and outer sectors),
   - `example4InitialU`, `example4InitialP`: discontinuous diagonal Riemann initial data
     (`Example 2.4`).
3. **Finite Volume Update, CFL Condition, and 2D Space-Time Simpson Flux**:
   conservative Cartesian finite volume update `fvStep`, periodic discrete
   conservation, Courant–Friedrichs–Lewy number `cflNumber`, and the 9-point space-time
   Simpson flux `simpsonFlux2D` linked to `Quadrature.simpsonAvg` with
   bicubic exactness.

## Main declarations

- PDE & exact time integration: `spdX`, `spdY`, `pdX`, `pdY`, `pdT`, `IsClassicalAcousticSolOn`,
  `IsClassicalAcousticSol`, `acousticVorticity`, `isClassicalAcousticSolOn_zero`,
  `isClassicalAcousticSolOn_add`, `isClassicalAcousticSolOn_smul`,
  `acousticVorticity_const_of_contDiff`, `acoustic_u_integral_eq`, `acoustic_v_integral_eq`.
- Benchmarks: `example1P`, `example1U`, `example1V`, `isClassicalAcousticSol_example1`,
  `acousticVorticity_example1_eq_zero`, `example2P`, `example2U`, `example2V`,
  `isClassicalAcousticSol_example2`, `acousticVorticity_example2_eq`,
  `acousticVorticity_example2_ne_zero`, `example2_contDiff_and_sol`,
  `example3VortexProfile`, `example3VortexU`, `example3VortexV`,
  `isClassicalAcousticSol_example3_inner`, `isClassicalAcousticSol_example3_middle`,
  `isClassicalAcousticSol_example3_outer`, `example4InitialU`, `example4InitialP`.
- Finite volume & Simpson flux: `cflNumber`, `fvStep`, `sum_fvStep_periodic`,
  `simpsonFlux2D`, `simpsonFlux2D_eq_iterated_simpsonAvg`, `simpsonFlux2D_exact_bicubic`.

## Source correspondence

- `Active_Flux.tex`:
  - `\label{eq:acoustic}` (lines 167–173): `IsClassicalAcousticSol`.
  - `\label{eqn:fv}` (lines 200–204): `fvStep`, `sum_fvStep_periodic`.
  - `\label{eqn:simpson}` (lines 220–233): `simpsonFlux2D`, `simpsonFlux2D_exact_bicubic`.
  - Line 275: `cflNumber`.
  - `\label{eq:integration}` (lines 305–310): `acoustic_u_integral_eq`, `acoustic_v_integral_eq`.
  - `\label{ex:1}` (lines 338–349): `example1P`, `example1U`, `example1V`.
  - `\label{ex:2}` (lines 418–431): `example2P`, `example2U`, `example2V`.
  - `\label{ex:3}` (lines 501–511): `example3VortexProfile`, `example3VortexU`, `example3VortexV`.
  - `\label{ex:4}` (lines 516–528): `example4InitialU`, `example4InitialP`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Quadrature Set
open scoped ContDiff Real

namespace Papers.arxiv_2512_16359

/-! ### 1. Partial Derivatives and Two-Dimensional Linear Acoustic System -/

section AcousticSystem

/-- First spatial partial derivative $\partial_x f(x, y)$ of a planar scalar field. -/
def spdX (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, q.2)) q.1

/-- Second spatial partial derivative $\partial_y f(x, y)$ of a planar scalar field. -/
def spdY (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (q.1, y)) q.2

/-- Spatial $x$-derivative $\partial_x f(x, y, t)$ of a time-dependent planar field. -/
def pdX (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  spdX (fun z ↦ f z t) q

/-- Spatial $y$-derivative $\partial_y f(x, y, t)$ of a time-dependent planar field. -/
def pdY (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  spdY (fun z ↦ f z t) q

/-- Temporal derivative $\partial_t f(x, y, t)$ of a time-dependent planar field. -/
def pdT (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  deriv (fun τ ↦ f q τ) t

theorem spdX_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spdX f q = deriv (fun x ↦ f (x, q.2)) q.1 := rfl

theorem spdY_def (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    spdY f q = deriv (fun y ↦ f (q.1, y)) q.2 := rfl

theorem pdX_def (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    pdX f q t = deriv (fun x ↦ f (x, q.2) t) q.1 := rfl

theorem pdY_def (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    pdY f q t = deriv (fun y ↦ f (q.1, y) t) q.2 := rfl

theorem pdT_def (f : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    pdT f q t = deriv (fun τ ↦ f q τ) t := rfl

/-- Classical solution predicate on an open spacetime set `U` for the two-dimensional linear
acoustic equations with speed of sound `c`:
$$\partial_t p + c (\partial_x u + \partial_y v) = 0, \qquad
  \partial_t u + c \partial_x p = 0, \qquad
  \partial_t v + c \partial_y p = 0.$$ -/
structure IsClassicalAcousticSolOn (U : Set ((ℝ × ℝ) × ℝ)) (c : ℝ)
    (p u v : ℝ × ℝ → ℝ → ℝ) : Prop where
  diff_p_x : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun x ↦ p (x, q.2) t) q.1
  diff_p_y : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun y ↦ p (q.1, y) t) q.2
  diff_p_t : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun τ ↦ p q τ) t
  diff_u_x : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun x ↦ u (x, q.2) t) q.1
  diff_u_y : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun y ↦ u (q.1, y) t) q.2
  diff_u_t : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun τ ↦ u q τ) t
  diff_v_x : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun x ↦ v (x, q.2) t) q.1
  diff_v_y : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun y ↦ v (q.1, y) t) q.2
  diff_v_t : ∀ q t, (q, t) ∈ U → DifferentiableAt ℝ (fun τ ↦ v q τ) t
  eq_p : ∀ q t, (q, t) ∈ U → pdT p q t + c * (pdX u q t + pdY v q t) = 0
  eq_u : ∀ q t, (q, t) ∈ U → pdT u q t + c * pdX p q t = 0
  eq_v : ∀ q t, (q, t) ∈ U → pdT v q t + c * pdY p q t = 0

/-- Global classical solution of the two-dimensional linear acoustic equations on all of
$(\mathbb{R}^2) \times \mathbb{R}$. -/
abbrev IsClassicalAcousticSol (c : ℝ) (p u v : ℝ × ℝ → ℝ → ℝ) : Prop :=
  IsClassicalAcousticSolOn Set.univ c p u v

/-- Scalar vorticity $\omega = \partial_x v - \partial_y u$ of a two-dimensional velocity field
$(u, v)$. -/
def acousticVorticity (u v : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  pdX v q t - pdY u q t

theorem acousticVorticity_def (u v : ℝ × ℝ → ℝ → ℝ) (q : ℝ × ℝ) (t : ℝ) :
    acousticVorticity u v q t = pdX v q t - pdY u q t := rfl

/-- The trivial zero state is a classical acoustic solution for every `c`. -/
theorem isClassicalAcousticSolOn_zero (U : Set ((ℝ × ℝ) × ℝ)) (c : ℝ) :
    IsClassicalAcousticSolOn U c (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  diff_p_x _ _ _ := differentiableAt_const 0
  diff_p_y _ _ _ := differentiableAt_const 0
  diff_p_t _ _ _ := differentiableAt_const 0
  diff_u_x _ _ _ := differentiableAt_const 0
  diff_u_y _ _ _ := differentiableAt_const 0
  diff_u_t _ _ _ := differentiableAt_const 0
  diff_v_x _ _ _ := differentiableAt_const 0
  diff_v_y _ _ _ := differentiableAt_const 0
  diff_v_t _ _ _ := differentiableAt_const 0
  eq_p _ _ _ := by simp [pdT_def, pdX_def, pdY_def]
  eq_u _ _ _ := by simp [pdT_def, pdX_def]
  eq_v _ _ _ := by simp [pdT_def, pdY_def]

/-- **Superposition principle (addition)**: the sum of two classical acoustic solutions on `U` is
a classical acoustic solution on `U`. -/
theorem isClassicalAcousticSolOn_add {U : Set ((ℝ × ℝ) × ℝ)} {c : ℝ}
    {p₁ u₁ v₁ p₂ u₂ v₂ : ℝ × ℝ → ℝ → ℝ}
    (h₁ : IsClassicalAcousticSolOn U c p₁ u₁ v₁)
    (h₂ : IsClassicalAcousticSolOn U c p₂ u₂ v₂) :
    IsClassicalAcousticSolOn U c (fun q t ↦ p₁ q t + p₂ q t)
      (fun q t ↦ u₁ q t + u₂ q t) (fun q t ↦ v₁ q t + v₂ q t) where
  diff_p_x q t hU := (h₁.diff_p_x q t hU).add (h₂.diff_p_x q t hU)
  diff_p_y q t hU := (h₁.diff_p_y q t hU).add (h₂.diff_p_y q t hU)
  diff_p_t q t hU := (h₁.diff_p_t q t hU).add (h₂.diff_p_t q t hU)
  diff_u_x q t hU := (h₁.diff_u_x q t hU).add (h₂.diff_u_x q t hU)
  diff_u_y q t hU := (h₁.diff_u_y q t hU).add (h₂.diff_u_y q t hU)
  diff_u_t q t hU := (h₁.diff_u_t q t hU).add (h₂.diff_u_t q t hU)
  diff_v_x q t hU := (h₁.diff_v_x q t hU).add (h₂.diff_v_x q t hU)
  diff_v_y q t hU := (h₁.diff_v_y q t hU).add (h₂.diff_v_y q t hU)
  diff_v_t q t hU := (h₁.diff_v_t q t hU).add (h₂.diff_v_t q t hU)
  eq_p q t hU := by
    have e1 := h₁.eq_p q t hU
    have e2 := h₂.eq_p q t hU
    simp only [pdT_def, pdX_def, pdY_def] at e1 e2 ⊢
    change deriv ((fun τ ↦ p₁ q τ) + fun τ ↦ p₂ q τ) t +
        c * (deriv ((fun x ↦ u₁ (x, q.2) t) + fun x ↦ u₂ (x, q.2) t) q.1 +
          deriv ((fun y ↦ v₁ (q.1, y) t) + fun y ↦ v₂ (q.1, y) t) q.2) = 0
    rw [((h₁.diff_p_t q t hU).hasDerivAt.add (h₂.diff_p_t q t hU).hasDerivAt).deriv,
      ((h₁.diff_u_x q t hU).hasDerivAt.add (h₂.diff_u_x q t hU).hasDerivAt).deriv,
      ((h₁.diff_v_y q t hU).hasDerivAt.add (h₂.diff_v_y q t hU).hasDerivAt).deriv]
    linear_combination e1 + e2
  eq_u q t hU := by
    have e1 := h₁.eq_u q t hU
    have e2 := h₂.eq_u q t hU
    simp only [pdT_def, pdX_def] at e1 e2 ⊢
    change deriv ((fun τ ↦ u₁ q τ) + fun τ ↦ u₂ q τ) t +
        c * deriv ((fun x ↦ p₁ (x, q.2) t) + fun x ↦ p₂ (x, q.2) t) q.1 = 0
    rw [((h₁.diff_u_t q t hU).hasDerivAt.add (h₂.diff_u_t q t hU).hasDerivAt).deriv,
      ((h₁.diff_p_x q t hU).hasDerivAt.add (h₂.diff_p_x q t hU).hasDerivAt).deriv]
    linear_combination e1 + e2
  eq_v q t hU := by
    have e1 := h₁.eq_v q t hU
    have e2 := h₂.eq_v q t hU
    simp only [pdT_def, pdY_def] at e1 e2 ⊢
    change deriv ((fun τ ↦ v₁ q τ) + fun τ ↦ v₂ q τ) t +
        c * deriv ((fun y ↦ p₁ (q.1, y) t) + fun y ↦ p₂ (q.1, y) t) q.2 = 0
    rw [((h₁.diff_v_t q t hU).hasDerivAt.add (h₂.diff_v_t q t hU).hasDerivAt).deriv,
      ((h₁.diff_p_y q t hU).hasDerivAt.add (h₂.diff_p_y q t hU).hasDerivAt).deriv]
    linear_combination e1 + e2

/-- **Superposition principle (scalar multiplication)**: a scalar multiple of a classical acoustic
solution on `U` is a classical acoustic solution on `U`. -/
theorem isClassicalAcousticSolOn_smul {U : Set ((ℝ × ℝ) × ℝ)} {c : ℝ} (α : ℝ)
    {p u v : ℝ × ℝ → ℝ → ℝ} (h : IsClassicalAcousticSolOn U c p u v) :
    IsClassicalAcousticSolOn U c (fun q t ↦ α * p q t)
      (fun q t ↦ α * u q t) (fun q t ↦ α * v q t) where
  diff_p_x q t hU := (h.diff_p_x q t hU).const_mul α
  diff_p_y q t hU := (h.diff_p_y q t hU).const_mul α
  diff_p_t q t hU := (h.diff_p_t q t hU).const_mul α
  diff_u_x q t hU := (h.diff_u_x q t hU).const_mul α
  diff_u_y q t hU := (h.diff_u_y q t hU).const_mul α
  diff_u_t q t hU := (h.diff_u_t q t hU).const_mul α
  diff_v_x q t hU := (h.diff_v_x q t hU).const_mul α
  diff_v_y q t hU := (h.diff_v_y q t hU).const_mul α
  diff_v_t q t hU := (h.diff_v_t q t hU).const_mul α
  eq_p q t hU := by
    have h0 := h.eq_p q t hU
    simp only [pdT_def, pdX_def, pdY_def] at h0 ⊢
    rw [deriv_const_mul α (h.diff_p_t q t hU), deriv_const_mul α (h.diff_u_x q t hU),
      deriv_const_mul α (h.diff_v_y q t hU)]
    linear_combination α * h0
  eq_u q t hU := by
    have h0 := h.eq_u q t hU
    simp only [pdT_def, pdX_def] at h0 ⊢
    rw [deriv_const_mul α (h.diff_u_t q t hU), deriv_const_mul α (h.diff_p_x q t hU)]
    linear_combination α * h0
  eq_v q t hU := by
    have h0 := h.eq_v q t hU
    simp only [pdT_def, pdY_def] at h0 ⊢
    rw [deriv_const_mul α (h.diff_v_t q t hU), deriv_const_mul α (h.diff_p_y q t hU)]
    linear_combination α * h0

/-- **Exact velocity time-integration step**: for any classical
acoustic solution on `ℝ² × ℝ` whose spatial pressure gradient is continuous in time,
$u(q, t + \Delta t) = u(q, t) - c \int_t^{t + \Delta t} \partial_x p(q, \tilde{t})\,d\tilde{t}$. -/
theorem acoustic_u_integral_eq {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hsol : IsClassicalAcousticSol c p u v)
    (hcont : ∀ q : ℝ × ℝ, Continuous (fun τ ↦ pdX p q τ))
    (q : ℝ × ℝ) (t Δt : ℝ) :
    u q (t + Δt) = u q t - c * ∫ τ in t..(t + Δt), pdX p q τ := by
  have hderiv : ∀ τ ∈ uIcc t (t + Δt),
      HasDerivAt (fun s ↦ u q s) (-c * pdX p q τ) τ := fun τ _ ↦ by
    have hd := (hsol.diff_u_t q τ (Set.mem_univ _)).hasDerivAt
    have heq : deriv (fun s ↦ u q s) τ = -c * pdX p q τ := by
      have h0 := hsol.eq_u q τ (Set.mem_univ _)
      rw [pdT_def] at h0
      linarith
    rwa [heq] at hd
  have hint : IntervalIntegrable (fun τ ↦ -c * pdX p q τ) volume t (t + Δt) :=
    (continuous_const.mul (hcont q)).intervalIntegrable t (t + Δt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlin : (∫ τ in t..(t + Δt), -c * pdX p q τ) =
      -c * ∫ τ in t..(t + Δt), pdX p q τ :=
    intervalIntegral.integral_const_mul (-c) (fun τ ↦ pdX p q τ)
  rw [hlin] at hftc
  linarith

/-- **Exact velocity $v$-component time-integration step**:
$v(q, t + \Delta t) = v(q, t) - c \int_t^{t + \Delta t} \partial_y p(q, \tilde{t})\,d\tilde{t}$. -/
theorem acoustic_v_integral_eq {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hsol : IsClassicalAcousticSol c p u v)
    (hcont : ∀ q : ℝ × ℝ, Continuous (fun τ ↦ pdY p q τ))
    (q : ℝ × ℝ) (t Δt : ℝ) :
    v q (t + Δt) = v q t - c * ∫ τ in t..(t + Δt), pdY p q τ := by
  have hderiv : ∀ τ ∈ uIcc t (t + Δt),
      HasDerivAt (fun s ↦ v q s) (-c * pdY p q τ) τ := fun τ _ ↦ by
    have hd := (hsol.diff_v_t q τ (Set.mem_univ _)).hasDerivAt
    have heq : deriv (fun s ↦ v q s) τ = -c * pdY p q τ := by
      have h0 := hsol.eq_v q τ (Set.mem_univ _)
      rw [pdT_def] at h0
      linarith
    rwa [heq] at hd
  have hint : IntervalIntegrable (fun τ ↦ -c * pdY p q τ) volume t (t + Δt) :=
    (continuous_const.mul (hcont q)).intervalIntegrable t (t + Δt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlin : (∫ τ in t..(t + Δt), -c * pdY p q τ) =
      -c * ∫ τ in t..(t + Δt), pdY p q τ :=
    intervalIntegral.integral_const_mul (-c) (fun τ ↦ pdY p q τ)
  rw [hlin] at hftc
  linarith

/-- **Vorticity conservation for smooth acoustic solutions**: for any $C^2$ classical solution
$(p, u, v)$ of the two-dimensional acoustic equations on `ℝ² × ℝ`, the vorticity
$\omega = \partial_x v - \partial_y u$ is independent of time $t$. -/
theorem acousticVorticity_const_of_contDiff {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t : ℝ) :
    acousticVorticity u v q t = acousticVorticity u v q 0 := by
  -- Express spatial derivatives as directional fderivs so mixed partials commute via Schwarz.
  let P : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ p z.1 z.2
  let U : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ u z.1 z.2
  let V : (ℝ × ℝ) × ℝ → ℝ := fun z ↦ v z.1 z.2
  let ex : (ℝ × ℝ) × ℝ := ((1, 0), 0)
  let ey : (ℝ × ℝ) × ℝ := ((0, 1), 0)
  let et : (ℝ × ℝ) × ℝ := ((0, 0), 1)
  have hdir : ∀ (F : (ℝ × ℝ) × ℝ → ℝ) (z v : (ℝ × ℝ) × ℝ) (s₀ : ℝ),
      ContDiff ℝ 2 F → deriv (fun s : ℝ ↦ F (z + (s - s₀) • v)) s₀ = fderiv ℝ F z v :=
    fun F z v s₀ hF ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ z + (s - s₀) • v) ((1 : ℝ) • v) s₀ :=
        (((hasDerivAt_id s₀).sub_const s₀).smul_const v).const_add z
      have hz0 : z + (s₀ - s₀) • v = z := by simp
      have hF_z : HasFDerivAt F (fderiv ℝ F z) (z + (s₀ - s₀) • v) := by
        rw [hz0]; exact (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hF_z.comp_hasDerivAt s₀ hline
      rw [one_smul] at hcomp
      exact hcomp.deriv
  have hP_x : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ P z ex = pdX p z.1 z.2 := fun z ↦ by
    have hcomp : (fun x : ℝ ↦ p (x, z.1.2) z.2) = fun x : ℝ ↦ P (z + (x - z.1.1) • ex) := by
      funext x; dsimp [P, ex]; congr 1
      · ext <;> simp
      · simp
    rw [pdX_def, hcomp, hdir P z ex z.1.1 hp]
  have hP_y : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ P z ey = pdY p z.1 z.2 := fun z ↦ by
    have hcomp : (fun y : ℝ ↦ p (z.1.1, y) z.2) = fun y : ℝ ↦ P (z + (y - z.1.2) • ey) := by
      funext y; dsimp [P, ey]; congr 1
      · ext <;> simp
      · simp
    rw [pdY_def, hcomp, hdir P z ey z.1.2 hp]
  have hU_y : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ U z ey = pdY u z.1 z.2 := fun z ↦ by
    have hcomp : (fun y : ℝ ↦ u (z.1.1, y) z.2) = fun y : ℝ ↦ U (z + (y - z.1.2) • ey) := by
      funext y; dsimp [U, ey]; congr 1
      · ext <;> simp
      · simp
    rw [pdY_def, hcomp, hdir U z ey z.1.2 hu]
  have hV_x : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ V z ex = pdX v z.1 z.2 := fun z ↦ by
    have hcomp : (fun x : ℝ ↦ v (x, z.1.2) z.2) = fun x : ℝ ↦ V (z + (x - z.1.1) • ex) := by
      funext x; dsimp [V, ex]; congr 1
      · ext <;> simp
      · simp
    rw [pdX_def, hcomp, hdir V z ex z.1.1 hv]
  have hU_t : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ U z et = pdT u z.1 z.2 := fun z ↦ by
    have hcomp : (fun τ : ℝ ↦ u z.1 τ) = fun τ : ℝ ↦ U (z + (τ - z.2) • et) := by
      funext τ; dsimp [U, et]; congr 1
      · ext <;> simp
      · simp
    rw [pdT_def, hcomp, hdir U z et z.2 hu]
  have hV_t : ∀ z : (ℝ × ℝ) × ℝ, fderiv ℝ V z et = pdT v z.1 z.2 := fun z ↦ by
    have hcomp : (fun τ : ℝ ↦ v z.1 τ) = fun τ : ℝ ↦ V (z + (τ - z.2) • et) := by
      funext τ; dsimp [V, et]; congr 1
      · ext <;> simp
      · simp
    rw [pdT_def, hcomp, hdir V z et z.2 hv]
  have hd_dt : ∀ τ : ℝ, HasDerivAt (fun s ↦ acousticVorticity u v q s) 0 τ := fun τ ↦ by
    let z : (ℝ × ℝ) × ℝ := (q, τ)
    have hV_cd : ContDiff ℝ 1 (fderiv ℝ V) := hv.fderiv_right (by decide)
    have hU_cd : ContDiff ℝ 1 (fderiv ℝ U) := hu.fderiv_right (by decide)
    have hP_cd : ContDiff ℝ 1 (fderiv ℝ P) := hp.fderiv_right (by decide)
    have hpt_eq : ∀ s : ℝ, (q, s) = z + (s - τ) • et := fun s ↦ by
      ext <;> simp [z, et]
    have hz_eq : z + (τ - τ) • et = z := by simp
    have hline : HasDerivAt (fun s : ℝ ↦ z + (s - τ) • et) ((1 : ℝ) • et) τ :=
      (((hasDerivAt_id τ).sub_const τ).smul_const et).const_add z
    have hV_ext : HasDerivAt (fun s ↦ fderiv ℝ V (q, s) ex)
        (fderiv ℝ (fderiv ℝ V) z et ex) τ := by
      have hdiff_ex : Differentiable ℝ (fun z' ↦ fderiv ℝ V z' ex) :=
        (hV_cd.differentiable (by decide)).clm_apply (differentiable_const ex)
      have hcomp_t : (fun s : ℝ ↦ fderiv ℝ V (q, s) ex) =
          fun s : ℝ ↦ fderiv ℝ V (z + (s - τ) • et) ex := by
        funext s; rw [hpt_eq s]
      rw [hcomp_t]
      have hdiff_z : HasFDerivAt (fun z' ↦ fderiv ℝ V z' ex)
          (fderiv ℝ (fun z' ↦ fderiv ℝ V z' ex) z) (z + (τ - τ) • et) := by
        rw [hz_eq]; exact (hdiff_ex z).hasFDerivAt
      have h1 := hdiff_z.comp_hasDerivAt τ hline
      have h2 : fderiv ℝ (fun z' ↦ fderiv ℝ V z' ex) z et = fderiv ℝ (fderiv ℝ V) z et ex := by
        rw [fderiv_clm_apply (hV_cd.differentiable (by decide) z) (differentiableAt_const ex)]
        simp
      rw [one_smul, h2] at h1
      exact h1
    have hU_eyt : HasDerivAt (fun s ↦ fderiv ℝ U (q, s) ey)
        (fderiv ℝ (fderiv ℝ U) z et ey) τ := by
      have hdiff_ey : Differentiable ℝ (fun z' ↦ fderiv ℝ U z' ey) :=
        (hU_cd.differentiable (by decide)).clm_apply (differentiable_const ey)
      have hcomp_t : (fun s : ℝ ↦ fderiv ℝ U (q, s) ey) =
          fun s : ℝ ↦ fderiv ℝ U (z + (s - τ) • et) ey := by
        funext s; rw [hpt_eq s]
      rw [hcomp_t]
      have hdiff_z : HasFDerivAt (fun z' ↦ fderiv ℝ U z' ey)
          (fderiv ℝ (fun z' ↦ fderiv ℝ U z' ey) z) (z + (τ - τ) • et) := by
        rw [hz_eq]; exact (hdiff_ey z).hasFDerivAt
      have h1 := hdiff_z.comp_hasDerivAt τ hline
      have h2 : fderiv ℝ (fun z' ↦ fderiv ℝ U z' ey) z et = fderiv ℝ (fderiv ℝ U) z et ey := by
        rw [fderiv_clm_apply (hU_cd.differentiable (by decide) z) (differentiableAt_const ey)]
        simp
      rw [one_smul, h2] at h1
      exact h1
    have hsymV : fderiv ℝ (fderiv ℝ V) z et ex = fderiv ℝ (fderiv ℝ V) z ex et :=
      hv.contDiffAt.isSymmSndFDerivAt (by simp) et ex
    have hsymU : fderiv ℝ (fderiv ℝ U) z et ey = fderiv ℝ (fderiv ℝ U) z ey et :=
      hu.contDiffAt.isSymmSndFDerivAt (by simp) et ey
    have hsymP : fderiv ℝ (fderiv ℝ P) z ex ey = fderiv ℝ (fderiv ℝ P) z ey ex :=
      hp.contDiffAt.isSymmSndFDerivAt (by simp) ex ey
    have hV_tx : fderiv ℝ (fderiv ℝ V) z ex et = -c * fderiv ℝ (fderiv ℝ P) z ex ey := by
      have hfun : (fun z' ↦ fderiv ℝ V z' et) = fun z' ↦ -c * fderiv ℝ P z' ey := by
        funext z'
        rw [hV_t, hP_y]
        linarith [hsol.eq_v z'.1 z'.2 (Set.mem_univ _)]
      have h1 : fderiv ℝ (fderiv ℝ V) z ex et =
          fderiv ℝ (fun z' ↦ fderiv ℝ V z' et) z ex := by
        rw [fderiv_clm_apply (hV_cd.differentiable (by decide) z) (differentiableAt_const et)]
        simp
      have h2 : fderiv ℝ (fun z' ↦ -c * fderiv ℝ P z' ey) z ex =
          -c * fderiv ℝ (fderiv ℝ P) z ex ey := by
        have hdiff_Py : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ P z' ey) z :=
          ((hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ey))
        rw [fderiv_const_mul hdiff_Py (-c), smul_apply, smul_eq_mul,
          fderiv_clm_apply (hP_cd.differentiable (by decide) z) (differentiableAt_const ey)]
        simp
      rw [h1, hfun, h2]
    have hU_ty : fderiv ℝ (fderiv ℝ U) z ey et = -c * fderiv ℝ (fderiv ℝ P) z ey ex := by
      have hfun : (fun z' ↦ fderiv ℝ U z' et) = fun z' ↦ -c * fderiv ℝ P z' ex := by
        funext z'
        rw [hU_t, hP_x]
        linarith [hsol.eq_u z'.1 z'.2 (Set.mem_univ _)]
      have h1 : fderiv ℝ (fderiv ℝ U) z ey et =
          fderiv ℝ (fun z' ↦ fderiv ℝ U z' et) z ey := by
        rw [fderiv_clm_apply (hU_cd.differentiable (by decide) z) (differentiableAt_const et)]
        simp
      have h2 : fderiv ℝ (fun z' ↦ -c * fderiv ℝ P z' ex) z ey =
          -c * fderiv ℝ (fderiv ℝ P) z ey ex := by
        have hdiff_Px : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ P z' ex) z :=
          ((hP_cd.differentiable (by decide) z).clm_apply (differentiableAt_const ex))
        rw [fderiv_const_mul hdiff_Px (-c), smul_apply, smul_eq_mul,
          fderiv_clm_apply (hP_cd.differentiable (by decide) z) (differentiableAt_const ex)]
        simp
      rw [h1, hfun, h2]
    have hsub := hV_ext.sub hU_eyt
    have hfun_vort : ((fun s ↦ fderiv ℝ V (q, s) ex) - fun s ↦ fderiv ℝ U (q, s) ey) =
        fun s ↦ acousticVorticity u v q s := by
      funext s; simp [acousticVorticity_def, hV_x (q, s), hU_y (q, s)]
    rw [hfun_vort, hsymV, hsymU, hV_tx, hU_ty, hsymP, sub_self] at hsub
    exact hsub
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨_, _, h0⟩ := exists_hasDerivAt_eq_slope (fun s ↦ acousticVorticity u v q s)
      (fun _ ↦ (0 : ℝ)) ht (fun s _ ↦ (hd_dt s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd_dt s)
    have hne : (0 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hnum : acousticVorticity u v q 0 - acousticVorticity u v q t = 0 :=
      (div_eq_zero_iff.mp h0.symm).resolve_right hne
    linarith
  · rfl
  · obtain ⟨_, _, h0⟩ := exists_hasDerivAt_eq_slope (fun s ↦ acousticVorticity u v q s)
      (fun _ ↦ (0 : ℝ)) ht (fun s _ ↦ (hd_dt s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd_dt s)
    have hne : t - 0 ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hnum : acousticVorticity u v q t - acousticVorticity u v q 0 = 0 :=
      (div_eq_zero_iff.mp h0.symm).resolve_right hne
    linarith

end AcousticSystem

/-! ### 2. Exact Benchmark Solutions (`\label{ex:1}`–`\label{ex:4}`) -/

section Benchmarks

/-- Pressure field of Example 2.1:
$p(x, y, t) = -\frac{1}{c}\cos(2\pi c t)(\sin(2\pi x) + \sin(2\pi y))$. -/
def example1P (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  -(1 / c) * Real.cos (2 * Real.pi * c * t) * (Real.sin (2 * Real.pi * q.1) +
    Real.sin (2 * Real.pi * q.2))

/-- Horizontal velocity of Example 2.1:
$u(x, y, t) = \frac{1}{c}\sin(2\pi c t)\cos(2\pi x)$. -/
def example1U (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.1)

/-- Vertical velocity of Example 2.1:
$v(x, y, t) = \frac{1}{c}\sin(2\pi c t)\cos(2\pi y)$. -/
def example1V (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / c) * Real.sin (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.2)

private lemma hasDerivAt_sin_two_pi_mul (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.sin ((2 * Real.pi) * s))
      (Real.cos ((2 * Real.pi) * x) * ((2 * Real.pi) * 1)) x :=
    (Real.hasDerivAt_sin ((2 * Real.pi) * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))
  convert h using 1
  ring

private lemma hasDerivAt_cos_two_pi_mul (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) x := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.cos ((2 * Real.pi) * s))
      (-Real.sin ((2 * Real.pi) * x) * ((2 * Real.pi) * 1)) x :=
    (Real.hasDerivAt_cos ((2 * Real.pi) * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))
  convert h using 1
  ring

private lemma hasDerivAt_sin_two_pi_c_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * Real.pi * c * τ))
      (2 * Real.pi * c * Real.cos (2 * Real.pi * c * t)) t := by
  have h : HasDerivAt (fun τ : ℝ ↦ Real.sin ((2 * Real.pi * c) * τ))
      (Real.cos ((2 * Real.pi * c) * t) * ((2 * Real.pi * c) * 1)) t :=
    (Real.hasDerivAt_sin ((2 * Real.pi * c) * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi * c))
  convert h using 1
  ring

private lemma hasDerivAt_cos_two_pi_c_mul (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * Real.pi * c * τ))
      (-(2 * Real.pi * c * Real.sin (2 * Real.pi * c * t))) t := by
  have h : HasDerivAt (fun τ : ℝ ↦ Real.cos ((2 * Real.pi * c) * τ))
      (-Real.sin ((2 * Real.pi * c) * t) * ((2 * Real.pi * c) * 1)) t :=
    (Real.hasDerivAt_cos ((2 * Real.pi * c) * t)).comp t
      ((hasDerivAt_id t).const_mul (2 * Real.pi * c))
  convert h using 1
  ring

/-- **Example 2.1 is an exact smooth classical solution of the 2D acoustic
equations** for every `c ≠ 0`. -/
theorem isClassicalAcousticSol_example1 {c : ℝ} (hc : c ≠ 0) :
    IsClassicalAcousticSol c (example1P c) (example1U c) (example1V c) where
  diff_p_x _ _ _ := by unfold example1P; fun_prop
  diff_p_y _ _ _ := by unfold example1P; fun_prop
  diff_p_t _ _ _ := by unfold example1P; fun_prop
  diff_u_x _ _ _ := by unfold example1U; fun_prop
  diff_u_y _ _ _ := by unfold example1U; fun_prop
  diff_u_t _ _ _ := by unfold example1U; fun_prop
  diff_v_x _ _ _ := by unfold example1V; fun_prop
  diff_v_y _ _ _ := by unfold example1V; fun_prop
  diff_v_t _ _ _ := by unfold example1V; fun_prop
  eq_p q t _ := by
    have hpt : pdT (example1P c) q t =
        2 * Real.pi * Real.sin (2 * Real.pi * c * t) *
          (Real.sin (2 * Real.pi * q.1) + Real.sin (2 * Real.pi * q.2)) := by
      have hd := ((hasDerivAt_cos_two_pi_c_mul c t).const_mul (-(1 / c))).mul_const
        (Real.sin (2 * Real.pi * q.1) + Real.sin (2 * Real.pi * q.2))
      rw [pdT_def]; dsimp only [example1P]; rw [hd.deriv]; field_simp [hc]
    have hux : pdX (example1U c) q t =
        -(2 * Real.pi / c) * Real.sin (2 * Real.pi * c * t) * Real.sin (2 * Real.pi * q.1) := by
      have hd := (hasDerivAt_cos_two_pi_mul q.1).const_mul
        ((1 / c) * Real.sin (2 * Real.pi * c * t))
      rw [pdX_def]; dsimp only [example1U]; rw [hd.deriv]; field_simp [hc]
    have hvy : pdY (example1V c) q t =
        -(2 * Real.pi / c) * Real.sin (2 * Real.pi * c * t) * Real.sin (2 * Real.pi * q.2) := by
      have hd := (hasDerivAt_cos_two_pi_mul q.2).const_mul
        ((1 / c) * Real.sin (2 * Real.pi * c * t))
      rw [pdY_def]; dsimp only [example1V]; rw [hd.deriv]; field_simp [hc]
    rw [hpt, hux, hvy]
    field_simp [hc]; ring
  eq_u q t _ := by
    have hut : pdT (example1U c) q t =
        2 * Real.pi * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.1) := by
      have hd := ((hasDerivAt_sin_two_pi_c_mul c t).const_mul (1 / c)).mul_const
        (Real.cos (2 * Real.pi * q.1))
      rw [pdT_def]; dsimp only [example1U]; rw [hd.deriv]; field_simp [hc]
    have hpx : pdX (example1P c) q t =
        -(2 * Real.pi / c) * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.1) := by
      have hd := ((hasDerivAt_sin_two_pi_mul q.1).add_const
        (Real.sin (2 * Real.pi * q.2))).const_mul (-(1 / c) * Real.cos (2 * Real.pi * c * t))
      rw [pdX_def]; dsimp only [example1P]; rw [hd.deriv]; field_simp [hc]
    rw [hut, hpx]
    field_simp [hc]; ring
  eq_v q t _ := by
    have hvt : pdT (example1V c) q t =
        2 * Real.pi * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.2) := by
      have hd := ((hasDerivAt_sin_two_pi_c_mul c t).const_mul (1 / c)).mul_const
        (Real.cos (2 * Real.pi * q.2))
      rw [pdT_def]; dsimp only [example1V]; rw [hd.deriv]; field_simp [hc]
    have hpy : pdY (example1P c) q t =
        -(2 * Real.pi / c) * Real.cos (2 * Real.pi * c * t) * Real.cos (2 * Real.pi * q.2) := by
      have hd := ((hasDerivAt_sin_two_pi_mul q.2).const_add
        (Real.sin (2 * Real.pi * q.1))).const_mul (-(1 / c) * Real.cos (2 * Real.pi * c * t))
      rw [pdY_def]; dsimp only [example1P]; rw [hd.deriv]; field_simp [hc]
    rw [hvt, hpy]
    field_simp [hc]; ring

/-- **Example 2.1 is irrotational**: $\partial_x v - \partial_y u = 0$
everywhere. -/
theorem acousticVorticity_example1_eq_zero (c : ℝ) (q : ℝ × ℝ) (t : ℝ) :
    acousticVorticity (example1U c) (example1V c) q t = 0 := by
  simp [acousticVorticity_def, pdX_def, pdY_def, example1U, example1V]

/-- Pressure field of Example 2.2:
$p(x, y, t) = \frac{1}{c}(\cos(2\pi x) - \cos(2\pi y))\sin(2\pi c t)$. -/
def example2P (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / c) * (Real.cos (2 * Real.pi * q.1) - Real.cos (2 * Real.pi * q.2)) *
    Real.sin (2 * Real.pi * c * t)

/-- Horizontal velocity of Example 2.2:
$u(x, y, t) = -\frac{1}{c}(\sin(2\pi x)\cos(2\pi c t) + \sin(2\pi y))$. -/
def example2U (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  -(1 / c) * (Real.sin (2 * Real.pi * q.1) * Real.cos (2 * Real.pi * c * t) +
    Real.sin (2 * Real.pi * q.2))

/-- Vertical velocity of Example 2.2:
$v(x, y, t) = \frac{1}{c}(\sin(2\pi x) + \sin(2\pi y)\cos(2\pi c t))$. -/
def example2V (c : ℝ) (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 / c) * (Real.sin (2 * Real.pi * q.1) +
    Real.sin (2 * Real.pi * q.2) * Real.cos (2 * Real.pi * c * t))

/-- **Example 2.2 is an exact smooth classical solution of the 2D acoustic
equations** for every `c ≠ 0`. -/
theorem isClassicalAcousticSol_example2 {c : ℝ} (hc : c ≠ 0) :
    IsClassicalAcousticSol c (example2P c) (example2U c) (example2V c) where
  diff_p_x _ _ _ := by unfold example2P; fun_prop
  diff_p_y _ _ _ := by unfold example2P; fun_prop
  diff_p_t _ _ _ := by unfold example2P; fun_prop
  diff_u_x _ _ _ := by unfold example2U; fun_prop
  diff_u_y _ _ _ := by unfold example2U; fun_prop
  diff_u_t _ _ _ := by unfold example2U; fun_prop
  diff_v_x _ _ _ := by unfold example2V; fun_prop
  diff_v_y _ _ _ := by unfold example2V; fun_prop
  diff_v_t _ _ _ := by unfold example2V; fun_prop
  eq_p q t _ := by
    have hpt : pdT (example2P c) q t =
        2 * Real.pi * (Real.cos (2 * Real.pi * q.1) - Real.cos (2 * Real.pi * q.2)) *
          Real.cos (2 * Real.pi * c * t) := by
      have hd := (hasDerivAt_sin_two_pi_c_mul c t).const_mul
        ((1 / c) * (Real.cos (2 * Real.pi * q.1) - Real.cos (2 * Real.pi * q.2)))
      rw [pdT_def]; dsimp only [example2P]; rw [hd.deriv]; field_simp [hc]
    have hux : pdX (example2U c) q t =
        -(2 * Real.pi / c) * Real.cos (2 * Real.pi * q.1) * Real.cos (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_sin_two_pi_mul q.1).mul_const
        (Real.cos (2 * Real.pi * c * t))).add_const
        (Real.sin (2 * Real.pi * q.2))).const_mul (-(1 / c))
      rw [pdX_def]; dsimp only [example2U]; rw [hd.deriv]; field_simp [hc]
    have hvy : pdY (example2V c) q t =
        (2 * Real.pi / c) * Real.cos (2 * Real.pi * q.2) * Real.cos (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_sin_two_pi_mul q.2).mul_const
        (Real.cos (2 * Real.pi * c * t))).const_add
        (Real.sin (2 * Real.pi * q.1))).const_mul (1 / c)
      rw [pdY_def]; dsimp only [example2V]; rw [hd.deriv]; field_simp [hc]
    rw [hpt, hux, hvy]
    field_simp [hc]; ring
  eq_u q t _ := by
    have hut : pdT (example2U c) q t =
        2 * Real.pi * Real.sin (2 * Real.pi * q.1) * Real.sin (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_cos_two_pi_c_mul c t).const_mul
        (Real.sin (2 * Real.pi * q.1))).add_const
        (Real.sin (2 * Real.pi * q.2))).const_mul (-(1 / c))
      rw [pdT_def]; dsimp only [example2U]; rw [hd.deriv]; field_simp [hc]
    have hpx : pdX (example2P c) q t =
        -(2 * Real.pi / c) * Real.sin (2 * Real.pi * q.1) * Real.sin (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_cos_two_pi_mul q.1).sub_const
        (Real.cos (2 * Real.pi * q.2))).const_mul
        (1 / c)).mul_const (Real.sin (2 * Real.pi * c * t))
      rw [pdX_def]; dsimp only [example2P]; rw [hd.deriv]; field_simp [hc]
    rw [hut, hpx]
    field_simp [hc]; ring
  eq_v q t _ := by
    have hvt : pdT (example2V c) q t =
        -2 * Real.pi * Real.sin (2 * Real.pi * q.2) * Real.sin (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_cos_two_pi_c_mul c t).const_mul
        (Real.sin (2 * Real.pi * q.2))).const_add
        (Real.sin (2 * Real.pi * q.1))).const_mul (1 / c)
      rw [pdT_def]; dsimp only [example2V]; rw [hd.deriv]; field_simp [hc]
    have hpy : pdY (example2P c) q t =
        (2 * Real.pi / c) * Real.sin (2 * Real.pi * q.2) * Real.sin (2 * Real.pi * c * t) := by
      have hd := (((hasDerivAt_cos_two_pi_mul q.2).const_sub
        (Real.cos (2 * Real.pi * q.1))).const_mul
        (1 / c)).mul_const (Real.sin (2 * Real.pi * c * t))
      rw [pdY_def]; dsimp only [example2P]; rw [hd.deriv]; field_simp [hc]
    rw [hvt, hpy]
    field_simp [hc]; ring

/-- Closed-form vorticity of Example 2.2:
$\omega(x, y, t) = \frac{2\pi}{c}(\cos(2\pi x) + \cos(2\pi y))$. -/
theorem acousticVorticity_example2_eq {c : ℝ} (hc : c ≠ 0) (q : ℝ × ℝ) (t : ℝ) :
    acousticVorticity (example2U c) (example2V c) q t =
      (2 * Real.pi / c) * (Real.cos (2 * Real.pi * q.1) + Real.cos (2 * Real.pi * q.2)) := by
  have hvx : pdX (example2V c) q t = (2 * Real.pi / c) * Real.cos (2 * Real.pi * q.1) := by
    have hd := ((hasDerivAt_sin_two_pi_mul q.1).add_const
      (Real.sin (2 * Real.pi * q.2) * Real.cos (2 * Real.pi * c * t))).const_mul (1 / c)
    rw [pdX_def]; dsimp only [example2V]; rw [hd.deriv]; field_simp [hc]
  have huy : pdY (example2U c) q t = -(2 * Real.pi / c) * Real.cos (2 * Real.pi * q.2) := by
    have hd := ((hasDerivAt_sin_two_pi_mul q.2).const_add
      (Real.sin (2 * Real.pi * q.1) * Real.cos (2 * Real.pi * c * t))).const_mul (-(1 / c))
    rw [pdY_def]; dsimp only [example2U]; rw [hd.deriv]; field_simp [hc]
  rw [acousticVorticity_def, hvx, huy]
  ring

/-- **Example 2.2 has nonzero vorticity**: at `(0, 0)`,
$\omega(0, 0, t) = 4\pi / c \ne 0$. -/
theorem acousticVorticity_example2_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    acousticVorticity (example2U c) (example2V c) (0, 0) t ≠ 0 := by
  rw [acousticVorticity_example2_eq hc]
  simp only [mul_zero, Real.cos_zero]
  have hpi : (2 * Real.pi / c) * (1 + 1) = 4 * Real.pi / c := by ring
  rw [hpi]
  exact div_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hc

/-- **Joint-hypothesis non-vacuity witness for smooth classical acoustic solutions**: for every
$c \ne 0$ and every regularity order $n \in \mathbb{N}$, Example 2.2 is a
$C^n$ global classical solution of the 2D linear acoustic equations with strictly nonzero vorticity
at $(0, 0)$, simultaneously satisfying all hypotheses of `acousticVorticity_const_of_contDiff`
and the $C^3$ third-order truncation accuracy theorems. -/
theorem example2_contDiff_and_sol {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    ContDiff ℝ n (fun z : (ℝ × ℝ) × ℝ ↦ example2P c z.1 z.2) ∧
    ContDiff ℝ n (fun z : (ℝ × ℝ) × ℝ ↦ example2U c z.1 z.2) ∧
    ContDiff ℝ n (fun z : (ℝ × ℝ) × ℝ ↦ example2V c z.1 z.2) ∧
    IsClassicalAcousticSol c (example2P c) (example2U c) (example2V c) ∧
    acousticVorticity (example2U c) (example2V c) (0, 0) 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_, isClassicalAcousticSol_example2 hc,
    acousticVorticity_example2_ne_zero hc 0⟩
  · unfold example2P; fun_prop
  · unfold example2U; fun_prop
  · unfold example2V; fun_prop

/-- Radial tangential speed profile $\phi(r)$ of the stationary vortex in Example 2.3: $5r$ on
$[0, 0.2]$, $2 - 5r$ on $(0.2, 0.4]$, and $0$ for $r > 0.4$. -/
def example3VortexProfile (r : ℝ) : ℝ :=
  if r ≤ 1 / 5 then 5 * r else if r ≤ 2 / 5 then 2 - 5 * r else 0

/-- Horizontal velocity $u_0(x, y) = -\frac{\phi(r)}{r} y$ of the stationary vortex in
Example 2.3 for $r = \sqrt{x^2 + y^2}$ (extended by $0$ at $(0, 0)$). -/
def example3VortexU (q : ℝ × ℝ) : ℝ :=
  let r := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  if r = 0 then 0 else -(example3VortexProfile r / r) * q.2

/-- Vertical velocity $v_0(x, y) = \frac{\phi(r)}{r} x$ of the stationary vortex in
Example 2.3 for $r = \sqrt{x^2 + y^2}$ (extended by $0$ at $(0, 0)$). -/
def example3VortexV (q : ℝ × ℝ) : ℝ :=
  let r := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)
  if r = 0 then 0 else (example3VortexProfile r / r) * q.1

/-- On the inner core $x^2 + y^2 < (1/5)^2$, the Example 2.3 vortex reduces to solid-body rotation
$u_0(x, y) = -5 y$, $v_0(x, y) = 5 x$, which is an exact stationary solution of the 2D acoustic
equations with $p = 0$. -/
theorem isClassicalAcousticSol_example3_inner (c : ℝ) :
    IsClassicalAcousticSolOn {z : (ℝ × ℝ) × ℝ | z.1.1 ^ 2 + z.1.2 ^ 2 < (1 / 5 : ℝ) ^ 2} c
      (fun _ _ ↦ 0) (fun q _ ↦ example3VortexU q) (fun q _ ↦ example3VortexV q) := by
  have hinner : ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < (1 / 5 : ℝ) ^ 2 →
      example3VortexU q = -5 * q.2 ∧ example3VortexV q = 5 * q.1 := by
    intro q hq
    have hnonneg : 0 ≤ q.1 ^ 2 + q.2 ^ 2 := by positivity
    have hr_le : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 1 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      exact Real.sqrt_le_sqrt hq.le
    by_cases hr0 : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) = 0
    · have hsum0 : q.1 ^ 2 + q.2 ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp hr0
      have hx0 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      have hy0 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      simp [example3VortexU, example3VortexV, hx0, hy0]
    · simp only [example3VortexU, example3VortexV, example3VortexProfile, hr0, ↓reduceIte, hr_le]
      constructor <;> field_simp [hr0]
  have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < (1 / 5 : ℝ) ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  refine
    { diff_p_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_t := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_x := fun q t hU ↦ ?_
      diff_u_y := fun q t hU ↦ ?_
      diff_u_t := fun _ _ _ ↦ differentiableAt_const _
      diff_v_x := fun q t hU ↦ ?_
      diff_v_y := fun q t hU ↦ ?_
      diff_v_t := fun _ _ _ ↦ differentiableAt_const _
      eq_p := fun q t hU ↦ ?_
      eq_u := fun _ _ _ ↦ by simp [pdT_def, pdX_def]
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }
  · have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1] (fun _ ↦ -5 * q.2) := by
      have hmem : {x : ℝ | (x, q.2) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
          nhds q.1 :=
        (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
      exact Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hinner (x, q.2) hx).1
    exact (differentiableAt_const _).congr_of_eventuallyEq hev
  · have hev : (fun y ↦ example3VortexU (q.1, y)) =ᶠ[nhds q.2] (fun y ↦ -5 * y) := by
      have hmem : {y : ℝ | (q.1, y) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
          nhds q.2 :=
        (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
      exact Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hinner (q.1, y) hy).1
    exact (differentiableAt_id.const_mul (-5)).congr_of_eventuallyEq hev
  · have hev : (fun x ↦ example3VortexV (x, q.2)) =ᶠ[nhds q.1] (fun x ↦ 5 * x) := by
      have hmem : {x : ℝ | (x, q.2) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
          nhds q.1 :=
        (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
      exact Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hinner (x, q.2) hx).2
    exact (differentiableAt_id.const_mul 5).congr_of_eventuallyEq hev
  · have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2] (fun _ ↦ 5 * q.1) := by
      have hmem : {y : ℝ | (q.1, y) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
          nhds q.2 :=
        (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
      exact Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hinner (q.1, y) hy).2
    exact (differentiableAt_const _).congr_of_eventuallyEq hev
  · have hux : pdX (fun q _ ↦ example3VortexU q) q t = 0 := by
      have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1] (fun _ ↦ -5 * q.2) := by
        have hmem : {x : ℝ | (x, q.2) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
            nhds q.1 :=
          (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
        exact Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hinner (x, q.2) hx).1
      rw [pdX_def, hev.deriv_eq, deriv_const]
    have hvy : pdY (fun q _ ↦ example3VortexV q) q t = 0 := by
      have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2] (fun _ ↦ 5 * q.1) := by
        have hmem : {y : ℝ | (q.1, y) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < (1 / 5 : ℝ) ^ 2}} ∈
            nhds q.2 :=
          (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
        exact Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hinner (q.1, y) hy).2
      rw [pdY_def, hev.deriv_eq, deriv_const]
    simp [pdT_def, hux, hvy]

private lemma hasDerivAt_radial_x {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun x' ↦ Real.sqrt (x' ^ 2 + y ^ 2))
      (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
  have hd : HasDerivAt (fun x' ↦ x' ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have hs := hd.sqrt hpos.ne'
  have hval : (2 * x) / (2 * Real.sqrt (x ^ 2 + y ^ 2)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
    ring
  rwa [hval] at hs

private lemma hasDerivAt_radial_y {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun y' ↦ Real.sqrt (x ^ 2 + y' ^ 2))
      (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
  have hd : HasDerivAt (fun y' ↦ x ^ 2 + y' ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have hs := hd.sqrt hpos.ne'
  have hval : (2 * y) / (2 * Real.sqrt (x ^ 2 + y ^ 2)) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
    ring
  rwa [hval] at hs

private lemma hasDerivAt_uMid_x {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun x' ↦ 5 * y - (2 * y) / Real.sqrt (x' ^ 2 + y ^ 2))
      ((2 * x * y) / Real.sqrt (x ^ 2 + y ^ 2) ^ 3) x := by
  have hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdiv := (hasDerivAt_const x (2 * y)).div (hasDerivAt_radial_x hpos) hr0
  have hd := (hasDerivAt_const x (5 * y)).sub hdiv
  have hval : 0 - (0 * Real.sqrt (x ^ 2 + y ^ 2) - 2 * y * (x / Real.sqrt (x ^ 2 + y ^ 2))) /
      Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = (2 * x * y) / Real.sqrt (x ^ 2 + y ^ 2) ^ 3 := by
    field_simp [hr0]
    ring
  rwa [hval] at hd

private lemma differentiableAt_uMid_y {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    DifferentiableAt ℝ (fun y' ↦ 5 * y' - (2 * y') / Real.sqrt (x ^ 2 + y' ^ 2)) y := by
  have hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdiv := ((hasDerivAt_id y).const_mul 2).div (hasDerivAt_radial_y hpos) hr0
  exact (((hasDerivAt_id y).const_mul 5).sub hdiv).differentiableAt

private lemma differentiableAt_vMid_x {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    DifferentiableAt ℝ (fun x' ↦ (2 * x') / Real.sqrt (x' ^ 2 + y ^ 2) - 5 * x') x := by
  have hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdiv := ((hasDerivAt_id x).const_mul 2).div (hasDerivAt_radial_x hpos) hr0
  exact (hdiv.sub ((hasDerivAt_id x).const_mul 5)).differentiableAt

private lemma hasDerivAt_vMid_y {x y : ℝ} (hpos : 0 < x ^ 2 + y ^ 2) :
    HasDerivAt (fun y' ↦ (2 * x) / Real.sqrt (x ^ 2 + y' ^ 2) - 5 * x)
      (-((2 * x * y) / Real.sqrt (x ^ 2 + y ^ 2) ^ 3)) y := by
  have hr0 : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdiv := (hasDerivAt_const y (2 * x)).div (hasDerivAt_radial_y hpos) hr0
  have hd := hdiv.sub (hasDerivAt_const y (5 * x))
  have hval : (0 * Real.sqrt (x ^ 2 + y ^ 2) - 2 * x * (y / Real.sqrt (x ^ 2 + y ^ 2))) /
      Real.sqrt (x ^ 2 + y ^ 2) ^ 2 - 0 =
      -((2 * x * y) / Real.sqrt (x ^ 2 + y ^ 2) ^ 3) := by
    field_simp [hr0]
    ring
  rwa [hval] at hd

/-- On the annular decay ring $(1/5)^2 < x^2 + y^2 < (2/5)^2$, the Example 2.3 vortex has
$u_0(x, y) = 5y - 2y / r$ and $v_0(x, y) = 2x / r - 5x$, which is divergence-free
($\partial_x u_0 + \partial_y v_0 = 2xy/r^3 - 2xy/r^3 = 0$) and hence an exact stationary
solution of the 2D acoustic equations with $p = 0$. -/
theorem isClassicalAcousticSol_example3_middle (c : ℝ) :
    IsClassicalAcousticSolOn
      {z : (ℝ × ℝ) × ℝ |
        (1 / 5 : ℝ) ^ 2 < z.1.1 ^ 2 + z.1.2 ^ 2 ∧ z.1.1 ^ 2 + z.1.2 ^ 2 < (2 / 5 : ℝ) ^ 2} c
      (fun _ _ ↦ 0) (fun q _ ↦ example3VortexU q) (fun q _ ↦ example3VortexV q) := by
  let Umid : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | (1 / 5 : ℝ) ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < (2 / 5 : ℝ) ^ 2}
  have hmid : ∀ q : ℝ × ℝ, q ∈ Umid →
      example3VortexU q = 5 * q.2 - (2 * q.2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ∧
        example3VortexV q = (2 * q.1) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) - 5 * q.1 := by
    intro q hq
    have hr_gt : 1 / 5 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)]
      exact Real.sqrt_lt_sqrt (by positivity) hq.1
    have hr_le : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 2 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact Real.sqrt_le_sqrt hq.2.le
    have hr0 : Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≠ 0 := by linarith
    have hnot1 : ¬ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 1 / 5 := by linarith
    simp only [example3VortexU, example3VortexV, example3VortexProfile, hr0, hnot1, hr_le,
      ↓reduceIte]
    constructor
    · field_simp [hr0]
      ring
    · field_simp [hr0]
  have hcont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
  have hopen : IsOpen Umid :=
    (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  refine
    { diff_p_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_t := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_x := fun q _ hU ↦ ?_
      diff_u_y := fun q _ hU ↦ ?_
      diff_u_t := fun _ _ _ ↦ differentiableAt_const _
      diff_v_x := fun q _ hU ↦ ?_
      diff_v_y := fun q _ hU ↦ ?_
      diff_v_t := fun _ _ _ ↦ differentiableAt_const _
      eq_p := fun q t hU ↦ ?_
      eq_u := fun _ _ _ ↦ by simp [pdT_def, pdX_def]
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by norm_num) hU.1
    have hmem : {x : ℝ | (x, q.2) ∈ Umid} ∈ nhds q.1 :=
      (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
    have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1]
        (fun x ↦ 5 * q.2 - (2 * q.2) / Real.sqrt (x ^ 2 + q.2 ^ 2)) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hmid (x, q.2) hx).1
    exact (hasDerivAt_uMid_x hpos).differentiableAt.congr_of_eventuallyEq hev
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by norm_num) hU.1
    have hmem : {y : ℝ | (q.1, y) ∈ Umid} ∈ nhds q.2 :=
      (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
    have hev : (fun y ↦ example3VortexU (q.1, y)) =ᶠ[nhds q.2]
        (fun y ↦ 5 * y - (2 * y) / Real.sqrt (q.1 ^ 2 + y ^ 2)) :=
      Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hmid (q.1, y) hy).1
    exact (differentiableAt_uMid_y hpos).congr_of_eventuallyEq hev
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by norm_num) hU.1
    have hmem : {x : ℝ | (x, q.2) ∈ Umid} ∈ nhds q.1 :=
      (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
    have hev : (fun x ↦ example3VortexV (x, q.2)) =ᶠ[nhds q.1]
        (fun x ↦ (2 * x) / Real.sqrt (x ^ 2 + q.2 ^ 2) - 5 * x) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hmid (x, q.2) hx).2
    exact (differentiableAt_vMid_x hpos).congr_of_eventuallyEq hev
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by norm_num) hU.1
    have hmem : {y : ℝ | (q.1, y) ∈ Umid} ∈ nhds q.2 :=
      (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
    have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2]
        (fun y ↦ (2 * q.1) / Real.sqrt (q.1 ^ 2 + y ^ 2) - 5 * q.1) :=
      Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hmid (q.1, y) hy).2
    exact (hasDerivAt_vMid_y hpos).differentiableAt.congr_of_eventuallyEq hev
  · have hpos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_trans (by norm_num) hU.1
    have hux : pdX (fun q _ ↦ example3VortexU q) q t =
        (2 * q.1 * q.2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 3 := by
      have hmem : {x : ℝ | (x, q.2) ∈ Umid} ∈ nhds q.1 :=
        (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
      have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1]
          (fun x ↦ 5 * q.2 - (2 * q.2) / Real.sqrt (x ^ 2 + q.2 ^ 2)) :=
        Filter.eventuallyEq_of_mem hmem fun x hx ↦ (hmid (x, q.2) hx).1
      rw [pdX_def, hev.deriv_eq, (hasDerivAt_uMid_x hpos).deriv]
    have hvy : pdY (fun q _ ↦ example3VortexV q) q t =
        -((2 * q.1 * q.2) / Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ^ 3) := by
      have hmem : {y : ℝ | (q.1, y) ∈ Umid} ∈ nhds q.2 :=
        (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
      have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2]
          (fun y ↦ (2 * q.1) / Real.sqrt (q.1 ^ 2 + y ^ 2) - 5 * q.1) :=
        Filter.eventuallyEq_of_mem hmem fun y hy ↦ (hmid (q.1, y) hy).2
      rw [pdY_def, hev.deriv_eq, (hasDerivAt_vMid_y hpos).deriv]
    simp [pdT_def, hux, hvy]

/-- On the outer quiescent region $x^2 + y^2 > (2/5)^2$, the Example 2.3 vortex vanishes
identically ($u_0(x, y) = 0$, $v_0(x, y) = 0$), which is an exact stationary solution of the 2D
acoustic equations with $p = 0$. -/
theorem isClassicalAcousticSol_example3_outer (c : ℝ) :
    IsClassicalAcousticSolOn {z : (ℝ × ℝ) × ℝ | (2 / 5 : ℝ) ^ 2 < z.1.1 ^ 2 + z.1.2 ^ 2} c
      (fun _ _ ↦ 0) (fun q _ ↦ example3VortexU q) (fun q _ ↦ example3VortexV q) := by
  let Uout : Set (ℝ × ℝ) := {q : ℝ × ℝ | (2 / 5 : ℝ) ^ 2 < q.1 ^ 2 + q.2 ^ 2}
  have houter : ∀ q : ℝ × ℝ, q ∈ Uout → example3VortexU q = 0 ∧ example3VortexV q = 0 := by
    intro q hq
    have hr_gt : 2 / 5 < Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      exact Real.sqrt_lt_sqrt (by positivity) hq
    have hnot1 : ¬ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 1 / 5 := by linarith
    have hnot2 : ¬ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ 2 / 5 := by linarith
    have hprof : example3VortexProfile (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) = 0 := by
      simp only [example3VortexProfile, hnot1, hnot2, ↓reduceIte]
    simp [example3VortexU, example3VortexV, hprof]
  have hopen : IsOpen Uout := isOpen_lt continuous_const (by fun_prop)
  refine
    { diff_p_x := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_y := fun _ _ _ ↦ differentiableAt_const 0
      diff_p_t := fun _ _ _ ↦ differentiableAt_const 0
      diff_u_x := fun q _ hU ↦ ?_
      diff_u_y := fun q _ hU ↦ ?_
      diff_u_t := fun _ _ _ ↦ differentiableAt_const _
      diff_v_x := fun q _ hU ↦ ?_
      diff_v_y := fun q _ hU ↦ ?_
      diff_v_t := fun _ _ _ ↦ differentiableAt_const _
      eq_p := fun q t hU ↦ ?_
      eq_u := fun _ _ _ ↦ by simp [pdT_def, pdX_def]
      eq_v := fun _ _ _ ↦ by simp [pdT_def, pdY_def] }
  · have hmem : {x : ℝ | (x, q.2) ∈ Uout} ∈ nhds q.1 :=
      (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
    have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1] (fun _ ↦ 0) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ (houter (x, q.2) hx).1
    exact (differentiableAt_const 0).congr_of_eventuallyEq hev
  · have hmem : {y : ℝ | (q.1, y) ∈ Uout} ∈ nhds q.2 :=
      (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
    have hev : (fun y ↦ example3VortexU (q.1, y)) =ᶠ[nhds q.2] (fun _ ↦ 0) :=
      Filter.eventuallyEq_of_mem hmem fun y hy ↦ (houter (q.1, y) hy).1
    exact (differentiableAt_const 0).congr_of_eventuallyEq hev
  · have hmem : {x : ℝ | (x, q.2) ∈ Uout} ∈ nhds q.1 :=
      (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
    have hev : (fun x ↦ example3VortexV (x, q.2)) =ᶠ[nhds q.1] (fun _ ↦ 0) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ (houter (x, q.2) hx).2
    exact (differentiableAt_const 0).congr_of_eventuallyEq hev
  · have hmem : {y : ℝ | (q.1, y) ∈ Uout} ∈ nhds q.2 :=
      (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
    have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2] (fun _ ↦ 0) :=
      Filter.eventuallyEq_of_mem hmem fun y hy ↦ (houter (q.1, y) hy).2
    exact (differentiableAt_const 0).congr_of_eventuallyEq hev
  · have hux : pdX (fun q _ ↦ example3VortexU q) q t = 0 := by
      have hmem : {x : ℝ | (x, q.2) ∈ Uout} ∈ nhds q.1 :=
        (hopen.preimage (by fun_prop : Continuous fun x : ℝ ↦ (x, q.2))).mem_nhds hU
      have hev : (fun x ↦ example3VortexU (x, q.2)) =ᶠ[nhds q.1] (fun _ ↦ 0) :=
        Filter.eventuallyEq_of_mem hmem fun x hx ↦ (houter (x, q.2) hx).1
      rw [pdX_def, hev.deriv_eq, deriv_const]
    have hvy : pdY (fun q _ ↦ example3VortexV q) q t = 0 := by
      have hmem : {y : ℝ | (q.1, y) ∈ Uout} ∈ nhds q.2 :=
        (hopen.preimage (by fun_prop : Continuous fun y : ℝ ↦ (q.1, y))).mem_nhds hU
      have hev : (fun y ↦ example3VortexV (q.1, y)) =ᶠ[nhds q.2] (fun _ ↦ 0) :=
        Filter.eventuallyEq_of_mem hmem fun y hy ↦ (houter (q.1, y) hy).2
      rw [pdY_def, hev.deriv_eq, deriv_const]
    simp [pdT_def, hux, hvy]

/-- Discontinuous initial velocity $u_0(x, y) = v_0(x, y)$ of Example 2.4:
$+1/\sqrt{2}$ for $|y| < |x|$ and $-1/\sqrt{2}$ for $|y| \ge |x|$. -/
def example4InitialU (q : ℝ × ℝ) : ℝ :=
  if |q.2| < |q.1| then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)

/-- Discontinuous initial pressure $p_0(x, y) = 1$ of Example 2.4. -/
def example4InitialP (_q : ℝ × ℝ) : ℝ := 1

end Benchmarks

/-! ### 3. Finite Volume Update, CFL Condition, and 2D Space-Time Simpson Flux -/

section FiniteVolumeAndSimpson

/-- Acoustic Courant–Friedrichs–Lewy (CFL) number on a uniform Cartesian grid with mesh widths
$\Delta x, \Delta y$, sound speed $c$, and time step $\Delta t$ (Section 2.1.1, line 275):
$$\mathrm{CFL} = \max\left\{\frac{c\Delta t}{\Delta x}, \frac{c\Delta t}{\Delta y}\right\}.$$ -/
def cflNumber (c Δt Δx Δy : ℝ) : ℝ :=
  max (c * Δt / Δx) (c * Δt / Δy)

theorem cflNumber_def (c Δt Δx Δy : ℝ) :
    cflNumber c Δt Δx Δy = max (c * Δt / Δx) (c * Δt / Δy) := rfl

/-- Conservative two-dimensional Cartesian finite volume update:
$$Q_{i,j}^{n+1} = Q_{i,j}^n - \frac{\Delta t}{\Delta x}\bigl(F_{i+1/2,j} - F_{i-1/2,j}\bigr)
  - \frac{\Delta t}{\Delta y}\bigl(G_{i,j+1/2} - G_{i,j-1/2}\bigr).$$ -/
def fvStep (Δt Δx Δy : ℝ) (Q F G : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  Q i j - (Δt / Δx) * (F (i + 1) j - F i j) - (Δt / Δy) * (G i (j + 1) - G i j)

theorem fvStep_def (Δt Δx Δy : ℝ) (Q F G : ℤ → ℤ → ℝ) (i j : ℤ) :
    fvStep Δt Δx Δy Q F G i j =
      Q i j - (Δt / Δx) * (F (i + 1) j - F i j) - (Δt / Δy) * (G i (j + 1) - G i j) := rfl

/-- **Exact discrete conservation on a periodic $N_x \times N_y$ Cartesian grid**: summing the
updated cell averages `fvStep Δt Δx Δy Q F G i j` over `i ∈ range Nx` and `j ∈ range Ny`
preserves the total grid sum whenever `F` is $N_x$-periodic in $i$ and `G` is $N_y$-periodic
in $j$. -/
theorem sum_fvStep_periodic (Δt Δx Δy : ℝ) (Q F G : ℤ → ℤ → ℝ) (Nx Ny : ℕ)
    (hF : ∀ j : ℤ, F (Nx : ℤ) j = F 0 j) (hG : ∀ i : ℤ, G i (Ny : ℤ) = G i 0) :
    ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny, fvStep Δt Δx Δy Q F G (i : ℤ) (j : ℤ) =
      ∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny, Q (i : ℤ) (j : ℤ) := by
  have htelX : ∀ j : ℤ, ∑ i ∈ Finset.range Nx, (F ((i : ℤ) + 1) j - F (i : ℤ) j) = 0 := fun j ↦ by
    have hstep : ∀ i : ℕ, F ((i : ℤ) + 1) j - F (i : ℤ) j =
        F ((i + 1 : ℕ) : ℤ) j - F (i : ℤ) j := fun i ↦ by push_cast; rfl
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun i : ℕ ↦ F (i : ℤ) j) Nx, hF j, Nat.cast_zero, sub_self]
  have htelY : ∀ i : ℤ, ∑ j ∈ Finset.range Ny, (G i ((j : ℤ) + 1) - G i (j : ℤ)) = 0 := fun i ↦ by
    have hstep : ∀ j : ℕ, G i ((j : ℤ) + 1) - G i (j : ℤ) =
        G i ((j + 1 : ℕ) : ℤ) - G i (j : ℤ) := fun j ↦ by push_cast; rfl
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun j : ℕ ↦ G i (j : ℤ)) Ny, hG i, Nat.cast_zero, sub_self]
  have hsumX : (∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      (F ((i : ℤ) + 1) j - F (i : ℤ) j)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦ htelX (j : ℤ)
  have hsumY : (∑ i ∈ Finset.range Nx, ∑ j ∈ Finset.range Ny,
      (G (i : ℤ) ((j : ℤ) + 1) - G (i : ℤ) (j : ℤ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ htelY (i : ℤ)
  have hrow : ∀ i : ℕ, ∑ j ∈ Finset.range Ny, fvStep Δt Δx Δy Q F G (i : ℤ) (j : ℤ) =
      (∑ j ∈ Finset.range Ny, Q (i : ℤ) (j : ℤ)) -
        (Δt / Δx) * (∑ j ∈ Finset.range Ny, (F ((i : ℤ) + 1) (j : ℤ) - F (i : ℤ) (j : ℤ))) -
        (Δt / Δy) * (∑ j ∈ Finset.range Ny, (G (i : ℤ) ((j : ℤ) + 1) - G (i : ℤ) (j : ℤ))) :=
    fun i ↦ by simp only [fvStep_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsumX, hsumY]
  ring

/-- Two-dimensional space-time Simpson quadrature average (`\label{eqn:simpson}`, lines 220–233)
of a flux integrand $\varphi(y, t)$ over $[y_0, y_1] \times [t_0, t_1]$ using the 9-point tensor
weights $\frac{1}{36}(1, 4, 1; 4, 16, 4; 1, 4, 1)$. -/
def simpsonFlux2D (φ : ℝ → ℝ → ℝ) (y₀ y₁ t₀ t₁ : ℝ) : ℝ :=
  let ym := (y₀ + y₁) / 2
  let tm := (t₀ + t₁) / 2
  (1 / 36 : ℝ) *
    ((φ y₀ t₀ + 4 * φ ym t₀ + φ y₁ t₀) +
     4 * (φ y₀ tm + 4 * φ ym tm + φ y₁ tm) +
     (φ y₀ t₁ + 4 * φ ym t₁ + φ y₁ t₁))

theorem simpsonFlux2D_def (φ : ℝ → ℝ → ℝ) (y₀ y₁ t₀ t₁ : ℝ) :
    simpsonFlux2D φ y₀ y₁ t₀ t₁ =
      (1 / 36 : ℝ) *
        ((φ y₀ t₀ + 4 * φ ((y₀ + y₁) / 2) t₀ + φ y₁ t₀) +
         4 * (φ y₀ ((t₀ + t₁) / 2) + 4 * φ ((y₀ + y₁) / 2) ((t₀ + t₁) / 2) +
           φ y₁ ((t₀ + t₁) / 2)) +
         (φ y₀ t₁ + 4 * φ ((y₀ + y₁) / 2) t₁ + φ y₁ t₁)) := rfl

/-- Tensor-product factorization of the 9-point space-time Simpson flux in
terms of the canonical 1D `Quadrature.simpsonAvg` operator. -/
theorem simpsonFlux2D_eq_iterated_simpsonAvg (φ : ℝ → ℝ → ℝ) (y₀ y₁ t₀ t₁ : ℝ) :
    simpsonFlux2D φ y₀ y₁ t₀ t₁ =
      simpsonAvg (fun t ↦ simpsonAvg (fun y ↦ φ y t) y₀ y₁) t₀ t₁ := by
  simp only [simpsonFlux2D_def, simpsonAvg_def]
  ring

/-- **Bicubic space-time exactness of the 2D Simpson numerical flux**:
for any bivariate polynomial $\varphi(y, t) = \sum_{a=0}^3 \sum_{b=0}^3 c_{a,b} y^a t^b$ of degree
at most $3$ in each variable and any $y_0 \ne y_1$, $t_0 \ne t_1$, `simpsonFlux2D` equals the
exact normalized space-time cell average
$(y_1 - y_0)^{-1}(t_1 - t_0)^{-1} \int_{t_0}^{t_1} \int_{y_0}^{y_1} \varphi(y, t)\,dy\,dt$. -/
theorem simpsonFlux2D_exact_bicubic (c : Fin 4 → Fin 4 → ℝ)
    {y₀ y₁ t₀ t₁ : ℝ} (hy : y₀ ≠ y₁) (ht : t₀ ≠ t₁) :
    let φ : ℝ → ℝ → ℝ := fun y t ↦
      ∑ a : Fin 4, ∑ b : Fin 4, c a b * y ^ (a : ℕ) * t ^ (b : ℕ)
    simpsonFlux2D φ y₀ y₁ t₀ t₁ =
      (y₁ - y₀)⁻¹ * (t₁ - t₀)⁻¹ *
        ∫ t in t₀..t₁, ∫ y in y₀..y₁, φ y t := by
  intro φ
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h1d_y : ∀ t : ℝ, simpsonAvg (fun y ↦ φ y t) y₀ y₁ =
      (y₁ - y₀)⁻¹ * ∫ y in y₀..y₁, φ y t := fun t ↦ by
    have hpoly : (fun y ↦ φ y t) = fun y ↦
        (∑ b : Fin 4, c 0 b * t ^ (b : ℕ)) +
        (∑ b : Fin 4, c 1 b * t ^ (b : ℕ)) * y +
        (∑ b : Fin 4, c 2 b * t ^ (b : ℕ)) * y ^ 2 +
        (∑ b : Fin 4, c 3 b * t ^ (b : ℕ)) * y ^ 3 := by
      funext y
      simp only [φ, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        mul_one]
      rw [h3]; ring
    rw [hpoly]
    have herr := simpsonError_cubic_poly hy (∑ b : Fin 4, c 0 b * t ^ (b : ℕ))
      (∑ b : Fin 4, c 1 b * t ^ (b : ℕ)) (∑ b : Fin 4, c 2 b * t ^ (b : ℕ))
      (∑ b : Fin 4, c 3 b * t ^ (b : ℕ))
    rw [simpsonError_def, sub_eq_zero] at herr
    exact herr
  have h1d_t : simpsonAvg (fun t ↦ (y₁ - y₀)⁻¹ * ∫ y in y₀..y₁, φ y t) t₀ t₁ =
      (t₁ - t₀)⁻¹ * ∫ t in t₀..t₁, (y₁ - y₀)⁻¹ * ∫ y in y₀..y₁, φ y t := by
    let I_y : Fin 4 → ℝ := fun b ↦
      (y₁ - y₀)⁻¹ * ∫ y in y₀..y₁, ∑ a : Fin 4, c a b * y ^ (a : ℕ)
    have hsplit : (fun t ↦ (y₁ - y₀)⁻¹ * ∫ y in y₀..y₁, φ y t) = fun t ↦
        I_y 0 + I_y 1 * t + I_y 2 * t ^ 2 + I_y 3 * t ^ 3 := by
      funext t
      have hsum_y : (fun y ↦ φ y t) = fun y ↦
          ∑ b : Fin 4, (∑ a : Fin 4, c a b * y ^ (a : ℕ)) * t ^ (b : ℕ) := by
        funext y
        simp only [φ, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hsum_y, intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_mul_const, Fin.sum_univ_four, Fin.val_zero,
          Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, mul_add]
        dsimp only [I_y]
        simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
          mul_one]
        rw [h3]; ring
      · intro b _
        exact ((by fun_prop : Continuous fun y : ℝ ↦
          (∑ a : Fin 4, c a b * y ^ (a : ℕ)) * t ^ (b : ℕ))).intervalIntegrable _ _
    rw [hsplit]
    have herr := simpsonError_cubic_poly ht (I_y 0) (I_y 1) (I_y 2) (I_y 3)
    rw [simpsonError_def, sub_eq_zero] at herr
    exact herr
  rw [simpsonFlux2D_eq_iterated_simpsonAvg]
  simp_rw [h1d_y]
  rw [h1d_t, intervalIntegral.integral_const_mul]
  ring

end FiniteVolumeAndSimpson

end Papers.arxiv_2512_16359
