module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cheridito, Jean-Loup Dupret,
   Donatien Hainaut, "Deep Learning for Continuous-Time Stochastic Control with Jumps",
   arXiv:2505.15602 (v3), https://arxiv.org/abs/2505.15602. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.ExitTimeVerification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Controlled Jump-Diffusion Operators, Hamiltonians, and Martingale-Problem Dynamics

Foundational definitions and algebraic/integral API for Sections 1–4 of Patrick Cheridito,
Jean-Loup Dupret,
and Donatien Hainaut, *"Deep Learning for Continuous-Time Stochastic Control with Jumps"*
(`arXiv:2505.15602v3`), proved under standard Lean axioms.

## Main declarations

* Differential and jump operators: `jumpCtrlTimeDeriv`, `jumpCtrlSpaceGrad`,
  `jumpCtrlSpaceHessian`, `jumpCtrlDiffusionOp`, `jumpCtrlJumpDiff`, `jumpCtrlJumpIntegral`,
  `jumpCtrlGenerator`.
* Hamiltonians and scaled Bellman operator: `jumpCtrlHamiltonian`, `jumpCtrlExtHamiltonian`,
  `jumpCtrlG`, `jumpCtrlCalG`, `jumpCtrlBellmanOp`,
  `integral_jumpCtrlCalG_eq_jumpCtrlExtHamiltonian`,
  `integral_jumpCtrlG_eq_add_jumpCtrlExtHamiltonian`, `jumpCtrlBellmanOp_eq_self_iff`,
  `integral_jumpCtrlG_eq_jumpCtrlBellmanOp`.
* Parabolic $C^{1,2}$ regularity space and HJB equation: `IsJumpCtrlC12`, `IsInJumpCtrlClassV`,
  `IsInJumpCtrlSpace`, `isJumpCtrlC12_of_contDiff`, `isInJumpCtrlClassV_of_contDiff`,
  `isInJumpCtrlSpace_of_contDiff`, `IsJumpCtrlHJBSolution`.
* Controlled jump-diffusion Dynkin problem and value function: `SolvesJumpDiffusionDynkin`,
  `IsAdmissibleJumpControl`, `jumpCtrlProcessReward`, `jumpCtrlPolicyReward`,
  `jumpCtrlValueFunction`.

## Source correspondence

* `GPI2.tex`:
  * Section 1 (`\label{sec:intro}`,
    Footnote 2): `jumpCtrlTimeDeriv`, `jumpCtrlSpaceGrad`, `jumpCtrlSpaceHessian`,
    `jumpCtrlDiffusionOp`, `jumpCtrlJumpDiff`, `jumpCtrlJumpIntegral`, `jumpCtrlGenerator`,
    `jumpCtrlHamiltonian`, `IsJumpCtrlC12`, `IsInJumpCtrlClassV`, `IsInJumpCtrlSpace`,
    `IsJumpCtrlHJBSolution`, `SolvesJumpDiffusionDynkin`, `IsAdmissibleJumpControl`,
    `jumpCtrlProcessReward`, `jumpCtrlPolicyReward`, `jumpCtrlValueFunction`.
  * Section 3 and Section 4 (`\label{Ht}`, Footnote 5):
    `jumpCtrlExtHamiltonian`, `jumpCtrlG`, `jumpCtrlCalG`, `jumpCtrlBellmanOp`,
    `jumpCtrlBellmanOp_eq_self_of_extHamiltonian_eq_zero`, `jumpCtrlBellmanOp_eq_self_iff`,
    `integral_jumpCtrlG_eq_jumpCtrlBellmanOp`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_15602

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Gradient Matrix RealInnerProductSpace

/-! ### Finite-horizon controlled jump-diffusion differential and Hamiltonian operators -/

section Operators

variable {d k : ℕ} {A Z : Type*}

/-- Partial time derivative `∂_t v(t, x)` of `v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ`. -/
def jumpCtrlTimeDeriv (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun s ↦ v (s, x)) t

theorem jumpCtrlTimeDeriv_def (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlTimeDeriv v = fun t x ↦ deriv (fun s ↦ v (s, x)) t := by
  ext t x; rw [jumpCtrlTimeDeriv]

@[simp, grind =]
theorem jumpCtrlTimeDeriv_apply (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : jumpCtrlTimeDeriv v t x = deriv (fun s ↦ v (s, x)) t := by
  rw [jumpCtrlTimeDeriv]

/-- Spatial gradient `∇_x v(t, x)` of `v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ`. -/
def jumpCtrlSpaceGrad (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ v (t, y)) x

theorem jumpCtrlSpaceGrad_def (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlSpaceGrad v = fun t x ↦ gradient (fun y ↦ v (t, y)) x := by
  ext t x : 2; rw [jumpCtrlSpaceGrad]

@[simp, grind =]
theorem jumpCtrlSpaceGrad_apply (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : jumpCtrlSpaceGrad v t x = gradient (fun y ↦ v (t, y)) x := by
  rw [jumpCtrlSpaceGrad]

/-- Spatial coordinate Hessian matrix `∇²_x v(t, x)` of `v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ`. -/
def jumpCtrlSpaceHessian (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix (fun y ↦ v (t, y)) x

theorem jumpCtrlSpaceHessian_def (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlSpaceHessian v = fun t x ↦ hessianMatrix (fun y ↦ v (t, y)) x := by
  ext t x : 2; rw [jumpCtrlSpaceHessian]

@[simp, grind =]
theorem jumpCtrlSpaceHessian_apply (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlSpaceHessian v t x = hessianMatrix (fun y ↦ v (t, y)) x := by
  rw [jumpCtrlSpaceHessian]

/-- Controlled second-order spatial diffusion operator
`β(t, x, a)ᵀ ∇_x v(t, x) + (1 / 2) Tr[σ(t, x, a) σ(t, x, a)ᵀ ∇²_x v(t, x)]`. -/
def jumpCtrlDiffusionOp (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace ((σ t x a * (σ t x a)ᵀ) * jumpCtrlSpaceHessian v t x)

theorem jumpCtrlDiffusionOp_def (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlDiffusionOp β σ v = fun t x a ↦ ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((σ t x a * (σ t x a)ᵀ) * jumpCtrlSpaceHessian v t x) := by
  ext t x a; rw [jumpCtrlDiffusionOp]

@[simp, grind =]
theorem jumpCtrlDiffusionOp_apply
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlDiffusionOp β σ v t x a = ⟪β t x a, jumpCtrlSpaceGrad v t x⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace ((σ t x a * (σ t x a)ᵀ) * jumpCtrlSpaceHessian v t x) := by
  rw [jumpCtrlDiffusionOp]

/-- Single-jump value increment `v(t, x + γ(t, x, z, a)) - v(t, x)`. -/
def jumpCtrlJumpDiff (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : ℝ :=
  v (t, x + γ t x z a) - v (t, x)

theorem jumpCtrlJumpDiff_def (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlJumpDiff γ v = fun t x z a ↦ v (t, x + γ t x z a) - v (t, x) := by
  ext t x z a; rw [jumpCtrlJumpDiff]

@[simp, grind =]
theorem jumpCtrlJumpDiff_apply
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : jumpCtrlJumpDiff γ v t x z a = v (t, x + γ t x z a) - v (t, x) := by
  rw [jumpCtrlJumpDiff]

/-- Expected jump increment `𝔼^𝒵[v(t, x + γ(t, x, Z₁, a)) - v(t, x)]` under `μZ`. -/
def jumpCtrlJumpIntegral [MeasurableSpace Z] (μZ : Measure Z)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  ∫ z, jumpCtrlJumpDiff γ v t x z a ∂μZ

theorem jumpCtrlJumpIntegral_def [MeasurableSpace Z] (μZ : Measure Z)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlJumpIntegral μZ γ v = fun t x a ↦ ∫ z, jumpCtrlJumpDiff γ v t x z a ∂μZ := by
  ext t x a; rw [jumpCtrlJumpIntegral]

@[simp, grind =]
theorem jumpCtrlJumpIntegral_apply [MeasurableSpace Z] (μZ : Measure Z)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlJumpIntegral μZ γ v t x a = ∫ z, jumpCtrlJumpDiff γ v t x z a ∂μZ := by
  rw [jumpCtrlJumpIntegral]

/-- Space-time jump-diffusion generator
`∂_t v(t, x) + β(t, x, a)ᵀ ∇_x v(t, x) + (1 / 2) Tr[σ σᵀ ∇²_x v] + λ 𝔼^𝒵[v(t, x + γ) - v(t, x)]`. -/
def jumpCtrlGenerator [MeasurableSpace Z] (μZ : Measure Z)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  jumpCtrlTimeDeriv v t x + jumpCtrlDiffusionOp β σ v t x a +
    lam t x a * jumpCtrlJumpIntegral μZ γ v t x a

theorem jumpCtrlGenerator_def [MeasurableSpace Z] (μZ : Measure Z)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlGenerator μZ β σ lam γ v = fun t x a ↦ jumpCtrlTimeDeriv v t x +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a := by
  ext t x a; rw [jumpCtrlGenerator]

@[simp, grind =]
theorem jumpCtrlGenerator_apply [MeasurableSpace Z] (μZ : Measure Z)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlGenerator μZ β σ lam γ v t x a = jumpCtrlTimeDeriv v t x +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a := by
  rw [jumpCtrlGenerator]

/-- Controlled Hamiltonian `H(t, x, v, a)` for jump diffusions. -/
def jumpCtrlHamiltonian [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  f t x a + jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a

theorem jumpCtrlHamiltonian_def [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlHamiltonian μZ f β σ lam γ v = fun t x a ↦ f t x a +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a := by
  ext t x a; rw [jumpCtrlHamiltonian]

@[simp, grind =]
theorem jumpCtrlHamiltonian_apply [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlHamiltonian μZ f β σ lam γ v t x a = f t x a +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpIntegral μZ γ v t x a := by
  rw [jumpCtrlHamiltonian]

/-- Extended Hamiltonian `ℋ(t, x, v, a) := ∂_t v(t, x) + H(t, x, v, a)`. -/
def jumpCtrlExtHamiltonian [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) : ℝ :=
  jumpCtrlTimeDeriv v t x + jumpCtrlHamiltonian μZ f β σ lam γ v t x a

theorem jumpCtrlExtHamiltonian_def [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v = fun t x a ↦
      jumpCtrlTimeDeriv v t x + jumpCtrlHamiltonian μZ f β σ lam γ v t x a := by
  ext t x a; rw [jumpCtrlExtHamiltonian]

@[simp, grind =]
theorem jumpCtrlExtHamiltonian_apply [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a =
      jumpCtrlTimeDeriv v t x + jumpCtrlHamiltonian μZ f β σ lam γ v t x a := by
  rw [jumpCtrlExtHamiltonian]

/-- The extended Hamiltonian decomposes as running reward `f` plus space-time generator. -/
theorem jumpCtrlExtHamiltonian_eq_add_generator [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A) :
    jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a =
      f t x a + jumpCtrlGenerator μZ β σ lam γ v t x a := by
  rw [jumpCtrlExtHamiltonian_apply, jumpCtrlHamiltonian_apply, jumpCtrlGenerator_apply]; ring

/-- Expectation-free scaled Hamiltonian `G_ζ(t, x, z, v, a) := v(t, x) + ζ * 𝒢(t, x, z, v, a)`
evaluated at a single jump realization `z : Z`. -/
def jumpCtrlG (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : ℝ :=
  v (t, x) + ζ * (jumpCtrlTimeDeriv v t x + f t x a + jumpCtrlDiffusionOp β σ v t x a +
    lam t x a * jumpCtrlJumpDiff γ v t x z a)

theorem jumpCtrlG_def (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlG f β σ lam γ ζ v = fun t x z a ↦ v (t, x) + ζ * (jumpCtrlTimeDeriv v t x +
      f t x a + jumpCtrlDiffusionOp β σ v t x a +
      lam t x a * jumpCtrlJumpDiff γ v t x z a) := by
  ext t x z a; rw [jumpCtrlG]

@[simp, grind =]
theorem jumpCtrlG_apply (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : jumpCtrlG f β σ lam γ ζ v t x z a = v (t, x) + ζ *
      (jumpCtrlTimeDeriv v t x + f t x a + jumpCtrlDiffusionOp β σ v t x a +
        lam t x a * jumpCtrlJumpDiff γ v t x z a) := by
  rw [jumpCtrlG]

/-- Extended expectation-free Hamiltonian `𝒢(t, x, z, v, a)`. -/
def jumpCtrlCalG (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : ℝ :=
  jumpCtrlTimeDeriv v t x + f t x a + jumpCtrlDiffusionOp β σ v t x a +
    lam t x a * jumpCtrlJumpDiff γ v t x z a

theorem jumpCtrlCalG_def (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlCalG f β σ lam γ v = fun t x z a ↦ jumpCtrlTimeDeriv v t x + f t x a +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpDiff γ v t x z a := by
  ext t x z a; rw [jumpCtrlCalG]

@[simp, grind =]
theorem jumpCtrlCalG_apply (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) : jumpCtrlCalG f β σ lam γ v t x z a = jumpCtrlTimeDeriv v t x + f t x a +
      jumpCtrlDiffusionOp β σ v t x a + lam t x a * jumpCtrlJumpDiff γ v t x z a := by
  rw [jumpCtrlCalG]

/-- Decomposition `G_ζ(t, x, z, v, a) = v(t, x) + ζ * 𝒢(t, x, z, v, a)`. -/
theorem jumpCtrlG_eq_add_jumpCtrlCalG (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) :
    jumpCtrlG f β σ lam γ ζ v t x z a =
      v (t, x) + ζ * jumpCtrlCalG f β σ lam γ v t x z a := by
  rw [jumpCtrlG_apply, jumpCtrlCalG_apply]

/-- Scaled difference `G_ζ(t, x, z, v, a) - v(t, x) = ζ * 𝒢(t, x, z, v, a)`. -/
theorem jumpCtrlG_sub_eq (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) :
    jumpCtrlG f β σ lam γ ζ v t x z a - v (t, x) =
      ζ * jumpCtrlCalG f β σ lam γ v t x z a := by
  rw [jumpCtrlG_eq_add_jumpCtrlCalG]; ring

/-- Relation `𝒢(t, x, z, v, a) = (G_ζ(t, x, z, v, a) - v(t, x)) / ζ` when `ζ ≠ 0`. -/
theorem jumpCtrlCalG_eq_jumpCtrlG_sub_div (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : ζ ≠ 0)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (z : Z) (a : A) :
    jumpCtrlCalG f β σ lam γ v t x z a =
      (jumpCtrlG f β σ lam γ ζ v t x z a - v (t, x)) / ζ := by
  rw [jumpCtrlG_sub_eq, mul_div_cancel_left₀ _ hζ]

/-- Integrating `𝒢(t, x, z, v, a)` over a jump probability measure `μZ` recovers the extended
Hamiltonian `ℋ(t, x, v, a)`. -/
theorem integral_jumpCtrlCalG_eq_jumpCtrlExtHamiltonian [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (hInt : Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ) :
    (∫ z, jumpCtrlCalG f β σ lam γ v t x z a ∂μZ) =
      jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a := by
  have hEq : (fun z ↦ jumpCtrlCalG f β σ lam γ v t x z a) =
      fun z ↦ (jumpCtrlTimeDeriv v t x + f t x a + jumpCtrlDiffusionOp β σ v t x a) +
        lam t x a * jumpCtrlJumpDiff γ v t x z a := by ext z; rw [jumpCtrlCalG_apply]
  rw [hEq, integral_add (integrable_const _) (hInt.const_mul (lam t x a)), integral_const,
    probReal_univ, one_smul, integral_const_mul, jumpCtrlExtHamiltonian_apply,
    jumpCtrlHamiltonian_apply, jumpCtrlJumpIntegral_apply]
  ring

/-- Integrating `G_ζ(t, x, z, v, a)` over `μZ` yields `v(t, x) + ζ * ℋ(t, x, v, a)`. -/
theorem integral_jumpCtrlG_eq_add_jumpCtrlExtHamiltonian [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (a : A)
    (hInt : Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ) :
    (∫ z, jumpCtrlG f β σ lam γ ζ v t x z a ∂μZ) =
      v (t, x) + ζ * jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a := by
  have hCalG : Integrable (fun z ↦ jumpCtrlCalG f β σ lam γ v t x z a) μZ := by
    have hEq : (fun z ↦ jumpCtrlCalG f β σ lam γ v t x z a) =
        fun z ↦ (jumpCtrlTimeDeriv v t x + f t x a + jumpCtrlDiffusionOp β σ v t x a) +
          lam t x a * jumpCtrlJumpDiff γ v t x z a := by ext z; rw [jumpCtrlCalG_apply]
    rw [hEq]; exact (integrable_const _).add (hInt.const_mul _)
  simp_rw [jumpCtrlG_eq_add_jumpCtrlCalG]
  rw [integral_add (integrable_const _) (hCalG.const_mul ζ), integral_const, probReal_univ,
    one_smul, integral_const_mul,
    integral_jumpCtrlCalG_eq_jumpCtrlExtHamiltonian μZ f β σ lam γ v t x a hInt]

/-- Continuous-time policy evaluation Bellman operator
`(T^α_ζ v)(t, x) := v(t, x) + ζ * ℋ(t, x, v, α(t, x))`. -/
def jumpCtrlBellmanOp [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  v (t, x) + ζ * jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (α t x)

theorem jumpCtrlBellmanOp_def [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A) (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    jumpCtrlBellmanOp μZ f β σ lam γ ζ α v = fun t x ↦
      v (t, x) + ζ * jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (α t x) := by
  ext t x; rw [jumpCtrlBellmanOp]

@[simp, grind =]
theorem jumpCtrlBellmanOp_apply [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlBellmanOp μZ f β σ lam γ ζ α v t x =
      v (t, x) + ζ * jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (α t x) := by
  rw [jumpCtrlBellmanOp]

/-- Any solution of `ℋ(t, x, v, α(t, x)) = 0` is a fixed point `(T^α_ζ v)(t, x) = v(t, x)` for
every scaling factor `ζ : ℝ`. -/
theorem jumpCtrlBellmanOp_eq_self_of_extHamiltonian_eq_zero [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hH : jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (α t x) = 0) :
    jumpCtrlBellmanOp μZ f β σ lam γ ζ α v t x = v (t, x) := by
  rw [jumpCtrlBellmanOp_apply, hH, mul_zero, add_zero]

/-- For nonzero scaling `ζ ≠ 0`, fixed points `(T^α_ζ v)(t, x) = v(t, x)` of the continuous-time
Bellman operator are precisely solutions of `ℋ(t, x, v, α(t, x)) = 0`. -/
theorem jumpCtrlBellmanOp_eq_self_iff [MeasurableSpace Z] (μZ : Measure Z)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {ζ : ℝ} (hζ : ζ ≠ 0) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlBellmanOp μZ f β σ lam γ ζ α v t x = v (t, x) ↔
      jumpCtrlExtHamiltonian μZ f β σ lam γ v t x (α t x) = 0 := by
  rw [jumpCtrlBellmanOp_apply, add_eq_left, mul_eq_zero, or_iff_right hζ]

/-- Conditional expectation representation `(T^α_ζ v)(t, x) = ∫ z, G_ζ(t, x, z, v, α(t, x)) ∂μZ`.
-/
theorem integral_jumpCtrlG_eq_jumpCtrlBellmanOp [MeasurableSpace Z] (μZ : Measure Z)
    [IsProbabilityMeasure μZ] (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (ζ : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin d) → A)
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hInt : Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z (α t x)) μZ) :
    (∫ z, jumpCtrlG f β σ lam γ ζ v t x z (α t x) ∂μZ) =
      jumpCtrlBellmanOp μZ f β σ lam γ ζ α v t x := by
  rw [integral_jumpCtrlG_eq_add_jumpCtrlExtHamiltonian μZ f β σ lam γ ζ v t x (α t x) hInt,
    jumpCtrlBellmanOp_apply]

end Operators

/-! ### Regularity class, HJB equation, and controlled jump-diffusion Dynkin problem -/

section DynamicsAndHJB

variable {d k : ℕ} {A Z Ω : Type*}

/-- Parabolic regularity class $C^{1,2}([0, T) \times \mathbb{R}^d)$: joint continuity of `v`,
time differentiability with jointly continuous `jumpCtrlTimeDeriv v`, and spatial `C²` regularity
with jointly continuous `jumpCtrlSpaceGrad v` and `jumpCtrlSpaceHessian v` on
`Set.Ico 0 T ×ˢ Set.univ`. -/
def IsJumpCtrlC12 (T : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn v (Set.Ico 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
    DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
    ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlTimeDeriv v p.1 p.2)
    (Set.Ico 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceGrad v p.1 p.2)
    (Set.Ico 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceHessian v p.1 p.2)
    (Set.Ico 0 T ×ˢ Set.univ)

@[simp, grind =]
theorem isJumpCtrlC12_iff (T : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsJumpCtrlC12 T v ↔
      ContinuousOn v (Set.Ico 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : EuclideanSpace ℝ (Fin d),
        DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
        ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlTimeDeriv v p.1 p.2)
        (Set.Ico 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceGrad v p.1 p.2)
        (Set.Ico 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceHessian v p.1 p.2)
        (Set.Ico 0 T ×ˢ Set.univ) := by
  rw [IsJumpCtrlC12]

/-- Jump-Hamiltonian domain class `𝒱`: functions `v` in `IsJumpCtrlC12 T` whose jump increments
`z ↦ v(t, x + γ(t, x, z, a)) - v(t, x)` are `μZ`-integrable for all `(t, x) ∈ [0, T) × D` and
`a ∈ U`. -/
def IsInJumpCtrlClassV [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsJumpCtrlC12 T v ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
    Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ)

@[simp, grind =]
theorem isInJumpCtrlClassV_iff [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInJumpCtrlClassV μZ T D U γ v ↔
      IsJumpCtrlC12 T v ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
        Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ) := by
  rw [IsInJumpCtrlClassV]

/-- Regularity class `𝒱 ∩ C([0, T] × D)`: functions `v` that are continuous on `[0, T] × D` and
belong to the parabolic jump-Hamiltonian class `IsInJumpCtrlClassV μZ T D U γ`. -/
def IsInJumpCtrlSpace [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn v (Set.Icc 0 T ×ˢ D) ∧ IsInJumpCtrlClassV μZ T D U γ v

@[simp, grind =]
theorem isInJumpCtrlSpace_iff [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsInJumpCtrlSpace μZ T D U γ v ↔
      ContinuousOn v (Set.Icc 0 T ×ˢ D) ∧ IsInJumpCtrlClassV μZ T D U γ v := by
  rw [IsInJumpCtrlSpace]

/-- Every globally $C^2$ function on `ℝ × EuclideanSpace ℝ (Fin d)` belongs to the parabolic
regularity class `IsJumpCtrlC12 T`. -/
theorem isJumpCtrlC12_of_contDiff (T : ℝ) {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ContDiff ℝ 2 v) : IsJumpCtrlC12 T v := by
  have hDiff : Differentiable ℝ v := hv.differentiable (by decide)
  have hContFDeriv : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by decide)
  have hContFDeriv2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (hv.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
  rw [isJumpCtrlC12_iff]
  refine ⟨hv.continuous.continuousOn, fun t _ x ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ((hv.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by decide)).differentiableAt
  · exact (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  · have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlTimeDeriv v p.1 p.2) =
        fun p ↦ fderiv ℝ v p ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := by
      ext ⟨t, x⟩
      rw [jumpCtrlTimeDeriv_apply, ← fderiv_apply_one_eq_deriv,
        TauCeti.fderiv_slice_left (hDiff (t, x)), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply]
    rw [hEq]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      hContFDeriv).continuousOn
  · have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceGrad v p.1 p.2) =
        fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ v p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
      ext ⟨t, x⟩ : 1
      rw [jumpCtrlSpaceGrad_apply, gradient, TauCeti.fderiv_slice_right (hDiff (t, x))]
    rw [hEq]
    refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ?_).continuousOn
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) |>.continuous.comp hContFDeriv
  · refine (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).continuousOn
    have hEq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ jumpCtrlSpaceHessian v p.1 p.2 i j) =
        fun p ↦ fderiv ℝ (fderiv ℝ v) p (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single j 1) := by
      ext ⟨t, x⟩
      rw [jumpCtrlSpaceHessian_apply, hessianMatrix_apply,
        TauCeti.fderiv_fderiv_slice_right_apply hv.contDiffAt]
    rw [hEq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).continuous.comp hContFDeriv2)

/-- Every globally $C^2$ function with `μZ`-integrable jump increments on `[0, T) × D × U` belongs
to `IsInJumpCtrlClassV μZ T D U γ`. -/
theorem isInJumpCtrlClassV_of_contDiff [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v)
    (hInt : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
      Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ) :
    IsInJumpCtrlClassV μZ T D U γ v :=
  ⟨isJumpCtrlC12_of_contDiff T hv, hInt⟩

/-- Every globally $C^2$ function with `μZ`-integrable jump increments on `[0, T) × D × U` belongs
to `IsInJumpCtrlSpace μZ T D U γ`. -/
theorem isInJumpCtrlSpace_of_contDiff [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    {v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v)
    (hInt : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D, ∀ a ∈ U,
      Integrable (fun z ↦ jumpCtrlJumpDiff γ v t x z a) μZ) :
    IsInJumpCtrlSpace μZ T D U γ v :=
  ⟨hv.continuous.continuousOn, isInJumpCtrlClassV_of_contDiff μZ T D U γ hv hInt⟩

/-- Classical finite-horizon HJB equation on `[0, T) × D` with feasible action set `U` and
terminal condition `v(T, x) = F(x)` on `D`, guarding `sSup` with `U.Nonempty` and `BddAbove`. -/
def IsJumpCtrlHJBSolution [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  U.Nonempty ∧
  (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
    BddAbove (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) ∧
    jumpCtrlTimeDeriv v t x + sSup (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) = 0) ∧
  (∀ x ∈ D, v (T, x) = F x)

@[simp, grind =]
theorem isJumpCtrlHJBSolution_iff [MeasurableSpace Z] (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsJumpCtrlHJBSolution μZ T D U f F β σ lam γ v ↔
      U.Nonempty ∧
      (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x ∈ D,
        BddAbove (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) ∧
        jumpCtrlTimeDeriv v t x + sSup (jumpCtrlHamiltonian μZ f β σ lam γ v t x '' U) = 0) ∧
      (∀ x ∈ D, v (T, x) = F x) := by
  rw [IsJumpCtrlHJBSolution]

/-- Stroock–Varadhan / Dynkin generator solution predicate for the controlled jump-diffusion
equation on `[t, T]` in domain `D` with feasible action set `U` and test-function domain `𝒟`: `X`
starts at `x` almost surely at time `t`, stays in `D`, uses actions in `U`, and satisfies the
expected Itô–Dynkin generator identity for every observable `w ∈ 𝒟`. -/
def SolvesJumpDiffusionDynkin [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (X t =ᵐ[P] fun _ ↦ x) ∧
  (∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t T, X s ω ∈ D ∧ α s ω ∈ U) ∧
  (∀ᵐ ω ∂P, X T ω ∈ D) ∧
  (∀ w ∈ 𝒟,
    (∀ᵐ ω ∂P, IntervalIntegrable
      (fun s ↦ jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) volume t T) ∧
    Integrable (fun ω ↦ w (T, X T ω)) P ∧
    Integrable (fun ω ↦
      ∫ s in t..T, jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) P ∧
    (∫ ω, w (T, X T ω) ∂P) = w (t, x) +
      ∫ ω, (∫ s in t..T, jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) ∂P)

@[simp, grind =]
theorem solvesJumpDiffusionDynkin_iff [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    SolvesJumpDiffusionDynkin P μZ T D U 𝒟 β σ lam γ X α t x ↔
      (X t =ᵐ[P] fun _ ↦ x) ∧
      (∀ᵐ ω ∂P, ∀ s ∈ Set.Ico t T, X s ω ∈ D ∧ α s ω ∈ U) ∧
      (∀ᵐ ω ∂P, X T ω ∈ D) ∧
      (∀ w ∈ 𝒟,
        (∀ᵐ ω ∂P, IntervalIntegrable
          (fun s ↦ jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) volume t T) ∧
        Integrable (fun ω ↦ w (T, X T ω)) P ∧
        Integrable (fun ω ↦
          ∫ s in t..T, jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) P ∧
        (∫ ω, w (T, X T ω) ∂P) = w (t, x) +
          ∫ ω, (∫ s in t..T, jumpCtrlGenerator μZ β σ lam γ w s (X s ω) (α s ω)) ∂P) := by
  rw [SolvesJumpDiffusionDynkin]

/-- Admissible controlled state-control pair `(X, α)` on `[t, T]` from `(t, x)`: solves the
jump-diffusion Dynkin problem on `𝒟` and has integrable running and terminal rewards. -/
def IsAdmissibleJumpControl [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  SolvesJumpDiffusionDynkin P μZ T D U 𝒟 β σ lam γ X α t x ∧
  (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ f s (X s ω) (α s ω)) volume t T) ∧
  Integrable (fun ω ↦ ∫ s in t..T, f s (X s ω) (α s ω)) P ∧
  Integrable (fun ω ↦ F (X T ω)) P

@[simp, grind =]
theorem isAdmissibleJumpControl_iff [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x ↔
      SolvesJumpDiffusionDynkin P μZ T D U 𝒟 β σ lam γ X α t x ∧
      (∀ᵐ ω ∂P, IntervalIntegrable (fun s ↦ f s (X s ω) (α s ω)) volume t T) ∧
      Integrable (fun ω ↦ ∫ s in t..T, f s (X s ω) (α s ω)) P ∧
      Integrable (fun ω ↦ F (X T ω)) P := by
  rw [IsAdmissibleJumpControl]

/-- Expected finite-horizon reward `𝔼[∫_t^T f(s, X_s, α_s) ds + F(X_T)]` for a general control
process `α : ℝ → Ω → A`. -/
def jumpCtrlProcessReward [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A) (t : ℝ) : ℝ :=
  ∫ ω, ((∫ s in t..T, f s (X s ω) (α s ω)) + F (X T ω)) ∂P

theorem jumpCtrlProcessReward_def [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A) :
    jumpCtrlProcessReward P T f F X α = fun t ↦
      ∫ ω, ((∫ s in t..T, f s (X s ω) (α s ω)) + F (X T ω)) ∂P := by
  ext t; rw [jumpCtrlProcessReward]

@[simp, grind =]
theorem jumpCtrlProcessReward_apply [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A) (t : ℝ) :
    jumpCtrlProcessReward P T f F X α t =
      ∫ ω, ((∫ s in t..T, f s (X s ω) (α s ω)) + F (X T ω)) ∂P := by
  rw [jumpCtrlProcessReward]

/-- Expected finite-horizon reward functional `V^α(t, x)` associated with a Markov feedback control
`α(s, X_s)`. -/
def jumpCtrlPolicyReward [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → EuclideanSpace ℝ (Fin d) → A) (t : ℝ) : ℝ :=
  jumpCtrlProcessReward P T f F X (fun s ω ↦ α s (X s ω)) t

theorem jumpCtrlPolicyReward_def [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → EuclideanSpace ℝ (Fin d) → A) :
    jumpCtrlPolicyReward P T f F X α = fun t ↦
      jumpCtrlProcessReward P T f F X (fun s ω ↦ α s (X s ω)) t := by
  ext t; rw [jumpCtrlPolicyReward]

@[simp, grind =]
theorem jumpCtrlPolicyReward_apply [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → EuclideanSpace ℝ (Fin d) → A) (t : ℝ) :
    jumpCtrlPolicyReward P T f F X α t =
      ∫ ω, ((∫ s in t..T, f s (X s ω) (α s (X s ω))) + F (X T ω)) ∂P := by
  rw [jumpCtrlPolicyReward, jumpCtrlProcessReward_apply]

/-- Optimal value function `V(t, x) = sup_{(X, α)} 𝔼[∫_t^T f(s, X_s, α_s) ds + F(X_T) | X_t = x]`
over all admissible jump-diffusion pairs `(X, α)` starting at `(t, x)`. -/
def jumpCtrlValueFunction [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {J : ℝ | ∃ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A),
    IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x ∧
    J = jumpCtrlProcessReward P T f F X α t}

theorem jumpCtrlValueFunction_def [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d)) :
    jumpCtrlValueFunction P μZ T D U 𝒟 f F β σ lam γ = fun t x ↦
      sSup {J : ℝ | ∃ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A),
        IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x ∧
        J = jumpCtrlProcessReward P T f F X α t} := by
  ext t x; rw [jumpCtrlValueFunction]

@[simp, grind =]
theorem jumpCtrlValueFunction_apply [MeasurableSpace Z] [MeasurableSpace Ω]
    (P : Measure Ω) (μZ : Measure Z) (T : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (U : Set A)
    (𝒟 : Set (ℝ × EuclideanSpace ℝ (Fin d) → ℝ))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : ℝ → EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d))
    (σ : ℝ → EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin k) ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → A → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin d) → Z → A → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    jumpCtrlValueFunction P μZ T D U 𝒟 f F β σ lam γ t x =
      sSup {J : ℝ | ∃ (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (α : ℝ → Ω → A),
        IsAdmissibleJumpControl P μZ T D U 𝒟 f F β σ lam γ X α t x ∧
        J = jumpCtrlProcessReward P T f F X α t} := by
  rw [jumpCtrlValueFunction]

end DynamicsAndHJB

end Papers.arxiv_2505_15602

end
