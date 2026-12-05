module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesus-Pablo Toledo-Zucco, Frédéric
   Gouaisbaut, Gaetan Chapput, "Reduced-order Smith predictor for state feedback control with
   guaranteed stability", arXiv:2512.02579 (v1), https://arxiv.org/abs/2512.02579. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_02579/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Problem Formulation and Structure-Preserving Discretization of the Smith Predictor

This module formalizes the problem formulation and the structure-preserving Finite Element Method
(FEM) spatial discretization of the infinite-dimensional PDE-backstepping Smith predictor from
Toledo-Zucco, Gouaisbaut, and Chapput (arXiv:2512.02579v1).

## Main declarations

* `IsOpenLoopDelayedSol`: Solution predicate for the open-loop linear system with constant input
  delay $D > 0$.
* `IsTransportPDESol`: Solution predicate for the 1D transport partial differential equation on
  $[0, D] \times [0, \infty)$ with boundary input at $\zeta = D$.
* `IsOpenLoopCascadeSol`: Solution predicate for the equivalent ODE-transport PDE cascade.
* `isOpenLoopCascadeSol_iff_isOpenLoopDelayedSol`: Equivalence between the open-loop input-delayed
  ODE and the ODE-transport PDE cascade along the travelling-wave solution $u(\zeta, t) =
  U(t + \zeta - D)$.
* `backsteppingKernel`, `backsteppingStateRow`, `backsteppingTransform`,
  `idealBacksteppingControl`, `IsDesiredClosedLoopSol`: Krstic's PDE-backstepping transformation
  $w(\zeta, t)$, infinite-dimensional Smith-predictor control law $U(t)$, and target closed-loop
  system.
* `approxTransportState`, `galerkinEd`, `galerkinAd`, `galerkinBd`, `approxTransportEnergy`:
  General Galerkin spatial discretization of the transport equation and its scattering energy
  balance.
* `meshStep`, `pwLinearBasis`, `matrixEd`, `matrixAd`, `matrixBd`: Equidistant piecewise-linear
  hat basis functions on $[0, D]$ and the resulting tridiagonal mass matrix $E_d$, skew-boundary
  drift matrix $A_d$, and boundary input vector $B_d$, together with positive definiteness and
  invertibility of $E_d$.
* `gainK1`, `gainK2`, `tildeAd`, `tildeBd`, `dynamicControlLaw`, `IsDynamicControllerSol`:
  Finite-dimensional dynamic state-feedback controller $\Sigma_c$ obtained by substituting the FEM
  approximation into the backstepping control law.

## Source correspondence

* Section II:
  * `\eqref{Eq:SYS1}`: `IsOpenLoopDelayedSol`
  * `\eqref{Eq:SYS2}`: `IsTransportPDESol`, `IsOpenLoopCascadeSol`,
    `isOpenLoopCascadeSol_iff_isOpenLoopDelayedSol`
  * `\eqref{Eq:DesiredCL2}` and unnumbered backstepping transformation: `backsteppingKernel`,
    `backsteppingStateRow`, `backsteppingTransform`, `IsDesiredClosedLoopSol`,
    `backsteppingTransform_zero`, `ode_rhs_eq_desired_of_backsteppingTransform`
  * `\eqref{Eq:ControlLaw}`: `idealBacksteppingControl`, `backsteppingTransform_self_eq_zero_iff`,
    `desiredClosedLoop_after_delay`
* Section III:
  * `\eqref{Eq:ODE}`–`\eqref{Eq:Matrices}` and Remark 1: `approxTransportState`, `galerkinEd`,
    `galerkinAd`, `galerkinBd`, `galerkin_ibp_entry`, `galerkin_rhs_eq_of_boundary`,
    `galerkinAd_add_transpose`, `approxTransportEnergy`, `hasDerivAt_approxTransportEnergy`
  * Section III.B, equations `(14)`–`(16)`: `meshStep`,
    `pwLinearBasis`, `matrixEd`, `matrixAd`, `matrixBd`, `matrixEd_isSymm`, `matrixEd_posDef`,
    `matrixEd_isUnit`
  * Section III.C, `\eqref{Eq:DynamicController}`–`\eqref{Eq:K1K2}`: `gainK1`, `gainK2`,
    `tildeAd`, `tildeBd`, `dynamicControlLaw`, `IsDynamicControllerSol`,
    `idealBacksteppingControl_approx_eq_dynamicControlLaw`, `dynamicController_ode_iff`
-/

@[expose] public section

namespace Papers.arxiv_2512_02579

open Matrix intervalIntegral

/-! ### Section II.A: System in Open Loop and ODE-Transport PDE Cascade -/

/-- Solution predicate for the open-loop linear time-invariant system with constant input delay
$D$:
$$\dot{X}(t) = A X(t) + B U(t - D), \quad U(\zeta - D) = u_0(\zeta)\ (\zeta \in [0, D]),
  \quad X(0) = X_0.$$ -/
def IsOpenLoopDelayedSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i : Fin n,
    HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * U (t - D)) t) ∧
  (∀ ζ ∈ Set.Icc 0 D, U (ζ - D) = u0 ζ) ∧
  X 0 = X0

theorem isOpenLoopDelayedSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) :
    IsOpenLoopDelayedSol A B D X0 u0 X U =
      ((∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * U (t - D)) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, U (ζ - D) = u0 ζ) ∧
      X 0 = X0) :=
  rfl

@[simp, grind =]
theorem isOpenLoopDelayedSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) :
    IsOpenLoopDelayedSol A B D X0 u0 X U ↔
      (∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * U (t - D)) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, U (ζ - D) = u0 ζ) ∧
      X 0 = X0 :=
  Iff.rfl

/-- Solution predicate for the 1D transport partial differential equation on $[0, D] \times
[0, \infty)$:
$$\partial_t u(\zeta, t) = \partial_\zeta u(\zeta, t), \quad u(D, t) = U(t), \quad
  u(\zeta, 0) = u_0(\zeta)\ (\forall \zeta \in [0, D]).$$ -/
def IsTransportPDESol (D : ℝ) (u0 : ℝ → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
    HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
  (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
    HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
  (∀ t ≥ 0, u D t = U t) ∧
  (∀ ζ ∈ Set.Icc 0 D, u ζ 0 = u0 ζ)

theorem isTransportPDESol_def (D : ℝ) (u0 : ℝ → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTransportPDESol D u0 U u =
      ((∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
        HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
        HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
      (∀ t ≥ 0, u D t = U t) ∧
      (∀ ζ ∈ Set.Icc 0 D, u ζ 0 = u0 ζ)) :=
  rfl

@[simp, grind =]
theorem isTransportPDESol_iff (D : ℝ) (u0 : ℝ → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTransportPDESol D u0 U u ↔
      (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
        HasDerivAt (fun s ↦ u ζ s) (deriv (fun y ↦ u y t) ζ) t) ∧
      (∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ 0,
        HasDerivAt (fun y ↦ u y t) (deriv (fun y ↦ u y t) ζ) ζ) ∧
      (∀ t ≥ 0, u D t = U t) ∧
      (∀ ζ ∈ Set.Icc 0 D, u ζ 0 = u0 ζ) :=
  Iff.rfl

/-- Solution predicate for the open-loop ODE-transport PDE cascade interconnecting the ODE
$\dot{X}(t) = A X(t) + B u(0, t)$ with the transport PDE on $[0, D]$. -/
def IsOpenLoopCascadeSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i : Fin n,
    HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
  IsTransportPDESol D u0 U u ∧
  X 0 = X0

theorem isOpenLoopCascadeSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsOpenLoopCascadeSol A B D X0 u0 X U u =
      ((∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
      IsTransportPDESol D u0 U u ∧
      X 0 = X0) :=
  rfl

@[simp, grind =]
theorem isOpenLoopCascadeSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ) (X0 : Fin n → ℝ) (u0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsOpenLoopCascadeSol A B D X0 u0 X U u ↔
      (∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) ((A *ᵥ X t) i + B i 0 * u 0 t) t) ∧
      IsTransportPDESol D u0 U u ∧
      X 0 = X0 :=
  Iff.rfl

/-- For a differentiable input signal $U : \mathbb{R} \to \mathbb{R}$ matching the initial history
$U(\zeta - D) = u_0(\zeta)$ on $[0, D]$, the travelling-wave profile
$u(\zeta, t) = U(t + \zeta - D)$ solves the transport PDE on $[0, D] \times [0, \infty)$. -/
theorem isTransportPDESol_of_shift (D : ℝ) (u0 : ℝ → ℝ) (U : ℝ → ℝ)
    (hDiff : Differentiable ℝ U) (hInit : ∀ ζ ∈ Set.Icc 0 D, U (ζ - D) = u0 ζ) :
    IsTransportPDESol D u0 U (fun ζ t ↦ U (t + ζ - D)) := by
  have hSpatial : ∀ ζ t : ℝ,
      HasDerivAt (fun y ↦ U (t + y - D)) (deriv U (t + ζ - D)) ζ := by
    intro ζ t
    have h1 : HasDerivAt (fun y : ℝ ↦ t + y - D) 1 ζ := by
      simpa using ((hasDerivAt_id ζ).const_add t).sub_const D
    have h2 := HasDerivAt.comp ζ (hDiff (t + ζ - D)).hasDerivAt h1
    rw [mul_one] at h2
    exact h2
  have hTime : ∀ ζ t : ℝ,
      HasDerivAt (fun s ↦ U (s + ζ - D)) (deriv U (t + ζ - D)) t := by
    intro ζ t
    have h1 : HasDerivAt (fun s : ℝ ↦ s + ζ - D) 1 t := by
      simpa using ((hasDerivAt_id t).add_const ζ).sub_const D
    have h2 := HasDerivAt.comp t (hDiff (t + ζ - D)).hasDerivAt h1
    rw [mul_one] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ζ _ t _
    rw [(hSpatial ζ t).deriv]
    exact hTime ζ t
  · intro ζ _ t _
    rw [(hSpatial ζ t).deriv]
    exact hSpatial ζ t
  · intro t _
    ring_nf
  · intro ζ hζ
    simpa using hInit ζ hζ

/-- Equivalence between the open-loop delayed ODE and the ODE-transport PDE cascade under the
travelling-wave transport solution $u(\zeta, t) = U(t + \zeta - D)$. -/
theorem isOpenLoopCascadeSol_iff_isOpenLoopDelayedSol {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (D : ℝ)
    (X0 : Fin n → ℝ) (u0 : ℝ → ℝ) (X : ℝ → Fin n → ℝ) (U : ℝ → ℝ)
    (hDiff : Differentiable ℝ U) :
    IsOpenLoopCascadeSol A B D X0 u0 X U (fun ζ t ↦ U (t + ζ - D)) ↔
      IsOpenLoopDelayedSol A B D X0 u0 X U := by
  constructor
  · rintro ⟨hODE, hPDE, hX0⟩
    refine ⟨?_, ?_, hX0⟩
    · intro t ht i
      simpa using hODE t ht i
    · intro ζ hζ
      simpa using hPDE.2.2.2 ζ hζ
  · rintro ⟨hODE, hInit, hX0⟩
    refine ⟨?_, isTransportPDESol_of_shift D u0 U hDiff hInit, hX0⟩
    intro t ht i
    simpa using hODE t ht i

/-! ### Section II.B: Desired Closed-Loop System and Krstic PDE Backstepping -/

/-- The scalar convolution kernel $K e^{A s} B$ appearing in the PDE-backstepping transformation
and infinite-dimensional Smith-predictor control law. -/
noncomputable def backsteppingKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (s : ℝ) : ℝ :=
  (K * NormedSpace.exp (s • A) * B) 0 0

/-- The row vector gain $K e^{A s} \in \mathbb{R}^{1 \times n}$ appearing in the PDE-backstepping
transformation and Smith-predictor state feedback term. -/
noncomputable def backsteppingStateRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (s : ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  K * NormedSpace.exp (s • A)

/-- Krstic's PDE-backstepping transformation mapping $(X(t), u(\cdot, t))$ to the target transport
variable
$$w(\zeta, t) = u(\zeta, t) - \int_0^\zeta K e^{A(\zeta - y)} B u(y, t)\,dy
  - K e^{A \zeta} X(t).$$ -/
noncomputable def backsteppingTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (X : ℝ → Fin n → ℝ) (u : ℝ → ℝ → ℝ) (ζ t : ℝ) : ℝ :=
  u ζ t - (∫ y in (0 : ℝ)..ζ, backsteppingKernel A B K (ζ - y) * u y t) -
    ((backsteppingStateRow A K ζ) *ᵥ X t) 0

/-- The infinite-dimensional PDE-backstepping Smith-predictor control law
$$U(t) = \int_0^D K e^{A(D - \zeta)} B u(\zeta, t)\,d\zeta + K e^{A D} X(t).$$ -/
noncomputable def idealBacksteppingControl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ)
    (X : ℝ → Fin n → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ ζ in (0 : ℝ)..D, backsteppingKernel A B K (D - ζ) * u ζ t) +
    ((backsteppingStateRow A K D) *ᵥ X t) 0

/-- Solution predicate for the desired closed-loop target system
$$\dot{X}(t) = (A + B K) X(t) + B w(0, t), \quad \partial_t w = \partial_\zeta w, \quad
  w(D, t) = 0, \quad w(\zeta, 0) = w_0(\zeta).$$ -/
def IsDesiredClosedLoopSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (w0 : ℝ → ℝ) (X : ℝ → Fin n → ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i : Fin n,
    HasDerivAt (fun s ↦ X s i) (((A + B * K) *ᵥ X t) i + B i 0 * w 0 t) t) ∧
  IsTransportPDESol D w0 (fun _ ↦ 0) w

theorem isDesiredClosedLoopSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (w0 : ℝ → ℝ) (X : ℝ → Fin n → ℝ) (w : ℝ → ℝ → ℝ) :
    IsDesiredClosedLoopSol A B K D w0 X w =
      ((∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) (((A + B * K) *ᵥ X t) i + B i 0 * w 0 t) t) ∧
      IsTransportPDESol D w0 (fun _ ↦ 0) w) :=
  rfl

@[simp, grind =]
theorem isDesiredClosedLoopSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (w0 : ℝ → ℝ) (X : ℝ → Fin n → ℝ) (w : ℝ → ℝ → ℝ) :
    IsDesiredClosedLoopSol A B K D w0 X w ↔
      (∀ t ≥ 0, ∀ i : Fin n,
        HasDerivAt (fun s ↦ X s i) (((A + B * K) *ᵥ X t) i + B i 0 * w 0 t) t) ∧
      IsTransportPDESol D w0 (fun _ ↦ 0) w :=
  Iff.rfl

/-- At the outlet boundary $\zeta = 0$, the backstepping transformation reduces to
$w(0, t) = u(0, t) - K X(t)$. -/
@[simp]
theorem backsteppingTransform_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (X : ℝ → Fin n → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingTransform A B K X u 0 t = u 0 t - (K *ᵥ X t) 0 := by
  simp [backsteppingTransform, backsteppingStateRow, NormedSpace.exp_zero]

/-- Under the backstepping transformation $w(\zeta, t)$, the open-loop plant drift
$A X(t) + B u(0, t)$ equals the desired closed-loop plant drift $(A + B K) X(t) + B w(0, t)$. -/
theorem ode_rhs_eq_desired_of_backsteppingTransform {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (X : ℝ → Fin n → ℝ) (u : ℝ → ℝ → ℝ)
    (t : ℝ) (i : Fin n) :
    (A *ᵥ X t) i + B i 0 * u 0 t =
      ((A + B * K) *ᵥ X t) i + B i 0 * backsteppingTransform A B K X u 0 t := by
  rw [backsteppingTransform_zero, add_mulVec, Pi.add_apply, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, Fin.sum_univ_one]
  ring

/-- The target boundary condition $w(D, t) = 0$ holds if and only if the inlet boundary value
$u(D, t)$ is given by the infinite-dimensional backstepping control law. -/
theorem backsteppingTransform_self_eq_zero_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ)
    (X : ℝ → Fin n → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    backsteppingTransform A B K X u D t = 0 ↔
      u D t = idealBacksteppingControl A B K D X u t := by
  unfold backsteppingTransform idealBacksteppingControl
  rw [sub_sub, sub_eq_zero]

/-- In the desired closed-loop system, once the homogeneous inlet condition $w(D, t) = 0$ has
propagated across the delay interval $[0, D]$ along characteristics $w(\zeta, t) =
w(D, t + \zeta - D)$, the perturbation $w(0, t)$ vanishes for all $t \ge D$ and the plant evolves
according to the delay-free Hurwitz dynamics $\dot{X}(t) = (A + B K) X(t)$. -/
theorem desiredClosedLoop_after_delay {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (hD : 0 ≤ D) (w0 : ℝ → ℝ)
    (X : ℝ → Fin n → ℝ) (w : ℝ → ℝ → ℝ)
    (hSol : IsDesiredClosedLoopSol A B K D w0 X w)
    (hChar : ∀ ζ ∈ Set.Icc 0 D, ∀ t ≥ D, w ζ t = w D (t + ζ - D)) :
    ∀ t ≥ D, w 0 t = 0 ∧
      ∀ i : Fin n, HasDerivAt (fun s ↦ X s i) (((A + B * K) *ᵥ X t) i) t := by
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 D := ⟨le_rfl, hD⟩
  have hw0 : w 0 t = 0 := by
    rw [hChar 0 h0 t ht]
    have htd : t + 0 - D ≥ 0 := by linarith
    exact hSol.2.2.2.1 (t + 0 - D) htd
  refine ⟨hw0, ?_⟩
  intro i
  have ht0 : t ≥ 0 := le_trans hD ht
  have hDeriv := hSol.1 t ht0 i
  simpa [hw0] using hDeriv

/-! ### Section III.A: Structure-Preserving Galerkin Discretization of the Transport PDE -/

/-- The separated spatial-temporal Galerkin approximation
$$\hat{u}(\zeta, t) := \phi(\zeta)^\top \hat{u}_d(t)$$
of the transport state on $[0, D]$. -/
def approxTransportState {N : ℕ} (φ : ℝ → Fin N → ℝ) (ud : ℝ → Fin N → ℝ) (ζ t : ℝ) : ℝ :=
  dotProduct (φ ζ) (ud t)

/-- The Galerkin mass matrix
$$E_d = \int_0^D \phi(\zeta)\phi(\zeta)^\top\,d\zeta \in \mathbb{R}^{N \times N}.$$ -/
noncomputable def galerkinEd {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ ζ in (0 : ℝ)..D, φ ζ i * φ ζ j

/-- The structure-preserving Galerkin drift matrix obtained after integration by parts:
$$A_d = -\int_0^D \frac{\partial \phi}{\partial \zeta}(\zeta)\phi(\zeta)^\top\,d\zeta
  - \phi(0)\phi(0)^\top \in \mathbb{R}^{N \times N}.$$ -/
noncomputable def galerkinAd {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ -(∫ ζ in (0 : ℝ)..D, φ' ζ i * φ ζ j) - φ 0 i * φ 0 j

/-- The Galerkin boundary input matrix
$$B_d = \phi(D) \in \mathbb{R}^{N \times 1}.$$ -/
def galerkinBd {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ φ D i

/-- The discretized $L^2$ transport energy (Lyapunov function)
$$\mathcal{E}_d(t) = \frac{1}{2} \hat{u}_d(t)^\top E_d \hat{u}_d(t).$$ -/
noncomputable def approxTransportEnergy {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ)
    (ud : ℝ → Fin N → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (ud t) (galerkinEd D φ *ᵥ ud t)

/-- The Galerkin mass matrix $E_d$ is symmetric for any basis $\phi$. -/
theorem galerkinEd_isSymm {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ) :
    (galerkinEd D φ).IsSymm := by
  ext i j
  simp [galerkinEd, mul_comm]

/-- The quadratic form associated with the Galerkin mass matrix $E_d$ equals the $L^2(0, D)$
squared norm of the reconstructed spatial profile $\phi(\zeta)^\top v$. -/
theorem dotProduct_galerkinEd_mulVec {N : ℕ} (D : ℝ) (φ : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (v : Fin N → ℝ) :
    dotProduct v (galerkinEd D φ *ᵥ v) =
      ∫ ζ in (0 : ℝ)..D, (dotProduct (φ ζ) v) ^ 2 := by
  have hInt : ∀ i j : Fin N,
      IntervalIntegrable (fun ζ ↦ φ ζ i * φ ζ j) MeasureTheory.volume 0 D :=
    fun i j ↦ ((hCont i).mul (hCont j)).intervalIntegrable
  have hRow : ∀ i : Fin N,
      (∑ j : Fin N, (∫ ζ in (0 : ℝ)..D, φ ζ i * φ ζ j) * v j) =
        ∫ ζ in (0 : ℝ)..D, ∑ j : Fin N, (φ ζ i * φ ζ j) * v j := by
    intro i
    trans ∑ j : Fin N, ∫ ζ in (0 : ℝ)..D, (φ ζ i * φ ζ j) * v j
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
    · rw [← intervalIntegral.integral_finsetSum]
      intro j _
      exact (hInt i j).mul_const (v j)
  have hRowInt : ∀ i : Fin N,
      IntervalIntegrable (fun ζ ↦ ∑ j : Fin N, (φ ζ i * φ ζ j) * v j)
        MeasureTheory.volume 0 D := by
    intro i
    have hSum := IntervalIntegrable.sum Finset.univ fun j _ ↦ (hInt i j).mul_const (v j)
    rwa [Finset.sum_fn] at hSum
  simp only [mulVec, dotProduct, galerkinEd, of_apply]
  trans ∑ i : Fin N, ∫ ζ in (0 : ℝ)..D, v i * ∑ j : Fin N, (φ ζ i * φ ζ j) * v j
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hRow i, ← intervalIntegral.integral_const_mul]
  · rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      simp only [sq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · intro i _
      exact (hRowInt i).const_mul (v i)

/-- For $D \ge 0$ and continuous basis functions $\phi$, the Galerkin mass matrix $E_d$ is
positive semidefinite. -/
theorem dotProduct_galerkinEd_mulVec_nonneg {N : ℕ} (D : ℝ) (hD : 0 ≤ D)
    (φ : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (v : Fin N → ℝ) :
    0 ≤ dotProduct v (galerkinEd D φ *ᵥ v) := by
  rw [dotProduct_galerkinEd_mulVec D φ hCont v]
  exact intervalIntegral.integral_nonneg hD fun ζ _ ↦ sq_nonneg _

/-- Entrywise integration-by-parts identity for the spatial Galerkin projection of the transport
operator:
$$\int_0^D \phi_i(\zeta)\phi'_j(\zeta)\,d\zeta
  = \phi_i(D)\phi_j(D) - \phi_i(0)\phi_j(0) - \int_0^D \phi'_i(\zeta)\phi_j(\zeta)\,d\zeta
  = (A_d)_{ij} + \phi_i(D)\phi_j(D).$$ -/
theorem galerkin_ibp_entry {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (hCont' : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ' ζ i) (Set.uIcc 0 D))
    (hDeriv : ∀ ζ ∈ Set.uIcc 0 D, ∀ i : Fin N, HasDerivAt (fun y ↦ φ y i) (φ' ζ i) ζ)
    (i j : Fin N) :
    (∫ ζ in (0 : ℝ)..D, φ ζ i * φ' ζ j) =
      galerkinAd D φ φ' i j + φ D i * φ D j := by
  have hProdDeriv : ∀ ζ ∈ Set.uIcc 0 D,
      HasDerivAt (fun y ↦ φ y i * φ y j)
        (φ' ζ i * φ ζ j + φ ζ i * φ' ζ j) ζ :=
    fun ζ hζ ↦ (hDeriv ζ hζ i).mul (hDeriv ζ hζ j)
  have hInt1 : IntervalIntegrable (fun ζ ↦ φ' ζ i * φ ζ j) MeasureTheory.volume 0 D :=
    ((hCont' i).mul (hCont j)).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun ζ ↦ φ ζ i * φ' ζ j) MeasureTheory.volume 0 D :=
    ((hCont i).mul (hCont' j)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hProdDeriv (hInt1.add hInt2)
  rw [intervalIntegral.integral_add hInt1 hInt2] at hFTC
  unfold galerkinAd
  simp only [of_apply]
  linarith

/-- Under the boundary condition $\phi(D)^\top \hat{u}_d(t) = U(t)$, integrating the Galerkin
projection $\left(\int_0^D \phi \phi'^\top d\zeta\right)\hat{u}_d(t)$ by parts yields the
structure-preserving right-hand side $A_d \hat{u}_d(t) + B_d U(t)$. -/
theorem galerkin_rhs_eq_of_boundary {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (hCont' : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ' ζ i) (Set.uIcc 0 D))
    (hDeriv : ∀ ζ ∈ Set.uIcc 0 D, ∀ i : Fin N, HasDerivAt (fun y ↦ φ y i) (φ' ζ i) ζ)
    (ud : Fin N → ℝ) (U : ℝ) (hBd : dotProduct (φ D) ud = U) :
    (Matrix.of fun i j ↦ ∫ ζ in (0 : ℝ)..D, φ ζ i * φ' ζ j) *ᵥ ud =
      galerkinAd D φ φ' *ᵥ ud + fun i ↦ galerkinBd D φ i 0 * U := by
  ext i
  simp only [mulVec, dotProduct, of_apply, Pi.add_apply, galerkinBd]
  rw [← hBd]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [galerkin_ibp_entry D φ φ' hCont hCont' hDeriv i j]
  ring

/-- Symmetric part of the Galerkin drift matrix $A_d$:
$$A_d + A_d^\top = -\bigl(\phi(D)\phi(D)^\top + \phi(0)\phi(0)^\top\bigr).$$ -/
theorem galerkinAd_add_transpose {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (hCont' : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ' ζ i) (Set.uIcc 0 D))
    (hDeriv : ∀ ζ ∈ Set.uIcc 0 D, ∀ i : Fin N, HasDerivAt (fun y ↦ φ y i) (φ' ζ i) ζ) :
    galerkinAd D φ φ' + (galerkinAd D φ φ')ᵀ =
      -Matrix.of (fun i j ↦ φ D i * φ D j + φ 0 i * φ 0 j) := by
  ext i j
  have hIBP := galerkin_ibp_entry D φ φ' hCont hCont' hDeriv i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.neg_apply]
  simp only [galerkinAd, of_apply] at hIBP ⊢
  have hComm : (∫ ζ in (0 : ℝ)..D, φ ζ i * φ' ζ j) =
      ∫ ζ in (0 : ℝ)..D, φ' ζ j * φ ζ i := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ mul_comm _ _
  linarith

/-- Quadratic form of the Galerkin drift matrix $A_d$: for every state vector $v \in \mathbb{R}^N$,
$$v^\top A_d v = -\frac{1}{2}\bigl(\phi(0)^\top v\bigr)^2
  - \frac{1}{2}\bigl(\phi(D)^\top v\bigr)^2.$$ -/
theorem dotProduct_galerkinAd_mulVec {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (hCont' : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ' ζ i) (Set.uIcc 0 D))
    (hDeriv : ∀ ζ ∈ Set.uIcc 0 D, ∀ i : Fin N, HasDerivAt (fun y ↦ φ y i) (φ' ζ i) ζ)
    (v : Fin N → ℝ) :
    dotProduct v (galerkinAd D φ φ' *ᵥ v) =
      -(1 / 2 : ℝ) * (dotProduct (φ 0) v) ^ 2 -
        (1 / 2 : ℝ) * (dotProduct (φ D) v) ^ 2 := by
  have hSym := galerkinAd_add_transpose D φ φ' hCont hCont' hDeriv
  have hTrans : dotProduct v ((galerkinAd D φ φ')ᵀ *ᵥ v) =
      dotProduct v (galerkinAd D φ φ' *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hSum : dotProduct v ((galerkinAd D φ φ' + (galerkinAd D φ φ')ᵀ) *ᵥ v) =
      2 * dotProduct v (galerkinAd D φ φ' *ᵥ v) := by
    rw [add_mulVec, dotProduct_add, hTrans]
    ring
  rw [hSym] at hSum
  have hSq : ∀ w : Fin N → ℝ,
      (dotProduct w v) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, v i * (w i * w j * v j) := by
    intro w
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hBnd : dotProduct v ((-Matrix.of (fun i j ↦ φ D i * φ D j + φ 0 i * φ 0 j)) *ᵥ v) =
      -((dotProduct (φ 0) v) ^ 2 + (dotProduct (φ D) v) ^ 2) := by
    rw [neg_mulVec, dotProduct_neg, hSq (φ 0), hSq (φ D)]
    congr 1
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Structure-preserving scattering energy balance (Remark 1): along any trajectory of the
discretized transport ODE $E_d \dot{\hat{u}}_d(t) = A_d \hat{u}_d(t) + B_d U(t)$, the time
derivative of the discretized energy $\mathcal{E}_d(t) = \frac{1}{2}\hat{u}_d^\top E_d \hat{u}_d$
satisfies
$$\dot{\mathcal{E}}_d(t) = -\frac{1}{2}\hat{u}(0, t)^2
  - \frac{1}{2}\bigl(\hat{u}(D, t) - U(t)\bigr)^2 + \frac{1}{2}U(t)^2,$$
so for $U(t) = 0$ the discretized ODE is Lyapunov stable for every approximation order $N$. -/
theorem hasDerivAt_approxTransportEnergy {N : ℕ} (D : ℝ) (φ φ' : ℝ → Fin N → ℝ)
    (hCont : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ ζ i) (Set.uIcc 0 D))
    (hCont' : ∀ i : Fin N, ContinuousOn (fun ζ ↦ φ' ζ i) (Set.uIcc 0 D))
    (hDeriv : ∀ ζ ∈ Set.uIcc 0 D, ∀ i : Fin N, HasDerivAt (fun y ↦ φ y i) (φ' ζ i) ζ)
    (ud : ℝ → Fin N → ℝ) (ud' : Fin N → ℝ) (U : ℝ → ℝ) (t : ℝ)
    (hUd : ∀ i : Fin N, HasDerivAt (fun s ↦ ud s i) (ud' i) t)
    (hODE : galerkinEd D φ *ᵥ ud' =
      galerkinAd D φ φ' *ᵥ ud t + fun i ↦ galerkinBd D φ i 0 * U t) :
    HasDerivAt (approxTransportEnergy D φ ud)
      (-(1 / 2 : ℝ) * (approxTransportState φ ud 0 t) ^ 2 -
        (1 / 2 : ℝ) * (approxTransportState φ ud D t - U t) ^ 2 +
        (1 / 2 : ℝ) * (U t) ^ 2) t := by
  let E := galerkinEd D φ
  have hESymm : E.IsSymm := galerkinEd_isSymm D φ
  have hQuadDeriv : HasDerivAt (fun s ↦ dotProduct (ud s) (E *ᵥ ud s))
      (2 * dotProduct (ud t) (E *ᵥ ud')) t := by
    have hFn : (fun s ↦ dotProduct (ud s) (E *ᵥ ud s)) =
        fun s ↦ ∑ i : Fin N, ∑ j : Fin N, ud s i * (E i j * ud s j) := by
      ext s
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [hFn]
    have hSumDeriv : HasDerivAt
        (fun s ↦ ∑ i : Fin N, ∑ j : Fin N, ud s i * (E i j * ud s j))
        (∑ i : Fin N, ∑ j : Fin N,
          (ud' i * (E i j * ud t j) + ud t i * (E i j * ud' j))) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
      exact (hUd i).mul ((hUd j).const_mul (E i j))
    convert hSumDeriv using 1
    simp only [Finset.sum_add_distrib]
    have hLeft : (∑ x : Fin N, ∑ x_1 : Fin N, ud' x * (E x x_1 * ud t x_1)) =
        dotProduct (ud t) (E *ᵥ ud') := by
      rw [Finset.sum_comm]
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hji : E i j = E j i := by
        simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hESymm j) i
      rw [hji]
      ring
    have hRight : (∑ x : Fin N, ∑ x_1 : Fin N, ud t x * (E x x_1 * ud' x_1)) =
        dotProduct (ud t) (E *ᵥ ud') := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    linarith
  have hHalf := hQuadDeriv.const_mul (1 / 2 : ℝ)
  unfold approxTransportEnergy approxTransportState
  convert hHalf using 1
  rw [hODE, dotProduct_add, dotProduct_galerkinAd_mulVec D φ φ' hCont hCont' hDeriv (ud t)]
  have hBdTerm : dotProduct (ud t) (fun i ↦ galerkinBd D φ i 0 * U t) =
      dotProduct (φ D) (ud t) * U t := by
    simp only [dotProduct, galerkinBd, of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hBdTerm]
  ring

/-! ### Section III.B: Piecewise Linear Basis Functions and Sparse Matrices -/

/-- The spatial mesh step size $h = \frac{D}{N - 1}$ for $N$ equidistant nodes on $[0, D]$. -/
noncomputable def meshStep (D : ℝ) (N : ℕ) : ℝ :=
  D / ((N : ℝ) - 1)

/-- The 0-indexed equidistant piecewise-linear hat basis function $\phi_j(\zeta)$ on $[0, D]$
for $j \in \{0, \dots, N - 1\}$ (corresponding to $1 \le j_{\mathrm{paper}} = j + 1 \le N$). -/
noncomputable def pwLinearBasis (D : ℝ) (N : ℕ) (j : Fin N) (ζ : ℝ) : ℝ :=
  let h := meshStep D N
  if j.val = 0 then
    if ζ ∈ Set.Icc 0 h then -(1 / h) * (ζ - h) else 0
  else if j.val + 1 = N then
    if ζ ∈ Set.Icc (((N : ℝ) - 2) * h) (((N : ℝ) - 1) * h) then
      (1 / h) * (ζ - ((N : ℝ) - 2) * h)
    else 0
  else
    if ζ ∈ Set.Icc (((j.val : ℝ) - 1) * h) ((j.val : ℝ) * h) then
      (1 / h) * (ζ - ((j.val : ℝ) - 1) * h)
    else if ζ ∈ Set.Ioc ((j.val : ℝ) * h) (((j.val : ℝ) + 1) * h) then
      -(1 / h) * (ζ - ((j.val : ℝ) + 1) * h)
    else 0

/-- The closed-form sparse tridiagonal FEM mass matrix
$$E_d = \frac{h}{6}\begin{bmatrix}
  2 & 1 & 0 & \cdots & 0 \\
  1 & 4 & 1 & \cdots & 0 \\
  0 & 1 & 4 & \ddots & 0 \\
  \vdots & \vdots & \ddots & \ddots & \ddots \\
  0 & 0 & 0 & \ddots & 2
\end{bmatrix} \in \mathbb{R}^{N \times N}.$$ -/
noncomputable def matrixEd (D : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (meshStep D N / 6) *
      if i.val = j.val then
        if i.val = 0 ∨ i.val + 1 = N then 2 else 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0

/-- The closed-form sparse FEM drift matrix
$$A_d = \frac{1}{2}\begin{bmatrix}
  -1 & 1 & 0 & \cdots & 0 \\
  -1 & 0 & 1 & \cdots & 0 \\
  0 & -1 & 0 & \ddots & 0 \\
  \vdots & \vdots & \ddots & \ddots & \ddots \\
  0 & 0 & 0 & \ddots & -1
\end{bmatrix} \in \mathbb{R}^{N \times N}.$$ -/
noncomputable def matrixAd (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val + 1 = N ∧ j.val + 1 = N) ∨ i.val = j.val + 1 then -1
      else if j.val = i.val + 1 then 1
      else 0

/-- The closed-form FEM boundary input matrix
$$B_d = \begin{bmatrix} 0 & 0 & \cdots & 0 & 1 \end{bmatrix}^\top \in \mathbb{R}^{N \times 1}.$$ -/
def matrixBd (N : ℕ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val + 1 = N then 1 else 0

/-- For $D > 0$ and $N \ge 2$, the mesh step size $h = D / (N - 1)$ is strictly positive. -/
theorem meshStep_pos {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    0 < meshStep D N := by
  unfold meshStep
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  exact div_pos hD (by linarith)

/-- Evaluation of the piecewise-linear hat basis at the outlet boundary $\zeta = 0$. -/
theorem pwLinearBasis_zero {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) (j : Fin N) :
    pwLinearBasis D N j 0 = if j.val = 0 then 1 else 0 := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hh_ne : meshStep D N ≠ 0 := ne_of_gt hh
  unfold pwLinearBasis
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6
  · field_simp
    ring
  · exfalso
    exact h2 ⟨le_rfl, le_of_lt hh⟩
  · have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
      linarith
    have hLe : ((N : ℝ) - 2) * meshStep D N ≤ 0 := h4.1
    have hGe : 0 ≤ ((N : ℝ) - 2) * meshStep D N := mul_nonneg hN2 (le_of_lt hh)
    have hEq : ((N : ℝ) - 2) * meshStep D N = 0 := le_antisymm hLe hGe
    rw [hEq]
    ring
  · rfl
  · have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr h1
    have hjR : (0 : ℝ) ≤ (j.val : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (j.val : ℝ) := Nat.one_le_cast.mpr hj1
      linarith
    have hLe : ((j.val : ℝ) - 1) * meshStep D N ≤ 0 := h5.1
    have hGe : 0 ≤ ((j.val : ℝ) - 1) * meshStep D N := mul_nonneg hjR (le_of_lt hh)
    have hEq : ((j.val : ℝ) - 1) * meshStep D N = 0 := le_antisymm hLe hGe
    rw [hEq]
    ring
  · exfalso
    have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr h1
    have hjR : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr hj1
    have hPos : 0 < (j.val : ℝ) * meshStep D N := mul_pos hjR hh
    linarith [h6.1]
  · rfl

/-- Evaluation of the piecewise-linear hat basis at the inlet boundary $\zeta = D$. -/
theorem pwLinearBasis_self {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) (j : Fin N) :
    pwLinearBasis D N j D = if j.val + 1 = N then 1 else 0 := by
  have hh0 : 0 < meshStep D N := meshStep_pos hD hN
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hDh0 : ((N : ℝ) - 1) * meshStep D N = D := by
    unfold meshStep
    exact mul_div_cancel₀ D hN1_ne
  unfold pwLinearBasis
  generalize h_eq : meshStep D N = h
  rw [h_eq] at hh0 hDh0
  have hh_ne : h ≠ 0 := ne_of_gt hh0
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  dsimp only
  by_cases hj0 : j.val = 0
  · have h0N : 0 + 1 ≠ N := by omega
    simp only [hj0, h0N, ite_true, ite_false]
    split_ifs with hIn
    · have hDle : D ≤ h := hIn.2
      have hDge : h ≤ D := by nlinarith
      have hEq : D = h := le_antisymm hDle hDge
      rw [hEq]
      ring
    · rfl
  · by_cases hjN : j.val + 1 = N
    · simp only [hj0, hjN, ite_true, ite_false]
      split_ifs with hIn
      · rw [← hDh0]
        field_simp
        ring
      · exfalso
        refine hIn ⟨?_, ?_⟩
        · nlinarith
        · linarith
    · simp only [hj0, hjN, ite_false]
      have hjLt : j.val + 1 < N := by omega
      have hjLe : (j.val : ℝ) + 1 ≤ (N : ℝ) - 1 := by
        have : (j.val : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hjLt
        linarith
      split_ifs with hIn1 hIn2
      · exfalso
        have hLe : D ≤ (j.val : ℝ) * h := hIn1.2
        nlinarith
      · have hDle : D ≤ ((j.val : ℝ) + 1) * h := hIn2.2
        have hDge : ((j.val : ℝ) + 1) * h ≤ D := by nlinarith
        have hEq : D = ((j.val : ℝ) + 1) * h := le_antisymm hDle hDge
        rw [hEq]
        ring
      · rfl

/-- For the piecewise-linear hat basis on $[0, D]$ ($D > 0$, $N \ge 2$), the general Galerkin
boundary vector `galerkinBd` coincides with the closed-form unit vector `matrixBd N`. -/
theorem galerkinBd_pwLinearBasis {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    galerkinBd D (fun ζ i ↦ pwLinearBasis D N i ζ) = matrixBd N := by
  ext i k
  simp [galerkinBd, matrixBd, pwLinearBasis_self hD hN]

/-- The closed-form FEM mass matrix $E_d$ is symmetric. -/
theorem matrixEd_isSymm (D : ℝ) (N : ℕ) : (matrixEd D N).IsSymm := by
  ext i j
  unfold matrixEd
  simp only [transpose_apply, of_apply]
  by_cases hij : i.val = j.val
  · simp [hij]
  · have hji : j.val ≠ i.val := Ne.symm hij
    simp [hij, hji, or_comm]

/-- A symmetric real matrix with strictly diagonally dominant rows is positive definite. -/
private theorem posDef_of_isSymm_strictDiagDom {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hSymm : M.IsSymm)
    (hDom : ∀ i : Fin N,
      (∑ j : Fin N, if i = j then (0 : ℝ) else |M i j|) < M i i) :
    M.PosDef := by
  let off : Fin N → Fin N → ℝ := fun i j ↦ if i = j then 0 else M i j
  have hOffAbs : ∀ i j : Fin N, |off i j| = if i = j then 0 else |M i j| := by
    intro i j
    dsimp [off]
    split_ifs <;> simp
  have hOffSymm : ∀ i j : Fin N, |off i j| = |off j i| := by
    intro i j
    rw [hOffAbs, hOffAbs]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      have hM : M i j = M j i := by
        simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hSymm j) i
      simp [hij, hji, hM]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : M.IsHermitian := by
    ext i j
    simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hSymm i) j
  refine ⟨hHerm, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hDecomp : dotProduct x (M *ᵥ x) =
      (∑ i : Fin N, M i i * x i ^ 2) +
        ∑ i : Fin N, ∑ j : Fin N, off i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hDiag : x i * (M i i * x i) = M i i * x i ^ 2 := by ring
    have hOffDiag : (∑ j ∈ Finset.univ.erase i, x i * (M i j * x j)) =
        ∑ j : Fin N, off i j * (x i * x j) := by
      rw [← Finset.sum_erase_add Finset.univ (fun j ↦ off i j * (x i * x j)) (Finset.mem_univ i)]
      have hZero : off i i * (x i * x i) = 0 := by simp [off]
      rw [hZero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      dsimp [off]
      split_ifs
      · contradiction
      · ring
    linarith
  have hBoundTerm : ∀ i j : Fin N,
      -|off i j| * (x i ^ 2 + x j ^ 2) ≤ 2 * (off i j * (x i * x j)) := by
    intro i j
    have hSq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
    have h2 : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
      have hxi : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
      have hxj : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
      linarith
    have h3 : |off i j| * (2 * (|x i| * |x j|)) ≤ |off i j| * (x i ^ 2 + x j ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have h4 : -(|off i j| * (x i ^ 2 + x j ^ 2)) ≤ -(|off i j| * (2 * (|x i| * |x j|))) :=
      neg_le_neg h3
    have h5 : -(|off i j| * (2 * (|x i| * |x j|))) = -2 * |off i j * (x i * x j)| := by
      rw [abs_mul, abs_mul]
      ring
    have h6 : -|off i j * (x i * x j)| ≤ off i j * (x i * x j) := neg_abs_le _
    linarith
  have hSumBound :
      -(2 * ∑ i : Fin N, (∑ j : Fin N, |off i j|) * x i ^ 2) ≤
        2 * ∑ i : Fin N, ∑ j : Fin N, off i j * (x i * x j) := by
    have h1 : (∑ i : Fin N, ∑ j : Fin N, -|off i j| * (x i ^ 2 + x j ^ 2)) ≤
        ∑ i : Fin N, ∑ j : Fin N, 2 * (off i j * (x i * x j)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hBoundTerm i j
    have hLHS : (∑ i : Fin N, ∑ j : Fin N, -|off i j| * (x i ^ 2 + x j ^ 2)) =
        -(2 * ∑ i : Fin N, (∑ j : Fin N, |off i j|) * x i ^ 2) := by
      have hSplit : (∑ i : Fin N, ∑ j : Fin N, -|off i j| * (x i ^ 2 + x j ^ 2)) =
          -(∑ i : Fin N, ∑ j : Fin N, |off i j| * x i ^ 2) -
            (∑ i : Fin N, ∑ j : Fin N, |off i j| * x j ^ 2) := by
        have hTerm : (∑ i : Fin N, ∑ j : Fin N, -|off i j| * (x i ^ 2 + x j ^ 2)) =
            ∑ i : Fin N, ∑ j : Fin N,
              (-(|off i j| * x i ^ 2) + -(|off i j| * x j ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hTerm]
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
      have hA : (∑ i : Fin N, ∑ j : Fin N, |off i j| * x i ^ 2) =
          ∑ i : Fin N, (∑ j : Fin N, |off i j|) * x i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
      have hB : (∑ i : Fin N, ∑ j : Fin N, |off i j| * x j ^ 2) =
          ∑ i : Fin N, (∑ j : Fin N, |off i j|) * x i ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul]
        refine congr_arg (· * x j ^ 2) (Finset.sum_congr rfl fun i _ ↦ hOffSymm i j)
      linarith
    have hRHS : (∑ i : Fin N, ∑ j : Fin N, 2 * (off i j * (x i * x j))) =
        2 * ∑ i : Fin N, ∑ j : Fin N, off i j * (x i * x j) := by
      simp only [Finset.mul_sum]
    linarith
  have hMainBound :
      (∑ i : Fin N, (M i i - ∑ j : Fin N, |off i j|) * x i ^ 2) ≤
        dotProduct x (M *ᵥ x) := by
    have hExpand : (∑ i : Fin N, (M i i - ∑ j : Fin N, |off i j|) * x i ^ 2) =
        (∑ i : Fin N, M i i * x i ^ 2) -
          ∑ i : Fin N, (∑ j : Fin N, |off i j|) * x i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin N, x i0 ≠ 0 := Function.ne_iff.mp hx
  have hPosSum : 0 < ∑ i : Fin N, (M i i - ∑ j : Fin N, |off i j|) * x i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
    · have hDi := hDom i
      have hEq : (∑ j : Fin N, |off i j|) = ∑ j : Fin N, if i = j then 0 else |M i j| :=
        Finset.sum_congr rfl fun j _ ↦ hOffAbs i j
      rw [hEq]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · have hDi := hDom i0
      have hEq : (∑ j : Fin N, |off i0 j|) = ∑ j : Fin N, if i0 = j then 0 else |M i0 j| :=
        Finset.sum_congr rfl fun j _ ↦ hOffAbs i0 j
      rw [hEq]
      exact mul_pos (by linarith) (sq_pos_of_ne_zero hi0)
  linarith

/-- For $D > 0$ and $N \ge 2$, the FEM mass matrix $E_d$ is strictly positive definite. -/
theorem matrixEd_posDef {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    (matrixEd D N).PosDef := by
  have hh : 0 < meshStep D N := meshStep_pos hD hN
  have hh6 : 0 < meshStep D N / 6 := div_pos hh (by norm_num)
  refine posDef_of_isSymm_strictDiagDom (matrixEd D N) (matrixEd_isSymm D N) fun i ↦ ?_
  have hRowSum :
      (∑ j : Fin N, if i = j then (0 : ℝ) else |matrixEd D N i j|) =
        (meshStep D N / 6) *
          ∑ j : Fin N,
            if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hVal : i.val ≠ j.val := Fin.val_ne_of_ne hij
      unfold matrixEd
      simp only [of_apply, hij, hVal, ite_false]
      split_ifs
      · simp [abs_of_pos hh6]
      · simp
  rw [hRowSum]
  have hSplit :
      (∑ j : Fin N, if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) ≤
        (∑ j : Fin N, if i.val + 1 = j.val then (1 : ℝ) else 0) +
          (∑ j : Fin N, if j.val + 1 = i.val then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val <;>
      simp [h1, h2]
  have hSumRight :
      (∑ j : Fin N, if i.val + 1 = j.val then (1 : ℝ) else 0) ≤
        if i.val + 1 = N then 0 else 1 := by
    split_ifs with hiN
    · refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      have : i.val + 1 ≠ j.val := by omega
      simp [this]
    · have hiLt : i.val + 1 < N := by omega
      let j1 : Fin N := ⟨i.val + 1, hiLt⟩
      have hEq : (∑ j : Fin N, if i.val + 1 = j.val then (1 : ℝ) else 0) =
          ∑ j : Fin N, if j = j1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have : (i.val + 1 = j.val) ↔ (j = j1) := by
          constructor
          · intro h; ext; exact h.symm
          · intro h; subst h; rfl
        simp [this]
      rw [hEq]
      simp
  have hSumLeft :
      (∑ j : Fin N, if j.val + 1 = i.val then (1 : ℝ) else 0) ≤
        if i.val = 0 then 0 else 1 := by
    split_ifs with hi0
    · refine le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      have : j.val + 1 ≠ i.val := by omega
      simp [this]
    · have hiLt : i.val - 1 < N := by omega
      let j0 : Fin N := ⟨i.val - 1, hiLt⟩
      have hEq : (∑ j : Fin N, if j.val + 1 = i.val then (1 : ℝ) else 0) =
          ∑ j : Fin N, if j = j0 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have : (j.val + 1 = i.val) ↔ (j = j0) := by
          constructor
          · intro h; ext; dsimp [j0]; omega
          · intro h; subst h; dsimp [j0]; omega
        simp [this]
      rw [hEq]
      simp
  unfold matrixEd
  simp only [of_apply, ite_true]
  split_ifs with hEnd
  · have hCount : (if i.val + 1 = N then (0 : ℝ) else 1) +
        (if i.val = 0 then (0 : ℝ) else 1) ≤ 1 := by
      rcases hEnd with hi0 | hiN
      · simp [hi0]
        split_ifs <;> linarith
      · simp [hiN]
        split_ifs <;> linarith
    have hCountTotal :
        (∑ j : Fin N, if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) < 2 := by
      linarith
    exact mul_lt_mul_of_pos_left hCountTotal hh6
  · have hCount : (if i.val + 1 = N then (0 : ℝ) else 1) +
        (if i.val = 0 then (0 : ℝ) else 1) ≤ 2 := by
      split_ifs <;> linarith
    have hCountTotal :
        (∑ j : Fin N, if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) < 4 := by
      linarith
    exact mul_lt_mul_of_pos_left hCountTotal hh6

/-- For $D > 0$ and $N \ge 2$, the FEM mass matrix $E_d$ has strictly positive determinant and is
invertible (`IsUnit`). -/
theorem matrixEd_isUnit {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N) :
    IsUnit (matrixEd D N) :=
  (matrixEd_posDef hD hN).isUnit

/-- Elementary integral of the squared left-falling linear hat segment on $[0, h]$:
$$\int_0^h \left(-\frac{1}{h}(\zeta - h)\right)^2 d\zeta = \frac{2 h}{6}.$$ -/
theorem integral_leftHat_sq {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, (-(1 / h) * (ζ - h)) ^ 2) = (h / 6) * 2 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / (3 * h ^ 2)) * (ζ - h) ^ 3
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h,
      HasDerivAt F ((-(1 / h) * (ζ - h)) ^ 2) ζ := by
    intro ζ _
    have h1 : HasDerivAt (fun y : ℝ ↦ y - h) 1 ζ := (hasDerivAt_id ζ).sub_const h
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - h) ^ 3) (3 * (ζ - h) ^ (3 - 1) * 1) ζ :=
      h1.pow 3
    have h3 := h2.const_mul (1 / (3 * h ^ 2))
    convert h3 using 1
    field_simp
  have hInt : IntervalIntegrable (fun ζ ↦ (-(1 / h) * (ζ - h)) ^ 2) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

/-- Elementary integral of the squared right-rising linear hat segment on $[0, h]$:
$$\int_0^h \left(\frac{1}{h}\zeta\right)^2 d\zeta = \frac{2 h}{6}.$$ -/
theorem integral_rightHat_sq {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, ((1 / h) * ζ) ^ 2) = (h / 6) * 2 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / (3 * h ^ 2)) * ζ ^ 3
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h,
      HasDerivAt F (((1 / h) * ζ) ^ 2) ζ := by
    intro ζ _
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * ζ ^ (3 - 1) * 1) ζ :=
      (hasDerivAt_id ζ).pow 3
    have h3 := h2.const_mul (1 / (3 * h ^ 2))
    convert h3 using 1
    field_simp
  have hInt : IntervalIntegrable (fun ζ ↦ ((1 / h) * ζ) ^ 2) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

/-- Elementary integral of the product of adjacent hat segments on $[0, h]$:
$$\int_0^h \left(-\frac{1}{h}(\zeta - h)\right)\left(\frac{1}{h}\zeta\right) d\zeta
  = \frac{h}{6}.$$ -/
theorem integral_adjacentHat_mul {h : ℝ} (hh : h ≠ 0) :
    (∫ ζ in (0 : ℝ)..h, (-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) = (h / 6) * 1 := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / h ^ 2) * (h * (ζ ^ 2 / 2) - ζ ^ 3 / 3)
  have hDeriv : ∀ ζ ∈ Set.uIcc 0 h,
      HasDerivAt F ((-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) ζ := by
    intro ζ _
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * ζ ^ (2 - 1) * 1) ζ :=
      (hasDerivAt_id ζ).pow 2
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * ζ ^ (3 - 1) * 1) ζ :=
      (hasDerivAt_id ζ).pow 3
    have h4 := (((h2.div_const 2).const_mul h).sub (h3.div_const 3)).const_mul (1 / h ^ 2)
    convert h4 using 1
    field_simp
    ring
  have hInt : IntervalIntegrable
      (fun ζ ↦ (-(1 / h) * (ζ - h)) * ((1 / h) * ζ)) MeasureTheory.volume 0 h :=
    Continuous.intervalIntegrable (by continuity) 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  dsimp [F]
  field_simp
  ring

/-- For $N = 2$ and $D > 0$, the general Galerkin mass matrix `galerkinEd` of the piecewise-linear
basis `pwLinearBasis D 2` is identical to `matrixEd D 2`. -/
theorem galerkinEd_pwLinearBasis_two {D : ℝ} (hD : 0 < D) :
    galerkinEd D (fun ζ i ↦ pwLinearBasis D 2 i ζ) = matrixEd D 2 := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hStep : meshStep D 2 = D := by
    unfold meshStep
    norm_num
  have hBasis0 : ∀ ζ ∈ Set.uIcc 0 D,
      pwLinearBasis D 2 0 ζ = -(1 / D) * (ζ - D) := by
    intro ζ hζ
    rw [Set.uIcc_of_le (le_of_lt hD)] at hζ
    unfold pwLinearBasis
    dsimp
    rw [hStep]
    split_ifs
    · rfl
    · contradiction
  have hBasis1 : ∀ ζ ∈ Set.uIcc 0 D,
      pwLinearBasis D 2 1 ζ = (1 / D) * ζ := by
    intro ζ hζ
    rw [Set.uIcc_of_le (le_of_lt hD)] at hζ
    unfold pwLinearBasis
    dsimp
    rw [hStep]
    have hIn : ζ ∈ Set.Icc (((2 : ℝ) - 2) * D) (((2 : ℝ) - 1) * D) := by
      refine ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    split_ifs
    · ring
    · contradiction
  ext i j
  fin_cases i <;> fin_cases j
  · unfold galerkinEd matrixEd
    simp only [of_apply, Fin.zero_eta, Fin.val_zero, hStep]
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 0 ζ * pwLinearBasis D 2 0 ζ) =
        ∫ ζ in (0 : ℝ)..D, (-(1 / D) * (ζ - D)) ^ 2 := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [hBasis0 ζ hζ, sq]
    rw [hCongr, integral_leftHat_sq hD_ne]
    norm_num
  · unfold galerkinEd matrixEd
    simp only [of_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, hStep]
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 0 ζ * pwLinearBasis D 2 1 ζ) =
        ∫ ζ in (0 : ℝ)..D, (-(1 / D) * (ζ - D)) * ((1 / D) * ζ) := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [hBasis0 ζ hζ, hBasis1 ζ hζ]
    rw [hCongr, integral_adjacentHat_mul hD_ne]
    norm_num
  · unfold galerkinEd matrixEd
    simp only [of_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, hStep]
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 1 ζ * pwLinearBasis D 2 0 ζ) =
        ∫ ζ in (0 : ℝ)..D, (-(1 / D) * (ζ - D)) * ((1 / D) * ζ) := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [hBasis0 ζ hζ, hBasis1 ζ hζ, mul_comm]
    rw [hCongr, integral_adjacentHat_mul hD_ne]
    norm_num
  · unfold galerkinEd matrixEd
    simp only [of_apply, Fin.mk_one, Fin.val_one, hStep]
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 1 ζ * pwLinearBasis D 2 1 ζ) =
        ∫ ζ in (0 : ℝ)..D, ((1 / D) * ζ) ^ 2 := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [hBasis1 ζ hζ, sq]
    rw [hCongr, integral_rightHat_sq hD_ne]
    norm_num

/-- For $N = 2$ and $D > 0$, the general Galerkin drift matrix `galerkinAd` of the piecewise-linear
basis `pwLinearBasis D 2` with spatial derivatives $\phi'_0(\zeta) = -1/D$ and
$\phi'_1(\zeta) = 1/D$ is identical to `matrixAd 2`. -/
theorem galerkinAd_pwLinearBasis_two {D : ℝ} (hD : 0 < D) :
    galerkinAd D (fun ζ i ↦ pwLinearBasis D 2 i ζ)
      (fun _ i ↦ if i.val = 0 then -1 / D else 1 / D) = matrixAd 2 := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hStep : meshStep D 2 = D := by
    unfold meshStep
    norm_num
  have hInt0 : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 0 ζ) = D / 2 := by
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 0 ζ) =
        ∫ ζ in (0 : ℝ)..D, -(1 / D) * (ζ - D) := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hD)] at hζ
      unfold pwLinearBasis
      dsimp
      rw [hStep]
      split_ifs
      · rfl
      · contradiction
    rw [hCongr]
    let F : ℝ → ℝ := fun ζ ↦ -(1 / (2 * D)) * (ζ - D) ^ 2
    have hDeriv : ∀ ζ ∈ Set.uIcc 0 D, HasDerivAt F (-(1 / D) * (ζ - D)) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - D) ^ 2) (2 * (ζ - D) ^ (2 - 1) * 1) ζ :=
        ((hasDerivAt_id ζ).sub_const D).pow 2
      convert h1.const_mul (-(1 / (2 * D))) using 1
      field_simp
      ring
    have hInt : IntervalIntegrable (fun ζ ↦ -(1 / D) * (ζ - D)) MeasureTheory.volume 0 D :=
      Continuous.intervalIntegrable (by continuity) 0 D
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
    dsimp [F]
    field_simp
    ring
  have hInt1 : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 1 ζ) = D / 2 := by
    have hCongr : (∫ ζ in (0 : ℝ)..D, pwLinearBasis D 2 1 ζ) =
        ∫ ζ in (0 : ℝ)..D, (1 / D) * ζ := by
      refine intervalIntegral.integral_congr fun ζ hζ ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt hD)] at hζ
      unfold pwLinearBasis
      dsimp
      rw [hStep]
      have hIn : ζ ∈ Set.Icc (((2 : ℝ) - 2) * D) (((2 : ℝ) - 1) * D) := by
        refine ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
      split_ifs
      · ring
      · contradiction
    rw [hCongr]
    let F : ℝ → ℝ := fun ζ ↦ (1 / (2 * D)) * ζ ^ 2
    have hDeriv : ∀ ζ ∈ Set.uIcc 0 D, HasDerivAt F ((1 / D) * ζ) ζ := by
      intro ζ _
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * ζ ^ (2 - 1) * 1) ζ :=
        (hasDerivAt_id ζ).pow 2
      convert h1.const_mul (1 / (2 * D)) using 1
      field_simp
      ring
    have hInt : IntervalIntegrable (fun ζ ↦ (1 / D) * ζ) MeasureTheory.volume 0 D :=
      Continuous.intervalIntegrable (by continuity) 0 D
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
    dsimp [F]
    field_simp
    ring
  have hN2 : (2 : ℕ) ≤ 2 := le_rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    · unfold galerkinAd matrixAd
      simp only [of_apply, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        pwLinearBasis_zero hD hN2, intervalIntegral.integral_const_mul, hInt0, hInt1]
      field_simp
      norm_num [mul_inv_cancel₀ hD_ne]

/-! ### Section III.C: Finite-Dimensional Dynamic Control Law -/

/-- Dynamic feedback gain matrix
$$K_1 = \int_0^D K e^{A(D - \zeta)} B \phi^\top(\zeta)\,d\zeta \in \mathbb{R}^{1 \times N}.$$ -/
noncomputable def gainK1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) : Matrix (Fin 1) (Fin N) ℝ :=
  Matrix.of fun _ j ↦
    ∫ ζ in (0 : ℝ)..D,
      (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 * pwLinearBasis D N j ζ

/-- Plant state-feedback gain matrix
$$K_2 = K e^{A D} \in \mathbb{R}^{1 \times n}.$$ -/
noncomputable def gainK2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  K * NormedSpace.exp (D • A)

/-- Closed-loop controller internal state matrix
$$\tilde{A}_d = E_d^{-1}(A_d + B_d K_1) \in \mathbb{R}^{N \times N}.$$ -/
noncomputable def tildeAd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (matrixEd D N)⁻¹ * (matrixAd N + matrixBd N * gainK1 A B K D N)

/-- Closed-loop controller plant-coupling matrix
$$\tilde{B}_d = E_d^{-1} B_d K_2 \in \mathbb{R}^{N \times n}.$$ -/
noncomputable def tildeBd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (_B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) : Matrix (Fin N) (Fin n) ℝ :=
  (matrixEd D N)⁻¹ * (matrixBd N * gainK2 A K D)

/-- The finite-dimensional dynamic control law output
$$U(t) = K_1 \hat{u}_d(t) + K_2 X(t).$$ -/
noncomputable def dynamicControlLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (ud : ℝ → Fin N → ℝ) (X : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ((gainK1 A B K D N) *ᵥ ud t) 0 + ((gainK2 A K D) *ᵥ X t) 0

/-- Solution predicate for the finite-dimensional dynamic state-feedback controller $\Sigma_c$:
$$\dot{\hat{u}}_d(t) = \tilde{A}_d \hat{u}_d(t) + \tilde{B}_d X(t), \quad
  U(t) = K_1 \hat{u}_d(t) + K_2 X(t).$$ -/
def IsDynamicControllerSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (U : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun s ↦ ud s i)
      ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i) t) ∧
  (∀ t ≥ 0, U t = dynamicControlLaw A B K D N ud X t)

theorem isDynamicControllerSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (U : ℝ → ℝ) :
    IsDynamicControllerSol A B K D N X ud U =
      ((∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ ud s i)
          ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i) t) ∧
      (∀ t ≥ 0, U t = dynamicControlLaw A B K D N ud X t)) :=
  rfl

@[simp, grind =]
theorem isDynamicControllerSol_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (D : ℝ) (N : ℕ) (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (U : ℝ → ℝ) :
    IsDynamicControllerSol A B K D N X ud U ↔
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ ud s i)
          ((tildeAd A B K D N *ᵥ ud t) i + (tildeBd A B K D N *ᵥ X t) i) t) ∧
      (∀ t ≥ 0, U t = dynamicControlLaw A B K D N ud X t) :=
  Iff.rfl

/-- Substituting the FEM spatial approximation $\hat{u}(\zeta, t) = \phi(\zeta)^\top \hat{u}_d(t)$
with $\phi_j = \text{pwLinearBasis } D\ N\ j$ into the infinite-dimensional backstepping control
law `idealBacksteppingControl` produces the finite-dimensional control law `dynamicControlLaw`. -/
theorem idealBacksteppingControl_approx_eq_dynamicControlLaw {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (D : ℝ) (N : ℕ)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (t : ℝ)
    (hInt : ∀ j : Fin N,
      IntervalIntegrable
        (fun ζ ↦ backsteppingKernel A B K (D - ζ) * pwLinearBasis D N j ζ)
        MeasureTheory.volume 0 D) :
    idealBacksteppingControl A B K D X
        (approxTransportState (fun ζ j ↦ pwLinearBasis D N j ζ) ud) t =
      dynamicControlLaw A B K D N ud X t := by
  unfold idealBacksteppingControl dynamicControlLaw approxTransportState
    gainK1 gainK2 backsteppingStateRow backsteppingKernel
  congr 1
  simp only [mulVec, dotProduct, of_apply]
  have h1 :
      (∫ ζ in (0 : ℝ)..D,
        (K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 *
          ∑ j : Fin N, pwLinearBasis D N j ζ * ud t j) =
        ∫ ζ in (0 : ℝ)..D,
          ∑ j : Fin N,
            ((K * NormedSpace.exp ((D - ζ) • A) * B) 0 0 * pwLinearBasis D N j ζ) * ud t j := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_mul_const]
  · intro j _
    exact (hInt j).mul_const (ud t j)

/-- For $D > 0$ and $N \ge 2$, the discretized transport ODE
$E_d \dot{\hat{u}}_d(t) = A_d \hat{u}_d(t) + B_d U(t)$ under $U(t) = K_1 \hat{u}_d(t) + K_2 X(t)$
is algebraically equivalent to the explicit dynamic controller state equation
$\dot{\hat{u}}_d(t) = \tilde{A}_d \hat{u}_d(t) + \tilde{B}_d X(t)$. -/
theorem dynamicController_ode_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) {D : ℝ} {N : ℕ} (hD : 0 < D) (hN : 2 ≤ N)
    (X : ℝ → Fin n → ℝ) (ud : ℝ → Fin N → ℝ) (ud' : Fin N → ℝ) (t : ℝ) :
    (matrixEd D N *ᵥ ud' =
      matrixAd N *ᵥ ud t +
        fun i ↦ matrixBd N i 0 * dynamicControlLaw A B K D N ud X t) ↔
      ud' = tildeAd A B K D N *ᵥ ud t + tildeBd A B K D N *ᵥ X t := by
  have hUnit : IsUnit (matrixEd D N) := matrixEd_isUnit hD hN
  have hDet : IsUnit (matrixEd D N).det :=
    (Matrix.isUnit_iff_isUnit_det (matrixEd D N)).mp hUnit
  have hRHS :
      (matrixAd N *ᵥ ud t +
        fun i ↦ matrixBd N i 0 * dynamicControlLaw A B K D N ud X t) =
      (matrixAd N + matrixBd N * gainK1 A B K D N) *ᵥ ud t +
        (matrixBd N * gainK2 A K D) *ᵥ X t := by
    ext i
    simp only [dynamicControlLaw, add_mulVec, ← mulVec_mulVec, Pi.add_apply]
    simp only [mulVec, dotProduct, Fin.sum_univ_one]
    ring
  rw [hRHS]
  constructor
  · intro hEq
    have hMul := congr_arg ((matrixEd D N)⁻¹ *ᵥ ·) hEq
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul (matrixEd D N) hDet, one_mulVec,
      mulVec_add, mulVec_mulVec, mulVec_mulVec] at hMul
    exact hMul
  · intro hEq
    rw [hEq, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    unfold tildeAd tildeBd
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hDet,
      Matrix.mul_nonsing_inv_cancel_left _ _ hDet]

end Papers.arxiv_2512_02579
