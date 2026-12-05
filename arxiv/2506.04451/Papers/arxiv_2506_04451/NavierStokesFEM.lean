module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santolo Leveque, Yunhui He, Maxim
   Olshanskii, "An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with
   Runge--Kutta in Time", arXiv:2506.04451, https://arxiv.org/abs/2506.04451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Runge--Kutta Finite Element Discretization of the Incompressible Navier--Stokes Equations

Formalization under standard Lean axioms of Section 3 of *An Augmented Lagrangian
Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time* (`arXiv:2506.04451v1`) by
Santolo Leveque, Yunhui He, and Maxim Olshanskii.

## Main declarations

* Continuous PDE, DAE & stages: `partialCoord`, `HasScalarPartialsAt`, `HasVecPartialsAt`,
  `HasSecondScalarPartialsAt`, `HasSecondVecPartialsAt`, `HasTimeDerivAt`, `gradD`, `divD`,
  `laplacianScalarD`, `laplacianVecD`, `convectiveD`, `timeDerivVecD`, `SolvesNavierStokesPDE`,
  `nsMomentumOp`, `nsConstraintOp`, `solvesNavierStokesPDE_iff_dae`, `stageAuxStateU`,
  `stageAuxStateP`, `IsContinuousNSStage`.
* Weak variational forms: `nsViscousForm`, `nsDivForm`, `convectiveFormNS`,
  `convectiveForm_eq_convectiveFormNS_add`, `rkStageAux`, `IsWeakRKNSStage`.
* Galerkin matrices & Newton linearization: `velMassMatrix`, `pressMassMatrix`,
  `velStiffnessMatrix`, `negDivMatrix`, `convectionMatrix`, `convectionSecondMatrix`,
  `linearizedVelOpMatrix`, `hasDerivAt_convectiveFormNS_diag`,
  `linearizedConvective_basis_eq_mulVec`.
* Discrete RK systems & saddle-point matrix: `IsMatrixRKStep`, `IsDiscreteNSStage`,
  `isWeakRKNSStage_iff_isDiscreteNSStage`, `IsLinearizedNSStage`, `newtonLinearizedRhsU`,
  `paperLinearizedRhsU`, `linearizedRhsP`, `isDiscreteNSStage_iff_isLinearizedNSStage_self`,
  `nsStageBlockPhi`, `nsPsiOne`, `nsPsiTwo`, `nsStageSaddleMatrix`,
  `nsStageSaddleMatrix_mulVec_iff_isLinearizedNSStage`.
* Consistent initial PPE: `IsConsistentNSInitialCondition`,
  `existsUnique_weakInitialPressurePPE`.

## Source correspondence (`AL_for_Navier-Stokes_with_RK_in_time.tex`)

* Section 3: `\label{Navier_Stokes_equation}` (`SolvesNavierStokesPDE`);
  `\label{Navier_Stokes_equation_2}` (`nsMomentumOp`, `nsConstraintOp`,
  `solvesNavierStokesPDE_iff_dae`); `\label{RK_NS_non_linear_system}` (`IsContinuousNSStage`);
  `\label{RK_NS_weak_form}` (`nsViscousForm`, `nsDivForm`, `convectiveFormNS`, `IsWeakRKNSStage`);
  `\label{RK_discretization_for_vp_Navier_Stokes_equations}` (`IsMatrixRKStep`);
  `\label{RK_stages_Navier_Stokes_equations}` (`IsDiscreteNSStage`,
  `isWeakRKNSStage_iff_isDiscreteNSStage`); `\label{discretized_RK_stages_Navier_Stokes_equations}`
  (`IsLinearizedNSStage`, `newtonLinearizedRhsU`, `paperLinearizedRhsU`, `linearizedRhsP`,
  `isDiscreteNSStage_iff_isLinearizedNSStage_self`); `\label{RK_NS_linear_system}`
  (`nsStageBlockPhi`, `nsPsiOne`, `nsPsiTwo`, `nsStageSaddleMatrix`,
  `nsStageSaddleMatrix_mulVec_iff_isLinearizedNSStage`); consistent PPE (lines 278--288:
  `IsConsistentNSInitialCondition`, `existsUnique_weakInitialPressurePPE`).

## Formalization Notes

* Section 3 (`arXiv:2506.04451v1`, lines 228--233) defines the linearized stage RHS as
  $\hat{\mathbf{f}}_{i,n} := \mathbf{f}_{i,n} - L_u(\mathbf{w}^{u,(k)}_{i,n}) \mathbf{u}_n -
  B^\top \mathbf{p}_n$ with $L_u(\mathbf{w}) = \nu K_u + N_u(\mathbf{w}) + H_u(\mathbf{w})$.
  Since $H_u(\mathbf{w})\mathbf{w} = N_u(\mathbf{w})\mathbf{w}$, a Newton fixed point matching the
  discrete nonlinear stage system requires $+ N_u(\mathbf{w}^{u,(k)}_{i,n})\mathbf{w}^{u,(k)}_{i,n}$
  (`newtonLinearizedRhsU`, proved equivalent in `isDiscreteNSStage_iff_isLinearizedNSStage_self`);
  without it (`paperLinearizedRhsU`), convection is doubled (see the counterexample witness
  `exists_paperLinearizedRhsU_ne_discreteFixedPoint` in `NavierStokesBenchmarks.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2506_04451

open FiniteElement
open MeasureTheory
open scoped Kronecker Matrix RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Continuous Navier--Stokes PDE, Index-2 DAE, and RK Stage System -/

section ContinuousPDE
variable {d : ℕ}
/-- Spatial partial derivative `∂_i φ(x)` along the `i`-th Euclidean coordinate direction. -/
noncomputable def partialCoord (φ : Euc[d] → ℝ) (i : Fin d) (x : Euc[d]) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0
theorem partialCoord_def (φ : Euc[d] → ℝ) (i : Fin d) (x : Euc[d]) :
    partialCoord φ i x = deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := rfl
@[simp] theorem partialCoord_const (c : ℝ) (i : Fin d) (x : Euc[d]) :
    partialCoord (fun _ ↦ c) i x = 0 := by simp [partialCoord]
/-- Regularity guard: every coordinate slice of `φ : Euc[d] → ℝ` is differentiable at `x`. -/
def HasScalarPartialsAt (φ : Euc[d] → ℝ) (x : Euc[d]) : Prop :=
  ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0
@[simp, grind =] theorem hasScalarPartialsAt_iff (φ : Euc[d] → ℝ) (x : Euc[d]) :
    HasScalarPartialsAt φ x ↔
      ∀ i : Fin d, DifferentiableAt ℝ
        (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := Iff.rfl
/-- Regularity guard: every component of `u : Euc[d] → Euc[d]` has coordinate partials at `x`. -/
def HasVecPartialsAt (u : Euc[d] → Euc[d]) (x : Euc[d]) : Prop :=
  ∀ c : Fin d, HasScalarPartialsAt (fun y ↦ (u y).ofLp c) x
@[simp, grind =] theorem hasVecPartialsAt_iff (u : Euc[d] → Euc[d]) (x : Euc[d]) :
    HasVecPartialsAt u x ↔ ∀ c : Fin d, HasScalarPartialsAt (fun y ↦ (u y).ofLp c) x := Iff.rfl
/-- Second-order coordinate regularity guard for scalar fields: `φ` and `partialCoord φ i`
have coordinate partials along direction `i` at `x`. -/
def HasSecondScalarPartialsAt (φ : Euc[d] → ℝ) (x : Euc[d]) : Prop :=
  HasScalarPartialsAt φ x ∧ ∀ i : Fin d,
    DifferentiableAt ℝ
      (fun s : ℝ ↦ partialCoord φ i (x + s • EuclideanSpace.single i (1 : ℝ))) 0
@[simp, grind =] theorem hasSecondScalarPartialsAt_iff (φ : Euc[d] → ℝ) (x : Euc[d]) :
    HasSecondScalarPartialsAt φ x ↔ HasScalarPartialsAt φ x ∧ ∀ i : Fin d,
      DifferentiableAt ℝ
        (fun s : ℝ ↦ partialCoord φ i (x + s • EuclideanSpace.single i (1 : ℝ))) 0 := Iff.rfl
/-- Second-order coordinate regularity guard for vector fields `u : Euc[d] → Euc[d]`. -/
def HasSecondVecPartialsAt (u : Euc[d] → Euc[d]) (x : Euc[d]) : Prop :=
  ∀ c : Fin d, HasSecondScalarPartialsAt (fun y ↦ (u y).ofLp c) x
@[simp, grind =] theorem hasSecondVecPartialsAt_iff (u : Euc[d] → Euc[d]) (x : Euc[d]) :
    HasSecondVecPartialsAt u x ↔
      ∀ c : Fin d, HasSecondScalarPartialsAt (fun y ↦ (u y).ofLp c) x := Iff.rfl
/-- Componentwise time differentiability `∂_t u(x, t)` at `(x, t)`. -/
def HasTimeDerivAt (u : Euc[d] → ℝ → Euc[d]) (x : Euc[d]) (t : ℝ) : Prop :=
  ∀ c : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ (u x s).ofLp c) t
@[simp, grind =] theorem hasTimeDerivAt_iff (u : Euc[d] → ℝ → Euc[d]) (x : Euc[d]) (t : ℝ) :
    HasTimeDerivAt u x t ↔
      ∀ c : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ (u x s).ofLp c) t := Iff.rfl
/-- Spatial gradient `∇φ(x)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gradD (φ : Euc[d] → ℝ) (x : Euc[d]) : Euc[d] :=
  WithLp.toLp 2 fun i : Fin d ↦ partialCoord φ i x
@[simp, grind =] theorem gradD_apply (φ : Euc[d] → ℝ) (x : Euc[d]) (i : Fin d) :
    (gradD φ x).ofLp i = partialCoord φ i x := rfl
/-- Spatial divergence `(∇ · u)(x) = ∑ i, ∂_i u_i(x)`. -/
noncomputable def divD (u : Euc[d] → Euc[d]) (x : Euc[d]) : ℝ :=
  ∑ i : Fin d, partialCoord (fun y ↦ (u y).ofLp i) i x
theorem divD_def (u : Euc[d] → Euc[d]) (x : Euc[d]) :
    divD u x = ∑ i : Fin d, partialCoord (fun y ↦ (u y).ofLp i) i x := rfl
/-- Spatial scalar Laplacian `Δφ(x) = ∑ i, ∂_i² φ(x)`. -/
noncomputable def laplacianScalarD (φ : Euc[d] → ℝ) (x : Euc[d]) : ℝ :=
  ∑ i : Fin d, partialCoord (partialCoord φ i) i x
/-- Spatial vector Laplacian `Δu(x)` with componentwise Laplacian `Δ(u_c)(x)`. -/
noncomputable def laplacianVecD (u : Euc[d] → Euc[d]) (x : Euc[d]) : Euc[d] :=
  WithLp.toLp 2 fun c : Fin d ↦ laplacianScalarD (fun y ↦ (u y).ofLp c) x
@[simp, grind =] theorem laplacianVecD_apply (u : Euc[d] → Euc[d]) (x : Euc[d]) (c : Fin d) :
    (laplacianVecD u x).ofLp c = laplacianScalarD (fun y ↦ (u y).ofLp c) x := rfl
/-- Spatial convective term `((u · ∇) w)(x)` with `c`-th component `∑ i, u_i(x) ∂_i w_c(x)`. -/
noncomputable def convectiveD (u w : Euc[d] → Euc[d]) (x : Euc[d]) : Euc[d] :=
  WithLp.toLp 2 fun c : Fin d ↦ ∑ i : Fin d, (u x).ofLp i * partialCoord (fun y ↦ (w y).ofLp c) i x
@[simp, grind =] theorem convectiveD_apply (u w : Euc[d] → Euc[d]) (x : Euc[d]) (c : Fin d) :
    (convectiveD u w x).ofLp c =
      ∑ i : Fin d, (u x).ofLp i * partialCoord (fun y ↦ (w y).ofLp c) i x := rfl
/-- Time-slice spatial field `x ↦ u x t` extracted from a space-time field `u`. -/
def sliceAtTime {α : Type*} (u : Euc[d] → ℝ → α) (t : ℝ) (x : Euc[d]) : α := u x t
@[simp, grind =] theorem sliceAtTime_apply {α : Type*} (u : Euc[d] → ℝ → α) (t : ℝ) (x : Euc[d]) :
    sliceAtTime u t x = u x t := rfl
/-- Componentwise time derivative `∂_t u(x, t)` of a space-time velocity field. -/
noncomputable def timeDerivVecD (u : Euc[d] → ℝ → Euc[d]) (x : Euc[d]) (t : ℝ) : Euc[d] :=
  WithLp.toLp 2 fun c : Fin d ↦ deriv (fun s : ℝ ↦ (u x s).ofLp c) t
@[simp, grind =] theorem timeDerivVecD_apply (u : Euc[d] → ℝ → Euc[d]) (x : Euc[d]) (t : ℝ)
    (c : Fin d) : (timeDerivVecD u x t).ofLp c = deriv (fun s : ℝ ↦ (u x s).ofLp c) t := rfl
/-- Strong nonstationary incompressible Navier--Stokes PDE on `Ω × (0, T)` with regularity
guards (`HasTimeDerivAt`, `HasSecondVecPartialsAt`, `HasScalarPartialsAt`), Dirichlet boundary
condition `g` on `frontier Ω`, and initial velocity `u₀`. -/
def SolvesNavierStokesPDE (Ω : Set Euc[d]) (T ν : ℝ) (f g : Euc[d] → ℝ → Euc[d])
    (u₀ : Euc[d] → Euc[d]) (u : Euc[d] → ℝ → Euc[d]) (p : Euc[d] → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, HasTimeDerivAt u x t ∧
      HasSecondVecPartialsAt (sliceAtTime u t) x ∧ HasScalarPartialsAt (sliceAtTime p t) x ∧
      timeDerivVecD u x t - ν • laplacianVecD (sliceAtTime u t) x +
      convectiveD (sliceAtTime u t) (sliceAtTime u t) x + gradD (sliceAtTime p t) x = f x t) ∧
  (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, divD (sliceAtTime u t) x = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, u x t = g x t) ∧ (∀ x ∈ Ω, u x 0 = u₀ x)
theorem solvesNavierStokesPDE_def (Ω : Set Euc[d]) (T ν : ℝ) (f g : Euc[d] → ℝ → Euc[d])
    (u₀ : Euc[d] → Euc[d]) (u : Euc[d] → ℝ → Euc[d]) (p : Euc[d] → ℝ → ℝ) :
    SolvesNavierStokesPDE Ω T ν f g u₀ u p ↔
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, HasTimeDerivAt u x t ∧
          HasSecondVecPartialsAt (sliceAtTime u t) x ∧ HasScalarPartialsAt (sliceAtTime p t) x ∧
          timeDerivVecD u x t - ν • laplacianVecD (sliceAtTime u t)
          x + convectiveD (sliceAtTime u t) (sliceAtTime u t) x + gradD (sliceAtTime p t) x =
          f x t) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, divD (sliceAtTime u t) x = 0) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, u x t = g x t) ∧ (∀ x ∈ Ω, u x 0 = u₀ x) :=
  Iff.rfl
/-- Right-hand side momentum operator `F(u, p, t) = f(·, t) + ν Δu - u · ∇u - ∇p`. -/
noncomputable def nsMomentumOp (ν : ℝ) (f : Euc[d] → ℝ → Euc[d]) (u : Euc[d] → Euc[d])
    (p : Euc[d] → ℝ) (t : ℝ) (x : Euc[d]) : Euc[d] :=
  f x t + ν • laplacianVecD u x - convectiveD u u x - gradD p x
theorem nsMomentumOp_def (ν : ℝ) (f : Euc[d] → ℝ → Euc[d]) (u : Euc[d] → Euc[d])
    (p : Euc[d] → ℝ) (t : ℝ) (x : Euc[d]) : nsMomentumOp ν f u p t x =
      f x t + ν • laplacianVecD u x - convectiveD u u x - gradD p x := rfl
/-- Constraint operator `G(u) = - ∇ · u` in the index-2 DAE reformulation. -/
noncomputable def nsConstraintOp (u : Euc[d] → Euc[d]) (x : Euc[d]) : ℝ := -divD u x
theorem nsConstraintOp_def (u : Euc[d] → Euc[d]) (x : Euc[d]) :
    nsConstraintOp u x = -divD u x := rfl
/-- Equivalence between the Navier--Stokes PDE and its index-2 DAE reformulation
`∂_t u = F(u, p, t)`, `G(u) = 0`. -/
theorem solvesNavierStokesPDE_iff_dae (Ω : Set Euc[d]) (T ν : ℝ) (f g : Euc[d] → ℝ → Euc[d])
    (u₀ : Euc[d] → Euc[d]) (u : Euc[d] → ℝ → Euc[d]) (p : Euc[d] → ℝ → ℝ) :
    SolvesNavierStokesPDE Ω T ν f g u₀ u p ↔
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, HasTimeDerivAt u x t ∧
        HasSecondVecPartialsAt (sliceAtTime u t) x ∧ HasScalarPartialsAt (sliceAtTime p t) x ∧
        timeDerivVecD u x t = nsMomentumOp ν f (sliceAtTime u t) (sliceAtTime p t) t x) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, nsConstraintOp (sliceAtTime u t) x = 0) ∧
      (∀ x ∈ frontier Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, u x t = g x t) ∧ (∀ x ∈ Ω, u x 0 = u₀ x) := by
  rw [solvesNavierStokesPDE_def]
  refine and_congr (forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    (and_congr (forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_) Iff.rfl)
  · rw [nsMomentumOp_def]; constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
  · rw [nsConstraintOp_def, neg_eq_zero]
section ContinuousStages
variable {s : ℕ}
/-- Auxiliary Runge--Kutta stage velocity `w^u_{i,n} = u_n + Δt ∑_j a_{ij} Y^u_{j,n}`. -/
def stageAuxStateU (T : ButcherTableau s) (dt : ℝ) (uₙ : Euc[d] → Euc[d])
    (Y_u : Fin s → Euc[d] → Euc[d]) (i : Fin s) (x : Euc[d]) : Euc[d] :=
  uₙ x + dt • ∑ j : Fin s, T.matrix i j • Y_u j x
@[simp, grind =] theorem stageAuxStateU_apply (T : ButcherTableau s) (dt : ℝ)
    (uₙ : Euc[d] → Euc[d]) (Y_u : Fin s → Euc[d] → Euc[d]) (i : Fin s) (x : Euc[d]) :
    stageAuxStateU T dt uₙ Y_u i x = uₙ x + dt • ∑ j : Fin s, T.matrix i j • Y_u j x := rfl
/-- Auxiliary Runge--Kutta stage pressure `w^p_{i,n} = p_n + Δt ∑_j a_{ij} Y^p_{j,n}`. -/
def stageAuxStateP (T : ButcherTableau s) (dt : ℝ) (pₙ : Euc[d] → ℝ)
    (Y_p : Fin s → Euc[d] → ℝ) (i : Fin s) (x : Euc[d]) : ℝ :=
  pₙ x + dt * ∑ j : Fin s, T.matrix i j * Y_p j x
@[simp, grind =] theorem stageAuxStateP_apply (T : ButcherTableau s) (dt : ℝ) (pₙ : Euc[d] → ℝ)
    (Y_p : Fin s → Euc[d] → ℝ) (i : Fin s) (x : Euc[d]) :
    stageAuxStateP T dt pₙ Y_p i x = pₙ x + dt * ∑ j : Fin s, T.matrix i j * Y_p j x := rfl
/-- Continuous `s`-stage Runge--Kutta nonlinear stage system for Navier--Stokes on `Ω`, with
differentiability guards on `stageAuxStateU` and `stageAuxStateP`. -/
def IsContinuousNSStage (T : ButcherTableau s) (Ω : Set Euc[d]) (ν dt tₙ : ℝ)
    (f : Euc[d] → ℝ → Euc[d]) (uₙ : Euc[d] → Euc[d]) (pₙ : Euc[d] → ℝ)
    (Y_u : Fin s → Euc[d] → Euc[d]) (Y_p : Fin s → Euc[d] → ℝ) : Prop :=
  ∀ i : Fin s, ∀ x ∈ Ω,
    HasSecondVecPartialsAt (stageAuxStateU T dt uₙ Y_u i) x ∧
    HasScalarPartialsAt (stageAuxStateP T dt pₙ Y_p i) x ∧
    Y_u i x = nsMomentumOp ν f (stageAuxStateU T dt uₙ Y_u i)
      (stageAuxStateP T dt pₙ Y_p i) (tₙ + T.nodes i * dt) x ∧
    nsConstraintOp (stageAuxStateU T dt uₙ Y_u i) x = 0
@[simp, grind =] theorem isContinuousNSStage_iff (T : ButcherTableau s) (Ω : Set Euc[d])
    (ν dt tₙ : ℝ) (f : Euc[d] → ℝ → Euc[d]) (uₙ : Euc[d] → Euc[d]) (pₙ : Euc[d] → ℝ)
    (Y_u : Fin s → Euc[d] → Euc[d]) (Y_p : Fin s → Euc[d] → ℝ) :
    IsContinuousNSStage T Ω ν dt tₙ f uₙ pₙ Y_u Y_p ↔ ∀ i : Fin s, ∀ x ∈ Ω,
        HasSecondVecPartialsAt (stageAuxStateU T dt uₙ Y_u i) x ∧
        HasScalarPartialsAt (stageAuxStateP T dt pₙ Y_p i) x ∧
        Y_u i x = nsMomentumOp ν f (stageAuxStateU T dt uₙ Y_u i)
          (stageAuxStateP T dt pₙ Y_p i) (tₙ + T.nodes i * dt) x ∧
        divD (stageAuxStateU T dt uₙ Y_u i) x = 0 := by
  simp only [IsContinuousNSStage, nsConstraintOp_def, neg_eq_zero]
end ContinuousStages
end ContinuousPDE

local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 2. Weak Variational Forms on Conforming Finite Elements -/

section WeakForms

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Viscous bilinear form `a_NS(w, φ) = ν (∇_h w, ∇_h φ)` on conforming vector finite elements. -/
noncomputable def nsViscousForm (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ) (ν : ℝ) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ := ν • gradInner hmesh k_u

@[simp, grind =] theorem nsViscousForm_apply (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (ν : ℝ) (w φ : ConformingVecFE hmesh k_u) :
    nsViscousForm hmesh k_u ν w φ = ν * gradInner hmesh k_u w φ := rfl

/-- Negative divergence-pressure bilinear form `b_NS(w, ψ) = -(div_h w, ψ)`. -/
noncomputable def nsDivForm (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingScalarFE hmesh k_p →ₗ[ℝ] ℝ :=
  -(pressureDivForm hmesh k_p k_u).flip
@[simp, grind =] theorem nsDivForm_apply (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ)
    (w : ConformingVecFE hmesh k_u) (ψ : ConformingScalarFE hmesh k_p) :
    nsDivForm hmesh k_u k_p w ψ = -pressureDivForm hmesh k_p k_u ψ w := rfl
/-- Integral formula `nsDivForm w ψ = - ∫_Ω w.div(x) * ψ(x)` on `Ω`. -/
theorem nsDivForm_eq_neg_integral (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ)
    (w : ConformingVecFE hmesh k_u) (ψ : ConformingScalarFE hmesh k_p) :
    nsDivForm hmesh k_u k_p w ψ = -∫ x in Ω, w.div x * ψ x := by
  rw [nsDivForm_apply, pressureDivForm_def]
  exact congrArg Neg.neg (setIntegral_congr_fun hmesh.isOpen.measurableSet fun _ _ ↦ mul_comm _ _)

private lemma memLp_convectiveAdvNS (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u : ConformingVecFE hmesh k) (c : Fin d) :
    MemLp (fun x ↦ ⟪w x, u.compGrad c x⟫) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  obtain ⟨Mw, hMw⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn w.continuousOn_closure
  exact (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).norm.const_mul
    (max Mw 0) |>.mono' ((w.continuousOn_closure.aestronglyMeasurable_of_subset_isCompact
      hmesh.isCompact_closure hmesh.isOpen.measurableSet subset_closure).inner
      (memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM (u.coord c))).aestronglyMeasurable)
    ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((hMw x (subset_closure hx)).trans (le_max_left _ _)) (norm_nonneg _))))

private lemma integrableOn_convectiveNS (hmesh : IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (w u φ : ConformingVecFE hmesh k) :
    IntegrableOn (fun x ↦ ∑ c : Fin d, ⟪w x, u.compGrad c x⟫ * φ.coord c x) Ω volume :=
  integrable_finsetSum Finset.univ fun c _ ↦ integrableOn_mul_of_memLp
    (memLp_convectiveAdvNS hmesh w u c) (memLp_scalarFE_value hmesh (φ.coord c))

/-- Non-Temam Navier--Stokes convective trilinear form
`c_NS(w; u, φ) = ∫_Ω ∑ c, ⟪w x, ∇_h u_c x⟫ φ_c x`. -/
noncomputable def convectiveFormNS (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ) :
    ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingVecFE hmesh k_u →ₗ[ℝ]
      ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun u ↦
        { toFun := fun φ ↦ ∫ x in Ω, ∑ c : Fin d, ⟪w x, u.compGrad c x⟫ * φ.coord c x
          map_add' := fun φ₁ φ₂ ↦ by
            rw [← integral_add (integrableOn_convectiveNS hmesh w u φ₁)
              (integrableOn_convectiveNS hmesh w u φ₂)]
            congr 1; ext x; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ ↦ by simp [mul_add]
          map_smul' := fun r φ ↦ by
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; congr 1; ext x
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp only [ConformingFE.coord_apply, ConformingFE.coe_smul, Pi.smul_apply,
              PiLp.smul_apply, smul_eq_mul]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add (integrableOn_convectiveNS hmesh w u₁ φ)
          (integrableOn_convectiveNS hmesh w u₂ φ)]
        congr 1; ext x; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        have h1 : (u₁ + u₂).compGrad c x = u₁.compGrad c x + u₂.compGrad c x :=
          congrFun (ConformingFE.compGradLM c |>.map_add u₁ u₂) x
        simp only [h1, inner_add_right, add_mul]
      map_smul' := fun r u ↦ by
        ext φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, ← integral_const_mul]; congr 1; ext x; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have h1 : (r • u).compGrad c x = r • u.compGrad c x :=
          congrFun (ConformingFE.compGradLM c |>.map_smul r u) x
        simp only [h1, real_inner_smul_right]; ring }
  map_add' w₁ w₂ := by
    ext u φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← integral_add (integrableOn_convectiveNS hmesh w₁ u φ)
      (integrableOn_convectiveNS hmesh w₂ u φ)]
    congr 1; ext x; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [ConformingFE.coe_add, Pi.add_apply, inner_add_left, add_mul]
  map_smul' r w := by
    ext u φ; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, ← integral_const_mul]; congr 1; ext x; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [ConformingFE.coe_smul, Pi.smul_apply, real_inner_smul_left]; ring
theorem convectiveFormNS_def (hmesh : IsConformingMesh Ω mesh σ Q) (k_u : ℕ)
    (w u φ : ConformingVecFE hmesh k_u) : convectiveFormNS hmesh k_u w u φ =
      ∫ x in Ω, ∑ c : Fin d, ⟪w x, u.compGrad c x⟫ * φ.coord c x := rfl

/-- Exact relation between `FiniteElement.convectiveForm` and `convectiveFormNS`. -/
theorem convectiveForm_eq_convectiveFormNS_add (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (w u φ : ConformingVecFE hmesh k_u) : convectiveForm hmesh k_u w u φ =
      convectiveFormNS hmesh k_u w u φ + (1 / 2 : ℝ) * ∫ x in Ω, w.div x * ⟪u x, φ x⟫ := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  have hinner : ∀ x, w.div x * ⟪u x, φ x⟫ = ∑ c : Fin d, w.div x * u.coord c x * φ.coord c x :=
    fun x ↦ by
      rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [ConformingFE.coord_apply, RCLike.inner_apply, conj_trivial]; ring
  have hint_div : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * (w.div x * ⟪u x, φ x⟫)) Ω volume := by
    refine Integrable.const_mul ?_ (1 / 2 : ℝ)
    have hwu : IntegrableOn (fun x ↦ ∑ c : Fin d, w.div x * u.coord c x * φ.coord c x) Ω volume :=
      integrable_finsetSum Finset.univ fun c _ ↦ by
        obtain ⟨Mc, hMc⟩ := hmesh.isCompact_closure.exists_bound_of_continuousOn
          (u.coord c).continuousOn_closure
        have huc : MemLp (fun x ↦ w.div x * u.coord c x) 2 (volume.restrict Ω) :=
          (memLp_vecFE_div hmesh w).norm.const_mul (max Mc 0) |>.mono'
            ((memLp_vecFE_div hmesh w).aestronglyMeasurable.mul
              ((u.coord c).continuousOn_closure.aestronglyMeasurable_of_subset_isCompact
                hmesh.isCompact_closure hmesh.isOpen.measurableSet subset_closure))
            ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr (.of_forall fun x hx ↦ by
              rw [norm_mul, mul_comm (max Mc 0)]
              exact mul_le_mul_of_nonneg_left ((hMc x (subset_closure hx)).trans (le_max_left _ _))
                (norm_nonneg _)))
        exact integrableOn_mul_of_memLp huc (memLp_scalarFE_value hmesh (φ.coord c))
    exact hwu.congr_fun (fun x _ ↦ (hinner x).symm) hmesh.isOpen.measurableSet
  have hpt : (fun x ↦ ∑ c : Fin d, (⟪w x, u.compGrad c x⟫ + (1 / 2 : ℝ) * w.div x * u.coord c x)
      * φ.coord c x) = fun x ↦ (∑ c : Fin d, ⟪w x, u.compGrad c x⟫ * φ.coord c x) +
      (1 / 2 : ℝ) * (w.div x * ⟪u x, φ x⟫) := by
    ext x; rw [hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [convectiveForm_def, convectiveFormNS_def, hpt,
    integral_add (integrableOn_convectiveNS hmesh w u φ) hint_div, integral_const_mul]

/-- Runge--Kutta auxiliary stage state `w_i = uₙ + Δt ∑_j a_{ij} Y_j` in any real module `V`. -/
def rkStageAux {V : Type*} [AddCommGroup V] [Module ℝ V] {s : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (uₙ : V) (Y : Fin s → V) (i : Fin s) : V :=
  uₙ + dt • ∑ j : Fin s, T.matrix i j • Y j
@[simp, grind =] theorem rkStageAux_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {s : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (uₙ : V) (Y : Fin s → V) (i : Fin s) :
    rkStageAux T dt uₙ Y i = uₙ + dt • ∑ j : Fin s, T.matrix i j • Y j := rfl
omit [NeZero d] in
private lemma conformingFE_sum_apply {Ω₀ : Set Euc[d]} {mesh₀ : Finset MeshSimplex[d]} {σ₀ Q₀ : ℝ}
    {hmesh₀ : IsConformingMesh Ω₀ mesh₀ σ₀ Q₀} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {V : Submodule ℝ (Euc[d] → G)} {ι : Type*} (t : Finset ι) (f : ι → ConformingFE hmesh₀ V)
    (x : Euc[d]) : (∑ j ∈ t, f j) x = ∑ j ∈ t, f j x := by
  classical
  induction t using Finset.induction with
  | empty => simp | insert a t ha ih => simp [Finset.sum_insert ha, ih]
omit [NeZero d] in
/-- Pointwise evaluation of `rkStageAux` on vector finite element functions matches
`stageAuxStateU`. -/
theorem rkStageAux_vecFE_apply {s : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (uₙ : ConformingVecFE hmesh k_u)
    (Y_u : Fin s → ConformingVecFE hmesh k_u) (i : Fin s) (x : Euc[d]) :
    (rkStageAux T dt uₙ Y_u i) x =
      stageAuxStateU T dt uₙ (fun j ↦ (Y_u j : Euc[d] → Euc[d])) i x := by
  simp only [rkStageAux_apply, stageAuxStateU_apply, ConformingFE.coe_add, ConformingFE.coe_smul,
    Pi.add_apply, Pi.smul_apply, conformingFE_sum_apply]
omit [NeZero d] in
/-- Pointwise evaluation of `rkStageAux` on scalar finite element functions matches
`stageAuxStateP`. -/
theorem rkStageAux_scalarFE_apply {s : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (pₙ : ConformingScalarFE hmesh k_p)
    (Y_p : Fin s → ConformingScalarFE hmesh k_p) (i : Fin s) (x : Euc[d]) :
    (rkStageAux T dt pₙ Y_p i) x =
      stageAuxStateP T dt pₙ (fun j ↦ (Y_p j : Euc[d] → ℝ)) i x := by
  simp only [rkStageAux_apply, stageAuxStateP_apply, ConformingFE.coe_add, ConformingFE.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, conformingFE_sum_apply]

/-- Weak finite element Runge--Kutta stage equations for incompressible Navier--Stokes, testing
momentum against velocity test submodule `V_u` and
incompressibility against `ConformingScalarFE hmesh k_p`. -/
def IsWeakRKNSStage {s : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ)
    (V_u : Submodule ℝ (ConformingVecFE hmesh k_u)) (T : ButcherTableau s) (ν dt : ℝ)
    (f : Fin s → Lp Euc[d] 2 (volume.restrict Ω)) (uₙ : ConformingVecFE hmesh k_u)
    (pₙ : ConformingScalarFE hmesh k_p) (Y_u : Fin s → ConformingVecFE hmesh k_u)
    (Y_p : Fin s → ConformingScalarFE hmesh k_p) : Prop :=
  ∀ i : Fin s, let w_u := rkStageAux T dt uₙ Y_u i; let w_p := rkStageAux T dt pₙ Y_p i
    (∀ φ ∈ V_u, ⟪Y_u i, φ⟫ + nsViscousForm hmesh k_u ν w_u φ +
        convectiveFormNS hmesh k_u w_u w_u φ + nsDivForm hmesh k_u k_p φ w_p =
      vecL2ForceInner hmesh k_u (f i) φ) ∧
    (∀ ψ : ConformingScalarFE hmesh k_p, nsDivForm hmesh k_u k_p w_u ψ = 0)
theorem isWeakRKNSStage_def {s : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q) (k_u k_p : ℕ)
    (V_u : Submodule ℝ (ConformingVecFE hmesh k_u)) (T : ButcherTableau s) (ν dt : ℝ)
    (f : Fin s → Lp Euc[d] 2 (volume.restrict Ω)) (uₙ : ConformingVecFE hmesh k_u)
    (pₙ : ConformingScalarFE hmesh k_p) (Y_u : Fin s → ConformingVecFE hmesh k_u)
    (Y_p : Fin s → ConformingScalarFE hmesh k_p) :
    IsWeakRKNSStage hmesh k_u k_p V_u T ν dt f uₙ pₙ Y_u Y_p ↔ ∀ i : Fin s,
      let w_u := rkStageAux T dt uₙ Y_u i; let w_p := rkStageAux T dt pₙ Y_p i
      (∀ φ ∈ V_u, ⟪Y_u i, φ⟫ + nsViscousForm hmesh k_u ν w_u φ +
          convectiveFormNS hmesh k_u w_u w_u φ + nsDivForm hmesh k_u k_p φ w_p =
        vecL2ForceInner hmesh k_u (f i) φ) ∧
      (∀ ψ : ConformingScalarFE hmesh k_p, nsDivForm hmesh k_u k_p w_u ψ = 0) := Iff.rfl
end WeakForms

/-! ### 3. Galerkin Matrices, Newton Linearization, and Saddle-Point System -/

section GalerkinAndSaddle
section MassAndStep
variable {d : ℕ} {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} {I_u I_p : Type*}

/-- Velocity mass matrix `(M_u)_{lj} = (Φ_j, Φ_l)_{L^2(Ω)}`. -/
noncomputable def velMassMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) : Matrix I_u I_u ℝ :=
  Matrix.gramMass (LinearMap.id : ConformingVecFE hmesh k_u →ₗ[ℝ] ConformingVecFE hmesh k_u) Φ
@[simp, grind =] theorem velMassMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (l j : I_u) :
    velMassMatrix hmesh Φ l j = ⟪Φ j, Φ l⟫ := rfl
/-- Symmetry of the velocity mass matrix `velMassMatrix`. -/
theorem isSymm_velMassMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) : (velMassMatrix hmesh Φ).IsSymm :=
  Matrix.isSymm_gramMass _ Φ
/-- Positive semidefiniteness of the velocity mass matrix `velMassMatrix`. -/
theorem posSemidef_velMassMatrix [Finite I_u] (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) : (velMassMatrix hmesh Φ).PosSemidef :=
  Matrix.posSemidef_gramMass _ Φ
/-- Positive definiteness of `velMassMatrix` when the basis `Φ` is linearly independent. -/
theorem posDef_velMassMatrix [Finite I_u] (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    {Φ : I_u → ConformingVecFE hmesh k_u} (hΦ : LinearIndependent ℝ Φ) :
    (velMassMatrix hmesh Φ).PosDef := Matrix.posDef_gramMass hΦ fun _ _ h ↦ Subtype.ext h

/-- Pressure mass matrix `(M_p)_{lj} = (Ψ_j, Ψ_l)_{L^2(Ω)}`. -/
noncomputable def pressMassMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) : Matrix I_p I_p ℝ :=
  Matrix.gramMass (LinearMap.id : ConformingScalarFE hmesh k_p →ₗ[ℝ] ConformingScalarFE hmesh k_p) Ψ
@[simp, grind =] theorem pressMassMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (l j : I_p) :
    pressMassMatrix hmesh Ψ l j = ⟪Ψ j, Ψ l⟫ := rfl
/-- Symmetry of the pressure mass matrix `pressMassMatrix`. -/
theorem isSymm_pressMassMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) : (pressMassMatrix hmesh Ψ).IsSymm :=
  Matrix.isSymm_gramMass _ Ψ
/-- Positive semidefiniteness of the pressure mass matrix `pressMassMatrix`. -/
theorem posSemidef_pressMassMatrix [Finite I_p] (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    (Ψ : I_p → ConformingScalarFE hmesh k_p) : (pressMassMatrix hmesh Ψ).PosSemidef :=
  Matrix.posSemidef_gramMass _ Ψ
/-- Positive definiteness of `pressMassMatrix` when the basis `Ψ` is linearly independent. -/
theorem posDef_pressMassMatrix [Finite I_p] (hmesh : IsConformingMesh Ω mesh σ Q) {k_p : ℕ}
    {Ψ : I_p → ConformingScalarFE hmesh k_p} (hΨ : LinearIndependent ℝ Ψ) :
    (pressMassMatrix hmesh Ψ).PosDef := Matrix.posDef_gramMass hΨ fun _ _ h ↦ Subtype.ext h

/-- Matrix Runge--Kutta time-step update. -/
def IsMatrixRKStep [Fintype I_u] [Fintype I_p] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (dt : ℝ) (uₙ uₙ₁ : I_u → ℝ) (pₙ pₙ₁ : I_p → ℝ)
    (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) : Prop :=
  velMassMatrix hmesh Φ *ᵥ uₙ₁ = velMassMatrix hmesh Φ *ᵥ uₙ +
    dt • (velMassMatrix hmesh Φ *ᵥ (∑ i : Fin s, T.weights i • Y_u i)) ∧
  pressMassMatrix hmesh Ψ *ᵥ pₙ₁ = pressMassMatrix hmesh Ψ *ᵥ pₙ +
    dt • (pressMassMatrix hmesh Ψ *ᵥ (∑ i : Fin s, T.weights i • Y_p i))
@[simp, grind =] theorem isMatrixRKStep_iff [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (dt : ℝ)
    (uₙ uₙ₁ : I_u → ℝ) (pₙ pₙ₁ : I_p → ℝ) (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) :
    IsMatrixRKStep hmesh Φ Ψ T dt uₙ uₙ₁ pₙ pₙ₁ Y_u Y_p ↔
      velMassMatrix hmesh Φ *ᵥ uₙ₁ = velMassMatrix hmesh Φ *ᵥ uₙ +
        dt • (velMassMatrix hmesh Φ *ᵥ (∑ i : Fin s, T.weights i • Y_u i)) ∧
      pressMassMatrix hmesh Ψ *ᵥ pₙ₁ = pressMassMatrix hmesh Ψ *ᵥ pₙ +
        dt • (pressMassMatrix hmesh Ψ *ᵥ (∑ i : Fin s, T.weights i • Y_p i)) := Iff.rfl
/-- Direct coefficient updates imply the mass-matrix Runge--Kutta step equations. -/
theorem isMatrixRKStep_of_coeff_update [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (dt : ℝ)
    (uₙ uₙ₁ : I_u → ℝ) (pₙ pₙ₁ : I_p → ℝ) (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ)
    (hu : uₙ₁ = uₙ + dt • ∑ i : Fin s, T.weights i • Y_u i)
    (hp : pₙ₁ = pₙ + dt • ∑ i : Fin s, T.weights i • Y_p i) :
    IsMatrixRKStep hmesh Φ Ψ T dt uₙ uₙ₁ pₙ pₙ₁ Y_u Y_p := by
  rw [isMatrixRKStep_iff, hu, hp, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul]; exact ⟨rfl, rfl⟩
/-- Equivalence between `IsMatrixRKStep` and explicit coefficient-vector updates for linearly
independent bases `Φ` and `Ψ`. -/
theorem isMatrixRKStep_iff_of_linearIndependent [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ}
    {Φ : I_u → ConformingVecFE hmesh k_u} {Ψ : I_p → ConformingScalarFE hmesh k_p}
    (hΦ : LinearIndependent ℝ Φ) (hΨ : LinearIndependent ℝ Ψ) (T : ButcherTableau s) (dt : ℝ)
    (uₙ uₙ₁ : I_u → ℝ) (pₙ pₙ₁ : I_p → ℝ) (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) :
    IsMatrixRKStep hmesh Φ Ψ T dt uₙ uₙ₁ pₙ pₙ₁ Y_u Y_p ↔
      (uₙ₁ = uₙ + dt • ∑ i : Fin s, T.weights i • Y_u i ∧
       pₙ₁ = pₙ + dt • ∑ i : Fin s, T.weights i • Y_p i) := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hp⟩ ↦ isMatrixRKStep_of_coeff_update hmesh Φ Ψ T dt uₙ uₙ₁ pₙ pₙ₁
    Y_u Y_p hu hp⟩
  rw [isMatrixRKStep_iff, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_add] at h
  exact ⟨(posDef_velMassMatrix hmesh hΦ).mulVec_injective h.1,
    (posDef_pressMassMatrix hmesh hΨ).mulVec_injective h.2⟩
end MassAndStep

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {I_u I_p : Type*}

/-- Vector velocity stiffness matrix `(K_u)_{lj} = (∇_h Φ_j, ∇_h Φ_l)_{L^2(Ω)}`. -/
noncomputable def velStiffnessMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) : Matrix I_u I_u ℝ :=
  Matrix.galerkinStiffness (gradInner hmesh k_u) Φ
@[simp, grind =] theorem velStiffnessMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (l j : I_u) :
    velStiffnessMatrix hmesh Φ l j = gradInner hmesh k_u (Φ j) (Φ l) := rfl
/-- Symmetry of the velocity stiffness matrix `velStiffnessMatrix`. -/
theorem isSymm_velStiffnessMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) : (velStiffnessMatrix hmesh Φ).IsSymm :=
  Matrix.isSymm_galerkinStiffness Φ (gradInner_comm hmesh)
/-- Positive semidefiniteness of the velocity stiffness matrix `velStiffnessMatrix`. -/
theorem posSemidef_velStiffnessMatrix [Finite I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) : (velStiffnessMatrix hmesh Φ).PosSemidef := by
  cases nonempty_fintype I_u
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_velStiffnessMatrix hmesh Φ)) fun c ↦ ?_
  rw [star_trivial, velStiffnessMatrix, Matrix.dotProduct_mulVec_galerkinStiffness]
  exact gradNormSq_nonneg hmesh _

/-- Negative divergence matrix `B_{lj} = b_NS(Φ_j, Ψ_l) = -(div_h Φ_j, Ψ_l)`. -/
noncomputable def negDivMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p) :
    Matrix I_p I_u ℝ := Matrix.of fun l j ↦ nsDivForm hmesh k_u k_p (Φ j) (Ψ l)
@[simp, grind =] theorem negDivMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (l : I_p) (j : I_u) : negDivMatrix hmesh Φ Ψ l j = nsDivForm hmesh k_u k_p (Φ j) (Ψ l) := rfl
/-- Action of `negDivMatrix` on velocity coefficient vectors `d` via `nsDivForm`. -/
theorem mulVec_negDivMatrix_apply [Fintype I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (d : I_u → ℝ) (l : I_p) :
    (negDivMatrix hmesh Φ Ψ *ᵥ d) l = nsDivForm hmesh k_u k_p (∑ j : I_u, d j • Φ j) (Ψ l) := by
  simp only [Matrix.mulVec, dotProduct, negDivMatrix_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
/-- Action of `(negDivMatrix)ᵀ` on pressure coefficient vectors `c` via `nsDivForm`. -/
theorem transpose_mulVec_negDivMatrix_apply [Fintype I_p] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (c : I_p → ℝ) (l : I_u) : ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ c) l =
      nsDivForm hmesh k_u k_p (Φ l) (∑ j : I_p, c j • Ψ j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, negDivMatrix_apply, map_sum,
    map_smul, smul_eq_mul, mul_comm]

/-- First-order vector convection matrix `(N_u(w))_{lj} = c_NS(w; Φ_j, Φ_l)`. -/
noncomputable def convectionMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (w : ConformingVecFE hmesh k_u) : Matrix I_u I_u ℝ :=
  Matrix.galerkinStiffness (convectiveFormNS hmesh k_u w) Φ
@[simp, grind =] theorem convectionMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (w : ConformingVecFE hmesh k_u) (l j : I_u) :
    convectionMatrix hmesh Φ w l j = convectiveFormNS hmesh k_u w (Φ j) (Φ l) := rfl
/-- Action of `convectionMatrix` on coefficient vectors `d` via `convectiveFormNS`. -/
theorem mulVec_convectionMatrix_apply [Fintype I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (w : ConformingVecFE hmesh k_u)
    (d : I_u → ℝ) (l : I_u) : (convectionMatrix hmesh Φ w *ᵥ d) l =
      convectiveFormNS hmesh k_u w (∑ j : I_u, d j • Φ j) (Φ l) :=
  Matrix.mulVec_galerkinStiffness_apply (convectiveFormNS hmesh k_u w) Φ d l

/-- Newton second-order convection matrix `(H_u(w))_{lj} = c_NS(Φ_j; w, Φ_l)`. -/
noncomputable def convectionSecondMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (w : ConformingVecFE hmesh k_u) : Matrix I_u I_u ℝ :=
  Matrix.galerkinStiffness ((convectiveFormNS hmesh k_u).flip w) Φ
@[simp, grind =] theorem convectionSecondMatrix_apply (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (w : ConformingVecFE hmesh k_u) (l j : I_u) :
    convectionSecondMatrix hmesh Φ w l j = convectiveFormNS hmesh k_u (Φ j) w (Φ l) := rfl
/-- Action of `convectionSecondMatrix` on coefficient vectors `d` via `convectiveFormNS`. -/
theorem mulVec_convectionSecondMatrix_apply [Fintype I_u]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (w : ConformingVecFE hmesh k_u) (d : I_u → ℝ) (l : I_u) :
    (convectionSecondMatrix hmesh Φ w *ᵥ d) l =
      convectiveFormNS hmesh k_u (∑ j : I_u, d j • Φ j) w (Φ l) :=
  Matrix.mulVec_galerkinStiffness_apply ((convectiveFormNS hmesh k_u).flip w) Φ d l
/-- Key convection identity `H_u(∑ c_j Φ_j) c = N_u(∑ c_j Φ_j) c` underlying Newton
linearization. -/
theorem convectionSecondMatrix_mulVec_self [Fintype I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (c : I_u → ℝ) :
    convectionSecondMatrix hmesh Φ (∑ j : I_u, c j • Φ j) *ᵥ c =
      convectionMatrix hmesh Φ (∑ j : I_u, c j • Φ j) *ᵥ c := by
  ext l; rw [mulVec_convectionSecondMatrix_apply, mulVec_convectionMatrix_apply]

/-- Linearized velocity block operator `L_u(w) = ν K_u + N_u(w) + H_u(w)`. -/
noncomputable def linearizedVelOpMatrix (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (ν : ℝ) (w : ConformingVecFE hmesh k_u) :
    Matrix I_u I_u ℝ :=
  ν • velStiffnessMatrix hmesh Φ + convectionMatrix hmesh Φ w + convectionSecondMatrix hmesh Φ w
theorem linearizedVelOpMatrix_def (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (ν : ℝ) (w : ConformingVecFE hmesh k_u) :
    linearizedVelOpMatrix hmesh Φ ν w = ν • velStiffnessMatrix hmesh Φ +
      convectionMatrix hmesh Φ w + convectionSecondMatrix hmesh Φ w := rfl

/-- Exact directional derivative at `t = 0` of `t ↦ c_NS(w + t • d; w + t • d, φ)`. -/
theorem hasDerivAt_convectiveFormNS_diag (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ}
    (w d φ : ConformingVecFE hmesh k_u) :
    HasDerivAt (fun t : ℝ ↦ convectiveFormNS hmesh k_u (w + t • d) (w + t • d) φ)
      (convectiveFormNS hmesh k_u w d φ + convectiveFormNS hmesh k_u d w φ) 0 := by
  let c0 := convectiveFormNS hmesh k_u w w φ
  let c1 := convectiveFormNS hmesh k_u w d φ + convectiveFormNS hmesh k_u d w φ
  let c2 := convectiveFormNS hmesh k_u d d φ
  rw [show (fun t : ℝ ↦ convectiveFormNS hmesh k_u (w + t • d) (w + t • d) φ) =
      fun t : ℝ ↦ c0 + t * c1 + t ^ 2 * c2 from funext fun t ↦ by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        c0, c1, c2]; ring]
  have hd : HasDerivAt (fun t : ℝ ↦ c0 + t * c1 + t ^ 2 * c2)
      (0 + 1 * c1 + ((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1) * 1 * c2) 0 :=
    ((hasDerivAt_const 0 c0).add ((hasDerivAt_id 0).mul_const c1)).add
      (((hasDerivAt_id 0).fun_pow 2).mul_const c2)
  simpa using hd

/-- Basis-expansion bridge connecting the Newton directional derivative of `convectiveFormNS` to
`(N_u(w) + H_u(w)) *ᵥ δ`. -/
theorem linearizedConvective_basis_eq_mulVec [Fintype I_u]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (w : ConformingVecFE hmesh k_u) (δ : I_u → ℝ) (l : I_u) :
    let d := ∑ j : I_u, δ j • Φ j
    convectiveFormNS hmesh k_u w d (Φ l) + convectiveFormNS hmesh k_u d w (Φ l) =
      ((convectionMatrix hmesh Φ w + convectionSecondMatrix hmesh Φ w) *ᵥ δ) l := by
  rw [Matrix.add_mulVec, Pi.add_apply, mulVec_convectionMatrix_apply,
    mulVec_convectionSecondMatrix_apply]

/-- Discrete Galerkin nonlinear Runge--Kutta stage equations. -/
def IsDiscreteNSStage [Fintype I_u] [Fintype I_p] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (ν dt : ℝ) (f_vec : Fin s → I_u → ℝ) (uₙ : I_u → ℝ) (pₙ : I_p → ℝ)
    (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) : Prop :=
  ∀ i : Fin s,
    let w_u_c := rkStageAux T dt uₙ Y_u i; let w_p_c := rkStageAux T dt pₙ Y_p i
    let w_u := ∑ j : I_u, w_u_c j • Φ j
    velMassMatrix hmesh Φ *ᵥ Y_u i + (ν • velStiffnessMatrix hmesh Φ +
      convectionMatrix hmesh Φ w_u) *ᵥ w_u_c + (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c = f_vec i ∧
      negDivMatrix hmesh Φ Ψ *ᵥ w_u_c = 0
@[simp, grind =] theorem isDiscreteNSStage_iff [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (ν dt : ℝ)
    (f_vec : Fin s → I_u → ℝ) (uₙ : I_u → ℝ) (pₙ : I_p → ℝ)
    (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) :
    IsDiscreteNSStage hmesh Φ Ψ T ν dt f_vec uₙ pₙ Y_u Y_p ↔ ∀ i : Fin s,
      let w_u_c := rkStageAux T dt uₙ Y_u i; let w_p_c := rkStageAux T dt pₙ Y_p i
      let w_u := ∑ j : I_u, w_u_c j • Φ j
      velMassMatrix hmesh Φ *ᵥ Y_u i + (ν • velStiffnessMatrix hmesh Φ +
        convectionMatrix hmesh Φ w_u) *ᵥ w_u_c + (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c = f_vec i ∧
        negDivMatrix hmesh Φ Ψ *ᵥ w_u_c = 0 := Iff.rfl

private lemma span_rkStageAux_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {s : ℕ} (Φ : ι → V) (T : ButcherTableau s) (dt : ℝ) (uₙ : ι → ℝ) (Y : Fin s → ι → ℝ)
    (i : Fin s) :
    rkStageAux T dt (∑ j : ι, uₙ j • Φ j) (fun k ↦ ∑ j : ι, Y k j • Φ j) i =
      ∑ j : ι, rkStageAux T dt uₙ Y i j • Φ j := by
  simp only [rkStageAux_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_smul, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, smul_smul, mul_assoc]

/-- Equivalence between weak FE stage equations (`IsWeakRKNSStage`) and discrete Galerkin matrix
stage equations (`IsDiscreteNSStage`) when `Φ` spans `V_u` and `Ψ` spans the pressure FE space. -/
theorem isWeakRKNSStage_iff_isDiscreteNSStage [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ}
    {V_u : Submodule ℝ (ConformingVecFE hmesh k_u)} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (hΦ : Submodule.span ℝ (Set.range Φ) = V_u)
    (hΨ : Submodule.span ℝ (Set.range Ψ) = ⊤) (T : ButcherTableau s) (ν dt : ℝ)
    (f : Fin s → Lp Euc[d] 2 (volume.restrict Ω)) (uₙ : I_u → ℝ) (pₙ : I_p → ℝ)
    (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) :
    IsWeakRKNSStage hmesh k_u k_p V_u T ν dt f (∑ j : I_u, uₙ j • Φ j) (∑ j : I_p, pₙ j • Ψ j)
        (fun k ↦ ∑ j : I_u, Y_u k j • Φ j) (fun k ↦ ∑ j : I_p, Y_p k j • Ψ j) ↔
      IsDiscreteNSStage hmesh Φ Ψ T ν dt
        (fun i l ↦ vecL2ForceInner hmesh k_u (f i) (Φ l)) uₙ pₙ Y_u Y_p := by
  rw [isWeakRKNSStage_def]; refine forall_congr' fun i ↦ ?_; dsimp only [IsDiscreteNSStage]
  rw [span_rkStageAux_eq Φ T dt uₙ Y_u i, span_rkStageAux_eq Ψ T dt pₙ Y_p i]
  set w_u_c := rkStageAux T dt uₙ Y_u i; set w_p_c := rkStageAux T dt pₙ Y_p i
  set w_u := ∑ j : I_u, w_u_c j • Φ j; set w_p := ∑ j : I_p, w_p_c j • Ψ j
  refine and_congr ?_ ?_
  · let lhs : ConformingVecFE hmesh k_u →ₗ[ℝ] ℝ :=
      { toFun := fun φ ↦ ⟪∑ j : I_u, Y_u i j • Φ j, φ⟫ + nsViscousForm hmesh k_u ν w_u φ +
          convectiveFormNS hmesh k_u w_u w_u φ + nsDivForm hmesh k_u k_p φ w_p
        map_add' := fun a b ↦ by simp only [inner_add_right, map_add, LinearMap.add_apply]; ring
        map_smul' := fun r a ↦ by
          simp only [real_inner_smul_right, map_smul, LinearMap.smul_apply,
            RingHom.id_apply, smul_eq_mul]; ring }
    have hbasis : (∀ φ ∈ V_u, lhs φ = vecL2ForceInner hmesh k_u (f i) φ) ↔
        ∀ l : I_u, lhs (Φ l) = vecL2ForceInner hmesh k_u (f i) (Φ l) :=
      ⟨fun h l ↦ h (Φ l) (hΦ ▸ Submodule.subset_span ⟨l, rfl⟩), fun h φ hφ ↦ by
        rw [← hΦ] at hφ
        exact Submodule.span_induction (p := fun v _ ↦ lhs v = vecL2ForceInner hmesh k_u (f i) v)
          (by rintro _ ⟨l, rfl⟩; exact h l) (by simp)
          (fun _ _ _ _ hx hy ↦ by simp [map_add, hx, hy])
          (fun _ _ _ hx ↦ by simp [map_smul, hx]) hφ⟩
    change (∀ φ ∈ V_u, lhs φ = vecL2ForceInner hmesh k_u (f i) φ) ↔ _
    rw [hbasis, funext_iff]; refine forall_congr' fun l ↦ ?_
    simp only [lhs, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mulVec_convectionMatrix_apply hmesh Φ w_u w_u_c l,
      ← transpose_mulVec_negDivMatrix_apply hmesh Φ Ψ w_p_c l,
      show ⟪∑ j : I_u, Y_u i j • Φ j, Φ l⟫ = (velMassMatrix hmesh Φ *ᵥ Y_u i) l from by
        rw [sum_inner, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ⟪Y_u i j • Φ j, Φ l⟫ = Y_u i j * ⟪Φ j, Φ l⟫ :=
              ConformingFE.innerProductCore.toCore.smul_left (Φ j) (Φ l) (Y_u i j)
          _ = velMassMatrix hmesh Φ l j * Y_u i j := by rw [velMassMatrix_apply, mul_comm],
      show nsViscousForm hmesh k_u ν w_u (Φ l) = ((ν • velStiffnessMatrix hmesh Φ) *ᵥ w_u_c) l
        from by rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, velStiffnessMatrix,
          Matrix.mulVec_galerkinStiffness_apply, nsViscousForm_apply]]
    simp only [Pi.add_apply, Matrix.add_mulVec, add_assoc]
  · rw [funext_iff]
    refine ⟨fun h l ↦ by rw [mulVec_negDivMatrix_apply]; exact h (Ψ l), fun h ψ ↦ ?_⟩
    have hmem : ψ ∈ Submodule.span ℝ (Set.range Ψ) := by rw [hΨ]; trivial
    exact Submodule.span_induction (p := fun q _ ↦ nsDivForm hmesh k_u k_p w_u q = 0)
      (by rintro _ ⟨l, rfl⟩; rw [← mulVec_negDivMatrix_apply]; exact h l) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hmem

/-- Linearized discrete Runge--Kutta stage equations
(`\label{discretized_RK_stages_Navier_Stokes_equations}`, general right-hand side `(b_u, b_p)`). -/
def IsLinearizedNSStage [Fintype I_u] [Fintype I_p] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (ν dt : ℝ) (w_k : Fin s → ConformingVecFE hmesh k_u)
    (b_u : Fin s → I_u → ℝ) (b_p : Fin s → I_p → ℝ)
    (Y_u' : Fin s → I_u → ℝ) (Y_p' : Fin s → I_p → ℝ) : Prop :=
  ∀ i : Fin s,
    velMassMatrix hmesh Φ *ᵥ Y_u' i +
      dt • ∑ j : Fin s, T.matrix i j • (linearizedVelOpMatrix hmesh Φ ν (w_k i) *ᵥ Y_u' j) +
      dt • ∑ j : Fin s, T.matrix i j • ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ Y_p' j) = b_u i ∧
    dt • ∑ j : Fin s, T.matrix i j • (negDivMatrix hmesh Φ Ψ *ᵥ Y_u' j) = b_p i
@[simp, grind =] theorem isLinearizedNSStage_iff [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (ν dt : ℝ)
    (w_k : Fin s → ConformingVecFE hmesh k_u) (b_u : Fin s → I_u → ℝ) (b_p : Fin s → I_p → ℝ)
    (Y_u' : Fin s → I_u → ℝ) (Y_p' : Fin s → I_p → ℝ) :
    IsLinearizedNSStage hmesh Φ Ψ T ν dt w_k b_u b_p Y_u' Y_p' ↔ ∀ i : Fin s,
      velMassMatrix hmesh Φ *ᵥ Y_u' i +
        dt • ∑ j : Fin s, T.matrix i j • (linearizedVelOpMatrix hmesh Φ ν (w_k i) *ᵥ Y_u' j) +
        dt • ∑ j : Fin s, T.matrix i j • ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ Y_p' j) = b_u i ∧
      dt • ∑ j : Fin s, T.matrix i j • (negDivMatrix hmesh Φ Ψ *ᵥ Y_u' j) = b_p i := Iff.rfl

/-- Repaired exact Newton right-hand side `f_{i,n} - L_u(w_i) uₙ - Bᵀ pₙ + N_u(w_i) w_i`
for the linearized stage equation. -/
noncomputable def newtonLinearizedRhsU [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (ν : ℝ) (f_vec : Fin s → I_u → ℝ)
    (uₙ : I_u → ℝ) (pₙ : I_p → ℝ) (w_c : Fin s → I_u → ℝ) (i : Fin s) : I_u → ℝ :=
  let w_fe := ∑ j : I_u, w_c i j • Φ j
  f_vec i - linearizedVelOpMatrix hmesh Φ ν w_fe *ᵥ uₙ -
    (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ + convectionMatrix hmesh Φ w_fe *ᵥ w_c i

/-- Definitional unfolding of `newtonLinearizedRhsU`. -/
@[simp, grind =] theorem newtonLinearizedRhsU_def [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (ν : ℝ) (f_vec : Fin s → I_u → ℝ)
    (uₙ : I_u → ℝ) (pₙ : I_p → ℝ) (w_c : Fin s → I_u → ℝ) (i : Fin s) :
    newtonLinearizedRhsU hmesh Φ Ψ ν f_vec uₙ pₙ w_c i =
      f_vec i - linearizedVelOpMatrix hmesh Φ ν (∑ j : I_u, w_c i j • Φ j) *ᵥ uₙ -
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ +
        convectionMatrix hmesh Φ (∑ j : I_u, w_c i j • Φ j) *ᵥ w_c i := rfl

/-- Literal right-hand side `f_{i,n} - L_u(w_i) uₙ - Bᵀ pₙ` written in `arXiv:2506.04451v1`
(omitting the `+ N_u(w_i) w_i` Newton residual term). -/
noncomputable def paperLinearizedRhsU [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (ν : ℝ) (f_vec : Fin s → I_u → ℝ)
    (uₙ : I_u → ℝ) (pₙ : I_p → ℝ) (w_c : Fin s → I_u → ℝ) (i : Fin s) : I_u → ℝ :=
  let w_fe := ∑ j : I_u, w_c i j • Φ j
  f_vec i - linearizedVelOpMatrix hmesh Φ ν w_fe *ᵥ uₙ - (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ

/-- Definitional unfolding of `paperLinearizedRhsU`. -/
@[simp, grind =] theorem paperLinearizedRhsU_def [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (ν : ℝ) (f_vec : Fin s → I_u → ℝ)
    (uₙ : I_u → ℝ) (pₙ : I_p → ℝ) (w_c : Fin s → I_u → ℝ) (i : Fin s) :
    paperLinearizedRhsU hmesh Φ Ψ ν f_vec uₙ pₙ w_c i =
      f_vec i - linearizedVelOpMatrix hmesh Φ ν (∑ j : I_u, w_c i j • Φ j) *ᵥ uₙ -
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ := rfl

/-- Linearized incompressibility right-hand side `-B uₙ`. -/
noncomputable def linearizedRhsP [Fintype I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (uₙ : I_u → ℝ) (_i : Fin s) : I_p → ℝ :=
  -(negDivMatrix hmesh Φ Ψ *ᵥ uₙ)

/-- Definitional unfolding of `linearizedRhsP`. -/
@[simp, grind =] theorem linearizedRhsP_def [Fintype I_u] (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (uₙ : I_u → ℝ) (i : Fin s) :
    linearizedRhsP hmesh Φ Ψ uₙ i = -(negDivMatrix hmesh Φ Ψ *ᵥ uₙ) := rfl

private lemma stage_sum_mulVec_eq {α β : Type*} [Fintype β] {s : ℕ} (T : ButcherTableau s)
    (dt : ℝ) (uₙ : β → ℝ) (Y : Fin s → β → ℝ) (i : Fin s) (A : Matrix α β ℝ) :
    dt • ∑ j : Fin s, T.matrix i j • (A *ᵥ Y j) = A *ᵥ rkStageAux T dt uₙ Y i - A *ᵥ uₙ := by
  have hsum : ∑ j : Fin s, T.matrix i j • (A *ᵥ Y j) = A *ᵥ (∑ j : Fin s, T.matrix i j • Y j) := by
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hsum, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]; simp [rkStageAux_apply]

/-- Exact fixed-point equivalence between `IsDiscreteNSStage` and `IsLinearizedNSStage` with
`newtonLinearizedRhsU`. -/
theorem isDiscreteNSStage_iff_isLinearizedNSStage_self [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (ν dt : ℝ)
    (f_vec : Fin s → I_u → ℝ) (uₙ : I_u → ℝ) (pₙ : I_p → ℝ)
    (Y_u : Fin s → I_u → ℝ) (Y_p : Fin s → I_p → ℝ) :
    IsDiscreteNSStage hmesh Φ Ψ T ν dt f_vec uₙ pₙ Y_u Y_p ↔
      IsLinearizedNSStage hmesh Φ Ψ T ν dt
        (fun i ↦ ∑ j : I_u, rkStageAux T dt uₙ Y_u i j • Φ j)
        (newtonLinearizedRhsU hmesh Φ Ψ ν f_vec uₙ pₙ (fun i ↦ rkStageAux T dt uₙ Y_u i))
        (linearizedRhsP hmesh Φ Ψ uₙ) Y_u Y_p := by
  refine forall_congr' fun i ↦ ?_
  dsimp only [IsDiscreteNSStage, IsLinearizedNSStage, newtonLinearizedRhsU, linearizedRhsP]
  set w_u_c := rkStageAux T dt uₙ Y_u i; set w_p_c := rkStageAux T dt pₙ Y_p i
  set w_u := ∑ j : I_u, w_u_c j • Φ j
  rw [stage_sum_mulVec_eq T dt uₙ Y_u i, stage_sum_mulVec_eq T dt pₙ Y_p i,
    stage_sum_mulVec_eq T dt uₙ Y_u i]
  have hL : linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ w_u_c = (ν • velStiffnessMatrix hmesh Φ +
      convectionMatrix hmesh Φ w_u) *ᵥ w_u_c + convectionMatrix hmesh Φ w_u *ᵥ w_u_c := by
    rw [linearizedVelOpMatrix_def, Matrix.add_mulVec,
      convectionSecondMatrix_mulVec_self hmesh Φ w_u_c]
  constructor
  · rintro ⟨hmom, hdiv⟩; refine ⟨?_, by rw [hdiv, zero_sub]⟩
    rw [show velMassMatrix hmesh Φ *ᵥ Y_u i + (linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ w_u_c -
        linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ uₙ) + ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c -
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ) = (velMassMatrix hmesh Φ *ᵥ Y_u i +
        (ν • velStiffnessMatrix hmesh Φ + convectionMatrix hmesh Φ w_u) *ᵥ w_u_c +
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c) - linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ uₙ -
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ + convectionMatrix hmesh Φ w_u *ᵥ w_u_c by rw [hL]; abel,
      hmom]
  · rintro ⟨hmom, hdiv⟩; refine ⟨?_, sub_eq_neg_self.mp hdiv⟩
    set r := convectionMatrix hmesh Φ w_u *ᵥ w_u_c -
      linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ uₙ - (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ
    refine add_right_cancel (b := r) ?_
    rw [show (velMassMatrix hmesh Φ *ᵥ Y_u i + (ν • velStiffnessMatrix hmesh Φ +
          convectionMatrix hmesh Φ w_u) *ᵥ w_u_c + (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c) + r =
        velMassMatrix hmesh Φ *ᵥ Y_u i + (linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ w_u_c -
          linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ uₙ) + ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ w_p_c -
          (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ) by simp only [r]; rw [hL]; abel,
      show f_vec i + r = f_vec i - linearizedVelOpMatrix hmesh Φ ν w_u *ᵥ uₙ -
        (negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ pₙ + convectionMatrix hmesh Φ w_u *ᵥ w_u_c by
        simp only [r]; abel, hmom]

/-- Velocity-velocity block `Φ^{(k)}` of `𝒜^{(k)}`. -/
noncomputable def nsStageBlockPhi (hmesh : IsConformingMesh Ω mesh σ Q) {k_u s : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (T : ButcherTableau s) (ν dt : ℝ)
    (w_k : Fin s → ConformingVecFE hmesh k_u) : Matrix (Fin s × I_u) (Fin s × I_u) ℝ :=
  Matrix.of fun (i, l) (j, m) ↦ (if i = j then velMassMatrix hmesh Φ l m else 0) +
    dt * T.matrix i j * linearizedVelOpMatrix hmesh Φ ν (w_k i) l m

/-- Upper-right velocity-pressure block `Ψ_1 = Δt A_RK ⊗ Bᵀ`. -/
noncomputable def nsPsiOne (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (dt : ℝ) : Matrix (Fin s × I_u) (Fin s × I_p) ℝ :=
  (dt • T.matrix) ⊗ₖ (negDivMatrix hmesh Φ Ψ)ᵀ

/-- Lower-left pressure-velocity block `Ψ_2 = Δt A_RK ⊗ B`. -/
noncomputable def nsPsiTwo (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ}
    (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (dt : ℝ) : Matrix (Fin s × I_p) (Fin s × I_u) ℝ :=
  (dt • T.matrix) ⊗ₖ negDivMatrix hmesh Φ Ψ

/-- Coupled all-at-once Runge--Kutta Navier--Stokes saddle-point matrix `𝒜^{(k)}`. -/
noncomputable def nsStageSaddleMatrix {s : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {k_u k_p : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u) (Ψ : I_p → ConformingScalarFE hmesh k_p)
    (T : ButcherTableau s) (ν dt : ℝ) (w_k : Fin s → ConformingVecFE hmesh k_u) :
    Matrix ((Fin s × I_u) ⊕ (Fin s × I_p)) ((Fin s × I_u) ⊕ (Fin s × I_p)) ℝ :=
  Matrix.fromBlocks (nsStageBlockPhi hmesh Φ T ν dt w_k) (nsPsiOne hmesh Φ Ψ T dt)
    (nsPsiTwo hmesh Φ Ψ T dt) 0

private lemma kronecker_smul_mulVec {α β : Type*} [Fintype β] {s : ℕ}
    (T : ButcherTableau s) (dt : ℝ) (M : Matrix α β ℝ) (Y : Fin s → β → ℝ) (i : Fin s) (l : α) :
    (((dt • T.matrix) ⊗ₖ M) *ᵥ Function.uncurry Y) (i, l) =
      (dt • ∑ j : Fin s, T.matrix i j • (M *ᵥ Y j)) l := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Function.uncurry_apply_pair,
    Pi.smul_apply, Finset.sum_apply, Finset.mul_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exact equivalence between `𝒜^{(k)} Y^{(k+1)} = b` and
`IsLinearizedNSStage`. -/
theorem nsStageSaddleMatrix_mulVec_iff_isLinearizedNSStage [Fintype I_u] [Fintype I_p]
    (hmesh : IsConformingMesh Ω mesh σ Q) {k_u k_p s : ℕ} (Φ : I_u → ConformingVecFE hmesh k_u)
    (Ψ : I_p → ConformingScalarFE hmesh k_p) (T : ButcherTableau s) (ν dt : ℝ)
    (w_k : Fin s → ConformingVecFE hmesh k_u) (b_u : Fin s → I_u → ℝ) (b_p : Fin s → I_p → ℝ)
    (Y_u' : Fin s → I_u → ℝ) (Y_p' : Fin s → I_p → ℝ) :
    nsStageSaddleMatrix hmesh Φ Ψ T ν dt w_k *ᵥ
        Sum.elim (Function.uncurry Y_u') (Function.uncurry Y_p') =
      Sum.elim (Function.uncurry b_u) (Function.uncurry b_p) ↔
      IsLinearizedNSStage hmesh Φ Ψ T ν dt w_k b_u b_p Y_u' Y_p' := by
  rw [nsStageSaddleMatrix, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  change (nsStageBlockPhi hmesh Φ T ν dt w_k *ᵥ Function.uncurry Y_u' +
      nsPsiOne hmesh Φ Ψ T dt *ᵥ Function.uncurry Y_p') ⊕ᵥ
      (nsPsiTwo hmesh Φ Ψ T dt *ᵥ Function.uncurry Y_u') = _ ↔ _
  have hphi : ∀ (i : Fin s) (l : I_u),
      (nsStageBlockPhi hmesh Φ T ν dt w_k *ᵥ Function.uncurry Y_u') (i, l) =
      (velMassMatrix hmesh Φ *ᵥ Y_u' i + dt • ∑ j : Fin s,
        T.matrix i j • (linearizedVelOpMatrix hmesh Φ ν (w_k i) *ᵥ Y_u' j)) l := fun i l ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [nsStageBlockPhi, Matrix.of_apply, Function.uncurry_apply_pair, add_mul,
      Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin s, ∑ m : I_u, (if i = j then velMassMatrix hmesh Φ l m else 0) *
        Y_u' j m) = (velMassMatrix hmesh Φ *ᵥ Y_u' i) l := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.mulVec, dotProduct]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hoff : (∑ j : Fin s, ∑ m : I_u, dt * T.matrix i j *
        linearizedVelOpMatrix hmesh Φ ν (w_k i) l m * Y_u' j m) = (dt • ∑ j : Fin s,
        T.matrix i j • (linearizedVelOpMatrix hmesh Φ ν (w_k i) *ᵥ Y_u' j)) l := by
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Matrix.mulVec,
        dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiag, hoff]; rfl
  have hpsi1 : ∀ (i : Fin s) (l : I_u),
      (nsPsiOne hmesh Φ Ψ T dt *ᵥ Function.uncurry Y_p') (i, l) =
      (dt • ∑ j : Fin s, T.matrix i j • ((negDivMatrix hmesh Φ Ψ)ᵀ *ᵥ Y_p' j)) l :=
    kronecker_smul_mulVec T dt (negDivMatrix hmesh Φ Ψ)ᵀ Y_p'
  have hpsi2 : ∀ (i : Fin s) (l : I_p),
      (nsPsiTwo hmesh Φ Ψ T dt *ᵥ Function.uncurry Y_u') (i, l) =
      (dt • ∑ j : Fin s, T.matrix i j • (negDivMatrix hmesh Φ Ψ *ᵥ Y_u' j)) l :=
    kronecker_smul_mulVec T dt (negDivMatrix hmesh Φ Ψ) Y_u'
  rw [isLinearizedNSStage_iff]; constructor
  · intro h i; refine ⟨funext fun l ↦ ?_, funext fun l ↦ ?_⟩
    · have hl := congrFun h (Sum.inl (i, l))
      simp only [Sum.elim_inl, Pi.add_apply, Function.uncurry_apply_pair, hphi, hpsi1] at hl
      simpa only [Pi.add_apply, add_assoc] using hl
    · simpa only [Sum.elim_inr, Function.uncurry_apply_pair, hpsi2] using
        congrFun h (Sum.inr (i, l))
  · intro h; ext z; rcases z with ⟨i, l⟩ | ⟨i, l⟩
    · simp only [Sum.elim_inl, Pi.add_apply, Function.uncurry_apply_pair, hphi, hpsi1]
      simpa only [Pi.add_apply, add_assoc] using congrFun (h i).1 l
    · simpa only [Sum.elim_inr, Function.uncurry_apply_pair, hpsi2] using congrFun (h i).2 l

end GalerkinAndSaddle

/-! ### 4. Consistent Initial Pressure Poisson Equation -/

section ConsistentInitialPPE

/-- Strong consistent initial-condition predicate for the incompressible Navier--Stokes equations:
`u₀` has second-order coordinate partials, `p₀` has second-order coordinate partials, the
initial momentum forcing `f(·, t₀) + ν ∇² u₀ - u₀ · ∇ u₀` has first-order coordinate partials,
`u₀` is solenoidal, and `p₀` solves `-∇² p₀ = -∇ · (f(·, t₀) + ν ∇² u₀ - u₀ · ∇ u₀)` on `Ω`. -/
def IsConsistentNSInitialCondition {d : ℕ} (Ω : Set Euc[d]) (ν t₀ : ℝ)
    (f : Euc[d] → ℝ → Euc[d]) (u₀ : Euc[d] → Euc[d]) (p₀ : Euc[d] → ℝ) : Prop :=
  (∀ x ∈ Ω, HasSecondVecPartialsAt u₀ x ∧ HasSecondScalarPartialsAt p₀ x ∧
    HasVecPartialsAt (fun y ↦ f y t₀ + ν • laplacianVecD u₀ y - convectiveD u₀ u₀ y) x) ∧
  (∀ x ∈ Ω, divD u₀ x = 0) ∧ (∀ x ∈ Ω, -laplacianScalarD p₀ x =
    -divD (fun y ↦ f y t₀ + ν • laplacianVecD u₀ y - convectiveD u₀ u₀ y) x)

@[simp, grind =]
theorem isConsistentNSInitialCondition_iff {d : ℕ} (Ω : Set Euc[d]) (ν t₀ : ℝ)
    (f : Euc[d] → ℝ → Euc[d]) (u₀ : Euc[d] → Euc[d]) (p₀ : Euc[d] → ℝ) :
    IsConsistentNSInitialCondition Ω ν t₀ f u₀ p₀ ↔
      (∀ x ∈ Ω, HasSecondVecPartialsAt u₀ x ∧ HasSecondScalarPartialsAt p₀ x ∧
        HasVecPartialsAt (fun y ↦ f y t₀ + ν • laplacianVecD u₀ y - convectiveD u₀ u₀ y) x) ∧
      (∀ x ∈ Ω, divD u₀ x = 0) ∧ (∀ x ∈ Ω, -laplacianScalarD p₀ x =
        -divD (fun y ↦ f y t₀ + ν • laplacianVecD u₀ y - convectiveD u₀ u₀ y) x) := Iff.rfl

/-- **Unique solvability of the weak consistent-initial pressure Poisson equation** in
`zeroMeanScalarSubmodule` on a connected conforming mesh domain for any initial momentum field
`F₀ ∈ L²(Ω)^d`. -/
theorem existsUnique_weakInitialPressurePPE {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hconn : IsPreconnected Ω) (k_p : ℕ) (F₀ : Lp Euc[d] 2 (volume.restrict Ω)) :
    ∃! p₀ : zeroMeanScalarSubmodule hmesh k_p, ∀ q : ConformingScalarFE hmesh k_p,
      pressureGradInner hmesh k_p p₀ q = forceGradForm hmesh k_p F₀ q := by
  simpa using existsUnique_zeroMeanPressure_of_annihilates_const hmesh hconn (ψ := 1) one_ne_zero
    (forceGradForm hmesh k_p F₀) fun c q hq ↦ by
      have hq0 := (pressureGradNormSq_eq_zero_iff_const hmesh hconn q).mpr ⟨c, hq⟩
      let g := piecewiseGrad (ConformingFE.toSubmoduleLM q)
      have hmem := memLp_piecewiseGrad hmesh (ConformingFE.toSubmoduleLM q)
      have hn0 : ‖hmem.toLp g‖ = 0 := by
        rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, L2.inner_def, ← hq0,
          pressureGradNormSq_def, pressureGradInner_def]
        refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with x hx
        exact congrArg (fun z ↦ ⟪z, z⟫) hx
      have hinner : |forceGradForm hmesh k_p F₀ q| ≤ ‖hmem.toLp g‖ * ‖F₀‖ := by
        rw [forceGradForm_def]
        have heq : ∫ x in Ω, ⟪(F₀ : Euc[d] → Euc[d]) x, q.grad x⟫ = ⟪hmem.toLp g, F₀⟫ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hmem.coeFn_toLp] with x hx
          rw [real_inner_comm ((F₀ : Euc[d] → Euc[d]) x) _, hx]; rfl
        exact heq ▸ abs_real_inner_le_norm _ _
      rw [hn0, zero_mul] at hinner; exact abs_nonpos_iff.mp hinner

end ConsistentInitialPPE

end Papers.arxiv_2506_04451
