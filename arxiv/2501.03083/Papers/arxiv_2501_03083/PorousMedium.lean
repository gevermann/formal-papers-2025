module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Chemin, Jonathan Lambrechts,
   Nicolas Moës, Jean-François Remacle, "Solving the Porous Medium Equation with the eXtreme
   Mesh deformation approach (X-Mesh)", arXiv:2501.03083, https://arxiv.org/abs/2501.03083v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, "Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)", arXiv:2501.03083
(2025-01-06), https://arxiv.org/abs/2501.03083v1. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_03083/README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Porous Medium Equation: Classical Formulations, Domain Partition, Mass Conservation,
Interface Velocity, and Finite-Element Convergence Rate

This module formalizes (under standard Lean axioms) the analytical foundations of Sections 1–2
of Alexandre Chemin, Jonathan Lambrechts, Nicolas Moës, and Jean-François Remacle, *Solving the
Porous Medium Equation with the eXtreme Mesh deformation approach (X-Mesh)* (`arXiv:2501.03083v1`).

## Main declarations

* Formulations (`eq:PME`, `eq:PMEINIT`, `eq:posPME`, `eq:initSol`, `eq:posPME2`): `pmeFlux`,
  `pmeSignedFlux`, `IsPMEInitialCondition`, `IsPMESolution`, `IsSignedPMESolution`,
  `IsPMESolution1D`, `IsSignedPMESolution1D`, `isPMESolution_iff_isSignedPMESolution_and_nonneg`,
  `isPMESolution1D_iff_isSignedPMESolution1D_and_nonneg`, `divVec_pmeSignedFlux_zero`,
  `divVec_pmeFlux_zero`.
* Domain partition (`fig:defPQ`): `pmePhase`, `pmeInterface`, `pmeEmptyRegion`,
  `disjoint_pmePhase_pmeEmptyRegion`, `isOpen_pmePhase`, `isOpen_pmeEmptyRegion`,
  `eq_zero_of_mem_pmeInterface`, `eq_zero_of_mem_pmeEmptyRegion`,
  `subset_pmePhase_union_pmeInterface_union_pmeEmptyRegion`.
* Mass conservation (Section 2.1): `mass_conserved_of_isSignedPMESolution`,
  `mass_conserved_of_isPMESolution`, `mass_conserved_signed_1d`, `mass_conserved_1d`.
* Interface velocity & waiting time (`eq:intVelocity`): `pmePressure`, `darcyVelocity`,
  `gradient_pmePressure`, `tendsto_darcyVelocity_nhdsWithin_zero`,
  `waitingTime_darcyVelocity_tendsto_zero`, `waitingTime_of_continuousAt_gradient_rpow`.
* Ebmeyer FEM convergence rate (`eq:convRate`): `ebmeyerConvergenceRate`,
  `ebmeyerTimeStepExponent`, `ebmeyerConvergenceRate_eq_mul`, `strictAntiOn_ebmeyerConvergenceRate`,
  `ebmeyerConvergenceRate_mem_Ioo`, `ebmeyerConvergenceRate_zero`,
  `tendsto_ebmeyerConvergenceRate_nhdsWithin`, `tendsto_ebmeyerConvergenceRate_atTop`.
* Non-vacuity witnesses: `quadraticBubbleInit`, `pmePhase_quadraticBubbleInit`,
  `pmeInterface_quadraticBubbleInit`, `pmeEmptyRegion_quadraticBubbleInit`,
  `tendsto_darcyVelocity_quadraticBubbleInit`, `isPMESolution1D_const`,
  `isPMESolution1D_heatCosine`, `exists_smoothBall_isPMESolution_mass_conserved`.

## Source correspondence

* Section 1 (`eq:PME`, `eq:PMEINIT`, `eq:posPME`) and Section 2 (`sec:PME`, `eq:initSol`,
  `eq:posPME2`): `IsPMEInitialCondition`, `IsPMESolution`, `IsSignedPMESolution`,
  `IsPMESolution1D`, `IsSignedPMESolution1D`, `isPMESolution_iff_isSignedPMESolution_and_nonneg`,
  `isPMESolution1D_iff_isSignedPMESolution1D_and_nonneg`, `divVec_const_smul_gradient`,
  `divVec_pmeSignedFlux_zero`, `divVec_pmeFlux_zero`.
* Section 2 (`fig:defPQ`): `pmePhase`, `pmeInterface`, `pmeEmptyRegion`,
  `disjoint_pmePhase_pmeEmptyRegion`, `pmeEmptyRegion_subset_nonpos`, `isOpen_pmePhase`,
  `pmeInterface_inter_pmePhase_eq_empty`, `isOpen_preimage_val_pmeEmptyRegion`,
  `isOpen_pmeEmptyRegion`, `eq_zero_of_mem_pmeInterface`, `eq_zero_of_mem_pmeEmptyRegion`,
  `subset_pmePhase_union_pmeInterface_union_pmeEmptyRegion`.
* Section 2.1 (Mass Conservation): `mass_conserved_of_isSignedPMESolution`,
  `mass_conserved_of_isPMESolution`, `mass_conserved_signed_1d`, `mass_conserved_1d`.
* Section 2.2 (`eq:intVelocity`): `pmePressure`, `darcyVelocity`, `gradient_pmePressure`,
  `tendsto_darcyVelocity_nhdsWithin_zero`, `waitingTime_darcyVelocity_tendsto_zero`,
  `waitingTime_of_continuousAt_gradient_rpow`.
* Section 2.4 (`eq:convRate`): `ebmeyerConvergenceRate`, `ebmeyerTimeStepExponent`,
  `ebmeyerConvergenceRate_eq_mul`, `strictAntiOn_ebmeyerConvergenceRate`,
  `ebmeyerConvergenceRate_mem_Ioo`, `ebmeyerConvergenceRate_zero`,
  `tendsto_ebmeyerConvergenceRate_nhdsWithin`, `tendsto_ebmeyerConvergenceRate_atTop`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2501_03083

/-! ### Section 1 & Section 2: Classical PME and Signed PME Formulations -/

section Formulations

variable {d : ℕ}

private lemma divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hFG : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ), hFG.fderiv_eq]

/-- Nonlinear porous-medium diffusive flux `(κ * v(x)^m) • ∇v(x)` on `ℝᵈ`. -/
def pmeFlux (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (κ * v x ^ m) • gradient v x

/-- Definitional unfolding of `pmeFlux`. -/
theorem pmeFlux_def (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pmeFlux κ m v x = (κ * v x ^ m) • gradient v x := rfl

/-- Coordinate evaluation of `pmeFlux`. -/
@[simp, grind =]
theorem pmeFlux_apply (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pmeFlux κ m v x i = (κ * v x ^ m) * gradient v x i := rfl

/-- Signed porous-medium diffusive flux `(κ * |v(x)|^m) • ∇v(x)` on `ℝᵈ`, extending the diffusivity
to arbitrary real values of `v(x)`. -/
def pmeSignedFlux (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (κ * |v x| ^ m) • gradient v x

/-- Definitional unfolding of `pmeSignedFlux`. -/
theorem pmeSignedFlux_def (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pmeSignedFlux κ m v x = (κ * |v x| ^ m) • gradient v x := rfl

/-- Coordinate evaluation of `pmeSignedFlux`. -/
@[simp, grind =]
theorem pmeSignedFlux_apply (κ m : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pmeSignedFlux κ m v x i = (κ * |v x| ^ m) * gradient v x i := rfl

/-- When `0 ≤ v x`, the signed porous-medium flux coincides with `pmeFlux`. -/
theorem pmeSignedFlux_of_nonneg (κ m : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : 0 ≤ v x) :
    pmeSignedFlux κ m v x = pmeFlux κ m v x := by
  rw [pmeSignedFlux_def, pmeFlux_def, abs_of_nonneg hv]

/-- At `m = 0`, `|v x|^0 = 1` and the signed porous-medium flux reduces to the linear Fourier/Fick
flux `κ • ∇v(x)`. -/
@[simp, grind =]
theorem pmeSignedFlux_zero (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pmeSignedFlux κ 0 v x = κ • gradient v x := by
  simp [pmeSignedFlux_def]

/-- At `m = 0`, `v x ^ 0 = 1` and the porous-medium flux reduces to `κ • ∇v(x)`. -/
@[simp, grind =]
theorem pmeFlux_zero (κ : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pmeFlux κ 0 v x = κ • gradient v x := by
  simp [pmeFlux_def]

/-- Divergence of a constant scalar multiple `κ • ∇v` of the gradient of a `C²` function `v`
equals `κ` times the Euclidean Laplacian `Δv`. -/
theorem divVec_const_smul_gradient (κ : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    TauCeti.PDE.divVec (fun y ↦ κ • gradient v y) x = κ * Laplacian.laplacian v x := by
  have hgrad_diff : DifferentiableAt ℝ (gradient v) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffAt x
      (hv.fderiv_right (m := 1) (by norm_num))).differentiableAt (by simp)
  rw [TauCeti.PDE.divVec_smul_fun (differentiableAt_const κ) hgrad_diff,
    TauCeti.PDE.divVec_gradient_eq_laplacian hv]
  have hconst : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ κ) x = 0 := by
    simp [gradient]
  rw [hconst, inner_zero_left, zero_add]

/-- Linear heat-equation reduction at `m = 0` for the signed PME flux: for `v` of class `C²` at
`x`, `div(κ |v|^0 ∇v)(x) = κ Δv(x)`. -/
theorem divVec_pmeSignedFlux_zero (κ : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    TauCeti.PDE.divVec (pmeSignedFlux κ 0 v) x = κ * Laplacian.laplacian v x := by
  have hfn : pmeSignedFlux κ 0 v = fun y ↦ κ • gradient v y :=
    funext (pmeSignedFlux_zero κ v)
  rw [hfn]
  exact divVec_const_smul_gradient κ hv

/-- Linear heat-equation reduction at `m = 0` for the PME flux: for `v` of class `C²` at `x`,
`div(κ v^0 ∇v)(x) = κ Δv(x)`. -/
theorem divVec_pmeFlux_zero (κ : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hv : ContDiffAt ℝ 2 v x) :
    TauCeti.PDE.divVec (pmeFlux κ 0 v) x = κ * Laplacian.laplacian v x := by
  have hfn : pmeFlux κ 0 v = fun y ↦ κ • gradient v y :=
    funext (pmeFlux_zero κ v)
  rw [hfn]
  exact divVec_const_smul_gradient κ hv

/-- Admissible initial condition on a domain `Ω ⊆ ℝᵈ` with boundary-normal defining function `ρ`:
`u₀` is continuous and nonnegative on `Ω`, differentiable at every boundary point `x ∈ frontier Ω`,
and satisfies the homogeneous Neumann boundary condition `⟨∇u₀(x), ∇ρ(x)⟩ = 0` on `frontier Ω`. -/
def IsPMEInitialCondition (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u₀ Ω ∧
    (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
    (∀ x ∈ frontier Ω, DifferentiableAt ℝ u₀ x) ∧
    (∀ x ∈ frontier Ω, ⟪gradient u₀ x, gradient ρ x⟫_ℝ = 0)

/-- Definitional unfolding of `IsPMEInitialCondition`. -/
theorem isPMEInitialCondition_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPMEInitialCondition Ω ρ u₀ =
      (ContinuousOn u₀ Ω ∧
        (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
        (∀ x ∈ frontier Ω, DifferentiableAt ℝ u₀ x) ∧
        (∀ x ∈ frontier Ω, ⟪gradient u₀ x, gradient ρ x⟫_ℝ = 0)) := rfl

/-- Equivalence characterization of `IsPMEInitialCondition`. -/
@[simp, grind =]
theorem isPMEInitialCondition_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPMEInitialCondition Ω ρ u₀ ↔
      ContinuousOn u₀ Ω ∧
        (∀ x ∈ Ω, 0 ≤ u₀ x) ∧
        (∀ x ∈ frontier Ω, DifferentiableAt ℝ u₀ x) ∧
        (∀ x ∈ frontier Ω, ⟪gradient u₀ x, gradient ρ x⟫_ℝ = 0) := Iff.rfl

/-- Classical solution of the porous medium equation `∂_t u = ∇ · (κ u^m ∇u)` on `Ω × [t₀, T]`
with `t₀ < T`, nonnegativity `0 ≤ u`, initial data `u(·, t₀) = u₀` on `Ω`, and homogeneous Neumann
boundary condition `⟨∇u(x, t), ∇ρ(x)⟩ = 0` on `frontier Ω × [t₀, T]`. -/
def IsPMESolution (κ m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  t₀ < T ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun y ↦ (κ * u y t ^ m) • gradient (fun z ↦ u z t) y) x) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (u x)
        (TauCeti.PDE.divVec (fun y ↦ (κ * u y t ^ m) • gradient (fun z ↦ u z t) y) x)
        (Icc t₀ T) t) ∧
    (∀ x ∈ Ω, u x t₀ = u₀ x) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, ⟪gradient (fun z ↦ u z t) x, gradient ρ x⟫_ℝ = 0) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, 0 ≤ u x t)

/-- Definitional unfolding of `IsPMESolution`. -/
theorem isPMESolution_def (κ m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsPMESolution κ m Ω ρ t₀ T u₀ u =
      (t₀ < T ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          DifferentiableAt ℝ (fun y ↦ (κ * u y t ^ m) • gradient (fun z ↦ u z t) y) x) ∧
        (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (u x)
            (TauCeti.PDE.divVec (fun y ↦ (κ * u y t ^ m) • gradient (fun z ↦ u z t) y) x)
            (Icc t₀ T) t) ∧
        (∀ x ∈ Ω, u x t₀ = u₀ x) ∧
        (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, ⟪gradient (fun z ↦ u z t) x, gradient ρ x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, 0 ≤ u x t)) := rfl

/-- Classical solution of the signed porous medium equation `∂_t u = ∇ · (κ |u|^m ∇u)` on
`Ω × [t₀, T]` with `t₀ < T`, initial data `u(·, t₀) = u₀` on `Ω`, and homogeneous Neumann boundary
condition `⟨∇u(x, t), ∇ρ(x)⟩ = 0` on `frontier Ω × [t₀, T]`, without imposing nonnegativity. -/
def IsSignedPMESolution (κ m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  t₀ < T ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun y ↦ (κ * |u y t| ^ m) • gradient (fun z ↦ u z t) y) x) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (u x)
        (TauCeti.PDE.divVec (fun y ↦ (κ * |u y t| ^ m) • gradient (fun z ↦ u z t) y) x)
        (Icc t₀ T) t) ∧
    (∀ x ∈ Ω, u x t₀ = u₀ x) ∧
    (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, ⟪gradient (fun z ↦ u z t) x, gradient ρ x⟫_ℝ = 0)

/-- Definitional unfolding of `IsSignedPMESolution`. -/
theorem isSignedPMESolution_def (κ m : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsSignedPMESolution κ m Ω ρ t₀ T u₀ u =
      (t₀ < T ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          DifferentiableAt ℝ (fun y ↦ (κ * |u y t| ^ m) • gradient (fun z ↦ u z t) y) x) ∧
        (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ω, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (u x)
            (TauCeti.PDE.divVec (fun y ↦ (κ * |u y t| ^ m) • gradient (fun z ↦ u z t) y) x)
            (Icc t₀ T) t) ∧
        (∀ x ∈ Ω, u x t₀ = u₀ x) ∧
        (∀ x ∈ frontier Ω, ∀ t ∈ Icc t₀ T, ⟪gradient (fun z ↦ u z t) x, gradient ρ x⟫_ℝ = 0)) :=
  rfl

/-- On any open domain `Ω ⊆ ℝᵈ`, solving the classical porous medium equation on `Ω × [t₀, T]` is
equivalent to solving the signed porous medium equation while maintaining nonnegativity
`0 ≤ u(x, t)` throughout `Ω × [t₀, T]`. -/
theorem isPMESolution_iff_isSignedPMESolution_and_nonneg (κ m : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ T : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsPMESolution κ m Ω ρ t₀ T u₀ u ↔
      IsSignedPMESolution κ m Ω ρ t₀ T u₀ u ∧ ∀ x ∈ Ω, ∀ t ∈ Icc t₀ T, 0 ≤ u x t := by
  have hflux_ev : ∀ {x t}, x ∈ Ω → t ∈ Icc t₀ T →
      (∀ y ∈ Ω, ∀ s ∈ Icc t₀ T, 0 ≤ u y s) →
      (fun y ↦ (κ * |u y t| ^ m) • gradient (fun z ↦ u z t) y) =ᶠ[𝓝 x]
        fun y ↦ (κ * u y t ^ m) • gradient (fun z ↦ u z t) y := by
    intro x t hx ht hnn
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp [abs_of_nonneg (hnn y hy t ht)]
  constructor
  · rintro ⟨ht₀T, hdu, hdflux, hdfr, hpde, hinit, hbc, hnn⟩
    refine ⟨⟨ht₀T, hdu, ?_, hdfr, ?_, hinit, hbc⟩, hnn⟩
    · intro x hx t ht
      exact (hflux_ev hx ht hnn).differentiableAt_iff.mpr (hdflux x hx t ht)
    · intro x hx t ht
      rw [divVec_congr_eventuallyEq (hflux_ev hx ht hnn)]
      exact hpde x hx t ht
  · rintro ⟨⟨ht₀T, hdu, hdflux, hdfr, hpde, hinit, hbc⟩, hnn⟩
    refine ⟨ht₀T, hdu, ?_, hdfr, ?_, hinit, hbc, hnn⟩
    · intro x hx t ht
      exact (hflux_ev hx ht hnn).differentiableAt_iff.mp (hdflux x hx t ht)
    · intro x hx t ht
      rw [← divVec_congr_eventuallyEq (hflux_ev hx ht hnn)]
      exact hpde x hx t ht

/-- If `u` solves the porous medium equation on `Ω × [t₀, T]` and `u(·, t₀)` coincides globally
with a continuous profile `u₀`, then `u₀` satisfies `IsPMEInitialCondition Ω ρ u₀`. -/
theorem isPMEInitialCondition_of_isPMESolution {κ m : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ} {t₀ T : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsPMESolution κ m Ω ρ t₀ T u₀ u) (hu₀_eq : ∀ x, u x t₀ = u₀ x)
    (hu₀_cont : ContinuousOn u₀ Ω) :
    IsPMEInitialCondition Ω ρ u₀ := by
  rcases hsol with ⟨ht₀T, -, -, hdfr, -, -, hbc, hnn⟩
  have ht₀ : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T.le
  have hfun : (fun z ↦ u z t₀) = u₀ := funext hu₀_eq
  refine ⟨hu₀_cont, fun x hx ↦ hu₀_eq x ▸ hnn x hx t₀ ht₀, ?_, ?_⟩
  · intro x hx
    simpa only [hfun] using hdfr x hx t₀ ht₀
  · intro x hx
    simpa only [hfun] using hbc x hx t₀ ht₀

/-- Classical one-dimensional solution of the porous medium equation
`∂_t u = ∂_x (κ u^m ∂_x u)` on `(a, b) × [t₀, T]` (`a < b`, `t₀ < T`) with spatial differentiability
on `[a, b]`, nonnegativity `0 ≤ u` on `(a, b) × [t₀, T]`, initial condition `u(·, t₀) = u₀` on
`(a, b)`, and homogeneous Neumann boundary conditions `∂_x u(a, t) = ∂_x u(b, t) = 0`. -/
def IsPMESolution1D (κ m a b t₀ T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  a < b ∧ t₀ < T ∧
    (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun y ↦ κ * u y t ^ m * deriv (fun z ↦ u z t) y) x) ∧
    (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (u x)
        (deriv (fun y ↦ κ * u y t ^ m * deriv (fun z ↦ u z t) y) x) (Icc t₀ T) t) ∧
    (∀ x ∈ Ioo a b, u x t₀ = u₀ x) ∧
    (∀ t ∈ Icc t₀ T, deriv (fun z ↦ u z t) a = 0 ∧ deriv (fun z ↦ u z t) b = 0) ∧
    (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T, 0 ≤ u x t)

/-- Definitional unfolding of `IsPMESolution1D`. -/
theorem isPMESolution1D_def (κ m a b t₀ T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsPMESolution1D κ m a b t₀ T u₀ u =
      (a < b ∧ t₀ < T ∧
        (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
          DifferentiableAt ℝ (fun y ↦ κ * u y t ^ m * deriv (fun z ↦ u z t) y) x) ∧
        (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (u x)
            (deriv (fun y ↦ κ * u y t ^ m * deriv (fun z ↦ u z t) y) x) (Icc t₀ T) t) ∧
        (∀ x ∈ Ioo a b, u x t₀ = u₀ x) ∧
        (∀ t ∈ Icc t₀ T, deriv (fun z ↦ u z t) a = 0 ∧ deriv (fun z ↦ u z t) b = 0) ∧
        (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T, 0 ≤ u x t)) := rfl

/-- Classical one-dimensional solution of the signed porous medium equation
`∂_t u = ∂_x (κ |u|^m ∂_x u)` on `(a, b) × [t₀, T]` (`a < b`, `t₀ < T`) with spatial
differentiability on `[a, b]`, initial condition `u(·, t₀) = u₀` on `(a, b)`, and homogeneous
Neumann boundary conditions `∂_x u(a, t) = ∂_x u(b, t) = 0`, without imposing nonnegativity. -/
def IsSignedPMESolution1D (κ m a b t₀ T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  a < b ∧ t₀ < T ∧
    (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
    (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
      DifferentiableAt ℝ (fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) x) ∧
    (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
      HasDerivWithinAt (u x)
        (deriv (fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) x) (Icc t₀ T) t) ∧
    (∀ x ∈ Ioo a b, u x t₀ = u₀ x) ∧
    (∀ t ∈ Icc t₀ T, deriv (fun z ↦ u z t) a = 0 ∧ deriv (fun z ↦ u z t) b = 0)

/-- Definitional unfolding of `IsSignedPMESolution1D`. -/
theorem isSignedPMESolution1D_def (κ m a b t₀ T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsSignedPMESolution1D κ m a b t₀ T u₀ u =
      (a < b ∧ t₀ < T ∧
        (∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ (fun z ↦ u z t) x) ∧
        (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
          DifferentiableAt ℝ (fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) x) ∧
        (∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T,
          HasDerivWithinAt (u x)
            (deriv (fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) x) (Icc t₀ T) t) ∧
        (∀ x ∈ Ioo a b, u x t₀ = u₀ x) ∧
        (∀ t ∈ Icc t₀ T, deriv (fun z ↦ u z t) a = 0 ∧ deriv (fun z ↦ u z t) b = 0)) := rfl

/-- Exact equivalence in 1D: `u` solves the porous medium equation on `(a, b) × [t₀, T]` if and
only if `u` solves the signed porous medium equation and remains nonnegative on
`(a, b) × [t₀, T]`. -/
theorem isPMESolution1D_iff_isSignedPMESolution1D_and_nonneg (κ m a b t₀ T : ℝ)
    (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsPMESolution1D κ m a b t₀ T u₀ u ↔
      IsSignedPMESolution1D κ m a b t₀ T u₀ u ∧ ∀ x ∈ Ioo a b, ∀ t ∈ Icc t₀ T, 0 ≤ u x t := by
  have hflux_ev : ∀ {x t}, x ∈ Ioo a b → t ∈ Icc t₀ T →
      (∀ y ∈ Ioo a b, ∀ s ∈ Icc t₀ T, 0 ≤ u y s) →
      (fun y ↦ κ * |u y t| ^ m * deriv (fun z ↦ u z t) y) =ᶠ[𝓝 x]
        fun y ↦ κ * u y t ^ m * deriv (fun z ↦ u z t) y := by
    intro x t hx ht hnn
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp [abs_of_nonneg (hnn y hy t ht)]
  constructor
  · rintro ⟨hab, ht₀T, hdu, hdflux, hpde, hinit, hbc, hnn⟩
    refine ⟨⟨hab, ht₀T, hdu, ?_, ?_, hinit, hbc⟩, hnn⟩
    · intro x hx t ht
      exact (hflux_ev hx ht hnn).differentiableAt_iff.mpr (hdflux x hx t ht)
    · intro x hx t ht
      rw [(hflux_ev hx ht hnn).deriv_eq]
      exact hpde x hx t ht
  · rintro ⟨⟨hab, ht₀T, hdu, hdflux, hpde, hinit, hbc⟩, hnn⟩
    refine ⟨hab, ht₀T, hdu, ?_, ?_, hinit, hbc, hnn⟩
    · intro x hx t ht
      exact (hflux_ev hx ht hnn).differentiableAt_iff.mp (hdflux x hx t ht)
    · intro x hx t ht
      rw [← (hflux_ev hx ht hnn).deriv_eq]
      exact hpde x hx t ht

end Formulations

/-! ### Section 2: Phase, Sharp Interface, and Empty Region Partition -/

section DomainPartition

section SetLevel

variable {E : Type*}

/-- The strictly positive phase `𝒫_u = {x ∈ Ω | 0 < u x}` of a profile `u` on `Ω`. -/
def pmePhase (Ω : Set E) (u : E → ℝ) : Set E :=
  {x ∈ Ω | 0 < u x}

/-- Definitional unfolding of `pmePhase`. -/
theorem pmePhase_def (Ω : Set E) (u : E → ℝ) :
    pmePhase Ω u = {x ∈ Ω | 0 < u x} := rfl

/-- Membership in `pmePhase Ω u` holds iff `x ∈ Ω` and `0 < u x`. -/
@[simp, grind =]
theorem mem_pmePhase_iff {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ pmePhase Ω u ↔ x ∈ Ω ∧ 0 < u x := Iff.rfl

/-- The positive phase `pmePhase Ω u` is contained in `Ω`. -/
theorem pmePhase_subset (Ω : Set E) (u : E → ℝ) : pmePhase Ω u ⊆ Ω :=
  fun _ hx ↦ hx.1

end SetLevel

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- The interface `Γ(u) = ∂𝒫_u` separating the positive phase from the exterior of `𝒫_u`. -/
def pmeInterface (Ω : Set E) (u : E → ℝ) : Set E :=
  frontier (pmePhase Ω u)

/-- Definitional unfolding of `pmeInterface`. -/
theorem pmeInterface_def (Ω : Set E) (u : E → ℝ) :
    pmeInterface Ω u = frontier (pmePhase Ω u) := rfl

/-- Membership in `pmeInterface Ω u` holds iff `x` lies in `frontier (pmePhase Ω u)`. -/
@[simp, grind =]
theorem mem_pmeInterface_iff {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ pmeInterface Ω u ↔ x ∈ frontier (pmePhase Ω u) := Iff.rfl

/-- The empty region `𝒬_u = Ω \ (𝒫_u ∪ Γ(u))` inside `Ω` outside both the phase and its
interface. -/
def pmeEmptyRegion (Ω : Set E) (u : E → ℝ) : Set E :=
  Ω \ (pmePhase Ω u ∪ pmeInterface Ω u)

/-- Definitional unfolding of `pmeEmptyRegion`. -/
theorem pmeEmptyRegion_def (Ω : Set E) (u : E → ℝ) :
    pmeEmptyRegion Ω u = Ω \ (pmePhase Ω u ∪ pmeInterface Ω u) := rfl

/-- Membership in `pmeEmptyRegion Ω u` holds iff `x ∈ Ω` and `x` lies in neither `pmePhase Ω u`
nor `pmeInterface Ω u`. -/
@[simp, grind =]
theorem mem_pmeEmptyRegion_iff {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ pmeEmptyRegion Ω u ↔ x ∈ Ω ∧ x ∉ pmePhase Ω u ∧ x ∉ pmeInterface Ω u := by
  simp [pmeEmptyRegion_def, not_or]

/-- Expresses `pmeEmptyRegion Ω u` as `Ω \ closure (pmePhase Ω u)`. -/
theorem pmeEmptyRegion_eq_diff_closure (Ω : Set E) (u : E → ℝ) :
    pmeEmptyRegion Ω u = Ω \ closure (pmePhase Ω u) := by
  rw [pmeEmptyRegion_def, pmeInterface_def, ← closure_eq_self_union_frontier]

/-- The positive phase and empty region are disjoint. -/
theorem disjoint_pmePhase_pmeEmptyRegion (Ω : Set E) (u : E → ℝ) :
    Disjoint (pmePhase Ω u) (pmeEmptyRegion Ω u) :=
  disjoint_left.mpr fun _ hxP hxQ ↦ (mem_pmeEmptyRegion_iff.mp hxQ).2.1 hxP

/-- The interface and empty region are disjoint. -/
theorem disjoint_pmeInterface_pmeEmptyRegion (Ω : Set E) (u : E → ℝ) :
    Disjoint (pmeInterface Ω u) (pmeEmptyRegion Ω u) :=
  disjoint_left.mpr fun _ hxI hxQ ↦ (mem_pmeEmptyRegion_iff.mp hxQ).2.2 hxI

/-- Every point of the empty region lies in `Ω` and satisfies `u x ≤ 0`. -/
theorem pmeEmptyRegion_subset_nonpos (Ω : Set E) (u : E → ℝ) :
    pmeEmptyRegion Ω u ⊆ {x ∈ Ω | u x ≤ 0} := by
  intro x hx
  rcases mem_pmeEmptyRegion_iff.mp hx with ⟨hxΩ, hxP, -⟩
  exact ⟨hxΩ, not_lt.mp fun hpos ↦ hxP ⟨hxΩ, hpos⟩⟩

/-- The domain `Ω` is covered by the union of the phase, interface, and empty region. -/
theorem subset_pmePhase_union_pmeInterface_union_pmeEmptyRegion (Ω : Set E) (u : E → ℝ) :
    Ω ⊆ pmePhase Ω u ∪ pmeInterface Ω u ∪ pmeEmptyRegion Ω u := by
  intro x hxΩ
  by_cases hxPI : x ∈ pmePhase Ω u ∪ pmeInterface Ω u
  · exact Or.inl hxPI
  · exact Or.inr ⟨hxΩ, hxPI⟩

/-- The empty region `pmeEmptyRegion Ω u` is open in the subspace topology on `Ω`. -/
theorem isOpen_preimage_val_pmeEmptyRegion (Ω : Set E) (u : E → ℝ) :
    IsOpen ((Subtype.val : Ω → E) ⁻¹' pmeEmptyRegion Ω u) := by
  have heq : (Subtype.val : Ω → E) ⁻¹' pmeEmptyRegion Ω u =
      (Subtype.val : Ω → E) ⁻¹' (closure (pmePhase Ω u))ᶜ := by
    ext ⟨x, hxΩ⟩
    simp [pmeEmptyRegion_eq_diff_closure]
  rw [heq]
  exact isClosed_closure.isOpen_compl.preimage continuous_subtype_val

/-- When `Ω` is open, `pmeEmptyRegion Ω u` is an open subset of `E`. -/
theorem isOpen_pmeEmptyRegion {Ω : Set E} (hΩ : IsOpen Ω) (u : E → ℝ) :
    IsOpen (pmeEmptyRegion Ω u) := by
  rw [pmeEmptyRegion_eq_diff_closure]
  exact hΩ.sdiff isClosed_closure

/-- When `Ω` is open and `u` is continuous on `Ω`, the positive phase `pmePhase Ω u` is open. -/
theorem isOpen_pmePhase {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContinuousOn u Ω) :
    IsOpen (pmePhase Ω u) := by
  have heq : pmePhase Ω u = Ω ∩ u ⁻¹' Ioi 0 := rfl
  rw [heq]
  exact hu.isOpen_inter_preimage hΩ isOpen_Ioi

/-- When `Ω` is open and `u` is continuous on `Ω`, the interface and positive phase have empty
intersection. -/
theorem pmeInterface_inter_pmePhase_eq_empty {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω) :
    pmeInterface Ω u ∩ pmePhase Ω u = ∅ := by
  rw [pmeInterface_def, (isOpen_pmePhase hΩ hu).frontier_eq]
  exact sdiff_inter_self

/-- When `Ω` is open and `u` is continuous and nonnegative on `Ω`, `u` vanishes at every interface
point lying in `Ω`. -/
theorem eq_zero_of_mem_pmeInterface {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu_cont : ContinuousOn u Ω) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    {x : E} (hx : x ∈ Ω ∩ pmeInterface Ω u) :
    u x = 0 := by
  rcases hx with ⟨hxΩ, hxI⟩
  have hge : 0 ≤ u x := hu_nonneg x hxΩ
  by_contra hne
  have hpos : 0 < u x := lt_of_le_of_ne hge (Ne.symm hne)
  have hxP : x ∈ pmePhase Ω u := ⟨hxΩ, hpos⟩
  have hx_empty : x ∈ (∅ : Set E) := by
    rw [← pmeInterface_inter_pmePhase_eq_empty hΩ hu_cont]
    exact ⟨hxI, hxP⟩
  exact hx_empty

/-- If `u` is nonnegative on `Ω`, then `u` vanishes identically on the empty region
`pmeEmptyRegion Ω u`. -/
theorem eq_zero_of_mem_pmeEmptyRegion {Ω : Set E} {u : E → ℝ}
    (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x) {x : E} (hx : x ∈ pmeEmptyRegion Ω u) :
    u x = 0 := by
  have hle := pmeEmptyRegion_subset_nonpos Ω u hx
  exact le_antisymm hle.2 (hu_nonneg x hle.1)

/-- Approach filter from `pmePhase Ω u₀` to any interface point `x₀ ∈ pmeInterface Ω u₀` is
non-trivial (`NeBot`), ensuring uniqueness of interface velocity limits. -/
theorem nhdsWithin_pmePhase_neBot_of_mem_pmeInterface {Ω : Set E} {u₀ : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ pmeInterface Ω u₀) :
    (𝓝[pmePhase Ω u₀] x₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp hx₀.1

end Topological

end DomainPartition

/-! ### Section 2.1: Mass Conservation under Homogeneous Neumann Boundary Conditions -/

section MassConservation

private lemma mass_conserved_smoothDomain_core {d : ℕ} (hn : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {t₀ T : ℝ} (ht₀T : t₀ < T)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpde : ∀ x ∈ Ω, ∀ s ∈ Icc t₀ T,
      HasDerivWithinAt (u x) (TauCeti.PDE.divVec (F s) x) (Icc t₀ T) s)
    (hinit : ∀ x ∈ Ω, u x t₀ = u₀ x)
    (hbc_F : ∀ x ∈ frontier Ω, ∀ s ∈ Icc t₀ T, ⟪F s x, gradient ρ x⟫_ℝ = 0)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (hflux_cd : ∀ s ∈ Icc t₀ T, ContDiff ℝ 1 (F s))
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    ∫ x in Ω, u x t = ∫ x in Ω, u₀ x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdiv_zero : ∀ s ∈ Icc t₀ T, ∫ x in Ω, TauCeti.PDE.divVec (F s) x = 0 := by
    intro s hs
    rw [TauCeti.PDE.gaussGreen_smoothDomain hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm (hflux_cd s hs)]
    have hsurf : ∫ x, ⟪F s x, gradient ρ x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure Ω) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
      exact hbc_F x hx s hs
    rw [hsurf, neg_zero]
  let f₁ : ℝ × E → ℝ := fun q ↦ derivWithin (u q.2) (Icc t₀ T) q.1
  have hf₁_cont : ContinuousOn f₁ (Icc t₀ T ×ˢ closure Ω) :=
    ht_cont.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
  have hf₁_int_big : IntegrableOn f₁ (Icc t₀ T ×ˢ closure Ω) (volume.prod volume) :=
    hf₁_cont.integrableOn_compact (isCompact_Icc.prod hΩ.isCompact_closure)
  have hsub : uIoc t₀ t ×ˢ Ω ⊆ Icc t₀ T ×ˢ closure Ω := by
    rw [uIoc_of_le ht.1]
    exact prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) subset_closure
  have hf₁_int : Integrable f₁ ((volume.restrict (uIoc t₀ t)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    exact hf₁_int_big.mono_set hsub
  have hF_prod_int : Integrable (Function.uncurry fun s x ↦ TauCeti.PDE.divVec (F s) x)
      ((volume.restrict (uIoc t₀ t)).prod (volume.restrict Ω)) := by
    refine hf₁_int.congr ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod hΩ.isOpen.measurableSet)] with q hq
    have hqs : q.1 ∈ Icc t₀ T := by
      rw [uIoc_of_le ht.1] at hq
      exact ⟨hq.1.1.le, hq.1.2.trans ht.2⟩
    exact (hpde q.2 hq.2 q.1 hqs).derivWithin (uniqueDiffOn_Icc ht₀T q.1 hqs)
  have hswap := intervalIntegral_integral_swap hF_prod_int
  have hlhs : (∫ s in t₀..t, ∫ x in Ω, TauCeti.PDE.divVec (F s) x) = 0 := by
    have hcongr : EqOn (fun s ↦ ∫ x in Ω, TauCeti.PDE.divVec (F s) x) (fun _ ↦ 0)
        (uIcc t₀ t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hdiv_zero s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hftc_x : ∀ x ∈ Ω,
      (∫ s in t₀..t, TauCeti.PDE.divVec (F s) x) = u x t - u₀ x := by
    intro x hx
    have hcont_t : ContinuousOn (u x) (Icc t₀ t) :=
      hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
        ⟨subset_closure hx, hs.1, hs.2.trans ht.2⟩
    have hderiv_t : ∀ s ∈ Ioo t₀ t, HasDerivAt (u x) (TauCeti.PDE.divVec (F s) x) s := by
      intro s hs
      have hsT : s ∈ Icc t₀ T := ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩
      exact (hpde x hx s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hint_t : IntervalIntegrable (fun s ↦ TauCeti.PDE.divVec (F s) x) volume t₀ t := by
      have hf₁_x_cont : ContinuousOn (fun s ↦ derivWithin (u x) (Icc t₀ T) s) (Icc t₀ t) :=
        ht_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
          ⟨subset_closure hx, hs.1, hs.2.trans ht.2⟩
      refine (hf₁_x_cont.intervalIntegrable_of_Icc ht.1).congr ?_
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
      exact (hpde x hx s hsT).derivWithin (uniqueDiffOn_Icc ht₀T s hsT)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_t hderiv_t hint_t,
      hinit x hx]
  have hrhs : (∫ x in Ω, ∫ s in t₀..t, TauCeti.PDE.divVec (F s) x) =
      ∫ x in Ω, (u x t - u₀ x) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet hftc_x
  rw [hlhs, hrhs] at hswap
  have hut_int : IntegrableOn (fun x ↦ u x t) Ω :=
    ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, ht⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T.le
  have hut₀_int : IntegrableOn (fun x ↦ u x t₀) Ω :=
    ((hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, ht₀_mem⟩).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hu₀_int : IntegrableOn u₀ Ω :=
    hut₀_int.congr_fun hinit hΩ.isOpen.measurableSet
  rw [integral_sub hut_int hu₀_int] at hswap
  linarith

/-- Mass conservation for classical solutions of the signed porous medium equation on a smooth
bounded domain `Ω ⊆ ℝᵈ` (`d ≥ 2`) with smooth defining function `ρ` and homogeneous Neumann
boundary conditions. -/
theorem mass_conserved_of_isSignedPMESolution {d : ℕ} (hn : 2 ≤ d)
    {κ m : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {t₀ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsSignedPMESolution κ m Ω ρ t₀ T u₀ u)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (hflux_cd : ∀ s ∈ Icc t₀ T, ContDiff ℝ 1 (pmeSignedFlux κ m (fun z ↦ u z s))) :
    ∀ t ∈ Icc t₀ T, ∫ x in Ω, u x t = ∫ x in Ω, u₀ x := by
  rcases hsol with ⟨ht₀T, -, -, -, hpde, hinit, hbc⟩
  intro t ht
  refine mass_conserved_smoothDomain_core hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm ht₀T
    (F := fun s ↦ pmeSignedFlux κ m (fun z ↦ u z s)) hpde hinit ?_ hu_cont ht_cont hflux_cd ht
  intro x hx s hs
  rw [pmeSignedFlux_def, real_inner_smul_left, hbc x hx s hs, mul_zero]

/-- Mass conservation for classical solutions of the porous medium equation on a smooth bounded
domain `Ω ⊆ ℝᵈ` (`d ≥ 2`) with smooth defining function `ρ` and homogeneous Neumann boundary
conditions: `∫_Ω u(x, t) dx = ∫_Ω u₀(x) dx` for every `t ∈ [t₀, T]`. -/
theorem mass_conserved_of_isPMESolution {d : ℕ} (hn : 2 ≤ d)
    {κ m : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {t₀ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hsol : IsPMESolution κ m Ω ρ t₀ T u₀ u)
    (hu_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (closure Ω ×ˢ Icc t₀ T))
    (hflux_cd : ∀ s ∈ Icc t₀ T, ContDiff ℝ 1 (pmeFlux κ m (fun z ↦ u z s))) :
    ∀ t ∈ Icc t₀ T, ∫ x in Ω, u x t = ∫ x in Ω, u₀ x := by
  rcases hsol with ⟨ht₀T, -, -, -, hpde, hinit, hbc, -⟩
  intro t ht
  refine mass_conserved_smoothDomain_core hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm ht₀T
    (F := fun s ↦ pmeFlux κ m (fun z ↦ u z s)) hpde hinit ?_ hu_cont ht_cont hflux_cd ht
  intro x hx s hs
  rw [pmeFlux_def, real_inner_smul_left, hbc x hx s hs, mul_zero]

private lemma mass_conserved_1d_core {a b t₀ T : ℝ} (hab : a < b) (ht₀T : t₀ < T)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hdflux : ∀ x ∈ Ioo a b, ∀ s ∈ Icc t₀ T, DifferentiableAt ℝ (F s) x)
    (hpde : ∀ x ∈ Ioo a b, ∀ s ∈ Icc t₀ T, HasDerivWithinAt (u x) (deriv (F s) x) (Icc t₀ T) s)
    (hinit : ∀ x ∈ Ioo a b, u x t₀ = u₀ x)
    (hbc_F : ∀ s ∈ Icc t₀ T, F s a = 0 ∧ F s b = 0)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (Icc a b ×ˢ Icc t₀ T))
    (hflux_cont : ∀ s ∈ Icc t₀ T, ContinuousOn (F s) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∫ x in a..b, u x t) = ∫ x in a..b, u₀ x := by
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ derivWithin (u q.1) (Icc t₀ T) q.2
  have hf₁_int_big : IntegrableOn f₁ (Icc a b ×ˢ Icc t₀ T) (volume.prod volume) :=
    ht_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub : Ioo a b ×ˢ uIoc t₀ t ⊆ Icc a b ×ˢ Icc t₀ T := by
    rw [uIoc_of_le ht.1]
    exact prod_mono Ioo_subset_Icc_self (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have hmeas_eq : (volume.restrict (uIoc a b)).prod (volume.restrict (uIoc t₀ t)) =
      (volume.prod volume).restrict (Ioo a b ×ˢ uIoc t₀ t) := by
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.prod_restrict]
  have hf₁_int : Integrable f₁
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc t₀ t))) := by
    rw [hmeas_eq]
    exact hf₁_int_big.mono_set hsub
  have hF_prod_int : IntegrableOn (Function.uncurry fun x s ↦ deriv (F s) x)
      (uIoc a b ×ˢ uIoc t₀ t) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine hf₁_int.congr ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod measurableSet_uIoc)] with q hq
    have hqs : q.2 ∈ Icc t₀ T := by
      rw [uIoc_of_le ht.1] at hq
      exact ⟨hq.2.1.le, hq.2.2.trans ht.2⟩
    exact (hpde q.1 hq.1 q.2 hqs).derivWithin (uniqueDiffOn_Icc ht₀T q.2 hqs)
  have hswap := intervalIntegral_intervalIntegral_swap hF_prod_int
  have hrhs_zero : (∫ s in t₀..t, ∫ x in a..b, deriv (F s) x) = 0 := by
    have hcongr : EqOn (fun s ↦ ∫ x in a..b, deriv (F s) x) (fun _ ↦ 0) (uIcc t₀ t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc t₀ T := ⟨hs.1, hs.2.trans ht.2⟩
      have hderiv_x : ∀ x ∈ Ioo a b, HasDerivAt (F s) (deriv (F s) x) x :=
        fun x hx ↦ (hdflux x hx s hsT).hasDerivAt
      have hint_x : IntervalIntegrable (deriv (F s)) volume a b := by
        have hf₁_s : ContinuousOn (fun x ↦ derivWithin (u x) (Icc t₀ T) s) (Icc a b) :=
          ht_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hsT⟩
        refine (hf₁_s.intervalIntegrable_of_Icc hab.le).congr_ae ?_
        rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
        exact (hpde x hx s hsT).derivWithin (uniqueDiffOn_Icc ht₀T s hsT)
      dsimp only
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hflux_cont s hsT) hderiv_x
        hint_x, (hbc_F s hsT).1, (hbc_F s hsT).2, sub_self]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hlhs_ftc : (∫ x in a..b, ∫ s in t₀..t, deriv (F s) x) =
      ∫ x in a..b, (u x t - u₀ x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∈ Ioo a b →
        (∫ s in t₀..t, deriv (F s) x) = u x t - u₀ x := by
      refine Eventually.of_forall fun x hx ↦ ?_
      have hcont_t : ContinuousOn (u x) (Icc t₀ t) :=
        hu_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
          ⟨Ioo_subset_Icc_self hx, hs.1, hs.2.trans ht.2⟩
      have hderiv_t : ∀ s ∈ Ioo t₀ t, HasDerivAt (u x) (deriv (F s) x) s := by
        intro s hs
        have hsT : s ∈ Icc t₀ T := ⟨hs.1.le, (hs.2.trans_le ht.2).le⟩
        exact (hpde x hx s hsT).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      have hint_t : IntervalIntegrable (fun s ↦ deriv (F s) x) volume t₀ t := by
        have hf₁_x : ContinuousOn (fun s ↦ derivWithin (u x) (Icc t₀ T) s) (Icc t₀ t) :=
          ht_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
            ⟨Ioo_subset_Icc_self hx, hs.1, hs.2.trans ht.2⟩
        refine (hf₁_x.intervalIntegrable_of_Icc ht.1).congr ?_
        intro s hs
        rw [uIoc_of_le ht.1] at hs
        have hsT : s ∈ Icc t₀ T := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (hpde x hx s hsT).derivWithin (uniqueDiffOn_Icc ht₀T s hsT)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_t hderiv_t hint_t,
        hinit x hx]
    have hsingleton : ({b} : Set ℝ)ᶜ ∈ ae volume :=
      mem_ae_iff.mpr (by simp [compl_compl])
    filter_upwards [hae, hsingleton] with x hx hxb hx_mem
    rw [uIoc_of_le hab.le] at hx_mem
    exact hx ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩
  rw [hrhs_zero, hlhs_ftc] at hswap
  have hut_int : IntervalIntegrable (fun x ↦ u x t) volume a b :=
    (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, ht⟩).intervalIntegrable_of_Icc hab.le
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T.le
  have hut₀_int : IntervalIntegrable (fun x ↦ u x t₀) volume a b :=
    (hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦
      ⟨hx, ht₀_mem⟩).intervalIntegrable_of_Icc hab.le
  have hu₀_int : IntervalIntegrable u₀ volume a b := by
    refine hut₀_int.congr_ae ?_
    rw [uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact hinit x hx
  rw [intervalIntegral.integral_sub hut_int hu₀_int] at hswap
  linarith

/-- One-dimensional mass conservation for classical solutions of the signed porous medium equation
on `[a, b] × [t₀, T]` with homogeneous Neumann boundary conditions
`∂_x u(a, t) = ∂_x u(b, t) = 0`. -/
theorem mass_conserved_signed_1d {κ m a b t₀ T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsSignedPMESolution1D κ m a b t₀ T u₀ u)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (Icc a b ×ˢ Icc t₀ T))
    (hflux_cont : ∀ s ∈ Icc t₀ T,
      ContinuousOn (fun y ↦ κ * |u y s| ^ m * deriv (fun z ↦ u z s) y) (Icc a b)) :
    ∀ t ∈ Icc t₀ T, (∫ x in a..b, u x t) = ∫ x in a..b, u₀ x := by
  rcases hsol with ⟨hab, ht₀T, -, hdflux, hpde, hinit, hbc⟩
  intro t ht
  refine mass_conserved_1d_core hab ht₀T hdflux hpde hinit ?_ hu_cont ht_cont hflux_cont ht
  intro s hs
  simp [(hbc s hs).1, (hbc s hs).2]

/-- One-dimensional mass conservation for classical solutions of the porous medium equation on
`[a, b] × [t₀, T]` with homogeneous Neumann boundary conditions `∂_x u(a, t) = ∂_x u(b, t) = 0`:
`∫_a^b u(x, t) dx = ∫_a^b u₀(x) dx` for all `t ∈ [t₀, T]`. -/
theorem mass_conserved_1d {κ m a b t₀ T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsPMESolution1D κ m a b t₀ T u₀ u)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (ht_cont : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
      (Icc a b ×ˢ Icc t₀ T))
    (hflux_cont : ∀ s ∈ Icc t₀ T,
      ContinuousOn (fun y ↦ κ * u y s ^ m * deriv (fun z ↦ u z s) y) (Icc a b)) :
    ∀ t ∈ Icc t₀ T, (∫ x in a..b, u x t) = ∫ x in a..b, u₀ x := by
  rcases hsol with ⟨hab, ht₀T, -, hdflux, hpde, hinit, hbc, -⟩
  intro t ht
  refine mass_conserved_1d_core hab ht₀T hdflux hpde hinit ?_ hu_cont ht_cont hflux_cont ht
  intro s hs
  simp [(hbc s hs).1, (hbc s hs).2]

end MassConservation

/-! ### Section 2.2: Darcy Pressure, Interface Velocity, and Waiting-Time Property -/

section InterfaceVelocity

section Pressure

variable {E : Type*}

/-- Porous-medium Darcy pressure `p(x) = κ u(x)^m / m`. -/
def pmePressure (κ m : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  κ * u x ^ m / m

/-- Definitional unfolding of `pmePressure`. -/
theorem pmePressure_def (κ m : ℝ) (u : E → ℝ) (x : E) :
    pmePressure κ m u x = κ * u x ^ m / m := rfl

/-- Pointwise evaluation of `pmePressure`. -/
@[simp, grind =]
theorem pmePressure_apply (κ m : ℝ) (u : E → ℝ) (x : E) :
    pmePressure κ m u x = κ * u x ^ m / m := rfl

end Pressure

section Darcy

private lemma fderiv_const_mul_all {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) x := by
        intro h
        have h' := h.const_mul c⁻¹
        have heq : (fun y ↦ c⁻¹ * (c * f y)) = f := by
          funext y
          field_simp [hc]
        rw [heq] at h'
        exact hf h'
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Darcy seepage velocity `v(x) = -∇(κ u(x)^m / m)` associated with the porous-medium pressure. -/
def darcyVelocity (κ m : ℝ) (u : E → ℝ) (x : E) : E :=
  -gradient (pmePressure κ m u) x

/-- Definitional unfolding of `darcyVelocity`. -/
theorem darcyVelocity_def (κ m : ℝ) (u : E → ℝ) (x : E) :
    darcyVelocity κ m u x = -gradient (pmePressure κ m u) x := rfl

/-- Pointwise identity expressing the gradient of `pmePressure κ m u` as `(κ / m) • ∇(u^m)`. -/
theorem gradient_pmePressure_eq_smul_gradient_rpow (κ m : ℝ) (u : E → ℝ) (x : E) :
    gradient (pmePressure κ m u) x = (κ / m) • gradient (fun y ↦ u y ^ m) x := by
  have hfn : pmePressure κ m u = fun y ↦ (κ / m) * (u y ^ m) := by
    funext y
    rw [pmePressure_def]
    ring
  rw [hfn, gradient, gradient, fderiv_const_mul_all, map_smul]

/-- Pointwise identity expressing `darcyVelocity κ m u` as `-(κ / m) • ∇(u^m)`. -/
theorem darcyVelocity_eq_neg_smul_gradient_rpow (κ m : ℝ) (u : E → ℝ) (x : E) :
    darcyVelocity κ m u x = -((κ / m) • gradient (fun y ↦ u y ^ m) x) := by
  rw [darcyVelocity_def, gradient_pmePressure_eq_smul_gradient_rpow]

/-- Constitutive pressure-gradient identity inside the positive phase: whenever `0 < u x`,
`m ≠ 0`, and `u` is differentiable at `x`, `∇(κ u^m / m)(x) = (κ u(x)^(m - 1)) • ∇u(x)`. -/
theorem gradient_pmePressure (κ : ℝ) {m : ℝ} {u : E → ℝ} {x : E}
    (hu_pos : 0 < u x) (hm : m ≠ 0) (hu_diff : DifferentiableAt ℝ u x) :
    gradient (pmePressure κ m u) x = (κ * u x ^ (m - 1)) • gradient u x := by
  have hrpow : HasDerivAt (fun r : ℝ ↦ κ * r ^ m / m) (κ * u x ^ (m - 1)) (u x) := by
    have h1 := ((Real.hasDerivAt_rpow_const (p := m) (Or.inl hu_pos.ne')).const_mul κ).div_const m
    refine h1.congr_deriv ?_
    field_simp [hm]
  exact (hrpow.comp_hasGradientAt hu_diff.hasGradientAt).gradient

/-- Inside the positive phase (`0 < u x`, `m ≠ 0`, `u` differentiable at `x`), the Darcy seepage
velocity equals `-(κ u(x)^(m - 1)) • ∇u(x)`. -/
theorem darcyVelocity_of_pos (κ : ℝ) {m : ℝ} {u : E → ℝ} {x : E}
    (hu_pos : 0 < u x) (hm : m ≠ 0) (hu_diff : DifferentiableAt ℝ u x) :
    darcyVelocity κ m u x = -((κ * u x ^ (m - 1)) • gradient u x) := by
  rw [darcyVelocity_def, gradient_pmePressure κ hu_pos hm hu_diff]

/-- Waiting-time limit along the positive phase: if `∇(u₀^m)` tends to `0` along approach from
`pmePhase Ω u₀` to `x₀`, then `darcyVelocity κ m u₀` tends to `0` along `𝓝[pmePhase Ω u₀] x₀`. -/
theorem tendsto_darcyVelocity_nhdsWithin_zero (κ m : ℝ) {Ω : Set E} {u₀ : E → ℝ} {x₀ : E}
    (hgrad : Tendsto (gradient (fun y ↦ u₀ y ^ m)) (𝓝[pmePhase Ω u₀] x₀) (𝓝 0)) :
    Tendsto (darcyVelocity κ m u₀) (𝓝[pmePhase Ω u₀] x₀) (𝓝 0) := by
  have hfn : darcyVelocity κ m u₀ =
      fun x ↦ -((κ / m) • gradient (fun y ↦ u₀ y ^ m) x) :=
    funext (darcyVelocity_eq_neg_smul_gradient_rpow κ m u₀)
  rw [hfn]
  simpa using (hgrad.const_smul (κ / m)).neg

/-- Waiting-time property at an interface point `x₀ ∈ pmeInterface Ω u₀`: if `∇(u₀^m)` vanishes
along approach from `pmePhase Ω u₀` to `x₀`, then `𝓝[pmePhase Ω u₀] x₀` is non-trivial and the
Darcy velocity converges to `0` along `pmePhase Ω u₀`. -/
theorem waitingTime_darcyVelocity_tendsto_zero (κ m : ℝ) {Ω : Set E} {u₀ : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ pmeInterface Ω u₀)
    (hgrad : Tendsto (gradient (fun y ↦ u₀ y ^ m)) (𝓝[pmePhase Ω u₀] x₀) (𝓝 0)) :
    (𝓝[pmePhase Ω u₀] x₀).NeBot ∧
      Tendsto (darcyVelocity κ m u₀) (𝓝[pmePhase Ω u₀] x₀) (𝓝 0) :=
  ⟨nhdsWithin_pmePhase_neBot_of_mem_pmeInterface hx₀,
    tendsto_darcyVelocity_nhdsWithin_zero κ m hgrad⟩

/-- Waiting-time criterion from continuity of `∇(u₀^m)`: if `∇(u₀^m)` is continuous at
`x₀ ∈ pmeInterface Ω u₀` and vanishes on `pmeInterface Ω u₀`, then the interface normal velocity
limit from `pmePhase Ω u₀` at `x₀` is non-vacuous and equals `0`. -/
theorem waitingTime_of_continuousAt_gradient_rpow (κ m : ℝ) {Ω : Set E} {u₀ : E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ pmeInterface Ω u₀)
    (hcont : ContinuousAt (gradient (fun y ↦ u₀ y ^ m)) x₀)
    (hvanish : ∀ x ∈ pmeInterface Ω u₀, gradient (fun y ↦ u₀ y ^ m) x = 0) :
    (𝓝[pmePhase Ω u₀] x₀).NeBot ∧
      Tendsto (darcyVelocity κ m u₀) (𝓝[pmePhase Ω u₀] x₀) (𝓝 0) := by
  refine waitingTime_darcyVelocity_tendsto_zero κ m hx₀ ?_
  have htend : Tendsto (gradient (fun y ↦ u₀ y ^ m)) (𝓝 x₀) (𝓝 0) := by
    simpa only [hvanish x₀ hx₀] using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds htend

end Darcy

end InterfaceVelocity

/-! ### Section 2.4: Ebmeyer Finite-Element Convergence Rate and Time-Step Scaling -/

section EbmeyerConvergence

/-- Theoretical `L²([t₀, T]; L²(Ω))` spatial convergence exponent
`(m² + 6m + 8) / (6m² + 14m + 8)` established by Ebmeyer (1998) for uniform linear finite elements
in space and backward-Euler time stepping on the porous medium equation. -/
def ebmeyerConvergenceRate (m : ℝ) : ℝ :=
  (m ^ 2 + 6 * m + 8) / (6 * m ^ 2 + 14 * m + 8)

/-- Definitional unfolding of `ebmeyerConvergenceRate`. -/
theorem ebmeyerConvergenceRate_def (m : ℝ) :
    ebmeyerConvergenceRate m = (m ^ 2 + 6 * m + 8) / (6 * m ^ 2 + 14 * m + 8) := rfl

/-- Backward-Euler time-step scaling exponent `(5m + 4) / (2m)` accompanying Ebmeyer's error
estimate `Δt = O(h^((5m + 4) / (2m)))`. -/
def ebmeyerTimeStepExponent (m : ℝ) : ℝ :=
  (5 * m + 4) / (2 * m)

/-- Definitional unfolding of `ebmeyerTimeStepExponent`. -/
theorem ebmeyerTimeStepExponent_def (m : ℝ) :
    ebmeyerTimeStepExponent m = (5 * m + 4) / (2 * m) := rfl

/-- Decomposition `ebmeyerTimeStepExponent m = 5 / 2 + 2 / m` for `m ≠ 0`. -/
theorem ebmeyerTimeStepExponent_eq_add_div {m : ℝ} (hm : m ≠ 0) :
    ebmeyerTimeStepExponent m = 5 / 2 + 2 / m := by
  rw [ebmeyerTimeStepExponent_def]
  field_simp [hm]
  ring

/-- For `0 < m`, Ebmeyer's time-step exponent exceeds `5 / 2`. -/
theorem five_div_two_lt_ebmeyerTimeStepExponent {m : ℝ} (hm : 0 < m) :
    5 / 2 < ebmeyerTimeStepExponent m := by
  rw [ebmeyerTimeStepExponent_eq_add_div hm.ne']
  linarith [div_pos two_pos hm]

/-- At `m = 0`, Ebmeyer's convergence exponent attains `1`. -/
@[simp, grind =]
theorem ebmeyerConvergenceRate_zero : ebmeyerConvergenceRate 0 = 1 := by
  norm_num [ebmeyerConvergenceRate]

/-- Rational factorization of Ebmeyer's convergence exponent for `0 ≤ m`:
`ebmeyerConvergenceRate m = ((m + 4) / (2 * (3 * m + 4))) * ((m + 2) / (m + 1))`. -/
theorem ebmeyerConvergenceRate_eq_mul {m : ℝ} (hm : 0 ≤ m) :
    ebmeyerConvergenceRate m = ((m + 4) / (2 * (3 * m + 4))) * ((m + 2) / (m + 1)) := by
  have h1 : 2 * (3 * m + 4) ≠ 0 := by linarith
  have h2 : m + 1 ≠ 0 := by linarith
  have h3 : 6 * m ^ 2 + 14 * m + 8 ≠ 0 := by nlinarith
  rw [ebmeyerConvergenceRate_def]
  field_simp [h1, h2, h3]
  ring

/-- Ebmeyer's convergence exponent is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_ebmeyerConvergenceRate :
    StrictAntiOn ebmeyerConvergenceRate (Ici 0) := by
  intro a ha b hb hab
  rw [mem_Ici] at ha hb
  rw [ebmeyerConvergenceRate_def, ebmeyerConvergenceRate_def]
  have hda : 0 < 6 * a ^ 2 + 14 * a + 8 := by nlinarith
  have hdb : 0 < 6 * b ^ 2 + 14 * b + 8 := by nlinarith
  rw [div_lt_div_iff₀ hdb hda]
  have hdiff :
      (a ^ 2 + 6 * a + 8) * (6 * b ^ 2 + 14 * b + 8) -
        (b ^ 2 + 6 * b + 8) * (6 * a ^ 2 + 14 * a + 8) =
      (b - a) * (22 * a * b + 40 * (a + b) + 64) := by
    ring
  have hpos : 0 < (b - a) * (22 * a * b + 40 * (a + b) + 64) :=
    mul_pos (sub_pos.mpr hab) (by nlinarith)
  linarith

/-- For every porous-medium exponent `0 < m`, Ebmeyer's convergence rate lies strictly between
`1 / 6` and `1`. -/
theorem ebmeyerConvergenceRate_mem_Ioo {m : ℝ} (hm : 0 < m) :
    1 / 6 < ebmeyerConvergenceRate m ∧ ebmeyerConvergenceRate m < 1 := by
  refine ⟨?_, ?_⟩
  · rw [ebmeyerConvergenceRate_def]
    have hd : 0 < 6 * m ^ 2 + 14 * m + 8 := by nlinarith
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 6) hd]
    nlinarith
  · simpa only [ebmeyerConvergenceRate_zero] using
      strictAntiOn_ebmeyerConvergenceRate (le_refl (0 : ℝ)) (le_of_lt hm) hm

/-- Right-hand limit at `0`: as `m → 0⁺`, `ebmeyerConvergenceRate m → 1`. -/
theorem tendsto_ebmeyerConvergenceRate_nhdsWithin :
    Tendsto ebmeyerConvergenceRate (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt ebmeyerConvergenceRate 0 := by
    have hnum : ContinuousAt (fun m : ℝ ↦ m ^ 2 + 6 * m + 8) 0 := by fun_prop
    have hden : ContinuousAt (fun m : ℝ ↦ 6 * m ^ 2 + 14 * m + 8) 0 := by fun_prop
    exact hnum.div hden (by norm_num)
  have htend : Tendsto ebmeyerConvergenceRate (𝓝 0) (𝓝 1) := by
    simpa only [ebmeyerConvergenceRate_zero] using hcont.tendsto
  exact tendsto_nhdsWithin_of_tendsto_nhds htend

/-- Asymptotic high-nonlinearity limit: as `m → ∞`, `ebmeyerConvergenceRate m → 1 / 6`. -/
theorem tendsto_ebmeyerConvergenceRate_atTop :
    Tendsto ebmeyerConvergenceRate atTop (𝓝 (1 / 6)) := by
  have hev : ebmeyerConvergenceRate =ᶠ[atTop]
      fun m : ℝ ↦ (1 + 6 * m⁻¹ + 8 * (m⁻¹) ^ 2) / (6 + 14 * m⁻¹ + 8 * (m⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hne : m ≠ 0 := hm.ne'
    rw [ebmeyerConvergenceRate_def]
    have hd1 : 6 * m ^ 2 + 14 * m + 8 ≠ 0 := by positivity
    have hd2 : 6 + 14 * m⁻¹ + 8 * (m⁻¹) ^ 2 ≠ 0 := by positivity
    field_simp [hne, hd1, hd2]
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun m : ℝ ↦ m⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun m : ℝ ↦ 1 + 6 * m⁻¹ + 8 * (m⁻¹) ^ 2) atTop
      (𝓝 (1 + 6 * (0 : ℝ) + 8 * (0 : ℝ) ^ 2)) :=
    (tendsto_const_nhds.add (hinv.const_mul 6)).add ((hinv.pow 2).const_mul 8)
  have hden : Tendsto (fun m : ℝ ↦ 6 + 14 * m⁻¹ + 8 * (m⁻¹) ^ 2) atTop
      (𝓝 (6 + 14 * (0 : ℝ) + 8 * (0 : ℝ) ^ 2)) :=
    (tendsto_const_nhds.add (hinv.const_mul 14)).add ((hinv.pow 2).const_mul 8)
  have hlim :
      (1 + 6 * (0 : ℝ) + 8 * (0 : ℝ) ^ 2) / (6 + 14 * (0 : ℝ) + 8 * (0 : ℝ) ^ 2) = 1 / 6 := by
    norm_num
  rw [← hlim]
  exact hnum.div hden (by norm_num)

end EbmeyerConvergence

/-! ### Non-Vacuity Witnesses: Tripartition, Waiting Time, and Classical PME Solutions -/

section Witnesses

/-- Compactly supported quadratic-bubble initial profile `u₀(x) = max(1 - ‖x‖², 0)²` on `ℝᵈ`. -/
def quadraticBubbleInit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (1 - ‖x‖ ^ 2) 0 ^ 2

/-- Definitional unfolding of `quadraticBubbleInit`. -/
theorem quadraticBubbleInit_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    quadraticBubbleInit x = max (1 - ‖x‖ ^ 2) 0 ^ 2 := rfl

/-- `quadraticBubbleInit` is continuous everywhere on `ℝᵈ`. -/
theorem continuous_quadraticBubbleInit (d : ℕ) :
    Continuous (quadraticBubbleInit (d := d)) := by
  unfold quadraticBubbleInit
  fun_prop

/-- `quadraticBubbleInit` is nonnegative everywhere on `ℝᵈ`. -/
theorem quadraticBubbleInit_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticBubbleInit x :=
  sq_nonneg _

/-- On `ball 0 2 ⊆ ℝᵈ`, the positive phase of `quadraticBubbleInit` is the open unit ball
`ball 0 1`. -/
theorem pmePhase_quadraticBubbleInit (d : ℕ) :
    pmePhase (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit =
      Metric.ball 0 1 := by
  ext x
  simp only [mem_pmePhase_iff, Metric.mem_ball, dist_zero_right, quadraticBubbleInit_def]
  constructor
  · rintro ⟨-, hpos⟩
    have hmax : 0 < max (1 - ‖x‖ ^ 2) 0 := by
      by_contra hle
      push Not at hle
      have h0 : max (1 - ‖x‖ ^ 2) 0 = 0 := le_antisymm hle (le_max_right _ _)
      rw [h0] at hpos
      norm_num at hpos
    have h1 : 0 < 1 - ‖x‖ ^ 2 := by
      rcases lt_max_iff.mp hmax with hlt | hlt
      · exact hlt
      · exact (lt_irrefl 0 hlt).elim
    nlinarith [norm_nonneg x]
  · intro hx1
    refine ⟨by linarith, ?_⟩
    have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [max_eq_left h1.le]
    exact sq_pos_of_pos h1

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h
    simp at h0⟩

/-- On `ball 0 2 ⊆ ℝᵈ` (`1 ≤ d`), the sharp interface of `quadraticBubbleInit` is the unit sphere
`sphere 0 1`. -/
theorem pmeInterface_quadraticBubbleInit {d : ℕ} (hd : 1 ≤ d) :
    pmeInterface (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit =
      Metric.sphere 0 1 := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [pmeInterface_def, pmePhase_quadraticBubbleInit,
    frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]

/-- On `ball 0 2 ⊆ ℝᵈ` (`1 ≤ d`), the empty region of `quadraticBubbleInit` is the open spherical
shell `ball 0 2 \ closedBall 0 1`. -/
theorem pmeEmptyRegion_quadraticBubbleInit {d : ℕ} (hd : 1 ≤ d) :
    pmeEmptyRegion (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit =
      Metric.ball 0 2 \ Metric.closedBall 0 1 := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [pmeEmptyRegion_eq_diff_closure, pmePhase_quadraticBubbleInit,
    closure_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero]

/-- All three components (positive phase, sharp interface inside `Ω`, and empty region) of
`quadraticBubbleInit` on `ball 0 2 ⊆ ℝᵈ` (`1 ≤ d`) are strictly nonempty. -/
theorem nonempty_tripartition_quadraticBubbleInit {d : ℕ} (hd : 1 ≤ d) :
    (pmePhase (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit).Nonempty ∧
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∩
        pmeInterface (Metric.ball 0 2) quadraticBubbleInit).Nonempty ∧
      (pmeEmptyRegion (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)
        quadraticBubbleInit).Nonempty := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨⟨0, ?_⟩, ⟨EuclideanSpace.single i₀ 1, ?_⟩, ⟨EuclideanSpace.single i₀ (3 / 2), ?_⟩⟩
  · rw [pmePhase_quadraticBubbleInit]
    simp
  · rw [pmeInterface_quadraticBubbleInit hd]
    have hn1 : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one]
    simp [Metric.mem_ball, hn1]
  · rw [pmeEmptyRegion_quadraticBubbleInit hd]
    have hn32 : ‖EuclideanSpace.single i₀ (3 / 2 : ℝ)‖ = 3 / 2 := by
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hn32]
    norm_num

/-- `quadraticBubbleInit` satisfies `IsPMEInitialCondition` on `ball 0 2 ⊆ ℝᵈ` for any boundary
normal defining function `ρ`, since `quadraticBubbleInit` vanishes outside `closedBall 0 1`. -/
theorem isPMEInitialCondition_quadraticBubbleInit (d : ℕ)
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPMEInitialCondition (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) ρ quadraticBubbleInit := by
  have hev_fr : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
      quadraticBubbleInit =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    intro x hx
    have hx_gt : 1 < ‖x‖ := by
      have hx_not : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 := by
        simpa [Metric.isOpen_ball.interior_eq] using hx.2
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx_not
      linarith
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx_gt] with y hy
    change max (1 - ‖y‖ ^ 2) 0 ^ 2 = 0
    have hle : 1 - ‖y‖ ^ 2 ≤ 0 := by change 1 < ‖y‖ at hy; nlinarith [norm_nonneg y]
    rw [max_eq_right hle]; norm_num
  refine ⟨(continuous_quadraticBubbleInit d).continuousOn,
    fun x _ ↦ quadraticBubbleInit_nonneg x,
    fun x hx ↦ (hev_fr x hx).differentiableAt_iff.mpr (differentiableAt_const 0), ?_⟩
  intro x hx
  have hgrad0 : gradient quadraticBubbleInit x = 0 := by
    rw [gradient, (hev_fr x hx).fderiv_eq]; simp
  rw [hgrad0, inner_zero_left]

private lemma gradient_quadraticBubbleInit_rpow_on_ball {d : ℕ} (m : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gradient (fun y ↦ quadraticBubbleInit y ^ m) x =
      (-4 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) • x := by
  have hev : (fun y : EuclideanSpace ℝ (Fin d) ↦ quadraticBubbleInit y ^ m) =ᶠ[𝓝 x]
      fun y ↦ (1 - ‖y‖ ^ 2) ^ (2 * m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    change (max (1 - ‖y‖ ^ 2) 0 ^ (2 : ℕ)) ^ m = (1 - ‖y‖ ^ 2) ^ (2 * m)
    rw [max_eq_left hpos.le, ← Real.rpow_natCast (1 - ‖y‖ ^ 2) 2, ← Real.rpow_mul hpos.le]
    norm_num
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hx
  have hpos_x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hsq_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • x)) x := by
    have hsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      simpa [sub_zero] using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
    exact hasGradientAt_iff_hasFDerivAt.mp hsq
  have hsub_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ (-((2 : ℝ) • x))) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub hsq_fd).congr_fderiv ?_
    rw [zero_sub, map_neg]
  have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (2 * m))
      (2 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) (1 - ‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos_x.ne')
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖y‖ ^ 2) ^ (2 * m))
      (InnerProductSpace.toDual ℝ _ ((-4 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) • x)) x := by
    refine (hrpow.comp_hasFDerivAt x hsub_fd).congr_fderiv ?_
    rw [← map_smul, smul_neg, smul_smul, ← neg_smul]
    congr 2; ring
  have hgrad_smooth :
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖y‖ ^ 2) ^ (2 * m)) x =
        (-4 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) • x :=
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr hcomp)
  rw [gradient, hev.fderiv_eq, ← gradient, hgrad_smooth]

/-- Concrete waiting-time interface-velocity witness: for `quadraticBubbleInit` on `ball 0 2 ⊆ ℝᵈ`
(`1 ≤ d`), every exponent `1 / 2 < m` (in particular every `m ≥ 1`), and every interface point
`x₀ ∈ pmeInterface (ball 0 2) quadraticBubbleInit = sphere 0 1`, the approach filter from the
positive phase is non-trivial and `darcyVelocity κ m quadraticBubbleInit` converges to `0`. -/
theorem tendsto_darcyVelocity_quadraticBubbleInit {d : ℕ} (hd : 1 ≤ d) (κ : ℝ) {m : ℝ}
    (hm : 1 / 2 < m) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ pmeInterface (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit) :
    (𝓝[pmePhase (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit] x₀).NeBot ∧
      Tendsto (darcyVelocity κ m quadraticBubbleInit)
        (𝓝[pmePhase (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit] x₀)
        (𝓝 0) := by
  refine waitingTime_darcyVelocity_tendsto_zero κ m hx₀ ?_
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [pmeInterface_quadraticBubbleInit hd, Metric.mem_sphere, dist_zero_right] at hx₀
    exact hx₀
  have hev : (gradient (fun y ↦ quadraticBubbleInit y ^ m)) =ᶠ[
      𝓝[pmePhase (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) quadraticBubbleInit] x₀]
      fun x ↦ (-4 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) • x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [pmePhase_quadraticBubbleInit] at hx
    exact gradient_quadraticBubbleInit_rpow_on_ball m hx
  refine Tendsto.congr' hev.symm ?_
  have hexp_pos : 0 < 2 * m - 1 := by linarith
  have hbase : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ 2) := by fun_prop
    have hval : 1 - ‖x₀‖ ^ 2 = 0 := by rw [hx₀_norm]; norm_num
    rw [← hval]
    exact hc.continuousAt.tendsto
  have hrpow_cont : Continuous (fun r : ℝ ↦ r ^ (2 * m - 1)) :=
    Real.continuous_rpow_const hexp_pos.le
  have hrpow_tend : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ 2) ^ (2 * m - 1))
      (𝓝 x₀) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (2 * m - 1) = 0 := Real.zero_rpow hexp_pos.ne'
    rw [← h0]
    exact hrpow_cont.continuousAt.tendsto.comp hbase
  have hsmul_tend : Tendsto
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (-4 * m * (1 - ‖x‖ ^ 2) ^ (2 * m - 1)) • x)
      (𝓝 x₀) (𝓝 0) := by
    simpa using (hrpow_tend.const_mul (-4 * m)).smul tendsto_id
  exact tendsto_nhdsWithin_of_tendsto_nhds hsmul_tend

/-- Concrete stationary 1D solution witness: for any `a < b`, `t₀ < T`, `0 ≤ c`, and arbitrary
parameters `κ, m ∈ ℝ`, the constant profile `u(x, t) = c` satisfies `IsPMESolution1D`. -/
theorem isPMESolution1D_const (κ m : ℝ) {a b t₀ T c : ℝ}
    (hab : a < b) (ht₀T : t₀ < T) (hc : 0 ≤ c) :
    IsPMESolution1D κ m a b t₀ T (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨hab, ht₀T, fun _ _ _ _ ↦ differentiableAt_const c, ?_, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun _ _ _ _ ↦ hc⟩
  · intro _ _ _ _; simp only [deriv_const, mul_zero]; exact differentiableAt_const 0
  · intro _ _ t _; simp only [deriv_const, mul_zero]; exact (hasDerivAt_const t c).hasDerivWithinAt

/-- Concrete spatially non-constant and time-dependent 1D classical solution witness at `m = 0`:
for `0 ≤ κ` and `0 < T`, `u(x, t) = 2 + exp(-κ t) cos x` solves `IsPMESolution1D` on
`(0, π) × [0, T]` with homogeneous Neumann boundary conditions and conserved mass `2π`. -/
theorem isPMESolution1D_heatCosine {κ T : ℝ} (hκ : 0 ≤ κ) (hT : 0 < T) :
    IsPMESolution1D κ 0 0 Real.pi 0 T (fun x ↦ 2 + Real.cos x)
      (fun x t ↦ 2 + Real.exp (-κ * t) * Real.cos x) ∧
    ∀ t ∈ Icc 0 T,
      (∫ x in (0 : ℝ)..Real.pi, (2 + Real.exp (-κ * t) * Real.cos x)) =
        ∫ x in (0 : ℝ)..Real.pi, (2 + Real.cos x) := by
  let u : ℝ → ℝ → ℝ := fun x t ↦ 2 + Real.exp (-κ * t) * Real.cos x
  let u₀ : ℝ → ℝ := fun x ↦ 2 + Real.cos x
  have hdx : ∀ t y, deriv (fun z ↦ u z t) y = -(Real.exp (-κ * t) * Real.sin y) := by
    intro t y
    have hd : HasDerivAt (fun z ↦ 2 + Real.exp (-κ * t) * Real.cos z)
        (0 + Real.exp (-κ * t) * (-Real.sin y)) y :=
      (hasDerivAt_const y (2 : ℝ)).add ((Real.hasDerivAt_cos y).const_mul (Real.exp (-κ * t)))
    change deriv (fun z ↦ 2 + Real.exp (-κ * t) * Real.cos z) y = _
    rw [hd.deriv]; ring
  have hflux_fn : ∀ t, (fun y ↦ κ * u y t ^ (0 : ℝ) * deriv (fun z ↦ u z t) y) =
      fun y ↦ -(κ * Real.exp (-κ * t)) * Real.sin y := by
    intro t; funext y; rw [Real.rpow_zero, mul_one, hdx t y]; ring
  have hd2x : ∀ t x, deriv (fun y ↦ κ * u y t ^ (0 : ℝ) * deriv (fun z ↦ u z t) y) x =
      -(κ * Real.exp (-κ * t)) * Real.cos x := by
    intro t x; rw [hflux_fn t]
    exact ((Real.hasDerivAt_sin x).const_mul (-(κ * Real.exp (-κ * t)))).deriv
  have hdt : ∀ x t, HasDerivAt (u x) (-(κ * Real.exp (-κ * t)) * Real.cos x) t := by
    intro x t
    have hlin : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) t := by
      simpa using (hasDerivAt_id t).const_mul (-κ)
    have hmul : HasDerivAt (u x) (0 + Real.exp (-κ * t) * (-κ) * Real.cos x) t :=
      (hasDerivAt_const t (2 : ℝ)).add (hlin.exp.mul_const (Real.cos x))
    exact hmul.congr_deriv (by ring)
  have hsol : IsPMESolution1D κ 0 0 Real.pi 0 T u₀ u := by
    refine ⟨Real.pi_pos, hT, ?_, ?_, ?_, fun x _ ↦ by simp [u, u₀],
      fun t _ ↦ by rw [hdx t 0, hdx t Real.pi]; simp, ?_⟩
    · intro x _ t _; change DifferentiableAt ℝ (fun z ↦ 2 + Real.exp (-κ * t) * Real.cos z) x
      fun_prop
    · intro x _ t _; rw [hflux_fn t]; fun_prop
    · intro x _ t _; rw [hd2x t x]; exact (hdt x t).hasDerivWithinAt
    · intro x _ t ht
      have hexp_le : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hexp_nn : 0 ≤ Real.exp (-κ * t) := (Real.exp_pos _).le
      have hcos : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      change 0 ≤ 2 + Real.exp (-κ * t) * Real.cos x; nlinarith
  refine ⟨hsol, mass_conserved_1d hsol ?_ ?_ ?_⟩
  · have hc : Continuous (fun p : ℝ × ℝ ↦ 2 + Real.exp (-κ * p.2) * Real.cos p.1) := by fun_prop
    exact hc.continuousOn
  · have hdt_eq : EqOn (fun p : ℝ × ℝ ↦ derivWithin (u p.1) (Icc 0 T) p.2)
        (fun p : ℝ × ℝ ↦ -(κ * Real.exp (-κ * p.2)) * Real.cos p.1)
        (Icc 0 Real.pi ×ˢ Icc 0 T) :=
      fun p hp ↦ (hdt p.1 p.2).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT p.2 hp.2)
    have hc : Continuous (fun p : ℝ × ℝ ↦ -(κ * Real.exp (-κ * p.2)) * Real.cos p.1) := by fun_prop
    exact hc.continuousOn.congr hdt_eq
  · intro s _; rw [hflux_fn s]
    have hc : Continuous (fun y : ℝ ↦ -(κ * Real.exp (-κ * s)) * Real.sin y) := by fun_prop
    exact hc.continuousOn

/-- Higher-dimensional non-vacuity witness (`2 ≤ d`): on `Ω = ball 0 2 ⊆ ℝᵈ`, there exists a
smooth global defining function `ρ` such that every nonnegative stationary profile `u(x, t) = c`
satisfies `IsPMESolution` and all hypotheses of `mass_conserved_of_isPMESolution`. -/
theorem exists_smoothBall_isPMESolution_mass_conserved {d : ℕ} (hn : 2 ≤ d) (κ m : ℝ)
    {t₀ T c : ℝ} (ht₀T : t₀ < T) (hc : 0 ≤ c) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ c
    let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ c
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧
      ∃ ρ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ ρ ∧ (∀ x ∈ Ω, 0 < ρ x) ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
        (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1) ∧
        IsPMESolution κ m Ω ρ t₀ T u₀ u ∧
        ∀ t ∈ Icc t₀ T, ∫ x in Ω, u x t = ∫ x in Ω, u₀ x := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 2
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ c
  let u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ _ ↦ c
  have hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 two_pos
  obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, -, hρ_fr⟩ :=
    TauCeti.PDE.exists_globalSmoothDefiningFunction hn hΩ
  have hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 := fun x hx ↦ (hρ_fr x hx).1
  have hgrad_c : gradient u₀ = 0 := by ext x i; simp [u₀, gradient]
  have hsol : IsPMESolution κ m Ω ρ t₀ T u₀ u := by
    refine ⟨ht₀T, fun _ _ _ _ ↦ differentiableAt_const c, ?_,
      fun _ _ _ _ ↦ differentiableAt_const c, ?_,
      fun _ _ ↦ rfl, fun x _ _ _ ↦ by simp [u, u₀, hgrad_c], fun _ _ _ _ ↦ hc⟩
    · intro _ _ _ _; simp only [u, u₀, hgrad_c, Pi.zero_apply, smul_zero]
      exact differentiableAt_const 0
    · intro x _ t _
      have hdiv0 : TauCeti.PDE.divVec (fun y ↦ (κ * c ^ m) • gradient u₀ y) x = 0 := by
        simp only [hgrad_c, Pi.zero_apply, smul_zero]
        rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
        simp
      simpa only [u, u₀, hdiv0] using (hasDerivAt_const t c).hasDerivWithinAt
  refine ⟨hΩ, ρ, hρ_cd, hρ_pos, hρ_zero, hρ_norm, hsol,
    mass_conserved_of_isPMESolution hn hΩ hρ_cd hρ_pos hρ_zero hρ_norm hsol
      continuousOn_const ?_ ?_⟩
  · have hdt0 : EqOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ derivWithin (u p.1) (Icc t₀ T) p.2)
        (fun _ ↦ 0) (closure Ω ×ˢ Icc t₀ T) :=
      fun p hp ↦ (hasDerivAt_const p.2 c).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc ht₀T p.2 hp.2)
    exact continuousOn_const.congr hdt0
  · intro s _
    have hfn : pmeFlux κ m (fun z ↦ u z s) = 0 := by ext x i; simp [u, u₀, pmeFlux_def, hgrad_c]
    rw [hfn]
    exact contDiff_const

end Witnesses

end Papers.arxiv_2501_03083
