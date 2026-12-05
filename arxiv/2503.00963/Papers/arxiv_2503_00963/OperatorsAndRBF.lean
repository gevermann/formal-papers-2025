module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion
   with mixed boundary conditions", arXiv:2503.00963, https://arxiv.org/abs/2503.00963. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Convection-Diffusion Operators, MultiQuadric RBFs, and Kansa Collocation

This module formalizes the differential operators, MultiQuadric radial basis functions, exact
calculus identities, smoothness and real analyticity properties, and unsymmetric Kansa collocation
linear systems from Section 2 of Maryam Mohammadi, Alvise Sommariva, and Marco Vianello,
*Unisolvence of randomized MultiQuadric Kansa collocation for convection-diffusion with mixed
boundary conditions* (`arXiv:2503.00963`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_00963.convectionDiffusionOp`: stationary convection-diffusion operator
  $\mathcal{L}u(P) = \Delta u(P) + \langle \nabla u(P), \vec{v}(P) \rangle$ on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2503_00963.normalDeriv`: directional / normal derivative operator
  $\partial_\nu u(P) = \langle \nabla u(P), \vec{\nu}(P) \rangle$.
* `Papers.arxiv_2503_00963.mixedBoundaryOp`: mixed Dirichlet--Neumann boundary operator
  $\mathcal{B}u(P) = \chi_{\Gamma_1}(P) u(P) + \chi_{\Gamma_2}(P) \partial_\nu u(P)$.
* `Papers.arxiv_2503_00963.IsClassicalConvectionDiffusionSol`: pointwise classical solution
  predicate for the stationary convection-diffusion boundary value problem on $\Omega$ and
  $\partial\Omega$.
* `Papers.arxiv_2503_00963.mqProfile` and `Papers.arxiv_2503_00963.mqRBF`: the MultiQuadric
  radial profile $\phi(r) = \sqrt{1 + (\varepsilon r)^2}$ and shifted radial basis function
  $\phi_C(P) = \phi(\|P - C\|)$, together with `contDiff_mqRBF`, `analyticAt_mqRBF`, and
  `analyticAt_mqRBF_center`.
* `Papers.arxiv_2503_00963.deriv_mqProfile`, `Papers.arxiv_2503_00963.deriv_mqProfile_div_self`,
  `Papers.arxiv_2503_00963.deriv_deriv_mqProfile`: exact first and second derivatives of the
  MultiQuadric radial profile.
* `Papers.arxiv_2503_00963.gradient_mqRBF`, `Papers.arxiv_2503_00963.laplacian_mqRBF`,
  `Papers.arxiv_2503_00963.convectionDiffusionOp_mqRBF`, and
  `Papers.arxiv_2503_00963.mixedBoundaryOp_mqRBF`: everywhere-valid fractional-power formulas for
  $\nabla \phi_C$, $\Delta \phi_C$, $\mathcal{L}\phi_C$, and $\mathcal{B}\phi_C$, accompanied by the
  radial-quotient specializations for $P \neq C$ and center-variable real analyticity.
* `Papers.arxiv_2503_00963.mqTrialFun`, `Papers.arxiv_2503_00963.kansaMatrix`, and
  `Papers.arxiv_2503_00963.kansaRHS`: the MultiQuadric trial expansion
  $u_N(P) = \sum_{j=1}^N a_j \phi_{C_j}(P)$, the unsymmetric Kansa collocation matrix $K_N$, the
  collocation right-hand side vector, and the equivalence between nonsingularity of $K_N$ and
  unique solvability of the collocation problem (`isUnit_det_kansaMatrix_iff_existsUnique_mulVec`,
  `existsUnique_collocation_of_isUnit_det_kansaMatrix`, and
  `isUnit_det_kansaMatrix_iff_existsUnique_collocation`).

## Source correspondence

* `\label{cd}` (`main.tex`, lines 77--92): `convectionDiffusionOp`, `normalDeriv`,
  `mixedBoundaryOp`, `mixedBoundaryOp_pure_dirichlet`, `mixedBoundaryOp_pure_neumann`,
  `IsClassicalConvectionDiffusionSol`.
* `\label{phiA}` (`main.tex`, lines 95--98): `mqProfile`, `mqRBF`, `contDiff_mqRBF`,
  `analyticAt_mqRBF`, `analyticAt_mqRBF_center`.
* `\label{kansa-syst}` (`main.tex`, lines 104--116): `mqTrialFun`, `kansaMatrix`, `kansaRHS`,
  `kansaMatrix_mulVec`, `kansaMatrix_mulVec_eq_kansaRHS_iff`,
  `isUnit_det_kansaMatrix_iff_existsUnique_mulVec`,
  `existsUnique_collocation_of_isUnit_det_kansaMatrix`,
  `isUnit_det_kansaMatrix_iff_existsUnique_collocation`.
* `\label{lapl}` (`main.tex`, lines 119--122): `gradient_mqRBF`, `laplacian_mqRBF`,
  `gradient_mqRBF_of_ne`, `laplacian_mqRBF_of_ne`.
* `\label{L}` (`main.tex`, lines 124--126): `convectionDiffusionOp_mqRBF`,
  `convectionDiffusionOp_mqRBF_of_ne`, `analyticAt_convectionDiffusionOp_mqRBF_center`.
* `\label{B}` (`main.tex`, lines 127--129): `mixedBoundaryOp_mqRBF`, `mixedBoundaryOp_mqRBF_of_ne`,
  `analyticAt_mixedBoundaryOp_mqRBF_center`.
* `\label{derivMQ}` (`main.tex`, lines 130--133): `deriv_mqProfile`, `deriv_mqProfile_div_self`,
  `deriv_deriv_mqProfile`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_00963

open InnerProductSpace Laplacian Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Stationary Convection-Diffusion and Mixed Boundary Operators -/

section Operators

/-- Stationary unit-diffusivity convection-diffusion differential operator
$\mathcal{L}u(P) = \Delta u(P) + \langle \nabla u(P), \vec{v}(P) \rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
def convectionDiffusionOp {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u P + ⟪∇ u P, v P⟫_ℝ

theorem convectionDiffusionOp_def {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    convectionDiffusionOp v u = fun P ↦ Δ u P + ⟪∇ u P, v P⟫_ℝ := by rfl

@[simp, grind =]
theorem convectionDiffusionOp_apply {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    convectionDiffusionOp v u P = Δ u P + ⟪∇ u P, v P⟫_ℝ := by rfl

/-- When the convection velocity field vanishes identically, the convection-diffusion operator
reduces to the Laplacian. -/
theorem convectionDiffusionOp_zero_vel {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : convectionDiffusionOp 0 u P = Δ u P := by
  simp [convectionDiffusionOp_apply]

/-- Additivity of the convection-diffusion operator on $C^2$ functions. -/
theorem convectionDiffusionOp_add {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (P : EuclideanSpace ℝ (Fin d)) :
    convectionDiffusionOp v (u₁ + u₂) P =
      convectionDiffusionOp v u₁ P + convectionDiffusionOp v u₂ P := by
  have hd₁ : DifferentiableAt ℝ u₁ P := hu₁.contDiffAt.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ u₂ P := hu₂.contDiffAt.differentiableAt (by norm_num)
  simp only [convectionDiffusionOp_apply, hu₁.contDiffAt.laplacian_add hu₂.contDiffAt,
    TauCeti.gradient_add hd₁ hd₂, inner_add_left]
  ring

/-- Scalar homogeneity of the convection-diffusion operator on $C^2$ functions. -/
theorem convectionDiffusionOp_smul {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (P : EuclideanSpace ℝ (Fin d)) :
    convectionDiffusionOp v (c • u) P = c * convectionDiffusionOp v u P := by
  simp only [convectionDiffusionOp_apply, laplacian_smul c hu.contDiffAt, smul_eq_mul,
    TauCeti.gradient_const_smul, RCLike.conj_to_real, real_inner_smul_left]
  ring

/-- Linearity of the convection-diffusion operator over finite linear combinations of $C^2$
functions. -/
theorem convectionDiffusionOp_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hu : ∀ j ∈ s, ContDiff ℝ 2 (u j))
    (P : EuclideanSpace ℝ (Fin d)) :
    convectionDiffusionOp v (fun Q ↦ ∑ j ∈ s, a j * u j Q) P =
      ∑ j ∈ s, a j * convectionDiffusionOp v (u j) P := by
  classical
  induction s using Finset.induction with
  | empty => simp [convectionDiffusionOp_apply]
  | @insert j₀ s hj₀ ih =>
      have hu₀ : ContDiff ℝ 2 (u j₀) := hu j₀ (Finset.mem_insert_self j₀ s)
      have hus : ∀ j ∈ s, ContDiff ℝ 2 (u j) := fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
      have hsmul : ContDiff ℝ 2 (a j₀ • u j₀) := hu₀.const_smul (a j₀)
      have hsum : ContDiff ℝ 2 (fun Q ↦ ∑ j ∈ s, a j * u j Q) :=
        ContDiff.sum fun j hj ↦ contDiff_const.mul (hus j hj)
      have hfun : (fun Q ↦ ∑ j ∈ insert j₀ s, a j * u j Q) =
          (a j₀ • u j₀) + (fun Q ↦ ∑ j ∈ s, a j * u j Q) := by
        ext Q; simp [Finset.sum_insert hj₀, Pi.smul_apply, smul_eq_mul]
      rw [hfun, convectionDiffusionOp_add v hsmul hsum P, convectionDiffusionOp_smul v (a j₀) hu₀ P,
        ih hus, Finset.sum_insert hj₀]

/-- Normal (directional) derivative $\partial_\nu u(P) = \langle \nabla u(P), \vec{\nu}(P) \rangle$
with respect to a vector field $\vec{\nu}$ on `EuclideanSpace ℝ (Fin d)`. -/
def normalDeriv {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪∇ u P, ν P⟫_ℝ

theorem normalDeriv_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : normalDeriv ν u = fun P ↦ ⟪∇ u P, ν P⟫_ℝ := by rfl

@[simp, grind =]
theorem normalDeriv_apply {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν u P = ⟪∇ u P, ν P⟫_ℝ := by rfl

/-- Additivity of `normalDeriv` at a point where both functions are differentiable. -/
theorem normalDeriv_add {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d)}
    (hu₁ : DifferentiableAt ℝ u₁ P) (hu₂ : DifferentiableAt ℝ u₂ P) :
    normalDeriv ν (u₁ + u₂) P = normalDeriv ν u₁ P + normalDeriv ν u₂ P := by
  simp [normalDeriv_apply, TauCeti.gradient_add hu₁ hu₂, inner_add_left]

/-- Scalar homogeneity of `normalDeriv`. -/
theorem normalDeriv_smul {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν (c • u) P = c * normalDeriv ν u P := by
  simp [normalDeriv_apply, TauCeti.gradient_const_smul, real_inner_smul_left]

/-- Linearity of `normalDeriv` over finite linear combinations of functions differentiable at $P$.
-/
theorem normalDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j ∈ s, DifferentiableAt ℝ (u j) P) :
    normalDeriv ν (fun Q ↦ ∑ j ∈ s, a j * u j Q) P =
      ∑ j ∈ s, a j * normalDeriv ν (u j) P := by
  classical
  induction s using Finset.induction with
  | empty => simp [normalDeriv_apply]
  | @insert j₀ s hj₀ ih =>
      have hu₀ : DifferentiableAt ℝ (u j₀) P := hu j₀ (Finset.mem_insert_self j₀ s)
      have hus : ∀ j ∈ s, DifferentiableAt ℝ (u j) P :=
        fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
      have hsum : DifferentiableAt ℝ (fun Q ↦ ∑ j ∈ s, a j * u j Q) P :=
        DifferentiableAt.fun_sum fun j hj ↦ (hus j hj).const_mul (a j)
      have hfun : (fun Q ↦ ∑ j ∈ insert j₀ s, a j * u j Q) =
          (a j₀ • u j₀) + (fun Q ↦ ∑ j ∈ s, a j * u j Q) := by
        ext Q; simp [Finset.sum_insert hj₀, Pi.smul_apply, smul_eq_mul]
      rw [hfun, normalDeriv_add ν (hu₀.const_smul (a j₀)) hsum,
        normalDeriv_smul ν (a j₀) (u j₀) P, ih hus, Finset.sum_insert hj₀]

/-- Mixed Dirichlet--Neumann boundary operator
$\mathcal{B}u(P) = \chi_{\Gamma_1}(P) u(P) + \chi_{\Gamma_2}(P) \partial_\nu u(P)$ associated with
subsets $\Gamma_1, \Gamma_2 \subseteq \mathbb{R}^d$ and normal vector field $\vec{\nu}$. -/
def mixedBoundaryOp {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Γ₁.indicator (fun _ ↦ (1 : ℝ)) P * u P +
    Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * normalDeriv ν u P

theorem mixedBoundaryOp_def {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    mixedBoundaryOp Γ₁ Γ₂ ν u = fun P ↦
      Γ₁.indicator (fun _ ↦ (1 : ℝ)) P * u P +
        Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * normalDeriv ν u P := by rfl

@[simp, grind =]
theorem mixedBoundaryOp_apply {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    mixedBoundaryOp Γ₁ Γ₂ ν u P =
      Γ₁.indicator (fun _ ↦ (1 : ℝ)) P * u P +
        Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * normalDeriv ν u P := by rfl

/-- On the Dirichlet portion $\Gamma_1$ of a disjoint boundary partition, `mixedBoundaryOp`
evaluates to the trace $u(P)$. -/
theorem mixedBoundaryOp_of_mem_left {d : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint Γ₁ Γ₂) (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₁) :
    mixedBoundaryOp Γ₁ Γ₂ ν u P = u P := by
  have hP₂ : P ∉ Γ₂ := Disjoint.notMem_of_mem_left hdisj hP
  simp [mixedBoundaryOp_apply, hP, hP₂]

/-- On the Neumann portion $\Gamma_2$ of a disjoint boundary partition, `mixedBoundaryOp`
evaluates to the normal derivative $\partial_\nu u(P)$. -/
theorem mixedBoundaryOp_of_mem_right {d : ℕ} {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint Γ₁ Γ₂) (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₂) :
    mixedBoundaryOp Γ₁ Γ₂ ν u P = normalDeriv ν u P := by
  have hP₁ : P ∉ Γ₁ := Disjoint.notMem_of_mem_right hdisj hP
  simp [mixedBoundaryOp_apply, hP₁, hP]

/-- Pure Dirichlet specialization: when $\Gamma_2 = \emptyset$ and $P \in \Gamma_1$, the mixed
boundary operator reduces to $u(P)$. -/
theorem mixedBoundaryOp_pure_dirichlet {d : ℕ} {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₁) :
    mixedBoundaryOp Γ₁ ∅ ν u P = u P :=
  mixedBoundaryOp_of_mem_left disjoint_bot_right ν u hP

/-- Pure Neumann specialization: when $\Gamma_1 = \emptyset$ and $P \in \Gamma_2$, the mixed
boundary operator reduces to $\partial_\nu u(P)$. -/
theorem mixedBoundaryOp_pure_neumann {d : ℕ} {Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) {P : EuclideanSpace ℝ (Fin d)} (hP : P ∈ Γ₂) :
    mixedBoundaryOp ∅ Γ₂ ν u P = normalDeriv ν u P :=
  mixedBoundaryOp_of_mem_right disjoint_bot_left ν u hP

/-- Additivity of `mixedBoundaryOp` at a point where both functions are differentiable. -/
theorem mixedBoundaryOp_add {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d)}
    (hu₁ : DifferentiableAt ℝ u₁ P) (hu₂ : DifferentiableAt ℝ u₂ P) :
    mixedBoundaryOp Γ₁ Γ₂ ν (u₁ + u₂) P =
      mixedBoundaryOp Γ₁ Γ₂ ν u₁ P + mixedBoundaryOp Γ₁ Γ₂ ν u₂ P := by
  simp only [mixedBoundaryOp_apply, Pi.add_apply, normalDeriv_add ν hu₁ hu₂]; ring

/-- Scalar homogeneity of `mixedBoundaryOp`. -/
theorem mixedBoundaryOp_smul {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    mixedBoundaryOp Γ₁ Γ₂ ν (c • u) P = c * mixedBoundaryOp Γ₁ Γ₂ ν u P := by
  simp only [mixedBoundaryOp_apply, Pi.smul_apply, smul_eq_mul, normalDeriv_smul]; ring

/-- Linearity of `mixedBoundaryOp` over finite linear combinations of functions differentiable at
$P$. -/
theorem mixedBoundaryOp_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (a : ι → ℝ)
    {u : ι → EuclideanSpace ℝ (Fin d) → ℝ} {P : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ j ∈ s, DifferentiableAt ℝ (u j) P) :
    mixedBoundaryOp Γ₁ Γ₂ ν (fun Q ↦ ∑ j ∈ s, a j * u j Q) P =
      ∑ j ∈ s, a j * mixedBoundaryOp Γ₁ Γ₂ ν (u j) P := by
  simp only [mixedBoundaryOp_apply, normalDeriv_sum s ν a hu, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise classical solution predicate for the stationary convection-diffusion boundary value
problem $\mathcal{L}u = f$ in $\Omega$ and $\mathcal{B}u = g$ on $\partial\Omega$. -/
def IsClassicalConvectionDiffusionSol {d : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ P ∈ Ω, convectionDiffusionOp v u P = f P) ∧
    (∀ P ∈ frontier Ω, mixedBoundaryOp Γ₁ Γ₂ ν u P = g P)

theorem isClassicalConvectionDiffusionSol_def {d : ℕ}
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalConvectionDiffusionSol Ω Γ₁ Γ₂ v ν f g u =
      ((∀ P ∈ Ω, convectionDiffusionOp v u P = f P) ∧
        (∀ P ∈ frontier Ω, mixedBoundaryOp Γ₁ Γ₂ ν u P = g P)) := by rfl

@[simp, grind =]
theorem isClassicalConvectionDiffusionSol_iff {d : ℕ}
    (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (v ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalConvectionDiffusionSol Ω Γ₁ Γ₂ v ν f g u ↔
      (∀ P ∈ Ω, convectionDiffusionOp v u P = f P) ∧
        (∀ P ∈ frontier Ω, mixedBoundaryOp Γ₁ Γ₂ ν u P = g P) := by rfl

end Operators

/-! ### MultiQuadric Radial Basis Functions and Exact Calculus Identities -/

section MultiQuadric

/-- Univariate MultiQuadric radial profile $\phi(r) = \sqrt{1 + (\varepsilon r)^2}$ with shape
parameter $\varepsilon \in \mathbb{R}$. -/
def mqProfile (ε r : ℝ) : ℝ := √(1 + (ε * r) ^ 2)

theorem mqProfile_def (ε : ℝ) : mqProfile ε = fun r ↦ √(1 + (ε * r) ^ 2) := by rfl

@[simp, grind =]
theorem mqProfile_apply (ε r : ℝ) : mqProfile ε r = √(1 + (ε * r) ^ 2) := by rfl

/-- Fractional-power representation $\phi(r) = (1 + (\varepsilon r)^2)^{1/2}$ of the MultiQuadric
profile. -/
theorem mqProfile_eq_rpow (ε r : ℝ) :
    mqProfile ε r = (1 + (ε * r) ^ 2) ^ (1 / 2 : ℝ) := by
  rw [mqProfile_apply, Real.sqrt_eq_rpow]

/-- Strict positivity of the MultiQuadric profile for all $\varepsilon, r \in \mathbb{R}$. -/
theorem mqProfile_pos (ε r : ℝ) : 0 < mqProfile ε r :=
  Real.sqrt_pos.mpr (by positivity)

/-- Even symmetry $\phi(-r) = \phi(r)$ of the MultiQuadric radial profile. -/
theorem mqProfile_even (ε r : ℝ) : mqProfile ε (-r) = mqProfile ε r := by
  simp [mqProfile_apply]

/-- Infinite smoothness ($C^\infty$) of the univariate MultiQuadric profile on $\mathbb{R}$. -/
theorem contDiff_mqProfile (ε : ℝ) : ContDiff ℝ ⊤ (mqProfile ε) :=
  (contDiff_const.add ((contDiff_const.mul contDiff_id).pow 2)).sqrt fun _ ↦ by positivity

/-- Shifted MultiQuadric radial basis function $\phi_C(P) = \phi(\|P - C\|)$ centered at
$C \in \mathbb{R}^d$ with shape parameter $\varepsilon \in \mathbb{R}$. -/
def mqRBF {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) : ℝ := mqProfile ε ‖P - C‖

theorem mqRBF_def {d : ℕ} (ε : ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    mqRBF ε C = fun P ↦ mqProfile ε ‖P - C‖ := by rfl

@[simp, grind =]
theorem mqRBF_apply {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    mqRBF ε C P = mqProfile ε ‖P - C‖ := by rfl

/-- Fractional-power representation $\phi_C(P) = (1 + \varepsilon^2 \|P - C\|^2)^{1/2}$ of the
MultiQuadric radial basis function. -/
theorem mqRBF_eq_rpow {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    mqRBF ε C P = (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [mqRBF_apply, mqProfile_eq_rpow, mul_pow]

/-- Symmetry $\phi_C(P) = \phi_P(C)$ of the MultiQuadric kernel in center and evaluation point. -/
theorem mqRBF_comm {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    mqRBF ε C P = mqRBF ε P C := by simp [mqRBF_apply, norm_sub_rev]

/-- At the center $P = C$, the MultiQuadric radial basis function evaluates to $1$. -/
theorem mqRBF_self {d : ℕ} (ε : ℝ) (C : EuclideanSpace ℝ (Fin d)) : mqRBF ε C C = 1 := by
  simp [mqRBF_apply]

private lemma hasDerivAt_one_add_mul_sq (ε r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + (ε * t) ^ 2) (2 * ε ^ 2 * r) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ε * t) ε r := by simpa using (hasDerivAt_id r).const_mul ε
  have h3 : (fun t : ℝ ↦ 1 + (ε * t) ^ 2) = fun t ↦ 1 + (ε * t) * (ε * t) := by ext t; ring
  rw [h3]; convert (h1.fun_mul h1).const_add 1 using 1; ring

private lemma hasDerivAt_mqProfile_rpow (ε s r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + (ε * t) ^ 2) ^ s)
      (2 * s * ε ^ 2 * r * (1 + (ε * r) ^ 2) ^ (s - 1)) r := by
  have hpos : (1 + (ε * r) ^ 2) ≠ 0 := by positivity
  convert (hasDerivAt_one_add_mul_sq ε r).rpow_const (Or.inl hpos) using 1; ring

/-- Exact first derivative $\phi'(r) = \varepsilon^2 r (1 + (\varepsilon r)^2)^{-1/2}$ of the
MultiQuadric profile. -/
theorem deriv_mqProfile (ε r : ℝ) :
    deriv (mqProfile ε) r = ε ^ 2 * r * (1 + (ε * r) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hfun : mqProfile ε = fun t ↦ (1 + (ε * t) ^ 2) ^ (1 / 2 : ℝ) := funext (mqProfile_eq_rpow ε)
  rw [hfun, (hasDerivAt_mqProfile_rpow ε (1 / 2 : ℝ) r).deriv]
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]; ring

/-- Radial first-derivative quotient
$\phi'(r) / r = \varepsilon^2 (1 + (\varepsilon r)^2)^{-1/2}$ for $r \neq 0$. -/
theorem deriv_mqProfile_div_self (ε : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (mqProfile ε) r / r = ε ^ 2 * (1 + (ε * r) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [deriv_mqProfile, mul_assoc, mul_comm r, ← mul_assoc, mul_div_cancel_right₀ _ hr]

/-- Exact second derivative
$\phi''(r) = -\varepsilon^4 r^2 (1 + (\varepsilon r)^2)^{-3/2}
+ \varepsilon^2 (1 + (\varepsilon r)^2)^{-1/2}$ of the MultiQuadric profile. -/
theorem deriv_deriv_mqProfile (ε r : ℝ) :
    deriv (deriv (mqProfile ε)) r =
      -ε ^ 4 * r ^ 2 * (1 + (ε * r) ^ 2) ^ (-(3 / 2 : ℝ)) +
        ε ^ 2 * (1 + (ε * r) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hfun : deriv (mqProfile ε) =
      fun t ↦ (ε ^ 2 * t) * (1 + (ε * t) ^ 2) ^ (-(1 / 2 : ℝ)) := funext (deriv_mqProfile ε)
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ ε ^ 2 * t) (ε ^ 2) r := by
    simpa using (hasDerivAt_id r).const_mul (ε ^ 2)
  have hpow := hasDerivAt_mqProfile_rpow ε (-(1 / 2 : ℝ)) r
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp] at hpow
  rw [(hlin.fun_mul hpow).deriv]; ring

private def mqSqAux (ε s : ℝ) : ℝ := (1 + ε ^ 2 * s) ^ (1 / 2 : ℝ)

private lemma mqRBF_eq_comp_norm_sq {d : ℕ} (ε : ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    mqRBF ε C = mqSqAux ε ∘ (fun P ↦ ‖P - C‖ ^ 2) := funext (mqRBF_eq_rpow ε C)

private lemma hasDerivAt_mqSqAux_rpow (ε p : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    HasDerivAt (fun t : ℝ ↦ (1 + ε ^ 2 * t) ^ p)
      (p * ε ^ 2 * (1 + ε ^ 2 * s) ^ (p - 1)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 + ε ^ 2 * t) (ε ^ 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (ε ^ 2)).const_add 1
  convert hlin.rpow_const (Or.inl hs.ne') using 1; ring

private lemma hasDerivAt_mqSqAux (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    HasDerivAt (mqSqAux ε) ((1 / 2 : ℝ) * ε ^ 2 * (1 + ε ^ 2 * s) ^ (-(1 / 2 : ℝ))) s := by
  have h := hasDerivAt_mqSqAux_rpow ε (1 / 2 : ℝ) hs
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rwa [hexp] at h

private lemma deriv_mqSqAux (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    deriv (mqSqAux ε) s = (1 / 2 : ℝ) * ε ^ 2 * (1 + ε ^ 2 * s) ^ (-(1 / 2 : ℝ)) :=
  (hasDerivAt_mqSqAux ε hs).deriv

private lemma deriv_deriv_mqSqAux (ε : ℝ) {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    deriv (deriv (mqSqAux ε)) s = -(1 / 4 : ℝ) * ε ^ 4 * (1 + ε ^ 2 * s) ^ (-(3 / 2 : ℝ)) := by
  have hev : deriv (mqSqAux ε) =ᶠ[𝓝 s]
      fun t ↦ ((1 / 2 : ℝ) * ε ^ 2) * (1 + ε ^ 2 * t) ^ (-(1 / 2 : ℝ)) := by
    have hcont : Continuous (fun t : ℝ ↦ 1 + ε ^ 2 * t) := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hs] with t ht
    rw [deriv_mqSqAux ε ht]
  rw [hev.deriv_eq]
  have hpow := hasDerivAt_mqSqAux_rpow ε (-(1 / 2 : ℝ)) hs
  have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hexp] at hpow
  rw [(hpow.const_mul ((1 / 2 : ℝ) * ε ^ 2)).deriv]; ring

private lemma contDiffAt_mqSqAux (ε : ℝ) {n : WithTop ℕ∞} {s : ℝ} (hs : 0 < 1 + ε ^ 2 * s) :
    ContDiffAt ℝ n (mqSqAux ε) s :=
  (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hs.ne'

/-- Infinite smoothness ($C^\infty$) of the MultiQuadric radial basis function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_mqRBF {d : ℕ} (ε : ℝ) (C : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (mqRBF ε C) := by
  rw [contDiff_iff_contDiffAt]; intro P; rw [mqRBF_eq_comp_norm_sq]
  have hpos : 0 < 1 + ε ^ 2 * ‖P - C‖ ^ 2 := by positivity
  exact (contDiffAt_mqSqAux ε hpos).comp P
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ m ∈ s, AnalyticAt ℝ (f m) x₀) :
    AnalyticAt ℝ (fun x ↦ ∑ m ∈ s, f m x) x₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)))
  | @insert m₀ s hm₀ ih =>
      have heq : (fun x ↦ ∑ m ∈ insert m₀ s, f m x) =
          fun x ↦ f m₀ x + ∑ m ∈ s, f m x := funext fun _ ↦ Finset.sum_insert hm₀
      rw [heq]
      exact (hf m₀ (Finset.mem_insert_self m₀ s)).fun_add
        (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma analyticAt_norm_sq_sub {d : ℕ} (C P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - C‖ ^ 2) P₀ := by
  have hfun : (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - C‖ ^ 2) =
      fun P ↦ ∑ m : Fin d, ((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) P -
        C m) ^ 2 := by ext P; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hfun]
  refine analyticAt_finset_sum Finset.univ fun m _ ↦ ?_
  have hlin := ((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).analyticAt P₀).fun_sub
    (analyticAt_const (v := C m))
  simpa [sq] using hlin.fun_mul hlin

private lemma analyticAt_one_add_mul_norm_sq_rpow {d : ℕ} (ε s : ℝ)
    (C P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ s) P₀ := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun P ↦ 1 + ε ^ 2 * ‖P - C‖ ^ 2
  have hg : AnalyticAt ℝ g P₀ :=
    analyticAt_const.fun_add (analyticAt_const.fun_mul (analyticAt_norm_sq_sub C P₀))
  have hpos : 0 < g P₀ := by dsimp [g]; positivity
  have hexp : AnalyticAt ℝ (fun P ↦ Real.exp (((Real.log ∘ g) P) * s)) P₀ :=
    (((analyticAt_log hpos).comp hg).fun_mul analyticAt_const).rexp'
  refine hexp.congr (Filter.Eventually.of_forall fun P ↦ ?_)
  have hPpos : 0 < g P := by dsimp [g]; positivity
  exact (Real.rpow_def_of_pos hPpos s).symm

/-- Real analyticity of the MultiQuadric radial basis function `P ↦ mqRBF ε C P` at every point
$P_0 \in \mathbb{R}^d$, including at the center $P_0 = C$. -/
theorem analyticAt_mqRBF {d : ℕ} (ε : ℝ) (C P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (mqRBF ε C) P₀ := by
  rw [funext (mqRBF_eq_rpow ε C)]
  exact analyticAt_one_add_mul_norm_sq_rpow ε (1 / 2 : ℝ) C P₀

/-- Real analyticity of the MultiQuadric radial basis function `C ↦ mqRBF ε C P` with respect to
the center variable at every $C_0 \in \mathbb{R}^d$. -/
theorem analyticAt_mqRBF_center {d : ℕ} (ε : ℝ) (P C₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun C ↦ mqRBF ε C P) C₀ := by
  rw [show (fun C ↦ mqRBF ε C P) = mqRBF ε P from funext fun C ↦ mqRBF_comm ε C P]
  exact analyticAt_mqRBF ε P C₀

/-- Everywhere-valid gradient formula
$\nabla \phi_C(P) = \varepsilon^2 (1 + \varepsilon^2 \|P - C\|^2)^{-1/2} (P - C)$, holding for all
$C, P \in \mathbb{R}^d$ including $P = C$. -/
theorem gradient_mqRBF {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    ∇ (mqRBF ε C) P =
      (ε ^ 2 * (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(1 / 2 : ℝ))) • (P - C) := by
  rw [mqRBF_eq_comp_norm_sq]
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun Q ↦ ‖Q - C‖ ^ 2
  have hpos : 0 < 1 + ε ^ 2 * q P := by dsimp [q]; positivity
  have hgrad := HasDerivAt.comp_hasGradientAt (g := q) (x := P)
    (hasDerivAt_mqSqAux ε hpos) (TauCeti.hasGradientAt_norm_sq_sub C P)
  rw [hgrad.gradient, smul_smul]; congr 1; dsimp [q]; ring

/-- Everywhere-valid Laplacian formula
$\Delta \phi_C(P) = -\varepsilon^4 \|P - C\|^2 (1 + \varepsilon^2 \|P - C\|^2)^{-3/2}
+ d \varepsilon^2 (1 + \varepsilon^2 \|P - C\|^2)^{-1/2}$, holding for all
$C, P \in \mathbb{R}^d$ including $P = C$. -/
theorem laplacian_mqRBF {d : ℕ} (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    Δ (mqRBF ε C) P =
      -ε ^ 4 * ‖P - C‖ ^ 2 * (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
        (d : ℝ) * ε ^ 2 * (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [mqRBF_eq_comp_norm_sq]
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun Q ↦ ‖Q - C‖ ^ 2
  have hpos : 0 < 1 + ε ^ 2 * q P := by dsimp [q]; positivity
  have hF : ContDiffAt ℝ 2 (mqSqAux ε) (q P) := contDiffAt_mqSqAux ε hpos
  have hq : ContDiffAt ℝ 2 q P := ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffAt
  rw [hF.laplacian_comp hq]
  have hlap_q : Δ q P = 2 * (d : ℝ) := by
    have hshift : q = fun Q ↦ (fun X : EuclideanSpace ℝ (Fin d) ↦ ‖X‖ ^ 2) (Q + -C) := by
      ext Q; simp [q, sub_eq_add_neg]
    rw [hshift, congrFun (TauCeti.laplacian_comp_add_right
      (fun X : EuclideanSpace ℝ (Fin d) ↦ ‖X‖ ^ 2) (-C)) P]
    simp [TauCeti.laplacian_norm_sq]
  rw [deriv_mqSqAux ε hpos, deriv_deriv_mqSqAux ε hpos, TauCeti.gradient_norm_sq_sub C P,
    hlap_q, norm_smul, Real.norm_ofNat, mul_pow]
  dsimp [q]; ring

/-- Everywhere-valid action of the convection-diffusion operator on a MultiQuadric radial basis
function:
$\mathcal{L}\phi_C(P) = -\varepsilon^4 \|P - C\|^2 (1 + \varepsilon^2 \|P - C\|^2)^{-3/2}
+ (d + \langle P - C, \vec{v}(P) \rangle) \varepsilon^2 (1 + \varepsilon^2 \|P - C\|^2)^{-1/2}$. -/
theorem convectionDiffusionOp_mqRBF {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    convectionDiffusionOp v (mqRBF ε C) P =
      -ε ^ 4 * ‖P - C‖ ^ 2 * (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
        ((d : ℝ) + ⟪P - C, v P⟫_ℝ) * ε ^ 2 *
          (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [convectionDiffusionOp_apply, laplacian_mqRBF, gradient_mqRBF, real_inner_smul_left]; ring

/-- Everywhere-valid action of the mixed boundary operator on a MultiQuadric radial basis
function:
$\mathcal{B}\phi_C(P) = \chi_{\Gamma_1}(P) (1 + \varepsilon^2 \|P - C\|^2)^{1/2}
+ \chi_{\Gamma_2}(P) \langle P - C, \vec{\nu}(P) \rangle \varepsilon^2
(1 + \varepsilon^2 \|P - C\|^2)^{-1/2}$. -/
theorem mixedBoundaryOp_mqRBF {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (C P : EuclideanSpace ℝ (Fin d)) :
    mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) P =
      Γ₁.indicator (fun _ ↦ (1 : ℝ)) P * (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (1 / 2 : ℝ) +
        Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * ⟪P - C, ν P⟫_ℝ * ε ^ 2 *
          (1 + ε ^ 2 * ‖P - C‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [mixedBoundaryOp_apply, mqRBF_eq_rpow, normalDeriv_apply, gradient_mqRBF,
    real_inner_smul_left]; ring

private lemma analyticAt_inner_sub_center {d : ℕ} (P W C₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun C : EuclideanSpace ℝ (Fin d) ↦ ⟪P - C, W⟫_ℝ) C₀ := by
  have hlin : (fun C : EuclideanSpace ℝ (Fin d) ↦ ⟪P - C, W⟫_ℝ) =
      fun C ↦ ⟪P, W⟫_ℝ - (innerSL ℝ W) C := by ext C; simp [inner_sub_left, real_inner_comm]
  rw [hlin]; exact analyticAt_const.fun_sub ((innerSL ℝ W).analyticAt C₀)

/-- For any fixed evaluation point $P \in \mathbb{R}^d$, the dual interior collocation function
`C ↦ convectionDiffusionOp v (mqRBF ε C) P` is real analytic at every center $C_0 \in \mathbb{R}^d$.
-/
theorem analyticAt_convectionDiffusionOp_mqRBF_center {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (P C₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun C ↦ convectionDiffusionOp v (mqRBF ε C) P) C₀ := by
  have hfun : (fun C ↦ convectionDiffusionOp v (mqRBF ε C) P) =
      fun C ↦ (-ε ^ 4 * ‖C - P‖ ^ 2) * (1 + ε ^ 2 * ‖C - P‖ ^ 2) ^ (-(3 / 2 : ℝ)) +
        (((d : ℝ) + ⟪P - C, v P⟫_ℝ) * ε ^ 2) *
          (1 + ε ^ 2 * ‖C - P‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext C; rw [convectionDiffusionOp_mqRBF, norm_sub_rev P C]
  rw [hfun]
  have h1 := ((analyticAt_const (v := -ε ^ 4)).fun_mul (analyticAt_norm_sq_sub P C₀)).fun_mul
    (analyticAt_one_add_mul_norm_sq_rpow ε (-(3 / 2 : ℝ)) P C₀)
  have h2 := (((analyticAt_const (v := (d : ℝ))).fun_add
    (analyticAt_inner_sub_center P (v P) C₀)).fun_mul (analyticAt_const (v := ε ^ 2))).fun_mul
    (analyticAt_one_add_mul_norm_sq_rpow ε (-(1 / 2 : ℝ)) P C₀)
  exact h1.fun_add h2

/-- For any fixed boundary point $P \in \mathbb{R}^d$, the dual boundary collocation function
`C ↦ mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) P` is real analytic at every center
$C_0 \in \mathbb{R}^d$. -/
theorem analyticAt_mixedBoundaryOp_mqRBF_center {d : ℕ}
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (P C₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun C ↦ mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) P) C₀ := by
  have hfun : (fun C ↦ mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) P) =
      fun C ↦ Γ₁.indicator (fun _ ↦ (1 : ℝ)) P *
          (1 + ε ^ 2 * ‖C - P‖ ^ 2) ^ (1 / 2 : ℝ) +
        ((Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * ε ^ 2) * ⟪P - C, ν P⟫_ℝ) *
          (1 + ε ^ 2 * ‖C - P‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    ext C; rw [mixedBoundaryOp_mqRBF, norm_sub_rev P C]; ring
  rw [hfun]
  have h1 := (analyticAt_const (v := Γ₁.indicator (fun _ ↦ (1 : ℝ)) P)).fun_mul
    (analyticAt_one_add_mul_norm_sq_rpow ε (1 / 2 : ℝ) P C₀)
  have h2 := ((analyticAt_const (v := Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * ε ^ 2)).fun_mul
    (analyticAt_inner_sub_center P (ν P) C₀)).fun_mul
    (analyticAt_one_add_mul_norm_sq_rpow ε (-(1 / 2 : ℝ)) P C₀)
  exact h1.fun_add h2

/-- Off-center radial-quotient form $\nabla \phi_C(P) = (\phi'(\|P - C\|) / \|P - C\|) (P - C)$ for
$P \neq C$. -/
theorem gradient_mqRBF_of_ne {d : ℕ} (ε : ℝ) {C P : EuclideanSpace ℝ (Fin d)} (hPC : P ≠ C) :
    ∇ (mqRBF ε C) P = (deriv (mqProfile ε) ‖P - C‖ / ‖P - C‖) • (P - C) := by
  have hr : ‖P - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPC)
  rw [gradient_mqRBF, deriv_mqProfile_div_self ε hr, mul_pow]

/-- Off-center radial-quotient form
$\Delta \phi_C(P) = \phi''(\|P - C\|) + (d - 1) \phi'(\|P - C\|) / \|P - C\|$ for $P \neq C$. -/
theorem laplacian_mqRBF_of_ne {d : ℕ} (ε : ℝ) {C P : EuclideanSpace ℝ (Fin d)} (hPC : P ≠ C) :
    Δ (mqRBF ε C) P =
      deriv (deriv (mqProfile ε)) ‖P - C‖ +
        ((d : ℝ) - 1) * (deriv (mqProfile ε) ‖P - C‖ / ‖P - C‖) := by
  have hr : ‖P - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPC)
  rw [laplacian_mqRBF, deriv_deriv_mqProfile, deriv_mqProfile_div_self ε hr, mul_pow]; ring

/-- Off-center radial-quotient form
$\mathcal{L}\phi_C(P) = \phi''(\|P - C\|)
+ (d - 1 + \langle P - C, \vec{v}(P) \rangle) \phi'(\|P - C\|) / \|P - C\|$ for $P \neq C$. -/
theorem convectionDiffusionOp_mqRBF_of_ne {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) {C P : EuclideanSpace ℝ (Fin d)} (hPC : P ≠ C) :
    convectionDiffusionOp v (mqRBF ε C) P =
      deriv (deriv (mqProfile ε)) ‖P - C‖ +
        ((d : ℝ) - 1 + ⟪P - C, v P⟫_ℝ) * (deriv (mqProfile ε) ‖P - C‖ / ‖P - C‖) := by
  have hr : ‖P - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPC)
  rw [convectionDiffusionOp_mqRBF, deriv_deriv_mqProfile, deriv_mqProfile_div_self ε hr, mul_pow]
  ring

/-- Off-center radial-quotient form
$\mathcal{B}\phi_C(P) = \chi_{\Gamma_1}(P) \phi(\|P - C\|)
+ \chi_{\Gamma_2}(P) \langle P - C, \vec{\nu}(P) \rangle \phi'(\|P - C\|) / \|P - C\|$ for
$P \neq C$. -/
theorem mixedBoundaryOp_mqRBF_of_ne {d : ℕ} (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) {C P : EuclideanSpace ℝ (Fin d)} (hPC : P ≠ C) :
    mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε C) P =
      Γ₁.indicator (fun _ ↦ (1 : ℝ)) P * mqProfile ε ‖P - C‖ +
        Γ₂.indicator (fun _ ↦ (1 : ℝ)) P * ⟪P - C, ν P⟫_ℝ *
          (deriv (mqProfile ε) ‖P - C‖ / ‖P - C‖) := by
  have hr : ‖P - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPC)
  rw [mixedBoundaryOp_mqRBF, mqProfile_eq_rpow, deriv_mqProfile_div_self ε hr, mul_pow]; ring

end MultiQuadric

/-! ### MultiQuadric Kansa Trial Space and Collocation Linear System -/

section KansaSystem

/-- MultiQuadric Kansa trial expansion $u_N(P) = \sum_{j=1}^N a_j \phi_{C_j}(P)$ with centers
`C : Fin N → EuclideanSpace ℝ (Fin d)` and expansion coefficients `a : Fin N → ℝ`. -/
def mqTrialFun {d N : ℕ} (ε : ℝ) (C : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j, a j * mqRBF ε (C j) P

theorem mqTrialFun_def {d N : ℕ} (ε : ℝ) (C : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) :
    mqTrialFun ε C a = fun P ↦ ∑ j, a j * mqRBF ε (C j) P := by rfl

@[simp, grind =]
theorem mqTrialFun_apply {d N : ℕ} (ε : ℝ) (C : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) : mqTrialFun ε C a P = ∑ j, a j * mqRBF ε (C j) P := by rfl

/-- Every MultiQuadric trial function $u_N$ is infinitely smooth ($C^\infty$) on $\mathbb{R}^d$. -/
theorem contDiff_mqTrialFun {d N : ℕ} (ε : ℝ) (C : Fin N → EuclideanSpace ℝ (Fin d))
    (a : Fin N → ℝ) : ContDiff ℝ ⊤ (mqTrialFun ε C a) := by
  rw [mqTrialFun_def]; exact ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_mqRBF ε (C j))

/-- Unsymmetric MultiQuadric Kansa collocation matrix $K_N \in \mathbb{R}^{N \times N}$ whose
first $N_I$ rows evaluate the interior convection-diffusion operator $\mathcal{L}\phi_{C_j}(P_i)$
and whose remaining rows evaluate the mixed boundary operator $\mathcal{B}\phi_{C_j}(P_k)$. -/
def kansaMatrix {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε (C j)) (P i)
    else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε (C j)) (P i)

theorem kansaMatrix_def {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix v Γ₁ Γ₂ ν ε N_I P C = Matrix.of fun (i j : Fin N) ↦
      if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε (C j)) (P i)
      else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε (C j)) (P i) := by rfl

@[simp, grind =]
theorem kansaMatrix_apply {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    kansaMatrix v Γ₁ Γ₂ ν ε N_I P C i j =
      if (i : ℕ) < N_I then convectionDiffusionOp v (mqRBF ε (C j)) (P i)
      else mixedBoundaryOp Γ₁ Γ₂ ν (mqRBF ε (C j)) (P i) := by rfl

/-- Right-hand side collocation vector sampling the interior source $f(P_i)$ for $(i : \mathbb{N})
< N_I$ and the boundary datum $g(P_k)$ for $N_I \le (k : \mathbb{N})$. -/
def kansaRHS {d N : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) (N_I : ℕ)
    (P : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N → ℝ :=
  fun (i : Fin N) ↦ if (i : ℕ) < N_I then f (P i) else g (P i)

theorem kansaRHS_def {d N : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) (N_I : ℕ)
    (P : Fin N → EuclideanSpace ℝ (Fin d)) :
    kansaRHS f g N_I P = fun (i : Fin N) ↦ if (i : ℕ) < N_I then f (P i) else g (P i) := by rfl

@[simp, grind =]
theorem kansaRHS_apply {d N : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) (N_I : ℕ)
    (P : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    kansaRHS f g N_I P i = if (i : ℕ) < N_I then f (P i) else g (P i) := by rfl

/-- Matrix-vector product $(K_N a)_i$ equals the interior operator $\mathcal{L}u_N(P_i)$ on
interior indices and the boundary operator $\mathcal{B}u_N(P_i)$ on boundary indices. -/
theorem kansaMatrix_mulVec {d N : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) (i : Fin N) :
    (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).mulVec a i =
      if (i : ℕ) < N_I then convectionDiffusionOp v (mqTrialFun ε C a) (P i)
      else mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε C a) (P i) := by
  have hmul : (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).mulVec a i =
      ∑ j : Fin N, kansaMatrix v Γ₁ Γ₂ ν ε N_I P C i j * a j := rfl
  rw [hmul]; split_ifs with hi
  · rw [mqTrialFun_def,
      convectionDiffusionOp_sum Finset.univ v a
        (fun j _ ↦ (contDiff_mqRBF ε (C j)).of_le le_top) (P i)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [kansaMatrix_apply, hi, mul_comm]
  · rw [mqTrialFun_def,
      mixedBoundaryOp_sum Finset.univ Γ₁ Γ₂ ν a
        (fun j _ ↦ (contDiff_mqRBF ε (C j)).differentiable (by simp) (P i))]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [kansaMatrix_apply, hi, mul_comm]

/-- A coefficient vector $a \in \mathbb{R}^N$ solves the linear system $K_N a = \mathrm{rhs}$ if
and only if the trial function $u_N = \sum_{j=1}^N a_j \phi_{C_j}$ satisfies the interior PDE
collocation equations for $(i : \mathbb{N}) < N_I$ and the mixed boundary collocation equations for
$N_I \le (k : \mathbb{N})$. -/
theorem kansaMatrix_mulVec_eq_kansaRHS_iff {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) (a : Fin N → ℝ) :
    (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).mulVec a = kansaRHS f g N_I P ↔
      (∀ i : Fin N, (i : ℕ) < N_I →
        convectionDiffusionOp v (mqTrialFun ε C a) (P i) = f (P i)) ∧
      (∀ k : Fin N, N_I ≤ (k : ℕ) →
        mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε C a) (P k) = g (P k)) := by
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · have hi' := h i
      rwa [kansaMatrix_mulVec, kansaRHS_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot] at hi'
    · have hk' := h k
      have hnot : ¬ ((k : ℕ) < N_I) := not_lt.mpr hk
      simpa [kansaMatrix_mulVec, kansaRHS_apply, hnot] using hk'
  · rintro ⟨hI, hB⟩ i
    rw [kansaMatrix_mulVec, kansaRHS_apply]
    split_ifs with hi
    · exact hI i hi
    · exact hB i (not_lt.mp hi)

/-- Nonsingularity of the Kansa collocation matrix $K_N$ is equivalent to unique solvability of the
linear system $K_N a = b$ for every right-hand side vector $b \in \mathbb{R}^N$. -/
theorem isUnit_det_kansaMatrix_iff_existsUnique_mulVec {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) (P C : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det ↔
      ∀ b : Fin N → ℝ, ∃! a : Fin N → ℝ,
        (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).mulVec a = b := by
  set K := kansaMatrix v Γ₁ Γ₂ ν ε N_I P C
  rw [← K.isUnit_iff_isUnit_det]
  constructor
  · intro hK b
    have hinj : Function.Injective K.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hK
    obtain ⟨a, ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hK b
    exact ⟨a, ha, fun a' ha' ↦ hinj (ha'.trans ha.symm)⟩
  · intro hex
    exact Matrix.mulVec_surjective_iff_isUnit.mp fun b ↦ (hex b).exists

/-- Whenever $\det K_N$ is a unit, for every pair of interior and boundary right-hand side
functions $f, g : \mathbb{R}^d \to \mathbb{R}$ there exists a unique coefficient vector
$a \in \mathbb{R}^N$ solving the MultiQuadric Kansa collocation equations. -/
theorem existsUnique_collocation_of_isUnit_det_kansaMatrix {d N : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {N_I : ℕ} {P C : Fin N → EuclideanSpace ℝ (Fin d)}
    (hdet : IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃! a : Fin N → ℝ,
      (∀ i : Fin N, (i : ℕ) < N_I →
        convectionDiffusionOp v (mqTrialFun ε C a) (P i) = f (P i)) ∧
      (∀ k : Fin N, N_I ≤ (k : ℕ) →
        mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε C a) (P k) = g (P k)) := by
  have hex := (isUnit_det_kansaMatrix_iff_existsUnique_mulVec v Γ₁ Γ₂ ν ε N_I P C).mp hdet
    (kansaRHS f g N_I P)
  simpa only [kansaMatrix_mulVec_eq_kansaRHS_iff] using hex

/-- When the collocation nodes $P_1, \dots, P_N$ are pairwise distinct, nonsingularity of the
Kansa collocation matrix $K_N$ is equivalent to unique solvability of the collocation problem for
all interior and boundary data functions $f, g : \mathbb{R}^d \to \mathbb{R}$. -/
theorem isUnit_det_kansaMatrix_iff_existsUnique_collocation {d N : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℝ) (N_I : ℕ) {P : Fin N → EuclideanSpace ℝ (Fin d)}
    (hP : Function.Injective P) (C : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsUnit (kansaMatrix v Γ₁ Γ₂ ν ε N_I P C).det ↔
      ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, ∃! a : Fin N → ℝ,
        (∀ i : Fin N, (i : ℕ) < N_I →
          convectionDiffusionOp v (mqTrialFun ε C a) (P i) = f (P i)) ∧
        (∀ k : Fin N, N_I ≤ (k : ℕ) →
          mixedBoundaryOp Γ₁ Γ₂ ν (mqTrialFun ε C a) (P k) = g (P k)) := by
  constructor
  · exact existsUnique_collocation_of_isUnit_det_kansaMatrix
  · intro hcoll
    rw [isUnit_det_kansaMatrix_iff_existsUnique_mulVec]
    intro b
    classical
    let fn : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun Q ↦ if hQ : ∃ i : Fin N, P i = Q then b hQ.choose else 0
    have hfn : ∀ i : Fin N, fn (P i) = b i := by
      intro i; dsimp only [fn]; split_ifs with hex
      · exact congrArg b (hP hex.choose_spec)
      · exact absurd ⟨i, rfl⟩ hex
    have hrhs : kansaRHS fn fn N_I P = b := by ext i; simp [kansaRHS_apply, hfn i]
    rw [← hrhs]
    simpa only [kansaMatrix_mulVec_eq_kansaRHS_iff] using hcoll fn fn

end KansaSystem

end Papers.arxiv_2503_00963
