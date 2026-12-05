module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Visbech, Anders Melander, Allan Peter
   Engsig-Karup, "FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear
   water wave simulations", arXiv:2506.09435, https://arxiv.org/abs/2506.09435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2506_09435.PotentialFlow
public import TauCeti.Analysis.PDE.ClassicalSolution

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Spatial Spectral Element Discretization, Weak Variational Formulations, and Extruded Meshes

This module formalizes the spatial finite/spectral element discretization of the 3D fully nonlinear
(FNPF) and linearized (LPF) potential-flow water-wave equations under standard Lean axioms: $C^0$
piecewise-polynomial Lagrange spaces on tessellations, weak variational Laplace and homogeneous
Dirichlet lifting, weak kinematic and dynamic Zakharov free-surface forms with a sign discrepancy
counterexample, and vertically extruded prismatic meshes with parallel surface extraction.

## Main declarations

* **$C^0$ spectral element spaces**: `tessellationDomain`, `IsNonOverlappingTessellation`,
  `piecewiseLagrangeSpace`, `piecewiseLagrangeSpace_mono`, `finrank_planarLagrangePoly`,
  `absFirstCoord_mem_piecewiseLagrangeSpace`, `card_planarPrincipalLattice`,
  `finrank_spatialLagrangePoly`.
* **Weak Laplace & Dirichlet lifting**: `setL2Inner`, `laplaceBilinearForm`, `laplaceLinearForm`,
  `homogDirichletSubmodule`, `no_unconstrained_weakLaplace_of_nonconst_dirichlet`,
  `energyFormH1_eq_zero_of_spatialLaplacian_eq_zero`, `liftedGalerkinSolution`,
  `existsUnique_weakDiscreteDirichletLaplace_on_boundedDomain`,
  `discreteDirichletLaplace_energy_le_of_forall_eq_zero`,
  `existsUnique_discreteDirichletLaplace_on_boundedDomain`.
* **Weak Zakharov forms & counterexample**: `kinematicWeakForm`, `dynamicWeakForm`,
  `dynamicWeakFormPrinted`, `dynamicWeakForm_sub_dynamicWeakFormPrinted`,
  `IsZakharovFreeSurfaceOn.kinematicWeakForm_eq_zero`, `uniformStreamPotential`,
  `IsZakharovFreeSurfaceOn.dynamicWeakForm_eq_zero`, `dynamicWeakForm_uniformStream_eq_zero`,
  `kinematicWeakForm_unique_piecewiseLagrange`, `dynamicWeakFormPrinted_uniformStream_ne_zero`.
* **Extruded meshes & MPI extraction**: `verticalMeshUpdate`, `verticalMeshInverse`,
  `bijOn_verticalMeshUpdate_fnpfFluidDomain`, `ExtrudedNodeIndex`, `card_extrudedNodeIndex`,
  `surfaceToVolumeNode`, `extractSurfaceField`, `liftSurfaceFieldZero`, `extrudedRefSigma`,
  `extrudedPhysicalNode`, `extractSurfaceField_potential_eq_surfacePotential`,
  `extractSurfaceField_vertVel_eq_surfaceVertVel`, `columnMpiRank_surfaceToVolumeNode`.

## Source correspondence

* `Texts/Numerical_discretization.tex`, Section 3.1 (`\label{sec:num_dis}`, lines 10–20) & 3.2:
  non-overlapping tessellations, $C^0$ Lagrange spaces, and planar node count $(p+1)(p+2)/2$.
* `Texts/Numerical_discretization.tex`, Section 3.1.1 (`\label{eq:Laplace_weak}`, lines 24–33) &
  3.4 (Steps 4.2–4.3): weak Laplace forms, homogeneous test space, and Dirichlet Galerkin lifting.
* `Texts/Numerical_discretization.tex`, Section 3.1.1 (`\label{eq:free_surface_weak}`, lines 35–51):
  weak free-surface forms $F_k$, $F_d$, strong-to-weak consistency, and discrete uniqueness.
* `Texts/Numerical_discretization.tex`, Section 3.1.2 (`\label{fig:CoordinatePlot}`, lines 53–71) &
  3.4 (Steps 1, 4.1, 4.5): prismatic extrusion, vertical mesh update, surface extraction, and MPI.

## Formalization Notes

* In `Texts/Numerical_discretization.tex` (arXiv:2506.09435v1, Section 3.1.1, line 49), moving the
  strong Zakharov dynamic right-hand side of Equation (3) to the left-hand side retains
  $-\tfrac{1}{2} \widetilde{\nabla}\phi_\eta \cdot \widetilde{\nabla}\phi_\eta$
  (`dynamicWeakFormPrinted`) rather than $+\tfrac{1}{2}$ (`dynamicWeakForm`). On the steady uniform
  horizontal stream $\phi(x, y, z, t) = x - t / 2$, $\eta = 0$, $w_\eta = 0$, $\phi_\eta = x$,
  $\partial_t \phi_\eta = -1 / 2$ over $(0, 1)^2$ ($h = 1$), all strong Laplace and Zakharov
  equations hold and `dynamicWeakForm = 0`, while `dynamicWeakFormPrinted` against $\nu = 1 \in
  \mathcal{V}_{\Gamma^\eta}$ equals $-1 \neq 0$ (`dynamicWeakFormPrinted_uniformStream_ne_zero`).
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Set TopologicalSpace
open scoped Topology RealInnerProductSpace ENNReal

namespace Papers.arxiv_2506_09435

/-! ### 1. $C^0$ Piecewise-Polynomial Spectral Element Spaces -/

/-- Union $\bigcup_{E \in \mathcal{T}} E \subseteq \mathbb{R}^d$ covered by `elems`. -/
def tessellationDomain {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ E ∈ elems, E
/-- Defining formula for `tessellationDomain`. -/
theorem tessellationDomain_def {d : ℕ} (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    tessellationDomain elems = ⋃ E ∈ elems, E := by rfl
/-- Membership characterization for `tessellationDomain`. -/
@[simp, grind =] theorem mem_tessellationDomain {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ tessellationDomain elems ↔ ∃ E ∈ elems, x ∈ E := by simp [tessellationDomain_def]
/-- The domain of the empty tessellation is empty. -/
@[simp, grind =] theorem tessellationDomain_empty {d : ℕ} :
    tessellationDomain (∅ : Finset (Set (EuclideanSpace ℝ (Fin d)))) = ∅ := by
  simp [tessellationDomain_def]
/-- The domain of a singleton tessellation `{E}` is `E`. -/
@[simp, grind =] theorem tessellationDomain_singleton {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    tessellationDomain {E} = E := by simp [tessellationDomain_def]
/-- Every element `E ∈ elems` is contained in `tessellationDomain elems`. -/
theorem subset_tessellationDomain {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : E ∈ elems) : E ⊆ tessellationDomain elems :=
  fun _ hx ↦ mem_tessellationDomain.mpr ⟨E, hE, hx⟩
/-- Non-overlapping finite element tessellation: distinct elements have disjoint interiors. -/
def IsNonOverlappingTessellation {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) : Prop :=
  (elems : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint interior
/-- Defining formula for `IsNonOverlappingTessellation`. -/
theorem isNonOverlappingTessellation_def {d : ℕ} (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    IsNonOverlappingTessellation elems =
      (elems : Set (Set (EuclideanSpace ℝ (Fin d)))).PairwiseDisjoint interior := by rfl
/-- Unfolding equivalence for `IsNonOverlappingTessellation`. -/
@[grind =] theorem isNonOverlappingTessellation_iff {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} :
    IsNonOverlappingTessellation elems ↔ ∀ ⦃E₁⦄, E₁ ∈ elems → ∀ ⦃E₂⦄, E₂ ∈ elems → E₁ ≠ E₂ →
      Disjoint (interior E₁) (interior E₂) := by rfl
/-- The empty tessellation is non-overlapping. -/
@[simp] theorem isNonOverlappingTessellation_empty {d : ℕ} :
    IsNonOverlappingTessellation (∅ : Finset (Set (EuclideanSpace ℝ (Fin d)))) := by
  simp [isNonOverlappingTessellation_def]
/-- Any singleton tessellation `{E}` is non-overlapping. -/
@[simp] theorem isNonOverlappingTessellation_singleton {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    IsNonOverlappingTessellation {E} := by simp [isNonOverlappingTessellation_def]
/-- Distinct elements in a non-overlapping tessellation have disjoint interiors. -/
theorem IsNonOverlappingTessellation.disjoint_interior {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} (htess : IsNonOverlappingTessellation elems)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁ : E₁ ∈ elems) (h₂ : E₂ ∈ elems)
    (hne : E₁ ≠ E₂) : Disjoint (interior E₁) (interior E₂) := htess h₁ h₂ hne

private lemma continuous_eval_mvPolynomial {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p₁ p₂ hp₁ hp₂ => simp only [map_add]; exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp₁.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Globally continuous piecewise-polynomial Lagrange spectral element space
$\mathcal{V}_{\mathcal{D}}$ of degree at most $p$ over `elems` in $\mathbb{R}^d$. -/
def piecewiseLagrangeSpace {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) (p : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := { v | ContinuousOn v (tessellationDomain elems) ∧
    ∀ E ∈ elems, ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      Set.EqOn v (fun x ↦ MvPolynomial.eval (fun i ↦ x i) q) E }
  zero_mem' := ⟨continuousOn_const, fun E _ ↦
    ⟨0, (MvPolynomial.restrictTotalDegree (Fin d) ℝ p).zero_mem, fun _ _ ↦ by simp⟩⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := ⟨hv₁.1.add hv₂.1, fun E hE ↦ by
    obtain ⟨q₁, hq₁, heq₁⟩ := hv₁.2 E hE; obtain ⟨q₂, hq₂, heq₂⟩ := hv₂.2 E hE
    exact ⟨q₁ + q₂, (MvPolynomial.restrictTotalDegree (Fin d) ℝ p).add_mem hq₁ hq₂,
      fun x hx ↦ by simp [heq₁ hx, heq₂ hx]⟩⟩
  smul_mem' c {v} hv := ⟨continuousOn_const.smul hv.1, fun E hE ↦ by
    obtain ⟨q, hq, heq⟩ := hv.2 E hE
    refine ⟨c • q, (MvPolynomial.restrictTotalDegree (Fin d) ℝ p).smul_mem c hq, fun x hx ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, heq hx]; dsimp only
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]⟩

/-- Membership characterization for `piecewiseLagrangeSpace`. -/
@[simp, grind =] theorem mem_piecewiseLagrangeSpace_iff {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} {p : ℕ} {v : EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ piecewiseLagrangeSpace elems p ↔ ContinuousOn v (tessellationDomain elems) ∧
      ∀ E ∈ elems, ∃ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        Set.EqOn v (fun x ↦ MvPolynomial.eval (fun i ↦ x i) q) E := by rfl
/-- **$p$-enrichment monotonicity** of `piecewiseLagrangeSpace`. -/
theorem piecewiseLagrangeSpace_mono {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    piecewiseLagrangeSpace elems p₁ ≤ piecewiseLagrangeSpace elems p₂ :=
  fun _ ⟨hcont, hpoly⟩ ↦ ⟨hcont, fun E hE ↦
    let ⟨q, hq, heq⟩ := hpoly E hE; ⟨q, MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ hp hq, heq⟩⟩
/-- Global multivariate polynomials of degree at most $p$ belong to `piecewiseLagrangeSpace`. -/
theorem evalMvPolynomial_mem_piecewiseLagrangeSpace {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) {p : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) q) ∈
      piecewiseLagrangeSpace elems p :=
  ⟨(continuous_eval_mvPolynomial q).continuousOn, fun _ _ ↦ ⟨q, hq, fun _ _ ↦ rfl⟩⟩
/-- Constant functions belong to `piecewiseLagrangeSpace elems p` for every $p \in \mathbb{N}$. -/
theorem const_mem_piecewiseLagrangeSpace {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) (p : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ piecewiseLagrangeSpace elems p := by
  have hc : MvPolynomial.C c ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]; exact Nat.zero_le p
  simpa using evalMvPolynomial_mem_piecewiseLagrangeSpace elems hc
/-- Coordinate projections $x \mapsto x_i$ belong to `piecewiseLagrangeSpace` whenever $1 \le p$. -/
theorem coord_mem_piecewiseLagrangeSpace {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) {p : ℕ} (hp : 1 ≤ p) (i : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ∈ piecewiseLagrangeSpace elems p := by
  have hX : (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]; exact hp
  simpa using evalMvPolynomial_mem_piecewiseLagrangeSpace elems hX
/-- Affine linear functions $x \mapsto c + \langle a, x \rangle$ lie in `piecewiseLagrangeSpace`
for $1 \le p$. -/
theorem affine_mem_piecewiseLagrangeSpace {d : ℕ}
    (elems : Finset (Set (EuclideanSpace ℝ (Fin d)))) {p : ℕ} (hp : 1 ≤ p)
    (c : ℝ) (a : EuclideanSpace ℝ (Fin d)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ c + ⟪a, x⟫) ∈ piecewiseLagrangeSpace elems p := by
  have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫) =
      ∑ i : Fin d, a i • (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
    ext x; rw [PiLp.inner_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  refine (piecewiseLagrangeSpace elems p).add_mem (const_mem_piecewiseLagrangeSpace elems p c) ?_
  change (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫) ∈ piecewiseLagrangeSpace elems p; rw [hlin]
  exact Submodule.sum_mem _ fun i _ ↦
    (piecewiseLagrangeSpace elems p).smul_mem (a i) (coord_mem_piecewiseLagrangeSpace elems hp i)
/-- Genuine two-element non-overlapping planar tessellation witness: $(x, y) \mapsto |x|$ lies in
`piecewiseLagrangeSpace` of degree $p = 1$ on $[-1, 0] \times [0, 1]$ and $[0, 1] \times [0, 1]$. -/
theorem absFirstCoord_mem_piecewiseLagrangeSpace :
    let E_left : Set HorizPoint := { x | x 0 ∈ Icc (-1 : ℝ) 0 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
    let E_right : Set HorizPoint := { x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
    IsNonOverlappingTessellation ({E_left, E_right} : Finset (Set HorizPoint)) ∧
      (fun x : HorizPoint ↦ |x 0|) ∈ piecewiseLagrangeSpace {E_left, E_right} 1 := by
  classical
  dsimp only
  set E_left : Set HorizPoint := { x | x 0 ∈ Icc (-1 : ℝ) 0 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
  set E_right : Set HorizPoint := { x | x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 }
  have hdisj : Disjoint (interior E_left) (interior E_right) := by
    rw [Set.disjoint_left]; intro x hxL hxR
    let γ : ℝ → HorizPoint := fun t ↦ x + t • EuclideanSpace.single 0 1
    have hopen : IsOpen (γ ⁻¹' interior E_left) :=
      isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
    rcases Metric.isOpen_iff.mp hopen 0 (by simpa [γ] using hxL) with ⟨ε, hε, hball⟩
    have hmem : γ (ε / 2) ∈ E_left := interior_subset (hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)))
    have hcoord : γ (ε / 2) 0 = x 0 + ε / 2 := by simp [γ, EuclideanSpace.single]
    linarith [hmem.1.2, (interior_subset hxR).1.1]
  refine ⟨fun A hA B hB hAB ↦ ?_,
    ⟨(continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).continuousOn, fun E hE ↦ ?_⟩⟩
  · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hAB rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hAB rfl).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hE
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
      rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
    rcases hE with rfl | rfl
    · exact ⟨-MvPolynomial.X 0, (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).neg_mem hX0,
        fun x hx ↦ by simp [abs_of_nonpos hx.1.2]⟩
    · exact ⟨MvPolynomial.X 0, hX0, fun x hx ↦ by simp [abs_of_nonneg hx.1.1]⟩
/-- **Planar Lagrange polynomial dimension**: $\dim \mathbb{P}^p(\mathbb{R}^2) = (p+1)(p+2)/2$. -/
theorem finrank_planarLagrangePoly (p : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) = (p + 1) * (p + 2) / 2 := by
  rw [MvPolynomial.finrank_restrictTotalDegree, Nat.add_comm 2 p, Nat.choose_symm_add,
    Nat.choose_two_right, show p + 2 - 1 = p + 1 by omega, Nat.mul_comm (p + 2) (p + 1)]
/-- **Planar principal lattice node count**: $n_p = (p + 1)(p + 2) / 2$. -/
theorem card_planarPrincipalLattice (p : ℕ) :
    Fintype.card (MvPolynomial.PrincipalLattice 2 p) = (p + 1) * (p + 2) / 2 := by
  rw [← MvPolynomial.finrank_restrictTotalDegree_eq_card_principalLattice,
    finrank_planarLagrangePoly]
/-- **3D Lagrange polynomial dimension**: $\dim \mathbb{P}^p(\mathbb{R}^3) = \binom{3 + p}{p}$. -/
theorem finrank_spatialLagrangePoly (p : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 3) ℝ p) = (3 + p).choose p :=
  MvPolynomial.finrank_restrictTotalDegree 3 p

/-! ### 2. Weak Variational Laplace Formulation and Inhomogeneous Dirichlet Lifting -/

/-- Set-restricted $L^2$ inner product $\langle f, g \rangle_S = \int_S f(x)\,g(x)\,dx$. -/
def setL2Inner {X : Type*} [MeasureSpace X] (S : Set X) (f g : X → ℝ) : ℝ := ∫ x in S, f x * g x
/-- Defining formula for `setL2Inner`. -/
theorem setL2Inner_def {X : Type*} [MeasureSpace X] (S : Set X) :
    setL2Inner S = fun f g ↦ ∫ x in S, f x * g x := by rfl
/-- Pointwise integral unfolding of `setL2Inner`. -/
@[grind =] theorem setL2Inner_apply {X : Type*} [MeasureSpace X] (S : Set X) (f g : X → ℝ) :
    setL2Inner S f g = ∫ x in S, f x * g x := by rfl
/-- Symmetry of `setL2Inner`. -/
theorem setL2Inner_comm {X : Type*} [MeasureSpace X] (S : Set X) (f g : X → ℝ) :
    setL2Inner S f g = setL2Inner S g f := by simp only [setL2Inner_apply, mul_comm]
/-- Left zero annihilation for `setL2Inner`. -/
@[simp, grind =] theorem setL2Inner_zero_left {X : Type*} [MeasureSpace X] (S : Set X) (g : X → ℝ) :
    setL2Inner S 0 g = 0 := by simp [setL2Inner_apply]
/-- Right zero annihilation for `setL2Inner`. -/
@[simp, grind =] theorem setL2Inner_zero_right {X : Type*} [MeasureSpace X]
    (S : Set X) (f : X → ℝ) : setL2Inner S f 0 = 0 := by simp [setL2Inner_apply]
/-- Positive semidefiniteness `0 ≤ setL2Inner S f f`. -/
theorem setL2Inner_self_nonneg {X : Type*} [MeasureSpace X] (S : Set X) (f : X → ℝ) :
    0 ≤ setL2Inner S f f := by
  rw [setL2Inner_apply]; exact integral_nonneg fun x ↦ mul_self_nonneg (f x)
/-- Weak Laplace bilinear form $a[\phi; \nu_\Omega] = \int_\Omega \nabla \phi \cdot \nabla
\nu_\Omega\,dq$. -/
def laplaceBilinearForm (Ω : Set SpacePoint) (φ ν : SpacePoint → ℝ) : ℝ :=
  ∫ q in Ω, ⟪spatialGrad φ q, spatialGrad ν q⟫
/-- Defining formula for `laplaceBilinearForm`. -/
theorem laplaceBilinearForm_def (Ω : Set SpacePoint) :
    laplaceBilinearForm Ω = fun φ ν ↦ ∫ q in Ω, ⟪spatialGrad φ q, spatialGrad ν q⟫ := by rfl
/-- Integral evaluation of `laplaceBilinearForm`. -/
@[grind =] theorem laplaceBilinearForm_apply (Ω : Set SpacePoint) (φ ν : SpacePoint → ℝ) :
    laplaceBilinearForm Ω φ ν = ∫ q in Ω, ⟪spatialGrad φ q, spatialGrad ν q⟫ := by rfl
/-- Homogeneous right-hand side linear form $b[\nu_\Omega] = 0$ of the weak Laplace problem. -/
def laplaceLinearForm : (SpacePoint → ℝ) → ℝ := fun _ ↦ 0
/-- Defining formula for `laplaceLinearForm`. -/
theorem laplaceLinearForm_def : laplaceLinearForm = fun _ ↦ 0 := by rfl
/-- Evaluation of `laplaceLinearForm` equals `0`. -/
@[simp, grind =] theorem laplaceLinearForm_apply (ν : SpacePoint → ℝ) :
    laplaceLinearForm ν = 0 := by rfl
private lemma spatialGrad_zero_eq_zero (q : SpacePoint) :
    spatialGrad (0 : SpacePoint → ℝ) q = 0 := by
  change spatialGrad (fun _ : SpacePoint ↦ (0 : ℝ)) q = 0
  rw [spatialGrad_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) q)]; ext k; fin_cases k <;> simp
/-- Symmetry $a[\phi; \nu_\Omega] = a[\nu_\Omega; \phi]$ of `laplaceBilinearForm`. -/
theorem laplaceBilinearForm_comm (Ω : Set SpacePoint) (φ ν : SpacePoint → ℝ) :
    laplaceBilinearForm Ω φ ν = laplaceBilinearForm Ω ν φ := by
  rw [laplaceBilinearForm_apply, laplaceBilinearForm_apply]
  congr 1 with q; exact real_inner_comm (spatialGrad ν q) (spatialGrad φ q)
/-- Diagonal identity $a[\phi; \phi] = \int_\Omega \|\nabla \phi\|^2\,dq$. -/
theorem laplaceBilinearForm_self_eq_integral_norm_sq (Ω : Set SpacePoint) (φ : SpacePoint → ℝ) :
    laplaceBilinearForm Ω φ φ = ∫ q in Ω, ‖spatialGrad φ q‖ ^ 2 := by
  rw [laplaceBilinearForm_apply]; congr 1 with q; exact real_inner_self_eq_norm_sq (spatialGrad φ q)
/-- Positive semidefiniteness $0 \le a[\phi; \phi]$ of `laplaceBilinearForm`. -/
theorem laplaceBilinearForm_self_nonneg (Ω : Set SpacePoint) (φ : SpacePoint → ℝ) :
    0 ≤ laplaceBilinearForm Ω φ φ := by
  rw [laplaceBilinearForm_self_eq_integral_norm_sq]; exact integral_nonneg fun _ ↦ sq_nonneg _
/-- Left zero annihilation for `laplaceBilinearForm`. -/
@[simp, grind =] theorem laplaceBilinearForm_zero_left (Ω : Set SpacePoint) (ν : SpacePoint → ℝ) :
    laplaceBilinearForm Ω 0 ν = 0 := by simp [laplaceBilinearForm_apply, spatialGrad_zero_eq_zero]
/-- Right zero annihilation for `laplaceBilinearForm`. -/
@[simp, grind =] theorem laplaceBilinearForm_zero_right (Ω : Set SpacePoint) (φ : SpacePoint → ℝ) :
    laplaceBilinearForm Ω φ 0 = 0 := by simp [laplaceBilinearForm_apply, spatialGrad_zero_eq_zero]

private lemma eqOn_zero_of_nonneg_continuousOn_setIntegral_eq_zero
    {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {U : Set E} {f : E → ℝ} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hnonneg : ∀ x ∈ U, 0 ≤ f x) (hint : IntegrableOn f U μ) (hzero : ∫ x in U, f x ∂μ = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hle : (0 : E → ℝ) ≤ᵐ[μ.restrict U] f :=
    (ae_restrict_iff' hU.measurableSet).mpr (ae_of_all μ hnonneg)
  have hae_U : ∀ᵐ x ∂μ, x ∈ U → f x = 0 :=
    (ae_restrict_iff' hU.measurableSet).mp ((integral_eq_zero_iff_of_nonneg_ae hle hint).mp hzero)
  intro x hxU
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnonneg x hxU) (Ne.symm hne)
  have hev : ∀ᶠ y in nhds x, y ∈ U ∧ 0 < f y := Filter.inter_mem (hU.mem_nhds hxU)
    ((tendsto_order.mp (hcont.continuousAt (hU.mem_nhds hxU))).1 0 hpos)
  rcases mem_nhds_iff.mp hev with ⟨V, hVsub, hVopen, hxV⟩
  exact hVopen.measure_ne_zero μ ⟨x, hxV⟩ (measure_mono_null (s := V)
    (t := {y | ¬(y ∈ U → f y = 0)}) (fun y hyV hall ↦ (hVsub hyV).2.ne' (hall (hVsub hyV).1))
    (ae_iff.mp hae_U))

/-- Continuity of `spatialGrad φ` on an open set $\Omega$ for $\phi \in C^1(\Omega)$. -/
theorem continuousOn_spatialGrad_of_contDiffOn {Ω : Set SpacePoint} {φ : SpacePoint → ℝ}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω) : ContinuousOn (spatialGrad φ) Ω := by
  have hfderiv : ContinuousOn (fderiv ℝ φ) Ω := hφ.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hcoord : ∀ i : Fin 3, ContinuousOn (fun q ↦ fderiv ℝ φ q (EuclideanSpace.single i 1)) Ω :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      hfderiv
  have hdecomp : spatialGrad φ = fun q ↦
      fderiv ℝ φ q (EuclideanSpace.single 0 1) • EuclideanSpace.single 0 1 +
      fderiv ℝ φ q (EuclideanSpace.single 1 1) • EuclideanSpace.single 1 1 +
      fderiv ℝ φ q (EuclideanSpace.single 2 1) • EuclideanSpace.single 2 1 := by
    ext q k; fin_cases k <;> simp [partialX_apply, partialY_apply, partialZ_apply,
      EuclideanSpace.single]
  rw [hdecomp]
  exact (((hcoord 0).smul continuousOn_const).add ((hcoord 1).smul continuousOn_const)).add
    ((hcoord 2).smul continuousOn_const)
/-- **Vanishing gradient from zero Dirichlet energy** on open $\Omega \subseteq \mathbb{R}^3$. -/
theorem spatialGrad_eq_zero_of_laplaceBilinearForm_self_eq_zero
    {Ω : Set SpacePoint} {φ : SpacePoint → ℝ} (hΩ : IsOpen Ω)
    (hcont : ContinuousOn (spatialGrad φ) Ω) (hint : IntegrableOn (fun q ↦ ‖spatialGrad φ q‖ ^ 2) Ω)
    (hzero : laplaceBilinearForm Ω φ φ = 0) : ∀ q ∈ Ω, spatialGrad φ q = 0 := by
  rw [laplaceBilinearForm_self_eq_integral_norm_sq] at hzero
  have hnorm_zero := eqOn_zero_of_nonneg_continuousOn_setIntegral_eq_zero hΩ
    ((hcont.norm).pow 2) (fun _ _ ↦ sq_nonneg _) hint hzero
  exact fun q hq ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm_zero q hq))
/-- $C^1(\Omega)$ specialization of `spatialGrad_eq_zero_of_laplaceBilinearForm_self_eq_zero`. -/
theorem spatialGrad_eq_zero_of_contDiffOn_of_laplaceBilinearForm_self_eq_zero
    {Ω : Set SpacePoint} {φ : SpacePoint → ℝ} (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hint : IntegrableOn (fun q ↦ ‖spatialGrad φ q‖ ^ 2) Ω)
    (hzero : laplaceBilinearForm Ω φ φ = 0) : ∀ q ∈ Ω, spatialGrad φ q = 0 :=
  spatialGrad_eq_zero_of_laplaceBilinearForm_self_eq_zero hΩ
    (continuousOn_spatialGrad_of_contDiffOn hΩ hφ) hint hzero

/-- Homogeneous Dirichlet test subspace $\mathcal{V}_{\Omega, 0} = \{\nu \in \mathcal{V} :
\nu|_{\Gamma^\eta} = 0\}$ vanishing pointwise on $\Gamma^\eta$. -/
def homogDirichletSubmodule (V : Submodule ℝ (SpacePoint → ℝ)) (Γη : Set SpacePoint) :
    Submodule ℝ (SpacePoint → ℝ) where
  carrier := { ν | ν ∈ V ∧ ∀ q ∈ Γη, ν q = 0 }
  zero_mem' := ⟨V.zero_mem, fun _ _ ↦ rfl⟩
  add_mem' h₁ h₂ := ⟨V.add_mem h₁.1 h₂.1, fun q hq ↦ by simp [h₁.2 q hq, h₂.2 q hq]⟩
  smul_mem' c {_} h := ⟨V.smul_mem c h.1, fun q hq ↦ by simp [h.2 q hq]⟩
/-- Membership characterization for `homogDirichletSubmodule`. -/
@[simp, grind =] theorem mem_homogDirichletSubmodule_iff {V : Submodule ℝ (SpacePoint → ℝ)}
    {Γη : Set SpacePoint} {ν : SpacePoint → ℝ} :
    ν ∈ homogDirichletSubmodule V Γη ↔ ν ∈ V ∧ ∀ q ∈ Γη, ν q = 0 := by rfl
/-- `homogDirichletSubmodule V Γη` is a linear subspace of `V`. -/
theorem homogDirichletSubmodule_le (V : Submodule ℝ (SpacePoint → ℝ)) (Γη : Set SpacePoint) :
    homogDirichletSubmodule V Γη ≤ V := fun _ hν ↦ hν.1
/-- **Dirichlet test-space necessity**: for non-constant Dirichlet trace $\phi_\eta$ on
$\Gamma^\eta \subseteq \overline{\Omega}$, no $\phi \in V$ in $C^1(\Omega) \cap
C^0(\overline{\Omega})$ with finite Dirichlet energy can satisfy both $\phi|_{\Gamma^\eta} =
\phi_\eta$ and $\forall \nu \in V,\; a[\phi; \nu] = b[\nu]$. -/
theorem no_unconstrained_weakLaplace_of_nonconst_dirichlet
    {Ω Γη : Set SpacePoint} {V : Submodule ℝ (SpacePoint → ℝ)} {φ φ_η : SpacePoint → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω) (hΓ_sub : Γη ⊆ closure Ω)
    (hnonconst : ∃ q₁ ∈ Γη, ∃ q₂ ∈ Γη, φ_η q₁ ≠ φ_η q₂)
    (hφV : φ ∈ V) (hφ_c1 : ContDiffOn ℝ 1 φ Ω) (hφ_cl : ContinuousOn φ (closure Ω))
    (hint : IntegrableOn (fun q ↦ ‖spatialGrad φ q‖ ^ 2) Ω) (hdir : ∀ q ∈ Γη, φ q = φ_η q) :
    ¬∀ ν ∈ V, laplaceBilinearForm Ω φ ν = laplaceLinearForm ν := by
  intro hall
  have hgrad0 := spatialGrad_eq_zero_of_contDiffOn_of_laplaceBilinearForm_self_eq_zero hΩ_open
    hφ_c1 hint ((hall φ hφV).trans (laplaceLinearForm_apply φ))
  have hfderiv0 : Ω.EqOn (fderiv ℝ φ) 0 := fun q hq ↦ by
    ext v; rw [← inner_spatialGrad_eq_fderiv φ q v, hgrad0 q hq, inner_zero_left]; simp
  rcases Ω.eq_empty_or_nonempty with hΩ_emp | ⟨q₀, hq₀⟩
  · rw [hΩ_emp, closure_empty, subset_empty_iff] at hΓ_sub
    rcases hnonconst with ⟨q₁, hq₁, -⟩; rw [hΓ_sub] at hq₁; exact hq₁
  · have hconst_Ω : ∀ q ∈ Ω, φ q = φ q₀ := fun q hq ↦
      hΩ_open.is_const_of_fderiv_eq_zero hΩ_pre (hφ_c1.differentiableOn one_ne_zero) hfderiv0 hq hq₀
    have hclosed : IsClosed { q ∈ closure Ω | φ q - φ q₀ = 0 } :=
      (hφ_cl.sub continuousOn_const).preimage_isClosed_of_isClosed isClosed_closure
        isClosed_singleton
    have hconst_cl : ∀ q ∈ closure Ω, φ q = φ q₀ := fun q hq ↦
      sub_eq_zero.mp ((hclosed.closure_subset_iff.mpr fun x hx ↦
        ⟨subset_closure hx, sub_eq_zero.mpr (hconst_Ω x hx)⟩) hq).2
    rcases hnonconst with ⟨q₁, hq₁, q₂, hq₂, hne⟩
    exact hne ((hdir q₁ hq₁).symm.trans ((hconst_cl q₁ (hΓ_sub hq₁)).trans
      ((hconst_cl q₂ (hΓ_sub hq₂)).symm.trans (hdir q₂ hq₂))))

/-- Exact agreement between the trace Laplacian $\Delta$ and `spatialLaplacian` for $C^2$ functions
at $q \in \mathbb{R}^3$. -/
theorem laplacian_eq_spatialLaplacian_of_contDiffAt {w : SpacePoint → ℝ} {q : SpacePoint}
    (hw : ContDiffAt ℝ 2 w q) : Δ w q = spatialLaplacian w q := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ w) q :=
    (hw.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdf,
    Fin.sum_univ_three]
  simp only [EuclideanSpace.basisFun_apply]
  rw [spatialLaplacian_apply, partialX_apply, partialX_def, partialY_apply, partialY_def,
    partialZ_apply, partialZ_def]
/-- **Classical-to-weak harmonic consistency via `TauCeti.PDE`**: if $w \in C^2(\Omega)$ satisfies
$\nabla^2 w = 0$ on open $\Omega \subseteq \mathbb{R}^3$ and represents $u \in W^{1,2}(\Omega)$
almost everywhere, then `TauCeti.PDE.energyFormH1` vanishes against every $v \in W^{1,2}_0(\Omega)$.
-/
theorem energyFormH1_eq_zero_of_spatialLaplacian_eq_zero
    {Ω : Opens SpacePoint} {w : SpacePoint → ℝ} {u : TauCeti.W1p volume Ω 2}
    (hw : ContDiffOn ℝ 2 w Ω) (hlap : ∀ q ∈ (Ω : Set SpacePoint), spatialLaplacian w q = 0)
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set SpacePoint)] w)
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : TauCeti.W1p volume Ω 2) = 0 := by
  have hΔ_eq : ∀ q ∈ (Ω : Set SpacePoint), Δ w q = 0 := fun q hq ↦
    (laplacian_eq_spatialLaplacian_of_contDiffAt (hw.contDiffAt (Ω.isOpen.mem_nhds hq))).trans
      (hlap q hq)
  have hΔ_ae : (0 : SpacePoint → ℝ) =ᵐ[volume.restrict (Ω : Set SpacePoint)] Δ w :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all volume fun q hq ↦ (hΔ_eq q hq).symm)
  have hΔ_lp : MemLp (Δ w) 2 (volume.restrict (Ω : Set SpacePoint)) :=
    (MemLp.zero : MemLp (0 : SpacePoint → ℝ) 2 (volume.restrict (Ω : Set SpacePoint))).ae_eq hΔ_ae
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul hw hu hΔ_lp v]
  exact setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ by rw [hΔ_eq q hq, neg_zero, zero_mul]
/-- Any `IsStrongLaplaceSolution` representing $u \in W^{1,2}(\Omega)$ on an open domain $\Omega$
satisfies the weak homogeneous-test equation in `TauCeti.PDE`. -/
theorem IsStrongLaplaceSolution.energyFormH1_eq_zero
    {Ω : Opens SpacePoint} {Γη Γb Γw periods : Set SpacePoint} {φ_η : SpacePoint → ℝ}
    {n : SpacePoint → SpacePoint} {w : SpacePoint → ℝ} {u : TauCeti.W1p volume Ω 2}
    (hsol : IsStrongLaplaceSolution (Ω : Set SpacePoint) Γη Γb Γw periods φ_η n w)
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set SpacePoint)] w)
    (v : TauCeti.W1p0 volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u (v : TauCeti.W1p volume Ω 2) = 0 :=
  energyFormH1_eq_zero_of_spatialLaplacian_eq_zero
    (fun q hq ↦ (hsol.contDiffAt_domain q hq).contDiffWithinAt) hsol.laplace_eq_zero hu v

section LiftedDirichletGalerkin
variable {U V₀ : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]

/-- Lifted right-hand side functional $v_0 \mapsto -a(\phi_{\mathrm{lift}}, \iota v_0)$ on $V_0$. -/
def liftedLaplaceForcing (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U) (φLift : U) :
    StrongDual ℝ V₀ := -(a φLift).comp ι
/-- Defining formula for `liftedLaplaceForcing`. -/
theorem liftedLaplaceForcing_def (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U) (φLift : U) :
    liftedLaplaceForcing a ι φLift = -(a φLift).comp ι := by rfl
/-- Pointwise evaluation of `liftedLaplaceForcing`. -/
@[simp, grind =] theorem liftedLaplaceForcing_apply (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U)
    (φLift : U) (v₀ : V₀) : liftedLaplaceForcing a ι φLift v₀ = -a φLift (ι v₀) := by rfl
/-- Discrete homogeneous Galerkin correction $w_0 \in W_0$ for $\phi_{\mathrm{lift}}$. -/
def liftedGalerkinCorrection {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U)
    (φLift : U) : W₀ := hB.galerkinSolution W₀ (liftedLaplaceForcing a ι φLift)
/-- Defining formula for `liftedGalerkinCorrection`. -/
theorem liftedGalerkinCorrection_def {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U)
    (φLift : U) : liftedGalerkinCorrection hB W₀ a ι φLift =
      hB.galerkinSolution W₀ (liftedLaplaceForcing a ι φLift) := by rfl
/-- Lifted discrete inhomogeneous Dirichlet Galerkin solution $\phi_h = \phi_{\mathrm{lift}} +
\iota w_0 \in U$. -/
def liftedGalerkinSolution {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U)
    (φLift : U) : U := φLift + ι (liftedGalerkinCorrection hB W₀ a ι φLift : V₀)
/-- Defining formula for `liftedGalerkinSolution`. -/
theorem liftedGalerkinSolution_def {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] (a : U →L[ℝ] U →L[ℝ] ℝ) (ι : V₀ →L[ℝ] U)
    (φLift : U) : liftedGalerkinSolution hB W₀ a ι φLift =
      φLift + ι (liftedGalerkinCorrection hB W₀ a ι φLift : V₀) := by rfl
/-- **Discrete inhomogeneous Dirichlet Galerkin consistency** against all $v_0 \in W_0$. -/
theorem apply_liftedGalerkinSolution_eq_zero {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] {a : U →L[ℝ] U →L[ℝ] ℝ} {ι : V₀ →L[ℝ] U}
    (hBa : ∀ v w : V₀, B v w = a (ι v) (ι w)) (φLift : U) {v₀ : V₀} (hv₀ : v₀ ∈ W₀) :
    a (liftedGalerkinSolution hB W₀ a ι φLift) (ι v₀) = 0 := by
  rw [liftedGalerkinSolution_def, map_add, add_apply, ← hBa, liftedGalerkinCorrection_def,
    hB.apply_galerkinSolution_eq W₀ _ hv₀, liftedLaplaceForcing_apply, add_neg_cancel]
/-- **Existence and uniqueness of the discrete homogeneous Dirichlet correction** in $W_0$. -/
theorem existsUnique_liftedGalerkinCorrection {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ} (hB : IsCoercive B)
    (W₀ : Submodule ℝ V₀) [CompleteSpace W₀] {a : U →L[ℝ] U →L[ℝ] ℝ} {ι : V₀ →L[ℝ] U}
    (hBa : ∀ v w : V₀, B v w = a (ι v) (ι w)) (φLift : U) :
    ∃! w₀ : V₀, w₀ ∈ W₀ ∧ ∀ v₀ ∈ W₀, a (φLift + ι w₀) (ι v₀) = 0 := by
  have heq : ∀ w₀ : V₀, (∀ v₀ ∈ W₀, a (φLift + ι w₀) (ι v₀) = 0) ↔
      ∀ v₀ ∈ W₀, B w₀ v₀ = liftedLaplaceForcing a ι φLift v₀ := fun w₀ ↦
    forall₂_congr fun v₀ _ ↦ by
      rw [map_add, add_apply, ← hBa, liftedLaplaceForcing_apply]
      constructor <;> intro h <;> linarith
  simpa only [heq] using hB.existsUnique_mem_forall_eq W₀ (liftedLaplaceForcing a ι φLift)
private lemma half_bilin_add_eq_dirichletEnergy {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ}
    {a : U →L[ℝ] U →L[ℝ] ℝ} {ι : V₀ →L[ℝ] U} (hBa : ∀ v w : V₀, B v w = a (ι v) (ι w))
    (ha_symm : ∀ x y : U, a x y = a y x) (φLift : U) (z : V₀) :
    (1 / 2 : ℝ) * a (φLift + ι z) (φLift + ι z) =
      (1 / 2 : ℝ) * a φLift φLift + B.dirichletEnergy (liftedLaplaceForcing a ι φLift) z := by
  rw [ContinuousLinearMap.dirichletEnergy_def, liftedLaplaceForcing_apply, hBa]
  simp only [map_add, add_apply]; linarith [ha_symm (ι z) φLift]
/-- **Ritz Dirichlet energy minimization on $\phi_{\mathrm{lift}} + \iota(W_0)$**. -/
theorem liftedDirichletEnergy_liftedGalerkinSolution_le {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ}
    (hB : IsCoercive B) (W₀ : Submodule ℝ V₀) [CompleteSpace W₀]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {ι : V₀ →L[ℝ] U} (hBa : ∀ v w : V₀, B v w = a (ι v) (ι w))
    (ha_symm : ∀ x y : U, a x y = a y x) (φLift : U) {v₀ : V₀} (hv₀ : v₀ ∈ W₀) :
    (1 / 2 : ℝ) * a (liftedGalerkinSolution hB W₀ a ι φLift)
        (liftedGalerkinSolution hB W₀ a ι φLift) ≤
      (1 / 2 : ℝ) * a (φLift + ι v₀) (φLift + ι v₀) := by
  have hB_symm : ∀ x y : V₀, B x y = B y x := fun x y ↦ by rw [hBa, hBa, ha_symm]
  rw [liftedGalerkinSolution_def, half_bilin_add_eq_dirichletEnergy hBa ha_symm,
    half_bilin_add_eq_dirichletEnergy hBa ha_symm, liftedGalerkinCorrection_def]
  linarith [hB.dirichletEnergy_galerkinSolution_le W₀ hB_symm (liftedLaplaceForcing a ι φLift) hv₀]
/-- **Symmetric Céa quasi-optimality for lifted inhomogeneous Dirichlet Galerkin solutions**. -/
theorem norm_sub_liftedGalerkinSolution_le_sqrt {B : V₀ →L[ℝ] V₀ →L[ℝ] ℝ}
    (hB : IsCoercive B) (W₀ : Submodule ℝ V₀) [CompleteSpace W₀]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {ι : V₀ →L[ℝ] U} (hBa : ∀ v w : V₀, B v w = a (ι v) (ι w))
    (ha_symm : ∀ x y : U, a x y = a y x) (hι_norm : ∀ v : V₀, ‖ι v‖ = ‖v‖)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V₀, α * ‖v‖ ^ 2 ≤ B v v)
    (φLift : U) {u₀ : V₀} (hexact : ∀ v : V₀, a (φLift + ι u₀) (ι v) = 0)
    {v₀ : V₀} (hv₀ : v₀ ∈ W₀) :
    ‖(φLift + ι u₀) - liftedGalerkinSolution hB W₀ a ι φLift‖ ≤
      Real.sqrt (‖B‖ / α) * ‖(φLift + ι u₀) - (φLift + ι v₀)‖ := by
  have hB_symm : ∀ x y : V₀, B x y = B y x := fun x y ↦ by rw [hBa, hBa, ha_symm]
  have hw_proj : (liftedGalerkinCorrection hB W₀ a ι φLift : V₀) = hB.galerkinProjector W₀ u₀ := by
    refine hB.eq_galerkinProjector W₀ (liftedGalerkinCorrection hB W₀ a ι φLift).2 fun w hw ↦ ?_
    rw [liftedGalerkinCorrection_def, hB.apply_galerkinSolution_eq W₀ _ hw,
      liftedLaplaceForcing_apply, hBa]
    have h0 := hexact w; rw [map_add, add_apply] at h0; linarith
  have hsub₁ : (φLift + ι u₀) - liftedGalerkinSolution hB W₀ a ι φLift =
      ι (u₀ - hB.galerkinProjector W₀ u₀) := by
    rw [liftedGalerkinSolution_def, hw_proj, add_sub_add_left_eq_sub, ← map_sub]
  have hsub₂ : (φLift + ι u₀) - (φLift + ι v₀) = ι (u₀ - v₀) := by
    rw [add_sub_add_left_eq_sub, ← map_sub]
  rw [hsub₁, hsub₂, hι_norm, hι_norm]
  exact hB.norm_sub_galerkinProjector_le_sqrt W₀ hB_symm hα hcoer u₀ hv₀
end LiftedDirichletGalerkin

private lemma add_add_sub {G : Type*} [AddCommGroup G] (x y z : G) :
    (x + y) + (z - y) = x + z := by abel

private lemma abstract_half_bilin_add_le {X : Type*} [Add X] {B : X → X → ℝ}
    (hadd_l : ∀ x y z : X, B (x + y) z = B x z + B y z)
    (hcomm : ∀ x y : X, B x y = B y x) (hnonneg : ∀ x : X, 0 ≤ B x x)
    {x d : X} (horth : B x d = 0) :
    (1 / 2 : ℝ) * B x x ≤ (1 / 2 : ℝ) * B (x + d) (x + d) := by
  have h1 : B (x + d) (x + d) = B x (x + d) + B d (x + d) := hadd_l x d (x + d)
  have h2 : B x (x + d) = B x x + B x d := by
    rw [hcomm x (x + d), hadd_l x d x, hcomm x x, hcomm d x]
  have h3 : B d (x + d) = B x d + B d d := by rw [hcomm d (x + d), hadd_l x d d]
  linarith [hnonneg d]

private lemma abstract_existsUnique_submodule_bilin_eq
    {X V : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid V] [Module ℝ V]
    (W₀ : Submodule ℝ V) [Module.Finite ℝ W₀] (ι : V →ₗ[ℝ] X) (hinj_ι : Function.Injective ι)
    {B : X → X → ℝ} (hadd_l : ∀ x y z : X, B (x + y) z = B x z + B y z)
    (hsmul_l : ∀ (c : ℝ) (x z : X), B (c • x) z = c * B x z)
    (hcomm : ∀ x y : X, B x y = B y x)
    (hker : ∀ v : V, B (ι v) (ι v) = 0 → ι v = 0) (x₀ : X) :
    ∃! w₀ : V, w₀ ∈ W₀ ∧ ∀ v₀ ∈ W₀, B (x₀ + ι w₀) (ι v₀) = 0 := by
  classical
  let _ : AddCommGroup W₀ := Module.addCommMonoidToAddCommGroup (R := ℝ)
  let ιW : W₀ →ₗ[ℝ] X := ι.comp W₀.subtype
  have hadd_r : ∀ x y z : X, B x (y + z) = B x y + B x z := fun x y z ↦ by
    rw [hcomm x (y + z), hadd_l, hcomm y x, hcomm z x]
  have hsmul_r : ∀ (c : ℝ) (x y : X), B x (c • y) = c * B x y := fun c x y ↦ by
    rw [hcomm x (c • y), hsmul_l, hcomm y x]
  let T : W₀ →ₗ[ℝ] Module.Dual ℝ W₀ :=
    { toFun := fun m ↦
        { toFun := fun v ↦ B (ιW m) (ιW v)
          map_add' := fun v₁ v₂ ↦ by rw [map_add, hadd_r]
          map_smul' := fun c v ↦ by rw [map_smul, hsmul_r, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun v ↦ by
        change B (ιW (m₁ + m₂)) (ιW v) = B (ιW m₁) (ιW v) + B (ιW m₂) (ιW v); rw [map_add, hadd_l]
      map_smul' := fun c m ↦ LinearMap.ext fun v ↦ by
        change B (ιW (c • m)) (ιW v) = c * B (ιW m) (ιW v); rw [map_smul, hsmul_l] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m hm
    have h0 : ι (m : V) = ι (0 : W₀).1 :=
      (hker (m : V) (LinearMap.congr_fun hm m)).trans (map_zero ιW).symm
    exact Subtype.ext (hinj_ι h0)
  have hfin : Module.finrank ℝ W₀ = Module.finrank ℝ (Module.Dual ℝ W₀) :=
    (Module.Basis.ofVectorSpace ℝ W₀).toDualEquiv.finrank_eq
  let ℓ : Module.Dual ℝ W₀ :=
    { toFun := fun v ↦ -B x₀ (ιW v)
      map_add' := fun v₁ v₂ ↦ by rw [map_add, hadd_r, neg_add]
      map_smul' := fun c v ↦ by rw [map_smul, hsmul_r, RingHom.id_apply, smul_eq_mul, mul_neg] }
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj ℓ
  have heq : ∀ u : W₀, (∀ v₀ ∈ W₀, B (x₀ + ι u.1) (ι v₀) = 0) ↔ T u = ℓ := fun u ↦
    ⟨fun hu ↦ LinearMap.ext fun v ↦ eq_neg_of_add_eq_zero_right (by
        change B x₀ (ι v.1) + B (ι u.1) (ι v.1) = 0; rw [← hadd_l]; exact hu v.1 v.2),
      fun hTu v₀ hv₀ ↦ by
        have hv : B (ι u.1) (ι v₀) = -B x₀ (ι v₀) := LinearMap.congr_fun hTu ⟨v₀, hv₀⟩
        rw [hadd_l, hv, add_neg_cancel]⟩
  exact ⟨w.1, ⟨w.2, (heq w).mpr hw⟩, fun u₀ ⟨hu₀_mem, hu₀_eq⟩ ↦
    congrArg Subtype.val (hinj (((heq ⟨u₀, hu₀_mem⟩).mp hu₀_eq).trans hw.symm))⟩

private lemma memLp_laplacian_energyIntegrand (Ω : Opens SpacePoint) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ : SpacePoint ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) x)
      ((0 : SpacePoint → SpacePoint) x) ((0 : SpacePoint → ℝ) x)) ⊤
      (volume.restrict (Ω : Set SpacePoint)) := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 3) (Ω : Set SpacePoint)
  exact TauCeti.PDE.memLp_energyIntegrand_of_bounds (mu := volume) (Omega := Ω)
    (b := 0) (c := 0) (beta := 0) (gamma := 0) h1.upper_nonneg
    aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _x hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ norm_zero.le) (fun _ _ ↦ norm_zero.le)

private lemma laplacian_energyFormH1_add_left (Ω : Opens SpacePoint)
    (x y z : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (x + y) z =
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x z +
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 y z :=
  TauCeti.PDE.energyFormH1_add_left (memLp_laplacian_energyIntegrand Ω) x z y

section LaplacianSmulAux
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p
private lemma laplacian_energyFormH1_smul_left_aux (Ω : Opens SpacePoint)
    (c : ℝ) (x z : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (c • x) z =
      c * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x z := by
  have hcoeff := memLp_laplacian_energyIntegrand Ω
  rw [← TauCeti.PDE.energyFormH1L_apply hcoeff, map_smul, smul_apply, smul_eq_mul,
    TauCeti.PDE.energyFormH1L_apply hcoeff]
end LaplacianSmulAux

private lemma laplacian_energyFormH1_smul_left (Ω : Opens SpacePoint)
    (c : ℝ) (x z : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 (c • x) z =
      c * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x z :=
  laplacian_energyFormH1_smul_left_aux Ω c x z

private lemma laplacian_energyFormH1_comm (Ω : Opens SpacePoint) (x y : TauCeti.W1p volume Ω 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x y = TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 y x :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) x y

private lemma laplacian_energyFormH1_self_nonneg (Ω : Opens SpacePoint)
    (x : TauCeti.W1p volume Ω 2) : 0 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x x := by
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma laplacian_energyFormH1_eq_zero_imp_eq_zero {Ω : Opens SpacePoint}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set SpacePoint)) {u : TauCeti.W1p volume Ω 2}
    (hu0 : u ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 u u = 0) : u = 0 := by
  have h1 := TauCeti.PDE.uniformlyEllipticOn_const_one_one (n := Fin 3) (Ω : Set SpacePoint)
  obtain ⟨R, -, hball⟩ := hΩ_bdd.subset_ball_lt 0 0
  have hCpos := TauCeti.PDE.energyFormH1_poincare_constant_pos
    (beta := 0) (P := 2 * max R 0) (lam := 1) le_rfl (by positivity) (by norm_num)
  have hpoin := TauCeti.PDE.UniformlyEllipticOn.mul_norm_sq_le_energyFormH1_self_of_subset_ball
    (n := 2) h1 aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (beta := 0) (fun _ _ ↦ norm_zero.le) (gamma := 0) (fun _ _ ↦ norm_zero.le) (fun _ _ ↦ le_rfl)
    (hball.trans (Metric.ball_subset_ball (le_max_left R 0))) hu0
  have hsq0 : ‖u‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (hpoin.trans_eq hu) hCpos) (sq_nonneg _)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0)

/-- **Discrete weak inhomogeneous Dirichlet Laplace existence and uniqueness on bounded 3D fluid
domains**: for any bounded open $\Omega \subseteq \mathbb{R}^3$, finite-dimensional subspace
$W_0 \le W^{1,2}_0(\Omega)$, and boundary lift $\phi_{\mathrm{lift}} \in W^{1,2}(\Omega)$, there
exists a unique $w_0 \in W_0$ satisfying the discrete weak Laplace equation. -/
theorem existsUnique_weakDiscreteDirichletLaplace_on_boundedDomain
    {Ω : Opens SpacePoint} (hΩ_bdd : Bornology.IsBounded (Ω : Set SpacePoint))
    (W₀ : Submodule ℝ (TauCeti.W1p0 volume Ω 2)) [Module.Finite ℝ W₀]
    (φLift : TauCeti.W1p volume Ω 2) :
    ∃! w₀ : TauCeti.W1p0 volume Ω 2, w₀ ∈ W₀ ∧
      ∀ v₀ ∈ W₀, TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (φLift + (w₀ : TauCeti.W1p volume Ω 2)) (v₀ : TauCeti.W1p volume Ω 2) = 0 :=
  abstract_existsUnique_submodule_bilin_eq W₀
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule.subtype (Submodule.injective_subtype _)
    (laplacian_energyFormH1_add_left Ω) (laplacian_energyFormH1_smul_left Ω)
    (laplacian_energyFormH1_comm Ω)
    (fun v hv ↦ laplacian_energyFormH1_eq_zero_imp_eq_zero hΩ_bdd v.2 hv) φLift

/-- **Ritz Dirichlet energy minimization on $\phi_{\mathrm{lift}} + W_0$**: any discrete weak
Laplace solution $w_0 \in W_0$ minimizes the Sobolev Dirichlet energy over $W_0 \le
W^{1,2}_0(\Omega)$. -/
theorem discreteDirichletLaplace_energy_le_of_forall_eq_zero
    {Ω : Opens SpacePoint} {W₀ : Submodule ℝ (TauCeti.W1p0 volume Ω 2)}
    {φLift : TauCeti.W1p volume Ω 2} {w₀ : TauCeti.W1p0 volume Ω 2} (hw₀_mem : w₀ ∈ W₀)
    (hw₀_eq : ∀ v₀ ∈ W₀, TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
      (φLift + (w₀ : TauCeti.W1p volume Ω 2)) (v₀ : TauCeti.W1p volume Ω 2) = 0)
    {v₀ : TauCeti.W1p0 volume Ω 2} (hv₀ : v₀ ∈ W₀) :
    (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (φLift + (w₀ : TauCeti.W1p volume Ω 2)) (φLift + (w₀ : TauCeti.W1p volume Ω 2)) ≤
      (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (φLift + (v₀ : TauCeti.W1p volume Ω 2)) (φLift + (v₀ : TauCeti.W1p volume Ω 2)) := by
  let d : TauCeti.W1p0 volume Ω 2 := v₀ - w₀
  have hadd : φLift + (v₀ : TauCeti.W1p volume Ω 2) =
      (φLift + (w₀ : TauCeti.W1p volume Ω 2)) + (d : TauCeti.W1p volume Ω 2) :=
    (add_add_sub φLift (w₀ : TauCeti.W1p volume Ω 2) (v₀ : TauCeti.W1p volume Ω 2)).symm
  rw [hadd]
  exact abstract_half_bilin_add_le (laplacian_energyFormH1_add_left Ω)
    (laplacian_energyFormH1_comm Ω) (laplacian_energyFormH1_self_nonneg Ω)
    (hw₀_eq d (W₀.sub_mem hv₀ hw₀_mem))

/-- **Discrete inhomogeneous Dirichlet Laplace existence, uniqueness, and Ritz minimization on
bounded 3D fluid domains**: for any bounded open $\Omega \subseteq \mathbb{R}^3$, finite-dimensional
subspace $W_0 \le W^{1,2}_0(\Omega)$, and boundary lift $\phi_{\mathrm{lift}} \in W^{1,2}(\Omega)$,
there exists a unique $w_0 \in W_0$ solving the discrete weak Laplace problem and minimizing the
Sobolev Dirichlet energy over $\phi_{\mathrm{lift}} + W_0$. -/
theorem existsUnique_discreteDirichletLaplace_on_boundedDomain
    {Ω : Opens SpacePoint} (hΩ_bdd : Bornology.IsBounded (Ω : Set SpacePoint))
    (W₀ : Submodule ℝ (TauCeti.W1p0 volume Ω 2)) [Module.Finite ℝ W₀]
    (φLift : TauCeti.W1p volume Ω 2) :
    ∃! w₀ : TauCeti.W1p0 volume Ω 2, w₀ ∈ W₀ ∧
      (∀ v₀ ∈ W₀, TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (φLift + (w₀ : TauCeti.W1p volume Ω 2)) (v₀ : TauCeti.W1p volume Ω 2) = 0) ∧
      ∀ v₀ ∈ W₀,
        (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (φLift + (w₀ : TauCeti.W1p volume Ω 2)) (φLift + (w₀ : TauCeti.W1p volume Ω 2)) ≤
        (1 / 2 : ℝ) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (φLift + (v₀ : TauCeti.W1p volume Ω 2)) (φLift + (v₀ : TauCeti.W1p volume Ω 2)) :=
  (existsUnique_weakDiscreteDirichletLaplace_on_boundedDomain hΩ_bdd W₀ φLift).elim
    fun w₀ hw₀ hw₀_uniq ↦ ⟨w₀, ⟨hw₀.1, hw₀.2,
      fun _ hv₀ ↦ discreteDirichletLaplace_energy_le_of_forall_eq_zero hw₀.1 hw₀.2 hv₀⟩,
      fun u₀ hu₀ ↦ hw₀_uniq u₀ ⟨hu₀.1, hu₀.2.1⟩⟩

/-! ### 3. Weak Zakharov Free-Surface Formulations and Printed-Sign Counterexample -/

/-- Weak kinematic free-surface variational residual $F_k[\partial_t \eta; \nu]$. -/
def kinematicWeakForm (Γη : Set HorizPoint) (dtEta eta phiEta wEta ν : HorizPoint → ℝ) : ℝ :=
  setL2Inner Γη dtEta ν + setL2Inner Γη (fun p ↦ ⟪horizGrad eta p, horizGrad phiEta p⟫ -
    wEta p * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν
/-- Defining formula for `kinematicWeakForm`. -/
theorem kinematicWeakForm_def (Γη : Set HorizPoint) :
    kinematicWeakForm Γη = fun dtEta eta phiEta wEta ν ↦ setL2Inner Γη dtEta ν +
      setL2Inner Γη (fun p ↦ ⟪horizGrad eta p, horizGrad phiEta p⟫ -
        wEta p * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
/-- Pointwise evaluation of `kinematicWeakForm`. -/
@[grind =] theorem kinematicWeakForm_apply (Γη : Set HorizPoint)
    (dtEta eta phiEta wEta ν : HorizPoint → ℝ) :
    kinematicWeakForm Γη dtEta eta phiEta wEta ν = setL2Inner Γη dtEta ν +
      setL2Inner Γη (fun p ↦ ⟪horizGrad eta p, horizGrad phiEta p⟫ -
        wEta p * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
/-- Repaired weak dynamic free-surface variational residual $F_d[\partial_t \phi_\eta; \nu]$ with
$+\tfrac{1}{2} \widetilde{\nabla}\phi_\eta \cdot \widetilde{\nabla}\phi_\eta$. -/
def dynamicWeakForm (Γη : Set HorizPoint) (g : ℝ)
    (dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ) : ℝ :=
  setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p +
    (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
    (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν
/-- Defining formula for `dynamicWeakForm`. -/
theorem dynamicWeakForm_def (Γη : Set HorizPoint) (g : ℝ) :
    dynamicWeakForm Γη g = fun dtPhiEta eta phiEta wEta ν ↦
      setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p +
        (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
        (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
/-- Pointwise evaluation of `dynamicWeakForm`. -/
@[grind =] theorem dynamicWeakForm_apply (Γη : Set HorizPoint) (g : ℝ)
    (dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ) :
    dynamicWeakForm Γη g dtPhiEta eta phiEta wEta ν =
      setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p +
        (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
        (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
/-- Verbatim printed dynamic free-surface weak form with $-\tfrac{1}{2} \widetilde{\nabla}\phi_\eta
\cdot \widetilde{\nabla}\phi_\eta$ inside the second inner product. -/
def dynamicWeakFormPrinted (Γη : Set HorizPoint) (g : ℝ)
    (dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ) : ℝ :=
  setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p -
    (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
    (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν
/-- Defining formula for `dynamicWeakFormPrinted`. -/
theorem dynamicWeakFormPrinted_def (Γη : Set HorizPoint) (g : ℝ) :
    dynamicWeakFormPrinted Γη g = fun dtPhiEta eta phiEta wEta ν ↦
      setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p -
        (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
        (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
/-- Pointwise evaluation of `dynamicWeakFormPrinted`. -/
@[grind =] theorem dynamicWeakFormPrinted_apply (Γη : Set HorizPoint) (g : ℝ)
    (dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ) :
    dynamicWeakFormPrinted Γη g dtPhiEta eta phiEta wEta ν =
      setL2Inner Γη dtPhiEta ν + setL2Inner Γη (fun p ↦ g * eta p -
        (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
        (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) ν := by rfl
private lemma neg_zakharovKinematicRHS_eq (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    ⟪gradEta, gradPhiEta⟫ - wEta * (1 + ⟪gradEta, gradEta⟫) =
      -zakharovKinematicRHS gradEta gradPhiEta wEta := by rw [zakharovKinematicRHS_apply]; ring
private lemma neg_zakharovDynamicRHS_eq (g eta : ℝ) (gradEta gradPhiEta : HorizPoint) (wEta : ℝ) :
    g * eta + (1 / 2 : ℝ) * ⟪gradPhiEta, gradPhiEta⟫ -
        (1 / 2 : ℝ) * wEta ^ 2 * (1 + ⟪gradEta, gradEta⟫) =
      -zakharovDynamicRHS g eta gradEta gradPhiEta wEta := by rw [zakharovDynamicRHS_apply]; ring

/-- Single-integral representation of `kinematicWeakForm` via `zakharovKinematicRHS`. -/
theorem kinematicWeakForm_eq_integral_sub_zakharovKinematicRHS
    {Γη : Set HorizPoint} {dtEta eta phiEta wEta ν : HorizPoint → ℝ}
    (h₁ : IntegrableOn (fun p ↦ dtEta p * ν p) Γη)
    (h₂ : IntegrableOn (fun p ↦ (⟪horizGrad eta p, horizGrad phiEta p⟫ -
      wEta p * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p) Γη) :
    kinematicWeakForm Γη dtEta eta phiEta wEta ν =
      ∫ p in Γη,
        (dtEta p - zakharovKinematicRHS (horizGrad eta p) (horizGrad phiEta p) (wEta p)) * ν p := by
  rw [kinematicWeakForm_apply, setL2Inner_apply, setL2Inner_apply, ← integral_add h₁ h₂]
  congr 1 with p; rw [neg_zakharovKinematicRHS_eq]; ring
/-- Single-integral representation of `dynamicWeakForm` via `zakharovDynamicRHS`. -/
theorem dynamicWeakForm_eq_integral_sub_zakharovDynamicRHS
    {Γη : Set HorizPoint} {g : ℝ} {dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ}
    (h₁ : IntegrableOn (fun p ↦ dtPhiEta p * ν p) Γη)
    (h₂ : IntegrableOn (fun p ↦ (g * eta p +
      (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
      (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p) Γη) :
    dynamicWeakForm Γη g dtPhiEta eta phiEta wEta ν =
      ∫ p in Γη, (dtPhiEta p -
        zakharovDynamicRHS g (eta p) (horizGrad eta p) (horizGrad phiEta p) (wEta p)) * ν p := by
  rw [dynamicWeakForm_apply, setL2Inner_apply, setL2Inner_apply, ← integral_add h₁ h₂]
  congr 1 with p; rw [neg_zakharovDynamicRHS_eq]; ring
/-- **Exact dynamic weak-form sign discrepancy**: `dynamicWeakForm - dynamicWeakFormPrinted =
\int_{\Gamma^\eta} \|\widetilde{\nabla}\phi_\eta\|^2\,\nu\,dp$. -/
theorem dynamicWeakForm_sub_dynamicWeakFormPrinted
    {Γη : Set HorizPoint} {g : ℝ} {dtPhiEta eta phiEta wEta ν : HorizPoint → ℝ}
    (h₁ : IntegrableOn (fun p ↦ (g * eta p +
      (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
      (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p) Γη)
    (h₂ : IntegrableOn (fun p ↦ (g * eta p -
      (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
      (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p) Γη) :
    dynamicWeakForm Γη g dtPhiEta eta phiEta wEta ν -
      dynamicWeakFormPrinted Γη g dtPhiEta eta phiEta wEta ν =
        ∫ p in Γη, ‖horizGrad phiEta p‖ ^ 2 * ν p := by
  rw [dynamicWeakForm_apply, dynamicWeakFormPrinted_apply, add_sub_add_left_eq_sub,
    setL2Inner_apply, setL2Inner_apply, ← integral_sub h₁ h₂]
  congr 1 with p; rw [← real_inner_self_eq_norm_sq]; ring

/-- **Strong-to-weak kinematic consistency** on a measurable surface $\Gamma^\eta$. -/
theorem kinematicWeakForm_eq_zero_of_strong {Γη : Set HorizPoint}
    (dtEta eta phiEta wEta : HorizPoint → ℝ) (hΓ : MeasurableSet Γη)
    (hstrong : ∀ p ∈ Γη,
      dtEta p = zakharovKinematicRHS (horizGrad eta p) (horizGrad phiEta p) (wEta p))
    (ν : HorizPoint → ℝ) : kinematicWeakForm Γη dtEta eta phiEta wEta ν = 0 := by
  rw [kinematicWeakForm_apply, setL2Inner_apply, setL2Inner_apply]
  have hcongr : ∫ p in Γη, (⟪horizGrad eta p, horizGrad phiEta p⟫ -
        wEta p * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p =
      ∫ p in Γη, -(dtEta p * ν p) :=
    setIntegral_congr_fun hΓ fun p hp ↦ by rw [neg_zakharovKinematicRHS_eq, ← hstrong p hp, neg_mul]
  rw [hcongr, integral_neg, add_neg_cancel]
/-- **Strong-to-weak dynamic consistency** on a measurable surface $\Gamma^\eta$. -/
theorem dynamicWeakForm_eq_zero_of_strong {Γη : Set HorizPoint} (g : ℝ)
    (dtPhiEta eta phiEta wEta : HorizPoint → ℝ) (hΓ : MeasurableSet Γη)
    (hstrong : ∀ p ∈ Γη, dtPhiEta p =
      zakharovDynamicRHS g (eta p) (horizGrad eta p) (horizGrad phiEta p) (wEta p))
    (ν : HorizPoint → ℝ) : dynamicWeakForm Γη g dtPhiEta eta phiEta wEta ν = 0 := by
  rw [dynamicWeakForm_apply, setL2Inner_apply, setL2Inner_apply]
  have hcongr : ∫ p in Γη, (g * eta p +
        (1 / 2 : ℝ) * ⟪horizGrad phiEta p, horizGrad phiEta p⟫ -
        (1 / 2 : ℝ) * (wEta p) ^ 2 * (1 + ⟪horizGrad eta p, horizGrad eta p⟫)) * ν p =
      ∫ p in Γη, -(dtPhiEta p * ν p) :=
    setIntegral_congr_fun hΓ fun p hp ↦ by rw [neg_zakharovDynamicRHS_eq, ← hstrong p hp, neg_mul]
  rw [hcongr, integral_neg, add_neg_cancel]
/-- Any `IsZakharovFreeSurfaceOn` solution satisfies `kinematicWeakForm = 0` for every $\nu$. -/
theorem IsZakharovFreeSurfaceOn.kinematicWeakForm_eq_zero {g : ℝ} {Γη : Set HorizPoint}
    {T : Set ℝ} {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ}
    (hZ : IsZakharovFreeSurfaceOn g Γη T φ η) (hΓ : MeasurableSet Γη) {t : ℝ} (ht : t ∈ T)
    (ν : HorizPoint → ℝ) :
    kinematicWeakForm Γη (fun p ↦ timeDeriv η (p, t)) (fun p ↦ η (p, t))
      (fun p ↦ surfacePotential φ η (p, t)) (fun p ↦ surfaceVertVel φ η (p, t)) ν = 0 :=
  kinematicWeakForm_eq_zero_of_strong (fun p ↦ timeDeriv η (p, t)) (fun p ↦ η (p, t))
    (fun p ↦ surfacePotential φ η (p, t)) (fun p ↦ surfaceVertVel φ η (p, t)) hΓ
    (fun p hp ↦ (hZ p hp t ht).1) ν
/-- Any `IsZakharovFreeSurfaceOn` solution satisfies `dynamicWeakForm = 0` for every $\nu$. -/
theorem IsZakharovFreeSurfaceOn.dynamicWeakForm_eq_zero {g : ℝ} {Γη : Set HorizPoint}
    {T : Set ℝ} {φ : SpacePoint → ℝ → ℝ} {η : HorizPoint × ℝ → ℝ}
    (hZ : IsZakharovFreeSurfaceOn g Γη T φ η) (hΓ : MeasurableSet Γη) {t : ℝ} (ht : t ∈ T)
    (ν : HorizPoint → ℝ) :
    dynamicWeakForm Γη g (fun p ↦ timeDeriv (surfacePotential φ η) (p, t))
      (fun p ↦ η (p, t)) (fun p ↦ surfacePotential φ η (p, t))
      (fun p ↦ surfaceVertVel φ η (p, t)) ν = 0 :=
  dynamicWeakForm_eq_zero_of_strong g (fun p ↦ timeDeriv (surfacePotential φ η) (p, t))
    (fun p ↦ η (p, t)) (fun p ↦ surfacePotential φ η (p, t))
    (fun p ↦ surfaceVertVel φ η (p, t)) hΓ (fun p hp ↦ (hZ p hp t ht).2) ν
private lemma eqOn_of_setL2Inner_eq_on_submodule
    {Γη : Set HorizPoint} {V_surf : Submodule ℝ (HorizPoint → ℝ)} {dt₁ dt₂ : HorizPoint → ℝ}
    (hΓ : IsOpen Γη) (hc₁ : ContinuousOn dt₁ Γη) (hc₂ : ContinuousOn dt₂ Γη)
    (hlp₁ : MemLp dt₁ 2 (volume.restrict Γη)) (hlp₂ : MemLp dt₂ 2 (volume.restrict Γη))
    (hmem₁ : dt₁ ∈ V_surf) (hmem₂ : dt₂ ∈ V_surf)
    (heq : ∀ ν ∈ V_surf, setL2Inner Γη dt₁ ν = setL2Inner Γη dt₂ ν) : Set.EqOn dt₁ dt₂ Γη := by
  let ν₀ : HorizPoint → ℝ := dt₁ - dt₂
  have hlp_diff : MemLp ν₀ 2 (volume.restrict Γη) := hlp₁.sub hlp₂
  have hint₁ : IntegrableOn (fun p ↦ dt₁ p * ν₀ p) Γη := hlp₁.integrable_mul hlp_diff
  have hint₂ : IntegrableOn (fun p ↦ dt₂ p * ν₀ p) Γη := hlp₂.integrable_mul hlp_diff
  have hsq_int : IntegrableOn (fun p ↦ (dt₁ p - dt₂ p) ^ 2) Γη :=
    (hlp_diff.integrable_mul hlp_diff).congr
      (ae_of_all _ fun p ↦ by change ν₀ p * ν₀ p = (dt₁ p - dt₂ p) ^ 2; rw [sq]; rfl)
  have hzero : ∫ p in Γη, (dt₁ p - dt₂ p) ^ 2 = 0 := by
    have hsub := sub_eq_zero.mpr (heq ν₀ (V_surf.sub_mem hmem₁ hmem₂))
    rw [setL2Inner_apply, setL2Inner_apply, ← integral_sub hint₁ hint₂] at hsub
    simpa [ν₀, sq, sub_mul] using hsub
  have hzero_on := eqOn_zero_of_nonneg_continuousOn_setIntegral_eq_zero hΓ
    ((hc₁.sub hc₂).pow 2) (fun _ _ ↦ sq_nonneg _) hsq_int hzero
  exact fun p hp ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero_on p hp))
/-- **Discrete weak kinematic uniqueness** on any trial/test submodule $V_{\mathrm{surf}}$. -/
theorem kinematicWeakForm_unique_of_mem_submodule
    {Γη : Set HorizPoint} {V_surf : Submodule ℝ (HorizPoint → ℝ)}
    {dt₁ dt₂ eta phiEta wEta : HorizPoint → ℝ} (hΓ : IsOpen Γη)
    (hc₁ : ContinuousOn dt₁ Γη) (hc₂ : ContinuousOn dt₂ Γη)
    (hlp₁ : MemLp dt₁ 2 (volume.restrict Γη)) (hlp₂ : MemLp dt₂ 2 (volume.restrict Γη))
    (hmem₁ : dt₁ ∈ V_surf) (hmem₂ : dt₂ ∈ V_surf)
    (hsol₁ : ∀ ν ∈ V_surf, kinematicWeakForm Γη dt₁ eta phiEta wEta ν = 0)
    (hsol₂ : ∀ ν ∈ V_surf, kinematicWeakForm Γη dt₂ eta phiEta wEta ν = 0) :
    Set.EqOn dt₁ dt₂ Γη :=
  eqOn_of_setL2Inner_eq_on_submodule hΓ hc₁ hc₂ hlp₁ hlp₂ hmem₁ hmem₂ fun ν hν ↦ by
    have h1 := hsol₁ ν hν; have h2 := hsol₂ ν hν; rw [kinematicWeakForm_apply] at h1 h2; linarith
/-- **Discrete weak dynamic uniqueness** on any trial/test submodule $V_{\mathrm{surf}}$. -/
theorem dynamicWeakForm_unique_of_mem_submodule
    {Γη : Set HorizPoint} {V_surf : Submodule ℝ (HorizPoint → ℝ)} {g : ℝ}
    {dt₁ dt₂ eta phiEta wEta : HorizPoint → ℝ} (hΓ : IsOpen Γη)
    (hc₁ : ContinuousOn dt₁ Γη) (hc₂ : ContinuousOn dt₂ Γη)
    (hlp₁ : MemLp dt₁ 2 (volume.restrict Γη)) (hlp₂ : MemLp dt₂ 2 (volume.restrict Γη))
    (hmem₁ : dt₁ ∈ V_surf) (hmem₂ : dt₂ ∈ V_surf)
    (hsol₁ : ∀ ν ∈ V_surf, dynamicWeakForm Γη g dt₁ eta phiEta wEta ν = 0)
    (hsol₂ : ∀ ν ∈ V_surf, dynamicWeakForm Γη g dt₂ eta phiEta wEta ν = 0) :
    Set.EqOn dt₁ dt₂ Γη :=
  eqOn_of_setL2Inner_eq_on_submodule hΓ hc₁ hc₂ hlp₁ hlp₂ hmem₁ hmem₂ fun ν hν ↦ by
    have h1 := hsol₁ ν hν; have h2 := hsol₂ ν hν; rw [dynamicWeakForm_apply] at h1 h2; linarith
private lemma memLp_two_of_mem_piecewiseLagrangeSpace {d : ℕ}
    {elems : Finset (Set (EuclideanSpace ℝ (Fin d)))} {p : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S)
    (hS_sub : S ⊆ tessellationDomain elems) (hv : v ∈ piecewiseLagrangeSpace elems p) :
    MemLp v 2 (volume.restrict S) := by
  classical
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hS_bdd.measure_lt_top.ne
  have haesm : AEStronglyMeasurable v (volume.restrict S) :=
    (hv.1.mono hS_sub).aestronglyMeasurable hS_open.measurableSet
  have hex_bound : ∀ E ∈ elems, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S ∩ E, |v x| ≤ C := fun E hE ↦ by
    obtain ⟨q, -, heq⟩ := hv.2 E hE
    obtain ⟨C₀, hC₀⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn
      (continuous_eval_mvPolynomial q).continuousOn
    refine ⟨max C₀ 0, le_max_right C₀ 0, fun x ⟨hxS, hxE⟩ ↦ ?_⟩
    rw [heq hxE, ← Real.norm_eq_abs]; exact (hC₀ x (subset_closure hxS)).trans (le_max_left C₀ 0)
  choose b hb_nonneg hb_le using fun E : elems ↦ hex_bound E.1 E.2
  refine MemLp.of_bound haesm (∑ E : elems, b E) ((ae_restrict_iff' hS_open.measurableSet).mpr
    (ae_of_all volume fun x hxS ↦ ?_))
  obtain ⟨E, hE, hxE⟩ := mem_tessellationDomain.mp (hS_sub hxS)
  rw [Real.norm_eq_abs]
  exact (hb_le ⟨E, hE⟩ x ⟨hxS, hxE⟩).trans
    (Finset.single_le_sum (fun i _ ↦ hb_nonneg i) (Finset.mem_univ (⟨E, hE⟩ : elems)))

/-- **Unconditional discrete weak kinematic uniqueness on `piecewiseLagrangeSpace`** over any
bounded open surface $\Gamma^\eta \subseteq \mathrm{tessellationDomain}(\mathrm{elems})$. -/
theorem kinematicWeakForm_unique_piecewiseLagrange
    {elems : Finset (Set HorizPoint)} {p : ℕ} {Γη : Set HorizPoint}
    {dt₁ dt₂ eta phiEta wEta : HorizPoint → ℝ}
    (hΓ_open : IsOpen Γη) (hΓ_bdd : Bornology.IsBounded Γη)
    (hΓ_sub : Γη ⊆ tessellationDomain elems)
    (hmem₁ : dt₁ ∈ piecewiseLagrangeSpace elems p) (hmem₂ : dt₂ ∈ piecewiseLagrangeSpace elems p)
    (hsol₁ : ∀ ν ∈ piecewiseLagrangeSpace elems p, kinematicWeakForm Γη dt₁ eta phiEta wEta ν = 0)
    (hsol₂ : ∀ ν ∈ piecewiseLagrangeSpace elems p, kinematicWeakForm Γη dt₂ eta phiEta wEta ν = 0) :
    Set.EqOn dt₁ dt₂ Γη :=
  kinematicWeakForm_unique_of_mem_submodule hΓ_open (hmem₁.1.mono hΓ_sub) (hmem₂.1.mono hΓ_sub)
    (memLp_two_of_mem_piecewiseLagrangeSpace hΓ_open hΓ_bdd hΓ_sub hmem₁)
    (memLp_two_of_mem_piecewiseLagrangeSpace hΓ_open hΓ_bdd hΓ_sub hmem₂) hmem₁ hmem₂ hsol₁ hsol₂
/-- **Unconditional discrete weak dynamic uniqueness on `piecewiseLagrangeSpace`**. -/
theorem dynamicWeakForm_unique_piecewiseLagrange
    {elems : Finset (Set HorizPoint)} {p : ℕ} {Γη : Set HorizPoint} {g : ℝ}
    {dt₁ dt₂ eta phiEta wEta : HorizPoint → ℝ}
    (hΓ_open : IsOpen Γη) (hΓ_bdd : Bornology.IsBounded Γη)
    (hΓ_sub : Γη ⊆ tessellationDomain elems)
    (hmem₁ : dt₁ ∈ piecewiseLagrangeSpace elems p) (hmem₂ : dt₂ ∈ piecewiseLagrangeSpace elems p)
    (hsol₁ : ∀ ν ∈ piecewiseLagrangeSpace elems p, dynamicWeakForm Γη g dt₁ eta phiEta wEta ν = 0)
    (hsol₂ : ∀ ν ∈ piecewiseLagrangeSpace elems p, dynamicWeakForm Γη g dt₂ eta phiEta wEta ν = 0) :
    Set.EqOn dt₁ dt₂ Γη :=
  dynamicWeakForm_unique_of_mem_submodule hΓ_open (hmem₁.1.mono hΓ_sub) (hmem₂.1.mono hΓ_sub)
    (memLp_two_of_mem_piecewiseLagrangeSpace hΓ_open hΓ_bdd hΓ_sub hmem₁)
    (memLp_two_of_mem_piecewiseLagrangeSpace hΓ_open hΓ_bdd hΓ_sub hmem₂) hmem₁ hmem₂ hsol₁ hsol₂

/-- Open unit horizontal square $(0, 1) \times (0, 1) \subset \mathbb{R}^2$. -/
def unitHorizSquare : Set HorizPoint := { p | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 }
/-- Defining formula for `unitHorizSquare`. -/
theorem unitHorizSquare_def :
    unitHorizSquare = { p : HorizPoint | p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 } := by rfl
/-- Membership characterization for `unitHorizSquare`. -/
@[simp, grind =] theorem mem_unitHorizSquare {p : HorizPoint} :
    p ∈ unitHorizSquare ↔ p 0 ∈ Ioo (0 : ℝ) 1 ∧ p 1 ∈ Ioo (0 : ℝ) 1 := by rfl
/-- Constant unit water depth $h(x, y) = 1$. -/
def unitDepth : HorizPoint → ℝ := fun _ ↦ 1
/-- Defining formula for `unitDepth`. -/
theorem unitDepth_def : unitDepth = fun _ ↦ 1 := by rfl
/-- Evaluation of `unitDepth` equals `1`. -/
@[simp, grind =] theorem unitDepth_apply (p : HorizPoint) : unitDepth p = 1 := by rfl
/-- Three-dimensional uniform horizontal stream velocity potential $\phi(x, y, z) = x$. -/
def uniformStreamPotential (q : SpacePoint) : ℝ := q 0
/-- Defining formula for `uniformStreamPotential`. -/
theorem uniformStreamPotential_def : uniformStreamPotential = fun q : SpacePoint ↦ q 0 := by rfl
/-- Pointwise evaluation of `uniformStreamPotential`. -/
@[simp, grind =] theorem uniformStreamPotential_apply (q : SpacePoint) :
    uniformStreamPotential q = q 0 := by rfl
/-- Free-surface potential trace $\phi_\eta(x, y) = x$ of the uniform horizontal stream. -/
def uniformStreamPhiEta (p : HorizPoint) : ℝ := p 0
/-- Defining formula for `uniformStreamPhiEta`. -/
theorem uniformStreamPhiEta_def : uniformStreamPhiEta = fun p : HorizPoint ↦ p 0 := by rfl
/-- Pointwise evaluation of `uniformStreamPhiEta`. -/
@[simp, grind =] theorem uniformStreamPhiEta_apply (p : HorizPoint) :
    uniformStreamPhiEta p = p 0 := by rfl
/-- `unitHorizSquare` is open in `HorizPoint`. -/
theorem isOpen_unitHorizSquare : IsOpen unitHorizSquare := by
  rw [unitHorizSquare_def]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
/-- `unitHorizSquare` is nonempty. -/
theorem unitHorizSquare_nonempty : unitHorizSquare.Nonempty :=
  ⟨!₂[(1 / 2 : ℝ), (1 / 2 : ℝ)], mem_unitHorizSquare.mpr ⟨by norm_num, by norm_num⟩⟩
/-- Exact two-dimensional Lebesgue measure $\mathrm{vol}((0, 1)^2) = 1$ of `unitHorizSquare`. -/
theorem volume_unitHorizSquare : volume unitHorizSquare = 1 := by
  let e : HorizPoint ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitHorizSquare := by
    ext p; simp [e, MeasurableEquiv.finTwoArrow]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.prod measurableSet_Ioo measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    one_mul]
/-- Integrating a constant $c \in \mathbb{R}$ over `unitHorizSquare` yields $c$. -/
theorem setIntegral_const_unitHorizSquare (c : ℝ) : ∫ _ in unitHorizSquare, c = c := by
  rw [setIntegral_const, Measure.real, volume_unitHorizSquare, ENNReal.toReal_one, one_smul]
private lemma hasFDerivAt_uniformStreamPotential (q : SpacePoint) :
    HasFDerivAt uniformStreamPotential (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
private lemma hasFDerivAt_uniformStreamPhiEta (p : HorizPoint) :
    HasFDerivAt uniformStreamPhiEta (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
private lemma horizGrad_uniformStreamPhiEta (p : HorizPoint) :
    horizGrad uniformStreamPhiEta p = EuclideanSpace.single 0 1 := by
  rw [horizGrad_of_hasFDerivAt (hasFDerivAt_uniformStreamPhiEta p)]
  ext i; fin_cases i <;> simp [EuclideanSpace.single]
private lemma horizGrad_zero_eq_zero (p : HorizPoint) : horizGrad (0 : HorizPoint → ℝ) p = 0 := by
  change horizGrad (fun _ : HorizPoint ↦ (0 : ℝ)) p = 0
  rw [horizGrad_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) p)]; ext i; fin_cases i <;> simp
/-- `uniformStreamPotential` belongs to `piecewiseLagrangeSpace elems p` for every $1 \le p$. -/
theorem uniformStreamPotential_mem_piecewiseLagrangeSpace
    (elems : Finset (Set SpacePoint)) {p : ℕ} (hp : 1 ≤ p) :
    uniformStreamPotential ∈ piecewiseLagrangeSpace elems p :=
  coord_mem_piecewiseLagrangeSpace elems hp 0
/-- `uniformStreamPhiEta` belongs to `piecewiseLagrangeSpace {unitHorizSquare} p` for $1 \le p$. -/
theorem uniformStreamPhiEta_mem_piecewiseLagrangeSpace {p : ℕ} (hp : 1 ≤ p) :
    uniformStreamPhiEta ∈ piecewiseLagrangeSpace {unitHorizSquare} p :=
  coord_mem_piecewiseLagrangeSpace {unitHorizSquare} hp 0
/-- **Strong Laplace validity of `uniformStreamPotential`** on `lpfFluidDomain`. -/
theorem isStrongLaplaceSolution_uniformStreamPotential :
    IsStrongLaplaceSolution (lpfFluidDomain unitHorizSquare unitDepth)
      (lpfFreeSurfaceBoundary unitHorizSquare) (bathymetryBoundary unitHorizSquare unitDepth) ∅
      { q | ∃ m : ℤ, q = liftPoint (EuclideanSpace.single 1 m) 0 }
      (fun q ↦ uniformStreamPhiEta (projHorizCLM q))
      (fun q ↦ bathymetryOutwardNormal unitDepth (projHorizCLM q)) uniformStreamPotential := by
  have hpx : partialX uniformStreamPotential = fun _ ↦ 1 := by
    ext q; rw [partialX_of_hasFDerivAt (hasFDerivAt_uniformStreamPotential q)]
    simp [EuclideanSpace.single]
  have hpy : partialY uniformStreamPotential = fun _ ↦ 0 := by
    ext q; rw [partialY_of_hasFDerivAt (hasFDerivAt_uniformStreamPotential q)]
    simp [EuclideanSpace.single]
  have hpz : partialZ uniformStreamPotential = fun _ ↦ 0 := by
    ext q; rw [partialZ_of_hasFDerivAt (hasFDerivAt_uniformStreamPotential q)]
    simp [EuclideanSpace.single]
  refine
    { contDiffAt_domain := fun q _ ↦ by
        rw [uniformStreamPotential_def]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
      laplace_eq_zero := fun q _ ↦ by
        rw [spatialLaplacian_apply, hpx, hpy, hpz,
          partialX_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) q),
          partialY_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) q),
          partialZ_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) q)]; simp
      dirichlet_freeSurface := fun q _ ↦ by
        rw [uniformStreamPotential_apply, uniformStreamPhiEta_apply, projHorizCLM_apply]; rfl
      differentiableAt_neumann := fun q _ ↦ (hasFDerivAt_uniformStreamPotential q).differentiableAt
      neumann_eq_zero := by
        rintro q (hqb | hfalse); swap; · exact False.elim hfalse
        have hflat : horizGrad unitDepth (projHorizCLM q) = 0 := by
          rw [unitDepth_def, horizGrad_of_hasFDerivAt (hasFDerivAt_const (1 : ℝ) (projHorizCLM q))]
          ext i; fin_cases i <;> simp
        rw [inner_spatialGrad_bathymetryOutwardNormal_eq_zero_iff_of_flat _ q hflat, hpz]
      periodic := by
        rintro _ ⟨m, rfl⟩ q; simp [uniformStreamPotential_apply, EuclideanSpace.single] }

/-- **Strong Zakharov dynamic condition for the uniform horizontal stream** for all $g \in
\mathbb{R}$. -/
theorem zakharovDynamic_uniformStream (g : ℝ) (p : HorizPoint) :
    (fun _ : HorizPoint ↦ -(1 / 2 : ℝ)) p =
      zakharovDynamicRHS g ((0 : HorizPoint → ℝ) p) (horizGrad (0 : HorizPoint → ℝ) p)
        (horizGrad uniformStreamPhiEta p) ((0 : HorizPoint → ℝ) p) := by
  rw [zakharovDynamicRHS_apply, horizGrad_zero_eq_zero, horizGrad_uniformStreamPhiEta,
    horizPoint_inner_eq]; simp [EuclideanSpace.single]
/-- Full space-time `IsZakharovFreeSurfaceOn` verification for $\phi(q, t) = q_0 - t / 2$,
$\eta \equiv 0$. -/
theorem isZakharovFreeSurfaceOn_uniformStream (g : ℝ) :
    IsZakharovFreeSurfaceOn g Set.univ Set.univ
      (fun q t ↦ uniformStreamPotential q - (1 / 2 : ℝ) * t) 0 := fun p _ t _ ↦ by
  have hsurf_eq : surfacePotential (fun q t' ↦ uniformStreamPotential q - (1 / 2 : ℝ) * t') 0 =
      fun pt ↦ uniformStreamPhiEta pt.1 - (1 / 2 : ℝ) * pt.2 := by
    ext pt; simp [surfacePotential_apply, uniformStreamPotential_apply, uniformStreamPhiEta_apply]
  have hdt_phi : timeDeriv
      (surfacePotential (fun q t' ↦ uniformStreamPotential q - (1 / 2 : ℝ) * t') 0) (p, t) =
        -(1 / 2 : ℝ) := by
    rw [hsurf_eq, timeDeriv_apply]
    exact (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_sub (uniformStreamPhiEta p)).deriv.trans
      (by ring)
  have hgrad_phi : horizGrad (fun p' ↦
      surfacePotential (fun q t' ↦ uniformStreamPotential q - (1 / 2 : ℝ) * t') 0 (p', t)) p =
        horizGrad uniformStreamPhiEta p := by
    rw [hsurf_eq, horizGrad_of_hasFDerivAt
      ((hasFDerivAt_uniformStreamPhiEta p).sub_const ((1 / 2 : ℝ) * t)),
      horizGrad_uniformStreamPhiEta]; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hw0 : surfaceVertVel
      (fun q t' ↦ uniformStreamPotential q - (1 / 2 : ℝ) * t') 0 (p, t) = 0 := by
    rw [surfaceVertVel_apply, Pi.zero_apply]; dsimp only
    rw [partialZ_of_hasFDerivAt
      ((hasFDerivAt_uniformStreamPotential (liftPoint p 0)).sub_const ((1 / 2 : ℝ) * t))]
    simp [EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · rw [timeDeriv_apply, show (fun t' : ℝ ↦ (0 : HorizPoint × ℝ → ℝ) (p, t')) = fun _ ↦ 0 from rfl,
      (hasDerivAt_const t (0 : ℝ)).deriv, hw0,
      show (fun p' : HorizPoint ↦ (0 : HorizPoint × ℝ → ℝ) (p', t)) = 0 from rfl,
      horizGrad_zero_eq_zero, zakharovKinematicRHS_apply]; simp
  · rw [hdt_phi, hgrad_phi, hw0,
      show (fun p' : HorizPoint ↦ (0 : HorizPoint × ℝ → ℝ) (p', t)) = 0 from rfl]
    exact zakharovDynamic_uniformStream g p
/-- Repaired `dynamicWeakForm` vanishes on the uniform horizontal stream against $\nu \equiv 1$. -/
theorem dynamicWeakForm_uniformStream_eq_zero (g : ℝ) :
    dynamicWeakForm unitHorizSquare g (fun _ ↦ -(1 / 2 : ℝ)) 0 uniformStreamPhiEta 0
      (fun _ ↦ 1) = 0 :=
  dynamicWeakForm_eq_zero_of_strong g (fun _ ↦ -(1 / 2 : ℝ)) 0 uniformStreamPhiEta 0
    isOpen_unitHorizSquare.measurableSet (fun p _ ↦ zakharovDynamic_uniformStream g p) (fun _ ↦ 1)
/-- Verbatim printed `dynamicWeakFormPrinted` equals $-1$ on the uniform stream against $\nu = 1$.
-/
theorem dynamicWeakFormPrinted_uniformStream_eq_neg_one (g : ℝ) :
    dynamicWeakFormPrinted unitHorizSquare g (fun _ ↦ -(1 / 2 : ℝ)) 0 uniformStreamPhiEta 0
      (fun _ ↦ 1) = -1 := by
  rw [dynamicWeakFormPrinted_apply, setL2Inner_apply, setL2Inner_apply]
  have h1 : (fun _ : HorizPoint ↦ -(1 / 2 : ℝ) * (1 : ℝ)) = fun _ ↦ -(1 / 2 : ℝ) := by ext; ring
  have h2 : (fun p : HorizPoint ↦
      (g * (0 : HorizPoint → ℝ) p -
        (1 / 2 : ℝ) * ⟪horizGrad uniformStreamPhiEta p, horizGrad uniformStreamPhiEta p⟫ -
        (1 / 2 : ℝ) * ((0 : HorizPoint → ℝ) p) ^ 2 *
          (1 + ⟪horizGrad (0 : HorizPoint → ℝ) p, horizGrad (0 : HorizPoint → ℝ) p⟫)) * 1) =
      fun _ ↦ -(1 / 2 : ℝ) := by
    ext p; rw [horizGrad_uniformStreamPhiEta, horizPoint_inner_eq]; simp [EuclideanSpace.single]
  rw [h1, h2, setIntegral_const_unitHorizSquare]; norm_num
/-- **Counterexample to `dynamicWeakFormPrinted`**: on the steady uniform stream, all strong Laplace
and Zakharov equations hold and all fields lie in $\mathcal{V}$ ($p \ge 1$), yet
`dynamicWeakFormPrinted` against $\nu \equiv 1 \in \mathcal{V}_{\Gamma^\eta}$ is nonzero. -/
theorem dynamicWeakFormPrinted_uniformStream_ne_zero (g : ℝ) :
    dynamicWeakFormPrinted unitHorizSquare g (fun _ ↦ -(1 / 2 : ℝ)) 0 uniformStreamPhiEta 0
      (fun _ ↦ 1) ≠ 0 := by rw [dynamicWeakFormPrinted_uniformStream_eq_neg_one]; norm_num

/-! ### 4. Extruded Prismatic Meshes, Vertical Mesh Update, and Surface Extraction -/

/-- Vertical curvilinear mesh update map $(p, \sigma) \mapsto (p, (1 + \sigma)\,\eta(p, t) +
\sigma\,h(p))$ mapping $\sigma \in [-1, 0]$ onto $[-h(p), \eta(p, t)]$. -/
def verticalMeshUpdate (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (pσ : HorizPoint × ℝ) : SpacePoint :=
  liftPoint pσ.1 ((1 + pσ.2) * η (pσ.1, t) + pσ.2 * h pσ.1)
/-- Defining formula for `verticalMeshUpdate`. -/
theorem verticalMeshUpdate_def (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) :
    verticalMeshUpdate h η t =
      fun pσ ↦ liftPoint pσ.1 ((1 + pσ.2) * η (pσ.1, t) + pσ.2 * h pσ.1) := by rfl
/-- Pointwise evaluation of `verticalMeshUpdate`. -/
@[grind =] theorem verticalMeshUpdate_apply (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (pσ : HorizPoint × ℝ) : verticalMeshUpdate h η t pσ =
      liftPoint pσ.1 ((1 + pσ.2) * η (pσ.1, t) + pσ.2 * h pσ.1) := by rfl

/-- Inverse vertical mesh map $q \mapsto ((x, y), (z - \eta(x, y, t)) / (h(x, y) + \eta(x, y, t)))$.
-/
def verticalMeshInverse (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (q : SpacePoint) : HorizPoint × ℝ :=
  (projHorizCLM q,
    (vertCoordCLM q - η (projHorizCLM q, t)) / (h (projHorizCLM q) + η (projHorizCLM q, t)))
/-- Defining formula for `verticalMeshInverse`. -/
theorem verticalMeshInverse_def (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) :
    verticalMeshInverse h η t = fun q ↦
      (projHorizCLM q, (vertCoordCLM q - η (projHorizCLM q, t)) /
        (h (projHorizCLM q) + η (projHorizCLM q, t))) := by rfl
/-- Pointwise evaluation of `verticalMeshInverse`. -/
@[grind =] theorem verticalMeshInverse_apply (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (q : SpacePoint) : verticalMeshInverse h η t q =
      (projHorizCLM q, (vertCoordCLM q - η (projHorizCLM q, t)) /
        (h (projHorizCLM q) + η (projHorizCLM q, t))) := by rfl

/-- Horizontal column invariance of `verticalMeshUpdate`. -/
@[simp, grind =] theorem projHorizCLM_verticalMeshUpdate (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) (pσ : HorizPoint × ℝ) :
    projHorizCLM (verticalMeshUpdate h η t pσ) = pσ.1 := by
  rw [verticalMeshUpdate_apply, projHorizCLM_liftPoint]
/-- Vertical coordinate of `verticalMeshUpdate`. -/
@[grind =] theorem vertCoordCLM_verticalMeshUpdate (h : HorizPoint → ℝ)
    (η : HorizPoint × ℝ → ℝ) (t : ℝ) (pσ : HorizPoint × ℝ) :
    vertCoordCLM (verticalMeshUpdate h η t pσ) = (1 + pσ.2) * η (pσ.1, t) + pσ.2 * h pσ.1 := by
  rw [verticalMeshUpdate_apply, vertCoordCLM_liftPoint]
/-- **Top free-surface alignment** ($\sigma = 0$): maps to $z = \eta(p, t)$. -/
@[simp, grind =] theorem verticalMeshUpdate_top (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ)
    (t : ℝ) (p : HorizPoint) : verticalMeshUpdate h η t (p, 0) = liftPoint p (η (p, t)) := by
  rw [verticalMeshUpdate_apply]; simp
/-- **Bottom bathymetry alignment** ($\sigma = -1$): maps to $z = -h(p)$. -/
@[simp, grind =] theorem verticalMeshUpdate_bottom (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ)
    (t : ℝ) (p : HorizPoint) : verticalMeshUpdate h η t (p, -1) = liftPoint p (-h p) := by
  rw [verticalMeshUpdate_apply]; simp
/-- Top reference points $(p, 0)$ ($p \in D$) map into `freeSurfaceBoundary D η t`. -/
theorem verticalMeshUpdate_top_mem_freeSurfaceBoundary {D : Set HorizPoint}
    (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) {p : HorizPoint} (hp : p ∈ D) :
    verticalMeshUpdate h η t (p, 0) ∈ freeSurfaceBoundary D η t := by
  rw [verticalMeshUpdate_top, mem_freeSurfaceBoundary, projHorizCLM_liftPoint,
    vertCoordCLM_liftPoint]; exact ⟨hp, rfl⟩
/-- Bottom reference points $(p, -1)$ ($p \in D$) map into `bathymetryBoundary D h`. -/
theorem verticalMeshUpdate_bottom_mem_bathymetryBoundary {D : Set HorizPoint}
    (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) {p : HorizPoint} (hp : p ∈ D) :
    verticalMeshUpdate h η t (p, -1) ∈ bathymetryBoundary D h := by
  rw [verticalMeshUpdate_bottom, mem_bathymetryBoundary, projHorizCLM_liftPoint,
    vertCoordCLM_liftPoint]; exact ⟨hp, rfl⟩
/-- **Vertical column derivative**: $\partial_\sigma z(p, \sigma) = h(p) + \eta(p, t)$. -/
theorem hasDerivAt_vertCoord_verticalMeshUpdate (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ)
    (t : ℝ) (p : HorizPoint) (σ : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ vertCoordCLM (verticalMeshUpdate h η t (p, σ')))
      (h p + η (p, t)) σ := by
  have heq : (fun σ' : ℝ ↦ vertCoordCLM (verticalMeshUpdate h η t (p, σ'))) =
      fun σ' : ℝ ↦ η (p, t) + σ' * (h p + η (p, t)) := by
    ext σ'; rw [vertCoordCLM_verticalMeshUpdate]; ring
  rw [heq]; exact ((hasDerivAt_const σ (η (p, t))).add
    ((hasDerivAt_id σ).mul_const (h p + η (p, t)))).congr_deriv (by ring)
/-- Strict vertical monotonicity along each column when $-h(p) < \eta(p, t)$. -/
theorem strictMono_vertCoord_verticalMeshUpdate {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ}
    {t : ℝ} {p : HorizPoint} (hdepth : -h p < η (p, t)) :
    StrictMono (fun σ : ℝ ↦ vertCoordCLM (verticalMeshUpdate h η t (p, σ))) := fun _ _ hlt ↦ by
  simp only [vertCoordCLM_verticalMeshUpdate]; nlinarith [show 0 < h p + η (p, t) by linarith]
/-- **Left-inverse identity** for `verticalMeshUpdate` when $-h(p) < \eta(p, t)$. -/
theorem verticalMeshInverse_verticalMeshUpdate {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ}
    {t : ℝ} {pσ : HorizPoint × ℝ} (hdepth : -h pσ.1 < η (pσ.1, t)) :
    verticalMeshInverse h η t (verticalMeshUpdate h η t pσ) = pσ := by
  have hpos : h pσ.1 + η (pσ.1, t) ≠ 0 := by linarith
  ext
  · rw [verticalMeshInverse_apply, projHorizCLM_verticalMeshUpdate]
  · rw [verticalMeshInverse_apply, projHorizCLM_verticalMeshUpdate,
      vertCoordCLM_verticalMeshUpdate]; field_simp; ring
/-- **Right-inverse identity** for `verticalMeshUpdate` under positive column depth. -/
theorem verticalMeshUpdate_verticalMeshInverse {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ}
    {t : ℝ} {q : SpacePoint} (hdepth : -h (projHorizCLM q) < η (projHorizCLM q, t)) :
    verticalMeshUpdate h η t (verticalMeshInverse h η t q) = q := by
  have hpos : h (projHorizCLM q) + η (projHorizCLM q, t) ≠ 0 := by linarith
  rw [verticalMeshInverse_apply, verticalMeshUpdate_apply]
  have hz : (1 + (vertCoordCLM q - η (projHorizCLM q, t)) /
        (h (projHorizCLM q) + η (projHorizCLM q, t))) * η (projHorizCLM q, t) +
      (vertCoordCLM q - η (projHorizCLM q, t)) /
        (h (projHorizCLM q) + η (projHorizCLM q, t)) * h (projHorizCLM q) =
      vertCoordCLM q := by field_simp; ring
  rw [hz, liftPoint_projHoriz_vertCoord]
/-- **Exact extruded domain image**: maps $D \times (-1, 0)$ onto `fnpfFluidDomain D h η t`. -/
theorem image_verticalMeshUpdate_eq_fnpfFluidDomain {D : Set HorizPoint}
    {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hdepth : ∀ p ∈ D, -h p < η (p, t)) :
    verticalMeshUpdate h η t '' (D ×ˢ Ioo (-1 : ℝ) 0) = fnpfFluidDomain D h η t := by
  ext q; constructor
  · rintro ⟨⟨p, σ⟩, ⟨hpD, hσ_gt, hσ_lt⟩, rfl⟩
    have hH : 0 < h p + η (p, t) := by linarith [hdepth p hpD]
    rw [mem_fnpfFluidDomain, projHorizCLM_verticalMeshUpdate, vertCoordCLM_verticalMeshUpdate]
    exact ⟨hpD, by nlinarith, by nlinarith⟩
  · rintro ⟨hpD, hbot, htop⟩
    have hdp : -h (projHorizCLM q) < η (projHorizCLM q, t) := hdepth (projHorizCLM q) hpD
    have hH : 0 < h (projHorizCLM q) + η (projHorizCLM q, t) := by linarith
    refine ⟨verticalMeshInverse h η t q, ⟨hpD, ?_, ?_⟩, verticalMeshUpdate_verticalMeshInverse hdp⟩
    · rw [verticalMeshInverse_apply, lt_div_iff₀ hH]; linarith
    · rw [verticalMeshInverse_apply, div_lt_iff₀ hH]; linarith
/-- Bijection (`Set.BijOn`) between $D \times (-1, 0)$ and `fnpfFluidDomain D h η t`. -/
theorem bijOn_verticalMeshUpdate_fnpfFluidDomain {D : Set HorizPoint}
    {h : HorizPoint → ℝ} {η : HorizPoint × ℝ → ℝ} {t : ℝ} (hdepth : ∀ p ∈ D, -h p < η (p, t)) :
    Set.BijOn (verticalMeshUpdate h η t) (D ×ˢ Ioo (-1 : ℝ) 0) (fnpfFluidDomain D h η t) :=
  ⟨fun _ hpσ ↦ image_verticalMeshUpdate_eq_fnpfFluidDomain hdepth ▸ mem_image_of_mem _ hpσ,
    fun pσ₁ hpσ₁ pσ₂ hpσ₂ heq ↦ by
      rw [← verticalMeshInverse_verticalMeshUpdate (hdepth pσ₁.1 hpσ₁.1),
        ← verticalMeshInverse_verticalMeshUpdate (hdepth pσ₂.1 hpσ₂.1), heq],
    fun _ hq ↦ image_verticalMeshUpdate_eq_fnpfFluidDomain hdepth ▸ hq⟩

/-- Number of 3D prismatic elements $N_\Omega = N_z \cdot N_{\Gamma^\eta}$. -/
def extrudedElementCount (Nz Nsurf : ℕ) : ℕ := Nz * Nsurf
/-- Defining formula for `extrudedElementCount`. -/
theorem extrudedElementCount_def : extrudedElementCount = fun Nz Nsurf ↦ Nz * Nsurf := by rfl
/-- Evaluation of `extrudedElementCount`. -/
@[simp, grind =] theorem extrudedElementCount_apply (Nz Nsurf : ℕ) :
    extrudedElementCount Nz Nsurf = Nz * Nsurf := by rfl
/-- Number of $C^0$ Lagrange vertical nodes $p N_z + 1$ along each extruded column. -/
def extrudedVertNodeCount (p Nz : ℕ) : ℕ := p * Nz + 1
/-- Defining formula for `extrudedVertNodeCount`. -/
theorem extrudedVertNodeCount_def : extrudedVertNodeCount = fun p Nz ↦ p * Nz + 1 := by rfl
/-- Evaluation of `extrudedVertNodeCount`. -/
@[simp, grind =] theorem extrudedVertNodeCount_apply (p Nz : ℕ) :
    extrudedVertNodeCount p Nz = p * Nz + 1 := by rfl
/-- Total global degree-of-freedom count $(p N_z + 1) \cdot N_{\mathrm{dof}, \Gamma^\eta}$. -/
def extrudedVolumeDoF (p Nz surfDoF : ℕ) : ℕ := (p * Nz + 1) * surfDoF
/-- Defining formula for `extrudedVolumeDoF`. -/
theorem extrudedVolumeDoF_def : extrudedVolumeDoF = fun p Nz s ↦ (p * Nz + 1) * s := by rfl
/-- Evaluation of `extrudedVolumeDoF`. -/
@[grind =] theorem extrudedVolumeDoF_apply (p Nz surfDoF : ℕ) :
    extrudedVolumeDoF p Nz surfDoF = (p * Nz + 1) * surfDoF := by rfl
/-- Extruded volume node index type `SurfIdx × Fin (p * Nz + 1)`. -/
abbrev ExtrudedNodeIndex (SurfIdx : Type*) (p Nz : ℕ) := SurfIdx × Fin (p * Nz + 1)
/-- Exact global degree-of-freedom cardinality of `ExtrudedNodeIndex SurfIdx p Nz`. -/
theorem card_extrudedNodeIndex {SurfIdx : Type*} [Fintype SurfIdx] (p Nz : ℕ) :
    Fintype.card (ExtrudedNodeIndex SurfIdx p Nz) =
      extrudedVolumeDoF p Nz (Fintype.card SurfIdx) := by
  rw [Fintype.card_prod, Fintype.card_fin, extrudedVolumeDoF_apply, Nat.mul_comm]
/-- Top-surface index embedding $m : i \mapsto (i, p N_z)$. -/
def surfaceToVolumeNode {SurfIdx : Type*} (p Nz : ℕ) (i : SurfIdx) :
    ExtrudedNodeIndex SurfIdx p Nz := (i, ⟨p * Nz, Nat.lt_succ_self (p * Nz)⟩)
/-- Defining formula for `surfaceToVolumeNode`. -/
theorem surfaceToVolumeNode_def {SurfIdx : Type*} (p Nz : ℕ) (i : SurfIdx) :
    surfaceToVolumeNode p Nz i = (i, ⟨p * Nz, Nat.lt_succ_self (p * Nz)⟩) := by rfl
/-- First component of `surfaceToVolumeNode`. -/
@[simp, grind =] theorem surfaceToVolumeNode_fst {SurfIdx : Type*} (p Nz : ℕ) (i : SurfIdx) :
    (surfaceToVolumeNode p Nz i).1 = i := by rfl
/-- Second component value of `surfaceToVolumeNode`. -/
@[simp, grind =] theorem surfaceToVolumeNode_snd_val {SurfIdx : Type*} (p Nz : ℕ) (i : SurfIdx) :
    (surfaceToVolumeNode p Nz i).2.val = p * Nz := by rfl
/-- Injectivity of `surfaceToVolumeNode`. -/
theorem surfaceToVolumeNode_injective {SurfIdx : Type*} (p Nz : ℕ) :
    Function.Injective (surfaceToVolumeNode (SurfIdx := SurfIdx) p Nz) := fun _ _ h ↦ by
  simpa [surfaceToVolumeNode_fst] using congrArg Prod.fst h
/-- Linear free-surface extraction operator $\boldsymbol{f}_{\Omega} \mapsto
\boldsymbol{f}_{\Omega}[m]$. -/
def extractSurfaceField {SurfIdx : Type*} (p Nz : ℕ) :
    (ExtrudedNodeIndex SurfIdx p Nz → ℝ) →ₗ[ℝ] (SurfIdx → ℝ) where
  toFun f_Ω i := f_Ω (surfaceToVolumeNode p Nz i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Defining formula for `extractSurfaceField`. -/
theorem extractSurfaceField_def {SurfIdx : Type*} (p Nz : ℕ)
    (f_Ω : ExtrudedNodeIndex SurfIdx p Nz → ℝ) :
    extractSurfaceField p Nz f_Ω = fun i ↦ f_Ω (surfaceToVolumeNode p Nz i) := by rfl
/-- Nodal evaluation of `extractSurfaceField`. -/
@[simp, grind =] theorem extractSurfaceField_apply {SurfIdx : Type*} (p Nz : ℕ)
    (f_Ω : ExtrudedNodeIndex SurfIdx p Nz → ℝ) (i : SurfIdx) :
    extractSurfaceField p Nz f_Ω i = f_Ω (surfaceToVolumeNode p Nz i) := by rfl
/-- Linear right-inverse lifting operator extending a surface vector by zero for $k < p N_z$. -/
def liftSurfaceFieldZero {SurfIdx : Type*} (p Nz : ℕ) :
    (SurfIdx → ℝ) →ₗ[ℝ] (ExtrudedNodeIndex SurfIdx p Nz → ℝ) where
  toFun g idx := if idx.2.val = p * Nz then g idx.1 else 0
  map_add' g₁ g₂ := by ext idx; by_cases h : idx.2.val = p * Nz <;> simp [h]
  map_smul' c g := by ext idx; by_cases h : idx.2.val = p * Nz <;> simp [h]
/-- Defining formula for `liftSurfaceFieldZero`. -/
theorem liftSurfaceFieldZero_def {SurfIdx : Type*} (p Nz : ℕ) (g : SurfIdx → ℝ)
    (idx : ExtrudedNodeIndex SurfIdx p Nz) :
    liftSurfaceFieldZero p Nz g idx = if idx.2.val = p * Nz then g idx.1 else 0 := by rfl
/-- Extracting the free-surface trace of `liftSurfaceFieldZero p Nz g` recovers `g`. -/
@[simp, grind =] theorem extractSurfaceField_liftSurfaceFieldZero {SurfIdx : Type*} (p Nz : ℕ)
    (g : SurfIdx → ℝ) : extractSurfaceField p Nz (liftSurfaceFieldZero p Nz g) = g := by
  ext i; simp [extractSurfaceField_apply, liftSurfaceFieldZero_def]
/-- `liftSurfaceFieldZero` vanishes on every interior and bottom vertical node ($k < p N_z$). -/
theorem liftSurfaceFieldZero_eq_zero_of_lt {SurfIdx : Type*} (p Nz : ℕ) (g : SurfIdx → ℝ)
    {idx : ExtrudedNodeIndex SurfIdx p Nz} (hlt : idx.2.val < p * Nz) :
    liftSurfaceFieldZero p Nz g idx = 0 := by
  rw [liftSurfaceFieldZero_def, ite_eq_right_iff.mpr fun heq ↦ (hlt.ne heq).elim]
/-- Surjectivity of `extractSurfaceField`. -/
theorem extractSurfaceField_surjective {SurfIdx : Type*} (p Nz : ℕ) :
    Function.Surjective (extractSurfaceField (SurfIdx := SurfIdx) p Nz) :=
  fun g ↦ ⟨liftSurfaceFieldZero p Nz g, extractSurfaceField_liftSurfaceFieldZero p Nz g⟩
/-- Reference vertical nodal coordinate $\sigma_k = -1 + k / (p N_z) \in [-1, 0]$. -/
def extrudedRefSigma (p Nz : ℕ) (k : Fin (p * Nz + 1)) : ℝ :=
  if p * Nz = 0 then 0 else -1 + (k.val : ℝ) / ((p * Nz : ℕ) : ℝ)
/-- Defining formula for `extrudedRefSigma`. -/
theorem extrudedRefSigma_def (p Nz : ℕ) (k : Fin (p * Nz + 1)) : extrudedRefSigma p Nz k =
    if p * Nz = 0 then 0 else -1 + (k.val : ℝ) / ((p * Nz : ℕ) : ℝ) := by rfl
/-- Explicit nodal spacing formula $\sigma_k = -1 + k / (p N_z)$ when $p > 0$ and $N_z > 0$. -/
theorem extrudedRefSigma_of_pos {p Nz : ℕ} (hp : 0 < p) (hNz : 0 < Nz) (k : Fin (p * Nz + 1)) :
    extrudedRefSigma p Nz k = -1 + (k.val : ℝ) / ((p * Nz : ℕ) : ℝ) := by
  have hne : p * Nz ≠ 0 := Nat.mul_ne_zero hp.ne' hNz.ne'
  rw [extrudedRefSigma_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
/-- Top vertical node $k = p N_z$ always sits at reference coordinate $\sigma = 0$. -/
@[simp, grind =] theorem extrudedRefSigma_top (p Nz : ℕ) :
    extrudedRefSigma p Nz ⟨p * Nz, Nat.lt_succ_self (p * Nz)⟩ = 0 := by
  rw [extrudedRefSigma_def]; split_ifs with h0
  · rfl
  · rw [div_self (Nat.cast_ne_zero.mpr h0)]; ring
/-- Bottom vertical node $k = 0$ sits at $\sigma = -1$ whenever $p > 0$ and $N_z > 0$. -/
theorem extrudedRefSigma_bottom {p Nz : ℕ} (hp : 0 < p) (hNz : 0 < Nz) :
    extrudedRefSigma p Nz ⟨0, Nat.zero_lt_succ (p * Nz)⟩ = -1 := by
  rw [extrudedRefSigma_of_pos hp hNz]; simp
/-- Every extruded reference vertical node lies in $[-1, 0]$. -/
theorem extrudedRefSigma_mem_Icc (p Nz : ℕ) (k : Fin (p * Nz + 1)) :
    extrudedRefSigma p Nz k ∈ Icc (-1 : ℝ) 0 := by
  rw [extrudedRefSigma_def]; split_ifs with h0
  · exact ⟨by norm_num, le_rfl⟩
  · have hpos : (0 : ℝ) < ((p * Nz : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : (k.val : ℝ) ≤ ((p * Nz : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    exact ⟨by linarith [div_nonneg (Nat.cast_nonneg k.val) hpos.le],
      by linarith [(div_le_one hpos).mpr hle]⟩
/-- Physical spatial node $\boldsymbol{x}_{i, k}(t) \in \mathbb{R}^3$ on the extruded mesh. -/
def extrudedPhysicalNode {SurfIdx : Type*} (surfNode : SurfIdx → HorizPoint)
    (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) (p Nz : ℕ)
    (idx : ExtrudedNodeIndex SurfIdx p Nz) : SpacePoint :=
  verticalMeshUpdate h η t (surfNode idx.1, extrudedRefSigma p Nz idx.2)
/-- Defining formula for `extrudedPhysicalNode`. -/
theorem extrudedPhysicalNode_def {SurfIdx : Type*} (surfNode : SurfIdx → HorizPoint)
    (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) (p Nz : ℕ)
    (idx : ExtrudedNodeIndex SurfIdx p Nz) : extrudedPhysicalNode surfNode h η t p Nz idx =
      verticalMeshUpdate h η t (surfNode idx.1, extrudedRefSigma p Nz idx.2) := by rfl
/-- Horizontal coordinates of `extrudedPhysicalNode` depend solely on `idx.1`. -/
@[simp, grind =] theorem projHorizCLM_extrudedPhysicalNode {SurfIdx : Type*}
    (surfNode : SurfIdx → HorizPoint) (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (p Nz : ℕ) (idx : ExtrudedNodeIndex SurfIdx p Nz) :
    projHorizCLM (extrudedPhysicalNode surfNode h η t p Nz idx) = surfNode idx.1 := by
  rw [extrudedPhysicalNode_def, projHorizCLM_verticalMeshUpdate]
/-- At `surfaceToVolumeNode p Nz i`, `extrudedPhysicalNode` equals `(surfNode i, η(surfNode i, t))`.
-/
@[simp, grind =] theorem extrudedPhysicalNode_surfaceToVolumeNode {SurfIdx : Type*}
    (surfNode : SurfIdx → HorizPoint) (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ)
    (p Nz : ℕ) (i : SurfIdx) :
    extrudedPhysicalNode surfNode h η t p Nz (surfaceToVolumeNode p Nz i) =
      liftPoint (surfNode i) (η (surfNode i, t)) := by
  rw [extrudedPhysicalNode_def, surfaceToVolumeNode_def, extrudedRefSigma_top,
    verticalMeshUpdate_top]
/-- **Exact nodal surface restriction**: recovers $\Phi(p_i, \eta(p_i, t))$ at surface nodes. -/
theorem extractSurfaceField_nodalEval_eq {SurfIdx : Type*} (surfNode : SurfIdx → HorizPoint)
    (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ) (t : ℝ) (p Nz : ℕ)
    (Φ : SpacePoint → ℝ) (i : SurfIdx) :
    extractSurfaceField p Nz (fun idx ↦ Φ (extrudedPhysicalNode surfNode h η t p Nz idx)) i =
      Φ (liftPoint (surfNode i) (η (surfNode i, t))) := by
  rw [extractSurfaceField_apply, extrudedPhysicalNode_surfaceToVolumeNode]
/-- Extracting nodal values of $\phi(\cdot, t)$ recovers `surfacePotential φ η` at surface nodes. -/
theorem extractSurfaceField_potential_eq_surfacePotential {SurfIdx : Type*}
    (surfNode : SurfIdx → HorizPoint) (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ)
    (φ : SpacePoint → ℝ → ℝ) (t : ℝ) (p Nz : ℕ) (i : SurfIdx) :
    extractSurfaceField p Nz
      (fun idx ↦ φ (extrudedPhysicalNode surfNode h η t p Nz idx) t) i =
        surfacePotential φ η (surfNode i, t) := by
  rw [extractSurfaceField_nodalEval_eq surfNode h η t p Nz (fun q ↦ φ q t) i,
    surfacePotential_apply]
/-- Extracting nodal values of $w = \partial_z \phi$ recovers `surfaceVertVel φ η`. -/
theorem extractSurfaceField_vertVel_eq_surfaceVertVel {SurfIdx : Type*}
    (surfNode : SurfIdx → HorizPoint) (h : HorizPoint → ℝ) (η : HorizPoint × ℝ → ℝ)
    (φ : SpacePoint → ℝ → ℝ) (t : ℝ) (p Nz : ℕ) (i : SurfIdx) :
    extractSurfaceField p Nz
      (fun idx ↦ verticalVel (fun q ↦ φ q t) (extrudedPhysicalNode surfNode h η t p Nz idx)) i =
        surfaceVertVel φ η (surfNode i, t) := by
  rw [extractSurfaceField_nodalEval_eq surfNode h η t p Nz (verticalVel (fun q ↦ φ q t)) i,
    surfaceVertVel_apply]
/-- Column-aligned MPI rank assignment induced by a surface partition `rank : SurfIdx → ℕ`. -/
def columnMpiRank {SurfIdx : Type*} (rank : SurfIdx → ℕ) {p Nz : ℕ}
    (idx : ExtrudedNodeIndex SurfIdx p Nz) : ℕ := rank idx.1
/-- Defining formula for `columnMpiRank`. -/
theorem columnMpiRank_def {SurfIdx : Type*} (rank : SurfIdx → ℕ) {p Nz : ℕ}
    (idx : ExtrudedNodeIndex SurfIdx p Nz) : columnMpiRank rank idx = rank idx.1 := by rfl
/-- Evaluation of `columnMpiRank`. -/
@[simp, grind =] theorem columnMpiRank_apply {SurfIdx : Type*} (rank : SurfIdx → ℕ) {p Nz : ℕ}
    (idx : ExtrudedNodeIndex SurfIdx p Nz) : columnMpiRank rank idx = rank idx.1 := by rfl
/-- **MPI partition coincidence**: surface node $i$ and `surfaceToVolumeNode p Nz i` match rank. -/
theorem columnMpiRank_surfaceToVolumeNode {SurfIdx : Type*} (rank : SurfIdx → ℕ)
    (p Nz : ℕ) (i : SurfIdx) : columnMpiRank rank (surfaceToVolumeNode p Nz i) = rank i := by
  rw [columnMpiRank_apply, surfaceToVolumeNode_fst]

end Papers.arxiv_2506_09435
