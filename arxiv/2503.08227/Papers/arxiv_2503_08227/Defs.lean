module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Thuillier, "Meshing method to build a
   centrosymmetric matrix to solve partial differential equations on an irreducible domain
   including a planar symmetry", arXiv:2503.08227 (v1), https://arxiv.org/abs/2503.08227v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shared Definitions for Planar Symmetry Meshing and Centrosymmetric PDE Systems

Shared types, planar reflection geometry, continuous PDE `\eqref{eq:partial}` and Neumann
boundary operators, neighbor-star FDM stencils, FEM matrices, and Appendix A Good block projections
for T. Thuillier (`arXiv:2503.08227v1`).
-/

public section

namespace Matrix
export PaperLib.Matrix (reversal)
end Matrix

namespace Papers.arxiv_2503_08227

open scoped EuclideanGeometry Matrix RealInnerProductSpace
open MeasureTheory

section PlanarSymmetryDefs

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- Affine symmetry hyperplane `Π = {x : P | ⟪x -ᵥ p₀, ν⟫ = 0}` through `p₀` normal to `ν`. -/
@[expose] noncomputable def symmetryPlane (p₀ : P) (ν : V) : AffineSubspace ℝ P :=
  AffineSubspace.mk' p₀ (Submodule.span ℝ {ν})ᗮ

theorem symmetryPlane_def (p₀ : P) (ν : V) :
    symmetryPlane p₀ ν = AffineSubspace.mk' p₀ (Submodule.span ℝ {ν})ᗮ := rfl

@[simp]
theorem mem_symmetryPlane_iff (p₀ : P) (ν : V) (x : P) :
    x ∈ symmetryPlane p₀ ν ↔ ⟪x -ᵥ p₀, ν⟫ = 0 := by
  rw [symmetryPlane_def, AffineSubspace.mem_mk', Submodule.mem_orthogonal_singleton_iff_inner_left]

theorem self_mem_symmetryPlane (p₀ : P) (ν : V) : p₀ ∈ symmetryPlane p₀ ν := by simp

theorem nonempty_symmetryPlane (p₀ : P) (ν : V) : Nonempty (symmetryPlane p₀ ν) :=
  ⟨⟨p₀, self_mem_symmetryPlane p₀ ν⟩⟩

/-- Euclidean reflection isometry `σ_Π : P ≃ᵃⁱ[ℝ] P` across `symmetryPlane p₀ ν`. -/
@[expose] noncomputable def planeReflection [FiniteDimensional ℝ V] (p₀ : P) (ν : V) :
    P ≃ᵃⁱ[ℝ] P :=
  let _ : Nonempty (symmetryPlane p₀ ν) := nonempty_symmetryPlane p₀ ν
  EuclideanGeometry.reflection (symmetryPlane p₀ ν)

theorem planeReflection_def [FiniteDimensional ℝ V] (p₀ : P) (ν : V) :
    planeReflection p₀ ν =
      let _ : Nonempty (symmetryPlane p₀ ν) := nonempty_symmetryPlane p₀ ν
      EuclideanGeometry.reflection (symmetryPlane p₀ ν) := rfl

end PlanarSymmetryDefs

section CentrosymMeshDefs

/-- Centrosymmetrically numbered `2N`-node mesh (`M'_{2N+1-n} = σ(half n)`,
`\eqref{eq:centrosym}`). -/
@[expose] def centrosymMesh {P : Type*} {N : ℕ} (σ : P → P) (half : Fin N → P) :
    Fin (2 * N) → P := fun idx ↦
  match (Matrix.evenBlockEquiv N).symm idx with
  | Sum.inl n => half n
  | Sum.inr n => σ (half n.rev)

theorem centrosymMesh_def {P : Type*} {N : ℕ} (σ : P → P) (half : Fin N → P) :
    centrosymMesh σ half = fun idx ↦
      match (Matrix.evenBlockEquiv N).symm idx with
      | Sum.inl n => half n
      | Sum.inr n => σ (half n.rev) := rfl

@[simp]
theorem centrosymMesh_inl {P : Type*} {N : ℕ} (σ : P → P) (half : Fin N → P) (n : Fin N) :
    centrosymMesh σ half (Matrix.evenBlockEquiv N (Sum.inl n)) = half n := by
  simp [centrosymMesh_def]

@[simp]
theorem centrosymMesh_inr {P : Type*} {N : ℕ} (σ : P → P) (half : Fin N → P) (n : Fin N) :
    centrosymMesh σ half (Matrix.evenBlockEquiv N (Sum.inr n)) = σ (half n.rev) := by
  simp [centrosymMesh_def]

end CentrosymMeshDefs

section PDEAndDiscretizationDefs

/-- Mesh node equation type: interior PDE (`Ω \ ∂Ω`), Dirichlet BC (`D`), or Neumann BC (`N`). -/
inductive BoundaryCondType : Type
  | interior
  | dirichlet
  | neumann
  deriving DecidableEq

/-- Symmetry of boundary/node condition types under centrosymmetric index reversal
(`τ i.rev = τ i`). -/
def IsSymmetricBCType {N : ℕ} (τ : Fin (2 * N) → BoundaryCondType) : Prop :=
  ∀ i : Fin (2 * N), τ i.rev = τ i

theorem isSymmetricBCType_def {N : ℕ} (τ : Fin (2 * N) → BoundaryCondType) :
    IsSymmetricBCType τ ↔ ∀ i : Fin (2 * N), τ i.rev = τ i := Iff.rfl

/-- Second-order linear PDE operator `\eqref{eq:partial}`: `tr(a(x) ∘ D(∇f)(x))`. -/
@[expose] noncomputable def pdeSecondOrderOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : E → E →ₗ[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((a x).comp (fderiv ℝ (gradient f) x).toLinearMap)

/-- Coordinate PDE operator `∑ i j, ⟪a x (b j), b i⟫ ∂²f / (∂x_i ∂x_j)(x)`
(`\eqref{eq:partial}`). -/
@[expose] noncomputable def coordSecondOrderPDE {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) (a : E → E →ₗ[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : ι, ∑ j : ι, ⟪a x (b j), b i⟫ * fderiv ℝ (fun y ↦ fderiv ℝ f y (b j)) x (b i)

/-- Neumann boundary normal derivative operator `∂f/∂n = ⟪∇f(x), n(x)⟫`. -/
@[expose] noncomputable def neumannBCOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : E → E) (f : E → ℝ) (x : E) : ℝ :=
  ⟪gradient f x, n x⟫

/-- Off-diagonal neighbor-star stencil entry between node `i` and neighbor `j ∈ (nbr i).erase i`. -/
@[expose] noncomputable def neighborStarOffDiag {V P R : Type*} [Zero R]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (M : Fin (2 * N) → P) (nbr : Fin (2 * N) → Finset (Fin (2 * N)))
    (a : P → V →ₗ[ℝ] V) (n : P → V) (φ : ℝ → ℝ → ℝ → ℝ → R)
    (i j : Fin (2 * N)) : R :=
  if j ∈ (nbr i).erase i then
    φ (dist (M i) (M j)) ⟪a (M i) (M j -ᵥ M i), M j -ᵥ M i⟫ ⟪M j -ᵥ M i, n (M i)⟫
      (∑ k ∈ (nbr i).erase i, ∠ (M j) (M i) (M k))
  else 0

/-- Neighbor-star FDM discretization matrix for `\eqref{eq:partial}` with Dirichlet identity rows
and geometrically derived diagonal & off-diagonal entries. -/
@[expose] noncomputable def neighborStarStencilMatrix {V P R : Type*} [Ring R]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {N : ℕ} (M : Fin (2 * N) → P)
    (τ : Fin (2 * N) → BoundaryCondType) (nbr : Fin (2 * N) → Finset (Fin (2 * N)))
    (a : P → V →ₗ[ℝ] V) (n : P → V) (φ : ℝ → ℝ → ℝ → ℝ → R)
    (diagInv : ℝ → ℝ → ℝ → BoundaryCondType → R) : Matrix (Fin (2 * N)) (Fin (2 * N)) R :=
  Matrix.of fun i j ↦
    if τ i = BoundaryCondType.dirichlet then if i = j then 1 else 0
    else if i = j then
      diagInv (LinearMap.trace ℝ V (a (M i))) ⟪a (M i) (n (M i)), n (M i)⟫ ‖n (M i)‖ (τ i) -
        ∑ k ∈ (nbr i).erase i, neighborStarOffDiag M nbr a n φ i k
    else neighborStarOffDiag M nbr a n φ i j

/-- Right-hand side vector `b` of `A X = b` (`\eqref{eq:AXB}`). -/
@[expose] def pdeLinearSystemRHS {P R : Type*} {N : ℕ}
    (M : Fin (2 * N) → P) (τ : Fin (2 * N) → BoundaryCondType)
    (c q : Fin (2 * N) → R) (g : P → R) (neumannRHS : R → R → R) : Fin (2 * N) → R := fun i ↦
  match τ i with
  | BoundaryCondType.interior => g (M i)
  | BoundaryCondType.dirichlet => c i
  | BoundaryCondType.neumann => neumannRHS (g (M i)) (q i)

/-- Finite-element mass matrix `M_{ij} = ∫_Ω ψ_j(x) ψ_i(x) dx`. -/
@[expose] noncomputable def femMassMatrix {E : Type*} [MeasureSpace E]
    {N : ℕ} (Ω : Set E) (ψ : Fin (2 * N) → E → ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ψ j x * ψ i x

/-- Finite-element stiffness matrix `S_{ij} = ∫_Ω ⟪a(x) (gradient ψ_j x), gradient ψ_i x⟫ dx`. -/
@[expose] noncomputable def femStiffnessMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    {N : ℕ} (Ω : Set E) (a : E → E →ₗ[ℝ] E) (ψ : Fin (2 * N) → E → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫

/-- Dirichlet-constrained FEM stiffness matrix: identity rows at Dirichlet nodes, stiffness rows
elsewhere. -/
@[expose] noncomputable def femDirichletMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    {N : ℕ} (Ω : Set E) (a : E → E →ₗ[ℝ] E) (ψ : Fin (2 * N) → E → ℝ)
    (τ : Fin (2 * N) → BoundaryCondType) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun i j ↦
    if τ i = BoundaryCondType.dirichlet then if i = j then 1 else 0
    else ∫ x in Ω, ⟪a x (gradient (ψ j) x), gradient (ψ i) x⟫

/-- Finite-element load vector `b_i = ∫_Ω g(x) ψ_i(x) dx`. -/
@[expose] noncomputable def femLoadVector {E : Type*} [MeasureSpace E]
    {N : ℕ} (Ω : Set E) (g : E → ℝ) (ψ : Fin (2 * N) → E → ℝ) : Fin (2 * N) → ℝ :=
  fun i ↦ ∫ x in Ω, g x * ψ i x

/-- Full FEM linear-system RHS combining interior volume load, Dirichlet values `c`, and Neumann
flux `q`. -/
@[expose] noncomputable def femSystemRHS {E : Type*} [MeasureSpace E]
    {N : ℕ} (Ω : Set E) (τ : Fin (2 * N) → BoundaryCondType)
    (c q : Fin (2 * N) → ℝ) (g : E → ℝ) (ψ : Fin (2 * N) → E → ℝ) : Fin (2 * N) → ℝ := fun i ↦
  match τ i with
  | BoundaryCondType.interior => femLoadVector Ω g ψ i
  | BoundaryCondType.dirichlet => c i
  | BoundaryCondType.neumann => femLoadVector Ω g ψ i + q i

/-- Top-left `N × N` Good block `B = M₁₁` of a `2N × 2N` matrix under `Matrix.evenBlockEquiv N`. -/
@[expose] def centrosymBlockB {N : ℕ} {R : Type*} (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    Matrix (Fin N) (Fin N) R :=
  (A.submatrix (Matrix.evenBlockEquiv N) (Matrix.evenBlockEquiv N)).toBlocks₁₁

/-- Definitional expansion of `centrosymBlockB`. -/
theorem centrosymBlockB_def {N : ℕ} {R : Type*}
    (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    centrosymBlockB A =
      (A.submatrix (Matrix.evenBlockEquiv N) (Matrix.evenBlockEquiv N)).toBlocks₁₁ :=
  rfl

/-- Symmetric-pair coupling `N × N` block `C = M₁₂ * J_N` of a `2N × 2N` matrix. -/
@[expose] def centrosymBlockC {N : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) : Matrix (Fin N) (Fin N) R :=
  (A.submatrix (Matrix.evenBlockEquiv N) (Matrix.evenBlockEquiv N)).toBlocks₁₂ *
    Matrix.reversal N R

/-- Definitional expansion of `centrosymBlockC`. -/
theorem centrosymBlockC_def {N : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) :
    centrosymBlockC A =
      (A.submatrix (Matrix.evenBlockEquiv N) (Matrix.evenBlockEquiv N)).toBlocks₁₂ *
        Matrix.reversal N R :=
  rfl

end PDEAndDiscretizationDefs
end Papers.arxiv_2503_08227
