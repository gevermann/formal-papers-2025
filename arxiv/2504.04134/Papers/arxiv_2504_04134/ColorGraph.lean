module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TauCeti.Algebra.MonoidAlgebra.Basis

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Color Graphs, Cayley Color Graphs, and the Left-Regular Fourier Transpose Identity

Foundational definitions, spectral invariance under vertex equivalences, Cayley color graphs
$\Gamma(G; \alpha)$, and the left-regular Fourier transpose identity
$\mathrm{adj}(\Gamma(G; \alpha)) = (\hat{\alpha}(\rho_{\mathrm{reg}}))^T$
(`main.tex`, `arXiv:2504.04134v1`, Section 2 `lines 82–91`).

## Main declarations

- **Color graphs and spectral invariance** (`Papers.«arxiv-2504.04134»`):
  - `ColorGraph`, `ColorGraph.adjMatrix`, `ColorGraph.comap`,
    `ColorGraph.charpoly_adjMatrix_comap_equiv`, `ColorGraph.spectrum_adjMatrix_comap_equiv`,
    `ColorGraph.mulVec_adjMatrix_comap_equiv_iff`,
    `ColorGraph.mem_eigenspace_toLin'_adjMatrix_comap_equiv_iff`,
    `ColorGraph.eigenspaceComapLinearEquiv`.
- **Cayley color graphs and left-regular Fourier transform**:
  - `ColorGraph.cayley`, `ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix`,
    `ColorGraph.cayley_comap_mulRight`, `ColorGraph.toMatrix_leftRegular_apply`,
    `ColorGraph.transpose_toMatrix_leftRegular_apply`,
    `ColorGraph.adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform`,
    `ColorGraph.adjMatrix_cayley_eq_sum_smul_transpose`,
    `ColorGraph.charpoly_adjMatrix_cayley_eq_charpoly_fourierTransform`,
    `ColorGraph.spectrum_adjMatrix_cayley_eq_spectrum_fourierTransform`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`):
  - Section 2 (`lines 82–84`): `ColorGraph`, `ColorGraph.adjMatrix`, `ColorGraph.cayley`.
  - Section 2 (`lines 86–91`): `ColorGraph.adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform`,
    `ColorGraph.adjMatrix_cayley_eq_sum_smul_transpose`,
    `ColorGraph.adjMatrix_cayley_eq_rightWalkMatrix`.
-/

public section

namespace Papers.arxiv_2504_04134

open scoped Matrix

/-! ### 1. Color Graphs, Adjacency Matrices, and Spectral Invariance -/

/-- A complex-valued directed edge-colored graph $\Gamma = (V; c)$ on a vertex type `V`, assigning
a color `color u v : ℂ` to every ordered vertex pair `(u, v)`. Non-edges carry color `0`. -/
@[ext]
structure ColorGraph (V : Type*) where
  /-- The complex color assigned to each directed pair `(u, v)`. -/
  color : V → V → ℂ

namespace ColorGraph

section Basic

variable {V W : Type*}

/-- The adjacency matrix $\mathrm{adj}(\Gamma)$ of a color graph `Γ`, with `(u, v)` entry
`Γ.color u v`. -/
def adjMatrix (Γ : ColorGraph V) : Matrix V V ℂ :=
  Matrix.of Γ.color

/-- Definitional unfolding of `ColorGraph.adjMatrix`. -/
theorem adjMatrix_def (Γ : ColorGraph V) :
    Γ.adjMatrix = Matrix.of Γ.color :=
  (rfl)

@[simp, grind =]
theorem adjMatrix_apply (Γ : ColorGraph V) (u v : V) :
    Γ.adjMatrix u v = Γ.color u v :=
  (rfl)

/-- Passing from a color graph to its adjacency matrix is injective. -/
theorem adjMatrix_injective : Function.Injective (adjMatrix (V := V)) := by
  intro Γ₁ Γ₂ h
  ext u v
  exact congrFun₂ h u v

@[simp]
theorem adjMatrix_inj {Γ₁ Γ₂ : ColorGraph V} :
    Γ₁.adjMatrix = Γ₂.adjMatrix ↔ Γ₁ = Γ₂ :=
  adjMatrix_injective.eq_iff

/-- Pull a color graph back along a vertex map `f : W → V`. -/
def comap (f : W → V) (Γ : ColorGraph V) : ColorGraph W where
  color u v := Γ.color (f u) (f v)

/-- Definitional unfolding of `ColorGraph.comap`. -/
theorem comap_def (f : W → V) (Γ : ColorGraph V) :
    Γ.comap f = ⟨fun u v ↦ Γ.color (f u) (f v)⟩ :=
  (rfl)

@[simp, grind =]
theorem comap_color (f : W → V) (Γ : ColorGraph V) (u v : W) :
    (Γ.comap f).color u v = Γ.color (f u) (f v) :=
  (rfl)

@[simp]
theorem comap_id (Γ : ColorGraph V) : Γ.comap id = Γ :=
  (rfl)

/-- Pulling back along a composition agrees with iterated pullback. -/
theorem comap_comap {U : Type*} (f : U → W) (g : W → V) (Γ : ColorGraph V) :
    (Γ.comap g).comap f = Γ.comap (g ∘ f) :=
  (rfl)

/-- The adjacency matrix of `Γ.comap f` is the principal submatrix `Γ.adjMatrix.submatrix f f`. -/
theorem adjMatrix_comap (f : W → V) (Γ : ColorGraph V) :
    (Γ.comap f).adjMatrix = Γ.adjMatrix.submatrix f f :=
  (rfl)

/-- Along a bijection `e : W ≃ V`, `(Γ.comap e).adjMatrix` is the reindexed matrix
`Matrix.reindex e.symm e.symm Γ.adjMatrix`. -/
theorem adjMatrix_comap_equiv (e : W ≃ V) (Γ : ColorGraph V) :
    (Γ.comap e).adjMatrix = Matrix.reindex e.symm e.symm Γ.adjMatrix :=
  (rfl)

end Basic

section Spectral

section DecidableSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A scalar belongs to `spectrum ℂ Γ.adjMatrix` iff it is a root of `Γ.adjMatrix.charpoly`. -/
theorem mem_spectrum_adjMatrix_iff_isRoot_charpoly (Γ : ColorGraph V) (μ : ℂ) :
    μ ∈ spectrum ℂ Γ.adjMatrix ↔ Γ.adjMatrix.charpoly.IsRoot μ :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

/-- `μ` is an eigenvalue of `Γ.adjMatrix.toLin'` iff `μ ∈ spectrum ℂ Γ.adjMatrix`. -/
theorem hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum (Γ : ColorGraph V) (μ : ℂ) :
    Module.End.HasEigenvalue Γ.adjMatrix.toLin' μ ↔ μ ∈ spectrum ℂ Γ.adjMatrix := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']

/-- `μ` is an eigenvalue of `Γ.adjMatrix.toLin'` iff it is a root of `Γ.adjMatrix.charpoly`. -/
theorem hasEigenvalue_toLin'_adjMatrix_iff_isRoot_charpoly (Γ : ColorGraph V) (μ : ℂ) :
    Module.End.HasEigenvalue Γ.adjMatrix.toLin' μ ↔ Γ.adjMatrix.charpoly.IsRoot μ := by
  rw [hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum, mem_spectrum_adjMatrix_iff_isRoot_charpoly]

/-- Membership in the `μ`-eigenspace of `Γ.adjMatrix.toLin'` is the matrix-vector equation
`Γ.adjMatrix *ᵥ v = μ • v`. -/
theorem mem_eigenspace_toLin'_adjMatrix_iff (Γ : ColorGraph V) (μ : ℂ) (v : V → ℂ) :
    v ∈ Module.End.eigenspace Γ.adjMatrix.toLin' μ ↔ Γ.adjMatrix *ᵥ v = μ • v :=
  Module.End.mem_eigenspace_iff

/-- `μ` is an eigenvalue of `Γ.adjMatrix.toLin'` iff there exists a nonzero vector `v` satisfying
`Γ.adjMatrix *ᵥ v = μ • v`. -/
theorem hasEigenvalue_toLin'_adjMatrix_iff_exists_mulVec (Γ : ColorGraph V) (μ : ℂ) :
    Module.End.HasEigenvalue Γ.adjMatrix.toLin' μ ↔
      ∃ v : V → ℂ, v ≠ 0 ∧ Γ.adjMatrix *ᵥ v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, (mem_eigenspace_toLin'_adjMatrix_iff Γ μ v).mp hv.1⟩
  · rintro ⟨v, hv0, hv⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨(mem_eigenspace_toLin'_adjMatrix_iff Γ μ v).mpr hv, hv0⟩

end DecidableSpectral

section EquivTransport

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Matrix-vector eigenvalue equations on `Γ.comap e` transport to `Γ` via `v ↦ v ∘ e.symm`. -/
theorem mulVec_adjMatrix_comap_equiv_iff (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ) (v : W → ℂ) :
    (Γ.comap e).adjMatrix *ᵥ v = μ • v ↔ Γ.adjMatrix *ᵥ (v ∘ e.symm) = μ • (v ∘ e.symm) := by
  constructor
  · intro hv
    ext x
    have hx := congrFun hv (e.symm x)
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, comap_color, e.apply_symm_apply,
      Pi.smul_apply, smul_eq_mul] at hx ⊢
    calc
      ∑ y : V, Γ.color x y * v (e.symm y)
          = ∑ w : W, Γ.color x (e w) * v (e.symm (e w)) :=
            (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = ∑ w : W, Γ.color x (e w) * v w := Finset.sum_congr rfl fun w _ ↦ by simp
      _ = μ * v (e.symm x) := hx
  · intro hv
    ext w
    have hw := congrFun hv (e w)
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, comap_color, Function.comp_apply,
      e.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
    calc
      ∑ w' : W, Γ.color (e w) (e w') * v w'
          = ∑ w' : W, Γ.color (e w) (e w') * v (e.symm (e w')) :=
            Finset.sum_congr rfl fun w' _ ↦ by simp
      _ = ∑ y : V, Γ.color (e w) y * v (e.symm y) := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = μ * v w := hw

variable [DecidableEq V] [DecidableEq W]

/-- Pulling a color graph back along a vertex equivalence preserves the characteristic polynomial
of its adjacency matrix. -/
theorem charpoly_adjMatrix_comap_equiv (e : W ≃ V) (Γ : ColorGraph V) :
    (Γ.comap e).adjMatrix.charpoly = Γ.adjMatrix.charpoly := by
  rw [adjMatrix_comap_equiv, Matrix.charpoly_reindex]

/-- Pulling a color graph back along a vertex equivalence preserves the spectrum of its adjacency
matrix. -/
theorem spectrum_adjMatrix_comap_equiv (e : W ≃ V) (Γ : ColorGraph V) :
    spectrum ℂ (Γ.comap e).adjMatrix = spectrum ℂ Γ.adjMatrix := by
  ext μ
  simp only [mem_spectrum_adjMatrix_iff_isRoot_charpoly, charpoly_adjMatrix_comap_equiv]

/-- Pulling a color graph back along a vertex equivalence preserves eigenvalues of `toLin'`. -/
theorem hasEigenvalue_toLin'_adjMatrix_comap_equiv_iff (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ) :
    Module.End.HasEigenvalue (Γ.comap e).adjMatrix.toLin' μ ↔
      Module.End.HasEigenvalue Γ.adjMatrix.toLin' μ := by
  simp only [hasEigenvalue_toLin'_adjMatrix_iff_mem_spectrum, spectrum_adjMatrix_comap_equiv]

/-- Under `e : W ≃ V`, `v` lies in the `μ`-eigenspace of `(Γ.comap e).adjMatrix.toLin'` iff
`v ∘ e.symm` lies in the `μ`-eigenspace of `Γ.adjMatrix.toLin'`. -/
theorem mem_eigenspace_toLin'_adjMatrix_comap_equiv_iff (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ)
    (v : W → ℂ) :
    v ∈ Module.End.eigenspace (Γ.comap e).adjMatrix.toLin' μ ↔
      (v ∘ e.symm) ∈ Module.End.eigenspace Γ.adjMatrix.toLin' μ := by
  simp only [mem_eigenspace_toLin'_adjMatrix_iff, mulVec_adjMatrix_comap_equiv_iff]

/-- Linear isomorphism between the `μ`-eigenspace of `(Γ.comap e).adjMatrix.toLin'` and the
`μ`-eigenspace of `Γ.adjMatrix.toLin'` sending `v` to `v ∘ e.symm`. -/
def eigenspaceComapLinearEquiv (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ) :
    Module.End.eigenspace (Γ.comap e).adjMatrix.toLin' μ ≃ₗ[ℂ]
      Module.End.eigenspace Γ.adjMatrix.toLin' μ where
  toFun v := ⟨v.1 ∘ e.symm, (mem_eigenspace_toLin'_adjMatrix_comap_equiv_iff e Γ μ v.1).mp v.2⟩
  invFun u := ⟨u.1 ∘ e, (mem_eigenspace_toLin'_adjMatrix_comap_equiv_iff e Γ μ (u.1 ∘ e)).mpr
    (by
      have heq : (u.1 ∘ e) ∘ e.symm = u.1 := funext fun x ↦ by simp
      rw [heq]
      exact u.2)⟩
  left_inv v := Subtype.ext (funext fun w ↦ by simp)
  right_inv u := Subtype.ext (funext fun x ↦ by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem eigenspaceComapLinearEquiv_apply (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ)
    (v : Module.End.eigenspace (Γ.comap e).adjMatrix.toLin' μ) (x : V) :
    (eigenspaceComapLinearEquiv e Γ μ v : V → ℂ) x = (v : W → ℂ) (e.symm x) :=
  (rfl)

@[simp]
theorem eigenspaceComapLinearEquiv_symm_apply (e : W ≃ V) (Γ : ColorGraph V) (μ : ℂ)
    (u : Module.End.eigenspace Γ.adjMatrix.toLin' μ) (w : W) :
    ((eigenspaceComapLinearEquiv e Γ μ).symm u : W → ℂ) w = (u : V → ℂ) (e w) :=
  (rfl)

end EquivTransport

end Spectral

/-! ### 2. Cayley Color Graphs and Left-Regular Fourier Transform -/

section Cayley

/-- The **Cayley color graph** $\Gamma(G; \alpha)$ of a group `G` with color function
`α : G → ℂ`, assigning color `α (g' * g⁻¹)` to the directed pair `(g, g')`. -/
def cayley (G : Type*) [Group G] (α : G → ℂ) : ColorGraph G where
  color g g' := α (g' * g⁻¹)

/-- Definitional unfolding of `ColorGraph.cayley`. -/
theorem cayley_def (G : Type*) [Group G] (α : G → ℂ) :
    cayley G α = ⟨fun g g' ↦ α (g' * g⁻¹)⟩ :=
  (rfl)

@[simp, grind =]
theorem cayley_color {G : Type*} [Group G] (α : G → ℂ) (g g' : G) :
    (cayley G α).color g g' = α (g' * g⁻¹) :=
  (rfl)

variable {G : Type*} [Group G]

/-- Entrywise formula for the adjacency matrix of `ColorGraph.cayley G α`. -/
@[grind =]
theorem adjMatrix_cayley_apply (α : G → ℂ) (g g' : G) :
    (cayley G α).adjMatrix g g' = α (g' * g⁻¹) :=
  (rfl)

/-- The adjacency matrix of `ColorGraph.cayley G α` equals `TauCeti.rightWalkMatrix α`. -/
theorem adjMatrix_cayley_eq_rightWalkMatrix (α : G → ℂ) :
    (cayley G α).adjMatrix = TauCeti.rightWalkMatrix α := by
  ext s t
  rw [adjMatrix_cayley_apply, TauCeti.rightWalkMatrix_apply]

/-- Right multiplication on `G` is a color-preserving automorphism of `ColorGraph.cayley G α`. -/
@[simp]
theorem cayley_comap_mulRight (α : G → ℂ) (γ : G) :
    (cayley G α).comap (· * γ) = cayley G α := by
  ext g g'
  simp only [comap_color, cayley_color, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- Pulling `ColorGraph.cayley G α` back along a group isomorphism `φ : H ≃* G` yields
`ColorGraph.cayley H (α ∘ φ)`. -/
theorem cayley_comap_mulEquiv {H : Type*} [Group H] (φ : H ≃* G) (α : G → ℂ) :
    (cayley G α).comap φ = cayley H (α ∘ φ) := by
  ext h h'
  simp only [comap_color, cayley_color, Function.comp_apply, map_mul, map_inv]

/-- The adjacency matrix of `ColorGraph.cayley G α` is symmetric iff `α g⁻¹ = α g` for all
`g : G`. -/
theorem isSymm_adjMatrix_cayley_iff (α : G → ℂ) :
    (cayley G α).adjMatrix.IsSymm ↔ ∀ g : G, α g⁻¹ = α g := by
  constructor
  · intro h g
    have hg := congrFun₂ h g 1
    simpa [Matrix.transpose_apply, adjMatrix_cayley_apply] using hg.symm
  · intro h
    ext g g'
    simp only [Matrix.transpose_apply, adjMatrix_cayley_apply]
    rw [← h (g' * g⁻¹), mul_inv_rev, inv_inv]

/-- The conjugate transpose of `(cayley G α).adjMatrix` is the adjacency matrix of
`cayley G (fun g ↦ star (α g⁻¹))`. -/
theorem conjTranspose_adjMatrix_cayley (α : G → ℂ) :
    (cayley G α).adjMatrixᴴ = (cayley G (fun g ↦ star (α g⁻¹))).adjMatrix := by
  ext g g'
  simp only [Matrix.conjTranspose_apply, adjMatrix_apply, cayley_color, mul_inv_rev, inv_inv]

end Cayley

section RegularFourier

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- In `MonoidAlgebra.basis G ℂ`, the matrix of `Representation.leftRegular ℂ G g` has `(s, t)`
entry `1` if `g * t = s` and `0` otherwise. -/
theorem toMatrix_leftRegular_apply (g s t : G) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (Representation.leftRegular ℂ G g) s t = if g * t = s then 1 else 0 := by
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_repr, MonoidAlgebra.basis_apply,
    Representation.ofMulAction_single, smul_eq_mul, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- The transpose of the left-regular matrix of `g` has `(s, t)` entry `1` if `g * s = t` and `0`
otherwise. -/
theorem transpose_toMatrix_leftRegular_apply (g s t : G) :
    (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (Representation.leftRegular ℂ G g))ᵀ s t = if g * s = t then 1 else 0 := by
  rw [Matrix.transpose_apply, toMatrix_leftRegular_apply]

/-- In `MonoidAlgebra.basis G ℂ`, the matrix of `TauCeti.fourierTransform α (leftRegular ℂ G)` has
`(s, t)` entry `α (s * t⁻¹)`. -/
theorem toMatrix_fourierTransform_leftRegular_apply (α : G → ℂ) (s t : G) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (TauCeti.fourierTransform α (Representation.leftRegular ℂ G)) s t = α (s * t⁻¹) := by
  rw [TauCeti.fourierTransform_def, map_sum, Matrix.sum_apply]
  simp_rw [map_smul, Matrix.smul_apply, smul_eq_mul, toMatrix_leftRegular_apply]
  rw [Finset.sum_eq_single (s * t⁻¹)]
  · simp
  · intro g _ hne
    have hne' : g * t ≠ s := fun h ↦ hne (eq_mul_inv_of_mul_eq h)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Fourier-transform transpose identity**: the adjacency matrix of the Cayley color graph
`ColorGraph.cayley G α` equals the transpose of the matrix of `hat(α)(ρ_reg)` in the standard
basis `MonoidAlgebra.basis G ℂ`. -/
theorem adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform (α : G → ℂ) :
    (cayley G α).adjMatrix =
      (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (TauCeti.fourierTransform α (Representation.leftRegular ℂ G)))ᵀ := by
  ext s t
  rw [adjMatrix_cayley_apply, Matrix.transpose_apply, toMatrix_fourierTransform_leftRegular_apply]

/-- **Linear-combination transpose identity**: `(cayley G α).adjMatrix` equals
`∑ g : G, α g • (ρ_reg(g))^T` in the standard basis `MonoidAlgebra.basis G ℂ`. -/
theorem adjMatrix_cayley_eq_sum_smul_transpose (α : G → ℂ) :
    (cayley G α).adjMatrix =
      ∑ g : G, α g • (LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (Representation.leftRegular ℂ G g))ᵀ := by
  rw [adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform, TauCeti.fourierTransform_def,
    map_sum, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, Matrix.transpose_smul]

/-- The characteristic polynomial of `(cayley G α).adjMatrix` coincides with the characteristic
polynomial of `TauCeti.fourierTransform α (Representation.leftRegular ℂ G)`. -/
theorem charpoly_adjMatrix_cayley_eq_charpoly_fourierTransform (α : G → ℂ) :
    (cayley G α).adjMatrix.charpoly =
      (TauCeti.fourierTransform α (Representation.leftRegular ℂ G)).charpoly := by
  rw [adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform, Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix]

/-- The spectrum of `(cayley G α).adjMatrix` coincides with the spectrum of the endomorphism
`TauCeti.fourierTransform α (Representation.leftRegular ℂ G)`. -/
theorem spectrum_adjMatrix_cayley_eq_spectrum_fourierTransform (α : G → ℂ) :
    spectrum ℂ (cayley G α).adjMatrix =
      spectrum ℂ (TauCeti.fourierTransform α (Representation.leftRegular ℂ G)) := by
  rw [adjMatrix_cayley_eq_transpose_toMatrix_fourierTransform, Matrix.spectrum_transpose,
    LinearMap.spectrum_toMatrix]

end RegularFourier

end ColorGraph

end Papers.arxiv_2504_04134

end
