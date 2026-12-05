module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.Analysis.Matrix.BlockPerturbation

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Core Definitions for Persistent Simplicial Laplacians

Foundational definitions and basic API for `arXiv:2506.21352v1` (*"Lipschitz Bounds for
Persistent Laplacian Eigenvalues under One-Simplex Insertions"*):

1. **Zero-padded block matrices**: `zeroPadMatrix M = diag(M, 0)` bordering an `m × m` real
   matrix with a trailing zero row and column, preserving Hermiticity and positive
   semidefiniteness.
2. **Simplicial filtrations and Vietoris–Rips complexes** (Section 2.1):
   `ComplexFiltration`, `ComplexFiltration.const`, `closedVietorisRips`,
   `ComplexFiltration.vietorisRips`, and `ComplexFiltration.strictMono_chain_card_le`.
3. **Chain boundaries, up-persistent subspaces, and up-persistent Laplacians** (Section 2.2):
   `chainBoundary`, `ambientUpLaplacian`, `upImageSubmodule`, `upPersistentLaplacian`, `upDim`,
   `upEigenvalues`, `upLaplacianMatrix`, `ambientUpEigenvalues`, and `ambientUpLaplacianMatrix`,
   together with `coe_upPersistentLaplacian_eq_hodgeLaplacian` linking `upPersistentLaplacian` to
   `AbstractSimplicialComplex.hodgeLaplacian`.

## Main declarations

- `Papers.arxiv_2506_21352.zeroPadMatrix`,
  `Papers.arxiv_2506_21352.isHermitian_zeroPadMatrix`,
  `Papers.arxiv_2506_21352.posSemidef_zeroPadMatrix`.
- `Papers.arxiv_2506_21352.ComplexFiltration`,
  `Papers.arxiv_2506_21352.ComplexFiltration.const`,
  `Papers.arxiv_2506_21352.closedVietorisRips`,
  `Papers.arxiv_2506_21352.vietorisRipsComplex_le_closedVietorisRips`,
  `Papers.arxiv_2506_21352.ComplexFiltration.vietorisRips`,
  `Papers.arxiv_2506_21352.ComplexFiltration.strictMono_chain_card_le`.
- `Papers.arxiv_2506_21352.chainBoundary`,
  `Papers.arxiv_2506_21352.ambientUpLaplacian`,
  `Papers.arxiv_2506_21352.upImageSubmodule`,
  `Papers.arxiv_2506_21352.upPersistentLaplacian`,
  `Papers.arxiv_2506_21352.coe_upPersistentLaplacian_eq_hodgeLaplacian`,
  `Papers.arxiv_2506_21352.upDim`, `Papers.arxiv_2506_21352.upEigenvalues`,
  `Papers.arxiv_2506_21352.upLaplacianMatrix`,
  `Papers.arxiv_2506_21352.ambientUpEigenvalues`,
  `Papers.arxiv_2506_21352.ambientUpLaplacianMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Section 2.1 (Definitions 2.1–2.2, lines 95–122): `ComplexFiltration`, `closedVietorisRips`,
    `ComplexFiltration.vietorisRips`, `ComplexFiltration.strictMono_chain_card_le`.
  - Section 2.2 (Definitions 2.3–2.5, lines 128–174): `chainBoundary`, `ambientUpLaplacian`,
    `upImageSubmodule`, `upPersistentLaplacian`, `upDim`, `upEigenvalues`.
  - Section 2.3 (Equation `(1)`, lines 180–190): `zeroPadMatrix`.

## Formalization Notes

- None in this module; see `README.md#formalization-notes` for statement discrepancies in
  Sections 3.1–3.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Zero-Padded Block Matrices -/

section ZeroPadDefs

/-- Zero-padded block matrix `diag(M, 0)` of size `(m + 1) × (m + 1)` obtained by bordering a real
`m × m` matrix `M` with one trailing zero row and column. -/
def zeroPadMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Definitional equation for `zeroPadMatrix`. -/
theorem zeroPadMatrix_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    zeroPadMatrix M =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks M 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)) := rfl

/-- Bordering a Hermitian matrix `M` by a zero block preserves Hermiticity. -/
theorem isHermitian_zeroPadMatrix {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : (zeroPadMatrix M).IsHermitian :=
  (hM.fromBlocks_zero isHermitian_zero).reindex finSumFinEquiv

/-- Bordering a positive semidefinite matrix `M` by a zero block preserves positive
semidefiniteness. -/
theorem posSemidef_zeroPadMatrix {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : (zeroPadMatrix M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_zeroPadMatrix hM.isHermitian)
    fun x ↦ ?_
  let y : Fin m → ℝ := fun i ↦ x (finSumFinEquiv (Sum.inl i))
  have hquad : star x ⬝ᵥ zeroPadMatrix M *ᵥ x = star y ⬝ᵥ M *ᵥ y := by
    simp only [zeroPadMatrix_def, star_trivial, dotProduct, mulVec, reindex_apply,
      submatrix_apply]
    rw [← Fintype.sum_equiv finSumFinEquiv _ _ fun _ ↦ rfl]
    simp_rw [← Fintype.sum_equiv finSumFinEquiv _ _ fun _ ↦ rfl,
      Equiv.symm_apply_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [y, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [hquad]
  exact hM.dotProduct_mulVec_nonneg y

end ZeroPadDefs

/-! ### 2. Filtrations of Finite Simplicial Complexes -/

section Filtration

/-- A one-parameter filtration `{K(r)}_{r ≥ 0}` of finite simplicial complexes on vertex set `V`:
monotone in `r ≥ 0` with finite complexes and finitely many distinct complexes across `r ≥ 0`
(equivalently, finitely many strict inclusions). -/
@[ext]
structure ComplexFiltration (V : Type*) where
  /-- Simplicial complex `K(r)` at filtration scale `r`. -/
  complex : ℝ → AbstractSimplicialComplex V
  /-- Monotonicity `K(r) ≤ K(s)` for `0 ≤ r ≤ s`. -/
  mono : ∀ ⦃r s : ℝ⦄, 0 ≤ r → r ≤ s → complex r ≤ complex s
  /-- Finiteness of the face set of `K(r)` for every `r ≥ 0`. -/
  finite_faces : ∀ r : ℝ, 0 ≤ r → (complex r).faces.Finite
  /-- Finiteness of the image `{K(r) | r ≥ 0}` (finitely many strict inclusions). -/
  finite_range : (complex '' Set.Ici (0 : ℝ)).Finite

/-- Finite face instance for `F.complex r` whenever `0 ≤ r`. -/
theorem ComplexFiltration.finite_face {V : Type*} (F : ComplexFiltration V) {r : ℝ}
    (hr : 0 ≤ r) : Finite (TauCeti.SetLike.Face (F.complex r)) :=
  F.finite_faces r hr

/-- Constant filtration `r ↦ K` for a finite simplicial complex `K`. -/
def ComplexFiltration.const {V : Type*} (K : AbstractSimplicialComplex V)
    (hK : K.faces.Finite) : ComplexFiltration V where
  complex := fun _ ↦ K
  mono := fun _ _ _ _ ↦ le_rfl
  finite_faces := fun _ _ ↦ hK
  finite_range := (Set.finite_singleton K).subset fun _ ⟨_, _, h⟩ ↦ h ▸ Set.mem_singleton K

/-- Definitional equation for `ComplexFiltration.const`. -/
theorem ComplexFiltration.const_def {V : Type*} (K : AbstractSimplicialComplex V)
    (hK : K.faces.Finite) :
    ComplexFiltration.const K hK =
      { complex := fun _ ↦ K
        mono := fun _ _ _ _ ↦ le_rfl
        finite_faces := fun _ _ ↦ hK
        finite_range := (Set.finite_singleton K).subset fun _ ⟨_, _, h⟩ ↦
          h ▸ Set.mem_singleton K } := rfl

/-- Complex at scale `r` in `ComplexFiltration.const K hK`. -/
@[simp, grind =]
theorem ComplexFiltration.const_complex {V : Type*} (K : AbstractSimplicialComplex V)
    (hK : K.faces.Finite) (r : ℝ) :
    (ComplexFiltration.const K hK).complex r = K := rfl

/-- Closed Vietoris–Rips complex on a pseudometric space `V` at scale `r ≥ 0`: nonempty finite
subsets of diameter at most `r`. -/
def closedVietorisRips (V : Type*) [PseudoMetricSpace V] (r : ℝ) (hr : 0 ≤ r) :
    AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]
      exact hr⟩

/-- Definitional equation for `closedVietorisRips`. -/
theorem closedVietorisRips_def (V : Type*) [PseudoMetricSpace V] (r : ℝ) (hr : 0 ≤ r) :
    (closedVietorisRips V r hr).faces =
      {σ : Finset V | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r} := rfl

/-- Membership characterization for `closedVietorisRips`. -/
@[simp, grind =]
theorem mem_closedVietorisRips_iff {V : Type*} [PseudoMetricSpace V] {r : ℝ} {hr : 0 ≤ r}
    {σ : Finset V} :
    σ ∈ closedVietorisRips V r hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r :=
  Iff.rfl

/-- For any positive radius `r > 0`, the open Vietoris–Rips complex
`AbstractSimplicialComplex.vietorisRipsComplex V r hr` is a subcomplex of
`closedVietorisRips V r hr.le`. -/
theorem vietorisRipsComplex_le_closedVietorisRips (V : Type*) [PseudoMetricSpace V]
    (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex.vietorisRipsComplex V r hr ≤ closedVietorisRips V r hr.le :=
  fun _ ⟨hσ, hdist⟩ ↦ ⟨hσ, fun x hx y hy ↦ (hdist x hx y hy).le⟩

/-- Closed Vietoris–Rips filtration on a finite pseudometric space `V`. -/
def ComplexFiltration.vietorisRips (V : Type*) [Fintype V] [PseudoMetricSpace V] :
    ComplexFiltration V where
  complex := fun r ↦ closedVietorisRips V (max r 0) (le_max_right r 0)
  mono := fun r s _ hrs σ ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun x hx y hy ↦ (hdist x hx y hy).trans (max_le_max hrs le_rfl)⟩
  finite_faces := fun _ _ ↦ Set.toFinite _
  finite_range := by
    have hfin : Finite (AbstractSimplicialComplex V) :=
      Finite.of_injective (fun K : AbstractSimplicialComplex V ↦ K.faces)
        SetLike.coe_injective
    exact Set.toFinite _

/-- Definitional equation for `ComplexFiltration.vietorisRips`. -/
theorem ComplexFiltration.vietorisRips_def (V : Type*) [Fintype V] [PseudoMetricSpace V] :
    ComplexFiltration.vietorisRips V =
      { complex := fun r ↦ closedVietorisRips V (max r 0) (le_max_right r 0)
        mono := fun r s _ hrs σ ⟨hσ, hdist⟩ ↦
          ⟨hσ, fun x hx y hy ↦ (hdist x hx y hy).trans (max_le_max hrs le_rfl)⟩
        finite_faces := fun _ _ ↦ Set.toFinite _
        finite_range := by
          have hfin : Finite (AbstractSimplicialComplex V) :=
            Finite.of_injective (fun K : AbstractSimplicialComplex V ↦ K.faces)
              SetLike.coe_injective
          exact Set.toFinite _ } := rfl

/-- Complex at scale `r` in `ComplexFiltration.vietorisRips V`. -/
@[simp, grind =]
theorem ComplexFiltration.vietorisRips_complex (V : Type*) [Fintype V] [PseudoMetricSpace V]
    (r : ℝ) :
    (ComplexFiltration.vietorisRips V).complex r =
      closedVietorisRips V (max r 0) (le_max_right r 0) := rfl

/-- Because `F.complex '' Set.Ici 0` is finite, any finite chain of nonnegative radii on which
`F.complex` increases strictly has length at most `(F.complex '' Set.Ici (0 : ℝ)).ncard`. -/
theorem ComplexFiltration.strictMono_chain_card_le {V : Type*} (F : ComplexFiltration V)
    {m : ℕ} (r : Fin m → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hstrict : StrictMono (fun i ↦ F.complex (r i))) :
    m ≤ (F.complex '' Set.Ici (0 : ℝ)).ncard := by
  have himg : Set.range (fun i ↦ F.complex (r i)) ⊆ F.complex '' Set.Ici (0 : ℝ) := by
    rintro K ⟨i, rfl⟩
    exact ⟨r i, hr0 i, rfl⟩
  have hle := Set.ncard_le_ncard himg F.finite_range
  rwa [Set.ncard_range_of_injective hstrict.injective, Nat.card_fin] at hle

end Filtration

/-! ### 3. Up-Persistent Subspaces, Laplacians, and Eigenvalue Enumerations -/

section UpLaplacian

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)
  [Finite (TauCeti.SetLike.Face K)]

/-- Simplicial boundary operator `∂_{k + 1} : C_{k + 1}(K) →L[ℝ] C_k(K)` on unit-weight
orthonormal `ℓ²`-chain spaces. -/
def chainBoundary (k : ℕ) : K.HilbertChain (k + 1) →L[ℝ] K.HilbertChain k :=
  K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k

/-- Definitional equation for `chainBoundary`. -/
theorem chainBoundary_def (k : ℕ) :
    chainBoundary K k =
      K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight k := rfl

/-- Explicit action of `chainBoundary K k` on the standard orthonormal basis of `(k + 1)`-cells. -/
@[simp, grind =]
theorem chainBoundary_hilbertBasis (k : ℕ) (c : K.RealizationCell (k + 1)) :
    chainBoundary K k (K.hilbertBasis (k + 1) c) =
      ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (c.face j) := by
  rw [chainBoundary_def,
    K.weightedBoundary_hilbertBasis K.isPositiveSimplicialWeight_unitSimplicialWeight k c]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Ambient up-Laplacian `L_k^{\mathrm{up}}(K) = ∂_{k + 1} ∘ ∂_{k + 1}^*` on `C_k(K)`. -/
def ambientUpLaplacian (k : ℕ) : K.HilbertChain k →L[ℝ] K.HilbertChain k :=
  (chainBoundary K k).comp (ContinuousLinearMap.adjoint (chainBoundary K k))

/-- Definitional equation for `ambientUpLaplacian`. -/
theorem ambientUpLaplacian_def (k : ℕ) :
    ambientUpLaplacian K k =
      (chainBoundary K k).comp (ContinuousLinearMap.adjoint (chainBoundary K k)) := rfl

/-- Application formula for `ambientUpLaplacian K k`. -/
@[simp, grind =]
theorem ambientUpLaplacian_apply (k : ℕ) (x : K.HilbertChain k) :
    ambientUpLaplacian K k x =
      chainBoundary K k (ContinuousLinearMap.adjoint (chainBoundary K k) x) := rfl

/-- The ambient up-Laplacian `ambientUpLaplacian K k` is symmetric. -/
theorem isSymmetric_ambientUpLaplacian (k : ℕ) :
    (ambientUpLaplacian K k).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ambientUpLaplacian_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form of the ambient up-Laplacian:
`⟪L_k^{\mathrm{up}}(K) x, x⟫ = ‖∂_{k + 1}^* x‖²`. -/
theorem inner_ambientUpLaplacian_self (k : ℕ) (x : K.HilbertChain k) :
    ⟪ambientUpLaplacian K k x, x⟫_ℝ =
      ‖ContinuousLinearMap.adjoint (chainBoundary K k) x‖ ^ 2 := by
  rw [ambientUpLaplacian_apply, ← ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- The ambient up-Laplacian quadratic form is nonnegative. -/
theorem inner_ambientUpLaplacian_self_nonneg (k : ℕ) (x : K.HilbertChain k) :
    0 ≤ ⟪ambientUpLaplacian K k x, x⟫_ℝ := by
  rw [inner_ambientUpLaplacian_self K k x]
  exact sq_nonneg _

/-- Up-persistent image subspace `U_k(K) = \mathrm{im} ∂_{k + 1}(K) ≤ C_k(K)`. -/
def upImageSubmodule (k : ℕ) : Submodule ℝ (K.HilbertChain k) :=
  LinearMap.range (chainBoundary K k).toLinearMap

/-- Definitional equation for `upImageSubmodule`. -/
theorem upImageSubmodule_def (k : ℕ) :
    upImageSubmodule K k = LinearMap.range (chainBoundary K k).toLinearMap := rfl

/-- Membership characterization for `upImageSubmodule K k`. -/
@[simp, grind =]
theorem mem_upImageSubmodule_iff (k : ℕ) {x : K.HilbertChain k} :
    x ∈ upImageSubmodule K k ↔ ∃ y : K.HilbertChain (k + 1), chainBoundary K k y = x :=
  Iff.rfl

/-- Every value of `ambientUpLaplacian K k` lies in `upImageSubmodule K k`. -/
theorem ambientUpLaplacian_mem_upImageSubmodule (k : ℕ) (x : K.HilbertChain k) :
    ambientUpLaplacian K k x ∈ upImageSubmodule K k :=
  ⟨ContinuousLinearMap.adjoint (chainBoundary K k) x, rfl⟩

/-- Every vector orthogonal to `upImageSubmodule K k` lies in the kernel of
`ambientUpLaplacian K k`. -/
theorem ambientUpLaplacian_eq_zero_of_mem_orthogonal (k : ℕ) {x : K.HilbertChain k}
    (hx : x ∈ (upImageSubmodule K k)ᗮ) : ambientUpLaplacian K k x = 0 := by
  have hadj : ContinuousLinearMap.adjoint (chainBoundary K k) x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact hx _ ⟨_, rfl⟩
  rw [ambientUpLaplacian_apply, hadj, map_zero]

/-- Up-persistent Laplacian `Δ_k^K = ∂_{k + 1}(K) ∂_{k + 1}(K)^* |_{U_k(K)}` acting on
`U_k(K)`. -/
def upPersistentLaplacian (k : ℕ) : upImageSubmodule K k →ₗ[ℝ] upImageSubmodule K k :=
  (ambientUpLaplacian K k).toLinearMap.restrict
    (fun x _ ↦ ambientUpLaplacian_mem_upImageSubmodule K k x)

/-- Definitional equation for `upPersistentLaplacian`. -/
theorem upPersistentLaplacian_def (k : ℕ) :
    upPersistentLaplacian K k =
      (ambientUpLaplacian K k).toLinearMap.restrict
        (fun x _ ↦ ambientUpLaplacian_mem_upImageSubmodule K k x) := rfl

/-- Coercion of `upPersistentLaplacian K k x` to `K.HilbertChain k`. -/
@[simp, grind =]
theorem coe_upPersistentLaplacian_apply (k : ℕ) (x : upImageSubmodule K k) :
    (upPersistentLaplacian K k x : K.HilbertChain k) = ambientUpLaplacian K k x.1 := rfl

/-- On `upImageSubmodule K k`, `upPersistentLaplacian K k` agrees with the restriction of
Eckmann's unit-weight combinatorial Hodge Laplacian `K.hodgeLaplacian`. -/
theorem coe_upPersistentLaplacian_eq_hodgeLaplacian (k : ℕ) (x : upImageSubmodule K k) :
    (upPersistentLaplacian K k x : K.HilbertChain k) =
      K.hodgeLaplacian K.isPositiveSimplicialWeight_unitSimplicialWeight k x.1 := by
  let hw := K.isPositiveSimplicialWeight_unitSimplicialWeight
  rw [coe_upPersistentLaplacian_apply, ambientUpLaplacian_apply]
  cases k with
  | zero =>
    rw [K.hodgeLaplacian_zero hw]
    rfl
  | succ n =>
    rw [K.hodgeLaplacian_succ hw n, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    obtain ⟨y, hy⟩ := x.2
    have hcomp := DFunLike.congr_fun
      (K.weightedBoundary_comp_weightedBoundary hw n) y
    rw [ContinuousLinearMap.comp_apply, zero_apply] at hcomp
    have hbd : K.weightedBoundary hw n x.1 = 0 := by
      rw [← hy]
      exact hcomp
    change chainBoundary K (n + 1) (ContinuousLinearMap.adjoint (chainBoundary K (n + 1)) x.1) =
      K.weightedBoundary hw (n + 1)
        (ContinuousLinearMap.adjoint (K.weightedBoundary hw (n + 1)) x.1) +
      ContinuousLinearMap.adjoint (K.weightedBoundary hw n) (K.weightedBoundary hw n x.1)
    rw [hbd, map_zero, add_zero, chainBoundary_def]

/-- The up-persistent Laplacian `upPersistentLaplacian K k` is symmetric. -/
theorem isSymmetric_upPersistentLaplacian (k : ℕ) :
    (upPersistentLaplacian K k).IsSymmetric := fun x y ↦ by
  change ⟪(upPersistentLaplacian K k x : K.HilbertChain k), y.1⟫_ℝ =
    ⟪x.1, (upPersistentLaplacian K k y : K.HilbertChain k)⟫_ℝ
  simp only [coe_upPersistentLaplacian_apply]
  exact isSymmetric_ambientUpLaplacian K k x.1 y.1

/-- The up-persistent Laplacian quadratic form is nonnegative on `U_k(K)`. -/
theorem inner_upPersistentLaplacian_self_nonneg (k : ℕ) (x : upImageSubmodule K k) :
    0 ≤ ⟪upPersistentLaplacian K k x, x⟫_ℝ :=
  inner_ambientUpLaplacian_self_nonneg K k x.1

/-- Dimension `m = \dim_ℝ U_k(K)` of the `k`-th up-persistent subspace. -/
noncomputable def upDim (k : ℕ) : ℕ :=
  Module.finrank ℝ (upImageSubmodule K k)

/-- Definitional equation for `upDim`. -/
theorem upDim_def (k : ℕ) : upDim K k = Module.finrank ℝ (upImageSubmodule K k) := rfl

/-- Nondecreasing eigenvalues `λ₀(Δ_k^K) ≤ ⋯ ≤ λ_{m - 1}(Δ_k^K)` of
`upPersistentLaplacian K k`. -/
noncomputable def upEigenvalues (k : ℕ) : Fin (upDim K k) → ℝ :=
  fun i ↦ (isSymmetric_upPersistentLaplacian K k).eigenvalues rfl i.rev

/-- Definitional equation for `upEigenvalues`. -/
theorem upEigenvalues_def (k : ℕ) (i : Fin (upDim K k)) :
    upEigenvalues K k i = (isSymmetric_upPersistentLaplacian K k).eigenvalues rfl i.rev := rfl

/-- The ascending eigenvalues `upEigenvalues K k` are nondecreasing. -/
theorem upEigenvalues_mono (k : ℕ) : Monotone (upEigenvalues K k) := fun _ _ hij ↦
  (isSymmetric_upPersistentLaplacian K k).eigenvalues_antitone rfl (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of `upPersistentLaplacian K k` is nonnegative. -/
theorem upEigenvalues_nonneg (k : ℕ) (i : Fin (upDim K k)) : 0 ≤ upEigenvalues K k i := by
  let v := (isSymmetric_upPersistentLaplacian K k).eigenvectorBasis rfl i.rev
  have hv : upPersistentLaplacian K k v = upEigenvalues K k i • v :=
    (isSymmetric_upPersistentLaplacian K k).apply_eigenvectorBasis rfl i.rev
  have hnorm : ‖v‖ = 1 :=
    ((isSymmetric_upPersistentLaplacian K k).eigenvectorBasis rfl).orthonormal.1 i.rev
  have hinn : ⟪upPersistentLaplacian K k v, v⟫_ℝ = upEigenvalues K k i := by
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  exact hinn ▸ inner_upPersistentLaplacian_self_nonneg K k v

/-- Matrix of `upPersistentLaplacian K k` in an orthonormal basis `b` of
`upImageSubmodule K k`. -/
def upLaplacianMatrix (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun p q ↦ ⟪upPersistentLaplacian K k (b q), b p⟫_ℝ

/-- Definitional equation for `upLaplacianMatrix`. -/
theorem upLaplacianMatrix_def (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) :
    upLaplacianMatrix K k b =
      Matrix.of fun p q ↦ ⟪upPersistentLaplacian K k (b q), b p⟫_ℝ := rfl

/-- Entry evaluation of `upLaplacianMatrix K k b`. -/
@[simp, grind =]
theorem upLaplacianMatrix_apply (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) (p q : Fin m) :
    upLaplacianMatrix K k b p q = ⟪upPersistentLaplacian K k (b q), b p⟫_ℝ := rfl

/-- The matrix `upLaplacianMatrix K k b` is Hermitian (symmetric). -/
theorem isHermitian_upLaplacianMatrix (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) :
    (upLaplacianMatrix K k b).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, upLaplacianMatrix_apply]
  exact (isSymmetric_upPersistentLaplacian K k (b p) (b q)).trans (real_inner_comm _ _)

/-- The matrix `upLaplacianMatrix K k b` is positive semidefinite. -/
theorem posSemidef_upLaplacianMatrix (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) :
    (upLaplacianMatrix K k b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_upLaplacianMatrix K k b) fun x ↦ ?_
  let v : upImageSubmodule K k := ∑ q : Fin m, x q • b q
  have hquad : star x ⬝ᵥ upLaplacianMatrix K k b *ᵥ x =
      ⟪upPersistentLaplacian K k v, v⟫_ℝ := by
    simp only [v, map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, star_trivial, dotProduct, Matrix.mulVec, upLaplacianMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hquad]
  exact inner_upPersistentLaplacian_self_nonneg K k v

omit [LinearOrder V] in
/-- Real vector space dimension of `K.HilbertChain k` equals the `k`-face count
`K.faceCount k`. -/
theorem finrank_hilbertChain (k : ℕ) :
    Module.finrank ℝ (K.HilbertChain k) = K.faceCount k := by
  let := Fintype.ofFinite (K.RealizationCell k)
  let e : K.HilbertChain k ≃ₗ[ℝ] (K.RealizationCell k → ℝ) :=
    { toFun := fun x c ↦ x c
      invFun := fun f ↦ ⟨f, Memℓp.all f⟩
      left_inv := fun x ↦ by ext c; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    K.natCard_realizationCell_eq_faceCount k]

/-- Nondecreasing eigenvalues of the ambient up-Laplacian `ambientUpLaplacian K k` on
`K.HilbertChain k`. -/
noncomputable def ambientUpEigenvalues (k : ℕ) : Fin (K.faceCount k) → ℝ :=
  fun i ↦ (isSymmetric_ambientUpLaplacian K k).eigenvalues (finrank_hilbertChain K k) i.rev

/-- Definitional equation for `ambientUpEigenvalues`. -/
theorem ambientUpEigenvalues_def (k : ℕ) (i : Fin (K.faceCount k)) :
    ambientUpEigenvalues K k i =
      (isSymmetric_ambientUpLaplacian K k).eigenvalues (finrank_hilbertChain K k) i.rev := rfl

/-- The ascending eigenvalues `ambientUpEigenvalues K k` are nondecreasing. -/
theorem ambientUpEigenvalues_mono (k : ℕ) : Monotone (ambientUpEigenvalues K k) :=
  fun _ _ hij ↦
    (isSymmetric_ambientUpLaplacian K k).eigenvalues_antitone (finrank_hilbertChain K k)
      (Fin.rev_le_rev.mpr hij)

/-- Every ascending eigenvalue of `ambientUpLaplacian K k` is nonnegative. -/
theorem ambientUpEigenvalues_nonneg (k : ℕ) (i : Fin (K.faceCount k)) :
    0 ≤ ambientUpEigenvalues K k i := by
  let v := (isSymmetric_ambientUpLaplacian K k).eigenvectorBasis (finrank_hilbertChain K k) i.rev
  have hv : (ambientUpLaplacian K k).toLinearMap v = ambientUpEigenvalues K k i • v :=
    (isSymmetric_ambientUpLaplacian K k).apply_eigenvectorBasis (finrank_hilbertChain K k) i.rev
  have hnorm : ‖v‖ = 1 :=
    ((isSymmetric_ambientUpLaplacian K k).eigenvectorBasis
      (finrank_hilbertChain K k)).orthonormal.1 i.rev
  have hinn : ⟪(ambientUpLaplacian K k).toLinearMap v, v⟫_ℝ = ambientUpEigenvalues K k i := by
    rw [hv, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
  exact hinn ▸ inner_ambientUpLaplacian_self_nonneg K k v

/-- Matrix of `ambientUpLaplacian K k` in an orthonormal basis `b` of `K.HilbertChain k`. -/
def ambientUpLaplacianMatrix (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ ⟪ambientUpLaplacian K k (b q), b p⟫_ℝ

/-- Definitional equation for `ambientUpLaplacianMatrix`. -/
theorem ambientUpLaplacianMatrix_def (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) :
    ambientUpLaplacianMatrix K k b =
      Matrix.of fun p q ↦ ⟪ambientUpLaplacian K k (b q), b p⟫_ℝ := rfl

/-- Entry evaluation of `ambientUpLaplacianMatrix K k b`. -/
@[simp, grind =]
theorem ambientUpLaplacianMatrix_apply (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) (p q : Fin n) :
    ambientUpLaplacianMatrix K k b p q = ⟪ambientUpLaplacian K k (b q), b p⟫_ℝ := rfl

/-- The matrix `ambientUpLaplacianMatrix K k b` is Hermitian (symmetric). -/
theorem isHermitian_ambientUpLaplacianMatrix (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) :
    (ambientUpLaplacianMatrix K k b).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, ambientUpLaplacianMatrix_apply]
  exact (isSymmetric_ambientUpLaplacian K k (b p) (b q)).trans (real_inner_comm _ _)

/-- The matrix `ambientUpLaplacianMatrix K k b` is positive semidefinite. -/
theorem posSemidef_ambientUpLaplacianMatrix (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) :
    (ambientUpLaplacianMatrix K k b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_ambientUpLaplacianMatrix K k b) fun x ↦ ?_
  let v : K.HilbertChain k := ∑ q : Fin n, x q • b q
  have hquad : star x ⬝ᵥ ambientUpLaplacianMatrix K k b *ᵥ x =
      ⟪ambientUpLaplacian K k v, v⟫_ℝ := by
    simp only [v, map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, star_trivial, dotProduct, Matrix.mulVec,
      ambientUpLaplacianMatrix_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hquad]
  exact inner_ambientUpLaplacian_self_nonneg K k v

end UpLaplacian

end Papers.arxiv_2506_21352
