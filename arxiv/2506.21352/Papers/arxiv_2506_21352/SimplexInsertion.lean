module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2506_21352.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Single-Simplex Insertions, Boundary Chains, and Orthonormal Basis Spectra

Filtration accessors, single-simplex insertions `K' = K ∪ {σ}`, oriented boundary chains
`∂_{k + 1} σ` with exact Euclidean norm `‖∂_{k + 1} σ‖₂ = √(k + 2)`, isometric chain equivalences,
and orthonormal-basis matrix eigenvalue identifications for up-persistent and ambient
up-Laplacians:

1. **Orthonormal-basis spectral agreement**: `eigenvaluesInc_upLaplacianMatrix` and
   `eigenvaluesInc_ambientUpLaplacianMatrix` identify the ascending eigenvalues of
   `upLaplacianMatrix K k b` and `ambientUpLaplacianMatrix K k b` with `upEigenvalues K k` and
   `ambientUpEigenvalues K k`.
2. **Filtration accessors**: `ComplexFiltration.upImageSubspace`, `ComplexFiltration.upDim`,
   `ComplexFiltration.upPersistentLaplacian`, and `ComplexFiltration.upEigenvalues` (`r ≥ 0`).
3. **Single-simplex insertion `K' = K ∪ {σ}`**: `insertSimplex`, `insertFaceCell`, `boundaryChain`,
   `norm_sq_boundaryChain` (`‖∂_{k + 1} σ‖₂² = k + 2`), `norm_boundaryChain`,
   `insertSimplexCellEquiv`, and `insertSimplexHilbertChainEquiv`.

## Main declarations

- `Papers.arxiv_2506_21352.eigenvaluesInc_upLaplacianMatrix`,
  `Papers.arxiv_2506_21352.eigenvaluesInc_ambientUpLaplacianMatrix`.
- `Papers.arxiv_2506_21352.ComplexFiltration.upImageSubspace`,
  `Papers.arxiv_2506_21352.ComplexFiltration.upDim`,
  `Papers.arxiv_2506_21352.ComplexFiltration.upPersistentLaplacian`,
  `Papers.arxiv_2506_21352.ComplexFiltration.upEigenvalues`.
- `Papers.arxiv_2506_21352.insertSimplex`,
  `Papers.arxiv_2506_21352.instFiniteFaceInsertSimplex`,
  `Papers.arxiv_2506_21352.insertFaceCell`,
  `Papers.arxiv_2506_21352.boundaryChain`,
  `Papers.arxiv_2506_21352.norm_sq_boundaryChain`,
  `Papers.arxiv_2506_21352.norm_boundaryChain`,
  `Papers.arxiv_2506_21352.insertSimplexCellEquiv`,
  `Papers.arxiv_2506_21352.insertSimplexHilbertChainEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Section 2.2 (lines 156–174): `eigenvaluesInc_upLaplacianMatrix`,
    `ComplexFiltration.upImageSubspace`, `ComplexFiltration.upDim`,
    `ComplexFiltration.upPersistentLaplacian`, `ComplexFiltration.upEigenvalues`.
  - Section 2.3 and Lemma 3.2 (lines 176–198, 300–396): `insertSimplex`, `boundaryChain`,
    `norm_sq_boundaryChain`, `norm_boundaryChain`, `insertSimplexCellEquiv`,
    `insertSimplexHilbertChainEquiv`.

## Formalization Notes

- None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open AbstractSimplicialComplex Matrix

/-! ### 1. Orthonormal Basis Eigenvalue Identifications -/

section BasisSpectra

private lemma eigenvaluesInc_matrix_of_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {d m : ℕ} (hd : Module.finrank ℝ E = d) (b : OrthonormalBasis (Fin m) ℝ E) :
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q ↦ ⟪T (b q), b p⟫_ℝ
    ∀ (hM : M.IsHermitian) (i : Fin m),
      hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm i) =
        hT.eigenvalues hd (Fin.cast (by rw [← hd, Module.finrank_eq_card_basis b.toBasis,
          Fintype.card_fin]) i).rev := by
  intro M hM i
  have hm : d = m := by
    rw [← hd, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  let w : OrthonormalBasis (Fin d) ℝ E := hT.eigenvectorBasis hd
  let w' : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (w.map b.repr).reindex (finCongr hm)
  let μ : Fin m → ℝ := fun r ↦ hT.eigenvalues hd (Fin.cast hm.symm r)
  have hw' : ∀ r, M.toEuclideanLin (w' r) = (μ r : ℝ) • w' r := fun r ↦ by
    ext p
    let z : E := w (Fin.cast hm.symm r)
    have hz_eig : T z = μ r • z := hT.apply_eigenvectorBasis hd (Fin.cast hm.symm r)
    have hz_sum : ∑ q : Fin m, b.repr z q • b q = z := b.sum_repr z
    have hMp : (M.toEuclideanLin (w' r)).ofLp p = ∑ q : Fin m, ⟪T (b q), b p⟫_ℝ * b.repr z q := by
      simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, w', z]
    rw [hMp]
    calc ∑ q : Fin m, ⟪T (b q), b p⟫_ℝ * b.repr z q
        = ∑ q : Fin m, ⟪b p, b.repr z q • T (b q)⟫_ℝ := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [real_inner_smul_right, real_inner_comm (T (b q)) (b p), mul_comm]
      _ = ⟪b p, T (∑ q : Fin m, b.repr z q • b q)⟫_ℝ := by
            rw [← inner_sum, map_sum]
            refine congrArg (⟪b p, ·⟫_ℝ) (Finset.sum_congr rfl fun q _ ↦ (map_smul T _ _).symm)
      _ = ⟪b p, T z⟫_ℝ := by rw [hz_sum]
      _ = μ r * b.repr z p := by
            rw [hz_eig, real_inner_smul_right, b.repr_apply_apply]
      _ = ((μ r : ℝ) • w' r).ofLp p := by simp [w', z]
  let w'' : OrthonormalBasis (Fin (Fintype.card (Fin m))) ℝ (EuclideanSpace ℝ (Fin m)) :=
    w'.reindex (finCongr (Fintype.card_fin m).symm)
  have hw'' : ∀ r, M.toEuclideanLin (w'' r) =
      (μ (Fin.cast (Fintype.card_fin m) r) : ℝ) • w'' r := fun r ↦ by
    simpa [w''] using hw' (Fin.cast (Fintype.card_fin m) r)
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace w''
    (fun a b hab ↦ hT.eigenvalues_antitone hd hab) hw''
  have hrev : (Fin.cast (Fintype.card_fin m).symm i).rev =
      Fin.cast (Fintype.card_fin m).symm i.rev := Fin.ext (by simp [Fin.val_rev])
  rw [Matrix.IsHermitian.eigenvaluesInc_def, hrev]
  have hcast_eq : Fin.cast hm.symm (Fin.cast (Fintype.card_fin m)
      (Fin.cast (Fintype.card_fin m).symm i.rev)) =
      (Fin.cast (by rw [← hd, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) i).rev :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  simpa only [Matrix.IsHermitian.eigenvalues₀, μ, hcast_eq] using
    congrFun heq (Fin.cast (Fintype.card_fin m).symm i.rev)

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)
  [Finite (TauCeti.SetLike.Face K)]

/-- For any orthonormal basis `b` of `upImageSubmodule K k`, the ascending eigenvalues of
`upLaplacianMatrix K k b` coincide with `upEigenvalues K k`. -/
theorem eigenvaluesInc_upLaplacianMatrix (k : ℕ) {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (upImageSubmodule K k)) (i : Fin m) :
    (isHermitian_upLaplacianMatrix K k b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin m).symm i) =
      upEigenvalues K k (Fin.cast (by
        rw [upDim_def, Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]) i) := by
  rw [upEigenvalues_def]
  exact eigenvaluesInc_matrix_of_orthonormalBasis (isSymmetric_upPersistentLaplacian K k)
    (rfl : Module.finrank ℝ (upImageSubmodule K k) = upDim K k) b
    (isHermitian_upLaplacianMatrix K k b) i

/-- For any orthonormal basis `b` of `K.HilbertChain k`, the ascending eigenvalues of
`ambientUpLaplacianMatrix K k b` coincide with `ambientUpEigenvalues K k`. -/
theorem eigenvaluesInc_ambientUpLaplacianMatrix (k : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (K.HilbertChain k)) (i : Fin n) :
    (isHermitian_ambientUpLaplacianMatrix K k b).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i) =
      ambientUpEigenvalues K k
        (Fin.cast (by rw [← finrank_hilbertChain K k, Module.finrank_eq_card_basis b.toBasis,
          Fintype.card_fin]) i) := by
  rw [ambientUpEigenvalues_def]
  exact eigenvaluesInc_matrix_of_orthonormalBasis (isSymmetric_ambientUpLaplacian K k)
    (finrank_hilbertChain K k) b (isHermitian_ambientUpLaplacianMatrix K k b) i

end BasisSpectra

/-! ### 2. Filtration Accessors -/

section FiltrationAccessors

variable {V : Type*} [LinearOrder V]

/-- Up-persistent image subspace `U_k(r)` of filtration `F` at scale `r ≥ 0`. -/
def ComplexFiltration.upImageSubspace (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) : Submodule ℝ ((F.complex r).HilbertChain k) :=
  let := F.finite_face hr
  upImageSubmodule (F.complex r) k

/-- Definitional equation for `ComplexFiltration.upImageSubspace`. -/
theorem ComplexFiltration.upImageSubspace_def (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) :
    F.upImageSubspace k r hr =
      let := F.finite_face hr
      upImageSubmodule (F.complex r) k := rfl

/-- Dimension `\dim_ℝ U_k(r)` of the up-persistent subspace at scale `r ≥ 0`. -/
noncomputable def ComplexFiltration.upDim (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) : ℕ :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upDim (F.complex r) k

/-- Definitional equation for `ComplexFiltration.upDim`. -/
theorem ComplexFiltration.upDim_def (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) :
    F.upDim k r hr =
      let := F.finite_face hr
      _root_.Papers.arxiv_2506_21352.upDim (F.complex r) k := rfl

/-- Up-persistent Laplacian `Δ_k^F(r)` at scale `r ≥ 0`. -/
def ComplexFiltration.upPersistentLaplacian (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) : F.upImageSubspace k r hr →ₗ[ℝ] F.upImageSubspace k r hr :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upPersistentLaplacian (F.complex r) k

/-- Definitional equation for `ComplexFiltration.upPersistentLaplacian`. -/
theorem ComplexFiltration.upPersistentLaplacian_def (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) :
    F.upPersistentLaplacian k r hr =
      let := F.finite_face hr
      _root_.Papers.arxiv_2506_21352.upPersistentLaplacian (F.complex r) k := rfl

/-- Ascending eigenvalues `λ_j^F(r)` of `Δ_k^F(r)` at scale `r ≥ 0`. -/
noncomputable def ComplexFiltration.upEigenvalues (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) : Fin (F.upDim k r hr) → ℝ :=
  let := F.finite_face hr
  _root_.Papers.arxiv_2506_21352.upEigenvalues (F.complex r) k

/-- Definitional equation for `ComplexFiltration.upEigenvalues`. -/
theorem ComplexFiltration.upEigenvalues_def (F : ComplexFiltration V) (k : ℕ) (r : ℝ)
    (hr : 0 ≤ r) :
    F.upEigenvalues k r hr =
      let := F.finite_face hr
      _root_.Papers.arxiv_2506_21352.upEigenvalues (F.complex r) k := rfl

end FiltrationAccessors

/-! ### 3. Single-Simplex Insertion and Boundary Chains -/

section SimplexInsertion

/-- Inserting a single nonempty simplex `σ` whose proper nonempty faces already belong to `K`
produces the enlarged simplicial complex `K' = K ∪ {σ}`. -/
def insertSimplex {V : Type*} (K : AbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ.Nonempty) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    AbstractSimplicialComplex V where
  faces := insert σ K.faces
  isRelLowerSet_faces := by
    rintro ρ (rfl | hρ)
    · refine ⟨hσ, fun τ hτρ hτ ↦ ?_⟩
      rcases eq_or_ssubset_of_subset hτρ with rfl | hss
      · exact Or.inl rfl
      · exact Or.inr (hfaces τ hτ hss)
    · exact ⟨(K.isRelLowerSet_faces hρ).1,
        fun τ hτρ hτ ↦ Or.inr ((K.isRelLowerSet_faces hρ).2 hτρ hτ)⟩
  singleton_mem v := Or.inr (K.singleton_mem v)

/-- Membership in `insertSimplex K σ hσ hfaces`. -/
@[simp, grind =]
theorem mem_insertSimplex_iff {V : Type*} {K : AbstractSimplicialComplex V} {σ : Finset V}
    {hσ : σ.Nonempty} {hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K} {τ : Finset V} :
    τ ∈ insertSimplex K σ hσ hfaces ↔ τ = σ ∨ τ ∈ K :=
  Iff.rfl

/-- Subcomplex inclusion `K ≤ insertSimplex K σ hσ hfaces`. -/
theorem le_insertSimplex {V : Type*} (K : AbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ.Nonempty) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    K ≤ insertSimplex K σ hσ hfaces :=
  fun _ hτ ↦ Or.inr hτ

/-- Finiteness of faces is preserved by `insertSimplex`. -/
instance instFiniteFaceInsertSimplex {V : Type*} (K : AbstractSimplicialComplex V)
    [Finite (TauCeti.SetLike.Face K)] (σ : Finset V) (hσ : σ.Nonempty)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    Finite (TauCeti.SetLike.Face (insertSimplex K σ hσ hfaces)) := by
  have hfin : (insert σ K.faces).Finite := (Set.toFinite K.faces).insert σ
  exact hfin

variable {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V)

/-- The `j`-th codimension-one face of a `(k + 1)`-simplex `σ` viewed as a `k`-cell of `K`. -/
def insertFaceCell {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) (j : Fin (k + 2)) :
    K.RealizationCell k :=
  let emb := σ.orderEmbOfFin hcard
  let τ := σ.erase (emb j)
  have hτ_card : τ.card = k + 1 := by
    dsimp [τ]
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem σ hcard j), hcard]
    omega
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have hτ_ss : τ ⊂ σ := Finset.erase_ssubset (Finset.orderEmbOfFin_mem σ hcard j)
  ⟨⟨τ, hfaces τ hτ_ne hτ_ss⟩, hτ_card⟩

/-- Underlying face set of `insertFaceCell K σ hcard hfaces j`. -/
@[simp, grind =]
theorem insertFaceCell_val {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) (j : Fin (k + 2)) :
    (insertFaceCell K σ hcard hfaces j).1.1 = σ.erase (σ.orderEmbOfFin hcard j) := rfl

private theorem insertFaceCell_injective {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    Function.Injective (insertFaceCell K σ hcard hfaces) := by
  intro i j hij
  have herase : σ.erase (σ.orderEmbOfFin hcard i) = σ.erase (σ.orderEmbOfFin hcard j) :=
    congrArg (fun c : K.RealizationCell k ↦ c.1.1) hij
  exact (σ.orderEmbOfFin hcard).injective
    ((Finset.erase_inj σ (Finset.orderEmbOfFin_mem σ hcard i)).mp herase)

/-- Oriented boundary chain `∂_{k + 1} σ ∈ C_k(K)` of a `(k + 1)`-simplex `σ` whose proper
nonempty faces belong to `K`. -/
def boundaryChain {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) : K.HilbertChain k :=
  ∑ j : Fin (k + 2),
    (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (insertFaceCell K σ hcard hfaces j)

/-- Definitional equation for `boundaryChain`. -/
theorem boundaryChain_def {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    boundaryChain K σ hcard hfaces =
      ∑ j : Fin (k + 2),
        (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (insertFaceCell K σ hcard hfaces j) := rfl

/-- Squared Euclidean norm `‖∂_{k + 1} σ‖₂² = k + 2` of the boundary of a `(k + 1)`-simplex. -/
theorem norm_sq_boundaryChain {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    ‖boundaryChain K σ hcard hfaces‖ ^ 2 = (k + 2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, boundaryChain_def, inner_sum]
  have hterm : ∀ j : Fin (k + 2),
      ⟪∑ i : Fin (k + 2),
          (-1 : ℝ) ^ (i : ℕ) • K.hilbertBasis k (insertFaceCell K σ hcard hfaces i),
        (-1 : ℝ) ^ (j : ℕ) • K.hilbertBasis k (insertFaceCell K σ hcard hfaces j)⟫_ℝ = 1 := by
    intro j
    rw [sum_inner, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_left,
        K.hilbertBasis_apply_self, mul_one, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro i _ hij
      have hne :
          insertFaceCell K σ hcard hfaces j ≠ insertFaceCell K σ hcard hfaces i :=
        fun h ↦ hij (insertFaceCell_injective K σ hcard hfaces h.symm)
      rw [real_inner_smul_left, real_inner_smul_right, K.inner_hilbertBasis_right,
        K.hilbertBasis_apply_of_ne k hne]
      ring
    · simp
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_fin]
  ring

/-- Euclidean norm `‖∂_{k + 1} σ‖₂ = √(k + 2)` of the boundary of a `(k + 1)`-simplex. -/
theorem norm_boundaryChain {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    ‖boundaryChain K σ hcard hfaces‖ = Real.sqrt (k + 2 : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_boundaryChain K σ hcard hfaces]

/-- Equivalence between `k`-cells of `K` and `k`-cells of `insertSimplex K σ hσ hfaces` for a
`(k + 1)`-simplex `σ`. -/
def insertSimplexCellEquiv {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    K.RealizationCell k ≃ (insertSimplex K σ hσ hfaces).RealizationCell k where
  toFun c := ⟨⟨c.1.1, Or.inr c.1.2⟩, c.2⟩
  invFun c := ⟨⟨c.1.1, by
    rcases c.1.2 with hσ_eq | hc
    · have hc_card := congrArg Finset.card hσ_eq
      rw [c.2, hcard] at hc_card
      omega
    · exact hc⟩, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [LinearOrder V] in
/-- Underlying face set of `insertSimplexCellEquiv K σ hcard hσ hfaces c`. -/
@[simp, grind =]
theorem insertSimplexCellEquiv_val {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K)
    (c : K.RealizationCell k) :
    (insertSimplexCellEquiv K σ hcard hσ hfaces c).1.1 = c.1.1 := rfl

variable [Finite (TauCeti.SetLike.Face K)]

/-- Isometric chain equivalence between `K.HilbertChain k` and
`(insertSimplex K σ hσ hfaces).HilbertChain k` for a `(k + 1)`-simplex `σ`. -/
def insertSimplexHilbertChainEquiv {k : ℕ} (σ : Finset V) (hcard : σ.card = k + 2)
    (hσ : σ.Nonempty) (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) :
    K.HilbertChain k ≃ₗᵢ[ℝ] (insertSimplex K σ hσ hfaces).HilbertChain k := by
  let e := insertSimplexCellEquiv K σ hcard hσ hfaces
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite ((insertSimplex K σ hσ hfaces).RealizationCell k)
  refine
    { toFun := fun x ↦ ⟨fun c' ↦ x (e.symm c'), Memℓp.all _⟩
      invFun := fun y ↦ ⟨fun c ↦ y (e c), Memℓp.all _⟩
      left_inv := fun x ↦ by ext c; simp
      right_inv := fun y ↦ by ext c'; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ ?_ }
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
    lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  exact Fintype.sum_equiv e.symm
    (fun c' ↦ ⟪x (e.symm c'), x (e.symm c')⟫_ℝ) (fun c ↦ ⟪x c, x c⟫_ℝ) fun _ ↦ rfl

/-- Action of `insertSimplexHilbertChainEquiv` on standard `k`-cell basis vectors. -/
@[simp]
theorem insertSimplexHilbertChainEquiv_hilbertBasis {k : ℕ} (σ : Finset V)
    (hcard : σ.card = k + 2) (hσ : σ.Nonempty)
    (hfaces : ∀ τ : Finset V, τ.Nonempty → τ ⊂ σ → τ ∈ K) (c : K.RealizationCell k) :
    insertSimplexHilbertChainEquiv K σ hcard hσ hfaces (K.hilbertBasis k c) =
      (insertSimplex K σ hσ hfaces).hilbertBasis k
        (insertSimplexCellEquiv K σ hcard hσ hfaces c) := by
  ext c'
  rw [hilbertBasis_def, hilbertBasis_def]
  change (lp.single (E := fun _ : K.RealizationCell k ↦ ℝ) 2 c 1)
      ((insertSimplexCellEquiv K σ hcard hσ hfaces).symm c') =
    (lp.single (E := fun _ : (insertSimplex K σ hσ hfaces).RealizationCell k ↦ ℝ) 2
      (insertSimplexCellEquiv K σ hcard hσ hfaces c) 1) c'
  simp only [lp.single_apply]
  by_cases h : c' = insertSimplexCellEquiv K σ hcard hσ hfaces c
  · subst h
    simp
  · have h' : (insertSimplexCellEquiv K σ hcard hσ hfaces).symm c' ≠ c :=
      fun hc ↦ h ((Equiv.apply_symm_apply _ c').symm.trans (congrArg _ hc))
    simp [h, h']

end SimplexInsertion

end Papers.arxiv_2506_21352
