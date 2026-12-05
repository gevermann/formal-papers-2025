module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Matrix
   Representations of Derivations for Low-Dimensional Mock-Lie Algebras", arXiv:2504.15064,
   https://arxiv.org/abs/2504.15064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15064.ClassificationDim4
public import Papers.arxiv_2504_15064.ClassificationLowDim
public import Papers.arxiv_2504_15064.DerivationsDim23
public import Papers.arxiv_2504_15064.DerivationsDim4
public import Papers.arxiv_2504_15064.ModelInvariants

open scoped NonUnitalAlgEquiv

/-!
# Main Theorems on Matrix Representations of Derivations in Dimensions at Most 4

Synthesizes the classification of low-dimensional Mock-Lie algebras (`ClassificationLowDim`,
`ClassificationDim4`), equivalence transport of derivation matrix submodules (`Preliminaries`),
and explicit basis derivation calculations (`DerivationsDim23`, `DerivationsDim4`) to establish
all main results of Section 3 of `arXiv:2504.15064`:

- Zero-product abelian Mock-Lie algebras `AbelianMockLie R n` have `derivationMatrixSubmodule = ⊤`
  and `Module.finrank F (TauCeti.derivationLieAlgebra F (AbelianMockLie F n)) = n ^ 2`.
- **Dimension 2**: Every non-abelian 2-dimensional Mock-Lie algebra `L` over a field `F` with
  `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (and in particular over `ℂ`) admits an ordered basis in which
  derivations are precisely the matrices `matA12 d11 d21`, with `dim_F Der(L) = 2`.
- **Dimension 3**: Every non-abelian 3-dimensional Mock-Lie algebra `L` over an algebraically
  closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (and in particular over `ℂ`) is
  isomorphic either to `AlgA12AddA01 F` (with adapted derivation matrices `matA12AddA01` and
  `dim_F Der(L) = 5`) or to `AlgA13 F` (with adapted derivation matrices `matA13` and
  `dim_F Der(L) = 4`).
- **Dimension 4**: Every non-abelian 4-dimensional Mock-Lie algebra `L` over an algebraically
  closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (and in particular over `ℂ`) falls into
  one of the five isomorphism classes `AlgA12AddA01Sq F`, `AlgA13AddA01 F`, `AlgA12AddA12 F`,
  `AlgA14 F`, or `AlgA24 F`, with the corresponding adapted derivation matrix representations
  (`matA12AddA01Sq`, `matA13AddA01`, `matA12AddA12`, `matA14`, `matA24`) and derivation algebra
  dimensions (`10`, `8`, `6`, `7`, and `7`, respectively).

## Main declarations

- `Papers.arxiv_2504_15064.derivationMatrixSubmodule_abelianMockLie_eq_top`,
  `Papers.arxiv_2504_15064.finrank_derivationLieAlgebra_abelianMockLie`: derivations of
  zero-product Mock-Lie algebras.
- `Papers.arxiv_2504_15064.theorem_dim2_derivation_matrix_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim2_derivation_matrix`,
  `Papers.arxiv_2504_15064.theorem_dim2_derivation_matrix_complex`: Dimension 2 main theorem.
- `Papers.arxiv_2504_15064.theorem_dim3_partA_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim3_partB_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim3_derivation_matrices`,
  `Papers.arxiv_2504_15064.theorem_dim3_derivation_matrices_complex`: Dimension 3 main theorem.
- `Papers.arxiv_2504_15064.theorem_dim4_partA_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim4_partB_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim4_partC_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim4_partD_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim4_partE_of_equiv`,
  `Papers.arxiv_2504_15064.theorem_dim4_derivation_matrices`,
  `Papers.arxiv_2504_15064.theorem_dim4_derivation_matrices_complex`: Dimension 4 main theorem.

## Source correspondence

- `main.tex`:
  - Zero-product algebra remark (`main.tex:265`) —
    `derivationMatrixSubmodule_abelianMockLie_eq_top`,
    `finrank_derivationLieAlgebra_abelianMockLie`
  - Theorem (`main.tex:268-277`) — `theorem_dim2_derivation_matrix_of_equiv`,
    `theorem_dim2_derivation_matrix`, `theorem_dim2_derivation_matrix_complex`
  - Theorem (`main.tex:303-323`) — `theorem_dim3_partA_of_equiv`, `theorem_dim3_partB_of_equiv`,
    `theorem_dim3_derivation_matrices`, `theorem_dim3_derivation_matrices_complex`
  - Theorem (`main.tex:395-453`) — `theorem_dim4_partA_of_equiv`, ...,
    `theorem_dim4_partE_of_equiv`, `theorem_dim4_derivation_matrices`,
    `theorem_dim4_derivation_matrices_complex`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section AbelianDerivations

/-- Over any commutative ring `R`, every `n × n` matrix represents a derivation of the
zero-product Mock-Lie algebra `AbelianMockLie R n`. -/
theorem derivationMatrixSubmodule_abelianMockLie_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    NonAssocAlg.derivationMatrixSubmodule (stdBasis R (abelianMul R n)) = ⊤ := by
  ext M
  simp only [Submodule.mem_top, iff_true, mem_derivationMatrixSubmodule_stdBasis_iff]
  intro i j k
  simp

/-- Over any field `F`, `dim_F Der(AbelianMockLie F n) = n ^ 2`. -/
theorem finrank_derivationLieAlgebra_abelianMockLie (F : Type*) [Field F] (n : ℕ) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AbelianMockLie F n)) = n ^ 2 := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule
    (stdBasis F (abelianMul F n)), derivationMatrixSubmodule_abelianMockLie_eq_top F n,
    finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

end AbelianDerivations

section TransportHelpers

private noncomputable def adaptedBasis {R L M : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L]
    [NonUnitalNonAssocRing M] [Module R M]
    {n : ℕ} (bM : Module.Basis (Fin n) R M) (e : L ≃ₙₐ[R] M) :
    Module.Basis (Fin n) R L :=
  bM.map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := R) e.symm)

private lemma derivationMatrixSubmodule_adaptedBasis {R L M : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    [NonUnitalNonAssocRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]
    {n : ℕ} (bM : Module.Basis (Fin n) R M) (e : L ≃ₙₐ[R] M) :
    NonAssocAlg.derivationMatrixSubmodule (adaptedBasis bM e) =
      NonAssocAlg.derivationMatrixSubmodule bM :=
  derivationMatrixSubmodule_map_equiv bM e.symm

private lemma finrank_derivationLieAlgebra_of_equiv {F L M : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [NonUnitalNonAssocRing M] [Module F M] [IsScalarTower F M M] [SMulCommClass F M M]
    {n : ℕ} (bM : Module.Basis (Fin n) F M) (e : L ≃ₙₐ[F] M) :
    Module.finrank F (TauCeti.derivationLieAlgebra F L) =
      Module.finrank F (TauCeti.derivationLieAlgebra F M) := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule (adaptedBasis bM e),
    NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule bM,
    derivationMatrixSubmodule_adaptedBasis bM e]

end TransportHelpers

section Dim2MainTheorem

/-- Transport of the 2-dimensional derivation matrix characterization (`main.tex:268-277`) along
any non-unital `R`-algebra equivalence `e : L ≃ₙₐ[R] AlgA12 R`. -/
theorem theorem_dim2_derivation_matrix_of_equiv {R L : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    (e : L ≃ₙₐ[R] AlgA12 R) :
    ∃ b : Module.Basis (Fin 2) R L,
      ∀ M : Matrix (Fin 2) (Fin 2) R,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔ ∃ d11 d21 : R, M = matA12 d11 d21 := by
  refine ⟨adaptedBasis (stdBasis R (a12Mul R)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis, mem_derivationMatrixSubmodule_algA12_iff_exists]

/-- **Main Theorem (Dimension 2, `main.tex:268-277`)**: Every non-abelian 2-dimensional Mock-Lie
algebra `L` over a field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` admits an ordered basis `b`
relative to which derivations are precisely the matrices `matA12 d11 d21`, and
`dim_F Der(L) = 2`. -/
theorem theorem_dim2_derivation_matrix {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F L = 2) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (∃ b : Module.Basis (Fin 2) F L,
      ∀ M : Matrix (Fin 2) (Fin 2) F,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔ ∃ d11 d21 : F, M = matA12 d11 d21) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 2 := by
  obtain ⟨e⟩ := classification_dim2_nonabelian h2 h3 hdim hml hne
  refine ⟨theorem_dim2_derivation_matrix_of_equiv e, ?_⟩
  rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a12Mul F)) e,
    finrank_derivationLieAlgebra_algA12]

/-- Specialization of the Dimension 2 main theorem over `ℂ`. -/
theorem theorem_dim2_derivation_matrix_complex {L : Type*}
    [NonUnitalNonAssocRing L] [Module ℂ L] [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [Module.Finite ℂ L] (hdim : Module.finrank ℂ L = 2) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (∃ b : Module.Basis (Fin 2) ℂ L,
      ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔ ∃ d11 d21 : ℂ, M = matA12 d11 d21) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 2 :=
  theorem_dim2_derivation_matrix (by norm_num) (by norm_num) hdim hml hne

end Dim2MainTheorem

section Dim3MainTheorem

/-- **Dimension 3, Case (A) (`main.tex:306-313`)**: When `L ≃ₙₐ[R] AlgA12AddA01 R`, there is an
ordered basis `b` of `L` in which derivations are precisely the matrices
`matA12AddA01 d11 d21 d23 d31 d33`. -/
theorem theorem_dim3_partA_of_equiv {R L : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    (e : L ≃ₙₐ[R] AlgA12AddA01 R) :
    ∃ b : Module.Basis (Fin 3) R L,
      ∀ M : Matrix (Fin 3) (Fin 3) R,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d11 d21 d23 d31 d33 : R, M = matA12AddA01 d11 d21 d23 d31 d33 := by
  refine ⟨adaptedBasis (stdBasis R (a12AddA01Mul R)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis, mem_derivationMatrixSubmodule_algA12AddA01_iff_exists]

/-- **Dimension 3, Case (B) (`main.tex:314-322`)**: When `L ≃ₙₐ[F] AlgA13 F` over a field `F`
with `(2 : F) ≠ 0`, there is an ordered basis `b` of `L` in which derivations are precisely the
matrices `matA13 d33 d31 d21 d23`. -/
theorem theorem_dim3_partB_of_equiv {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (h2 : (2 : F) ≠ 0) (e : L ≃ₙₐ[F] AlgA13 F) :
    ∃ b : Module.Basis (Fin 3) F L,
      ∀ M : Matrix (Fin 3) (Fin 3) F,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d33 d31 d21 d23 : F, M = matA13 d33 d31 d21 d23 := by
  refine ⟨adaptedBasis (stdBasis F (a13Mul F)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis, mem_derivationMatrixSubmodule_algA13_iff_exists h2]

/-- **Main Theorem (Dimension 3, `main.tex:303-323`)**: Every non-abelian 3-dimensional Mock-Lie
algebra `L` over an algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` satisfies
either Case (A) (`L ≃ₙₐ[F] AlgA12AddA01 F`, adapted matrix form `matA12AddA01`,
`dim_F Der(L) = 5`) or Case (B) (`L ≃ₙₐ[F] AlgA13 F`, adapted matrix form `matA13`,
`dim_F Der(L) = 4`). -/
theorem theorem_dim3_derivation_matrices {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F L = 3) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (Nonempty (L ≃ₙₐ[F] AlgA12AddA01 F) ∧
      (∃ b : Module.Basis (Fin 3) F L,
        ∀ M : Matrix (Fin 3) (Fin 3) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d31 d33 : F, M = matA12AddA01 d11 d21 d23 d31 d33) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 5) ∨
    (Nonempty (L ≃ₙₐ[F] AlgA13 F) ∧
      (∃ b : Module.Basis (Fin 3) F L,
        ∀ M : Matrix (Fin 3) (Fin 3) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d31 d21 d23 : F, M = matA13 d33 d31 d21 d23) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 4) := by
  rcases classification_dim3_nonabelian h2 h3 hdim hml hne with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · left
    refine ⟨⟨e⟩, theorem_dim3_partA_of_equiv e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a12AddA01Mul F)) e,
      finrank_derivationLieAlgebra_algA12AddA01]
  · right
    refine ⟨⟨e⟩, theorem_dim3_partB_of_equiv h2 e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a13Mul F)) e,
      finrank_derivationLieAlgebra_algA13 h2]

/-- Specialization of the Dimension 3 main theorem over `ℂ`. -/
theorem theorem_dim3_derivation_matrices_complex {L : Type*}
    [NonUnitalNonAssocRing L] [Module ℂ L] [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [Module.Finite ℂ L] (hdim : Module.finrank ℂ L = 3) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01 ℂ) ∧
      (∃ b : Module.Basis (Fin 3) ℂ L,
        ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d31 d33 : ℂ, M = matA12AddA01 d11 d21 d23 d31 d33) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 5) ∨
    (Nonempty (L ≃ₙₐ[ℂ] AlgA13 ℂ) ∧
      (∃ b : Module.Basis (Fin 3) ℂ L,
        ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d31 d21 d23 : ℂ, M = matA13 d33 d31 d21 d23) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 4) :=
  theorem_dim3_derivation_matrices (by norm_num) (by norm_num) hdim hml hne

end Dim3MainTheorem

section Dim4MainTheorem

/-- **Dimension 4, Case (A) (`main.tex:398-406`)**: Adapted derivation matrix representation for
algebras isomorphic to `AlgA12AddA01Sq R`. -/
theorem theorem_dim4_partA_of_equiv {R L : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    (e : L ≃ₙₐ[R] AlgA12AddA01Sq R) :
    ∃ b : Module.Basis (Fin 4) R L,
      ∀ M : Matrix (Fin 4) (Fin 4) R,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : R,
            M = matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 := by
  refine ⟨adaptedBasis (stdBasis R (a12AddA01SqMul R)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis,
    mem_derivationMatrixSubmodule_algA12AddA01Sq_iff_exists]

/-- **Dimension 4, Case (B) (`main.tex:409-417`)**: Adapted derivation matrix representation for
algebras isomorphic to `AlgA13AddA01 F` (`(2 : F) ≠ 0`). -/
theorem theorem_dim4_partB_of_equiv {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (h2 : (2 : F) ≠ 0) (e : L ≃ₙₐ[F] AlgA13AddA01 F) :
    ∃ b : Module.Basis (Fin 4) F L,
      ∀ M : Matrix (Fin 4) (Fin 4) F,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d33 d31 d21 d23 d24 d41 d43 d44 : F,
            M = matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44 := by
  refine ⟨adaptedBasis (stdBasis F (a13AddA01Mul F)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis,
    mem_derivationMatrixSubmodule_algA13AddA01_iff_exists h2]

/-- **Dimension 4, Case (C) (`main.tex:420-428`)**: Adapted derivation matrix representation for
algebras isomorphic to `AlgA12AddA12 R`. -/
theorem theorem_dim4_partC_of_equiv {R L : Type*} [CommRing R]
    [NonUnitalNonAssocRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    (e : L ≃ₙₐ[R] AlgA12AddA12 R) :
    ∃ b : Module.Basis (Fin 4) R L,
      ∀ M : Matrix (Fin 4) (Fin 4) R,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d11 d21 d23 d33 d41 d43 : R, M = matA12AddA12 d11 d21 d23 d33 d41 d43 := by
  refine ⟨adaptedBasis (stdBasis R (a12AddA12Mul R)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis,
    mem_derivationMatrixSubmodule_algA12AddA12_iff_exists]

/-- **Dimension 4, Case (D) (`main.tex:431-439`)**: Adapted derivation matrix representation for
algebras isomorphic to `AlgA14 F` (`(2 : F) ≠ 0`). -/
theorem theorem_dim4_partD_of_equiv {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (h2 : (2 : F) ≠ 0) (e : L ≃ₙₐ[F] AlgA14 F) :
    ∃ b : Module.Basis (Fin 4) F L,
      ∀ M : Matrix (Fin 4) (Fin 4) F,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d33 d44 d31 d21 d23 d41 d43 : F, M = matA14 d33 d44 d31 d21 d23 d41 d43 := by
  refine ⟨adaptedBasis (stdBasis F (a14Mul F)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis, mem_derivationMatrixSubmodule_algA14_iff_exists h2]

/-- **Dimension 4, Case (E) (`main.tex:442-450`)**: Adapted derivation matrix representation for
algebras isomorphic to `AlgA24 F` (`(2 : F) ≠ 0`). -/
theorem theorem_dim4_partE_of_equiv {F L : Type*} [Field F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    (h2 : (2 : F) ≠ 0) (e : L ≃ₙₐ[F] AlgA24 F) :
    ∃ b : Module.Basis (Fin 4) F L,
      ∀ M : Matrix (Fin 4) (Fin 4) F,
        M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
          ∃ d11 d21 d31 d41 d23 d24 d44 : F, M = matA24 d11 d21 d31 d41 d23 d24 d44 := by
  refine ⟨adaptedBasis (stdBasis F (a24Mul F)) e, fun M ↦ ?_⟩
  rw [derivationMatrixSubmodule_adaptedBasis, mem_derivationMatrixSubmodule_algA24_iff_exists h2]

/-- **Main Theorem (Dimension 4, `main.tex:395-453`)**: Every non-abelian 4-dimensional Mock-Lie
algebra `L` over an algebraically closed field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` falls into
one of the five classes (A)–(E) (`AlgA12AddA01Sq F`, `AlgA13AddA01 F`, `AlgA12AddA12 F`,
`AlgA14 F`, or `AlgA24 F`), with the corresponding adapted derivation matrix representations
and derivation Lie algebra dimensions (`10`, `8`, `6`, `7`, and `7`, respectively). -/
theorem theorem_dim4_derivation_matrices {F L : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalNonAssocRing L] [Module F L] [IsScalarTower F L L] [SMulCommClass F L L]
    [Module.Finite F L] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hdim : Module.finrank F L = 4) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (Nonempty (L ≃ₙₐ[F] AlgA12AddA01Sq F) ∧
      (∃ b : Module.Basis (Fin 4) F L,
        ∀ M : Matrix (Fin 4) (Fin 4) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : F,
              M = matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 10) ∨
    (Nonempty (L ≃ₙₐ[F] AlgA13AddA01 F) ∧
      (∃ b : Module.Basis (Fin 4) F L,
        ∀ M : Matrix (Fin 4) (Fin 4) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d31 d21 d23 d24 d41 d43 d44 : F,
              M = matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 8) ∨
    (Nonempty (L ≃ₙₐ[F] AlgA12AddA12 F) ∧
      (∃ b : Module.Basis (Fin 4) F L,
        ∀ M : Matrix (Fin 4) (Fin 4) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d33 d41 d43 : F, M = matA12AddA12 d11 d21 d23 d33 d41 d43) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 6) ∨
    (Nonempty (L ≃ₙₐ[F] AlgA14 F) ∧
      (∃ b : Module.Basis (Fin 4) F L,
        ∀ M : Matrix (Fin 4) (Fin 4) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d44 d31 d21 d23 d41 d43 : F, M = matA14 d33 d44 d31 d21 d23 d41 d43) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 7) ∨
    (Nonempty (L ≃ₙₐ[F] AlgA24 F) ∧
      (∃ b : Module.Basis (Fin 4) F L,
        ∀ M : Matrix (Fin 4) (Fin 4) F,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d31 d41 d23 d24 d44 : F, M = matA24 d11 d21 d31 d41 d23 d24 d44) ∧
      Module.finrank F (TauCeti.derivationLieAlgebra F L) = 7) := by
  rcases classification_dim4_nonabelian h2 h3 hdim hml hne with
    ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · left
    refine ⟨⟨e⟩, theorem_dim4_partA_of_equiv e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a12AddA01SqMul F)) e,
      finrank_derivationLieAlgebra_algA12AddA01Sq]
  · right; left
    refine ⟨⟨e⟩, theorem_dim4_partB_of_equiv h2 e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a13AddA01Mul F)) e,
      finrank_derivationLieAlgebra_algA13AddA01 h2]
  · right; right; left
    refine ⟨⟨e⟩, theorem_dim4_partC_of_equiv e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a12AddA12Mul F)) e,
      finrank_derivationLieAlgebra_algA12AddA12]
  · right; right; right; left
    refine ⟨⟨e⟩, theorem_dim4_partD_of_equiv h2 e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a14Mul F)) e,
      finrank_derivationLieAlgebra_algA14 h2]
  · right; right; right; right
    refine ⟨⟨e⟩, theorem_dim4_partE_of_equiv h2 e, ?_⟩
    rw [finrank_derivationLieAlgebra_of_equiv (stdBasis F (a24Mul F)) e,
      finrank_derivationLieAlgebra_algA24 h2]

/-- Specialization of the Dimension 4 main theorem over `ℂ`. -/
theorem theorem_dim4_derivation_matrices_complex {L : Type*}
    [NonUnitalNonAssocRing L] [Module ℂ L] [IsScalarTower ℂ L L] [SMulCommClass ℂ L L]
    [Module.Finite ℂ L] (hdim : Module.finrank ℂ L = 4) (hml : NonAssocAlg.IsMockLieAlg L)
    (hne : ∃ x y : L, x * y ≠ 0) :
    (Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA01Sq ℂ) ∧
      (∃ b : Module.Basis (Fin 4) ℂ L,
        ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : ℂ,
              M = matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 10) ∨
    (Nonempty (L ≃ₙₐ[ℂ] AlgA13AddA01 ℂ) ∧
      (∃ b : Module.Basis (Fin 4) ℂ L,
        ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d31 d21 d23 d24 d41 d43 d44 : ℂ,
              M = matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 8) ∨
    (Nonempty (L ≃ₙₐ[ℂ] AlgA12AddA12 ℂ) ∧
      (∃ b : Module.Basis (Fin 4) ℂ L,
        ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d23 d33 d41 d43 : ℂ, M = matA12AddA12 d11 d21 d23 d33 d41 d43) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 6) ∨
    (Nonempty (L ≃ₙₐ[ℂ] AlgA14 ℂ) ∧
      (∃ b : Module.Basis (Fin 4) ℂ L,
        ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d33 d44 d31 d21 d23 d41 d43 : ℂ, M = matA14 d33 d44 d31 d21 d23 d41 d43) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 7) ∨
    (Nonempty (L ≃ₙₐ[ℂ] AlgA24 ℂ) ∧
      (∃ b : Module.Basis (Fin 4) ℂ L,
        ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
          M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
            ∃ d11 d21 d31 d41 d23 d24 d44 : ℂ, M = matA24 d11 d21 d31 d41 d23 d24 d44) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ L) = 7) :=
  theorem_dim4_derivation_matrices (by norm_num) (by norm_num) hdim hml hne

end Dim4MainTheorem

end Papers.arxiv_2504_15064
