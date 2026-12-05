module

/- Source paper attribution (adapted work):
   Adapted from: Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava,
   "Generalizing the Eigenvalue Interlacing Theorem to Pseudo-Similarity Transformations",
   arXiv:2511.15868, https://arxiv.org/abs/2511.15868.
   Copyright © 2025 Julio Guillen-Garcia, Manuel F. Fernández, Roberto Gallardo-Cava.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.OrthogonalRows

/-!
# Coordinate Selection, Column-Unitary Interlacing, and Oblique Counterexamples

This module formalizes the foundational matrix-compression results underlying the pseudo-similarity
generalization of eigenvalue interlacing: coordinate-selection matrices
(`Papers.arxiv_2511_15868.coordSelectMatrix`), Cauchy's interlacing theorem for principal
compressions, spectral invariance and column-unitary interlacing (together with unitary column
completion), and a concrete `2 × 2` negative witness showing that non-unitary similarity
transformations and oblique projections do not in general preserve Hermiticity or eigenvalue
interlacing.

## Main declarations

- `Papers.arxiv_2511_15868.coordSelectMatrix`: coordinate-selection matrix whose columns are
  distinct standard basis vectors indexed by `e : κ ↪ ι`, together with `coordSelectMatrix_def`,
  `coordSelectMatrix_apply`, `coordSelectMatrix_col`,
  `conjTranspose_coordSelectMatrix_eq_transpose`, `transpose_mul_coordSelectMatrix`,
  `conjTranspose_mul_coordSelectMatrix`, `isUnitaryCols_coordSelectMatrix`,
  `coordSelectMatrix_transpose_mul_mul`, `coordSelectMatrix_conjTranspose_mul_mul`, and
  `exists_eq_coordSelectMatrix_iff`.
- `Papers.arxiv_2511_15868.isHermitian_coordSelectMatrix_transpose_mul_mul`,
  `Papers.arxiv_2511_15868.interlaces_coordSelectMatrix_transpose_mul_mul`,
  `Papers.arxiv_2511_15868.cauchy_eigenvaluesInc_interlace`,
  `Papers.arxiv_2511_15868.cauchy_eigenvaluesInc_interlace_of_stdBasisCols`: Cauchy's
  interlacing theorem for arbitrary Hermitian matrices under coordinate-selection compression.
- `Papers.arxiv_2511_15868.unitary_conj_charpoly_and_spectrum`,
  `Papers.arxiv_2511_15868.unitary_coordSelectMatrix_compression`,
  `Papers.arxiv_2511_15868.exists_eq_unitary_mul_coordSelectMatrix_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.exists_unitary_and_coordSelectMatrix_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.interlaces_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.eigenvaluesInc_interlace_of_isUnitaryCols`: unitary similarity
  invariance, unitary compression, and full column-unitary interlacing.
- `Papers.arxiv_2511_15868.inv_mul_mul_charpoly_and_spectrum`,
  `Papers.arxiv_2511_15868.exists_oblique_projection_not_interlaces`: spectral invariance under
  invertible similarity and a `Fin 2` counterexample demonstrating loss of Hermiticity and
  interlacing under oblique projection.

## Source correspondence

- Coordinate selection & Cauchy interlacing (`main.tex`,
  `\label{eq:2}` and surrounding text): `Papers.arxiv_2511_15868.coordSelectMatrix`,
  `Papers.arxiv_2511_15868.exists_eq_coordSelectMatrix_iff`,
  `Papers.arxiv_2511_15868.isHermitian_coordSelectMatrix_transpose_mul_mul`,
  `Papers.arxiv_2511_15868.interlaces_coordSelectMatrix_transpose_mul_mul`,
  `Papers.arxiv_2511_15868.cauchy_eigenvaluesInc_interlace`,
  `Papers.arxiv_2511_15868.cauchy_eigenvaluesInc_interlace_of_stdBasisCols`.
- Unitary similarity & column-unitary compression:
  `Papers.arxiv_2511_15868.unitary_conj_charpoly_and_spectrum`,
  `Papers.arxiv_2511_15868.unitary_coordSelectMatrix_compression`,
  `Papers.arxiv_2511_15868.exists_eq_unitary_mul_coordSelectMatrix_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.exists_unitary_and_coordSelectMatrix_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.interlaces_of_isUnitaryCols`,
  `Papers.arxiv_2511_15868.eigenvaluesInc_interlace_of_isUnitaryCols`.
- Non-unitary similarity & oblique projections (discussion of `X⁻¹ P X` and `X Î Îᵀ X⁻¹`):
  `Papers.arxiv_2511_15868.inv_mul_mul_charpoly_and_spectrum`,
  `Papers.arxiv_2511_15868.exists_oblique_projection_not_interlaces`.

Cauchy's interlacing theorem is formalized without requiring a full-rank hypothesis on `P`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_15868

open Matrix

/-! ### 1. Coordinate Selection Matrices -/

section CoordSelectDef

variable {ι κ R : Type*} [Zero R] [One R] [DecidableEq ι]

/-- Coordinate-selection matrix `(1 : Matrix ι ι R).submatrix id e` whose `j`-th column is the
`e j`-th standard unit vector of length `ι`. -/
@[expose] def coordSelectMatrix (e : κ ↪ ι) : Matrix ι κ R :=
  (1 : Matrix ι ι R).submatrix id e

/-- Definitional formula for `coordSelectMatrix`. -/
theorem coordSelectMatrix_def (e : κ ↪ ι) :
    (coordSelectMatrix e : Matrix ι κ R) = (1 : Matrix ι ι R).submatrix id e := rfl

/-- Entrywise formula for `coordSelectMatrix`. -/
@[simp, grind =]
theorem coordSelectMatrix_apply (e : κ ↪ ι) (i : ι) (j : κ) :
    (coordSelectMatrix e : Matrix ι κ R) i j = if i = e j then 1 else 0 := by
  simp [coordSelectMatrix_def, Matrix.one_apply]

/-- Column `j` of `coordSelectMatrix e` is the standard basis vector `Pi.single (e j) 1`. -/
theorem coordSelectMatrix_col (e : κ ↪ ι) (j : κ) :
    (coordSelectMatrix e : Matrix ι κ R).col j = Pi.single (e j) (1 : R) := by
  ext i
  simp [Matrix.col_apply, Pi.single_apply]

end CoordSelectDef

section CoordSelectTranspose

variable {ι κ R : Type*} [DecidableEq ι] [Semiring R] [StarRing R]

/-- For a coordinate-selection matrix over a star semiring whose star fixes `0` and `1`, conjugate
transposition coincides with transposition. -/
theorem conjTranspose_coordSelectMatrix_eq_transpose (e : κ ↪ ι) :
    (coordSelectMatrix e : Matrix ι κ R)ᴴ = (coordSelectMatrix e : Matrix ι κ R)ᵀ := by
  ext j i
  simp only [conjTranspose_apply, transpose_apply, coordSelectMatrix_apply]
  split_ifs <;> simp

end CoordSelectTranspose

section CoordSelectAlgebra

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]

/-- Left-multiplying a coordinate-selection matrix by its transpose yields the identity matrix:
`Îᵀ * Î = 1`. -/
@[simp]
theorem transpose_mul_coordSelectMatrix [Semiring R] [DecidableEq κ] (e : κ ↪ ι) :
    (coordSelectMatrix e : Matrix ι κ R)ᵀ * coordSelectMatrix e = (1 : Matrix κ κ R) := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [Matrix.one_apply, e.injective.eq_iff]
  · intro i _ hij
    simp [transpose_apply, hij]
  · exact fun hi ↦ absurd (Finset.mem_univ (e j)) hi

/-- Left-multiplying a coordinate-selection matrix by its conjugate transpose yields the identity
matrix: `Îᴴ * Î = 1`. -/
@[simp]
theorem conjTranspose_mul_coordSelectMatrix [Semiring R] [StarRing R] [DecidableEq κ]
    (e : κ ↪ ι) :
    (coordSelectMatrix e : Matrix ι κ R)ᴴ * coordSelectMatrix e = (1 : Matrix κ κ R) := by
  rw [conjTranspose_coordSelectMatrix_eq_transpose, transpose_mul_coordSelectMatrix]

/-- Every coordinate-selection matrix has unitary columns (`Îᴴ * Î = 1`). -/
theorem isUnitaryCols_coordSelectMatrix [Semiring R] [StarRing R] [DecidableEq κ]
    (e : κ ↪ ι) : (coordSelectMatrix e : Matrix ι κ R).IsUnitaryCols :=
  isUnitaryCols_iff.mpr (conjTranspose_mul_coordSelectMatrix e)

/-- Compressing `P : Matrix ι ι R` by `coordSelectMatrix e` yields the principal submatrix
`P.submatrix e e`. -/
theorem coordSelectMatrix_transpose_mul_mul [Semiring R] (e : κ ↪ ι) (P : Matrix ι ι R) :
    (coordSelectMatrix e : Matrix ι κ R)ᵀ * P * coordSelectMatrix e = P.submatrix e e := by
  ext j k
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp only [transpose_apply, coordSelectMatrix_apply, ↓reduceIte, Matrix.mul_apply,
      submatrix_apply, one_mul]
    rw [Finset.sum_eq_single (e k)]
    · simp
    · intro b _ hbk
      simp [hbk]
    · exact fun hk ↦ absurd (Finset.mem_univ (e k)) hk
  · intro a _ haj
    simp [transpose_apply, haj]
  · exact fun hj ↦ absurd (Finset.mem_univ (e j)) hj

/-- Conjugate-transpose compression by `coordSelectMatrix e` coincides with `P.submatrix e e`. -/
theorem coordSelectMatrix_conjTranspose_mul_mul [Semiring R] [StarRing R] (e : κ ↪ ι)
    (P : Matrix ι ι R) :
    (coordSelectMatrix e : Matrix ι κ R)ᴴ * P * coordSelectMatrix e = P.submatrix e e := by
  rw [conjTranspose_coordSelectMatrix_eq_transpose, coordSelectMatrix_transpose_mul_mul]

/-- A matrix over a nontrivial semiring equals `coordSelectMatrix e` for some embedding
`e : κ ↪ ι` if and only if each column is a standard unit vector and `Eᵀ * E = 1`. -/
theorem exists_eq_coordSelectMatrix_iff [Semiring R] [Nontrivial R] [DecidableEq κ]
    {E : Matrix ι κ R} :
    (∃ e : κ ↪ ι, E = coordSelectMatrix e) ↔
      (∀ j : κ, ∃ i : ι, E.col j = Pi.single i (1 : R)) ∧ Eᵀ * E = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩
    exact ⟨fun j ↦ ⟨e j, coordSelectMatrix_col e j⟩, transpose_mul_coordSelectMatrix e⟩
  · rintro ⟨hcol, hgram⟩
    choose f hf using hcol
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      have hentry : (Eᵀ * E) j k = (1 : Matrix κ κ R) j k := congrFun (congrFun hgram j) k
      have hLHS : (Eᵀ * E) j k = 1 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (f k)]
        · have hj : E (f k) j = E.col j (f k) := rfl
          have hk : E (f k) k = E.col k (f k) := rfl
          rw [transpose_apply, hj, hk, hf j, hf k, hjk]
          simp
        · intro i _ hik
          have hk : E i k = E.col k i := rfl
          rw [hk, hf k]
          simp [hik]
        · exact fun hk ↦ absurd (Finset.mem_univ (f k)) hk
      rw [hLHS, Matrix.one_apply_ne hne] at hentry
      exact one_ne_zero hentry
    refine ⟨⟨f, hinj⟩, ?_⟩
    ext i j
    have hij : E i j = E.col j i := rfl
    rw [hij, hf j, Pi.single_apply]
    simp

end CoordSelectAlgebra

/-! ### 2. Cauchy's Eigenvalue Interlacing Theorem -/

section CoordSelectHermitian

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Compressing a Hermitian matrix `P` by `coordSelectMatrix e` produces a Hermitian matrix. -/
theorem isHermitian_coordSelectMatrix_transpose_mul_mul {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (e : κ ↪ ι) :
    ((coordSelectMatrix e : Matrix ι κ 𝕜)ᵀ * P * coordSelectMatrix e).IsHermitian := by
  rw [← conjTranspose_coordSelectMatrix_eq_transpose]
  exact isHermitian_conjTranspose_mul_mul (coordSelectMatrix e) hP

end CoordSelectHermitian

section CauchyInterlacing

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Cauchy's interlacing theorem**: for any Hermitian matrix `P` and coordinate-selection matrix
`coordSelectMatrix e`, `(coordSelectMatrix e)ᵀ * P * coordSelectMatrix e` interlaces `P`. -/
theorem interlaces_coordSelectMatrix_transpose_mul_mul {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (e : κ ↪ ι) :
    Interlaces (isHermitian_coordSelectMatrix_transpose_mul_mul hP e) hP := by
  have heq : (coordSelectMatrix e : Matrix ι κ 𝕜)ᵀ * P * coordSelectMatrix e =
      (coordSelectMatrix e : Matrix ι κ 𝕜)ᴴ * P * coordSelectMatrix e := by
    rw [conjTranspose_coordSelectMatrix_eq_transpose]
  have hinter := Interlaces.conjTranspose_mul_mul hP (conjTranspose_mul_coordSelectMatrix e)
  refine ⟨hinter.card_le, fun i ↦ ?_⟩
  rw [IsHermitian.eigenvaluesInc_congr heq
    (isHermitian_coordSelectMatrix_transpose_mul_mul hP e)
    (isHermitian_conjTranspose_mul_mul (coordSelectMatrix e) hP)]
  exact ⟨hinter.le_eigenvaluesInc i, hinter.eigenvaluesInc_le i⟩

/-- Explicit inequality form of Cauchy's interlacing theorem: the ascending eigenvalues `μ` of
`T = (coordSelectMatrix e)ᵀ * P * coordSelectMatrix e` and `λ` of `P` are nondecreasing and satisfy
`λ l ≤ μ l ≤ λ (|ι| - |κ| + l)`. -/
theorem cauchy_eigenvaluesInc_interlace {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (e : κ ↪ ι) :
    let hT := isHermitian_coordSelectMatrix_transpose_mul_mul hP e
    ∃ hcard : Fintype.card κ ≤ Fintype.card ι,
      Monotone hP.eigenvaluesInc ∧ Monotone hT.eigenvaluesInc ∧
      ∀ l : Fin (Fintype.card κ),
        hP.eigenvaluesInc (Fin.castLE hcard l) ≤ hT.eigenvaluesInc l ∧
        hT.eigenvaluesInc l ≤
          hP.eigenvaluesInc ⟨l.1 + (Fintype.card ι - Fintype.card κ), by
            have := l.2; omega⟩ := by
  intro hT
  have hinter := interlaces_coordSelectMatrix_transpose_mul_mul hP e
  exact ⟨hinter.card_le, hP.eigenvaluesInc_mono, hT.eigenvaluesInc_mono,
    fun l ↦ ⟨hinter.le_eigenvaluesInc l, hinter.eigenvaluesInc_le l⟩⟩

/-- **Cauchy's interlacing theorem** for any matrix `E` whose columns are standard basis vectors
with `Eᵀ * E = 1`: `Eᵀ * P * E` is Hermitian and its ascending eigenvalues interlace those of
`P`. -/
theorem cauchy_eigenvaluesInc_interlace_of_stdBasisCols {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    {E : Matrix ι κ 𝕜} (hcol : ∀ j : κ, ∃ i : ι, E.col j = Pi.single i (1 : 𝕜))
    (hgram : Eᵀ * E = 1) :
    ∃ (hT : (Eᵀ * P * E).IsHermitian) (hcard : Fintype.card κ ≤ Fintype.card ι),
      Monotone hP.eigenvaluesInc ∧ Monotone hT.eigenvaluesInc ∧
      ∀ l : Fin (Fintype.card κ),
        hP.eigenvaluesInc (Fin.castLE hcard l) ≤ hT.eigenvaluesInc l ∧
        hT.eigenvaluesInc l ≤
          hP.eigenvaluesInc ⟨l.1 + (Fintype.card ι - Fintype.card κ), by
            have := l.2; omega⟩ := by
  obtain ⟨e, rfl⟩ := exists_eq_coordSelectMatrix_iff.mpr ⟨hcol, hgram⟩
  exact ⟨isHermitian_coordSelectMatrix_transpose_mul_mul hP e,
    cauchy_eigenvaluesInc_interlace hP e⟩

end CauchyInterlacing

/-! ### 3. Unitary Similarity and Column-Unitary Compression -/

section UnitarySimilarity

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Unitary congruence `Qhatᴴ * P * Qhat` preserves both the characteristic polynomial and the
spectrum of an arbitrary square matrix `P`. -/
theorem unitary_conj_charpoly_and_spectrum {Qhat : Matrix ι ι 𝕜} (hQhat : Qhat ∈ unitaryGroup ι 𝕜)
    (P : Matrix ι ι 𝕜) :
    (Qhatᴴ * P * Qhat).charpoly = P.charpoly ∧ spectrum 𝕜 (Qhatᴴ * P * Qhat) = spectrum 𝕜 P := by
  have hQunit : Qhat * Qhatᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQhat
  have hchar : (Qhatᴴ * P * Qhat).charpoly = P.charpoly :=
    calc (Qhatᴴ * P * Qhat).charpoly
        = (Qhat * (Qhatᴴ * P)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((Qhat * Qhatᴴ) * P).charpoly := by rw [← Matrix.mul_assoc]
      _ = P.charpoly := by rw [hQunit, Matrix.one_mul]
  refine ⟨hchar, ?_⟩
  ext r
  simp only [mem_spectrum_iff_isRoot_charpoly, hchar]

end UnitarySimilarity

section UnitaryCompletion

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Any matrix `Q : Matrix ι κ 𝕜` with unitary columns arises as `Qhat * coordSelectMatrix e` for
some square unitary matrix `Qhat ∈ unitaryGroup ι 𝕜` and any given embedding `e : κ ↪ ι`. -/
theorem exists_eq_unitary_mul_coordSelectMatrix_of_isUnitaryCols {Q : Matrix ι κ 𝕜}
    (hQ : Q.IsUnitaryCols) (e : κ ↪ ι) :
    ∃ Qhat ∈ unitaryGroup ι 𝕜, Q = Qhat * coordSelectMatrix e := by
  have hrow : Qᴴ * Qᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact isUnitaryCols_iff.mp hQ
  obtain ⟨W, hWW, hsub⟩ := exists_mul_conjTranspose_eq_one_and_submatrix_eq Qᴴ e.injective hrow
  have hW_mem : Wᴴ ∈ unitaryGroup ι 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hWW
  refine ⟨Wᴴ, hW_mem, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp only [coordSelectMatrix_apply, ↓reduceIte, mul_one, conjTranspose_apply]
    have hsub' : W (e j) i = Qᴴ j i := congrFun (congrFun hsub j) i
    rw [hsub', conjTranspose_apply, star_star]
  · intro k _ hkj
    simp [hkj]
  · exact fun hk ↦ absurd (Finset.mem_univ (e j)) hk

/-- Any matrix `Q : Matrix ι κ 𝕜` with unitary columns admits a simultaneous factorization
`Q = Qhat * coordSelectMatrix e` for some square unitary matrix `Qhat ∈ unitaryGroup ι 𝕜` and some
coordinate embedding `e : κ ↪ ι`. -/
theorem exists_unitary_and_coordSelectMatrix_of_isUnitaryCols {Q : Matrix ι κ 𝕜}
    (hQ : Q.IsUnitaryCols) :
    ∃ (Qhat : Matrix ι ι 𝕜) (e : κ ↪ ι),
      Qhat ∈ unitaryGroup ι 𝕜 ∧ Q = Qhat * coordSelectMatrix e := by
  have hortho : Orthonormal 𝕜 (fun j : κ ↦ WithLp.toLp 2 (Q.col j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    have hjk : (Qᴴ * Q) j k = (1 : Matrix κ κ 𝕜) j k :=
      congrFun (congrFun (isUnitaryCols_iff.mp hQ) j) k
    simpa [PiLp.inner_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      RCLike.inner_apply, mul_comm, eq_comm] using hjk
  have : Finite κ := hortho.linearIndependent.finite
  have : Fintype κ := Fintype.ofFinite κ
  let e : κ ↪ ι := (Fintype.equivFin κ).toEmbedding.trans
    ((Fin.castLEEmb hQ.card_le).trans (Fintype.equivFin ι).symm.toEmbedding)
  obtain ⟨Qhat, hQhat, hQeq⟩ := exists_eq_unitary_mul_coordSelectMatrix_of_isUnitaryCols hQ e
  exact ⟨Qhat, e, hQhat, hQeq⟩

end UnitaryCompletion

section UnitaryCompression

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Compressing a unitarily transformed Hermitian matrix `Qhatᴴ * P * Qhat` by coordinate
selection equals `Qᴴ * P * Q` for `Q = Qhat * coordSelectMatrix e`, which has unitary columns,
preserves the ascending eigenvalues under `Qhat`, and interlaces `P`. -/
theorem unitary_coordSelectMatrix_compression {P Qhat : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    (hQhat : Qhat ∈ unitaryGroup ι 𝕜) (e : κ ↪ ι) :
    let Q := Qhat * coordSelectMatrix e
    Q.IsUnitaryCols ∧
      (coordSelectMatrix e : Matrix ι κ 𝕜)ᵀ * (Qhatᴴ * P * Qhat) * coordSelectMatrix e =
        Qᴴ * P * Q ∧
      Interlaces (isHermitian_conjTranspose_mul_mul Q hP) hP ∧
      (∀ i, (isHermitian_conjTranspose_mul_mul Qhat hP).eigenvaluesInc i =
        hP.eigenvaluesInc i) := by
  intro Q
  have hQ : Q.IsUnitaryCols :=
    (IsUnitaryCols.of_mem_unitaryGroup hQhat).mul (isUnitaryCols_coordSelectMatrix e)
  have heq : (coordSelectMatrix e : Matrix ι κ 𝕜)ᵀ * (Qhatᴴ * P * Qhat) * coordSelectMatrix e =
      Qᴴ * P * Q := by
    rw [← conjTranspose_coordSelectMatrix_eq_transpose]
    simp only [Q, conjTranspose_mul, Matrix.mul_assoc]
  have hQunit' : Qhatᴴ * Qhat = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQhat
  refine ⟨hQ, heq, Interlaces.conjTranspose_mul_mul hP (isUnitaryCols_iff.mp hQ),
    fun i ↦ hP.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQunit' i⟩

/-- **General column-unitary interlacing theorem**: for any Hermitian matrix `P` and any matrix `Q`
with unitary columns (`Qᴴ * Q = 1`), `Qᴴ * P * Q` interlaces `P`. -/
theorem interlaces_of_isUnitaryCols {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    {Q : Matrix ι κ 𝕜} (hQ : Q.IsUnitaryCols) :
    Interlaces (isHermitian_conjTranspose_mul_mul Q hP) hP :=
  Interlaces.conjTranspose_mul_mul hP (isUnitaryCols_iff.mp hQ)

/-- Explicit inequality form of column-unitary interlacing: for `Q.IsUnitaryCols` and Hermitian `P`,
`λ l ≤ μ l ≤ λ (|ι| - |κ| + l)` for all `l : Fin |κ|`. -/
theorem eigenvaluesInc_interlace_of_isUnitaryCols {P : Matrix ι ι 𝕜} (hP : P.IsHermitian)
    {Q : Matrix ι κ 𝕜} (hQ : Q.IsUnitaryCols) :
    let hT := isHermitian_conjTranspose_mul_mul Q hP
    ∃ hcard : Fintype.card κ ≤ Fintype.card ι,
      Monotone hP.eigenvaluesInc ∧ Monotone hT.eigenvaluesInc ∧
      ∀ l : Fin (Fintype.card κ),
        hP.eigenvaluesInc (Fin.castLE hcard l) ≤ hT.eigenvaluesInc l ∧
        hT.eigenvaluesInc l ≤
          hP.eigenvaluesInc ⟨l.1 + (Fintype.card ι - Fintype.card κ), by
            have := l.2; omega⟩ := by
  intro hT
  have hinter := interlaces_of_isUnitaryCols hP hQ
  exact ⟨hinter.card_le, hP.eigenvaluesInc_mono, hT.eigenvaluesInc_mono,
    fun l ↦ ⟨hinter.le_eigenvaluesInc l, hinter.eigenvaluesInc_le l⟩⟩

end UnitaryCompression

/-! ### 4. Non-Unitary Similarity and Oblique Projection Negative Result -/

section ObliqueNegative

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Similarity by any invertible matrix `X` preserves both the characteristic polynomial and the
spectrum of `P`. -/
theorem inv_mul_mul_charpoly_and_spectrum {X : Matrix ι ι 𝕜} (hX : IsUnit X) (P : Matrix ι ι 𝕜) :
    (X⁻¹ * P * X).charpoly = P.charpoly ∧ spectrum 𝕜 (X⁻¹ * P * X) = spectrum 𝕜 P := by
  have hdet : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdet
  have hchar : (X⁻¹ * P * X).charpoly = P.charpoly :=
    calc (X⁻¹ * P * X).charpoly
        = (X * (X⁻¹ * P)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((X * X⁻¹) * P).charpoly := by rw [← Matrix.mul_assoc]
      _ = P.charpoly := by rw [hXX, Matrix.one_mul]
  refine ⟨hchar, ?_⟩
  ext r
  simp only [mem_spectrum_iff_isRoot_charpoly, hchar]

private lemma finTwoReal_mono : Monotone (![(1 : ℝ), 2] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

private lemma finOneReal_mono : Monotone (![(-1 : ℝ)] : Fin 1 → ℝ) := fun i j _ ↦ by
  fin_cases i; fin_cases j; exact le_rfl

/-- Concrete `2 × 2` negative witness over any `[RCLike 𝕜]`: non-unitary similarity `X⁻¹ * P * X`
of a positive-definite full-rank Hermitian matrix `P = diag(1, 2)` by `X = [[1, 2], [1, 3]]` is
non-Hermitian, its coordinate compression `îᵀ * (X⁻¹ * P * X) * î = [-1]` fails to interlace `P`
(`-1 < 1`), and the oblique projector `E = X * î * îᵀ * X⁻¹` is idempotent yet non-Hermitian. -/
theorem exists_oblique_projection_not_interlaces :
    ∃ (P X : Matrix (Fin 2) (Fin 2) 𝕜) (e : Fin 1 ↪ Fin 2) (hP : P.PosDef)
      (hComp : ((coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ *
        (X⁻¹ * P * X) * coordSelectMatrix e).IsHermitian),
      IsUnit X ∧ ¬ (X⁻¹ * P * X).IsHermitian ∧ ¬ Interlaces hComp hP.isHermitian ∧
      let E := X * coordSelectMatrix e * (coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ * X⁻¹
      E * E = E ∧ ¬ E.IsHermitian := by
  let P : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(1 : 𝕜), 2]
  let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(1 : 𝕜), 2], ![1, 3]]
  let Xinv : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(3 : 𝕜), -2], ![-1, 1]]
  let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  have hPpos : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hXX : X * Xinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hXX' : Xinv * X = 1 := mul_eq_one_comm.mpr hXX
  have hXunit : IsUnit X := ⟨⟨X, Xinv, hXX, hXX'⟩, rfl⟩
  have hXinv : X⁻¹ = Xinv := Matrix.inv_eq_right_inv hXX
  have hXPX : X⁻¹ * P * X = Matrix.of ![![(-1 : 𝕜), -6], ![1, 4]] := by
    rw [hXinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, Xinv, P, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_apply] <;>
      norm_num
  have hNotHerm : ¬ (X⁻¹ * P * X).IsHermitian := by
    intro h
    have h01 := h.apply 0 1
    rw [hXPX] at h01
    simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_one] at h01
    norm_num at h01
  have hCompEq : (coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ * (X⁻¹ * P * X) *
      coordSelectMatrix e = diagonal ![(-1 : 𝕜)] := by
    rw [coordSelectMatrix_transpose_mul_mul, hXPX]
    have he0 : e 0 = 0 := rfl
    ext i j
    fin_cases i; fin_cases j
    simp [he0]
  have hCompHerm : ((coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ *
      (X⁻¹ * P * X) * coordSelectMatrix e).IsHermitian := by
    rw [hCompEq]
    refine isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
    fin_cases i
    simp
  have hNotInter : ¬ Interlaces hCompHerm hPpos.isHermitian := by
    intro hinter
    have hlow := hinter.le_eigenvaluesInc ⟨0, by simp⟩
    have hPeig : P = diagonal fun i : Fin 2 ↦ ((![(1 : ℝ), 2] i : ℝ) : 𝕜) := by
      ext i j
      have h2 : ((2 : ℝ) : 𝕜) = 2 := by
        rw [← RCLike.algebraMap_eq_ofReal, map_ofNat]
      fin_cases i <;> fin_cases j <;> simp [P, h2]
    have hCeig : ((coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ *
        (X⁻¹ * P * X) * coordSelectMatrix e) =
        diagonal fun i : Fin 1 ↦ ((![(-1 : ℝ)] i : ℝ) : 𝕜) := by
      rw [hCompEq]
      ext i j
      fin_cases i; fin_cases j
      simp
    have hP0 := hPpos.isHermitian.eigenvaluesInc_congr hPeig
      (isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp))
    have hC0 := hCompHerm.eigenvaluesInc_congr hCeig
      (isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ by simp))
    have hPval := congrFun hP0 ⟨0, by simp⟩
    have hCval := congrFun hC0 ⟨0, by simp⟩
    rw [IsHermitian.eigenvaluesInc_diagonal finTwoReal_mono] at hPval
    rw [IsHermitian.eigenvaluesInc_diagonal finOneReal_mono] at hCval
    have hcast : hPpos.isHermitian.eigenvaluesInc ⟨0, by simp⟩ = 1 := hPval
    have hcastC : hCompHerm.eigenvaluesInc ⟨0, by simp⟩ = -1 := hCval
    rw [show Fin.castLE hinter.card_le ⟨0, by simp⟩ = ⟨0, by simp⟩ from rfl, hcast, hcastC] at hlow
    norm_num at hlow
  let E := X * coordSelectMatrix e * (coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ * X⁻¹
  have hce : (coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜) *
      (coordSelectMatrix e : Matrix (Fin 2) (Fin 1) 𝕜)ᵀ = Matrix.of ![![(1 : 𝕜), 0], ![0, 0]] := by
    have he0 : ∀ k : Fin 1, e k = 0 := fun _ ↦ rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, he0]
  have hEeq : E = Matrix.of ![![(3 : 𝕜), -2], ![3, -2]] := by
    dsimp [E]
    rw [Matrix.mul_assoc X, hce, hXinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hEidem : E * E = E := by
    rw [hEeq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num
  have hENotHerm : ¬ E.IsHermitian := by
    intro h
    have h01 := h.apply 0 1
    rw [hEeq] at h01
    simp only [of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.star_def, map_ofNat] at h01
    norm_num at h01
  exact ⟨P, X, e, hPpos, hCompHerm, hXunit, hNotHerm, hNotInter, hEidem, hENotHerm⟩

end ObliqueNegative

end Papers.arxiv_2511_15868
