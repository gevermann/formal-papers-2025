module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharad Barde, Ganesh Mundhe, Mayur
   Kshirsagar, A. N. Bhavale, "On the Characteristic polynomial of ABS Matrix and ABS-Energy of
   Some Graphs", arXiv:2509.02155 (v1), https://arxiv.org/abs/2509.02155. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.InformationTheory.Coding.GraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Incidence Matrix Identities, Schur Complement Determinants, and Kronecker Spectra

This module develops the foundational matrix-theoretic tools used in
`arXiv:2509.02155v1` (*On the Characteristic polynomial of ABS Matrix and ABS-Energy of Some
Graphs*, by Sharad Barde, Ganesh Mundhe, Mayur Kshirsagar, and A. N. Bhavale):

1. **Vertex-edge incidence matrix identities**:
   `Papers.arxiv_2509_02155.edgeIncMatrix`, the `V × G.edgeSet` unoriented incidence matrix
   `F(G)` of a finite simple graph `G` (obtained by reindexing `G.edgeIncMatrix ℝ` along
   `G.edgeFinset ↔ G.edgeSet`), together with the Gram-matrix formulas
   `F(G) * F(G)ᵀ = A(G) + r • I` for `r`-regular graphs and
   `F(G)ᵀ * F(G) = 2 • I + A(L(G))` involving the line graph `L(G)`.
2. **Schur complement block determinants and polynomial block reductions**:
   classical Schur complement determinant identities when the top-left or bottom-right block has
   unit determinant (`det_fromBlocks_of_isUnit_topLeft`, `det_fromBlocks_of_isUnit_botRight`) or
   nonzero determinant over a field (`det_fromBlocks_of_det_ne_zero_topLeft`,
   `det_fromBlocks_of_det_ne_zero_botRight`), and polynomial Schur complement identities over
   `ℝ[X]` when a diagonal block is `X • I` (`det_fromBlocks_X_topLeft`,
   `det_fromBlocks_X_botRight`), avoiding division by `X` or dimension inequalities.
3. **Kronecker product characteristic polynomials and energy**:
   the characteristic polynomial factorization, multiset of roots, and multiplicativity of matrix
   energy for Kronecker products of real Hermitian and real symmetric matrices
   (`charpoly_kronecker_of_isHermitian`, `roots_charpoly_kronecker_of_isSymm`,
   `charpolyEnergy_kronecker_of_isHermitian`, `charpolyEnergy_kronecker_of_isHermitian'`).

## Main declarations

- **Incidence matrix**:
  `Papers.arxiv_2509_02155.edgeIncMatrix`,
  `Papers.arxiv_2509_02155.edgeIncMatrix_def`,
  `Papers.arxiv_2509_02155.edgeIncMatrix_apply`,
  `Papers.arxiv_2509_02155.edgeIncMatrix_mul_transpose`,
  `Papers.arxiv_2509_02155.edgeIncMatrix_mul_transpose_of_isRegularOfDegree`,
  `Papers.arxiv_2509_02155.transpose_mul_edgeIncMatrix`.
- **Schur complements**:
  `Papers.arxiv_2509_02155.det_fromBlocks_of_isUnit_topLeft`,
  `Papers.arxiv_2509_02155.det_fromBlocks_of_isUnit_botRight`,
  `Papers.arxiv_2509_02155.det_fromBlocks_of_det_ne_zero_topLeft`,
  `Papers.arxiv_2509_02155.det_fromBlocks_of_det_ne_zero_botRight`,
  `Papers.arxiv_2509_02155.det_fromBlocks_X_topLeft`,
  `Papers.arxiv_2509_02155.det_fromBlocks_X_botRight`.
- **Kronecker spectra and energy**:
  `Papers.arxiv_2509_02155.isHermitian_kronecker`,
  `Papers.arxiv_2509_02155.charpoly_kronecker_of_isHermitian`,
  `Papers.arxiv_2509_02155.charpolyEnergy_kronecker_of_isHermitian`,
  `Papers.arxiv_2509_02155.charpolyEnergy_kronecker_of_isHermitian'`,
  `Papers.arxiv_2509_02155.isHermitian_kronecker_energy`,
  `Papers.arxiv_2509_02155.isHermitian_of_isSymm`,
  `Papers.arxiv_2509_02155.charpoly_kronecker_of_isSymm`,
  `Papers.arxiv_2509_02155.roots_charpoly_kronecker_of_isSymm`.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2509.02155v1`):
- Section 1 (`F(G)` definition) and Section 2, Lemma 2.1:
  `edgeIncMatrix`, `edgeIncMatrix_def`, `edgeIncMatrix_apply`, `edgeIncMatrix_mul_transpose`,
  `edgeIncMatrix_mul_transpose_of_isRegularOfDegree`, `transpose_mul_edgeIncMatrix`.
- Section 2, Lemma 2.2:
  `det_fromBlocks_of_isUnit_topLeft`, `det_fromBlocks_of_isUnit_botRight`,
  `det_fromBlocks_of_det_ne_zero_topLeft`, `det_fromBlocks_of_det_ne_zero_botRight`,
  `det_fromBlocks_X_topLeft`, `det_fromBlocks_X_botRight`.
- Section 4, Definition 4.3 (L590–598) and Lemma 4.1 (L599–601):
  `isHermitian_kronecker`, `charpoly_kronecker_of_isHermitian`,
  `charpolyEnergy_kronecker_of_isHermitian`, `charpolyEnergy_kronecker_of_isHermitian'`,
  `isHermitian_kronecker_energy`, `isHermitian_of_isSymm`,
  `charpoly_kronecker_of_isSymm`, `roots_charpoly_kronecker_of_isSymm`.
-/

public section

namespace Papers.arxiv_2509_02155

open scoped Kronecker Matrix Polynomial

/-! ### 1. Vertex-Edge Incidence Matrix and Gram Identities -/

section IncidenceMatrix

private lemma mem_incidenceSet_coe_edgeSet_iff {V : Type*} (G : SimpleGraph V)
    (v : V) (e : G.edgeSet) :
    (e : Sym2 V) ∈ G.incidenceSet v ↔ v ∈ (e : Sym2 V) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨e.2, h⟩⟩

private lemma filter_common_endpoints_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂)
    {v : V} (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) :
    (Finset.univ.filter fun w : V ↦ w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)) = {v} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun ⟨hw₁, hw₂⟩ ↦ ?_, ?_⟩
  · by_contra hwv
    have he₁ : (e₁ : Sym2 V) = s(w, v) := by
      rcases e₁ with ⟨e₁', he₁'⟩
      induction e₁' using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hv₁ hw₁
        rcases hw₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact absurd rfl hwv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hwv
    have he₂ : (e₂ : Sym2 V) = s(w, v) := by
      rcases e₂ with ⟨e₂', he₂'⟩
      induction e₂' using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hv₂ hw₂
        rcases hw₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · exact absurd rfl hwv
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hwv
    exact hne (Subtype.ext (he₁.trans he₂.symm))
  · rintro rfl
    exact ⟨hv₁, hv₂⟩

private def edgeFinsetEquivEdgeSetLocal {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset ≃ G.edgeSet where
  toFun e := ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
  invFun e := ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [Fintype G.edgeSet]

/-- The vertex-edge incidence matrix `F(G)` of a simple graph `G`, indexed by `V × G.edgeSet`,
obtained by reindexing `G.edgeIncMatrix ℝ`. -/
noncomputable def edgeIncMatrix : Matrix V G.edgeSet ℝ :=
  (G.edgeIncMatrix ℝ).submatrix id (edgeFinsetEquivEdgeSetLocal G).symm

/-- Definitional expansion of `edgeIncMatrix` as the vertex-edge incidence matrix on
`V × G.edgeSet`. -/
theorem edgeIncMatrix_def [DecidableRel G.Adj] :
    edgeIncMatrix G =
      Matrix.of fun (v : V) (e : G.edgeSet) ↦
        if (e : Sym2 V) ∈ G.incidenceSet v then (1 : ℝ) else 0 := by
  ext v e
  simp [edgeIncMatrix, SimpleGraph.edgeIncMatrix_apply, edgeFinsetEquivEdgeSetLocal,
    mem_incidenceSet_coe_edgeSet_iff]

/-- Entrywise evaluation of `edgeIncMatrix`. -/
@[simp]
theorem edgeIncMatrix_apply [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    edgeIncMatrix G v e = if (e : Sym2 V) ∈ G.incidenceSet v then 1 else 0 := by
  simp [edgeIncMatrix, SimpleGraph.edgeIncMatrix_apply, edgeFinsetEquivEdgeSetLocal,
    mem_incidenceSet_coe_edgeSet_iff]

private lemma edgeIncMatrix_apply_eq_incMatrix [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    edgeIncMatrix G v e = G.incMatrix ℝ v (e : Sym2 V) := by
  rw [edgeIncMatrix_apply, SimpleGraph.incMatrix_apply']

variable [Fintype V]

/-- Entrywise formula for `F(G) * F(G)ᵀ`: diagonal `(u, u)`-entries equal `G.degree u`,
adjacent off-diagonal `(u, v)`-entries equal `1`, and non-adjacent off-diagonal entries are `0`. -/
theorem edgeIncMatrix_mul_transpose [DecidableRel G.Adj] (u v : V) :
    (edgeIncMatrix G * (edgeIncMatrix G)ᵀ) u v =
      if u = v then (G.degree u : ℝ) else if G.Adj u v then 1 else 0 := by
  have hsum :
      (edgeIncMatrix G * (edgeIncMatrix G)ᵀ) u v =
        (G.incMatrix ℝ * (G.incMatrix ℝ)ᵀ) u v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply_eq_incMatrix]
    have hsplit := Fintype.sum_subtype_add_sum_subtype (· ∈ G.edgeSet)
      fun e : Sym2 V ↦ G.incMatrix ℝ u e * G.incMatrix ℝ v e
    have hzero :
        ∑ e : {e : Sym2 V // e ∉ G.edgeSet}, G.incMatrix ℝ u e * G.incMatrix ℝ v e = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have he_inc : (e : Sym2 V) ∉ G.incidenceSet u := fun h ↦ e.2 h.1
      rw [G.incMatrix_of_notMem_incidenceSet he_inc, zero_mul]
    rw [hzero, add_zero] at hsplit
    exact (by convert hsplit)
  rw [hsum, G.incMatrix_mul_transpose]
  rfl

/-- For an `r`-regular finite simple graph `G`, `F(G) * F(G)ᵀ = A(G) + r • I`. -/
theorem edgeIncMatrix_mul_transpose_of_isRegularOfDegree [DecidableRel G.Adj] {r : ℕ}
    (hr : G.IsRegularOfDegree r) :
    edgeIncMatrix G * (edgeIncMatrix G)ᵀ = G.adjMatrix ℝ + (r : ℝ) • (1 : Matrix V V ℝ) := by
  ext u v
  rw [edgeIncMatrix_mul_transpose, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp [hr u]
  · simp [huv]

/-- For any finite simple graph `G`, `F(G)ᵀ * F(G) = 2 • I + A(L(G))` on `G.edgeSet`. -/
theorem transpose_mul_edgeIncMatrix [DecidableRel G.lineGraph.Adj] :
    (edgeIncMatrix G)ᵀ * edgeIncMatrix G =
      (2 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) + G.lineGraph.adjMatrix ℝ := by
  classical
  ext e₁ e₂
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases he : e₁ = e₂
  · subst he
    have hdiag : ((edgeIncMatrix G)ᵀ * edgeIncMatrix G) e₁ e₁ =
        ((G.incMatrix ℝ)ᵀ * G.incMatrix ℝ) e₁.1 e₁.1 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply_eq_incMatrix]
    rw [hdiag, G.incMatrix_transpose_mul_diag]
    simp [e₁.2]
  · have hmul :
        ((edgeIncMatrix G)ᵀ * edgeIncMatrix G) e₁ e₂ =
          ((Finset.univ.filter fun w : V ↦ w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)).card : ℝ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply,
        mem_incidenceSet_coe_edgeSet_iff, ite_mul, one_mul, zero_mul, ← ite_and,
        Finset.sum_boole]
    rw [hmul, Matrix.one_apply_ne he, mul_zero, zero_add, SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · obtain ⟨_, v, hv₁, hv₂⟩ := G.lineGraph_adj_iff_exists.mp hadj
      simp only [hadj, ↓reduceIte]
      rw [filter_common_endpoints_eq_singleton G he hv₁ hv₂, Finset.card_singleton, Nat.cast_one]
    · simp only [hadj, ↓reduceIte]
      have hemp :
          (Finset.univ.filter fun w : V ↦ w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨hw₁, hw₂⟩
        exact hadj (G.lineGraph_adj_iff_exists.mpr ⟨he, w, hw₁, hw₂⟩)
      rw [hemp, Finset.card_empty, Nat.cast_zero]

end IncidenceMatrix

/-! ### 2. Schur Complement Block Determinants and Polynomial Block Reductions -/

section SchurComplement

/-- **Schur complement block determinant (top-left invertible)**: if `IsUnit M.det`, then
`(Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det`. -/
theorem det_fromBlocks_of_isUnit_topLeft {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix m m R) (N : Matrix m n R) (P : Matrix n m R) (Q : Matrix n n R)
    (hM : IsUnit M.det) :
    (Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det := by
  have hM' : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  cases hM'.nonempty_invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- **Schur complement block determinant (bottom-right invertible)**: if `IsUnit Q.det`, then
`(Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det`. -/
theorem det_fromBlocks_of_isUnit_botRight {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix m m R) (N : Matrix m n R) (P : Matrix n m R) (Q : Matrix n n R)
    (hQ : IsUnit Q.det) :
    (Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det := by
  have hQ' : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
  cases hQ'.nonempty_invertible
  rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

/-- **Schur complement block determinant over a field (top-left nonsingular)**: if `M.det ≠ 0`,
then `(Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det`. -/
theorem det_fromBlocks_of_det_ne_zero_topLeft {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix m m K) (N : Matrix m n K) (P : Matrix n m K) (Q : Matrix n n K)
    (hM : M.det ≠ 0) :
    (Matrix.fromBlocks M N P Q).det = M.det * (Q - P * M⁻¹ * N).det :=
  det_fromBlocks_of_isUnit_topLeft M N P Q (Ne.isUnit hM)

/-- **Schur complement block determinant over a field (bottom-right nonsingular)**: if `Q.det ≠ 0`,
then `(Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det`. -/
theorem det_fromBlocks_of_det_ne_zero_botRight {m n K : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Field K]
    (M : Matrix m m K) (N : Matrix m n K) (P : Matrix n m K) (Q : Matrix n n K)
    (hQ : Q.det ≠ 0) :
    (Matrix.fromBlocks M N P Q).det = Q.det * (M - N * Q⁻¹ * P).det :=
  det_fromBlocks_of_isUnit_botRight M N P Q (Ne.isUnit hQ)

private lemma det_smul_one_poly {k : Type*} [Fintype k] [DecidableEq k] (p : ℝ[X]) :
    (p • (1 : Matrix k k ℝ[X])).det = p ^ Fintype.card k := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

private lemma map_C_mul_map_C {l m n : Type*} [Fintype m]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    A.map Polynomial.C * B.map Polynomial.C = (A * B).map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Polynomial Schur complement (top-left `X • I`)**: for real matrices `B`, `C` and polynomial
matrix `D : Matrix n n ℝ[X]`, expanding around the `m × m` block `X • I` gives
`(fromBlocks (X • I) (B.map C) (C.map C) D).det * X ^ card n =`
`X ^ card m * (X • D - (C * B).map C).det` without dividing by `X` or assuming `card n ≤ card m`. -/
theorem det_fromBlocks_X_topLeft {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ[X]) :
    (Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix m m ℝ[X]))
        (B.map Polynomial.C) (C.map Polynomial.C) D).det *
      (Polynomial.X : ℝ[X]) ^ Fintype.card n =
      (Polynomial.X : ℝ[X]) ^ Fintype.card m *
        ((Polynomial.X : ℝ[X]) • D - (C * B).map Polynomial.C).det := by
  let X : ℝ[X] := Polynomial.X
  let Im : Matrix m m ℝ[X] := 1
  let In : Matrix n n ℝ[X] := 1
  let Bp : Matrix m n ℝ[X] := B.map Polynomial.C
  let Cp : Matrix n m ℝ[X] := C.map Polynomial.C
  have hmul :
      Matrix.fromBlocks (X • Im) 0 (-Cp) (X • In) *
          Matrix.fromBlocks (X • Im) Bp Cp D =
        Matrix.fromBlocks ((X ^ 2) • Im) (X • Bp) 0 (X • D - (C * B).map Polynomial.C) := by
    rw [Matrix.fromBlocks_multiply]
    have h11 : (X • Im) * (X • Im) + (0 : Matrix m n ℝ[X]) * Cp = (X ^ 2) • Im := by
      simp [Im, smul_smul, sq]
    have h12 : (X • Im) * Bp + (0 : Matrix m n ℝ[X]) * D = X • Bp := by
      simp [Im, Matrix.smul_mul]
    have h21 : (-Cp) * (X • Im) + (X • In) * Cp = 0 := by
      simp [Im, In, Matrix.mul_smul, Matrix.smul_mul]
    have h22 : (-Cp) * Bp + (X • In) * D = X • D - (C * B).map Polynomial.C := by
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, map_C_mul_map_C, neg_add_eq_sub]
    rw [h11, h12, h21, h22]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    det_smul_one_poly, det_smul_one_poly, det_smul_one_poly, ← pow_mul] at hdet
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card m) Polynomial.X_ne_zero) ?_
  calc
    X ^ Fintype.card m * ((Matrix.fromBlocks (X • Im) Bp Cp D).det * X ^ Fintype.card n) =
      X ^ Fintype.card m * X ^ Fintype.card n * (Matrix.fromBlocks (X • Im) Bp Cp D).det := by
        ring
    _ = X ^ (2 * Fintype.card m) * (X • D - (C * B).map Polynomial.C).det := hdet
    _ = X ^ Fintype.card m * (X ^ Fintype.card m * (X • D - (C * B).map Polynomial.C).det) := by
        rw [two_mul, pow_add, mul_assoc]

/-- **Polynomial Schur complement (bottom-right `X • I`)**: for polynomial matrix
`A : Matrix m m ℝ[X]` and real matrices `B`, `C`, expanding around the `n × n` block `X • I`
gives `(fromBlocks A (B.map C) (C.map C) (X • I)).det * X ^ card m =`
`X ^ card n * (X • A - (B * C).map C).det` without dividing by `X` or assuming `card m ≤ card n`. -/
theorem det_fromBlocks_X_botRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ[X]) (B : Matrix m n ℝ) (C : Matrix n m ℝ) :
    (Matrix.fromBlocks A (B.map Polynomial.C) (C.map Polynomial.C)
        ((Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X]))).det *
      (Polynomial.X : ℝ[X]) ^ Fintype.card m =
      (Polynomial.X : ℝ[X]) ^ Fintype.card n *
        ((Polynomial.X : ℝ[X]) • A - (B * C).map Polynomial.C).det := by
  have hswap :
      Matrix.fromBlocks A (B.map Polynomial.C) (C.map Polynomial.C)
          ((Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X])) =
        (Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix n n ℝ[X]))
            (C.map Polynomial.C) (B.map Polynomial.C) A).submatrix
          (Equiv.sumComm m n) (Equiv.sumComm m n) := by
    ext (i | i) (j | j) <;> rfl
  rw [hswap, Matrix.det_submatrix_equiv_self, det_fromBlocks_X_topLeft]

end SchurComplement

/-! ### 3. Kronecker Product Characteristic Polynomials and Energy -/

section KroneckerSpectrum

/-- The Kronecker product `A ⊗ₖ B` of two real Hermitian matrices `A` and `B` is Hermitian. -/
theorem isHermitian_kronecker {m n : Type*} {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Characteristic polynomial of Kronecker product of Hermitian matrices**: for real Hermitian
matrices `A` and `B`, `(A ⊗ₖ B).charpoly` splits as the product of
`X - C (hA.eigenvalues i * hB.eigenvalues j)` over all `(i, j) : m × n`. -/
theorem charpoly_kronecker_of_isHermitian {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpoly =
      ∏ i : m, ∏ j : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i * hB.eigenvalues j)) := by
  let UA : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  let UA' : Matrix m m ℝ := star UA
  let UB : Matrix n n ℝ := (hB.eigenvectorUnitary : Matrix n n ℝ)
  let UB' : Matrix n n ℝ := star UB
  let DA : Matrix m m ℝ := Matrix.diagonal hA.eigenvalues
  let DB : Matrix n n ℝ := Matrix.diagonal hB.eigenvalues
  have hA_eq : A = UA * DA * UA' := by
    simpa only [UA, UA', DA, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hA.spectral_theorem
  have hB_eq : B = UB * DB * UB' := by
    simpa only [UB, UB', DB, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hB.spectral_theorem
  have hUA_inv : UA' * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUB_inv : UB' * UB = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hkron :
      A ⊗ₖ B = (UA ⊗ₖ UB) * (DA ⊗ₖ DB) * (UA' ⊗ₖ UB') := by
    rw [hA_eq, hB_eq, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hunit : (UA' ⊗ₖ UB') * (UA ⊗ₖ UB) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hUA_inv, hUB_inv, Matrix.one_kronecker_one]
  rw [hkron, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hunit, Matrix.one_mul,
    Matrix.diagonal_kronecker_diagonal, Matrix.charpoly_diagonal, Fintype.prod_prod_type]

/-- **Energy of Kronecker product of Hermitian matrices**: for real Hermitian matrices `A` and
`B`, `(A ⊗ₖ B).charpolyEnergy = hA.energy * hB.energy`. -/
theorem charpolyEnergy_kronecker_of_isHermitian {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpolyEnergy = hA.energy * hB.energy := by
  have hprod :
      (∏ i : m, ∏ j : n, (Polynomial.X - Polynomial.C (hA.eigenvalues i * hB.eigenvalues j))) =
        ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) :=
    (Fintype.prod_prod_type fun p : m × n ↦
      Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)).symm
  rw [Matrix.charpolyEnergy_def, charpoly_kronecker_of_isHermitian hA hB, hprod]
  have hne :
      ∏ p : m × n, (Polynomial.X - Polynomial.C (hA.eigenvalues p.1 * hB.eigenvalues p.2)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def, abs_mul]
  rw [← Finset.sum_eq_multiset_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Matrix.IsHermitian.energy_def, Matrix.IsHermitian.energy_def]

/-- **Characteristic-polynomial energy of Kronecker product of Hermitian matrices**: for real
Hermitian matrices `A` and `B`, `(A ⊗ₖ B).charpolyEnergy = A.charpolyEnergy * B.charpolyEnergy`. -/
theorem charpolyEnergy_kronecker_of_isHermitian' {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).charpolyEnergy = A.charpolyEnergy * B.charpolyEnergy := by
  rw [charpolyEnergy_kronecker_of_isHermitian hA hB, hA.energy_eq_charpolyEnergy,
    hB.energy_eq_charpolyEnergy]

/-- **Hermitian energy of Kronecker product**: for real Hermitian matrices `A` and `B`,
`(isHermitian_kronecker hA hB).energy = hA.energy * hB.energy`. -/
theorem isHermitian_kronecker_energy {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (isHermitian_kronecker hA hB).energy = hA.energy * hB.energy := by
  rw [(isHermitian_kronecker hA hB).energy_eq_charpolyEnergy,
    charpolyEnergy_kronecker_of_isHermitian hA hB]

/-- Every real symmetric matrix is Hermitian. -/
theorem isHermitian_of_isSymm {k : Type*} {M : Matrix k k ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Characteristic polynomial of Kronecker product of real symmetric matrices**: for real
symmetric matrices `A` and `B`, `(A ⊗ₖ B).charpoly` splits over all pairwise products of the
eigenvalues of `A` and `B`. -/
theorem charpoly_kronecker_of_isSymm {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (A ⊗ₖ B).charpoly =
      ∏ i : m, ∏ j : n,
        (Polynomial.X - Polynomial.C ((isHermitian_of_isSymm hA).eigenvalues i *
          (isHermitian_of_isSymm hB).eigenvalues j)) :=
  charpoly_kronecker_of_isHermitian (isHermitian_of_isSymm hA) (isHermitian_of_isSymm hB)

/-- **Characteristic polynomial roots of Kronecker product of real symmetric matrices**: for real
symmetric matrices `A` and `B`, the multiset of roots of `(A ⊗ₖ B).charpoly` is the image of
`(Finset.univ ×ˢ Finset.univ).val` under pairwise eigenvalue multiplication. -/
theorem roots_charpoly_kronecker_of_isSymm {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ((A ⊗ₖ B).charpoly).roots =
      (Finset.univ ×ˢ Finset.univ).val.map fun p : m × n ↦
        (isHermitian_of_isSymm hA).eigenvalues p.1 *
          (isHermitian_of_isSymm hB).eigenvalues p.2 := by
  let f : m × n → ℝ := fun p ↦
    (isHermitian_of_isSymm hA).eigenvalues p.1 * (isHermitian_of_isSymm hB).eigenvalues p.2
  have hprod :
      (∏ i : m, ∏ j : n, (Polynomial.X - Polynomial.C (f (i, j)))) =
        ∏ p : m × n, (Polynomial.X - Polynomial.C (f p)) :=
    (Fintype.prod_prod_type fun p : m × n ↦ Polynomial.X - Polynomial.C (f p)).symm
  rw [charpoly_kronecker_of_isSymm hA hB, hprod]
  have hne : ∏ p : m × n, (Polynomial.X - Polynomial.C (f p)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  rw [Polynomial.roots_prod _ _ hne]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Finset.univ_product_univ]
  rfl

end KroneckerSpectrum

end Papers.arxiv_2509_02155
