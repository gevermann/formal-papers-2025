module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, "Parallelepipeds of maximal
   facet area and total edge length in ellipsoids, through prescribed boundary points",
   arXiv:2510.16488 (v4), https://arxiv.org/abs/2510.16488v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2510_16488.Ellipsoid
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# The Schur-Horn Theorem for Real Symmetric Matrices

Bridge between the operator-theoretic Schur-Horn theorem in
`TauCeti.Analysis.InnerProductSpace.SchurHorn` and the matrix form on `Matrix.orthogonalGroup`
used for inscribed parallelepipeds in ellipsoids.

## Main results

* `exists_mem_orthogonalGroup_diag_eq_convexHull_iff`: permutohedron characterization of diagonals
  `diag (Uᵀ * M * U)` over `U ∈ Matrix.orthogonalGroup (Fin n) ℝ`.
* `exists_mem_orthogonalGroup_diag_eq_iff`: majorization characterization of diagonals
  `diag (Uᵀ * M * U)` in terms of prefix sums and the matrix trace.
* `exists_mem_orthogonalGroup_diag_eq_iff_of_eigenbasis`: majorization characterization using an
  explicit orthogonal diagonalization `Qᵀ * M * Q = diagonal μ` with antitone `μ`.
* `exists_mem_orthogonalGroup_diag_eq_const_of_isHermitian`: existence of an orthogonal matrix
  giving constant diagonal `(M.trace / n)` when `1 ≤ n`.
* `exists_mem_orthogonalGroup_diag_eq_zero`: existence of an orthogonal matrix giving zero
  diagonal when `M.trace = 0`.

## Source correspondence

* `main.tex` (`arXiv:2510.16488v4`):
  - Section 2 (`lines 230-252`):
    `exists_mem_orthogonalGroup_diag_eq_convexHull_iff`, `exists_mem_orthogonalGroup_diag_eq_iff`,
    `exists_mem_orthogonalGroup_diag_eq_iff_of_eigenbasis`,
    `exists_mem_orthogonalGroup_diag_eq_const_of_isHermitian`,
    `exists_mem_orthogonalGroup_diag_eq_zero`.
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_16488

private noncomputable def basisOfOrthogonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let hon := orthonormal_orthCol_of_mem_orthogonalGroup hU
  OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge

private theorem basisOfOrthogonal_apply {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    basisOfOrthogonal hU i = orthCol U i := by
  simp [basisOfOrthogonal]

private noncomputable def matrixOfOrthonormalBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ e j i

private theorem orthCol_matrixOfOrthonormalBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    orthCol (matrixOfOrthonormalBasis e) j = e j := by
  ext i
  rw [orthCol_apply]
  rfl

private theorem matrixOfOrthonormalBasis_mem_orthogonalGroup {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    matrixOfOrthonormalBasis e ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  rw [← inner_orthCol_eq, orthCol_matrixOfOrthonormalBasis, orthCol_matrixOfOrthonormalBasis,
    (orthonormal_iff_ite.mp e.orthonormal) i j, Matrix.one_apply]

private theorem inner_toEuclideanLin_orthCol {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    ⟪M.toEuclideanLin (orthCol U i), orthCol U i⟫_ℝ = (Uᵀ * M * U) i i := by
  rw [real_inner_comm, inner_orthCol_eq_transpose_mulVec]
  change (Uᵀ *ᵥ (M *ᵥ (orthCol U i).ofLp)) i = (Uᵀ * M * U) i i
  rw [Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, orthCol_apply]

private theorem exists_mem_orthogonalGroup_diag_eq_iff_orthonormalBasis {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = d i) ↔
      ∃ e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        ∀ i, RCLike.re ⟪M.toEuclideanLin (e i), e i⟫_ℝ = d i := by
  constructor
  · rintro ⟨U, hU, hdiag⟩
    refine ⟨basisOfOrthogonal hU, fun i ↦ ?_⟩
    rw [basisOfOrthogonal_apply, RCLike.re_to_real, inner_toEuclideanLin_orthCol]
    exact hdiag i
  · rintro ⟨e, he⟩
    refine ⟨matrixOfOrthonormalBasis e, matrixOfOrthonormalBasis_mem_orthogonalGroup e, fun i ↦ ?_⟩
    rw [← inner_toEuclideanLin_orthCol, orthCol_matrixOfOrthonormalBasis]
    simpa using he i

private theorem trace_eq_sum_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    M.trace =
      ∑ i, (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
        finrank_euclideanSpace_fin i := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  let e := basisOfOrthogonal (one_mem (Matrix.orthogonalGroup (Fin n) ℝ))
  have hsum := hT.sum_re_inner_apply_self_eq_sum_eigenvalues finrank_euclideanSpace_fin e
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change M i i = RCLike.re ⟪M.toEuclideanLin (e i), e i⟫_ℝ
  rw [RCLike.re_to_real, basisOfOrthogonal_apply, inner_toEuclideanLin_orthCol]
  simp

/-- The diagonal vectors `(Uᵀ * M * U).diag` for `U ∈ O(n)` form the convex hull of the
permutations of the sorted eigenvalues of `M`. -/
theorem exists_mem_orthogonalGroup_diag_eq_convexHull_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (d : Fin n → ℝ) :
    (∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = d i) ↔
      d ∈ convexHull ℝ
        (Set.range fun σ : Equiv.Perm (Fin n) ↦
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
            finrank_euclideanSpace_fin ∘ σ) := by
  rw [exists_mem_orthogonalGroup_diag_eq_iff_orthonormalBasis]
  have hrange :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      hM).range_re_inner_apply_self_eq_convexHull_eigenvalues_comp_perm finrank_euclideanSpace_fin
  rw [← hrange]
  simp only [Set.mem_range, funext_iff]

/-- **Schur-Horn theorem (majorization form)**: a vector `d` arises as the diagonal of
`Uᵀ * M * U` for some `U ∈ O(n)` if and only if `d` is majorized by the sorted eigenvalues of `M`
and `∑ i, d i = M.trace`. -/
theorem exists_mem_orthogonalGroup_diag_eq_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (d : Fin n → ℝ) :
    (∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = d i) ↔
      (∀ k : ℕ,
        TauCeti.prefixSum k (d ∘ Tuple.sortDesc d) ≤
          TauCeti.prefixSum k
            ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
              finrank_euclideanSpace_fin)) ∧
        ∑ i, d i = M.trace := by
  rw [exists_mem_orthogonalGroup_diag_eq_iff_orthonormalBasis,
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      hM).exists_orthonormalBasis_re_inner_apply_self_eq_iff finrank_euclideanSpace_fin,
    trace_eq_sum_eigenvalues hM]

/-- **Schur-Horn theorem from an explicit orthogonal eigenbasis**: given `Q ∈ O(n)` with
`Qᵀ * M * Q = diagonal μ` and antitone `μ`, a vector `d` arises as the diagonal of `Uᵀ * M * U`
for some `U ∈ O(n)` if and only if `d` is majorized by `μ`. -/
theorem exists_mem_orthogonalGroup_diag_eq_iff_of_eigenbasis {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : Fin n → ℝ} (hμ : Antitone μ)
    (hdiag : Qᵀ * M * Q = Matrix.diagonal μ) (d : Fin n → ℝ) :
    (∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = d i) ↔
      (∀ k : ℕ, TauCeti.prefixSum k (d ∘ Tuple.sortDesc d) ≤ TauCeti.prefixSum k μ) ∧
        ∑ i, d i = ∑ i, μ i := by
  let w := basisOfOrthogonal hQ
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hMQ : M * Q = Q * Matrix.diagonal μ := by
    calc
      M * Q = (Q * Qᵀ) * M * Q := by rw [hQQ, Matrix.one_mul]
      _ = Q * (Qᵀ * M * Q) := by simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal μ := by rw [hdiag]
  have hw : ∀ i, M.toEuclideanLin (w i) = μ i • w i := by
    intro i
    ext j
    rw [basisOfOrthogonal_apply]
    change (M *ᵥ (orthCol Q i).ofLp) j = μ i * Q j i
    have hmul : (M *ᵥ (orthCol Q i).ofLp) j = (M * Q) j i := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, orthCol_apply]
    rw [hmul, hMQ]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
  have heig :
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace_fin = μ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace_fin w hμ hw
  rw [exists_mem_orthogonalGroup_diag_eq_iff hM d, heig, trace_eq_sum_eigenvalues hM, heig]

/-- Every real symmetric matrix of order `n ≥ 1` admits an orthogonal matrix `U ∈ O(n)` making
the diagonal of `Uᵀ * M * U` constant equal to `M.trace / n`. -/
theorem exists_mem_orthogonalGroup_diag_eq_const_of_isHermitian {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = M.trace / (n : ℝ) := by
  rw [exists_mem_orthogonalGroup_diag_eq_convexHull_iff hM]
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ (n : ℝ)⁻¹
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hJ : J ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ by dsimp [J]; positivity, ?_, ?_⟩
    · intro i
      simp [J, hn0]
    · intro j
      simp [J, hn0]
  have hmul :
      J *ᵥ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues
        finrank_euclideanSpace_fin = fun _ ↦ M.trace / (n : ℝ) := by
    ext i
    simp [J, Matrix.mulVec, dotProduct, ← Finset.mul_sum, ← trace_eq_sum_eigenvalues hM,
      div_eq_inv_mul]
  rw [← hmul]
  exact Matrix.mulVec_mem_convexHull_range_comp_perm hJ _

/-- Every trace-zero real symmetric matrix admits an orthogonal matrix `U ∈ O(n)` such that all
diagonal entries of `Uᵀ * M * U` vanish. -/
theorem exists_mem_orthogonalGroup_diag_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (htr : M.trace = 0) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ i, (Uᵀ * M * U) i i = 0 := by
  cases n with
  | zero => exact ⟨1, one_mem _, fun i ↦ i.elim0⟩
  | succ k =>
    obtain ⟨U, hU, hdiag⟩ :=
      exists_mem_orthogonalGroup_diag_eq_const_of_isHermitian (Nat.succ_pos k) hM
    refine ⟨U, hU, fun i ↦ ?_⟩
    simpa [htr] using hdiag i

end Papers.arxiv_2510_16488
