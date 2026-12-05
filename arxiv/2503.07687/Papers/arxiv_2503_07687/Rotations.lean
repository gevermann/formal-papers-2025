module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2503_07687.Defs

/-!
# Closed-Form Orthogonal Procrustes Update and Structural Hypothesis for Rotations

Formalizes the closed-form Individual Parameter Update (IPU) for spatial orthogonal transformations
(Lemma 2 / `\label{lemma:rotations}` in both vector `L = 1` and matrix-atom `L ≥ 1` forms),
existence via real SVD, uniqueness when the cross-moment matrix is invertible, `Fin 2` witnesses,
and the rotation cases of Lemma 1 (`\label{lemma:assumptions}`) and Lemma 3
(`\label{lemma:app:assumptions}`).

## Main declarations

- Matrix-atom (`L ≥ 1`): `sum_frobenius_sub_orthogonal_mul_sq`,
  `sum_frobenius_sub_orthogonal_mul_sq_ge`,
  `sum_frobenius_sub_orthogonal_mul_sq_eq_iff_mem_traceMaximizerSet`,
  `lemma_rotations_matrix_of_svd`, `exists_procrustes_matrix_minimizer`,
  `procrustes_matrix_unique_of_det_ne_zero`.
- Vector (`L = 1`): `sum_norm_sub_orthogonal_toEuclideanLin_sq`, `lemma_rotations`,
  `exists_procrustes_vec_minimizer`.
- Witnesses & Lemma 1/3: `rotations_fin_two_vec_witness`, `procrustes_vec_nonunique_fin_two`,
  `rotations_fin_two_matrix_unique_witness`, `gramAt_eq_one_of_orthogonalGroup`,
  `expectedGram_eq_one_of_orthogonalGroup`, `minEigenvalue_expectedGram_eq_one_of_orthogonalGroup`,
  `isStructureLaw_of_orthogonalGroup`, `isStructureLaw_one_kronecker_of_orthogonalGroup`.

## Source correspondence (`arXiv:2503.07687v1`, `main.tex`)

- Section 2.5 (`\label{sec:theory}`), Lemma 1 (`\label{lemma:assumptions}`, line 370); Appendix A.1
  (`\label{sec:rotations_appendix}`, lines 650–686), Lemma 2 (`\label{lemma:rotations}`, lines
  661–682); Appendix A.2.1, Lemma 3 (`\label{lemma:app:assumptions}`, lines 710, 715).
-/

public section

open MeasureTheory
open scoped Matrix Kronecker

namespace Papers.arxiv_2503_07687

/-! ### 1. Matrix-Atom Orthogonal Procrustes (`f_r(φ, O) = O * φ`) -/

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma orthogonal_l2_opNorm_le_one {P : ℕ} {O : Matrix (Fin P) (Fin P) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) : ‖O‖ ≤ 1 := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hO
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hO, sub_self]
  exact Matrix.PosSemidef.zero

private lemma trace_mul_le_nuclearNorm_of_orthogonal {P : ℕ}
    (C : Matrix (Fin P) (Fin P) ℝ) {O : Matrix (Fin P) (Fin P) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    (C * O).trace ≤ Matrix.nuclearNorm C :=
  (le_abs_self _).trans
    (Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (orthogonal_l2_opNorm_le_one hO))

private lemma mem_traceMaximizerSet_iff_trace_eq_of_orthogonal {P : ℕ}
    (C : Matrix (Fin P) (Fin P) ℝ) {O : Matrix (Fin P) (Fin P) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    O ∈ Matrix.traceMaximizerSet C ↔ (C * O).trace = Matrix.nuclearNorm C := by
  rw [Matrix.mem_traceMaximizerSet_iff]
  exact and_iff_right (orthogonal_l2_opNorm_le_one hO)

end L2OpHelpers

private lemma mul_transpose_mem_orthogonalGroup {P : ℕ} {U V : Matrix (Fin P) (Fin P) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, mul_eq_one_comm.mp hU]

section MatrixProcrustes

open scoped Matrix.Norms.Frobenius

private lemma frobenius_sub_orthogonal_mul_sq {P L : ℕ}
    (X φ : Matrix (Fin P) (Fin L) ℝ) {O : Matrix (Fin P) (Fin P) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    ‖X - O * φ‖ ^ 2 = ‖X‖ ^ 2 + ‖φ‖ ^ 2 - 2 * (φ * Xᵀ * O).trace := by
  simp_rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
  rw [Matrix.mem_orthogonalGroup_iff'] at hO
  have hO_term : φᵀ * Oᵀ * (O * φ) = φᵀ * φ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ O, hO, Matrix.one_mul]
  have hquad : (X - O * φ)ᵀ * (X - O * φ) = Xᵀ * X - Xᵀ * (O * φ) - φᵀ * Oᵀ * X + φᵀ * φ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hO_term]
    simp only [Matrix.mul_assoc]; abel
  have hcross₁ : (Xᵀ * (O * φ)).trace = (φ * Xᵀ * O).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hcross₂ : (φᵀ * Oᵀ * X).trace = (φ * Xᵀ * O).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hcross₁]
  rw [hquad, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcross₁, hcross₂]; ring

/-- Quadratic expansion for the matrix-atom Procrustes objective `O ↦ ∑ i, ‖X i - O * φ‖ ^ 2`
over `O ∈ Matrix.orthogonalGroup (Fin P) ℝ`. -/
theorem sum_frobenius_sub_orthogonal_mul_sq {m P L : ℕ}
    (X : Fin m → Matrix (Fin P) (Fin L) ℝ) (φ : Matrix (Fin P) (Fin L) ℝ)
    {O : Matrix (Fin P) (Fin P) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    ∑ i : Fin m, ‖X i - O * φ‖ ^ 2 =
      (∑ i : Fin m, ‖X i‖ ^ 2) + (m : ℝ) * ‖φ‖ ^ 2 -
        2 * (φ * (∑ i : Fin m, X i)ᵀ * O).trace := by
  have hterm : ∀ i : Fin m, ‖X i - O * φ‖ ^ 2 =
      ‖X i‖ ^ 2 + ‖φ‖ ^ 2 - 2 * (φ * (X i)ᵀ * O).trace :=
    fun i ↦ frobenius_sub_orthogonal_mul_sq (X i) φ hO
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum]
  congr 2
  rw [Matrix.transpose_sum, Matrix.mul_sum, Finset.sum_mul]

/-- Nuclear-norm lower bound for the matrix-atom Procrustes objective over
`Matrix.orthogonalGroup (Fin P) ℝ`. -/
theorem sum_frobenius_sub_orthogonal_mul_sq_ge {m P L : ℕ}
    (X : Fin m → Matrix (Fin P) (Fin L) ℝ) (φ : Matrix (Fin P) (Fin L) ℝ)
    {O : Matrix (Fin P) (Fin P) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    (∑ i : Fin m, ‖X i‖ ^ 2) + (m : ℝ) * ‖φ‖ ^ 2 -
        2 * Matrix.nuclearNorm (φ * (∑ i : Fin m, X i)ᵀ) ≤
      ∑ i : Fin m, ‖X i - O * φ‖ ^ 2 := by
  rw [sum_frobenius_sub_orthogonal_mul_sq X φ hO]
  linarith [trace_mul_le_nuclearNorm_of_orthogonal (φ * (∑ i : Fin m, X i)ᵀ) hO]

/-- An orthogonal matrix `O` attains the Procrustes minimum of `∑ i, ‖X i - O * φ‖ ^ 2` if and
only if `O ∈ Matrix.traceMaximizerSet (φ * (∑ i, X i)ᵀ)`. -/
theorem sum_frobenius_sub_orthogonal_mul_sq_eq_iff_mem_traceMaximizerSet {m P L : ℕ}
    (X : Fin m → Matrix (Fin P) (Fin L) ℝ) (φ : Matrix (Fin P) (Fin L) ℝ)
    {O : Matrix (Fin P) (Fin P) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    ∑ i : Fin m, ‖X i - O * φ‖ ^ 2 =
        (∑ i : Fin m, ‖X i‖ ^ 2) + (m : ℝ) * ‖φ‖ ^ 2 -
          2 * Matrix.nuclearNorm (φ * (∑ i : Fin m, X i)ᵀ) ↔
      O ∈ Matrix.traceMaximizerSet (φ * (∑ i : Fin m, X i)ᵀ) := by
  rw [sum_frobenius_sub_orthogonal_mul_sq X φ hO,
    mem_traceMaximizerSet_iff_trace_eq_of_orthogonal _ hO]
  constructor <;> intro h <;> linarith

/-- **Lemma 2 (`lemma:rotations`, matrix-atom form)**: if `(m : ℝ)⁻¹ • (φ * (∑ i, X i)ᵀ)` has real
SVD `U * Matrix.diagonal σ * Vᵀ`, then `V * Uᵀ` is orthogonal and minimizes
`O' ↦ ∑ i, ‖X i - O' * φ‖ ^ 2` over `Matrix.orthogonalGroup (Fin P) ℝ`. -/
theorem lemma_rotations_matrix_of_svd {m P L : ℕ} (hm : 0 < m)
    (φ : Matrix (Fin P) (Fin L) ℝ) (X : Fin m → Matrix (Fin P) (Fin L) ℝ)
    {U V : Matrix (Fin P) (Fin P) ℝ} {σ : Fin P → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ p, 0 ≤ σ p)
    (hSVD : (m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ) = U * Matrix.diagonal σ * Vᵀ) :
    V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ ∧
      IsLeast ((fun O' : Matrix (Fin P) (Fin P) ℝ ↦ ∑ i : Fin m, ‖X i - O' * φ‖ ^ 2) ''
        (Matrix.orthogonalGroup (Fin P) ℝ : Set (Matrix (Fin P) (Fin P) ℝ)))
        (∑ i : Fin m, ‖X i - (V * Uᵀ) * φ‖ ^ 2) ∧
      ∀ O' ∈ Matrix.orthogonalGroup (Fin P) ℝ,
        ∑ i : Fin m, ‖X i - (V * Uᵀ) * φ‖ ^ 2 ≤ ∑ i : Fin m, ‖X i - O' * φ‖ ^ 2 := by
  have hVU_orth := mul_transpose_mem_orthogonalGroup hU hV
  have hmax : V * Uᵀ ∈ Matrix.traceMaximizerSet (φ * (∑ i : Fin m, X i)ᵀ) := by
    rw [← Matrix.traceMaximizerSet_smul_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))]
    exact Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hSVD
  have hval :=
    (sum_frobenius_sub_orthogonal_mul_sq_eq_iff_mem_traceMaximizerSet X φ hVU_orth).mpr hmax
  have hle : ∀ O' ∈ Matrix.orthogonalGroup (Fin P) ℝ,
      ∑ i : Fin m, ‖X i - (V * Uᵀ) * φ‖ ^ 2 ≤ ∑ i : Fin m, ‖X i - O' * φ‖ ^ 2 := fun O' hO' ↦
    hval ▸ sum_frobenius_sub_orthogonal_mul_sq_ge X φ hO'
  refine ⟨hVU_orth, ⟨⟨V * Uᵀ, hVU_orth, rfl⟩, ?_⟩, hle⟩
  rintro _ ⟨O', hO', rfl⟩
  exact hle O' hO'

/-- Existence of an SVD orthogonal Procrustes minimizer for matrix atoms via
`Matrix.exists_real_svd`. -/
theorem exists_procrustes_matrix_minimizer {m P L : ℕ} (hm : 0 < m)
    (φ : Matrix (Fin P) (Fin L) ℝ) (X : Fin m → Matrix (Fin P) (Fin L) ℝ) :
    ∃ (U V : Matrix (Fin P) (Fin P) ℝ) (σ : Fin P → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ p, 0 ≤ σ p) ∧
      (m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ) = U * Matrix.diagonal σ * Vᵀ ∧
      V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ ∧
      IsLeast ((fun O' : Matrix (Fin P) (Fin P) ℝ ↦ ∑ i : Fin m, ‖X i - O' * φ‖ ^ 2) ''
        (Matrix.orthogonalGroup (Fin P) ℝ : Set (Matrix (Fin P) (Fin P) ℝ)))
        (∑ i : Fin m, ‖X i - (V * Uᵀ) * φ‖ ^ 2) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ :=
    Matrix.exists_real_svd ((m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ))
  obtain ⟨hVU_orth, hleast, _⟩ := lemma_rotations_matrix_of_svd hm φ X hU hV hσ hSVD
  exact ⟨U, V, σ, hU, hV, hσ, hSVD, hVU_orth, hleast⟩

/-- **Uniqueness of the matrix-atom Procrustes minimizer** when the cross-moment matrix
`C = (m : ℝ)⁻¹ • (φ * (∑ i, X i)ᵀ)` is invertible (`C.det ≠ 0`). -/
theorem procrustes_matrix_unique_of_det_ne_zero {m P L : ℕ} (hm : 0 < m)
    (φ : Matrix (Fin P) (Fin L) ℝ) (X : Fin m → Matrix (Fin P) (Fin L) ℝ)
    {U V : Matrix (Fin P) (Fin P) ℝ} {σ : Fin P → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ p, 0 ≤ σ p)
    (hSVD : (m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ) = U * Matrix.diagonal σ * Vᵀ)
    (hdet : ((m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ)).det ≠ 0)
    {O' : Matrix (Fin P) (Fin P) ℝ} (hO' : O' ∈ Matrix.orthogonalGroup (Fin P) ℝ)
    (hmin : ∑ i : Fin m, ‖X i - O' * φ‖ ^ 2 ≤ ∑ i : Fin m, ‖X i - (V * Uᵀ) * φ‖ ^ 2) :
    O' = V * Uᵀ := by
  obtain ⟨hVU_orth, _, hle⟩ := lemma_rotations_matrix_of_svd hm φ X hU hV hσ hSVD
  have heq := le_antisymm hmin (hle O' hO')
  have hpos : 0 < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  have hVU_max : V * Uᵀ ∈ Matrix.traceMaximizerSet (φ * (∑ i : Fin m, X i)ᵀ) := by
    rw [← Matrix.traceMaximizerSet_smul_of_pos hpos]
    exact Matrix.mul_transpose_mem_traceMaximizerSet_of_svd hU hV hσ hSVD
  have hval :=
    (sum_frobenius_sub_orthogonal_mul_sq_eq_iff_mem_traceMaximizerSet X φ hVU_orth).mpr hVU_max
  have hO'_max : O' ∈ Matrix.traceMaximizerSet ((m : ℝ)⁻¹ • (φ * (∑ i : Fin m, X i)ᵀ)) := by
    rw [Matrix.traceMaximizerSet_smul_of_pos hpos,
      ← sum_frobenius_sub_orthogonal_mul_sq_eq_iff_mem_traceMaximizerSet X φ hO', heq, hval]
  rw [Matrix.traceMaximizerSet_eq_singleton_of_svd_of_det_ne_zero hU hV hσ hSVD hdet,
    Set.mem_singleton_iff] at hO'_max
  exact hO'_max

end MatrixProcrustes

/-! ### 2. Vector-Atom Orthogonal Procrustes (`L = 1`, Lemma 2) -/

section VectorProcrustes

private def vecToCol {P : ℕ} (v : EuclideanSpace ℝ (Fin P)) : Matrix (Fin P) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ v p

private lemma vecToCol_sub {P : ℕ} (u v : EuclideanSpace ℝ (Fin P)) :
    vecToCol (u - v) = vecToCol u - vecToCol v := by ext p j; rfl

private lemma vecToCol_toEuclideanLin {P : ℕ} (O : Matrix (Fin P) (Fin P) ℝ)
    (φ : EuclideanSpace ℝ (Fin P)) :
    vecToCol (O.toEuclideanLin φ) = O * vecToCol φ := by
  ext p j; change (O *ᵥ φ.ofLp) p = ∑ q : Fin P, O p q * φ q; simp [Matrix.mulVec, dotProduct]

private lemma sum_vecToCol {m P : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin P)) :
    ∑ i : Fin m, vecToCol (X i) = Matrix.of fun q (_ : Fin 1) ↦ ∑ i : Fin m, X i q := by
  ext q j; simp [vecToCol, Matrix.sum_apply]

section VecFrobeniusBridge

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_vecToCol {P : ℕ} (v : EuclideanSpace ℝ (Fin P)) :
    ‖vecToCol v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, EuclideanSpace.norm_sq_eq]
  simp [Matrix.trace, Matrix.mul_apply, vecToCol, Real.norm_eq_abs, sq]

private lemma sum_norm_sub_eq_sum_frobenius {m P : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin P)) (φ : EuclideanSpace ℝ (Fin P))
    (O : Matrix (Fin P) (Fin P) ℝ) :
    ∑ i : Fin m, ‖X i - O.toEuclideanLin φ‖ ^ 2 =
      ∑ i : Fin m, ‖vecToCol (X i) - O * vecToCol φ‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← frobenius_norm_sq_vecToCol, vecToCol_sub, vecToCol_toEuclideanLin]

private lemma sum_norm_sq_eq_sum_frobenius {m P : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin P)) :
    ∑ i : Fin m, ‖X i‖ ^ 2 = ∑ i : Fin m, ‖vecToCol (X i)‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ (frobenius_norm_sq_vecToCol (X i)).symm

end VecFrobeniusBridge

/-- Quadratic expansion for the vector-atom Procrustes objective
`O ↦ ∑ i, ‖X i - O.toEuclideanLin φ‖ ^ 2`. -/
theorem sum_norm_sub_orthogonal_toEuclideanLin_sq {m P : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin P)) (φ : EuclideanSpace ℝ (Fin P))
    {O : Matrix (Fin P) (Fin P) ℝ} (hO : O ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    ∑ i : Fin m, ‖X i - O.toEuclideanLin φ‖ ^ 2 =
      (∑ i : Fin m, ‖X i‖ ^ 2) + (m : ℝ) * ‖φ‖ ^ 2 -
        2 * ((Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
          (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin m, X i q))ᵀ) * O).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [sum_norm_sub_eq_sum_frobenius, sum_frobenius_sub_orthogonal_mul_sq _ _ hO,
    ← sum_norm_sq_eq_sum_frobenius, frobenius_norm_sq_vecToCol, sum_vecToCol]
  rfl

/-- **Lemma 2 (`lemma:rotations`, vector form `L = 1`)**: if
`(m : ℝ)⁻¹ • (Matrix.of (fun p _ ↦ φ p) * (Matrix.of (fun q _ ↦ ∑ i, X i q))ᵀ)` has real SVD
`U * Matrix.diagonal σ * Vᵀ`, then `V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ` minimizes
`O' ↦ ∑ i, ‖X i - O'.toEuclideanLin φ‖ ^ 2` over `Matrix.orthogonalGroup (Fin P) ℝ`. -/
theorem lemma_rotations {m P : ℕ} (hm : 0 < m)
    (φ : EuclideanSpace ℝ (Fin P)) (X : Fin m → EuclideanSpace ℝ (Fin P))
    {U V : Matrix (Fin P) (Fin P) ℝ} {σ : Fin P → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ p, 0 ≤ σ p)
    (hSVD : (m : ℝ)⁻¹ • (Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
      (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin m, X i q))ᵀ) = U * Matrix.diagonal σ * Vᵀ) :
    V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ ∧
      IsLeast ((fun O' : Matrix (Fin P) (Fin P) ℝ ↦
        ∑ i : Fin m, ‖X i - O'.toEuclideanLin φ‖ ^ 2) ''
        (Matrix.orthogonalGroup (Fin P) ℝ : Set (Matrix (Fin P) (Fin P) ℝ)))
        (∑ i : Fin m, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2) ∧
      ∀ O' ∈ Matrix.orthogonalGroup (Fin P) ℝ,
        ∑ i : Fin m, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2 ≤
          ∑ i : Fin m, ‖X i - O'.toEuclideanLin φ‖ ^ 2 := by
  have hSVD' : (m : ℝ)⁻¹ • (vecToCol φ * (∑ i : Fin m, vecToCol (X i))ᵀ) =
      U * Matrix.diagonal σ * Vᵀ := by rwa [sum_vecToCol]
  open scoped Matrix.Norms.Frobenius in
  simpa only [← sum_norm_sub_eq_sum_frobenius] using
    lemma_rotations_matrix_of_svd hm (vecToCol φ) (fun i ↦ vecToCol (X i)) hU hV hσ hSVD'

/-- Existence of an SVD orthogonal Procrustes minimizer for vector atoms via
`Matrix.exists_real_svd`. -/
theorem exists_procrustes_vec_minimizer {m P : ℕ} (hm : 0 < m)
    (φ : EuclideanSpace ℝ (Fin P)) (X : Fin m → EuclideanSpace ℝ (Fin P)) :
    ∃ (U V : Matrix (Fin P) (Fin P) ℝ) (σ : Fin P → ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ p, 0 ≤ σ p) ∧
      (m : ℝ)⁻¹ • (Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
        (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin m, X i q))ᵀ) =
          U * Matrix.diagonal σ * Vᵀ ∧
      V * Uᵀ ∈ Matrix.orthogonalGroup (Fin P) ℝ ∧
      IsLeast ((fun O' : Matrix (Fin P) (Fin P) ℝ ↦
        ∑ i : Fin m, ‖X i - O'.toEuclideanLin φ‖ ^ 2) ''
        (Matrix.orthogonalGroup (Fin P) ℝ : Set (Matrix (Fin P) (Fin P) ℝ)))
        (∑ i : Fin m, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hSVD⟩ := Matrix.exists_real_svd
    ((m : ℝ)⁻¹ • (Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
      (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin m, X i q))ᵀ))
  obtain ⟨hVU_orth, hleast, _⟩ := lemma_rotations hm φ X hU hV hσ hSVD
  exact ⟨U, V, σ, hU, hV, hσ, hSVD, hVU_orth, hleast⟩

end VectorProcrustes

/-! ### 3. Explicit `Fin 2` Non-Vacuity and Uniqueness Witnesses -/

section Witnesses

/-- **Vector Procrustes non-vacuity witness on `Fin 2`**: on `φ = ![1, 0]` and rotated data
`X 0 = ![0, 1]`, the SVD factor `O = V * Uᵀ = !![0, -1; 1, 0]` is orthogonal, achieves zero
reconstruction error, and strictly beats `1` and `-1`. -/
theorem rotations_fin_two_vec_witness :
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let σ : Fin 2 → ℝ := ![1, 0]
    Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ p, 0 ≤ σ p) ∧
      (1 : ℝ)⁻¹ • (Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
        (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin 1, X i q))ᵀ) =
          U * Matrix.diagonal σ * Vᵀ ∧
      V * Uᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ∑ i : Fin 1, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2 = 0 ∧
      ∑ i : Fin 1, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2 <
        ∑ i : Fin 1, ‖X i - (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ‖ ^ 2 ∧
      ∑ i : Fin 1, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2 <
        ∑ i : Fin 1, ‖X i - (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ‖ ^ 2 := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let σ : Fin 2 → ℝ := ![1, 0]
  have hU : Uᵀ * U = 1 := by simp [U]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : ∀ p, 0 ≤ σ p := fun p ↦ by fin_cases p <;> norm_num [σ]
  have hSVD : (1 : ℝ)⁻¹ • (Matrix.of (fun p (_ : Fin 1) ↦ φ p) *
      (Matrix.of (fun q (_ : Fin 1) ↦ ∑ i : Fin 1, X i q))ᵀ) = U * Matrix.diagonal σ * Vᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [φ, X, U, V, σ, Matrix.mul_apply, Fin.sum_univ_two]
  have horth := (lemma_rotations Nat.one_pos φ X hU hV hσ (by simpa using hSVD)).1
  have hVU_eval : (V * Uᵀ).toEuclideanLin φ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [U, V, φ, Matrix.toLpLin_apply]
  have h1_eval : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ = WithLp.toLp 2 ![1, 0] := by
    simp [φ]
  have hm1_eval : (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ = WithLp.toLp 2 ![-1, 0] := by
    ext i; fin_cases i <;> simp [φ]
  have h0 : ∑ i : Fin 1, ‖X i - (V * Uᵀ).toEuclideanLin φ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_one, hVU_eval]; simp [X]
  have h1 : ∑ i : Fin 1, ‖X i - (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_one, h1_eval, EuclideanSpace.norm_sq_eq]
    simp [X, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
  have hm1 : ∑ i : Fin 1, ‖X i - (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin φ‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_one, hm1_eval, EuclideanSpace.norm_sq_eq]
    simp [X, Fin.sum_univ_two, Real.norm_eq_abs]; norm_num
  exact ⟨hU, hV, hσ, hSVD, horth, h0, by rw [h0, h1]; norm_num, by rw [h0, hm1]; norm_num⟩

/-- **Vector Procrustes non-uniqueness witness on `Fin 2`**: when `P ≥ 2`, the rank-1
cross-moment matrix is singular and orthogonal minimizers are not unique (`O₁ = !![0, -1; 1, 0]`
and `O₂ = !![0, 1; 1, 0]` both achieve zero error on `φ = ![1, 0]`, `X 0 = ![0, 1]`). -/
theorem procrustes_vec_nonunique_fin_two :
    let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let O₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let O₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    O₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      O₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ∑ i : Fin 1, ‖X i - O₁.toEuclideanLin φ‖ ^ 2 = 0 ∧
      ∑ i : Fin 1, ‖X i - O₂.toEuclideanLin φ‖ ^ 2 = 0 ∧
      O₁ ≠ O₂ := by
  dsimp only
  let φ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 1]
  let O₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let O₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hO₁ : O₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [O₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hO₂ : O₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [O₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hO₁_eval : O₁.toEuclideanLin φ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [O₁, φ, Matrix.toLpLin_apply]
  have hO₂_eval : O₂.toEuclideanLin φ = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [O₂, φ, Matrix.toLpLin_apply]
  have h0₁ : ∑ i : Fin 1, ‖X i - O₁.toEuclideanLin φ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_one, hO₁_eval]; simp [X]
  have h0₂ : ∑ i : Fin 1, ‖X i - O₂.toEuclideanLin φ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_one, hO₂_eval]; simp [X]
  have hne : O₁ ≠ O₂ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [O₁, O₂] at h01
  exact ⟨hO₁, hO₂, h0₁, h0₂, hne⟩

open scoped Matrix.Norms.Frobenius in
/-- **Matrix-atom Procrustes non-vacuity and `C.det ≠ 0` uniqueness witness on `Fin 2`**: for
`φ = 1` and `X 0 = !![0, -1; 1, 0]`, `C` is invertible (`C.det = 1`), `O = !![0, -1; 1, 0]`
achieves error `0` (strictly beating `1` and `-1`), and every orthogonal minimizer equals `O`. -/
theorem rotations_fin_two_matrix_unique_witness :
    let φ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, -1; 1, 0]
    let O : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    ((1 : ℝ)⁻¹ • (φ * (∑ i : Fin 1, X i)ᵀ)).det ≠ 0 ∧
      O ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      ∑ i : Fin 1, ‖X i - O * φ‖ ^ 2 = 0 ∧
      ∑ i : Fin 1, ‖X i - O * φ‖ ^ 2 <
        ∑ i : Fin 1, ‖X i - (1 : Matrix (Fin 2) (Fin 2) ℝ) * φ‖ ^ 2 ∧
      ∑ i : Fin 1, ‖X i - O * φ‖ ^ 2 <
        ∑ i : Fin 1, ‖X i - (-1 : Matrix (Fin 2) (Fin 2) ℝ) * φ‖ ^ 2 ∧
      ∀ O' ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        ∑ i : Fin 1, ‖X i - O' * φ‖ ^ 2 ≤ 0 → O' = O := by
  dsimp only
  let φ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![0, -1; 1, 0]
  let O : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := O
  let σ : Fin 2 → ℝ := ![1, 1]
  have hVU : V * Uᵀ = O := by simp [U, V]
  have hU : Uᵀ * U = 1 := by simp [U]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, O, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ : ∀ p, 0 ≤ σ p := fun p ↦ by fin_cases p <;> norm_num [σ]
  have hdiag : Matrix.diagonal σ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hSVD : ((1 : ℕ) : ℝ)⁻¹ • (φ * (∑ i : Fin 1, X i)ᵀ) = U * Matrix.diagonal σ * Vᵀ := by
    rw [hdiag, Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hdet : ((1 : ℝ)⁻¹ • (φ * (∑ i : Fin 1, X i)ᵀ)).det ≠ 0 := by
    rw [inv_one, one_smul, Fin.sum_univ_one, Matrix.one_mul, Matrix.det_transpose,
      Matrix.det_fin_two]
    norm_num [X]
  have horth : O ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [← hVU]; exact (lemma_rotations_matrix_of_svd Nat.one_pos φ X hU hV hσ hSVD).1
  have h0 : ∑ i : Fin 1, ‖X i - O * φ‖ ^ 2 = 0 := by
    rw [Fin.sum_univ_one]; change ‖O - O * 1‖ ^ 2 = 0; simp
  have h1 : ∑ i : Fin 1, ‖X i - (1 : Matrix (Fin 2) (Fin 2) ℝ) * φ‖ ^ 2 = 4 := by
    rw [Fin.sum_univ_one, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, X, φ]; norm_num
  have hm1 : ∑ i : Fin 1, ‖X i - (-1 : Matrix (Fin 2) (Fin 2) ℝ) * φ‖ ^ 2 = 4 := by
    rw [Fin.sum_univ_one, Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, X, φ]; norm_num
  refine ⟨hdet, horth, h0, by rw [h0, h1]; norm_num, by rw [h0, hm1]; norm_num, ?_⟩
  intro O' hO' hle
  exact (procrustes_matrix_unique_of_det_ne_zero Nat.one_pos φ X hU hV hσ hSVD
    (by simpa using hdet) hO' (by rw [hVU]; exact hle.trans_eq h0.symm)).trans hVU

end Witnesses

/-! ### 4. Structural Hypothesis for Orthogonal Transformations (Lemma 1 & Lemma 3) -/

section StructureLawRotations

/-- For an orthogonal operator family `LOp a ∈ Matrix.orthogonalGroup ι ℝ`, `gramAt LOp a = 1`. -/
theorem gramAt_eq_one_of_orthogonalGroup {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    (LOp : Θ → Matrix ι ι ℝ) (hLOp : ∀ a, LOp a ∈ Matrix.orthogonalGroup ι ℝ) (a : Θ) :
    gramAt LOp a = 1 := by
  have h := hLOp a; rw [Matrix.mem_orthogonalGroup_iff'] at h; rwa [gramAt_def]

/-- Under a probability measure `μ` and an orthogonal operator family `LOp`,
`expectedGram μ LOp = 1`. -/
theorem expectedGram_eq_one_of_orthogonalGroup {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    [DecidableEq ι] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (LOp : Θ → Matrix ι ι ℝ) (hLOp : ∀ a, LOp a ∈ Matrix.orthogonalGroup ι ℝ) :
    expectedGram μ LOp = 1 := by
  ext i j; rw [expectedGram_apply]
  have hconst : (fun a ↦ gramAt LOp a i j) = fun _ ↦ (1 : Matrix ι ι ℝ) i j := by
    funext a; rw [gramAt_eq_one_of_orthogonalGroup LOp hLOp a]
  rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- For an orthogonal operator family `LOp` under a probability measure `μ`, the minimum eigenvalue
of `expectedGram μ LOp` is `1`. -/
theorem minEigenvalue_expectedGram_eq_one_of_orthogonalGroup {Θ ι : Type*} [MeasurableSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (LOp : Θ → Matrix ι ι ℝ) (hLOp : ∀ a, LOp a ∈ Matrix.orthogonalGroup ι ℝ)
    (hH : (expectedGram μ LOp).IsHermitian) :
    hH.minEigenvalue = 1 :=
  (hH.minEigenvalue_congr (expectedGram_eq_one_of_orthogonalGroup μ LOp hLOp)
    Matrix.isHermitian_one).trans Matrix.IsHermitian.minEigenvalue_one

/-- **Lemma 1 & Lemma 3 (rotation case, general operator family)**: if `μ` is a probability measure
and `LOp a ∈ Matrix.orthogonalGroup ι ℝ` for all `a : Θ`, then `gramAt LOp a = 1`,
`expectedGram μ LOp = 1`, `(expectedGram_isHermitian μ LOp).minEigenvalue = 1`, and
`IsStructureLaw μ LOp` holds unconditionally. -/
theorem isStructureLaw_of_orthogonalGroup {Θ ι : Type*} [MeasurableSpace Θ] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (LOp : Θ → Matrix ι ι ℝ) (hLOp : ∀ a, LOp a ∈ Matrix.orthogonalGroup ι ℝ) :
    (∀ a, gramAt LOp a = 1) ∧ expectedGram μ LOp = 1 ∧
      (expectedGram_isHermitian μ LOp).minEigenvalue = 1 ∧
      IsStructureLaw μ LOp := by
  have hgram := gramAt_eq_one_of_orthogonalGroup LOp hLOp
  have hexp := expectedGram_eq_one_of_orthogonalGroup μ LOp hLOp
  have hint : ∀ i j : ι, Integrable (fun a ↦ gramAt LOp a i j) μ := fun i j ↦ by
    have hc : (fun a ↦ gramAt LOp a i j) = fun _ ↦ (1 : Matrix ι ι ℝ) i j := by
      funext a; rw [hgram a]
    rw [hc]; exact integrable_const _
  refine ⟨hgram, hexp, minEigenvalue_expectedGram_eq_one_of_orthogonalGroup μ LOp hLOp _,
    isStructureLaw_iff.mpr ⟨inferInstance, hint, by rw [hexp]; exact Matrix.PosDef.one⟩⟩

/-- **Lemma 1 & Lemma 3 (rotation case via `(1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a`)**:
for `0 < L`, `0 < P`, a probability measure `μ`, and `OMap a ∈ Matrix.orthogonalGroup (Fin P) ℝ`,
the lifted spatial operator family `a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a` satisfies
`IsStructureLaw`, with `expectedGram = 1` and `minEigenvalue = 1`. -/
theorem isStructureLaw_one_kronecker_of_orthogonalGroup {Θ : Type*} [MeasurableSpace Θ]
    {L P : ℕ} (hL : 0 < L) (hP : 0 < P) (μ : Measure Θ) [IsProbabilityMeasure μ]
    (OMap : Θ → Matrix (Fin P) (Fin P) ℝ)
    (hOMap : ∀ a, OMap a ∈ Matrix.orthogonalGroup (Fin P) ℝ) :
    IsStructureLaw μ (fun a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a) ∧
      expectedGram μ (fun a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a) = 1 ∧
      @Matrix.IsHermitian.minEigenvalue _ _ _ _ _ ⟨(⟨0, hL⟩, ⟨0, hP⟩)⟩
        (expectedGram μ fun a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a)
        (expectedGram_isHermitian μ fun a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a) = 1 := by
  have : Nonempty (Fin L × Fin P) := ⟨(⟨0, hL⟩, ⟨0, hP⟩)⟩
  obtain ⟨_, hexp, hmin, hlaw⟩ := isStructureLaw_of_orthogonalGroup μ
    (fun a ↦ (1 : Matrix (Fin L) (Fin L) ℝ) ⊗ₖ OMap a)
    fun a ↦ Matrix.kronecker_mem_unitary (Submonoid.one_mem _) (hOMap a)
  exact ⟨hlaw, hexp, hmin⟩

end StructureLawRotations

end Papers.arxiv_2503_07687
