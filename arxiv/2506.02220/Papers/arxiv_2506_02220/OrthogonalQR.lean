module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2506_02220.Model
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
import TauCeti.LinearAlgebra.Matrix.Cholesky.Jacobian

/-!
# Stiefel Manifold, Gram-Schmidt QR Factorization, and Cholesky Stability

This module formalizes the Gram-Schmidt QR factorization $\Phi(M) = (Q, R)$ into the Stiefel
manifold `Matrix.stiefelMatrixSet (Fin n) (Fin k)` (characterized via
`Matrix.mem_stiefelMatrixSet_iff` and `Matrix.isOrthonormalCols_iff`) and the group $G_U^+$ of
upper-triangular matrices with positive diagonal entries, the factorization of
left-$O(n)$-invariant matrix distributions (Proposition 2.3), and the local Lipschitz stability of
the right Cholesky factor around a positive-definite matrix.

## Main declarations

- **Upper-triangular group & right Cholesky**: `upperTriangularPosDiagSet`, `rightCholesky`,
  `rightCholesky_mem_upperTriangularPosDiagSet`, `transpose_rightCholesky_mul_rightCholesky`,
  `rightCholesky_unique`.
- **Gram-Schmidt QR factorization**: `gramSchmidtR`, `gramSchmidtQ`, `gramSchmidt_mul`,
  `gramSchmidtQ_mem_stiefelSet`, `gramSchmidtR_mem_upperTriangularPosDiagSet`,
  `gramSchmidt_unique`, `gramSchmidtQ_orthogonal_mul`, `gramSchmidtR_orthogonal_mul`,
  `measurable_gramSchmidtR`, `measurable_gramSchmidtQ`.
- **Haar & uniform Stiefel measures**: `firstColsMatrix`, `orthogonalHaarMeasure`,
  `uniformStiefelMeasure`, `exists_orthogonalGroup_mul_firstColsMatrix_eq`,
  `map_mul_right_orthogonalHaarMeasure_stiefel`, `map_gramSchmidtQ_of_orthogonal_invariant`,
  `indepFun_gramSchmidt_of_orthogonal_invariant`.
- **Cholesky perturbation stability**: `rightCholesky_local_lipschitz`.

## Source correspondence

- `main.tex` (Section 1.1, line 73): `gramSchmidtQ`, `gramSchmidtR`,
  `gramSchmidt_mul`, `gramSchmidt_unique`.
- `main.tex` (Proposition 2.3, lines 288-296): `Matrix.stiefelMatrixSet`,
  `upperTriangularPosDiagSet`, `firstColsMatrix`, `orthogonalHaarMeasure`, `uniformStiefelMeasure`,
  `exists_orthogonalGroup_mul_firstColsMatrix_eq`, `map_mul_right_orthogonalHaarMeasure_stiefel`,
  `map_gramSchmidtQ_of_orthogonal_invariant`, `indepFun_gramSchmidt_of_orthogonal_invariant`.
- `main.tex` (Section 4.1, lines 549-568):
  `rightCholesky_local_lipschitz`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2506_02220

/-!
### Stiefel Manifold, Upper-Triangular Matrices, and Right Cholesky Factor

The Stiefel manifold $O(n, k)$ is represented via `Matrix.stiefelMatrixSet (Fin n) (Fin k)`
(characterized by `Matrix.mem_stiefelMatrixSet_iff` and `Matrix.isOrthonormalCols_iff`).
-/

/-- The group `G_U^+` of `k × k` upper-triangular real matrices with strictly positive diagonal
entries. -/
def upperTriangularPosDiagSet (k : ℕ) : Set (Matrix (Fin k) (Fin k) ℝ) :=
  {R : Matrix (Fin k) (Fin k) ℝ |
    (∀ i j : Fin k, j < i → R i j = 0) ∧ (∀ i : Fin k, 0 < R i i)}

/-- Unfolding lemma for `upperTriangularPosDiagSet`. -/
theorem upperTriangularPosDiagSet_def (k : ℕ) :
    upperTriangularPosDiagSet k =
      {R : Matrix (Fin k) (Fin k) ℝ |
        (∀ i j : Fin k, j < i → R i j = 0) ∧ (∀ i : Fin k, 0 < R i i)} := by
  rw [upperTriangularPosDiagSet]

/-- Membership characterization for `upperTriangularPosDiagSet`. -/
@[simp]
theorem mem_upperTriangularPosDiagSet_iff {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ} :
    R ∈ upperTriangularPosDiagSet k ↔
      (∀ i j : Fin k, j < i → R i j = 0) ∧ (∀ i : Fin k, 0 < R i i) := by
  rw [upperTriangularPosDiagSet_def]
  rfl

/-- The identity matrix belongs to `upperTriangularPosDiagSet k`. -/
theorem one_mem_upperTriangularPosDiagSet (k : ℕ) :
    (1 : Matrix (Fin k) (Fin k) ℝ) ∈ upperTriangularPosDiagSet k := by
  refine mem_upperTriangularPosDiagSet_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · exact Matrix.one_apply_ne (ne_of_gt hji)
  · simp

/-- `upperTriangularPosDiagSet k` is closed under matrix multiplication. -/
theorem mul_mem_upperTriangularPosDiagSet {k : ℕ} {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ}
    (hR₁ : R₁ ∈ upperTriangularPosDiagSet k) (hR₂ : R₂ ∈ upperTriangularPosDiagSet k) :
    R₁ * R₂ ∈ upperTriangularPosDiagSet k := by
  obtain ⟨hup₁, hpos₁⟩ := mem_upperTriangularPosDiagSet_iff.mp hR₁
  obtain ⟨hup₂, hpos₂⟩ := mem_upperTriangularPosDiagSet_iff.mp hR₂
  refine mem_upperTriangularPosDiagSet_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases lt_or_ge m i with hmi | him
    · rw [hup₁ i m hmi, zero_mul]
    · rw [hup₂ m j (lt_of_lt_of_le hji him), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_pos (hpos₁ i) (hpos₂ i)
    · intro m _ hmi
      rcases lt_or_ge m i with hlt | hgt
      · rw [hup₁ i m hlt, zero_mul]
      · rw [hup₂ m i (lt_of_le_of_ne hgt (Ne.symm hmi)), mul_zero]
    · simp

/-- Every matrix in `upperTriangularPosDiagSet k` has strictly positive determinant. -/
theorem det_pos_of_mem_upperTriangularPosDiagSet {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R ∈ upperTriangularPosDiagSet k) :
    0 < R.det := by
  obtain ⟨hup, hpos⟩ := mem_upperTriangularPosDiagSet_iff.mp hR
  have hlt : Rᵀ.IsLowerTriangular := fun i j hij ↦ hup j i hij
  rw [← Matrix.det_transpose, Matrix.det_of_isLowerTriangular Rᵀ hlt]
  exact Finset.prod_pos fun i _ ↦ hpos i

/-- Every matrix in `upperTriangularPosDiagSet k` is a unit (invertible). -/
theorem isUnit_of_mem_upperTriangularPosDiagSet {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R ∈ upperTriangularPosDiagSet k) :
    IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (det_pos_of_mem_upperTriangularPosDiagSet hR).ne'

/-- The inverse of a matrix in `upperTriangularPosDiagSet k` also lies in
`upperTriangularPosDiagSet k`. -/
theorem inv_mem_upperTriangularPosDiagSet {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : R ∈ upperTriangularPosDiagSet k) :
    R⁻¹ ∈ upperTriangularPosDiagSet k := by
  obtain ⟨hup, hpos⟩ := mem_upperTriangularPosDiagSet_iff.mp hR
  have hunit : IsUnit R := isUnit_of_mem_upperTriangularPosDiagSet hR
  have hmul : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hup_inv : ∀ i j : Fin k, j < i → R⁻¹ i j = 0 := by
    intro i j hji
    have hstrong : ∀ d : ℕ, ∀ a b : Fin k, b < a → k - 1 - a.1 = d → R⁻¹ a b = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a b hba hd
        have hrow : (R * R⁻¹) a b = 0 := by
          rw [hmul]
          exact Matrix.one_apply_ne (ne_of_gt hba)
        rw [Matrix.mul_apply, Finset.sum_eq_single a] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hpos a).ne'
        · intro m _ hma
          rcases lt_or_ge m a with hlt | hgt
          · rw [hup a m hlt, zero_mul]
          · have ham : a < m := lt_of_le_of_ne hgt (Ne.symm hma)
            have hbm : b < m := lt_trans hba ham
            have hdm : k - 1 - m.1 < d := by omega
            rw [ih (k - 1 - m.1) hdm m b hbm rfl, mul_zero]
        · simp
    exact hstrong (k - 1 - i.1) i j hji rfl
  refine mem_upperTriangularPosDiagSet_iff.mpr ⟨hup_inv, fun i ↦ ?_⟩
  have hdiag : (R * R⁻¹) i i = 1 := by
    rw [hmul]
    simp
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdiag
  · have hpos_prod : 0 < R i i * R⁻¹ i i := by linarith
    exact pos_of_mul_pos_right hpos_prod (hpos i).le
  · intro m _ hmi
    rcases lt_or_ge m i with hlt | hgt
    · rw [hup i m hlt, zero_mul]
    · rw [hup_inv m i (lt_of_le_of_ne hgt (Ne.symm hmi)), mul_zero]
  · simp

/-- Any orthogonal matrix in `upperTriangularPosDiagSet k` equals the identity matrix `1`. -/
private theorem eq_one_of_mem_upperTriangularPosDiagSet_of_transpose_mul_self {k : ℕ}
    {U : Matrix (Fin k) (Fin k) ℝ} (hU : U ∈ upperTriangularPosDiagSet k)
    (horth : Uᵀ * U = 1) :
    U = 1 := by
  obtain ⟨hup, hpos⟩ := mem_upperTriangularPosDiagSet_iff.mp hU
  have hcol : ∀ m : ℕ, ∀ j : Fin k, j.1 = m →
      (∀ i : Fin k, i < j → U i j = 0) ∧ U j j = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj
      have habove : ∀ i : Fin k, i < j → U i j = 0 := by
        intro i hij
        have hdot : (Uᵀ * U) i j = 0 := by
          rw [horth]
          exact Matrix.one_apply_ne (ne_of_lt hij)
        rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdot
        · simp only [Matrix.transpose_apply] at hdot
          exact (mul_eq_zero.mp hdot).resolve_left (hpos i).ne'
        · intro r _ hri
          rcases lt_or_ge r i with hlt | hgt
          · have hri_zero : U r i = 0 := (ih i.1 (by omega) i rfl).1 r hlt
            simp [hri_zero]
          · have hir : i < r := lt_of_le_of_ne hgt (Ne.symm hri)
            simp [hup r i hir]
        · simp
      have hnorm : (Uᵀ * U) j j = 1 := by
        rw [horth]
        simp
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at hnorm
      · simp only [Matrix.transpose_apply] at hnorm
        have hsq : U j j ^ 2 = 1 := by linarith
        have hjj : U j j = 1 := by nlinarith [hpos j]
        exact ⟨habove, hjj⟩
      · intro r _ hrj
        rcases lt_or_ge r j with hlt | hgt
        · simp [habove r hlt]
        · simp [hup r j (lt_of_le_of_ne hgt (Ne.symm hrj))]
      · simp
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [(hcol j.1 j rfl).1 i hij, Matrix.one_apply_ne (ne_of_lt hij)]
  · rw [(hcol i.1 i rfl).2, Matrix.one_apply_eq]
  · rw [hup i j hji, Matrix.one_apply_ne (ne_of_gt hji)]

/-- Helper packaging a positive-definite real matrix as `TauCeti.PosDefMatrix k`. -/
def toPosDefMatrix {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    TauCeti.PosDefMatrix k :=
  ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.1⟩, hS⟩

/-- Definitional unfolding lemma for `toPosDefMatrix`. -/
theorem toPosDefMatrix_def {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    toPosDefMatrix hS = ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.1⟩, hS⟩ := by
  rw [toPosDefMatrix]

/-- The unique right Cholesky factor `R ∈ G_U^+` of a positive-definite symmetric matrix
`S = Rᵀ * R` (defaulting to `1` when `S` is not positive definite). -/
def rightCholesky {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  @dite _ S.PosDef (Classical.propDecidable _)
    (fun hS ↦ ((TauCeti.cholesky (toPosDefMatrix hS)).1)ᵀ)
    (fun _ ↦ 1)

/-- Unfolding lemma for `rightCholesky`. -/
theorem rightCholesky_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    rightCholesky S =
      @dite _ S.PosDef (Classical.propDecidable _)
        (fun hS ↦ ((TauCeti.cholesky (toPosDefMatrix hS)).1)ᵀ)
        (fun _ ↦ 1) := by
  rw [rightCholesky]

/-- Evaluation of `rightCholesky` on a positive-definite matrix. -/
theorem rightCholesky_of_posDef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    rightCholesky S = ((TauCeti.cholesky (toPosDefMatrix hS)).1)ᵀ := by
  rw [rightCholesky_def, dite_eq_left hS]

/-- For positive definite `S`, `rightCholesky S` belongs to `upperTriangularPosDiagSet k`. -/
theorem rightCholesky_mem_upperTriangularPosDiagSet {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) :
    rightCholesky S ∈ upperTriangularPosDiagSet k := by
  rw [rightCholesky_of_posDef hS, mem_upperTriangularPosDiagSet_iff]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · exact (TauCeti.cholesky (toPosDefMatrix hS)).2.1 hji
  · exact (TauCeti.cholesky (toPosDefMatrix hS)).2.2 i

/-- For positive definite `S`, `(rightCholesky S)ᵀ * rightCholesky S = S`. -/
theorem transpose_rightCholesky_mul_rightCholesky {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) :
    (rightCholesky S)ᵀ * rightCholesky S = S := by
  rw [rightCholesky_of_posDef hS, Matrix.transpose_transpose]
  exact TauCeti.cholesky_mul_transpose (toPosDefMatrix hS)

/-- Uniqueness of the right Cholesky factor in `upperTriangularPosDiagSet k`. -/
theorem rightCholesky_unique {k : ℕ} {S R : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (hR : R ∈ upperTriangularPosDiagSet k) (hSR : Rᵀ * R = S) :
    R = rightCholesky S := by
  have hR₀ : rightCholesky S ∈ upperTriangularPosDiagSet k :=
    rightCholesky_mem_upperTriangularPosDiagSet hS
  have hSR₀ : (rightCholesky S)ᵀ * rightCholesky S = S :=
    transpose_rightCholesky_mul_rightCholesky hS
  have hinv₀ : (rightCholesky S)⁻¹ ∈ upperTriangularPosDiagSet k :=
    inv_mem_upperTriangularPosDiagSet hR₀
  have hunit₀ : IsUnit (rightCholesky S) := isUnit_of_mem_upperTriangularPosDiagSet hR₀
  let U : Matrix (Fin k) (Fin k) ℝ := R * (rightCholesky S)⁻¹
  have hU_mem : U ∈ upperTriangularPosDiagSet k :=
    mul_mem_upperTriangularPosDiagSet hR hinv₀
  have hU_orth : Uᵀ * U = 1 := by
    have hmul_inv : rightCholesky S * (rightCholesky S)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit₀)
    calc
      Uᵀ * U = ((rightCholesky S)⁻¹)ᵀ * (Rᵀ * R) * (rightCholesky S)⁻¹ := by
        simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((rightCholesky S)⁻¹)ᵀ * ((rightCholesky S)ᵀ * rightCholesky S) *
            (rightCholesky S)⁻¹ := by
        rw [hSR, hSR₀]
      _ = (rightCholesky S * (rightCholesky S)⁻¹)ᵀ *
            (rightCholesky S * (rightCholesky S)⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [hmul_inv, Matrix.transpose_one, Matrix.one_mul]
  have hU_one : U = 1 :=
    eq_one_of_mem_upperTriangularPosDiagSet_of_transpose_mul_self hU_mem hU_orth
  have hinv_mul : (rightCholesky S)⁻¹ * rightCholesky S = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit₀)
  calc
    R = R * 1 := (Matrix.mul_one R).symm
    _ = U * rightCholesky S := by simp only [U, Matrix.mul_assoc, hinv_mul, Matrix.mul_one]
    _ = rightCholesky S := by rw [hU_one, Matrix.one_mul]

/-! ### Gram-Schmidt QR Factorization -/

/-- The upper-triangular factor `R(M) = rightCholesky (Mᵀ * M)` of the Gram-Schmidt QR
decomposition of `M ∈ ℝ^{n × k}`. -/
def gramSchmidtR {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  rightCholesky (Mᵀ * M)

/-- Unfolding lemma for `gramSchmidtR`. -/
theorem gramSchmidtR_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    gramSchmidtR M = rightCholesky (Mᵀ * M) := by
  rw [gramSchmidtR]

/-- The orthonormal-column factor `Q(M) = M * R(M)⁻¹` of the Gram-Schmidt QR decomposition of
`M ∈ ℝ^{n × k}`. -/
def gramSchmidtQ {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  M * (gramSchmidtR M)⁻¹

/-- Unfolding lemma for `gramSchmidtQ`. -/
theorem gramSchmidtQ_def {n k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) :
    gramSchmidtQ M = M * (gramSchmidtR M)⁻¹ := by
  rw [gramSchmidtQ]

/-- When `Mᵀ * M` is positive definite, `gramSchmidtR M` belongs to
`upperTriangularPosDiagSet k`. -/
theorem gramSchmidtR_mem_upperTriangularPosDiagSet {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : (Mᵀ * M).PosDef) :
    gramSchmidtR M ∈ upperTriangularPosDiagSet k :=
  rightCholesky_mem_upperTriangularPosDiagSet hM

/-- When `Mᵀ * M` is positive definite, `gramSchmidtQ M * gramSchmidtR M = M`. -/
theorem gramSchmidt_mul {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ} (hM : (Mᵀ * M).PosDef) :
    gramSchmidtQ M * gramSchmidtR M = M := by
  have hunit : IsUnit (gramSchmidtR M) :=
    isUnit_of_mem_upperTriangularPosDiagSet (gramSchmidtR_mem_upperTriangularPosDiagSet hM)
  rw [gramSchmidtQ_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.mul_one]

/-- When `Mᵀ * M` is positive definite, `gramSchmidtQ M` belongs to
`Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem gramSchmidtQ_mem_stiefelSet {n k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : (Mᵀ * M).PosDef) :
    gramSchmidtQ M ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) := by
  have hunit : IsUnit (gramSchmidtR M) :=
    isUnit_of_mem_upperTriangularPosDiagSet (gramSchmidtR_mem_upperTriangularPosDiagSet hM)
  have hRR : (gramSchmidtR M)ᵀ * gramSchmidtR M = Mᵀ * M :=
    transpose_rightCholesky_mul_rightCholesky hM
  have hmul_inv : gramSchmidtR M * (gramSchmidtR M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, gramSchmidtQ_def]
  calc
    (M * (gramSchmidtR M)⁻¹)ᵀ * (M * (gramSchmidtR M)⁻¹)
      = ((gramSchmidtR M)⁻¹)ᵀ * (Mᵀ * M) * (gramSchmidtR M)⁻¹ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((gramSchmidtR M)⁻¹)ᵀ * ((gramSchmidtR M)ᵀ * gramSchmidtR M) * (gramSchmidtR M)⁻¹ := by
        rw [hRR]
    _ = (gramSchmidtR M * (gramSchmidtR M)⁻¹)ᵀ * (gramSchmidtR M * (gramSchmidtR M)⁻¹) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [hmul_inv, Matrix.transpose_one, Matrix.one_mul]

/-- Uniqueness of the Gram-Schmidt QR decomposition `(Q, R) ∈ O(n, k) × G_U^+`. -/
theorem gramSchmidt_unique {n k : ℕ} {M Q : Matrix (Fin n) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hM : (Mᵀ * M).PosDef)
    (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k))
    (hR : R ∈ upperTriangularPosDiagSet k) (hQR : Q * R = M) :
    Q = gramSchmidtQ M ∧ R = gramSchmidtR M := by
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  have hSR : Rᵀ * R = Mᵀ * M := by
    calc
      Rᵀ * R = Rᵀ * (Qᵀ * Q) * R := by
        rw [hQtQ, Matrix.mul_one]
      _ = (Q * R)ᵀ * (Q * R) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * M := by rw [hQR]
  have hReq : R = gramSchmidtR M := rightCholesky_unique hM hR hSR
  have hunit : IsUnit (gramSchmidtR M) :=
    isUnit_of_mem_upperTriangularPosDiagSet (gramSchmidtR_mem_upperTriangularPosDiagSet hM)
  have hmul_inv : gramSchmidtR M * (gramSchmidtR M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  refine ⟨?_, hReq⟩
  calc
    Q = Q * (gramSchmidtR M * (gramSchmidtR M)⁻¹) := by rw [hmul_inv, Matrix.mul_one]
    _ = (Q * R) * (gramSchmidtR M)⁻¹ := by rw [← Matrix.mul_assoc, hReq]
    _ = gramSchmidtQ M := by rw [hQR, gramSchmidtQ_def]

/-- Left multiplication by an orthogonal matrix leaves `gramSchmidtR` unchanged. -/
@[simp]
theorem gramSchmidtR_orthogonal_mul {n k : ℕ} (Γ : Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) :
    gramSchmidtR ((Γ : Matrix (Fin n) (Fin n) ℝ) * M) = gramSchmidtR M := by
  have hΓ : (Γ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Γ : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Γ.2
  have hgram : ((Γ : Matrix (Fin n) (Fin n) ℝ) * M)ᵀ *
      ((Γ : Matrix (Fin n) (Fin n) ℝ) * M) = Mᵀ * M := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ, hΓ, Matrix.mul_one]
  simp only [gramSchmidtR_def, hgram]

/-- Left multiplication by an orthogonal matrix commutes with `gramSchmidtQ`. -/
@[simp]
theorem gramSchmidtQ_orthogonal_mul {n k : ℕ} (Γ : Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) :
    gramSchmidtQ ((Γ : Matrix (Fin n) (Fin n) ℝ) * M) =
      (Γ : Matrix (Fin n) (Fin n) ℝ) * gramSchmidtQ M := by
  simp only [gramSchmidtQ_def, gramSchmidtR_orthogonal_mul, Matrix.mul_assoc]

/-! ### Haar Measure on `O(n)` and Uniform Stiefel Measure on `O(n, k)` -/

/-- The `n × k` matrix whose first `k` rows form the `k × k` identity matrix and whose remaining
rows vanish. -/
def firstColsMatrix (n k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun a i ↦ if a.1 = i.1 then 1 else 0

/-- Unfolding lemma for `firstColsMatrix`. -/
theorem firstColsMatrix_def (n k : ℕ) :
    firstColsMatrix n k = Matrix.of fun a i ↦ if a.1 = i.1 then 1 else 0 := by
  rw [firstColsMatrix]

/-- Entrywise evaluation of `firstColsMatrix`. -/
@[simp]
theorem firstColsMatrix_apply (n k : ℕ) (a : Fin n) (i : Fin k) :
    firstColsMatrix n k a i = if a.1 = i.1 then 1 else 0 := by
  rw [firstColsMatrix_def]
  rfl

/-- Right multiplication by `firstColsMatrix n k` extracts the first `k` columns of `U` when
`k ≤ n`. -/
theorem mul_firstColsMatrix_apply {n k : ℕ} (hk : k ≤ n) (U : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n) (i : Fin k) :
    (U * firstColsMatrix n k) a i = U a ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
  · simp
  · intro b _ hb
    have hne : b.1 ≠ i.1 := fun h ↦ hb (Fin.ext h)
    simp [hne]
  · simp

/-- The normalized Haar probability measure on the compact orthogonal group `O(n)`. -/
def orthogonalHaarMeasure (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  MeasureTheory.orthogonalHaarProbMeasure n

/-- Unfolding lemma for `orthogonalHaarMeasure`. -/
theorem orthogonalHaarMeasure_def (n : ℕ) :
    orthogonalHaarMeasure n = MeasureTheory.orthogonalHaarProbMeasure n := by
  rw [orthogonalHaarMeasure]

/-- `orthogonalHaarMeasure n` is a Haar measure on `O(n)`. -/
instance isHaarMeasure_orthogonalHaarMeasure (n : ℕ) :
    (orthogonalHaarMeasure n).IsHaarMeasure := by
  rw [orthogonalHaarMeasure_def]
  infer_instance

/-- `orthogonalHaarMeasure n` is a probability measure on `O(n)`. -/
instance isProbabilityMeasure_orthogonalHaarMeasure (n : ℕ) :
    IsProbabilityMeasure (orthogonalHaarMeasure n) := by
  rw [orthogonalHaarMeasure_def]
  infer_instance

/-- `orthogonalHaarMeasure n` is left-multiplication invariant. -/
instance isMulLeftInvariant_orthogonalHaarMeasure (n : ℕ) :
    (orthogonalHaarMeasure n).IsMulLeftInvariant := by
  rw [orthogonalHaarMeasure_def]
  infer_instance

/-- `orthogonalHaarMeasure n` is right-multiplication invariant. -/
instance isMulRightInvariant_orthogonalHaarMeasure (n : ℕ) :
    (orthogonalHaarMeasure n).IsMulRightInvariant := by
  rw [orthogonalHaarMeasure_def]
  infer_instance

/-- The uniform probability measure on the Stiefel manifold `O(n, k)`, defined as the pushforward
of `orthogonalHaarMeasure n` under `U ↦ U * firstColsMatrix n k`. -/
def uniformStiefelMeasure (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  (orthogonalHaarMeasure n).map
    fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k

/-- Unfolding lemma for `uniformStiefelMeasure`. -/
theorem uniformStiefelMeasure_def (n k : ℕ) :
    uniformStiefelMeasure n k =
      (orthogonalHaarMeasure n).map
        fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
          (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k := by
  rw [uniformStiefelMeasure]

/-- `uniformStiefelMeasure n k` is a probability measure. -/
instance isProbabilityMeasure_uniformStiefelMeasure (n k : ℕ) :
    IsProbabilityMeasure (uniformStiefelMeasure n k) where
  measure_univ := by
    have hcont : Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k :=
      continuous_subtype_val.matrix_mul continuous_const
    rw [uniformStiefelMeasure_def, Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-! ### Proposition 2.3: Orthogonal Invariance and Gram-Schmidt Factorization -/

/-- For `k ≤ n`, every `Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)` arises as the first `k`
columns of some orthogonal matrix `U ∈ O(n)`. -/
theorem exists_orthogonalGroup_mul_firstColsMatrix_eq {n k : ℕ} (hk : k ≤ n)
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k = Q := by
  have hQtQ : Qᵀ * Q = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hQ)
  let s : Set (Fin n) := {a : Fin n | a.1 < k}
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun a ↦ if ha : a.1 < k then WithLp.toLp 2 (Q.col ⟨a.1, ha⟩) else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a.1 < k := ha
    have hb' : b.1 < k := hb
    simp only [Set.domRestrict_apply, v, dite_eq_left ha', dite_eq_left hb', PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.col_apply]
    have hentry : ∑ r : Fin n, Q r ⟨b.1, hb'⟩ * Q r ⟨a.1, ha'⟩ =
        (Qᵀ * Q) ⟨b.1, hb'⟩ ⟨a.1, ha'⟩ := by
      simp [Matrix.mul_apply]
    rw [hentry, hQtQ]
    by_cases hab : (⟨a, ha⟩ : s) = ⟨b, hb⟩
    · have hab' : a = b := congrArg Subtype.val hab
      subst hab'
      simp
    · have hne : (⟨b.1, hb'⟩ : Fin k) ≠ ⟨a.1, ha'⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg Fin.val h).symm))
      simp [hab, Matrix.one_apply_ne hne]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).trans (Fintype.card_fin n).symm
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).equiv b (Equiv.refl (Fin n))
  obtain ⟨U, hU⟩ := MeasureTheory.orthToLinearIsometryEquiv_surjective n e
  refine ⟨U, ?_⟩
  ext a i
  let j : Fin n := ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  have hj_mem : j ∈ s := i.2
  have hcol : WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℝ).col j) =
      WithLp.toLp 2 (Q.col i) := by
    calc
      WithLp.toLp 2 ((U : Matrix (Fin n) (Fin n) ℝ).col j)
        = MeasureTheory.orthToLinearIsometryEquiv U (EuclideanSpace.single j 1) :=
          (MeasureTheory.orthToLinearIsometryEquiv_single U j).symm
      _ = e (EuclideanSpace.single j 1) := by rw [hU]
      _ = e (EuclideanSpace.basisFun (Fin n) ℝ j) := by
          rw [EuclideanSpace.basisFun_apply]
      _ = b j := by
          simp [e, OrthonormalBasis.equiv_apply]
      _ = v j := hb j hj_mem
      _ = WithLp.toLp 2 (Q.col i) := by
          have hi_eq : (⟨j.1, hj_mem⟩ : Fin k) = i := Fin.ext rfl
          dsimp only [v]
          rw [dite_eq_left i.2, hi_eq]
  rw [mul_firstColsMatrix_apply hk]
  have hentry := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp a) hcol
  simpa [Matrix.col_apply] using hentry

/-- Right multiplication of a fixed `Q ∈ O(n, k)` by a Haar-distributed `U ∈ O(n)` yields
`uniformStiefelMeasure n k`. -/
theorem map_mul_right_orthogonalHaarMeasure_stiefel {n k : ℕ} (hk : k ≤ n)
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k)) :
    (orthogonalHaarMeasure n).map
        (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U : Matrix (Fin n) (Fin n) ℝ) * Q) =
      uniformStiefelMeasure n k := by
  obtain ⟨U₀, hU₀⟩ := exists_orthogonalGroup_mul_firstColsMatrix_eq hk hQ
  have hcont_first : Continuous fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k :=
    continuous_subtype_val.matrix_mul continuous_const
  have hcomp : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (U : Matrix (Fin n) (Fin n) ℝ) * Q) =
      (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (U : Matrix (Fin n) (Fin n) ℝ) * firstColsMatrix n k) ∘ (· * U₀) := by
    funext U
    simp only [Function.comp_apply]
    rw [← hU₀, ← Matrix.mul_assoc]
    rfl
  have hright : (orthogonalHaarMeasure n).map (· * U₀) = orthogonalHaarMeasure n :=
    map_mul_right_eq_self (orthogonalHaarMeasure n) U₀
  rw [hcomp, ← Measure.map_map hcont_first.measurable (measurable_mul_const U₀), hright,
    uniformStiefelMeasure_def]

/-! ### Cholesky Perturbation Bound (Sun 1991, Theorem 1.1) and Measurability -/

/-- Project a `k × k` matrix onto its on-or-below-diagonal coordinates. -/
private def projLower {k : ℕ} :
    Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] (TauCeti.lowerTriangle k → ℝ) where
  toFun S ij := S ij.1.1 ij.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reconstruct a symmetric `k × k` matrix from its on-or-below-diagonal coordinates. -/
private def symmOfLower {k : ℕ} (y : TauCeti.lowerTriangle k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if h : j ≤ i then y ⟨(i, j), h⟩ else y ⟨(j, i), le_of_not_ge h⟩

private theorem symmOfLower_projLower_of_isSymm {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) :
    symmOfLower (projLower S) = S := by
  ext i j
  simp only [symmOfLower, Matrix.of_apply, projLower, LinearMap.coe_mk]
  split_ifs with h
  · rfl
  · exact congrFun (congrFun hS i) j

private theorem symmOfLower_choleskyReconstructionCoordinates {k : ℕ}
    (x : TauCeti.lowerTriangle k → ℝ) :
    symmOfLower (TauCeti.choleskyReconstructionCoordinates k x) =
      TauCeti.lowerTriangleMatrix k x * (TauCeti.lowerTriangleMatrix k x)ᵀ := by
  ext i j
  simp only [symmOfLower, Matrix.of_apply]
  split_ifs with h
  · rw [TauCeti.choleskyReconstructionCoordinates_apply, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  · rw [TauCeti.choleskyReconstructionCoordinates_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring

private theorem contDiff_choleskyReconstructionCoordinates (k : ℕ) :
    ContDiff ℝ ⊤ (TauCeti.choleskyReconstructionCoordinates k) := by
  rw [contDiff_pi]
  intro ij
  have hfun : (fun x : TauCeti.lowerTriangle k → ℝ ↦
      TauCeti.choleskyReconstructionCoordinates k x ij) =
      fun x ↦ ∑ m : Fin k,
        TauCeti.lowerTriangleMatrix k x ij.1.1 m *
          TauCeti.lowerTriangleMatrix k x ij.1.2 m := by
    funext x
    exact TauCeti.choleskyReconstructionCoordinates_apply x ij
  rw [hfun]
  refine ContDiff.sum fun m _ ↦ ContDiff.mul ?_ ?_
  · let L₁ : (TauCeti.lowerTriangle k → ℝ) →L[ℝ] ℝ :=
      (((LinearMap.proj (R := ℝ) m).comp
        ((LinearMap.proj (R := ℝ) ij.1.1).comp
          (TauCeti.lowerTriangleMatrix k)))).toContinuousLinearMap
    exact L₁.contDiff
  · let L₂ : (TauCeti.lowerTriangle k → ℝ) →L[ℝ] ℝ :=
      (((LinearMap.proj (R := ℝ) m).comp
        ((LinearMap.proj (R := ℝ) ij.1.2).comp
          (TauCeti.lowerTriangleMatrix k)))).toContinuousLinearMap
    exact L₂.contDiff

private theorem norm_projLower_sub_le {k : ℕ} (S S₀ : Matrix (Fin k) (Fin k) ℝ) :
    ‖projLower S - projLower S₀‖ ≤ ‖S - S₀‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (S - S₀))]
  intro ij
  exact Matrix.norm_apply_le_frobenius_norm (S - S₀) ij.1.1 ij.1.2

private theorem norm_transpose_lowerTriangleMatrix_le {k : ℕ}
    (z : TauCeti.lowerTriangle k → ℝ) :
    ‖(TauCeti.lowerTriangleMatrix k z)ᵀ‖ ≤ ((k : ℝ) + 1) * ‖z‖ := by
  have hsq : ‖(TauCeti.lowerTriangleMatrix k z)ᵀ‖ ^ 2 ≤ (((k : ℝ) + 1) * ‖z‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hentry : ∀ i j : Fin k,
        ‖((TauCeti.lowerTriangleMatrix k z)ᵀ) i j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      intro i j
      rw [Matrix.transpose_apply]
      by_cases hji : i ≤ j
      · rw [TauCeti.lowerTriangleMatrix_apply_of_le z hji]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          exact norm_le_pi_norm z ⟨(j, i), hji⟩)
      · rw [TauCeti.lowerTriangleMatrix_apply_of_lt z (not_le.mp hji)]
        simp
    have hsum : ∑ i : Fin k, ∑ j : Fin k, ‖((TauCeti.lowerTriangleMatrix k z)ᵀ) i j‖ ^ 2 ≤
        (((k : ℝ) + 1) * ‖z‖) ^ 2 := by
      calc
        ∑ i : Fin k, ∑ j : Fin k, ‖((TauCeti.lowerTriangleMatrix k z)ᵀ) i j‖ ^ 2
          ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖z‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
        _ = (k : ℝ) ^ 2 * ‖z‖ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]
            ring
        _ ≤ (((k : ℝ) + 1) * ‖z‖) ^ 2 := by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
            nlinarith
    simpa [Real.rpow_two] using hsum
  have hnonneg : 0 ≤ ((k : ℝ) + 1) * ‖z‖ := by positivity
  nlinarith [norm_nonneg ((TauCeti.lowerTriangleMatrix k z)ᵀ)]

/-- **Cholesky Perturbation Bound (Sun 1991, Theorem 1.1)**: around any positive-definite matrix
`S₀`, positive definiteness is preserved on a symmetric Frobenius ball and the right Cholesky
factor `rightCholesky` is locally Lipschitz in the Frobenius norm. -/
theorem rightCholesky_local_lipschitz {k : ℕ} {S₀ : Matrix (Fin k) (Fin k) ℝ} (hS : S₀.PosDef) :
    ∃ C > 0, ∃ δ > 0, ∀ S : Matrix (Fin k) (Fin k) ℝ,
      S.IsSymm → ‖S - S₀‖ < δ →
        S.PosDef ∧ ‖rightCholesky S - rightCholesky S₀‖ ≤ C * ‖S - S₀‖ := by
  let L₀ : TauCeti.PosDiagLowerTriangular k := TauCeti.cholesky (toPosDefMatrix hS)
  let x₀ : TauCeti.lowerTriangle k → ℝ := (TauCeti.lowerTriangleCoordinatesHomeomorph k L₀).1
  let f := TauCeti.choleskyReconstructionCoordinates k
  let f' := TauCeti.fderivCholeskyReconstructionCoordinates k x₀
  have hdet_ne : LinearMap.det (f' : (TauCeti.lowerTriangle k → ℝ) →ₗ[ℝ]
      (TauCeti.lowerTriangle k → ℝ)) ≠ 0 := by
    dsimp only [f']
    rw [← ContinuousLinearMap.det, ← TauCeti.fderiv_choleskyReconstructionCoordinates x₀,
      TauCeti.det_fderiv_choleskyReconstructionCoordinates x₀]
    refine mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have hxi : 0 < x₀ ⟨(i, i), le_rfl⟩ := by
      simpa [x₀] using L₀.2.2 i
    exact pow_ne_zero _ hxi.ne'
  let e' : (TauCeti.lowerTriangle k → ℝ) ≃L[ℝ] (TauCeti.lowerTriangle k → ℝ) :=
    (LinearMap.equivOfDetNeZero (f' : (TauCeti.lowerTriangle k → ℝ) →ₗ[ℝ]
      (TauCeti.lowerTriangle k → ℝ)) hdet_ne).toContinuousLinearEquiv
  have he'_coe : (e' : (TauCeti.lowerTriangle k → ℝ) →L[ℝ] (TauCeti.lowerTriangle k → ℝ)) = f' := by
    ext h ij
    rfl
  have hf_strict : HasStrictFDerivAt f (e' : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
      (TauCeti.lowerTriangle k → ℝ)) x₀ := by
    rw [he'_coe]
    exact (contDiff_choleskyReconstructionCoordinates k).contDiffAt.hasStrictFDerivAt
      (TauCeti.hasFDerivAt_choleskyReconstructionCoordinates x₀) (by simp)
  let g := hf_strict.localInverse f e' x₀
  let y₀ := f x₀
  have hy₀_eq : y₀ = projLower S₀ := by
    ext ij
    have hrec := TauCeti.choleskyReconstructionCoordinates_lowerTriangleCoordinatesHomeomorph L₀ ij
    have hch := TauCeti.cholesky_mul_transpose (toPosDefMatrix hS)
    change TauCeti.choleskyReconstructionCoordinates k
      (TauCeti.lowerTriangleCoordinatesHomeomorph k L₀).1 ij = S₀ ij.1.1 ij.1.2
    rw [hrec, TauCeti.choleskyReconstruction_coe]
    exact congrFun (congrFun hch ij.1.1) ij.1.2
  have hg_y₀ : g y₀ = x₀ := hf_strict.localInverse_apply_image
  have hg_strict : HasStrictFDerivAt g (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
      (TauCeti.lowerTriangle k → ℝ)) y₀ :=
    hf_strict.to_localInverse
  have hg_cont : ContinuousAt g y₀ := hf_strict.localInverse_continuousAt
  have hpos_open :
      IsOpen {x : TauCeti.lowerTriangle k → ℝ | ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩} := by
    have heq : {x : TauCeti.lowerTriangle k → ℝ | ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩} =
        ⋂ i : Fin k, {x : TauCeti.lowerTriangle k → ℝ | 0 < x ⟨(i, i), le_rfl⟩} := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)
  have hx₀_pos :
      x₀ ∈ {x : TauCeti.lowerTriangle k → ℝ | ∀ i : Fin k, 0 < x ⟨(i, i), le_rfl⟩} := by
    intro i
    simpa [x₀] using L₀.2.2 i
  have hev_pos : ∀ᶠ y in 𝓝 y₀, ∀ i : Fin k, 0 < g y ⟨(i, i), le_rfl⟩ :=
    hg_cont.eventually (hpos_open.mem_nhds (hg_y₀ ▸ hx₀_pos))
  have hev_rinv : ∀ᶠ y in 𝓝 y₀, f (g y) = y :=
    hf_strict.eventually_right_inverse
  have hev_lip : ∀ᶠ y in 𝓝 y₀,
      ‖g y - g y₀ - (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
        (TauCeti.lowerTriangle k → ℝ)) (y - y₀)‖ ≤ 1 * ‖y - y₀‖ := by
    rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff] at hg_strict
    have h1 := hg_strict zero_lt_one
    exact Filter.Tendsto.eventually (tendsto_id.prodMk_nhds tendsto_const_nhds) h1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (hev_pos.and (hev_rinv.and hev_lip))
  let C_inv : ℝ := ‖(e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
    (TauCeti.lowerTriangle k → ℝ))‖ + 1
  let C : ℝ := ((k : ℝ) + 1) * C_inv
  have hC_pos : 0 < C := by
    have h1 : 0 < (k : ℝ) + 1 := by positivity
    have h2 : 0 < C_inv := by
      linarith [norm_nonneg (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
        (TauCeti.lowerTriangle k → ℝ))]
    positivity
  refine ⟨C, hC_pos, r₁, hr₁_pos, fun S hS_symm hS_dist ↦ ?_⟩
  let y := projLower S
  have hy_dist : dist y y₀ < r₁ := by
    rw [dist_eq_norm, hy₀_eq]
    exact lt_of_le_of_lt (norm_projLower_sub_le S S₀) hS_dist
  obtain ⟨hx_pos, hfg, hglip⟩ := hr₁ hy_dist
  let L : TauCeti.PosDiagLowerTriangular k :=
    (TauCeti.lowerTriangleCoordinatesHomeomorph k).symm ⟨g y, hx_pos⟩
  have hL_coe : L.1 = TauCeti.lowerTriangleMatrix k (g y) :=
    TauCeti.lowerTriangleCoordinatesHomeomorph_symm_apply_coe k ⟨g y, hx_pos⟩
  have hLLt : L.1 * L.1ᵀ = S := by
    rw [hL_coe]
    calc
      TauCeti.lowerTriangleMatrix k (g y) * (TauCeti.lowerTriangleMatrix k (g y))ᵀ
        = symmOfLower (TauCeti.choleskyReconstructionCoordinates k (g y)) :=
          (symmOfLower_choleskyReconstructionCoordinates (g y)).symm
      _ = symmOfLower y := by
          change symmOfLower (f (g y)) = symmOfLower y
          rw [hfg]
      _ = S := symmOfLower_projLower_of_isSymm hS_symm
  have hS_posdef : S.PosDef := by
    rw [← hLLt, ← TauCeti.choleskyReconstruction_coe L]
    exact (TauCeti.choleskyReconstruction L).2
  have hR_eq : rightCholesky S = L.1ᵀ := by
    refine (rightCholesky_unique hS_posdef ?_ ?_).symm
    · rw [mem_upperTriangularPosDiagSet_iff]
      exact ⟨fun i j hji ↦ L.2.1 hji, L.2.2⟩
    · rw [Matrix.transpose_transpose]
      exact hLLt
  have hR₀_eq : rightCholesky S₀ = L₀.1ᵀ := rightCholesky_of_posDef hS
  have hL₀_coe : L₀.1 = TauCeti.lowerTriangleMatrix k x₀ := by
    have htmp := TauCeti.lowerTriangleMatrix_lowerTriangleCoordinatesHomeomorph k L₀
    exact htmp.symm
  have hR_diff : rightCholesky S - rightCholesky S₀ =
      (TauCeti.lowerTriangleMatrix k (g y - g y₀))ᵀ := by
    rw [hR_eq, hR₀_eq, hL_coe, hL₀_coe, hg_y₀, map_sub, Matrix.transpose_sub]
  have hgy_bound : ‖g y - g y₀‖ ≤ C_inv * ‖y - y₀‖ := by
    have htri : ‖g y - g y₀‖ ≤
        ‖(e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
          (TauCeti.lowerTriangle k → ℝ)) (y - y₀)‖ +
        ‖g y - g y₀ - (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
          (TauCeti.lowerTriangle k → ℝ)) (y - y₀)‖ :=
      norm_le_insert' _ _
    have hop := (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
      (TauCeti.lowerTriangle k → ℝ)).le_opNorm (y - y₀)
    dsimp only [C_inv]
    nlinarith [norm_nonneg (y - y₀)]
  have hy_bound : ‖y - y₀‖ ≤ ‖S - S₀‖ := by
    rw [hy₀_eq]
    exact norm_projLower_sub_le S S₀
  refine ⟨hS_posdef, ?_⟩
  rw [hR_diff]
  calc
    ‖(TauCeti.lowerTriangleMatrix k (g y - g y₀))ᵀ‖
      ≤ ((k : ℝ) + 1) * ‖g y - g y₀‖ := norm_transpose_lowerTriangleMatrix_le _
    _ ≤ ((k : ℝ) + 1) * (C_inv * ‖y - y₀‖) :=
      mul_le_mul_of_nonneg_left hgy_bound (by positivity)
    _ ≤ ((k : ℝ) + 1) * (C_inv * ‖S - S₀‖) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_bound ?_) (by positivity)
      dsimp only [C_inv]
      linarith [norm_nonneg (e'.symm : (TauCeti.lowerTriangle k → ℝ) →L[ℝ]
        (TauCeti.lowerTriangle k → ℝ))]
    _ = C * ‖S - S₀‖ := by
      dsimp only [C]
      ring

/-- The set of positive-definite `k × k` real matrices is Borel measurable. -/
theorem measurableSet_posDef (k : ℕ) :
    MeasurableSet {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} := by
  have hsymm_closed : IsClosed {S : Matrix (Fin k) (Fin k) ℝ | S.IsSymm} := by
    have heq : {S : Matrix (Fin k) (Fin k) ℝ | S.IsSymm} =
        ⋂ i : Fin k, ⋂ j : Fin k, {S : Matrix (Fin k) (Fin k) ℝ | S j i = S i j} := by
      ext S
      simp only [Matrix.IsSymm, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · exact (continuous_apply i).comp (continuous_apply j)
    · exact (continuous_apply j).comp (continuous_apply i)
  have hselfAdj : ∀ S : Matrix (Fin k) (Fin k) ℝ,
      IsSelfAdjoint ((1 / 2 : ℝ) • (S + Sᵀ)) := by
    intro S
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  let symmPart : Matrix (Fin k) (Fin k) ℝ → selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) :=
    fun S ↦ ⟨(1 / 2 : ℝ) • (S + Sᵀ), hselfAdj S⟩
  have hcont_symmPart : Continuous symmPart := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const (y := (1 / 2 : ℝ))).smul
      (continuous_id.add continuous_id.matrix_transpose)
  have hopen_pd : IsOpen {A : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
      (A : Matrix (Fin k) (Fin k) ℝ).PosDef} :=
    Matrix.isOpen_setOfPred_posDef_selfAdjoint
  have hdecomp : {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} =
      {S : Matrix (Fin k) (Fin k) ℝ | S.IsSymm} ∩
        symmPart ⁻¹' {A : selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ) |
          (A : Matrix (Fin k) (Fin k) ℝ).PosDef} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, symmPart]
    refine ⟨fun hS ↦ ?_, fun ⟨hsymm, hpd⟩ ↦ ?_⟩
    · have hsymm : S.IsSymm := Matrix.isHermitian_iff_isSelfAdjoint.mp hS.1
      have hhalf : (1 / 2 : ℝ) • (S + Sᵀ) = S := by
        rw [hsymm, ← two_smul ℝ S, smul_smul]
        norm_num
      exact ⟨hsymm, by rwa [hhalf]⟩
    · have hhalf : (1 / 2 : ℝ) • (S + Sᵀ) = S := by
        rw [hsymm, ← two_smul ℝ S, smul_smul]
        norm_num
      rwa [hhalf] at hpd
  rw [hdecomp]
  exact hsymm_closed.measurableSet.inter (hopen_pd.preimage hcont_symmPart).measurableSet

/-- `rightCholesky` is continuous on `{S | S.PosDef}` with respect to the subspace topology. -/
theorem continuousOn_rightCholesky_posDef (k : ℕ) :
    ContinuousOn (@rightCholesky k) {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} := by
  intro S₀ hS₀
  obtain ⟨C, hC, δ, hδ, hlip⟩ := rightCholesky_local_lipschitz hS₀
  have hmet : @ContinuousWithinAt (Matrix (Fin k) (Fin k) ℝ) (Matrix (Fin k) (Fin k) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@rightCholesky k) {S : Matrix (Fin k) (Fin k) ℝ | S.PosDef} S₀ := by
    rw [@Metric.continuousWithinAt_iff (Matrix (Fin k) (Fin k) ℝ) (Matrix (Fin k) (Fin k) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace
      Matrix.frobeniusSeminormedAddCommGroup.toPseudoMetricSpace]
    intro ε hε
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun S hS_mem hS_dist ↦ ?_⟩
    have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSelfAdjoint.mp hS_mem.1
    have hlt_δ : ‖S - S₀‖ < δ :=
      lt_of_lt_of_le (by simpa [dist_eq_norm] using hS_dist) (min_le_left _ _)
    have hlt_eps : ‖S - S₀‖ < ε / C :=
      lt_of_lt_of_le (by simpa [dist_eq_norm] using hS_dist) (min_le_right _ _)
    rw [dist_eq_norm]
    calc
      ‖rightCholesky S - rightCholesky S₀‖ ≤ C * ‖S - S₀‖ := (hlip S hS_symm hlt_δ).2
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt_eps hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  convert hmet <;> rfl

/-- `rightCholesky` is Borel measurable. -/
@[fun_prop]
theorem measurable_rightCholesky {k : ℕ} : Measurable (@rightCholesky k) := by
  classical
  have hfun : (@rightCholesky k) =
      ({S : Matrix (Fin k) (Fin k) ℝ | S.PosDef}).piecewise (@rightCholesky k) (fun _ ↦ 1) := by
    funext S
    by_cases hS : S.PosDef
    · simp [Set.piecewise, hS]
    · simp [Set.piecewise, hS, rightCholesky_def]
  rw [hfun]
  exact (continuousOn_rightCholesky_posDef k).measurable_piecewise
    continuousOn_const (measurableSet_posDef k)

/-- `gramSchmidtR` is Borel measurable. -/
@[fun_prop]
theorem measurable_gramSchmidtR {n k : ℕ} : Measurable (@gramSchmidtR n k) := by
  have hfun : (@gramSchmidtR n k) = fun M : Matrix (Fin n) (Fin k) ℝ ↦ rightCholesky (Mᵀ * M) := by
    funext M
    exact gramSchmidtR_def M
  rw [hfun]
  have hgram : Continuous fun M : Matrix (Fin n) (Fin k) ℝ ↦ Mᵀ * M :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  exact measurable_rightCholesky.comp hgram.measurable

/-- Matrix inversion on `Matrix (Fin k) (Fin k) ℝ` is Borel measurable. -/
private theorem measurable_matrix_inv (k : ℕ) :
    Measurable (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) := by
  classical
  have hfun : (Inv.inv : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ) =
      ({R : Matrix (Fin k) (Fin k) ℝ | IsUnit R}).piecewise
        (fun R ↦ (R.det)⁻¹ • R.adjugate) (fun _ ↦ 0) := by
    funext R
    by_cases hR : IsUnit R
    · simp [Set.piecewise, hR, Matrix.inv_def, Ring.inverse_eq_inv]
    · have hnot : ¬ IsUnit R.det := fun hdet ↦ hR ((Matrix.isUnit_iff_isUnit_det R).mpr hdet)
      simp [Set.piecewise, hR, Matrix.inv_def, Ring.inverse_non_unit _ hnot]
  rw [hfun]
  have hid : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ ↦ R) := continuous_id
  have hopen_unit : IsOpen {R : Matrix (Fin k) (Fin k) ℝ | IsUnit R} := by
    have heq : {R : Matrix (Fin k) (Fin k) ℝ | IsUnit R} =
        {R : Matrix (Fin k) (Fin k) ℝ | R.det ≠ 0} := by
      ext R
      simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_ne.preimage hid.matrix_det
  have hcont_formula : ContinuousOn
      (fun R : Matrix (Fin k) (Fin k) ℝ ↦ (R.det)⁻¹ • R.adjugate)
      {R : Matrix (Fin k) (Fin k) ℝ | IsUnit R} := by
    have hinv_det : ContinuousOn (fun R : Matrix (Fin k) (Fin k) ℝ ↦ (R.det)⁻¹)
        {R : Matrix (Fin k) (Fin k) ℝ | IsUnit R} := by
      refine ContinuousOn.inv₀ hid.matrix_det.continuousOn fun R hR ↦ ?_
      exact ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
    exact hinv_det.smul hid.matrix_adjugate.continuousOn
  exact hcont_formula.measurable_piecewise continuousOn_const hopen_unit.measurableSet

/-- `gramSchmidtQ` is Borel measurable. -/
@[fun_prop]
theorem measurable_gramSchmidtQ {n k : ℕ} : Measurable (@gramSchmidtQ n k) := by
  have hfun : (@gramSchmidtQ n k) =
      fun M : Matrix (Fin n) (Fin k) ℝ ↦ M * (gramSchmidtR M)⁻¹ := by
    funext M
    exact gramSchmidtQ_def M
  rw [hfun]
  have hmul_cont : Continuous fun p : Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ ↦
      p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hmul_cont.measurable.comp
    (measurable_id.prodMk ((measurable_matrix_inv k).comp measurable_gramSchmidtR))

/-- **Proposition 2.3 (part 2, Eaton 1983 Proposition 7.3)**: for any left-`O(n)`-invariant
probability distribution `ν` on `ℝ^{n × k}` with almost surely full column rank (`(Xᵀ * X).PosDef`),
the orthonormal factor `Q = gramSchmidtQ X` has distribution `uniformStiefelMeasure n k`. -/
theorem map_gramSchmidtQ_of_orthogonal_invariant {n k : ℕ} (hk : k ≤ n)
    (ν : Measure (Matrix (Fin n) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hinv : ∀ Γ : Matrix.orthogonalGroup (Fin n) ℝ,
      ν.map (fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) = ν)
    (hfull : ∀ᵐ X ∂ν, (Xᵀ * X).PosDef) :
    ν.map gramSchmidtQ = uniformStiefelMeasure n k := by
  let μ := orthogonalHaarMeasure n
  let act : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin k) ℝ →
      Matrix (Fin n) (Fin k) ℝ :=
    fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ) * p.2
  have hact_cont : Continuous act :=
    (continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd
  have hprod_act : (μ.prod ν).map act = ν := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hact_cont.measurable hs, Measure.prod_apply (hact_cont.measurable hs)]
    have hsec : ∀ Γ : Matrix.orthogonalGroup (Fin n) ℝ,
        ν (Prod.mk Γ ⁻¹' (act ⁻¹' s)) = ν s := by
      intro Γ
      have hmul_cont : Continuous fun X : Matrix (Fin n) (Fin k) ℝ ↦
          (Γ : Matrix (Fin n) (Fin n) ℝ) * X :=
        continuous_const.matrix_mul continuous_id
      have hpre : Prod.mk Γ ⁻¹' (act ⁻¹' s) =
          (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hmul_cont.measurable hs, hinv Γ]
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  refine Measure.ext fun A hA ↦ ?_
  rw [← hprod_act, Measure.map_map measurable_gramSchmidtQ hact_cont.measurable,
    Measure.map_apply (measurable_gramSchmidtQ.comp hact_cont.measurable) hA,
    Measure.prod_apply_symm ((measurable_gramSchmidtQ.comp hact_cont.measurable) hA)]
  have hae : ∀ᵐ X ∂ν,
      μ ((fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Γ, X)) ⁻¹'
        ((gramSchmidtQ ∘ act) ⁻¹' A)) = uniformStiefelMeasure n k A := by
    filter_upwards [hfull] with X hX
    have hQ : gramSchmidtQ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
      gramSchmidtQ_mem_stiefelSet hX
    have hmul_cont : Continuous fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (Γ : Matrix (Fin n) (Fin n) ℝ) * gramSchmidtQ X :=
      continuous_subtype_val.matrix_mul continuous_const
    have hset : (fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Γ, X)) ⁻¹'
          ((gramSchmidtQ ∘ act) ⁻¹' A) =
        (fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦
          (Γ : Matrix (Fin n) (Fin n) ℝ) * gramSchmidtQ X) ⁻¹' A := by
      ext Γ
      simp [act, gramSchmidtQ_orthogonal_mul]
    dsimp only [μ]
    rw [hset, ← Measure.map_apply hmul_cont.measurable hA]
    exact congrFun (congrArg DFunLike.coe (map_mul_right_orthogonalHaarMeasure_stiefel hk hQ)) A
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- **Proposition 2.3 (part 1, Eaton 1983 Proposition 7.3)**: for any left-`O(n)`-invariant
probability distribution `ν` on `ℝ^{n × k}` with almost surely full column rank (`(Xᵀ * X).PosDef`),
the factors `Q = gramSchmidtQ X` and `R = gramSchmidtR X` are statistically independent under
`ν`. -/
theorem indepFun_gramSchmidt_of_orthogonal_invariant {n k : ℕ} (hk : k ≤ n)
    (ν : Measure (Matrix (Fin n) (Fin k) ℝ)) [IsProbabilityMeasure ν]
    (hinv : ∀ Γ : Matrix.orthogonalGroup (Fin n) ℝ,
      ν.map (fun X ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) = ν)
    (hfull : ∀ᵐ X ∂ν, (Xᵀ * X).PosDef) :
    ProbabilityTheory.IndepFun gramSchmidtQ gramSchmidtR ν := by
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    measurable_gramSchmidtQ.aemeasurable measurable_gramSchmidtR.aemeasurable]
  let μ := orthogonalHaarMeasure n
  let act : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin k) ℝ →
      Matrix (Fin n) (Fin k) ℝ :=
    fun p ↦ (p.1 : Matrix (Fin n) (Fin n) ℝ) * p.2
  have hact_cont : Continuous act :=
    (continuous_subtype_val.comp continuous_fst).matrix_mul continuous_snd
  have hprod_act : (μ.prod ν).map act = ν := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hact_cont.measurable hs, Measure.prod_apply (hact_cont.measurable hs)]
    have hsec : ∀ Γ : Matrix.orthogonalGroup (Fin n) ℝ,
        ν (Prod.mk Γ ⁻¹' (act ⁻¹' s)) = ν s := by
      intro Γ
      have hmul_cont : Continuous fun X : Matrix (Fin n) (Fin k) ℝ ↦
          (Γ : Matrix (Fin n) (Fin n) ℝ) * X :=
        continuous_const.matrix_mul continuous_id
      have hpre : Prod.mk Γ ⁻¹' (act ⁻¹' s) =
          (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (Γ : Matrix (Fin n) (Fin n) ℝ) * X) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hmul_cont.measurable hs, hinv Γ]
    simp_rw [hsec]
    rw [lintegral_const, measure_univ, mul_one]
  have hmapQ : ν.map gramSchmidtQ = uniformStiefelMeasure n k :=
    map_gramSchmidtQ_of_orthogonal_invariant hk ν hinv hfull
  rw [hmapQ]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  let Φ : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ :=
    fun X ↦ (gramSchmidtQ X, gramSchmidtR X)
  have hΦ_meas : Measurable Φ := measurable_gramSchmidtQ.prodMk measurable_gramSchmidtR
  conv_lhs => rw [← hprod_act]
  rw [Measure.map_map hΦ_meas hact_cont.measurable,
    Measure.map_apply (hΦ_meas.comp hact_cont.measurable) (hA.prod hB),
    Measure.prod_apply_symm ((hΦ_meas.comp hact_cont.measurable) (hA.prod hB))]
  have hae : ∀ᵐ X ∂ν,
      μ ((fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Γ, X)) ⁻¹'
        ((Φ ∘ act) ⁻¹' (A ×ˢ B))) =
        (gramSchmidtR ⁻¹' B).indicator (fun _ ↦ uniformStiefelMeasure n k A) X := by
    filter_upwards [hfull] with X hX
    by_cases hXB : gramSchmidtR X ∈ B
    · have hQ : gramSchmidtQ X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
        gramSchmidtQ_mem_stiefelSet hX
      have hmul_cont : Continuous fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦
          (Γ : Matrix (Fin n) (Fin n) ℝ) * gramSchmidtQ X :=
        continuous_subtype_val.matrix_mul continuous_const
      have hset : (fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Γ, X)) ⁻¹'
            ((Φ ∘ act) ⁻¹' (A ×ˢ B)) =
          (fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦
            (Γ : Matrix (Fin n) (Fin n) ℝ) * gramSchmidtQ X) ⁻¹' A := by
        ext Γ
        simp [Φ, act, gramSchmidtQ_orthogonal_mul, gramSchmidtR_orthogonal_mul, hXB]
      have hmem : X ∈ gramSchmidtR ⁻¹' B := hXB
      dsimp only [μ]
      rw [hset, ← Measure.map_apply hmul_cont.measurable hA, Set.indicator_of_mem hmem]
      exact congrFun (congrArg DFunLike.coe (map_mul_right_orthogonalHaarMeasure_stiefel hk hQ)) A
    · have hset : (fun Γ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Γ, X)) ⁻¹'
            ((Φ ∘ act) ⁻¹' (A ×ˢ B)) = ∅ := by
        ext Γ
        simp [Φ, act, gramSchmidtR_orthogonal_mul, hXB]
      have hnmem : X ∉ gramSchmidtR ⁻¹' B := hXB
      rw [hset, measure_empty, Set.indicator_of_notMem hnmem]
  rw [lintegral_congr_ae hae, lintegral_indicator_const (measurable_gramSchmidtR hB),
    ← Measure.map_apply measurable_gramSchmidtR hB]

end Papers.arxiv_2506_02220

end
