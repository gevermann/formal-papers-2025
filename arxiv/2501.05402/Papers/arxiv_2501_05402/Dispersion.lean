module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05402.BlochMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer Matrices, Characteristic Polynomial Factorizations, and Dispersion Identities

Defines the truncated submatrices `K_n^-` (`multiCellSubTop`) and `K_{n-}` (`multiCellSubBot`),
the dispersion polynomial factor `dispersionFactor`, and the `2 × 2` step and cell transfer
matrices `M_j(ω)` (`stepTransferMatrix`) and `T(ω)` (`cellTransferMatrix`), establishing the
`c_{K_{2n}}` factorization, the exact Bloch determinant formula, the cosine and generalized
Chebyshev dispersion relations, the band-gap inequality, and the `2^q`-cell band-gap reduction
(`arXiv:2501.05402v1`, Section 3.2).

## Main declarations

- `unitCellSubTop`, `multiCellSubTop`, `unitCellSubBot`, `multiCellSubBot`, `dispersionFactor`:
  deleted-endpoint submatrices `K^-`, `K_n^-`, `K_-`, `K_{n-}` and the polynomial dispersion
  factor.
- `stepTransferMatrix`, `stepTransferPolyMatrix`, `cellTransferPolyMatrix`, `cellTransferMatrix`,
  `det_stepTransferMatrix`, `det_cellTransferMatrix`, `charpoly_cellTransferMatrix`: `2 × 2`
  transfer matrices over `ℝ` and `ℝ[X]`, `det(T(ω)) = 1`, and characteristic polynomial of `T(ω)`.
- `stepTransferMatrix_mulVec`, `cellTransferMatrix_mulVec_of_isFreqSolution`,
  `isFloquetSolution_eigenvalue_cellTransfer`: Floquet-Bloch solutions yield `e^{±iNk}`
  eigenvalues of `T(ω)`.
- `trace_pow_cellTransferMatrix`, `multiCell_double_charpoly`: exact polynomial trace formula for
  `T(ω)^n` and factorization `c_{K_{2n}} = c_{K_n} * dispersionFactor`.
- `det_blochMatrix_eq_dispersionFactor`, `cos_mul_eq_dispersion_trace`,
  `cos_mul_eq_charpoly_ratio`, `tendsto_charpoly_ratio_dispersionFactor`,
  `generalized_dispersion_cosine`: exact Bloch determinant identity, cosine dispersion relations,
  and limit interpretation at roots of `c_K`.
- `isInPeriodicBand_iff_abs_trace_le_two`, `not_isInPeriodicBand_iff_bandGap_ineq`,
  `abs_dispersionFactor_gt_of_not_isInPeriodicBand`, `prop_pow_two_bandGap`: band-gap
  characterization and the `2^q`-cell band-gap spectral reduction.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{subsec:RelationToTheBulkSpectra}`,
  eq. `\ref{eq:dispersion_cosine}`, `\label{prop:Proposition33}`).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix Filter Topology

section Submatrices

private def shiftDist {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ d ⟨(i.1 + 1) % N, Nat.mod_lt _ (by omega)⟩

private lemma periodicDist_shiftDist {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℕ) :
    periodicDist hN (shiftDist hN d) k = periodicDist hN d (k + 1) := by
  simp only [periodicDist_def, shiftDist]
  exact congrArg d (Fin.ext (by dsimp only; rw [Nat.mod_add_mod]))

/-- `(N - 2) × (N - 2)` submatrix `K^-` obtained from `unitCellMatrix` by deleting the first row
and column. -/
noncomputable def unitCellSubTop {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ :=
  (unitCellMatrix hN d).submatrix
    (fun i : Fin (N - 2) ↦ ⟨i.1 + 1, by omega⟩) (fun i : Fin (N - 2) ↦ ⟨i.1 + 1, by omega⟩)

/-- Definitional equation for `unitCellSubTop`. -/
theorem unitCellSubTop_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    unitCellSubTop hN d = (unitCellMatrix hN d).submatrix
      (fun i : Fin (N - 2) ↦ ⟨i.1 + 1, by omega⟩)
      (fun i : Fin (N - 2) ↦ ⟨i.1 + 1, by omega⟩) := by rw [unitCellSubTop]

/-- Entrywise evaluation of `unitCellSubTop`. -/
@[simp, grind =]
theorem unitCellSubTop_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (i j : Fin (N - 2)) :
    unitCellSubTop hN d i j =
      unitCellMatrix hN d ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  rw [unitCellSubTop_def, Matrix.submatrix_apply]

/-- `(nN - 2) × (nN - 2)` submatrix `K_n^-` obtained from `multiCellMatrix` by deleting the first
row and column. -/
noncomputable def multiCellSubTop {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    Matrix (Fin (n * N - 2)) (Fin (n * N - 2)) ℝ :=
  (multiCellMatrix hN d n).submatrix
    (fun i : Fin (n * N - 2) ↦ ⟨i.1 + 1, by omega⟩)
    (fun i : Fin (n * N - 2) ↦ ⟨i.1 + 1, by omega⟩)

/-- Definitional equation for `multiCellSubTop`. -/
theorem multiCellSubTop_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    multiCellSubTop hN d n = (multiCellMatrix hN d n).submatrix
      (fun i : Fin (n * N - 2) ↦ ⟨i.1 + 1, by omega⟩)
      (fun i : Fin (n * N - 2) ↦ ⟨i.1 + 1, by omega⟩) := by rw [multiCellSubTop]

/-- Entrywise evaluation of `multiCellSubTop`. -/
@[simp, grind =]
theorem multiCellSubTop_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ)
    (i j : Fin (n * N - 2)) :
    multiCellSubTop hN d n i j =
      multiCellMatrix hN d n ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ := by
  rw [multiCellSubTop_def, Matrix.submatrix_apply]

private lemma subTop_eq_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℕ) :
    ((springMatrix hN d (k - 1)).submatrix
        (fun i : Fin (k - 2) ↦ ⟨i.1 + 1, by omega⟩)
        (fun i : Fin (k - 2) ↦ ⟨i.1 + 1, by omega⟩)) =
      springMatrix hN (shiftDist hN d) (k - 2) := by
  ext i j
  rw [Matrix.submatrix_apply, springMatrix_apply, springMatrix_apply]
  simp only [periodicDist_shiftDist,
    show (i.1 + 1 = j.1 + 1) ↔ i.1 = j.1 from by omega,
    show (i.1 + 1 + 1 = j.1 + 1) ↔ i.1 + 1 = j.1 from by omega,
    show (i.1 + 1 = j.1 + 1 + 1) ↔ i.1 = j.1 + 1 from by omega]

private lemma unitCellSubTop_eq_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    unitCellSubTop hN d = springMatrix hN (shiftDist hN d) (N - 2) := by
  rw [unitCellSubTop_def, unitCellMatrix_def]; exact subTop_eq_springMatrix hN d N

private lemma multiCellSubTop_eq_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    multiCellSubTop hN d n = springMatrix hN (shiftDist hN d) (n * N - 2) := by
  rw [multiCellSubTop_def, multiCellMatrix_def]; exact subTop_eq_springMatrix hN d (n * N)

/-- `(N - 2) × (N - 2)` submatrix `K_-` obtained from `unitCellMatrix` by deleting the last row
and column. -/
noncomputable def unitCellSubBot {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ :=
  (unitCellMatrix hN d).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))

/-- Definitional equation for `unitCellSubBot`. -/
theorem unitCellSubBot_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    unitCellSubBot hN d = (unitCellMatrix hN d).submatrix
      (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by rw [unitCellSubBot]

/-- Entrywise evaluation of `unitCellSubBot`. -/
@[simp, grind =]
theorem unitCellSubBot_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (i j : Fin (N - 2)) :
    unitCellSubBot hN d i j =
      unitCellMatrix hN d (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) := by
  rw [unitCellSubBot_def, Matrix.submatrix_apply]

/-- Identification of `unitCellSubBot hN d` with `springMatrix hN d (N - 2)`. -/
theorem unitCellSubBot_eq_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    unitCellSubBot hN d = springMatrix hN d (N - 2) := by
  rw [unitCellSubBot_def, unitCellMatrix_def, submatrix_castLE_springMatrix]

/-- `(nN - 2) × (nN - 2)` submatrix `K_{n-}` obtained from `multiCellMatrix` by deleting the last
row and column. -/
noncomputable def multiCellSubBot {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    Matrix (Fin (n * N - 2)) (Fin (n * N - 2)) ℝ :=
  (multiCellMatrix hN d n).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))

/-- Definitional equation for `multiCellSubBot`. -/
theorem multiCellSubBot_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    multiCellSubBot hN d n = (multiCellMatrix hN d n).submatrix
      (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by rw [multiCellSubBot]

/-- Entrywise evaluation of `multiCellSubBot`. -/
@[simp, grind =]
theorem multiCellSubBot_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ)
    (i j : Fin (n * N - 2)) :
    multiCellSubBot hN d n i j =
      multiCellMatrix hN d n (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) := by
  rw [multiCellSubBot_def, Matrix.submatrix_apply]

/-- Identification of `multiCellSubBot hN d n` with `springMatrix hN d (n * N - 2)`. -/
theorem multiCellSubBot_eq_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    multiCellSubBot hN d n = springMatrix hN d (n * N - 2) := by
  rw [multiCellSubBot_def, multiCellMatrix_def, submatrix_castLE_springMatrix]

private lemma charmatrix_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    Matrix.charmatrix (springMatrix hN d m) =
      Matrix.tridiagonalMatrix
        (fun j ↦ Polynomial.C (1 / periodicDist hN d (j + 1)))
        (fun i ↦ Polynomial.X -
          Polynomial.C (1 / periodicDist hN d i + 1 / periodicDist hN d (i + 1)))
        (fun i ↦ Polynomial.C (1 / periodicDist hN d (i + 1))) m := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq, springMatrix_apply]
  · have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    rw [Matrix.charmatrix_apply_ne _ _ _ hij, springMatrix_apply, Matrix.tridiagonalMatrix_apply]
    split_ifs <;> simp_all

private lemma springMatrix_charpoly_zero {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (springMatrix hN d 0).charpoly = 1 :=
  Matrix.charpoly_isEmpty

private lemma springMatrix_charpoly_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (springMatrix hN d 1).charpoly =
      Polynomial.X - Polynomial.C (1 / periodicDist hN d 0 + 1 / periodicDist hN d 1) := by
  rw [Matrix.charpoly, charmatrix_springMatrix, Matrix.det_tridiagonalMatrix_one]

private lemma springMatrix_charpoly_add_two {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    (springMatrix hN d (m + 2)).charpoly =
      (Polynomial.X -
          Polynomial.C (1 / periodicDist hN d (m + 1) + 1 / periodicDist hN d (m + 2))) *
          (springMatrix hN d (m + 1)).charpoly -
        Polynomial.C (1 / (periodicDist hN d (m + 1)) ^ 2) * (springMatrix hN d m).charpoly := by
  rw [Matrix.charpoly, charmatrix_springMatrix, Matrix.det_tridiagonalMatrix_add_two]
  simp only [← charmatrix_springMatrix, show m + 1 + 1 = m + 2 by omega, ← sq,
    ← Polynomial.C_pow, one_div_pow]; rfl

private lemma springMatrix_charpoly_congr {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) {a b : ℕ}
    (h : a = b) : (springMatrix hN d a).charpoly = (springMatrix hN d b).charpoly := by subst h; rfl

/-- Characteristic polynomial coincidence `(multiCellMatrix hN d 1).charpoly =
(unitCellMatrix hN d).charpoly`. -/
theorem charpoly_multiCellMatrix_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (multiCellMatrix hN d 1).charpoly = (unitCellMatrix hN d).charpoly := by
  rw [multiCellMatrix_def, unitCellMatrix_def]; exact springMatrix_charpoly_congr hN d (by omega)

/-- Characteristic polynomial coincidence `(multiCellSubBot hN d 1).charpoly =
(unitCellSubBot hN d).charpoly`. -/
theorem charpoly_multiCellSubBot_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (multiCellSubBot hN d 1).charpoly = (unitCellSubBot hN d).charpoly := by
  rw [multiCellSubBot_eq_springMatrix, unitCellSubBot_eq_springMatrix]
  exact springMatrix_charpoly_congr hN d (by omega)

/-- Characteristic polynomial coincidence `(multiCellSubTop hN d 1).charpoly =
(unitCellSubTop hN d).charpoly`. -/
theorem charpoly_multiCellSubTop_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    (multiCellSubTop hN d 1).charpoly = (unitCellSubTop hN d).charpoly := by
  rw [multiCellSubTop_eq_springMatrix, unitCellSubTop_eq_springMatrix]
  exact springMatrix_charpoly_congr hN (shiftDist hN d) (by omega)

/-- Polynomial dispersion factor
`(X - (1/d₀ + 1/d_{N-1})) c_{K_n}(X) - (1/d_{N-1}^2) c_{K_{n-}}(X) - (1/d₀^2) c_{K_n^-}(X)`. -/
noncomputable def dispersionFactor {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    Polynomial ℝ :=
  (Polynomial.X - Polynomial.C (1 / d ⟨0, by omega⟩ + 1 / d ⟨N - 1, by omega⟩)) *
      (multiCellMatrix hN d n).charpoly -
    Polynomial.C (1 / (d ⟨N - 1, by omega⟩) ^ 2) * (multiCellSubBot hN d n).charpoly -
    Polynomial.C (1 / (d ⟨0, by omega⟩) ^ 2) * (multiCellSubTop hN d n).charpoly

/-- Definitional equation for `dispersionFactor`. -/
theorem dispersionFactor_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    dispersionFactor hN d n =
      (Polynomial.X - Polynomial.C (1 / d ⟨0, by omega⟩ + 1 / d ⟨N - 1, by omega⟩)) *
          (multiCellMatrix hN d n).charpoly -
        Polynomial.C (1 / (d ⟨N - 1, by omega⟩) ^ 2) * (multiCellSubBot hN d n).charpoly -
        Polynomial.C (1 / (d ⟨0, by omega⟩) ^ 2) *
          (multiCellSubTop hN d n).charpoly := by rw [dispersionFactor]

/-- Evaluation of `dispersionFactor` at `ωSq : ℝ`. -/
theorem dispersionFactor_eval {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) (ωSq : ℝ) :
    (dispersionFactor hN d n).eval ωSq =
      (ωSq - (1 / d ⟨0, by omega⟩ + 1 / d ⟨N - 1, by omega⟩)) *
          (multiCellMatrix hN d n).charpoly.eval ωSq -
        (1 / (d ⟨N - 1, by omega⟩) ^ 2) * (multiCellSubBot hN d n).charpoly.eval ωSq -
        (1 / (d ⟨0, by omega⟩) ^ 2) * (multiCellSubTop hN d n).charpoly.eval ωSq := by
  rw [dispersionFactor_def]; simp

end Submatrices

section TransferMatrices

/-- `2 × 2` step transfer matrix `M_j(ω)` at squared frequency `ωSq` and lattice index `j : ℤ`. -/
noncomputable def stepTransferMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s : Fin 2 ↦
    if r = 0 then
      if s = 0 then
        periodicDistZ hN d j *
          (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1) - ωSq)
      else -(periodicDistZ hN d j / periodicDistZ hN d (j - 1))
    else if s = 0 then 1 else 0

/-- Definitional equation for `stepTransferMatrix`. -/
theorem stepTransferMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ) :
    stepTransferMatrix hN d ωSq j =
      Matrix.of fun r s : Fin 2 ↦
        if r = 0 then
          if s = 0 then
            periodicDistZ hN d j *
              (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1) - ωSq)
          else -(periodicDistZ hN d j / periodicDistZ hN d (j - 1))
        else if s = 0 then 1 else 0 := by rw [stepTransferMatrix]

/-- Entrywise evaluation of `stepTransferMatrix`. -/
@[simp, grind =]
theorem stepTransferMatrix_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ)
    (r s : Fin 2) :
    stepTransferMatrix hN d ωSq j r s =
      if r = 0 then
        if s = 0 then
          periodicDistZ hN d j *
            (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1) - ωSq)
        else -(periodicDistZ hN d j / periodicDistZ hN d (j - 1))
      else if s = 0 then 1 else 0 := by rw [stepTransferMatrix_def, Matrix.of_apply]

/-- `N`-periodicity of `stepTransferMatrix` in the site index `j`. -/
@[simp, grind =]
theorem stepTransferMatrix_add {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ) :
    stepTransferMatrix hN d ωSq (j + N) = stepTransferMatrix hN d ωSq j := by
  ext r s
  simp [stepTransferMatrix_apply, show j + (N : ℤ) - 1 = j - 1 + N by ring, periodicDistZ_add]

/-- Determinant of `stepTransferMatrix hN d ωSq j` equals `d_j / d_{j-1}`. -/
@[simp]
theorem det_stepTransferMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ) :
    (stepTransferMatrix hN d ωSq j).det =
      periodicDistZ hN d j / periodicDistZ hN d (j - 1) := by
  rw [Matrix.det_fin_two]; simp [stepTransferMatrix_apply]

/-- Polynomial-entry `2 × 2` step transfer matrix `M_j` over `ℝ[X]`. -/
noncomputable def stepTransferPolyMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  Matrix.of fun r s : Fin 2 ↦
    if r = 0 then
      if s = 0 then
        Polynomial.C (periodicDistZ hN d j) *
          (Polynomial.C (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1)) -
            Polynomial.X)
      else Polynomial.C (-(periodicDistZ hN d j / periodicDistZ hN d (j - 1)))
    else if s = 0 then 1 else 0

/-- Definitional equation for `stepTransferPolyMatrix`. -/
theorem stepTransferPolyMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    stepTransferPolyMatrix hN d j =
      Matrix.of fun r s : Fin 2 ↦
        if r = 0 then
          if s = 0 then
            Polynomial.C (periodicDistZ hN d j) *
              (Polynomial.C (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1)) -
                Polynomial.X)
          else Polynomial.C (-(periodicDistZ hN d j / periodicDistZ hN d (j - 1)))
        else if s = 0 then 1 else 0 := by rw [stepTransferPolyMatrix]

/-- Entrywise evaluation of `stepTransferPolyMatrix`. -/
@[simp, grind =]
theorem stepTransferPolyMatrix_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ)
    (r s : Fin 2) :
    stepTransferPolyMatrix hN d j r s =
      if r = 0 then
        if s = 0 then
          Polynomial.C (periodicDistZ hN d j) *
            (Polynomial.C (1 / periodicDistZ hN d j + 1 / periodicDistZ hN d (j - 1)) -
              Polynomial.X)
        else Polynomial.C (-(periodicDistZ hN d j / periodicDistZ hN d (j - 1)))
      else if s = 0 then 1 else 0 := by rw [stepTransferPolyMatrix_def, Matrix.of_apply]

/-- `N`-periodicity of `stepTransferPolyMatrix` in the site index `j`. -/
@[simp, grind =]
theorem stepTransferPolyMatrix_add {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (j : ℤ) :
    stepTransferPolyMatrix hN d (j + N) = stepTransferPolyMatrix hN d j := by
  ext r s
  simp [stepTransferPolyMatrix_apply, show j + (N : ℤ) - 1 = j - 1 + N by ring, periodicDistZ_add]

/-- Evaluating `stepTransferPolyMatrix hN d j` at `ωSq : ℝ` recovers `stepTransferMatrix`. -/
@[simp]
theorem stepTransferPolyMatrix_map_eval {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (j : ℤ) :
    (stepTransferPolyMatrix hN d j).map (Polynomial.eval ωSq) =
      stepTransferMatrix hN d ωSq j := by
  ext r s; fin_cases r <;> fin_cases s <;> simp

private noncomputable def transferChainPoly {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℝ)
  | 0 => 1
  | m + 1 => stepTransferPolyMatrix hN d (m + 1 : ℕ) * transferChainPoly hN d m

private lemma transferChainPoly_succ {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    transferChainPoly hN d (m + 1) =
      stepTransferPolyMatrix hN d (m + 1 : ℕ) * transferChainPoly hN d m := rfl

private lemma transferChainPoly_add {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    transferChainPoly hN d (m + N) = transferChainPoly hN d m * transferChainPoly hN d N := by
  induction m with
  | zero => simp [transferChainPoly]
  | succ m ih =>
    rw [Nat.succ_add, transferChainPoly_succ, transferChainPoly_succ,
      show ((m + N + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + (N : ℤ) by omega,
      stepTransferPolyMatrix_add, ih, Matrix.mul_assoc]

private lemma transferChainPoly_mul {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    transferChainPoly hN d (n * N) = (transferChainPoly hN d N) ^ n := by
  induction n with
  | zero => simp [transferChainPoly]
  | succ n ih => rw [Nat.succ_mul, transferChainPoly_add, ih, pow_succ]

private lemma transferChainPoly_eq_foldl {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℕ) :
    transferChainPoly hN d k =
      Fin.foldl k (fun acc j ↦ stepTransferPolyMatrix hN d (j.1 + 1 : ℕ) * acc) 1 := by
  induction k with
  | zero => simp [transferChainPoly]
  | succ k ih =>
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rw [← ih]; rfl

/-- Unit-cell transfer matrix over `ℝ[X]`, `T(X) = M_N * ... * M_1`. -/
noncomputable def cellTransferPolyMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  transferChainPoly hN d N

/-- Definitional equation for `cellTransferPolyMatrix`. -/
theorem cellTransferPolyMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    cellTransferPolyMatrix hN d =
      Fin.foldl N (fun acc j ↦ stepTransferPolyMatrix hN d (j.1 + 1 : ℕ) * acc) 1 := by
  rw [cellTransferPolyMatrix]; exact transferChainPoly_eq_foldl hN d N

/-- Unit-cell `2 × 2` transfer matrix `T(ω) = M_N(ω) * ... * M_1(ω)` at squared frequency
`ωSq`. -/
noncomputable def cellTransferMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Fin.foldl N (fun acc j ↦ stepTransferMatrix hN d ωSq (j.1 + 1 : ℕ) * acc) 1

/-- Definitional equation for `cellTransferMatrix`. -/
theorem cellTransferMatrix_def {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    cellTransferMatrix hN d ωSq =
      Fin.foldl N (fun acc j ↦ stepTransferMatrix hN d ωSq (j.1 + 1 : ℕ) * acc) 1 := by
  rw [cellTransferMatrix]

/-- Evaluation of `cellTransferPolyMatrix` at `ωSq` equals `cellTransferMatrix`. -/
theorem cellTransferMatrix_eq_map_cellTransferPolyMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    (ωSq : ℝ) :
    cellTransferMatrix hN d ωSq =
      (cellTransferPolyMatrix hN d).map (Polynomial.evalRingHom ωSq) := by
  rw [cellTransferMatrix_def, cellTransferPolyMatrix_def]
  suffices h : ∀ k : ℕ,
      Fin.foldl k (fun acc j ↦ stepTransferMatrix hN d ωSq (j.1 + 1 : ℕ) * acc) 1 =
        (Fin.foldl k (fun acc j ↦ stepTransferPolyMatrix hN d (j.1 + 1 : ℕ) * acc) 1).map
          (Polynomial.evalRingHom ωSq) from h N
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; simp only [← RingHom.mapMatrix_apply, map_mul]
    simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom,
      stepTransferPolyMatrix_map_eval]

private lemma det_transferChainPoly {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    (m : ℕ) :
    (transferChainPoly hN d m).det =
      Polynomial.C (periodicDistZ hN d m / periodicDistZ hN d 0) := by
  induction m with
  | zero => simp [transferChainPoly, div_self (periodicDistZ_pos hN hd 0).ne']
  | succ m ih =>
    have hstep : (stepTransferPolyMatrix hN d (m + 1 : ℕ)).det =
        Polynomial.C (periodicDistZ hN d (m + 1 : ℕ) / periodicDistZ hN d m) := by
      rw [Matrix.det_fin_two]; simp [stepTransferPolyMatrix_apply]
    rw [transferChainPoly_succ, Matrix.det_mul, hstep, ih, ← Polynomial.C_mul]
    congr 1; exact div_mul_div_cancel₀ (periodicDistZ_pos hN hd m).ne'

/-- Unit-determinant property `det(T(ω)) = 1` when `∀ i, 0 < d i`. -/
@[simp]
theorem det_cellTransferMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    (ωSq : ℝ) :
    (cellTransferMatrix hN d ωSq).det = 1 := by
  rw [cellTransferMatrix_eq_map_cellTransferPolyMatrix, cellTransferPolyMatrix]
  have hdet := det_transferChainPoly hN hd N
  rw [(by simpa using periodicDistZ_add hN d 0 : periodicDistZ hN d (N : ℤ) = periodicDistZ hN d 0),
    div_self (periodicDistZ_pos hN hd 0).ne', map_one] at hdet
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_one]

/-- Characteristic polynomial of `cellTransferMatrix hN d ωSq`:
`c_{T(ω)}(X) = X^2 - tr(T(ω)) X + 1`. -/
theorem charpoly_cellTransferMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    (ωSq : ℝ) :
    (cellTransferMatrix hN d ωSq).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (cellTransferMatrix hN d ωSq).trace * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, det_cellTransferMatrix hN hd, map_one]

/-- One-step transfer matrix action on an infinite-lattice solution `IsFreqSolution`. -/
theorem stepTransferMatrix_mulVec {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) (v : ℤ → ℂ)
    (hv : IsFreqSolution hN d ωSq v) (j : ℤ) :
    (stepTransferMatrix hN d ωSq j).map Complex.ofReal *ᵥ ![v j, v (j - 1)] =
      ![v (j + 1), v j] := by
  have hfj := (isFreqSolution_iff hN d ωSq v).mp hv j
  ext r; fin_cases r
  · simp [Matrix.mulVec, dotProduct, stepTransferMatrix_apply, hfj]; ring
  · simp [Matrix.mulVec, dotProduct, stepTransferMatrix_apply]

/-- Full-unit-cell transfer matrix action on `IsFreqSolution`:
`T(ω) *ᵥ ![v 1, v 0] = ![v (N + 1), v N]`. -/
theorem cellTransferMatrix_mulVec_of_isFreqSolution {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    (ωSq : ℝ) (v : ℤ → ℂ) (hv : IsFreqSolution hN d ωSq v) :
    (cellTransferMatrix hN d ωSq).map Complex.ofReal *ᵥ ![v 1, v 0] =
      ![v (N + 1 : ℕ), v N] := by
  rw [cellTransferMatrix_eq_map_cellTransferPolyMatrix, cellTransferPolyMatrix]
  suffices h : ∀ m : ℕ,
      ((transferChainPoly hN d m).map (Polynomial.evalRingHom ωSq)).map Complex.ofReal *ᵥ
        ![v 1, v 0] = ![v (m + 1 : ℕ), v m] from h N
  intro m; induction m with
  | zero => simp [transferChainPoly]
  | succ m ih =>
    have hmul : (transferChainPoly hN d (m + 1)).map (Polynomial.evalRingHom ωSq) =
        stepTransferMatrix hN d ωSq (m + 1 : ℕ) *
          (transferChainPoly hN d m).map (Polynomial.evalRingHom ωSq) := by
      rw [transferChainPoly_succ, ← RingHom.mapMatrix_apply, map_mul]
      simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom,
        stepTransferPolyMatrix_map_eval]
    have hmap : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
      fun A B ↦ Complex.ofRealHom.mapMatrix.map_mul A B
    rw [hmul, hmap, ← Matrix.mulVec_mulVec, ih,
      show (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 by omega, stepTransferMatrix_mulVec hN d ωSq v hv,
      show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 1 + 1 : ℕ) : ℤ) by omega]

private lemma eq_zero_of_isFreqSolution_zero_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    (ωSq : ℝ) (v : ℤ → ℂ) (hv : IsFreqSolution hN d ωSq v) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    ∀ m : ℕ, v m = 0 := by
  intro m; induction m using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more m ih0 ih1 =>
    have hstep := (isFreqSolution_iff hN d ωSq v).mp hv (m + 1 : ℕ)
    rw [show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by omega,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ih1, ih0] at hstep; simpa using hstep

/-- Every `ωSq`-Floquet solution gives a nonzero eigenvector `![v 1, v 0]` of `T(ω)` with
eigenvalue `e^{iNk}`, making `e^{±iNk}` roots of `(cellTransferMatrix hN d ωSq).charpoly`. -/
theorem isFloquetSolution_eigenvalue_cellTransfer {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq k : ℝ} {v : ℤ → ℂ} (hv : IsFloquetSolution hN d ωSq k v) :
    (![v 1, v 0] : Fin 2 → ℂ) ≠ 0 ∧
      (cellTransferMatrix hN d ωSq).map Complex.ofReal *ᵥ ![v 1, v 0] =
        Complex.exp (Complex.I * N * k) • ![v 1, v 0] ∧
      Polynomial.aeval (Complex.exp (Complex.I * N * k))
        (cellTransferMatrix hN d ωSq).charpoly = 0 ∧
      Polynomial.aeval (Complex.exp (-Complex.I * N * k))
        (cellTransferMatrix hN d ωSq).charpoly = 0 := by
  obtain ⟨hfreq, ⟨j₀, hj₀⟩, hper⟩ := (isFloquetSolution_iff hN d ωSq k v).mp hv
  have hne : (![v 1, v 0] : Fin 2 → ℂ) ≠ 0 := by
    intro h0
    have hnat :=
      eq_zero_of_isFreqSolution_zero_one hN d ωSq v hfreq (congrFun h0 1) (congrFun h0 0)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 ≤ j₀ + (m : ℤ) * N := ⟨j₀.natAbs, by
      have : -j₀ ≤ (j₀.natAbs : ℤ) := by omega
      have : (1 : ℤ) ≤ N := by omega
      nlinarith⟩
    have hshift : ∀ r : ℕ, v (j₀ + (r : ℤ) * N) =
        Complex.exp ((r : ℤ) * (Complex.I * N * k)) * v j₀ := by
      intro r; induction r with
      | zero => simp
      | succ r ihr =>
        rw [show j₀ + ((r + 1 : ℕ) : ℤ) * N = (j₀ + (r : ℤ) * N) + N by push_cast; ring,
          hper, ihr]; push_cast; rw [add_mul, one_mul, Complex.exp_add]; ring
    have hzero : v (j₀ + (m : ℤ) * N) = 0 := by rw [← Int.toNat_of_nonneg hm]; exact hnat _
    rw [hshift m] at hzero; exact (mul_eq_zero.mp hzero).elim (Complex.exp_ne_zero _) hj₀
  have hmul : (cellTransferMatrix hN d ωSq).map Complex.ofReal *ᵥ ![v 1, v 0] =
      Complex.exp (Complex.I * N * k) • ![v 1, v 0] := by
    rw [cellTransferMatrix_mulVec_of_isFreqSolution hN d ωSq v hfreq]
    have h1 := hper 1; have h0 := hper 0
    rw [show (1 : ℤ) + N = (N : ℤ) + 1 by omega] at h1; rw [zero_add] at h0
    ext i; fin_cases i <;> simp [h1, h0]
  have heig : ∀ μ : ℂ, (cellTransferMatrix hN d ωSq).map Complex.ofReal *ᵥ ![v 1, v 0] =
      μ • ![v 1, v 0] → μ ^ 2 - ((cellTransferMatrix hN d ωSq).trace : ℂ) * μ + 1 = 0 := by
    intro μ hμ
    have hsub : (Matrix.scalar (Fin 2) μ - (cellTransferMatrix hN d ωSq).map Complex.ofReal) *ᵥ
        ![v 1, v 0] = 0 := by
      rw [Matrix.sub_mulVec, hμ]; ext i; simp [Matrix.scalar_apply]
    have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨![v 1, v 0], hne, hsub⟩
    have hch := Matrix.eval_charpoly ((cellTransferMatrix hN d ωSq).map Complex.ofReal) μ
    have hcm : ((cellTransferMatrix hN d ωSq).map Complex.ofReal).charpoly =
        (cellTransferMatrix hN d ωSq).charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map (cellTransferMatrix hN d ωSq) Complex.ofRealHom
    rw [hdet, hcm, charpoly_cellTransferMatrix hN hd ωSq] at hch; simpa using hch
  have hroot1 := heig _ hmul
  have hroot2 : Complex.exp (-Complex.I * N * k) ^ 2 -
      ((cellTransferMatrix hN d ωSq).trace : ℂ) * Complex.exp (-Complex.I * N * k) + 1 = 0 := by
    rw [show -Complex.I * N * k = -(Complex.I * N * k) by ring, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero _]; linear_combination hroot1
  refine ⟨hne, hmul, by simpa [charpoly_cellTransferMatrix hN hd ωSq] using hroot1,
    by simpa [charpoly_cellTransferMatrix hN hd ωSq] using hroot2⟩

end TransferMatrices

section DispersionRelations

private noncomputable def prodDist {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∏ r : Fin m, periodicDist hN d (r.1 + 1)

private lemma prodDist_zero {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) : prodDist hN d 0 = 1 := by
  simp [prodDist]

private lemma prodDist_succ {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    prodDist hN d (m + 1) = prodDist hN d m * periodicDist hN d (m + 1) := by
  simp [prodDist, Fin.prod_univ_castSucc]

private lemma prodDist_pos {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (m : ℕ) :
    0 < prodDist hN d m :=
  Finset.prod_pos fun r _ ↦ periodicDist_pos hN hd (r.1 + 1)

private lemma prodDist_N {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) :
    prodDist hN d N = ∏ j : Fin N, d j := by
  rw [prodDist]; have : NeZero N := ⟨by omega⟩
  refine Fintype.prod_equiv (Equiv.addRight (1 : Fin N)) _ _ fun s ↦ ?_
  rw [Equiv.coe_addRight, periodicDist_def]; congr 1; apply Fin.ext; simp [Fin.val_add]

private lemma prodDist_mul {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (n : ℕ) :
    prodDist hN d (n * N) = (∏ j : Fin N, d j) ^ n := by
  induction n with
  | zero => simp [prodDist_zero]
  | succ n ih =>
    rw [Nat.succ_mul, prodDist, Fin.prod_univ_add]
    have hright : (∏ r : Fin N, periodicDist hN d ((Fin.natAdd (n * N) r).1 + 1)) =
        prodDist hN d N := Fintype.prod_congr _ _ fun r ↦ by
      simp [periodicDist_def, show n * N + r.1 + 1 = r.1 + 1 + n * N by omega,
        Nat.add_mul_mod_self_right]
    change prodDist hN d (n * N) * _ = _; rw [hright, ih, prodDist_N hN d, pow_succ]

private lemma prodDist_mul_sub_one {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    prodDist hN d (k * N - 1) * d ⟨0, by omega⟩ = (∏ j : Fin N, d j) ^ k := by
  have hs := prodDist_succ hN d (k * N - 1)
  have hkN : 1 ≤ k * N := by nlinarith
  have hdn : periodicDist hN d (k * N) = d ⟨0, by omega⟩ := by
    rw [periodicDist_def]; exact congrArg d (Fin.ext (Nat.mul_mod_left k N))
  rw [show k * N - 1 + 1 = k * N by omega, prodDist_mul hN d k, hdn] at hs; exact hs.symm

private lemma transfer_step_rec {d1 d2 p0 p1 p2 : ℝ} (hd1 : d1 ≠ 0)
    (A B : Polynomial ℝ) (hp1 : p1 = -p0 * d1) (hp2 : p2 = -p1 * d2) :
    Polynomial.C d2 * (Polynomial.C (1 / d2 + 1 / d1) - Polynomial.X) * (Polynomial.C p1 * A) +
      Polynomial.C (-(d2 / d1)) * (Polynomial.C p0 * B) =
    Polynomial.C p2 *
      ((Polynomial.X - Polynomial.C (1 / d1 + 1 / d2)) * A - Polynomial.C (1 / d1 ^ 2) * B) := by
  have h1 : d2 * (1 / d2 + 1 / d1) * p1 = -(p2 * (1 / d1 + 1 / d2)) := by subst hp2 hp1; ring
  have h2 : d2 * p1 = -p2 := by subst hp2; ring
  have h3 : -(d2 / d1) * p0 = -(p2 * (1 / d1 ^ 2)) := by subst hp2 hp1; field_simp [hd1]
  have hL : Polynomial.C d2 * (Polynomial.C (1 / d2 + 1 / d1) - Polynomial.X) *
      (Polynomial.C p1 * A) + Polynomial.C (-(d2 / d1)) * (Polynomial.C p0 * B) =
      Polynomial.C (d2 * (1 / d2 + 1 / d1) * p1) * A -
        Polynomial.C (d2 * p1) * Polynomial.X * A + Polynomial.C (-(d2 / d1) * p0) * B := by
    simp only [Polynomial.C_mul]; ring
  rw [hL, h1, h2, h3]; simp only [Polynomial.C_neg, Polynomial.C_mul]; ring

private lemma transferChainPoly_col_zero {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (m : ℕ) :
    transferChainPoly hN d m 0 0 =
        Polynomial.C ((-1 : ℝ) ^ m * prodDist hN d m) * (springMatrix hN d m).charpoly ∧
      (1 ≤ m → transferChainPoly hN d m 1 0 =
        Polynomial.C ((-1 : ℝ) ^ (m - 1) * prodDist hN d (m - 1)) *
          (springMatrix hN d (m - 1)).charpoly) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [transferChainPoly, prodDist_zero]
  | one =>
    constructor
    · rw [transferChainPoly_succ, transferChainPoly, Matrix.mul_one, stepTransferPolyMatrix_apply]
      simp only [↓reduceIte, show ((0 + 1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega, periodicDistZ_ofNat]
      rw [prodDist_succ, prodDist_zero, one_mul, springMatrix_charpoly_one, pow_one, neg_one_mul]
      simp only [Polynomial.C_neg, Polynomial.C_add]; ring
    · intro _; rw [transferChainPoly_succ, transferChainPoly]
      simp [stepTransferPolyMatrix_apply, prodDist_zero]
  | more m _ ih1 =>
    constructor
    · rw [transferChainPoly_succ, Matrix.mul_apply, Fin.sum_univ_two, stepTransferPolyMatrix_apply,
        stepTransferPolyMatrix_apply, ih1.1, ih1.2 (by omega)]
      simp only [↓reduceIte, one_ne_zero, show ((m + 2 : ℕ) : ℤ) - 1 = (m + 1 : ℕ) by omega,
        periodicDistZ_ofNat, show m + 1 - 1 = m by omega]
      rw [springMatrix_charpoly_add_two, show m + 1 + 1 = m + 2 by omega]
      refine transfer_step_rec (periodicDist_pos hN hd (m + 1)).ne' _ _ ?_ ?_ <;>
        (rw [prodDist_succ, pow_succ]; ring)
    · intro _; rw [transferChainPoly_succ, Matrix.mul_apply, Fin.sum_univ_two,
        stepTransferPolyMatrix_apply, stepTransferPolyMatrix_apply]
      simpa using ih1.1

private lemma transferChainPoly_col_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (m : ℕ) :
    let E' : ℕ → Polynomial ℝ := fun k ↦
      if k = 0 then 0 else (springMatrix hN (shiftDist hN d) (k - 1)).charpoly
    (1 ≤ m → transferChainPoly hN d m 0 1 =
        Polynomial.C ((-1 : ℝ) ^ m * prodDist hN d m / periodicDist hN d 0) * E' m) ∧
      (1 ≤ m → transferChainPoly hN d m 1 1 =
        Polynomial.C ((-1 : ℝ) ^ (m - 1) * prodDist hN d (m - 1) / periodicDist hN d 0) *
          E' (m - 1)) := by
  intro E'
  have hEadd : ∀ k : ℕ,
      E' (k + 2) = (Polynomial.X - Polynomial.C (1 / periodicDist hN d (k + 1) +
        1 / periodicDist hN d (k + 2))) * E' (k + 1) -
        Polynomial.C (1 / (periodicDist hN d (k + 1)) ^ 2) * E' k := by
    intro k; rcases k with _ | r
    · simp [E', springMatrix_charpoly_one, periodicDist_shiftDist]
    · simp only [E', show r + 1 + 2 ≠ 0 by omega, show r + 1 + 1 ≠ 0 by omega,
        show r + 1 ≠ 0 by omega, ↓reduceIte]
      rw [show r + 1 + 2 - 1 = r + 2 by omega, show r + 1 + 1 - 1 = r + 1 by omega,
        show r + 1 - 1 = r by omega, springMatrix_charpoly_add_two]
      simp [periodicDist_shiftDist]
  induction m using Nat.twoStepInduction with
  | zero => constructor <;> intro hm <;> omega
  | one =>
    constructor
    · intro _; rw [transferChainPoly_succ, transferChainPoly, Matrix.mul_one,
        stepTransferPolyMatrix_apply]
      simp only [↓reduceIte, show ((0 + 1 : ℕ) : ℤ) - 1 = (0 : ℕ) by omega, periodicDistZ_ofNat,
        E', one_ne_zero, prodDist_succ, prodDist_zero, one_mul]
      rw [Nat.sub_self, springMatrix_charpoly_zero, mul_one]; congr 1; ring
    · intro _; rw [transferChainPoly_succ, transferChainPoly]
      simp [stepTransferPolyMatrix_apply, E']
  | more m _ ih1 =>
    constructor
    · intro _; rw [transferChainPoly_succ, Matrix.mul_apply, Fin.sum_univ_two,
        stepTransferPolyMatrix_apply, stepTransferPolyMatrix_apply,
        ih1.1 (by omega), ih1.2 (by omega)]
      simp only [↓reduceIte, one_ne_zero, show ((m + 2 : ℕ) : ℤ) - 1 = (m + 1 : ℕ) by omega,
        periodicDistZ_ofNat, show m + 1 - 1 = m by omega, hEadd m]
      rw [show m + 1 + 1 = m + 2 by omega]
      refine transfer_step_rec (periodicDist_pos hN hd (m + 1)).ne' _ _ ?_ ?_ <;>
        (rw [prodDist_succ, pow_succ]; ring)
    · intro _; rw [transferChainPoly_succ, Matrix.mul_apply, Fin.sum_univ_two,
        stepTransferPolyMatrix_apply, stepTransferPolyMatrix_apply]
      simpa using ih1.1 (by omega)

private lemma trace_transferChainPoly_mul_N {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {n : ℕ} (hn : 1 ≤ n) :
    (transferChainPoly hN d (n * N)).trace =
      Polynomial.C ((-1 : ℝ) ^ (n * N) * (∏ j : Fin N, d j) ^ n) * dispersionFactor hN d n := by
  have hm2 : 2 ≤ n * N := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k, n * N = k + 2 := ⟨n * N - 2, by omega⟩
  rw [Matrix.trace_fin_two, (transferChainPoly_col_zero hN hd (n * N)).1,
    (transferChainPoly_col_one hN hd (n * N)).2 (by omega)]
  simp only [show n * N - 1 ≠ 0 by omega, ↓reduceIte]
  have hchar : (springMatrix hN d (n * N)).charpoly =
      (Polynomial.X - Polynomial.C (1 / d ⟨0, by omega⟩ + 1 / d ⟨N - 1, by omega⟩)) *
          (multiCellMatrix hN d n).charpoly -
        Polynomial.C (1 / (d ⟨N - 1, by omega⟩) ^ 2) * (multiCellSubBot hN d n).charpoly := by
    rw [springMatrix_charpoly_congr hN d hk, springMatrix_charpoly_add_two, multiCellMatrix_def,
      multiCellSubBot_eq_springMatrix]
    have hkt : k + 1 = (n - 1) * N + (N - 1) := by
      have : (n - 1) * N + N = n * N := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left N hn)]
      omega
    have hd1 : periodicDist hN d (k + 1) = d ⟨N - 1, by omega⟩ := by
      rw [periodicDist_def]
      exact congrArg d (Fin.ext (by
        dsimp only; rw [hkt, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]))
    have hd2 : periodicDist hN d (k + 2) = d ⟨0, by omega⟩ := by
      rw [periodicDist_def, ← hk]; exact congrArg d (Fin.ext (Nat.mul_mod_left n N))
    rw [hd1, hd2, add_comm (1 / d ⟨N - 1, by omega⟩),
      springMatrix_charpoly_congr hN d (by omega : k + 1 = n * N - 1),
      springMatrix_charpoly_congr hN d (by omega : k = n * N - 2)]
  rw [hchar, springMatrix_charpoly_congr hN (shiftDist hN d) (by omega : n * N - 1 - 1 = n * N - 2),
    ← multiCellSubTop_eq_springMatrix hN d n, prodDist_mul hN d n]
  have hd0_eq : periodicDist hN d 0 = d ⟨0, by omega⟩ := by
    rw [periodicDist_def]; exact congrArg d (Fin.ext (Nat.zero_mod N))
  have hc_sub : (-1 : ℝ) ^ (n * N - 1) * prodDist hN d (n * N - 1) / periodicDist hN d 0 =
      -((-1 : ℝ) ^ (n * N) * (∏ j : Fin N, d j) ^ n * (1 / (d ⟨0, by omega⟩) ^ 2)) := by
    rw [hd0_eq, ← prodDist_mul_sub_one hN d hn,
      show (-1 : ℝ) ^ (n * N) = (-1 : ℝ) ^ (n * N - 1 + 1) by congr 1; omega, pow_succ]
    field_simp [(hd ⟨0, by omega⟩).ne']
  rw [hc_sub, dispersionFactor_def]; simp only [Polynomial.C_neg, Polynomial.C_mul]; ring

/-- Trace of the `n`-th power of `cellTransferMatrix`:
`tr(T(ω)^n) = (-1)^(nN) (∏ d_j)^n dispersionFactor_n(ω^2)` for `1 ≤ n`. -/
theorem trace_pow_cellTransferMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    (ωSq : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((cellTransferMatrix hN d ωSq) ^ n).trace =
      (-1 : ℝ) ^ (n * N) * (∏ j : Fin N, d j) ^ n * (dispersionFactor hN d n).eval ωSq := by
  rw [cellTransferMatrix_eq_map_cellTransferPolyMatrix, cellTransferPolyMatrix,
    ← RingHom.mapMatrix_apply, ← map_pow, ← transferChainPoly_mul,
    RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, trace_transferChainPoly_mul_N hN hd hn]
  simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]

/-- Characteristic polynomial factorization for doubled unit cells:
`c_{K_{2n}}(X) = c_{K_n}(X) * dispersionFactor_n(X)` for `1 ≤ n`. -/
theorem multiCell_double_charpoly {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {n : ℕ} (hn : 1 ≤ n) :
    (multiCellMatrix hN d (2 * n)).charpoly =
      (multiCellMatrix hN d n).charpoly * dispersionFactor hN d n := by
  let A := transferChainPoly hN d (n * N)
  have hsq10 : (A ^ 2) 1 0 = A 1 0 * A.trace := by
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two]; ring
  have hA2 : A ^ 2 = transferChainPoly hN d ((2 * n) * N) := by
    dsimp only [A]
    rw [transferChainPoly_mul, ← pow_mul, mul_comm n 2, ← transferChainPoly_mul, mul_assoc]
  have hL : (A ^ 2) 1 0 =
      Polynomial.C ((-1 : ℝ) ^ (2 * n * N - 1) * prodDist hN d (2 * n * N - 1)) *
        (multiCellMatrix hN d (2 * n)).charpoly := by
    rw [hA2, (transferChainPoly_col_zero hN hd (2 * n * N)).2 (by nlinarith), multiCellMatrix_def]
  have hR1 : A 1 0 =
      Polynomial.C ((-1 : ℝ) ^ (n * N - 1) * prodDist hN d (n * N - 1)) *
        (multiCellMatrix hN d n).charpoly := by
    dsimp only [A]
    rw [(transferChainPoly_col_zero hN hd (n * N)).2 (by nlinarith), multiCellMatrix_def]
  rw [hL, hR1, trace_transferChainPoly_mul_N hN hd hn] at hsq10
  have hprod_eq : prodDist hN d (n * N - 1) * (∏ j : Fin N, d j) ^ n =
      prodDist hN d (2 * n * N - 1) := by
    apply mul_right_cancel₀ (hd ⟨0, by omega⟩).ne'
    rw [mul_right_comm, prodDist_mul_sub_one hN d hn, prodDist_mul_sub_one hN d (by omega),
      two_mul, pow_add]
  have hcoeff_ne :
      Polynomial.C ((-1 : ℝ) ^ (2 * n * N - 1) * prodDist hN d (2 * n * N - 1)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr <|
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (prodDist_pos hN hd _).ne'
  apply mul_left_cancel₀ hcoeff_ne; rw [hsq10]
  have hc_mul : Polynomial.C ((-1 : ℝ) ^ (2 * n * N - 1) * prodDist hN d (2 * n * N - 1)) =
      Polynomial.C ((-1 : ℝ) ^ (n * N - 1) * prodDist hN d (n * N - 1)) *
        Polynomial.C ((-1 : ℝ) ^ (n * N) * (∏ j : Fin N, d j) ^ n) := by
    rw [← Polynomial.C_mul]; congr 1
    have hpow : (-1 : ℝ) ^ (n * N - 1) * (-1 : ℝ) ^ (n * N) = (-1 : ℝ) ^ (2 * n * N - 1) := by
      have : 1 ≤ n * N := by nlinarith
      rw [← pow_add]; congr 1; rw [show 2 * n * N = n * N + n * N by ring]; omega
    rw [← hprod_eq, ← hpow]; ring
  rw [hc_mul]; ring

private noncomputable def blochTridiag {m : ℕ} (d : Fin (m + 2) → ℝ) (ωSq : ℝ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.tridiagonalMatrix
    (fun j ↦ 1 / (d ⟨j % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ))
    (fun i ↦ (ωSq : ℂ) - (1 / (d ⟨i % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ) +
      1 / (d ⟨(i + (m + 2) - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ)))
    (fun i ↦ 1 / (d ⟨i % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ)) (m + 2)

private lemma blochTridiag_apply {m : ℕ} (d : Fin (m + 2) → ℝ) (ωSq : ℝ) (i j : Fin (m + 2)) :
    blochTridiag d ωSq i j =
      if i.1 = j.1 then (ωSq : ℂ) - (1 / (d i : ℂ) +
        1 / (d ⟨(i.1 + (m + 2) - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ))
      else if i.1 + 1 = j.1 then 1 / (d i : ℂ)
      else if i.1 = j.1 + 1 then 1 / (d j : ℂ) else 0 := by
  rw [blochTridiag, Matrix.tridiagonalMatrix_apply]
  have hi : (⟨i.1 % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hj : (⟨j.1 % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = j :=
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [hi, hj]

private lemma blochTridiag_transpose {m : ℕ} (d : Fin (m + 2) → ℝ) (ωSq : ℝ) :
    (blochTridiag d ωSq)ᵀ = blochTridiag d ωSq := by
  rw [blochTridiag, Matrix.tridiagonalMatrix_transpose]

private lemma blochTridiag_submatrix_succ_apply {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ)
    (i j : Fin (N - 1)) :
    let d' : Fin ((N - 2) + 2) → ℝ := fun r ↦ d ⟨r.1, by omega⟩
    blochTridiag d' ωSq ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ =
      Complex.ofReal ((Matrix.scalar (Fin (N - 1)) ωSq - unitCellMatrix hN d) i j) := by
  intro d'; have hi := i.isLt; have hj := j.isLt
  have hmod : (i.1 + 1 + (N - 2 + 2) - 1) % (N - 2 + 2) = i.1 := by
    rw [show i.1 + 1 + (N - 2 + 2) - 1 = i.1 + (N - 2 + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hp : ∀ (k : ℕ) (hk : k < N), periodicDist hN d k = d ⟨k, hk⟩ := fun k hk ↦ by
    rw [periodicDist_def]; exact congrArg d (Fin.ext (Nat.mod_eq_of_lt hk))
  rw [blochTridiag_apply]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, unitCellMatrix_def, springMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hd_mod : d' ⟨(i.1 + 1 + (N - 2 + 2) - 1) % (N - 2 + 2), Nat.mod_lt _ (by omega)⟩ =
        d' ⟨i.1, by omega⟩ := congrArg d' (Fin.ext hmod)
    simp only [↓reduceIte, Matrix.diagonal_apply_eq, hp i.1 (by omega), hp (i.1 + 1) (by omega),
      hd_mod, d']; push_cast; ring
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right (by omega : ¬ i.1 + 1 = j.1 + 1), Matrix.diagonal_apply_ne _ hij, zero_sub,
      ite_eq_right hne]
    by_cases h1 : i.1 + 1 = j.1
    · rw [ite_eq_left (by omega : i.1 + 1 + 1 = j.1 + 1), ite_eq_left h1, hp (i.1 + 1) (by omega)]
      simp [d']
    · rw [ite_eq_right (by omega : ¬ i.1 + 1 + 1 = j.1 + 1), ite_eq_right h1]
      by_cases h2 : i.1 = j.1 + 1
      · rw [ite_eq_left (by omega : i.1 + 1 = j.1 + 1 + 1), ite_eq_left h2, hp (j.1 + 1) (by omega)]
        simp [d']
      · rw [ite_eq_right (by omega : ¬ i.1 + 1 = j.1 + 1 + 1), ite_eq_right h2]; simp

private lemma det_sub_matrix_of_eq {k n : ℕ} (hk : k = n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ωSq : ℝ) (M : Matrix (Fin k) (Fin k) ℂ)
    (hM : ∀ i j : Fin k, M i j = Complex.ofReal
      ((Matrix.scalar (Fin n) ωSq - A) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)) :
    M.det = Complex.ofReal (A.charpoly.eval ωSq) := by
  rcases hk with rfl
  have heq : M = Complex.ofRealHom.mapMatrix (Matrix.scalar (Fin k) ωSq - A) := by
    ext i j; exact hM i j
  rw [heq, ← Complex.ofRealHom.map_det, ← Matrix.eval_charpoly]; rfl

private lemma ofReal_scalar_sub_eq {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin b) ℝ) (f : Fin b → Fin a) (hf : Function.Injective f)
    (hAB : ∀ i j, B i j = A (f i) (f j)) (ωSq : ℝ) (i j : Fin b) :
    Complex.ofReal ((Matrix.scalar (Fin a) ωSq - A) (f i) (f j)) =
      Complex.ofReal ((Matrix.scalar (Fin b) ωSq - B) i j) := by
  simp [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hf.eq_iff, hAB]

private lemma det_blochTridiag {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    let d' : Fin ((N - 2) + 2) → ℝ := fun i ↦ d ⟨i.1, by omega⟩
    (blochTridiag d' ωSq).det =
      ((ωSq : ℂ) - (1 / (d ⟨0, by omega⟩ : ℂ) + 1 / (d ⟨N - 1, by omega⟩ : ℂ))) *
          Complex.ofReal ((unitCellMatrix hN d).charpoly.eval ωSq) -
        (1 / (d ⟨0, by omega⟩ : ℂ) ^ 2) *
          Complex.ofReal ((unitCellSubTop hN d).charpoly.eval ωSq) := by
  intro d'; let m := N - 2
  rw [Matrix.det_succ_row_zero]
  have hsum : (∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * blochTridiag d' ωSq 0 j *
      ((blochTridiag d' ωSq).submatrix Fin.succ j.succAbove).det) =
      blochTridiag d' ωSq 0 0 *
        ((blochTridiag d' ωSq).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det -
      blochTridiag d' ωSq 0 1 *
        ((blochTridiag d' ωSq).submatrix Fin.succ (1 : Fin (m + 2)).succAbove).det := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail : (∑ j : Fin m, (-1 : ℂ) ^ (j.succ.succ : ℕ) * blochTridiag d' ωSq 0 j.succ.succ *
        ((blochTridiag d' ωSq).submatrix Fin.succ j.succ.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [blochTridiag_apply, Fin.val_zero, Fin.val_succ, Fin.val_succ,
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    rw [htail, add_zero, (Fin.ext (by simp [Nat.mod_eq_of_lt (by dsimp [m]; omega : 1 < m + 2)]) :
      (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)))]; simp; ring
  have hA00 : blochTridiag d' ωSq 0 0 =
      (ωSq : ℂ) - (1 / (d ⟨0, by omega⟩ : ℂ) + 1 / (d ⟨N - 1, by omega⟩ : ℂ)) := by
    rw [blochTridiag_apply]; simp only [Fin.val_zero, ↓reduceIte, zero_add, d']
    congr 3; exact congrArg (fun x : ℝ ↦ (x : ℂ)) (congrArg d (Fin.ext (by
      dsimp only; rw [Nat.mod_eq_of_lt (by dsimp [m]; omega)]; dsimp [m]; omega)))
  have hA01 : blochTridiag d' ωSq 0 1 = 1 / (d ⟨0, by omega⟩ : ℂ) := by
    rw [blochTridiag_apply, Fin.val_zero, Fin.val_one]; simp [d']
  have hsub0 : ((blochTridiag d' ωSq).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det =
      Complex.ofReal ((unitCellMatrix hN d).charpoly.eval ωSq) :=
    det_sub_matrix_of_eq (by omega) (unitCellMatrix hN d) ωSq _ fun i j ↦
      blochTridiag_submatrix_succ_apply hN d ωSq ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  let M := (blochTridiag d' ωSq).submatrix Fin.succ (1 : Fin (m + 2)).succAbove
  have h0s : (1 : Fin (m + 2)).succAbove 0 = 0 :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))
  have hM : M.det = (1 / (d ⟨0, by omega⟩ : ℂ)) *
      Complex.ofReal ((unitCellSubTop hN d).charpoly.eval ωSq) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h0v : ((0 : Fin (m + 2)) : ℕ) = 0 := rfl
    have htail : (∑ i : Fin m, (-1 : ℂ) ^ (i.succ : ℕ) * M i.succ 0 *
        (M.submatrix i.succ.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [M, Matrix.submatrix_apply, h0s, blochTridiag_apply, Fin.val_succ, h0v]
        split_ifs <;> first | contradiction | (exfalso; omega) | simp
    have hM00 : M 0 0 = 1 / (d ⟨0, by omega⟩ : ℂ) := by
      simp only [M, Matrix.submatrix_apply, h0s]
      rw [blochTridiag_apply, Fin.val_succ, h0v]; simp [d']
    have hsubM : (M.submatrix (0 : Fin (m + 1)).succAbove Fin.succ).det =
        Complex.ofReal ((unitCellSubTop hN d).charpoly.eval ωSq) := by
      refine det_sub_matrix_of_eq (by omega) (unitCellSubTop hN d) ωSq _ fun i j ↦ ?_
      have hsj : (1 : Fin (m + 2)).succAbove j.succ = j.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp))
      rw [Matrix.submatrix_apply]; dsimp only [M]
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, hsj]
      change blochTridiag d' ωSq ⟨i.1 + 1 + 1, by dsimp [m]; omega⟩
        ⟨j.1 + 1 + 1, by dsimp [m]; omega⟩ = _
      rw [blochTridiag_submatrix_succ_apply hN d ωSq ⟨i.1 + 1, by dsimp [m]; omega⟩
        ⟨j.1 + 1, by dsimp [m]; omega⟩]
      exact ofReal_scalar_sub_eq (unitCellMatrix hN d) (unitCellSubTop hN d)
        (fun r : Fin (N - 2) ↦ ⟨r.1 + 1, by omega⟩)
        (fun r s hrs ↦ Fin.ext (by simpa [Fin.ext_iff] using hrs))
        (fun r s ↦ unitCellSubTop_apply hN d r s) ωSq ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hM00, hsubM]
  rw [hsum, hA00, hA01, hsub0, hM]; ring

private lemma det_blochTridiag_updateCol_single {m : ℕ} (d : Fin (m + 2) → ℝ) (ωSq : ℝ) (c : ℂ) :
    ((blochTridiag d ωSq).updateCol 0 (Pi.single (Fin.last (m + 1)) c)).det =
      -((-1 : ℂ) ^ (m + 2) * (∏ r : Fin (m + 1), 1 / (d r.castSucc : ℂ)) * c) := by
  let C := (blochTridiag d ωSq).updateCol 0 (Pi.single (Fin.last (m + 1)) c)
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
  have hhead : (∑ i : Fin (m + 1), (-1 : ℂ) ^ (i.castSucc : ℕ) * C i.castSucc 0 *
      (C.submatrix i.castSucc.succAbove Fin.succ).det) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [C, (Fin.castSucc_lt_last i).ne]
  have hlow : (C.submatrix (Fin.last (m + 1)).succAbove Fin.succ).IsLowerTriangular := by
    intro r c' hrc; have hlt : r.1 < c'.1 := hrc
    simp only [C, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateCol_apply,
      ite_eq_right (Fin.succ_ne_zero c')]
    rw [blochTridiag_apply, Fin.val_castSucc, Fin.val_succ,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdet_low : (C.submatrix (Fin.last (m + 1)).succAbove Fin.succ).det =
      ∏ r : Fin (m + 1), 1 / (d r.castSucc : ℂ) := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [C, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateCol_apply,
      ite_eq_right (Fin.succ_ne_zero r)]
    rw [blochTridiag_apply, Fin.val_castSucc, Fin.val_succ,
      ite_eq_right (by omega : r.1 ≠ r.1 + 1), ite_eq_left rfl]
  rw [hhead, zero_add, hdet_low]
  simp only [Matrix.updateCol_apply, ↓reduceIte, Pi.single_eq_same, Fin.val_last,
    show (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ (m + 2)) by rw [pow_succ]; ring]; ring

private lemma det_blochTridiag_updateRowCol_wrap {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    (k ωSq : ℝ) :
    let m := N - 2
    let d' : Fin (m + 2) → ℝ := fun i ↦ d ⟨i.1, by omega⟩
    let v0 : Fin (m + 2) → ℂ := Pi.single (Fin.last (m + 1))
      ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (-Complex.I * N * k))
    let w0 : Fin (m + 2) → ℂ := Pi.single (Fin.last (m + 1))
      ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (Complex.I * N * k))
    (((blochTridiag d' ωSq).updateRow 0 v0).updateCol 0 w0).det =
      -(1 / (d ⟨N - 1, by omega⟩ : ℂ) ^ 2) *
        Complex.ofReal ((unitCellSubBot hN d).charpoly.eval ωSq) := by
  intro m d' v0 w0
  let W := ((blochTridiag d' ωSq).updateRow 0 v0).updateCol 0 w0
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  have hne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  have hhead1 : (∑ j : Fin (m + 1), (-1 : ℂ) ^ (j.castSucc : ℕ) * W 0 j.castSucc *
      (W.submatrix Fin.succ j.castSucc.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj0 : j.castSucc = 0
      · simp [W, hj0, w0, hne0.symm]
      · simp [W, hj0, v0, (Fin.castSucc_lt_last j).ne]
  let S := W.submatrix Fin.succ (Fin.last (m + 1)).succAbove
  have hS : S.det = (-1 : ℂ) ^ m *
      ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (Complex.I * N * k)) *
      Complex.ofReal ((unitCellSubBot hN d).charpoly.eval ωSq) := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_castSucc]
    have hhead2 : (∑ i : Fin m, (-1 : ℂ) ^ (i.castSucc : ℕ) * S i.castSucc 0 *
        (S.submatrix i.castSucc.succAbove Fin.succ).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : i.castSucc.succ ≠ Fin.last (m + 1) :=
          fun h ↦ by have := congrArg Fin.val h; simp [Fin.last] at this; omega
        simp [S, W, w0, hne]
    have hsubS : (S.submatrix (Fin.last m).succAbove Fin.succ).det =
        Complex.ofReal ((unitCellSubBot hN d).charpoly.eval ωSq) := by
      refine det_sub_matrix_of_eq (by omega) (unitCellSubBot hN d) ωSq _ fun i j ↦ ?_
      have hcol_ne0 : j.succ.castSucc ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
      rw [Matrix.submatrix_apply]; dsimp only [S]
      rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_last]; dsimp only [W]
      rw [Matrix.updateCol_apply, ite_eq_right hcol_ne0, Matrix.updateRow_apply,
        ite_eq_right (Fin.succ_ne_zero _)]
      change blochTridiag d' ωSq ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ = _
      rw [blochTridiag_submatrix_succ_apply hN d ωSq ⟨i.1, by omega⟩ ⟨j.1, by omega⟩]
      exact ofReal_scalar_sub_eq (unitCellMatrix hN d) (unitCellSubBot hN d)
        (Fin.castLE (by omega)) (Fin.castLE_injective _)
        (fun r s ↦ unitCellSubBot_apply hN d r s) ωSq ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [hhead2, zero_add, hsubS]
    simp [S, W, (Fin.ext (by simp [Fin.last]) : (Fin.last m).succ = Fin.last (m + 1)), w0]
  rw [hhead1, zero_add, hS]
  simp only [Matrix.updateCol_apply, ite_eq_right hne0, Matrix.updateRow_apply, ↓reduceIte,
    v0, Pi.single_eq_same, Fin.val_last]
  have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  have hexp : Complex.exp (-Complex.I * N * k) * Complex.exp (Complex.I * N * k) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [show (-1 : ℂ) ^ (m + 1) * (1 / (d ⟨N - 1, by omega⟩ : ℂ) *
      Complex.exp (-Complex.I * N * k)) * ((-1 : ℂ) ^ m * (1 / (d ⟨N - 1, by omega⟩ : ℂ) *
      Complex.exp (Complex.I * N * k)) * Complex.ofReal ((unitCellSubBot hN d).charpoly.eval ωSq))
      = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m) * (Complex.exp (-Complex.I * N * k) *
        Complex.exp (Complex.I * N * k)) * (1 / (d ⟨N - 1, by omega⟩ : ℂ) ^ 2) *
        Complex.ofReal ((unitCellSubBot hN d).charpoly.eval ωSq) by ring, hsign, hexp]; ring

private lemma ite_three_eq {α : Type*} [AddCommMonoid α] (P Q R : Prop)
    [Decidable P] [Decidable Q] [Decidable R] (hPQ : P → ¬ Q) (hPR : P → ¬ R) (hQR : Q → ¬ R)
    (a b c : α) :
    (if P then a else if Q then b else if R then c else 0) =
      (if P then a else 0) + (if Q then b else 0) + (if R then c else 0) := by
  by_cases hP : P
  · simp [hP, hPQ hP, hPR hP]
  · by_cases hQ : Q
    · simp [hP, hQ, hQR hQ]
    · by_cases hR : R <;> simp [hP, hQ, hR]

private lemma bloch_split_det {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k ωSq : ℝ) :
    let m := N - 2
    let d' : Fin (m + 2) → ℝ := fun i ↦ d ⟨i.1, by omega⟩
    let A0 := blochTridiag d' ωSq
    let v0 : Fin (m + 2) → ℂ := Pi.single (Fin.last (m + 1))
      ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (-Complex.I * N * k))
    let w0 : Fin (m + 2) → ℂ := Pi.single (Fin.last (m + 1))
      ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (Complex.I * N * k))
    ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det =
      A0.det + (A0.updateCol 0 w0).det + (A0.updateRow 0 v0).det +
        ((A0.updateRow 0 v0).updateCol 0 w0).det := by
  intro m d' A0 v0 w0
  let e : Fin (m + 2) ≃ Fin N := finCongr (by omega)
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    ((ωSq : ℂ) • 1 - blochMatrix hN d k).submatrix e e
  have hBdet : ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det = B.det :=
    (Matrix.det_submatrix_equiv_self e _).symm
  have hlast_ne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) :=
    fun h ↦ by have := congrArg Fin.val h; simp at this
  have hwrap : ∀ (x y : Fin (m + 2)) (s : ℝ),
      (if (⟨y.1, by omega⟩ : Fin N) = ⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ then
        (1 / (d ⟨x.1, by omega⟩ : ℂ)) *
          (if x.1 + 1 = N then Complex.exp (Complex.I * N * s) else 1) else 0) =
      (if x.1 + 1 = y.1 then 1 / (d' x : ℂ) else 0) +
        (if y = 0 then (Pi.single (Fin.last (m + 1))
          ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (Complex.I * N * s)) :
          Fin (m + 2) → ℂ) x else 0) := by
    intro x y s; by_cases hw : x.1 + 1 = N
    · have hxlast : x = Fin.last (m + 1) := Fin.ext (by simp [Fin.last]; omega)
      by_cases hy0 : y = 0
      · subst hy0
        have hcond : (⟨0, by omega⟩ : Fin N) = ⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hw, Nat.mod_self])
        simp [hcond, hxlast, show m + 1 + 1 = N by dsimp [m]; omega, show N ≠ 0 by omega,
          (Fin.ext (by dsimp [m]; omega) : (⟨m + 1, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩)]
      · have hcond : (⟨y.1, by omega⟩ : Fin N) ≠ ⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          fun h ↦ hy0 <| Fin.ext (by
            have := Fin.ext_iff.mp h; dsimp at this; rw [hw, Nat.mod_self] at this; exact this)
        simp [hcond, hy0, show x.1 + 1 ≠ y.1 by omega]
    · have hmod : (x.1 + 1) % N = x.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hxlast : x ≠ Fin.last (m + 1) := fun h ↦ by
        have := Fin.ext_iff.mp h; simp [Fin.last] at this; omega
      have hwy : (if y = 0 then (Pi.single (Fin.last (m + 1)) ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) *
          Complex.exp (Complex.I * N * s)) : Fin (m + 2) → ℂ) x else 0) = 0 := by simp [hxlast]
      rw [hwy, add_zero, ite_eq_right hw, mul_one]
      by_cases hxy : x.1 + 1 = y.1
      · have hcond : (⟨y.1, by omega⟩ : Fin N) = ⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [hmod, hxy])
        simp [hcond, hxy, d']
      · have hcond : (⟨y.1, by omega⟩ : Fin N) ≠ ⟨(x.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ :=
          fun h ↦ hxy (by
            have := Fin.ext_iff.mp h; dsimp at this; rw [hmod] at this; exact this.symm)
        simp [hcond, hxy]
  have hm_eq : m + 2 = N := by dsimp [m]; omega
  have hB_entry : ∀ i j : Fin (m + 2), B i j = A0 i j +
      (if i = 0 then v0 j else 0) + (if j = 0 then w0 i else 0) := by
    intro i j
    change ((ωSq : ℂ) • 1 - blochMatrix hN d k) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = _
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole,
      blochMatrix_apply, A0, blochTridiag_apply]
    have hdiag : (if (⟨i.1, by omega⟩ : Fin N) = ⟨j.1, by omega⟩ then (ωSq : ℂ) else 0) -
        (if (⟨i.1, by omega⟩ : Fin N) = ⟨j.1, by omega⟩ then 1 / (d ⟨i.1, by omega⟩ : ℂ) +
          1 / (d ⟨(i.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ : ℂ) else 0) =
        if i.1 = j.1 then (ωSq : ℂ) - (1 / (d' i : ℂ) +
          1 / (d' ⟨(i.1 + (m + 2) - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : ℂ)) else 0 := by
      by_cases hij : i.1 = j.1
      · have hdm : d ⟨(j.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩ =
            d ⟨(j.1 + (m + 2) - 1) % (m + 2), by
              have := Nat.mod_lt (j.1 + (m + 2) - 1) (by omega : 0 < m + 2); omega⟩ :=
          congrArg d (Fin.ext (congrArg₂ (· % ·) (by omega) hm_eq.symm))
        simp only [hij, ↓reduceIte, d']; rw [hdm]
      · have hij' : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ :=
          fun h ↦ hij ((Fin.ext_iff (n := N)).mp h)
        simp [hij, hij']
    have hnext := hwrap i j k; have hprev := hwrap j i (-k)
    simp only [show Complex.I * N * (-k : ℝ) = -Complex.I * N * k by push_cast; ring,
      show (j.1 + 1 = i.1) ↔ (i.1 = j.1 + 1) from eq_comm] at hprev
    rw [← sub_add, ← sub_add, hdiag, hnext, hprev,
      ite_three_eq (i.1 = j.1) (i.1 + 1 = j.1) (i.1 = j.1 + 1) (by omega) (by omega) (by omega)]
    change _ = _ + (if i = 0 then v0 j else 0) + (if j = 0 then w0 i else 0)
    simp only [v0, w0]; ring
  let M1 := B.updateRow 0 (A0 0); let M2 := B.updateRow 0 v0
  have hrow_det : B.det = M1.det + M2.det := by
    rw [show B = M1.updateRow 0 (A0 0 + v0) by ext i j; by_cases hi : i = 0 <;>
          simp [M1, hi, hB_entry, w0, hlast_ne0.symm],
        Matrix.det_updateRow_add,
        show M1.updateRow 0 (A0 0) = M1 by ext i j; by_cases hi : i = 0 <;> simp [M1, hi],
        show M1.updateRow 0 v0 = M2 by ext i j; by_cases hi : i = 0 <;> simp [M1, M2, hi]]
  have hsplitCol : ∀ (X R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ),
      (∀ i j, X i j = if j = 0 then R i 0 + w0 i else R i j) →
      X.det = R.det + (R.updateCol 0 w0).det := fun X R hXR ↦ by
    rw [show X = R.updateCol 0 ((fun i ↦ R i 0) + w0) by
          ext i j; by_cases hj : j = 0 <;> simp [hj, hXR],
        Matrix.det_updateCol_add,
        show R.updateCol 0 (fun i ↦ R i 0) = R by ext i j; by_cases hj : j = 0 <;> simp [hj]]
  have hM1_det := hsplitCol M1 A0 fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [M1, hi, hj, hB_entry, w0, hlast_ne0.symm]
  have hM2_det := hsplitCol M2 (A0.updateRow 0 v0) fun i j ↦ by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [M2, hi, hj, hB_entry, w0, hlast_ne0.symm]
  rw [hBdet, hrow_det, hM1_det, hM2_det]; ring

/-- Exact Bloch dispersion determinant identity:
`det(ω² I_N - K̃(k)) = dispersionFactor₁(ω²) - 2 ((-1)^N / ∏ d_j) cos(Nk)`. -/
theorem det_blochMatrix_eq_dispersionFactor {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k ωSq : ℝ) :
    ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det =
      ((dispersionFactor hN d 1).eval ωSq : ℝ) -
        2 * ((-1 : ℂ) ^ N / (∏ j : Fin N, (d j : ℂ))) * Real.cos (N * k) := by
  let m := N - 2; let d' : Fin (m + 2) → ℝ := fun i ↦ d ⟨i.1, by omega⟩
  have hN_eq : m + 2 = N := by omega
  have hprod_all : (∏ r : Fin (m + 1), 1 / (d' r.castSucc : ℂ)) *
      (1 / (d ⟨N - 1, by omega⟩ : ℂ)) = 1 / (∏ j : Fin N, (d j : ℂ)) := by
    have hsplit : (∏ j : Fin N, (1 / (d j : ℂ))) =
        (∏ r : Fin (m + 1), 1 / (d' r.castSucc : ℂ)) * (1 / (d ⟨N - 1, by omega⟩ : ℂ)) := by
      have he : (∏ j : Fin N, (1 / (d j : ℂ))) = ∏ j : Fin (m + 2), 1 / (d' j : ℂ) :=
        (Fintype.prod_equiv (finCongr hN_eq) _ _ fun j ↦ by dsimp [d']; congr 2).symm
      rw [he, Fin.prod_univ_castSucc]; simp [d', Fin.last, show m + 1 = N - 1 by omega]
    rw [← hsplit, Finset.prod_div_distrib, Finset.prod_const_one]
  let v0 : Fin (m + 2) → ℂ := Pi.single (Fin.last (m + 1))
    ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (-Complex.I * N * k))
  have hcol := det_blochTridiag_updateCol_single d' ωSq
    ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (Complex.I * N * k))
  have htr : ((blochTridiag d' ωSq).updateRow 0 v0)ᵀ = (blochTridiag d' ωSq)ᵀ.updateCol 0 v0 := by
    ext i j; by_cases hj : j = 0 <;> simp [hj]
  have hrow : ((blochTridiag d' ωSq).updateRow 0 v0).det =
      -((-1 : ℂ) ^ (m + 2) * (∏ r : Fin (m + 1), 1 / (d' r.castSucc : ℂ)) *
        ((1 / (d ⟨N - 1, by omega⟩ : ℂ)) * Complex.exp (-Complex.I * N * k))) := by
    rw [← Matrix.det_transpose, htr, blochTridiag_transpose]
    exact det_blochTridiag_updateCol_single d' ωSq _
  rw [bloch_split_det hN d k ωSq, det_blochTridiag hN d ωSq, hcol, hrow,
    det_blochTridiag_updateRowCol_wrap hN d k ωSq]
  have hdisp : (((dispersionFactor hN d 1).eval ωSq : ℝ) : ℂ) =
      ((ωSq : ℂ) - (1 / (d ⟨0, by omega⟩ : ℂ) + 1 / (d ⟨N - 1, by omega⟩ : ℂ))) *
          (((unitCellMatrix hN d).charpoly.eval ωSq : ℝ) : ℂ) -
        (1 / (d ⟨N - 1, by omega⟩ : ℂ) ^ 2) * (((unitCellSubBot hN d).charpoly.eval ωSq : ℝ) : ℂ) -
        (1 / (d ⟨0, by omega⟩ : ℂ) ^ 2) * (((unitCellSubTop hN d).charpoly.eval ωSq : ℝ) : ℂ) := by
    rw [dispersionFactor_eval, charpoly_multiCellMatrix_one, charpoly_multiCellSubBot_one,
      charpoly_multiCellSubTop_one]; push_cast; ring
  have hcos : (2 : ℂ) * (Real.cos (N * k) : ℂ) =
      Complex.exp (Complex.I * N * k) + Complex.exp (-Complex.I * N * k) := by
    rw [Complex.ofReal_cos, Complex.two_cos]; congr 2 <;> push_cast <;> ring
  rw [hdisp, hN_eq, show 2 * ((-1 : ℂ) ^ N / (∏ j : Fin N, (d j : ℂ))) * (Real.cos (N * k) : ℂ) =
      (-1 : ℂ) ^ N * (1 / (∏ j : Fin N, (d j : ℂ))) * (2 * (Real.cos (N * k) : ℂ)) by
        rw [div_eq_mul_one_div]; ring, hcos, ← hprod_all]; ring

/-- When `ωSq ∈ spectrum ℝ (blochMatrix hN d k)`, `cos(N * k)` equals both
`(1/2) (-1)^N (∏ d_j) dispersionFactor₁(ωSq)` and `(1/2) tr(T(ω))`. -/
theorem cos_mul_eq_dispersion_trace {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {k ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (blochMatrix hN d k)) :
    Real.cos (N * k) =
        (1 / 2 : ℝ) * (-1 : ℝ) ^ N * (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq ∧
      Real.cos (N * k) = (1 / 2 : ℝ) * (cellTransferMatrix hN d ωSq).trace := by
  have hdet_r : (dispersionFactor hN d 1).eval ωSq -
      2 * ((-1 : ℝ) ^ N / ∏ j : Fin N, d j) * Real.cos (N * k) = 0 :=
    Complex.ofReal_injective (by
      have h := (mem_spectrum_blochMatrix_iff_det hN d k ωSq).mp hω
      rw [det_blochMatrix_eq_dispersionFactor] at h; push_cast at h ⊢; exact h)
  have hprod_ne : (∏ j : Fin N, d j) ≠ 0 := (Finset.prod_pos fun j _ ↦ hd j).ne'
  have h1 : 2 * (-1 : ℝ) ^ N * Real.cos (N * k) =
      (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq := by
    have h0 := sub_eq_zero.mp hdet_r; field_simp [hprod_ne] at h0 ⊢; linarith
  have hsq : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hcos1 : Real.cos (N * k) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ N * (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq := by
    linear_combination (1 / 2 : ℝ) * (-1 : ℝ) ^ N * h1 - Real.cos (N * k) * hsq
  have htr := trace_pow_cellTransferMatrix hN hd ωSq (n := 1) le_rfl
  simp only [pow_one, one_mul] at htr; exact ⟨hcos1, by rw [hcos1, htr]; ring⟩

/-- Dispersion cosine formula when `c_K(ωSq) ≠ 0`. -/
theorem cos_mul_eq_charpoly_ratio {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {k ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (blochMatrix hN d k))
    (hcK : (unitCellMatrix hN d).charpoly.eval ωSq ≠ 0) :
    Real.cos (N * k) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ N *
        ((multiCellMatrix hN d 2).charpoly.eval ωSq / (unitCellMatrix hN d).charpoly.eval ωSq) *
        (∏ j : Fin N, d j) := by
  have hfac := congrArg (fun p : Polynomial ℝ ↦ p.eval ωSq) (multiCell_double_charpoly hN hd le_rfl)
  simp only [Polynomial.eval_mul, charpoly_multiCellMatrix_one] at hfac
  rw [hfac, mul_div_cancel_left₀ _ hcK, (cos_mul_eq_dispersion_trace hN hd hω).1]; ring

/-- Limit interpretation of `c_{K_2}(t) / c_K(t)` as `t → ωSq` along `{t | c_K(t) ≠ 0}`. -/
theorem tendsto_charpoly_ratio_dispersionFactor {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    Filter.Tendsto
      (fun t ↦ (multiCellMatrix hN d 2).charpoly.eval t / (unitCellMatrix hN d).charpoly.eval t)
      (nhdsWithin ωSq {t : ℝ | (unitCellMatrix hN d).charpoly.eval t ≠ 0})
      (nhds ((dispersionFactor hN d 1).eval ωSq)) := by
  refine Filter.Tendsto.congr' ?_ (dispersionFactor hN d 1).continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hfac := congrArg (fun p : Polynomial ℝ ↦ p.eval t) (multiCell_double_charpoly hN hd le_rfl)
  simp only [Polynomial.eval_mul, charpoly_multiCellMatrix_one] at hfac
  rw [hfac, mul_div_cancel_left₀ _ ht]

private lemma cayleyHamilton_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma trace_pow_eq_chebyshevC {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hdet : M.det = 1) (n : ℕ) :
    (M ^ n).trace = (Polynomial.Chebyshev.C R n).eval M.trace := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Matrix.trace_fin_two]
  | one => simp
  | more n ih0 ih1 =>
    have hpow : M ^ (n + 2) = M.trace • M ^ (n + 1) - M ^ n := by
      rw [add_comm n 2, pow_add, cayleyHamilton_fin_two M, hdet, one_smul, sub_mul, one_mul,
        Matrix.smul_mul, ← pow_succ']
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ih0, ih1]
    push_cast; rw [Polynomial.Chebyshev.C_add_two]; simp

/-- Generalized multi-cell dispersion relation: when `ωSq ∈ spectrum ℝ (blochMatrix hN d k)`,
for every `n ≥ 1`, `cos(nNk) = (1/2) (-1)^{nN} (∏ d_j)^n dispersionFactor_n(ωSq)`. -/
theorem generalized_dispersion_cosine {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {k ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (blochMatrix hN d k)) {n : ℕ} (hn : 1 ≤ n) :
    Real.cos ((n : ℝ) * N * k) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ (n * N) * (∏ j : Fin N, d j) ^ n *
        (dispersionFactor hN d n).eval ωSq := by
  have htr_n : ((cellTransferMatrix hN d ωSq) ^ n).trace = 2 * Real.cos ((n : ℝ) * N * k) := by
    have h := (cos_mul_eq_dispersion_trace hN hd hω).2
    rw [trace_pow_eq_chebyshevC _ (det_cellTransferMatrix hN hd ωSq),
      show (cellTransferMatrix hN d ωSq).trace = 2 * Real.cos (N * k) by linarith,
      Polynomial.Chebyshev.C_two_mul_real_cos]; push_cast; ring_nf
  linarith [trace_pow_cellTransferMatrix hN hd ωSq hn]

/-- Spectral band membership equivalence: `ωSq ∈ ⋃ k, σ(K̃(k))` iff `|tr(T(ω))| ≤ 2`. -/
theorem isInPeriodicBand_iff_abs_trace_le_two {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsInPeriodicBand hN d ωSq ↔ |(cellTransferMatrix hN d ωSq).trace| ≤ 2 := by
  rw [isInPeriodicBand_iff]; constructor
  · rintro ⟨k, hk⟩
    have h := (cos_mul_eq_dispersion_trace hN hd hk).2
    rw [show (cellTransferMatrix hN d ωSq).trace = 2 * Real.cos (N * k) by linarith, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.abs_cos_le_one (N * k)]
  · intro hle
    have hhalf : |(1 / 2 : ℝ) * (cellTransferMatrix hN d ωSq).trace| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    obtain ⟨hlo, hhi⟩ := abs_le.mp hhalf
    let k : ℝ := Real.arccos ((1 / 2 : ℝ) * (cellTransferMatrix hN d ωSq).trace) / N
    have hcos : Real.cos (N * k) = (1 / 2 : ℝ) * (cellTransferMatrix hN d ωSq).trace := by
      dsimp [k]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.cos_arccos hlo hhi]
    have htr_disp : (cellTransferMatrix hN d ωSq).trace =
        (-1 : ℝ) ^ N * (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq := by
      simpa using trace_pow_cellTransferMatrix hN hd ωSq (n := 1) le_rfl
    have hdet0 : ((ωSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - blochMatrix hN d k).det = 0 := by
      rw [det_blochMatrix_eq_dispersionFactor, hcos, htr_disp]
      have hprod_ne : (∏ j : Fin N, (d j : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_prod] using
          Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun j _ ↦ hd j).ne'
      have hsq : ((-1 : ℂ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm N 2, pow_mul]; norm_num
      push_cast; field_simp [hprod_ne]; rw [hsq]; ring
    exact ⟨k, (mem_spectrum_blochMatrix_iff_det hN d k ωSq).mpr hdet0⟩

private lemma abs_neg_one_pow_mul (k : ℕ) (a : ℝ) :
    |(-1 : ℝ) ^ k * a| = 2 * |(1 / 2 : ℝ) * a| := by
  rw [show (-1 : ℝ) ^ k * a = (-1 : ℝ) ^ k * (2 * ((1 / 2 : ℝ) * a)) by ring, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Band-gap inequality equivalence: `ωSq` lies outside the periodic spectrum iff
`1 < |(1/2) (∏ d_j) dispersionFactor₁(ωSq)|`. -/
theorem not_isInPeriodicBand_iff_bandGap_ineq {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    ¬ IsInPeriodicBand hN d ωSq ↔
      1 < |(1 / 2 : ℝ) * (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq| := by
  rw [isInPeriodicBand_iff_abs_trace_le_two hN hd, not_le]
  have htr : (cellTransferMatrix hN d ωSq).trace =
      (-1 : ℝ) ^ N * (∏ j : Fin N, d j) * (dispersionFactor hN d 1).eval ωSq := by
    simpa using trace_pow_cellTransferMatrix hN hd ωSq (n := 1) le_rfl
  rw [htr, mul_assoc ((-1 : ℝ) ^ N), abs_neg_one_pow_mul, ← mul_assoc]
  constructor <;> intro h <;> linarith

private lemma abs_chebyshevC_gt_two {t : ℝ} (ht : 2 < |t|) (n : ℕ) :
    2 < |(Polynomial.Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).eval t| ∧
      |(Polynomial.Chebyshev.C ℝ (n : ℤ)).eval t| <
        |(Polynomial.Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).eval t| := by
  induction n with
  | zero =>
    simp only [zero_add, Nat.cast_one, Polynomial.Chebyshev.C_one, Polynomial.eval_X,
      CharP.cast_eq_zero, Polynomial.Chebyshev.C_zero, Polynomial.eval_ofNat, Nat.abs_ofNat]
    exact ⟨ht, ht⟩
  | succ n ih =>
    have hC : (Polynomial.Chebyshev.C ℝ ((n + 2 : ℕ) : ℤ)).eval t =
        t * (Polynomial.Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).eval t -
          (Polynomial.Chebyshev.C ℝ (n : ℤ)).eval t := by
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, Polynomial.Chebyshev.C_add_two]; simp
    have htri := abs_sub_abs_le_abs_sub (t * (Polynomial.Chebyshev.C ℝ ((n + 1 : ℕ) : ℤ)).eval t)
      ((Polynomial.Chebyshev.C ℝ (n : ℤ)).eval t)
    rw [← hC, abs_mul] at htri
    have hmul := mul_lt_mul_of_pos_right ht (show 0 < |(Polynomial.Chebyshev.C ℝ
      ((n + 1 : ℕ) : ℤ)).eval t| by linarith [ih.1])
    exact ⟨by linarith [ih.1, ih.2], by linarith [ih.2]⟩

/-- Multi-cell band-gap inequality: if `ωSq` lies outside the periodic spectrum, then
`1 < |(1/2) (∏ d_j)^n dispersionFactor_n(ωSq)|` for every `n ≥ 1`. -/
theorem abs_dispersionFactor_gt_of_not_isInPeriodicBand {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hgap : ¬ IsInPeriodicBand hN d ωSq) {n : ℕ}
    (hn : 1 ≤ n) :
    1 < |(1 / 2 : ℝ) * (∏ j : Fin N, d j) ^ n * (dispersionFactor hN d n).eval ωSq| := by
  have ht : 2 < |(cellTransferMatrix hN d ωSq).trace| :=
    lt_of_not_ge ((isInPeriodicBand_iff_abs_trace_le_two hN hd ωSq).not.mp hgap)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hCm := (abs_chebyshevC_gt_two ht m).1
  rw [← trace_pow_eq_chebyshevC _ (det_cellTransferMatrix hN hd ωSq) (m + 1),
    trace_pow_cellTransferMatrix hN hd ωSq hn, mul_assoc ((-1 : ℝ) ^ ((m + 1) * N)),
    abs_neg_one_pow_mul, ← mul_assoc] at hCm; linarith

/-- If an eigenvalue of `K_{2^q}` falls in a periodic band gap (`¬ IsInPeriodicBand`), then it
is already an eigenvalue of the single-unit-cell matrix `K`. -/
theorem prop_pow_two_bandGap {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {ωSq : ℝ} (q : ℕ) (hmem : ωSq ∈ spectrum ℝ (multiCellMatrix hN d (2 ^ q)))
    (hgap : ¬ IsInPeriodicBand hN d ωSq) :
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) := by
  induction q with
  | zero =>
    rw [mem_spectrum_real_iff_isRoot_charpoly, Polynomial.IsRoot] at hmem ⊢
    simpa [charpoly_multiCellMatrix_one] using hmem
  | succ q ih =>
    have h2q_ge : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    have hroot : (multiCellMatrix hN d (2 ^ (q + 1))).charpoly.eval ωSq = 0 :=
      (mem_spectrum_real_iff_isRoot_charpoly _ _).mp hmem
    rw [show 2 ^ (q + 1) = 2 * 2 ^ q by rw [pow_succ, mul_comm],
      multiCell_double_charpoly hN hd h2q_ge, Polynomial.eval_mul] at hroot
    have hdisp_ne : (dispersionFactor hN d (2 ^ q)).eval ωSq ≠ 0 := fun h0 ↦ by
      have hgt := abs_dispersionFactor_gt_of_not_isInPeriodicBand hN hd hgap h2q_ge
      rw [h0, mul_zero, abs_zero] at hgt; linarith
    exact ih ((mem_spectrum_real_iff_isRoot_charpoly _ _).mpr
      ((mul_eq_zero.mp hroot).resolve_right hdisp_ne))

end DispersionRelations

end Papers.arxiv_2501_05402
