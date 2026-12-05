module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFiveConfigs
public import Papers.arxiv_2506_05861.GirthFiveDodecahedron

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Girth-Five Negative-Determinant Submatrices & Degree-One Obstruction (`arXiv:2506.05861v1`)

This module formalizes the explicit negative-determinant principal submatrices of `M(G)` used in
Section 5 (`girth5X.tex`) of Krystal Guo and Gordon F. Royle, *"Cubic graphs with no eigenvalues in
the interval (-2,0)"* (`arXiv:2506.05861v1`), together with `mMatrix` submatrix evaluation lemmas
and Lemma `notx0x2x3x4x8x10x12` (`girth5X.tex:103-130`):

1. **Negative-determinant submatrices**:
   - `girth5DegOneSubmatrix` (`8 × 8`, `det = -4`, `girth5X.tex:114-128`),
   - `girth5X9X11Submatrix` (`5 × 5`, `det = -12`, `girth5X.tex:377-387`) and
     `girth5X9AltSubmatrix` (`7 × 7`, `det = -13`),
   - `girth5X5X6Submatrix` (`7 × 7`, `det = -36`, `girth5X.tex:249-261`) and
     `girth5X5X6AltSubmatrix` (`6 × 6`, `det = -16`).
2. **Lemma `notx0x2x3x4x8x10x12`** (`girth5X.tex:103-130`): no vertex of `S = V(Cor(C))` has degree
   `1` in `(thickeningSubgraph G S).coe` (`degree_ne_one_thickeningSubgraph_girth5Corona`), ruling
   out configurations `X₀, X₂, X₃, X₄, X₈, X₁₀, X₁₂` (`not_girth5Config_x0_x2_x3_x4_x8_x10_x12`).

## Main declarations

- `Papers.«arxiv-2506.05861».girth5DegOneSubmatrix`,
  `Papers.«arxiv-2506.05861».det_girth5DegOneSubmatrix`: `8 × 8` degree-`1` obstruction matrix.
- `Papers.«arxiv-2506.05861».girth5X9X11Submatrix`,
  `Papers.«arxiv-2506.05861».det_girth5X9X11Submatrix`,
  `Papers.«arxiv-2506.05861».girth5X9AltSubmatrix`,
  `Papers.«arxiv-2506.05861».det_girth5X9AltSubmatrix`: `X₉`/`X₁₁` obstruction matrices.
- `Papers.«arxiv-2506.05861».girth5X5X6Submatrix`,
  `Papers.«arxiv-2506.05861».det_girth5X5X6Submatrix`,
  `Papers.«arxiv-2506.05861».girth5X5X6AltSubmatrix`,
  `Papers.«arxiv-2506.05861».det_girth5X5X6AltSubmatrix`: `X₅`/`X₆` obstruction matrices.
- `Papers.«arxiv-2506.05861».not_girth5Config_x0_x2_x3_x4_x8_x10_x12`,
  `Papers.«arxiv-2506.05861».degree_ne_one_thickeningSubgraph_girth5Corona`: Lemma
  `notx0x2x3x4x8x10x12`.

## Source correspondence

- `girth5X.tex` (`103-130`, `\label{notx0x2x3x4x8x10x12}`): `girth5DegOneSubmatrix`,
  `degree_ne_one_thickeningSubgraph_girth5Corona`, `not_girth5Config_x0_x2_x3_x4_x8_x10_x12`.
- `girth5X.tex` (`249-261`, `377-387`): `girth5X5X6Submatrix`, `girth5X9X11Submatrix`.

-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

/-! ### 1. Negative-Determinant Submatrices and `mMatrix` Entry Helpers -/

section SubmatrixDeterminants

private lemma det_eq_of_lu {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℝ)
    (hL_tri : ∀ i j : Fin n, i < j → L i j = 0) (hL_diag : ∀ i, L i i = 1)
    (hU_tri : ∀ i j : Fin n, j < i → U i j = 0) (hmul : L * U = A) :
    A.det = ∏ i : Fin n, U i i := by
  have hL : L.IsLowerTriangular := fun i j h ↦ hL_tri i j h
  have hU : U.IsUpperTriangular := fun i j h ↦ hU_tri i j h
  rw [← hmul, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hU]
  simp [hL_diag]

/-- The `8 × 8` principal submatrix of `M(G)` around a degree-`1` corona vertex
(`girth5X.tex:114-126`). -/
def girth5DegOneSubmatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of ![![3, 2, 1, 1, 2, 2, 1, 1], ![2, 3, 2, 1, 1, 1, 0, 0],
    ![1, 2, 3, 2, 1, 0, 0, 0], ![1, 1, 2, 3, 2, 0, 0, 0],
    ![2, 1, 1, 2, 3, 1, 0, 0], ![2, 1, 0, 0, 1, 3, 2, 2],
    ![1, 0, 0, 0, 0, 2, 3, 1], ![1, 0, 0, 0, 0, 2, 1, 3]]

/-- Definitional expansion of `girth5DegOneSubmatrix`. -/
theorem girth5DegOneSubmatrix_def :
    girth5DegOneSubmatrix =
      Matrix.of ![![3, 2, 1, 1, 2, 2, 1, 1], ![2, 3, 2, 1, 1, 1, 0, 0],
        ![1, 2, 3, 2, 1, 0, 0, 0], ![1, 1, 2, 3, 2, 0, 0, 0],
        ![2, 1, 1, 2, 3, 1, 0, 0], ![2, 1, 0, 0, 1, 3, 2, 2],
        ![1, 0, 0, 0, 0, 2, 3, 1], ![1, 0, 0, 0, 0, 2, 1, 3]] := rfl

/-- Entrywise evaluation of `girth5DegOneSubmatrix`. -/
@[simp, grind =]
theorem girth5DegOneSubmatrix_apply (i j : Fin 8) :
    girth5DegOneSubmatrix i j =
      ![![(3 : ℝ), 2, 1, 1, 2, 2, 1, 1], ![2, 3, 2, 1, 1, 1, 0, 0],
        ![1, 2, 3, 2, 1, 0, 0, 0], ![1, 1, 2, 3, 2, 0, 0, 0],
        ![2, 1, 1, 2, 3, 1, 0, 0], ![2, 1, 0, 0, 1, 3, 2, 2],
        ![1, 0, 0, 0, 0, 2, 3, 1], ![1, 0, 0, 0, 0, 2, 1, 3]] i j := rfl

/-- `det girth5DegOneSubmatrix = -4` (`girth5X.tex:128`). -/
theorem det_girth5DegOneSubmatrix : girth5DegOneSubmatrix.det = -4 := by
  let L : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0, 0, 0],
      ![1 / 3, 4 / 5, 1, 0, 0, 0, 0, 0], ![1 / 3, 1 / 5, 7 / 8, 1, 0, 0, 0, 0],
      ![2 / 3, -1 / 5, 3 / 8, 7 / 11, 1, 0, 0, 0],
      ![2 / 3, -1 / 5, -1 / 4, -2 / 11, -1 / 9, 1, 0, 0],
      ![1 / 3, -2 / 5, 1 / 8, -3 / 11, -7 / 9, 10 / 13, 1, 0],
      ![1 / 3, -2 / 5, 1 / 8, -3 / 11, -7 / 9, 10 / 13, -7 / 6, 1]]
  let U : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
    ![![3, 2, 1, 1, 2, 2, 1, 1], ![0, 5 / 3, 4 / 3, 1 / 3, -1 / 3, -1 / 3, -2 / 3, -2 / 3],
      ![0, 0, 8 / 5, 7 / 5, 3 / 5, -2 / 5, 1 / 5, 1 / 5],
      ![0, 0, 0, 11 / 8, 7 / 8, -1 / 4, -3 / 8, -3 / 8],
      ![0, 0, 0, 0, 9 / 11, -1 / 11, -7 / 11, -7 / 11],
      ![0, 0, 0, 0, 0, 13 / 9, 10 / 9, 10 / 9],
      ![0, 0, 0, 0, 0, 0, 12 / 13, -14 / 13], ![0, 0, 0, 0, 0, 0, 0, -1 / 3]]
  rw [det_eq_of_lu girth5DegOneSubmatrix L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [L, U, girth5DegOneSubmatrix, Matrix.mul_apply, Fin.sum_univ_succ])]
  norm_num [U, Fin.prod_univ_succ]

/-- The `5 × 5` principal submatrix of `M(G)` in Lemma `notx9x11` (`girth5X.tex:377-386`). -/
def girth5X9X11Submatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![3, 2, 1, 1, 0], ![2, 3, 2, 0, 1], ![1, 2, 3, 0, 0],
    ![1, 0, 0, 3, 2], ![0, 1, 0, 2, 3]]

/-- Definitional expansion of `girth5X9X11Submatrix`. -/
theorem girth5X9X11Submatrix_def :
    girth5X9X11Submatrix =
      Matrix.of ![![3, 2, 1, 1, 0], ![2, 3, 2, 0, 1], ![1, 2, 3, 0, 0],
        ![1, 0, 0, 3, 2], ![0, 1, 0, 2, 3]] := rfl

/-- Entrywise evaluation of `girth5X9X11Submatrix`. -/
@[simp, grind =]
theorem girth5X9X11Submatrix_apply (i j : Fin 5) :
    girth5X9X11Submatrix i j =
      ![![(3 : ℝ), 2, 1, 1, 0], ![2, 3, 2, 0, 1], ![1, 2, 3, 0, 0],
        ![1, 0, 0, 3, 2], ![0, 1, 0, 2, 3]] i j := rfl

/-- `det girth5X9X11Submatrix = -12` (`girth5X.tex:387`). -/
theorem det_girth5X9X11Submatrix : girth5X9X11Submatrix.det = -12 := by
  let L : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0], ![1 / 3, 4 / 5, 1, 0, 0],
      ![1 / 3, -2 / 5, 1 / 8, 1, 0], ![0, 3 / 5, -1 / 2, 20 / 19, 1]]
  let U : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
    ![![3, 2, 1, 1, 0], ![0, 5 / 3, 4 / 3, -2 / 3, 1], ![0, 0, 8 / 5, 1 / 5, -4 / 5],
      ![0, 0, 0, 19 / 8, 5 / 2], ![0, 0, 0, 0, -12 / 19]]
  rw [det_eq_of_lu girth5X9X11Submatrix L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [L, U, girth5X9X11Submatrix, Matrix.mul_apply, Fin.sum_univ_succ])]
  norm_num [U, Fin.prod_univ_succ]

/-- The `7 × 7` principal submatrix of `M(G)` on `(u₀, u₄, v₁, v₂, v₃, v₄, w₃₄)` for `X₉`. -/
def girth5X9AltSubmatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![![3, 2, 1, 0, 0, 1, 1], ![2, 3, 0, 0, 1, 2, 1], ![1, 0, 3, 0, 0, 0, 0],
    ![0, 0, 0, 3, 1, 0, 0], ![0, 1, 0, 1, 3, 1, 2], ![1, 2, 0, 0, 1, 3, 2],
    ![1, 1, 0, 0, 2, 2, 3]]

/-- Definitional expansion of `girth5X9AltSubmatrix`. -/
theorem girth5X9AltSubmatrix_def :
    girth5X9AltSubmatrix =
      Matrix.of ![![3, 2, 1, 0, 0, 1, 1], ![2, 3, 0, 0, 1, 2, 1], ![1, 0, 3, 0, 0, 0, 0],
        ![0, 0, 0, 3, 1, 0, 0], ![0, 1, 0, 1, 3, 1, 2], ![1, 2, 0, 0, 1, 3, 2],
        ![1, 1, 0, 0, 2, 2, 3]] := rfl

/-- Entrywise evaluation of `girth5X9AltSubmatrix`. -/
@[simp, grind =]
theorem girth5X9AltSubmatrix_apply (i j : Fin 7) :
    girth5X9AltSubmatrix i j =
      ![![(3 : ℝ), 2, 1, 0, 0, 1, 1], ![2, 3, 0, 0, 1, 2, 1], ![1, 0, 3, 0, 0, 0, 0],
        ![0, 0, 0, 3, 1, 0, 0], ![0, 1, 0, 1, 3, 1, 2], ![1, 2, 0, 0, 1, 3, 2],
        ![1, 1, 0, 0, 2, 2, 3]] i j := rfl

/-- `det girth5X9AltSubmatrix = -13`. -/
theorem det_girth5X9AltSubmatrix : girth5X9AltSubmatrix.det = -13 := by
  let L : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0, 0], ![1 / 3, -2 / 5, 1, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0], ![0, 3 / 5, 1 / 6, 1 / 3, 1, 0, 0],
      ![1 / 3, 4 / 5, 1 / 12, 0, 1 / 12, 1, 0], ![1 / 3, 1 / 5, -1 / 12, 0, 11 / 12, 91 / 113, 1]]
  let U : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![3, 2, 1, 0, 0, 1, 1], ![0, 5 / 3, -2 / 3, 0, 1, 4 / 3, 1 / 3],
      ![0, 0, 12 / 5, 0, 2 / 5, 1 / 5, -1 / 5], ![0, 0, 0, 3, 1, 0, 0],
      ![0, 0, 0, 0, 2, 1 / 6, 11 / 6], ![0, 0, 0, 0, 0, 113 / 72, 91 / 72],
      ![0, 0, 0, 0, 0, 0, -13 / 113]]
  rw [det_eq_of_lu girth5X9AltSubmatrix L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [L, U, girth5X9AltSubmatrix, Matrix.mul_apply, Fin.sum_univ_succ])]
  norm_num [U, Fin.prod_univ_succ]

/-- The `7 × 7` principal submatrix of `M(G)` in Lemma `notx5x6` (`girth5X.tex:249-259`). -/
def girth5X5X6Submatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![![3, 2, 1, 1, 0, 0, 0], ![2, 3, 0, 2, 0, 1, 0], ![1, 0, 3, 0, 2, 0, 0],
    ![1, 2, 0, 3, 0, 0, 0], ![0, 0, 2, 0, 3, 0, 1], ![0, 1, 0, 0, 0, 3, 2],
    ![0, 0, 0, 0, 1, 2, 3]]

/-- Definitional expansion of `girth5X5X6Submatrix`. -/
theorem girth5X5X6Submatrix_def :
    girth5X5X6Submatrix =
      Matrix.of ![![3, 2, 1, 1, 0, 0, 0], ![2, 3, 0, 2, 0, 1, 0], ![1, 0, 3, 0, 2, 0, 0],
        ![1, 2, 0, 3, 0, 0, 0], ![0, 0, 2, 0, 3, 0, 1], ![0, 1, 0, 0, 0, 3, 2],
        ![0, 0, 0, 0, 1, 2, 3]] := rfl

/-- Entrywise evaluation of `girth5X5X6Submatrix`. -/
@[simp, grind =]
theorem girth5X5X6Submatrix_apply (i j : Fin 7) :
    girth5X5X6Submatrix i j =
      ![![(3 : ℝ), 2, 1, 1, 0, 0, 0], ![2, 3, 0, 2, 0, 1, 0], ![1, 0, 3, 0, 2, 0, 0],
        ![1, 2, 0, 3, 0, 0, 0], ![0, 0, 2, 0, 3, 0, 1], ![0, 1, 0, 0, 0, 3, 2],
        ![0, 0, 0, 0, 1, 2, 3]] i j := rfl

/-- `det girth5X5X6Submatrix = -36` (`girth5X.tex:261`). -/
theorem det_girth5X5X6Submatrix : girth5X5X6Submatrix.det = -36 := by
  let L : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0, 0], ![1 / 3, -2 / 5, 1, 0, 0, 0, 0],
      ![1 / 3, 4 / 5, 1 / 12, 1, 0, 0, 0], ![0, 0, 5 / 6, -2 / 19, 1, 0, 0],
      ![0, 3 / 5, 1 / 6, -10 / 19, -8 / 25, 1, 0], ![0, 0, 0, 0, 19 / 25, 29 / 22, 1]]
  let U : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![3, 2, 1, 1, 0, 0, 0], ![0, 5 / 3, -2 / 3, 4 / 3, 0, 1, 0],
      ![0, 0, 12 / 5, 1 / 5, 2, 2 / 5, 0], ![0, 0, 0, 19 / 12, -1 / 6, -5 / 6, 0],
      ![0, 0, 0, 0, 25 / 19, -8 / 19, 1], ![0, 0, 0, 0, 0, 44 / 25, 58 / 25],
      ![0, 0, 0, 0, 0, 0, -9 / 11]]
  rw [det_eq_of_lu girth5X5X6Submatrix L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [L, U, girth5X5X6Submatrix, Matrix.mul_apply, Fin.sum_univ_succ])]
  norm_num [U, Fin.prod_univ_succ]

/-- Companion `6 × 6` principal submatrix of `M(G)` for the `M(v₃, v₀₁) = 1` branch of `X₅`/`X₆`.
-/
def girth5X5X6AltSubmatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![3, 2, 0, 1, 1, 0], ![2, 3, 1, 2, 0, 0], ![0, 1, 3, 0, 1, 2],
    ![1, 2, 0, 3, 0, 0], ![1, 0, 1, 0, 3, 0], ![0, 0, 2, 0, 0, 3]]

/-- Definitional expansion of `girth5X5X6AltSubmatrix`. -/
theorem girth5X5X6AltSubmatrix_def :
    girth5X5X6AltSubmatrix =
      Matrix.of ![![3, 2, 0, 1, 1, 0], ![2, 3, 1, 2, 0, 0], ![0, 1, 3, 0, 1, 2],
        ![1, 2, 0, 3, 0, 0], ![1, 0, 1, 0, 3, 0], ![0, 0, 2, 0, 0, 3]] := rfl

/-- Entrywise evaluation of `girth5X5X6AltSubmatrix`. -/
@[simp, grind =]
theorem girth5X5X6AltSubmatrix_apply (i j : Fin 6) :
    girth5X5X6AltSubmatrix i j =
      ![![(3 : ℝ), 2, 0, 1, 1, 0], ![2, 3, 1, 2, 0, 0], ![0, 1, 3, 0, 1, 2],
        ![1, 2, 0, 3, 0, 0], ![1, 0, 1, 0, 3, 0], ![0, 0, 2, 0, 0, 3]] i j := rfl

/-- `det girth5X5X6AltSubmatrix = -16`. -/
theorem det_girth5X5X6AltSubmatrix : girth5X5X6AltSubmatrix.det = -16 := by
  let L : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
    ![![1, 0, 0, 0, 0, 0], ![2 / 3, 1, 0, 0, 0, 0], ![0, 3 / 5, 1, 0, 0, 0],
      ![1 / 3, 4 / 5, -1 / 3, 1, 0, 0], ![1 / 3, -2 / 5, 7 / 12, 1 / 2, 1, 0],
      ![0, 0, 5 / 6, 1 / 2, -6 / 5, 1]]
  let U : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of
    ![![3, 2, 0, 1, 1, 0], ![0, 5 / 3, 1, 4 / 3, -2 / 3, 0],
      ![0, 0, 12 / 5, -4 / 5, 7 / 5, 2], ![0, 0, 0, 4 / 3, 2 / 3, 2 / 3],
      ![0, 0, 0, 0, 5 / 4, -3 / 2], ![0, 0, 0, 0, 0, -4 / 5]]
  rw [det_eq_of_lu girth5X5X6AltSubmatrix L U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢)
    (fun i ↦ by fin_cases i <;> rfl)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [U] at hij ⊢)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [L, U, girth5X5X6AltSubmatrix, Matrix.mul_apply, Fin.sum_univ_succ])]
  norm_num [U, Fin.prod_univ_succ]

/-- Symmetry reduction for principal submatrices of `mMatrix G` in a cubic graph: matching strictly
upper-triangular entries suffices once `A` is symmetric with diagonal `3`. -/
theorem submatrix_mMatrix_eq_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {n : ℕ} (T : Fin n → V) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_symm : ∀ i j, A j i = A i j) (hA_diag : ∀ i, A i i = 3)
    (hupper : ∀ i j : Fin n, i < j → mMatrix G (T i) (T j) = A i j) :
    (mMatrix G).submatrix T T = A := by
  ext i j; dsimp [Matrix.submatrix]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hupper i j hij
  · rw [mMatrix_apply_self_of_isRegularOfDegree_three G hreg, hA_diag]
  · rw [mMatrix_symm G, hupper j i hji, hA_symm j i]

/-- Entrywise evaluation of `mMatrix G` on two `girth5CoronaIndex` vertices. -/
theorem mMatrix_girth5Corona_entry {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (a b : Fin 10) :
    mMatrix G (girth5CoronaIndex G hreg u hu_inj hu_adj a)
      (girth5CoronaIndex G hreg u hu_inj hu_adj b) =
      (girth5CoronaModelMatrixInt (girth5ConsecProfile G hreg u hu_inj hu_adj)
        (girth5StarProfile G hreg u hu_inj hu_adj) a b : ℝ) := by
  have h := congrArg (fun M ↦ M a b) (mMatrix_submatrix_girth5Corona_eq hreg hg5 hu_inj hu_adj)
  exact h

/-- Entry of `mMatrix G` between a `5`-cycle vertex `u i` and a vertex `w` outside `Cor(C)`. -/
theorem mMatrix_cycle_notMem_girth5Corona {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) {w : V}
    (hw : w ∉ girth5CoronaVerts G hreg u hu_inj hu_adj) :
    mMatrix G (u i) w = if G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) w then 1 else 0 := by
  have huS : ∀ k, u k ∈ girth5CoronaVerts G hreg u hu_inj hu_adj := fun k ↦
    (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inl ⟨k, rfl⟩)
  have hvS : ∀ k, girth5Pendant G hreg u hu_inj hu_adj k ∈
      girth5CoronaVerts G hreg u hu_inj hu_adj := fun k ↦
    (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inr ⟨k, rfl⟩)
  have hnb := cycle5_neighborFinset_eq hreg hu_inj hu_adj i
  have hne : u i ≠ w := fun h ↦ hw (h ▸ huS i)
  have hnot_u : ∀ k, ¬ G.Adj (u k) w := fun k hadj ↦ by
    have hm := (cycle5_neighborFinset_eq hreg hu_inj hu_adj k) ▸
      (G.mem_neighborFinset _ _).mpr hadj
    rcases Finset.mem_insert.mp hm with h | h
    · exact hw (h ▸ huS _)
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw (h ▸ huS _), hw (Finset.mem_singleton.mp h ▸ hvS _)]
  rw [mMatrix_apply_of_ne_of_not_adj G hne (hnot_u i),
    card_inter_neighborFinset_of_eq_triple hnb
      (hu_inj.ne ((by decide : ∀ a : ZMod 5, a - 1 ≠ a + 1) i))
      (thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj i).symm
      (thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj i).symm]
  have hn1 : ¬ G.Adj w (u (i - 1)) := fun h ↦ hnot_u (i - 1) h.symm
  have hn2 : ¬ G.Adj w (u (i + 1)) := fun h ↦ hnot_u (i + 1) h.symm
  simp only [hn1, hn2, SimpleGraph.adj_comm, ite_false, zero_add]
  split_ifs <;> simp

/-- Entry of `mMatrix G` between non-adjacent distinct vertices when `G.neighborFinset x = {a,b,c}`.
-/
theorem mMatrix_of_neighborFinset_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y a b c : V}
    (hne : x ≠ y) (hnot : ¬ G.Adj x y) (hx : G.neighborFinset x = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mMatrix G x y =
      (((if G.Adj y a then 1 else 0) + (if G.Adj y b then 1 else 0) +
        (if G.Adj y c then 1 else 0) : ℕ) : ℝ) := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot,
    card_inter_neighborFinset_of_eq_triple hx hab hac hbc]

/-- In girth at least `5`, two distinct non-adjacent vertices sharing a common neighbor have
`mMatrix G x y = 1`. -/
theorem mMatrix_eq_one_of_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hg5 : (5 : ℕ∞) ≤ G.egirth)
    {x y z : V} (hne : x ≠ y) (hnot : ¬ G.Adj x y) (hx : G.Adj x z) (hy : G.Adj y z) :
    mMatrix G x y = 1 := by
  rw [mMatrix_apply_of_ne_of_not_adj G hne hnot]
  have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne
  have hpos := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr hx, (G.mem_neighborFinset _ _).mpr hy⟩⟩
  exact_mod_cast le_antisymm hle hpos

/-- When `girth5StarProfile ... i = 1`, `v i` and `v (i + 2)` share a common neighbor outside
`Cor(C)`. -/
theorem exists_star_common_neighbor_notMem_corona {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) {i : ZMod 5}
    (hs : girth5StarProfile G hreg u hu_inj hu_adj i = 1) :
    ∃ w ∉ girth5CoronaVerts G hreg u hu_inj hu_adj,
      G.Adj (girth5Pendant G hreg u hu_inj hu_adj i) w ∧
      G.Adj (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) w := by
  rw [girth5StarProfile_def] at hs
  split_ifs at hs with hadj hcard1
  · exact absurd hs (by decide)
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hwm := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hwm
    refine ⟨w, fun hwS ↦ ?_, hwm.1, hwm.2⟩
    rcases (mem_girth5CoronaVerts G hreg u hu_inj hu_adj w).mp hwS with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact (commonNeighbor_thirdNeighbor_imp_of_five_le_egirth (g := 5) hreg (by decide) hg5
        hu_inj hu_adj ((by decide : ∀ a : ZMod 5, a ≠ a + 2) i) hwm.1 hwm.2).1 ⟨m, rfl⟩
    · exact ((by decide : ∀ a m : ZMod 5, ¬ ((m = a + 2 ∨ a = m + 2) ∧
        (m = a + 2 + 2 ∨ a + 2 = m + 2))) i m)
        ⟨adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.1,
         adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.2⟩
  · exact absurd hs (by decide)

/-- Cycle vertex `u i` expressed as `girth5CoronaIndex` for `a < 5`. -/
theorem u_eq_girth5CoronaIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (a : Fin 10) (i : ZMod 5) (ha : a.val < 5) (hi : (a.val : ZMod 5) = i) :
    u i = girth5CoronaIndex G hreg u hu_inj hu_adj a := by
  rw [girth5CoronaIndex_def, ← hi]; simp [ha]

/-- Pendant vertex `v i` expressed as `girth5CoronaIndex` for `5 ≤ a`. -/
theorem girth5Pendant_eq_girth5CoronaIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) (u : ZMod 5 → V)
    (hu_inj : Function.Injective u) (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (a : Fin 10) (i : ZMod 5) (ha : ¬ a.val < 5) (hi : ((a.val - 5 : ℕ) : ZMod 5) = i) :
    girth5Pendant G hreg u hu_inj hu_adj i = girth5CoronaIndex G hreg u hu_inj hu_adj a := by
  rw [girth5CoronaIndex_def, ← hi]; simp [ha]

end SubmatrixDeterminants

/-! ### 2. Lemma `notx0x2x3x4x8x10x12`: No Degree-`1` Corona Vertex -/

section NoDegreeOne

private lemma girth5CoronaZero_int_fin6 (x y : Fin 6) :
    girth5CoronaModelMatrixInt (fun _ ↦ 0) (fun _ ↦ 0)
      ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ =
    ![![(3 : ℤ), 2, 1, 1, 2, 2], ![2, 3, 2, 1, 1, 1], ![1, 2, 3, 2, 1, 0],
      ![1, 1, 2, 3, 2, 0], ![2, 1, 1, 2, 3, 1], ![2, 1, 0, 0, 1, 3]] x y := by
  revert x y; decide

private lemma girth5CoronaZero_fin6_eq_degOne (a b : Fin 6) :
    (girth5CoronaModelMatrixInt (fun _ ↦ 0) (fun _ ↦ 0)
      ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ) =
      girth5DegOneSubmatrix ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
  rw [girth5CoronaZero_int_fin6 a b, girth5DegOneSubmatrix_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma girth5CoronaZero_eq_degOne {i j : Fin 8} (hi : i.val ≤ 5) (hj : j.val ≤ 5) :
    (girth5CoronaModelMatrixInt (fun _ ↦ 0) (fun _ ↦ 0)
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ : ℝ) = girth5DegOneSubmatrix i j :=
  girth5CoronaZero_fin6_eq_degOne ⟨i.val, by omega⟩ ⟨j.val, by omega⟩

private lemma not_isolated_pendant_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (hc0 : girth5ConsecProfile G hreg u hu_inj hu_adj 0 = 0)
    (hc4 : girth5ConsecProfile G hreg u hu_inj hu_adj 4 = 0)
    (hs0 : girth5StarProfile G hreg u hu_inj hu_adj 0 = 0)
    (hs3 : girth5StarProfile G hreg u hu_inj hu_adj 3 = 0) : False := by
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  have hv0_u0 : G.Adj (v 0) (u 0) := by
    dsimp only [v]; rw [girth5Pendant_def]
    exact (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj 0).symm
  obtain ⟨w₀, w₁, hw01_ne, hw0_u0, hw1_u0, hw0_adj, hw1_adj⟩ :=
    exists_two_other_neighbors_of_one_adj hreg hv0_u0
  have hw_ext : ∀ {w : V}, w ≠ u 0 → G.Adj (v 0) w →
      w ∉ S ∧ ∀ t : ZMod 5, t ≠ 0 → ¬ G.Adj (v t) w := by
    intro w hwu0 hvw
    have hwS : w ∉ S := by
      intro hm
      rcases (mem_girth5CoronaVerts G hreg u hu_inj hu_adj w).mp hm with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hvw' : G.Adj (u t) (thirdNeighbor G hreg (by decide) u hu_inj hu_adj 0) := by
          dsimp only [v] at hvw; rw [girth5Pendant_def] at hvw; exact hvw.symm
        have ht0 := (cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide) hg5
          hu_inj hu_adj 0 t).mp hvw'
        exact hwu0 (congrArg u ht0)
      · rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hvw with rfl | ht
        · exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj hs0).1 hvw
        · have ht3 : t = 3 := (by decide : ∀ x : ZMod 5, (0 : ZMod 5) = x + 2 → x = 3) t ht
          subst ht3
          exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj hs3).1 hvw.symm
    refine ⟨hwS, fun t ht0 hvt ↦ ?_⟩
    have hv_inj : Function.Injective v :=
      thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
    rcases (by decide : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) t ht0 with
      rfl | rfl | rfl | rfl
    · have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5
        (hv_inj.ne (by decide : (0 : ZMod 5) ≠ 1))
      have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hvw, (G.mem_neighborFinset _ _).mpr hvt⟩⟩
      have hc0' := hc0; rw [girth5ConsecProfile_def] at hc0'
      have hc1 : (G.neighborFinset (v 0) ∩ G.neighborFinset (v 1)).card = 1 :=
        le_antisymm hle hpos
      dsimp only [v] at hc1
      rw [show (0 : ZMod 5) + 1 = 1 by decide, hc1] at hc0'
      exact absurd hc0' (by decide)
    · exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj hs0).2 w ⟨hvw, hvt⟩
    · exact (girth5StarProfile_eq_zero_imp hreg hg5 hu_inj hu_adj hs3).2 w ⟨hvt, hvw⟩
    · have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5
        (hv_inj.ne (by decide : (4 : ZMod 5) ≠ 0))
      have hpos := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hvt, (G.mem_neighborFinset _ _).mpr hvw⟩⟩
      have hc4' := hc4; rw [girth5ConsecProfile_def] at hc4'
      have hc1 : (G.neighborFinset (v 4) ∩ G.neighborFinset (v 0)).card = 1 :=
        le_antisymm hle hpos
      dsimp only [v] at hc1
      rw [show (4 : ZMod 5) + 1 = 0 by decide, hc1] at hc4'
      exact absurd hc4' (by decide)
  obtain ⟨hw0S, hw0_nv⟩ := hw_ext hw0_u0 hw0_adj
  obtain ⟨hw1S, hw1_nv⟩ := hw_ext hw1_u0 hw1_adj
  let ι := girth5CoronaIndex G hreg u hu_inj hu_adj
  let T : Fin 8 → V := ![u 0, u 1, u 2, u 3, u 4, v 0, w₀, w₁]
  have hT_cor : ∀ i : Fin 8, (hi : i.val ≤ 5) → T i = ι ⟨i.val, by omega⟩ := by
    intro i hi; fin_cases i <;> simp at hi <;> dsimp [T, ι, v]
    exacts [u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 0 0 (by decide) rfl,
      u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 1 1 (by decide) rfl,
      u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 2 2 (by decide) rfl,
      u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 3 3 (by decide) rfl,
      u_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 4 4 (by decide) rfl,
      girth5Pendant_eq_girth5CoronaIndex G hreg u hu_inj hu_adj 5 0 (by decide) rfl]
  have hcor : ∀ a b : Fin 10, a.val ≤ 5 → b.val ≤ 5 →
      mMatrix G (ι a) (ι b) =
        (girth5CoronaModelMatrixInt (fun _ ↦ 0) (fun _ ↦ 0) a b : ℝ) := by
    intro a b ha hb
    rw [mMatrix_girth5Corona_entry hreg hg5 hu_inj hu_adj a b]
    congr 1
    rw [girth5CoronaModelMatrixInt_apply, girth5CoronaModelMatrixInt_apply]
    rcases Nat.lt_or_eq_of_le ha with ha5 | ha5 <;> rcases Nat.lt_or_eq_of_le hb with hb5 | hb5
    · simp [ha5, hb5]
    · simp only [ha5, hb5, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.cast_zero]
      rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4) with
        h | h | h | h | h <;> rw [h]
      · simp only [Nat.cast_zero, ↓reduceIte]
      · simp only [Nat.cast_one, show ¬ ((1 : ZMod 5) = 0) by decide,
          show (0 : ZMod 5) = 1 + 1 ∨ (1 : ZMod 5) = 0 + 1 by decide, ↓reduceIte]
      · simp only [Nat.cast_ofNat, show ¬ ((2 : ZMod 5) = 0) by decide,
          show ¬ ((0 : ZMod 5) = 2 + 1 ∨ (2 : ZMod 5) = 0 + 1) by decide,
          show ¬ ((0 : ZMod 5) = 2 + 2) by decide, ↓reduceIte, hs0]
      · simp only [Nat.cast_ofNat, show (0 : ZMod 5) = 3 + 2 by decide, ↓reduceIte, hs3]
      · simp only [Nat.cast_ofNat, show ¬ ((4 : ZMod 5) = 0) by decide,
          show (0 : ZMod 5) = 4 + 1 ∨ (4 : ZMod 5) = 0 + 1 by decide, ↓reduceIte]
    · simp only [ha5, hb5, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.cast_zero]
      rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4) with
        h | h | h | h | h <;> rw [h]
      · simp only [Nat.cast_zero, ↓reduceIte]
      · simp only [Nat.cast_one, show ¬ ((1 : ZMod 5) = 0) by decide,
          show (0 : ZMod 5) = 1 + 1 ∨ (1 : ZMod 5) = 0 + 1 by decide, ↓reduceIte]
      · simp only [Nat.cast_ofNat, show ¬ ((2 : ZMod 5) = 0) by decide,
          show ¬ ((0 : ZMod 5) = 2 + 1 ∨ (2 : ZMod 5) = 0 + 1) by decide,
          show ¬ ((0 : ZMod 5) = 2 + 2) by decide, ↓reduceIte, hs0]
      · simp only [Nat.cast_ofNat, show (0 : ZMod 5) = 3 + 2 by decide, ↓reduceIte, hs3]
      · simp only [Nat.cast_ofNat, show ¬ ((4 : ZMod 5) = 0) by decide,
          show (0 : ZMod 5) = 4 + 1 ∨ (4 : ZMod 5) = 0 + 1 by decide, ↓reduceIte]
    · simp [ha5, hb5]
  have hw_pair : ∀ {w : V} (hwS : w ∉ S) (hwnv : ∀ t : ZMod 5, t ≠ 0 → ¬ G.Adj (v t) w)
      (hw0 : G.Adj (v 0) w) (i : Fin 8) (hi6 : i.val < 6) (j : Fin 8) (hj67 : j = 6 ∨ j = 7)
      (hdeg : girth5DegOneSubmatrix i j =
        if i.val = 0 then 1 else if i.val = 5 then 2 else 0),
      mMatrix G (T i) w = girth5DegOneSubmatrix i j := by
    intro w hwS hwnv hw0 i hi6 j _ hdeg
    rw [hdeg]
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5)
      with h | h | h | h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      change mMatrix G (u 0) w = 1
      rw [mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 0 hwS]
      dsimp only [v] at hw0; simp [hw0]
    · obtain rfl : i = 1 := Fin.ext h
      change mMatrix G (u 1) w = 0
      rw [mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 1 hwS]
      have hnv := hwnv 1 (by decide); dsimp only [v] at hnv; simp [hnv]
    · obtain rfl : i = 2 := Fin.ext h
      change mMatrix G (u 2) w = 0
      rw [mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 2 hwS]
      have hnv := hwnv 2 (by decide); dsimp only [v] at hnv; simp [hnv]
    · obtain rfl : i = 3 := Fin.ext h
      change mMatrix G (u 3) w = 0
      rw [mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 3 hwS]
      have hnv := hwnv 3 (by decide); dsimp only [v] at hnv; simp [hnv]
    · obtain rfl : i = 4 := Fin.ext h
      change mMatrix G (u 4) w = 0
      rw [mMatrix_cycle_notMem_girth5Corona hreg hu_inj hu_adj 4 hwS]
      have hnv := hwnv 4 (by decide); dsimp only [v] at hnv; simp [hnv]
    · obtain rfl : i = 5 := Fin.ext h
      change mMatrix G (v 0) w = 2
      exact mMatrix_adj_of_egirth G hg4 hw0
  have hsub : (mMatrix G).submatrix T T = girth5DegOneSubmatrix := by
    refine submatrix_mMatrix_eq_of_lt hreg T girth5DegOneSubmatrix
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun i ↦ by fin_cases i <;> rfl) fun i j hij ↦ ?_
    by_cases hj5 : j.val ≤ 5
    · have hi5 : i.val ≤ 5 := le_trans (Nat.le_of_lt hij) hj5
      rw [hT_cor i hi5, hT_cor j hj5, hcor _ _ hi5 hj5, girth5CoronaZero_eq_degOne hi5 hj5]
    · have hj67 : j = 6 ∨ j = 7 := by
        rcases (by omega : j.val = 6 ∨ j.val = 7) with h | h <;> [left; right] <;> exact Fin.ext h
      rcases hj67 with rfl | rfl
      · have hi6 : i.val < 6 := hij
        change mMatrix G (T i) w₀ = girth5DegOneSubmatrix i 6
        exact hw_pair hw0S hw0_nv hw0_adj i hi6 6 (Or.inl rfl)
          (by fin_cases i <;> simp at hi6 <;> simp)
      · have hi7 : i.val < 7 := hij
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi7) with hi6 | hi6
        · change mMatrix G (T i) w₁ = girth5DegOneSubmatrix i 7
          exact hw_pair hw1S hw1_nv hw1_adj i hi6 7 (Or.inr rfl)
            (by fin_cases i <;> simp at hi6 <;> simp)
        · obtain rfl : i = 6 := Fin.ext hi6
          change mMatrix G w₀ w₁ = girth5DegOneSubmatrix 6 7
          rw [show girth5DegOneSubmatrix 6 7 = 1 by simp]
          exact mMatrix_eq_one_of_common_neighbor hg5 hw01_ne
            (fun h ↦ not_adj_of_common_neighbor_of_four_le_egirth hg4
              hw0_adj.symm hw1_adj h.symm)
            hw0_adj.symm hw1_adj.symm
  exact not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg G T
    (by rw [hsub, det_girth5DegOneSubmatrix]; norm_num) hno

private lemma not_isolated_pendant_of_noEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (i : ZMod 5) :
    ¬ (girth5ConsecProfile G hreg u hu_inj hu_adj i = 0 ∧
       girth5ConsecProfile G hreg u hu_inj hu_adj (i - 1) = 0 ∧
       girth5StarProfile G hreg u hu_inj hu_adj i = 0 ∧
       girth5StarProfile G hreg u hu_inj hu_adj (i + 3) = 0) := by
  rintro ⟨hci, hci1, hsi, hsi3⟩
  obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ :=
    girth5_d5_reparam hreg u hu_inj hu_adj (Or.inl rfl : (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = -1) i
  refine not_isolated_pendant_zero hreg hg5 hno hu'_inj hu'_adj ?_ ?_ ?_ ?_
  · rw [hc']; simpa [d5Consec_def] using hci
  · rw [hc']
    have h4 : (4 : ZMod 5) + i = i - 1 := (by decide : ∀ x : ZMod 5, 4 + x = x - 1) i
    simpa [d5Consec_def, h4] using hci1
  · rw [hs']; simpa [d5Star_def] using hsi
  · rw [hs']; simpa [d5Star_def, add_comm 3 i] using hsi3

/-- Eliminating `X₀, X₂, X₃, X₄, X₈, X₁₀, X₁₂` (`girth5X.tex:103-130`): every `5`-cycle in `G`
has `D₅`-profile in `{1, 5, 6, 7, 9, 11}`. -/
theorem not_girth5Config_x0_x2_x3_x4_x8_x10_x12 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ∃ (k : Fin 13) (a b : ZMod 5) (_ : a = 1 ∨ a = -1),
      k ∈ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13)) ∧
      d5Consec (girth5ConsecProfile G hreg u hu_inj hu_adj) a b = girth5ConfigConsec k ∧
      d5Star (girth5StarProfile G hreg u hu_inj hu_adj) a b = girth5ConfigStar k := by
  obtain ⟨k, a, b, ha, hc, hs⟩ := exists_d5_girth5ConfigProfile hreg hg5 hno hu_inj hu_adj
  obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
  have hc_eq := hc'.trans hc
  have hs_eq := hs'.trans hs
  have hnot := not_isolated_pendant_of_noEigenvalues hreg hg5 hno hu'_inj hu'_adj
  rw [hc_eq, hs_eq] at hnot
  have hk : k ∈ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13)) := by
    by_contra hmem
    have hex : ∃ i : ZMod 5,
        girth5ConfigConsec k i = 0 ∧ girth5ConfigConsec k (i - 1) = 0 ∧
        girth5ConfigStar k i = 0 ∧ girth5ConfigStar k (i + 3) = 0 :=
      (by decide : ∀ x : Fin 13, x ∉ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13)) →
        ∃ i : ZMod 5, girth5ConfigConsec x i = 0 ∧ girth5ConfigConsec x (i - 1) = 0 ∧
          girth5ConfigStar x i = 0 ∧ girth5ConfigStar x (i + 3) = 0) k hmem
    obtain ⟨i, hi⟩ := hex
    exact hnot i hi
  exact ⟨k, a, b, ha, hk, hc, hs⟩

private lemma two_le_degree_girth5ConfigGraph_six (k : Fin 13)
    (hk : k ∈ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13))) (x : Girth5ConfigVerts k) :
    2 ≤ (girth5ConfigGraph k).degree x := by
  fin_cases k <;> simp at hk
  all_goals revert x; decide

private lemma thickeningSubgraph_coe_degree_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S₁ S₂ : Finset V} (h : S₁ = S₂)
    (z : (thickeningSubgraph G S₁).verts) :
    (thickeningSubgraph G S₁).coe.degree z =
      (thickeningSubgraph G S₂).coe.degree ⟨z.1, h ▸ z.2⟩ := by
  subst h; rfl

/-- Geometric degree-`1` obstruction (`girth5X.tex:103-105`, Lemma `notx0x2x3x4x8x10x12`): no
vertex in `(thickeningSubgraph G S).coe` has degree `1`. -/
theorem degree_ne_one_thickeningSubgraph_girth5Corona {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1)))
    (x : (thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).verts) :
    (thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe.degree x ≠ 1 := by
  obtain ⟨k, a, b, ha, hk, hc, hs⟩ :=
    not_girth5Config_x0_x2_x3_x4_x8_x10_x12 hreg hg5 hno hu_inj hu_adj
  obtain ⟨hu'_inj, hu'_adj, _, hS_eq, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
  obtain ⟨iso⟩ := nonempty_iso_thickeningSubgraph_girth5ConfigGraph hreg hg5 hu'_inj hu'_adj k
    (hc'.trans hc) (hs'.trans hs)
  let x' : (thickeningSubgraph G
      (girth5CoronaVerts G hreg (fun i ↦ u (a * i + b)) hu'_inj hu'_adj)).verts :=
    ⟨x.val, hS_eq.symm ▸ x.property⟩
  have hdeg_eq : (thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe.degree x =
      (girth5ConfigGraph k).degree (iso x') :=
    (thickeningSubgraph_coe_degree_congr hS_eq.symm x).trans (iso.degree_eq x').symm
  have hge := two_le_degree_girth5ConfigGraph_six k hk (iso x')
  omega

/-- Either `girth5StarProfile` is identically `2` (`X₁`), or no two pendant vertices are adjacent
(`k ∈ {5, 6, 7, 9, 11}`). -/
theorem girth5StarProfile_eq_two_or_forall_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    girth5StarProfile G hreg u hu_inj hu_adj = (fun _ ↦ 2) ∨
      ∀ i : ZMod 5, ¬ G.Adj (girth5Pendant G hreg u hu_inj hu_adj i)
        (girth5Pendant G hreg u hu_inj hu_adj (i + 2)) := by
  obtain ⟨k, a, b, ha, hk, _, hs⟩ :=
    not_girth5Config_x0_x2_x3_x4_x8_x10_x12 hreg hg5 hno hu_inj hu_adj
  by_cases hk1 : k = 1
  · left; subst hk1
    funext i
    rcases ha with rfl | rfl
    · have h := congrFun hs (i - b)
      rw [d5Star_def] at h
      simp only [↓reduceIte, sub_add_cancel, girth5ConfigStar_one] at h
      exact h
    · have h := congrFun hs (b - 2 - i)
      have hidx : -(b - 2 - i) - 2 + b = i := by ring
      rw [d5Star_def] at h
      simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx, girth5ConfigStar_one] at h
      exact h
  · right; intro i hadj
    have hsi2 : girth5StarProfile G hreg u hu_inj hu_adj i = 2 :=
      (girth5StarProfile_eq_two_iff hreg hu_inj hu_adj i).mpr hadj
    have hex : ∃ j : ZMod 5, girth5ConfigStar k j = 2 := by
      rcases ha with rfl | rfl
      · refine ⟨i - b, ?_⟩
        have h := congrFun hs (i - b)
        rw [d5Star_def] at h
        simp only [↓reduceIte, sub_add_cancel] at h
        rw [← h, hsi2]
      · refine ⟨b - 2 - i, ?_⟩
        have h := congrFun hs (b - 2 - i)
        have hidx : -(b - 2 - i) - 2 + b = i := by ring
        rw [d5Star_def] at h
        simp only [show (-1 : ZMod 5) ≠ 1 by decide, ↓reduceIte, hidx] at h
        rw [← h, hsi2]
    obtain ⟨j, hsj⟩ := hex
    exact ((by decide : ∀ x : Fin 13, x ∈ ({1, 5, 6, 7, 9, 11} : Finset (Fin 13)) → x ≠ 1 →
      ∀ j : ZMod 5, girth5ConfigStar x j ≠ 2) k hk hk1 j) hsj

end NoDegreeOne

end Papers.arxiv_2506_05861
