module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12271.ClassicalDuality

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Running Examples $G_1$ and $G_2$, Polynomial Expansions, and Contributor Examples

This module formalizes the concrete oriented hypergraphs $G_1$ and $G_2$, matrix computations,
explicit polynomial expansions (`eq:1`–`eq:4` and the 29-term total-minor polynomial of $G_2$),
and illustrative contributor and contributor-dual examples from `arXiv:2506.12271` (`OHMonic.tex`)
under standard Lean axioms:

1. **Hypergraphs $G_1$ and $G_2$ (Section 1.1)**: integer incidence matrices `g1Matrix` and
   `g2Matrix`, oriented hypergraphs `g1Graph` and `g2Graph`, Laplacian matrices, and adjacency
   sign verifications (`Fig1GSwithArrows.pdf`).
2. **Characteristic polynomials of $G_1$ and $G_1^*$ (`eq:1`–`eq:4`) and $G_2$ (Sections 1.1, 2.3,
   3.2, 3.3)**: `diagCharPoly g1Graph.laplacian`, `diagCharPoly g1Graph.dual.laplacian`,
   `g1Graph.laplacian.charpoly`, `g1Graph.dual.laplacian.charpoly`, and
   `totalMinorPoly g2Graph.laplacian`.
3. **Contributor examples (`Fig2ContExPaper.pdf`) and dual pair (`Fig9ContDuals1.pdf`)**:
   `g1Fig2Cont`, `g2Fig2Cont`, `g1Fig9Cont`, and `g1Fig9Dual`.

## Main declarations

- `g1Matrix`, `g1Graph`, `g1Laplacian`, `g1DualLaplacian`, `g2Matrix`, `g2Graph`, `g2Laplacian`.
- `g1_diagCharPoly_eq`, `g1_dual_diagCharPoly_eq`, `g1_laplacian_charpoly_eq`,
  `g1_dual_laplacian_charpoly_eq`, `g2_totalMinorPoly_eq`.
- `g1Fig2Spec1`, `g1Fig2Spec2`, `g1Fig2Cont`, `g1Fig2Cont_properties`, `g2Fig2Cont`,
  `g2Fig2Cont_not_isEdgeMonic`, `g1Fig9Cont`, `g1Fig9Dual`, `g1Fig9Cont_dual`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`):
- Section 1.1 (`OHMonic.tex` lines 109–193): `g1Matrix`, `g1Graph`, `g2Matrix`, `g2Graph`,
  `eq:1`, `eq:2`.
- Section 1.2 (`OHMonic.tex` lines 210–225): `fig:Conts` (`Fig2ContExPaper.pdf`).
- Section 2.3 (`OHMonic.tex` lines 403–409): `g2_totalMinorPoly_eq`.
- Sections 3.1–3.3 (`OHMonic.tex` lines 456–461, 524–528, 617–621): `fig:contdual`
  (`Fig9ContDuals1.pdf`), `eq:3`, `eq:4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_12271

open scoped Finset Matrix

/-! ### Running Hypergraphs $G_1$ and $G_2$ (Section 1.1) -/

/-- Incidence matrix $\mathbf{H}_{G_1}$ (`4 × 5` integer matrix) of the bidirected graph $G_1$. -/
@[expose] def g1Matrix : Matrix (Fin 4) (Fin 5) ℤ :=
  Matrix.of fun v e ↦ match v, e with
    | 0, 0 | 0, 3 | 0, 4 | 1, 1 | 3, 2 => -1
    | 1, 0 | 2, 1 | 2, 2 | 2, 4 | 3, 3 => 1
    | _, _ => 0

/-- Bidirected graph $G_1$ on `Fin 4` vertices, `Fin 5` edges, and `Fin 10` incidences. -/
@[expose] def g1Graph : SignedIncidenceHypergraph (Fin 4) (Fin 5) (Fin 10) where
  port i := match i with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3
    | 5 => 2 | 6 => 0 | 7 => 3 | 8 => 0 | 9 => 2
  attach i := ⟨i.1 / 2, by omega⟩
  sign i := if i.1 % 2 = 0 then -1 else 1

/-- Explicit Laplacian matrix $\mathbf{L}_{G_1}$ of $G_1$. -/
@[expose] def g1Laplacian : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun u v ↦ match u, v with
    | 0, 0 | 2, 2 => 3
    | 1, 1 | 3, 3 => 2
    | 1, 3 | 3, 1 => 0
    | _, _ => -1

/-- Explicit dual Laplacian matrix $\mathbf{L}_{G_1^*}$ of $G_1^*$. -/
@[expose] def g1DualLaplacian : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun e f ↦ match e, f with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => 2
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => -1
    | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 0
    | _, _ => 1

/-- The incidence matrix of `g1Graph` equals `g1Matrix` (and agrees with `ofIntMatrix g1Matrix`).
-/
theorem g1Graph_incMatrix :
    g1Graph.incMatrix = g1Matrix ∧
      (SignedIncidenceHypergraph.ofIntMatrix g1Matrix).incMatrix = g1Matrix :=
  ⟨by ext v e; fin_cases v <;> fin_cases e <;> decide,
   SignedIncidenceHypergraph.ofIntMatrix_incMatrix g1Matrix⟩

/-- `g1Graph` is bidirected (every hyperedge has size `2`). -/
theorem g1Graph_isBidirected : g1Graph.IsBidirected := by
  rw [SignedIncidenceHypergraph.isBidirected_iff]
  intro e
  rw [SignedIncidenceHypergraph.edgeSize_def]
  fin_cases e <;> decide

/-- `g1Graph` is incidence-simple (at most one incidence per `(v, e)` pair). -/
theorem g1Graph_isIncidenceSimple : g1Graph.IsIncidenceSimple := by
  rw [SignedIncidenceHypergraph.isIncidenceSimple_iff]
  intro v e
  fin_cases v <;> fin_cases e <;> decide

/-- Every adjacency in `g1Graph` is positive (`stepSign = 1`). -/
theorem g1Graph_stepSign_eq_one_of_isAdjacency {m : g1Graph.P1Map} (hm : m.IsAdjacency) :
    m.stepSign = 1 := by
  rw [SignedIncidenceHypergraph.P1Map.isAdjacency_iff] at hm
  rcases m with ⟨t, h, hatt⟩
  fin_cases t <;> fin_cases h <;>
    first
    | exact absurd hatt (by decide)
    | exact absurd rfl hm
    | (rw [SignedIncidenceHypergraph.P1Map.stepSign_def]; dsimp only; clear hatt hm; decide)

/-- The Laplacian matrix of `g1Graph` equals `g1Laplacian`. -/
theorem g1Graph_laplacian : g1Graph.laplacian = g1Laplacian := by
  rw [SignedIncidenceHypergraph.laplacian_def, g1Graph_incMatrix.1]
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- The dual Laplacian matrix of `g1Graph` equals `g1DualLaplacian`. -/
theorem g1Graph_dual_laplacian : g1Graph.dual.laplacian = g1DualLaplacian := by
  rw [SignedIncidenceHypergraph.dual_laplacian_eq, g1Graph_incMatrix.1]
  ext e f
  fin_cases e <;> fin_cases f <;> decide

/-- Incidence matrix $\mathbf{H}_{G_2}$ (`3 × 3` integer matrix) of the oriented hypergraph $G_2$.
-/
@[expose] def g2Matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun v e ↦ match v, e with
    | 0, 0 | 1, 0 | 1, 1 => -1
    | 0, 2 | 2, 0 | 2, 1 | 2, 2 => 1
    | _, _ => 0

/-- Oriented hypergraph $G_2$ on `Fin 3` vertices, `Fin 3` edges, and `Fin 7` incidences. -/
@[expose] def g2Graph : SignedIncidenceHypergraph (Fin 3) (Fin 3) (Fin 7) where
  port i := match i with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 2
  attach i := match i with
    | 0 | 1 | 2 => 0 | 3 | 4 => 1 | 5 | 6 => 2
  sign i := match i with
    | 0 | 1 | 3 => -1 | 2 | 4 | 5 | 6 => 1

/-- Port projection of `g2Graph`. -/
@[simp] theorem g2Graph_port (i : Fin 7) : g2Graph.port i = match i with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 2 := rfl

/-- Attachment projection of `g2Graph`. -/
@[simp] theorem g2Graph_attach (i : Fin 7) : g2Graph.attach i = match i with
    | 0 | 1 | 2 => 0 | 3 | 4 => 1 | 5 | 6 => 2 := rfl

/-- Sign projection of `g2Graph`. -/
@[simp] theorem g2Graph_sign (i : Fin 7) : g2Graph.sign i = match i with
    | 0 | 1 | 3 => -1 | 2 | 4 | 5 | 6 => 1 := rfl

/-- Explicit Laplacian matrix $\mathbf{L}_{G_2}$ of $G_2$. -/
@[expose] def g2Laplacian : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun u v ↦ match u, v with
    | 0, 0 | 1, 1 => 2
    | 2, 2 => 3
    | 0, 1 | 1, 0 => 1
    | 1, 2 | 2, 1 => -2
    | _, _ => 0

/-- The incidence matrix of `g2Graph` equals `g2Matrix` (and agrees with `ofIntMatrix g2Matrix`).
-/
theorem g2Graph_incMatrix :
    g2Graph.incMatrix = g2Matrix ∧
      (SignedIncidenceHypergraph.ofIntMatrix g2Matrix).incMatrix = g2Matrix :=
  ⟨by ext v e; fin_cases v <;> fin_cases e <;> decide,
   SignedIncidenceHypergraph.ofIntMatrix_incMatrix g2Matrix⟩

/-- `g2Graph` is not bidirected because hyperedge `e₁` (`0`) has size `3`. -/
theorem g2Graph_not_isBidirected : g2Graph.edgeSize 0 = 3 ∧ ¬ g2Graph.IsBidirected := by
  have he0 : g2Graph.edgeSize 0 = 3 := by
    rw [SignedIncidenceHypergraph.edgeSize_def]
    decide
  refine ⟨he0, fun h ↦ ?_⟩
  rw [SignedIncidenceHypergraph.isBidirected_iff] at h
  have h2 := h 0
  omega

/-- `g2Graph` is incidence-simple. -/
theorem g2Graph_isIncidenceSimple : g2Graph.IsIncidenceSimple := by
  rw [SignedIncidenceHypergraph.isIncidenceSimple_iff]
  intro v e
  fin_cases v <;> fin_cases e <;> decide

/-- The Laplacian matrix of `g2Graph` equals `g2Laplacian`. -/
theorem g2Graph_laplacian : g2Graph.laplacian = g2Laplacian := by
  rw [SignedIncidenceHypergraph.laplacian_def, g2Graph_incMatrix.1]
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- The `(v₁, v₃)`-adjacency on `e₃` (`5 → 6`) and the `(v₁, v₂)`-adjacency on `e₁` (`0 → 1`) in
`g2Graph` are both negative (`stepSign = -1`). -/
theorem g2Graph_neg_adjacencies :
    let m₁₃ : g2Graph.P1Map := ⟨5, 6, rfl⟩
    let m₁₂ : g2Graph.P1Map := ⟨0, 1, rfl⟩
    m₁₃.IsAdjacency ∧ m₁₃.stepSign = -1 ∧ m₁₂.IsAdjacency ∧ m₁₂.stepSign = -1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### Characteristic Polynomials of $G_1$ and $G_1^*$ (`eq:1`–`eq:4`) and $G_2$ -/

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.succAbove, Fin.lt_def]
  ring

private theorem det_fin_five {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R) :
    A.det = A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  norm_num [pow_succ]
  ring

/-- Expanded diagonal characteristic polynomial $\chi(\mathbf{L}_{G_1}, \mathbf{x}_V)$ of $G_1$.
-/
theorem g1_diagCharPoly_eq :
    diagCharPoly g1Graph.laplacian =
      -(8 * MvPolynomial.X 1) - 8 * MvPolynomial.X 2 - 8 * MvPolynomial.X 3 -
      8 * MvPolynomial.X 0 + 5 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      4 * MvPolynomial.X 0 * MvPolynomial.X 2 + 5 * MvPolynomial.X 0 * MvPolynomial.X 3 +
      5 * MvPolynomial.X 1 * MvPolynomial.X 2 + 8 * MvPolynomial.X 1 * MvPolynomial.X 3 +
      5 * MvPolynomial.X 2 * MvPolynomial.X 3 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 -
      3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 := by
  rw [diagCharPoly_def, g1Graph_laplacian, det_fin_four]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply, g1Laplacian,
    Matrix.of_apply]
  norm_num
  ring

private theorem fin5_succ_0 : (0 : Fin 4).succ = 1 := rfl
private theorem fin5_succ_1 : (1 : Fin 4).succ = 2 := rfl
private theorem fin5_succ_2 : (2 : Fin 4).succ = 3 := rfl
private theorem fin5_succ_3 : (3 : Fin 4).succ = 4 := rfl
private theorem fin5_sa_00 : (0 : Fin 5).succAbove 0 = 1 := rfl
private theorem fin5_sa_01 : (0 : Fin 5).succAbove 1 = 2 := rfl
private theorem fin5_sa_02 : (0 : Fin 5).succAbove 2 = 3 := rfl
private theorem fin5_sa_03 : (0 : Fin 5).succAbove 3 = 4 := rfl
private theorem fin5_sa_10 : (1 : Fin 5).succAbove 0 = 0 := rfl
private theorem fin5_sa_11 : (1 : Fin 5).succAbove 1 = 2 := rfl
private theorem fin5_sa_12 : (1 : Fin 5).succAbove 2 = 3 := rfl
private theorem fin5_sa_13 : (1 : Fin 5).succAbove 3 = 4 := rfl
private theorem fin5_sa_20 : (2 : Fin 5).succAbove 0 = 0 := rfl
private theorem fin5_sa_21 : (2 : Fin 5).succAbove 1 = 1 := rfl
private theorem fin5_sa_22 : (2 : Fin 5).succAbove 2 = 3 := rfl
private theorem fin5_sa_23 : (2 : Fin 5).succAbove 3 = 4 := rfl
private theorem fin5_sa_30 : (3 : Fin 5).succAbove 0 = 0 := rfl
private theorem fin5_sa_31 : (3 : Fin 5).succAbove 1 = 1 := rfl
private theorem fin5_sa_32 : (3 : Fin 5).succAbove 2 = 2 := rfl
private theorem fin5_sa_33 : (3 : Fin 5).succAbove 3 = 4 := rfl
private theorem fin5_sa_40 : (4 : Fin 5).succAbove 0 = 0 := rfl
private theorem fin5_sa_41 : (4 : Fin 5).succAbove 1 = 1 := rfl
private theorem fin5_sa_42 : (4 : Fin 5).succAbove 2 = 2 := rfl
private theorem fin5_sa_43 : (4 : Fin 5).succAbove 3 = 3 := rfl

/-- Expanded diagonal characteristic polynomial $\chi(\mathbf{L}_{G_1^*}, \mathbf{x}_E)$ of
$G_1^*$. -/
theorem g1_dual_diagCharPoly_eq :
    diagCharPoly g1Graph.dual.laplacian =
      -4 * MvPolynomial.X 0 * MvPolynomial.X 3 - 4 * MvPolynomial.X 1 * MvPolynomial.X 2 -
      4 * MvPolynomial.X 0 * MvPolynomial.X 4 - 4 * MvPolynomial.X 1 * MvPolynomial.X 3 -
      4 * MvPolynomial.X 1 * MvPolynomial.X 4 - 4 * MvPolynomial.X 2 * MvPolynomial.X 4 -
      4 * MvPolynomial.X 3 * MvPolynomial.X 4 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      4 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 +
      3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      3 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 +
      4 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      3 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 4 -
      2 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 -
      2 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 *
        MvPolynomial.X 4 := by
  rw [diagCharPoly_def, g1Graph_dual_laplacian, det_fin_five]
  simp only [det_fin_four, Matrix.submatrix_apply, fin5_succ_0, fin5_succ_1, fin5_succ_2,
    fin5_succ_3, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11,
    fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30,
    fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply, g1DualLaplacian,
    Matrix.of_apply]
  norm_num
  ring

/-- Traditional Laplacian characteristic polynomial $\chi(\mathbf{L}_{G_1}, x)$ of $G_1$. -/
theorem g1_laplacian_charpoly_eq :
    g1Graph.laplacian.charpoly =
      Polynomial.X ^ 4 - 10 * Polynomial.X ^ 3 + 32 * Polynomial.X ^ 2 - 32 * Polynomial.X := by
  rw [← diagCharPoly_eval_const, g1_diagCharPoly_eq]
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, MvPolynomial.eval₂Hom_X']
  ring

/-- Traditional dual Laplacian characteristic polynomial $\chi(\mathbf{L}_{G_1^*}, x)$ of
$G_1^*$. -/
theorem g1_dual_laplacian_charpoly_eq :
    g1Graph.dual.laplacian.charpoly =
      Polynomial.X ^ 5 - 10 * Polynomial.X ^ 4 + 32 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 := by
  rw [← diagCharPoly_eval_const, g1_dual_diagCharPoly_eq]
  simp only [map_sub, map_add, map_mul, map_neg, map_ofNat, MvPolynomial.eval₂Hom_X']
  ring

/-- Expanded 29-term total-minor polynomial $\chi(\mathbf{L}_{G_2}, \mathbf{X})$ of $G_2$. -/
theorem g2_totalMinorPoly_eq :
    totalMinorPoly g2Graph.laplacian =
      -1 + 2 * MvPolynomial.X (0, 0) - 3 * MvPolynomial.X (0, 1) - 2 * MvPolynomial.X (0, 2) -
      3 * MvPolynomial.X (1, 0) + 6 * MvPolynomial.X (1, 1) + 4 * MvPolynomial.X (1, 2) -
      2 * MvPolynomial.X (2, 0) + 4 * MvPolynomial.X (2, 1) + 3 * MvPolynomial.X (2, 2) -
      3 * MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) +
      3 * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) -
      2 * MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) +
      2 * MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) -
      2 * MvPolynomial.X (0, 0) * MvPolynomial.X (2, 1) +
      2 * MvPolynomial.X (0, 1) * MvPolynomial.X (2, 0) -
      2 * MvPolynomial.X (0, 0) * MvPolynomial.X (2, 2) +
      2 * MvPolynomial.X (0, 2) * MvPolynomial.X (2, 0) +
      MvPolynomial.X (0, 1) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (0, 2) * MvPolynomial.X (2, 1) +
      MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) -
      2 * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) +
      2 * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) +
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) +
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) +
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0) := by
  rw [totalMinorPoly_def, g2Graph_laplacian, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply, g2Laplacian]
  norm_num
  ring

/-! ### Contributor Examples from Section 1.2 (`fig:Conts`) and Section 3.1 (`fig:contdual`) -/

/-- Minor specification `[(0, 1)]` used in the first contributor restriction example on $G_1$. -/
@[expose] def g1Fig2Spec1 : MinorSpec (Fin 4) :=
  MinorSpec.ofList [0] [1] (by decide) (by decide) rfl

/-- Minor specification `[(0, 1), (3, 3)]` used in the second contributor restriction example on
$G_1$. -/
@[expose] def g1Fig2Spec2 : MinorSpec (Fin 4) :=
  MinorSpec.ofList [0, 3] [1, 3] (by decide) (by decide) rfl

/-- Contributor of $G_1$ from `Fig2ContExPaper.pdf` corresponding to `(v₁ v₂ v₃)(v₄)` with a
backstep at `v₄` along `e₄` (`7 → 7`). -/
@[expose] def g1Fig2Cont : Contributor g1Graph where
  step v := match v with
    | 0 => ⟨0, 1, rfl⟩
    | 1 => ⟨2, 3, rfl⟩
    | 2 => ⟨9, 8, rfl⟩
    | 3 => ⟨7, 7, rfl⟩
  tail_port v := by fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
     fun w ↦ by
       fin_cases w <;>
         (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩)⟩

/-- Properties of `g1Fig2Cont`: permutation `(0 1 2)(3)`, backstep at `3`, edge-monicness, and
`csgn = -1`, together with its restricted-contributor realizations. -/
theorem g1Fig2Cont_properties :
    g1Fig2Cont.perm 0 = 1 ∧ g1Fig2Cont.perm 1 = 2 ∧ g1Fig2Cont.perm 2 = 0 ∧
      g1Fig2Cont.perm 3 = 3 ∧ (g1Fig2Cont.step 3).IsBackstep ∧ g1Fig2Cont.IsEdgeMonic ∧
      g1Fig2Cont.csgn = -1 ∧
      ∃ (r₁ : RestrictedContributor g1Graph g1Fig2Spec1)
        (r₂ : RestrictedContributor g1Graph g1Fig2Spec2),
        r₁.toContributor = g1Fig2Cont ∧ r₂.toContributor = g1Fig2Cont := by
  have hp0 : g1Fig2Cont.perm 0 = 1 := rfl
  have hp1 : g1Fig2Cont.perm 1 = 2 := rfl
  have hp2 : g1Fig2Cont.perm 2 = 0 := rfl
  have hp3 : g1Fig2Cont.perm 3 = 3 := rfl
  have hbs : (g1Fig2Cont.step 3).IsBackstep := rfl
  have hm : g1Fig2Cont.IsEdgeMonic := by
    rw [Contributor.isEdgeMonic_iff]
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hperm : g1Fig2Cont.perm = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    ext v; fin_cases v <;> decide
  have hcsgn : g1Fig2Cont.csgn = -1 := by
    rw [Contributor.csgn_eq_perm_sign_mul_prod, hperm, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2), Fin.prod_univ_four]
    decide
  let r₁ : RestrictedContributor g1Graph g1Fig2Spec1 := ⟨g1Fig2Cont, fun p hp ↦ by
    rw [g1Fig2Spec1, MinorSpec.mem_ofList_pairs] at hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hp
    subst hp; exact hp0⟩
  let r₂ : RestrictedContributor g1Graph g1Fig2Spec2 := ⟨g1Fig2Cont, fun p hp ↦ by
    rw [g1Fig2Spec2, MinorSpec.mem_ofList_pairs] at hp
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl <;> (first | exact hp0 | exact hp3)⟩
  exact ⟨hp0, hp1, hp2, hp3, hbs, hm, hcsgn, r₁, r₂, rfl, rfl⟩

/-- Non-edge-monic contributor of $G_2$ from `Fig2ContExPaper.pdf` associated to `(v₁ v₂ v₃)`,
using `e₁` (`0`) for `v₁ → v₂`, `e₂` (`1`) for `v₂ → v₃`, and reusing `e₁` for `v₃ → v₁`. -/
@[expose] def g2Fig2Cont : Contributor g2Graph where
  step v := match v with
    | 0 => ⟨0, 1, rfl⟩
    | 1 => ⟨3, 4, rfl⟩
    | 2 => ⟨2, 0, rfl⟩
  tail_port v := by fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
     fun w ↦ by
       fin_cases w <;> (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)⟩

/-- `g2Fig2Cont` realizes `(0 1 2)` and fails edge-monicness because `0` and `2` share edge `0`.
-/
theorem g2Fig2Cont_not_isEdgeMonic :
    g2Fig2Cont.perm 0 = 1 ∧ g2Fig2Cont.perm 1 = 2 ∧ g2Fig2Cont.perm 2 = 0 ∧
      ¬ g2Fig2Cont.IsEdgeMonic := by
  refine ⟨rfl, rfl, rfl, fun hm ↦ ?_⟩
  rw [Contributor.isEdgeMonic_iff] at hm
  have h02 : (0 : Fin 3) = 2 := hm (rfl : (g2Fig2Cont.step 0).edge = (g2Fig2Cont.step 2).edge)
  exact absurd h02 (by decide)

/-- Contributor of $G_1$ from `Fig9ContDuals1.pdf` (`v₁ → v₂ → v₃ → v₁` on `e₁, e₂, e₅` and a
backstep at `v₄` along `e₃`, leaving edge `e₄` unused). -/
@[expose] def g1Fig9Cont : Contributor g1Graph where
  step v := match v with
    | 0 => ⟨0, 1, rfl⟩
    | 1 => ⟨2, 3, rfl⟩
    | 2 => ⟨9, 8, rfl⟩
    | 3 => ⟨4, 4, rfl⟩
  tail_port v := by fin_cases v <;> rfl
  bijective_head :=
    ⟨fun a b h ↦ by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
     fun w ↦ by
       fin_cases w <;>
         (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩)⟩

private def g1Fig9DualStep (e : Fin 5) : g1Graph.dual.P1Map :=
  match e with
  | 0 => ⟨0, 8, rfl⟩
  | 1 => ⟨2, 1, rfl⟩
  | 2 => ⟨4, 4, rfl⟩
  | 3 => ⟨6, 6, rfl⟩
  | 4 => ⟨9, 3, rfl⟩

private theorem g1Fig9DualStep_tailVertex (e : Fin 5) :
    (g1Fig9DualStep e).tailVertex = e := by fin_cases e <;> rfl

private theorem g1Fig9DualStep_headVertex_ne (e : Fin 5) (he : e ≠ 3) :
    (g1Fig9DualStep e).headVertex ≠ 3 := by
  fin_cases e
  exacts [by decide, by decide, by decide, absurd rfl he, by decide]

private theorem g1Fig9DualStep_headVertex_inj (a b : Fin 5) (ha : a ≠ 3) (hb : b ≠ 3)
    (h : (g1Fig9DualStep a).headVertex = (g1Fig9DualStep b).headVertex) : a = b := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | rfl
    | exact absurd h (by decide)

/-- Dual reduced contributor of `g1Fig9Cont` in $G_1^*$ (`Fig9ContDuals1.pdf`), reduced at the
unused hyperedge `e₄` (`3 : Fin 5`). -/
def g1Fig9Dual : ReducedContributor g1Graph.dual (MinorSpec.diag {3}) where
  step e := g1Fig9DualStep e.1
  tail_port e := g1Fig9DualStep_tailVertex e.1
  head_notMem e := by
    simp only [MinorSpec.diag_colSet, Finset.mem_singleton]
    exact g1Fig9DualStep_headVertex_ne e.1 (by simpa using e.2)
  bijective_head := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ Subtype.ext ?_, rfl⟩
    exact g1Fig9DualStep_headVertex_inj a.1 b.1 (by simpa using a.2) (by simpa using b.2)
      (congrArg Subtype.val h)

private def g1Fig9BetaFun (v : Fin 4) : Fin 5 :=
  match v with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2

private def g1Fig9BetaInv (e : Fin 5) : Fin 4 :=
  match e with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 0 | 4 => 2

private def g1Fig9GammaFun (v : Fin 4) : Fin 5 :=
  match v with | 0 => 1 | 1 => 4 | 2 => 0 | 3 => 2

private def g1Fig9GammaInv (e : Fin 5) : Fin 4 :=
  match e with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 0 | 4 => 1

/-- `g1Fig9Cont` (as a `⊥`-reduced contributor) and `g1Fig9Dual` form a contributor-dual pair
with equal contributor sign `-1` (`Fig9ContDuals1.pdf`). -/
theorem g1Fig9Cont_dual :
    IsContributorDual (Contributor.equivReducedBot g1Graph g1Fig9Cont) g1Fig9Dual ∧
      (Contributor.equivReducedBot g1Graph g1Fig9Cont).csgn = -1 ∧ g1Fig9Dual.csgn = -1 := by
  let β : {v : Fin 4 // v ∉ (⊥ : MinorSpec (Fin 4)).rowSet} ≃
      {e : Fin 5 // e ∉ (MinorSpec.diag ({3} : Finset (Fin 5))).rowSet} :=
    { toFun := fun v ↦ ⟨g1Fig9BetaFun v.1, by
        rcases v with ⟨⟨x, hlt⟩, _⟩
        match x with
        | 0 | 1 | 2 | 3 => simp [g1Fig9BetaFun]
        | n + 4 => omega⟩
      invFun := fun e ↦ ⟨g1Fig9BetaInv e.1, by simp⟩
      left_inv := fun ⟨⟨x, hlt⟩, _⟩ ↦ by
        match x with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega
      right_inv := fun ⟨⟨x, hlt⟩, hx⟩ ↦ by
        match x with
        | 0 | 1 | 2 | 4 => rfl
        | 3 => exact False.elim (hx (by simp))
        | n + 5 => omega }
  let γ : {v : Fin 4 // v ∉ (⊥ : MinorSpec (Fin 4)).rowSet} ≃
      {e : Fin 5 // e ∉ (MinorSpec.diag ({3} : Finset (Fin 5))).rowSet} :=
    { toFun := fun v ↦ ⟨g1Fig9GammaFun v.1, by
        rcases v with ⟨⟨x, hlt⟩, _⟩
        match x with
        | 0 | 1 | 2 | 3 => simp [g1Fig9GammaFun]
        | n + 4 => omega⟩
      invFun := fun e ↦ ⟨g1Fig9GammaInv e.1, by simp⟩
      left_inv := fun ⟨⟨x, hlt⟩, _⟩ ↦ by
        match x with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega
      right_inv := fun ⟨⟨x, hlt⟩, hx⟩ ↦ by
        match x with
        | 0 | 1 | 2 | 4 => rfl
        | 3 => exact False.elim (hx (by simp))
        | n + 5 => omega }
  have hdual : IsContributorDual (Contributor.equivReducedBot g1Graph g1Fig9Cont) g1Fig9Dual :=
    ⟨⟨β, fun ⟨⟨x, _⟩, _⟩ ↦ by
        match x with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega⟩,
     ⟨γ, fun ⟨⟨x, _⟩, _⟩ ↦ by
        match x with | 0 | 1 | 2 | 3 => rfl | n + 4 => omega⟩⟩
  have hcsgn : (Contributor.equivReducedBot g1Graph g1Fig9Cont).csgn = -1 := by
    rw [← Contributor.csgn_eq_reducedBot]
    have hperm : g1Fig9Cont.perm = Equiv.swap 0 1 * Equiv.swap 1 2 := by
      ext v; fin_cases v <;> decide
    rw [Contributor.csgn_eq_perm_sign_mul_prod, hperm, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2), Fin.prod_univ_four]
    decide
  have hcsgnD : g1Fig9Dual.csgn = -1 := by
    have heq := hdual.csgn_dual_eq
    have hpermL : (⊥ : MinorSpec (Fin 4)).rowPerm hdual.colSet_eq_rowSet = 1 := by
      ext u; exact False.elim (by simpa using u.2)
    rw [hpermL, MinorSpec.rowPerm_diag] at heq
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, hcsgn] at heq
    exact heq
  exact ⟨hdual, hcsgn, hcsgnD⟩

end Papers.arxiv_2506_12271
