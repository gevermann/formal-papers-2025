module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2511_14651.MatrixDerivatives

/-!
# Derivative of the Truncated Eigenvalue Decomposition (tEVD)

Formalization of Section 3 of Jan Naumann, *Derivative of the truncated singular value and eigen
decomposition* (`arXiv:2511.14651`), covering the general block eigendecomposition, the full
eigenvalue-relation derivative and gauge-fixing transformation, the non-degenerate block
decomposition, the kept eigenvalue derivative, the two-part decomposition
`dx = xbar * evdDxTilde1 ybar dx + evdDxTilde2 xbar ybar dx`, the gauge-fixed diagonal entry
formula, and the constrained Sylvester equation characterizing `evdDxTilde2`.

## Main declarations

- **Block truncated eigendecomposition**:
  - `IsTruncatedEVD`, `isTruncatedEVD_def`, `isTruncatedEVD_iff`,
    `isTruncatedEVD_iff_block_eq`, `fromRows_mul_fromCols_eq_one_iff`,
    `mul_fromCols_eq_fromCols_mul_fromBlocks_iff`, `eq_sum_of_eig_blocks`,
    `IsTruncatedEVD.eq_sum`, `IsTruncatedEVD.y_mul_A`,
    `IsTruncatedEVD.y_perp_mul_A`, `IsTruncatedEVD.mul_x_mul_y`.
- **Full derivative and gauge transformation**:
  - `hasDerivAt_matrix_fromCols`, `hasDerivAt_matrix_fromBlocks`,
    `hasDerivAt_eig_eq`, `eig_sylvester_full_of_eq`, `eig_sylvester_full`,
    `eig_sylvester_gauge_inv_of_eq`, `eig_sylvester_gauge_inv`,
    `eig_sylvester_gauge_of_eq`, `eig_sylvester_gauge`.
- **Non-degenerate truncated EVD derivatives**:
  - `diagonal_of_commute_diagonal`, `eig_sylvester_gauge_blocks_iff`,
    `eig_sylvester_gauge_blocks`, `eig_dlambda_eq`,
    `evdDxTilde1`, `evdDxTilde1_def`, `evdDxTilde1_apply`,
    `evdDxTilde2`, `evdDxTilde2_def`, `evdDxTilde2_apply`,
    `evd_dx_split`, `offDiagMask_hadamard_evdDxTilde1`,
    `dx_entry_eq_zero_of_eventually_eq_one`,
    `gamma_diag_eq_inv_of_eventually_eq_one`, `evd_gauge_sum_eq_zero`,
    `evdDxTilde1_diag_eq`, `evdDxTilde1_diag_eq_of_eventually`.
- **Sylvester equation and constrained uniqueness for `evdDxTilde2`**:
  - `evd_sylvester_elim_perp`, `mul_xbar_mul_ybar_eq`,
    `evdDxTilde2_sylvester`, `ybar_mul_evdDxTilde2`,
    `existsUnique_evd_sylvester`, `evdDxTilde2_sylvester_iff`,
    `existsUnique_evdDxTilde2_sylvester`, `xbar_mul_sylvester_eq`,
    `xbar_mul_diag_mem_ker_evd_sylvester`.

## Source correspondence

Correspondence with `main.tex` (Section 3, lines 551–635):
- Section 3 (`\label{eq:eig_xy_rel}`, lines 553–572): `IsTruncatedEVD`,
  `fromRows_mul_fromCols_eq_one_iff`,
  `mul_fromCols_eq_fromCols_mul_fromBlocks_iff`, `eq_sum_of_eig_blocks`, and
  `IsTruncatedEVD.eq_sum`.
- Section 3.1 (lines 574–594): `hasDerivAt_eig_eq` (line 578),
  `eig_sylvester_full` (line 582), `eig_sylvester_gauge_inv` (line 591), and
  `eig_sylvester_gauge` (line 592).
- Section 3.2 (`\label{eq:eig_dlambda_full}`, lines 596–635):
  `diagonal_of_commute_diagonal` (line 598), `eig_sylvester_gauge_blocks_iff` and
  `eig_sylvester_gauge_blocks` (lines 602–605), `eig_dlambda_eq` (line 609),
  `evdDxTilde1`, `evdDxTilde2`, and `evd_dx_split` (line 611),
  `offDiagMask_hadamard_evdDxTilde1` (line 615),
  `evd_gauge_sum_eq_zero` (line 620), `evdDxTilde1_diag_eq` (repaired line 621),
  `evd_sylvester_elim_perp` (line 626), `mul_xbar_mul_ybar_eq` (line 628),
  `evdDxTilde2_sylvester` (line 630), and uniqueness under the constraint `ybar * W = 0`
  (`existsUnique_evdDxTilde2_sylvester`, `xbar_mul_diag_mem_ker_evd_sylvester`).

## Formalization Notes

- Section 3.2 (line 621): the paper displays
  `-\left(\frac{1}{\bar{x}_{mk}} \sum_{l \neq k} \bar{x}_{ml} \widetilde{\dd x}_{1_{lk}} +`
  `\widetilde{\dd x}_{2_{mk}}\right)`, omitting parentheses around the sum together with
  `\widetilde{\dd x}_{2_{mk}}`. From line 620 (`\sum_l \bar{x}_{ml} \widetilde{\dd x}_{1_{lk}} +`
  `\widetilde{\dd x}_{2_{mk}} = 0`), solving for `\widetilde{\dd x}_{1_{kk}}` multiplies both
  terms by `-\bar{x}_{mk}^{-1}`, formalized in `evdDxTilde1_diag_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix

open scoped Matrix Matrix.Norms.Elementwise
open Filter Topology

section BlockEVD

/-- Predicate expressing that `(x, lam, y)` and `(x_perp, lam_perp, y_perp)` form a block
truncated eigendecomposition of `A : Matrix n n ℂ`: both eigenvalue blocks `lam` and `lam_perp`
are diagonal, `fromRows y y_perp` and `fromCols x x_perp` are two-sided inverses, and
`A * x = x * lam`, `A * x_perp = x_perp * lam_perp`. -/
def IsTruncatedEVD {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix n n ℂ) (x : Matrix n ι₁ ℂ) (lam : Matrix ι₁ ι₁ ℂ) (y : Matrix ι₁ n ℂ)
    (x_perp : Matrix n ι₂ ℂ) (lam_perp : Matrix ι₂ ι₂ ℂ) (y_perp : Matrix ι₂ n ℂ) : Prop :=
  lam.IsDiag ∧ lam_perp.IsDiag ∧
  y * x = 1 ∧ y_perp * x_perp = 1 ∧
  y_perp * x = 0 ∧ y * x_perp = 0 ∧
  x * y + x_perp * y_perp = 1 ∧
  A * x = x * lam ∧ A * x_perp = x_perp * lam_perp

/-- Defining equality for `IsTruncatedEVD`. -/
theorem isTruncatedEVD_def {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix n n ℂ) (x : Matrix n ι₁ ℂ) (lam : Matrix ι₁ ι₁ ℂ) (y : Matrix ι₁ n ℂ)
    (x_perp : Matrix n ι₂ ℂ) (lam_perp : Matrix ι₂ ι₂ ℂ) (y_perp : Matrix ι₂ n ℂ) :
    IsTruncatedEVD A x lam y x_perp lam_perp y_perp =
      (lam.IsDiag ∧ lam_perp.IsDiag ∧
        y * x = 1 ∧ y_perp * x_perp = 1 ∧
        y_perp * x = 0 ∧ y * x_perp = 0 ∧
        x * y + x_perp * y_perp = 1 ∧
        A * x = x * lam ∧ A * x_perp = x_perp * lam_perp) :=
  rfl

/-- Characterization of `IsTruncatedEVD` as the conjunction of its defining conditions. -/
theorem isTruncatedEVD_iff {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix n n ℂ) (x : Matrix n ι₁ ℂ) (lam : Matrix ι₁ ι₁ ℂ) (y : Matrix ι₁ n ℂ)
    (x_perp : Matrix n ι₂ ℂ) (lam_perp : Matrix ι₂ ι₂ ℂ) (y_perp : Matrix ι₂ n ℂ) :
    IsTruncatedEVD A x lam y x_perp lam_perp y_perp ↔
      lam.IsDiag ∧ lam_perp.IsDiag ∧
      y * x = 1 ∧ y_perp * x_perp = 1 ∧
      y_perp * x = 0 ∧ y * x_perp = 0 ∧
      x * y + x_perp * y_perp = 1 ∧
      A * x = x * lam ∧ A * x_perp = x_perp * lam_perp :=
  Iff.rfl

section Accessors

variable {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
  {A : Matrix n n ℂ} {x : Matrix n ι₁ ℂ} {lam : Matrix ι₁ ι₁ ℂ} {y : Matrix ι₁ n ℂ}
  {x_perp : Matrix n ι₂ ℂ} {lam_perp : Matrix ι₂ ι₂ ℂ} {y_perp : Matrix ι₂ n ℂ}

/-- The kept eigenvalue block `lam` in a truncated EVD is diagonal. -/
theorem IsTruncatedEVD.lam_isDiag
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : lam.IsDiag :=
  h.1

/-- The discarded eigenvalue block `lam_perp` in a truncated EVD is diagonal. -/
theorem IsTruncatedEVD.lam_perp_isDiag
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : lam_perp.IsDiag :=
  h.2.1

/-- Biorthogonality relation `y * x = 1` in a truncated EVD. -/
theorem IsTruncatedEVD.y_mul_x
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : y * x = 1 :=
  h.2.2.1

/-- Biorthogonality relation `y_perp * x_perp = 1` in a truncated EVD. -/
theorem IsTruncatedEVD.y_perp_mul_x_perp
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : y_perp * x_perp = 1 :=
  h.2.2.2.1

/-- Cross-orthogonality relation `y_perp * x = 0` in a truncated EVD. -/
theorem IsTruncatedEVD.y_perp_mul_x
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : y_perp * x = 0 :=
  h.2.2.2.2.1

/-- Cross-orthogonality relation `y * x_perp = 0` in a truncated EVD. -/
theorem IsTruncatedEVD.y_mul_x_perp
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : y * x_perp = 0 :=
  h.2.2.2.2.2.1

/-- Completeness relation `x * y + x_perp * y_perp = 1` in a truncated EVD. -/
theorem IsTruncatedEVD.x_mul_y_add
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : x * y + x_perp * y_perp = 1 :=
  h.2.2.2.2.2.2.1

/-- Kept right-eigenvector equation `A * x = x * lam` in a truncated EVD. -/
theorem IsTruncatedEVD.mul_x
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : A * x = x * lam :=
  h.2.2.2.2.2.2.2.1

/-- Discarded right-eigenvector equation `A * x_perp = x_perp * lam_perp` in a truncated EVD. -/
theorem IsTruncatedEVD.mul_x_perp
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) : A * x_perp = x_perp * lam_perp :=
  h.2.2.2.2.2.2.2.2

end Accessors

/-- Block equivalence between two-sided invertibility of the full eigenvector matrices
`fromRows y y_perp` and `fromCols x x_perp` and the five truncated biorthogonality and
completeness identities. -/
theorem fromRows_mul_fromCols_eq_one_iff {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    [Semiring α] (x : Matrix n ι₁ α) (x_perp : Matrix n ι₂ α)
    (y : Matrix ι₁ n α) (y_perp : Matrix ι₂ n α) :
    fromRows y y_perp * fromCols x x_perp = 1 ∧ fromCols x x_perp * fromRows y y_perp = 1 ↔
      y * x = 1 ∧ y_perp * x_perp = 1 ∧ y_perp * x = 0 ∧ y * x_perp = 0 ∧
        x * y + x_perp * y_perp = 1 := by
  rw [fromRows_mul_fromCols, fromCols_mul_fromRows, ← fromBlocks_one (l := ι₁) (m := ι₂),
    fromBlocks_inj]
  tauto

/-- Block equivalence between the full right-eigenvector equation
`A * fromCols x x_perp = fromCols x x_perp * fromBlocks lam 0 0 lam_perp` and the separate
eigenvalue equations on the kept and discarded blocks. -/
theorem mul_fromCols_eq_fromCols_mul_fromBlocks_iff {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [Semiring α]
    (A : Matrix n n α) (x : Matrix n ι₁ α) (lam : Matrix ι₁ ι₁ α)
    (x_perp : Matrix n ι₂ α) (lam_perp : Matrix ι₂ ι₂ α) :
    A * fromCols x x_perp = fromCols x x_perp * fromBlocks lam 0 0 lam_perp ↔
      A * x = x * lam ∧ A * x_perp = x_perp * lam_perp := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    fromCols_ext_iff]

/-- Equivalence between `IsTruncatedEVD` and the block-matrix form of the full
eigendecomposition relations (lines 561–571). -/
theorem isTruncatedEVD_iff_block_eq {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix n n ℂ) (x : Matrix n ι₁ ℂ) (lam : Matrix ι₁ ι₁ ℂ) (y : Matrix ι₁ n ℂ)
    (x_perp : Matrix n ι₂ ℂ) (lam_perp : Matrix ι₂ ι₂ ℂ) (y_perp : Matrix ι₂ n ℂ) :
    IsTruncatedEVD A x lam y x_perp lam_perp y_perp ↔
      lam.IsDiag ∧ lam_perp.IsDiag ∧
      fromRows y y_perp * fromCols x x_perp = 1 ∧
      fromCols x x_perp * fromRows y y_perp = 1 ∧
      A * fromCols x x_perp = fromCols x x_perp * fromBlocks lam 0 0 lam_perp := by
  have h1 := fromRows_mul_fromCols_eq_one_iff x x_perp y y_perp
  have h2 := mul_fromCols_eq_fromCols_mul_fromBlocks_iff A x lam x_perp lam_perp
  rw [isTruncatedEVD_iff]
  tauto

/-- Reconstructing `A` as the sum `x * lam * y + x_perp * lam_perp * y_perp` from the full block
eigenvalue relation and `fromCols x x_perp * fromRows y y_perp = 1`. -/
theorem eq_sum_of_eig_blocks {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [Semiring α]
    {A : Matrix n n α} {x : Matrix n ι₁ α} {lam : Matrix ι₁ ι₁ α} {y : Matrix ι₁ n α}
    {x_perp : Matrix n ι₂ α} {lam_perp : Matrix ι₂ ι₂ α} {y_perp : Matrix ι₂ n α}
    (hAX : A * fromCols x x_perp = fromCols x x_perp * fromBlocks lam 0 0 lam_perp)
    (hXY : fromCols x x_perp * fromRows y y_perp = 1) :
    A = x * lam * y + x_perp * lam_perp * y_perp := by
  calc
    A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (fromCols x x_perp * fromRows y y_perp) := by rw [hXY]
    _ = (A * fromCols x x_perp) * fromRows y y_perp := (Matrix.mul_assoc _ _ _).symm
    _ = (fromCols x x_perp * fromBlocks lam 0 0 lam_perp) * fromRows y y_perp := by rw [hAX]
    _ = fromCols (x * lam) (x_perp * lam_perp) * fromRows y y_perp := by
      rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add]
    _ = x * lam * y + x_perp * lam_perp * y_perp := fromCols_mul_fromRows _ _ _ _

section Corollaries

variable {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
  {A : Matrix n n ℂ} {x : Matrix n ι₁ ℂ} {lam : Matrix ι₁ ι₁ ℂ} {y : Matrix ι₁ n ℂ}
  {x_perp : Matrix n ι₂ ℂ} {lam_perp : Matrix ι₂ ι₂ ℂ} {y_perp : Matrix ι₂ n ℂ}

/-- The full left-inverse relation `fromRows y y_perp * fromCols x x_perp = 1` from
`IsTruncatedEVD`. -/
theorem IsTruncatedEVD.fromRows_mul_fromCols
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    fromRows y y_perp * fromCols x x_perp = 1 :=
  ((fromRows_mul_fromCols_eq_one_iff x x_perp y y_perp).mpr
    ⟨h.y_mul_x, h.y_perp_mul_x_perp, h.y_perp_mul_x, h.y_mul_x_perp, h.x_mul_y_add⟩).1

/-- The full right-inverse relation `fromCols x x_perp * fromRows y y_perp = 1` from
`IsTruncatedEVD`. -/
theorem IsTruncatedEVD.fromCols_mul_fromRows
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    fromCols x x_perp * fromRows y y_perp = 1 :=
  ((fromRows_mul_fromCols_eq_one_iff x x_perp y y_perp).mpr
    ⟨h.y_mul_x, h.y_perp_mul_x_perp, h.y_perp_mul_x, h.y_mul_x_perp, h.x_mul_y_add⟩).2

/-- The full block eigenvalue relation `A * fromCols x x_perp = fromCols x x_perp * fromBlocks ...`
from `IsTruncatedEVD`. -/
theorem IsTruncatedEVD.mul_fromCols
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    A * fromCols x x_perp = fromCols x x_perp * fromBlocks lam 0 0 lam_perp :=
  (mul_fromCols_eq_fromCols_mul_fromBlocks_iff A x lam x_perp lam_perp).mpr
    ⟨h.mul_x, h.mul_x_perp⟩

/-- Sum decomposition `A = x * lam * y + x_perp * lam_perp * y_perp` from
`IsTruncatedEVD`. -/
theorem IsTruncatedEVD.eq_sum
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    A = x * lam * y + x_perp * lam_perp * y_perp :=
  eq_sum_of_eig_blocks h.mul_fromCols h.fromCols_mul_fromRows

/-- Kept left-eigenvector relation `y * A = lam * y` from `IsTruncatedEVD`. -/
theorem IsTruncatedEVD.y_mul_A
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    y * A = lam * y := by
  conv_lhs => rw [h.eq_sum]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.y_mul_x, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.y_mul_x_perp, Matrix.zero_mul, Matrix.zero_mul,
    add_zero]

/-- Discarded left-eigenvector relation `y_perp * A = lam_perp * y_perp` from
`IsTruncatedEVD`. -/
theorem IsTruncatedEVD.y_perp_mul_A
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    y_perp * A = lam_perp * y_perp := by
  conv_lhs => rw [h.eq_sum]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.y_perp_mul_x, Matrix.zero_mul,
    Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.y_perp_mul_x_perp,
    Matrix.one_mul]

/-- Kept subspace action `A * x * y = x * lam * y` from `IsTruncatedEVD`. -/
theorem IsTruncatedEVD.mul_x_mul_y
    (h : IsTruncatedEVD A x lam y x_perp lam_perp y_perp) :
    A * x * y = x * lam * y := by
  rw [h.mul_x]

end Corollaries

end BlockEVD

section FullDerivative

/-- Differentiating a column-partitioned matrix curve `fun t ↦ fromCols (X₁ t) (X₂ t)` over
`ℝ`. -/
theorem hasDerivAt_matrix_fromCols {n ι₁ ι₂ α : Type*}
    [Finite n] [Finite ι₁] [Finite ι₂] [NormedAddCommGroup α] [NormedSpace ℝ α]
    {X₁ : ℝ → Matrix n ι₁ α} {X₂ : ℝ → Matrix n ι₂ α}
    {X₁' : Matrix n ι₁ α} {X₂' : Matrix n ι₂ α} {t₀ : ℝ}
    (h₁ : HasDerivAt X₁ X₁' t₀) (h₂ : HasDerivAt X₂ X₂' t₀) :
    HasDerivAt (fun t ↦ fromCols (X₁ t) (X₂ t)) (fromCols X₁' X₂') t₀ := by
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  rcases j with j | j
  · exact hasDerivAt_matrix_apply h₁ i j
  · exact hasDerivAt_matrix_apply h₂ i j

/-- Differentiating a 2×2 block matrix curve `fun t ↦ fromBlocks (A t) (B t) (C t) (D t)` over
`ℝ`. -/
theorem hasDerivAt_matrix_fromBlocks {n₁ n₂ m₁ m₂ α : Type*}
    [Finite n₁] [Finite n₂] [Finite m₁] [Finite m₂]
    [NormedAddCommGroup α] [NormedSpace ℝ α]
    {A : ℝ → Matrix n₁ m₁ α} {B : ℝ → Matrix n₁ m₂ α}
    {C : ℝ → Matrix n₂ m₁ α} {D : ℝ → Matrix n₂ m₂ α}
    {A' : Matrix n₁ m₁ α} {B' : Matrix n₁ m₂ α}
    {C' : Matrix n₂ m₁ α} {D' : Matrix n₂ m₂ α} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hB : HasDerivAt B B' t₀)
    (hC : HasDerivAt C C' t₀) (hD : HasDerivAt D D' t₀) :
    HasDerivAt (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fromBlocks A' B' C' D') t₀ := by
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · exact (hasDerivAt_matrix_apply hA) i j
  · exact (hasDerivAt_matrix_apply hB) i j
  · exact (hasDerivAt_matrix_apply hC) i j
  · exact (hasDerivAt_matrix_apply hD) i j

/-- Differentiating a locally constant eigendecomposition `A t * X t = X t * Λ t` at `t₀` gives
`dA * X t₀ + A t₀ * dX = dX * Λ t₀ + X t₀ * dΛ`. -/
theorem hasDerivAt_eig_eq {n m α : Type*} [Fintype n] [Fintype m]
    [NormedRing α] [NormedAlgebra ℝ α]
    {A : ℝ → Matrix n n α} {X : ℝ → Matrix n m α} {Λ : ℝ → Matrix m m α}
    {dA : Matrix n n α} {dX : Matrix n m α} {dΛ : Matrix m m α} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hX : HasDerivAt X dX t₀) (hΛ : HasDerivAt Λ dΛ t₀)
    (h_eig : ∀ᶠ t in 𝓝 t₀, A t * X t = X t * Λ t) :
    dA * X t₀ + A t₀ * dX = dX * Λ t₀ + X t₀ * dΛ :=
  (hasDerivAt_matrix_mul hA hX).unique ((hasDerivAt_matrix_mul hX hΛ).congr_of_eventuallyEq h_eig)

/-- Algebraic form of the full Sylvester relation for eigendecomposition derivatives: given
`A₀ * X₀ = X₀ * Λ₀`, `dA * X₀ + A₀ * dX = dX * Λ₀ + X₀ * dΛ`, and two-sided inverse `Y₀` of
`X₀`, one has `Y₀ * dA * X₀ - dΛ = Y₀ * dX * Λ₀ - Λ₀ * Y₀ * dX`. -/
theorem eig_sylvester_full_of_eq {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Ring α]
    {A₀ dA : Matrix n n α} {X₀ dX : Matrix n m α} {Λ₀ dΛ : Matrix m m α} {Y₀ : Matrix m n α}
    (h_eig : A₀ * X₀ = X₀ * Λ₀) (h_deriv : dA * X₀ + A₀ * dX = dX * Λ₀ + X₀ * dΛ)
    (hYX : Y₀ * X₀ = 1) (hXY : X₀ * Y₀ = 1) :
    Y₀ * dA * X₀ - dΛ = Y₀ * dX * Λ₀ - Λ₀ * Y₀ * dX := by
  have hYA : Y₀ * A₀ = Λ₀ * Y₀ := by
    calc
      Y₀ * A₀ = Y₀ * A₀ * 1 := (Matrix.mul_one _).symm
      _ = Y₀ * A₀ * (X₀ * Y₀) := by rw [hXY]
      _ = Y₀ * (A₀ * X₀) * Y₀ := by simp only [Matrix.mul_assoc]
      _ = Y₀ * (X₀ * Λ₀) * Y₀ := by rw [h_eig]
      _ = (Y₀ * X₀) * Λ₀ * Y₀ := by simp only [Matrix.mul_assoc]
      _ = Λ₀ * Y₀ := by rw [hYX, Matrix.one_mul]
  have hmul : Y₀ * (dA * X₀ + A₀ * dX) = Y₀ * (dX * Λ₀ + X₀ * dΛ) := by rw [h_deriv]
  rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc Y₀ A₀ dX, hYA,
    ← Matrix.mul_assoc Y₀ X₀ dΛ, hYX, Matrix.one_mul] at hmul
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [Matrix.mul_assoc] using hmul)

/-- Curve form of the full Sylvester relation for eigendecomposition derivatives. -/
theorem eig_sylvester_full {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [NormedRing α] [NormedAlgebra ℝ α]
    {A : ℝ → Matrix n n α} {X : ℝ → Matrix n m α} {Λ : ℝ → Matrix m m α}
    {dA : Matrix n n α} {dX : Matrix n m α} {dΛ : Matrix m m α} {Y₀ : Matrix m n α} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hX : HasDerivAt X dX t₀) (hΛ : HasDerivAt Λ dΛ t₀)
    (h_eig : ∀ᶠ t in 𝓝 t₀, A t * X t = X t * Λ t)
    (hYX : Y₀ * X t₀ = 1) (hXY : X t₀ * Y₀ = 1) :
    Y₀ * dA * X t₀ - dΛ = Y₀ * dX * Λ t₀ - Λ t₀ * Y₀ * dX :=
  eig_sylvester_full_of_eq (Filter.Eventually.self_of_nhds (x := t₀) h_eig)
    (hasDerivAt_eig_eq hA hX hΛ h_eig) hYX hXY

/-- Algebraic form of the gauge-transformed Sylvester relation (with `Γ_inv` explicit):
`Γ_inv * Ybar * dA * Xbar * Γ - dΛ = Γ_inv * Ybar * dX * Λ₀ - Λ₀ * Γ_inv * Ybar * dX`. -/
theorem eig_sylvester_gauge_inv_of_eq {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Ring α]
    {A₀ dA : Matrix n n α} {X₀ Xbar dX : Matrix n m α}
    {Λ₀ dΛ Γ Γ_inv : Matrix m m α} {Ybar : Matrix m n α}
    (h_eig : A₀ * X₀ = X₀ * Λ₀) (h_deriv : dA * X₀ + A₀ * dX = dX * Λ₀ + X₀ * dΛ)
    (hX_gauge : X₀ = Xbar * Γ) (hYbarXbar : Ybar * Xbar = 1) (hXbarYbar : Xbar * Ybar = 1)
    (hΓ₁ : Γ_inv * Γ = 1) (hΓ₂ : Γ * Γ_inv = 1) :
    Γ_inv * Ybar * dA * Xbar * Γ - dΛ =
      Γ_inv * Ybar * dX * Λ₀ - Λ₀ * Γ_inv * Ybar * dX := by
  have hYX : (Γ_inv * Ybar) * X₀ = 1 := by
    calc
      (Γ_inv * Ybar) * X₀ = (Γ_inv * Ybar) * (Xbar * Γ) := by rw [hX_gauge]
      _ = Γ_inv * (Ybar * Xbar) * Γ := by simp only [Matrix.mul_assoc]
      _ = Γ_inv * Γ := by rw [hYbarXbar, Matrix.mul_one]
      _ = 1 := hΓ₁
  have hXY : X₀ * (Γ_inv * Ybar) = 1 := by
    calc
      X₀ * (Γ_inv * Ybar) = (Xbar * Γ) * (Γ_inv * Ybar) := by rw [hX_gauge]
      _ = Xbar * (Γ * Γ_inv) * Ybar := by simp only [Matrix.mul_assoc]
      _ = Xbar * Ybar := by rw [hΓ₂, Matrix.mul_one]
      _ = 1 := hXbarYbar
  have hfull := eig_sylvester_full_of_eq h_eig h_deriv hYX hXY
  rw [hX_gauge] at hfull
  simpa only [Matrix.mul_assoc] using hfull

/-- Curve form of the gauge-transformed Sylvester relation (with `Γ_inv` explicit). -/
theorem eig_sylvester_gauge_inv {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [NormedRing α] [NormedAlgebra ℝ α]
    {A : ℝ → Matrix n n α} {X : ℝ → Matrix n m α} {Λ : ℝ → Matrix m m α}
    {dA : Matrix n n α} {dX : Matrix n m α} {dΛ : Matrix m m α}
    {Xbar : Matrix n m α} {Ybar : Matrix m n α} {Γ Γ_inv : Matrix m m α} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hX : HasDerivAt X dX t₀) (hΛ : HasDerivAt Λ dΛ t₀)
    (h_eig : ∀ᶠ t in 𝓝 t₀, A t * X t = X t * Λ t)
    (hX_gauge : X t₀ = Xbar * Γ) (hYbarXbar : Ybar * Xbar = 1) (hXbarYbar : Xbar * Ybar = 1)
    (hΓ₁ : Γ_inv * Γ = 1) (hΓ₂ : Γ * Γ_inv = 1) :
    Γ_inv * Ybar * dA * Xbar * Γ - dΛ =
      Γ_inv * Ybar * dX * Λ t₀ - Λ t₀ * Γ_inv * Ybar * dX :=
  eig_sylvester_gauge_inv_of_eq (Filter.Eventually.self_of_nhds (x := t₀) h_eig)
    (hasDerivAt_eig_eq hA hX hΛ h_eig) hX_gauge hYbarXbar hXbarYbar hΓ₁ hΓ₂

/-- Algebraic form of the gauge-transformed Sylvester relation cleared of `Γ_inv`:
`Ybar * dA * Xbar * Γ - Γ * dΛ = Ybar * dX * Λ₀ - Λ₀ * Ybar * dX`. -/
theorem eig_sylvester_gauge_of_eq {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Ring α]
    {A₀ dA : Matrix n n α} {X₀ Xbar dX : Matrix n m α}
    {Λ₀ dΛ Γ Γ_inv : Matrix m m α} {Ybar : Matrix m n α}
    (h_eig : A₀ * X₀ = X₀ * Λ₀) (h_deriv : dA * X₀ + A₀ * dX = dX * Λ₀ + X₀ * dΛ)
    (hX_gauge : X₀ = Xbar * Γ) (hcomm : Λ₀ * Γ = Γ * Λ₀)
    (hYbarXbar : Ybar * Xbar = 1) (hXbarYbar : Xbar * Ybar = 1)
    (hΓ₁ : Γ_inv * Γ = 1) (hΓ₂ : Γ * Γ_inv = 1) :
    Ybar * dA * Xbar * Γ - Γ * dΛ = Ybar * dX * Λ₀ - Λ₀ * Ybar * dX := by
  have hinv := eig_sylvester_gauge_inv_of_eq h_eig h_deriv hX_gauge hYbarXbar hXbarYbar hΓ₁ hΓ₂
  have hmul := congrArg (fun M ↦ Γ * M) hinv
  rw [Matrix.mul_sub, Matrix.mul_sub] at hmul
  have hL1 : Γ * (Γ_inv * Ybar * dA * Xbar * Γ) = Ybar * dA * Xbar * Γ := by
    calc
      Γ * (Γ_inv * Ybar * dA * Xbar * Γ)
          = (Γ * Γ_inv) * (Ybar * dA * Xbar * Γ) := by simp only [Matrix.mul_assoc]
      _ = Ybar * dA * Xbar * Γ := by rw [hΓ₂, Matrix.one_mul]
  have hR1 : Γ * (Γ_inv * Ybar * dX * Λ₀) = Ybar * dX * Λ₀ := by
    calc
      Γ * (Γ_inv * Ybar * dX * Λ₀)
          = (Γ * Γ_inv) * (Ybar * dX * Λ₀) := by simp only [Matrix.mul_assoc]
      _ = Ybar * dX * Λ₀ := by rw [hΓ₂, Matrix.one_mul]
  have hR2 : Γ * (Λ₀ * Γ_inv * Ybar * dX) = Λ₀ * Ybar * dX := by
    calc
      Γ * (Λ₀ * Γ_inv * Ybar * dX)
          = (Γ * Λ₀) * Γ_inv * Ybar * dX := by simp only [Matrix.mul_assoc]
      _ = (Λ₀ * Γ) * Γ_inv * Ybar * dX := by rw [hcomm]
      _ = Λ₀ * (Γ * Γ_inv) * Ybar * dX := by simp only [Matrix.mul_assoc]
      _ = Λ₀ * Ybar * dX := by rw [hΓ₂, Matrix.mul_one]
  rw [hL1, hR1, hR2] at hmul
  exact hmul

/-- Curve form of the gauge-transformed Sylvester relation cleared of `Γ_inv`. -/
theorem eig_sylvester_gauge {n m α : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [NormedRing α] [NormedAlgebra ℝ α]
    {A : ℝ → Matrix n n α} {X : ℝ → Matrix n m α} {Λ : ℝ → Matrix m m α}
    {dA : Matrix n n α} {dX : Matrix n m α} {dΛ : Matrix m m α}
    {Xbar : Matrix n m α} {Ybar : Matrix m n α} {Γ Γ_inv : Matrix m m α} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hX : HasDerivAt X dX t₀) (hΛ : HasDerivAt Λ dΛ t₀)
    (h_eig : ∀ᶠ t in 𝓝 t₀, A t * X t = X t * Λ t)
    (hX_gauge : X t₀ = Xbar * Γ) (hcomm : Λ t₀ * Γ = Γ * Λ t₀)
    (hYbarXbar : Ybar * Xbar = 1) (hXbarYbar : Xbar * Ybar = 1)
    (hΓ₁ : Γ_inv * Γ = 1) (hΓ₂ : Γ * Γ_inv = 1) :
    Ybar * dA * Xbar * Γ - Γ * dΛ = Ybar * dX * Λ t₀ - Λ t₀ * Ybar * dX :=
  eig_sylvester_gauge_of_eq (Filter.Eventually.self_of_nhds (x := t₀) h_eig)
    (hasDerivAt_eig_eq hA hX hΛ h_eig) hX_gauge hcomm hYbarXbar hXbarYbar hΓ₁ hΓ₂

end FullDerivative

section NonDegenerateTruncatedEVD

private lemma isDiag_mul {n α : Type*} [Fintype n] [NonUnitalNonAssocSemiring α]
    {A B : Matrix n n α} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki
    rw [hB hij, mul_zero]
  · rw [hA (Ne.symm hki), zero_mul]

private lemma isDiag_comm {n α : Type*} [Fintype n] [CommSemiring α]
    {A B : Matrix n n α} (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  classical
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  ext i
  exact mul_comm _ _

private lemma invDiffKernel_hadamard_of_isDiag {ι : Type*} [DecidableEq ι]
    (d : ι → ℂ) {D : Matrix ι ι ℂ} (hD : D.IsDiag) :
    invDiffKernel d ⊙ D = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, hD hij]

private lemma hadamard_sub {m n α : Type*} [NonUnitalNonAssocRing α]
    (A B C : Matrix m n α) :
    A ⊙ (B - C) = A ⊙ B - A ⊙ C := by
  ext i j
  simp [mul_sub]

private lemma fromBlocks_sub {n m l o α : Type*} [Sub α]
    (A : Matrix n l α) (B : Matrix n m α) (C : Matrix o l α) (D : Matrix o m α)
    (A' : Matrix n l α) (B' : Matrix n m α) (C' : Matrix o l α) (D' : Matrix o m α) :
    fromBlocks A B C D - fromBlocks A' B' C' D' =
      fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  ext (_ | _) (_ | _) <;> rfl

/-- If `Λ` is diagonal with pairwise distinct diagonal entries and commutes with `Γ`, then `Γ`
is diagonal. -/
theorem diagonal_of_commute_diagonal {n α : Type*} [Fintype n] [CommRing α] [IsDomain α]
    {Λ Γ : Matrix n n α} (hΛ : Λ.IsDiag) (hdistinct : ∀ i j, i ≠ j → Λ i i ≠ Λ j j)
    (hcomm : Λ * Γ = Γ * Λ) : Γ.IsDiag := by
  intro i j hij
  have h_entry := congrArg (fun M ↦ M i j) hcomm
  have hL : (Λ * Γ) i j = Λ i i * Γ i j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hΛ hki.symm, zero_mul]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hR : (Γ * Λ) i j = Γ i j * Λ j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hkj
      rw [hΛ hkj, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hL, hR] at h_entry
  have hmul : (Λ i i - Λ j j) * Γ i j = 0 := by
    calc
      (Λ i i - Λ j j) * Γ i j = Λ i i * Γ i j - Γ i j * Λ j j := by ring
      _ = 0 := sub_eq_zero.mpr h_entry
  have hne : Λ i i - Λ j j ≠ 0 := sub_ne_zero.mpr (hdistinct i j hij)
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Block equivalence splitting the gauge-transformed Sylvester equation (line 592) into the
four block equations (lines 602–605) when `Xbar = fromCols xbar xbar_perp`,
`Ybar = fromRows ybar ybar_perp`, `Γ = fromBlocks gamma 0 0 gamma_perp`, `dX = fromCols dx dx_perp`,
`Λ₀ = fromBlocks lam₀ 0 0 lam_perp₀`, and `dΛ = fromBlocks dlam 0 0 dlam_perp`. -/
theorem eig_sylvester_gauge_blocks_iff {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [Ring α]
    (dA : Matrix n n α)
    (xbar dx : Matrix n ι₁ α) (xbar_perp dx_perp : Matrix n ι₂ α)
    (ybar : Matrix ι₁ n α) (ybar_perp : Matrix ι₂ n α)
    (gamma lam₀ dlam : Matrix ι₁ ι₁ α)
    (gamma_perp lam_perp₀ dlam_perp : Matrix ι₂ ι₂ α) :
    let Xbar := fromCols xbar xbar_perp
    let Ybar := fromRows ybar ybar_perp
    let Γ := fromBlocks gamma 0 0 gamma_perp
    let dX := fromCols dx dx_perp
    let Λ₀ := fromBlocks lam₀ 0 0 lam_perp₀
    let dΛ := fromBlocks dlam 0 0 dlam_perp
    Ybar * dA * Xbar * Γ - Γ * dΛ = Ybar * dX * Λ₀ - Λ₀ * Ybar * dX ↔
      (ybar * dA * xbar * gamma - gamma * dlam = ybar * dx * lam₀ - lam₀ * ybar * dx) ∧
      (ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx) ∧
      (ybar * dA * xbar_perp * gamma_perp =
        ybar * dx_perp * lam_perp₀ - lam₀ * ybar * dx_perp) ∧
      (ybar_perp * dA * xbar_perp * gamma_perp - gamma_perp * dlam_perp =
        ybar_perp * dx_perp * lam_perp₀ - lam_perp₀ * ybar_perp * dx_perp) := by
  dsimp only
  have hL1 : fromRows ybar ybar_perp * dA * fromCols xbar xbar_perp *
        fromBlocks gamma 0 0 gamma_perp =
      fromBlocks (ybar * dA * xbar * gamma) (ybar * dA * xbar_perp * gamma_perp)
        (ybar_perp * dA * xbar * gamma) (ybar_perp * dA * xbar_perp * gamma_perp) := by
    rw [fromRows_mul, fromRows_mul_fromCols, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  have hL2 : fromBlocks gamma 0 0 gamma_perp * fromBlocks dlam 0 0 dlam_perp =
      fromBlocks (gamma * dlam) 0 0 (gamma_perp * dlam_perp) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hR1 : fromRows ybar ybar_perp * fromCols dx dx_perp * fromBlocks lam₀ 0 0 lam_perp₀ =
      fromBlocks (ybar * dx * lam₀) (ybar * dx_perp * lam_perp₀)
        (ybar_perp * dx * lam₀) (ybar_perp * dx_perp * lam_perp₀) := by
    rw [fromRows_mul_fromCols, fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add]
  have hR2 : fromBlocks lam₀ 0 0 lam_perp₀ * fromRows ybar ybar_perp * fromCols dx dx_perp =
      fromBlocks (lam₀ * ybar * dx) (lam₀ * ybar * dx_perp)
        (lam_perp₀ * ybar_perp * dx) (lam_perp₀ * ybar_perp * dx_perp) := by
    rw [Matrix.mul_assoc, fromRows_mul_fromCols, fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
  rw [hL1, hL2, hR1, hR2, fromBlocks_sub, fromBlocks_sub, sub_zero, sub_zero, fromBlocks_inj]
  tauto

/-- Curve form yielding all four block Sylvester equations (lines 602–605) from a locally
constant block eigendecomposition and diagonal gauge transformation `Γ`. -/
theorem eig_sylvester_gauge_blocks {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    [NormedRing α] [NormedAlgebra ℝ α]
    {A : ℝ → Matrix n n α} {X : ℝ → Matrix n (ι₁ ⊕ ι₂) α} {Λ : ℝ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) α}
    {dA : Matrix n n α} {dx : Matrix n ι₁ α} {dx_perp : Matrix n ι₂ α}
    {dlam : Matrix ι₁ ι₁ α} {dlam_perp : Matrix ι₂ ι₂ α}
    {xbar : Matrix n ι₁ α} {xbar_perp : Matrix n ι₂ α}
    {ybar : Matrix ι₁ n α} {ybar_perp : Matrix ι₂ n α}
    {gamma lam₀ : Matrix ι₁ ι₁ α} {gamma_perp lam_perp₀ : Matrix ι₂ ι₂ α}
    {Γ_inv : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) α} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hX : HasDerivAt X (fromCols dx dx_perp) t₀)
    (hΛ : HasDerivAt Λ (fromBlocks dlam 0 0 dlam_perp) t₀)
    (h_eig : ∀ᶠ t in 𝓝 t₀, A t * X t = X t * Λ t)
    (hΛ₀ : Λ t₀ = fromBlocks lam₀ 0 0 lam_perp₀)
    (hX_gauge : X t₀ = fromCols xbar xbar_perp * fromBlocks gamma 0 0 gamma_perp)
    (hcomm : Λ t₀ * fromBlocks gamma 0 0 gamma_perp = fromBlocks gamma 0 0 gamma_perp * Λ t₀)
    (hYbarXbar : fromRows ybar ybar_perp * fromCols xbar xbar_perp = 1)
    (hXbarYbar : fromCols xbar xbar_perp * fromRows ybar ybar_perp = 1)
    (hΓ₁ : Γ_inv * fromBlocks gamma 0 0 gamma_perp = 1)
    (hΓ₂ : fromBlocks gamma 0 0 gamma_perp * Γ_inv = 1) :
    (ybar * dA * xbar * gamma - gamma * dlam = ybar * dx * lam₀ - lam₀ * ybar * dx) ∧
    (ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx) ∧
    (ybar * dA * xbar_perp * gamma_perp = ybar * dx_perp * lam_perp₀ - lam₀ * ybar * dx_perp) ∧
    (ybar_perp * dA * xbar_perp * gamma_perp - gamma_perp * dlam_perp =
      ybar_perp * dx_perp * lam_perp₀ - lam_perp₀ * ybar_perp * dx_perp) := by
  have hgauge := eig_sylvester_gauge hA hX hΛ h_eig hX_gauge hcomm hYbarXbar hXbarYbar hΓ₁ hΓ₂
  rw [hΛ₀] at hgauge
  exact (eig_sylvester_gauge_blocks_iff dA xbar dx xbar_perp dx_perp ybar ybar_perp
    gamma lam₀ dlam gamma_perp lam_perp₀ dlam_perp).mp hgauge

/-- Kept eigenvalue derivative `dlam = 1 ⊙ (ybar * dA * xbar)` (line 609) deduced from the
`(1, 1)` block Sylvester equation when `lam₀`, `dlam`, and `gamma` are diagonal and every
diagonal entry of `gamma` is nonzero. -/
theorem eig_dlambda_eq {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq ι₁]
    {dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {gamma lam₀ dlam : Matrix ι₁ ι₁ ℂ}
    (h_eq : ybar * dA * xbar * gamma - gamma * dlam = ybar * dx * lam₀ - lam₀ * ybar * dx)
    (hlam₀ : lam₀.IsDiag) (hdlam : dlam.IsDiag) (hgamma : gamma.IsDiag)
    (hgamma_ne : ∀ k, gamma k k ≠ 0) :
    dlam = (1 : Matrix ι₁ ι₁ ℂ) ⊙ (ybar * dA * xbar) := by
  have hdiag_cancel : (1 : Matrix ι₁ ι₁ ℂ) ⊙ (ybar * dx * lam₀ - lam₀ * ybar * dx) = 0 := by
    rw [Matrix.mul_assoc lam₀ ybar dx, ← hlam₀.diagonal_diag]
    exact one_hadamard_mul_diagonal_sub_diagonal_mul (ybar * dx) (diag lam₀)
  have hL_zero : (1 : Matrix ι₁ ι₁ ℂ) ⊙ (ybar * dA * xbar * gamma - gamma * dlam) = 0 := by
    rw [h_eq, hdiag_cancel]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hentry := congrArg (fun M ↦ M i i) hL_zero
    simp only [hadamard_apply, one_apply_eq, one_mul, Matrix.sub_apply, Matrix.zero_apply] at hentry
    have hmul₁ : (ybar * dA * xbar * gamma) i i = (ybar * dA * xbar) i i * gamma i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rw [hgamma hki, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hmul₂ : (gamma * dlam) i i = gamma i i * dlam i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rw [hgamma hki.symm, zero_mul]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hmul₁, hmul₂] at hentry
    have hmul_eq : gamma i i * dlam i i = gamma i i * (ybar * dA * xbar) i i := by
      calc
        gamma i i * dlam i i = (ybar * dA * xbar) i i * gamma i i := (sub_eq_zero.mp hentry).symm
        _ = gamma i i * (ybar * dA * xbar) i i := mul_comm _ _
    simpa [one_apply_eq] using mul_left_cancel₀ (hgamma_ne i) hmul_eq
  · simp [hij, hdlam hij]

/-- Kept-subspace tangential component `evdDxTilde1 ybar dx = ybar * dx` of the eigenvector
derivative `dx`. -/
def evdDxTilde1 {n ι₁ : Type*} [Fintype n]
    (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) : Matrix ι₁ ι₁ ℂ :=
  ybar * dx

/-- Defining formula for `evdDxTilde1`. -/
theorem evdDxTilde1_def {n ι₁ : Type*} [Fintype n]
    (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) :
    evdDxTilde1 ybar dx = ybar * dx :=
  rfl

/-- Entrywise evaluation of `evdDxTilde1`. -/
@[simp, grind =]
theorem evdDxTilde1_apply {n ι₁ : Type*} [Fintype n]
    (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) (i j : ι₁) :
    evdDxTilde1 ybar dx i j = (ybar * dx) i j :=
  rfl

/-- Complementary-subspace component `evdDxTilde2 xbar ybar dx = (1 - xbar * ybar) * dx` of the
eigenvector derivative `dx`. -/
def evdDxTilde2 {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) : Matrix n ι₁ ℂ :=
  (1 - xbar * ybar) * dx

/-- Defining formula for `evdDxTilde2`. -/
theorem evdDxTilde2_def {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) :
    evdDxTilde2 xbar ybar dx = (1 - xbar * ybar) * dx :=
  rfl

/-- Entrywise evaluation of `evdDxTilde2`. -/
@[simp, grind =]
theorem evdDxTilde2_apply {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) (i : n) (j : ι₁) :
    evdDxTilde2 xbar ybar dx i j = (((1 : Matrix n n ℂ) - xbar * ybar) * dx) i j :=
  rfl

/-- Splitting `dx` into its kept-subspace part and complementary-subspace part (line 611):
`dx = xbar * evdDxTilde1 ybar dx + evdDxTilde2 xbar ybar dx`. -/
theorem evd_dx_split {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ) :
    dx = xbar * evdDxTilde1 ybar dx + evdDxTilde2 xbar ybar dx := by
  rw [evdDxTilde1_def, evdDxTilde2_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Off-diagonal Hadamard formula for `evdDxTilde1` (line 615) under pairwise distinct kept
eigenvalues. -/
theorem offDiagMask_hadamard_evdDxTilde1 {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq ι₁]
    {dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {gamma lam₀ dlam : Matrix ι₁ ι₁ ℂ}
    (h_eq : ybar * dA * xbar * gamma - gamma * dlam = ybar * dx * lam₀ - lam₀ * ybar * dx)
    (hlam₀ : lam₀.IsDiag) (hdlam : dlam.IsDiag) (hgamma : gamma.IsDiag)
    (hdistinct : ∀ i j, i ≠ j → lam₀ i i ≠ lam₀ j j) :
    offDiagMask ι₁ ℂ ⊙ evdDxTilde1 ybar dx =
      invDiffKernel (diag lam₀) ⊙ (ybar * dA * xbar * gamma) := by
  have hXY : (ybar * dx) * diagonal (diag lam₀) - diagonal (diag lam₀) * (ybar * dx) =
      ybar * dA * xbar * gamma - gamma * dlam := by
    rw [hlam₀.diagonal_diag, ← Matrix.mul_assoc lam₀ ybar dx, ← h_eq]
  have hmain := offDiagMask_hadamard_eq_invDiffKernel_hadamard hXY hdistinct
  rw [evdDxTilde1_def, hmain, hadamard_sub,
    invDiffKernel_hadamard_of_isDiag (diag lam₀) (isDiag_mul hgamma hdlam), sub_zero]

/-- If the gauge-fixed entry `x t (m_idx k) k` is locally constantly `1` near `t₀`, then its
derivative entry `dx (m_idx k) k` vanishes at `t₀`. -/
theorem dx_entry_eq_zero_of_eventually_eq_one {n ι₁ : Type*} [Finite n] [Finite ι₁]
    {x : ℝ → Matrix n ι₁ ℂ} {dx : Matrix n ι₁ ℂ} {m_idx : ι₁ → n} {t₀ : ℝ} {k : ι₁}
    (hx : HasDerivAt x dx t₀) (hfix : ∀ᶠ t in 𝓝 t₀, x t (m_idx k) k = 1) :
    dx (m_idx k) k = 0 :=
  ((hasDerivAt_matrix_apply hx (m_idx k) k).congr_of_eventuallyEq
    (Filter.EventuallyEq.symm hfix)).unique (hasDerivAt_const t₀ 1)

/-- From `x t (m_idx k) k = 1` near `t₀`, `x t₀ = xbar * gamma`, and diagonal `gamma`, the
selected entry `xbar (m_idx k) k` is nonzero and `gamma k k = (xbar (m_idx k) k)⁻¹` (line 617). -/
theorem gamma_diag_eq_inv_of_eventually_eq_one {n ι₁ : Type*} [Fintype ι₁]
    {x : ℝ → Matrix n ι₁ ℂ} {xbar : Matrix n ι₁ ℂ} {gamma : Matrix ι₁ ι₁ ℂ}
    {m_idx : ι₁ → n} {t₀ : ℝ} {k : ι₁}
    (hfix : ∀ᶠ t in 𝓝 t₀, x t (m_idx k) k = 1)
    (hx₀ : x t₀ = xbar * gamma) (hgamma : gamma.IsDiag) :
    xbar (m_idx k) k ≠ 0 ∧ gamma k k = (xbar (m_idx k) k)⁻¹ := by
  have h1 : (xbar * gamma) (m_idx k) k = 1 := by
    rw [← hx₀]
    exact Filter.Eventually.self_of_nhds (x := t₀) hfix
  rw [Matrix.mul_apply, Finset.sum_eq_single k] at h1
  · exact ⟨left_ne_zero_of_mul_eq_one h1, eq_inv_of_mul_eq_one_right h1⟩
  · intro l _ hlk
    rw [hgamma hlk, mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Gauge-fixing row constraint (line 620): when `dx (m_idx k) k = 0`,
`∑ l, xbar (m_idx k) l * evdDxTilde1 ybar dx l k + evdDxTilde2 xbar ybar dx (m_idx k) k = 0`. -/
theorem evd_gauge_sum_eq_zero {n ι₁ : Type*} [Fintype n] [Fintype ι₁] [DecidableEq n]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ)
    (m_idx : ι₁ → n) {k : ι₁} (hdx_zero : dx (m_idx k) k = 0) :
    ∑ l : ι₁, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +
      evdDxTilde2 xbar ybar dx (m_idx k) k = 0 := by
  have hsplit := congrArg (fun M ↦ M (m_idx k) k) (evd_dx_split xbar ybar dx)
  rw [hdx_zero, Matrix.add_apply, Matrix.mul_apply] at hsplit
  exact hsplit.symm

/-- Repaired gauge-fixing diagonal formula (line 621): solving line 620 for the diagonal entry
`evdDxTilde1 ybar dx k k` gives
`-(xbar (m_idx k) k)⁻¹ * (∑ l ∈ Finset.univ.erase k, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +`
`evdDxTilde2 xbar ybar dx (m_idx k) k)`. -/
theorem evdDxTilde1_diag_eq {n ι₁ : Type*} [Fintype n] [Fintype ι₁]
    [DecidableEq n] [DecidableEq ι₁]
    (xbar : Matrix n ι₁ ℂ) (ybar : Matrix ι₁ n ℂ) (dx : Matrix n ι₁ ℂ)
    (m_idx : ι₁ → n) {k : ι₁}
    (hxbar_ne : xbar (m_idx k) k ≠ 0) (hdx_zero : dx (m_idx k) k = 0) :
    evdDxTilde1 ybar dx k k =
      -(xbar (m_idx k) k)⁻¹ *
        (∑ l ∈ Finset.univ.erase k, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +
          evdDxTilde2 xbar ybar dx (m_idx k) k) := by
  have hsum := evd_gauge_sum_eq_zero xbar ybar dx m_idx hdx_zero
  rw [← Finset.add_sum_erase Finset.univ (fun l ↦ xbar (m_idx k) l * evdDxTilde1 ybar dx l k)
    (Finset.mem_univ k), add_assoc] at hsum
  have hisol : xbar (m_idx k) k * evdDxTilde1 ybar dx k k =
      -(∑ l ∈ Finset.univ.erase k, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +
        evdDxTilde2 xbar ybar dx (m_idx k) k) :=
    eq_neg_of_add_eq_zero_left hsum
  calc
    evdDxTilde1 ybar dx k k
        = (xbar (m_idx k) k)⁻¹ * (xbar (m_idx k) k * evdDxTilde1 ybar dx k k) := by
      rw [← mul_assoc, inv_mul_cancel₀ hxbar_ne, one_mul]
    _ = -(xbar (m_idx k) k)⁻¹ *
          (∑ l ∈ Finset.univ.erase k, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +
            evdDxTilde2 xbar ybar dx (m_idx k) k) := by
      rw [hisol, mul_neg, neg_mul]

/-- Curve version of the repaired gauge-fixing diagonal formula (lines 617–621), deriving
`xbar (m_idx k) k ≠ 0` and `dx (m_idx k) k = 0` from `∀ᶠ t in 𝓝 t₀, x t (m_idx k) k = 1`,
`x t₀ = xbar * gamma`, and `gamma.IsDiag`. -/
theorem evdDxTilde1_diag_eq_of_eventually {n ι₁ : Type*} [Fintype n] [Fintype ι₁]
    [DecidableEq n] [DecidableEq ι₁]
    {x : ℝ → Matrix n ι₁ ℂ} {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {gamma : Matrix ι₁ ι₁ ℂ} {m_idx : ι₁ → n} {t₀ : ℝ} {k : ι₁}
    (hx : HasDerivAt x dx t₀) (hfix : ∀ᶠ t in 𝓝 t₀, x t (m_idx k) k = 1)
    (hx₀ : x t₀ = xbar * gamma) (hgamma : gamma.IsDiag) :
    evdDxTilde1 ybar dx k k =
      -(xbar (m_idx k) k)⁻¹ *
        (∑ l ∈ Finset.univ.erase k, xbar (m_idx k) l * evdDxTilde1 ybar dx l k +
          evdDxTilde2 xbar ybar dx (m_idx k) k) :=
  evdDxTilde1_diag_eq xbar ybar dx m_idx
    (gamma_diag_eq_inv_of_eventually_eq_one hfix hx₀ hgamma).1
    (dx_entry_eq_zero_of_eventually_eq_one hx hfix)

/-- Eliminating the discarded-block vectors from line 603 (line 626):
`(1 - xbar * ybar) * dA * xbar * gamma =`
`(1 - xbar * ybar) * dx * lam₀ - (A₀ - xbar * lam₀ * ybar) * dx`. -/
theorem evd_sylvester_elim_perp {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n]
    {A₀ dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {xbar_perp : Matrix n ι₂ ℂ} {ybar_perp : Matrix ι₂ n ℂ}
    {gamma lam₀ : Matrix ι₁ ι₁ ℂ} {lam_perp₀ : Matrix ι₂ ι₂ ℂ}
    (h_eq2 : ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx)
    (h_proj : xbar * ybar + xbar_perp * ybar_perp = 1)
    (h_A₀ : A₀ = xbar * lam₀ * ybar + xbar_perp * lam_perp₀ * ybar_perp) :
    (1 - xbar * ybar) * dA * xbar * gamma =
      (1 - xbar * ybar) * dx * lam₀ - (A₀ - xbar * lam₀ * ybar) * dx := by
  have hperp_proj : xbar_perp * ybar_perp = 1 - xbar * ybar := eq_sub_of_add_eq' h_proj
  have hperp_A : xbar_perp * lam_perp₀ * ybar_perp = A₀ - xbar * lam₀ * ybar :=
    eq_sub_of_add_eq' h_A₀.symm
  have hmul := congrArg (fun M ↦ xbar_perp * M) h_eq2
  rw [Matrix.mul_sub] at hmul
  have hL : xbar_perp * (ybar_perp * dA * xbar * gamma) =
      (1 - xbar * ybar) * dA * xbar * gamma := by
    calc
      xbar_perp * (ybar_perp * dA * xbar * gamma)
          = (xbar_perp * ybar_perp) * dA * xbar * gamma := by simp only [Matrix.mul_assoc]
      _ = (1 - xbar * ybar) * dA * xbar * gamma := by rw [hperp_proj]
  have hR1 : xbar_perp * (ybar_perp * dx * lam₀) = (1 - xbar * ybar) * dx * lam₀ := by
    calc
      xbar_perp * (ybar_perp * dx * lam₀)
          = (xbar_perp * ybar_perp) * dx * lam₀ := by simp only [Matrix.mul_assoc]
      _ = (1 - xbar * ybar) * dx * lam₀ := by rw [hperp_proj]
  have hR2 : xbar_perp * (lam_perp₀ * ybar_perp * dx) = (A₀ - xbar * lam₀ * ybar) * dx := by
    calc
      xbar_perp * (lam_perp₀ * ybar_perp * dx)
          = (xbar_perp * lam_perp₀ * ybar_perp) * dx := by simp only [Matrix.mul_assoc]
      _ = (A₀ - xbar * lam₀ * ybar) * dx := by rw [hperp_A]
  rw [hL, hR1, hR2] at hmul
  exact hmul

/-- Kept-subspace projector identity `A₀ * xbar * ybar = xbar * lam₀ * ybar` (line 628) from
`A₀ * xbar = xbar * lam₀`. -/
theorem mul_xbar_mul_ybar_eq {n ι₁ α : Type*} [Fintype n] [Fintype ι₁] [Semiring α]
    {A₀ : Matrix n n α} {xbar : Matrix n ι₁ α} {lam₀ : Matrix ι₁ ι₁ α} {ybar : Matrix ι₁ n α}
    (hAx : A₀ * xbar = xbar * lam₀) :
    A₀ * xbar * ybar = xbar * lam₀ * ybar := by
  rw [hAx]

/-- Sylvester equation for `evdDxTilde2` (line 630):
`evdDxTilde2 xbar ybar dx * lam₀ - A₀ * evdDxTilde2 xbar ybar dx =`
`(1 - xbar * ybar) * dA * xbar * gamma`. -/
theorem evdDxTilde2_sylvester {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n]
    {A₀ dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {xbar_perp : Matrix n ι₂ ℂ} {ybar_perp : Matrix ι₂ n ℂ}
    {gamma lam₀ : Matrix ι₁ ι₁ ℂ} {lam_perp₀ : Matrix ι₂ ι₂ ℂ}
    (h_eq2 : ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx)
    (h_proj : xbar * ybar + xbar_perp * ybar_perp = 1)
    (h_A₀ : A₀ = xbar * lam₀ * ybar + xbar_perp * lam_perp₀ * ybar_perp)
    (hAx : A₀ * xbar = xbar * lam₀) :
    evdDxTilde2 xbar ybar dx * lam₀ - A₀ * evdDxTilde2 xbar ybar dx =
      (1 - xbar * ybar) * dA * xbar * gamma := by
  have helim := evd_sylvester_elim_perp h_eq2 h_proj h_A₀
  have hAxy : A₀ * (xbar * ybar) = xbar * lam₀ * ybar := by
    rw [← Matrix.mul_assoc, mul_xbar_mul_ybar_eq hAx]
  rw [evdDxTilde2_def, helim]
  calc
    (1 - xbar * ybar) * dx * lam₀ - A₀ * ((1 - xbar * ybar) * dx)
        = (1 - xbar * ybar) * dx * lam₀ - (A₀ * (1 - xbar * ybar)) * dx := by
      rw [← Matrix.mul_assoc A₀]
    _ = (1 - xbar * ybar) * dx * lam₀ - (A₀ - xbar * lam₀ * ybar) * dx := by
      rw [Matrix.mul_sub, Matrix.mul_one, hAxy]

/-- Complementary-subspace orthogonality `ybar * evdDxTilde2 xbar ybar dx = 0` when
`ybar * xbar = 1`. -/
theorem ybar_mul_evdDxTilde2 {n ι₁ : Type*} [Fintype n] [Fintype ι₁]
    [DecidableEq n] [DecidableEq ι₁]
    {xbar dx : Matrix n ι₁ ℂ} {ybar : Matrix ι₁ n ℂ} (hyx : ybar * xbar = 1) :
    ybar * evdDxTilde2 xbar ybar dx = 0 := by
  rw [evdDxTilde2_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, hyx, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- Existence and uniqueness of the solution `W` to the constrained Sylvester system
`ybar * W = 0` and `W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma` whenever
`IsTruncatedEVD A₀ xbar lam₀ ybar xbar_perp lam_perp₀ ybar_perp` holds and the kept and discarded
spectra are disjoint. -/
theorem existsUnique_evd_sylvester {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ dA : Matrix n n ℂ} {xbar : Matrix n ι₁ ℂ} {lam₀ : Matrix ι₁ ι₁ ℂ} {ybar : Matrix ι₁ n ℂ}
    {xbar_perp : Matrix n ι₂ ℂ} {lam_perp₀ : Matrix ι₂ ι₂ ℂ} {ybar_perp : Matrix ι₂ n ℂ}
    {gamma : Matrix ι₁ ι₁ ℂ}
    (hEVD : IsTruncatedEVD A₀ xbar lam₀ ybar xbar_perp lam_perp₀ ybar_perp)
    (hdisj : ∀ i j, lam_perp₀ i i ≠ lam₀ j j) :
    ∃! W : Matrix n ι₁ ℂ,
      ybar * W = 0 ∧ W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma := by
  obtain ⟨Z, hZ_eq, hZ_uniq⟩ :=
    existsUnique_sylvester_diagonal hdisj (ybar_perp * dA * xbar * gamma)
  have hZ_eq' : Z * lam₀ - lam_perp₀ * Z = ybar_perp * dA * xbar * gamma := by
    change Z * diagonal (diag lam₀) - diagonal (diag lam_perp₀) * Z =
      ybar_perp * dA * xbar * gamma at hZ_eq
    rwa [hEVD.lam_isDiag.diagonal_diag, hEVD.lam_perp_isDiag.diagonal_diag] at hZ_eq
  have hperp_proj : xbar_perp * ybar_perp = 1 - xbar * ybar :=
    eq_sub_of_add_eq' hEVD.x_mul_y_add
  refine ⟨xbar_perp * Z, ?_, ?_⟩
  · constructor
    · rw [← Matrix.mul_assoc, hEVD.y_mul_x_perp, Matrix.zero_mul]
    · calc
        (xbar_perp * Z) * lam₀ - A₀ * (xbar_perp * Z)
            = xbar_perp * (Z * lam₀) - (A₀ * xbar_perp) * Z := by simp only [Matrix.mul_assoc]
        _ = xbar_perp * (Z * lam₀) - (xbar_perp * lam_perp₀) * Z := by rw [hEVD.mul_x_perp]
        _ = xbar_perp * (Z * lam₀ - lam_perp₀ * Z) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = xbar_perp * (ybar_perp * dA * xbar * gamma) := by rw [hZ_eq']
        _ = (1 - xbar * ybar) * dA * xbar * gamma := by
          simp only [← Matrix.mul_assoc, hperp_proj]
  · intro W ⟨hW_orth, hW_sylv⟩
    have hW_repr : W = xbar_perp * (ybar_perp * W) := by
      calc
        W = 1 * W := (Matrix.one_mul W).symm
        _ = (xbar * ybar + xbar_perp * ybar_perp) * W := by rw [hEVD.x_mul_y_add]
        _ = xbar * (ybar * W) + xbar_perp * (ybar_perp * W) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = xbar_perp * (ybar_perp * W) := by rw [hW_orth, Matrix.mul_zero, zero_add]
    have hZ'_eq : (ybar_perp * W) * lam₀ - lam_perp₀ * (ybar_perp * W) =
        ybar_perp * dA * xbar * gamma := by
      have hmul := congrArg (fun M ↦ ybar_perp * M) hW_sylv
      rw [Matrix.mul_sub] at hmul
      have hL1 : ybar_perp * (W * lam₀) = (ybar_perp * W) * lam₀ :=
        (Matrix.mul_assoc _ _ _).symm
      have hL2 : ybar_perp * (A₀ * W) = lam_perp₀ * (ybar_perp * W) := by
        rw [← Matrix.mul_assoc, hEVD.y_perp_mul_A, Matrix.mul_assoc]
      have hR : ybar_perp * ((1 - xbar * ybar) * dA * xbar * gamma) =
          ybar_perp * dA * xbar * gamma := by
        calc
          ybar_perp * ((1 - xbar * ybar) * dA * xbar * gamma)
              = (ybar_perp * (1 - xbar * ybar)) * dA * xbar * gamma := by
            simp only [Matrix.mul_assoc]
          _ = ybar_perp * dA * xbar * gamma := by
            rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hEVD.y_perp_mul_x,
              Matrix.zero_mul, sub_zero]
      rw [hL1, hL2, hR] at hmul
      exact hmul
    have hZ'_diag : (ybar_perp * W) * diagonal (fun j ↦ lam₀ j j) -
        diagonal (fun i ↦ lam_perp₀ i i) * (ybar_perp * W) = ybar_perp * dA * xbar * gamma := by
      change (ybar_perp * W) * diagonal (diag lam₀) -
          diagonal (diag lam_perp₀) * (ybar_perp * W) = ybar_perp * dA * xbar * gamma
      rwa [hEVD.lam_isDiag.diagonal_diag, hEVD.lam_perp_isDiag.diagonal_diag]
    rw [hW_repr, hZ_uniq (ybar_perp * W) hZ'_diag]

/-- Equivalence characterizing `evdDxTilde2 xbar ybar dx` as the unique solution to the
constrained Sylvester system `ybar * W = 0` and
`W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma`. -/
theorem evdDxTilde2_sylvester_iff {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {lam₀ : Matrix ι₁ ι₁ ℂ}
    {ybar : Matrix ι₁ n ℂ} {xbar_perp : Matrix n ι₂ ℂ} {lam_perp₀ : Matrix ι₂ ι₂ ℂ}
    {ybar_perp : Matrix ι₂ n ℂ} {gamma : Matrix ι₁ ι₁ ℂ}
    (hEVD : IsTruncatedEVD A₀ xbar lam₀ ybar xbar_perp lam_perp₀ ybar_perp)
    (hdisj : ∀ i j, lam_perp₀ i i ≠ lam₀ j j)
    (h_eq2 : ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx)
    (W : Matrix n ι₁ ℂ) :
    (ybar * W = 0 ∧ W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma) ↔
      W = evdDxTilde2 xbar ybar dx := by
  have hT2_orth : ybar * evdDxTilde2 xbar ybar dx = 0 := ybar_mul_evdDxTilde2 hEVD.y_mul_x
  have hT2_sylv : evdDxTilde2 xbar ybar dx * lam₀ - A₀ * evdDxTilde2 xbar ybar dx =
      (1 - xbar * ybar) * dA * xbar * gamma :=
    evdDxTilde2_sylvester h_eq2 hEVD.x_mul_y_add hEVD.eq_sum hEVD.mul_x
  constructor
  · intro hW
    obtain ⟨_, _, huniq⟩ := existsUnique_evd_sylvester (dA := dA) (gamma := gamma) hEVD hdisj
    exact (huniq W hW).trans (huniq (evdDxTilde2 xbar ybar dx) ⟨hT2_orth, hT2_sylv⟩).symm
  · rintro rfl
    exact ⟨hT2_orth, hT2_sylv⟩

/-- Existence and uniqueness of the solution `W` to the constrained Sylvester system, identified
explicitly as `W = evdDxTilde2 xbar ybar dx`. -/
theorem existsUnique_evdDxTilde2_sylvester {n ι₁ ι₂ : Type*} [Fintype n] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ dA : Matrix n n ℂ} {xbar dx : Matrix n ι₁ ℂ} {lam₀ : Matrix ι₁ ι₁ ℂ}
    {ybar : Matrix ι₁ n ℂ} {xbar_perp : Matrix n ι₂ ℂ} {lam_perp₀ : Matrix ι₂ ι₂ ℂ}
    {ybar_perp : Matrix ι₂ n ℂ} {gamma : Matrix ι₁ ι₁ ℂ}
    (hEVD : IsTruncatedEVD A₀ xbar lam₀ ybar xbar_perp lam_perp₀ ybar_perp)
    (hdisj : ∀ i j, lam_perp₀ i i ≠ lam₀ j j)
    (h_eq2 : ybar_perp * dA * xbar * gamma = ybar_perp * dx * lam₀ - lam_perp₀ * ybar_perp * dx) :
    (∃! W : Matrix n ι₁ ℂ,
      ybar * W = 0 ∧ W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma) ∧
      ∀ W : Matrix n ι₁ ℂ,
        ybar * W = 0 → W * lam₀ - A₀ * W = (1 - xbar * ybar) * dA * xbar * gamma →
          W = evdDxTilde2 xbar ybar dx := by
  have hiff := evdDxTilde2_sylvester_iff hEVD hdisj h_eq2
  refine ⟨⟨evdDxTilde2 xbar ybar dx, (hiff _).mpr rfl, fun W hW ↦ (hiff W).mp hW⟩,
    fun W h1 h2 ↦ (hiff W).mp ⟨h1, h2⟩⟩

/-- Action of the Sylvester operator `W ↦ W * lam₀ - A₀ * W` on any matrix `xbar * D` in the
kept eigenspace: `(xbar * D) * lam₀ - A₀ * (xbar * D) = xbar * (D * lam₀ - lam₀ * D)`. -/
theorem xbar_mul_sylvester_eq {n ι₁ α : Type*} [Fintype n] [Fintype ι₁] [Ring α]
    {A₀ : Matrix n n α} {xbar : Matrix n ι₁ α} {lam₀ D : Matrix ι₁ ι₁ α}
    (hAx : A₀ * xbar = xbar * lam₀) :
    (xbar * D) * lam₀ - A₀ * (xbar * D) = xbar * (D * lam₀ - lam₀ * D) := by
  calc
    (xbar * D) * lam₀ - A₀ * (xbar * D)
        = xbar * (D * lam₀) - (A₀ * xbar) * D := by simp only [Matrix.mul_assoc]
    _ = xbar * (D * lam₀) - (xbar * lam₀) * D := by rw [hAx]
    _ = xbar * (D * lam₀ - lam₀ * D) := by rw [Matrix.mul_sub, Matrix.mul_assoc]

/-- Any matrix of the form `xbar * D` with `D` diagonal lies in the kernel of the Sylvester
operator `W ↦ W * lam₀ - A₀ * W`, showing why the constraint `ybar * W = 0` is essential for
uniqueness. -/
theorem xbar_mul_diag_mem_ker_evd_sylvester {n ι₁ : Type*} [Fintype n] [Fintype ι₁]
    {A₀ : Matrix n n ℂ} {xbar : Matrix n ι₁ ℂ} {lam₀ D : Matrix ι₁ ι₁ ℂ}
    (hAx : A₀ * xbar = xbar * lam₀) (hlam₀ : lam₀.IsDiag) (hD : D.IsDiag) :
    (xbar * D) * lam₀ - A₀ * (xbar * D) = 0 := by
  rw [xbar_mul_sylvester_eq hAx, isDiag_comm hD hlam₀, sub_self, Matrix.mul_zero]

end NonDegenerateTruncatedEVD

end Papers.arxiv_2511_14651
