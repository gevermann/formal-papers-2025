module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2507_07674.SubproblemArmijo

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-!
# Quadratic Tikhonov Regularization System (`arxiv-2507.07674`)

This module formalizes the quadratic and least-squares multi-objective formulations, diagonal
Tikhonov regularization, positive definiteness, condition numbers, and fixed-point solution
equations from Section 4 of Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order
Caputo Fractional Gradient Descent Method for Multi-objective Optimization Problems*
(`arXiv:2507.07674v1`):

- **Quadratic and least-squares MOPs**: `quadMopObj`, `leastSquaresObj`, `tikhonovSqrtMatrix`,
  and `tikhonovLeastSquaresObj`, connected directly to `quadraticTaylorObj`,
  `diagTikhonovTaylorObj`, `smoothedCaputoGrad`, and `moaocfgdGradFamily`.
- **Weighted Tikhonov system and spectral bounds**: `weightedGramMatrix`, `weightedDiagMatrix`,
  `weightedTikhonovMatrix`, positive definiteness and uniform eigenvalue lower bounds
  (`minEigenvalue_weightedGramMatrix_le_weightedTikhonovMatrix`), condition number `matrixCond`,
  regularized solution `tikhonovSol`, and the Section 2–3–4 factorization
  `sum_smul_moaocfgdGradFamily_quadMopObj_eq`.

## Main declarations

- `Papers.arxiv_2507_07674.quadMopObj`,
  `Papers.arxiv_2507_07674.quadMopObj_eq_quadraticTaylorObj`,
  `Papers.arxiv_2507_07674.leastSquaresObj`,
  `Papers.arxiv_2507_07674.leastSquaresObj_eq_quadMopObj`,
  `Papers.arxiv_2507_07674.tikhonovSqrtMatrix`,
  `Papers.arxiv_2507_07674.tikhonovLeastSquaresObj`,
  `Papers.arxiv_2507_07674.tikhonovLeastSquaresObj_eq_diagTikhonovTaylorObj`.
- `Papers.arxiv_2507_07674.weightedGramMatrix`,
  `Papers.arxiv_2507_07674.weightedDiagMatrix`,
  `Papers.arxiv_2507_07674.weightedTikhonovMatrix`,
  `Papers.arxiv_2507_07674.posDef_weightedTikhonovMatrix`,
  `Papers.arxiv_2507_07674.matrixCond`,
  `Papers.arxiv_2507_07674.tikhonovSol`,
  `Papers.arxiv_2507_07674.tikhonovSol_eq_add_compatible`,
  `Papers.arxiv_2507_07674.sum_smul_moaocfgdGradFamily_quadMopObj_eq`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 4,
lines 245–275 and 374):

- Equations `\label{eq:3.1}`, `\label{eq3.9}`, `\label{equ l-s}` (lines 247–268): `quadMopObj`,
  `leastSquaresObj`, `tikhonovSqrtMatrix`, `tikhonovLeastSquaresObj`, `tikhonovSol`,
  `tikhonovSol_eq_add_compatible`.
- Weighted Hessian, condition number, and gradient bridge (lines 270–275, 374):
  `weightedTikhonovMatrix`, `matrixCond`, `sum_smul_moaocfgdGradFamily_quadMopObj_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective Matrix
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Euclidean and matrix algebraic helpers -/

section Helpers

private lemma inner_toEuclideanLin_symm {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsSymm) (u v : EuclideanSpace ℝ d) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪M.toEuclideanLin u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm (M *ᵥ v.ofLp) u.ofLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma toEuclideanLin_mul {d k m : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m]
    (A : Matrix d k ℝ) (B : Matrix k m ℝ) (x : EuclideanSpace ℝ m) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_transpose_toEuclideanLin {d k : Type*} [Fintype d] [DecidableEq d]
    [Fintype k] [DecidableEq k] (W : Matrix d k ℝ)
    (u : EuclideanSpace ℝ d) (v : EuclideanSpace ℝ k) :
    ⟪u, W.toEuclideanLin v⟫ = ⟪Wᵀ.toEuclideanLin u, v⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm (W *ᵥ v.ofLp) u.ofLp, Matrix.dotProduct_mulVec u.ofLp W v.ofLp,
    ← Matrix.mulVec_transpose W u.ofLp, dotProduct_comm]

private lemma mul_toEuclideanLin_inv {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ d) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma inv_toEuclideanLin_mul {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ d) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

end Helpers

/-! ### Section 4.1: Quadratic and least-squares multiobjective problems -/

section QuadraticAndLeastSquares

section QuadObj

variable {d ι : Type*} [Fintype d] [DecidableEq d]

/-- Quadratic multi-objective family
`f_j(x) = (1 / 2) * ⟪x, A_j x⟫ + ⟪b_j, x⟫ + c₀_j`. -/
noncomputable def quadMopObj (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (A j).toEuclideanLin x⟫ + ⟪b j, x⟫ + c₀ j

/-- Definitional equality for `quadMopObj`. -/
theorem quadMopObj_def (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    quadMopObj A b c₀ x j = (1 / 2 : ℝ) * ⟪x, (A j).toEuclideanLin x⟫ + ⟪b j, x⟫ + c₀ j := rfl

/-- Evaluation formula for `quadMopObj`. -/
@[simp, grind =]
theorem quadMopObj_apply (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    quadMopObj A b c₀ x j = (1 / 2 : ℝ) * ⟪x, (A j).toEuclideanLin x⟫ + ⟪b j, x⟫ + c₀ j := rfl

/-- Identification of `quadMopObj` with `quadraticTaylorObj` anchored at `0`. -/
theorem quadMopObj_eq_quadraticTaylorObj_zero (A : ι → Matrix d d ℝ)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    quadMopObj A b c₀ x j = quadraticTaylorObj 0 (c₀ j) (b j) (A j) x := by
  rw [quadMopObj_def, quadraticTaylorObj_def, sub_zero]
  ring

/-- Identification of `quadMopObj` with `quadraticTaylorObj` anchored at any `c`
when `A j` is symmetric. -/
theorem quadMopObj_eq_quadraticTaylorObj {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) (c x : EuclideanSpace ℝ d) (j : ι) :
    quadMopObj A b c₀ x j =
      quadraticTaylorObj c (quadMopObj A b c₀ c j)
        (b j + (A j).toEuclideanLin c) (A j) x := by
  have h1 : ⟪x, (A j).toEuclideanLin c⟫ = ⟪c, (A j).toEuclideanLin x⟫ := by
    rw [real_inner_comm, ← inner_toEuclideanLin_symm (hA j) c x]
  have h2 : ⟪(A j).toEuclideanLin c, x⟫ = ⟪c, (A j).toEuclideanLin x⟫ :=
    (inner_toEuclideanLin_symm (hA j) c x).symm
  have h3 : ⟪(A j).toEuclideanLin c, c⟫ = ⟪c, (A j).toEuclideanLin c⟫ :=
    (inner_toEuclideanLin_symm (hA j) c c).symm
  rw [quadraticTaylorObj_def, quadMopObj_def, quadMopObj_def,
    inner_add_left, inner_sub_right, inner_sub_right, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, h1, h2, h3]
  ring

/-- Fréchet derivative of each coordinate objective `quadMopObj A b c₀ · j`. -/
theorem hasFDerivAt_quadMopObj {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    HasFDerivAt (fun y ↦ quadMopObj A b c₀ y j)
      (innerSL ℝ ((A j).toEuclideanLin x + b j)) x := by
  have hfun : (fun y ↦ quadMopObj A b c₀ y j) =
      quadraticTaylorObj 0 (c₀ j) (b j) (A j) :=
    funext fun y ↦ quadMopObj_eq_quadraticTaylorObj_zero A b c₀ y j
  rw [hfun]
  refine (hasFDerivAt_quadraticTaylorObj (hA j)).congr_fderiv ?_
  rw [sub_zero, add_comm]

/-- Classical gradient of each coordinate objective `quadMopObj A b c₀ · j`. -/
theorem gradient_quadMopObj {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) (x : EuclideanSpace ℝ d) (j : ι) :
    gradient (fun y ↦ quadMopObj A b c₀ y j) x = (A j).toEuclideanLin x + b j := by
  have hg : HasGradientAt (fun y ↦ quadMopObj A b c₀ y j) ((A j).toEuclideanLin x + b j) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ d)
        ((A j).toEuclideanLin x + b j) = innerSL ℝ ((A j).toEuclideanLin x + b j) := by
      ext y; rfl
    rw [hdual]
    exact hasFDerivAt_quadMopObj hA b c₀ x j
  exact hg.gradient

/-- Smoothed Caputo gradient of `quadMopObj A b c₀ · j` anchored at `c`: equals
`(A j).toEuclideanLin x + b j +
tikhonovWeight α β • (diagonal (diag (A j))).toEuclideanLin (x - c)`. -/
theorem smoothedCaputoGrad_quadMopObj {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {c x : EuclideanSpace ℝ d} (hx : ∀ i, x i ≠ c i) (j : ι) :
    smoothedCaputoGrad α β c (fun y ↦ quadMopObj A b c₀ y j) x =
      (A j).toEuclideanLin x + b j +
        tikhonovWeight α β •
          (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c) := by
  have hfun : (fun y ↦ quadMopObj A b c₀ y j) =
      quadraticTaylorObj c (quadMopObj A b c₀ c j)
        (b j + (A j).toEuclideanLin c) (A j) :=
    funext fun y ↦ quadMopObj_eq_quadraticTaylorObj hA b c₀ c y j
  rw [hfun, smoothedCaputoGrad_quadraticTaylorObj (hA j) hα hx,
    map_sub, add_comm (b j) ((A j).toEuclideanLin c)]
  abel

/-- `moaocfgdGradFamily` evaluated on `quadMopObj A b c₀`. -/
theorem moaocfgdGradFamily_quadMopObj {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ) {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {c x : EuclideanSpace ℝ d} (hx : ∀ i, x i ≠ c i) (j : ι) :
    moaocfgdGradFamily α β c (quadMopObj A b c₀) x j =
      (A j).toEuclideanLin x + b j +
        tikhonovWeight α β •
          (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c) := by
  rw [moaocfgdGradFamily_apply]
  exact smoothedCaputoGrad_quadMopObj hA b c₀ hα hx j

end QuadObj

section LeastSquares

/-- Multi-objective least-squares objective `f_j(x) = (1 / 2) * ‖W_jᵀ x - y_j‖ ^ 2`. -/
noncomputable def leastSquaresObj {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (y : ∀ j : ι, EuclideanSpace ℝ (k j))
    (x : EuclideanSpace ℝ d) (j : ι) : ℝ :=
  (1 / 2 : ℝ) * ‖(W j)ᵀ.toEuclideanLin x - y j‖ ^ 2

/-- Definitional equality for `leastSquaresObj`. -/
theorem leastSquaresObj_def {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (y : ∀ j : ι, EuclideanSpace ℝ (k j))
    (x : EuclideanSpace ℝ d) (j : ι) :
    leastSquaresObj W y x j = (1 / 2 : ℝ) * ‖(W j)ᵀ.toEuclideanLin x - y j‖ ^ 2 := rfl

/-- Evaluation formula for `leastSquaresObj`. -/
@[simp, grind =]
theorem leastSquaresObj_apply {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (y : ∀ j : ι, EuclideanSpace ℝ (k j))
    (x : EuclideanSpace ℝ d) (j : ι) :
    leastSquaresObj W y x j = (1 / 2 : ℝ) * ‖(W j)ᵀ.toEuclideanLin x - y j‖ ^ 2 := rfl

/-- Exact quadratic representation of `leastSquaresObj W y` as `quadMopObj` with Gram matrix
`W_j W_jᵀ`, linear vector `-W_j y_j`, and constant `(1 / 2) * ‖y_j‖ ^ 2`. -/
theorem leastSquaresObj_eq_quadMopObj {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)] [∀ j, DecidableEq (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ)
    (y : ∀ j : ι, EuclideanSpace ℝ (k j)) (x : EuclideanSpace ℝ d) (j : ι) :
    leastSquaresObj W y x j =
      quadMopObj (fun l ↦ W l * (W l)ᵀ) (fun l ↦ -((W l).toEuclideanLin (y l)))
        (fun l ↦ (1 / 2 : ℝ) * ‖y l‖ ^ 2) x j := by
  have hlin : ⟪(W j).toEuclideanLin (y j), x⟫ = ⟪(W j)ᵀ.toEuclideanLin x, y j⟫ := by
    rw [real_inner_comm, inner_transpose_toEuclideanLin]
  rw [leastSquaresObj_def, quadMopObj_def, norm_sub_sq_real, toEuclideanLin_mul,
    inner_transpose_toEuclideanLin (W j) x ((W j)ᵀ.toEuclideanLin x),
    real_inner_self_eq_norm_sq, inner_neg_left, hlin]
  ring

/-- Compatible least-squares specialization: when `y j = (W j)ᵀ xStar`, `leastSquaresObj W y`
equals `quadMopObj` with `b j = -(W_j W_jᵀ) xStar`. -/
theorem leastSquaresObj_eq_quadMopObj_of_eq {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ)
    (y : ∀ j : ι, EuclideanSpace ℝ (k j)) (xStar : EuclideanSpace ℝ d)
    (hy : ∀ j, y j = (W j)ᵀ.toEuclideanLin xStar) (x : EuclideanSpace ℝ d) (j : ι) :
    leastSquaresObj W y x j =
      quadMopObj (fun l ↦ W l * (W l)ᵀ) (fun l ↦ -((W l * (W l)ᵀ).toEuclideanLin xStar))
        (fun l ↦ (1 / 2 : ℝ) * ‖y l‖ ^ 2) x j := by
  classical
  rw [leastSquaresObj_eq_quadMopObj]
  simp only [quadMopObj_apply, hy j, toEuclideanLin_mul]

/-- Diagonal square-root Tikhonov penalty matrix `R_j = diag(√((W_j W_jᵀ)_ii))`. -/
noncomputable def tikhonovSqrtMatrix {d ι : Type*} [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (j : ι) : Matrix d d ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt ((W j * (W j)ᵀ) i i)

/-- Definitional equality for `tikhonovSqrtMatrix`. -/
theorem tikhonovSqrtMatrix_def {d ι : Type*} [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (j : ι) :
    tikhonovSqrtMatrix W j = Matrix.diagonal fun i ↦ Real.sqrt ((W j * (W j)ᵀ) i i) := rfl

private lemma gram_diag_eq_sum_sq {d ι : Type*} {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (j : ι) (i : d) :
    (W j * (W j)ᵀ) i i = ∑ q : k j, (W j i q) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- Nonnegativity of diagonal entries of `W_j W_jᵀ`. -/
theorem gram_diag_nonneg {d ι : Type*} {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (j : ι) (i : d) :
    0 ≤ (W j * (W j)ᵀ) i i := by
  rw [gram_diag_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact factorization `(tikhonovSqrtMatrix W j) * (tikhonovSqrtMatrix W j)ᵀ =
Matrix.diagonal (Matrix.diag (W j * (W j)ᵀ))`. -/
theorem tikhonovSqrtMatrix_mul_transpose {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ) (j : ι) :
    tikhonovSqrtMatrix W j * (tikhonovSqrtMatrix W j)ᵀ =
      Matrix.diagonal (Matrix.diag (W j * (W j)ᵀ)) := by
  rw [tikhonovSqrtMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i l
  by_cases hil : i = l
  · subst hil
    simp [Real.mul_self_sqrt (gram_diag_nonneg W j i)]
  · simp [hil]

/-- Tikhonov-regularized least-squares multi-objective problem
`f_j(x) + (γ / 2) * ‖R_jᵀ (x - c)‖ ^ 2`. -/
noncomputable def tikhonovLeastSquaresObj {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ)
    (y : ∀ j : ι, EuclideanSpace ℝ (k j)) (γ : ℝ) (c x : EuclideanSpace ℝ d) (j : ι) : ℝ :=
  leastSquaresObj W y x j +
    (γ / 2 : ℝ) * ‖(tikhonovSqrtMatrix W j)ᵀ.toEuclideanLin (x - c)‖ ^ 2

/-- Definitional equality for `tikhonovLeastSquaresObj`. -/
theorem tikhonovLeastSquaresObj_def {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ)
    (y : ∀ j : ι, EuclideanSpace ℝ (k j)) (γ : ℝ) (c x : EuclideanSpace ℝ d) (j : ι) :
    tikhonovLeastSquaresObj W y γ c x j =
      leastSquaresObj W y x j +
        (γ / 2 : ℝ) * ‖(tikhonovSqrtMatrix W j)ᵀ.toEuclideanLin (x - c)‖ ^ 2 := rfl

/-- Exact equality between `tikhonovLeastSquaresObj` with parameter `tikhonovWeight α β` and the
diagonal Tikhonov-perturbed Taylor quadratic model `diagTikhonovTaylorObj`. -/
theorem tikhonovLeastSquaresObj_eq_diagTikhonovTaylorObj {d ι : Type*} [Fintype d] [DecidableEq d]
    {k : ι → Type*} [∀ j, Fintype (k j)] [∀ j, DecidableEq (k j)]
    (W : ∀ j : ι, Matrix d (k j) ℝ)
    (y : ∀ j : ι, EuclideanSpace ℝ (k j)) (α β : ℝ) (c x : EuclideanSpace ℝ d) (j : ι) :
    tikhonovLeastSquaresObj W y (tikhonovWeight α β) c x j =
      diagTikhonovTaylorObj α β c (leastSquaresObj W y c j)
        (-((W j).toEuclideanLin (y j)) + (W j * (W j)ᵀ).toEuclideanLin c)
        (W j * (W j)ᵀ) x := by
  have hsymm : ∀ l, (W l * (W l)ᵀ).IsSymm := fun l ↦
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_conjTranspose_self (W l))
  have hls : leastSquaresObj W y x j =
      quadraticTaylorObj c (leastSquaresObj W y c j)
        (-((W j).toEuclideanLin (y j)) + (W j * (W j)ᵀ).toEuclideanLin c)
        (W j * (W j)ᵀ) x := by
    rw [leastSquaresObj_eq_quadMopObj, quadMopObj_eq_quadraticTaylorObj hsymm _ _ c x j,
      ← leastSquaresObj_eq_quadMopObj]
  have hpen : ‖(tikhonovSqrtMatrix W j)ᵀ.toEuclideanLin (x - c)‖ ^ 2 =
      ⟪x - c, (Matrix.diagonal (Matrix.diag (W j * (W j)ᵀ))).toEuclideanLin (x - c)⟫ := by
    rw [← real_inner_self_eq_norm_sq,
      ← inner_transpose_toEuclideanLin (tikhonovSqrtMatrix W j) (x - c),
      ← toEuclideanLin_mul (tikhonovSqrtMatrix W j) (tikhonovSqrtMatrix W j)ᵀ (x - c),
      tikhonovSqrtMatrix_mul_transpose]
  rw [tikhonovLeastSquaresObj_def, hls, hpen, diagTikhonovTaylorObj_def,
    quadraticTaylorObj_def, quadraticTaylorObj_def,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    real_inner_smul_right]
  ring

end LeastSquares

end QuadraticAndLeastSquares

/-! ### Section 4.2: Weighted Tikhonov system, positive definiteness, and fixed point -/

section WeightedTikhonovSystem

section Matrices

variable {d ι : Type*} [Fintype ι]

/-- Weighted unregularized quadratic Hessian `∑ j, lam j • A j`. -/
noncomputable def weightedGramMatrix (A : ι → Matrix d d ℝ) (lam : ι → ℝ) : Matrix d d ℝ :=
  ∑ j, lam j • A j

/-- Definitional equality for `weightedGramMatrix`. -/
theorem weightedGramMatrix_def (A : ι → Matrix d d ℝ) (lam : ι → ℝ) :
    weightedGramMatrix A lam = ∑ j, lam j • A j := rfl

/-- Symmetry of `weightedGramMatrix A lam` whenever each `A j` is symmetric. -/
theorem isSymm_weightedGramMatrix {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (lam : ι → ℝ) : (weightedGramMatrix A lam).IsSymm := by
  rw [weightedGramMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_smul, (hA j).eq]

/-- Positive definiteness of `weightedGramMatrix A lam` when every `A j` is positive semidefinite,
`∀ j, 0 ≤ lam j`, and at least one strictly positively weighted `A j₀` is positive definite. -/
theorem posDef_weightedGramMatrix_of_exists_pos {A : ι → Matrix d d ℝ} {lam : ι → ℝ}
    (hPSD : ∀ j, (A j).PosSemidef) (hlam : ∀ j, 0 ≤ lam j)
    (hex : ∃ j₀, 0 < lam j₀ ∧ (A j₀).PosDef) :
    (weightedGramMatrix A lam).PosDef := by
  classical
  obtain ⟨j₀, hj₀_pos, hj₀_pd⟩ := hex
  rw [weightedGramMatrix_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ lam j • A j)
    (Finset.mem_univ j₀)]
  refine Matrix.PosDef.add_posSemidef (hj₀_pd.smul hj₀_pos) ?_
  exact Matrix.posSemidef_sum _ fun j _ ↦ (hPSD j).smul (hlam j)

section DiagMatrices

variable [DecidableEq d]

/-- Weighted diagonal Tikhonov penalty matrix `∑ j, lam j • diagonal (diag (A j))`. -/
noncomputable def weightedDiagMatrix (A : ι → Matrix d d ℝ) (lam : ι → ℝ) : Matrix d d ℝ :=
  ∑ j, lam j • Matrix.diagonal (Matrix.diag (A j))

/-- Definitional equality for `weightedDiagMatrix`. -/
theorem weightedDiagMatrix_def (A : ι → Matrix d d ℝ) (lam : ι → ℝ) :
    weightedDiagMatrix A lam = ∑ j, lam j • Matrix.diagonal (Matrix.diag (A j)) := rfl

/-- Weighted Tikhonov-regularized Hessian
`∑ j, lam j • (A j + γ • diagonal (diag (A j)))`. -/
noncomputable def weightedTikhonovMatrix (A : ι → Matrix d d ℝ) (lam : ι → ℝ)
    (γ : ℝ) : Matrix d d ℝ :=
  ∑ j, lam j • (A j + γ • Matrix.diagonal (Matrix.diag (A j)))

/-- Definitional equality for `weightedTikhonovMatrix`. -/
theorem weightedTikhonovMatrix_def (A : ι → Matrix d d ℝ) (lam : ι → ℝ) (γ : ℝ) :
    weightedTikhonovMatrix A lam γ =
      ∑ j, lam j • (A j + γ • Matrix.diagonal (Matrix.diag (A j))) := rfl

/-- Decomposition
`weightedTikhonovMatrix A lam γ = weightedGramMatrix A lam + γ • weightedDiagMatrix A lam`. -/
theorem weightedTikhonovMatrix_eq_add (A : ι → Matrix d d ℝ) (lam : ι → ℝ) (γ : ℝ) :
    weightedTikhonovMatrix A lam γ =
      weightedGramMatrix A lam + γ • weightedDiagMatrix A lam := by
  rw [weightedTikhonovMatrix_def, weightedGramMatrix_def, weightedDiagMatrix_def,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_add, smul_comm γ (lam j)]

/-- Symmetry of `weightedDiagMatrix A lam`. -/
theorem isSymm_weightedDiagMatrix (A : ι → Matrix d d ℝ) (lam : ι → ℝ) :
    (weightedDiagMatrix A lam).IsSymm := by
  rw [weightedDiagMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.diagonal_transpose]

/-- Symmetry of `weightedTikhonovMatrix A lam γ` whenever each `A j` is symmetric. -/
theorem isSymm_weightedTikhonovMatrix {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm)
    (lam : ι → ℝ) (γ : ℝ) : (weightedTikhonovMatrix A lam γ).IsSymm := by
  rw [weightedTikhonovMatrix_eq_add]
  exact (isSymm_weightedGramMatrix hA lam).add ((isSymm_weightedDiagMatrix A lam).smul γ)

/-- Positive semidefiniteness of `weightedDiagMatrix A lam` when `∀ j, 0 ≤ lam j` and
`∀ j i, 0 ≤ A j i i`. -/
theorem posSemidef_weightedDiagMatrix {A : ι → Matrix d d ℝ} {lam : ι → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hdiag : ∀ j i, 0 ≤ A j i i) :
    (weightedDiagMatrix A lam).PosSemidef := by
  rw [weightedDiagMatrix_def]
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hdiag j i).smul (hlam j)

/-- Positive definiteness of `weightedTikhonovMatrix A lam γ` whenever `weightedGramMatrix A lam` is
positive definite, `0 ≤ γ`, `∀ j, 0 ≤ lam j`, and `∀ j i, 0 ≤ A j i i`. -/
theorem posDef_weightedTikhonovMatrix {A : ι → Matrix d d ℝ} {lam : ι → ℝ} {γ : ℝ}
    (hM : (weightedGramMatrix A lam).PosDef) (hγ : 0 ≤ γ) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) :
    (weightedTikhonovMatrix A lam γ).PosDef := by
  rw [weightedTikhonovMatrix_eq_add]
  exact hM.add_posSemidef ((posSemidef_weightedDiagMatrix hlam hdiag).smul hγ)

end DiagMatrices

end Matrices

section Eigen

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- Uniform eigenvalue lower bound: for all `0 ≤ γ`, the smallest eigenvalue of
`weightedTikhonovMatrix A lam γ` is at least `minEigenvalue (weightedGramMatrix A lam)`. -/
theorem minEigenvalue_weightedGramMatrix_le_weightedTikhonovMatrix [Nonempty d]
    {A : ι → Matrix d d ℝ} {lam : ι → ℝ} {γ : ℝ}
    (hM : (weightedGramMatrix A lam).PosDef) (hγ : 0 ≤ γ) (hlam : ∀ j, 0 ≤ lam j)
    (hdiag : ∀ j i, 0 ≤ A j i i) :
    hM.isHermitian.minEigenvalue ≤
      (posDef_weightedTikhonovMatrix hM hγ hlam hdiag).isHermitian.minEigenvalue := by
  have hD : (γ • weightedDiagMatrix A lam).PosSemidef :=
    (posSemidef_weightedDiagMatrix hlam hdiag).smul hγ
  have hD_min : 0 ≤ hD.isHermitian.minEigenvalue :=
    hD.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hD
  have hadd := hM.isHermitian.le_minEigenvalue_add hD.isHermitian
  have hcongr : (hM.isHermitian.add hD.isHermitian).minEigenvalue =
      (posDef_weightedTikhonovMatrix hM hγ hlam hdiag).isHermitian.minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (weightedTikhonovMatrix_eq_add A lam γ).symm _ _
  linarith

end Eigen

section CondNumber

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Condition number `κ(M) = λ_max(M) / λ_min(M)` of a real positive-definite matrix `M`. -/
noncomputable def matrixCond (M : Matrix n n ℝ) (hM : M.PosDef) : ℝ :=
  hM.isHermitian.maxEigenvalue / hM.isHermitian.minEigenvalue

/-- Definitional equality for `matrixCond`. -/
theorem matrixCond_def (M : Matrix n n ℝ) (hM : M.PosDef) :
    matrixCond M hM = hM.isHermitian.maxEigenvalue / hM.isHermitian.minEigenvalue := rfl

/-- Any positive-definite matrix has condition number `1 ≤ matrixCond M hM`. -/
theorem matrixCond_ge_one (M : Matrix n n ℝ) (hM : M.PosDef) : 1 ≤ matrixCond M hM := by
  rw [matrixCond_def, one_le_div hM.minEigenvalue_pos]
  exact hM.isHermitian.minEigenvalue_le_maxEigenvalue

/-- Strict positivity of `matrixCond M hM`. -/
theorem matrixCond_pos (M : Matrix n n ℝ) (hM : M.PosDef) : 0 < matrixCond M hM :=
  zero_lt_one.trans_le (matrixCond_ge_one M hM)

/-- Spectral-norm product formula `matrixCond M hM = ‖M‖ * ‖M⁻¹‖`. -/
theorem matrixCond_eq_l2_opNorm_mul_inv (M : Matrix n n ℝ) (hM : M.PosDef) :
    matrixCond M hM = ‖M‖ * ‖M⁻¹‖ := by
  rw [matrixCond_def, hM.l2_opNorm_mul_l2_opNorm_inv]

end CondNumber

section TikhonovSolution

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- Weighted Tikhonov regularized solution
`x*_{Tik}(γ) = c - (weightedTikhonovMatrix A lam γ)⁻¹ (∑ j, lam j • (b j + A j c))`. -/
noncomputable def tikhonovSol (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (lam : ι → ℝ) (γ : ℝ) (c : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  c - (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin
    (∑ j, lam j • (b j + (A j).toEuclideanLin c))

/-- Definitional equality for `tikhonovSol`. -/
theorem tikhonovSol_def (A : ι → Matrix d d ℝ) (b : ι → EuclideanSpace ℝ d)
    (lam : ι → ℝ) (γ : ℝ) (c : EuclideanSpace ℝ d) :
    tikhonovSol A b lam γ c =
      c - (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin
        (∑ j, lam j • (b j + (A j).toEuclideanLin c)) := rfl

/-- Compatible specialization (`b j = -(A j) xStar`):
`tikhonovSol = c + (weightedTikhonovMatrix A lam γ)⁻¹ ((weightedGramMatrix A lam) (xStar - c))`. -/
theorem tikhonovSol_eq_add_compatible (A : ι → Matrix d d ℝ) (xStar : EuclideanSpace ℝ d)
    (lam : ι → ℝ) (γ : ℝ) (c : EuclideanSpace ℝ d) :
    tikhonovSol A (fun j ↦ -((A j).toEuclideanLin xStar)) lam γ c =
      c + (weightedTikhonovMatrix A lam γ)⁻¹.toEuclideanLin
        ((weightedGramMatrix A lam).toEuclideanLin (xStar - c)) := by
  have hR : (weightedGramMatrix A lam).toEuclideanLin (xStar - c) =
      ∑ j, (lam j • A j).toEuclideanLin (xStar - c) := by
    rw [weightedGramMatrix_def, map_sum, LinearMap.sum_apply]
  have hsum : (∑ j, lam j • (-((A j).toEuclideanLin xStar) + (A j).toEuclideanLin c)) =
      -(∑ j, (lam j • A j).toEuclideanLin (xStar - c)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, ← smul_neg, map_sub]
    congr 1
    abel
  rw [tikhonovSol_def, hR, hsum, map_neg, sub_neg_eq_add]

/-- At `γ = 0`, the compatible Tikhonov solution recovers `xStar` exactly when
`weightedGramMatrix A lam` is positive definite. -/
theorem tikhonovSol_zero_eq_of_compatible {A : ι → Matrix d d ℝ} {lam : ι → ℝ}
    (hM : (weightedGramMatrix A lam).PosDef) (xStar c : EuclideanSpace ℝ d) :
    tikhonovSol A (fun j ↦ -((A j).toEuclideanLin xStar)) lam 0 c = xStar := by
  have h0 : weightedTikhonovMatrix A lam 0 = weightedGramMatrix A lam := by
    rw [weightedTikhonovMatrix_eq_add, zero_smul, add_zero]
  rw [tikhonovSol_eq_add_compatible, h0, inv_toEuclideanLin_mul hM.isUnit, add_sub_cancel]

/-- Exact linear factorization of the weighted Tikhonov gradient around `tikhonovSol`:
`weightedTikhonovMatrix A lam γ (x - x*_{Tik}) =
∑ j, lam j • (A_j x + b_j + γ diag(A_j)(x - c))`. -/
theorem weightedTikhonovMatrix_toEuclideanLin_sub_tikhonovSol {A : ι → Matrix d d ℝ}
    {lam : ι → ℝ} {γ : ℝ} (hT : (weightedTikhonovMatrix A lam γ).PosDef)
    (b : ι → EuclideanSpace ℝ d) (c x : EuclideanSpace ℝ d) :
    (weightedTikhonovMatrix A lam γ).toEuclideanLin (x - tikhonovSol A b lam γ c) =
      ∑ j, lam j • ((A j).toEuclideanLin x + b j +
        γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c)) := by
  rw [tikhonovSol_def, map_sub, map_sub, mul_toEuclideanLin_inv hT.isUnit]
  have hM : (weightedTikhonovMatrix A lam γ).toEuclideanLin (x - c) =
      ∑ j, lam j • ((A j).toEuclideanLin (x - c) +
        γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c)) := by
    rw [weightedTikhonovMatrix_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply]
  calc
    (weightedTikhonovMatrix A lam γ).toEuclideanLin x -
        ((weightedTikhonovMatrix A lam γ).toEuclideanLin c -
          ∑ j, lam j • (b j + (A j).toEuclideanLin c))
      = (weightedTikhonovMatrix A lam γ).toEuclideanLin (x - c) +
          ∑ j, lam j • (b j + (A j).toEuclideanLin c) := by
            rw [map_sub]; abel
    _ = ∑ j, lam j • ((A j).toEuclideanLin (x - c) +
          γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c)) +
          ∑ j, lam j • (b j + (A j).toEuclideanLin c) := by rw [hM]
    _ = ∑ j, lam j • ((A j).toEuclideanLin x + b j +
          γ • (Matrix.diagonal (Matrix.diag (A j))).toEuclideanLin (x - c)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← smul_add, map_sub]
            congr 1
            abel

/-- Weighted gradient factorization for quadratic objectives: the `lam`-weighted sum of
`moaocfgdGradFamily α β c (quadMopObj A b c₀) x` equals
`(weightedTikhonovMatrix A lam (tikhonovWeight α β)).toEuclideanLin (x - tikhonovSol ...)`. -/
theorem sum_smul_moaocfgdGradFamily_quadMopObj_eq {A : ι → Matrix d d ℝ}
    (hA : ∀ j, (A j).IsSymm) (b : ι → EuclideanSpace ℝ d) (c₀ : ι → ℝ)
    {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {lam : ι → ℝ}
    (hT : (weightedTikhonovMatrix A lam (tikhonovWeight α β)).PosDef)
    {c x : EuclideanSpace ℝ d} (hx : ∀ i, x i ≠ c i) :
    ∑ j, lam j • moaocfgdGradFamily α β c (quadMopObj A b c₀) x j =
      (weightedTikhonovMatrix A lam (tikhonovWeight α β)).toEuclideanLin
        (x - tikhonovSol A b lam (tikhonovWeight α β) c) := by
  rw [weightedTikhonovMatrix_toEuclideanLin_sub_tikhonovSol hT b c x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [moaocfgdGradFamily_quadMopObj hA b c₀ hα hx j]

/-- Single-objective (`[Unique ι]`) exact identification of `moaocfgdDir` on `quadMopObj` with
the negative Tikhonov gradient around `tikhonovSol`. -/
theorem moaocfgdDir_eq_neg_weightedTikhonovMatrix_sub_of_unique [Unique ι]
    {A : ι → Matrix d d ℝ} (hA : ∀ j, (A j).IsSymm) (b : ι → EuclideanSpace ℝ d)
    (c₀ : ι → ℝ) {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : (weightedTikhonovMatrix A (fun _ ↦ 1) (tikhonovWeight α β)).PosDef)
    {c x : EuclideanSpace ℝ d} (hx : ∀ i, x i ≠ c i) :
    moaocfgdDir α β c (quadMopObj A b c₀) x =
      -((weightedTikhonovMatrix A (fun _ ↦ 1) (tikhonovWeight α β)).toEuclideanLin
        (x - tikhonovSol A b (fun _ ↦ 1) (tikhonovWeight α β) c)) := by
  have hsum := sum_smul_moaocfgdGradFamily_quadMopObj_eq hA b c₀ hα hT hx
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hsum
  rw [moaocfgdDir_def, steepestDescentDir_eq_iff]
  have hg : moaocfgdGradFamily α β c (quadMopObj A b c₀) x default =
      (weightedTikhonovMatrix A (fun _ ↦ 1) (tikhonovWeight α β)).toEuclideanLin
        (x - tikhonovSol A b (fun _ ↦ 1) (tikhonovWeight α β) c) := hsum
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [neg_neg, ← hg]
    exact subset_convexHull ℝ _ (Set.mem_range_self default)
  · rw [Unique.eq_default j, hg, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]

end TikhonovSolution

end WeightedTikhonovSystem

end Papers.arxiv_2507_07674
