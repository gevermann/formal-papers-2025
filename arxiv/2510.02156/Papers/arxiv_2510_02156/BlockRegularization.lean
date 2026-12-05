module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Kaczmarz
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Block Regularization, Effective Orthogonality Sampling, and ROR-BK Foundations

This module formalizes under standard Lean axioms the algebraic, geometric, and algorithmic
foundations of the Regularized Orthogonality and Residue based Block-Kaczmarz (ROR-BK) method for
consistent and least-squares Euclidean linear systems `A x = b` (`A : Matrix m n ℝ`,
`b : EuclideanSpace ℝ m`, `x : EuclideanSpace ℝ n`):

1. **Row/column vectors, fundamental subspaces, minimum-norm solution, and conditioning**:
   Euclidean row and column extractors (`rowVec`, `colVec`), row-space orthogonality
   `LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ`, minimum-norm solution
   `minNormSol`, relative residual norm `relResidualNorm`, relative error `relError`, and problem
   condition number `problemCondNumber` with `1 ≤ problemCondNumber A b` and
   `relError A b x ≤ problemCondNumber A b * relResidualNorm A b x` on `range Aᵀ`.
2. **Classical Kaczmarz and unregularized block-Kaczmarz sign audit and projections**:
   both literal printed formulas (`kaczmarzLiteralStep`, `blockKaczmarzLiteralStep`) with `Fin 2`
   counterexamples and true orthogonal-projection steps (`kaczmarzProjStep`,
   `blockKaczmarzProjStep`) with feasibility, Pythagorean splitting, and `IsLeast` optimality.
3. **Row subvectors, uniform contiguous partitions, centroid cosines, and orthogonality `PMF`**:
   row-selection matrix `rowSelectMatrix`, subvector `rowSubvec`, contiguous partition
   (`contiguousBlockFinset`, `contiguousBlockEmbed`) covering `Fin m` uniquely, centroids
   `blockCentroid`, symmetric cosine matrix `blockCosineMatrix`, and sampling distribution
   (`orthogonalityUnnormWeight`, `orthogonalityWeight`, `orthogonalityPMF`).
4. **Regularized block-Kaczmarz operator, greedy residual block, and ROR-BK dynamics**:
   damped step `regBlockStep`, top-`s` squared-residual selector (`IsTopResidualBlock`,
   `topResidualBlock`, `topResidualEmbed`) with averaging lower bound, and ROR-BK operators
   (`regBlockInnerLoop`, `greedyResidualStep`, `rorBkOuterStep`, `rorBkAlgoStep`, `rorBkIter`).
5. **Woodbury push-through identity and row-space invariance**: SPD damped Gram matrices,
   `Mᵀ * (M * Mᵀ + lam • 1)⁻¹ = (Mᵀ * M + lam • 1)⁻¹ * Mᵀ`, Woodbury inverse identities, dual
   Gram-inverse `regBlockStep` formula, and `range Aᵀ` invariance across all ROR-BK iterates.

## Main declarations

- `Papers.«arxiv-2510.02156».rowVec`, `Papers.«arxiv-2510.02156».colVec`,
  `Papers.«arxiv-2510.02156».minNormSol`,
  `Papers.«arxiv-2510.02156».range_transpose_eq_ker_orthogonal`,
  `Papers.«arxiv-2510.02156».relResidualNorm`, `Papers.«arxiv-2510.02156».relError`,
  `Papers.«arxiv-2510.02156».problemCondNumber`,
  `Papers.«arxiv-2510.02156».problemCondNumber_ge_one`,
  `Papers.«arxiv-2510.02156».relError_le_problemCondNumber_mul_relResidualNorm`.
- `Papers.«arxiv-2510.02156».kaczmarzLiteralStep`, `Papers.«arxiv-2510.02156».kaczmarzProjStep`,
  `Papers.«arxiv-2510.02156».not_hyperplane_kaczmarzLiteralStep_fin_two`,
  `Papers.«arxiv-2510.02156».isLeast_norm_sub_kaczmarzProjStep`,
  `Papers.«arxiv-2510.02156».blockKaczmarzLiteralStep`,
  `Papers.«arxiv-2510.02156».blockKaczmarzProjStep`,
  `Papers.«arxiv-2510.02156».not_constraint_blockKaczmarzLiteralStep_fin_two`,
  `Papers.«arxiv-2510.02156».isLeast_norm_sub_blockKaczmarzProjStep`.
- `Papers.«arxiv-2510.02156».rowSelectMatrix`, `Papers.«arxiv-2510.02156».rowSubvec`,
  `Papers.«arxiv-2510.02156».contiguousBlockFinset`,
  `Papers.«arxiv-2510.02156».existsUnique_mem_contiguousBlockFinset`,
  `Papers.«arxiv-2510.02156».blockCentroid`, `Papers.«arxiv-2510.02156».blockCosineMatrix`,
  `Papers.«arxiv-2510.02156».orthogonalityWeight`, `Papers.«arxiv-2510.02156».orthogonalityPMF`.
- `Papers.«arxiv-2510.02156».regBlockStep`, `Papers.«arxiv-2510.02156».IsTopResidualBlock`,
  `Papers.«arxiv-2510.02156».topResidualBlock`,
  `Papers.«arxiv-2510.02156».card_mul_norm_linearResidual_sq_le_of_isTopResidualBlock`,
  `Papers.«arxiv-2510.02156».regBlockInnerLoop`, `Papers.«arxiv-2510.02156».rorBkOuterStep`,
  `Papers.«arxiv-2510.02156».rorBkAlgoStep`, `Papers.«arxiv-2510.02156».rorBkIter`.
- `Papers.«arxiv-2510.02156».woodbury_push_through`,
  `Papers.«arxiv-2510.02156».inv_smul_one_add_mul_transpose_eq`,
  `Papers.«arxiv-2510.02156».inv_transpose_mul_add_smul_one_eq`,
  `Papers.«arxiv-2510.02156».regBlockStep_eq_gram_inv`,
  `Papers.«arxiv-2510.02156».regBlockStep_rowSubmatrix_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».rorBkIter_mem_range_transpose`.

## Source correspondence

- `manuscript.tex`, Section 1 & Subsection 1.1
  (`\label{eq:linear_system}`, lines 133–155), Section 2 line 210, and Section 3 lines 378 & 466
  (footnote 1): `rowVec`, `colVec`, `minNormSol`, `range_transpose_eq_ker_orthogonal`,
  `relResidualNorm`, `relError`, `problemCondNumber`, `problemCondNumber_ge_one`,
  `relError_le_problemCondNumber_mul_relResidualNorm`.
- Section 2 (`\label{sec:methods}`), displays `\label{eq:update_rule_kaczmarz}` (line 160),
  `\label{eq:update_rule_block_kaczmarz}` (line 166), and line 310 (where `arXiv:2510.02156v2`
  uses the standard orthogonal-projection signs `+` and `b_B - B x_k`): `kaczmarzProjStep`,
  `isLeast_norm_sub_kaczmarzProjStep`, `blockKaczmarzProjStep`,
  `isLeast_norm_sub_blockKaczmarzProjStep`, contrasted with the negated-sign variants
  `kaczmarzLiteralStep` (`not_hyperplane_kaczmarzLiteralStep_fin_two`) and
  `blockKaczmarzLiteralStep` (`not_constraint_blockKaczmarzLiteralStep_fin_two`).
- Section 2, lines 180–195 and Appendix line 652: `rowSelectMatrix`, `rowSubvec`,
  `contiguousBlockFinset`, `contiguousBlockEmbed`, `blockCentroid`, `blockCosineMatrix`,
  `orthogonalityUnnormWeight`, `orthogonalityWeight`, `orthogonalityPMF`.
- Section 2, Algorithm `\label{algo:roar-bk}` (`\label{step:roar-bk}`, lines 187–208):
  `regBlockStep`, `IsTopResidualBlock`, `topResidualBlock`, `topResidualEmbed`,
  `regBlockInnerLoop`, `greedyResidualStep`, `rorBkOuterStep`, `rorBkAlgoStep`, `rorBkIter`.
- Section 2, Lemma `\label{thm:woodberry_identity}` (`\label{eq:woodberry_identity}`,
  `\label{eq:wi1}`, `\label{eq:wi2}`, lines 212–245) and Subsection 3.1 line 414:
  `posDef_mul_transpose_add_smul_one`, `posDef_transpose_mul_add_smul_one`,
  `woodbury_push_through`, `inv_smul_one_add_mul_transpose_eq`,
  `inv_transpose_mul_add_smul_one_eq`, `regBlockStep_eq_gram_inv`.

## Formalization notes

- In `arXiv:2510.02156v2`, `\label{eq:update_rule_kaczmarz}` (line 160) and
  `\label{eq:update_rule_block_kaczmarz}` (line 166) use the standard projection signs
  (`kaczmarzProjStep`, `blockKaczmarzProjStep`); the negated-sign definitions
  `kaczmarzLiteralStep` and `blockKaczmarzLiteralStep` with their `Fin 2` counterexamples
  (`not_hyperplane_kaczmarzLiteralStep_fin_two`,
  `not_constraint_blockKaczmarzLiteralStep_fin_two`) are retained for completeness.
- In the proof of `\label{thm:woodberry_identity}`, intermediate equations `\label{eq:wi1}` and
  `\label{eq:wi2}` (lines 224–231 of `arXiv:2510.02156v2`) omit the matrix inverse exponent `⁻¹`
  on `{Mᵀ (λ̃ I_r)⁻¹ M + I_n⁻¹}` and its dual (`not_woodbury_uninverted_formula_fin_two`); the
  claimed push-through identity `\label{eq:woodberry_identity}` holds unconditionally for `λ̃ > 0`
  (`woodbury_push_through`), as do the corrected Woodbury inverse identities
  (`inv_smul_one_add_mul_transpose_eq`, `inv_transpose_mul_add_smul_one_eq`).
- Section 2, Lemma `\label{thm:x_in_range_A_transpose}` (`\label{eq:update_rule}`, lines 247–257):
  `regBlockStep_rowSubmatrix_mem_range_transpose`, `regBlockInnerLoop_mem_range_transpose`,
  `rorBkOuterStep_mem_range_transpose`, `rorBkAlgoStep_mem_range_transpose`,
  `rorBkIter_mem_range_transpose`.
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open scoped Matrix ENNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Notation, Fundamental Subspaces, Minimum-Norm Solution, and Conditioning Diagnostics -/

section RowAndColVectors

/-- Euclidean row vector $A_{(i)} \in \mathbb{R}^n$ of `A : Matrix m n ℝ` at row index `i : m`. -/
def rowVec {m n : Type*} (A : Matrix m n ℝ) (i : m) : EuclideanSpace ℝ n := WithLp.toLp 2 (A i)
/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def {m n : Type*} (A : Matrix m n ℝ) (i : m) : rowVec A i = WithLp.toLp 2 (A i) :=
  rfl
/-- Underlying coordinate function of `rowVec A i`. -/
@[simp, grind =] theorem ofLp_rowVec {m n : Type*} (A : Matrix m n ℝ) (i : m) :
    (rowVec A i).ofLp = A i := rfl
/-- Coordinate `j` of `rowVec A i` equals `A i j`. -/
@[simp, grind =] theorem rowVec_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    (rowVec A i).ofLp j = A i j := rfl
/-- Every row vector of the zero matrix is zero. -/
@[simp, grind =] theorem rowVec_zero {m n : Type*} (i : m) : rowVec (0 : Matrix m n ℝ) i = 0 := rfl

/-- Euclidean column vector $A^{(j)} \in \mathbb{R}^m$ of `A : Matrix m n ℝ` at column `j : n`. -/
def colVec {m n : Type*} (A : Matrix m n ℝ) (j : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun i ↦ A i j)
/-- Definitional expansion of `colVec`. -/
theorem colVec_def {m n : Type*} (A : Matrix m n ℝ) (j : n) :
    colVec A j = WithLp.toLp 2 (fun i ↦ A i j) := rfl
/-- Underlying coordinate function of `colVec A j`. -/
@[simp, grind =] theorem ofLp_colVec {m n : Type*} (A : Matrix m n ℝ) (j : n) :
    (colVec A j).ofLp = fun i ↦ A i j := rfl
/-- Coordinate `i` of `colVec A j` equals `A i j`. -/
@[simp, grind =] theorem colVec_apply {m n : Type*} (A : Matrix m n ℝ) (j : n) (i : m) :
    (colVec A j).ofLp i = A i j := rfl
/-- Every column vector of the zero matrix is zero. -/
@[simp, grind =] theorem colVec_zero {m n : Type*} (j : n) : colVec (0 : Matrix m n ℝ) j = 0 := rfl
/-- Column `j` of `A` coincides with row `j` of `Aᵀ`. -/
theorem colVec_eq_rowVec_transpose {m n : Type*} (A : Matrix m n ℝ) (j : n) :
    colVec A j = rowVec Aᵀ j := rfl

/-- The Euclidean inner product `⟪rowVec A i, x⟫_ℝ` equals `(A.toEuclideanLin x).ofLp i`. -/
theorem inner_rowVec_eq_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (i : m) (x : EuclideanSpace ℝ n) :
    ⟪rowVec A i, x⟫_ℝ = (A.toEuclideanLin x).ofLp i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Squared Euclidean norm of `rowVec A i` as the self-dot-product `A i ⬝ᵥ A i`. -/
theorem norm_rowVec_sq_eq_dotProduct {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ‖rowVec A i‖ ^ 2 = A i ⬝ᵥ A i := by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- Every row vector `rowVec A i` belongs to `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem rowVec_mem_range_transpose {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (i : m) : rowVec A i ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  refine ⟨EuclideanSpace.single i 1, WithLp.ofLp_injective 2 ?_⟩
  ext j; simp [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single]

end RowAndColVectors

section MinNormBasic

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Minimum-norm least-squares solution $x_\star = A^\dagger b \in \mathbb{R}^n$ of `A x = b`. -/
noncomputable def minNormSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  A.pinv.toEuclideanLin b
/-- Definitional expansion of `minNormSol`. -/
theorem minNormSol_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    minNormSol A b = A.pinv.toEuclideanLin b := rfl
/-- The minimum-norm solution for a zero right-hand side is zero. -/
@[simp, grind =] theorem minNormSol_zero_right (A : Matrix m n ℝ) : minNormSol A 0 = 0 := by
  simp [minNormSol_def]
/-- The minimum-norm solution for the zero matrix is zero. -/
@[simp, grind =] theorem minNormSol_zero_left (b : EuclideanSpace ℝ m) :
    minNormSol (0 : Matrix m n ℝ) b = 0 := by simp [minNormSol_def]

/-- `minNormSol A b` belongs to the row space `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem minNormSol_mem_range_transpose (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    minNormSol A b ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  have hpinv : A.pinv = Aᵀ * (A.pinvᵀ * A.pinv) := by
    calc A.pinv = (A.pinv * A) * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [Matrix.conjTranspose_mul]
      _ = Aᵀ * (A.pinvᵀ * A.pinv) := by
          simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  refine ⟨(A.pinvᵀ * A.pinv).toEuclideanLin b, WithLp.ofLp_injective 2 ?_⟩
  change Aᵀ *ᵥ ((A.pinvᵀ * A.pinv) *ᵥ b.ofLp) = A.pinv *ᵥ b.ofLp
  rw [Matrix.mulVec_mulVec, ← hpinv]

/-- Relative forward error (RE) `‖x - x_⋆‖₂ / ‖x_⋆‖₂` relative to `minNormSol A b`. -/
noncomputable def relError (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ℝ := ‖x - minNormSol A b‖ / ‖minNormSol A b‖
/-- Definitional expansion of `relError`. -/
theorem relError_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    relError A b x = ‖x - minNormSol A b‖ / ‖minNormSol A b‖ := rfl
/-- `relError` is unconditionally nonnegative. -/
theorem relError_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    0 ≤ relError A b x := div_nonneg (norm_nonneg _) (norm_nonneg _)
/-- At `x = minNormSol A b`, the relative error vanishes. -/
@[simp, grind =] theorem relError_minNormSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    relError A b (minNormSol A b) = 0 := by simp [relError_def]

/-- Problem condition number `‖A⁺‖₂ * ‖b‖₂ / ‖x_⋆‖₂` of a linear system `A x = b`. -/
noncomputable def problemCondNumber (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) : ℝ :=
  ‖A.pinv‖ * ‖b‖ / ‖minNormSol A b‖
/-- Definitional expansion of `problemCondNumber`. -/
theorem problemCondNumber_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    problemCondNumber A b = ‖A.pinv‖ * ‖b‖ / ‖minNormSol A b‖ := rfl
/-- `problemCondNumber` is unconditionally nonnegative. -/
theorem problemCondNumber_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    0 ≤ problemCondNumber A b :=
  div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

end MinNormBasic

section MinNormAndDiagnostics

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `minNormSol A b` is a Euclidean least-squares minimizer for `(A, b)`. -/
theorem isLeastSquaresSol_minNormSol (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    A.IsLeastSquaresSol b (minNormSol A b) := A.isLeastSquaresSol_pinv b

private lemma inner_transpose_toEuclideanLin (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Fundamental subspace orthogonality: `LinearMap.range Aᵀ.toEuclideanLin` equals the orthogonal
complement `(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem range_transpose_eq_ker_orthogonal (A : Matrix m n ℝ) :
    LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
  have horth : (LinearMap.range Aᵀ.toEuclideanLin)ᗮ = LinearMap.ker A.toEuclideanLin := by
    ext x; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    refine ⟨fun hx ↦ inner_self_eq_zero (𝕜 := ℝ).mp ?_, fun hx u ⟨y, hy⟩ ↦ ?_⟩
    · have h0 := hx _ ⟨A.toEuclideanLin x, rfl⟩
      rwa [inner_transpose_toEuclideanLin] at h0
    · rw [← hy, inner_transpose_toEuclideanLin, hx, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- When `b ∈ LinearMap.range A.toEuclideanLin`, `A.toEuclideanLin (minNormSol A b) = b`. -/
theorem toEuclideanLin_minNormSol_of_consistent {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) : A.toEuclideanLin (minNormSol A b) = b := by
  obtain ⟨x, rfl⟩ := hb
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A.pinv *ᵥ (A *ᵥ x.ofLp)) = A *ᵥ x.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- On `LinearMap.range Aᵀ.toEuclideanLin`, `A.pinv.toEuclideanLin ∘ A.toEuclideanLin` is the
identity. -/
theorem pinv_toEuclideanLin_toEuclideanLin_of_mem_range_transpose {A : Matrix m n ℝ}
    {x : EuclideanSpace ℝ n} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    A.pinv.toEuclideanLin (A.toEuclideanLin x) = x := by
  obtain ⟨u, rfl⟩ := hx
  have hmat : A.pinv * A * Aᵀ = Aᵀ := by
    have hsymm : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul A).eq
    calc A.pinv * A * Aᵀ = (A.pinv * A)ᵀ * Aᵀ := by rw [hsymm]
      _ = (A * (A.pinv * A))ᵀ := (Matrix.transpose_mul A (A.pinv * A)).symm
      _ = (A * A.pinv * A)ᵀ := by rw [Matrix.mul_assoc]
      _ = Aᵀ := by rw [Matrix.mul_pinv_mul_self]
  apply WithLp.ofLp_injective 2
  change A.pinv *ᵥ (A *ᵥ (Aᵀ *ᵥ u.ofLp)) = Aᵀ *ᵥ u.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

/-- Any `x ∈ LinearMap.range Aᵀ.toEuclideanLin` solving `A.toEuclideanLin x = b` equals
`minNormSol A b`. -/
theorem eq_minNormSol_of_toEuclideanLin_eq_of_mem_range_transpose {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hAx : A.toEuclideanLin x = b)
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) : x = minNormSol A b := by
  rw [minNormSol_def, ← hAx, pinv_toEuclideanLin_toEuclideanLin_of_mem_range_transpose hx]

/-- For a nonzero consistent right-hand side `b`, `minNormSol A b` is nonzero. -/
theorem minNormSol_ne_zero_of_consistent {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hb0 : b ≠ 0) : minNormSol A b ≠ 0 := fun h0 ↦
  hb0 (by simpa [h0] using (toEuclideanLin_minNormSol_of_consistent hb).symm)

omit [DecidableEq m] in
/-- Relative residual norm (RRN) `‖b - A x‖₂ / ‖b‖₂` of an approximate solution `x`. -/
noncomputable def relResidualNorm (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ℝ := ‖A.linearResidual b x‖ / ‖b‖
omit [DecidableEq m] in
/-- Definitional expansion of `relResidualNorm`. -/
theorem relResidualNorm_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    relResidualNorm A b x = ‖A.linearResidual b x‖ / ‖b‖ := rfl
omit [DecidableEq m] in
/-- `relResidualNorm` is unconditionally nonnegative. -/
theorem relResidualNorm_nonneg (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : 0 ≤ relResidualNorm A b x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
omit [DecidableEq m] in
/-- At an exact solution `b = A.toEuclideanLin x`, `relResidualNorm` vanishes. -/
@[simp, grind =] theorem relResidualNorm_self (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    relResidualNorm A (A.toEuclideanLin x) x = 0 := by simp [relResidualNorm_def]

private lemma norm_toEuclideanLin_le_opNorm {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix p q ℝ) (v : EuclideanSpace ℝ q) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v; exact h

/-- For every nonzero consistent right-hand side `b ∈ LinearMap.range A.toEuclideanLin`,
`1 ≤ problemCondNumber A b`. -/
theorem problemCondNumber_ge_one {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hb0 : b ≠ 0) :
    1 ≤ problemCondNumber A b := by
  have hx_pos : 0 < ‖minNormSol A b‖ :=
    norm_pos_iff.mpr (minNormSol_ne_zero_of_consistent hb hb0)
  rw [problemCondNumber_def, one_le_div hx_pos, minNormSol_def]
  exact norm_toEuclideanLin_le_opNorm A.pinv b

/-- Forward-error perturbation bound on the row space: when `b ∈ LinearMap.range A.toEuclideanLin`
is nonzero and `x ∈ LinearMap.range Aᵀ.toEuclideanLin`,
`relError A b x ≤ problemCondNumber A b * relResidualNorm A b x`. -/
theorem relError_le_problemCondNumber_mul_relResidualNorm {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hb : b ∈ LinearMap.range A.toEuclideanLin) (hb0 : b ≠ 0)
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    relError A b x ≤ problemCondNumber A b * relResidualNorm A b x := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hxstar_pos : 0 < ‖minNormSol A b‖ :=
    norm_pos_iff.mpr (minNormSol_ne_zero_of_consistent hb hb0)
  have hmem : x - minNormSol A b ∈ LinearMap.range Aᵀ.toEuclideanLin :=
    Submodule.sub_mem _ hx (minNormSol_mem_range_transpose A b)
  have herr_eq : x - minNormSol A b = -A.pinv.toEuclideanLin (A.linearResidual b x) := by
    calc x - minNormSol A b
        = A.pinv.toEuclideanLin (A.toEuclideanLin (x - minNormSol A b)) :=
          (pinv_toEuclideanLin_toEuclideanLin_of_mem_range_transpose hmem).symm
      _ = A.pinv.toEuclideanLin (A.toEuclideanLin x - b) := by
          rw [map_sub, toEuclideanLin_minNormSol_of_consistent hb]
      _ = -A.pinv.toEuclideanLin (A.linearResidual b x) := by
          rw [A.linearResidual_def, ← map_neg, neg_sub]
  have hnorm_err : ‖x - minNormSol A b‖ ≤ ‖A.pinv‖ * ‖A.linearResidual b x‖ := by
    rw [herr_eq, norm_neg]; exact norm_toEuclideanLin_le_opNorm A.pinv (A.linearResidual b x)
  rw [relError_def, problemCondNumber_def, relResidualNorm_def]
  calc ‖x - minNormSol A b‖ / ‖minNormSol A b‖
      ≤ (‖A.pinv‖ * ‖A.linearResidual b x‖) / ‖minNormSol A b‖ :=
        div_le_div_of_nonneg_right hnorm_err hxstar_pos.le
    _ = (‖A.pinv‖ * ‖b‖ / ‖minNormSol A b‖) * (‖A.linearResidual b x‖ / ‖b‖) := by
        field_simp [hb_pos.ne', hxstar_pos.ne']

end MinNormAndDiagnostics

/-! ### 2. Classical Kaczmarz & Unregularized Block-Kaczmarz Sign Audit and Projections -/

section SingleRowKaczmarzAudit

variable {m n : Type*} [Fintype n]

/-- Single-row Kaczmarz formula with the literal minus sign
`x - ((b_i - ⟨A_{(i)}, x⟩) / ‖A_{(i)}‖²) A_{(i)}`. -/
noncomputable def kaczmarzLiteralStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x - ((b.ofLp i - ⟪rowVec A i, x⟫_ℝ) / ‖rowVec A i‖ ^ 2) • rowVec A i
/-- Definitional expansion of `kaczmarzLiteralStep`. -/
theorem kaczmarzLiteralStep_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) :
    kaczmarzLiteralStep A b i x =
      x - ((b.ofLp i - ⟪rowVec A i, x⟫_ℝ) / ‖rowVec A i‖ ^ 2) • rowVec A i := rfl

/-- Single-row orthogonal-projection Kaczmarz step
`x + ((b_i - ⟨A_{(i)}, x⟩) / ‖A_{(i)}‖²) A_{(i)}`. -/
noncomputable def kaczmarzProjStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + ((b.ofLp i - ⟪rowVec A i, x⟫_ℝ) / ‖rowVec A i‖ ^ 2) • rowVec A i
/-- Definitional expansion of `kaczmarzProjStep`. -/
theorem kaczmarzProjStep_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) :
    kaczmarzProjStep A b i x =
      x + ((b.ofLp i - ⟪rowVec A i, x⟫_ℝ) / ‖rowVec A i‖ ^ 2) • rowVec A i := rfl

/-- Coordinatewise agreement between `kaczmarzProjStep` and `Matrix.kaczmarzStep`. -/
@[simp, grind =] theorem ofLp_kaczmarzProjStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) :
    (kaczmarzProjStep A b i x).ofLp = Matrix.kaczmarzStep (A i) (b.ofLp i) x.ofLp := by
  have hinner : ⟪rowVec A i, x⟫_ℝ = A i ⬝ᵥ x.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [kaczmarzProjStep_def, Matrix.kaczmarzStep_def, hinner, norm_rowVec_sq_eq_dotProduct]
  ext j
  change x.ofLp j + ((b.ofLp i - A i ⬝ᵥ x.ofLp) / (A i ⬝ᵥ A i)) * A i j =
    x.ofLp j - ((A i ⬝ᵥ x.ofLp - b.ofLp i) / (A i ⬝ᵥ A i)) * A i j
  ring

/-- `WithLp.toLp` bridge from `kaczmarzProjStep` to `Matrix.kaczmarzStep`. -/
theorem kaczmarzProjStep_eq_toLp_kaczmarzStep (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (i : m)
    (x : EuclideanSpace ℝ n) :
    kaczmarzProjStep A b i x = WithLp.toLp 2 (Matrix.kaczmarzStep (A i) (b.ofLp i) x.ofLp) :=
  WithLp.ofLp_injective 2 (ofLp_kaczmarzProjStep A b i x)

/-- Hyperplane feasibility: when `rowVec A i ≠ 0`, `kaczmarzProjStep A b i x` satisfies
`⟪rowVec A i, kaczmarzProjStep A b i x⟫_ℝ = b.ofLp i`. -/
theorem inner_rowVec_kaczmarzProjStep {A : Matrix m n ℝ} (b : EuclideanSpace ℝ m) {i : m}
    (ha : rowVec A i ≠ 0) (x : EuclideanSpace ℝ n) :
    ⟪rowVec A i, kaczmarzProjStep A b i x⟫_ℝ = b.ofLp i := by
  have hnorm : ‖rowVec A i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [kaczmarzProjStep_def, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm, add_sub_cancel]

/-- Pythagorean distance splitting onto `{z | ⟪rowVec A i, z⟫_ℝ = b.ofLp i}` for
`kaczmarzProjStep`. -/
theorem norm_sub_sq_eq_kaczmarzProjStep {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {i : m}
    (ha : rowVec A i ≠ 0) (x : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n}
    (hz : ⟪rowVec A i, z⟫_ℝ = b.ofLp i) :
    let y := kaczmarzProjStep A b i x
    ‖z - x‖ ^ 2 = ‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 := by
  intro y
  have horth_row : ⟪rowVec A i, z - y⟫_ℝ = 0 := by
    rw [inner_sub_right, hz, inner_rowVec_kaczmarzProjStep b ha x, sub_self]
  have hy_sub : y - x = ((b.ofLp i - ⟪rowVec A i, x⟫_ℝ) / ‖rowVec A i‖ ^ 2) • rowVec A i := by
    simp [y, kaczmarzProjStep_def]
  have horth : ⟪y - x, z - y⟫_ℝ = 0 := by
    rw [hy_sub, inner_smul_left, RCLike.conj_to_real, horth_row, mul_zero]
  rw [show z - x = (y - x) + (z - y) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- `kaczmarzProjStep A b i x` is the Euclidean orthogonal projection of `x` onto
`{z : EuclideanSpace ℝ n | ⟪rowVec A i, z⟫_ℝ = b.ofLp i}`. -/
theorem isLeast_norm_sub_kaczmarzProjStep {A : Matrix m n ℝ} (b : EuclideanSpace ℝ m) {i : m}
    (ha : rowVec A i ≠ 0) (x : EuclideanSpace ℝ n) :
    IsLeast ((fun z : EuclideanSpace ℝ n ↦ ‖z - x‖) '' {z | ⟪rowVec A i, z⟫_ℝ = b.ofLp i})
      ‖kaczmarzProjStep A b i x - x‖ := by
  refine ⟨⟨kaczmarzProjStep A b i x, inner_rowVec_kaczmarzProjStep b ha x, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_kaczmarzProjStep ha x hz]; exact le_add_of_nonneg_right (sq_nonneg _)

end SingleRowKaczmarzAudit

/-- Concrete `Fin 2` counterexample showing that on a consistent nonsingular system with nonzero
rows (`A = 1`, `b = (1, 1)`, `x = 0`), `kaczmarzLiteralStep` misses `{z | ⟪rowVec A 0, z⟫ = b₀}`. -/
theorem not_hyperplane_kaczmarzLiteralStep_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := 0
    b ∈ LinearMap.range A.toEuclideanLin ∧
      (∀ i : Fin 2, rowVec A i ≠ 0) ∧
      ⟪rowVec A 0, kaczmarzLiteralStep A b 0 x⟫_ℝ ≠ b.ofLp 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have h1 : A.toEuclideanLin b = b := WithLp.ofLp_injective 2 <| by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ b.ofLp = b.ofLp; exact Matrix.one_mulVec b.ofLp
  refine ⟨⟨b, h1⟩, fun i h0 ↦ ?_, ?_⟩
  · have hi := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) i
    simp at hi
  · have hrow0 : ‖rowVec A 0‖ ^ 2 = 1 := by
      rw [norm_rowVec_sq_eq_dotProduct]; simp [A, dotProduct, Fin.sum_univ_two]
    rw [kaczmarzLiteralStep_def, inner_sub_right, inner_zero_right, sub_zero, inner_smul_right,
      real_inner_self_eq_norm_sq, hrow0]
    norm_num [b]

section BlockKaczmarzAudit

variable {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Unregularized block-Kaczmarz formula with the literal sign `x + B⁺ (B x - b_B)`. -/
noncomputable def blockKaczmarzLiteralStep (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n := by
  classical exact x + B.pinv.toEuclideanLin (B.toEuclideanLin x - b_B)

/-- Definitional formula for `blockKaczmarzLiteralStep`. -/
theorem blockKaczmarzLiteralStep_def (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) :
    blockKaczmarzLiteralStep B b_B x = x + B.pinv.toEuclideanLin (B.toEuclideanLin x - b_B) := by
  unfold blockKaczmarzLiteralStep; congr 2

/-- Unregularized block-Kaczmarz orthogonal-projection step `x + B⁺ (b_B - B x)`. -/
noncomputable def blockKaczmarzProjStep (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + B.pinv.toEuclideanLin (b_B - B.toEuclideanLin x)
/-- Definitional expansion of `blockKaczmarzProjStep`. -/
theorem blockKaczmarzProjStep_def (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) :
    blockKaczmarzProjStep B b_B x = x + B.pinv.toEuclideanLin (b_B - B.toEuclideanLin x) := rfl
/-- On a zero block matrix, `blockKaczmarzProjStep` leaves `x` fixed. -/
@[simp, grind =] theorem blockKaczmarzProjStep_zero_block (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) : blockKaczmarzProjStep (0 : Matrix r n ℝ) b_B x = x := by
  simp [blockKaczmarzProjStep_def]
/-- Any feasible point `B.toEuclideanLin x = b_B` is fixed by `blockKaczmarzProjStep`. -/
theorem blockKaczmarzProjStep_of_toEuclideanLin_eq {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    {x : EuclideanSpace ℝ n} (hx : B.toEuclideanLin x = b_B) :
    blockKaczmarzProjStep B b_B x = x := by simp [blockKaczmarzProjStep_def, hx]

/-- Exact block feasibility: whenever `b_B ∈ LinearMap.range B.toEuclideanLin`,
`y = blockKaczmarzProjStep B b_B x` satisfies `B.toEuclideanLin y = b_B`. -/
theorem toEuclideanLin_blockKaczmarzProjStep {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    (hb : b_B ∈ LinearMap.range B.toEuclideanLin) (x : EuclideanSpace ℝ n) :
    B.toEuclideanLin (blockKaczmarzProjStep B b_B x) = b_B := by
  have hdiff : b_B - B.toEuclideanLin x ∈ LinearMap.range B.toEuclideanLin :=
    Submodule.sub_mem _ hb ⟨x, rfl⟩
  rw [blockKaczmarzProjStep_def, map_add, ← minNormSol_def,
    toEuclideanLin_minNormSol_of_consistent hdiff, add_sub_cancel]

/-- The step `blockKaczmarzProjStep B b_B x - x` lies in `LinearMap.range Bᵀ.toEuclideanLin`. -/
theorem blockKaczmarzProjStep_sub_mem_range_transpose (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r)
    (x : EuclideanSpace ℝ n) :
    blockKaczmarzProjStep B b_B x - x ∈ LinearMap.range Bᵀ.toEuclideanLin := by
  rw [blockKaczmarzProjStep_def, add_sub_cancel_left, ← minNormSol_def]
  exact minNormSol_mem_range_transpose B (b_B - B.toEuclideanLin x)

/-- Error propagation `(1 - B⁺ B) (x - z)` for `blockKaczmarzProjStep` when `B z = b_B`. -/
theorem blockKaczmarzProjStep_sub_eq_one_sub_pinv_mul {B : Matrix r n ℝ}
    {b_B : EuclideanSpace ℝ r} (x : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n}
    (hz : B.toEuclideanLin z = b_B) :
    blockKaczmarzProjStep B b_B x - z = (1 - B.pinv * B).toEuclideanLin (x - z) := by
  rw [blockKaczmarzProjStep_def, ← hz, ← map_sub, show z - x = -(x - z) by abel, map_neg, map_neg]
  apply WithLp.ofLp_injective 2
  ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]; ring

/-- Pythagorean distance splitting onto `{z | B.toEuclideanLin z = b_B}` around
`y = blockKaczmarzProjStep B b_B x`. -/
theorem norm_sub_sq_eq_blockKaczmarzProjStep {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    (x : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : B.toEuclideanLin z = b_B) :
    let y := blockKaczmarzProjStep B b_B x
    ‖z - x‖ ^ 2 = ‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 := by
  intro y
  have hy_mem : y - x ∈ (LinearMap.ker B.toEuclideanLin)ᗮ := by
    rw [← range_transpose_eq_ker_orthogonal]
    exact blockKaczmarzProjStep_sub_mem_range_transpose B b_B x
  have hz_ker : z - y ∈ LinearMap.ker B.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hz, toEuclideanLin_blockKaczmarzProjStep ⟨z, hz⟩ x, sub_self]
  have horth : ⟪y - x, z - y⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hy_mem (z - y) hz_ker
  rw [show z - x = (y - x) + (z - y) by abel, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]

/-- `blockKaczmarzProjStep B b_B x` is the Euclidean orthogonal projection of `x` onto
`{z : EuclideanSpace ℝ n | B.toEuclideanLin z = b_B}`. -/
theorem isLeast_norm_sub_blockKaczmarzProjStep {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r}
    (hb : b_B ∈ LinearMap.range B.toEuclideanLin) (x : EuclideanSpace ℝ n) :
    IsLeast ((fun z : EuclideanSpace ℝ n ↦ ‖z - x‖) '' {z | B.toEuclideanLin z = b_B})
      ‖blockKaczmarzProjStep B b_B x - x‖ := by
  refine ⟨⟨blockKaczmarzProjStep B b_B x, toEuclideanLin_blockKaczmarzProjStep hb x, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_blockKaczmarzProjStep x hz]; exact le_add_of_nonneg_right (sq_nonneg _)

end BlockKaczmarzAudit

/-- Concrete `Fin 2` counterexample showing that on a consistent nonsingular block (`B = 1`,
`b_B = (1, 1)`, `x = 0`), `blockKaczmarzLiteralStep` fails to satisfy `B y = b_B`. -/
theorem not_constraint_blockKaczmarzLiteralStep_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b_B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let x : EuclideanSpace ℝ (Fin 2) := 0
    b_B ∈ LinearMap.range B.toEuclideanLin ∧
      IsUnit B ∧
      B.toEuclideanLin (blockKaczmarzLiteralStep B b_B x) ≠ b_B := by
  dsimp only
  let b_B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have h1 (v : EuclideanSpace ℝ (Fin 2)) : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
    WithLp.ofLp_injective 2 <| by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v.ofLp = v.ofLp; exact Matrix.one_mulVec v.ofLp
  refine ⟨⟨b_B, h1 b_B⟩, isUnit_one, fun h ↦ ?_⟩
  rw [blockKaczmarzLiteralStep_def, map_zero, zero_sub, zero_add, Matrix.pinv_one, h1 (-b_B),
    h1 (-b_B)] at h
  have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) 0
  norm_num [b_B] at h0

/-! ### 3. Row Subvectors, Contiguous Block Partition, Centroid Cosines, and Orthogonality Law -/

section RowSelectAndSubvec

/-- Row-selection matrix $I_S = I_{:,S}^T \in M_{\ell \times m}(\mathbb{R})$ associated to
`ι : ℓ ↪ m`. -/
def rowSelectMatrix (m : Type*) [DecidableEq m] {ℓ : Type*} (ι : ℓ ↪ m) : Matrix ℓ m ℝ :=
  (Matrix.colSelectMatrix m ι)ᵀ
/-- Definitional expansion of `rowSelectMatrix`. -/
theorem rowSelectMatrix_def (m : Type*) [DecidableEq m] {ℓ : Type*} (ι : ℓ ↪ m) :
    rowSelectMatrix m ι = (Matrix.colSelectMatrix m ι)ᵀ := rfl
/-- Entrywise formula for `rowSelectMatrix m ι`. -/
@[simp, grind =] theorem rowSelectMatrix_apply (m : Type*) [DecidableEq m] {ℓ : Type*}
    (ι : ℓ ↪ m) (j : ℓ) (i : m) : rowSelectMatrix m ι j i = if i = ι j then 1 else 0 := by
  rw [rowSelectMatrix_def, Matrix.transpose_apply, Matrix.colSelectMatrix_apply]
/-- Transposing `rowSelectMatrix m ι` recovers `Matrix.colSelectMatrix m ι`. -/
@[simp, grind =] theorem transpose_rowSelectMatrix (m : Type*) [DecidableEq m] {ℓ : Type*}
    (ι : ℓ ↪ m) : (rowSelectMatrix m ι)ᵀ = Matrix.colSelectMatrix m ι := by
  rw [rowSelectMatrix_def, Matrix.transpose_transpose]
/-- Rows of `rowSelectMatrix m ι` are orthonormal:
`rowSelectMatrix m ι * (rowSelectMatrix m ι)ᵀ = 1`. -/
theorem rowSelectMatrix_mul_transpose {m ℓ : Type*} [Fintype m] [DecidableEq m]
    [DecidableEq ℓ] (ι : ℓ ↪ m) : rowSelectMatrix m ι * (rowSelectMatrix m ι)ᵀ = 1 := by
  rw [rowSelectMatrix_def, Matrix.transpose_transpose, Matrix.transpose_colSelectMatrix_mul_self]
/-- `(rowSelectMatrix m ι)ᵀ * rowSelectMatrix m ι` equals `Matrix.rowBlockProj m (univ.map ι)`. -/
theorem transpose_mul_rowSelectMatrix {m ℓ : Type*} [DecidableEq m] [Fintype ℓ]
    (ι : ℓ ↪ m) :
    (rowSelectMatrix m ι)ᵀ * rowSelectMatrix m ι = Matrix.rowBlockProj m (Finset.univ.map ι) := by
  rw [rowSelectMatrix_def, Matrix.transpose_transpose, Matrix.colSelectMatrix_mul_transpose]
/-- Left-multiplying `A` by `rowSelectMatrix m ι` extracts `A.rowSubmatrix ι`. -/
@[simp, grind =] theorem rowSelectMatrix_mul_eq_rowSubmatrix {m n ℓ : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) (ι : ℓ ↪ m) :
    rowSelectMatrix m ι * A = A.rowSubmatrix ι := by
  rw [rowSelectMatrix_def, Matrix.transpose_colSelectMatrix_mul]

/-- Subvector $b_S = I_S b \in \mathbb{R}^\ell$ extracted from `b` along `ι : ℓ ↪ m`. -/
noncomputable def rowSubvec {m ℓ : Type*} [Fintype m] [DecidableEq m] (b : EuclideanSpace ℝ m)
    (ι : ℓ ↪ m) : EuclideanSpace ℝ ℓ := (rowSelectMatrix m ι).toEuclideanLin b
/-- Definitional expansion of `rowSubvec`. -/
theorem rowSubvec_def {m ℓ : Type*} [Fintype m] [DecidableEq m] (b : EuclideanSpace ℝ m)
    (ι : ℓ ↪ m) : rowSubvec b ι = (rowSelectMatrix m ι).toEuclideanLin b := rfl
/-- Coordinate `j` of `rowSubvec b ι` equals `b.ofLp (ι j)`. -/
@[simp, grind =] theorem rowSubvec_apply {m ℓ : Type*} [Fintype m] [DecidableEq m]
    (b : EuclideanSpace ℝ m) (ι : ℓ ↪ m) (j : ℓ) : (rowSubvec b ι).ofLp j = b.ofLp (ι j) := by
  simp [rowSubvec_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Extracting a subvector from `0` yields `0`. -/
@[simp, grind =] theorem rowSubvec_zero {m ℓ : Type*} [Fintype m] [DecidableEq m] (ι : ℓ ↪ m) :
    rowSubvec (0 : EuclideanSpace ℝ m) ι = 0 := by simp [rowSubvec_def]
/-- `rowSubvec` commutes with vector subtraction. -/
theorem rowSubvec_sub {m ℓ : Type*} [Fintype m] [DecidableEq m] (b₁ b₂ : EuclideanSpace ℝ m)
    (ι : ℓ ↪ m) : rowSubvec (b₁ - b₂) ι = rowSubvec b₁ ι - rowSubvec b₂ ι :=
  map_sub (rowSelectMatrix m ι).toEuclideanLin b₁ b₂

/-- Applying `(A.rowSubmatrix ι).toEuclideanLin` extracts `rowSubvec (A.toEuclideanLin x) ι`. -/
@[simp, grind =] theorem toEuclideanLin_rowSubmatrix {m n ℓ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (ι : ℓ ↪ m) (x : EuclideanSpace ℝ n) :
    (A.rowSubmatrix ι).toEuclideanLin x = rowSubvec (A.toEuclideanLin x) ι := by
  rw [← rowSelectMatrix_mul_eq_rowSubmatrix, rowSubvec_def]
  exact WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])

/-- Restricting the full residual `A.linearResidual b x` along `ι` yields the block residual. -/
theorem rowSubvec_linearResidual {m n ℓ : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n)
    (ι : ℓ ↪ m) :
    rowSubvec (A.linearResidual b x) ι = (A.rowSubmatrix ι).linearResidual (rowSubvec b ι) x := by
  rw [A.linearResidual_def, (A.rowSubmatrix ι).linearResidual_def, rowSubvec_sub,
    toEuclideanLin_rowSubmatrix]

/-- Squared Euclidean norm of `rowSubvec b ι` as `∑ j, (b.ofLp (ι j)) ^ 2`. -/
theorem norm_rowSubvec_sq {m ℓ : Type*} [Fintype m] [DecidableEq m] [Fintype ℓ]
    (b : EuclideanSpace ℝ m) (ι : ℓ ↪ m) :
    ‖rowSubvec b ι‖ ^ 2 = ∑ j : ℓ, (b.ofLp (ι j)) ^ 2 := by
  rw [rowSubvec_def, rowSelectMatrix_def]
  exact Matrix.norm_transpose_colSelectMatrix_toEuclideanLin_sq ι b

end RowSelectAndSubvec

section ContiguousPartition

/-- The `t`-th contiguous sequential block of `Fin m` in a uniform `k`-block partition:
`{i : Fin m | t.1 * m / k ≤ i.1 ∧ i.1 < (t.1 + 1) * m / k}`. -/
def contiguousBlockFinset (m k : ℕ) (t : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ t.val * m / k ≤ i.val ∧ i.val < (t.val + 1) * m / k
/-- Definitional expansion of `contiguousBlockFinset`. -/
theorem contiguousBlockFinset_def (m k : ℕ) (t : Fin k) :
    contiguousBlockFinset m k t =
      Finset.univ.filter fun i : Fin m ↦ t.val * m / k ≤ i.val ∧ i.val < (t.val + 1) * m / k :=
  rfl
/-- Membership characterization for `contiguousBlockFinset m k t`. -/
@[simp, grind =] theorem mem_contiguousBlockFinset_iff {m k : ℕ} {t : Fin k} {i : Fin m} :
    i ∈ contiguousBlockFinset m k t ↔
      t.val * m / k ≤ i.val ∧ i.val < (t.val + 1) * m / k := by simp [contiguousBlockFinset_def]

/-- Subtype embedding `{i : Fin m // i ∈ contiguousBlockFinset m k t} ↪ Fin m` of block `t`. -/
def contiguousBlockEmbed (m k : ℕ) (t : Fin k) :
    {i : Fin m // i ∈ contiguousBlockFinset m k t} ↪ Fin m := Function.Embedding.subtype _
/-- Definitional expansion of `contiguousBlockEmbed`. -/
theorem contiguousBlockEmbed_def (m k : ℕ) (t : Fin k) :
    contiguousBlockEmbed m k t = Function.Embedding.subtype _ := rfl
/-- Evaluation of `contiguousBlockEmbed m k t` returns the underlying row index in `Fin m`. -/
@[simp, grind =] theorem contiguousBlockEmbed_apply (m k : ℕ) (t : Fin k)
    (j : {i : Fin m // i ∈ contiguousBlockFinset m k t}) :
    contiguousBlockEmbed m k t j = j.val := rfl

/-- Distinct block indices produce pairwise disjoint contiguous row blocks. -/
theorem disjoint_contiguousBlockFinset {m k : ℕ} {t₁ t₂ : Fin k} (hne : t₁ ≠ t₂) :
    Disjoint (contiguousBlockFinset m k t₁) (contiguousBlockFinset m k t₂) := by
  rw [Finset.disjoint_left]; intro i h₁ h₂
  rw [mem_contiguousBlockFinset_iff] at h₁ h₂
  rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
  · have hbound : (t₁.val + 1) * m / k ≤ t₂.val * m / k :=
      Nat.div_le_div_right (c := k) (Nat.mul_le_mul_right m (Nat.add_one_le_iff.mpr hlt))
    omega
  · exact hne (Fin.ext heq)
  · have hbound : (t₂.val + 1) * m / k ≤ t₁.val * m / k :=
      Nat.div_le_div_right (c := k) (Nat.mul_le_mul_right m (Nat.add_one_le_iff.mpr hgt))
    omega

private lemma div_le_iff_lt_succ_mul {x i k : ℕ} (hk : 0 < k) :
    x / k ≤ i ↔ x < (i + 1) * k := by
  have hdiv := Nat.div_add_mod x k
  have hmod : x % k < k := Nat.mod_lt x hk
  refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · have hmul : k * (x / k) ≤ k * i := Nat.mul_le_mul_left k hle
    calc x = k * (x / k) + x % k := hdiv.symm
      _ < k * i + k := by omega
      _ = (i + 1) * k := by ring
  · by_contra! hgt
    have hmul : k * (i + 1) ≤ k * (x / k) := Nat.mul_le_mul_left k hgt
    have : (i + 1) * k ≤ x := calc
      (i + 1) * k = k * (i + 1) := by ring
      _ ≤ k * (x / k) + x % k := le_trans hmul (Nat.le_add_right _ _)
      _ = x := hdiv
    omega

/-- For `0 < k`, every row index `i : Fin m` belongs to a unique block `t : Fin k`. -/
theorem existsUnique_mem_contiguousBlockFinset {m k : ℕ} (hk : 0 < k) (i : Fin m) :
    ∃! t : Fin k, i ∈ contiguousBlockFinset m k t := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let N : ℕ := (i.val + 1) * k - 1
  have hN_succ : N + 1 = (i.val + 1) * k := by
    have hpos : 1 ≤ (i.val + 1) * k := Nat.mul_pos (Nat.add_pos_right i.val zero_lt_one) hk
    omega
  have hN_lt : N < k * m := by
    have hle : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k i.isLt
    rw [Nat.mul_comm m k] at hle; omega
  let t₀ : Fin k := ⟨N / m, (Nat.div_lt_iff_lt_mul hm).mpr hN_lt⟩
  have ht₀_mem : i ∈ contiguousBlockFinset m k t₀ := by
    rw [mem_contiguousBlockFinset_iff]
    change (N / m) * m / k ≤ i.val ∧ i.val < (N / m + 1) * m / k
    refine ⟨(div_le_iff_lt_succ_mul hk).mpr ?_, ?_⟩
    · have := Nat.div_mul_le_self N m; omega
    · by_contra! hle
      have hlt := (div_le_iff_lt_succ_mul hk).mp hle
      have hdiv := Nat.div_add_mod N m
      have hmod : N % m < m := Nat.mod_lt N hm
      have hupper : N + 1 ≤ (N / m + 1) * m := calc
        N + 1 ≤ m * (N / m) + m := by omega
        _ = (N / m + 1) * m := by ring
      omega
  refine ⟨t₀, ht₀_mem, fun t ht ↦ ?_⟩
  by_contra hne; exact Finset.disjoint_left.mp (disjoint_contiguousBlockFinset hne) ht ht₀_mem

/-- Exact cardinality of `contiguousBlockFinset m k t`: `(t.1 + 1) * m / k - t.1 * m / k`. -/
theorem card_contiguousBlockFinset (m k : ℕ) (t : Fin k) :
    (contiguousBlockFinset m k t).card = (t.val + 1) * m / k - t.val * m / k := by
  have hk : 0 < k := Nat.zero_lt_of_lt t.isLt
  have hub : (t.val + 1) * m / k ≤ m := calc
    (t.val + 1) * m / k ≤ (k * m) / k := Nat.div_le_div_right (Nat.mul_le_mul_right m t.isLt)
    _ = m := Nat.mul_div_right m hk
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun (i : Fin m) _ ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr (mem_contiguousBlockFinset_iff.mp hi))
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_
  rw [Finset.mem_Ico] at hx
  exact ⟨⟨x, lt_of_lt_of_le hx.2 hub⟩, mem_contiguousBlockFinset_iff.mpr hx, rfl⟩

/-- When `0 < k` and `k ≤ m`, every contiguous block `contiguousBlockFinset m k t` is nonempty. -/
theorem nonempty_contiguousBlockFinset {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (t : Fin k) :
    (contiguousBlockFinset m k t).Nonempty := by
  rw [← Finset.card_pos, card_contiguousBlockFinset]
  have hlt : t.val * m / k < (t.val + 1) * m / k := calc
    t.val * m / k < t.val * m / k + 1 := Nat.lt_succ_self _
    _ = (t.val * m + k) / k := (Nat.add_div_right (t.val * m) hk).symm
    _ ≤ (t.val + 1) * m / k :=
        Nat.div_le_div_right (by rw [add_one_mul]; exact Nat.add_le_add_left hkm _)
  omega

end ContiguousPartition

section CentroidsAndOrthogonalityLaw

/-- Centroid vector $\bar{A}_\iota = \sum_j A_{(\iota(j))} \in \mathbb{R}^n$ of a row block `ι`. -/
noncomputable def blockCentroid {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (ι : r ↪ m) :
    EuclideanSpace ℝ n := ∑ j : r, rowVec A (ι j)
/-- Definitional expansion of `blockCentroid`. -/
theorem blockCentroid_def {m n r : Type*} [Fintype r] (A : Matrix m n ℝ) (ι : r ↪ m) :
    blockCentroid A ι = ∑ j : r, rowVec A (ι j) := rfl
/-- Coordinate `l` of `blockCentroid A ι` equals `∑ j : r, A (ι j) l`. -/
@[simp, grind =] theorem blockCentroid_apply {m n r : Type*} [Fintype r] (A : Matrix m n ℝ)
    (ι : r ↪ m) (l : n) : (blockCentroid A ι).ofLp l = ∑ j : r, A (ι j) l := by
  simp [blockCentroid_def]
/-- The block centroid of the zero matrix is zero. -/
@[simp, grind =] theorem blockCentroid_zero {m n r : Type*} [Fintype r] (ι : r ↪ m) :
    blockCentroid (0 : Matrix m n ℝ) ι = 0 := by simp [blockCentroid_def]
/-- Every block centroid `blockCentroid A ι` lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem blockCentroid_mem_range_transpose {m n r : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    (A : Matrix m n ℝ) (ι : r ↪ m) : blockCentroid A ι ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [blockCentroid_def]; exact Submodule.sum_mem _ fun j _ ↦ rowVec_mem_range_transpose A (ι j)

section CosineMatrix

variable {m n τ : Type*} [Fintype n] {r : τ → Type*} [∀ t, Fintype (r t)]

/-- Effective block cosine matrix $C \in M_{\tau \times \tau}(\mathbb{R})$ with `(i, j)` entry
`|⟪blockCentroid A (ι i), blockCentroid A (ι j)⟫_ℝ|` divided by the product of centroid norms. -/
noncomputable def blockCosineMatrix (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) : Matrix τ τ ℝ :=
  Matrix.of fun i j ↦
    |⟪blockCentroid A (ι i), blockCentroid A (ι j)⟫_ℝ| /
      (‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι j)‖)
/-- Definitional expansion of `blockCosineMatrix`. -/
theorem blockCosineMatrix_def (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    blockCosineMatrix A ι = Matrix.of fun i j ↦
      |⟪blockCentroid A (ι i), blockCentroid A (ι j)⟫_ℝ| /
        (‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι j)‖) := rfl
/-- Entrywise formula for `blockCosineMatrix A ι`. -/
@[simp, grind =] theorem blockCosineMatrix_apply (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (i j : τ) :
    blockCosineMatrix A ι i j =
      |⟪blockCentroid A (ι i), blockCentroid A (ι j)⟫_ℝ| /
        (‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι j)‖) := rfl
/-- `blockCosineMatrix A ι` is symmetric (`Cᵀ = C`). -/
theorem isSymm_blockCosineMatrix (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    (blockCosineMatrix A ι).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, real_inner_comm, mul_comm]
/-- Every entry of `blockCosineMatrix A ι` is nonnegative. -/
theorem blockCosineMatrix_nonneg (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (i j : τ) :
    0 ≤ blockCosineMatrix A ι i j :=
  div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
/-- Every entry of `blockCosineMatrix A ι` is bounded above by `1`. -/
theorem blockCosineMatrix_le_one (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (i j : τ) :
    blockCosineMatrix A ι i j ≤ 1 := by
  rw [blockCosineMatrix_apply]
  by_cases h : ‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι j)‖ = 0
  · simp [h]
  · have hpos : 0 < ‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι j)‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h)
    exact (div_le_one hpos).mpr (abs_real_inner_le_norm _ _)
/-- For any block `i` with nonzero centroid, the diagonal cosine entry equals `1`. -/
theorem blockCosineMatrix_diag_of_ne_zero (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) {i : τ}
    (hi : blockCentroid A (ι i) ≠ 0) : blockCosineMatrix A ι i i = 1 := by
  have hnorm : ‖blockCentroid A (ι i)‖ * ‖blockCentroid A (ι i)‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hi)
  rw [blockCosineMatrix_apply, real_inner_self_eq_norm_sq, sq,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), div_self hnorm]

end CosineMatrix

section OrthogonalityWeights

variable {m n τ : Type*} [Fintype n] [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]

/-- Unnormalized effective-orthogonality weight
$\bar{\mathcal{P}}_t = \exp(-|\tau| \sum_s C(t, s) / 2)$ for block `t : τ`. -/
noncomputable def orthogonalityUnnormWeight (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) : ℝ :=
  Real.exp (-(Fintype.card τ : ℝ) * (∑ s : τ, blockCosineMatrix A ι t s) / 2)
/-- Definitional expansion of `orthogonalityUnnormWeight`. -/
theorem orthogonalityUnnormWeight_def (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    orthogonalityUnnormWeight A ι t =
      Real.exp (-(Fintype.card τ : ℝ) * (∑ s : τ, blockCosineMatrix A ι t s) / 2) := rfl
/-- `orthogonalityUnnormWeight A ι t` is unconditionally strictly positive. -/
theorem orthogonalityUnnormWeight_pos (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    0 < orthogonalityUnnormWeight A ι t := Real.exp_pos _
/-- On `[Nonempty τ]`, `∑ s, orthogonalityUnnormWeight A ι s` is strictly positive. -/
theorem sum_orthogonalityUnnormWeight_pos [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    0 < ∑ s : τ, orthogonalityUnnormWeight A ι s :=
  Finset.sum_pos (fun s _ ↦ orthogonalityUnnormWeight_pos A ι s) Finset.univ_nonempty

/-- Normalized effective-orthogonality probability weight
$\mathcal{P}_t = \bar{\mathcal{P}}_t / \sum_s \bar{\mathcal{P}}_s$. -/
noncomputable def orthogonalityWeight (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) : ℝ :=
  orthogonalityUnnormWeight A ι t / ∑ s : τ, orthogonalityUnnormWeight A ι s
/-- Definitional expansion of `orthogonalityWeight`. -/
theorem orthogonalityWeight_def (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    orthogonalityWeight A ι t =
      orthogonalityUnnormWeight A ι t / ∑ s : τ, orthogonalityUnnormWeight A ι s := rfl
/-- On `[Nonempty τ]`, every normalized weight `orthogonalityWeight A ι t` is strictly positive. -/
theorem orthogonalityWeight_pos [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    0 < orthogonalityWeight A ι t :=
  div_pos (orthogonalityUnnormWeight_pos A ι t) (sum_orthogonalityUnnormWeight_pos A ι)
/-- Every normalized weight `orthogonalityWeight A ι t` is nonnegative. -/
theorem orthogonalityWeight_nonneg (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    0 ≤ orthogonalityWeight A ι t :=
  div_nonneg (orthogonalityUnnormWeight_pos A ι t).le
    (Finset.sum_nonneg fun s _ ↦ (orthogonalityUnnormWeight_pos A ι s).le)
/-- On `[Nonempty τ]`, the normalized orthogonality weights sum to `1`. -/
theorem sum_orthogonalityWeight [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    ∑ t : τ, orthogonalityWeight A ι t = 1 := by
  simp_rw [orthogonalityWeight_def, ← Finset.sum_div]
  exact div_self (sum_orthogonalityUnnormWeight_pos A ι).ne'
/-- `ENNReal` partition-of-unity identity for `orthogonalityWeight A ι`. -/
theorem sum_ofReal_orthogonalityWeight [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    ∑ t : τ, ENNReal.ofReal (orthogonalityWeight A ι t) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ orthogonalityWeight_nonneg A ι t,
    sum_orthogonalityWeight A ι, ENNReal.ofReal_one]

/-- Discrete probability mass function `PMF τ` sampling blocks via `orthogonalityWeight A ι`. -/
noncomputable def orthogonalityPMF [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) : PMF τ :=
  PMF.ofFintype (fun t ↦ ENNReal.ofReal (orthogonalityWeight A ι t))
    (sum_ofReal_orthogonalityWeight A ι)
/-- Definitional expansion of `orthogonalityPMF`. -/
theorem orthogonalityPMF_def [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) :
    orthogonalityPMF A ι =
      PMF.ofFintype (fun t ↦ ENNReal.ofReal (orthogonalityWeight A ι t))
        (sum_ofReal_orthogonalityWeight A ι) := rfl
/-- Evaluation of `orthogonalityPMF A ι` at `t : τ`. -/
theorem orthogonalityPMF_apply [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    (t : τ) : orthogonalityPMF A ι t = ENNReal.ofReal (orthogonalityWeight A ι t) := by
  simp [orthogonalityPMF_def]
/-- Real probability mass `(orthogonalityPMF A ι t).toReal` equals `orthogonalityWeight A ι t`. -/
@[simp, grind =] theorem toReal_orthogonalityPMF [Nonempty τ] (A : Matrix m n ℝ)
    (ι : ∀ t, r t ↪ m) (t : τ) : (orthogonalityPMF A ι t).toReal = orthogonalityWeight A ι t := by
  rw [orthogonalityPMF_apply, ENNReal.toReal_ofReal (orthogonalityWeight_nonneg A ι t)]
/-- Every block `t : τ` has nonzero sampling probability under `orthogonalityPMF A ι`. -/
theorem orthogonalityPMF_ne_zero [Nonempty τ] (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m) (t : τ) :
    orthogonalityPMF A ι t ≠ 0 := by
  rw [orthogonalityPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (orthogonalityWeight_pos A ι t)).ne'
/-- `orthogonalityPMF A ι` has full support `Set.univ`. -/
@[simp, grind =] theorem support_orthogonalityPMF [Nonempty τ] (A : Matrix m n ℝ)
    (ι : ∀ t, r t ↪ m) : (orthogonalityPMF A ι).support = Set.univ := by
  ext t
  exact ⟨fun _ ↦ trivial, fun _ ↦ (PMF.mem_support_iff _ _).mpr (orthogonalityPMF_ne_zero A ι t)⟩

end OrthogonalityWeights

end CentroidsAndOrthogonalityLaw

/-! ### 4. Regularized Block-Kaczmarz Update, Top-Residual Block, and ROR-BK Dynamics -/

section RegBlockStepAndTopResidual

/-- Regularized block-Kaczmarz update operator
`x + (Bᵀ * (B * Bᵀ + lam • 1)⁻¹).toEuclideanLin (b_B - B.toEuclideanLin x)`. -/
noncomputable def regBlockStep {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r) (lam : ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + (Bᵀ * (B * Bᵀ + lam • (1 : Matrix r r ℝ))⁻¹).toEuclideanLin (b_B - B.toEuclideanLin x)
/-- Definitional expansion of `regBlockStep`. -/
theorem regBlockStep_def {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    regBlockStep B b_B lam x =
      x + (Bᵀ * (B * Bᵀ + lam • (1 : Matrix r r ℝ))⁻¹).toEuclideanLin
        (b_B - B.toEuclideanLin x) := rfl
/-- On a zero block matrix, `regBlockStep` leaves `x` fixed. -/
@[simp, grind =] theorem regBlockStep_zero_block {r n : Type*} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] (b_B : EuclideanSpace ℝ r) (lam : ℝ) (x : EuclideanSpace ℝ n) :
    regBlockStep (0 : Matrix r n ℝ) b_B lam x = x := by
  rw [regBlockStep_def, Matrix.transpose_zero, Matrix.zero_mul, map_zero, LinearMap.zero_apply,
    add_zero]
/-- Any feasible iterate `B.toEuclideanLin x = b_B` is a fixed point of `regBlockStep`. -/
theorem regBlockStep_of_toEuclideanLin_eq {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {B : Matrix r n ℝ} {b_B : EuclideanSpace ℝ r} (lam : ℝ)
    {x : EuclideanSpace ℝ n} (hx : B.toEuclideanLin x = b_B) : regBlockStep B b_B lam x = x := by
  rw [regBlockStep_def, hx, sub_self, map_zero, add_zero]

/-- Predicate characterizing `I : Finset m` as a subset of `s` row indices maximizing the sum of
squared residual entries `∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2`. -/
def IsTopResidualBlock {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) (I : Finset m) : Prop :=
  I.card = s ∧ ∀ J : Finset m, J.card = s →
    ∑ i ∈ J, ((A.linearResidual b x).ofLp i) ^ 2 ≤ ∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2
/-- Definitional expansion of `IsTopResidualBlock`. -/
theorem isTopResidualBlock_def {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) (I : Finset m) :
    IsTopResidualBlock A b x s I ↔ I.card = s ∧ ∀ J : Finset m, J.card = s →
      ∑ i ∈ J, ((A.linearResidual b x).ofLp i) ^ 2 ≤
        ∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2 := Iff.rfl
/-- Simplification characterization of `IsTopResidualBlock`. -/
@[simp, grind =] theorem isTopResidualBlock_iff {m n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {s : ℕ} {I : Finset m} :
    IsTopResidualBlock A b x s I ↔ I.card = s ∧ ∀ J : Finset m, J.card = s →
      ∑ i ∈ J, ((A.linearResidual b x).ofLp i) ^ 2 ≤
        ∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2 := Iff.rfl

/-- Whenever `s ≤ Fintype.card m`, there exists a top-`s` residual block `I : Finset m`. -/
theorem exists_isTopResidualBlock {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) {s : ℕ}
    (hs : s ≤ Fintype.card m) : ∃ I : Finset m, IsTopResidualBlock A b x s I := by
  let P : Finset (Finset m) := (Finset.univ : Finset m).powersetCard s
  have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hs)
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image P (fun J : Finset m ↦ ∑ i ∈ J, ((A.linearResidual b x).ofLp i) ^ 2) hP
  exact ⟨I, (Finset.mem_powersetCard.mp hI_mem).2,
    fun J hJ ↦ hI_max J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩)⟩

/-- Canonical choice of a top-`s` squared-residual row index set (returning `Finset.univ` outside
`s ≤ Fintype.card m`). -/
noncomputable def topResidualBlock {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) : Finset m :=
  if hs : s ≤ Fintype.card m then (exists_isTopResidualBlock A b x hs).choose else Finset.univ
/-- Definitional expansion of `topResidualBlock`. -/
theorem topResidualBlock_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) :
    topResidualBlock A b x s =
      if hs : s ≤ Fintype.card m then (exists_isTopResidualBlock A b x hs).choose
      else Finset.univ := rfl
/-- Whenever `s ≤ Fintype.card m`, `topResidualBlock A b x s` satisfies `IsTopResidualBlock`. -/
theorem topResidualBlock_spec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) {s : ℕ}
    (hs : s ≤ Fintype.card m) : IsTopResidualBlock A b x s (topResidualBlock A b x s) := by
  rw [topResidualBlock_def, dite_eq_left_of_eq_true (eq_true hs)]
  exact (exists_isTopResidualBlock A b x hs).choose_spec
/-- Whenever `s ≤ Fintype.card m`, `(topResidualBlock A b x s).card = s`. -/
@[simp, grind =] theorem card_topResidualBlock {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) {s : ℕ}
    (hs : s ≤ Fintype.card m) : (topResidualBlock A b x s).card = s :=
  (topResidualBlock_spec A b x hs).1

/-- Subtype embedding `{i : m // i ∈ topResidualBlock A b x s} ↪ m` of the top-`s` block. -/
noncomputable def topResidualEmbed {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) :
    {i : m // i ∈ topResidualBlock A b x s} ↪ m := Function.Embedding.subtype _
/-- Definitional expansion of `topResidualEmbed`. -/
theorem topResidualEmbed_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ) :
    topResidualEmbed A b x s = Function.Embedding.subtype _ := rfl
/-- Evaluation of `topResidualEmbed` returns the underlying row index in `m`. -/
@[simp, grind =] theorem topResidualEmbed_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (s : ℕ)
    (j : {i : m // i ∈ topResidualBlock A b x s}) : topResidualEmbed A b x s j = j.val := rfl

/-- Squared Euclidean norm of the residual subvector over `I : Finset m` equals
`∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2`. -/
theorem norm_rowSubvec_linearResidual_subtype_sq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) (I : Finset m) :
    ‖rowSubvec (A.linearResidual b x) (Function.Embedding.subtype (· ∈ I))‖ ^ 2 =
      ∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2 := by
  rw [norm_rowSubvec_sq, Finset.univ_eq_attach]
  exact Finset.sum_attach I fun i ↦ ((A.linearResidual b x).ofLp i) ^ 2

private lemma card_powersetCard_filter_mem {m : Type*} [Fintype m] [DecidableEq m] {s : ℕ}
    (hs : 1 ≤ s) (i : m) :
    (((Finset.univ : Finset m).powersetCard s).filter (i ∈ ·)).card =
      Nat.choose (Fintype.card m - 1) (s - 1) := by
  have hbij : (((Finset.univ : Finset m).powersetCard s).filter (i ∈ ·)).card =
      ((Finset.univ.erase i).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun J _ ↦ J.erase i) (fun J hJ ↦ ?_) (fun J₁ hJ₁ J₂ hJ₂ h ↦ ?_)
      (fun K hK ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
      exact ⟨Finset.erase_subset_erase i hJ.1.1, by rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]⟩
    · simp only [Finset.mem_filter] at hJ₁ hJ₂
      rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, h]
    · simp only [Finset.mem_powersetCard, Finset.subset_erase] at hK
      refine ⟨insert i K, ?_, Finset.erase_insert hK.1.2⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hK.1.2, hK.2]; omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- **Greedy residual block averaging bound**: whenever `IsTopResidualBlock A b x s I`,
`(s : ℝ) * ‖A.linearResidual b x‖ ^ 2 ≤ (Fintype.card m : ℝ) * ∑ i ∈ I, (r_i) ^ 2`. -/
theorem card_mul_norm_linearResidual_sq_le_of_isTopResidualBlock {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ n} {s : ℕ} {I : Finset m} (hI : IsTopResidualBlock A b x s I) :
    (s : ℝ) * ‖A.linearResidual b x‖ ^ 2 ≤
      (Fintype.card m : ℝ) * ∑ i ∈ I, ((A.linearResidual b x).ofLp i) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp [Finset.card_eq_zero.mp hI.1]
  · have hs_le : s ≤ Fintype.card m := hI.1 ▸ I.card_le_univ
    have hm_pos : 1 ≤ Fintype.card m := le_trans hs_pos hs_le
    let f : m → ℝ := fun i ↦ ((A.linearResidual b x).ofLp i) ^ 2
    let P : Finset (Finset m) := (Finset.univ : Finset m).powersetCard s
    have hupper : ∑ J ∈ P, ∑ i ∈ J, f i ≤
        (Nat.choose (Fintype.card m) s : ℝ) * ∑ i ∈ I, f i := by
      calc ∑ J ∈ P, ∑ i ∈ J, f i
          ≤ ∑ _J ∈ P, ∑ i ∈ I, f i :=
            Finset.sum_le_sum fun J hJ ↦ hI.2 J (Finset.mem_powersetCard.mp hJ).2
        _ = (Nat.choose (Fintype.card m) s : ℝ) * ∑ i ∈ I, f i := by
            simp [P, Finset.card_powersetCard]
    have hswap : ∑ J ∈ P, ∑ i ∈ J, f i =
        (Nat.choose (Fintype.card m - 1) (s - 1) : ℝ) * ∑ i : m, f i := by
      calc ∑ J ∈ P, ∑ i ∈ J, f i
          = ∑ J ∈ P, ∑ i : m, if i ∈ J then f i else 0 :=
            Finset.sum_congr rfl fun J _ ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp
        _ = ∑ i : m, ∑ J ∈ P, if i ∈ J then f i else 0 := Finset.sum_comm
        _ = ∑ i : m, (Nat.choose (Fintype.card m - 1) (s - 1) : ℝ) * f i :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                card_powersetCard_filter_mem hs_pos i]
        _ = (Nat.choose (Fintype.card m - 1) (s - 1) : ℝ) * ∑ i : m, f i :=
            (Finset.mul_sum _ _ _).symm
    have hchoose_real : (Fintype.card m : ℝ) * (Nat.choose (Fintype.card m - 1) (s - 1) : ℝ) =
        (Nat.choose (Fintype.card m) s : ℝ) * (s : ℝ) := by
      obtain ⟨M', hM'⟩ := Nat.exists_eq_add_one.mpr hm_pos
      obtain ⟨s', hs'⟩ := Nat.exists_eq_add_one.mpr hs_pos
      exact_mod_cast (by
        rw [hM', hs', Nat.add_sub_cancel, Nat.add_sub_cancel]
        exact Nat.add_one_mul_choose_eq M' s' :
          Fintype.card m * Nat.choose (Fintype.card m - 1) (s - 1) =
            Nat.choose (Fintype.card m) s * s)
    have hchoose_pos : (0 : ℝ) < (Nat.choose (Fintype.card m) s : ℝ) := by
      exact_mod_cast Nat.choose_pos hs_le
    have hnorm : ‖A.linearResidual b x‖ ^ 2 = ∑ i : m, f i := by
      rw [EuclideanSpace.norm_sq_eq]; simp [f, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    have hmul := mul_le_mul_of_nonneg_left (hswap ▸ hupper) (Nat.cast_nonneg (Fintype.card m))
    have hlhs : (Fintype.card m : ℝ) *
          ((Nat.choose (Fintype.card m - 1) (s - 1) : ℝ) * ∑ i : m, f i) =
        (Nat.choose (Fintype.card m) s : ℝ) * ((s : ℝ) * ∑ i : m, f i) := by
      rw [← mul_assoc, hchoose_real, mul_assoc]
    have hrhs : (Fintype.card m : ℝ) *
          ((Nat.choose (Fintype.card m) s : ℝ) * ∑ i ∈ I, f i) =
        (Nat.choose (Fintype.card m) s : ℝ) * ((Fintype.card m : ℝ) * ∑ i ∈ I, f i) := by ring
    rw [hlhs, hrhs] at hmul
    exact le_of_mul_le_mul_left hmul hchoose_pos

/-- Greedy regularized block update on the top-`s` squared-residual row block at `x`. -/
noncomputable def greedyResidualStep {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  regBlockStep (A.rowSubmatrix (topResidualEmbed A b x s))
    (rowSubvec b (topResidualEmbed A b x s)) lam x
/-- Definitional expansion of `greedyResidualStep`. -/
theorem greedyResidualStep_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (lam : ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ n) :
    greedyResidualStep A b lam s x =
      regBlockStep (A.rowSubmatrix (topResidualEmbed A b x s))
        (rowSubvec b (topResidualEmbed A b x s)) lam x := rfl

end RegBlockStepAndTopResidual

section RorBkDynamics

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]

/-- Inner loop of `l` sequential regularized block updates along `τs : Fin l → τ`. -/
noncomputable def regBlockInnerLoop (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) : {l : ℕ} → (Fin l → τ) → EuclideanSpace ℝ n → EuclideanSpace ℝ n
  | 0, _, x => x
  | l + 1, τs, x =>
      regBlockStep (A.rowSubmatrix (ι (τs (Fin.last l)))) (rowSubvec b (ι (τs (Fin.last l)))) lam
        (regBlockInnerLoop A b ι lam (fun j : Fin l ↦ τs j.castSucc) x)
/-- Base recursion equation for `regBlockInnerLoop` at `0` steps. -/
@[simp, grind =] theorem regBlockInnerLoop_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (τs : Fin 0 → τ) (x : EuclideanSpace ℝ n) :
    regBlockInnerLoop A b ι lam τs x = x := rfl
/-- Step recursion equation for `regBlockInnerLoop` at `l + 1` steps. -/
@[simp, grind =] theorem regBlockInnerLoop_succ (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {l : ℕ} (τs : Fin (l + 1) → τ) (x : EuclideanSpace ℝ n) :
    regBlockInnerLoop A b ι lam τs x =
      regBlockStep (A.rowSubmatrix (ι (τs (Fin.last l)))) (rowSubvec b (ι (τs (Fin.last l)))) lam
        (regBlockInnerLoop A b ι lam (fun j : Fin l ↦ τs j.castSucc) x) := rfl

/-- One outer iteration of ROR-BK with `l` orthogonality-sampled inner block updates followed by
the greedy top-`⌊|m| / |τ|⌋` residual block update. -/
noncomputable def rorBkOuterStep [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {l : ℕ} (τs : Fin l → τ) (x : EuclideanSpace ℝ n) :
    EuclideanSpace ℝ n :=
  greedyResidualStep A b lam (Fintype.card m / Fintype.card τ) (regBlockInnerLoop A b ι lam τs x)
/-- Definitional expansion of `rorBkOuterStep`. -/
theorem rorBkOuterStep_def [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {l : ℕ} (τs : Fin l → τ) (x : EuclideanSpace ℝ n) :
    rorBkOuterStep A b ι lam τs x =
      greedyResidualStep A b lam (Fintype.card m / Fintype.card τ)
        (regBlockInnerLoop A b ι lam τs x) := rfl

/-- Specialization of `rorBkOuterStep` to `l = 3` inner orthogonality-sampled block updates. -/
noncomputable def rorBkAlgoStep [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (τs : Fin 3 → τ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  rorBkOuterStep A b ι lam τs x
/-- Definitional expansion of `rorBkAlgoStep`. -/
theorem rorBkAlgoStep_def [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (τs : Fin 3 → τ) (x : EuclideanSpace ℝ n) :
    rorBkAlgoStep A b ι lam τs x = rorBkOuterStep A b ι lam τs x := rfl

/-- Multi-step trajectory `x_T` of `T` outer ROR-BK iterations starting from `x₀`. -/
noncomputable def rorBkIter [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) {l : ℕ} :
    {T : ℕ} → (Fin T → Fin l → τ) → EuclideanSpace ℝ n
  | 0, _ => x₀
  | T + 1, τs =>
      rorBkOuterStep A b ι lam (τs (Fin.last T))
        (rorBkIter A b ι lam x₀ (fun t : Fin T ↦ τs t.castSucc))
/-- Zero-step base equation for `rorBkIter`. -/
@[simp, grind =] theorem rorBkIter_zero [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) {l : ℕ} (τs : Fin 0 → Fin l → τ) :
    rorBkIter A b ι lam x₀ τs = x₀ := rfl
/-- `(T + 1)`-step recursion equation for `rorBkIter`. -/
@[simp, grind =] theorem rorBkIter_succ [Fintype τ] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (x₀ : EuclideanSpace ℝ n) {l T : ℕ}
    (τs : Fin (T + 1) → Fin l → τ) :
    rorBkIter A b ι lam x₀ τs =
      rorBkOuterStep A b ι lam (τs (Fin.last T))
        (rorBkIter A b ι lam x₀ (fun t : Fin T ↦ τs t.castSucc)) := rfl

end RorBkDynamics

/-! ### 5. Woodbury Push-Through Identity and Row-Space Invariance -/

section WoodburyIdentities

/-- For `0 < lam`, the damped outer Gram `M * Mᵀ + lam • 1` is symmetric positive definite. -/
theorem posDef_mul_transpose_add_smul_one {r n : Type*} [Finite r] [DecidableEq r] [Fintype n]
    (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (M * Mᵀ + lam • (1 : Matrix r r ℝ)).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_self_mul_conjTranspose_add_smul_one M hlam

/-- For `0 < lam`, the damped inner Gram `Mᵀ * M + lam • 1` is symmetric positive definite. -/
theorem posDef_transpose_mul_add_smul_one {r n : Type*} [Fintype r] [Finite n] [DecidableEq n]
    (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Mᵀ * M + lam • (1 : Matrix n n ℝ)).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_conjTranspose_mul_self_add_smul_one M hlam

/-- For `0 < lam`, `M * Mᵀ + lam • 1` is nonsingular (`IsUnit`). -/
theorem isUnit_mul_transpose_add_smul_one {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n]
    (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (M * Mᵀ + lam • (1 : Matrix r r ℝ)) := (posDef_mul_transpose_add_smul_one M hlam).isUnit

/-- For `0 < lam`, `Mᵀ * M + lam • 1` is nonsingular (`IsUnit`). -/
theorem isUnit_transpose_mul_add_smul_one {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
    (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Mᵀ * M + lam • (1 : Matrix n n ℝ)) := (posDef_transpose_mul_add_smul_one M hlam).isUnit

/-- Real transpose form of `Matrix.tikhonovMatrix`: `(Mᵀ * M + lam • 1)⁻¹ * Mᵀ`. -/
theorem tikhonovMatrix_eq_transpose_mul_inv {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
    (M : Matrix r n ℝ) (lam : ℝ) :
    M.tikhonovMatrix lam = (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ * Mᵀ := by
  rw [M.tikhonovMatrix_def]; simp [Matrix.conjTranspose_eq_transpose_of_trivial]

section WoodburyFull

variable {r n : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- Dual real transpose form of `Matrix.tikhonovMatrix` for `0 < lam`:
`Mᵀ * (M * Mᵀ + lam • 1)⁻¹ = M.tikhonovMatrix lam`. -/
theorem transpose_mul_inv_eq_tikhonovMatrix (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Mᵀ * (M * Mᵀ + lam • (1 : Matrix r r ℝ))⁻¹ = M.tikhonovMatrix lam := by
  rw [M.tikhonovMatrix_eq_conjTranspose_mul_inv hlam]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Woodbury push-through identity**: for every `M : Matrix r n ℝ` and `0 < lam`,
`Mᵀ * (M * Mᵀ + lam • 1)⁻¹ = (Mᵀ * M + lam • 1)⁻¹ * Mᵀ`. -/
theorem woodbury_push_through (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Mᵀ * (M * Mᵀ + lam • (1 : Matrix r r ℝ))⁻¹ =
      (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ * Mᵀ := by
  rw [transpose_mul_inv_eq_tikhonovMatrix M hlam, tikhonovMatrix_eq_transpose_mul_inv]

/-- **Woodbury outer inverse identity**: for `0 < lam`,
`(lam • 1 + M * Mᵀ)⁻¹ = lam⁻¹ • 1 - lam⁻¹ • (M * (Mᵀ * M + lam • 1)⁻¹ * Mᵀ)`. -/
theorem inv_smul_one_add_mul_transpose_eq (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (lam • (1 : Matrix r r ℝ) + M * Mᵀ)⁻¹ =
      lam⁻¹ • (1 : Matrix r r ℝ) -
        lam⁻¹ • (M * (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ * Mᵀ) := by
  let Q : Matrix n n ℝ := Mᵀ * M + lam • (1 : Matrix n n ℝ)
  have hdetQ : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_add_smul_one M hlam)
  refine Matrix.inv_eq_right_inv ?_
  have hMM_sub : Mᵀ * M = Q - lam • (1 : Matrix n n ℝ) := eq_sub_of_add_eq rfl
  have hMR : M * Mᵀ * (M * Q⁻¹ * Mᵀ) = M * Mᵀ - lam • (M * Q⁻¹ * Mᵀ) := by
    calc M * Mᵀ * (M * Q⁻¹ * Mᵀ)
        = M * (Mᵀ * M) * Q⁻¹ * Mᵀ := by simp only [Matrix.mul_assoc]
      _ = M * (Q - lam • (1 : Matrix n n ℝ)) * Q⁻¹ * Mᵀ := by rw [hMM_sub]
      _ = M * (Q * Q⁻¹) * Mᵀ - lam • (M * Q⁻¹ * Mᵀ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = M * Mᵀ - lam • (M * Q⁻¹ * Mᵀ) := by rw [Matrix.mul_nonsing_inv _ hdetQ, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hMR,
    smul_sub, smul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', inv_mul_cancel₀ hlam.ne',
    one_smul, one_smul]
  abel

/-- **Woodbury inner inverse identity**: for `0 < lam`,
`(Mᵀ * M + lam • 1)⁻¹ = lam⁻¹ • 1 - lam⁻¹ • (Mᵀ * (M * Mᵀ + lam • 1)⁻¹ * M)`. -/
theorem inv_transpose_mul_add_smul_one_eq (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ =
      lam⁻¹ • (1 : Matrix n n ℝ) -
        lam⁻¹ • (Mᵀ * (M * Mᵀ + lam • (1 : Matrix r r ℝ))⁻¹ * M) := by
  simpa only [add_comm (lam • (1 : Matrix n n ℝ)), Matrix.transpose_transpose] using
    inv_smul_one_add_mul_transpose_eq Mᵀ hlam

/-- Resolvent contraction operator identity
`1 - Mᵀ * (M * Mᵀ + lam • 1)⁻¹ * M = lam • (Mᵀ * M + lam • 1)⁻¹` for `0 < lam`. -/
theorem one_sub_transpose_mul_inv_mul_eq (M : Matrix r n ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (1 : Matrix n n ℝ) - Mᵀ * (M * Mᵀ + lam • (1 : Matrix r r ℝ))⁻¹ * M =
      lam • (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ := by
  have hdet : IsUnit (Mᵀ * M + lam • (1 : Matrix n n ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_add_smul_one M hlam)
  rw [woodbury_push_through M hlam]
  calc (1 : Matrix n n ℝ) - (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ * Mᵀ * M
      = (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ *
          ((Mᵀ * M + lam • (1 : Matrix n n ℝ)) - Mᵀ * M) := by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_assoc]
    _ = lam • (Mᵀ * M + lam • (1 : Matrix n n ℝ))⁻¹ := by
        rw [add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one]

/-- Dual inner-Gram update formula for `regBlockStep`: for `0 < lam`,
`regBlockStep B b_B lam x = x + ((Bᵀ * B + lam • 1)⁻¹ * Bᵀ).toEuclideanLin (b_B - B x)`. -/
theorem regBlockStep_eq_gram_inv (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r) {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ n) :
    regBlockStep B b_B lam x =
      x + ((Bᵀ * B + lam • (1 : Matrix n n ℝ))⁻¹ * Bᵀ).toEuclideanLin
        (b_B - B.toEuclideanLin x) := by
  rw [regBlockStep_def, woodbury_push_through B hlam]

/-- Bridge expressing `regBlockStep` via `B.tikhonovMatrix lam` for `0 < lam`. -/
theorem regBlockStep_eq_tikhonovMatrix (B : Matrix r n ℝ) (b_B : EuclideanSpace ℝ r) {lam : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ n) :
    regBlockStep B b_B lam x =
      x + (B.tikhonovMatrix lam).toEuclideanLin (b_B - B.toEuclideanLin x) := by
  rw [regBlockStep_def, transpose_mul_inv_eq_tikhonovMatrix B hlam]

end WoodburyFull

/-- Counterexample on `Fin 2` demonstrating that omitting the matrix inverse `⁻¹` on
`(Mᵀ M + lam • 1)` in the intermediate Woodbury display fails for `M = 1` and `lam = 1 > 0`. -/
theorem not_woodbury_uninverted_formula_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : ℝ := 1
    0 < lam ∧
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M * Mᵀ)⁻¹ ≠
        (1 / lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (1 / lam ^ 3) • (M * (Mᵀ * M + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Mᵀ) := by
  dsimp only
  refine ⟨zero_lt_one, fun h ↦ ?_⟩
  rw [inv_smul_one_add_mul_transpose_eq (1 : Matrix (Fin 2) (Fin 2) ℝ) zero_lt_one] at h
  have h2_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + (1 : ℝ) • 1)⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [h2_inv] at h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00; norm_num at h00

end WoodburyIdentities

section RangeInvariance

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Row-space invariance of regularized row-block updates**: for any embedding `ι : ℓ ↪ m`,
any `lam : ℝ`, and any `x ∈ LinearMap.range Aᵀ.toEuclideanLin`,
`regBlockStep (A.rowSubmatrix ι) (rowSubvec b ι) lam x ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem regBlockStep_rowSubmatrix_mem_range_transpose {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ℓ ↪ m) (lam : ℝ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    regBlockStep (A.rowSubmatrix ι) (rowSubvec b ι) lam x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [regBlockStep_def]
  refine Submodule.add_mem _ hx ?_
  let B := A.rowSubmatrix ι
  let u := rowSubvec b ι - B.toEuclideanLin x
  let v := (B * Bᵀ + lam • (1 : Matrix ℓ ℓ ℝ))⁻¹.toEuclideanLin u
  refine ⟨(Matrix.colSelectMatrix m ι).toEuclideanLin v, ?_⟩
  have hBt : Bᵀ = Aᵀ * Matrix.colSelectMatrix m ι := (A.mul_colSelectMatrix_transpose ι).symm
  apply WithLp.ofLp_injective 2
  change Aᵀ *ᵥ (Matrix.colSelectMatrix m ι *ᵥ ((B * Bᵀ + lam • 1)⁻¹ *ᵥ u.ofLp)) =
    (Bᵀ * (B * Bᵀ + lam • 1)⁻¹) *ᵥ u.ofLp
  rw [Matrix.mulVec_mulVec, ← hBt, ← Matrix.mulVec_mulVec]

/-- Row-space invariance across `regBlockInnerLoop` for any sampled tuple `τs : Fin l → τ`. -/
theorem regBlockInnerLoop_mem_range_transpose {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {l : ℕ} (τs : Fin l → τ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    regBlockInnerLoop A b ι lam τs x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction l with
  | zero => exact hx
  | succ l ih =>
      rw [regBlockInnerLoop_succ]
      exact regBlockStep_rowSubmatrix_mem_range_transpose A b (ι (τs (Fin.last l))) lam
        (ih (fun j ↦ τs j.castSucc))

/-- Row-space invariance of the greedy top-`s` residual block step `greedyResidualStep`. -/
theorem greedyResidualStep_mem_range_transpose (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (lam : ℝ) (s : ℕ) {x : EuclideanSpace ℝ n} (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    greedyResidualStep A b lam s x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [greedyResidualStep_def]
  exact regBlockStep_rowSubmatrix_mem_range_transpose A b (topResidualEmbed A b x s) lam hx

/-- Row-space invariance of a complete ROR-BK outer iteration `rorBkOuterStep`. -/
theorem rorBkOuterStep_mem_range_transpose [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {l : ℕ} (τs : Fin l → τ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    rorBkOuterStep A b ι lam τs x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [rorBkOuterStep_def]
  exact greedyResidualStep_mem_range_transpose A b lam (Fintype.card m / Fintype.card τ)
    (regBlockInnerLoop_mem_range_transpose A b ι lam τs hx)

/-- Row-space invariance of the three-sample ROR-BK outer step `rorBkAlgoStep`. -/
theorem rorBkAlgoStep_mem_range_transpose [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) (τs : Fin 3 → τ) {x : EuclideanSpace ℝ n}
    (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    rorBkAlgoStep A b ι lam τs x ∈ LinearMap.range Aᵀ.toEuclideanLin :=
  rorBkOuterStep_mem_range_transpose A b ι lam τs hx

/-- **Row-space invariance of the ROR-BK trajectory**: if `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`,
then for every `T : ℕ` and every schedule `τs : Fin T → Fin l → τ`,
`rorBkIter A b ι lam x₀ τs ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem rorBkIter_mem_range_transpose [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) {l T : ℕ}
    (τs : Fin T → Fin l → τ) :
    rorBkIter A b ι lam x₀ τs ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  induction T with
  | zero => exact hx₀
  | succ T ih =>
      rw [rorBkIter_succ]
      exact rorBkOuterStep_mem_range_transpose A b ι lam (τs (Fin.last T))
        (ih (fun t ↦ τs t.castSucc))

/-- Starting from `x₀ = 0`, every ROR-BK iterate lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem rorBkIter_zero_init_mem_range_transpose [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {l T : ℕ} (τs : Fin T → Fin l → τ) :
    rorBkIter A b ι lam 0 τs ∈ LinearMap.range Aᵀ.toEuclideanLin :=
  rorBkIter_mem_range_transpose A b ι lam (Submodule.zero_mem _) τs

end RangeInvariance

/-- Concrete non-vacuity witness on a `4 × 2` overdetermined system partitioned into `2` contiguous
blocks of size `2`, verifying orthogonality sampling, `problemCondNumber_ge_one`, and row-space
invariance of `rorBkAlgoStep`. -/
theorem rorBk_contiguous_benchmark_fin_four_two :
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
    let x_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let b : EuclideanSpace ℝ (Fin 4) := A.toEuclideanLin x_true
    let ι := contiguousBlockEmbed 4 2
    (∀ t : Fin 2, (contiguousBlockFinset 4 2 t).Nonempty) ∧
      (orthogonalityPMF A ι).support = Set.univ ∧
      1 ≤ problemCondNumber A b ∧
      ∀ τs : Fin 3 → Fin 2,
        rorBkAlgoStep A b ι 1 τs 0 ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  dsimp only
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  let x_true : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
  let b : EuclideanSpace ℝ (Fin 4) := A.toEuclideanLin x_true
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0
    simp [b, A, x_true, Matrix.toLpLin_apply] at h00
  exact ⟨fun t ↦ nonempty_contiguousBlockFinset (by decide) (by decide) t,
    support_orthogonalityPMF A (contiguousBlockEmbed 4 2),
    problemCondNumber_ge_one ⟨x_true, rfl⟩ hb_ne,
    fun τs ↦ rorBkAlgoStep_mem_range_transpose A b (contiguousBlockEmbed 4 2) 1 τs
      (Submodule.zero_mem _)⟩

end Papers.arxiv_2510_02156

end
