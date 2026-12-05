module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dakang Cen, Wenlong Zhang, Junbin Zhong, "A randomized progressive iterative regularization method
for data fitting problems", arXiv:2506.03526 (2025), https://arxiv.org/abs/2506.03526. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for Regularized Randomized Progressive Iterative Approximation

This module defines the shared mathematical objects and basic APIs used in the formalization of
Cen, Zhang, and Zhong, *A randomized progressive iterative regularization method for data fitting
problems* (`arXiv:2506.03526`):

1. **Blending representations and collocation matrices**: `fittingCurve`, `fittingSurface`,
   `collocationMatrix`.
2. **Norms and augmented Tikhonov objects**: `euclidNormSq`, `scaledVecNormSq`,
   `scaledMatNormSq`, `augCurveMatrix`, `augCurveVec`, `augCurveMatTarget`, `augSurfaceTarget`,
   `augSurfaceLeft`, `augSurfaceRight`.
3. **Block partitions and selection operators**: `BlockPartition`, `colBlockProj`,
   `colBlockSubmatrix`.
4. **Tikhonov solutions, Dirichlet difference operator, and spectral terms**: `curveTikhonovSol`,
   `surfaceTikhonovSol`, `tikhonovTransformedSol`, `lambdaNormSq`, `spectralEigenvalue`, and
   `dirichletDiff2` (built directly from `Matrix.poissonTridiag`).

## Main declarations

- `Papers.arxiv_2506_03526.BlockPartition`
- `Papers.arxiv_2506_03526.dirichletDiff2`
- `Papers.arxiv_2506_03526.euclidNormSq`, `Papers.arxiv_2506_03526.scaledVecNormSq`,
  `Papers.arxiv_2506_03526.scaledMatNormSq`
- `Papers.arxiv_2506_03526.fittingCurve`, `Papers.arxiv_2506_03526.fittingSurface`,
  `Papers.arxiv_2506_03526.collocationMatrix`
- `Papers.arxiv_2506_03526.augCurveMatrix`, `Papers.arxiv_2506_03526.augCurveVec`,
  `Papers.arxiv_2506_03526.augCurveMatTarget`, `Papers.arxiv_2506_03526.augSurfaceTarget`,
  `Papers.arxiv_2506_03526.augSurfaceLeft`, `Papers.arxiv_2506_03526.augSurfaceRight`
- `Papers.arxiv_2506_03526.colBlockProj`, `Papers.arxiv_2506_03526.colBlockSubmatrix`
- `Papers.arxiv_2506_03526.curveTikhonovSol`,
  `Papers.arxiv_2506_03526.surfaceTikhonovSol`,
  `Papers.arxiv_2506_03526.tikhonovTransformedSol`,
  `Papers.arxiv_2506_03526.lambdaNormSq`, `Papers.arxiv_2506_03526.spectralEigenvalue`

## Source correspondence

- `2025_data_fitting_01.tex`, Sections 2–7.

## Formalization Notes

- `dirichletDiff2` follows the Section 7 sign convention `Γ = C · tridiag(1, -2, 1)` (`C > 0`),
  which is negative definite rather than positive definite; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_03526

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Blending curves, surfaces, and collocation matrices -/

section Blending

/-- Blended fitting curve `C(x) = ∑ i, μ i x • p i` with basis functions `μ : ι → ℝ → ℝ` and
control points `p : ι → Fin d → ℝ`. -/
def fittingCurve {ι : Type*} [Fintype ι] {d : ℕ} (μ : ι → ℝ → ℝ) (p : ι → Fin d → ℝ)
    (x : ℝ) : Fin d → ℝ :=
  ∑ i : ι, μ i x • p i

/-- Definitional formula for `fittingCurve`. -/
theorem fittingCurve_def {ι : Type*} [Fintype ι] {d : ℕ} (μ : ι → ℝ → ℝ) (p : ι → Fin d → ℝ)
    (x : ℝ) : fittingCurve μ p x = ∑ i : ι, μ i x • p i := by rfl

/-- Coordinatewise evaluation of `fittingCurve`. -/
@[simp, grind =]
theorem fittingCurve_apply {ι : Type*} [Fintype ι] {d : ℕ} (μ : ι → ℝ → ℝ) (p : ι → Fin d → ℝ)
    (x : ℝ) (c : Fin d) : fittingCurve μ p x c = ∑ i : ι, μ i x * p i c := by
  simp [fittingCurve]

/-- Blended fitting surface `S(x, y) = ∑ i, ∑ j, (μ i x * ν j y) • P i j` with blending bases
`μ : ι₁ → ℝ → ℝ`, `ν : ι₂ → ℝ → ℝ` and control point grid `P : ι₁ → ι₂ → Fin d → ℝ`. -/
def fittingSurface {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ} (μ : ι₁ → ℝ → ℝ)
    (ν : ι₂ → ℝ → ℝ) (P : ι₁ → ι₂ → Fin d → ℝ) (x y : ℝ) : Fin d → ℝ :=
  ∑ i : ι₁, ∑ j : ι₂, (μ i x * ν j y) • P i j

/-- Definitional formula for `fittingSurface`. -/
theorem fittingSurface_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ} (μ : ι₁ → ℝ → ℝ)
    (ν : ι₂ → ℝ → ℝ) (P : ι₁ → ι₂ → Fin d → ℝ) (x y : ℝ) :
    fittingSurface μ ν P x y = ∑ i : ι₁, ∑ j : ι₂, (μ i x * ν j y) • P i j := by rfl

/-- Coordinatewise evaluation of `fittingSurface`. -/
@[simp, grind =]
theorem fittingSurface_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d : ℕ}
    (μ : ι₁ → ℝ → ℝ) (ν : ι₂ → ℝ → ℝ) (P : ι₁ → ι₂ → Fin d → ℝ) (x y : ℝ) (c : Fin d) :
    fittingSurface μ ν P x y c = ∑ i : ι₁, ∑ j : ι₂, μ i x * ν j y * P i j c := by
  simp [fittingSurface]

/-- Collocation matrix `M h i = μ i (x h)` associated to basis `μ : ι → ℝ → ℝ` and nodes
`x : κ → ℝ`. -/
def collocationMatrix {κ ι : Type*} (μ : ι → ℝ → ℝ) (x : κ → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun h i ↦ μ i (x h)

/-- Definitional formula for `collocationMatrix`. -/
theorem collocationMatrix_def {κ ι : Type*} (μ : ι → ℝ → ℝ) (x : κ → ℝ) :
    collocationMatrix μ x = Matrix.of fun h i ↦ μ i (x h) := by rfl

/-- Entrywise evaluation of `collocationMatrix`. -/
@[simp, grind =]
theorem collocationMatrix_apply {κ ι : Type*} (μ : ι → ℝ → ℝ) (x : κ → ℝ) (h : κ) (i : ι) :
    collocationMatrix μ x h i = μ i (x h) := by rfl

end Blending

/-! ### 2. Euclidean, normalized, and augmented matrix constructions -/

section NormsAndAugmented

/-- Squared Euclidean `ℓ²` norm `∑ i, (v i) ^ 2` on `ι → ℝ`. -/
def euclidNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

/-- Definitional formula for `euclidNormSq`. -/
theorem euclidNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = ∑ i : ι, (v i) ^ 2 := by rfl

/-- Nonnegativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ euclidNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean `ℓ²` norm of the zero vector vanishes. -/
@[simp]
theorem euclidNormSq_zero {ι : Type*} [Fintype ι] : euclidNormSq (0 : ι → ℝ) = 0 := by
  simp [euclidNormSq]

/-- Bridge between `euclidNormSq v` and the norm squared on `EuclideanSpace ℝ ι`. -/
theorem euclidNormSq_eq_euclidean_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclidNormSq]

/-- Normalized squared vector norm `(1 / d) * ∑ i, (q i) ^ 2` on `Fin d → ℝ`. -/
noncomputable def scaledVecNormSq {d : ℕ} (q : Fin d → ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑ i : Fin d, (q i) ^ 2

/-- Definitional formula for `scaledVecNormSq`. -/
theorem scaledVecNormSq_def {d : ℕ} (q : Fin d → ℝ) :
    scaledVecNormSq q = (d : ℝ)⁻¹ * ∑ i : Fin d, (q i) ^ 2 := by rfl

/-- Nonnegativity of `scaledVecNormSq`. -/
theorem scaledVecNormSq_nonneg {d : ℕ} (q : Fin d → ℝ) : 0 ≤ scaledVecNormSq q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Normalized squared norm of the zero vector vanishes. -/
@[simp]
theorem scaledVecNormSq_zero {d : ℕ} : scaledVecNormSq (0 : Fin d → ℝ) = 0 := by
  simp [scaledVecNormSq]

/-- Bridge between `scaledVecNormSq q` and `(d : ℝ)⁻¹ * euclidNormSq q`. -/
theorem scaledVecNormSq_eq_mul_euclidNormSq {d : ℕ} (q : Fin d → ℝ) :
    scaledVecNormSq q = (d : ℝ)⁻¹ * euclidNormSq q := by rfl

/-- Normalized squared Frobenius matrix norm `(1 / d) * ‖M‖ ^ 2`. -/
noncomputable def scaledMatNormSq {m₁ m₂ : ℕ} (d : ℕ) (M : Matrix (Fin m₁) (Fin m₂) ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ‖M‖ ^ 2

/-- Definitional formula for `scaledMatNormSq`. -/
theorem scaledMatNormSq_def {m₁ m₂ : ℕ} (d : ℕ) (M : Matrix (Fin m₁) (Fin m₂) ℝ) :
    scaledMatNormSq d M = (d : ℝ)⁻¹ * ‖M‖ ^ 2 := by rfl

/-- Nonnegativity of `scaledMatNormSq`. -/
theorem scaledMatNormSq_nonneg {m₁ m₂ : ℕ} (d : ℕ) (M : Matrix (Fin m₁) (Fin m₂) ℝ) :
    0 ≤ scaledMatNormSq d M :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) (sq_nonneg _)

/-- Normalized squared Frobenius norm of the zero matrix vanishes. -/
@[simp]
theorem scaledMatNormSq_zero {m₁ m₂ : ℕ} (d : ℕ) :
    scaledMatNormSq d (0 : Matrix (Fin m₁) (Fin m₂) ℝ) = 0 := by
  simp [scaledMatNormSq]

/-- Augmented design matrix `Â = [A; √λ Γ]` for regularized curve fitting. -/
noncomputable def augCurveMatrix {m k n : Type*} (A : Matrix m n ℝ) (lam : ℝ)
    (Γ : Matrix k n ℝ) : Matrix (m ⊕ k) n ℝ :=
  Matrix.of (Sum.elim (fun i j ↦ A i j) (fun i j ↦ Real.sqrt lam * Γ i j))

/-- Definitional formula for `augCurveMatrix`. -/
theorem augCurveMatrix_def {m k n : Type*} (A : Matrix m n ℝ) (lam : ℝ) (Γ : Matrix k n ℝ) :
    augCurveMatrix A lam Γ =
      Matrix.of (Sum.elim (fun i j ↦ A i j) (fun i j ↦ Real.sqrt lam * Γ i j)) := by rfl

/-- Top block evaluation of `augCurveMatrix`. -/
@[simp, grind =]
theorem augCurveMatrix_inl {m k n : Type*} (A : Matrix m n ℝ) (lam : ℝ) (Γ : Matrix k n ℝ)
    (i : m) (j : n) : augCurveMatrix A lam Γ (Sum.inl i) j = A i j := by rfl

/-- Bottom block evaluation of `augCurveMatrix`. -/
@[simp, grind =]
theorem augCurveMatrix_inr {m k n : Type*} (A : Matrix m n ℝ) (lam : ℝ) (Γ : Matrix k n ℝ)
    (i : k) (j : n) : augCurveMatrix A lam Γ (Sum.inr i) j = Real.sqrt lam * Γ i j := by rfl

/-- Augmented target vector `q̂ = [q; 0]` for regularized curve fitting. -/
def augCurveVec {m k : Type*} (q : m → ℝ) : m ⊕ k → ℝ :=
  Sum.elim q 0

/-- Definitional formula for `augCurveVec`. -/
theorem augCurveVec_def {m k : Type*} (q : m → ℝ) : augCurveVec (k := k) q = Sum.elim q 0 := by rfl

/-- Top evaluation of `augCurveVec`. -/
@[simp, grind =]
theorem augCurveVec_inl {m k : Type*} (q : m → ℝ) (i : m) :
    augCurveVec (k := k) q (Sum.inl i) = q i := by rfl

/-- Bottom evaluation of `augCurveVec`. -/
@[simp, grind =]
theorem augCurveVec_inr {m k : Type*} (q : m → ℝ) (i : k) :
    augCurveVec (k := k) q (Sum.inr i) = 0 := by rfl

/-- Augmented matrix target `[Q; 0]` for multi-coordinate regularized curve fitting. -/
def augCurveMatTarget {m k c : Type*} (Q : Matrix m c ℝ) : Matrix (m ⊕ k) c ℝ :=
  Matrix.of (Sum.elim Q 0)

/-- Definitional formula for `augCurveMatTarget`. -/
theorem augCurveMatTarget_def {m k c : Type*} (Q : Matrix m c ℝ) :
    augCurveMatTarget (k := k) Q = Matrix.of (Sum.elim Q 0) := by rfl

/-- Top block evaluation of `augCurveMatTarget`. -/
@[simp, grind =]
theorem augCurveMatTarget_inl {m k c : Type*} (Q : Matrix m c ℝ) (i : m) (j : c) :
    augCurveMatTarget (k := k) Q (Sum.inl i) j = Q i j := by rfl

/-- Bottom block evaluation of `augCurveMatTarget`. -/
@[simp, grind =]
theorem augCurveMatTarget_inr {m k c : Type*} (Q : Matrix m c ℝ) (i : k) (j : c) :
    augCurveMatTarget (k := k) Q (Sum.inr i) j = 0 := by rfl

/-- Augmented target matrix `Q̂ = [[Q, 0], [0, 0]]` for regularized surface fitting. -/
def augSurfaceTarget {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) : Matrix (m ⊕ k₁) (p ⊕ k₂) ℝ :=
  Matrix.fromBlocks Q 0 0 0

/-- Definitional formula for `augSurfaceTarget`. -/
theorem augSurfaceTarget_def {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) :
    augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q = Matrix.fromBlocks Q 0 0 0 := by rfl

/-- Top-left block evaluation of `augSurfaceTarget`. -/
@[simp, grind =]
theorem augSurfaceTarget_inl_inl {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) (i : m) (j : p) :
    augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q (Sum.inl i) (Sum.inl j) = Q i j := by rfl

/-- Top-right block evaluation of `augSurfaceTarget`. -/
@[simp, grind =]
theorem augSurfaceTarget_inl_inr {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) (i : m) (j : k₂) :
    augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q (Sum.inl i) (Sum.inr j) = 0 := by rfl

/-- Bottom-left block evaluation of `augSurfaceTarget`. -/
@[simp, grind =]
theorem augSurfaceTarget_inr_inl {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) (i : k₁) (j : p) :
    augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block evaluation of `augSurfaceTarget`. -/
@[simp, grind =]
theorem augSurfaceTarget_inr_inr {m p k₁ k₂ : Type*} (Q : Matrix m p ℝ) (i : k₁) (j : k₂) :
    augSurfaceTarget (k₁ := k₁) (k₂ := k₂) Q (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Left augmented design matrix `Â = [A; √λ L_u]` for regularized surface fitting. -/
noncomputable def augSurfaceLeft {m k₁ n₁ : Type*} (A : Matrix m n₁ ℝ) (lam : ℝ)
    (Lu : Matrix k₁ n₁ ℝ) : Matrix (m ⊕ k₁) n₁ ℝ :=
  augCurveMatrix A lam Lu

/-- Definitional formula for `augSurfaceLeft`. -/
theorem augSurfaceLeft_def {m k₁ n₁ : Type*} (A : Matrix m n₁ ℝ) (lam : ℝ)
    (Lu : Matrix k₁ n₁ ℝ) :
    augSurfaceLeft A lam Lu = augCurveMatrix A lam Lu := by rfl

/-- Top block evaluation of `augSurfaceLeft`. -/
@[simp, grind =]
theorem augSurfaceLeft_inl {m k₁ n₁ : Type*} (A : Matrix m n₁ ℝ) (lam : ℝ)
    (Lu : Matrix k₁ n₁ ℝ) (i : m) (j : n₁) :
    augSurfaceLeft A lam Lu (Sum.inl i) j = A i j := by rfl

/-- Bottom block evaluation of `augSurfaceLeft`. -/
@[simp, grind =]
theorem augSurfaceLeft_inr {m k₁ n₁ : Type*} (A : Matrix m n₁ ℝ) (lam : ℝ)
    (Lu : Matrix k₁ n₁ ℝ) (i : k₁) (j : n₁) :
    augSurfaceLeft A lam Lu (Sum.inr i) j = Real.sqrt lam * Lu i j := by rfl

/-- Right augmented design matrix `B̂ = [B; √λ L_v]` for regularized surface fitting. -/
noncomputable def augSurfaceRight {p k₂ n₂ : Type*} (B : Matrix p n₂ ℝ) (lam : ℝ)
    (Lv : Matrix k₂ n₂ ℝ) : Matrix (p ⊕ k₂) n₂ ℝ :=
  augCurveMatrix B lam Lv

/-- Definitional formula for `augSurfaceRight`. -/
theorem augSurfaceRight_def {p k₂ n₂ : Type*} (B : Matrix p n₂ ℝ) (lam : ℝ)
    (Lv : Matrix k₂ n₂ ℝ) :
    augSurfaceRight B lam Lv = augCurveMatrix B lam Lv := by rfl

/-- Top block evaluation of `augSurfaceRight`. -/
@[simp, grind =]
theorem augSurfaceRight_inl {p k₂ n₂ : Type*} (B : Matrix p n₂ ℝ) (lam : ℝ)
    (Lv : Matrix k₂ n₂ ℝ) (i : p) (j : n₂) :
    augSurfaceRight B lam Lv (Sum.inl i) j = B i j := by rfl

/-- Bottom block evaluation of `augSurfaceRight`. -/
@[simp, grind =]
theorem augSurfaceRight_inr {p k₂ n₂ : Type*} (B : Matrix p n₂ ℝ) (lam : ℝ)
    (Lv : Matrix k₂ n₂ ℝ) (i : k₂) (j : n₂) :
    augSurfaceRight B lam Lv (Sum.inr i) j = Real.sqrt lam * Lv i j := by rfl

end NormsAndAugmented

/-! ### 3. Block partitions and column-selection operators -/

section BlockOperators

/-- A partition `{U_i}_{i ∈ ι}` of the column index type `α` into pairwise disjoint blocks
covering `Finset.univ`. -/
@[ext]
structure BlockPartition (ι α : Type*) [Fintype α] where
  /-- The block assigned to index `i`. -/
  block : ι → Finset α
  /-- Distinct block indices map to disjoint subsets. -/
  pairwiseDisjoint : Set.PairwiseDisjoint Set.univ block
  /-- Every column index belongs to some block. -/
  cover : ∀ a : α, ∃ i : ι, a ∈ block i

/-- Unique block index containing `a` in a `BlockPartition`. -/
theorem BlockPartition.existsUnique_mem {ι α : Type*} [Fintype α] (P : BlockPartition ι α)
    (a : α) : ∃! i : ι, a ∈ P.block i := by
  obtain ⟨i, hi⟩ := P.cover a
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hji) hj hi

/-- Diagonal column-selection projector `I_{:, S} I_{:, S}ᵀ` (`1` on `S` and `0` off `S`). -/
def colBlockProj {α : Type*} [DecidableEq α] (S : Finset α) : Matrix α α ℝ :=
  Matrix.diagonal fun j ↦ if j ∈ S then 1 else 0

/-- Definitional formula for `colBlockProj`. -/
theorem colBlockProj_def {α : Type*} [DecidableEq α] (S : Finset α) :
    colBlockProj S = Matrix.diagonal fun j ↦ if j ∈ S then 1 else 0 := by rfl

/-- Entrywise evaluation of `colBlockProj`. -/
@[simp, grind =]
theorem colBlockProj_apply {α : Type*} [DecidableEq α] (S : Finset α) (i j : α) :
    colBlockProj S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  rw [colBlockProj_def]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- Diagonal projector `colBlockProj S` is symmetric. -/
@[simp, grind =]
theorem transpose_colBlockProj {α : Type*} [DecidableEq α] (S : Finset α) :
    (colBlockProj S)ᵀ = colBlockProj S := by
  rw [colBlockProj_def, Matrix.diagonal_transpose]

/-- Diagonal projector `colBlockProj S` is idempotent. -/
@[simp, grind =]
theorem colBlockProj_mul_self {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    colBlockProj S * colBlockProj S = colBlockProj S := by
  rw [colBlockProj_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext j; split_ifs <;> simp

/-- Column submatrix `M_{:, S}` indexed by subtype `S`. -/
def colBlockSubmatrix {m α : Type*} (M : Matrix m α ℝ) (S : Finset α) : Matrix m S ℝ :=
  M.submatrix id Subtype.val

/-- Definitional formula for `colBlockSubmatrix`. -/
theorem colBlockSubmatrix_def {m α : Type*} (M : Matrix m α ℝ) (S : Finset α) :
    colBlockSubmatrix M S = M.submatrix id Subtype.val := by rfl

/-- Entrywise evaluation of `colBlockSubmatrix`. -/
@[simp, grind =]
theorem colBlockSubmatrix_apply {m α : Type*} (M : Matrix m α ℝ) (S : Finset α) (i : m)
    (j : S) : colBlockSubmatrix M S i j = M i j.1 := by rfl

end BlockOperators

/-! ### 4. Tikhonov solutions, energy norm, spectral eigenvalues, and difference matrix -/

section TikhonovAndDifference

/-- Closed-form curve Tikhonov solution `p*(λ) = (Aᵀ A + λ Γᵀ Γ)⁻¹ Aᵀ q`. -/
noncomputable def curveTikhonovSol {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (Γ : Matrix k n ℝ) (q : m → ℝ) (lam : ℝ) : n → ℝ :=
  (Aᵀ * A + lam • (Γᵀ * Γ))⁻¹ *ᵥ (Aᵀ *ᵥ q)

/-- Definitional formula for `curveTikhonovSol`. -/
theorem curveTikhonovSol_def {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (Γ : Matrix k n ℝ) (q : m → ℝ) (lam : ℝ) :
    curveTikhonovSol A Γ q lam = (Aᵀ * A + lam • (Γᵀ * Γ))⁻¹ *ᵥ (Aᵀ *ᵥ q) := by rfl

/-- Closed-form surface Tikhonov solution
`P*(λ) = (Aᵀ A + λ L_uᵀ L_u)⁻¹ (Aᵀ Q B) (Bᵀ B + λ L_vᵀ L_v)⁻¹`. -/
noncomputable def surfaceTikhonovSol {m p k₁ k₂ n₁ n₂ : Type*} [Fintype m] [Fintype p]
    [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix p n₂ ℝ) (Lu : Matrix k₁ n₁ ℝ) (Lv : Matrix k₂ n₂ ℝ)
    (Q : Matrix m p ℝ) (lam : ℝ) : Matrix n₁ n₂ ℝ :=
  (Aᵀ * A + lam • (Luᵀ * Lu))⁻¹ * (Aᵀ * Q * B) * (Bᵀ * B + lam • (Lvᵀ * Lv))⁻¹

/-- Definitional formula for `surfaceTikhonovSol`. -/
theorem surfaceTikhonovSol_def {m p k₁ k₂ n₁ n₂ : Type*} [Fintype m] [Fintype p]
    [Fintype k₁] [Fintype k₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix p n₂ ℝ) (Lu : Matrix k₁ n₁ ℝ) (Lv : Matrix k₂ n₂ ℝ)
    (Q : Matrix m p ℝ) (lam : ℝ) :
    surfaceTikhonovSol A B Lu Lv Q lam =
      (Aᵀ * A + lam • (Luᵀ * Lu))⁻¹ * (Aᵀ * Q * B) * (Bᵀ * B + lam • (Lvᵀ * Lv))⁻¹ := by rfl

/-- Transformed Tikhonov solution `p̂* = (Qᵀ Q + λ I)⁻¹ Qᵀ q^e`. -/
noncomputable def tikhonovTransformedSol {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (qNoisy : m → ℝ) (lam : ℝ) : n → ℝ :=
  (Qᵀ * Q + lam • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Qᵀ *ᵥ qNoisy)

/-- Definitional formula for `tikhonovTransformedSol`. -/
theorem tikhonovTransformedSol_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (qNoisy : m → ℝ) (lam : ℝ) :
    tikhonovTransformedSol Q qNoisy lam =
      (Qᵀ * Q + lam • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Qᵀ *ᵥ qNoisy) := by rfl

/-- Identification with `Matrix.tikhonovMatrix`: `tikhonovTransformedSol Q qNoisy lam` equals
`Q.tikhonovMatrix lam *ᵥ qNoisy`. -/
theorem tikhonovTransformedSol_eq_tikhonovMatrix_mulVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Q : Matrix m n ℝ) (qNoisy : m → ℝ) (lam : ℝ) :
    tikhonovTransformedSol Q qNoisy lam = Q.tikhonovMatrix lam *ᵥ qNoisy := by
  rw [tikhonovTransformedSol_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec]
  simp

/-- Regularized energy norm squared `‖u‖_λ² = ‖Q *ᵥ u‖₂² + λ ‖u‖₂²`. -/
def lambdaNormSq {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) (lam : ℝ)
    (u : n → ℝ) : ℝ :=
  euclidNormSq (Q *ᵥ u) + lam * euclidNormSq u

/-- Definitional formula for `lambdaNormSq`. -/
theorem lambdaNormSq_def {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) (lam : ℝ)
    (u : n → ℝ) : lambdaNormSq Q lam u = euclidNormSq (Q *ᵥ u) + lam * euclidNormSq u := by rfl

/-- Nonnegativity of `lambdaNormSq` for `0 ≤ lam`. -/
theorem lambdaNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : n → ℝ) : 0 ≤ lambdaNormSq Q lam u :=
  add_nonneg (euclidNormSq_nonneg _) (mul_nonneg hlam (euclidNormSq_nonneg _))

/-- Strictly positive `lambdaNormSq Q lam u` when `0 < lam` and `u ≠ 0`. -/
theorem lambdaNormSq_pos {m n : Type*} [Fintype m] [Fintype n] (Q : Matrix m n ℝ) {lam : ℝ}
    (hlam : 0 < lam) {u : n → ℝ} (hu : u ≠ 0) : 0 < lambdaNormSq Q lam u := by
  have hne : ∃ i : n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i, hi⟩ := hne
  have hsq : 0 < euclidNormSq u :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact add_pos_of_nonneg_of_pos (euclidNormSq_nonneg _) (mul_pos hlam hsq)

/-- Sorted eigenvalues `ρ_0 ≥ ρ_1 ≥ ... ≥ ρ_{n-1} ≥ 0` of `Qᵀ Q`. -/
noncomputable def spectralEigenvalue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) : ℝ :=
  Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_conjTranspose_mul_self Q) k

/-- Definitional formula for `spectralEigenvalue`. -/
theorem spectralEigenvalue_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) :
    spectralEigenvalue Q k =
      Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_conjTranspose_mul_self Q) k := by rfl

/-- Nonnegativity of `spectralEigenvalue Q k`. -/
theorem spectralEigenvalue_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) (k : Fin (Fintype.card n)) : 0 ≤ spectralEigenvalue Q k := by
  have hPSD : (Qᴴ * Q).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q
  have hnonneg := hPSD.eigenvalues_nonneg
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k)
  simpa [spectralEigenvalue, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hnonneg

/-- Antitonicity of `spectralEigenvalue Q`: `ρ_0 ≥ ρ_1 ≥ ...`. -/
theorem spectralEigenvalue_antitone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℝ) : Antitone (spectralEigenvalue Q) :=
  Matrix.IsHermitian.eigenvalues₀_antitone (Matrix.isHermitian_conjTranspose_mul_self Q)

/-- Scaled 1D Dirichlet second-order finite-difference matrix `Γ = C · tridiag(1, -2, 1)`,
expressed via `Matrix.poissonTridiag` as `(-C) • Matrix.poissonTridiag N`. -/
def dirichletDiff2 (N : ℕ) (C : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (-C) • Matrix.poissonTridiag N

/-- Definitional formula for `dirichletDiff2`. -/
theorem dirichletDiff2_def (N : ℕ) (C : ℝ) :
    dirichletDiff2 N C = (-C) • Matrix.poissonTridiag N := by rfl

/-- Entrywise evaluation of `dirichletDiff2`. -/
@[simp, grind =]
theorem dirichletDiff2_apply (N : ℕ) (C : ℝ) (i j : Fin N) :
    dirichletDiff2 N C i j =
      if i = j then -2 * C
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then C
      else 0 := by
  rw [dirichletDiff2_def, Matrix.smul_apply, Matrix.poissonTridiag_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · simp
    ring
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [hij, hval, ↓reduceIte]
    split_ifs <;> ring

/-- Negating `dirichletDiff2 N C` yields `C • Matrix.poissonTridiag N`. -/
theorem neg_dirichletDiff2 (N : ℕ) (C : ℝ) :
    -dirichletDiff2 N C = C • Matrix.poissonTridiag N := by
  rw [dirichletDiff2_def, neg_smul, neg_neg]

/-- `dirichletDiff2 N C` is symmetric. -/
theorem isSymm_dirichletDiff2 (N : ℕ) (C : ℝ) : (dirichletDiff2 N C).IsSymm := by
  rw [dirichletDiff2_def]
  exact (Matrix.isSymm_poissonTridiag N).smul (-C)

end TikhonovAndDifference

end Papers.arxiv_2506_03526
