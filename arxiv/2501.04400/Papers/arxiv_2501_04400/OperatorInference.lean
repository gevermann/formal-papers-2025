module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Physics-Informed Snapshot Assembly, Galerkin Projection, and Operator Inference

This module formalizes the full-order quadratic dynamical structure, Proper Orthogonal
Decomposition (POD) snapshot projection and span confinement, intrusive Galerkin projection, and
non-intrusive Operator Inference (OpInf) least-squares formulation from
Leonidas Gkimisis, Nicole Aretz, Marco Tezzele, Thomas Richter, Peter Benner, and Karen E. Willcox,
*Non-intrusive reduced-order modeling for dynamical systems with spatially localized features*
(`arXiv:2501.04400`), inside `namespace Papers.«arxiv-2501.04400»`:

1. **Snapshot matrices, vector Kronecker products, and quadratic dynamics**:
   discrete snapshot assembly (`Papers.«arxiv-2501.04400».snapshotMatrix`,
   `Papers.«arxiv-2501.04400».timeSnapshotMatrix`),
   the vector Kronecker product (`Papers.«arxiv-2501.04400».vecKron`) with Kronecker mixed-product
   covariance
   and `Matrix.khatriRao` column identification, and the quadratic polynomial vector field and
   continuous-time trajectory predicates (`Papers.«arxiv-2501.04400».quadVectorField`,
   `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`,
   `Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`).
2. **SVD low-rank truncation, POD projection, and prediction span confinement**:
   reduced snapshot coordinates (`Papers.«arxiv-2501.04400».reducedSnapshots`) and orthogonal
   reconstruction
   (`Papers.«arxiv-2501.04400».podReconstruct`), Euclidean best-approximation optimality and the
   Pythagorean
   residual identity under `Matrix.IsUnitaryCols`, rectangular Mirsky–Eckart–Young Frobenius
   optimality via `Matrix.truncatedSVD`, and subspace span confinement together with general and
   concrete `Fin 2` uniform positive error lower bounds for out-of-span target states.
3. **Intrusive Galerkin projection of quadratic full-order systems**:
   reduced operators (`Papers.«arxiv-2501.04400».galerkinLinear`,
   `Papers.«arxiv-2501.04400».galerkinQuad`,
   `Papers.«arxiv-2501.04400».galerkinInput`, `Papers.«arxiv-2501.04400».galerkinConst`), exact
   commutation of projection
   with `Papers.«arxiv-2501.04400».quadVectorField` on `V *ᵥ xHat`, and preservation of
   continuous-time
   quadratic trajectories along orthonormal-column ansatz trajectories `x(t) = V *ᵥ xHat(t)`.
4. **Operator Inference least-squares formulation, closed-form normal equations, and recovery**:
   stacked operator and design matrices (`Papers.«arxiv-2501.04400».OpInfIdx`,
   `Papers.«arxiv-2501.04400».opInfOperator`,
   `Papers.«arxiv-2501.04400».opInfOperatorLinearEquiv`, `Papers.«arxiv-2501.04400».opInfDesign`),
   exact columnwise
   evaluation against `Papers.«arxiv-2501.04400».quadVectorField`, the squared Frobenius objective
   (`Papers.«arxiv-2501.04400».opInfObjective`) bridged to `Matrix.IsMatrixLeastSquaresSol`,
   normal-equation
   characterization, closed-form Moore–Penrose and full-row-rank normal-equation solutions, and
   exact non-intrusive recovery of the intrusive Galerkin operators under full row rank of the
   design matrix, accompanied by a non-degenerate `Fin 2` inhabitation witness and rank-deficient
   non-uniqueness sharpness witness.

## Main declarations

- `Papers.«arxiv-2501.04400».snapshotMatrix`, `Papers.«arxiv-2501.04400».timeSnapshotMatrix`,
  `Papers.«arxiv-2501.04400».transpose_mul_snapshotMatrix`, `Papers.«arxiv-2501.04400».vecKron`,
  `Papers.«arxiv-2501.04400».kronecker_mulVec_vecKron`, `Papers.«arxiv-2501.04400».khatriRao_col`.
- `Papers.«arxiv-2501.04400».quadVectorField`, `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`,
  `Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`,
  `Papers.«arxiv-2501.04400».isQuadTrajectoryOn_zero_iff_isLinearTrajectoryOn`.
- `Papers.«arxiv-2501.04400».reducedSnapshots`, `Papers.«arxiv-2501.04400».podReconstruct`,
  `Papers.«arxiv-2501.04400».norm_sub_mulVec_sq_eq_add`,
  `Papers.«arxiv-2501.04400».norm_sq_eq_norm_transpose_mulVec_sq_add`,
  `Papers.«arxiv-2501.04400».norm_sub_podReconstruct_le`,
  `Papers.«arxiv-2501.04400».norm_sub_mul_transpose_mulVec_le`,
  `Papers.«arxiv-2501.04400».frobenius_norm_sub_truncatedSVD_le_of_rank_le`,
  `Papers.«arxiv-2501.04400».frobenius_norm_sub_truncatedSVD_le_mul_reducedSnapshots`,
  `Papers.«arxiv-2501.04400».mulVec_mem_range_mulVecLin`,
  `Papers.«arxiv-2501.04400».mulVec_mem_range_of_range_le`,
  `Papers.«arxiv-2501.04400».exists_not_mem_range_and_pos_lower_bound_fin_two`.
- `Papers.«arxiv-2501.04400».galerkinLinear`, `Papers.«arxiv-2501.04400».galerkinQuad`,
  `Papers.«arxiv-2501.04400».galerkinInput`,
  `Papers.«arxiv-2501.04400».galerkinConst`,
  `Papers.«arxiv-2501.04400».transpose_mulVec_quadVectorField`,
  `Papers.«arxiv-2501.04400».isQuadTrajectoryOn_galerkin_of_mulVec`.
- `Papers.«arxiv-2501.04400».OpInfIdx`, `Papers.«arxiv-2501.04400».card_opInfIdx`,
  `Papers.«arxiv-2501.04400».opInfOperator`,
  `Papers.«arxiv-2501.04400».opInfLinearBlock`, `Papers.«arxiv-2501.04400».opInfQuadBlock`,
  `Papers.«arxiv-2501.04400».opInfInputBlock`,
  `Papers.«arxiv-2501.04400».opInfConstBlock`, `Papers.«arxiv-2501.04400».opInfOperatorLinearEquiv`,
  `Papers.«arxiv-2501.04400».opInfDesign`,
  `Papers.«arxiv-2501.04400».col_opInfOperator_mul_opInfDesign`.
- `Papers.«arxiv-2501.04400».opInfObjective`,
  `Papers.«arxiv-2501.04400».opInfObjective_eq_frobenius_norm_sq`,
  `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_isMatrixLeastSquaresSol`,
  `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_normal_eq`,
  `Papers.«arxiv-2501.04400».opInfObjective_mul_pinv_le`,
  `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_eq_closed_form`,
  `Papers.«arxiv-2501.04400».existsUnique_opInfObjective_minimizer`,
  `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_eq_galerkin`,
  `Papers.«arxiv-2501.04400».closed_form_opInfDesign_eq_galerkin`,
  `Papers.«arxiv-2501.04400».exists_opInf_exact_galerkin_recovery_fin_two`.

## Source correspondence

- `sfom_opinf.tex` (`arXiv:2501.04400`),
  Section `\label{sec:methods}`:
  - `\label{snapshots}`: `Papers.«arxiv-2501.04400».snapshotMatrix`,
    `Papers.«arxiv-2501.04400».timeSnapshotMatrix`,
    `Papers.«arxiv-2501.04400».transpose_mul_snapshotMatrix`.
  - `\label{fom_structure}`: `Papers.«arxiv-2501.04400».vecKron`,
    `Papers.«arxiv-2501.04400».kronecker_mulVec_vecKron`,
    `Papers.«arxiv-2501.04400».quadVectorField`, `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`,
    `Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`.
  - `\label{OpInf}`, `\label{svd}`: `Papers.«arxiv-2501.04400».reducedSnapshots`,
    `Papers.«arxiv-2501.04400».podReconstruct`,
    `Papers.«arxiv-2501.04400».norm_sq_eq_norm_transpose_mulVec_sq_add`,
    `Papers.«arxiv-2501.04400».norm_sub_podReconstruct_le`,
    `Papers.«arxiv-2501.04400».frobenius_norm_sub_truncatedSVD_le_of_rank_le`,
    `Papers.«arxiv-2501.04400».frobenius_norm_sub_truncatedSVD_le_mul_reducedSnapshots`,
    `Papers.«arxiv-2501.04400».mulVec_mem_range_mulVecLin`,
    `Papers.«arxiv-2501.04400».mulVec_mem_range_of_range_le`,
    `Papers.«arxiv-2501.04400».exists_not_mem_range_and_pos_lower_bound_fin_two`.
  - `\label{rom_structure}`: `Papers.«arxiv-2501.04400».galerkinLinear`,
    `Papers.«arxiv-2501.04400».galerkinQuad`,
    `Papers.«arxiv-2501.04400».galerkinInput`, `Papers.«arxiv-2501.04400».galerkinConst`,
    `Papers.«arxiv-2501.04400».transpose_mulVec_quadVectorField`,
    `Papers.«arxiv-2501.04400».isQuadTrajectoryOn_galerkin_of_mulVec`.
  - `\label{opinf}`, `\label{opinf_operators}`: `Papers.«arxiv-2501.04400».OpInfIdx`,
    `Papers.«arxiv-2501.04400».opInfOperator`, `Papers.«arxiv-2501.04400».opInfOperatorLinearEquiv`,
    `Papers.«arxiv-2501.04400».opInfDesign`,
    `Papers.«arxiv-2501.04400».col_opInfOperator_mul_opInfDesign`,
    `Papers.«arxiv-2501.04400».opInfObjective`,
    `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_normal_eq`,
    `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_eq_closed_form`,
    `Papers.«arxiv-2501.04400».forall_opInfObjective_le_iff_eq_galerkin`,
    `Papers.«arxiv-2501.04400».closed_form_opInfDesign_eq_galerkin`.
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace

namespace Papers.arxiv_2501_04400

/-! ### 1. Snapshot assembly, vector Kronecker product, and quadratic FOM dynamics -/

section SnapshotsAndVecKron

/-- Assembles a family of vectors `x : τ → n → ℝ` indexed by `τ` as the columns of a snapshot
matrix in `Matrix n τ ℝ`. -/
def snapshotMatrix {τ n : Type*} (x : τ → n → ℝ) : Matrix n τ ℝ :=
  Matrix.of fun i s ↦ x s i

/-- Definitional expansion of `Papers.«arxiv-2501.04400».snapshotMatrix`. -/
theorem snapshotMatrix_def {τ n : Type*} (x : τ → n → ℝ) :
    snapshotMatrix x = Matrix.of fun i s ↦ x s i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».snapshotMatrix`. -/
@[simp, grind =] theorem snapshotMatrix_apply {τ n : Type*} (x : τ → n → ℝ) (i : n) (s : τ) :
    snapshotMatrix x i s = x s i := rfl

/-- Extracting column `s` of `snapshotMatrix x` recovers the snapshot vector `x s`. -/
@[simp, grind =] theorem snapshotMatrix_col {τ n : Type*} (x : τ → n → ℝ) (s : τ) :
    (snapshotMatrix x).col s = x s := rfl

/-- Assembling the zero snapshot family yields the zero matrix. -/
@[simp, grind =] theorem snapshotMatrix_zero {τ n : Type*} :
    snapshotMatrix (0 : τ → n → ℝ) = 0 := by ext i s; simp

/-- Snapshot matrix assembly preserves addition of snapshot families. -/
theorem snapshotMatrix_add {τ n : Type*} (x y : τ → n → ℝ) :
    snapshotMatrix (x + y) = snapshotMatrix x + snapshotMatrix y := by ext i s; simp

/-- Snapshot matrix assembly preserves subtraction of snapshot families. -/
theorem snapshotMatrix_sub {τ n : Type*} (x y : τ → n → ℝ) :
    snapshotMatrix (x - y) = snapshotMatrix x - snapshotMatrix y := by ext i s; simp

/-- Snapshot matrix assembly is homogeneous with respect to real scalar multiplication. -/
theorem snapshotMatrix_smul {τ n : Type*} (a : ℝ) (x : τ → n → ℝ) :
    snapshotMatrix (a • x) = a • snapshotMatrix x := by ext i s; simp

/-- Left multiplication of `snapshotMatrix x` by `M` acts columnwise via `M *ᵥ x s`. -/
theorem mul_snapshotMatrix {m n τ : Type*} [Fintype n] (M : Matrix m n ℝ) (x : τ → n → ℝ) :
    M * snapshotMatrix x = snapshotMatrix (fun s ↦ M *ᵥ x s) := by
  ext i s; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Projecting `snapshotMatrix x` on the left by `Vᵀ` assembles `fun s ↦ Vᵀ *ᵥ x s`. -/
theorem transpose_mul_snapshotMatrix {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ)
    (x : τ → n → ℝ) :
    Vᵀ * snapshotMatrix x = snapshotMatrix (fun s ↦ Vᵀ *ᵥ x s) :=
  mul_snapshotMatrix Vᵀ x

/-- Samples a continuous-time trajectory `x : ℝ → n → ℝ` at sample times `t : τ → ℝ` into a
snapshot matrix in `Matrix n τ ℝ`. -/
def timeSnapshotMatrix {τ n : Type*} (x : ℝ → n → ℝ) (t : τ → ℝ) : Matrix n τ ℝ :=
  snapshotMatrix (fun s ↦ x (t s))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».timeSnapshotMatrix`. -/
theorem timeSnapshotMatrix_def {τ n : Type*} (x : ℝ → n → ℝ) (t : τ → ℝ) :
    timeSnapshotMatrix x t = snapshotMatrix (fun s ↦ x (t s)) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».timeSnapshotMatrix`. -/
@[simp, grind =] theorem timeSnapshotMatrix_apply {τ n : Type*} (x : ℝ → n → ℝ) (t : τ → ℝ)
    (i : n) (s : τ) : timeSnapshotMatrix x t i s = x (t s) i := rfl

/-- Column `s` of `timeSnapshotMatrix x t` equals the trajectory value `x (t s)`. -/
@[simp, grind =] theorem timeSnapshotMatrix_col {τ n : Type*} (x : ℝ → n → ℝ) (t : τ → ℝ) (s : τ) :
    (timeSnapshotMatrix x t).col s = x (t s) := rfl

/-- Sampling the zero trajectory yields the zero snapshot matrix. -/
@[simp, grind =] theorem timeSnapshotMatrix_zero {τ n : Type*} (t : τ → ℝ) :
    timeSnapshotMatrix (0 : ℝ → n → ℝ) t = 0 := by ext i s; simp

/-- Time-sampled snapshot assembly is additive in the trajectory. -/
theorem timeSnapshotMatrix_add {τ n : Type*} (x y : ℝ → n → ℝ) (t : τ → ℝ) :
    timeSnapshotMatrix (x + y) t = timeSnapshotMatrix x t + timeSnapshotMatrix y t := by
  ext i s; simp

/-- Time-sampled snapshot assembly commutes with scalar multiplication. -/
theorem timeSnapshotMatrix_smul {τ n : Type*} (a : ℝ) (x : ℝ → n → ℝ) (t : τ → ℝ) :
    timeSnapshotMatrix (a • x) t = a • timeSnapshotMatrix x t := by ext i s; simp

/-- Left projection of `timeSnapshotMatrix x t` by `Vᵀ` equals the time-sampled snapshot matrix of
the projected trajectory `fun τ_val ↦ Vᵀ *ᵥ x τ_val`. -/
theorem transpose_mul_timeSnapshotMatrix {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ)
    (x : ℝ → n → ℝ) (t : τ → ℝ) :
    Vᵀ * timeSnapshotMatrix x t = timeSnapshotMatrix (fun τ_val ↦ Vᵀ *ᵥ x τ_val) t :=
  transpose_mul_snapshotMatrix V (fun s ↦ x (t s))

/-- The **vector Kronecker product** `x ⊗ y : m × n → R` of two vectors `x : m → R` and
`y : n → R`, defined entrywise by `(i, j) ↦ x i * y j`. -/
def vecKron {m n R : Type*} [Mul R] (x : m → R) (y : n → R) : m × n → R := fun p ↦ x p.1 * y p.2

/-- Definitional expansion of `Papers.«arxiv-2501.04400».vecKron`. -/
theorem vecKron_def {m n R : Type*} [Mul R] (x : m → R) (y : n → R) :
    vecKron x y = fun p ↦ x p.1 * y p.2 := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».vecKron`. -/
@[simp, grind =] theorem vecKron_apply {m n R : Type*} [Mul R] (x : m → R) (y : n → R)
    (p : m × n) : vecKron x y p = x p.1 * y p.2 := rfl

/-- Zero on the left annihilates `Papers.«arxiv-2501.04400».vecKron`. -/
@[simp, grind =] theorem vecKron_zero_left {m n R : Type*} [MulZeroClass R] (y : n → R) :
    vecKron (0 : m → R) y = 0 := by ext p; simp

/-- Zero on the right annihilates `Papers.«arxiv-2501.04400».vecKron`. -/
@[simp, grind =] theorem vecKron_zero_right {m n R : Type*} [MulZeroClass R] (x : m → R) :
    vecKron x (0 : n → R) = 0 := by ext p; simp

/-- Left additivity of `Papers.«arxiv-2501.04400».vecKron`. -/
theorem vecKron_add_left {m n R : Type*} [Distrib R] (x₁ x₂ : m → R) (y : n → R) :
    vecKron (x₁ + x₂) y = vecKron x₁ y + vecKron x₂ y := by ext p; simp [add_mul]

/-- Right additivity of `Papers.«arxiv-2501.04400».vecKron`. -/
theorem vecKron_add_right {m n R : Type*} [Distrib R] (x : m → R) (y₁ y₂ : n → R) :
    vecKron x (y₁ + y₂) = vecKron x y₁ + vecKron x y₂ := by ext p; simp [mul_add]

/-- Left scalar homogeneity of `Papers.«arxiv-2501.04400».vecKron`. -/
theorem vecKron_smul_left {m n R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (a : S) (x : m → R) (y : n → R) :
    vecKron (a • x) y = a • vecKron x y := by ext p; simp [smul_mul_assoc]

/-- Right scalar homogeneity of `Papers.«arxiv-2501.04400».vecKron`. -/
theorem vecKron_smul_right {m n R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (a : S) (x : m → R) (y : n → R) :
    vecKron x (a • y) = a • vecKron x y := by ext p; simp [mul_smul_comm]

/-- **Mixed-product covariance for the vector Kronecker product**: over any commutative semiring
`R`, `(A ⊗ₖ B) *ᵥ vecKron x y = vecKron (A *ᵥ x) (B *ᵥ y)`. -/
theorem kronecker_mulVec_vecKron {l m n p R : Type*} [CommSemiring R] [Fintype m] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (x : m → R) (y : p → R) :
    (A ⊗ₖ B) *ᵥ vecKron x y = vecKron (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, vecKron_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Each column `s` of `X.khatriRao Y` equals `vecKron (X.col s) (Y.col s)`. -/
@[simp, grind =] theorem khatriRao_col {m n τ R : Type*} [Mul R] (X : Matrix m τ R)
    (Y : Matrix n τ R) (s : τ) : (X.khatriRao Y).col s = vecKron (X.col s) (Y.col s) := by
  ext p; simp

/-- The Khatri–Rao product of two snapshot matrices assembles the snapshot-wise vector Kronecker
products. -/
theorem khatriRao_snapshotMatrix {m n τ : Type*} (x : τ → m → ℝ) (y : τ → n → ℝ) :
    (snapshotMatrix x).khatriRao (snapshotMatrix y) =
      snapshotMatrix (fun s ↦ vecKron (x s) (y s)) := by ext p s; simp

end SnapshotsAndVecKron

section QuadDynamics

/-- Unbundled **quadratic polynomial vector field**
`A *ᵥ x + H *ᵥ (x ⊗ x) + B *ᵥ u + c` on state `x : n → ℝ` and control input `u : k → ℝ`. -/
def quadVectorField {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) : n → ℝ :=
  A *ᵥ x + H *ᵥ vecKron x x + B *ᵥ u + c

/-- Definitional expansion of `Papers.«arxiv-2501.04400».quadVectorField`. -/
theorem quadVectorField_def {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ) (x : n → ℝ) (u : k → ℝ) :
    quadVectorField A H B c x u = A *ᵥ x + H *ᵥ vecKron x x + B *ᵥ u + c := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2501.04400».quadVectorField`. -/
@[simp, grind =] theorem quadVectorField_apply {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ) (x : n → ℝ)
    (u : k → ℝ) (i : n) :
    quadVectorField A H B c x u i = (A *ᵥ x) i + (H *ᵥ vecKron x x) i + (B *ᵥ u) i + c i := rfl

/-- Autonomous linear specialization of `Papers.«arxiv-2501.04400».quadVectorField` when `H = 0`, `B
= 0`, and
`c = 0`. -/
@[simp, grind =] theorem quadVectorField_zero_quad_input_const {n k : Type*} [Fintype n]
    [Fintype k] (A : Matrix n n ℝ) (x : n → ℝ) (u : k → ℝ) :
    quadVectorField A 0 (0 : Matrix n k ℝ) 0 x u = A *ᵥ x := by ext i; simp

/-- `Papers.«arxiv-2501.04400».quadVectorField` vanishes identically when all four system operators
are zero. -/
@[grind =] theorem quadVectorField_zero_operators {n k : Type*} [Fintype n] [Fintype k]
    (x : n → ℝ) (u : k → ℝ) :
    quadVectorField (0 : Matrix n n ℝ) 0 (0 : Matrix n k ℝ) 0 x u = 0 := by ext i; simp

/-- Evaluating `Papers.«arxiv-2501.04400».quadVectorField` at zero state and zero input returns `c`.
-/
@[simp, grind =] theorem quadVectorField_at_zero {n k : Type*} [Fintype n] [Fintype k]
    (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ) :
    quadVectorField A H B c 0 0 = c := by ext i; simp

/-- Continuous-time trajectory predicate stating that `x : ℝ → n → ℝ` satisfies the componentwise
differential equation `dx_i/dt(t) = quadVectorField A H B c (x t) (u t) i` for every `t ∈ S`. -/
def IsQuadTrajectoryOn {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ)
    (u : ℝ → k → ℝ) (x : ℝ → n → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) (quadVectorField A H B c (x t) (u t) i) t

/-- Definitional unfolding of `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`. -/
theorem isQuadTrajectoryOn_def {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ) (c : n → ℝ)
    (u : ℝ → k → ℝ) (x : ℝ → n → ℝ) (S : Set ℝ) :
    IsQuadTrajectoryOn A H B c u x S ↔
      ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) (quadVectorField A H B c (x t) (u t) i) t :=
  Iff.rfl

/-- Simplification characterization of `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`. -/
@[simp, grind =] theorem isQuadTrajectoryOn_iff {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ}
    {u : ℝ → k → ℝ} {x : ℝ → n → ℝ} {S : Set ℝ} :
    IsQuadTrajectoryOn A H B c u x S ↔
      ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) (quadVectorField A H B c (x t) (u t) i) t :=
  Iff.rfl

/-- Restricting the time domain preserves `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn`. -/
theorem IsQuadTrajectoryOn.mono {n k : Type*} [Fintype n] [Fintype k] {A : Matrix n n ℝ}
    {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ}
    {u : ℝ → k → ℝ} {x : ℝ → n → ℝ} {S₁ S₂ : Set ℝ}
    (htraj : IsQuadTrajectoryOn A H B c u x S₂) (hS : S₁ ⊆ S₂) :
    IsQuadTrajectoryOn A H B c u x S₁ :=
  fun t ht i ↦ htraj t (hS ht) i

/-- Continuous-time autonomous linear trajectory predicate `dx_i/dt(t) = (A *ᵥ x t) i` on `S`. -/
def IsLinearTrajectoryOn {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : ℝ → n → ℝ)
    (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t

/-- Definitional unfolding of `Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`. -/
theorem isLinearTrajectoryOn_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : ℝ → n → ℝ)
    (S : Set ℝ) :
    IsLinearTrajectoryOn A x S ↔ ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t :=
  Iff.rfl

/-- Simplification characterization of `Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`. -/
@[simp, grind =] theorem isLinearTrajectoryOn_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {x : ℝ → n → ℝ} {S : Set ℝ} :
    IsLinearTrajectoryOn A x S ↔ ∀ t ∈ S, ∀ i : n, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t :=
  Iff.rfl

/-- When `H = 0`, `B = 0`, and `c = 0`, `Papers.«arxiv-2501.04400».IsQuadTrajectoryOn` specializes
to
`Papers.«arxiv-2501.04400».IsLinearTrajectoryOn`. -/
@[grind =] theorem isQuadTrajectoryOn_zero_iff_isLinearTrajectoryOn {n k : Type*}
    [Fintype n] [Fintype k] (A : Matrix n n ℝ) (u : ℝ → k → ℝ) (x : ℝ → n → ℝ) (S : Set ℝ) :
    IsQuadTrajectoryOn A 0 (0 : Matrix n k ℝ) 0 u x S ↔ IsLinearTrajectoryOn A x S := by simp

/-- For any scalar rate `a : ℝ` and initial state `x₀ : n → ℝ`, the exponential curve
`t ↦ Real.exp (a * t) • x₀` solves `IsLinearTrajectoryOn (a • 1) · Set.univ`. -/
theorem isLinearTrajectoryOn_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (x₀ : n → ℝ) :
    IsLinearTrajectoryOn (a • (1 : Matrix n n ℝ)) (fun t ↦ Real.exp (a * t) • x₀) Set.univ := by
  intro t _ i
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul a).exp
  convert hexp.mul_const (x₀ i) using 1
  simp [Matrix.smul_mulVec, mul_comm, mul_left_comm]

end QuadDynamics

/-! ### 2. SVD low-rank truncation, POD projection, and prediction span confinement -/

section PodProjectionAndSpanConfinement

/-- Projects a full-order snapshot matrix `X : Matrix n τ ℝ` onto reduced coordinates via a
reduced basis `V : Matrix n r ℝ`, yielding `Vᵀ * X : Matrix r τ ℝ`. -/
def reducedSnapshots {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ) (X : Matrix n τ ℝ) :
    Matrix r τ ℝ := Vᵀ * X

/-- Definitional expansion of `Papers.«arxiv-2501.04400».reducedSnapshots`. -/
theorem reducedSnapshots_def {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ) (X : Matrix n τ ℝ) :
    reducedSnapshots V X = Vᵀ * X := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».reducedSnapshots`. -/
@[simp, grind =] theorem reducedSnapshots_apply {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ)
    (X : Matrix n τ ℝ) (j : r) (s : τ) :
    reducedSnapshots V X j s = ∑ i : n, V i j * X i s := by
  simp [reducedSnapshots_def, Matrix.mul_apply]

/-- Column `s` of `reducedSnapshots V X` equals `Vᵀ *ᵥ X.col s`. -/
@[simp, grind =] theorem reducedSnapshots_col {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ)
    (X : Matrix n τ ℝ) (s : τ) : (reducedSnapshots V X).col s = Vᵀ *ᵥ X.col s := by
  ext j; simp [Matrix.mulVec, dotProduct]

/-- Projecting onto the zero basis yields zero reduced snapshots. -/
@[simp, grind =] theorem reducedSnapshots_zero_left {n r τ : Type*} [Fintype n]
    (X : Matrix n τ ℝ) : reducedSnapshots (0 : Matrix n r ℝ) X = 0 := by simp [reducedSnapshots_def]

/-- Projecting the zero snapshot matrix yields zero reduced snapshots. -/
@[simp, grind =] theorem reducedSnapshots_zero_right {n r τ : Type*} [Fintype n]
    (V : Matrix n r ℝ) : reducedSnapshots V (0 : Matrix n τ ℝ) = 0 := by simp [reducedSnapshots_def]

/-- Linearity of `Papers.«arxiv-2501.04400».reducedSnapshots` in the snapshot matrix with respect to
addition. -/
theorem reducedSnapshots_add {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ) (X Y : Matrix n τ ℝ) :
    reducedSnapshots V (X + Y) = reducedSnapshots V X + reducedSnapshots V Y := by
  simp [reducedSnapshots_def, Matrix.mul_add]

/-- Homogeneity of `Papers.«arxiv-2501.04400».reducedSnapshots` in the snapshot matrix. -/
theorem reducedSnapshots_smul {n r τ : Type*} [Fintype n] (V : Matrix n r ℝ) (a : ℝ)
    (X : Matrix n τ ℝ) : reducedSnapshots V (a • X) = a • reducedSnapshots V X := by
  simp [reducedSnapshots_def]

/-- Projecting `snapshotMatrix x` yields `snapshotMatrix (fun s ↦ Vᵀ *ᵥ x s)`. -/
@[simp, grind =] theorem reducedSnapshots_snapshotMatrix {n r τ : Type*} [Fintype n]
    (V : Matrix n r ℝ) (x : τ → n → ℝ) :
    reducedSnapshots V (snapshotMatrix x) = snapshotMatrix (fun s ↦ Vᵀ *ᵥ x s) :=
  transpose_mul_snapshotMatrix V x

/-- Full-state POD reconstruction `(V * Vᵀ) *ᵥ x` of a state vector `x : n → ℝ` with respect to
the basis matrix `V : Matrix n r ℝ`. -/
def podReconstruct {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) (x : n → ℝ) :
    n → ℝ := (V * Vᵀ) *ᵥ x

/-- Definitional expansion of `Papers.«arxiv-2501.04400».podReconstruct`. -/
theorem podReconstruct_def {n r : Type*} [Fintype n] [Fintype r] (V : Matrix n r ℝ) (x : n → ℝ) :
    podReconstruct V x = (V * Vᵀ) *ᵥ x := rfl

/-- `podReconstruct V x` factors as sequential projection and lifting `V *ᵥ (Vᵀ *ᵥ x)`. -/
@[simp, grind =] theorem podReconstruct_eq_mulVec {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) (x : n → ℝ) : podReconstruct V x = V *ᵥ (Vᵀ *ᵥ x) := by
  rw [podReconstruct_def, ← Matrix.mulVec_mulVec]

/-- Full-state POD reconstruction maps `0` to `0`. -/
@[grind =] theorem podReconstruct_zero {n r : Type*} [Fintype n] [Fintype r]
    (V : Matrix n r ℝ) : podReconstruct V (0 : n → ℝ) = 0 := by simp

private lemma transpose_mul_self_of_isUnitaryCols {n r : Type*} [Fintype n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) : Vᵀ * V = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hV

private lemma norm_toLp_mulVec_of_isUnitaryCols {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (z : r → ℝ) :
    ‖WithLp.toLp 2 (V *ᵥ z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
  have hVT := transpose_mul_self_of_isUnitaryCols hV
  have hdot : (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = z ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVT,
      Matrix.one_mulVec]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using hdot

private lemma inner_toLp_mulVec_sub_proj {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) (w : r → ℝ) :
    ⟪WithLp.toLp 2 (V *ᵥ w), WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))⟫_ℝ = 0 := by
  have hVT := transpose_mul_self_of_isUnitaryCols hV
  have hproj : Vᵀ *ᵥ (x - V *ᵥ (Vᵀ *ᵥ x)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec (Vᵀ *ᵥ x) Vᵀ V, hVT, Matrix.one_mulVec, sub_self]
  have hdot : (x - V *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ (V *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hproj, zero_dotProduct]
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hdot

/-- **Orthogonal error decomposition in Euclidean `L₂` norm**: when `V` has orthonormal columns
(`V.IsUnitaryCols`), for every `x : n → ℝ` and every reduced vector `z : r → ℝ`,
`‖x - V *ᵥ z‖₂² = ‖x - V *ᵥ (Vᵀ *ᵥ x)‖₂² + ‖Vᵀ *ᵥ x - z‖₂²`. -/
theorem norm_sub_mulVec_sq_eq_add {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) (z : r → ℝ) :
    ‖WithLp.toLp 2 (x - V *ᵥ z)‖ ^ 2 =
      ‖WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))‖ ^ 2 + ‖WithLp.toLp 2 (Vᵀ *ᵥ x - z)‖ ^ 2 := by
  let rVec : EuclideanSpace ℝ n := WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))
  let dVec : EuclideanSpace ℝ n := WithLp.toLp 2 (V *ᵥ (Vᵀ *ᵥ x - z))
  have hsplit : WithLp.toLp 2 (x - V *ᵥ z) = rVec + dVec :=
    WithLp.ofLp_injective 2 (by ext i; simp [rVec, dVec, Matrix.mulVec_sub])
  have horth : ⟪rVec, dVec⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_toLp_mulVec_sub_proj hV x (Vᵀ *ᵥ x - z)
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_toLp_mulVec_of_isUnitaryCols hV (Vᵀ *ᵥ x - z)]

/-- **Pythagorean residual identity for POD orthogonal projection**: when `V.IsUnitaryCols`,
`‖x‖₂² = ‖Vᵀ *ᵥ x‖₂² + ‖x - V *ᵥ (Vᵀ *ᵥ x)‖₂²` for every state `x : n → ℝ`. -/
theorem norm_sq_eq_norm_transpose_mulVec_sq_add {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 =
      ‖WithLp.toLp 2 (Vᵀ *ᵥ x)‖ ^ 2 + ‖WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))‖ ^ 2 := by
  have h0 := norm_sub_mulVec_sq_eq_add hV x 0
  simp only [Matrix.mulVec_zero, sub_zero] at h0
  linarith

/-- **Euclidean `L₂` best-approximation optimality of POD projection**: when `V.IsUnitaryCols`,
`V *ᵥ (Vᵀ *ᵥ x)` minimizes the Euclidean reconstruction error `‖x - V *ᵥ z‖₂` over all reduced
coordinates `z : r → ℝ`. -/
theorem norm_sub_podReconstruct_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) (z : r → ℝ) :
    ‖WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))‖ ≤ ‖WithLp.toLp 2 (x - V *ᵥ z)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_mulVec_sq_eq_add hV x z]
  linarith [sq_nonneg ‖WithLp.toLp 2 (Vᵀ *ᵥ x - z)‖]

/-- Matrix-product form `(V * Vᵀ) *ᵥ x` of Euclidean `L₂` best-approximation optimality under
`V.IsUnitaryCols`. -/
theorem norm_sub_mul_transpose_mulVec_le {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) (z : r → ℝ) :
    ‖WithLp.toLp 2 (x - (V * Vᵀ) *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (x - V *ᵥ z)‖ := by
  rw [← Matrix.mulVec_mulVec]; exact norm_sub_podReconstruct_le hV x z

/-- Under `V.IsUnitaryCols`, `z : r → ℝ` attains the minimal Euclidean reconstruction error
if and only if `z = Vᵀ *ᵥ x`. -/
theorem norm_sub_mulVec_eq_iff {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (x : n → ℝ) (z : r → ℝ) :
    ‖WithLp.toLp 2 (x - V *ᵥ z)‖ = ‖WithLp.toLp 2 (x - V *ᵥ (Vᵀ *ᵥ x))‖ ↔ z = Vᵀ *ᵥ x := by
  constructor
  · intro heq
    have hsq := norm_sub_mulVec_sq_eq_add hV x z
    rw [heq] at hsq
    have hdiff : ‖WithLp.toLp 2 (Vᵀ *ᵥ x - z)‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (Vᵀ *ᵥ x - z))]
    have hz0 : Vᵀ *ᵥ x - z = 0 := by
      simpa using congrArg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp hdiff)
    exact (sub_eq_zero.mp hz0).symm
  · rintro rfl; rfl

private lemma sub_mul_col_eq {n r τ : Type*} [Fintype r] (X : Matrix n τ ℝ) (V : Matrix n r ℝ)
    (M : Matrix r τ ℝ) (s : τ) :
    (fun i : n ↦ (X - V * M) i s) = X.col s - V *ᵥ M.col s := by
  ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius Pythagorean identity for snapshot projection**: when `V.IsUnitaryCols`,
`‖X‖_F² = ‖reducedSnapshots V X‖_F² + ‖X - V * reducedSnapshots V X‖_F²`. -/
theorem frobenius_norm_sq_eq_reducedSnapshots_add {n r τ : Type*} [Fintype n] [Fintype r]
    [Fintype τ] [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (X : Matrix n τ ℝ) :
    ‖X‖ ^ 2 = ‖reducedSnapshots V X‖ ^ 2 + ‖X - V * reducedSnapshots V X‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Matrix.frobenius_norm_sq_eq_sum_col_norm_sq,
    Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hcol1 : (fun j : r ↦ reducedSnapshots V X j s) = Vᵀ *ᵥ X.col s := reducedSnapshots_col V X s
  rw [hcol1, sub_mul_col_eq, reducedSnapshots_col]
  exact norm_sq_eq_norm_transpose_mulVec_sq_add hV (X.col s)

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `reducedSnapshots V X`** over all reduced coefficient matrices
`Z : Matrix r τ ℝ` when `V.IsUnitaryCols`. -/
theorem frobenius_norm_sub_mul_reducedSnapshots_le {n r τ : Type*} [Fintype n] [Fintype r]
    [Fintype τ] [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (X : Matrix n τ ℝ)
    (Z : Matrix r τ ℝ) :
    ‖X - V * reducedSnapshots V X‖ ≤ ‖X - V * Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq, Matrix.frobenius_norm_sq_eq_sum_col_norm_sq]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [sub_mul_col_eq, sub_mul_col_eq, reducedSnapshots_col]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sub_podReconstruct_le hV (X.col s) (Z.col s)) 2

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius optimality of `X.truncatedSVD r`** over arbitrary rectangular dimensions `n, τ`:
for every `Y : Matrix n τ ℝ` with `Y.rank ≤ r`, `‖X - X.truncatedSVD r‖_F ≤ ‖X - Y‖_F`. -/
theorem frobenius_norm_sub_truncatedSVD_le_of_rank_le {n τ : Type*} [Fintype n] [Fintype τ]
    [DecidableEq τ] (X : Matrix n τ ℝ) {Y : Matrix n τ ℝ} {r : ℕ} (hY : Y.rank ≤ r) :
    ‖X - X.truncatedSVD r‖ ≤ ‖X - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [X.frobenius_norm_sub_truncatedSVD_sq r]
  exact X.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hY

open scoped Matrix.Norms.Frobenius in
/-- **Truncated SVD vs. arbitrary rank-`r` basis reconstruction**: `X.truncatedSVD r` has rank at
most `r` and achieves a Frobenius snapshot approximation error less than or equal to
`V * reducedSnapshots V X` for any `V : Matrix n (Fin r) ℝ`. -/
theorem frobenius_norm_sub_truncatedSVD_le_mul_reducedSnapshots {n τ : Type*} [Fintype n]
    [Fintype τ] [DecidableEq τ] (X : Matrix n τ ℝ) (r : ℕ) (V : Matrix n (Fin r) ℝ) :
    (X.truncatedSVD r).rank ≤ r ∧
      ‖X - X.truncatedSVD r‖ ≤ ‖X - V * reducedSnapshots V X‖ := by
  refine ⟨X.rank_truncatedSVD_le r, frobenius_norm_sub_truncatedSVD_le_of_rank_le X ?_⟩
  calc
    (V * reducedSnapshots V X).rank ≤ V.rank := Matrix.rank_mul_le_left V (reducedSnapshots V X)
    _ ≤ Fintype.card (Fin r) := V.rank_le_card_width
    _ = r := Fintype.card_fin r

/-- **Prediction span confinement (basis level)**: every reconstructed state `V *ᵥ xHat` belongs
to the column space `LinearMap.range V.mulVecLin`. -/
theorem mulVec_mem_range_mulVecLin {n r : Type*} [Fintype r] (V : Matrix n r ℝ) (xHat : r → ℝ) :
    V *ᵥ xHat ∈ LinearMap.range V.mulVecLin := ⟨xHat, rfl⟩

/-- **Prediction span confinement (snapshot span level)**: whenever the columns of `V` lie in the
column space of the training snapshot matrix `X` (`LinearMap.range V.mulVecLin ≤
LinearMap.range X.mulVecLin`), every ROM prediction `V *ᵥ xHat` is confined to
`LinearMap.range X.mulVecLin`. -/
theorem mulVec_mem_range_of_range_le {n r τ : Type*} [Fintype r] [Fintype τ]
    {V : Matrix n r ℝ} {X : Matrix n τ ℝ}
    (hspan : LinearMap.range V.mulVecLin ≤ LinearMap.range X.mulVecLin) (xHat : r → ℝ) :
    V *ᵥ xHat ∈ LinearMap.range X.mulVecLin :=
  hspan (mulVec_mem_range_mulVecLin V xHat)

/-- If the reduced basis factors through the training snapshot matrix as `V = X * W`, then every
prediction `V *ᵥ xHat` lies in `LinearMap.range X.mulVecLin`. -/
theorem mulVec_mem_range_of_eq_mul {n r τ : Type*} [Fintype r] [Fintype τ]
    {V : Matrix n r ℝ} {X : Matrix n τ ℝ} {W : Matrix τ r ℝ} (hV : V = X * W) (xHat : r → ℝ) :
    V *ᵥ xHat ∈ LinearMap.range X.mulVecLin :=
  ⟨W *ᵥ xHat, by rw [hV, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩

/-- Under `V.IsUnitaryCols`, a target state `xTarget : n → ℝ` lies outside
`LinearMap.range V.mulVecLin` if and only if its orthogonal projection residual has strictly
positive Euclidean norm. -/
theorem not_mem_range_iff_pos_proj_error {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) (xTarget : n → ℝ) :
    xTarget ∉ LinearMap.range V.mulVecLin ↔
      0 < ‖WithLp.toLp 2 (xTarget - V *ᵥ (Vᵀ *ᵥ xTarget))‖ := by
  constructor
  · intro hnot
    refine norm_pos_iff.mpr fun h0 ↦ hnot ?_
    have hsub : xTarget - V *ᵥ (Vᵀ *ᵥ xTarget) = 0 := by
      simpa using congrArg (WithLp.ofLp (p := 2)) h0
    exact ⟨Vᵀ *ᵥ xTarget, (sub_eq_zero.mp hsub).symm⟩
  · rintro hpos ⟨z, hz⟩
    rw [← hz, Matrix.mulVecLin_apply] at hpos
    have hVT := transpose_mul_self_of_isUnitaryCols hV
    have hzero : V *ᵥ z - V *ᵥ (Vᵀ *ᵥ (V *ᵥ z)) = 0 := by
      rw [Matrix.mulVec_mulVec z Vᵀ V, hVT, Matrix.one_mulVec, sub_self]
    rw [hzero, WithLp.toLp_zero, norm_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Any target state `xTarget ∉ LinearMap.range V.mulVecLin` for an orthonormal-column basis `V`
incurs a strictly positive uniform Euclidean `L₂` error lower bound across all reduced predictions
`V *ᵥ xHat`. -/
theorem exists_pos_lower_bound_of_not_mem_range {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols) {xTarget : n → ℝ}
    (hx : xTarget ∉ LinearMap.range V.mulVecLin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xHat : r → ℝ, δ ≤ ‖WithLp.toLp 2 (xTarget - V *ᵥ xHat)‖ :=
  ⟨‖WithLp.toLp 2 (xTarget - V *ᵥ (Vᵀ *ᵥ xTarget))‖,
    (not_mem_range_iff_pos_proj_error hV xTarget).mp hx,
    fun xHat ↦ norm_sub_podReconstruct_le hV xTarget xHat⟩

/-- **Concrete `Fin 2` span-confinement witness**: for the rank-`1` orthonormal basis
`V = [1; 0] : Matrix (Fin 2) (Fin 1) ℝ`, the target state `xTarget = ![0, 1]` lies outside
`LinearMap.range V.mulVecLin` and satisfies `1 ≤ ‖xTarget - V *ᵥ xHat‖₂` uniformly for all
`xHat : Fin 1 → ℝ`. -/
theorem exists_not_mem_range_and_pos_lower_bound_fin_two :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℝ) (xTarget : Fin 2 → ℝ) (δ : ℝ),
      V.IsUnitaryCols ∧
        xTarget ∉ LinearMap.range V.mulVecLin ∧
        0 < δ ∧
        ∀ xHat : Fin 1 → ℝ, δ ≤ ‖WithLp.toLp 2 (xTarget - V *ᵥ xHat)‖ := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let xTarget : Fin 2 → ℝ := ![0, 1]
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext a b
    fin_cases a; fin_cases b; simp [V, Matrix.mul_apply]
  have hnot : xTarget ∉ LinearMap.range V.mulVecLin := by
    rintro ⟨z, hz⟩
    have h1 := congrFun hz 1
    simp [V, xTarget, Matrix.mulVec, dotProduct] at h1
  refine ⟨V, xTarget, 1, hV, hnot, zero_lt_one, fun xHat ↦ ?_⟩
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow]
  have hcoord1 : (WithLp.toLp 2 (xTarget - V *ᵥ xHat)).ofLp 1 = 1 := by
    simp [V, xTarget, Matrix.mulVec, dotProduct]
  rw [hcoord1, norm_one, one_pow]
  linarith [sq_nonneg ‖(WithLp.toLp 2 (xTarget - V *ᵥ xHat)).ofLp 0‖]

end PodProjectionAndSpanConfinement

/-! ### 3. Intrusive Galerkin projection of quadratic full-order systems -/

section GalerkinProjection

/-- Intrusive Galerkin linear reduced operator `Vᵀ * A * V : Matrix r r ℝ`. -/
def galerkinLinear {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (A : Matrix n n ℝ) :
    Matrix r r ℝ := Vᵀ * A * V

/-- Definitional expansion of `Papers.«arxiv-2501.04400».galerkinLinear`. -/
theorem galerkinLinear_def {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (A : Matrix n n ℝ) :
    galerkinLinear V A = Vᵀ * A * V := rfl

/-- Galerkin projection of the zero linear operator is zero. -/
@[simp, grind =] theorem galerkinLinear_zero {n r : Type*} [Fintype n] (V : Matrix n r ℝ) :
    galerkinLinear V (0 : Matrix n n ℝ) = 0 := by simp [galerkinLinear_def]

/-- Additivity of `Papers.«arxiv-2501.04400».galerkinLinear` in the full-order matrix `A`. -/
theorem galerkinLinear_add {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (A₁ A₂ : Matrix n n ℝ) :
    galerkinLinear V (A₁ + A₂) = galerkinLinear V A₁ + galerkinLinear V A₂ := by
  simp [galerkinLinear_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `Papers.«arxiv-2501.04400».galerkinLinear` in `A`. -/
theorem galerkinLinear_smul {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (a : ℝ)
    (A : Matrix n n ℝ) : galerkinLinear V (a • A) = a • galerkinLinear V A := by
  simp [galerkinLinear_def]

/-- Galerkin linear projection along the identity basis returns `A`. -/
@[simp, grind =] theorem galerkinLinear_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : galerkinLinear (1 : Matrix n n ℝ) A = A := by simp [galerkinLinear_def]

/-- Intrusive Galerkin quadratic reduced operator `Vᵀ * H * (V ⊗ₖ V) : Matrix r (r × r) ℝ`. -/
def galerkinQuad {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (H : Matrix n (n × n) ℝ) :
    Matrix r (r × r) ℝ := Vᵀ * H * (V ⊗ₖ V)

/-- Definitional expansion of `Papers.«arxiv-2501.04400».galerkinQuad`. -/
theorem galerkinQuad_def {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (H : Matrix n (n × n) ℝ) :
    galerkinQuad V H = Vᵀ * H * (V ⊗ₖ V) := rfl

/-- Galerkin projection of the zero quadratic operator is zero. -/
@[simp, grind =] theorem galerkinQuad_zero {n r : Type*} [Fintype n] (V : Matrix n r ℝ) :
    galerkinQuad V (0 : Matrix n (n × n) ℝ) = 0 := by simp [galerkinQuad_def]

/-- Additivity of `Papers.«arxiv-2501.04400».galerkinQuad` in the full-order quadratic operator `H`.
-/
theorem galerkinQuad_add {n r : Type*} [Fintype n] (V : Matrix n r ℝ)
    (H₁ H₂ : Matrix n (n × n) ℝ) :
    galerkinQuad V (H₁ + H₂) = galerkinQuad V H₁ + galerkinQuad V H₂ := by
  simp [galerkinQuad_def, Matrix.mul_add, Matrix.add_mul]

/-- Scalar homogeneity of `Papers.«arxiv-2501.04400».galerkinQuad` in `H`. -/
theorem galerkinQuad_smul {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (a : ℝ)
    (H : Matrix n (n × n) ℝ) : galerkinQuad V (a • H) = a • galerkinQuad V H := by
  simp [galerkinQuad_def]

/-- Intrusive Galerkin input reduced operator `Vᵀ * B : Matrix r k ℝ`. -/
def galerkinInput {n r k : Type*} [Fintype n] (V : Matrix n r ℝ) (B : Matrix n k ℝ) :
    Matrix r k ℝ := Vᵀ * B

/-- Definitional expansion of `Papers.«arxiv-2501.04400».galerkinInput`. -/
theorem galerkinInput_def {n r k : Type*} [Fintype n] (V : Matrix n r ℝ) (B : Matrix n k ℝ) :
    galerkinInput V B = Vᵀ * B := rfl

/-- Galerkin projection of the zero input matrix is zero. -/
@[simp, grind =] theorem galerkinInput_zero {n r k : Type*} [Fintype n] (V : Matrix n r ℝ) :
    galerkinInput V (0 : Matrix n k ℝ) = 0 := by simp [galerkinInput_def]

/-- Additivity of `Papers.«arxiv-2501.04400».galerkinInput` in `B`. -/
theorem galerkinInput_add {n r k : Type*} [Fintype n] (V : Matrix n r ℝ) (B₁ B₂ : Matrix n k ℝ) :
    galerkinInput V (B₁ + B₂) = galerkinInput V B₁ + galerkinInput V B₂ := by
  simp [galerkinInput_def, Matrix.mul_add]

/-- Scalar homogeneity of `Papers.«arxiv-2501.04400».galerkinInput` in `B`. -/
theorem galerkinInput_smul {n r k : Type*} [Fintype n] (V : Matrix n r ℝ) (a : ℝ)
    (B : Matrix n k ℝ) : galerkinInput V (a • B) = a • galerkinInput V B := by
  simp [galerkinInput_def]

/-- Galerkin input projection along the identity basis returns `B`. -/
@[simp, grind =] theorem galerkinInput_one {n k : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n k ℝ) : galerkinInput (1 : Matrix n n ℝ) B = B := by simp [galerkinInput_def]

/-- Intrusive Galerkin constant reduced term `Vᵀ *ᵥ c : r → ℝ`. -/
def galerkinConst {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (c : n → ℝ) : r → ℝ := Vᵀ *ᵥ c

/-- Definitional expansion of `Papers.«arxiv-2501.04400».galerkinConst`. -/
theorem galerkinConst_def {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (c : n → ℝ) :
    galerkinConst V c = Vᵀ *ᵥ c := rfl

/-- Galerkin projection of the zero constant vector is zero. -/
@[simp, grind =] theorem galerkinConst_zero {n r : Type*} [Fintype n] (V : Matrix n r ℝ) :
    galerkinConst V (0 : n → ℝ) = 0 := by simp [galerkinConst_def]

/-- Additivity of `Papers.«arxiv-2501.04400».galerkinConst` in `c`. -/
theorem galerkinConst_add {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (c₁ c₂ : n → ℝ) :
    galerkinConst V (c₁ + c₂) = galerkinConst V c₁ + galerkinConst V c₂ := by
  simp [galerkinConst_def, Matrix.mulVec_add]

/-- Scalar homogeneity of `Papers.«arxiv-2501.04400».galerkinConst` in `c`. -/
theorem galerkinConst_smul {n r : Type*} [Fintype n] (V : Matrix n r ℝ) (a : ℝ) (c : n → ℝ) :
    galerkinConst V (a • c) = a • galerkinConst V c := by
  simp [galerkinConst_def, Matrix.mulVec_smul]

/-- Galerkin constant projection along the identity basis returns `c`. -/
@[simp, grind =] theorem galerkinConst_one {n : Type*} [Fintype n] [DecidableEq n] (c : n → ℝ) :
    galerkinConst (1 : Matrix n n ℝ) c = c := by simp [galerkinConst_def]

/-- **Exact Galerkin projection identity for quadratic vector fields**: projecting the full-order
vector field at `V *ᵥ xHat` by `Vᵀ` evaluates `quadVectorField` on the intrusive Galerkin
operators `(galerkinLinear V A, galerkinQuad V H, galerkinInput V B, galerkinConst V c)`. -/
theorem transpose_mulVec_quadVectorField {n r k : Type*} [Fintype n] [Fintype r] [Fintype k]
    (V : Matrix n r ℝ) (A : Matrix n n ℝ) (H : Matrix n (n × n) ℝ) (B : Matrix n k ℝ)
    (c : n → ℝ) (xHat : r → ℝ) (u : k → ℝ) :
    Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ xHat) u =
      quadVectorField (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) xHat u := by
  rw [quadVectorField_def, quadVectorField_def, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_add]
  have hlin : Vᵀ *ᵥ (A *ᵥ (V *ᵥ xHat)) = galerkinLinear V A *ᵥ xHat := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← galerkinLinear_def]
  have hquad : Vᵀ *ᵥ (H *ᵥ vecKron (V *ᵥ xHat) (V *ᵥ xHat)) =
      galerkinQuad V H *ᵥ vecKron xHat xHat := by
    rw [← kronecker_mulVec_vecKron V V xHat xHat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← galerkinQuad_def]
  have hinp : Vᵀ *ᵥ (B *ᵥ u) = galerkinInput V B *ᵥ u := by
    rw [Matrix.mulVec_mulVec, ← galerkinInput_def]
  rw [hlin, hquad, hinp, ← galerkinConst_def]

/-- **Continuous-time Galerkin trajectory reduction**: if `V.IsUnitaryCols` and the lifted state
`t ↦ V *ᵥ xHat t` solves the full-order quadratic system on `S`, then `xHat` solves the intrusive
Galerkin reduced-order quadratic system on `S`. -/
theorem isQuadTrajectoryOn_galerkin_of_mulVec {n r k : Type*} [Fintype n] [Fintype r] [Fintype k]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols)
    {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ}
    {u : ℝ → k → ℝ} {xHat : ℝ → r → ℝ} {S : Set ℝ}
    (htraj : IsQuadTrajectoryOn A H B c u (fun t ↦ V *ᵥ xHat t) S) :
    IsQuadTrajectoryOn (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
      (galerkinConst V c) u xHat S := by
  have hVT := transpose_mul_self_of_isUnitaryCols hV
  intro t ht j
  have hsum : HasDerivAt (fun s ↦ ∑ i : n, V i j * (V *ᵥ xHat s) i)
      (∑ i : n, V i j * quadVectorField A H B c (V *ᵥ xHat t) (u t) i) t :=
    HasDerivAt.fun_sum fun i _ ↦ (htraj t ht i).const_mul (V i j)
  have hfun : (fun s ↦ ∑ i : n, V i j * (V *ᵥ xHat s) i) = fun s ↦ xHat s j := by
    ext s
    have hmul : (Vᵀ *ᵥ (V *ᵥ xHat s)) j = xHat s j := by
      rw [Matrix.mulVec_mulVec, hVT, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using hmul
  have hrhs : (∑ i : n, V i j * quadVectorField A H B c (V *ᵥ xHat t) (u t) i) =
      quadVectorField (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) (xHat t) (u t) j := by
    have hproj := congrFun (transpose_mulVec_quadVectorField V A H B c (xHat t) (u t)) j
    simpa [Matrix.mulVec, dotProduct] using hproj
  rwa [hfun, hrhs] at hsum

/-- Ansatz trajectory form of Galerkin reduction: if `x(t) = V *ᵥ xHat(t)` for all `t`,
`V.IsUnitaryCols`, and `x` solves `IsQuadTrajectoryOn A H B c u x S`, then `xHat` solves the
intrusive Galerkin ROM on `S`. -/
theorem IsQuadTrajectoryOn.galerkin_of_ansatz {n r k : Type*} [Fintype n] [Fintype r] [Fintype k]
    [DecidableEq r] {V : Matrix n r ℝ} (hV : V.IsUnitaryCols)
    {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ}
    {u : ℝ → k → ℝ} {x : ℝ → n → ℝ} {xHat : ℝ → r → ℝ} {S : Set ℝ}
    (htraj : IsQuadTrajectoryOn A H B c u x S) (hx : ∀ t, x t = V *ᵥ xHat t) :
    IsQuadTrajectoryOn (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
      (galerkinConst V c) u xHat S :=
  isQuadTrajectoryOn_galerkin_of_mulVec hV (funext hx ▸ htraj)

end GalerkinProjection

/-! ### 4. Operator Inference least squares, normal equations, and exact Galerkin recovery -/

section OperatorInference

/-- Column index type `(r ⊕ (r × r)) ⊕ (k ⊕ Unit)` for the stacked Operator Inference matrix
`[Ahat, Hhat, Bhat, chat]` and row index type for the stacked data matrix `D`. -/
abbrev OpInfIdx (r k : Type*) := (r ⊕ (r × r)) ⊕ (k ⊕ Unit)

/-- Total column dimension `|r| + |r|² + |k| + 1` of `Papers.«arxiv-2501.04400».OpInfIdx r k`. -/
theorem card_opInfIdx (r k : Type*) [Fintype r] [Fintype k] :
    Fintype.card (OpInfIdx r k) = Fintype.card r + Fintype.card r ^ 2 + Fintype.card k + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, sq]; ring

/-- Horizontal block concatenation `[Ahat, Hhat, Bhat, chat] : Matrix r (OpInfIdx r k) ℝ` of
reduced linear, quadratic, input, and constant operators. -/
def opInfOperator {r k : Type*} (Ahat : Matrix r r ℝ) (Hhat : Matrix r (r × r) ℝ)
    (Bhat : Matrix r k ℝ) (chat : r → ℝ) : Matrix r (OpInfIdx r k) ℝ :=
  Matrix.of fun i ↦ Sum.elim (Sum.elim (Ahat i) (Hhat i)) (Sum.elim (Bhat i) (fun _ ↦ chat i))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfOperator`. -/
theorem opInfOperator_def {r k : Type*} (Ahat : Matrix r r ℝ) (Hhat : Matrix r (r × r) ℝ)
    (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfOperator Ahat Hhat Bhat chat =
      Matrix.of fun i ↦
        Sum.elim (Sum.elim (Ahat i) (Hhat i)) (Sum.elim (Bhat i) (fun _ ↦ chat i)) := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfOperator` on the linear block `Sum.inl (Sum.inl
j)`. -/
@[simp, grind =] theorem opInfOperator_apply_linear {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) (i j : r) :
    opInfOperator Ahat Hhat Bhat chat i (Sum.inl (Sum.inl j)) = Ahat i j := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfOperator` on the quadratic block `Sum.inl (Sum.inr
p)`. -/
@[simp, grind =] theorem opInfOperator_apply_quad {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) (i : r) (p : r × r) :
    opInfOperator Ahat Hhat Bhat chat i (Sum.inl (Sum.inr p)) = Hhat i p := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfOperator` on the input block `Sum.inr (Sum.inl
l)`. -/
@[simp, grind =] theorem opInfOperator_apply_input {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) (i : r) (l : k) :
    opInfOperator Ahat Hhat Bhat chat i (Sum.inr (Sum.inl l)) = Bhat i l := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfOperator` on the constant column `Sum.inr (Sum.inr
u)`. -/
@[simp, grind =] theorem opInfOperator_apply_const {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) (i : r) (u : Unit) :
    opInfOperator Ahat Hhat Bhat chat i (Sum.inr (Sum.inr u)) = chat i := rfl

/-- Stacking four zero blocks yields the zero matrix. -/
@[simp, grind =] theorem opInfOperator_zero {r k : Type*} :
    opInfOperator (0 : Matrix r r ℝ) 0 (0 : Matrix r k ℝ) 0 = 0 := by
  ext i idx; rcases idx with (j | p) | (l | u) <;> simp

/-- Componentwise additivity of `Papers.«arxiv-2501.04400».opInfOperator`. -/
theorem opInfOperator_add {r k : Type*} (A₁ A₂ : Matrix r r ℝ) (H₁ H₂ : Matrix r (r × r) ℝ)
    (B₁ B₂ : Matrix r k ℝ) (c₁ c₂ : r → ℝ) :
    opInfOperator (A₁ + A₂) (H₁ + H₂) (B₁ + B₂) (c₁ + c₂) =
      opInfOperator A₁ H₁ B₁ c₁ + opInfOperator A₂ H₂ B₂ c₂ := by
  ext i idx; rcases idx with (j | p) | (l | u) <;> simp

/-- Componentwise scalar homogeneity of `Papers.«arxiv-2501.04400».opInfOperator`. -/
theorem opInfOperator_smul {r k : Type*} (a : ℝ) (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfOperator (a • Ahat) (a • Hhat) (a • Bhat) (a • chat) =
      a • opInfOperator Ahat Hhat Bhat chat := by
  ext i idx; rcases idx with (j | p) | (l | u) <;> simp

/-- Extracts the linear block `Ahat : Matrix r r ℝ` from `O : Matrix r (OpInfIdx r k) ℝ`. -/
def opInfLinearBlock {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) : Matrix r r ℝ :=
  Matrix.of fun i j ↦ O i (Sum.inl (Sum.inl j))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfLinearBlock`. -/
theorem opInfLinearBlock_def {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) :
    opInfLinearBlock O = Matrix.of fun i j ↦ O i (Sum.inl (Sum.inl j)) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».opInfLinearBlock`. -/
@[simp, grind =] theorem opInfLinearBlock_apply {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ)
    (i j : r) : opInfLinearBlock O i j = O i (Sum.inl (Sum.inl j)) := rfl

/-- Extracts the quadratic block `Hhat : Matrix r (r × r) ℝ` from
`O : Matrix r (OpInfIdx r k) ℝ`. -/
def opInfQuadBlock {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) : Matrix r (r × r) ℝ :=
  Matrix.of fun i p ↦ O i (Sum.inl (Sum.inr p))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfQuadBlock`. -/
theorem opInfQuadBlock_def {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) :
    opInfQuadBlock O = Matrix.of fun i p ↦ O i (Sum.inl (Sum.inr p)) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».opInfQuadBlock`. -/
@[simp, grind =] theorem opInfQuadBlock_apply {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ)
    (i : r) (p : r × r) : opInfQuadBlock O i p = O i (Sum.inl (Sum.inr p)) := rfl

/-- Extracts the input block `Bhat : Matrix r k ℝ` from `O : Matrix r (OpInfIdx r k) ℝ`. -/
def opInfInputBlock {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) : Matrix r k ℝ :=
  Matrix.of fun i l ↦ O i (Sum.inr (Sum.inl l))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfInputBlock`. -/
theorem opInfInputBlock_def {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) :
    opInfInputBlock O = Matrix.of fun i l ↦ O i (Sum.inr (Sum.inl l)) := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2501.04400».opInfInputBlock`. -/
@[simp, grind =] theorem opInfInputBlock_apply {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ)
    (i : r) (l : k) : opInfInputBlock O i l = O i (Sum.inr (Sum.inl l)) := rfl

/-- Extracts the constant vector block `chat : r → ℝ` from `O : Matrix r (OpInfIdx r k) ℝ`. -/
def opInfConstBlock {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) : r → ℝ :=
  fun i ↦ O i (Sum.inr (Sum.inr ()))

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfConstBlock`. -/
theorem opInfConstBlock_def {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) :
    opInfConstBlock O = fun i ↦ O i (Sum.inr (Sum.inr ())) := rfl

/-- Coordinate evaluation of `Papers.«arxiv-2501.04400».opInfConstBlock`. -/
@[simp, grind =] theorem opInfConstBlock_apply {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ)
    (i : r) : opInfConstBlock O i = O i (Sum.inr (Sum.inr ())) := rfl

/-- Extracting the linear block of `opInfOperator Ahat Hhat Bhat chat` recovers `Ahat`. -/
@[simp, grind =] theorem opInfLinearBlock_opInfOperator {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfLinearBlock (opInfOperator Ahat Hhat Bhat chat) = Ahat := by ext i j; rfl

/-- Extracting the quadratic block of `opInfOperator Ahat Hhat Bhat chat` recovers `Hhat`. -/
@[simp, grind =] theorem opInfQuadBlock_opInfOperator {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfQuadBlock (opInfOperator Ahat Hhat Bhat chat) = Hhat := by ext i p; rfl

/-- Extracting the input block of `opInfOperator Ahat Hhat Bhat chat` recovers `Bhat`. -/
@[simp, grind =] theorem opInfInputBlock_opInfOperator {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfInputBlock (opInfOperator Ahat Hhat Bhat chat) = Bhat := by ext i l; rfl

/-- Extracting the constant block of `opInfOperator Ahat Hhat Bhat chat` recovers `chat`. -/
@[simp, grind =] theorem opInfConstBlock_opInfOperator {r k : Type*} (Ahat : Matrix r r ℝ)
    (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ) :
    opInfConstBlock (opInfOperator Ahat Hhat Bhat chat) = chat := by ext i; rfl

/-- Reassembling the four extracted blocks of any `O : Matrix r (OpInfIdx r k) ℝ` recovers `O`. -/
@[simp, grind =] theorem opInfOperator_blocks {r k : Type*} (O : Matrix r (OpInfIdx r k) ℝ) :
    opInfOperator (opInfLinearBlock O) (opInfQuadBlock O) (opInfInputBlock O)
      (opInfConstBlock O) = O := by
  ext i idx
  rcases idx with (j | p) | (l | u)
  · rfl
  · rfl
  · rfl
  · cases u; rfl

/-- `ℝ`-linear equivalence packaging `(Ahat, Hhat, Bhat, chat)` into the stacked Operator
Inference matrix `Matrix r (OpInfIdx r k) ℝ` and extracting its blocks. -/
def opInfOperatorLinearEquiv (r k : Type*) :
    (Matrix r r ℝ × Matrix r (r × r) ℝ × Matrix r k ℝ × (r → ℝ)) ≃ₗ[ℝ]
      Matrix r (OpInfIdx r k) ℝ where
  toFun p := opInfOperator p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun O := (opInfLinearBlock O, opInfQuadBlock O, opInfInputBlock O, opInfConstBlock O)
  map_add' p q := opInfOperator_add p.1 q.1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2
  map_smul' a p := opInfOperator_smul a p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv p := by rcases p with ⟨Ahat, Hhat, Bhat, chat⟩; simp
  right_inv O := opInfOperator_blocks O

/-- Forward evaluation of `Papers.«arxiv-2501.04400».opInfOperatorLinearEquiv`. -/
@[simp, grind =] theorem opInfOperatorLinearEquiv_apply {r k : Type*}
    (p : Matrix r r ℝ × Matrix r (r × r) ℝ × Matrix r k ℝ × (r → ℝ)) :
    opInfOperatorLinearEquiv r k p = opInfOperator p.1 p.2.1 p.2.2.1 p.2.2.2 := rfl

/-- Inverse evaluation of `Papers.«arxiv-2501.04400».opInfOperatorLinearEquiv` into its four
operator blocks. -/
@[simp, grind =] theorem opInfOperatorLinearEquiv_symm_apply {r k : Type*}
    (O : Matrix r (OpInfIdx r k) ℝ) :
    (opInfOperatorLinearEquiv r k).symm O =
      (opInfLinearBlock O, opInfQuadBlock O, opInfInputBlock O, opInfConstBlock O) := rfl

/-- Stacked Operator Inference design matrix `D : Matrix (OpInfIdx r k) τ ℝ` vertically stacking
`Xhat`, `Xhat.khatriRao Xhat`, `U`, and the constant all-ones row `1`. -/
def opInfDesign {r k τ : Type*} (Xhat : Matrix r τ ℝ) (U : Matrix k τ ℝ) :
    Matrix (OpInfIdx r k) τ ℝ :=
  Matrix.of fun idx s ↦
    Sum.elim
      (Sum.elim (fun j ↦ Xhat j s) (fun p ↦ Xhat.khatriRao Xhat p s))
      (Sum.elim (fun l ↦ U l s) (fun _ ↦ 1)) idx

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfDesign`. -/
theorem opInfDesign_def {r k τ : Type*} (Xhat : Matrix r τ ℝ) (U : Matrix k τ ℝ) :
    opInfDesign Xhat U =
      Matrix.of fun idx s ↦
        Sum.elim
          (Sum.elim (fun j ↦ Xhat j s) (fun p ↦ Xhat.khatriRao Xhat p s))
          (Sum.elim (fun l ↦ U l s) (fun _ ↦ 1)) idx := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfDesign` on linear state rows `Sum.inl (Sum.inl
j)`. -/
@[simp, grind =] theorem opInfDesign_apply_linear {r k τ : Type*} (Xhat : Matrix r τ ℝ)
    (U : Matrix k τ ℝ) (j : r) (s : τ) :
    opInfDesign Xhat U (Sum.inl (Sum.inl j)) s = Xhat j s := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfDesign` on quadratic Khatri–Rao rows `Sum.inl
(Sum.inr p)`. -/
@[simp, grind =] theorem opInfDesign_apply_quad {r k τ : Type*} (Xhat : Matrix r τ ℝ)
    (U : Matrix k τ ℝ) (p : r × r) (s : τ) :
    opInfDesign Xhat U (Sum.inl (Sum.inr p)) s = Xhat.khatriRao Xhat p s := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfDesign` on control input rows `Sum.inr (Sum.inl
l)`. -/
@[simp, grind =] theorem opInfDesign_apply_input {r k τ : Type*} (Xhat : Matrix r τ ℝ)
    (U : Matrix k τ ℝ) (l : k) (s : τ) :
    opInfDesign Xhat U (Sum.inr (Sum.inl l)) s = U l s := rfl

/-- Evaluation of `Papers.«arxiv-2501.04400».opInfDesign` on the constant row `Sum.inr (Sum.inr u)`.
-/
@[simp, grind =] theorem opInfDesign_apply_const {r k τ : Type*} (Xhat : Matrix r τ ℝ)
    (U : Matrix k τ ℝ) (u : Unit) (s : τ) :
    opInfDesign Xhat U (Sum.inr (Sum.inr u)) s = 1 := rfl

/-- **Columnwise evaluation of `opInfOperator * opInfDesign`**: for every snapshot index `s : τ`,
the `s`-th column of `opInfOperator Ahat Hhat Bhat chat * opInfDesign Xhat U` equals the quadratic
vector field evaluated at `(Xhat.col s, U.col s)`. -/
theorem col_opInfOperator_mul_opInfDesign {r k τ : Type*} [Fintype r] [Fintype k]
    (Ahat : Matrix r r ℝ) (Hhat : Matrix r (r × r) ℝ) (Bhat : Matrix r k ℝ) (chat : r → ℝ)
    (Xhat : Matrix r τ ℝ) (U : Matrix k τ ℝ) (s : τ) :
    (opInfOperator Ahat Hhat Bhat chat * opInfDesign Xhat U).col s =
      quadVectorField Ahat Hhat Bhat chat (Xhat.col s) (U.col s) := by
  ext i
  simp only [Matrix.col_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    opInfOperator_apply_linear, opInfOperator_apply_quad, opInfOperator_apply_input,
    opInfOperator_apply_const, opInfDesign_apply_linear, opInfDesign_apply_quad,
    opInfDesign_apply_input, opInfDesign_apply_const, Matrix.khatriRao_apply, mul_one,
    quadVectorField_apply, Matrix.mulVec, dotProduct, vecKron_apply]
  ring

/-- Squared Frobenius least-squares objective `∑ i, ∑ s, ((O * D - dXhat) i s) ^ 2` for Operator
Inference of `O : Matrix r κ ℝ` from design matrix `D : Matrix κ τ ℝ` and time-derivative target
`dXhat : Matrix r τ ℝ`. -/
def opInfObjective {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) : ℝ :=
  ∑ i : r, ∑ s : τ, ((O * D - dXhat) i s) ^ 2

/-- Definitional expansion of `Papers.«arxiv-2501.04400».opInfObjective`. -/
theorem opInfObjective_def {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    opInfObjective O D dXhat = ∑ i : r, ∑ s : τ, ((O * D - dXhat) i s) ^ 2 := rfl

/-- `Papers.«arxiv-2501.04400».opInfObjective` is always nonnegative. -/
theorem opInfObjective_nonneg {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    0 ≤ opInfObjective O D dXhat :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `opInfObjective O D dXhat` vanishes if and only if `O * D = dXhat`. -/
@[simp, grind =] theorem opInfObjective_eq_zero_iff {r κ τ : Type*} [Fintype r] [Fintype κ]
    [Fintype τ] {O : Matrix r κ ℝ} {D : Matrix κ τ ℝ} {dXhat : Matrix r τ ℝ} :
    opInfObjective O D dXhat = 0 ↔ O * D = dXhat := by
  constructor
  · intro h0
    rw [opInfObjective_def] at h0
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0
    ext i s
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hrow i (Finset.mem_univ i)) s (Finset.mem_univ s)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hcol)
  · rintro rfl; simp [opInfObjective_def]

private lemma frobenius_norm_sq_real {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius norm bridge**: `opInfObjective O D dXhat` equals the squared Frobenius norm
`‖O * D - dXhat‖_F ^ 2`. -/
theorem opInfObjective_eq_frobenius_norm_sq {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    opInfObjective O D dXhat = ‖O * D - dXhat‖ ^ 2 :=
  (frobenius_norm_sq_real (O * D - dXhat)).symm

private lemma opInfObjective_eq_frobenius_norm_transpose_sq {r κ τ : Type*} [Fintype r]
    [Fintype κ] [Fintype τ] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    opInfObjective O D dXhat =
      (open scoped Matrix.Norms.Frobenius in ‖Dᵀ * Oᵀ - dXhatᵀ‖ ^ 2) := by
  symm
  rw [frobenius_norm_sq_real, Finset.sum_comm, opInfObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hentry : (Dᵀ * Oᵀ - dXhatᵀ) s i = (O * D - dXhat) i s := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_sub, Matrix.transpose_apply]
  rw [hentry]

/-- **Matrix least-squares bridge**: `O` globally minimizes `opInfObjective · D dXhat` if and only
if `Oᵀ` solves the Frobenius matrix least-squares problem
`Matrix.IsMatrixLeastSquaresSol Dᵀ dXhatᵀ Oᵀ`. -/
theorem forall_opInfObjective_le_iff_isMatrixLeastSquaresSol {r κ τ : Type*} [Fintype r]
    [Fintype κ] [Fintype τ] (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    (∀ O' : Matrix r κ ℝ, opInfObjective O D dXhat ≤ opInfObjective O' D dXhat) ↔
      Dᵀ.IsMatrixLeastSquaresSol dXhatᵀ Oᵀ := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.isMatrixLeastSquaresSol_iff]
  constructor
  · intro h N
    have hN := h Nᵀ
    rw [opInfObjective_eq_frobenius_norm_transpose_sq,
      opInfObjective_eq_frobenius_norm_transpose_sq, Matrix.transpose_transpose] at hN
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hN
  · intro h O'
    rw [opInfObjective_eq_frobenius_norm_transpose_sq,
      opInfObjective_eq_frobenius_norm_transpose_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h O'ᵀ) 2

/-- **Normal-equation characterization of Operator Inference**: `O` minimizes
`opInfObjective · D dXhat` over `Matrix r κ ℝ` if and only if `O * (D * Dᵀ) = dXhat * Dᵀ`. -/
theorem forall_opInfObjective_le_iff_normal_eq {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (O : Matrix r κ ℝ) (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) :
    (∀ O' : Matrix r κ ℝ, opInfObjective O D dXhat ≤ opInfObjective O' D dXhat) ↔
      O * (D * Dᵀ) = dXhat * Dᵀ := by
  rw [forall_opInfObjective_le_iff_isMatrixLeastSquaresSol,
    Matrix.isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  constructor <;>
    (intro h; simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose h)

private lemma transpose_pinv_real {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (M.pinv)ᵀ = (Mᵀ).pinv := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.pinv_conjTranspose M).symm

/-- **Universal Moore–Penrose optimality**: for any design matrix `D : Matrix κ τ ℝ` and target
matrix `dXhat : Matrix r τ ℝ`, `dXhat * D.pinv` globally minimizes `opInfObjective · D dXhat`. -/
theorem opInfObjective_mul_pinv_le {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    (D : Matrix κ τ ℝ) (dXhat : Matrix r τ ℝ) (O' : Matrix r κ ℝ) :
    opInfObjective (dXhat * D.pinv) D dXhat ≤ opInfObjective O' D dXhat := by
  refine (forall_opInfObjective_le_iff_isMatrixLeastSquaresSol (dXhat * D.pinv) D dXhat).mpr ?_ O'
  rw [Matrix.transpose_mul, transpose_pinv_real]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul Dᵀ dXhatᵀ

/-- **Uniqueness of the Moore–Penrose solution under full row rank**: if `Dᵀ.mulVec` is injective,
`O` minimizes `opInfObjective · D dXhat` if and only if `O = dXhat * D.pinv`. -/
theorem forall_opInfObjective_le_iff_eq_mul_pinv {r κ τ : Type*} [Fintype r] [Fintype κ]
    [Fintype τ] {D : Matrix κ τ ℝ} (hD : Function.Injective Dᵀ.mulVec)
    (dXhat : Matrix r τ ℝ) (O : Matrix r κ ℝ) :
    (∀ O' : Matrix r κ ℝ, opInfObjective O D dXhat ≤ opInfObjective O' D dXhat) ↔
      O = dXhat * D.pinv := by
  rw [forall_opInfObjective_le_iff_isMatrixLeastSquaresSol,
    Matrix.isMatrixLeastSquaresSol_iff_eq_pinv_mul_of_mulVec_injective hD]
  constructor
  · intro h
    simpa [Matrix.transpose_mul, ← transpose_pinv_real] using congrArg Matrix.transpose h
  · rintro rfl; rw [Matrix.transpose_mul, transpose_pinv_real]

/-- **Closed-form normal-equation formula for `dXhat * D.pinv` under full row rank**: when
`Dᵀ.mulVec` is injective, `dXhat * D.pinv = dXhat * Dᵀ * (D * Dᵀ)⁻¹`. -/
theorem mul_pinv_eq_mul_transpose_mul_inv {r κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ]
    {D : Matrix κ τ ℝ} (hD : Function.Injective Dᵀ.mulVec) (dXhat : Matrix r τ ℝ) :
    dXhat * D.pinv = dXhat * Dᵀ * (D * Dᵀ)⁻¹ := by
  have hvec : Function.Injective D.vecMul := fun x y hxy ↦
    hD (by simpa [Matrix.mulVec_transpose] using hxy)
  rw [Matrix.pinv_eq_of_vecMul_injective hvec, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc]

/-- **Closed-form uniqueness of Operator Inference**: when `D` has full row rank
(`Function.Injective Dᵀ.mulVec`), `O` minimizes `opInfObjective · D dXhat` if and only if
`O = dXhat * Dᵀ * (D * Dᵀ)⁻¹`. -/
theorem forall_opInfObjective_le_iff_eq_closed_form {r κ τ : Type*} [Fintype r] [Fintype κ]
    [Fintype τ] [DecidableEq κ] {D : Matrix κ τ ℝ} (hD : Function.Injective Dᵀ.mulVec)
    (dXhat : Matrix r τ ℝ) (O : Matrix r κ ℝ) :
    (∀ O' : Matrix r κ ℝ, opInfObjective O D dXhat ≤ opInfObjective O' D dXhat) ↔
      O = dXhat * Dᵀ * (D * Dᵀ)⁻¹ := by
  rw [forall_opInfObjective_le_iff_eq_mul_pinv hD, mul_pinv_eq_mul_transpose_mul_inv hD]

/-- Under full row rank `Function.Injective Dᵀ.mulVec`, `opInfObjective · D dXhat` admits a unique
minimizer over `Matrix r κ ℝ`. -/
theorem existsUnique_opInfObjective_minimizer {r κ τ : Type*} [Fintype r] [Fintype κ] [Fintype τ]
    {D : Matrix κ τ ℝ} (hD : Function.Injective Dᵀ.mulVec) (dXhat : Matrix r τ ℝ) :
    ∃! O : Matrix r κ ℝ, ∀ O' : Matrix r κ ℝ,
      opInfObjective O D dXhat ≤ opInfObjective O' D dXhat :=
  ⟨dXhat * D.pinv, opInfObjective_mul_pinv_le D dXhat,
    fun O hO ↦ (forall_opInfObjective_le_iff_eq_mul_pinv hD dXhat O).mp hO⟩

/-- **Exact factorization of projected quadratic derivatives**: if each derivative snapshot column
satisfies `dXhat.col s = Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)`, then the
stacked intrusive Galerkin operator satisfies `O_gal * opInfDesign Xhat U = dXhat`. -/
theorem opInfOperator_galerkin_mul_opInfDesign {n r k τ : Type*} [Fintype n] [Fintype r]
    [Fintype k] {V : Matrix n r ℝ} {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ}
    {B : Matrix n k ℝ} {c : n → ℝ} {Xhat : Matrix r τ ℝ} {U : Matrix k τ ℝ}
    {dXhat : Matrix r τ ℝ}
    (hdXhat : ∀ s : τ, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)) :
    opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) * opInfDesign Xhat U = dXhat := by
  ext i s
  have hcol := col_opInfOperator_mul_opInfDesign (galerkinLinear V A) (galerkinQuad V H)
    (galerkinInput V B) (galerkinConst V c) Xhat U s
  rw [← transpose_mulVec_quadVectorField V A H B c (Xhat.col s) (U.col s), ← hdXhat s] at hcol
  exact congrFun hcol i

/-- When `dXhat` records exact projected full-order quadratic derivatives at the subspace states
`V *ᵥ Xhat.col s`, `opInfObjective` vanishes identically at the intrusive Galerkin operator. -/
theorem opInfObjective_galerkin_eq_zero {n r k τ : Type*} [Fintype n] [Fintype r] [Fintype k]
    [Fintype τ] {V : Matrix n r ℝ} {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ}
    {B : Matrix n k ℝ} {c : n → ℝ} {Xhat : Matrix r τ ℝ} {U : Matrix k τ ℝ}
    {dXhat : Matrix r τ ℝ}
    (hdXhat : ∀ s : τ, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)) :
    opInfObjective
      (opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c))
      (opInfDesign Xhat U) dXhat = 0 :=
  opInfObjective_eq_zero_iff.mpr (opInfOperator_galerkin_mul_opInfDesign hdXhat)

/-- **Exact non-intrusive recovery of intrusive Galerkin operators**: if derivative data `dXhat`
satisfy `∀ s, dXhat.col s = Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)` and
`D = opInfDesign Xhat U` has full row rank (`Function.Injective Dᵀ.mulVec`), then `O` minimizes
`opInfObjective · D dXhat` if and only if `O` equals the stacked intrusive Galerkin operator
`opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B) (galerkinConst V c)`. -/
theorem forall_opInfObjective_le_iff_eq_galerkin {n r k τ : Type*} [Fintype n] [Fintype r]
    [Fintype k] [Fintype τ] {V : Matrix n r ℝ} {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ}
    {B : Matrix n k ℝ} {c : n → ℝ} {Xhat : Matrix r τ ℝ} {U : Matrix k τ ℝ}
    {dXhat : Matrix r τ ℝ}
    (hdXhat : ∀ s : τ, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s))
    (hD : Function.Injective (opInfDesign Xhat U)ᵀ.mulVec)
    (O : Matrix r (OpInfIdx r k) ℝ) :
    (∀ O' : Matrix r (OpInfIdx r k) ℝ,
        opInfObjective O (opInfDesign Xhat U) dXhat ≤
          opInfObjective O' (opInfDesign Xhat U) dXhat) ↔
      O = opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) := by
  let Ogal := opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
    (galerkinConst V c)
  have hOgal_min : ∀ O' : Matrix r (OpInfIdx r k) ℝ,
      opInfObjective Ogal (opInfDesign Xhat U) dXhat ≤
        opInfObjective O' (opInfDesign Xhat U) dXhat := fun O' ↦ by
    rw [opInfObjective_galerkin_eq_zero hdXhat]
    exact opInfObjective_nonneg O' (opInfDesign Xhat U) dXhat
  have hOgal_eq : Ogal = dXhat * (opInfDesign Xhat U).pinv :=
    (forall_opInfObjective_le_iff_eq_mul_pinv hD dXhat Ogal).mp hOgal_min
  rw [forall_opInfObjective_le_iff_eq_mul_pinv hD dXhat O, ← hOgal_eq]

/-- Under exact projected quadratic derivative data and full row rank of `opInfDesign Xhat U`, the
Moore–Penrose Operator Inference estimator `dXhat * (opInfDesign Xhat U).pinv` equals the stacked
intrusive Galerkin operator. -/
theorem mul_pinv_opInfDesign_eq_galerkin {n r k τ : Type*} [Fintype n] [Fintype r] [Fintype k]
    [Fintype τ] {V : Matrix n r ℝ} {A : Matrix n n ℝ} {H : Matrix n (n × n) ℝ}
    {B : Matrix n k ℝ} {c : n → ℝ} {Xhat : Matrix r τ ℝ} {U : Matrix k τ ℝ}
    {dXhat : Matrix r τ ℝ}
    (hdXhat : ∀ s : τ, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s))
    (hD : Function.Injective (opInfDesign Xhat U)ᵀ.mulVec) :
    dXhat * (opInfDesign Xhat U).pinv =
      opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) :=
  (forall_opInfObjective_le_iff_eq_galerkin hdXhat hD _).mp
    (opInfObjective_mul_pinv_le (opInfDesign Xhat U) dXhat)

/-- Closed-form normal-equation Operator Inference recovery: under exact projected quadratic
derivatives and `Function.Injective (opInfDesign Xhat U)ᵀ.mulVec`,
`dXhat * Dᵀ * (D * Dᵀ)⁻¹` recovers all four intrusive Galerkin operators simultaneously. -/
theorem closed_form_opInfDesign_eq_galerkin {n r k τ : Type*} [Fintype n] [Fintype r] [Fintype k]
    [Fintype τ] [DecidableEq r] [DecidableEq k] {V : Matrix n r ℝ} {A : Matrix n n ℝ}
    {H : Matrix n (n × n) ℝ} {B : Matrix n k ℝ} {c : n → ℝ} {Xhat : Matrix r τ ℝ}
    {U : Matrix k τ ℝ} {dXhat : Matrix r τ ℝ}
    (hdXhat : ∀ s : τ, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s))
    (hD : Function.Injective (opInfDesign Xhat U)ᵀ.mulVec) :
    dXhat * (opInfDesign Xhat U)ᵀ * (opInfDesign Xhat U * (opInfDesign Xhat U)ᵀ)⁻¹ =
      opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
        (galerkinConst V c) := by
  rw [← mul_pinv_eq_mul_transpose_mul_inv hD dXhat]
  exact mul_pinv_opInfDesign_eq_galerkin hdXhat hD

/-- **Non-vacuity witness for exact Galerkin recovery**: on `n = Fin 2`, `r = Fin 1`, `k = Fin 1`,
`τ = Fin 4`, there exist an orthonormal-column reduced basis `V`, nonzero full-order operators
`A, H, B, c`, reduced state and input snapshots `(Xhat, U)` whose `4 × 4` design matrix
`opInfDesign Xhat U` has full row rank, and exact projected derivative data `dXhat` such that the
unique Operator Inference minimizer equals the stacked intrusive Galerkin operator. -/
theorem exists_opInf_exact_galerkin_recovery_fin_two :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (c : Fin 2 → ℝ) (Xhat : Matrix (Fin 1) (Fin 4) ℝ) (U : Matrix (Fin 1) (Fin 4) ℝ)
      (dXhat : Matrix (Fin 1) (Fin 4) ℝ),
      V.IsUnitaryCols ∧ A ≠ 0 ∧ H ≠ 0 ∧ B ≠ 0 ∧ c ≠ 0 ∧
        Function.Injective (opInfDesign Xhat U)ᵀ.mulVec ∧
        (∀ s : Fin 4, dXhat.col s =
          Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)) ∧
        dXhat * (opInfDesign Xhat U).pinv =
          opInfOperator (galerkinLinear V A) (galerkinQuad V H) (galerkinInput V B)
            (galerkinConst V c) := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let Xhat : Matrix (Fin 1) (Fin 4) ℝ :=
    Matrix.of fun _ s ↦ if s = 1 then 1 else if s = 2 then -1 else 0
  let U : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ s ↦ if s = 3 then 1 else 0
  let dXhat : Matrix (Fin 1) (Fin 4) ℝ :=
    snapshotMatrix fun s ↦ Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s)
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext a b
    fin_cases a; fin_cases b; simp [V, Matrix.mul_apply]
  have hH_ne : H ≠ 0 := fun h0 ↦ by simpa [H] using congrFun (congrFun h0 0) (0, 0)
  have hB_ne : B ≠ 0 := fun h0 ↦ by simpa [B] using congrFun (congrFun h0 0) 0
  have hc_ne : c ≠ 0 := fun h0 ↦ by simpa [c] using congrFun h0 0
  have hD : Function.Injective (opInfDesign Xhat U)ᵀ.mulVec := by
    intro w₁ w₂ hw
    let d := w₁ - w₂
    have hs (s : Fin 4) : ((opInfDesign Xhat U)ᵀ *ᵥ d) s = 0 := by
      have hdiff : (opInfDesign Xhat U)ᵀ *ᵥ d = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
      exact congrFun hdiff s
    have hd_const : d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Xhat, U]
        using hs 0
    have h1 : d (Sum.inl (Sum.inl 0)) + d (Sum.inl (Sum.inr (0, 0))) +
        d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Xhat, U]
        using hs 1
    have h2 : -d (Sum.inl (Sum.inl 0)) + d (Sum.inl (Sum.inr (0, 0))) +
        d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Xhat, U]
        using hs 2
    have h3 : d (Sum.inr (Sum.inl 0)) + d (Sum.inr (Sum.inr ())) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Xhat, U]
        using hs 3
    have hd_inp : d (Sum.inr (Sum.inl 0)) = 0 := by linarith
    have hd_lin : d (Sum.inl (Sum.inl 0)) = 0 := by linarith
    have hd_quad : d (Sum.inl (Sum.inr (0, 0))) = 0 := by linarith
    ext idx
    have hd0 : d idx = 0 := by
      rcases idx with (j | ⟨j₁, j₂⟩) | (l | u)
      · fin_cases j; exact hd_lin
      · fin_cases j₁; fin_cases j₂; exact hd_quad
      · fin_cases l; exact hd_inp
      · cases u; exact hd_const
    exact sub_eq_zero.mp hd0
  have hdXhat : ∀ s : Fin 4, dXhat.col s =
      Vᵀ *ᵥ quadVectorField A H B c (V *ᵥ Xhat.col s) (U.col s) := fun _ ↦ rfl
  exact ⟨V, A, H, B, c, Xhat, U, dXhat, hV, one_ne_zero, hH_ne, hB_ne, hc_ne, hD, hdXhat,
    mul_pinv_opInfDesign_eq_galerkin hdXhat hD⟩

/-- **Rank-deficient non-uniqueness witness**: without full row rank of `D`, distinct operators
`O₁ ≠ O₂` can both achieve `opInfObjective = 0` on `opInfDesign 0 0`. -/
theorem exists_ne_minimizers_opInfObjective_of_not_injective :
    ∃ (Xhat : Matrix (Fin 1) (Fin 1) ℝ) (U : Matrix (Fin 1) (Fin 1) ℝ)
      (dXhat : Matrix (Fin 1) (Fin 1) ℝ)
      (O₁ O₂ : Matrix (Fin 1) (OpInfIdx (Fin 1) (Fin 1)) ℝ),
      ¬ Function.Injective (opInfDesign Xhat U)ᵀ.mulVec ∧
        O₁ ≠ O₂ ∧
        opInfObjective O₁ (opInfDesign Xhat U) dXhat = 0 ∧
        opInfObjective O₂ (opInfDesign Xhat U) dXhat = 0 := by
  let Xhat : Matrix (Fin 1) (Fin 1) ℝ := 0
  let U : Matrix (Fin 1) (Fin 1) ℝ := 0
  let dXhat : Matrix (Fin 1) (Fin 1) ℝ := 0
  let O₁ : Matrix (Fin 1) (OpInfIdx (Fin 1) (Fin 1)) ℝ := 0
  let O₂ : Matrix (Fin 1) (OpInfIdx (Fin 1) (Fin 1)) ℝ := opInfOperator 1 0 0 0
  have hnot : ¬ Function.Injective (opInfDesign Xhat U)ᵀ.mulVec := by
    intro hinj
    let w : OpInfIdx (Fin 1) (Fin 1) → ℝ :=
      Sum.elim (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
    have hw0 : (opInfDesign Xhat U)ᵀ *ᵥ w = (opInfDesign Xhat U)ᵀ *ᵥ 0 := by
      ext s; fin_cases s; simp [w, Xhat, U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hweq := congrFun (hinj hw0) (Sum.inl (Sum.inl 0))
    simp [w] at hweq
  have hne : O₁ ≠ O₂ := fun h ↦ by
    simpa [O₁, O₂] using congrFun (congrFun h 0) (Sum.inl (Sum.inl 0))
  have hO₂ : O₂ * opInfDesign Xhat U = dXhat := by
    ext i s; fin_cases i; fin_cases s
    simp [O₂, Xhat, U, dXhat, Matrix.mul_apply, Fintype.sum_sum_type]
  exact ⟨Xhat, U, dXhat, O₁, O₂, hnot, hne,
    opInfObjective_eq_zero_iff.mpr (Matrix.zero_mul _), opInfObjective_eq_zero_iff.mpr hO₂⟩

end OperatorInference

end Papers.arxiv_2501_04400
