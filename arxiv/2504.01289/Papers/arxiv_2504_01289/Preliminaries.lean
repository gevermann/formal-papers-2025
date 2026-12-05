module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailong Guo, Haibo Li, "Derivative
   estimation by RKHS regularization for learning dynamics from time-series data",
   arXiv:2504.01289, https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hailong Guo and Haibo Li,
"Derivative estimation by RKHS regularization for learning dynamics from time-series data",
arXiv:2504.01289 (v1), https://arxiv.org/abs/2504.01289v1. Original paper copyright (c) 2025
Hailong Guo and Haibo Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2504_01289/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.PositiveDefinite.Aronszajn

/-!
# Preliminaries: Column Vectorization, SINDy Framework, and Vector-Valued RKHS

Formalization of the notation table, Section 1, and
Section 2 of Hailong Guo and Haibo Li, *Derivative estimation by RKHS
regularization for learning dynamics from time-series data*
(`rkhs4dd.tex`, `arXiv:2504.01289v1`):

1. **Column-stacking vectorization and Kronecker--Frobenius bridges** (`namespace Matrix`):
   column-wise vectorization `Matrix.vecCols` and inverse matricization `Matrix.unvecCols`,
   bundled linear equivalence `Matrix.vecColsLinearEquiv`, isometric equivalence between the
   $\ell_2$ norm of `WithLp.toLp 2 (Matrix.vecCols M)` and the Frobenius norm `‖M‖`, and the
   Kronecker-product identities `(A ⊗ₖ 1) *ᵥ vecCols M = vecCols (M * A)` (for symmetric `A`) and
   `vecCols V ⬝ᵥ ((G₁ ⊗ₖ 1) *ᵥ vecCols V) = (Vᵀ * V * G₁ᵀ).trace = (V * G₁ * Vᵀ).trace`.
2. **Autonomous dynamical systems and SINDy formulation** (`namespace RKHS`):
   trajectory solutions of autonomous ODEs `RKHS.IsAutonomousTrajectory`, candidate-basis
   dictionary matrices `RKHS.sindyDictMatrix`, linear-combination vector fields
   `RKHS.sindyVectorField`, state data matrices `RKHS.stateDataMatrix`, exact and derivative
   matrix identities (`RKHS.sindy_stateDataMatrix_eq`, `RKHS.sindy_stateDataMatrix_deriv_eq`),
   and the Frobenius least-squares loss `RKHS.sindyLeastSquaresLoss`.
3. **Vector-valued RKHSs, Moore--Aronszajn, and Representer Theorem** (`namespace RKHS`):
   matrix-valued reproducing kernels `RKHS.IsMatrixReproducingKernel`, bidirectional bridges
   `RKHS.matrixToOpKernel` and `RKHS.opToMatrixKernel` on `EuclideanSpace ℝ (Fin d)`,
   positive-semidefiniteness equivalence `RKHS.posSemidef_matrixToOpKernel_iff`, existence and
   isometric uniqueness of vector-valued RKHSs (`RKHS.exists_vrkhs_of_isMatrixReproducingKernel`,
   `RKHS.vrkhs_unique_of_opToMatrixKernel_eq`), and the Tikhonov-based finite-sample representer
   theorem (`RKHS.unscaledSampleEvalCLM`, `RKHS.vrkhsRegObjective`, `RKHS.vrkhsRegMinimizer`,
   `RKHS.vrkhsRegMinimizer_normal_eq`, `RKHS.exists_and_representer_vrkhsRegObjective`).

## Main declarations

* **Vectorization & Kronecker--Frobenius** (`namespace Matrix`): `Matrix.vecCols`,
  `Matrix.vecCols_def`, `Matrix.vecCols_apply`, `Matrix.unvecCols`, `Matrix.unvecCols_def`,
  `Matrix.unvecCols_apply`, `Matrix.unvecCols_vecCols`, `Matrix.vecCols_unvecCols`,
  `Matrix.vecColsLinearEquiv`, `Matrix.vecColsLinearEquiv_apply`,
  `Matrix.vecColsLinearEquiv_symm_apply`, `Matrix.norm_toLp_vecCols`,
  `Matrix.norm_toLp_vecCols_sq`, `Matrix.kronecker_one_mulVec_vecCols_transpose`,
  `Matrix.kronecker_one_mulVec_vecCols`, `Matrix.vecCols_dotProduct_kronecker_one_mulVec`,
  `Matrix.vecCols_dotProduct_kronecker_one_mulVec_of_isSymm`,
  `Matrix.vecCols_dotProduct_kronecker_one_mulVec_eq_trace_mul_transpose`.
* **Autonomous ODEs & SINDy** (`namespace RKHS`): `RKHS.IsAutonomousTrajectory`,
  `RKHS.isAutonomousTrajectory_def`, `RKHS.isAutonomousTrajectory_iff`, `RKHS.sindyDictMatrix`,
  `RKHS.sindyDictMatrix_def`, `RKHS.sindyDictMatrix_apply`, `RKHS.sindyVectorField`,
  `RKHS.sindyVectorField_def`, `RKHS.sindyVectorField_ofLp`, `RKHS.stateDataMatrix`,
  `RKHS.stateDataMatrix_def`, `RKHS.stateDataMatrix_apply`, `RKHS.sindy_stateDataMatrix_eq`,
  `RKHS.sindy_stateDataMatrix_deriv_eq`, `RKHS.sindyLeastSquaresLoss`,
  `RKHS.sindyLeastSquaresLoss_def`, `RKHS.sindyLeastSquaresLoss_nonneg`.
* **Vector-valued RKHS & Representer Theorem** (`namespace RKHS`):
  `RKHS.IsMatrixReproducingKernel`, `RKHS.isMatrixReproducingKernel_def`,
  `RKHS.isMatrixReproducingKernel_iff`, `RKHS.matrixToOpKernel`, `RKHS.matrixToOpKernel_def`,
  `RKHS.matrixToOpKernel_apply`, `RKHS.opToMatrixKernel`, `RKHS.opToMatrixKernel_def`,
  `RKHS.opToMatrixKernel_apply`, `RKHS.opToMatrixKernel_matrixToOpKernel`,
  `RKHS.matrixToOpKernel_opToMatrixKernel`, `RKHS.posSemidef_matrixToOpKernel_iff`,
  `RKHS.isMatrixReproducingKernel_opToMatrixKernel`,
  `RKHS.exists_vrkhs_of_isMatrixReproducingKernel`, `RKHS.vrkhs_unique_of_opToMatrixKernel_eq`,
  `RKHS.unscaledSampleEvalCLM`, `RKHS.unscaledSampleEvalCLM_def`,
  `RKHS.unscaledSampleEvalCLM_apply`, `RKHS.adjoint_unscaledSampleEvalCLM_apply`,
  `RKHS.vrkhsRegObjective`, `RKHS.vrkhsRegObjective_def`, `RKHS.vrkhsRegObjective_apply`,
  `RKHS.vrkhsRegObjective_eq_tikhonovFunctional`, `RKHS.vrkhsRegMinimizer`,
  `RKHS.vrkhsRegMinimizer_def`, `RKHS.isLeast_vrkhsRegObjective`,
  `RKHS.vrkhsRegObjective_lt_of_ne_vrkhsRegMinimizer`, `RKHS.eq_vrkhsRegMinimizer_of_isMinOn`,
  `RKHS.vrkhsRegMinimizer_normal_eq`, `RKHS.exists_and_representer_vrkhsRegObjective`.

## Source correspondence

Anchored to `rkhs4dd.tex` (`arXiv:2504.01289v1`):

* Table 1 & Kronecker identities (Section 4.2, lines 455–457 and 557–562):
  `Matrix.vecCols`, `Matrix.unvecCols`, `Matrix.vecColsLinearEquiv`, `Matrix.norm_toLp_vecCols`,
  `Matrix.kronecker_one_mulVec_vecCols`, `Matrix.vecCols_dotProduct_kronecker_one_mulVec`,
  `Matrix.vecCols_dotProduct_kronecker_one_mulVec_of_isSymm`,
  `Matrix.vecCols_dotProduct_kronecker_one_mulVec_eq_trace_mul_transpose`.
* Section 1 (`\label{update1}`, lines 63–69): `RKHS.IsAutonomousTrajectory`.
* Section 2.1 (`\label{candbasis}`, lines 121–133): `RKHS.sindyDictMatrix`,
  `RKHS.sindyVectorField`, `RKHS.stateDataMatrix`, `RKHS.sindy_stateDataMatrix_eq`,
  `RKHS.sindy_stateDataMatrix_deriv_eq`, `RKHS.sindyLeastSquaresLoss`.
* Section 2.2, Definition 2.1 (lines 148–156): `RKHS.IsMatrixReproducingKernel`,
  `RKHS.matrixToOpKernel`, `RKHS.opToMatrixKernel`, `RKHS.posSemidef_matrixToOpKernel_iff`,
  `RKHS.isMatrixReproducingKernel_opToMatrixKernel`.
* Section 2.2, Definition 2.2 (`\label{def:vrkhs}`, lines 158–164) & Moore--Aronszajn Theorem
  (lines 168–170): `RKHS.exists_vrkhs_of_isMatrixReproducingKernel`,
  `RKHS.vrkhs_unique_of_opToMatrixKernel_eq`.
* Section 2.2, Representer Theorem (`\label{thm:rt}`, Eq. `\label{regu2}`, lines 174–184):
  `RKHS.unscaledSampleEvalCLM`, `RKHS.vrkhsRegObjective`, `RKHS.vrkhsRegMinimizer`,
  `RKHS.isLeast_vrkhsRegObjective`, `RKHS.eq_vrkhsRegMinimizer_of_isMinOn`,
  `RKHS.vrkhsRegMinimizer_normal_eq`, `RKHS.exists_and_representer_vrkhsRegObjective`.

## Formalization Notes

* In Section 2.2, Definition 2.1(2) (line 153) writes `\sum_{i=1}^N \langle K(x_i, x_j) z_i,
  z_j \rangle_2 \ge 0`, omitting the inner index `j=1` and swapping `z_i, z_j`; under symmetry
  `K(x_i, x_j) = K(x_j, x_i)ᵀ`, the double sum `∑ i, ∑ j, ⟪K (x i) (x j) (z j), z i⟫` matches the
  operator positive-semidefiniteness condition.
* In Section 2.2, Definition 2.2(2) (line 162) and the Representer Theorem (line 181) write
  `K(x, ·) v` instead of `K(·, x) v` (`RKHS.kerFun H x v`), whereas Definition 2.2(1) (line 161)
  uses `x ↦ K(x, x') v`. For general non-symmetric matrix values `K(x, y) = K(y, x)ᵀ`, the
  reproducing element at `x` is `y ↦ K(y, x) v = RKHS.kerFun H x v`, formalized here.
-/

public section

noncomputable section

open _root_.RKHS
open scoped InnerProductSpace _root_.Matrix

namespace Papers.arxiv_2504_01289

/-! ### Part 1: Column-Stacking Vectorization & Kronecker--Frobenius Bridges -/

namespace Matrix

/-- Column-stacking vectorization of a `d × n` real matrix `M`, placing column `i` in slice
`(i, ·) : Fin n × Fin d → ℝ`. -/
def vecCols {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) : Fin n × Fin d → ℝ :=
  fun p ↦ M p.2 p.1

/-- Unfolding formula for `Matrix.vecCols`. -/
theorem vecCols_def {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    vecCols M = fun p ↦ M p.2 p.1 := by rfl

/-- Evaluation formula for `Matrix.vecCols`. -/
@[simp, grind =]
theorem vecCols_apply {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (p : Fin n × Fin d) :
    vecCols M p = M p.2 p.1 := by rfl

/-- Inverse matricization reshaping a stacked vector `v : Fin n × Fin d → ℝ` into a `d × n` real
matrix whose `i`-th column is `r ↦ v (i, r)`. -/
def unvecCols {d n : ℕ} (v : Fin n × Fin d → ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ v (i, r)

/-- Unfolding formula for `Matrix.unvecCols`. -/
theorem unvecCols_def {d n : ℕ} (v : Fin n × Fin d → ℝ) :
    unvecCols v = Matrix.of fun r i ↦ v (i, r) := by rfl

/-- Entry evaluation formula for `Matrix.unvecCols`. -/
@[simp, grind =]
theorem unvecCols_apply {d n : ℕ} (v : Fin n × Fin d → ℝ) (r : Fin d) (i : Fin n) :
    unvecCols v r i = v (i, r) := by rfl

/-- Applying `Matrix.unvecCols` after `Matrix.vecCols` recovers the original matrix. -/
@[simp]
theorem unvecCols_vecCols {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    unvecCols (vecCols M) = M := by
  ext r i
  simp

/-- Applying `Matrix.vecCols` after `Matrix.unvecCols` recovers the original vector. -/
@[simp]
theorem vecCols_unvecCols {d n : ℕ} (v : Fin n × Fin d → ℝ) :
    vecCols (unvecCols v) = v := by
  ext ⟨i, r⟩
  simp

/-- Column-stacking vectorization as a real linear equivalence between `Matrix (Fin d) (Fin n) ℝ`
and `Fin n × Fin d → ℝ`. -/
def vecColsLinearEquiv (d n : ℕ) : Matrix (Fin d) (Fin n) ℝ ≃ₗ[ℝ] (Fin n × Fin d → ℝ) where
  toFun := vecCols
  invFun := unvecCols
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := unvecCols_vecCols
  right_inv := vecCols_unvecCols

/-- Forward application of `Matrix.vecColsLinearEquiv`. -/
@[simp]
theorem vecColsLinearEquiv_apply (d n : ℕ) (M : Matrix (Fin d) (Fin n) ℝ) :
    vecColsLinearEquiv d n M = vecCols M := by rfl

/-- Inverse application of `Matrix.vecColsLinearEquiv`. -/
@[simp]
theorem vecColsLinearEquiv_symm_apply (d n : ℕ) (v : Fin n × Fin d → ℝ) :
    (vecColsLinearEquiv d n).symm v = unvecCols v := by rfl

open scoped Matrix.Norms.Frobenius in
/-- The Euclidean `L²` norm of `WithLp.toLp 2 (Matrix.vecCols M)` equals the Frobenius norm
`‖M‖`. -/
theorem norm_toLp_vecCols {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (vecCols M)‖ = ‖M‖ := by
  rw [PiLp.norm_eq_of_L2, _root_.Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [← Finset.univ_product_univ, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecCols_apply, Real.norm_eq_abs, sq_abs, Real.rpow_two]

open scoped Matrix.Norms.Frobenius in
/-- The squared Euclidean `L²` norm of `WithLp.toLp 2 (Matrix.vecCols M)` equals the squared
Frobenius norm `‖M‖ ^ 2`. -/
theorem norm_toLp_vecCols_sq {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (vecCols M)‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [norm_toLp_vecCols]

section Kronecker

open scoped Kronecker

/-- For any `A : Matrix (Fin n) (Fin n) ℝ` and `M : Matrix (Fin d) (Fin n) ℝ`, multiplying
`vecCols M` on the left by `A ⊗ₖ 1` corresponds to right-multiplying `M` by `Aᵀ`. -/
theorem kronecker_one_mulVec_vecCols_transpose {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vecCols M = vecCols (M * Aᵀ) := by
  ext ⟨i, r⟩
  simp only [_root_.Matrix.mulVec, dotProduct, vecCols_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [_root_.Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro s _ hs
    simp [Matrix.one_apply_ne hs.symm]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- For a symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ`, multiplying `vecCols M` on the left by
`A ⊗ₖ 1` equals `vecCols (M * A)`. -/
theorem kronecker_one_mulVec_vecCols {d n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (M : Matrix (Fin d) (Fin n) ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vecCols M = vecCols (M * A) := by
  rw [kronecker_one_mulVec_vecCols_transpose, hA.eq]

/-- Quadratic form of `G₁ ⊗ₖ 1` on `vecCols V` expressed as the matrix trace
`(Vᵀ * V * G₁ᵀ).trace`. -/
theorem vecCols_dotProduct_kronecker_one_mulVec {d n : ℕ} (G₁ : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin d) (Fin n) ℝ) :
    vecCols V ⬝ᵥ ((G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vecCols V) =
      (Vᵀ * V * G₁ᵀ).trace := by
  rw [kronecker_one_mulVec_vecCols_transpose]
  simp only [dotProduct, vecCols_apply, _root_.Matrix.trace, _root_.Matrix.diag_apply]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ r : Fin d, V r i * ∑ j : Fin n, V r j * G₁ i j
      = ∑ r : Fin d, ∑ j : Fin n, V r i * V r j * G₁ i j := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n, ∑ r : Fin d, V r i * V r j * G₁ i j := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ r : Fin d, V r i * V r j) * G₁ i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]

/-- When `G₁` is symmetric, the quadratic form of `G₁ ⊗ₖ 1` on `vecCols V` equals
`(Vᵀ * V * G₁).trace`. -/
theorem vecCols_dotProduct_kronecker_one_mulVec_of_isSymm {d n : ℕ}
    {G₁ : Matrix (Fin n) (Fin n) ℝ} (hG₁ : G₁.IsSymm) (V : Matrix (Fin d) (Fin n) ℝ) :
    vecCols V ⬝ᵥ ((G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vecCols V) =
      (Vᵀ * V * G₁).trace := by
  rw [vecCols_dotProduct_kronecker_one_mulVec, hG₁.eq]

/-- When `G₁` is symmetric, the quadratic form of `G₁ ⊗ₖ 1` on `vecCols V` equals
`(V * G₁ * Vᵀ).trace`. -/
theorem vecCols_dotProduct_kronecker_one_mulVec_eq_trace_mul_transpose {d n : ℕ}
    {G₁ : Matrix (Fin n) (Fin n) ℝ} (hG₁ : G₁.IsSymm) (V : Matrix (Fin d) (Fin n) ℝ) :
    vecCols V ⬝ᵥ ((G₁ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ vecCols V) =
      (V * G₁ * Vᵀ).trace := by
  rw [vecCols_dotProduct_kronecker_one_mulVec_of_isSymm hG₁, Matrix.mul_assoc,
    Matrix.trace_mul_comm]

end Kronecker

end Matrix

/-! ### Part 2: Autonomous Dynamical Systems & SINDy Framework -/

namespace RKHS

/-- A trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` solves the autonomous initial-value problem
`dx/dt = f (x t)` on `[0, T]` with initial condition `x 0 = x₀` in the `HasDerivWithinAt` sense
over `Set.Icc 0 T`. -/
def IsAutonomousTrajectory {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t)) (Set.Icc (0 : ℝ) T) t

/-- Unfolding formula for `RKHS.IsAutonomousTrajectory`. -/
theorem isAutonomousTrajectory_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAutonomousTrajectory f x₀ T x =
      (x 0 = x₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t)) (Set.Icc (0 : ℝ) T) t) := by
  rfl

/-- Characterization of `RKHS.IsAutonomousTrajectory`. -/
@[simp, grind =]
theorem isAutonomousTrajectory_iff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAutonomousTrajectory f x₀ T x ↔
      x 0 = x₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (f (x t)) (Set.Icc (0 : ℝ) T) t := by
  rfl

/-- Candidate-function SINDy dictionary matrix `Θ(X) ∈ ℝ^{n × J}` with `(i, j)`-entry `ψ j (X i)`.
-/
def sindyDictMatrix {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin J) ℝ :=
  Matrix.of fun i j ↦ ψ j (X i)

/-- Unfolding formula for `RKHS.sindyDictMatrix`. -/
theorem sindyDictMatrix_def {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sindyDictMatrix ψ X = Matrix.of fun i j ↦ ψ j (X i) := by rfl

/-- Entry evaluation formula for `RKHS.sindyDictMatrix`. -/
@[simp, grind =]
theorem sindyDictMatrix_apply {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin J) :
    sindyDictMatrix ψ X i j = ψ j (X i) := by rfl

/-- Parameterized SINDy vector field `x ↦ (∑ j, W j r * ψ j x)_{r=1}^d` built from dictionary
functions `ψ` and coefficient matrix `W : Matrix (Fin J) (Fin d) ℝ`. -/
def sindyVectorField {d J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ ∑ j : Fin J, W j r * ψ j x

/-- Unfolding formula for `RKHS.sindyVectorField`. -/
theorem sindyVectorField_def {d J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sindyVectorField ψ W x = WithLp.toLp 2 fun r ↦ ∑ j : Fin J, W j r * ψ j x := by rfl

/-- Coordinate function of `RKHS.sindyVectorField`. -/
@[simp, grind =]
theorem sindyVectorField_ofLp {d J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (sindyVectorField ψ W x).ofLp = fun r ↦ ∑ j : Fin J, W j r * ψ j x := by rfl

/-- State data matrix `X_mat ∈ ℝ^{n × d}` whose `i`-th row is `(X i).ofLp`. -/
def stateDataMatrix {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i r ↦ (X i).ofLp r

/-- Unfolding formula for `RKHS.stateDataMatrix`. -/
theorem stateDataMatrix_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    stateDataMatrix X = Matrix.of fun i r ↦ (X i).ofLp r := by rfl

/-- Entry evaluation formula for `RKHS.stateDataMatrix`. -/
@[simp, grind =]
theorem stateDataMatrix_apply {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (r : Fin d) :
    stateDataMatrix X i r = (X i).ofLp r := by rfl

/-- Matrix form of the SINDy representation evaluated at state samples `X`:
`stateDataMatrix (fun i ↦ sindyVectorField ψ W (X i)) = sindyDictMatrix ψ X * W`. -/
theorem sindy_stateDataMatrix_eq {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    stateDataMatrix (fun i ↦ sindyVectorField ψ W (X i)) = sindyDictMatrix ψ X * W := by
  ext i r
  simp only [stateDataMatrix_apply, sindyVectorField_ofLp, Matrix.mul_apply, sindyDictMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Along an autonomous trajectory `x` generated by `sindyVectorField ψ W` on `[0, T]` with
`0 < T`, any sample derivatives `dotX i` matching `HasDerivWithinAt x (dotX i) (Set.Icc 0 T) (t i)`
at `t i ∈ Set.Icc 0 T` satisfy `stateDataMatrix dotX = sindyDictMatrix ψ (fun i ↦ x (t i)) * W`.
-/
theorem sindy_stateDataMatrix_deriv_eq {d n J : ℕ}
    (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ) (W : Matrix (Fin J) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T)
    (x : ℝ → EuclideanSpace ℝ (Fin d))
    (hx : IsAutonomousTrajectory (sindyVectorField ψ W) x₀ T x)
    (t : Fin n → ℝ) (ht : ∀ i : Fin n, t i ∈ Set.Icc (0 : ℝ) T)
    (dotX : Fin n → EuclideanSpace ℝ (Fin d))
    (hdotX : ∀ i : Fin n, HasDerivWithinAt x (dotX i) (Set.Icc (0 : ℝ) T) (t i)) :
    stateDataMatrix dotX = sindyDictMatrix ψ (fun i ↦ x (t i)) * W := by
  have hdot_eq : dotX = fun i ↦ sindyVectorField ψ W (x (t i)) := by
    funext i
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) T) (t i) :=
      uniqueDiffOn_Icc hT (t i) (ht i)
    have h1 := (hdotX i).derivWithin hu
    have h2 := (hx.2 (t i) (ht i)).derivWithin hu
    exact h1.symm.trans h2
  rw [hdot_eq]
  exact sindy_stateDataMatrix_eq ψ W (fun i ↦ x (t i))

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius least-squares loss `‖dotY - sindyDictMatrix ψ Y * W‖_F ^ 2` for SINDy
coefficient estimation. -/
def sindyLeastSquaresLoss {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (dotY : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) : ℝ :=
  ‖dotY - sindyDictMatrix ψ Y * W‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Unfolding formula for `RKHS.sindyLeastSquaresLoss`. -/
theorem sindyLeastSquaresLoss_def {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (dotY : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) :
    sindyLeastSquaresLoss ψ Y dotY W = ‖dotY - sindyDictMatrix ψ Y * W‖ ^ 2 := by rfl

/-- The SINDy least-squares loss is always nonnegative. -/
theorem sindyLeastSquaresLoss_nonneg {d n J : ℕ} (ψ : Fin J → EuclideanSpace ℝ (Fin d) → ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin d)) (dotY : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin J) (Fin d) ℝ) :
    0 ≤ sindyLeastSquaresLoss ψ Y dotY W := by
  rw [sindyLeastSquaresLoss_def]
  exact sq_nonneg _

/-! ### Part 3: Vector-Valued RKHS, Moore--Aronszajn, and Representer Theorem -/

/-- A map `K : X → X → Matrix (Fin d) (Fin d) ℝ` is an `ℝ^d`-valued reproducing kernel on `X` if
`K x x' = (K x' x)ᵀ` for all `x, x' : X` and every finite quadratic form
`∑ i, ∑ j, ⟪K (x i) (x j) (z j), z i⟫_ℝ` is nonnegative. -/
def IsMatrixReproducingKernel {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ x x' : X, K x x' = (K x' x)ᵀ) ∧
    ∀ (N : ℕ) (x : Fin N → X) (z : Fin N → EuclideanSpace ℝ (Fin d)),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ

/-- Unfolding formula for `RKHS.IsMatrixReproducingKernel`. -/
theorem isMatrixReproducingKernel_def {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    IsMatrixReproducingKernel K =
      ((∀ x x' : X, K x x' = (K x' x)ᵀ) ∧
        ∀ (N : ℕ) (x : Fin N → X) (z : Fin N → EuclideanSpace ℝ (Fin d)),
          0 ≤ ∑ i : Fin N, ∑ j : Fin N,
            ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ) := by rfl

/-- Characterization of `RKHS.IsMatrixReproducingKernel`. -/
@[simp, grind =]
theorem isMatrixReproducingKernel_iff {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    IsMatrixReproducingKernel K ↔
      (∀ x x' : X, K x x' = (K x' x)ᵀ) ∧
        ∀ (N : ℕ) (x : Fin N → X) (z : Fin N → EuclideanSpace ℝ (Fin d)),
          0 ≤ ∑ i : Fin N, ∑ j : Fin N,
            ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ := by rfl

/-- Convert a matrix-valued kernel `K : X → X → Matrix (Fin d) (Fin d) ℝ` into an
operator-valued kernel matrix on `EuclideanSpace ℝ (Fin d)`. -/
def matrixToOpKernel {X : Type*} {d : ℕ} (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    Matrix X X (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
  Matrix.of fun x x' ↦ (Matrix.toEuclideanLin (K x x')).toContinuousLinearMap

/-- Unfolding formula for `RKHS.matrixToOpKernel`. -/
theorem matrixToOpKernel_def {X : Type*} {d : ℕ} (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    matrixToOpKernel K =
      Matrix.of fun x x' ↦ (Matrix.toEuclideanLin (K x x')).toContinuousLinearMap := by rfl

/-- Entry evaluation formula for `RKHS.matrixToOpKernel`. -/
@[simp, grind =]
theorem matrixToOpKernel_apply {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) (x x' : X) :
    matrixToOpKernel K x x' = (Matrix.toEuclideanLin (K x x')).toContinuousLinearMap := by rfl

/-- Convert an operator-valued kernel matrix on `EuclideanSpace ℝ (Fin d)` into a matrix-valued
kernel `X → X → Matrix (Fin d) (Fin d) ℝ` via the standard basis `EuclideanSpace.single s 1`. -/
def opToMatrixKernel {X : Type*} {d : ℕ}
    (K : Matrix X X (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) (x x' : X) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r s ↦ (K x x' (EuclideanSpace.single s 1)).ofLp r

/-- Unfolding formula for `RKHS.opToMatrixKernel`. -/
theorem opToMatrixKernel_def {X : Type*} {d : ℕ}
    (K : Matrix X X (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) (x x' : X) :
    opToMatrixKernel K x x' = Matrix.of fun r s ↦ (K x x' (EuclideanSpace.single s 1)).ofLp r := by
  rfl

/-- Entry evaluation formula for `RKHS.opToMatrixKernel`. -/
@[simp, grind =]
theorem opToMatrixKernel_apply {X : Type*} {d : ℕ}
    (K : Matrix X X (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x x' : X) (r s : Fin d) :
    opToMatrixKernel K x x' r s = (K x x' (EuclideanSpace.single s 1)).ofLp r := by rfl

/-- Round-trip identity: `opToMatrixKernel (matrixToOpKernel K) = K`. -/
@[simp]
theorem opToMatrixKernel_matrixToOpKernel {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    opToMatrixKernel (matrixToOpKernel K) = K := by
  ext x x' r s
  simp [opToMatrixKernel_apply, matrixToOpKernel_apply, Matrix.toLpLin_apply]

/-- Round-trip identity: `matrixToOpKernel (opToMatrixKernel K) = K`. -/
@[simp]
theorem matrixToOpKernel_opToMatrixKernel {X : Type*} {d : ℕ}
    (K : Matrix X X (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    matrixToOpKernel (opToMatrixKernel K) = K := by
  ext x x' v r
  have hv : v = ∑ s : Fin d, v.ofLp s • EuclideanSpace.single s (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  calc
    (matrixToOpKernel (opToMatrixKernel K) x x' v).ofLp r
        = ∑ s : Fin d, (K x x' (EuclideanSpace.single s 1)).ofLp r * v.ofLp s := by
          simp [matrixToOpKernel_apply, opToMatrixKernel_apply, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct]
    _ = ∑ s : Fin d, v.ofLp s * (K x x' (EuclideanSpace.single s 1)).ofLp r := by
          refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    _ = (K x x' v).ofLp r := by
          conv_rhs => rw [hv]
          simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]

private lemma adjoint_toContinuousLinearMap_toEuclideanLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.adjoint =
      (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap := by
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  congr 1
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

private lemma sum_finset_sum_single {ι α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {s : Finset ι} {f : ι → α} {v : ι → M} {g : α → M → N}
    (hg0 : ∀ a, g a 0 = 0) (hgadd : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, Finsupp.single (f i) (v i)).sum g = ∑ i ∈ s, g (f i) (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.sum_add_index' hg0 hgadd,
      Finsupp.sum_single_index (hg0 (f i)), ih]

/-- An operator kernel `matrixToOpKernel K` on `EuclideanSpace ℝ (Fin d)` is positive semidefinite
in Mathlib's `Matrix.PosSemidef` sense if and only if `K` satisfies `IsMatrixReproducingKernel`.
-/
theorem posSemidef_matrixToOpKernel_iff {X : Type*} {d : ℕ}
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    (matrixToOpKernel K).PosSemidef ↔ IsMatrixReproducingKernel K := by
  classical
  rw [posSemidef_iff_re_sum_kernel', isMatrixReproducingKernel_iff]
  have hHerm : (matrixToOpKernel K).IsHermitian ↔ ∀ x x' : X, K x x' = (K x' x)ᵀ := by
    constructor
    · intro hH x x'
      have h1 : (matrixToOpKernel K x' x).adjoint = matrixToOpKernel K x x' := hH.apply x x'
      rw [matrixToOpKernel_apply, matrixToOpKernel_apply,
        adjoint_toContinuousLinearMap_toEuclideanLin] at h1
      exact (Matrix.toEuclideanLin.injective (LinearMap.toContinuousLinearMap.injective h1)).symm
    · intro hsym
      ext x x'
      rw [Matrix.conjTranspose_apply, matrixToOpKernel_apply,
        ContinuousLinearMap.star_eq_adjoint, adjoint_toContinuousLinearMap_toEuclideanLin,
        matrixToOpKernel_apply, ← hsym x x']
  refine and_congr hHerm ⟨fun hpsd N x z ↦ ?_, fun hquad vv ↦ ?_⟩
  · let vv : X →₀ EuclideanSpace ℝ (Fin d) := ∑ j : Fin N, Finsupp.single (x j) (z j)
    have hnn := hpsd vv
    simp only [RCLike.re_to_real] at hnn
    let g : X → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦
      vv.sum fun y' w' ↦ ⟪matrixToOpKernel K y' y w, w'⟫_ℝ
    have hg0 : ∀ y, g y 0 = 0 := fun y ↦ by simp [g]
    have hgadd : ∀ y w₁ w₂, g y (w₁ + w₂) = g y w₁ + g y w₂ := fun y w₁ w₂ ↦ by
      simp [g, map_add, inner_add_left, Finsupp.sum_add]
    have houter : vv.sum g = ∑ j : Fin N, g (x j) (z j) :=
      sum_finset_sum_single hg0 hgadd
    have hinner : ∀ j : Fin N, g (x j) (z j) =
        ∑ i : Fin N, ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ := fun j ↦ by
      dsimp [g, vv]
      exact sum_finset_sum_single (fun _ ↦ inner_zero_right _) (fun _ _ _ ↦ inner_add_right _ _ _)
    have htot : (vv.sum fun y w ↦ vv.sum fun y' w' ↦ ⟪matrixToOpKernel K y' y w, w'⟫_ℝ) =
        ∑ i : Fin N, ∑ j : Fin N, ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ := by
      change vv.sum g = _
      rw [houter]
      simp_rw [hinner]
      exact Finset.sum_comm
    linarith
  · simp only [RCLike.re_to_real]
    let N := vv.support.card
    let e : Fin N ≃ vv.support := (vv.support.equivFin).symm
    let x : Fin N → X := fun i ↦ (e i).1
    let z : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ vv (x i)
    have hnn := hquad N x z
    have hsum_eq :
        (vv.sum fun y w ↦ vv.sum fun y' w' ↦ ⟪matrixToOpKernel K y' y w, w'⟫_ℝ) =
          ∑ i : Fin N, ∑ j : Fin N, ⟪Matrix.toEuclideanLin (K (x i) (x j)) (z j), z i⟫_ℝ := by
      simp_rw [Finsupp.sum]
      rw [Finset.sum_comm]
      have houter :
          (∑ y' ∈ vv.support, ∑ y ∈ vv.support, ⟪matrixToOpKernel K y' y (vv y), vv y'⟫_ℝ) =
            ∑ i : Fin N, ∑ y ∈ vv.support, ⟪matrixToOpKernel K (x i) y (vv y), z i⟫_ℝ := by
        rw [← Finset.sum_attach vv.support]
        refine Fintype.sum_equiv e.symm _ _ fun y' ↦ ?_
        simp [x, z, e]
      rw [houter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach vv.support]
      refine Fintype.sum_equiv e.symm _ _ fun y ↦ ?_
      simp [x, z, e, matrixToOpKernel_apply]
    linarith

/-- The matrix kernel `opToMatrixKernel (kernel H)` of any complete `EuclideanSpace ℝ (Fin d)`-
valued RKHS `H` is a matrix-valued reproducing kernel. -/
theorem isMatrixReproducingKernel_opToMatrixKernel {X : Type*} {d : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] :
    IsMatrixReproducingKernel (opToMatrixKernel (kernel H)) := by
  rw [← posSemidef_matrixToOpKernel_iff, matrixToOpKernel_opToMatrixKernel]
  exact posSemidef_kernel H

universe u in
/-- **Moore--Aronszajn existence for vector-valued RKHSs**: every matrix-valued reproducing kernel
`K : X → X → Matrix (Fin d) (Fin d) ℝ` admits a complete `ℝ^d`-valued RKHS `H` with matrix kernel
`opToMatrixKernel (kernel H) = K`, satisfying `(kerFun H x' v) x = Matrix.toEuclideanLin (K x x') v`
and the reproducing property `⟪φ, kerFun H x v⟫_ℝ = ⟪φ x, v⟫_ℝ`. -/
theorem exists_vrkhs_of_isMatrixReproducingKernel {X : Type u} {d : ℕ}
    {K : X → X → Matrix (Fin d) (Fin d) ℝ} (hK : IsMatrixReproducingKernel K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H X (EuclideanSpace ℝ (Fin d))),
      opToMatrixKernel (kernel H) = K ∧
      (∀ (x x' : X) (v : EuclideanSpace ℝ (Fin d)),
        kerFun H x' v x = Matrix.toEuclideanLin (K x x') v) ∧
      (∀ (φ : H) (x : X) (v : EuclideanSpace ℝ (Fin d)),
        ⟪φ, kerFun H x v⟫_ℝ = ⟪φ x, v⟫_ℝ) := by
  let : Fact (matrixToOpKernel K).PosSemidef := ⟨(posSemidef_matrixToOpKernel_iff K).mpr hK⟩
  refine ⟨OfKernel (matrixToOpKernel K), inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_⟩
  · rw [OfKernel.kernel_ofKernel, opToMatrixKernel_matrixToOpKernel]
  · intro x x' v
    rw [kerFun_apply, OfKernel.kernel_ofKernel, matrixToOpKernel_apply]
    rfl
  · intro φ x v
    exact inner_kerFun x v φ

/-- **Moore--Aronszajn uniqueness for vector-valued RKHSs**: if two complete `ℝ^d`-valued RKHSs
`H₁` and `H₂` have the same matrix kernel `opToMatrixKernel (kernel H₁) = opToMatrixKernel
(kernel H₂)`, there is a unique function-preserving linear isometry equivalence `U : H₁ ≃ₗᵢ[ℝ] H₂`,
their underlying function sets coincide, and equal underlying functions have equal Hilbert norms.
-/
theorem vrkhs_unique_of_opToMatrixKernel_eq {X : Type*} {d : ℕ}
    (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [RKHS ℝ H₁ X (EuclideanSpace ℝ (Fin d))]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X (EuclideanSpace ℝ (Fin d))]
    (hker : opToMatrixKernel (kernel H₁) = opToMatrixKernel (kernel H₂)) :
    (∃! U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ (φ : H₁) (x : X), U φ x = φ x) ∧
    Set.range (fun φ : H₁ ↦ (⇑φ : X → EuclideanSpace ℝ (Fin d))) =
      Set.range (fun φ : H₂ ↦ (⇑φ : X → EuclideanSpace ℝ (Fin d))) ∧
    ∀ (φ₁ : H₁) (φ₂ : H₂), ⇑φ₁ = ⇑φ₂ → ‖φ₁‖ = ‖φ₂‖ := by
  have hkerOp : kernel H₁ = kernel H₂ := by
    simpa [matrixToOpKernel_opToMatrixKernel] using congrArg matrixToOpKernel hker
  obtain ⟨U, hU⟩ :=
    (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (𝕜 := ℝ) (H₁ := H₁) (H₂ := H₂)).mpr hkerOp
  refine ⟨⟨U, hU, fun U' hU' ↦ LinearIsometryEquiv.ext fun φ ↦ RKHS.ext fun x ↦ ?_⟩, ?_, ?_⟩
  · rw [hU' φ x, hU φ x]
  · ext f
    constructor
    · rintro ⟨φ₁, rfl⟩
      exact ⟨U φ₁, funext fun x ↦ hU φ₁ x⟩
    · rintro ⟨φ₂, rfl⟩
      refine ⟨U.symm φ₂, funext fun x ↦ ?_⟩
      simpa using (hU (U.symm φ₂) x).symm
  · intro φ₁ φ₂ hfeq
    have hUeq : U φ₁ = φ₂ := RKHS.ext fun x ↦ by
      rw [hU φ₁ x]
      exact congrFun hfeq x
    rw [← hUeq, U.norm_map]

/-- Unscaled finite-sample evaluation operator `φ ↦ WithLp.toLp 2 (fun i ↦ φ (x i))` from an
`ℝ^d`-valued RKHS `H` into `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))`. -/
def unscaledSampleEvalCLM {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ} (x : Fin n → X) :
    H →L[ℝ] PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ eval H (x i))

/-- Unfolding formula for `RKHS.unscaledSampleEvalCLM`. -/
theorem unscaledSampleEvalCLM_def {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ} (x : Fin n → X) :
    unscaledSampleEvalCLM H x =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦ eval H (x i)) := by rfl

/-- Coordinate evaluation of `RKHS.unscaledSampleEvalCLM`. -/
@[simp, grind =]
theorem unscaledSampleEvalCLM_apply {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ}
    (x : Fin n → X) (φ : H) (i : Fin n) :
    unscaledSampleEvalCLM H x φ i = φ (x i) := by
  simp [unscaledSampleEvalCLM_def]

/-- Adjoint of `RKHS.unscaledSampleEvalCLM H x`: for any `z : PiLp 2 (fun _ : Fin n ↦ _)`,
`(unscaledSampleEvalCLM H x).adjoint z = ∑ i : Fin n, kerFun H (x i) (z i)`. -/
theorem adjoint_unscaledSampleEvalCLM_apply {X : Type*} {d : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ} (x : Fin n → X)
    (z : PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))) :
    (unscaledSampleEvalCLM H x).adjoint z = ∑ i : Fin n, kerFun H (x i) (z i) := by
  refine ext_inner_right ℝ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unscaledSampleEvalCLM_apply, kerFun_inner]

/-- Regularized least-squares objective
`J(φ) = ∑ i, ‖φ (x i) - z i‖ ^ 2 + lam * ‖φ‖ ^ 2` in an `ℝ^d`-valued RKHS `H`. -/
def vrkhsRegObjective {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ}
    (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) : ℝ :=
  (∑ i : Fin n, ‖φ (x i) - z i‖ ^ 2) + lam * ‖φ‖ ^ 2

/-- Unfolding formula for `RKHS.vrkhsRegObjective`. -/
theorem vrkhsRegObjective_def {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ}
    (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) :
    vrkhsRegObjective H x z lam φ = (∑ i : Fin n, ‖φ (x i) - z i‖ ^ 2) + lam * ‖φ‖ ^ 2 := by
  rfl

/-- Evaluation formula for `RKHS.vrkhsRegObjective`. -/
@[simp, grind =]
theorem vrkhsRegObjective_apply {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ}
    (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) :
    vrkhsRegObjective H x z lam φ = (∑ i : Fin n, ‖φ (x i) - z i‖ ^ 2) + lam * ‖φ‖ ^ 2 := by
  rfl

/-- `RKHS.vrkhsRegObjective` equals the Hilbert-space Tikhonov functional of
`unscaledSampleEvalCLM H x` at target `WithLp.toLp 2 z` and zero prior. -/
theorem vrkhsRegObjective_eq_tikhonovFunctional {X : Type*} {d : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) (lam : ℝ) (φ : H) :
    vrkhsRegObjective H x z lam φ =
      (unscaledSampleEvalCLM H x).tikhonovFunctional (WithLp.toLp 2 z) 0 lam φ := by
  rw [vrkhsRegObjective_def, ContinuousLinearMap.tikhonovFunctional_def, sub_zero,
    PiLp.norm_sq_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Unique global minimizer of `RKHS.vrkhsRegObjective H x z lam` for `0 < lam`, obtained via
`ContinuousLinearMap.tikhonovMinimizer`. -/
def vrkhsRegMinimizer {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) : H :=
  (unscaledSampleEvalCLM H x).tikhonovMinimizer hlam (WithLp.toLp 2 z) 0

/-- Unfolding formula for `RKHS.vrkhsRegMinimizer`. -/
theorem vrkhsRegMinimizer_def {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    vrkhsRegMinimizer H x z hlam =
      (unscaledSampleEvalCLM H x).tikhonovMinimizer hlam (WithLp.toLp 2 z) 0 := by rfl

/-- Global `IsLeast` optimality of `vrkhsRegMinimizer H x z hlam` for
`vrkhsRegObjective H x z lam`. -/
theorem isLeast_vrkhsRegObjective {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (vrkhsRegObjective H x z lam))
      (vrkhsRegObjective H x z lam (vrkhsRegMinimizer H x z hlam)) := by
  have hfun : vrkhsRegObjective H x z lam =
      (unscaledSampleEvalCLM H x).tikhonovFunctional (WithLp.toLp 2 z) 0 lam :=
    funext fun φ ↦ vrkhsRegObjective_eq_tikhonovFunctional H x z lam φ
  rw [hfun, vrkhsRegMinimizer_def]
  exact (unscaledSampleEvalCLM H x).isLeast_tikhonovFunctional hlam (WithLp.toLp 2 z) 0

/-- Strict global optimality of `vrkhsRegMinimizer`: any `φ ≠ vrkhsRegMinimizer H x z hlam`
strictly increases `vrkhsRegObjective H x z lam`. -/
theorem vrkhsRegObjective_lt_of_ne_vrkhsRegMinimizer {X : Type*} {d : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))] {n : ℕ}
    (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {φ : H} (hφ : φ ≠ vrkhsRegMinimizer H x z hlam) :
    vrkhsRegObjective H x z lam (vrkhsRegMinimizer H x z hlam) <
      vrkhsRegObjective H x z lam φ := by
  rw [vrkhsRegObjective_eq_tikhonovFunctional, vrkhsRegObjective_eq_tikhonovFunctional]
  exact (unscaledSampleEvalCLM H x).tikhonovFunctional_lt_of_ne_tikhonovMinimizer hlam _ 0 hφ

/-- Any global minimizer of `vrkhsRegObjective H x z lam` on `Set.univ` equals
`vrkhsRegMinimizer H x z hlam`. -/
theorem eq_vrkhsRegMinimizer_of_isMinOn {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam)
    {φ : H} (hmin : IsMinOn (vrkhsRegObjective H x z lam) Set.univ φ) :
    φ = vrkhsRegMinimizer H x z hlam := by
  by_contra hne
  exact (vrkhsRegObjective_lt_of_ne_vrkhsRegMinimizer H x z hlam hne).not_ge
    (hmin (Set.mem_univ _))

/-- Normal equation satisfied by `φStar = vrkhsRegMinimizer H x z hlam`:
`(∑ i, kerFun H (x i) (φStar (x i))) + lam • φStar = ∑ i, kerFun H (x i) (z i)`. -/
theorem vrkhsRegMinimizer_normal_eq {X : Type*} {d : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    {n : ℕ} (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d))
    {lam : ℝ} (hlam : 0 < lam) :
    (∑ i : Fin n, kerFun H (x i) (vrkhsRegMinimizer H x z hlam (x i))) +
        lam • vrkhsRegMinimizer H x z hlam =
      ∑ i : Fin n, kerFun H (x i) (z i) := by
  have h := (unscaledSampleEvalCLM H x).tikhonovMinimizer_normal_eq hlam (WithLp.toLp 2 z) 0
  rw [smul_zero, add_zero, adjoint_unscaledSampleEvalCLM_apply,
    adjoint_unscaledSampleEvalCLM_apply] at h
  simpa [vrkhsRegMinimizer_def] using h

/-- **Representer theorem for vector-valued RKHS regularization**: for any `lam > 0` and finite
sample pairs `(x i, z i)`, `vrkhsRegObjective H x z lam` attains a global minimum on `H`, and every
global minimizer `φStar` admits a finite kernel expansion
`φStar = ∑ i : Fin n, kerFun H (x i) (v i)` for some `v : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem exists_and_representer_vrkhsRegObjective {X : Type*} {d n : ℕ} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X (EuclideanSpace ℝ (Fin d))]
    (x : Fin n → X) (z : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (∃ φStar : H, IsMinOn (vrkhsRegObjective H x z lam) Set.univ φStar) ∧
      ∀ φStar : H, IsMinOn (vrkhsRegObjective H x z lam) Set.univ φStar →
        ∃ v : Fin n → EuclideanSpace ℝ (Fin d), φStar = ∑ i : Fin n, kerFun H (x i) (v i) := by
  refine ⟨⟨vrkhsRegMinimizer H x z hlam, fun φ _ ↦ ?_⟩, fun φStar hmin ↦ ?_⟩
  · exact (isLeast_vrkhsRegObjective H x z hlam).2 ⟨φ, rfl⟩
  · have hφ : φStar = vrkhsRegMinimizer H x z hlam :=
      eq_vrkhsRegMinimizer_of_isMinOn H x z hlam hmin
    refine ⟨fun i ↦ lam⁻¹ • (z i - φStar (x i)), ?_⟩
    have hnorm := vrkhsRegMinimizer_normal_eq H x z hlam
    rw [← hφ] at hnorm
    have hlam_eq : lam • φStar =
        ∑ i : Fin n, kerFun H (x i) (z i - φStar (x i)) := by
      have hsub : lam • φStar =
          (∑ i : Fin n, kerFun H (x i) (z i)) - ∑ i : Fin n, kerFun H (x i) (φStar (x i)) :=
        eq_sub_of_add_eq' hnorm
      rw [hsub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (map_sub (kerFun H (x i)) (z i) (φStar (x i))).symm
    calc
      φStar = lam⁻¹ • (lam • φStar) := (inv_smul_smul₀ hlam.ne' _).symm
      _ = lam⁻¹ • ∑ i : Fin n, kerFun H (x i) (z i - φStar (x i)) := by rw [hlam_eq]
      _ = ∑ i : Fin n, kerFun H (x i) (lam⁻¹ • (z i - φStar (x i))) := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (map_smul (kerFun H (x i)) lam⁻¹ _).symm

end RKHS

end Papers.arxiv_2504_01289
