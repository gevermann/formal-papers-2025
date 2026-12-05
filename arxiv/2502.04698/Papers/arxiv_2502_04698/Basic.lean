module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Algebra.Order.Star.Real

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Preliminaries on Matrix Norms, Centrosymmetric Matrices, and QX Decompositions

This module develops the foundational matrix-norm, Kronecker-product, centrosymmetric, perplectic
orthogonal, and double-cone ("`X`"-type) linear algebra underlying the perturbation and
conditioning theory of the `QX` decomposition of centrosymmetric real matrices.

## Main declarations

- **Frobenius and Euclidean spectral norms and condition numbers**:
  - `frobNorm`, `spectralNorm`: `[DecidableEq]`-free real Frobenius norm `‖A‖_F` and
    Euclidean spectral operator norm `‖A‖_2` on rectangular real matrices `Matrix I J ℝ`.
  - `kappa2`, `skeelCond`: rectangular spectral condition number `‖A‖_2 * ‖A†‖_2` and
    Skeel componentwise condition number `‖|X| |X⁻¹|‖_2`.
  - `spectralNorm_mul_three_le`, `frobNorm_mul_three_le`: mixed submultiplicativity
    bounds `‖U V W‖_2 ≤ ‖U‖_2 ‖V‖_2 ‖W‖_2` and `‖U V W‖_F ≤ ‖U‖_2 ‖V‖_F ‖W‖_2`, together with
    isometric preservation under column-orthonormal factors (`Qᵀ * Q = 1`).
  - `vec_mul_mul_eq_kronecker`, `spectralNorm_kronecker`,
    `kronecker_mul_kronecker`, `kronecker_inv_of_isUnit`,
    `spectralNorm_kroneckerComm_le_one`, `spectralNorm_kroneckerComm_eq_one`:
    vectorization, spectral norm, multiplication, inversion, and commutation-matrix identities for
    Kronecker products.
- **Centrosymmetric, perplectic, and double-cone (`X`-type) matrices**:
  - `revIdent`: the `n × n` reverse identity matrix `R_n`.
  - `IsCentrosymmetric`: centrosymmetric matrices `R_m * A * R_n = A`, closed under linear
    operations, multiplication, transposition, entrywise absolute value, nonsingular inversion, and
    Moore–Penrose pseudoinversion (`IsCentrosymmetric.pinv`).
  - `IsPerplecticCols` and
    `isPerplecticCols_iff_centrosymmetric_and_orthogonalCols`: column-perplectic orthogonal
    matrices (`Qᵀ * R_m * Q = R_n ∧ Qᵀ * Q = 1`) coincide with column-orthonormal centrosymmetric
    matrices.
  - `coneDepth`, `IsDoubleCone`, `IsXMatrix`: cone depth `min i (n - 1 - i)`,
    double-cone ("bowtie") matrices, and centrosymmetric double-cone "`X`"-type matrices, closed
    under algebra operations, entrywise absolute value, centrosymmetric diagonals, and matrix
    inversion (`IsDoubleCone.inv`, `IsXMatrix.inv`).
  - `HasNonnegConeDiag`, `HasPosConeDiag`, `IsWeakQXFactorization`,
    `IsQXFactorization`, `IsFullQXFactorization`: weak, thin, and full `QX`
    factorization predicates and `Fin 4` positive and negative benchmark witnesses.

## Source correspondence

- `arXiv:2502.04698v1`, Section 1 (Introduction, pp. 1–4):
  - Reverse identity `R_n` and centrosymmetric matrices `R_m A R_n = A`: `revIdent`,
    `IsCentrosymmetric`, `isCentrosymmetric_iff_apply`,
    `isCentrosymmetric_iff_revIdent_mul`.
  - Equation `(1.1)` (full `QX` decomposition `A = Q_0 X_0`): `IsFullQXFactorization`.
  - Equation `(1.2)` (thin `QX` decomposition `A = Q X`, perplectic columns, centrosymmetry of
    `Q_0` and `Q`, and "`X`"-type matrices): `IsPerplecticCols`,
    `isPerplecticCols_iff_centrosymmetric_and_orthogonalCols`, `coneDepth`,
    `IsDoubleCone`, `IsXMatrix`, `HasNonnegConeDiag`,
    `HasPosConeDiag`, `IsWeakQXFactorization`, `IsQXFactorization`.
  - Condition number `κ_2(A) = ‖A‖_2 ‖A†‖_2` and Equation `(1.3)` (`‖U V W‖_2` and `‖U V W‖_F`):
    `frobNorm`, `spectralNorm`, `kappa2`, `spectralNorm_mul_le`,
    `spectralNorm_mul_three_le`, `frobNorm_mul_le_spectralNorm_mul_frobNorm`,
    `frobNorm_mul_le_frobNorm_mul_spectralNorm`, `frobNorm_mul_three_le`.
  - Equations `(1.13)`–`(1.17)` (Kronecker product and commutation matrix properties):
    `vec_mul_mul_eq_kronecker`, `spectralNorm_kronecker`,
    `kronecker_mul_kronecker`, `kronecker_inv_of_isUnit`,
    `Matrix.kroneckerComm_mulVec_vec`, `spectralNorm_kroneckerComm_le_one`,
    `spectralNorm_kroneckerComm_eq_one`.
- `arXiv:2502.04698v1`, Section 2.2 (`cond(X) = ‖|X| |X⁻¹|‖_2`, line 620): `skeelCond`,
  `one_le_skeelCond_of_isUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix

open scoped Kronecker

/-! ### 1. Frobenius norm, Euclidean spectral norm, and condition numbers -/

section NormDefs
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Frobenius norm `‖A‖_F = (∑ i, ∑ j, |A i j| ^ 2) ^ (1 / 2)` of a real matrix `A : Matrix I J ℝ`,
packaged without `[DecidableEq]` hypotheses so it can be used simultaneously alongside
`spectralNorm` and `Matrix.maxNorm`. -/
noncomputable def frobNorm (A : Matrix I J ℝ) : ℝ :=
  @Norm.norm (Matrix I J ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A
/-- Definitional expansion of `frobNorm`. -/
theorem frobNorm_def (A : Matrix I J ℝ) :
    frobNorm A = @Norm.norm (Matrix I J ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by rfl
open scoped Matrix.Norms.Frobenius in
/-- Bridge identifying `frobNorm` with `‖A‖` under `Matrix.Norms.Frobenius`. -/
theorem frobNorm_eq_frobenius_norm (A : Matrix I J ℝ) : frobNorm A = ‖A‖ := by rfl

/-- Euclidean spectral (`ℓ_2 → ℓ_2` operator) norm `‖A‖_2` of a real matrix `A : Matrix I J ℝ`,
packaged without `[DecidableEq]` hypotheses. -/
noncomputable def spectralNorm (A : Matrix I J ℝ) : ℝ :=
  @Norm.norm (Matrix I J ℝ)
    (@Matrix.instL2OpNormedAddCommGroup ℝ I J _ _ _ (Classical.decEq J)).toNorm A
/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def (A : Matrix I J ℝ) :
    spectralNorm A = @Norm.norm (Matrix I J ℝ)
      (@Matrix.instL2OpNormedAddCommGroup ℝ I J _ _ _ (Classical.decEq J)).toNorm A := by rfl
open scoped Matrix.Norms.L2Operator in
/-- Bridge identifying `spectralNorm` with `‖A‖` under `Matrix.Norms.L2Operator` for any
`[DecidableEq J]` instance. -/
theorem spectralNorm_eq_l2_opNorm [DecidableEq J] (A : Matrix I J ℝ) : spectralNorm A = ‖A‖ := by
  rw [spectralNorm_def]; congr 2

/-- Rectangular Euclidean spectral condition number `κ_2(A) = ‖A‖_2 * ‖A†‖_2` defined via the
Moore–Penrose pseudoinverse `Matrix.pinv`. -/
noncomputable def kappa2 (A : Matrix I J ℝ) : ℝ := by
  classical exact (spectralNorm A) * spectralNorm A.pinv
/-- Definitional expansion of `kappa2`. -/
theorem kappa2_def (A : Matrix I J ℝ) : kappa2 A = spectralNorm A * spectralNorm A.pinv := by rfl

/-- Skeel componentwise spectral condition number `cond(X) = ‖|X| |X⁻¹|‖_2` of a square real
matrix `X : Matrix I I ℝ`. -/
noncomputable def skeelCond [DecidableEq I] (X : Matrix I I ℝ) : ℝ :=
  spectralNorm (X.entryAbs * X⁻¹.entryAbs)
/-- Definitional expansion of `skeelCond`. -/
theorem skeelCond_def [DecidableEq I] (X : Matrix I I ℝ) :
    skeelCond X = spectralNorm (X.entryAbs * X⁻¹.entryAbs) := by rfl

end NormDefs

section FrobNormAPI
open scoped Matrix.Norms.Frobenius InnerProductSpace
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The Frobenius norm of a real matrix is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ frobNorm A := by
  rw [frobNorm_eq_frobenius_norm]; exact norm_nonneg A
@[simp, grind =] theorem frobNorm_zero : frobNorm (0 : Matrix I J ℝ) = 0 := by
  rw [frobNorm_eq_frobenius_norm]; exact norm_zero
@[simp, grind =] theorem frobNorm_eq_zero_iff {A : Matrix I J ℝ} : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_frobenius_norm]; exact norm_eq_zero
@[simp, grind =] theorem frobNorm_neg (A : Matrix I J ℝ) : frobNorm (-A) = frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]; exact norm_neg A
/-- Symmetry of Frobenius distance `(frobNorm (A - B)) = (frobNorm (B - A))`. -/
theorem frobNorm_sub_comm (A B : Matrix I J ℝ) : frobNorm (A - B) = frobNorm (B - A) := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]; exact norm_sub_rev A B
@[simp, grind =] theorem frobNorm_smul (c : ℝ) (A : Matrix I J ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, norm_smul, Real.norm_eq_abs]
/-- Triangle inequality for `frobNorm`. -/
theorem frobNorm_add_le (A B : Matrix I J ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact norm_add_le A B
/-- Subtraction triangle inequality for `frobNorm`. -/
theorem frobNorm_sub_le (A B : Matrix I J ℝ) : frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact norm_sub_le A B
@[simp, grind =] theorem frobNorm_transpose (A : Matrix I J ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]; exact frobenius_norm_transpose A
/-- Every entry of `A` is bounded in absolute value by `frobNorm A`. -/
theorem abs_apply_le_frobNorm (A : Matrix I J ℝ) (i : I) (j : J) : |A i j| ≤ frobNorm A := by
  rw [frobNorm_eq_frobenius_norm, ← Real.norm_eq_abs]; exact norm_apply_le_frobenius_norm A i j
/-- The elementwise max norm is bounded by the Frobenius norm. -/
theorem maxNorm_le_frobNorm (A : Matrix I J ℝ) : A.maxNorm ≤ frobNorm A :=
  (maxNorm_le_iff (frobNorm_nonneg A)).mpr (abs_apply_le_frobNorm A)
/-- Exact sum-of-squares formula `frobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2`. -/
theorem frobNorm_sq_eq_sum (A : Matrix I J ℝ) : frobNorm A ^ 2 = ∑ i : I, ∑ j : J, A i j ^ 2 := by
  rw [frobNorm_eq_frobenius_norm, norm_sq_eq_re_inner (𝕜 := ℝ),
    frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
  simp only [sq]
/-- Trace formula `frobNorm A ^ 2 = (Aᵀ * A).trace` for the squared Frobenius norm. -/
theorem frobNorm_sq_eq_trace_transpose_mul (A : Matrix I J ℝ) :
    frobNorm A ^ 2 = (Aᵀ * A).trace := by
  rw [frobNorm_eq_frobenius_norm, norm_sq_eq_re_inner (𝕜 := ℝ),
    frobenius_inner_eq_trace_conjTranspose_mul, RCLike.re_to_real,
    conjTranspose_eq_transpose_of_trivial]
/-- Dual trace formula `frobNorm A ^ 2 = (A * Aᵀ).trace` for the squared Frobenius norm. -/
theorem frobNorm_sq_eq_trace_mul_transpose (A : Matrix I J ℝ) :
    frobNorm A ^ 2 = (A * Aᵀ).trace := by
  rw [← frobNorm_transpose, frobNorm_sq_eq_trace_transpose_mul, transpose_transpose]
/-- Column-stacking vectorization is an `ℓ_2`-isometry: `‖WithLp.toLp 2 A.vec‖ = frobNorm A`. -/
theorem frobNorm_vec_eq (A : Matrix I J ℝ) : ‖WithLp.toLp 2 A.vec‖ = frobNorm A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg A)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, frobNorm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [vec, Real.norm_eq_abs, sq_abs]
/-- Column-stacking vectorization preserves the supremum (`ℓ_∞`) norm: `‖A.vec‖ = A.maxNorm`. -/
theorem norm_vec_eq_maxNorm (A : Matrix I J ℝ) : ‖A.vec‖ = A.maxNorm :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg A.maxNorm_nonneg).mpr fun ij ↦ abs_apply_le_maxNorm A ij.2 ij.1)
    ((maxNorm_le_iff (norm_nonneg A.vec)).mpr fun i j ↦ by
      simpa only [vec, Real.norm_eq_abs] using norm_le_pi_norm A.vec (j, i))
@[simp, grind =] theorem frobNorm_entryAbs (A : Matrix I J ℝ) :
    frobNorm A.entryAbs = frobNorm A := by
  refine (sq_eq_sq₀ (frobNorm_nonneg A.entryAbs) (frobNorm_nonneg A)).mp ?_
  simp only [frobNorm_sq_eq_sum, entryAbs_apply, sq_abs]
/-- Monotonicity of `frobNorm` under an entrywise absolute-value majorant `|A| ≤ B`. -/
theorem frobNorm_mono_of_entryAbs_le {A B : Matrix I J ℝ}
    (h : ∀ i j, A.entryAbs i j ≤ B i j) : frobNorm A ≤ frobNorm B := by
  refine (sq_le_sq₀ (frobNorm_nonneg A) (frobNorm_nonneg B)).mp ?_
  rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sq_abs (A i j), ← entryAbs_apply]
  exact pow_le_pow_left₀ (A.entryAbs_nonneg i j) (h i j) 2
/-- Submultiplicativity `(frobNorm (A * B)) ≤ frobNorm A * frobNorm B` of the Frobenius norm. -/
theorem frobNorm_mul_le (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm]
  exact frobenius_norm_mul A B
@[simp, grind =] theorem frobNorm_one [DecidableEq I] :
    frobNorm (1 : Matrix I I ℝ) = Real.sqrt (Fintype.card I : ℝ) := by
  rw [frobNorm_eq_frobenius_norm]; exact frobenius_norm_one

end FrobNormAPI

section SpectralNormAPI
open scoped Matrix.Norms.L2Operator
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- The Euclidean spectral norm of a real matrix is nonnegative. -/
theorem spectralNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ spectralNorm A := by
  classical rw [spectralNorm_eq_l2_opNorm]; exact norm_nonneg A
@[simp, grind =] theorem spectralNorm_zero : spectralNorm (0 : Matrix I J ℝ) = 0 := by
  classical rw [spectralNorm_eq_l2_opNorm]; exact norm_zero
@[simp, grind =] theorem spectralNorm_eq_zero_iff {A : Matrix I J ℝ} :
    spectralNorm A = 0 ↔ A = 0 := by
  classical rw [spectralNorm_eq_l2_opNorm]; exact norm_eq_zero
@[simp, grind =] theorem spectralNorm_neg (A : Matrix I J ℝ) :
    spectralNorm (-A) = spectralNorm A := by
  classical rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]; exact norm_neg A
/-- Symmetry of spectral distance `(spectralNorm (A - B)) = (spectralNorm (B - A))`. -/
theorem spectralNorm_sub_comm (A B : Matrix I J ℝ) :
    spectralNorm (A - B) = spectralNorm (B - A) := by
  classical rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]; exact norm_sub_rev A B
@[simp, grind =] theorem spectralNorm_smul (c : ℝ) (A : Matrix I J ℝ) :
    spectralNorm (c • A) = |c| * spectralNorm A := by
  classical rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, norm_smul, Real.norm_eq_abs]
/-- Triangle inequality for `spectralNorm`. -/
theorem spectralNorm_add_le (A B : Matrix I J ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
  exact norm_add_le A B
/-- Subtraction triangle inequality for `spectralNorm`. -/
theorem spectralNorm_sub_le (A B : Matrix I J ℝ) :
    spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
  exact norm_sub_le A B
@[simp, grind =] theorem spectralNorm_transpose (A : Matrix I J ℝ) :
    spectralNorm Aᵀ = spectralNorm A := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm,
    ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
/-- C*-identity `(spectralNorm (Aᵀ * A)) = spectralNorm A * spectralNorm A` for real matrices. -/
theorem spectralNorm_transpose_mul_self (A : Matrix I J ℝ) :
    spectralNorm (Aᵀ * A) = spectralNorm A * spectralNorm A := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm,
    ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self]
/-- Every entry of `A` is bounded in absolute value by `spectralNorm A`. -/
theorem abs_apply_le_spectralNorm (A : Matrix I J ℝ) (i : I) (j : J) :
    |A i j| ≤ spectralNorm A := by
  classical rw [spectralNorm_eq_l2_opNorm, ← Real.norm_eq_abs]; exact norm_apply_le_l2_opNorm A i j
/-- The elementwise max norm is bounded by the Euclidean spectral norm. -/
theorem maxNorm_le_spectralNorm (A : Matrix I J ℝ) : A.maxNorm ≤ spectralNorm A :=
  (maxNorm_le_iff (spectralNorm_nonneg A)).mpr (abs_apply_le_spectralNorm A)
/-- Fundamental Euclidean operator-norm bound `‖A *ᵥ x‖_2 ≤ spectralNorm A * ‖x‖_2`. -/
theorem spectralNorm_mulVec_le (A : Matrix I J ℝ) (x : J → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ spectralNorm A * ‖WithLp.toLp 2 x‖ := by
  classical rw [spectralNorm_eq_l2_opNorm]; exact A.l2_opNorm_mulVec (WithLp.toLp 2 x)
/-- Bundled `EuclideanSpace` form of `spectralNorm_mulVec_le`. -/
theorem spectralNorm_toLp_mulVec_le (A : Matrix I J ℝ) (x : EuclideanSpace ℝ J) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ spectralNorm A * ‖x‖ :=
  spectralNorm_mulVec_le A x.ofLp
/-- Operator-norm characterization of `spectralNorm A ≤ c` for `0 ≤ c`. -/
theorem spectralNorm_le_iff {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c) :
    spectralNorm A ≤ c ↔ ∀ x : J → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ := by
  classical
  rw [spectralNorm_eq_l2_opNorm, l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff hc]
  exact ⟨fun h x ↦ h (WithLp.toLp 2 x), fun h y ↦ h y.ofLp⟩

/-- The Euclidean spectral norm is bounded above by the Frobenius norm (`‖A‖_2 ≤ ‖A‖_F`). -/
theorem spectralNorm_le_frobNorm (A : Matrix I J ℝ) : spectralNorm A ≤ frobNorm A := by
  rw [spectralNorm_le_iff (frobNorm_nonneg A)]; intro x
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, frobNorm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
/-- Dimension-dependent upper bound `frobNorm A ≤ √|J| * spectralNorm A`. -/
theorem frobNorm_le_sqrt_card_mul_spectralNorm (A : Matrix I J ℝ) :
    frobNorm A ≤ Real.sqrt (Fintype.card J : ℝ) * spectralNorm A := by
  let _ := Classical.decEq J
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, spectralNorm_def]
  exact frobenius_norm_le_sqrt_card_mul_l2_opNorm A
/-- The spectral norm of `1 : Matrix I I ℝ` is at most `1` (including on empty index types). -/
theorem spectralNorm_one_le [DecidableEq I] : spectralNorm (1 : Matrix I I ℝ) ≤ 1 := by
  rw [spectralNorm_eq_l2_opNorm]; exact l2_opNorm_one_le
@[simp, grind =] theorem spectralNorm_one [DecidableEq I] [Nonempty I] :
    spectralNorm (1 : Matrix I I ℝ) = 1 := by
  rw [spectralNorm_eq_l2_opNorm]; exact l2_opNorm_one
@[simp, grind =] theorem spectralNorm_diagonal [DecidableEq I] (d : I → ℝ) :
    spectralNorm (diagonal d) = ‖d‖ := by
  rw [spectralNorm_eq_l2_opNorm]; exact l2_opNorm_diagonal d

/-- Entrywise monotonicity of `spectralNorm` for nonnegative real matrices: if
`0 ≤ A i j ≤ B i j` for all `i, j`, then `spectralNorm A ≤ spectralNorm B`. -/
theorem spectralNorm_mono_of_entry_nonneg {A B : Matrix I J ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    spectralNorm A ≤ spectralNorm B := by
  rw [spectralNorm_le_iff (spectralNorm_nonneg B)]; intro x
  let y : J → ℝ := fun j ↦ |x j|
  have hy : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [y, PiLp.norm_sq_eq_of_L2])
  have hle : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (B *ᵥ y)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs]
    have hrow : |(A *ᵥ x) i| ≤ (B *ᵥ y) i := by
      simp only [mulVec, dotProduct, y]
      calc |∑ j : J, A i j * x j|
          ≤ ∑ j : J, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : J, A i j * |x j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hA i j)]
        _ ≤ ∑ j : J, B i j * |x j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
    exact (pow_le_pow_left₀ (abs_nonneg _) hrow 2).trans_eq (sq_abs _).symm
  exact hle.trans ((spectralNorm_mulVec_le B y).trans_eq (by rw [hy]))

/-- Taking entrywise absolute values can only increase the Euclidean spectral norm:
`spectralNorm A ≤ spectralNorm A.entryAbs`. -/
theorem spectralNorm_le_spectralNorm_entryAbs (A : Matrix I J ℝ) :
    spectralNorm A ≤ spectralNorm A.entryAbs := by
  rw [spectralNorm_le_iff (spectralNorm_nonneg A.entryAbs)]; intro x
  let y : J → ℝ := fun j ↦ |x j|
  have hy : ‖WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [y, PiLp.norm_sq_eq_of_L2])
  have hle : ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (A.entryAbs *ᵥ y)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs]
    have hrow : |(A *ᵥ x) i| ≤ (A.entryAbs *ᵥ y) i := by
      simp only [mulVec, dotProduct, entryAbs_apply, y]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ abs_mul (A i j) (x j))
    exact (pow_le_pow_left₀ (abs_nonneg _) hrow 2).trans_eq (sq_abs _).symm
  exact hle.trans ((spectralNorm_mulVec_le A.entryAbs y).trans_eq (by rw [hy]))
/-- Entrywise absolute-value majorization implies spectral-norm majorization: if `|A| ≤ B`, then
`spectralNorm A ≤ spectralNorm B`. -/
theorem spectralNorm_mono_of_entryAbs_le {A B : Matrix I J ℝ}
    (hAB : ∀ i j, A.entryAbs i j ≤ B i j) : spectralNorm A ≤ spectralNorm B :=
  (spectralNorm_le_spectralNorm_entryAbs A).trans
    (spectralNorm_mono_of_entry_nonneg A.entryAbs_nonneg hAB)

/-- Submultiplicativity `(spectralNorm (U * V)) ≤ spectralNorm U * spectralNorm V` of the Euclidean
spectral norm. -/
theorem spectralNorm_mul_le (U : Matrix I J ℝ) (V : Matrix J K ℝ) :
    spectralNorm (U * V) ≤ spectralNorm U * spectralNorm V := by
  classical
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
  exact l2_opNorm_mul U V
/-- Three-factor spectral-norm submultiplicativity
`spectralNorm (U * V * W) ≤ spectralNorm U * spectralNorm V * spectralNorm W`. -/
theorem spectralNorm_mul_three_le (U : Matrix I J ℝ) (V : Matrix J K ℝ) (W : Matrix K L ℝ) :
    spectralNorm (U * V * W) ≤ spectralNorm U * spectralNorm V * spectralNorm W :=
  (spectralNorm_mul_le (U * V) W).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_mul_le U V) (spectralNorm_nonneg W))
/-- Left mixed norm inequality `(frobNorm (U * V)) ≤ spectralNorm U * frobNorm V`. -/
theorem frobNorm_mul_le_spectralNorm_mul_frobNorm (U : Matrix I J ℝ) (V : Matrix J K ℝ) :
    frobNorm (U * V) ≤ spectralNorm U * frobNorm V := by
  refine (sq_le_sq₀ (frobNorm_nonneg (U * V))
    (mul_nonneg (spectralNorm_nonneg U) (frobNorm_nonneg V))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
  calc ∑ i : I, ∑ k : K, (U * V) i k ^ 2
      = ∑ k : K, ∑ i : I, (U * V) i k ^ 2 := Finset.sum_comm
    _ ≤ ∑ k : K, spectralNorm U ^ 2 * ∑ j : J, V j k ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (spectralNorm_mulVec_le U (fun j ↦ V j k)) 2
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
        simpa only [Real.norm_eq_abs, sq_abs, mulVec, dotProduct, Matrix.mul_apply] using hsq
    _ = spectralNorm U ^ 2 * ∑ k : K, ∑ j : J, V j k ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = spectralNorm U ^ 2 * ∑ j : J, ∑ k : K, V j k ^ 2 := by rw [Finset.sum_comm]
/-- Right mixed norm inequality `(frobNorm (V * W)) ≤ frobNorm V * spectralNorm W`. -/
theorem frobNorm_mul_le_frobNorm_mul_spectralNorm (V : Matrix J K ℝ) (W : Matrix K L ℝ) :
    frobNorm (V * W) ≤ frobNorm V * spectralNorm W := by
  calc (frobNorm (V * W)) = frobNorm (Wᵀ * Vᵀ) := by rw [← transpose_mul, frobNorm_transpose]
    _ ≤ spectralNorm Wᵀ * frobNorm Vᵀ := frobNorm_mul_le_spectralNorm_mul_frobNorm Wᵀ Vᵀ
    _ = frobNorm V * spectralNorm W := by
        rw [spectralNorm_transpose, frobNorm_transpose, mul_comm]
/-- Three-factor mixed Frobenius–spectral norm bound
`frobNorm (U * V * W) ≤ spectralNorm U * frobNorm V * spectralNorm W`. -/
theorem frobNorm_mul_three_le (U : Matrix I J ℝ) (V : Matrix J K ℝ) (W : Matrix K L ℝ) :
    frobNorm (U * V * W) ≤ spectralNorm U * frobNorm V * spectralNorm W :=
  (frobNorm_mul_le_frobNorm_mul_spectralNorm (U * V) W).trans
    (mul_le_mul_of_nonneg_right (frobNorm_mul_le_spectralNorm_mul_frobNorm U V)
      (spectralNorm_nonneg W))

/-- Any column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) has spectral norm at most `1`. -/
theorem spectralNorm_le_one_of_transpose_mul_self [DecidableEq J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) : spectralNorm Q ≤ 1 := by
  have hsq : spectralNorm Q * spectralNorm Q ≤ 1 := by
    rw [← spectralNorm_transpose_mul_self Q, hQ]; exact spectralNorm_one_le
  nlinarith [spectralNorm_nonneg Q]
/-- On a nonempty column index type, any column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) has spectral
norm equal to `1`. -/
theorem spectralNorm_eq_one_of_transpose_mul_self [DecidableEq J] [Nonempty J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) : spectralNorm Q = 1 := by
  have hsq : spectralNorm Q * spectralNorm Q = 1 := by
    rw [← spectralNorm_transpose_mul_self Q, hQ, spectralNorm_one]
  nlinarith [spectralNorm_nonneg Q]
/-- Left multiplication by a column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) preserves
`frobNorm`. -/
theorem frobNorm_mul_of_transpose_mul_self [DecidableEq J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix J K ℝ) : frobNorm (Q * M) = frobNorm M := by
  refine (sq_eq_sq₀ (frobNorm_nonneg (Q * M)) (frobNorm_nonneg M)).mp ?_
  rw [frobNorm_sq_eq_trace_transpose_mul, frobNorm_sq_eq_trace_transpose_mul, transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q M, hQ, Matrix.one_mul]
/-- Left multiplication by a column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) preserves
`spectralNorm`. -/
theorem spectralNorm_mul_of_transpose_mul_self [DecidableEq J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix J K ℝ) : spectralNorm (Q * M) = spectralNorm M := by
  have hQ1 : spectralNorm Q ≤ 1 := spectralNorm_le_one_of_transpose_mul_self hQ
  refine le_antisymm
    ((spectralNorm_mul_le Q M).trans (mul_le_of_le_one_left (spectralNorm_nonneg M) hQ1)) ?_
  calc (spectralNorm M)
      = spectralNorm (Qᵀ * (Q * M)) := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
    _ ≤ spectralNorm Qᵀ * spectralNorm (Q * M) := spectralNorm_mul_le Qᵀ (Q * M)
    _ ≤ 1 * spectralNorm (Q * M) := by
        rw [spectralNorm_transpose]
        exact mul_le_mul_of_nonneg_right hQ1 (spectralNorm_nonneg (Q * M))
    _ = spectralNorm (Q * M) := one_mul _
/-- Right multiplication by `Qᵀ` for a column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) preserves
`frobNorm`. -/
theorem frobNorm_mul_transpose_of_transpose_mul_self [DecidableEq J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix K J ℝ) : frobNorm (M * Qᵀ) = frobNorm M := by
  rw [← frobNorm_transpose (M * Qᵀ), transpose_mul, transpose_transpose,
    frobNorm_mul_of_transpose_mul_self hQ, frobNorm_transpose]
/-- Right multiplication by `Qᵀ` for a column-orthonormal matrix `Q` (`Qᵀ * Q = 1`) preserves
`spectralNorm`. -/
theorem spectralNorm_mul_transpose_of_transpose_mul_self [DecidableEq J] {Q : Matrix I J ℝ}
    (hQ : Qᵀ * Q = 1) (M : Matrix K J ℝ) : spectralNorm (M * Qᵀ) = spectralNorm M := by
  rw [← spectralNorm_transpose (M * Qᵀ), transpose_mul, transpose_transpose,
    spectralNorm_mul_of_transpose_mul_self hQ, spectralNorm_transpose]

/-- Nonnegativity of `kappa2`. -/
theorem kappa2_nonneg (A : Matrix I J ℝ) : 0 ≤ kappa2 A := by
  rw [kappa2_def]; exact mul_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg A.pinv)
@[simp, grind =] theorem kappa2_zero : kappa2 (0 : Matrix I J ℝ) = 0 := by
  rw [kappa2_def, spectralNorm_zero, zero_mul]
@[simp, grind =] theorem kappa2_transpose (A : Matrix I J ℝ) : kappa2 Aᵀ = kappa2 A := by
  have hpinv : Aᵀ.pinv = (A.pinv)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A
  rw [kappa2_def, kappa2_def, hpinv, spectralNorm_transpose, spectralNorm_transpose]
/-- For a nonsingular square matrix `A`, `kappa2 A` agrees with `Matrix.l2CondNumber`. -/
theorem kappa2_eq_l2CondNumber_of_isUnit [DecidableEq I] {A : Matrix I I ℝ} (hA : IsUnit A) :
    kappa2 A = A.l2CondNumber := by
  rw [kappa2_def, Matrix.IsUnit.pinv_eq_inv hA, l2CondNumber_def, spectralNorm_eq_l2_opNorm,
    spectralNorm_eq_l2_opNorm]
/-- Nonnegativity of the Skeel condition number `skeelCond`. -/
theorem skeelCond_nonneg [DecidableEq I] (X : Matrix I I ℝ) : 0 ≤ skeelCond X := by
  rw [skeelCond_def]; exact (spectralNorm_nonneg (X.entryAbs * X⁻¹.entryAbs))
/-- For any nonsingular square matrix `X` on a nonempty index type, `1 ≤ skeelCond X`. -/
theorem one_le_skeelCond_of_isUnit [DecidableEq I] [Nonempty I] {X : Matrix I I ℝ}
    (hX : IsUnit X) : 1 ≤ skeelCond X := by
  have hmul : X * X⁻¹ = 1 := X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hX)
  calc (1 : ℝ) = spectralNorm (1 : Matrix I I ℝ) := spectralNorm_one.symm
    _ = spectralNorm (X * X⁻¹) := by rw [hmul]
    _ ≤ spectralNorm (X * X⁻¹).entryAbs := spectralNorm_le_spectralNorm_entryAbs _
    _ ≤ spectralNorm (X.entryAbs * X⁻¹.entryAbs) :=
        spectralNorm_mono_of_entry_nonneg (entryAbs_nonneg _) (entryAbs_mul_le X X⁻¹)
    _ = skeelCond X := (skeelCond_def X).symm

end SpectralNormAPI

/-! ### 2. Entrywise absolute value and Kronecker product identities -/

section EntryAbsAPI

@[simp, grind =] theorem entryAbs_transpose {M N : Type*} (A : Matrix M N ℝ) :
    Aᵀ.entryAbs = A.entryAbsᵀ := by ext i j; simp
@[simp, grind =] theorem entryAbs_one {M : Type*} [DecidableEq M] :
    (1 : Matrix M M ℝ).entryAbs = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
/-- Entrywise absolute value commutes with `Matrix.diagonal`. -/
theorem entryAbs_diagonal {M : Type*} [DecidableEq M] (d : M → ℝ) :
    (diagonal d).entryAbs = diagonal fun i ↦ |d i| := by
  ext i j; by_cases h : i = j <;> simp [diagonal, h]
/-- Entrywise absolute value distributes over Kronecker products:
`(F ⊗ₖ E).entryAbs = F.entryAbs ⊗ₖ E.entryAbs`. -/
theorem entryAbs_kronecker {M N P Q : Type*} (F : Matrix M N ℝ) (E : Matrix P Q ℝ) :
    (F ⊗ₖ E).entryAbs = F.entryAbs ⊗ₖ E.entryAbs := by ext ⟨i, k⟩ ⟨j, l⟩; simp [abs_mul]

end EntryAbsAPI

section KroneckerIdentities
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Vectorization of a triple matrix product: `(E * C * F).vec = (Fᵀ ⊗ₖ E) *ᵥ C.vec`. -/
theorem vec_mul_mul_eq_kronecker {M P : Type*} (E : Matrix M J ℝ) (C : Matrix J K ℝ)
    (F : Matrix K P ℝ) : (E * C * F).vec = (Fᵀ ⊗ₖ E) *ᵥ C.vec := by
  simpa only [transpose_transpose] using (kronecker_mulVec_vec E C Fᵀ).symm
/-- Multiplicativity of `spectralNorm` under Kronecker products:
`spectralNorm (F ⊗ₖ E) = spectralNorm F * spectralNorm E`. -/
theorem spectralNorm_kronecker (F : Matrix I J ℝ) (E : Matrix K L ℝ) :
    spectralNorm (F ⊗ₖ E) = spectralNorm F * spectralNorm E := by
  classical open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm,
    l2_opNorm_kronecker]
/-- Multiplicativity of `frobNorm` under Kronecker products:
`frobNorm (F ⊗ₖ E) = frobNorm F * frobNorm E`. -/
theorem frobNorm_kronecker (F : Matrix I J ℝ) (E : Matrix K L ℝ) :
    frobNorm (F ⊗ₖ E) = frobNorm F * frobNorm E := by
  refine (sq_eq_sq₀ (frobNorm_nonneg (F ⊗ₖ E))
    (mul_nonneg (frobNorm_nonneg F) (frobNorm_nonneg E))).mp ?_
  rw [mul_pow, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
  simp only [Fintype.sum_prod_type, kronecker_apply, mul_pow, Finset.sum_mul_sum]
/-- Mixed-product rule `(F ⊗ₖ E) * (H ⊗ₖ G) = (F * H) ⊗ₖ (E * G)` for Kronecker products. -/
theorem kronecker_mul_kronecker {M N P Q : Type*} (F : Matrix M I ℝ) (E : Matrix N K ℝ)
    (H : Matrix I P ℝ) (G : Matrix K Q ℝ) : (F ⊗ₖ E) * (H ⊗ₖ G) = (F * H) ⊗ₖ (E * G) :=
  (mul_kronecker_mul F H E G).symm
/-- Nonsingular Kronecker inverse law `(F ⊗ₖ E)⁻¹ = F⁻¹ ⊗ₖ E⁻¹` when `IsUnit F` and `IsUnit E`. -/
theorem kronecker_inv_of_isUnit [DecidableEq I] [DecidableEq J]
    {F : Matrix I I ℝ} {E : Matrix J J ℝ} (hF : IsUnit F) (hE : IsUnit E) :
    (F ⊗ₖ E)⁻¹ = F⁻¹ ⊗ₖ E⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [kronecker_mul_kronecker, F.mul_nonsing_inv (F.isUnit_iff_isUnit_det.mp hF),
    E.mul_nonsing_inv (E.isUnit_iff_isUnit_det.mp hE), one_kronecker_one]
/-- The Kronecker commutation matrix `kroneckerComm ℝ I J` has spectral norm at most `1`. -/
theorem spectralNorm_kroneckerComm_le_one [DecidableEq I] [DecidableEq J] :
    spectralNorm (kroneckerComm ℝ I J) ≤ 1 :=
  spectralNorm_le_one_of_transpose_mul_self
    (by rw [transpose_kroneckerComm, kroneckerComm_mul_self_swap])
/-- On nonempty index types `I` and `J`, `(spectralNorm (kroneckerComm ℝ I J)) = 1`. -/
@[simp, grind =] theorem spectralNorm_kroneckerComm_eq_one [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J] : spectralNorm (kroneckerComm ℝ I J) = 1 :=
  spectralNorm_eq_one_of_transpose_mul_self
    (by rw [transpose_kroneckerComm, kroneckerComm_mul_self_swap])
/-- Left multiplication by `kroneckerComm ℝ I J` preserves `spectralNorm`. -/
@[simp, grind =] theorem spectralNorm_kroneckerComm_mul [DecidableEq I] [DecidableEq J]
    (M : Matrix (J × I) K ℝ) : spectralNorm (kroneckerComm ℝ I J * M) = spectralNorm M :=
  spectralNorm_mul_of_transpose_mul_self
    (by rw [transpose_kroneckerComm, kroneckerComm_mul_self_swap]) M
/-- Right multiplication by `kroneckerComm ℝ I J` preserves `spectralNorm`. -/
@[simp, grind =] theorem spectralNorm_mul_kroneckerComm [DecidableEq I] [DecidableEq J]
    (M : Matrix K (I × J) ℝ) : spectralNorm (M * kroneckerComm ℝ I J) = spectralNorm M := by
  have htr : kroneckerComm ℝ I J = (kroneckerComm ℝ J I)ᵀ := transpose_kroneckerComm.symm
  rw [htr]
  exact spectralNorm_mul_transpose_of_transpose_mul_self
    (by rw [transpose_kroneckerComm, kroneckerComm_mul_self_swap]) M

end KroneckerIdentities

/-! ### 3. Reverse identity, centrosymmetric matrices, and column-perplectic matrices -/

section ReverseIdentity

/-- The `n × n` reverse identity (exchange) matrix `R_n` on `Fin n`, with `1`s on the
anti-diagonal `i.rev = j` and `0`s elsewhere. -/
def revIdent (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id
/-- Definitional expansion of `revIdent`. -/
theorem revIdent_def (n : ℕ) :
    revIdent n = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix Fin.revPerm id := by rfl
@[simp, grind =] theorem revIdent_apply (n : ℕ) (i j : Fin n) :
    revIdent n i j = if i.rev = j then 1 else 0 := by simp [revIdent_def, Matrix.one_apply]
/-- Left multiplication by `revIdent m` reverses the row order of `A`. -/
theorem revIdent_mul_apply {m : ℕ} {J : Type*} (A : Matrix (Fin m) J ℝ) (i : Fin m) (j : J) :
    (revIdent m * A) i j = A i.rev j := by simp [Matrix.mul_apply]
/-- Right multiplication by `revIdent n` reverses the column order of `A`. -/
theorem mul_revIdent_apply {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℝ) (i : I) (j : Fin n) :
    (A * revIdent n) i j = A i j.rev := by
  simp only [Matrix.mul_apply, revIdent_apply, Fin.rev_eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
@[simp] theorem revIdent_transpose (n : ℕ) : (revIdent n)ᵀ = revIdent n := by
  ext i j; simp only [transpose_apply, revIdent_apply]
  exact if_congr (Fin.rev_eq_iff.trans eq_comm) rfl rfl
@[simp, grind =] theorem revIdent_mul_self (n : ℕ) : revIdent n * revIdent n = 1 := by
  ext i j; rw [revIdent_mul_apply, revIdent_apply, Fin.rev_rev, Matrix.one_apply]
/-- The reverse identity matrix `revIdent n` is nonsingular for every `n : ℕ`. -/
theorem isUnit_revIdent (n : ℕ) : IsUnit (revIdent n) :=
  isUnit_iff_exists_inv.mpr ⟨revIdent n, revIdent_mul_self n⟩
@[simp, grind =] theorem revIdent_inv (n : ℕ) : (revIdent n)⁻¹ = revIdent n :=
  Matrix.inv_eq_right_inv (revIdent_mul_self n)
@[simp, grind =] theorem entryAbs_revIdent (n : ℕ) : (revIdent n).entryAbs = revIdent n := by
  ext i j; by_cases h : i.rev = j <;> simp [h]
/-- The Euclidean spectral norm of `revIdent n` is at most `1`. -/
theorem spectralNorm_revIdent_le_one (n : ℕ) : spectralNorm (revIdent n) ≤ 1 :=
  spectralNorm_le_one_of_transpose_mul_self (by rw [revIdent_transpose, revIdent_mul_self])
/-- For `0 < n`, `(spectralNorm (revIdent n)) = 1`. -/
theorem spectralNorm_revIdent_eq_one {n : ℕ} (hn : 0 < n) : spectralNorm (revIdent n) = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact spectralNorm_eq_one_of_transpose_mul_self (by rw [revIdent_transpose, revIdent_mul_self])
@[simp, grind =] theorem frobNorm_revIdent_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : frobNorm (revIdent m * A) = frobNorm A :=
  frobNorm_mul_of_transpose_mul_self (by rw [revIdent_transpose, revIdent_mul_self]) A
@[simp, grind =] theorem frobNorm_mul_revIdent {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : frobNorm (A * revIdent n) = frobNorm A := by
  simpa only [revIdent_transpose] using
    frobNorm_mul_transpose_of_transpose_mul_self (Q := revIdent n)
      (by rw [revIdent_transpose, revIdent_mul_self]) A
@[simp, grind =] theorem spectralNorm_revIdent_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : spectralNorm (revIdent m * A) = spectralNorm A :=
  spectralNorm_mul_of_transpose_mul_self (by rw [revIdent_transpose, revIdent_mul_self]) A
@[simp, grind =] theorem spectralNorm_mul_revIdent {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : spectralNorm (A * revIdent n) = spectralNorm A := by
  simpa only [revIdent_transpose] using
    spectralNorm_mul_transpose_of_transpose_mul_self (Q := revIdent n)
      (by rw [revIdent_transpose, revIdent_mul_self]) A

end ReverseIdentity

section Centrosymmetric

/-- A real matrix `A : Matrix (Fin m) (Fin n) ℝ` is *centrosymmetric* if
`revIdent m * A * revIdent n = A`, i.e., `A i.rev j.rev = A i j` for all `i, j`. -/
def IsCentrosymmetric {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  revIdent m * A * revIdent n = A
/-- Definitional expansion of `IsCentrosymmetric`. -/
theorem isCentrosymmetric_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCentrosymmetric A ↔ revIdent m * A * revIdent n = A := Iff.rfl
/-- Unpacks `IsCentrosymmetric A` as `revIdent m * A * revIdent n = A`. -/
theorem IsCentrosymmetric.revIdent_mul_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : revIdent m * A * revIdent n = A := hA
@[simp, grind =] theorem isCentrosymmetric_iff_apply {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCentrosymmetric A ↔ ∀ i j, A i.rev j.rev = A i j := by
  rw [isCentrosymmetric_def, ← Matrix.ext_iff]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ by rw [mul_revIdent_apply, revIdent_mul_apply]
/-- Intertwining characterization `IsCentrosymmetric A ↔ revIdent m * A = A * revIdent n`. -/
theorem isCentrosymmetric_iff_revIdent_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCentrosymmetric A ↔ revIdent m * A = A * revIdent n := by
  rw [isCentrosymmetric_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_assoc, revIdent_mul_self, Matrix.mul_one]⟩
  calc revIdent m * A
      = (revIdent m * A * revIdent n) * revIdent n := by
          rw [Matrix.mul_assoc, revIdent_mul_self, Matrix.mul_one]
    _ = A * revIdent n := by rw [h]
/-- Unpacks `IsCentrosymmetric A` as the intertwining law `revIdent m * A = A * revIdent n`. -/
theorem IsCentrosymmetric.revIdent_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : revIdent m * A = A * revIdent n :=
  isCentrosymmetric_iff_revIdent_mul.mp hA
/-- Zero matrices are centrosymmetric. -/
theorem isCentrosymmetric_zero {m n : ℕ} : IsCentrosymmetric (0 : Matrix (Fin m) (Fin n) ℝ) := by
  rw [isCentrosymmetric_def]; simp
/-- Identity matrices are centrosymmetric. -/
theorem isCentrosymmetric_one {n : ℕ} : IsCentrosymmetric (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isCentrosymmetric_def, Matrix.mul_one, revIdent_mul_self]
/-- Every reverse identity matrix `revIdent n` is centrosymmetric. -/
theorem isCentrosymmetric_revIdent (n : ℕ) : IsCentrosymmetric (revIdent n) := by
  rw [isCentrosymmetric_def, revIdent_mul_self, Matrix.one_mul]
/-- Centrosymmetric matrices are closed under addition. -/
theorem IsCentrosymmetric.add {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) (hB : IsCentrosymmetric B) : IsCentrosymmetric (A + B) := by
  rw [isCentrosymmetric_def, Matrix.mul_add, Matrix.add_mul, hA.revIdent_mul_mul,
    hB.revIdent_mul_mul]
/-- Centrosymmetric matrices are closed under negation. -/
theorem IsCentrosymmetric.neg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : IsCentrosymmetric (-A) := by
  rw [isCentrosymmetric_def, Matrix.mul_neg, Matrix.neg_mul, hA.revIdent_mul_mul]
/-- Centrosymmetric matrices are closed under subtraction. -/
theorem IsCentrosymmetric.sub {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) (hB : IsCentrosymmetric B) : IsCentrosymmetric (A - B) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg
/-- Centrosymmetric matrices are closed under scalar multiplication. -/
theorem IsCentrosymmetric.smul {m n : ℕ} (c : ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : IsCentrosymmetric (c • A) := by
  rw [isCentrosymmetric_def, Matrix.mul_smul, Matrix.smul_mul, hA.revIdent_mul_mul]
/-- Centrosymmetric matrices are closed under conformable matrix multiplication. -/
theorem IsCentrosymmetric.mul {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} (hA : IsCentrosymmetric A) (hB : IsCentrosymmetric B) :
    IsCentrosymmetric (A * B) := by
  rw [isCentrosymmetric_def]
  calc revIdent m * (A * B) * revIdent p
      = (revIdent m * A) * B * revIdent p := by simp only [Matrix.mul_assoc]
    _ = A * (revIdent n * B * revIdent p) := by rw [hA.revIdent_mul]; simp only [Matrix.mul_assoc]
    _ = A * B := by rw [hB.revIdent_mul_mul]
/-- Transposing preserves centrosymmetry. -/
theorem IsCentrosymmetric.transpose {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : IsCentrosymmetric Aᵀ := by
  rw [isCentrosymmetric_iff_apply] at hA ⊢; exact fun j i ↦ hA i j
/-- Transposition preserves centrosymmetry as an equivalence. -/
@[grind =] theorem isCentrosymmetric_transpose_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCentrosymmetric Aᵀ ↔ IsCentrosymmetric A :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, IsCentrosymmetric.transpose⟩
/-- Entrywise absolute value preserves centrosymmetry. -/
theorem IsCentrosymmetric.entryAbs {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : IsCentrosymmetric A.entryAbs := by
  rw [isCentrosymmetric_iff_apply] at hA ⊢; intro i j; simp [hA i j]
/-- Diagonal centrosymmetry characterization: `(IsCentrosymmetric (diagonal d))` holds if and only
if `d i.rev = d i` for every `i : Fin n`. -/
theorem isCentrosymmetric_diagonal_iff {n : ℕ} {d : Fin n → ℝ} :
    IsCentrosymmetric (diagonal d) ↔ ∀ i : Fin n, d i.rev = d i := by
  rw [isCentrosymmetric_iff_apply]
  refine ⟨fun h i ↦ by simpa using h i i, fun h i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using h i
  · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (mt Fin.rev_inj.mp hij)]
/-- Matrix inversion preserves centrosymmetry for square matrices (including singular ones). -/
theorem IsCentrosymmetric.inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCentrosymmetric X) : IsCentrosymmetric X⁻¹ := by
  rw [isCentrosymmetric_def]
  calc revIdent n * X⁻¹ * revIdent n
      = (revIdent n)⁻¹ * X⁻¹ * (revIdent n)⁻¹ := by rw [revIdent_inv]
    _ = (revIdent n * X * revIdent n)⁻¹ := by
        rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = X⁻¹ := by rw [hX.revIdent_mul_mul]
/-- Moore–Penrose pseudoinversion preserves centrosymmetry for arbitrary rectangular matrices. -/
theorem IsCentrosymmetric.pinv {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : IsCentrosymmetric A.pinv := by
  rw [isCentrosymmetric_def]
  refine eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  let G : Matrix (Fin n) (Fin m) ℝ := revIdent n * A.pinv * revIdent m
  have hAG : A * G = revIdent m * (A * A.pinv) * revIdent m := by
    calc A * (revIdent n * A.pinv * revIdent m)
        = (A * revIdent n) * A.pinv * revIdent m := by simp only [Matrix.mul_assoc]
      _ = revIdent m * (A * A.pinv) * revIdent m := by
          rw [← hA.revIdent_mul]; simp only [Matrix.mul_assoc]
  have hGA : G * A = revIdent n * (A.pinv * A) * revIdent n := by
    calc (revIdent n * A.pinv * revIdent m) * A
        = revIdent n * A.pinv * (revIdent m * A) := by simp only [Matrix.mul_assoc]
      _ = revIdent n * (A.pinv * A) * revIdent n := by
          rw [hA.revIdent_mul]; simp only [Matrix.mul_assoc]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A
        = revIdent m * (A * A.pinv) * (revIdent m * A) := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = revIdent m * (A * A.pinv * A) * revIdent n := by
          rw [hA.revIdent_mul]; simp only [Matrix.mul_assoc]
      _ = A := by rw [mul_pinv_mul_self, hA.revIdent_mul_mul]
  · calc G * A * G
        = revIdent n * (A.pinv * A) * (revIdent n * revIdent n) * A.pinv * revIdent m := by
          dsimp only [G]; rw [hGA]; simp only [Matrix.mul_assoc]
      _ = G := by
          dsimp only [G]; rw [revIdent_mul_self, Matrix.mul_one]
          simpa only [Matrix.mul_assoc] using
            congrArg (fun M ↦ revIdent n * M * revIdent m) (pinv_mul_self_mul_pinv A)
  · rw [IsHermitian, hAG, conjTranspose_mul, conjTranspose_mul,
      (isHermitian_mul_pinv A).eq, conjTranspose_eq_transpose_of_trivial, revIdent_transpose]
    simp only [Matrix.mul_assoc]
  · rw [IsHermitian, hGA, conjTranspose_mul, conjTranspose_mul,
      (isHermitian_pinv_mul A).eq, conjTranspose_eq_transpose_of_trivial, revIdent_transpose]
    simp only [Matrix.mul_assoc]

end Centrosymmetric

section PerplecticCols

/-- A real matrix `Q : Matrix (Fin m) (Fin n) ℝ` has *perplectic orthogonal columns* if
`Qᵀ * revIdent m * Q = revIdent n` and `Qᵀ * Q = 1`. -/
def IsPerplecticCols {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Qᵀ * revIdent m * Q = revIdent n ∧ Qᵀ * Q = 1
/-- Definitional expansion of `IsPerplecticCols`. -/
theorem isPerplecticCols_def {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℝ) :
    IsPerplecticCols Q ↔ Qᵀ * revIdent m * Q = revIdent n ∧ Qᵀ * Q = 1 := Iff.rfl
/-- Extracts `Qᵀ * revIdent m * Q = revIdent n` from `IsPerplecticCols Q`. -/
theorem IsPerplecticCols.transpose_mul_revIdent_mul {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : Qᵀ * revIdent m * Q = revIdent n := hQ.1
/-- Extracts column orthonormality `Qᵀ * Q = 1` from `IsPerplecticCols Q`. -/
theorem IsPerplecticCols.transpose_mul_self {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : Qᵀ * Q = 1 := hQ.2

/-- **Equivalence of perplectic columns and centrosymmetric orthonormal columns**: a rectangular
matrix `Q : Matrix (Fin m) (Fin n) ℝ` satisfies `Qᵀ * revIdent m * Q = revIdent n ∧ Qᵀ * Q = 1` if
and only if `Q` is centrosymmetric and satisfies `Qᵀ * Q = 1`. -/
theorem isPerplecticCols_iff_centrosymmetric_and_orthogonalCols {m n : ℕ}
    {Q : Matrix (Fin m) (Fin n) ℝ} :
    IsPerplecticCols Q ↔ IsCentrosymmetric Q ∧ Qᵀ * Q = 1 := by
  refine ⟨fun ⟨hR, hO⟩ ↦ ⟨?_, hO⟩, fun ⟨hC, hO⟩ ↦ ⟨?_, hO⟩⟩
  · rw [isCentrosymmetric_iff_revIdent_mul, ← sub_eq_zero]
    let D : Matrix (Fin m) (Fin n) ℝ := revIdent m * Q - Q * revIdent n
    have hDD : Dᵀ * D = 0 := by
      have hDt : Dᵀ = Qᵀ * revIdent m - revIdent n * Qᵀ := by
        simp [D, transpose_sub, transpose_mul]
      have h1 : (Qᵀ * revIdent m) * (revIdent m * Q) = 1 := by
        calc (Qᵀ * revIdent m) * (revIdent m * Q)
            = Qᵀ * (revIdent m * revIdent m) * Q := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [revIdent_mul_self, Matrix.mul_one, hO]
      have h2 : (Qᵀ * revIdent m) * (Q * revIdent n) = 1 := by
        calc (Qᵀ * revIdent m) * (Q * revIdent n)
            = (Qᵀ * revIdent m * Q) * revIdent n := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hR, revIdent_mul_self]
      have h3 : (revIdent n * Qᵀ) * (revIdent m * Q) = 1 := by
        calc (revIdent n * Qᵀ) * (revIdent m * Q)
            = revIdent n * (Qᵀ * revIdent m * Q) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hR, revIdent_mul_self]
      have h4 : (revIdent n * Qᵀ) * (Q * revIdent n) = 1 := by
        calc (revIdent n * Qᵀ) * (Q * revIdent n)
            = revIdent n * (Qᵀ * Q) * revIdent n := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hO, Matrix.mul_one, revIdent_mul_self]
      rw [hDt, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3, h4, sub_self]
    have hfn : frobNorm D = 0 :=
      sq_eq_zero_iff.mp (by rw [frobNorm_sq_eq_trace_transpose_mul, hDD, trace_zero])
    exact frobNorm_eq_zero_iff.mp hfn
  · calc Qᵀ * revIdent m * Q = Qᵀ * (revIdent m * Q) := Matrix.mul_assoc Qᵀ (revIdent m) Q
      _ = (Qᵀ * Q) * revIdent n := by rw [hC.revIdent_mul, Matrix.mul_assoc]
      _ = revIdent n := by rw [hO, Matrix.one_mul]

/-- Every matrix with perplectic orthogonal columns is centrosymmetric. -/
theorem IsPerplecticCols.isCentrosymmetric {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : IsCentrosymmetric Q :=
  (isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mp hQ).1
/-- If `Q : Matrix (Fin m) (Fin n) ℝ` has perplectic orthogonal columns, then `n ≤ m`. -/
theorem IsPerplecticCols.card_le {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : n ≤ m := by
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).rank := Matrix.rank_one.symm
    _ = (Qᵀ * Q).rank := by rw [hQ.2]
    _ ≤ Q.rank := rank_mul_le_right Qᵀ Q
    _ ≤ Fintype.card (Fin m) := Q.rank_le_card_height
    _ = m := Fintype.card_fin m
/-- Every matrix with perplectic orthogonal columns has spectral norm at most `1`. -/
theorem IsPerplecticCols.spectralNorm_le_one {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : spectralNorm Q ≤ 1 :=
  spectralNorm_le_one_of_transpose_mul_self hQ.2
/-- When `0 < n`, every `Q : Matrix (Fin m) (Fin n) ℝ` with perplectic orthogonal columns has
`spectralNorm Q = 1`. -/
theorem IsPerplecticCols.spectralNorm_eq_one {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) (hn : 0 < n) : spectralNorm Q = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact spectralNorm_eq_one_of_transpose_mul_self hQ.2
/-- For a square perplectic orthogonal matrix `Q : Matrix (Fin n) (Fin n) ℝ`, `Q * Qᵀ = 1`. -/
theorem IsPerplecticCols.mul_transpose_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ.2
/-- Every square perplectic orthogonal matrix `Q : Matrix (Fin n) (Fin n) ℝ` is nonsingular. -/
theorem IsPerplecticCols.isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPerplecticCols Q) : IsUnit Q :=
  isUnit_iff_exists_inv.mpr ⟨Qᵀ, hQ.mul_transpose_eq_one⟩
/-- The `n × n` identity matrix has perplectic orthogonal columns. -/
theorem isPerplecticCols_one {n : ℕ} : IsPerplecticCols (1 : Matrix (Fin n) (Fin n) ℝ) :=
  isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨isCentrosymmetric_one, by simp⟩
/-- The `n × n` reverse identity matrix has perplectic orthogonal columns. -/
theorem isPerplecticCols_revIdent (n : ℕ) : IsPerplecticCols (revIdent n) :=
  isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
    ⟨isCentrosymmetric_revIdent n, by rw [revIdent_transpose, revIdent_mul_self]⟩
/-- Perplectic orthogonal columns are preserved under conformable multiplication. -/
theorem IsPerplecticCols.mul {m n p : ℕ} {Q₁ : Matrix (Fin m) (Fin n) ℝ}
    {Q₂ : Matrix (Fin n) (Fin p) ℝ} (h₁ : IsPerplecticCols Q₁) (h₂ : IsPerplecticCols Q₂) :
    IsPerplecticCols (Q₁ * Q₂) :=
  isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
    ⟨h₁.isCentrosymmetric.mul h₂.isCentrosymmetric,
      by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁ Q₂, h₁.2, Matrix.one_mul,
        h₂.2]⟩

end PerplecticCols

/-! ### 4. Cone depth, double-cone ("`X`"-type) matrices, and `QX` factorizations -/

section DoubleConeAndQX

/-- Distance `min i (n - 1 - i)` of an index `i : Fin n` from the outer boundary `{0, n - 1}`,
measuring depth into the double-cone ("bowtie") pattern of an `X`-type matrix. -/
def coneDepth {n : ℕ} (i : Fin n) : ℕ := min (i : ℕ) (i.rev : ℕ)
/-- Definitional expansion of `coneDepth`. -/
theorem coneDepth_def {n : ℕ} (i : Fin n) : coneDepth i = min (i : ℕ) (i.rev : ℕ) := by rfl
@[simp, grind =] theorem coneDepth_rev {n : ℕ} (i : Fin n) : coneDepth i.rev = coneDepth i := by
  rw [coneDepth_def, coneDepth_def, Fin.rev_rev, min_comm]
/-- Two indices in `Fin n` lie at the same cone depth if and only if they are equal or reverse of
each other (`i = j ∨ i = j.rev`). -/
theorem coneDepth_eq_iff {n : ℕ} (i j : Fin n) :
    coneDepth i = coneDepth j ↔ i = j ∨ i = j.rev := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hij ↦ hij ▸ rfl) (fun hij ↦ hij ▸ coneDepth_rev j)⟩
  rw [coneDepth_def, coneDepth_def, Fin.val_rev, Fin.val_rev] at h
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  have hval : (i : ℕ) = (j : ℕ) ∨ (i : ℕ) = n - ((j : ℕ) + 1) := by omega
  exact hval.imp Fin.ext (fun hr ↦ Fin.ext (by rw [Fin.val_rev]; exact hr))

/-- A square matrix `X : Matrix (Fin n) (Fin n) ℝ` is *double-cone* if `X i j = 0` whenever column
`j` lies strictly closer to the outer boundary than row `i` (`coneDepth j < coneDepth i`). -/
def IsDoubleCone {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, coneDepth j < coneDepth i → X i j = 0
/-- Definitional expansion of `IsDoubleCone`. -/
theorem isDoubleCone_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsDoubleCone X ↔ ∀ i j : Fin n, coneDepth j < coneDepth i → X i j = 0 := Iff.rfl
/-- Zero matrices are double-cone. -/
theorem isDoubleCone_zero {n : ℕ} : IsDoubleCone (0 : Matrix (Fin n) (Fin n) ℝ) := fun _ _ _ ↦ rfl
/-- Every diagonal matrix `diagonal d` is double-cone. -/
theorem isDoubleCone_diagonal {n : ℕ} (d : Fin n → ℝ) : IsDoubleCone (diagonal d) :=
  fun _ _ hij ↦ diagonal_apply_ne d fun heq ↦ hij.ne (heq ▸ rfl)
/-- Identity matrices are double-cone. -/
theorem isDoubleCone_one {n : ℕ} : IsDoubleCone (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← diagonal_one]; exact isDoubleCone_diagonal 1
/-- Every reverse identity matrix `revIdent n` is double-cone. -/
theorem isDoubleCone_revIdent (n : ℕ) : IsDoubleCone (revIdent n) := by
  intro i j hij; simp only [revIdent_apply, ite_eq_right_iff]; rintro rfl
  exact (hij.ne (coneDepth_rev i)).elim
/-- Double-cone matrices are closed under addition. -/
theorem IsDoubleCone.add {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) (hY : IsDoubleCone Y) : IsDoubleCone (X + Y) := fun i j hij ↦ by
  rw [Matrix.add_apply, hX i j hij, hY i j hij, add_zero]
/-- Double-cone matrices are closed under negation. -/
theorem IsDoubleCone.neg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) : IsDoubleCone (-X) := fun i j hij ↦ by
  rw [Matrix.neg_apply, hX i j hij, neg_zero]
/-- Double-cone matrices are closed under subtraction. -/
theorem IsDoubleCone.sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) (hY : IsDoubleCone Y) : IsDoubleCone (X - Y) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg
/-- Double-cone matrices are closed under scalar multiplication. -/
theorem IsDoubleCone.smul {n : ℕ} (c : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) : IsDoubleCone (c • X) := fun i j hij ↦ by
  rw [Matrix.smul_apply, hX i j hij, smul_zero]
/-- Double-cone matrices form a subalgebra: if `X` and `Y` are double-cone, so is `X * Y`. -/
theorem IsDoubleCone.mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) (hY : IsDoubleCone Y) : IsDoubleCone (X * Y) := by
  intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge (coneDepth k) (coneDepth i) with hki | hik
  · rw [hX i k hki, zero_mul]
  · rw [hY k j (hij.trans_le hik), mul_zero]
/-- Entrywise absolute value preserves `IsDoubleCone`. -/
theorem IsDoubleCone.entryAbs {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) : IsDoubleCone X.entryAbs := fun i j hij ↦ by
  rw [entryAbs_apply, hX i j hij, abs_zero]
/-- Matrix inversion preserves `IsDoubleCone` unconditionally. -/
theorem IsDoubleCone.inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsDoubleCone X) : IsDoubleCone X⁻¹ := by
  by_cases hU : IsUnit X
  · intro i j hij
    let d : ℕ := coneDepth j
    let V : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {u : Fin n → ℝ | ∀ r : Fin n, d < coneDepth r → u r = 0}
        zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun {u v} hu hv r hr ↦ by simp [hu r hr, hv r hr]
        smul_mem' := fun c {u} hu r hr ↦ by simp [hu r hr] }
    have hinv_sub : ∀ u ∈ V, X *ᵥ u ∈ V := fun u hu r hr ↦ by
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge d (coneDepth k) with hdk | hkd
      · rw [hu k hdk, mul_zero]
      · rw [hX r k (hkd.trans_lt hr), zero_mul]
    let f : V →ₗ[ℝ] V := X.mulVecLin.restrict hinv_sub
    have hinj : Function.Injective f := fun _ _ huv ↦
      Subtype.ext ((mulVec_injective_iff_isUnit.mpr hU) (congrArg Subtype.val huv))
    have hej : Pi.single j (1 : ℝ) ∈ V := fun r hr ↦
      Pi.single_eq_of_ne (fun h : r = j ↦ hr.ne (h ▸ rfl)) 1
    obtain ⟨⟨u, huV⟩, hfu⟩ := LinearMap.surjective_of_injective hinj ⟨Pi.single j (1 : ℝ), hej⟩
    have hXu : X *ᵥ u = Pi.single j (1 : ℝ) := congrArg Subtype.val hfu
    have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hU
    have hu_eq : u = fun r ↦ X⁻¹ r j := by
      calc u = (X⁻¹ * X) *ᵥ u := by rw [X.nonsing_inv_mul hdet, one_mulVec]
        _ = X⁻¹ *ᵥ (X *ᵥ u) := (mulVec_mulVec u X⁻¹ X).symm
        _ = fun r ↦ X⁻¹ r j := by rw [hXu]; ext r; simp [mulVec_single]
    simpa only [hu_eq] using huV i hij
  · rw [nonsing_inv_apply_not_isUnit X (mt X.isUnit_iff_isUnit_det.mpr hU)]
    exact isDoubleCone_zero

/-- An "`X`"-type matrix is a square centrosymmetric double-cone real matrix. -/
def IsXMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCentrosymmetric X ∧ IsDoubleCone X
/-- Definitional expansion of `IsXMatrix`. -/
theorem isXMatrix_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsXMatrix X ↔ IsCentrosymmetric X ∧ IsDoubleCone X := Iff.rfl
/-- Projects `IsXMatrix X` to `IsCentrosymmetric X`. -/
theorem IsXMatrix.isCentrosymmetric {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsCentrosymmetric X := hX.1
/-- Projects `IsXMatrix X` to `IsDoubleCone X`. -/
theorem IsXMatrix.isDoubleCone {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsDoubleCone X := hX.2
/-- Zero matrices are `X`-type matrices. -/
theorem isXMatrix_zero {n : ℕ} : IsXMatrix (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨isCentrosymmetric_zero, isDoubleCone_zero⟩
/-- Identity matrices are `X`-type matrices. -/
theorem isXMatrix_one {n : ℕ} : IsXMatrix (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨isCentrosymmetric_one, isDoubleCone_one⟩
/-- Reverse identity matrices are `X`-type matrices. -/
theorem isXMatrix_revIdent (n : ℕ) : IsXMatrix (revIdent n) :=
  ⟨isCentrosymmetric_revIdent n, isDoubleCone_revIdent n⟩
/-- `X`-type matrices are closed under addition. -/
theorem IsXMatrix.add {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hY : IsXMatrix Y) : IsXMatrix (X + Y) := ⟨hX.1.add hY.1, hX.2.add hY.2⟩
/-- `X`-type matrices are closed under negation. -/
theorem IsXMatrix.neg {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsXMatrix (-X) := ⟨hX.1.neg, hX.2.neg⟩
/-- `X`-type matrices are closed under subtraction. -/
theorem IsXMatrix.sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hY : IsXMatrix Y) : IsXMatrix (X - Y) := ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩
/-- `X`-type matrices are closed under scalar multiplication. -/
theorem IsXMatrix.smul {n : ℕ} (c : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsXMatrix (c • X) := ⟨hX.1.smul c, hX.2.smul c⟩
/-- `X`-type matrices are closed under matrix multiplication. -/
theorem IsXMatrix.mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hY : IsXMatrix Y) : IsXMatrix (X * Y) := ⟨hX.1.mul hY.1, hX.2.mul hY.2⟩
/-- `X`-type matrices are closed under entrywise absolute value. -/
theorem IsXMatrix.entryAbs {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsXMatrix X.entryAbs := ⟨hX.1.entryAbs, hX.2.entryAbs⟩
/-- `X`-type matrices are closed under matrix inversion. -/
theorem IsXMatrix.inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) : IsXMatrix X⁻¹ := ⟨hX.1.inv, hX.2.inv⟩
/-- Characterization of diagonal `X`-type matrices: `(IsXMatrix (diagonal d))` holds if and only if
`d i.rev = d i` for every `i : Fin n`. -/
theorem isXMatrix_diagonal_iff {n : ℕ} {d : Fin n → ℝ} :
    IsXMatrix (diagonal d) ↔ ∀ i : Fin n, d i.rev = d i :=
  ⟨fun h ↦ isCentrosymmetric_diagonal_iff.mp h.1,
    fun hd ↦ ⟨isCentrosymmetric_diagonal_iff.mpr hd, isDoubleCone_diagonal d⟩⟩
/-- Any reverse-symmetric vector `d` (`∀ i, d i.rev = d i`) generates a diagonal `X`-type matrix. -/
theorem isXMatrix_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, d i.rev = d i) :
    IsXMatrix (diagonal d) :=
  isXMatrix_diagonal_iff.mpr hd

/-- Weak cone-diagonal normalization on `X : Matrix (Fin n) (Fin n) ℝ`: `|X i i.rev| ≤ X i i` on
the upper half (`i < i.rev`) and `0 ≤ X i i` at any central index (`i = i.rev`). -/
def HasNonnegConeDiag {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, i < i.rev → |X i i.rev| ≤ X i i) ∧ (∀ i : Fin n, i = i.rev → 0 ≤ X i i)
/-- Definitional expansion of `HasNonnegConeDiag`. -/
theorem hasNonnegConeDiag_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasNonnegConeDiag X ↔
      (∀ i : Fin n, i < i.rev → |X i i.rev| ≤ X i i) ∧
        (∀ i : Fin n, i = i.rev → 0 ≤ X i i) := Iff.rfl
/-- Strict cone-diagonal normalization on `X : Matrix (Fin n) (Fin n) ℝ` guaranteeing uniqueness
and nonsingularity of the `X` factor: `|X i i.rev| < X i i` for `i < i.rev` and `0 < X i i` when
`i = i.rev`. -/
def HasPosConeDiag {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, i < i.rev → |X i i.rev| < X i i) ∧ (∀ i : Fin n, i = i.rev → 0 < X i i)
/-- Definitional expansion of `HasPosConeDiag`. -/
theorem hasPosConeDiag_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    HasPosConeDiag X ↔
      (∀ i : Fin n, i < i.rev → |X i i.rev| < X i i) ∧
        (∀ i : Fin n, i = i.rev → 0 < X i i) := Iff.rfl
/-- Strict cone-diagonal positivity implies weak cone-diagonal nonnegativity. -/
theorem HasPosConeDiag.hasNonnegConeDiag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : HasPosConeDiag X) : HasNonnegConeDiag X :=
  ⟨fun i hi ↦ (hX.1 i hi).le, fun i hi ↦ (hX.2 i hi).le⟩
/-- Every `X`-type matrix satisfying `HasPosConeDiag` has strictly positive main-diagonal entries
at all indices `i : Fin n`. -/
theorem IsXMatrix.diag_pos_of_hasPosConeDiag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hpos : HasPosConeDiag X) (i : Fin n) : 0 < X i i := by
  rcases lt_trichotomy i i.rev with hlt | heq | hgt
  · exact (abs_nonneg _).trans_lt (hpos.1 i hlt)
  · exact hpos.2 i heq
  · have hlt' : i.rev < i.rev.rev := by rwa [Fin.rev_rev]
    have h1 := (abs_nonneg _).trans_lt (hpos.1 i.rev hlt')
    rwa [isCentrosymmetric_iff_apply.mp hX.1 i i] at h1
/-- Every `X`-type matrix satisfying `HasPosConeDiag` is nonsingular (`IsUnit X`). -/
theorem IsXMatrix.isUnit_of_hasPosConeDiag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsXMatrix X) (hpos : HasPosConeDiag X) : IsUnit X := by
  rw [← mulVec_injective_iff_isUnit]; intro u w huw; by_contra hne
  let v : Fin n → ℝ := u - w
  have hv0 : X *ᵥ v = 0 := by rw [mulVec_sub, huw, sub_self]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne : v ≠ 0)
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hS : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  obtain ⟨i₀, hi₀S, hi₀_max⟩ := S.exists_mem_eq_sup' hS coneDepth
  have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hmax : ∀ k : Fin n, coneDepth i₀ < coneDepth k → v k = 0 := fun k hk ↦ by
    by_contra hvk
    exact hk.not_ge
      (hi₀_max ▸ Finset.le_sup' coneDepth (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk⟩))
  have hrow : ∀ r : Fin n, coneDepth r = coneDepth i₀ →
      ∑ k ∈ ({i₀, i₀.rev} : Finset (Fin n)), X r k * v k = 0 := fun r hr ↦ by
    have hsum0 : ∑ k : Fin n, X r k * v k = 0 := congr_fun hv0 r
    rw [← hsum0]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    have hneq : coneDepth k ≠ coneDepth i₀ := fun hd ↦
      ((coneDepth_eq_iff k i₀).mp hd).elim hk_not.1 hk_not.2
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · rw [hX.2 r k (hr ▸ hlt), zero_mul]
    · rw [hmax k hgt, mul_zero]
  by_cases hrev_eq : i₀ = i₀.rev
  · have h1 := hrow i₀ rfl
    rw [← hrev_eq, Finset.pair_eq_singleton, Finset.sum_singleton] at h1
    exact hvi₀ ((mul_eq_zero.mp h1).resolve_left (hpos.2 i₀ hrev_eq).ne')
  · let p : Fin n := if i₀ < i₀.rev then i₀ else i₀.rev
    have hp_lt : p < p.rev := by
      by_cases hlt : i₀ < i₀.rev
      · simp [p, hlt]
      · simpa [p, hlt] using lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hrev_eq)
    have hp_pair : ({i₀, i₀.rev} : Finset (Fin n)) = {p, p.rev} := by
      by_cases hlt : i₀ < i₀.rev <;> simp [p, hlt, Finset.pair_comm]
    have hp_depth : coneDepth p = coneDepth i₀ := by by_cases hlt : i₀ < i₀.rev <;> simp [p, hlt]
    have eq1 := hrow p hp_depth
    have eq2 := hrow p.rev ((coneDepth_rev p).trans hp_depth)
    rw [hp_pair, Finset.sum_pair hp_lt.ne] at eq1 eq2
    have hC := isCentrosymmetric_iff_apply.mp hX.1
    rw [show X p.rev p = X p p.rev by simpa only [Fin.rev_rev] using hC p p.rev, hC p p] at eq2
    have hsq_ne : (X p p) ^ 2 - (X p p.rev) ^ 2 ≠ 0 := sub_ne_zero.mpr <|
      (sq_abs (X p p.rev) ▸ pow_lt_pow_left₀ (hpos.1 p hp_lt) (abs_nonneg _) two_ne_zero).ne'
    have hvp0 : v p = 0 := (mul_eq_zero.mp
      (by linear_combination X p p * eq1 - X p p.rev * eq2 :
        ((X p p) ^ 2 - (X p p.rev) ^ 2) * v p = 0)).resolve_left hsq_ne
    have hvpr0 : v p.rev = 0 := (mul_eq_zero.mp
      (by linear_combination X p p * eq2 - X p p.rev * eq1 :
        ((X p p) ^ 2 - (X p p.rev) ^ 2) * v p.rev = 0)).resolve_left hsq_ne
    by_cases hlt : i₀ < i₀.rev <;> [exact hvi₀ (by simpa [p, hlt] using hvp0);
      exact hvi₀ (by simpa [p, hlt] using hvpr0)]

/-- Weak thin `QX` factorization `A = Q * X`, where `Q` has perplectic orthogonal columns and `X`
is an `X`-type matrix with nonnegative cone diagonal (`HasNonnegConeDiag`). -/
def IsWeakQXFactorization {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPerplecticCols Q ∧ IsXMatrix X ∧ HasNonnegConeDiag X ∧ A = Q * X
/-- Definitional expansion of `IsWeakQXFactorization`. -/
theorem isWeakQXFactorization_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsWeakQXFactorization A Q X ↔
      IsPerplecticCols Q ∧ IsXMatrix X ∧ HasNonnegConeDiag X ∧ A = Q * X := Iff.rfl
/-- Strict thin `QX` factorization `A = Q * X`, where `Q` has perplectic orthogonal columns and
`X` is a nonsingular `X`-type matrix satisfying `HasPosConeDiag`. -/
def IsQXFactorization {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPerplecticCols Q ∧ IsXMatrix X ∧ HasPosConeDiag X ∧ A = Q * X
/-- Definitional expansion of `IsQXFactorization`. -/
theorem isQXFactorization_def {m n : ℕ} (A Q : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    IsQXFactorization A Q X ↔
      IsPerplecticCols Q ∧ IsXMatrix X ∧ HasPosConeDiag X ∧ A = Q * X := Iff.rfl
/-- Full `QX` factorization `A = Q₀ * X₀` with square perplectic orthogonal `Q₀` and rectangular
centrosymmetric double-cone `X₀`. -/
def IsFullQXFactorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q₀ : Matrix (Fin m) (Fin m) ℝ) (X₀ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsPerplecticCols Q₀ ∧ IsCentrosymmetric X₀ ∧
    (∀ i : Fin m, ∀ j : Fin n, coneDepth j < coneDepth i → X₀ i j = 0) ∧ A = Q₀ * X₀
/-- Definitional expansion of `IsFullQXFactorization`. -/
theorem isFullQXFactorization_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Q₀ : Matrix (Fin m) (Fin m) ℝ) (X₀ : Matrix (Fin m) (Fin n) ℝ) :
    IsFullQXFactorization A Q₀ X₀ ↔
      IsPerplecticCols Q₀ ∧ IsCentrosymmetric X₀ ∧
        (∀ i : Fin m, ∀ j : Fin n, coneDepth j < coneDepth i → X₀ i j = 0) ∧ A = Q₀ * X₀ :=
  Iff.rfl
/-- Every strict `QX` factorization is a weak `QX` factorization. -/
theorem IsQXFactorization.isWeakQXFactorization {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : IsQXFactorization A Q X) :
    IsWeakQXFactorization A Q X :=
  ⟨h.1, h.2.1, h.2.2.1.hasNonnegConeDiag, h.2.2.2⟩
/-- Every matrix admitting a weak `QX` factorization is centrosymmetric. -/
theorem IsWeakQXFactorization.isCentrosymmetric {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : IsWeakQXFactorization A Q X) : IsCentrosymmetric A :=
  h.2.2.2 ▸ h.1.isCentrosymmetric.mul h.2.1.isCentrosymmetric
/-- Every matrix admitting a strict `QX` factorization is centrosymmetric. -/
theorem IsQXFactorization.isCentrosymmetric {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : IsQXFactorization A Q X) : IsCentrosymmetric A :=
  h.isWeakQXFactorization.isCentrosymmetric
/-- Every matrix admitting a full `QX` factorization is centrosymmetric. -/
theorem IsFullQXFactorization.isCentrosymmetric {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Q₀ : Matrix (Fin m) (Fin m) ℝ} {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (h : IsFullQXFactorization A Q₀ X₀) : IsCentrosymmetric A :=
  h.2.2.2 ▸ h.1.isCentrosymmetric.mul h.2.1
/-- In any strict `QX` factorization `IsQXFactorization A Q X`, the factor `X` is nonsingular. -/
theorem IsQXFactorization.isUnit_right {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : IsQXFactorization A Q X) : IsUnit X :=
  h.2.1.isUnit_of_hasPosConeDiag h.2.2.1

end DoubleConeAndQX

/-! ### 5. Positive and negative benchmark witnesses on `Fin 4` -/

section FinFourWitnesses

/-- Non-diagonal `4 × 4` rational perplectic orthogonal benchmark matrix on `Fin 4`. -/
noncomputable def benchmarkPerplecticFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(3 / 5 : ℝ), 4 / 5, 0, 0], ![-4 / 5, 3 / 5, 0, 0],
    ![0, 0, 3 / 5, -4 / 5], ![0, 0, 4 / 5, 3 / 5]]
/-- Non-diagonal, non-triangular `4 × 4` `X`-type benchmark matrix with strictly positive cone
diagonal on `Fin 4`. -/
def benchmarkXMatrixFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(4 : ℝ), 1, 2, 1], ![0, 3, 1, 0], ![0, 1, 3, 0], ![1, 2, 1, 4]]
/-- Singular `4 × 4` `X`-type benchmark matrix satisfying `HasNonnegConeDiag` but failing
`HasPosConeDiag`. -/
def benchmarkWeakXMatrixFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![(1 : ℝ), 0, 0, 1], ![0, 2, 0, 0], ![0, 0, 2, 0], ![1, 0, 0, 1]]

/-- **Positive `Fin 4` benchmark witness**: `benchmarkPerplecticFin4` and `benchmarkXMatrixFin4`
form a non-diagonal, non-triangular `QX` (and full `QX`) factorization of a nonsingular
centrosymmetric `4 × 4` matrix, while `benchmarkPerplecticFin4` itself is perplectic orthogonal
yet not double-cone. -/
theorem isQXFactorization_benchmarkFin4 :
    let Q := benchmarkPerplecticFin4
    let X := benchmarkXMatrixFin4
    IsQXFactorization (Q * X) Q X ∧ IsFullQXFactorization (Q * X) Q X ∧
      IsCentrosymmetric (Q * X) ∧ IsUnit X ∧ ¬ IsDoubleCone Q ∧ ¬ IsXMatrix Q := by
  intro Q X
  have hQC : IsCentrosymmetric Q := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, benchmarkPerplecticFin4, Fin.rev]
  have hQO : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, benchmarkPerplecticFin4, Matrix.mul_apply, Fin.sum_univ_four]
  have hQP : IsPerplecticCols Q :=
    isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr ⟨hQC, hQO⟩
  have hXC : IsCentrosymmetric X := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [X, benchmarkXMatrixFin4, Fin.rev]
  have hXD : IsDoubleCone X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [coneDepth_def, Fin.rev] at hij <;> simp [X, benchmarkXMatrixFin4]
  have hXpos : HasPosConeDiag X :=
    ⟨fun i hi ↦ by
        fin_cases i <;> simp [Fin.rev] at hi <;> norm_num [X, benchmarkXMatrixFin4, Fin.rev],
      fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hQX : IsQXFactorization (Q * X) Q X := ⟨hQP, ⟨hXC, hXD⟩, hXpos, rfl⟩
  have hnotQD : ¬ IsDoubleCone Q := fun hD ↦ by
    have h10 : Q 1 0 = 0 := hD 1 0 (by simp [coneDepth_def, Fin.rev])
    norm_num [Q, benchmarkPerplecticFin4] at h10
  exact ⟨hQX, ⟨hQP, hXC, hXD, rfl⟩, hQX.isCentrosymmetric, hQX.isUnit_right, hnotQD,
    fun h ↦ hnotQD h.2⟩

/-- **Negative `Fin 4` benchmark witnesses**:
1. Swap matrix `Matrix.of ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]` has
   orthonormal columns (`Pᵀ * P = 1`) yet is not centrosymmetric and fails `IsPerplecticCols`.
2. `diagonal ![1, 2, 3, 4]` is double-cone yet fails `IsCentrosymmetric` and `IsXMatrix`.
3. `benchmarkWeakXMatrixFin4` gives a valid `IsWeakQXFactorization` on `Fin 4` that fails
   `HasPosConeDiag`, `IsQXFactorization`, and `IsUnit`. -/
theorem negative_benchmarks_fin4 :
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(0 : ℝ), 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 2, 3, 4]
    let Q := benchmarkPerplecticFin4
    let Xw := benchmarkWeakXMatrixFin4
    (Pᵀ * P = 1 ∧ ¬ IsCentrosymmetric P ∧ ¬ IsPerplecticCols P) ∧
      (IsDoubleCone D ∧ ¬ IsCentrosymmetric D ∧ ¬ IsXMatrix D) ∧
      (IsWeakQXFactorization (Q * Xw) Q Xw ∧ ¬ HasPosConeDiag Xw ∧
        ¬ IsQXFactorization (Q * Xw) Q Xw ∧ ¬ IsUnit Xw) := by
  intro P D Q Xw
  have hPO : Pᵀ * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_four]
  have hnotPC : ¬ IsCentrosymmetric P := fun hC ↦ by
    have h01 := isCentrosymmetric_iff_apply.mp hC 0 1; norm_num [P, Fin.rev] at h01
  have hnotDC : ¬ IsCentrosymmetric D := fun hC ↦ by
    have h0 := isCentrosymmetric_diagonal_iff.mp hC 0; norm_num [Fin.rev] at h0
  have hXwC : IsCentrosymmetric Xw := by
    rw [isCentrosymmetric_iff_apply]; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Xw, benchmarkWeakXMatrixFin4, Fin.rev]
  have hXwD : IsDoubleCone Xw := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [coneDepth_def, Fin.rev] at hij <;> simp [Xw, benchmarkWeakXMatrixFin4]
  have hXwNonneg : HasNonnegConeDiag Xw :=
    ⟨fun i hi ↦ by
        fin_cases i <;> simp [Fin.rev] at hi <;> norm_num [Xw, benchmarkWeakXMatrixFin4, Fin.rev],
      fun i hi ↦ by fin_cases i <;> simp [Fin.rev] at hi⟩
  have hnotXwPos : ¬ HasPosConeDiag Xw := fun hpos ↦ by
    have h0 := hpos.1 0 (by simp [Fin.rev])
    norm_num [Xw, benchmarkWeakXMatrixFin4, Fin.rev] at h0
  have hnotXwUnit : ¬ IsUnit Xw := by
    rw [← mulVec_injective_iff_isUnit]; intro hinj
    let v : Fin 4 → ℝ := ![1, 0, 0, -1]
    have hv : Xw *ᵥ v = Xw *ᵥ 0 := by
      ext i
      fin_cases i <;>
        norm_num [Xw, benchmarkWeakXMatrixFin4, v, mulVec, dotProduct, Fin.sum_univ_four]
    have hv0 : v 0 = (0 : Fin 4 → ℝ) 0 := congr_fun (hinj hv) 0
    norm_num [v] at hv0
  exact ⟨⟨hPO, hnotPC, fun h ↦ hnotPC h.isCentrosymmetric⟩,
    ⟨isDoubleCone_diagonal _, hnotDC, fun h ↦ hnotDC h.1⟩,
    ⟨⟨isQXFactorization_benchmarkFin4.1.1, ⟨hXwC, hXwD⟩, hXwNonneg, rfl⟩,
      hnotXwPos, fun h ↦ hnotXwPos h.2.2.1, hnotXwUnit⟩⟩

end FinFourWitnesses


/-! ### 3. Positive centrosymmetric diagonal matrices, scaling spread, and Lemma 1.1 -/

section CentroPosDiagAndSpread

/-- A positive centrosymmetric diagonal matrix `D_n ∈ 𝔻_n`, represented by its strictly positive
reverse-invariant diagonal vector `diag : Fin n → ℝ`. -/
@[ext] structure CentroPosDiag (n : ℕ) where
  /-- Diagonal vector `δ : Fin n → ℝ`. -/
  diag : Fin n → ℝ
  /-- Strict positivity `0 < δ_i` of every diagonal entry. -/
  diag_pos : ∀ i : Fin n, 0 < diag i
  /-- Centrosymmetry `δ_{n - 1 - i} = δ_i` of the diagonal vector. -/
  diag_rev : ∀ i : Fin n, diag i.rev = diag i

namespace CentroPosDiag

/-- Every diagonal entry of `D : CentroPosDiag n` is nonnegative. -/
theorem diag_nonneg {n : ℕ} (D : CentroPosDiag n) (i : Fin n) : 0 ≤ D.diag i := (D.diag_pos i).le
/-- Every diagonal entry of `D : CentroPosDiag n` is nonzero. -/
theorem diag_ne_zero {n : ℕ} (D : CentroPosDiag n) (i : Fin n) : D.diag i ≠ 0 := (D.diag_pos i).ne'
/-- Diagonal entries of `D : CentroPosDiag n` at equal cone depth coincide. -/
theorem diag_eq_of_coneDepth_eq {n : ℕ} (D : CentroPosDiag n) {i j : Fin n}
    (h : coneDepth i = coneDepth j) : D.diag i = D.diag j := by
  rcases (coneDepth_eq_iff i j).mp h with rfl | rfl
  · rfl
  · exact D.diag_rev j

/-- Identity positive centrosymmetric diagonal matrix `I_n ∈ 𝔻_n` with `diag = 1`. -/
def one (n : ℕ) : CentroPosDiag n where
  diag := fun _ ↦ 1
  diag_pos := fun _ ↦ one_pos
  diag_rev := fun _ ↦ rfl
/-- Definitional expansion of `CentroPosDiag.one`. -/
theorem one_def (n : ℕ) : one n = ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ rfl⟩ := by rfl
@[simp, grind =] theorem one_diag (n : ℕ) (i : Fin n) : (one n).diag i = 1 := by rfl
/-- `CentroPosDiag n` is inhabited by `CentroPosDiag.one n`. -/
instance instInhabited (n : ℕ) : Inhabited (CentroPosDiag n) := ⟨one n⟩

/-- Embeds `D : CentroPosDiag n` as the `n × n` real diagonal matrix `diagonal D.diag`. -/
def toMatrix {n : ℕ} (D : CentroPosDiag n) : Matrix (Fin n) (Fin n) ℝ := diagonal D.diag
/-- Definitional expansion of `CentroPosDiag.toMatrix`. -/
theorem toMatrix_def {n : ℕ} (D : CentroPosDiag n) : D.toMatrix = diagonal D.diag := by rfl
@[simp, grind =] theorem toMatrix_apply {n : ℕ} (D : CentroPosDiag n) (i j : Fin n) :
    D.toMatrix i j = if i = j then D.diag i else 0 := by rw [toMatrix_def, diagonal_apply]
@[simp, grind =] theorem toMatrix_one (n : ℕ) : (one n).toMatrix = 1 := by
  ext i j; simp [Matrix.one_apply]
/-- `D.toMatrix` is centrosymmetric. -/
theorem isCentrosymmetric_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    IsCentrosymmetric D.toMatrix := isCentrosymmetric_diagonal_iff.mpr D.diag_rev
/-- `D.toMatrix` is double-cone. -/
theorem isDoubleCone_toMatrix {n : ℕ} (D : CentroPosDiag n) : IsDoubleCone D.toMatrix := by
  rw [toMatrix_def]; exact isDoubleCone_diagonal D.diag
/-- `D.toMatrix` is an `X`-type matrix. -/
theorem isXMatrix_toMatrix {n : ℕ} (D : CentroPosDiag n) : IsXMatrix D.toMatrix :=
  (isXMatrix_def _).mpr ⟨D.isCentrosymmetric_toMatrix, D.isDoubleCone_toMatrix⟩

/-- Right inverse `D.toMatrix * diagonal (fun i ↦ (D.diag i)⁻¹) = 1`. -/
theorem toMatrix_mul_diagonal_inv {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix * diagonal (fun i ↦ (D.diag i)⁻¹) = 1 := by
  rw [toMatrix_def, diagonal_mul_diagonal]
  have h1 : (fun i : Fin n ↦ D.diag i * (D.diag i)⁻¹) = 1 :=
    funext fun i ↦ mul_inv_cancel₀ (D.diag_ne_zero i)
  rw [h1]; exact diagonal_one
/-- Every `D.toMatrix` for `D : CentroPosDiag n` is nonsingular (`IsUnit D.toMatrix`). -/
theorem isUnit_toMatrix {n : ℕ} (D : CentroPosDiag n) : IsUnit D.toMatrix :=
  isUnit_iff_exists_inv.mpr ⟨diagonal fun i ↦ (D.diag i)⁻¹, D.toMatrix_mul_diagonal_inv⟩
/-- Explicit diagonal formula `D.toMatrix⁻¹ = diagonal (fun i ↦ (D.diag i)⁻¹)`. -/
theorem inv_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix⁻¹ = diagonal fun i ↦ (D.diag i)⁻¹ :=
  Matrix.inv_eq_right_inv D.toMatrix_mul_diagonal_inv
@[simp, grind =] theorem toMatrix_mul_inv {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix * D.toMatrix⁻¹ = 1 := by rw [D.inv_toMatrix, D.toMatrix_mul_diagonal_inv]
@[simp, grind =] theorem inv_mul_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix⁻¹ * D.toMatrix = 1 := mul_eq_one_comm.mp D.toMatrix_mul_inv
@[simp, grind =] theorem transpose_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrixᵀ = D.toMatrix := by rw [toMatrix_def, diagonal_transpose]
@[simp, grind =] theorem transpose_inv_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix⁻¹ᵀ = D.toMatrix⁻¹ := by rw [D.inv_toMatrix, diagonal_transpose]
@[simp, grind =] theorem entryAbs_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix.entryAbs = D.toMatrix := by
  rw [toMatrix_def, entryAbs_diagonal]; congr 1; ext i; exact abs_of_pos (D.diag_pos i)
@[simp, grind =] theorem entryAbs_inv_toMatrix {n : ℕ} (D : CentroPosDiag n) :
    D.toMatrix⁻¹.entryAbs = D.toMatrix⁻¹ := by
  rw [D.inv_toMatrix, entryAbs_diagonal]
  congr 1; ext i; exact abs_of_pos (inv_pos.mpr (D.diag_pos i))

/-- Cone-depth diagonal scaling spread
`ς_{D_n} = sup ({0} ∪ { D.diag j / D.diag i | coneDepth i < coneDepth j })` of
`D : CentroPosDiag n`. -/
noncomputable def centroDiagSpread {n : ℕ} (D : CentroPosDiag n) : ℝ :=
  sSup (insert (0 : ℝ)
    { r : ℝ | ∃ i j : Fin n, coneDepth i < coneDepth j ∧ r = D.diag j / D.diag i })
/-- Definitional expansion of `CentroPosDiag.centroDiagSpread`. -/
theorem centroDiagSpread_def {n : ℕ} (D : CentroPosDiag n) :
    D.centroDiagSpread =
      sSup (insert (0 : ℝ)
        { r : ℝ | ∃ i j : Fin n, coneDepth i < coneDepth j ∧ r = D.diag j / D.diag i }) := by rfl

private theorem finite_centroDiagSpread_set {n : ℕ} (D : CentroPosDiag n) :
    (insert (0 : ℝ)
      { r : ℝ | ∃ i j : Fin n, coneDepth i < coneDepth j ∧ r = D.diag j / D.diag i }).Finite := by
  refine ((Set.finite_range fun p : Fin n × Fin n ↦ D.diag p.2 / D.diag p.1).insert 0).subset ?_
  rintro r (rfl | ⟨i, j, -, rfl⟩)
  · exact Set.mem_insert 0 _
  · exact Set.mem_insert_of_mem 0 ⟨(i, j), rfl⟩

/-- `D.centroDiagSpread` is always nonnegative. -/
theorem centroDiagSpread_nonneg {n : ℕ} (D : CentroPosDiag n) : 0 ≤ D.centroDiagSpread := by
  rw [centroDiagSpread_def]
  exact le_csSup (finite_centroDiagSpread_set D).bddAbove (Set.mem_insert 0 _)

/-- Whenever `coneDepth i < coneDepth j`, `D.diag j / D.diag i ≤ D.centroDiagSpread`. -/
theorem div_le_centroDiagSpread {n : ℕ} (D : CentroPosDiag n) {i j : Fin n}
    (h : coneDepth i < coneDepth j) : D.diag j / D.diag i ≤ D.centroDiagSpread := by
  rw [centroDiagSpread_def]
  exact le_csSup (finite_centroDiagSpread_set D).bddAbove (Set.mem_insert_of_mem 0 ⟨i, j, h, rfl⟩)

/-- The identity scaling `CentroPosDiag.one n` satisfies
`(CentroPosDiag.one n).centroDiagSpread ≤ 1` for every `n : ℕ`. -/
theorem centroDiagSpread_one_le_one (n : ℕ) : (one n).centroDiagSpread ≤ 1 := by
  rw [centroDiagSpread_def]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨i, j, -, rfl⟩) <;> norm_num

/-- For `n ≤ 2`, `(CentroPosDiag.one n).centroDiagSpread = 0`. -/
theorem centroDiagSpread_one_eq_zero {n : ℕ} (hn : n ≤ 2) : (one n).centroDiagSpread = 0 := by
  refine le_antisymm ?_ (centroDiagSpread_nonneg (one n))
  rw [centroDiagSpread_def]
  refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨i, j, hij, rfl⟩)
  · exact le_rfl
  · exfalso
    rw [coneDepth_def, coneDepth_def, Fin.val_rev, Fin.val_rev] at hij
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) < n := j.isLt
    omega

/-- For `3 ≤ n` (in particular for `4 ≤ n`), `(CentroPosDiag.one n).centroDiagSpread = 1`. -/
theorem centroDiagSpread_one_eq_one {n : ℕ} (hn : 3 ≤ n) : (one n).centroDiagSpread = 1 := by
  refine le_antisymm (centroDiagSpread_one_le_one n) ?_
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hlt : coneDepth i₀ < coneDepth j₁ := by
    rw [coneDepth_def, coneDepth_def, Fin.val_rev, Fin.val_rev]
    change min 0 (n - (0 + 1)) < min 1 (n - (1 + 1))
    omega
  simpa using div_le_centroDiagSpread (one n) hlt

/-- The cone-depth spread `D.centroDiagSpread` is bounded above by the full `i < j` spread
`sSup (insert 0 { r | ∃ i j : Fin n, i < j ∧ r = D.diag j / D.diag i })`. -/
theorem centroDiagSpread_le_fullMax {n : ℕ} (D : CentroPosDiag n) :
    D.centroDiagSpread ≤
      sSup (insert (0 : ℝ) { r : ℝ | ∃ i j : Fin n, i < j ∧ r = D.diag j / D.diag i }) := by
  let S : Set ℝ := insert (0 : ℝ) { r : ℝ | ∃ i j : Fin n, i < j ∧ r = D.diag j / D.diag i }
  have hfin : S.Finite := by
    refine ((Set.finite_range fun p : Fin n × Fin n ↦ D.diag p.2 / D.diag p.1).insert 0).subset ?_
    rintro r (rfl | ⟨i, j, -, rfl⟩)
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 ⟨(i, j), rfl⟩
  rw [centroDiagSpread_def]
  refine csSup_le_csSup hfin.bddAbove ⟨0, Set.mem_insert 0 _⟩ ?_
  rintro r (rfl | ⟨i, j, hij, rfl⟩)
  · exact Set.mem_insert 0 _
  · refine Set.mem_insert_of_mem 0 ?_
    by_cases hle : (i : ℕ) ≤ (i.rev : ℕ)
    · have hi_lt : i < j := by
        rw [Fin.lt_def]
        calc (i : ℕ) = coneDepth i := by rw [coneDepth_def, min_eq_left hle]
          _ < coneDepth j := hij
          _ ≤ (j : ℕ) := by rw [coneDepth_def]; exact min_le_left _ _
      exact ⟨i, j, hi_lt, rfl⟩
    · have hrev_lt : i.rev < j := by
        rw [Fin.lt_def]
        calc (i.rev : ℕ) = coneDepth i := by rw [coneDepth_def, min_eq_right (le_of_not_ge hle)]
          _ < coneDepth j := hij
          _ ≤ (j : ℕ) := by rw [coneDepth_def]; exact min_le_left _ _
      exact ⟨i.rev, j, hrev_lt, by rw [D.diag_rev]⟩

end CentroPosDiag


end CentroPosDiagAndSpread

end Papers.arxiv_2502_04698
