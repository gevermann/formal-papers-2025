module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Viguerie and Elisa Iacomini,
   "Aging and mortality of persons with HIV: a novel Kalman Filtering and DMD framework",
   arXiv:2503.16297v1, https://arxiv.org/abs/2503.16297v1. Original paper copyright (c) 2025
   Alex Viguerie and Elisa Iacomini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Nonnegative Dynamic Mode Decomposition (`arXiv:2503.16297`)

Formalization of the Dynamic Mode Decomposition (DMD) and nonnegative DMD framework of
Viguerie and Iacomini, focusing on snapshot matrix construction, Moore–Penrose standard DMD
optimality and exact shift recovery, failure of nonnegativity under standard DMD extrapolation,
cone invariance via entrywise nonnegativity (`Matrix.IsEntrywiseNonneg` from
`PaperLib.LinearAlgebra.Matrix.Metzler`), the constrained Frobenius optimization formulation of
nonnegative DMD, its equivalences to transposed matrix-matrix NNLS, decoupled row-wise NNLS,
and Kronecker-vectorized NNLS, universal existence, full-row-rank uniqueness, and non-coincidence
with post-hoc nonnegative Frobenius projection.

## Main declarations

- **Snapshot matrices & standard DMD**: `snapshotLeft`, `snapshotRight`,
  `snapshotRight_col_castSucc`, `standardDMD`,
  `frobenius_norm_standardDMD_mul_sub_le`, `standardDMD_mul_eq_of_exists_mul_eq`,
  `exists_strictlyPos_snapshot_standardDMD_extrap_neg`.
- **Entrywise nonnegativity & cone invariance**:
  `isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg` (building on
  `Matrix.IsEntrywiseNonneg` and its closure API in `PaperLib.LinearAlgebra.Matrix.Metzler`).
- **Nonnegative DMD, NNLS equivalences & well-posedness**: `IsNonnegDMD`,
  `nonnegDMDForecast`, `nonnegDMDForecast_nonneg`,
  `isNonnegDMD_iff_transpose`, `isMultiRhsOptimal_iff_frobenius_norm_mul_sub`,
  `frobenius_norm_transpose_mul_sub_sq`, `frobenius_norm_mul_sub_sq`,
  `isNonnegDMD_iff_isMultiRhsOptimal`, `isNonnegDMD_iff_forall_row_isPrimalOptimal`,
  `frobenius_norm_transpose_sub_sq_eq_kronecker_vec`,
  `isNonnegDMD_iff_kronecker_vec_isPrimalOptimal`, `exists_isNonnegDMD`,
  `existsUnique_isNonnegDMD_of_mulVec_injective`.
- **Post-hoc nonnegative Frobenius projection**: `IsNonnegFrobeniusProj`,
  `isNonnegFrobeniusProj_iff_eq_max`,
  `IsNonnegFrobeniusProj.le_mul_of_isEntrywiseNonneg`,
  `exists_strictlyPos_isNonnegDMD_ne_isNonnegFrobeniusProj`.

## Source correspondence

All references are to `arXiv:2503.16297v1` (Section 2.3):
- `\eqref{timeSeries}`: snapshot time series `x : Fin (k + 1) → m → ℝ`.
- `\eqref{xTimeSeries}`: `snapshotLeft`, `snapshotRight`, and `snapshotRight_col_castSucc`.
- `\eqref{shiftOperator}`: `standardDMD_mul_eq_of_exists_mul_eq`.
- `\eqref{dmdStandard}` and unnumbered Frobenius problem: `standardDMD` and
  `frobenius_norm_standardDMD_mul_sub_le`.
- Extrapolation sign failure of standard DMD:
  `exists_strictlyPos_snapshot_standardDMD_extrap_neg`.
- Nonnegative cone invariance: `Matrix.IsEntrywiseNonneg` (from
  `PaperLib.LinearAlgebra.Matrix.Metzler`) and
  `isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg`.
- `\eqref{firstAttempt}`: `IsNonnegFrobeniusProj`, `isNonnegFrobeniusProj_iff_eq_max`,
  `IsNonnegFrobeniusProj.le_mul_of_isEntrywiseNonneg`, and non-coincidence
  `exists_strictlyPos_isNonnegDMD_ne_isNonnegFrobeniusProj`.
- `\eqref{nonNegDMD}`: `IsNonnegDMD`.
- `\eqref{nonNegTypical}`: `isMultiRhsOptimal_iff_frobenius_norm_mul_sub`.
- `\eqref{nonNegDMDTranspose}`: `isNonnegDMD_iff_transpose`.
- `\eqref{frobNorm}`: `frobenius_norm_transpose_mul_sub_sq` and `frobenius_norm_mul_sub_sq`.
- `\eqref{matVecFormln}`: `frobenius_norm_transpose_sub_sq_eq_kronecker_vec`.
- `\eqref{nonNegDMDMatVec}`: `isNonnegDMD_iff_kronecker_vec_isPrimalOptimal`.
- `\eqref{separateColCalc}`: `isNonnegDMD_iff_forall_row_isPrimalOptimal`,
  `isNonnegDMD_iff_isMultiRhsOptimal`, `exists_isNonnegDMD`, and
  `existsUnique_isNonnegDMD_of_mulVec_injective`.
- `\eqref{mortRateScen}`, `\eqref{diagRateScen}`: `IsNonnegDMD` applied to
  `snapshotLeft` and `snapshotRight`, with forecasts `nonnegDMDForecast`
  preserving nonnegativity via `nonnegDMDForecast_nonneg`.
-/

@[expose] public section

open scoped Matrix Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2503_16297

/-! ### Private Frobenius and `2 × 2` matrix helpers -/

private lemma frobenius_norm_sq {m p : Type*} [Fintype m] [Fintype p] (M : Matrix m p ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : p, (M i j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : p, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

private lemma norm_toLp_sq {p : Type*} [Fintype p] (v : p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : p, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_transpose_mul_sub_sq_aux {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    ‖X₁ᵀ * Aᵀ - X₂ᵀ‖ ^ 2 = ∑ k : m, ‖WithLp.toLp 2 (X₁ᵀ *ᵥ A k - X₂ k)‖ ^ 2 := by
  rw [frobenius_norm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_toLp_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private def fin2Mat (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-! ### Snapshot matrices and standard DMD -/

section SnapshotsAndStandardDMD

/-- Left snapshot matrix `[x_0, ..., x_{k-1}]` formed from the first `k` vectors of a time series
`x : Fin (k + 1) → m → ℝ`. -/
def snapshotLeft {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun i j ↦ x j.castSucc i

/-- Definitional formula for `Matrix.snapshotLeft`. -/
theorem snapshotLeft_def {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) :
    snapshotLeft x = Matrix.of (fun i j ↦ x j.castSucc i) := rfl

@[simp, grind =]
theorem snapshotLeft_apply {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) (i : m) (j : Fin k) :
    snapshotLeft x i j = x j.castSucc i := rfl

@[simp]
theorem snapshotLeft_col {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) (j : Fin k) :
    (snapshotLeft x).col j = x j.castSucc := rfl

/-- Right (time-shifted) snapshot matrix `[x_1, ..., x_k]` formed from the last `k` vectors of a
time series `x : Fin (k + 1) → m → ℝ`. -/
def snapshotRight {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) : Matrix m (Fin k) ℝ :=
  Matrix.of fun i j ↦ x j.succ i

/-- Definitional formula for `Matrix.snapshotRight`. -/
theorem snapshotRight_def {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) :
    snapshotRight x = Matrix.of (fun i j ↦ x j.succ i) := rfl

@[simp, grind =]
theorem snapshotRight_apply {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) (i : m) (j : Fin k) :
    snapshotRight x i j = x j.succ i := rfl

@[simp]
theorem snapshotRight_col {m : Type*} {k : ℕ} (x : Fin (k + 1) → m → ℝ) (j : Fin k) :
    (snapshotRight x).col j = x j.succ := rfl

/-- Column shift relation between `Matrix.snapshotRight` and `Matrix.snapshotLeft`. -/
theorem snapshotRight_col_castSucc {m : Type*} {k : ℕ} (x : Fin (k + 2) → m → ℝ) (j : Fin k) :
    (snapshotRight x).col j.castSucc = (snapshotLeft x).col j.succ := by
  rw [snapshotRight_col, snapshotLeft_col, Fin.succ_castSucc]

/-- The standard Dynamic Mode Decomposition (DMD) operator `X₂ * X₁.pinv` associated to snapshot
matrices `X₁, X₂ : Matrix m p ℝ`. -/
noncomputable def standardDMD {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) : Matrix m m ℝ :=
  X₂ * X₁.pinv

/-- Definitional formula for `Matrix.standardDMD`. -/
theorem standardDMD_def {m p : Type*} [Fintype m] [Fintype p] (X₁ X₂ : Matrix m p ℝ) :
    standardDMD X₁ X₂ = X₂ * X₁.pinv := rfl

/-- Frobenius-norm least-squares optimality of `Matrix.standardDMD`: for all `A : Matrix m m ℝ`,
`‖standardDMD X₁ X₂ * X₁ - X₂‖ ≤ ‖A * X₁ - X₂‖`. -/
theorem frobenius_norm_standardDMD_mul_sub_le {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    ‖standardDMD X₁ X₂ * X₁ - X₂‖ ≤ ‖A * X₁ - X₂‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Matrix.frobenius_norm_transpose (standardDMD X₁ X₂ * X₁ - X₂),
    ← Matrix.frobenius_norm_transpose (A * X₁ - X₂),
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_mul,
    frobenius_norm_transpose_mul_sub_sq_aux, frobenius_norm_transpose_mul_sub_sq_aux]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpinv := Matrix.isLeastSquaresSol_pinv X₁ᵀ (WithLp.toLp 2 (X₂ k))
  have hle := hpinv (WithLp.toLp 2 (A k))
  have hrow : WithLp.toLp 2 (X₁ᵀ *ᵥ standardDMD X₁ X₂ k - X₂ k) =
      X₁ᵀ.toEuclideanLin (X₁ᵀ.pinv.toEuclideanLin (WithLp.toLp 2 (X₂ k))) -
        WithLp.toLp 2 (X₂ k) := by
    have hT : (standardDMD X₁ X₂)ᵀ = X₁ᵀ.pinv * X₂ᵀ := by
      rw [standardDMD_def, Matrix.transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.pinv_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hmul : X₁ᵀ.pinv *ᵥ X₂ k = standardDMD X₁ X₂ k := by
      ext i
      calc (X₁ᵀ.pinv *ᵥ X₂ k) i
          = (X₁ᵀ.pinv * X₂ᵀ) i k := by
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        _ = (standardDMD X₁ X₂)ᵀ i k := by rw [hT]
        _ = standardDMD X₁ X₂ k i := rfl
    ext j
    change (X₁ᵀ *ᵥ standardDMD X₁ X₂ k - X₂ k) j =
      (X₁ᵀ *ᵥ (X₁ᵀ.pinv *ᵥ X₂ k)) j - X₂ k j
    rw [hmul]
    rfl
  rw [hrow]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

/-- Exact shift recovery for `Matrix.standardDMD`: if an exact linear shift operator `B` satisfies
`B * X₁ = X₂`, then `standardDMD X₁ X₂ * X₁ = X₂`. -/
theorem standardDMD_mul_eq_of_exists_mul_eq {m p : Type*} [Fintype m] [Fintype p]
    {X₁ X₂ : Matrix m p ℝ} (h : ∃ B : Matrix m m ℝ, B * X₁ = X₂) :
    standardDMD X₁ X₂ * X₁ = X₂ := by
  rcases h with ⟨B, rfl⟩
  rw [standardDMD_def, Matrix.mul_assoc B, Matrix.mul_assoc B, Matrix.mul_pinv_mul_self]

/-- Standard DMD applied to a strictly positive snapshot sequence can produce strictly negative
entries when extrapolated past the training window, even with exact shift recovery. -/
theorem exists_strictlyPos_snapshot_standardDMD_extrap_neg :
    ∃ x : Fin 3 → Fin 2 → ℝ,
      (∀ t i, 0 < x t i) ∧
      standardDMD (snapshotLeft x) (snapshotRight x) * snapshotLeft x = snapshotRight x ∧
      ∃ (n : ℕ) (i : Fin 2),
        ((standardDMD (snapshotLeft x) (snapshotRight x) ^ n) *ᵥ x (Fin.last 2)) i < 0 := by
  let x : Fin 3 → Fin 2 → ℝ := fun t i ↦
    if t = 0 then (if i = 0 then 3 else 1)
    else if t = 1 then (if i = 0 then 2 else 1)
    else (if i = 0 then 1 else 2)
  let A : Matrix (Fin 2) (Fin 2) ℝ := fin2Mat 1 (-1) (-1) 4
  have hx_pos : ∀ t i, 0 < x t i := fun t i ↦ by
    fin_cases t <;> fin_cases i <;> simp [x]
  have hAX : A * snapshotLeft x = snapshotRight x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, fin2Mat, x, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : IsUnit (snapshotLeft x).det := by
    have hd : (snapshotLeft x).det = 1 := by
      simp [Matrix.det_fin_two, x]
      norm_num
    rw [hd]
    exact isUnit_one
  have hDMD : standardDMD (snapshotLeft x) (snapshotRight x) = A := by
    rw [standardDMD_def, ← hAX, Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det _).mpr
      hdet), Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  refine ⟨x, hx_pos, by rw [hDMD, hAX], 1, 0, ?_⟩
  rw [hDMD, pow_one]
  simp [A, fin2Mat, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end SnapshotsAndStandardDMD

/-! ### Cone invariance for entrywise nonnegative matrices -/

section EntrywiseNonnegCone

/-- Cone invariance characterization: a square matrix `A` is entrywise nonnegative if and only if
every power `A ^ n` maps every nonnegative vector to a nonnegative vector. -/
theorem isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    A.IsEntrywiseNonneg ↔
      ∀ (n : ℕ) (x : m → ℝ), (∀ j, 0 ≤ x j) → ∀ i, 0 ≤ ((A ^ n) *ᵥ x) i := by
  refine ⟨fun hA n x hx i ↦ (hA.pow n).mulVec_nonneg hx i, fun h ↦ ?_⟩
  exact (Matrix.isEntrywiseNonneg_iff_forall_mulVec_nonneg A).mpr fun x hx i ↦ by
    simpa only [pow_one] using h 1 x hx i

end EntrywiseNonnegCone

/-! ### Nonnegative DMD, forecasting, and NNLS equivalences -/

section NonnegDMD

/-- Nonnegative Dynamic Mode Decomposition predicate: `A` is entrywise nonnegative and minimizes
the Frobenius residual `‖B * X₁ - X₂‖` among all entrywise nonnegative `B : Matrix m m ℝ`. -/
def IsNonnegDMD {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) : Prop :=
  A.IsEntrywiseNonneg ∧ ∀ B : Matrix m m ℝ, B.IsEntrywiseNonneg → ‖A * X₁ - X₂‖ ≤ ‖B * X₁ - X₂‖

/-- Definitional characterization of `Matrix.IsNonnegDMD`. -/
theorem isNonnegDMD_def {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    IsNonnegDMD X₁ X₂ A ↔
      A.IsEntrywiseNonneg ∧
        ∀ B : Matrix m m ℝ, B.IsEntrywiseNonneg → ‖A * X₁ - X₂‖ ≤ ‖B * X₁ - X₂‖ := Iff.rfl

@[simp, grind =]
theorem isNonnegDMD_iff {m p : Type*} [Fintype m] [Fintype p]
    {X₁ X₂ : Matrix m p ℝ} {A : Matrix m m ℝ} :
    IsNonnegDMD X₁ X₂ A ↔
      A.IsEntrywiseNonneg ∧
        ∀ B : Matrix m m ℝ, B.IsEntrywiseNonneg → ‖A * X₁ - X₂‖ ≤ ‖B * X₁ - X₂‖ := Iff.rfl

/-- Iterated linear forecast `(A ^ k) *ᵥ x₀` generated by a DMD operator `A` from initial state
`x₀ : m → ℝ`. -/
def nonnegDMDForecast {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x₀ : m → ℝ) (k : ℕ) : m → ℝ :=
  (A ^ k) *ᵥ x₀

/-- Definitional formula for `Matrix.nonnegDMDForecast`. -/
theorem nonnegDMDForecast_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x₀ : m → ℝ) (k : ℕ) :
    nonnegDMDForecast A x₀ k = (A ^ k) *ᵥ x₀ := rfl

@[simp, grind =]
theorem nonnegDMDForecast_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x₀ : m → ℝ) :
    nonnegDMDForecast A x₀ 0 = x₀ := by
  rw [nonnegDMDForecast_def, pow_zero, Matrix.one_mulVec]

@[simp, grind =]
theorem nonnegDMDForecast_succ {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x₀ : m → ℝ) (k : ℕ) :
    nonnegDMDForecast A x₀ (k + 1) = A *ᵥ nonnegDMDForecast A x₀ k := by
  rw [nonnegDMDForecast_def, pow_succ', ← Matrix.mulVec_mulVec, nonnegDMDForecast_def]

/-- Iterated forecasts generated by an entrywise nonnegative operator `A` preserve entrywise
nonnegativity of the initial state `x₀`. -/
theorem nonnegDMDForecast_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {x₀ : m → ℝ} (hA : A.IsEntrywiseNonneg) (hx₀ : ∀ j, 0 ≤ x₀ j)
    (k : ℕ) (i : m) : 0 ≤ nonnegDMDForecast A x₀ k i :=
  (isEntrywiseNonneg_iff_forall_pow_mulVec_nonneg A).mp hA k x₀ hx₀ i

/-- Transposed nonnegative DMD characterization: `IsNonnegDMD X₁ X₂ A` holds if and only if
`Aᵀ` is entrywise nonnegative and minimizes `‖X₁ᵀ * C - X₂ᵀ‖` among all entrywise nonnegative
`C : Matrix m m ℝ`. -/
theorem isNonnegDMD_iff_transpose {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    IsNonnegDMD X₁ X₂ A ↔
      Aᵀ.IsEntrywiseNonneg ∧
        ∀ C : Matrix m m ℝ, C.IsEntrywiseNonneg → ‖X₁ᵀ * Aᵀ - X₂ᵀ‖ ≤ ‖X₁ᵀ * C - X₂ᵀ‖ := by
  have hnorm : ∀ M : Matrix m m ℝ, ‖M * X₁ - X₂‖ = ‖X₁ᵀ * Mᵀ - X₂ᵀ‖ := fun M ↦ by
    rw [← Matrix.frobenius_norm_transpose (M * X₁ - X₂), Matrix.transpose_sub,
      Matrix.transpose_mul]
  rw [isNonnegDMD_iff, Matrix.isEntrywiseNonneg_transpose_iff]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h B hB ↦ ?_⟩
  · simpa only [hnorm A, hnorm Cᵀ, Matrix.transpose_transpose] using
      h Cᵀ (Matrix.isEntrywiseNonneg_transpose_iff.mpr hC)
  · simpa only [← hnorm] using h Bᵀ (Matrix.isEntrywiseNonneg_transpose_iff.mpr hB)

/-- Equivalence between matrix-matrix nonnegative least squares (`NNLS.IsMultiRhsOptimal`) and
Frobenius-norm minimization `‖C * Y - D‖ ≤ ‖C * Z - D‖` over entrywise nonnegative matrices `Z`. -/
theorem isMultiRhsOptimal_iff_frobenius_norm_mul_sub {p m q : Type*}
    [Fintype p] [Fintype m] [Fintype q]
    (C : Matrix p m ℝ) (D : Matrix p q ℝ) (Y : Matrix m q ℝ) :
    NNLS.IsMultiRhsOptimal C (fun l ↦ WithLp.toLp 2 (fun i ↦ D i l))
        (fun l ↦ WithLp.toLp 2 (fun j ↦ Y j l)) ↔
      Y.IsEntrywiseNonneg ∧
        ∀ Z : Matrix m q ℝ, Z.IsEntrywiseNonneg → ‖C * Y - D‖ ≤ ‖C * Z - D‖ := by
  rw [NNLS.isMultiRhsOptimal_iff]
  have hfeas :
      (∀ l : q, WithLp.toLp 2 (fun j ↦ Y j l) ∈ ProperCone.nonnegOrthant m) ↔
        Y.IsEntrywiseNonneg := by
    simp only [ProperCone.mem_nonnegOrthant_iff, Matrix.isEntrywiseNonneg_iff]
    exact forall_comm
  have hobj : ∀ Z : Matrix m q ℝ,
      NNLS.multiRhsObj C (fun l ↦ WithLp.toLp 2 (fun i ↦ D i l))
          (fun l ↦ WithLp.toLp 2 (fun j ↦ Z j l)) =
        (1 / 2 : ℝ) * ‖C * Z - D‖ ^ 2 := fun Z ↦ by
    rw [NNLS.multiRhsObj_eq_half_sum_sq, frobenius_norm_sq]
  refine and_congr hfeas ⟨fun h Z hZ ↦ ?_, fun h W hW ↦ ?_⟩
  · have hle := h (fun l ↦ WithLp.toLp 2 (fun j ↦ Z j l)) fun l ↦
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ hZ.apply j l
    rw [hobj Y, hobj Z] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  · let Z : Matrix m q ℝ := Matrix.of fun j l ↦ (W l).ofLp j
    have hZ : Z.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun j l ↦
      (ProperCone.mem_nonnegOrthant_iff.mp (hW l)) j
    have hWZ : W = fun l ↦ WithLp.toLp 2 (fun j ↦ Z j l) := rfl
    rw [hWZ, hobj Y, hobj Z]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h Z hZ)
    linarith

/-- Squared Frobenius norm of `X₁ᵀ * Aᵀ - X₂ᵀ` decomposed as the sum of squared Euclidean norms
of the row-wise residuals `X₁ᵀ *ᵥ A k - X₂ k`. -/
theorem frobenius_norm_transpose_mul_sub_sq {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    ‖X₁ᵀ * Aᵀ - X₂ᵀ‖ ^ 2 = ∑ k : m, ‖WithLp.toLp 2 (X₁ᵀ *ᵥ A k - X₂ k)‖ ^ 2 :=
  frobenius_norm_transpose_mul_sub_sq_aux X₁ X₂ A

/-- Squared Frobenius norm of `A * X₁ - X₂` decomposed as the sum of squared Euclidean norms of the
row-wise residuals `X₁ᵀ *ᵥ A k - X₂ k`. -/
theorem frobenius_norm_mul_sub_sq {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    ‖A * X₁ - X₂‖ ^ 2 = ∑ k : m, ‖WithLp.toLp 2 (X₁ᵀ *ᵥ A k - X₂ k)‖ ^ 2 := by
  rw [← Matrix.frobenius_norm_transpose (A * X₁ - X₂), Matrix.transpose_sub, Matrix.transpose_mul]
  exact frobenius_norm_transpose_mul_sub_sq X₁ X₂ A

/-- Equivalence between `Matrix.IsNonnegDMD` and multi-right-hand-side NNLS optimality
`NNLS.IsMultiRhsOptimal` with system matrix `X₁ᵀ`, target rows `X₂ k`, and solution rows
`A k`. -/
theorem isNonnegDMD_iff_isMultiRhsOptimal {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    IsNonnegDMD X₁ X₂ A ↔
      NNLS.IsMultiRhsOptimal X₁ᵀ (fun k ↦ WithLp.toLp 2 (X₂ k)) (fun k ↦ WithLp.toLp 2 (A k)) := by
  rw [isNonnegDMD_iff_transpose]
  simpa using (isMultiRhsOptimal_iff_frobenius_norm_mul_sub X₁ᵀ X₂ᵀ Aᵀ).symm

/-- Decoupled row-wise NNLS equivalence: `IsNonnegDMD X₁ X₂ A` holds if and only if each row
`A k` is an NNLS primal minimizer for `(X₁ᵀ, X₂ k)`. -/
theorem isNonnegDMD_iff_forall_row_isPrimalOptimal {m p : Type*} [Fintype m] [Fintype p]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    IsNonnegDMD X₁ X₂ A ↔
      ∀ k : m, NNLS.IsPrimalOptimal X₁ᵀ (WithLp.toLp 2 (X₂ k)) (WithLp.toLp 2 (A k)) := by
  rw [isNonnegDMD_iff_isMultiRhsOptimal, NNLS.isMultiRhsOptimal_iff_forall]

/-- Kronecker-product vectorization identity for the squared Frobenius residual:
`‖X₁ᵀ * Aᵀ - X₂ᵀ‖ ^ 2 = ‖((1 ⊗ₖ X₁ᵀ) *ᵥ Aᵀ.vec - X₂ᵀ.vec)‖ ^ 2`. -/
theorem frobenius_norm_transpose_sub_sq_eq_kronecker_vec {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    ‖X₁ᵀ * Aᵀ - X₂ᵀ‖ ^ 2 =
      ‖WithLp.toLp 2 (((1 : Matrix m m ℝ) ⊗ₖ X₁ᵀ) *ᵥ Aᵀ.vec - X₂ᵀ.vec)‖ ^ 2 := by
  rw [← Matrix.vec_mul_eq_mulVec X₁ᵀ Aᵀ, ← Matrix.vec_sub, frobenius_norm_sq, norm_toLp_sq,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Vectorized NNLS equivalence: `IsNonnegDMD X₁ X₂ A` holds if and only if `Aᵀ.vec` is a primal
optimal NNLS solution for `((1 : Matrix m m ℝ) ⊗ₖ X₁ᵀ, X₂ᵀ.vec)`. -/
theorem isNonnegDMD_iff_kronecker_vec_isPrimalOptimal {m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m]
    (X₁ X₂ : Matrix m p ℝ) (A : Matrix m m ℝ) :
    IsNonnegDMD X₁ X₂ A ↔
      NNLS.IsPrimalOptimal ((1 : Matrix m m ℝ) ⊗ₖ X₁ᵀ)
        (WithLp.toLp 2 X₂ᵀ.vec) (WithLp.toLp 2 Aᵀ.vec) := by
  rw [isNonnegDMD_iff_transpose, NNLS.isPrimalOptimal_iff]
  have hfeas : Aᵀ.IsEntrywiseNonneg ↔
      WithLp.toLp 2 Aᵀ.vec ∈ ProperCone.nonnegOrthant (m × m) := by
    rw [ProperCone.mem_nonnegOrthant_iff, Prod.forall, forall_comm]
    rfl
  have hobj : ∀ C : Matrix m m ℝ,
      NNLS.primalObj ((1 : Matrix m m ℝ) ⊗ₖ X₁ᵀ) (WithLp.toLp 2 X₂ᵀ.vec) (WithLp.toLp 2 C.vec) =
        (1 / 2 : ℝ) * ‖X₁ᵀ * C - X₂ᵀ‖ ^ 2 := fun C ↦ by
    have hsq := frobenius_norm_transpose_sub_sq_eq_kronecker_vec X₁ X₂ Cᵀ
    rw [Matrix.transpose_transpose] at hsq
    rw [NNLS.primalObj_def, hsq]
    rfl
  refine and_congr hfeas ⟨fun h y hy ↦ ?_, fun h C hC ↦ ?_⟩
  · let C : Matrix m m ℝ := Matrix.of fun i j ↦ y.ofLp (j, i)
    have hCy : WithLp.toLp 2 C.vec = y := rfl
    have hC_nn : C.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
      (ProperCone.mem_nonnegOrthant_iff.mp hy) (j, i)
    rw [← hCy, hobj Aᵀ, hobj C]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h C hC_nn)
    linarith
  · have hle := h (WithLp.toLp 2 C.vec)
      (ProperCone.mem_nonnegOrthant_iff.mpr fun km ↦ hC.apply km.2 km.1)
    rw [hobj Aᵀ, hobj C] at hle
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Universal existence of a nonnegative DMD operator for arbitrary snapshot matrices `X₁, X₂`. -/
theorem exists_isNonnegDMD {m p : Type*} [Fintype m] [Fintype p] (X₁ X₂ : Matrix m p ℝ) :
    ∃ A : Matrix m m ℝ, IsNonnegDMD X₁ X₂ A := by
  have hex : ∀ k : m, ∃ a : EuclideanSpace ℝ m,
      NNLS.IsPrimalOptimal X₁ᵀ (WithLp.toLp 2 (X₂ k)) a :=
    fun k ↦ NNLS.exists_isPrimalOptimal X₁ᵀ (WithLp.toLp 2 (X₂ k))
  let A : Matrix m m ℝ := Matrix.of fun k j ↦ (Classical.choose (hex k)).ofLp j
  refine ⟨A, (isNonnegDMD_iff_forall_row_isPrimalOptimal X₁ X₂ A).mpr fun k ↦ ?_⟩
  have hk : WithLp.toLp 2 (A k) = Classical.choose (hex k) := rfl
  rw [hk]
  exact Classical.choose_spec (hex k)

/-- Uniqueness of the nonnegative DMD operator when `X₁ᵀ.mulVec` is injective (i.e., `X₁` has full
row rank). -/
theorem existsUnique_isNonnegDMD_of_mulVec_injective {m p : Type*} [Fintype m] [Fintype p]
    {X₁ : Matrix m p ℝ} (hinj : Function.Injective X₁ᵀ.mulVec) (X₂ : Matrix m p ℝ) :
    ∃! A : Matrix m m ℝ, IsNonnegDMD X₁ X₂ A := by
  classical
  have hinjLin : Function.Injective X₁ᵀ.toEuclideanLin := fun u v huv ↦ by
    have huv' : X₁ᵀ *ᵥ u.ofLp = X₁ᵀ *ᵥ v.ofLp := congrArg WithLp.ofLp huv
    exact WithLp.ofLp_injective 2 (hinj huv')
  have huniq_row : ∀ k : m, ∃! a : EuclideanSpace ℝ m,
      NNLS.IsPrimalOptimal X₁ᵀ (WithLp.toLp 2 (X₂ k)) a :=
    fun k ↦ NNLS.existsUnique_isPrimalOptimal_of_injective hinjLin (WithLp.toLp 2 (X₂ k))
  obtain ⟨XStar, hXStar, hXStar_uniq⟩ := NNLS.existsUnique_isMultiRhsOptimal_of_forall huniq_row
  let A : Matrix m m ℝ := Matrix.of fun k j ↦ (XStar k).ofLp j
  refine ⟨A, (isNonnegDMD_iff_isMultiRhsOptimal X₁ X₂ A).mpr ?_, fun B hB ↦ ?_⟩
  · have hAX : (fun k ↦ WithLp.toLp 2 (A k)) = XStar := rfl
    rwa [hAX]
  · have hBX := hXStar_uniq (fun k ↦ WithLp.toLp 2 (B k))
      ((isNonnegDMD_iff_isMultiRhsOptimal X₁ X₂ B).mp hB)
    ext k j
    exact congrArg (fun f : m → EuclideanSpace ℝ m ↦ (f k).ofLp j) hBX

end NonnegDMD

/-! ### Post-hoc nonnegative Frobenius projection and non-coincidence -/

section NonnegFrobeniusProj

/-- Best entrywise nonnegative Frobenius-norm approximation to a matrix `M : Matrix m n ℝ`. -/
def IsNonnegFrobeniusProj {m n : Type*} [Fintype m] [Fintype n] (M A : Matrix m n ℝ) : Prop :=
  A.IsEntrywiseNonneg ∧ ∀ B : Matrix m n ℝ, B.IsEntrywiseNonneg → ‖A - M‖ ≤ ‖B - M‖

/-- Definitional characterization of `Matrix.IsNonnegFrobeniusProj`. -/
theorem isNonnegFrobeniusProj_def {m n : Type*} [Fintype m] [Fintype n] (M A : Matrix m n ℝ) :
    IsNonnegFrobeniusProj M A ↔
      A.IsEntrywiseNonneg ∧ ∀ B : Matrix m n ℝ, B.IsEntrywiseNonneg → ‖A - M‖ ≤ ‖B - M‖ :=
  Iff.rfl

@[simp, grind =]
theorem isNonnegFrobeniusProj_iff {m n : Type*} [Fintype m] [Fintype n] {M A : Matrix m n ℝ} :
    IsNonnegFrobeniusProj M A ↔
      A.IsEntrywiseNonneg ∧ ∀ B : Matrix m n ℝ, B.IsEntrywiseNonneg → ‖A - M‖ ≤ ‖B - M‖ :=
  Iff.rfl

private lemma sq_max_sub_le {a b : ℝ} (hb : 0 ≤ b) : (max a 0 - a) ^ 2 ≤ (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_sub, neg_sq]
    exact sq_le_sq' (by linarith) (by linarith)
  · rw [max_eq_left ha, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma sq_max_sub_lt {a b : ℝ} (hb : 0 ≤ b) (hne : b ≠ max a 0) :
    (max a 0 - a) ^ 2 < (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha] at hne ⊢
    rw [zero_sub, neg_sq]
    have hlt : -a < b - a := by linarith [lt_of_le_of_ne hb hne.symm]
    nlinarith
  · rw [max_eq_left ha] at hne ⊢
    rw [sub_self, zero_pow two_ne_zero]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

/-- Characterization of the unique nonnegative Frobenius projection: `IsNonnegFrobeniusProj M A`
holds if and only if `A i j = max (M i j) 0` for all `i, j`. -/
theorem isNonnegFrobeniusProj_iff_eq_max {m n : Type*} [Fintype m] [Fintype n]
    (M A : Matrix m n ℝ) :
    IsNonnegFrobeniusProj M A ↔ ∀ i j, A i j = max (M i j) 0 := by
  let Amax : Matrix m n ℝ := Matrix.of fun i j ↦ max (M i j) 0
  have hAmax_nn : Amax.IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ le_max_right _ _
  have hAmax_min : ∀ B : Matrix m n ℝ, B.IsEntrywiseNonneg → ‖Amax - M‖ ≤ ‖B - M‖ := fun B hB ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq, frobenius_norm_sq]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ sq_max_sub_le (hB.apply i j)
  refine ⟨fun ⟨hA_nn, hA_min⟩ ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hne
    push Not at hne
    obtain ⟨i₀, j₀, hij⟩ := hne
    have hlt : ‖Amax - M‖ ^ 2 < ‖A - M‖ ^ 2 := by
      rw [frobenius_norm_sq, frobenius_norm_sq]
      refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        sq_max_sub_le (hA_nn.apply i j)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact Finset.sum_lt_sum (fun j _ ↦ sq_max_sub_le (hA_nn.apply i₀ j))
        ⟨j₀, Finset.mem_univ j₀, sq_max_sub_lt (hA_nn.apply i₀ j₀) hij⟩
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA_min Amax hAmax_nn)
    linarith
  · have hAAmax : A = Amax := by
      ext i j
      exact hA i j
    rw [hAAmax]
    exact ⟨hAmax_nn, hAmax_min⟩

/-- A nonnegative Frobenius projection `A` of `M` also minimizes `‖M' * N' - M‖` over all
nonnegative matrix factorizations `M' * N'` (`M', N' ≥ 0`). -/
theorem IsNonnegFrobeniusProj.le_mul_of_isEntrywiseNonneg {m r : Type*} [Fintype m] [Fintype r]
    {M A : Matrix m m ℝ} (hA : IsNonnegFrobeniusProj M A)
    {M' : Matrix m r ℝ} {N' : Matrix r m ℝ}
    (hM' : M'.IsEntrywiseNonneg) (hN' : N'.IsEntrywiseNonneg) :
    ‖A - M‖ ≤ ‖M' * N' - M‖ :=
  hA.2 (M' * N') (hM'.mul hN')

/-- Non-coincidence of nonnegative DMD and post-hoc nonnegative Frobenius projection: there exist
entrywise strictly positive `2 × 2` snapshot matrices `X₁, X₂` for which no nonnegative DMD
solution can equal any nonnegative Frobenius projection of `standardDMD X₁ X₂`. -/
theorem exists_strictlyPos_isNonnegDMD_ne_isNonnegFrobeniusProj :
    ∃ X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j, 0 < X₁ i j) ∧ (∀ i j, 0 < X₂ i j) ∧
      ∀ A Â : Matrix (Fin 2) (Fin 2) ℝ,
        IsNonnegDMD X₁ X₂ A → IsNonnegFrobeniusProj (standardDMD X₁ X₂) Â → A ≠ Â := by
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := fin2Mat 2 1 1 1
  let X₂ : Matrix (Fin 2) (Fin 2) ℝ := fin2Mat 1 2 1 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := fin2Mat 0 1 0 1
  have hX₁_pos : ∀ i j, 0 < X₁ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X₁, fin2Mat]
  have hX₂_pos : ∀ i j, 0 < X₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X₂, fin2Mat]
  have hdet : IsUnit X₁.det := by
    have hd : X₁.det = 1 := by
      simp [Matrix.det_fin_two, X₁, fin2Mat]
      norm_num
    rw [hd]
    exact isUnit_one
  have hX₁_inv : X₁⁻¹ = fin2Mat 1 (-1) (-1) 2 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, fin2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hDMD : standardDMD X₁ X₂ = fin2Mat (-1) 3 0 1 := by
    rw [standardDMD_def, Matrix.IsUnit.pinv_eq_inv ((Matrix.isUnit_iff_isUnit_det _).mpr hdet),
      hX₁_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₂, fin2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨X₁, X₂, hX₁_pos, hX₂_pos, fun A Â hA hÂ heq ↦ ?_⟩
  subst heq
  have hÂ_eq : A = fin2Mat 0 3 0 1 := by
    have hmax := (isNonnegFrobeniusProj_iff_eq_max _ _).mp hÂ
    ext i j
    rw [hmax i j, hDMD]
    fin_cases i <;> fin_cases j <;> simp [fin2Mat]
  have hB_nn : B.IsEntrywiseNonneg := Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B, fin2Mat]
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA.2 B hB_nn)
  rw [hÂ_eq, frobenius_norm_sq, frobenius_norm_sq] at hle
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply] at hle
  simp only [X₁, X₂, B, fin2Mat] at hle
  norm_num at hle

end NonnegFrobeniusProj

end Papers.arxiv_2503_16297
