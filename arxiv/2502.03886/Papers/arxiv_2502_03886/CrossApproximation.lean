module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladislav A. Yastrebov and Camille Noûs, "Adaptive Cross Approximation with a Geometrical Pivot
Choice: ACA-GP Method", arXiv:2502.03886 (v1, 2025-02-06), https://arxiv.org/abs/2502.03886.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Algebraic Theory of Adaptive Cross Approximation (`arXiv:2502.03886`)

This module formalizes the algebraic foundations of Adaptive Cross Approximation (ACA), scaled
pseudo-skeleton factorizations, Bebendorf's recursive Frobenius norm accumulator, and the classical
partial-pivoting ACA algorithm from Vladislav A. Yastrebov and Camille Noûs, *Adaptive Cross
Approximation with a Geometrical Pivot Choice: ACA-GP Method* (`arXiv:2502.03886v1`), inside
`namespace Matrix`:

1. **Outer-product low-rank factorization and data compression ratio**:
   columnwise outer-product expansion `U * Vᵀ = ∑ l, vecMulVec (U · l) (V · l)`, rank bound
   `(U * Vᵀ).rank ≤ k`, and storage compression ratio `acaCompressionRatio n m k` with square
   specialization `(2 * k) / n` and strict compression threshold `2 * k < min n m`.
2. **Recursive cross approximation, pivot annihilation, and Wedderburn rank reduction**:
   rank-one cross update `rankOneCross`, bridge to `Matrix.pinvCurApprox`, residual step `acaStep`,
   recursive residual `acaResidual`, accumulated cross approximation `acaApprox`, simultaneous
   annihilation of all previously selected pivot rows and columns, distinctness of nonzero pivots,
   exact Wedderburn rank-one reduction `(acaStep R i₀ j₀).rank + 1 = R.rank`, exact termination in
   `A.rank` steps, and unconditional low-rank Frobenius approximation.
3. **Explicit `‖x i - y j‖⁻¹` rank-one cross term and shifted-coordinate residual**:
   closed-form rank-one cross approximation and shifted-coordinate residual formula in terms of
   `d₁₁ = x i₁ - y j₁`, `dx = x i - x i₁`, and `dy = y j - y j₁` for separated Euclidean point
   clouds.
4. **Scaled skeleton vectors, Bebendorf Frobenius norm recursion, and classical ACA**:
   signed square-root pivot scaling `acaSkeletonCol` and `acaSkeletonRow`, factorized skeleton
   assembly `acaSkeletonU` and `acaSkeletonV` with iterative row/column subtraction equivalence,
   Frobenius norm of outer products and Bebendorf's `O(k(n + m))` recursive Frobenius norm
   identity, and the partial-pivoting ACA algorithm (`ClassicalACAState`, `classicalACAStep`,
   `runClassicalACA`) with proved structural invariants and finite termination in at most
   `Fintype.card N` steps.

## Main declarations

- `mul_transpose_eq_sum_vecMulVec`, `rank_mul_transpose_le`,
  `acaCompressionRatio`, `acaCompressionRatio_same`,
  `acaCompressionRatio_lt_one_iff`,
  `acaCompressionRatio_lt_one_of_two_mul_lt_min`.
- `rankOneCross`, `rankOneCross_eq_pinvCurApprox`, `acaStep`,
  `acaStep_apply_eq_div`, `acaResidual`, `acaApprox`,
  `acaApprox_add_acaResidual`, `acaApprox_eq_sum_rankOneCross`,
  `rank_acaApprox_le`.
- `acaStep_pivot_row`, `acaStep_pivot_col`,
  `acaResidual_row_eq_zero`, `acaResidual_col_eq_zero`,
  `acaResidual_pivots_nodup_row`, `acaResidual_pivots_nodup_col`,
  `rank_acaStep_add_one`, `rank_acaResidual_add`,
  `exists_pivots_acaResidual_eq_zero`, `exists_aca_frobenius_error_le`.
- `rankOneCross_inv_norm_sub`, `acaStep_inv_norm_sub_eq_sub`,
  `acaStep_inv_norm_sub_shifted`.
- `acaSkeletonCol`, `acaSkeletonRow`,
  `vecMulVec_acaSkeletonCol_acaSkeletonRow`, `acaSkeletonU`, `acaSkeletonV`,
  `acaApprox_eq_mul_transpose_skeleton`,
  `acaResidual_col_eq_sub_sum_skeleton`, `acaResidual_row_eq_sub_sum_skeleton`.
- `frobenius_norm_vecMulVec`, `frobenius_norm_sum_vecMulVec_succ_sq`,
  `frobenius_norm_sum_vecMulVec_succ`, `bebendorfNormSq`,
  `bebendorfNormSq_eq_frobenius_norm_sq`.
- `ClassicalACAState`, `classicalACAInit`, `classicalACAPivotCol`,
  `classicalACAStep`, `classicalACALoop`, `runClassicalACA`,
  `classicalACASteps`, `runClassicalACA_output_eq_acaApprox`,
  `runClassicalACA_rank_le`, `runClassicalACA_abs_residual_row_le_abs_pivot`,
  `classicalACASteps_le_card`, `runClassicalACA_fin_two_witness`.

## Source correspondence

- `arxiv_article.tex` (`arXiv:2502.03886v1`):
  - §2.2, lines 236–248 (outer-product representation, Frobenius accuracy criterion, and data
    compression ratio): `mul_transpose_eq_sum_vecMulVec`, `rank_mul_transpose_le`,
    `acaCompressionRatio`, `acaCompressionRatio_same`,
    `acaCompressionRatio_lt_one_iff`,
    `acaCompressionRatio_lt_one_of_two_mul_lt_min`,
    `exists_aca_frobenius_error_le`.
  - §2.2, lines 255–274:
    `rankOneCross_inv_norm_sub`, `acaStep_inv_norm_sub_eq_sub`,
    `acaStep_inv_norm_sub_shifted`, `acaStep_inv_norm_sub_pivot_row`,
    `acaStep_inv_norm_sub_pivot_col`.
  - §2.2, lines 275–287 (recursive cross approximation and pivot row/column annihilation):
    `rankOneCross`, `rankOneCross_eq_pinvCurApprox`, `acaStep`,
    `acaStep_apply_eq_div`, `acaResidual`, `acaApprox`,
    `acaApprox_add_acaResidual`, `acaApprox_eq_sum_rankOneCross`,
    `rank_acaApprox_le`, `acaStep_pivot_row`, `acaStep_pivot_col`,
    `acaResidual_row_eq_zero`, `acaResidual_col_eq_zero`,
    `acaResidual_pivots_nodup_row`, `acaResidual_pivots_nodup_col`,
    `rank_acaStep_add_one`, `exists_pivots_acaResidual_eq_zero`.
  - §2.2, lines 289–315:
    `ClassicalACAState`, `classicalACAInit`, `classicalACAPivotCol`,
    `classicalACAStep`, `classicalACALoop`, `runClassicalACA`,
    `classicalACASteps`, `runClassicalACA_output_eq_acaApprox`,
    `runClassicalACA_rank_le`, `runClassicalACA_abs_residual_row_le_abs_pivot`,
    `classicalACASteps_le_card`, `runClassicalACA_stops`.
  - §2.3, lines 336–345 and §2.5, lines 631–665 (scaled skeleton vectors and iterative row/column
    subtraction in `\label{alg:acagp}`): `acaSkeletonCol`, `acaSkeletonRow`,
    `vecMulVec_acaSkeletonCol_acaSkeletonRow`, `acaSkeletonU`, `acaSkeletonV`,
    `acaApprox_eq_mul_transpose_skeleton`,
    `acaResidual_col_eq_sub_sum_skeleton`, `acaResidual_row_eq_sub_sum_skeleton`.
  - §2.5, lines 667–672: `frobenius_norm_vecMulVec`,
    `frobenius_norm_sum_vecMulVec_succ_sq`, `frobenius_norm_sum_vecMulVec_succ`,
    `bebendorfNormSq`, `bebendorfNormSq_eq_frobenius_norm_sq`.

## Formalization Notes

- **Typographical shorthand `\sqrt{p_k}` vs `\sqrt{|p_k|}` in skeleton renormalization**:
  In `\label{alg:aca}` (line 309), `\label{alg:acagp}` (lines 613–614 and 638), and lines 655 and
  659 of `arXiv:2502.03886v1`, the denominator of the skeleton vector scaling is written
  `\sqrt{p_k}` without absolute value bars, whereas lines 337–338 write the intended formula
  `u_l = \mathrm{sign}(p_l) \tilde{u}_l / \sqrt{|p_l|}` and `v_l = \tilde{v}_l / \sqrt{|p_l|}`
  explicitly (since higher-rank residual pivots `p_k` can be negative). `acaSkeletonCol` and
  `acaSkeletonRow` use `Real.sqrt |p|` as in lines 337–338.
-/

@[expose] public section

namespace Papers.arxiv_2502_03886

open Matrix


/-! ### 1. Outer-product low-rank factorization and data compression ratio -/

section LowRankAndCompression

/-- Columnwise outer-product expansion of `U * Vᵀ`: for `U : Matrix N (Fin k) R` and
`V : Matrix M (Fin k) R` over a commutative semiring `R`, `U * Vᵀ` is the sum of the `k` outer
products `vecMulVec (U · l) (V · l)`. -/
theorem mul_transpose_eq_sum_vecMulVec {N M : Type*} {k : ℕ} {R : Type*} [CommSemiring R]
    (U : Matrix N (Fin k) R) (V : Matrix M (Fin k) R) :
    U * Vᵀ = ∑ l : Fin k, vecMulVec (fun i ↦ U i l) (fun j ↦ V j l) := by
  ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Over a field `K`, any factored matrix `U * Vᵀ` with inner dimension `Fin k` has rank at most
`k`. -/
theorem rank_mul_transpose_le {N M : Type*} [Fintype M] {k : ℕ} {K : Type*} [Field K]
    (U : Matrix N (Fin k) K) (V : Matrix M (Fin k) K) :
    (U * Vᵀ).rank ≤ k :=
  (rank_le_iff_exists_eq_mul (U * Vᵀ) k).mpr ⟨U, Vᵀ, rfl⟩

/-- The **ACA storage compression ratio** `(k * (n + m)) / (n * m)` comparing the entry count of a
rank-`k` skeleton pair `(U, V)` against the `n * m` entries of a dense `n × m` matrix. -/
noncomputable def acaCompressionRatio (n m k : ℕ) : ℝ :=
  (k * (n + m) : ℝ) / (n * m : ℝ)

/-- Definitional expansion of `acaCompressionRatio`. -/
theorem acaCompressionRatio_def (n m k : ℕ) :
    acaCompressionRatio n m k = (k * (n + m) : ℝ) / (n * m : ℝ) := rfl

@[simp, grind =] theorem acaCompressionRatio_zero_rank (n m : ℕ) :
    acaCompressionRatio n m 0 = 0 := by simp [acaCompressionRatio_def]

@[simp, grind =] theorem acaCompressionRatio_zero_left (m k : ℕ) :
    acaCompressionRatio 0 m k = 0 := by simp [acaCompressionRatio_def]

@[simp, grind =] theorem acaCompressionRatio_zero_right (n k : ℕ) :
    acaCompressionRatio n 0 k = 0 := by simp [acaCompressionRatio_def]

/-- Symmetry of `acaCompressionRatio` in the row and column dimensions `n` and `m`. -/
theorem acaCompressionRatio_comm (n m k : ℕ) :
    acaCompressionRatio n m k = acaCompressionRatio m n k := by
  simp only [acaCompressionRatio_def, add_comm, mul_comm (n : ℝ) (m : ℝ)]

/-- For a square `n × n` matrix with `0 < n`, `acaCompressionRatio n n k = (2 * k) / n`. -/
theorem acaCompressionRatio_same {n k : ℕ} (hn : 0 < n) :
    acaCompressionRatio n n k = (2 * k : ℝ) / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [acaCompressionRatio_def, show (k : ℝ) * (n + n) = (2 * k) * n by ring,
    mul_div_mul_right _ _ hn_ne]

/-- For `0 < n` and `0 < m`, `acaCompressionRatio n m k < 1` iff `k * (n + m) < n * m`. -/
theorem acaCompressionRatio_lt_one_iff {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) :
    acaCompressionRatio n m k < 1 ↔ k * (n + m) < n * m := by
  rw [acaCompressionRatio_def, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) * (m : ℝ))]
  exact_mod_cast Iff.rfl

/-- Strict storage compression (`acaCompressionRatio n m k < 1`) holds whenever
`2 * k < min n m`. -/
theorem acaCompressionRatio_lt_one_of_two_mul_lt_min {n m k : ℕ} (hk : 2 * k < min n m) :
    acaCompressionRatio n m k < 1 := by
  have hkn : 2 * k < n := lt_of_lt_of_le hk (min_le_left n m)
  have hkm : 2 * k < m := lt_of_lt_of_le hk (min_le_right n m)
  have hn : 0 < n := by omega
  have hm : 0 < m := by omega
  rw [acaCompressionRatio_lt_one_iff hn hm]
  nlinarith [Nat.mul_lt_mul_of_pos_right hkn hm, Nat.mul_lt_mul_of_pos_left hkm hn]

end LowRankAndCompression

/-! ### 2. Recursive cross approximation, pivot annihilation, and Wedderburn rank reduction -/

section RecursiveCrossDefs

variable {N M K : Type*} [Field K]

/-- The **rank-one cross update** `(R i₀ j₀)⁻¹ • vecMulVec (R · j₀) (R i₀ ·)` extracted from
`R : Matrix N M K` at pivot `(i₀, j₀)` over a field `K`. -/
def rankOneCross (R : Matrix N M K) (i₀ : N) (j₀ : M) : Matrix N M K :=
  (R i₀ j₀)⁻¹ • vecMulVec (fun i ↦ R i j₀) (fun j ↦ R i₀ j)

/-- Definitional expansion of `rankOneCross`. -/
theorem rankOneCross_def (R : Matrix N M K) (i₀ : N) (j₀ : M) :
    rankOneCross R i₀ j₀ = (R i₀ j₀)⁻¹ • vecMulVec (fun i ↦ R i j₀) (fun j ↦ R i₀ j) := rfl

@[simp, grind =] theorem rankOneCross_apply (R : Matrix N M K) (i₀ : N) (j₀ : M) (i : N) (j : M) :
    rankOneCross R i₀ j₀ i j = R i j₀ * R i₀ j / R i₀ j₀ := by
  simp only [rankOneCross_def, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, div_eq_mul_inv]
  ring

@[simp, grind =] theorem rankOneCross_zero (i₀ : N) (j₀ : M) :
    rankOneCross (0 : Matrix N M K) i₀ j₀ = 0 := by ext i j; simp

/-- When the pivot entry `R i₀ j₀` vanishes, `rankOneCross R i₀ j₀ = 0`. -/
theorem rankOneCross_eq_zero_of_pivot_eq_zero {R : Matrix N M K} {i₀ : N} {j₀ : M}
    (hp : R i₀ j₀ = 0) : rankOneCross R i₀ j₀ = 0 := by ext i j; simp [hp]

/-- One **ACA residual deflation step** `R - rankOneCross R i₀ j₀` at pivot `(i₀, j₀)`. -/
def acaStep (R : Matrix N M K) (i₀ : N) (j₀ : M) : Matrix N M K :=
  R - rankOneCross R i₀ j₀

/-- Definitional expansion of `acaStep`. -/
theorem acaStep_def (R : Matrix N M K) (i₀ : N) (j₀ : M) :
    acaStep R i₀ j₀ = R - rankOneCross R i₀ j₀ := rfl

@[simp, grind =] theorem acaStep_apply (R : Matrix N M K) (i₀ : N) (j₀ : M) (i : N) (j : M) :
    acaStep R i₀ j₀ i j = R i j - R i j₀ * R i₀ j / R i₀ j₀ := by
  rw [acaStep_def, Matrix.sub_apply, rankOneCross_apply]

@[simp, grind =] theorem acaStep_zero (i₀ : N) (j₀ : M) :
    acaStep (0 : Matrix N M K) i₀ j₀ = 0 := by ext i j; simp

/-- Single-fraction `2 × 2` minor form of `acaStep` at a nonzero pivot `R i₀ j₀ ≠ 0`:
`acaStep R i₀ j₀ i j = (R i j * R i₀ j₀ - R i j₀ * R i₀ j) / R i₀ j₀`. -/
theorem acaStep_apply_eq_div {R : Matrix N M K} {i₀ : N} {j₀ : M} (hp : R i₀ j₀ ≠ 0)
    (i : N) (j : M) :
    acaStep R i₀ j₀ i j = (R i j * R i₀ j₀ - R i j₀ * R i₀ j) / R i₀ j₀ := by
  rw [acaStep_apply, sub_div, mul_div_cancel_right₀ _ hp]

/-- Recursive **ACA residual sequence** `R_0 = A`,
`R_{k+1} = acaStep R_k (pivots k).1 (pivots k).2`. -/
def acaResidual (A : Matrix N M K) (pivots : ℕ → N × M) : ℕ → Matrix N M K :=
  Nat.rec A fun k R ↦ acaStep R (pivots k).1 (pivots k).2

/-- Definitional recursion formula for `acaResidual`. -/
theorem acaResidual_def (A : Matrix N M K) (pivots : ℕ → N × M) :
    acaResidual A pivots = Nat.rec A fun k R ↦ acaStep R (pivots k).1 (pivots k).2 := rfl

@[simp, grind =] theorem acaResidual_zero (A : Matrix N M K) (pivots : ℕ → N × M) :
    acaResidual A pivots 0 = A := rfl

@[simp, grind =] theorem acaResidual_succ (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    acaResidual A pivots (k + 1) = acaStep (acaResidual A pivots k) (pivots k).1 (pivots k).2 := rfl

@[simp, grind =] theorem acaResidual_zero_matrix (pivots : ℕ → N × M) (k : ℕ) :
    acaResidual (0 : Matrix N M K) pivots k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- `acaResidual A pivots k` depends only on the first `k` pivot pairs. -/
theorem acaResidual_congr (A : Matrix N M K) {pivots₁ pivots₂ : ℕ → N × M} {k : ℕ}
    (h : ∀ l < k, pivots₁ l = pivots₂ l) :
    acaResidual A pivots₁ k = acaResidual A pivots₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [acaResidual_succ, acaResidual_succ, ih fun l hl ↦ h l (Nat.lt_succ_of_lt hl),
      h k (Nat.lt_succ_self k)]

/-- Accumulated **rank-`k` ACA cross approximation** `A - acaResidual A pivots k`. -/
def acaApprox (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) : Matrix N M K :=
  A - acaResidual A pivots k

/-- Definitional expansion of `acaApprox`. -/
theorem acaApprox_def (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    acaApprox A pivots k = A - acaResidual A pivots k := rfl

@[simp, grind =] theorem acaApprox_zero (A : Matrix N M K) (pivots : ℕ → N × M) :
    acaApprox A pivots 0 = 0 := by simp [acaApprox_def]

@[simp, grind =] theorem acaApprox_succ (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    acaApprox A pivots (k + 1) =
      acaApprox A pivots k + rankOneCross (acaResidual A pivots k) (pivots k).1 (pivots k).2 := by
  rw [acaApprox_def, acaApprox_def, acaResidual_succ, acaStep_def]; abel

/-- `acaApprox A pivots k` depends only on the first `k` pivot pairs. -/
theorem acaApprox_congr (A : Matrix N M K) {pivots₁ pivots₂ : ℕ → N × M} {k : ℕ}
    (h : ∀ l < k, pivots₁ l = pivots₂ l) :
    acaApprox A pivots₁ k = acaApprox A pivots₂ k := by
  rw [acaApprox_def, acaApprox_def, acaResidual_congr A h]

/-- Exact additive decomposition `acaApprox A pivots k + acaResidual A pivots k = A`. -/
theorem acaApprox_add_acaResidual (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    acaApprox A pivots k + acaResidual A pivots k = A := by rw [acaApprox_def, sub_add_cancel]

/-- Telescoping sum representation of `acaApprox` as the sum of the first `k` rank-one
cross updates extracted from the successive residuals. -/
theorem acaApprox_eq_sum_rankOneCross (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    acaApprox A pivots k =
      ∑ l ∈ Finset.range k, rankOneCross (acaResidual A pivots l) (pivots l).1 (pivots l).2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [acaApprox_succ, ih, Finset.sum_range_succ]

/-- **Pivot-row annihilation**: when `R i₀ j₀ ≠ 0`, `acaStep R i₀ j₀` vanishes along row `i₀`. -/
theorem acaStep_pivot_row {R : Matrix N M K} {i₀ : N} {j₀ : M} (hp : R i₀ j₀ ≠ 0) (j : M) :
    acaStep R i₀ j₀ i₀ j = 0 := by
  rw [acaStep_apply, mul_comm (R i₀ j₀), mul_div_cancel_right₀ _ hp, sub_self]

/-- **Pivot-column annihilation**: when `R i₀ j₀ ≠ 0`, `acaStep R i₀ j₀` vanishes along column
`j₀`. -/
theorem acaStep_pivot_col {R : Matrix N M K} {i₀ : N} {j₀ : M} (hp : R i₀ j₀ ≠ 0) (i : N) :
    acaStep R i₀ j₀ i j₀ = 0 := by
  rw [acaStep_apply, mul_div_cancel_right₀ _ hp, sub_self]

/-- Any row `i` already identically zero in `R` remains zero after `acaStep R i₀ j₀`. -/
theorem acaStep_row_eq_zero_of_row_eq_zero {R : Matrix N M K} (i₀ : N) (j₀ : M) {i : N}
    (hrow : ∀ j, R i j = 0) (j : M) : acaStep R i₀ j₀ i j = 0 := by simp [hrow j, hrow j₀]

/-- Any column `j` already identically zero in `R` remains zero after `acaStep R i₀ j₀`. -/
theorem acaStep_col_eq_zero_of_col_eq_zero {R : Matrix N M K} (i₀ : N) (j₀ : M) {j : M}
    (hcol : ∀ i, R i j = 0) (i : N) : acaStep R i₀ j₀ i j = 0 := by simp [hcol i, hcol i₀]

/-- **Simultaneous annihilation of all previously selected pivot rows**: if the first `k` residual
pivots are nonzero, `acaResidual A pivots k` vanishes along every row `(pivots l).1` (`l < k`). -/
theorem acaResidual_row_eq_zero {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l : ℕ} (hl : l < k) (j : M) :
    acaResidual A pivots k (pivots l).1 j = 0 := by
  induction k generalizing j with
  | zero => exact absurd hl (Nat.not_lt_zero l)
  | succ k ih =>
    rw [acaResidual_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
    · exact acaStep_row_eq_zero_of_row_eq_zero _ _
        (fun j' ↦ ih (fun m hm ↦ hp m (Nat.lt_succ_of_lt hm)) hlt j') j
    · exact acaStep_pivot_row (hp l (Nat.lt_succ_self l)) j

/-- **Simultaneous annihilation of all previously selected pivot columns**: if the first `k`
residual pivots are nonzero, `acaResidual A pivots k` vanishes along every column `(pivots l).2`
(`l < k`). -/
theorem acaResidual_col_eq_zero {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l : ℕ} (hl : l < k) (i : N) :
    acaResidual A pivots k i (pivots l).2 = 0 := by
  induction k generalizing i with
  | zero => exact absurd hl (Nat.not_lt_zero l)
  | succ k ih =>
    rw [acaResidual_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hlt | rfl
    · exact acaStep_col_eq_zero_of_col_eq_zero _ _
        (fun i' ↦ ih (fun m hm ↦ hp m (Nat.lt_succ_of_lt hm)) hlt i') i
    · exact acaStep_pivot_col (hp l (Nat.lt_succ_self l)) i

/-- **Exact row interpolation**: if the first `k` residual pivots are nonzero,
`acaApprox A pivots k` agrees with `A` along every selected pivot row `(pivots l).1` for `l < k`. -/
theorem acaApprox_row_eq {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l : ℕ} (hl : l < k) (j : M) :
    acaApprox A pivots k (pivots l).1 j = A (pivots l).1 j := by
  rw [acaApprox_def, Matrix.sub_apply, acaResidual_row_eq_zero hp hl j, sub_zero]

/-- **Exact column interpolation**: if the first `k` residual pivots are nonzero,
`acaApprox A pivots k` agrees with `A` along every selected pivot column `(pivots l).2` for
`l < k`. -/
theorem acaApprox_col_eq {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l : ℕ} (hl : l < k) (i : N) :
    acaApprox A pivots k i (pivots l).2 = A i (pivots l).2 := by
  rw [acaApprox_def, Matrix.sub_apply, acaResidual_col_eq_zero hp hl i, sub_zero]

/-- **Pairwise distinctness of nonzero ACA pivot rows**: no pivot row index is ever selected twice
among the first `k` nonzero residual steps. -/
theorem acaResidual_pivots_nodup_row {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l₁ l₂ : ℕ} (hl₁ : l₁ < l₂) (hl₂ : l₂ < k) :
    (pivots l₁).1 ≠ (pivots l₂).1 := fun heq ↦
  hp l₂ hl₂ (heq ▸ acaResidual_row_eq_zero (fun m hm ↦ hp m (lt_trans hm hl₂)) hl₁ (pivots l₂).2)

/-- **Pairwise distinctness of nonzero ACA pivot columns**: no pivot column index is ever selected
twice among the first `k` nonzero residual steps. -/
theorem acaResidual_pivots_nodup_col {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0)
    {l₁ l₂ : ℕ} (hl₁ : l₁ < l₂) (hl₂ : l₂ < k) :
    (pivots l₁).2 ≠ (pivots l₂).2 := fun heq ↦
  hp l₂ hl₂ (heq ▸ acaResidual_col_eq_zero (fun m hm ↦ hp m (lt_trans hm hl₂)) hl₁ (pivots l₂).1)

end RecursiveCrossDefs

/-- Over any star-ordered field `R`, `rankOneCross A i₀ j₀` agrees with the singleton CUR
skeleton approximation `A.pinvCurApprox (fun _ : Unit ↦ i₀) (fun _ : Unit ↦ j₀)`. -/
theorem rankOneCross_eq_pinvCurApprox {N M R : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] (A : Matrix N M R) (i₀ : N) (j₀ : M) :
    rankOneCross A i₀ j₀ = A.pinvCurApprox (fun _ : Unit ↦ i₀) (fun _ : Unit ↦ j₀) := by
  ext i j; rw [rankOneCross_apply, pinvCurApprox_unique_apply]

section RecursiveCrossRank

variable {N M K : Type*} [Field K] [Fintype M]

/-- Over any field `K`, the `k`-step ACA cross approximation has rank at most `k`. -/
theorem rank_acaApprox_le (A : Matrix N M K) (pivots : ℕ → N × M) (k : ℕ) :
    (acaApprox A pivots k).rank ≤ k := by
  let U : Matrix N (Fin k) K := Matrix.of fun i (l : Fin k) ↦
    (acaResidual A pivots l (pivots l).1 (pivots l).2)⁻¹ * acaResidual A pivots l i (pivots l).2
  let V : Matrix M (Fin k) K := Matrix.of fun j (l : Fin k) ↦ acaResidual A pivots l (pivots l).1 j
  have hUV : acaApprox A pivots k = U * Vᵀ := by
    rw [acaApprox_eq_sum_rankOneCross, mul_transpose_eq_sum_vecMulVec, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ext i j; simp only [U, V, of_apply, rankOneCross_apply, vecMulVec_apply, div_eq_mul_inv]; ring
  exact hUV ▸ rank_mul_transpose_le U V

private lemma eq_zero_of_rank_eq_zero {R : Matrix N M K} (hr : R.rank = 0) : R = 0 := by
  have hbot : LinearMap.range R.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  ext i j; classical
  have hj : R *ᵥ Pi.single j (1 : K) ∈ LinearMap.range R.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot (R := K)] at hj
  simpa [mulVec_single_one] using congr_fun hj i

/-- **Wedderburn rank-one reduction for ACA**: over any field `K` with finite column index type `M`,
subtracting `rankOneCross R i₀ j₀` at a nonzero pivot `R i₀ j₀ ≠ 0` drops the matrix rank by `1`. -/
theorem rank_acaStep_add_one {R : Matrix N M K} {i₀ : N} {j₀ : M} (hp : R i₀ j₀ ≠ 0) :
    (acaStep R i₀ j₀).rank + 1 = R.rank := by
  classical
  let C : Matrix N M K := rankOneCross R i₀ j₀
  let R' : Matrix N M K := acaStep R i₀ j₀
  let u : N → K := fun i ↦ R i j₀
  let coeff : (M → K) → K := fun x ↦ (R i₀ j₀)⁻¹ * ∑ j : M, R i₀ j * x j
  have hC_mulVec : ∀ x : M → K, C *ᵥ x = coeff x • u := fun x ↦ by
    ext i
    simp only [C, u, coeff, mulVec, dotProduct, rankOneCross_apply, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hC_le_R : LinearMap.range C.mulVecLin ≤ LinearMap.range R.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single j₀ (coeff x), ?_⟩
    ext i; rw [mulVecLin_apply, mulVecLin_apply, hC_mulVec, mulVec_single]; simp [u, mul_comm]
  have hu_mem_C : u ∈ LinearMap.range C.mulVecLin := by
    refine ⟨Pi.single j₀ 1, ?_⟩
    rw [mulVecLin_apply, hC_mulVec, show coeff (Pi.single j₀ 1) = 1 by
      simp [coeff, Pi.single_apply, inv_mul_cancel₀ hp], one_smul]
  have hC_range : LinearMap.range C.mulVecLin = K ∙ u := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu_mem_C)
    rintro _ ⟨x, rfl⟩; rw [mulVecLin_apply, hC_mulVec]
    exact Submodule.mem_span_singleton.mpr ⟨coeff x, rfl⟩
  have hC_rank : C.rank = 1 := by
    change Module.finrank K (LinearMap.range C.mulVecLin) = 1
    rw [hC_range]; exact finrank_span_singleton fun h0 ↦ hp (congr_fun h0 i₀)
  have hR'_le_R : LinearMap.range R'.mulVecLin ≤ LinearMap.range R.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [show R'.mulVecLin x = R.mulVecLin x - C.mulVecLin x by simp [R', C, acaStep_def]]
    exact sub_mem ⟨x, rfl⟩ (hC_le_R ⟨x, rfl⟩)
  have hsup : LinearMap.range R'.mulVecLin ⊔ LinearMap.range C.mulVecLin =
      LinearMap.range R.mulVecLin := by
    refine le_antisymm (sup_le hR'_le_R hC_le_R) ?_
    rintro _ ⟨x, rfl⟩
    rw [show R.mulVecLin x = R'.mulVecLin x + C.mulVecLin x by simp [R', C, acaStep_def]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hinf : LinearMap.range R'.mulVecLin ⊓ LinearMap.range C.mulVecLin = ⊥ := by
    refine eq_bot_iff.mpr fun y ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ ?_
    have hy_i₀ : y i₀ = 0 := by
      rw [← hx₁, mulVecLin_apply, mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [show R' i₀ j = 0 from acaStep_pivot_row hp j, zero_mul]
    have hy_u : coeff x₂ • u = y := by simpa only [mulVecLin_apply, hC_mulVec] using hx₂
    have hc0 : coeff x₂ * R i₀ j₀ = 0 := by simpa [u, hy_i₀] using congr_fun hy_u i₀
    rw [← hy_u, (mul_eq_zero.mp hc0).resolve_right hp, zero_smul]
    exact Submodule.zero_mem ⊥
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range R'.mulVecLin) (LinearMap.range C.mulVecLin)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  change Module.finrank K (LinearMap.range R'.mulVecLin) + 1 =
    Module.finrank K (LinearMap.range R.mulVecLin)
  rw [← hC_rank]; exact hdim.symm

/-- **Multi-step Wedderburn rank identity for ACA**: if the first `k` residual pivots are nonzero,
then `(acaResidual A pivots k).rank + k = A.rank`. -/
theorem rank_acaResidual_add {A : Matrix N M K} {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0) :
    (acaResidual A pivots k).rank + k = A.rank := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih fun l hl ↦ hp l (Nat.lt_succ_of_lt hl)
    have hstep := rank_acaStep_add_one (hp k (Nat.lt_succ_self k))
    rw [acaResidual_succ]; omega

/-- **Exact finite termination of ACA**: over any field `K` with nonempty row and finite nonempty
column index types, every `A : Matrix N M K` admits `pivots : ℕ → N × M` with nonzero pivots for
all `l < A.rank` such that `acaResidual A pivots A.rank = 0` and `acaApprox A pivots A.rank = A`. -/
theorem exists_pivots_acaResidual_eq_zero [Nonempty N] [Nonempty M] (A : Matrix N M K) :
    ∃ pivots : ℕ → N × M,
      acaResidual A pivots A.rank = 0 ∧
      acaApprox A pivots A.rank = A ∧
      ∀ l < A.rank, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0 := by
  classical
  let defaultPivot : N × M := (Classical.arbitrary N, Classical.arbitrary M)
  have hex_entry : ∀ R : Matrix N M K, R ≠ 0 → ∃ p : N × M, R p.1 p.2 ≠ 0 := fun R hR ↦ by
    by_contra h; push Not at h; exact hR (ext fun i j ↦ h (i, j))
  let pickPivot : Matrix N M K → N × M := fun R ↦
    if hR : R ≠ 0 then (hex_entry R hR).choose else defaultPivot
  have hpick : ∀ {R : Matrix N M K} (hR : R ≠ 0), R (pickPivot R).1 (pickPivot R).2 ≠ 0 := by
    intro R hR; dsimp only [pickPivot]
    rw [dite_eq_left_of_eq_true (eq_true hR)]; exact (hex_entry R hR).choose_spec
  let state : ℕ → Matrix N M K := Nat.rec A fun _ R ↦ acaStep R (pickPivot R).1 (pickPivot R).2
  let pivots : ℕ → N × M := fun l ↦ pickPivot (state l)
  have hstate : ∀ k, acaResidual A pivots k = state k := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [acaResidual_succ, ih]
  have hrank : ∀ k ≤ A.rank, (state k).rank + k = A.rank := fun k hk ↦ by
    induction k with
    | zero => simp [state]
    | succ k ih =>
      have hk0 : (state k).rank + k = A.rank := ih (Nat.le_of_succ_le hk)
      have hne : state k ≠ 0 := fun hz ↦ by rw [hz, Matrix.rank_zero] at hk0; omega
      have hstep := rank_acaStep_add_one (hpick hne)
      change (acaStep (state k) (pickPivot (state k)).1 (pickPivot (state k)).2).rank + (k + 1) =
        A.rank
      omega
  have hpiv : ∀ l < A.rank, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0 := fun l hl ↦ by
    rw [hstate l]
    have hl_rk := hrank l hl.le
    exact hpick fun hz ↦ by rw [hz, Matrix.rank_zero] at hl_rk; omega
  have hres0 : acaResidual A pivots A.rank = 0 := by
    rw [hstate A.rank]
    exact eq_zero_of_rank_eq_zero (by have h := hrank A.rank le_rfl; omega)
  exact ⟨pivots, hres0, by rw [acaApprox_def, hres0, sub_zero], hpiv⟩

end RecursiveCrossRank

/-! ### 3. Explicit `‖x i - y j‖⁻¹` rank-one cross term and shifted-coordinate residual -/

section InverseDistanceKernel

variable {N M : Type*} {d : ℕ}

/-- Explicit rank-one cross-approximation formula for the inverse-distance kernel matrix
`A i j = ‖x i - y j‖⁻¹` at a pivot `(i₁, j₁)` with `x i₁ ≠ y j₁`:
`rankOneCross A i₁ j₁ i j = ‖x i₁ - y j₁‖ / (‖x i - y j₁‖ * ‖y j - x i₁‖)`. -/
theorem rankOneCross_inv_norm_sub (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) {i₁ : N} {j₁ : M} (h₁₁ : x i₁ ≠ y j₁) (i : N) (j : M) :
    let A : Matrix N M ℝ := Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹
    rankOneCross A i₁ j₁ i j = ‖x i₁ - y j₁‖ / (‖x i - y j₁‖ * ‖y j - x i₁‖) := by
  intro A
  have hd₁₁ : ‖x i₁ - y j₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h₁₁)
  rw [rankOneCross_apply]; simp only [A, of_apply]
  rw [div_eq_iff (inv_ne_zero hd₁₁), norm_sub_rev (y j) (x i₁), div_mul_eq_mul_div,
    mul_inv_cancel₀ hd₁₁, one_div, mul_inv]

/-- Explicit difference formula for the first ACA residual of `A i j = ‖x i - y j‖⁻¹` at a pivot
`(i₁, j₁)` with `x i₁ ≠ y j₁`. -/
theorem acaStep_inv_norm_sub_eq_sub (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) {i₁ : N} {j₁ : M} (h₁₁ : x i₁ ≠ y j₁) (i : N) (j : M) :
    let A : Matrix N M ℝ := Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹
    acaStep A i₁ j₁ i j =
      ‖x i - y j‖⁻¹ - ‖x i₁ - y j₁‖ / (‖x i - y j₁‖ * ‖y j - x i₁‖) := by
  intro A; rw [acaStep_def, Matrix.sub_apply, rankOneCross_inv_norm_sub x y h₁₁ i j]; rfl

/-- **Shifted-coordinate first ACA residual formula** for `A i j = ‖x i - y j‖⁻¹` in terms of
`d₁₁ = x i₁ - y j₁`, `dx = x i - x i₁`, and `dy = y j - y j₁` when `x i₁ ≠ y j₁`, `x i ≠ y j₁`,
`x i₁ ≠ y j`, and `x i ≠ y j`. -/
theorem acaStep_inv_norm_sub_shifted (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) {i₁ i : N} {j₁ j : M}
    (h₁₁ : x i₁ ≠ y j₁) (hi₁ : x i ≠ y j₁) (hj₁ : x i₁ ≠ y j) (hij : x i ≠ y j) :
    let A : Matrix N M ℝ := Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹
    let d₁₁ : EuclideanSpace ℝ (Fin d) := x i₁ - y j₁
    let dx : EuclideanSpace ℝ (Fin d) := x i - x i₁
    let dy : EuclideanSpace ℝ (Fin d) := y j - y j₁
    acaStep A i₁ j₁ i j =
      (‖d₁₁ + dx‖ * ‖d₁₁ - dy‖ - ‖d₁₁ + dx - dy‖ * ‖d₁₁‖) /
        (‖d₁₁ + dx - dy‖ * ‖d₁₁ + dx‖ * ‖d₁₁ - dy‖) := by
  intro A d₁₁ dx dy
  rw [acaStep_inv_norm_sub_eq_sub x y h₁₁ i j]
  have hd_add : d₁₁ + dx = x i - y j₁ := by simp only [d₁₁, dx]; abel
  have hd_sub : d₁₁ - dy = x i₁ - y j := by simp only [d₁₁, dy]; abel
  have hd_both : d₁₁ + dx - dy = x i - y j := by simp only [d₁₁, dx, dy]; abel
  rw [hd_both, hd_add, hd_sub, norm_sub_rev (y j) (x i₁)]
  have h1 : ‖x i - y j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
  have h2 : ‖x i - y j₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi₁)
  have h3 : ‖x i₁ - y j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hj₁)
  field_simp [h1, h2, h3]; rfl

/-- Pivot-row vanishing of the inverse-distance ACA residual when `x i₁ ≠ y j₁`. -/
theorem acaStep_inv_norm_sub_pivot_row (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) {i₁ : N} {j₁ : M} (h₁₁ : x i₁ ≠ y j₁) (j : M) :
    acaStep (Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹) i₁ j₁ i₁ j = 0 :=
  acaStep_pivot_row (R := Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹) (by simp [sub_ne_zero.mpr h₁₁]) j

/-- Pivot-column vanishing of the inverse-distance ACA residual when `x i₁ ≠ y j₁`. -/
theorem acaStep_inv_norm_sub_pivot_col (x : N → EuclideanSpace ℝ (Fin d))
    (y : M → EuclideanSpace ℝ (Fin d)) {i₁ : N} {j₁ : M} (h₁₁ : x i₁ ≠ y j₁) (i : N) :
    acaStep (Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹) i₁ j₁ i j₁ = 0 :=
  acaStep_pivot_col (R := Matrix.of fun i' j' ↦ ‖x i' - y j'‖⁻¹) (by simp [sub_ne_zero.mpr h₁₁]) i

end InverseDistanceKernel

/-! ### 4. Scaled skeleton vectors, iterative subtraction, Bebendorf norm, and classical ACA -/

section SkeletonFactors

/-- **Scaled ACA column skeleton vector** `(Real.sign p / Real.sqrt |p|) • uTilde`. -/
noncomputable def acaSkeletonCol {N : Type*} (p : ℝ) (uTilde : N → ℝ) : N → ℝ :=
  (Real.sign p / Real.sqrt |p|) • uTilde

/-- Definitional expansion of `acaSkeletonCol`. -/
theorem acaSkeletonCol_def {N : Type*} (p : ℝ) (uTilde : N → ℝ) :
    acaSkeletonCol p uTilde = (Real.sign p / Real.sqrt |p|) • uTilde := rfl

@[simp, grind =] theorem acaSkeletonCol_apply {N : Type*} (p : ℝ) (uTilde : N → ℝ) (i : N) :
    acaSkeletonCol p uTilde i = (Real.sign p / Real.sqrt |p|) * uTilde i := rfl

@[simp, grind =] theorem acaSkeletonCol_zero_pivot {N : Type*} (uTilde : N → ℝ) :
    acaSkeletonCol 0 uTilde = 0 := by ext i; simp

@[simp, grind =] theorem acaSkeletonCol_zero_vec {N : Type*} (p : ℝ) :
    acaSkeletonCol p (0 : N → ℝ) = 0 := by ext i; simp

/-- **Scaled ACA row skeleton vector** `(1 / Real.sqrt |p|) • vTilde`. -/
noncomputable def acaSkeletonRow {M : Type*} (p : ℝ) (vTilde : M → ℝ) : M → ℝ :=
  (1 / Real.sqrt |p|) • vTilde

/-- Definitional expansion of `acaSkeletonRow`. -/
theorem acaSkeletonRow_def {M : Type*} (p : ℝ) (vTilde : M → ℝ) :
    acaSkeletonRow p vTilde = (1 / Real.sqrt |p|) • vTilde := rfl

@[simp, grind =] theorem acaSkeletonRow_apply {M : Type*} (p : ℝ) (vTilde : M → ℝ) (j : M) :
    acaSkeletonRow p vTilde j = (1 / Real.sqrt |p|) * vTilde j := rfl

@[simp, grind =] theorem acaSkeletonRow_zero_pivot {M : Type*} (vTilde : M → ℝ) :
    acaSkeletonRow 0 vTilde = 0 := by ext j; simp

@[simp, grind =] theorem acaSkeletonRow_zero_vec {M : Type*} (p : ℝ) :
    acaSkeletonRow p (0 : M → ℝ) = 0 := by ext j; simp

/-- **Outer-product identity for scaled ACA skeleton vectors**: for any nonzero pivot `p ≠ 0`,
`vecMulVec (acaSkeletonCol p uTilde) (acaSkeletonRow p vTilde) = p⁻¹ • vecMulVec uTilde vTilde`. -/
theorem vecMulVec_acaSkeletonCol_acaSkeletonRow {N M : Type*} {p : ℝ} (hp : p ≠ 0)
    (uTilde : N → ℝ) (vTilde : M → ℝ) :
    vecMulVec (acaSkeletonCol p uTilde) (acaSkeletonRow p vTilde) =
      p⁻¹ • vecMulVec uTilde vTilde := by
  have hsign_div : Real.sign p / |p| = p⁻¹ := by
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_div_neg_eq, one_div]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos, one_div]
  ext i j
  simp only [vecMulVec_apply, acaSkeletonCol_apply, acaSkeletonRow_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc
    (Real.sign p / Real.sqrt |p| * uTilde i) * (1 / Real.sqrt |p| * vTilde j)
      = (Real.sign p / (Real.sqrt |p| * Real.sqrt |p|)) * (uTilde i * vTilde j) := by ring
    _ = (Real.sign p / |p|) * (uTilde i * vTilde j) := by rw [Real.mul_self_sqrt (abs_nonneg p)]
    _ = p⁻¹ * (uTilde i * vTilde j) := by rw [hsign_div]

/-- Assembled `N × k` **column skeleton factor** `U` from the first `k` ACA residuals. -/
noncomputable def acaSkeletonU {N M : Type*} (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) :
    Matrix N (Fin k) ℝ :=
  Matrix.of fun i (l : Fin k) ↦
    acaSkeletonCol (acaResidual A pivots l (pivots l).1 (pivots l).2)
      (fun i' ↦ acaResidual A pivots l i' (pivots l).2) i

/-- Definitional expansion of `acaSkeletonU`. -/
theorem acaSkeletonU_def {N M : Type*} (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) :
    acaSkeletonU A pivots k = Matrix.of fun i (l : Fin k) ↦
      acaSkeletonCol (acaResidual A pivots l (pivots l).1 (pivots l).2)
        (fun i' ↦ acaResidual A pivots l i' (pivots l).2) i := rfl

@[simp, grind =] theorem acaSkeletonU_apply {N M : Type*}
    (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) (i : N) (l : Fin k) :
    acaSkeletonU A pivots k i l =
      acaSkeletonCol (acaResidual A pivots l (pivots l).1 (pivots l).2)
        (fun i' ↦ acaResidual A pivots l i' (pivots l).2) i := rfl

/-- Assembled `M × k` **row skeleton factor** `V` from the first `k` ACA residuals. -/
noncomputable def acaSkeletonV {N M : Type*} (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) :
    Matrix M (Fin k) ℝ :=
  Matrix.of fun j (l : Fin k) ↦
    acaSkeletonRow (acaResidual A pivots l (pivots l).1 (pivots l).2)
      (fun j' ↦ acaResidual A pivots l (pivots l).1 j') j

/-- Definitional expansion of `acaSkeletonV`. -/
theorem acaSkeletonV_def {N M : Type*} (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) :
    acaSkeletonV A pivots k = Matrix.of fun j (l : Fin k) ↦
      acaSkeletonRow (acaResidual A pivots l (pivots l).1 (pivots l).2)
        (fun j' ↦ acaResidual A pivots l (pivots l).1 j') j := rfl

@[simp, grind =] theorem acaSkeletonV_apply {N M : Type*}
    (A : Matrix N M ℝ) (pivots : ℕ → N × M) (k : ℕ) (j : M) (l : Fin k) :
    acaSkeletonV A pivots k j l =
      acaSkeletonRow (acaResidual A pivots l (pivots l).1 (pivots l).2)
        (fun j' ↦ acaResidual A pivots l (pivots l).1 j') j := rfl

/-- **Skeleton outer-product reconstruction**: if the first `k` residual pivots are nonzero,
`acaSkeletonU A pivots k * (acaSkeletonV A pivots k)ᵀ = acaApprox A pivots k`. -/
theorem acaApprox_eq_mul_transpose_skeleton {N M : Type*} (A : Matrix N M ℝ)
    {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0) :
    acaSkeletonU A pivots k * (acaSkeletonV A pivots k)ᵀ = acaApprox A pivots k := by
  rw [mul_transpose_eq_sum_vecMulVec, acaApprox_eq_sum_rankOneCross, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [acaSkeletonU_apply, acaSkeletonV_apply]
  exact vecMulVec_acaSkeletonCol_acaSkeletonRow (hp l l.isLt) _ _

/-- **Iterative column subtraction equivalence**: when the first `k` residual pivots are nonzero,
column `j₀` of `acaResidual A pivots k` equals `A · j₀` minus the `k` accumulated skeleton terms. -/
theorem acaResidual_col_eq_sub_sum_skeleton {N M : Type*} (A : Matrix N M ℝ)
    {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0) (i : N) (j₀ : M) :
    A i j₀ - ∑ l : Fin k, acaSkeletonV A pivots k j₀ l * acaSkeletonU A pivots k i l =
      acaResidual A pivots k i j₀ := by
  have hUV := congr_fun (congr_fun (acaApprox_eq_mul_transpose_skeleton A hp) i) j₀
  rw [Matrix.mul_apply] at hUV
  have hcomm : (∑ l : Fin k, acaSkeletonV A pivots k j₀ l * acaSkeletonU A pivots k i l) =
      ∑ l : Fin k, acaSkeletonU A pivots k i l * (acaSkeletonV A pivots k)ᵀ l j₀ :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, hUV, acaApprox_def, Matrix.sub_apply, sub_sub_cancel]

/-- **Iterative row subtraction equivalence**: when the first `k` residual pivots are nonzero, row
`i₀` of `acaResidual A pivots k` equals `A i₀ ·` minus the `k` accumulated skeleton terms. -/
theorem acaResidual_row_eq_sub_sum_skeleton {N M : Type*} (A : Matrix N M ℝ)
    {pivots : ℕ → N × M} {k : ℕ}
    (hp : ∀ l < k, acaResidual A pivots l (pivots l).1 (pivots l).2 ≠ 0) (i₀ : N) (j : M) :
    A i₀ j - ∑ l : Fin k, acaSkeletonU A pivots k i₀ l * acaSkeletonV A pivots k j l =
      acaResidual A pivots k i₀ j := by
  have hUV := congr_fun (congr_fun (acaApprox_eq_mul_transpose_skeleton A hp) i₀) j
  rw [Matrix.mul_apply] at hUV
  change A i₀ j - ∑ l : Fin k, acaSkeletonU A pivots k i₀ l * (acaSkeletonV A pivots k)ᵀ l j = _
  rw [hUV, acaApprox_def, Matrix.sub_apply, sub_sub_cancel]

/-- Every finite real matrix `A : Matrix N M ℝ` admits an exact ACA skeleton factorization
`U * Vᵀ = A` of inner dimension `k ≤ min (Fintype.card N) (Fintype.card M)`. -/
theorem exists_aca_skeleton_eq_self {N M : Type*} [Fintype N] [Fintype M] (A : Matrix N M ℝ) :
    ∃ k ≤ min (Fintype.card N) (Fintype.card M),
      ∃ (U : Matrix N (Fin k) ℝ) (V : Matrix M (Fin k) ℝ), U * Vᵀ = A := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨0, Nat.zero_le _, 0, 0, by ext i; exact isEmptyElim i⟩
  · rcases isEmpty_or_nonempty M with hM | hM
    · exact ⟨0, Nat.zero_le _, 0, 0, by ext _ j; exact isEmptyElim j⟩
    · obtain ⟨pivots, _, happrox, hpiv⟩ := exists_pivots_acaResidual_eq_zero A
      refine ⟨A.rank, le_min A.rank_le_card_height A.rank_le_card_width,
        acaSkeletonU A pivots A.rank, acaSkeletonV A pivots A.rank, ?_⟩
      rw [acaApprox_eq_mul_transpose_skeleton A hpiv, happrox]

open scoped Matrix.Norms.Frobenius in
/-- **Unconditional ACA low-rank Frobenius approximation**: for every finite real matrix
`A : Matrix N M ℝ` and tolerance `0 ≤ ε`, there exist `k ≤ min (Fintype.card N) (Fintype.card M)`
and factors `U : Matrix N (Fin k) ℝ`, `V : Matrix M (Fin k) ℝ` such that
`‖A - U * Vᵀ‖_F ≤ ε * ‖A‖_F`. -/
theorem exists_aca_frobenius_error_le {N M : Type*} [Fintype N] [Fintype M]
    (A : Matrix N M ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ k ≤ min (Fintype.card N) (Fintype.card M),
      ∃ (U : Matrix N (Fin k) ℝ) (V : Matrix M (Fin k) ℝ), ‖A - U * Vᵀ‖ ≤ ε * ‖A‖ := by
  obtain ⟨k, hk, U, V, hUV⟩ := exists_aca_skeleton_eq_self A
  exact ⟨k, hk, U, V, by rw [hUV, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg A)⟩

end SkeletonFactors

section BebendorfNorm

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {N M : Type*} [Fintype N] [Fintype M]

private lemma frobenius_real_inner_vecMulVec (u₁ u₂ : N → ℝ) (v₁ v₂ : M → ℝ) :
    ⟪vecMulVec u₁ v₁, vecMulVec u₂ v₂⟫_ℝ = (u₂ ⬝ᵥ u₁) * (v₁ ⬝ᵥ v₂) := by
  rw [frobenius_real_inner_eq_sum_mul]; simp only [dotProduct, vecMulVec_apply]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Frobenius norm of a real outer product**: `‖vecMulVec u v‖_F` equals the product of the
Euclidean `ℓ²` norms `‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem frobenius_norm_vecMulVec (u : N → ℝ) (v : M → ℝ) :
    ‖vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_vecMulVec, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- **Bebendorf's recursive squared Frobenius norm identity** for sums of outer products. -/
theorem frobenius_norm_sum_vecMulVec_succ_sq {k : ℕ}
    (u : Fin (k + 1) → N → ℝ) (v : Fin (k + 1) → M → ℝ) :
    ‖∑ l : Fin (k + 1), vecMulVec (u l) (v l)‖ ^ 2 =
      ‖∑ l : Fin k, vecMulVec (u l.castSucc) (v l.castSucc)‖ ^ 2 +
        2 * ∑ l : Fin k, (u (Fin.last k) ⬝ᵥ u l.castSucc) * (v l.castSucc ⬝ᵥ v (Fin.last k)) +
        ‖WithLp.toLp 2 (u (Fin.last k))‖ ^ 2 * ‖WithLp.toLp 2 (v (Fin.last k))‖ ^ 2 := by
  rw [Fin.sum_univ_castSucc, norm_add_sq_real, sum_inner, frobenius_norm_vecMulVec, mul_pow]
  congr 2; congr 1
  exact Finset.sum_congr rfl fun l _ ↦
    frobenius_real_inner_vecMulVec (u l.castSucc) (u (Fin.last k)) (v l.castSucc) (v (Fin.last k))

/-- **Bebendorf's recursive Frobenius norm formula**: square-root form of
`frobenius_norm_sum_vecMulVec_succ_sq`. -/
theorem frobenius_norm_sum_vecMulVec_succ {k : ℕ}
    (u : Fin (k + 1) → N → ℝ) (v : Fin (k + 1) → M → ℝ) :
    ‖∑ l : Fin (k + 1), vecMulVec (u l) (v l)‖ =
      Real.sqrt (‖∑ l : Fin k, vecMulVec (u l.castSucc) (v l.castSucc)‖ ^ 2 +
        2 * ∑ l : Fin k, (u (Fin.last k) ⬝ᵥ u l.castSucc) * (v l.castSucc ⬝ᵥ v (Fin.last k)) +
        ‖WithLp.toLp 2 (u (Fin.last k))‖ ^ 2 * ‖WithLp.toLp 2 (v (Fin.last k))‖ ^ 2) := by
  rw [← frobenius_norm_sum_vecMulVec_succ_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Bebendorf's `O(k(n + m))` recursive accumulator** for the squared Frobenius norm of
`∑_{l < k} vecMulVec (u l) (v l)`, computed purely from vector dot products and `ℓ²` norms. -/
noncomputable def bebendorfNormSq (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun k acc ↦
    acc + 2 * ∑ l ∈ Finset.range k, (u k ⬝ᵥ u l) * (v l ⬝ᵥ v k) +
      ‖WithLp.toLp 2 (u k)‖ ^ 2 * ‖WithLp.toLp 2 (v k)‖ ^ 2

/-- Definitional recursion formula for `bebendorfNormSq`. -/
theorem bebendorfNormSq_def (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) :
    bebendorfNormSq u v = Nat.rec 0 fun k acc ↦
      acc + 2 * ∑ l ∈ Finset.range k, (u k ⬝ᵥ u l) * (v l ⬝ᵥ v k) +
        ‖WithLp.toLp 2 (u k)‖ ^ 2 * ‖WithLp.toLp 2 (v k)‖ ^ 2 := rfl

@[simp, grind =] theorem bebendorfNormSq_zero (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) :
    bebendorfNormSq u v 0 = 0 := rfl

@[simp, grind =] theorem bebendorfNormSq_succ (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) (k : ℕ) :
    bebendorfNormSq u v (k + 1) =
      bebendorfNormSq u v k + 2 * ∑ l ∈ Finset.range k, (u k ⬝ᵥ u l) * (v l ⬝ᵥ v k) +
        ‖WithLp.toLp 2 (u k)‖ ^ 2 * ‖WithLp.toLp 2 (v k)‖ ^ 2 := rfl

/-- **Exactness of `bebendorfNormSq`**: `bebendorfNormSq u v k` equals the squared Frobenius
norm `‖∑ l : Fin k, vecMulVec (u l) (v l)‖_F^2`. -/
theorem bebendorfNormSq_eq_frobenius_norm_sq (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) (k : ℕ) :
    bebendorfNormSq u v k = ‖∑ l : Fin k, vecMulVec (u l) (v l)‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [bebendorfNormSq_succ, ih,
      frobenius_norm_sum_vecMulVec_succ_sq (fun l ↦ u l) (fun l ↦ v l)]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (u k ⬝ᵥ u l) * (v l ⬝ᵥ v k))]

/-- Nonnegativity of `bebendorfNormSq`. -/
theorem bebendorfNormSq_nonneg (u : ℕ → N → ℝ) (v : ℕ → M → ℝ) (k : ℕ) :
    0 ≤ bebendorfNormSq u v k := by rw [bebendorfNormSq_eq_frobenius_norm_sq]; exact sq_nonneg _

end BebendorfNorm

end Papers.arxiv_2502_03886
