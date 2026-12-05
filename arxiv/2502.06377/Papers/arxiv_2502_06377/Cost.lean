module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann Paterson, Jennifer Pestana, Victorita
   Dolean, "An Iterative Block Matrix Inversion (IBMI) Algorithm for Symmetric Positive Definite
   Matrices with Applications to Covariance Matrices", arXiv:2502.06377,
   https://arxiv.org/abs/2502.06377, DOI: https://doi.org/10.1137/25m1732076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Cost Analysis of the IBMI Algorithm (`arXiv:2502.06377`, Section 4)

This module formalizes the leading-order floating-point operation (flop) counts and complexity
comparisons for one sweep of the multi-block overlapping Iterative Block Matrix Inversion (IBMI)
algorithm on a matrix of dimension `K * m` partitioned into `K` overlapping index blocks with
half-overlap `h`.

## Main declarations

- `matVecFlops`, `gemmAddFlops`: leading-order Golub--Van Loan flop counts `2 * q * s` for
  matrix-vector multiplication and `2 * q * s * t` for matrix-matrix multiply-add `A * B + C`.
- `choleskyInvFlops`, `choleskyInvFlops_eq`: leading-order flop count
  `(1 / 3) * n ^ 3 + 2 * n ^ 3 = (7 / 3) * n ^ 3` for direct matrix inversion via Cholesky
  factorization and triangular forward/back substitution sweeps.
- `ibmiStepFlops`, `ibmiStepFlops_eq`: leading-order flop count for one block-inversion update
  with block size `nI` and complement size `nC`, simplifying identically to
  `(1 / 3) * nI ^ 3 + 2 * nI * (nI + nC) ^ 2`.
- `ibmiEndBlockFlops`, `ibmiEndBlockFlops_eq`: end-block (`k ∈ {1, K}`) update flop count for
  `nI = m + h` and `nC = (K - 1) * m - h`, yielding
  `(1 / 3) * (m + h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + h)`.
- `ibmiInteriorBlockFlops`, `ibmiInteriorBlockFlops_eq`: interior-block (`2 ≤ k ≤ K - 1`) update
  flop count for `nI = m + 2 * h` and `nC = (K - 1) * m - 2 * h`, yielding
  `(1 / 3) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h)`.
- `ibmiMultiBlockSweepFlops`, `ibmiMultiBlockSweepFlops_eq`,
  `ibmiMultiBlockSweepFlops_zero_overlap`: total flop count for one `K`-block overlapping sweep
  and its non-overlapping (`h = 0`) simplification `((1 / 3) + 2 * K ^ 2) * K * m ^ 3`.
- `choleskyInvFlops_sub_ibmiMultiBlockSweepFlops_zero_overlap`,
  `ibmiMultiBlockSweepFlops_zero_overlap_lt_choleskyInvFlops`,
  `choleskyInvFlops_lt_mul_ibmiMultiBlockSweepFlops_zero_overlap`,
  `ibmiMultiBlockSweepFlops_four_twenty_one_lt_choleskyInvFlops`: exact comparison against direct
  Cholesky inversion (one non-overlapping sweep is strictly faster for all `2 ≤ K`, `1 ≤ m`; two
  or more sweeps exceed direct Cholesky cost; concrete overlapping witness `K = 4, m = 20, h = 1`).
- `exists_ibmiInteriorBlock_typo_ne`: concrete witness separating the printed intermediate term
  on line 723 from the exact interior-block complement size `(K - 1) * m - 2 * h`.

## Source correspondence

Corresponds to `Revised_IBMI_Paper.tex`, Section 4
(`\label{sec:cost}`, lines 670--758):
- Golub--Van Loan primitive costs (line 672): `matVecFlops`, `gemmAddFlops`.
- Direct Cholesky inversion cost (lines 690, 693, 757): `choleskyInvFlops`, `choleskyInvFlops_eq`.
- Single IBMI step cost (lines 693--710): `ibmiStepFlops`, `ibmiStepFlops_eq`.
- Section 4.1 (`k = 1` or `k = K`, lines 686--713): `ibmiEndBlockFlops`, `ibmiEndBlockFlops_eq`.
- Section 4.2 (`k = 2, ..., K - 1`, lines 716--732): `ibmiInteriorBlockFlops`,
  `ibmiInteriorBlockFlops_eq`.
- Multi-block sweep cost and non-overlapping specialization (lines 733--752):
  `ibmiMultiBlockSweepFlops`, `ibmiMultiBlockSweepFlops_eq`,
  `ibmiMultiBlockSweepFlops_zero_overlap`.
- Comparison with direct Cholesky inversion (line 757):
  `ibmiMultiBlockSweepFlops_zero_overlap_lt_choleskyInvFlops`,
  `choleskyInvFlops_lt_mul_ibmiMultiBlockSweepFlops_zero_overlap`.

## Formalization Notes

Formalization note (Section 4.2, lines 723 and 730): the intermediate display equations contain
typographical slips (`(K - 1) * m - h` instead of `(K - 1) * m - 2 * h` on line 723, and the
square exponent written outside `\mathcal{O}(...)` on line 730); the resulting cost expression on
line 731 is exact for `|I_k| = m + 2 * h` and `|I_k^c| = (K - 1) * m - 2 * h`.
-/

public section

namespace Papers.arxiv_2502_06377

/-! ### Primitive BLAS and Cholesky inversion flop counts -/

section Primitives

/-- Leading-order flop count `2 * q * s` for multiplying a `q × s` matrix by an `s`-vector. -/
def matVecFlops (q s : ℕ) : ℚ :=
  2 * q * s

/-- Definitional equation for `matVecFlops`. -/
theorem matVecFlops_def (q s : ℕ) : matVecFlops q s = 2 * q * s := by rfl

/-- Multiplying a zero-row matrix by a vector costs `0` flops. -/
@[simp, grind =]
theorem matVecFlops_zero_left (s : ℕ) : matVecFlops 0 s = 0 := by
  simp [matVecFlops_def]

/-- Multiplying by a zero-length vector costs `0` flops. -/
@[simp, grind =]
theorem matVecFlops_zero_right (q : ℕ) : matVecFlops q 0 = 0 := by
  simp [matVecFlops_def]

/-- Matrix-vector multiplication flop counts are nonnegative. -/
theorem matVecFlops_nonneg (q s : ℕ) : 0 ≤ matVecFlops q s := by
  rw [matVecFlops_def]
  positivity

/-- Leading-order flop count `2 * q * s * t` for computing `A * B + C` with `A` of size `q × s`,
`B` of size `s × t`, and `C` of size `q × t`. -/
def gemmAddFlops (q s t : ℕ) : ℚ :=
  2 * q * s * t

/-- Definitional equation for `gemmAddFlops`. -/
theorem gemmAddFlops_def (q s t : ℕ) : gemmAddFlops q s t = 2 * q * s * t := by rfl

/-- Matrix multiply-add with `0` rows costs `0` flops. -/
@[simp, grind =]
theorem gemmAddFlops_zero_left (s t : ℕ) : gemmAddFlops 0 s t = 0 := by
  simp [gemmAddFlops_def]

/-- Matrix multiply-add across inner dimension `0` costs `0` flops. -/
@[simp, grind =]
theorem gemmAddFlops_zero_mid (q t : ℕ) : gemmAddFlops q 0 t = 0 := by
  simp [gemmAddFlops_def]

/-- Matrix multiply-add with `0` columns costs `0` flops. -/
@[simp, grind =]
theorem gemmAddFlops_zero_right (q s : ℕ) : gemmAddFlops q s 0 = 0 := by
  simp [gemmAddFlops_def]

/-- Specializing `gemmAddFlops` to one column (`t = 1`) recovers `matVecFlops`. -/
theorem gemmAddFlops_one_right (q s : ℕ) : gemmAddFlops q s 1 = matVecFlops q s := by
  rw [gemmAddFlops_def, matVecFlops_def]
  simp

/-- Matrix multiply-add flop counts are nonnegative. -/
theorem gemmAddFlops_nonneg (q s t : ℕ) : 0 ≤ gemmAddFlops q s t := by
  rw [gemmAddFlops_def]
  positivity

/-- Leading-order flop count `(1 / 3) * n ^ 3 + 2 * n ^ 3` for inverting an `n × n` SPD matrix
via Cholesky factorization followed by `n` forward/backward triangular solves. -/
def choleskyInvFlops (n : ℕ) : ℚ :=
  (1 / 3 : ℚ) * n ^ 3 + 2 * n ^ 3

/-- Definitional equation for `choleskyInvFlops`. -/
theorem choleskyInvFlops_def (n : ℕ) :
    choleskyInvFlops n = (1 / 3 : ℚ) * n ^ 3 + 2 * n ^ 3 := by rfl

/-- Direct Cholesky inversion of a `0 × 0` matrix costs `0` flops. -/
@[simp, grind =]
theorem choleskyInvFlops_zero : choleskyInvFlops 0 = 0 := by
  simp [choleskyInvFlops_def]

/-- Closed form `choleskyInvFlops n = (7 / 3) * n ^ 3`. -/
theorem choleskyInvFlops_eq (n : ℕ) : choleskyInvFlops n = (7 / 3 : ℚ) * n ^ 3 := by
  rw [choleskyInvFlops_def]
  ring

/-- Cholesky inversion flop counts are nonnegative. -/
theorem choleskyInvFlops_nonneg (n : ℕ) : 0 ≤ choleskyInvFlops n := by
  rw [choleskyInvFlops_eq]
  positivity

end Primitives

/-! ### Single IBMI update, end blocks, and interior blocks -/

section SingleUpdate

/-- Leading-order flop count for one IBMI block update with active block size `nI` and
complementary block size `nC`: inverting the `nI × nI` block by Cholesky, forming
`A_I⁻¹ * A_{I, I^c}`, multiplying by the approximate Schur complement inverse on `I^c`, and
updating the `(I, I)` block. -/
def ibmiStepFlops (nI nC : ℕ) : ℚ :=
  choleskyInvFlops nI + gemmAddFlops nI nI nC + gemmAddFlops nI nC nC + gemmAddFlops nI nC nI

/-- Definitional equation for `ibmiStepFlops`. -/
theorem ibmiStepFlops_def (nI nC : ℕ) :
    ibmiStepFlops nI nC =
      choleskyInvFlops nI + gemmAddFlops nI nI nC + gemmAddFlops nI nC nC +
        gemmAddFlops nI nC nI := by rfl

/-- An empty active block (`nI = 0`) performs `0` flops. -/
@[simp, grind =]
theorem ibmiStepFlops_zero_left (nC : ℕ) : ibmiStepFlops 0 nC = 0 := by
  simp [ibmiStepFlops_def]

/-- Exact algebraic simplification of `ibmiStepFlops`:
`ibmiStepFlops nI nC = (1 / 3) * nI ^ 3 + 2 * nI * (nI + nC) ^ 2`. -/
theorem ibmiStepFlops_eq (nI nC : ℕ) :
    ibmiStepFlops nI nC = (1 / 3 : ℚ) * nI ^ 3 + 2 * nI * (nI + nC) ^ 2 := by
  rw [ibmiStepFlops_def, choleskyInvFlops_def, gemmAddFlops_def, gemmAddFlops_def,
    gemmAddFlops_def]
  ring

/-- Single-step IBMI flop counts are nonnegative. -/
theorem ibmiStepFlops_nonneg (nI nC : ℕ) : 0 ≤ ibmiStepFlops nI nC := by
  rw [ibmiStepFlops_eq]
  positivity

/-- Leading-order flop count for updating an end block (`k = 1` or `k = K`) of size `m + h` in a
`K`-block overlapping partition of a `K * m`-dimensional matrix with overlap `h`. -/
def ibmiEndBlockFlops (K m h : ℕ) : ℚ :=
  ibmiStepFlops (m + h) ((K - 1) * m - h)

/-- Definitional equation for `ibmiEndBlockFlops`. -/
theorem ibmiEndBlockFlops_def (K m h : ℕ) :
    ibmiEndBlockFlops K m h = ibmiStepFlops (m + h) ((K - 1) * m - h) := by rfl

/-- End-block flop formula for `1 ≤ K` and `h ≤ (K - 1) * m` (guarding natural subtraction):
`ibmiEndBlockFlops K m h = (1 / 3) * (m + h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + h)`. -/
theorem ibmiEndBlockFlops_eq {K m h : ℕ} (hK : 1 ≤ K) (hh : h ≤ (K - 1) * m) :
    ibmiEndBlockFlops K m h =
      (1 / 3 : ℚ) * (m + h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + h) := by
  rw [ibmiEndBlockFlops_def, ibmiStepFlops_eq]
  have hdim_nat : (m + h) + ((K - 1) * m - h) = K * m := by
    have hK1 : (K - 1) * m + m = K * m := by
      calc (K - 1) * m + m = (K - 1 + 1) * m := by ring
        _ = K * m := by rw [Nat.sub_add_cancel hK]
    omega
  have hdim_rat :
      ((m + h : ℕ) : ℚ) + (((K - 1) * m - h : ℕ) : ℚ) = (K : ℚ) * (m : ℚ) := by
    exact_mod_cast hdim_nat
  push_cast
  rw [show (m : ℚ) + (h : ℚ) + (((K - 1) * m - h : ℕ) : ℚ) = (K : ℚ) * (m : ℚ) by
    simpa [Nat.cast_add] using hdim_rat]
  ring

/-- Leading-order flop count for updating an interior block (`2 ≤ k ≤ K - 1`) of size `m + 2 * h`
in a `K`-block overlapping partition of a `K * m`-dimensional matrix with overlap `h`. -/
def ibmiInteriorBlockFlops (K m h : ℕ) : ℚ :=
  ibmiStepFlops (m + 2 * h) ((K - 1) * m - 2 * h)

/-- Definitional equation for `ibmiInteriorBlockFlops`. -/
theorem ibmiInteriorBlockFlops_def (K m h : ℕ) :
    ibmiInteriorBlockFlops K m h = ibmiStepFlops (m + 2 * h) ((K - 1) * m - 2 * h) := by rfl

/-- Interior-block flop formula for `1 ≤ K` and `2 * h ≤ (K - 1) * m` (guarding natural
subtraction):
`ibmiInteriorBlockFlops K m h = (1 / 3) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h)`. -/
theorem ibmiInteriorBlockFlops_eq {K m h : ℕ} (hK : 1 ≤ K) (hh : 2 * h ≤ (K - 1) * m) :
    ibmiInteriorBlockFlops K m h =
      (1 / 3 : ℚ) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h) := by
  rw [ibmiInteriorBlockFlops_def, ibmiStepFlops_eq]
  have hdim_nat : (m + 2 * h) + ((K - 1) * m - 2 * h) = K * m := by
    have hK1 : (K - 1) * m + m = K * m := by
      calc (K - 1) * m + m = (K - 1 + 1) * m := by ring
        _ = K * m := by rw [Nat.sub_add_cancel hK]
    omega
  have hdim_rat :
      ((m + 2 * h : ℕ) : ℚ) + (((K - 1) * m - 2 * h : ℕ) : ℚ) = (K : ℚ) * (m : ℚ) := by
    exact_mod_cast hdim_nat
  push_cast
  rw [show (m : ℚ) + 2 * (h : ℚ) + (((K - 1) * m - 2 * h : ℕ) : ℚ) = (K : ℚ) * (m : ℚ) by
    simpa [Nat.cast_add, Nat.cast_mul] using hdim_rat]
  ring

end SingleUpdate

/-! ### Full multi-block sweep and direct Cholesky comparison -/

section MultiBlockSweep

/-- Total leading-order flop count for one complete sweep across `K` overlapping blocks (`2` end
blocks and `K - 2` interior blocks) of a `K * m`-dimensional matrix with half-overlap `h`. -/
def ibmiMultiBlockSweepFlops (K m h : ℕ) : ℚ :=
  2 * ibmiEndBlockFlops K m h + ((K - 2 : ℕ) : ℚ) * ibmiInteriorBlockFlops K m h

/-- Definitional equation for `ibmiMultiBlockSweepFlops`. -/
theorem ibmiMultiBlockSweepFlops_def (K m h : ℕ) :
    ibmiMultiBlockSweepFlops K m h =
      2 * ibmiEndBlockFlops K m h + ((K - 2 : ℕ) : ℚ) * ibmiInteriorBlockFlops K m h := by rfl

/-- Total multi-block overlapping sweep flop formula for `2 ≤ K` and `2 * h ≤ (K - 1) * m`:
`ibmiMultiBlockSweepFlops K m h = (2 / 3) * (m + h) ^ 3 + ((K : ℚ) - 2) / 3 * (m + 2 * h) ^ 3 +
4 * K ^ 2 * (K - 1) * m ^ 2 * h + 2 * K ^ 3 * m ^ 3`. -/
theorem ibmiMultiBlockSweepFlops_eq {K m h : ℕ} (hK : 2 ≤ K) (hh : 2 * h ≤ (K - 1) * m) :
    ibmiMultiBlockSweepFlops K m h =
      (2 / 3 : ℚ) * (m + h) ^ 3 + ((K : ℚ) - 2) / 3 * (m + 2 * h) ^ 3 +
        4 * K ^ 2 * (K - 1) * m ^ 2 * h + 2 * K ^ 3 * m ^ 3 := by
  have hK1 : 1 ≤ K := le_trans (by decide : 1 ≤ 2) hK
  have hh1 : h ≤ (K - 1) * m := le_trans (by omega) hh
  rw [ibmiMultiBlockSweepFlops_def, ibmiEndBlockFlops_eq hK1 hh1,
    ibmiInteriorBlockFlops_eq hK1 hh, Nat.cast_sub hK, Nat.cast_ofNat]
  ring

/-- Non-overlapping specialization (`h = 0`) for `2 ≤ K`:
`ibmiMultiBlockSweepFlops K m 0 = ((1 / 3) + 2 * K ^ 2) * K * m ^ 3`. -/
theorem ibmiMultiBlockSweepFlops_zero_overlap {K m : ℕ} (hK : 2 ≤ K) :
    ibmiMultiBlockSweepFlops K m 0 = ((1 / 3 : ℚ) + 2 * K ^ 2) * K * m ^ 3 := by
  rw [ibmiMultiBlockSweepFlops_eq hK (Nat.zero_le _)]
  simp
  ring

/-- Exact savings of one non-overlapping IBMI sweep relative to direct Cholesky inversion of a
`(K * m) × (K * m)` matrix when `2 ≤ K`. -/
theorem choleskyInvFlops_sub_ibmiMultiBlockSweepFlops_zero_overlap {K m : ℕ} (hK : 2 ≤ K) :
    choleskyInvFlops (K * m) - ibmiMultiBlockSweepFlops K m 0 =
      (1 / 3 : ℚ) * K * (K - 1) * (K + 1) * m ^ 3 := by
  rw [choleskyInvFlops_eq, ibmiMultiBlockSweepFlops_zero_overlap hK]
  push_cast
  ring

/-- For every `K ≥ 2` blocks of size `m ≥ 1` with no overlap (`h = 0`), one IBMI sweep uses
strictly fewer leading-order flops than direct Cholesky inversion of the `(K * m) × (K * m)`
matrix. -/
theorem ibmiMultiBlockSweepFlops_zero_overlap_lt_choleskyInvFlops {K m : ℕ}
    (hK : 2 ≤ K) (hm : 1 ≤ m) :
    ibmiMultiBlockSweepFlops K m 0 < choleskyInvFlops (K * m) := by
  rw [← sub_pos, choleskyInvFlops_sub_ibmiMultiBlockSweepFlops_zero_overlap hK]
  have hK_q : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hK_sub : (0 : ℚ) < (K : ℚ) - 1 := by linarith
  have hm_cube : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
  positivity

/-- Conversely, for `K ≥ 2` and `m ≥ 1`, performing `r ≥ 2` non-overlapping IBMI sweeps exceeds
the leading-order flop count of direct Cholesky inversion. -/
theorem choleskyInvFlops_lt_mul_ibmiMultiBlockSweepFlops_zero_overlap {K m r : ℕ}
    (hK : 2 ≤ K) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    choleskyInvFlops (K * m) < r * ibmiMultiBlockSweepFlops K m 0 := by
  rw [choleskyInvFlops_eq, ibmiMultiBlockSweepFlops_zero_overlap hK]
  have hK_q : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have hm_q : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hr_q : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hm3 : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
  have hdiff :
      (r : ℚ) * (((1 / 3 : ℚ) + 2 * (K : ℚ) ^ 2) * K * m ^ 3) -
          (7 / 3 : ℚ) * ((K * m : ℕ) : ℚ) ^ 3 =
        ((r : ℚ) * ((1 / 3 : ℚ) + 2 * K ^ 2) - (7 / 3 : ℚ) * K ^ 2) * K * m ^ 3 := by
    push_cast
    ring
  rw [← sub_pos, hdiff]
  have hcoeff : (0 : ℚ) < (r : ℚ) * ((1 / 3 : ℚ) + 2 * K ^ 2) - (7 / 3 : ℚ) * K ^ 2 := by
    have h2 : (2 : ℚ) * ((1 / 3 : ℚ) + 2 * K ^ 2) ≤ (r : ℚ) * ((1 / 3 : ℚ) + 2 * K ^ 2) := by
      gcongr
    have hK2 : (4 : ℚ) ≤ (K : ℚ) ^ 2 := by nlinarith
    linarith
  positivity

/-- Concrete overlapping witness (`K = 4` blocks of base size `m = 20` with `5%` half-overlap
`h = 1`): one overlapping IBMI sweep still uses strictly fewer flops than direct Cholesky
inversion of the `80 × 80` matrix. -/
theorem ibmiMultiBlockSweepFlops_four_twenty_one_lt_choleskyInvFlops :
    ibmiMultiBlockSweepFlops 4 20 1 < choleskyInvFlops (4 * 20) := by
  rw [ibmiMultiBlockSweepFlops_eq (by decide) (by decide), choleskyInvFlops_eq]
  norm_num

/-- Concrete witness (`K = 3`, `m = 10`, `h = 1`) separating the printed intermediate interior-block
product term `2 * (m + 2 * h) * ((K - 1) * m - h) ^ 2` from the exact complement size
`(K - 1) * m - 2 * h` yielding `(1 / 3) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h)`. -/
theorem exists_ibmiInteriorBlock_typo_ne :
    let K : ℕ := 3
    let m : ℕ := 10
    let h : ℕ := 1
    let nI := m + 2 * h
    let nC := (K - 1) * m - 2 * h
    let nCTypo := (K - 1) * m - h
    2 ≤ K ∧ 2 * h ≤ (K - 1) * m ∧
      gemmAddFlops nI nCTypo nCTypo ≠ gemmAddFlops nI nC nC ∧
      choleskyInvFlops nI + gemmAddFlops nI nI nC + gemmAddFlops nI nCTypo nCTypo +
          gemmAddFlops nI nC nI ≠
        (1 / 3 : ℚ) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h) ∧
      ibmiInteriorBlockFlops K m h =
        (1 / 3 : ℚ) * (m + 2 * h) ^ 3 + 2 * K ^ 2 * m ^ 2 * (m + 2 * h) := by
  refine ⟨by decide, by decide, ?_, ?_, ibmiInteriorBlockFlops_eq (by decide) (by decide)⟩
  · simp [gemmAddFlops_def]
    norm_num
  · simp [choleskyInvFlops_def, gemmAddFlops_def]
    norm_num

end MultiBlockSweep

end Papers.arxiv_2502_06377
