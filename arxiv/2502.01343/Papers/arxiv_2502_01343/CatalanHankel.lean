module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, "A note on matrices over
   $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once
   pure and once taken modulo $2$", arXiv:2502.01343, https://arxiv.org/abs/2502.01343v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_01343.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log

/-!
# Catalan Hankel Matrices, Principal Minors, and LDU Decompositions

Formalization of Sections 3 and 4 of Roswitha Hofer's preprint `arXiv:2502.01343` (*A note on
matrices over $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers
once pure and once taken modulo $2$*):

1. **Number-wall bridge and modulo-2 support**:
   Identifies the principal submatrices of `catalanHankel` ($H_1$) and `catalanHankelModTwo`
   ($H_2$) with `NumberWall.hankelMatrix` and characterizes the unit entries of $H_2$ by
   $i + j = 2^k - 2$ ($k \ge 1$).
2. **Principal minors of $H_1$**:
   Proves $\det(H_1^{(n)}) = \pm 1$ via even/odd index splitting and ballot-triangle Vandermonde
   factorizations over $\mathbb{Z}$.
3. **Principal minors of $H_2$ and block reduction**:
   Defines the anti-diagonal identity matrix `antiDiagId` ($J_m$), proves Hofer's explicit
   unit-determinant block reduction of $H_2^{(2^k - 1 + l)}$ ($1 \le k$, $1 \le l < 2^k$) to
   $\mathrm{diag}(H_2^{(2^k - l)}, J_{2l - 1})$, and deduces $\det(H_2^{(n)}) = \pm 1$.
4. **Unique LDU decompositions**:
   Proves existence and uniqueness of unit-triangular $L D U$ factorizations (with $U = L^T$ in the
   symmetric case) for finite and infinite integer matrices with $\pm 1$ leading principal minors,
   and instantiates this for both $H_1$ and $H_2$.
5. **Apwenian property**:
   Defines `IsApwenianSeq` and proves that `catalanSignedModTwoSeq` is an Apwenian sequence.

## Main declarations

* `Papers.arxiv_2502_01343.principalSubmatrix_catalanHankel_eq`,
  `Papers.arxiv_2502_01343.principalSubmatrix_catalanHankelModTwo_eq`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo_apply_eq_one_iff`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo_apply_eq_zero_of_not`
* `Papers.arxiv_2502_01343.ballotEven`, `Papers.arxiv_2502_01343.ballotOdd`,
  `Papers.arxiv_2502_01343.det_principalSubmatrix_catalanHankel_eq_neg_one_pow`,
  `Papers.arxiv_2502_01343.det_principalSubmatrix_catalanHankel`
* `Papers.arxiv_2502_01343.antiDiagId`, `Papers.arxiv_2502_01343.det_antiDiagId`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo_two_pow_sub_one`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo_block_reduction`,
  `Papers.arxiv_2502_01343.det_principalSubmatrix_catalanHankelModTwo`
* `Papers.arxiv_2502_01343.IsUnitLowerTriangular`,
  `Papers.arxiv_2502_01343.IsUnitUpperTriangular`, `Papers.arxiv_2502_01343.IsDiagonal`,
  `Papers.arxiv_2502_01343.rowColMul3`,
  `Papers.arxiv_2502_01343.existsUnique_ldu_of_unit_principalMinors`,
  `Papers.arxiv_2502_01343.existsUnique_ldu_infinite_of_unit_principalMinors`,
  `Papers.arxiv_2502_01343.catalanHankel_existsUnique_ldu`,
  `Papers.arxiv_2502_01343.catalanHankelModTwo_existsUnique_ldu`
* `Papers.arxiv_2502_01343.IsApwenianSeq`,
  `Papers.arxiv_2502_01343.isApwenianSeq_catalanSignedModTwoSeq`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343v1`):
  - Section 3 (definitions of $H_1, H_2$ and support characterization of $h^{(2)}_{i,j}$).
  - Section 3, Theorem 2 and Figure 1 ($\det(H_1^{(n)}) = \pm 1$ and $\det(H_2^{(n)}) = \pm 1$).
  - Section 3, Remark 3 (unique $LDU$ decomposition with $U = L^T$ for $H_1$ and $H_2$).
  - Section 4 ($0$-$1$ apwenian sequences and $(c_k \bmod 2)_{k \ge 0}$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01343

open scoped Matrix
open PaperLib

/-! ### 1. Number-wall bridge and entry characterization of `H₂` -/

section BridgeAndSupport

/-- Principal `n × n` submatrix of `catalanHankel` equals `NumberWall.hankelMatrix` at offset `0`.
-/
theorem principalSubmatrix_catalanHankel_eq (n : ℕ) :
    principalSubmatrix catalanHankel n = NumberWall.hankelMatrix catalanSignedSeq n 0 := by
  ext i j
  rw [principalSubmatrix_apply, catalanHankel_apply, NumberWall.hankelMatrix_apply, zero_add]

/-- Principal `n × n` submatrix of `catalanHankelModTwo` equals `NumberWall.hankelMatrix` at
offset `0`. -/
theorem principalSubmatrix_catalanHankelModTwo_eq (n : ℕ) :
    principalSubmatrix catalanHankelModTwo n =
      NumberWall.hankelMatrix catalanSignedModTwoSeq n 0 := by
  ext i j
  rw [principalSubmatrix_apply, catalanHankelModTwo_apply,
    NumberWall.hankelMatrix_apply, zero_add]

/-- Principal minor of `catalanHankel` equals `NumberWall.hankelDet catalanSignedSeq n 0`. -/
theorem det_principalSubmatrix_catalanHankel_eq_hankelDet (n : ℕ) :
    (principalSubmatrix catalanHankel n).det = NumberWall.hankelDet catalanSignedSeq n 0 := by
  rw [principalSubmatrix_catalanHankel_eq, NumberWall.hankelDet_def]

/-- Principal minor of `catalanHankelModTwo` equals
`NumberWall.hankelDet catalanSignedModTwoSeq n 0`. -/
theorem det_principalSubmatrix_catalanHankelModTwo_eq_hankelDet (n : ℕ) :
    (principalSubmatrix catalanHankelModTwo n).det =
      NumberWall.hankelDet catalanSignedModTwoSeq n 0 := by
  rw [principalSubmatrix_catalanHankelModTwo_eq, NumberWall.hankelDet_def]

/-- Symmetry of `catalanHankel`: `catalanHankelᵀ = catalanHankel`. -/
theorem catalanHankel_transpose : catalanHankelᵀ = catalanHankel := by ext i j; simp [add_comm]

/-- Symmetry of `catalanHankelModTwo`: `catalanHankelModTwoᵀ = catalanHankelModTwo`. -/
theorem catalanHankelModTwo_transpose : catalanHankelModTwoᵀ = catalanHankelModTwo := by
  ext i j; simp [add_comm]

/-- Every entry of `catalanHankelModTwo` lies in `{0, 1}`. -/
theorem catalanHankelModTwo_apply_zero_or_one (i j : ℕ) :
    catalanHankelModTwo i j = 0 ∨ catalanHankelModTwo i j = 1 := by
  rw [catalanHankelModTwo_apply, catalanSignedModTwoSeq_def]
  split_ifs
  · have hlt : catalan ((i + j) / 2) % 2 < 2 := Nat.mod_lt _ (by decide); omega
  · exact Or.inl rfl

/-- An entry `catalanHankelModTwo i j` equals `1` if and only if `i + j = 2 ^ k - 2` for some
`k ≥ 1`. -/
theorem catalanHankelModTwo_apply_eq_one_iff (i j : ℕ) :
    catalanHankelModTwo i j = 1 ↔ ∃ k ≥ 1, i + j = 2 ^ k - 2 := by
  rw [catalanHankelModTwo_apply, catalanSignedModTwoSeq_def]
  constructor
  · intro h; split_ifs at h with heven
    · obtain ⟨s, hs⟩ := (Nat.odd_catalan_iff ((i + j) / 2)).mp (Nat.odd_iff.mpr (by omega))
      have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      exact ⟨s + 1, by omega, by rw [pow_succ']; omega⟩
    · contradiction
  · rintro ⟨k, hk, hij⟩; obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow; rw [pow_succ'] at hij
    have heven : (i + j) % 2 = 0 := by omega
    rw [ite_eq_left heven, show (i + j) / 2 = 2 ^ s - 1 by omega]
    have hodd : Odd (catalan (2 ^ s - 1)) := (Nat.odd_catalan_iff _).mpr ⟨s, rfl⟩
    rw [Nat.odd_iff.mp hodd]; rfl

/-- An entry `catalanHankelModTwo i j` vanishes whenever `i + j` is not of the form `2 ^ k - 2`
with `k ≥ 1`. -/
theorem catalanHankelModTwo_apply_eq_zero_of_not {i j : ℕ} (h : ¬ ∃ k ≥ 1, i + j = 2 ^ k - 2) :
    catalanHankelModTwo i j = 0 :=
  (catalanHankelModTwo_apply_zero_or_one i j).elim id
    fun h1 ↦ False.elim (h ((catalanHankelModTwo_apply_eq_one_iff i j).mp h1))

end BridgeAndSupport

/-! ### 2. Ballot-triangle factorization and principal minors of `H₁` -/

section PureCatalanMinors

/-- Even ballot-triangle entry `binom(2a, a - k) - binom(2a, a - k - 1)` for `k < a`, `1` for
`k = a`, and `0` for `k > a`. -/
def ballotEven (a k : ℕ) : ℤ :=
  if k < a then (Nat.choose (2 * a) (a - k) : ℤ) - (Nat.choose (2 * a) (a - k - 1) : ℤ)
  else if k = a then 1 else 0

/-- Definitional formula for `ballotEven`. -/
theorem ballotEven_def (a k : ℕ) :
    ballotEven a k =
      if k < a then (Nat.choose (2 * a) (a - k) : ℤ) - (Nat.choose (2 * a) (a - k - 1) : ℤ)
      else if k = a then 1 else 0 := rfl

@[simp, grind =] theorem ballotEven_self (a : ℕ) : ballotEven a a = 1 := by simp [ballotEven_def]

@[simp, grind =] theorem ballotEven_of_lt {a k : ℕ} (h : a < k) : ballotEven a k = 0 := by
  rw [ballotEven_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Odd ballot-triangle entry `binom(2a + 1, a - k) - binom(2a + 1, a - k - 1)` for `k < a`, `1`
for `k = a`, and `0` for `k > a`. -/
def ballotOdd (a k : ℕ) : ℤ :=
  if k < a then
    (Nat.choose (2 * a + 1) (a - k) : ℤ) - (Nat.choose (2 * a + 1) (a - k - 1) : ℤ)
  else if k = a then 1 else 0

/-- Definitional formula for `ballotOdd`. -/
theorem ballotOdd_def (a k : ℕ) :
    ballotOdd a k =
      if k < a then
        (Nat.choose (2 * a + 1) (a - k) : ℤ) - (Nat.choose (2 * a + 1) (a - k - 1) : ℤ)
      else if k = a then 1 else 0 := rfl

@[simp, grind =] theorem ballotOdd_self (a : ℕ) : ballotOdd a a = 1 := by simp [ballotOdd_def]

@[simp, grind =] theorem ballotOdd_of_lt {a k : ℕ} (h : a < k) : ballotOdd a k = 0 := by
  rw [ballotOdd_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private def extChoose (n : ℕ) (k : ℤ) : ℤ := if 0 ≤ k then (Nat.choose n k.toNat : ℤ) else 0

private theorem extChoose_symm (n : ℕ) (k : ℤ) : extChoose n ((n : ℤ) - k) = extChoose n k := by
  rw [extChoose, extChoose]
  by_cases hk0 : 0 ≤ k
  · by_cases hkn : k ≤ n
    · rw [ite_eq_left (by omega), ite_eq_left hk0,
        show ((n : ℤ) - k).toNat = n - k.toNat by omega, Nat.choose_symm (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left hk0, Nat.choose_eq_zero_of_lt (by omega),
        Int.ofNat_zero]
  · rw [ite_eq_left (by omega), ite_eq_right hk0, Nat.choose_eq_zero_of_lt (by omega),
      Int.ofNat_zero]

private theorem extChoose_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : extChoose n k = 0 := by
  rw [extChoose, ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega), Int.ofNat_zero]

private theorem ballotEven_eq_sub (a k : ℕ) :
    ballotEven a k = extChoose (2 * a) (a + k) - extChoose (2 * a) (a + k + 1) := by
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · rw [ballotEven_def, ite_eq_left hlt, extChoose, extChoose, ite_eq_left (by omega),
      ite_eq_left (by omega), show ((a : ℤ) + k).toNat = 2 * a - (a - k) by omega,
      show ((a : ℤ) + k + 1).toNat = 2 * a - (a - k - 1) by omega,
      Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
  · rw [ballotEven_self, extChoose, extChoose, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((k : ℤ) + k).toNat = 2 * k by omega,
      show ((k : ℤ) + k + 1).toNat = 2 * k + 1 by omega,
      Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]; rfl
  · rw [ballotEven_of_lt hgt, extChoose_eq_zero_of_gt (by omega),
      extChoose_eq_zero_of_gt (by omega), sub_zero]

private theorem ballotOdd_eq_sub (a k : ℕ) :
    ballotOdd a k = extChoose (2 * a + 1) (a + 1 + k) - extChoose (2 * a + 1) (a + 2 + k) := by
  rcases lt_trichotomy k a with hlt | rfl | hgt
  · rw [ballotOdd_def, ite_eq_left hlt, extChoose, extChoose, ite_eq_left (by omega),
      ite_eq_left (by omega), show ((a : ℤ) + 1 + k).toNat = (2 * a + 1) - (a - k) by omega,
      show ((a : ℤ) + 2 + k).toNat = (2 * a + 1) - (a - k - 1) by omega,
      Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
  · rw [ballotOdd_self, extChoose, extChoose, ite_eq_left (by omega), ite_eq_left (by omega),
      show ((k : ℤ) + 1 + k).toNat = 2 * k + 1 by omega,
      show ((k : ℤ) + 2 + k).toNat = 2 * k + 2 by omega,
      Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]; rfl
  · rw [ballotOdd_of_lt hgt, extChoose_eq_zero_of_gt (by omega),
      extChoose_eq_zero_of_gt (by omega), sub_zero]

private theorem int_catalan_eq_choose_sub (n : ℕ) :
    (catalan n : ℤ) = (Nat.choose (2 * n) n : ℤ) - (Nat.choose (2 * n) (n + 1) : ℤ) := by
  have h1 : ((n + 1 : ℕ) : ℤ) * (catalan n : ℤ) = (Nat.choose (2 * n) n : ℤ) := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).trans (Nat.centralBinom_eq_two_mul_choose n)
  have h2 : ((n + 1 : ℕ) : ℤ) * (Nat.choose (2 * n) (n + 1) : ℤ) =
      (n : ℤ) * (Nat.choose (2 * n) n : ℤ) := by
    have hch := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at hch
    exact_mod_cast (mul_comm (n + 1) _).trans (hch.trans (mul_comm _ n))
  have hmul : ((n + 1 : ℕ) : ℤ) * ((Nat.choose (2 * n) n : ℤ) -
      (Nat.choose (2 * n) (n + 1) : ℤ)) = ((n + 1 : ℕ) : ℤ) * (catalan n : ℤ) := by
    rw [mul_sub, h2, ← h1]; push_cast; ring
  exact (mul_left_cancel₀ (by positivity) hmul).symm

private theorem sum_Icc_extChoose_mul (p q : ℕ) (a b L U : ℤ) (hLa : L ≤ -a) (hbU : b ≤ U) :
    ∑ m ∈ Finset.Icc L U, extChoose p (a + m) * extChoose q (b - m) =
      if 0 ≤ a + b then (Nat.choose (p + q) (a + b).toNat : ℤ) else 0 := by
  split_ifs with hab
  · set s : ℕ := (a + b).toNat
    have hs_eq : (s : ℤ) = a + b := Int.toNat_of_nonneg hab
    have hsub : ∑ m ∈ Finset.Icc L U, extChoose p (a + m) * extChoose q (b - m) =
        ∑ m ∈ (Finset.Icc L U).filter (fun m ↦ -a ≤ m ∧ m ≤ b),
          extChoose p (a + m) * extChoose q (b - m) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hmU hm ↦ ?_).symm
      rw [Finset.mem_filter, Finset.mem_Icc, not_and, not_and] at hm
      rw [Finset.mem_Icc] at hmU
      by_cases hma : -a ≤ m
      · have hmb : ¬ m ≤ b := hm hmU hma
        have hq0 : extChoose q (b - m) = 0 := by rw [extChoose, ite_eq_right (by omega)]
        rw [hq0, mul_zero]
      · have hp0 : extChoose p (a + m) = 0 := by rw [extChoose, ite_eq_right (by omega)]
        rw [hp0, zero_mul]
    have hbij :
        ∑ m ∈ (Finset.Icc L U).filter (fun m ↦ -a ≤ m ∧ m ≤ b),
          extChoose p (a + m) * extChoose q (b - m) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
          (Nat.choose p ij.1 : ℤ) * (Nat.choose q ij.2 : ℤ) := by
      refine (Finset.sum_nbij' (fun ij : ℕ × ℕ ↦ (ij.1 : ℤ) - a)
        (fun m : ℤ ↦ ((a + m).toNat, (b - m).toNat)) ?_ ?_ ?_ ?_ ?_).symm
      · intro ij hij; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      · intro ij hij; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        ext <;> simp; omega
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; omega
      · intro ij hij; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
        rw [extChoose, extChoose, ite_eq_left (by omega), ite_eq_left (by omega),
          show (a + ((ij.1 : ℤ) - a)).toNat = ij.1 by omega,
          show (b - ((ij.1 : ℤ) - a)).toNat = ij.2 by omega]
    rw [hsub, hbij]; exact_mod_cast (Nat.add_choose_eq p q s).symm
  · refine Finset.sum_eq_zero fun m hmU ↦ ?_
    rw [Finset.mem_Icc] at hmU
    by_cases hma : 0 ≤ a + m
    · have hq0 : extChoose q (b - m) = 0 := by rw [extChoose, ite_eq_right (by omega)]
      rw [hq0, mul_zero]
    · have hp0 : extChoose p (a + m) = 0 := by rw [extChoose, ite_eq_right hma]
      rw [hp0, zero_mul]

private theorem sum_range_sub_eq_Icc {δ : ℕ} (hδ : δ = 0 ∨ δ = 1) (f g : ℤ → ℤ)
    (hf : ∀ m, f (-m - δ) = f m) (hg : ∀ m, g (-m - δ) = g m) (M : ℕ) :
    (∑ m ∈ Finset.Icc (-((M + δ : ℕ) : ℤ)) M, f m * g m) -
        (∑ m ∈ Finset.Icc (-((M + δ : ℕ) : ℤ)) M, f m * g (m + 1)) -
      (∑ k ∈ Finset.range (M + 1), (f k - f (k + 1)) * (g k - g (k + 1))) =
      f (M + 1) * g M - f (M + 1) * g (M + 1) := by
  induction M with
  | zero =>
    rcases hδ with rfl | rfl
    · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_add,
        Finset.range_one]; ring
    · have hIcc0 : Finset.Icc (-((0 + 1 : ℕ) : ℤ)) (0 : ℕ) = insert (-1 : ℤ) {0} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
      have hf0' : f (-1) = f 0 := by simpa using hf 0
      have hg0' : g (-1) = g 0 := by simpa using hg 0
      rw [hIcc0, Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_singleton, hf0', hg0', neg_add_cancel]
      simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton]; ring
  | succ M ih =>
    have hIcc1 : Finset.Icc (-((M + 1 + δ : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M + 1 : ℕ) : ℤ)
          (insert (-((M + 1 + δ : ℕ) : ℤ)) (Finset.Icc (-((M + δ : ℕ) : ℤ)) M)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm1 : ((M + 1 : ℕ) : ℤ) ∉
        insert (-((M + 1 + δ : ℕ) : ℤ)) (Finset.Icc (-((M + δ : ℕ) : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : (-((M + 1 + δ : ℕ) : ℤ)) ∉ Finset.Icc (-((M + δ : ℕ) : ℤ)) M := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_range_succ _ (M + 1)]
    have hneg1 : f (-((M + 1 + δ : ℕ) : ℤ)) * g (-((M + 1 + δ : ℕ) : ℤ)) =
        f (M + 1) * g (M + 1) := by
      rw [show -((M + 1 + δ : ℕ) : ℤ) = -((M + 1 : ℕ) : ℤ) - δ by omega, hf, hg]; push_cast; rfl
    have hneg2 : f (-((M + 1 + δ : ℕ) : ℤ)) * g (-((M + 1 + δ : ℕ) : ℤ) + 1) =
        f (M + 1) * g M := by
      rw [show -((M + 1 + δ : ℕ) : ℤ) = -((M + 1 : ℕ) : ℤ) - δ by omega, hf,
        show -((M + 1 : ℕ) : ℤ) - δ + 1 = -(M : ℤ) - δ by omega, hg]; push_cast; rfl
    rw [hneg1, hneg2]; push_cast at ih ⊢; linear_combination ih

private theorem sum_range_eq_of_ge (f : ℕ → ℤ) {m n : ℕ} (hmn : m ≤ n)
    (hf : ∀ k, m ≤ k → f k = 0) :
    ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.range n, f k :=
  Finset.sum_subset (Finset.range_mono hmn) fun k _ hk ↦
    hf k (Nat.not_lt.mp (Finset.mem_range.not.mp hk))

private theorem sum_ballot_vandermonde {δ : ℕ} (hδ : δ = 0 ∨ δ = 1) (a b : ℕ) :
    ∑ k ∈ Finset.range (a + b + 1),
      (extChoose (2 * a + δ) (a + δ + k) - extChoose (2 * a + δ) (a + δ + (k : ℤ) + 1)) *
      (extChoose (2 * b + δ) (b + δ + k) - extChoose (2 * b + δ) (b + δ + (k : ℤ) + 1)) =
      (catalan (a + b + δ) : ℤ) := by
  let f : ℤ → ℤ := fun m ↦ extChoose (2 * a + δ) (a + δ + m)
  let g : ℤ → ℤ := fun m ↦ extChoose (2 * b + δ) (b + δ + m)
  have hf_sym : ∀ m, f (-m - δ) = f m := fun m ↦ by
    dsimp [f]; rw [← extChoose_symm (2 * a + δ) (a + δ + m)]; congr 1; omega
  have hg_sym : ∀ m, g (-m - δ) = g m := fun m ↦ by
    dsimp [g]; rw [← extChoose_symm (2 * b + δ) (b + δ + m)]; congr 1; omega
  have hf0 : f ((a + b : ℕ) + 1) = 0 :=
    extChoose_eq_zero_of_gt (by omega : (2 * a + δ : ℤ) < a + δ + ((a + b : ℕ) + 1))
  have htel := sum_range_sub_eq_Icc hδ f g hf_sym hg_sym (a + b)
  rw [hf0, zero_mul, zero_mul, sub_zero, sub_eq_zero] at htel
  have hs1 : ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ), f m * g m =
      (Nat.choose (2 * (a + b + δ)) (a + b + δ) : ℤ) := by
    have hconv : ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ), f m * g m =
        ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ),
          extChoose (2 * a + δ) (a + δ + m) * extChoose (2 * b + δ) (b - m) :=
      Finset.sum_congr rfl fun m _ ↦ by
        dsimp [f, g]; rw [← extChoose_symm (2 * b + δ) (b + δ + m)]
        exact congrArg (extChoose (2 * a + δ) (a + δ + m) * extChoose (2 * b + δ) ·) (by omega)
    have hIcc := sum_Icc_extChoose_mul (2 * a + δ) (2 * b + δ) ((a : ℤ) + δ) (b : ℤ)
      (-((a + b + δ : ℕ) : ℤ)) ((a + b : ℕ) : ℤ) (by omega) (by omega)
    rw [hconv, hIcc, ite_eq_left (by omega),
      show 2 * a + δ + (2 * b + δ) = 2 * (a + b + δ) by omega,
      show ((a : ℤ) + δ + b).toNat = a + b + δ by omega]
  have hs2 : ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ), f m * g (m + 1) =
      (Nat.choose (2 * (a + b + δ)) (a + b + δ + 1) : ℤ) := by
    have hconv : ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ), f m * g (m + 1) =
        ∑ m ∈ Finset.Icc (-((a + b + δ : ℕ) : ℤ)) (a + b : ℕ),
          extChoose (2 * a + δ) (a + δ + m) * extChoose (2 * b + δ) (b - 1 - m) :=
      Finset.sum_congr rfl fun m _ ↦ by
        dsimp [f, g]; rw [← extChoose_symm (2 * b + δ) (b + δ + (m + 1))]
        exact congrArg (extChoose (2 * a + δ) (a + δ + m) * extChoose (2 * b + δ) ·) (by omega)
    have hIcc := sum_Icc_extChoose_mul (2 * a + δ) (2 * b + δ) ((a : ℤ) + δ) ((b : ℤ) - 1)
      (-((a + b + δ : ℕ) : ℤ)) ((a + b : ℕ) : ℤ) (by omega) (by omega)
    rw [hconv, hIcc]
    by_cases hab0 : a + b + δ = 0
    · obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ δ = 0 := ⟨by omega, by omega, by omega⟩; simp
    · rw [ite_eq_left (by omega), show 2 * a + δ + (2 * b + δ) = 2 * (a + b + δ) by omega,
        show ((a : ℤ) + δ + (b - 1)).toNat = 2 * (a + b + δ) - (a + b + δ + 1) by omega,
        Nat.choose_symm (by omega)]
  change (∑ k ∈ Finset.range (a + b + 1), (f k - f (k + 1)) * (g k - g (k + 1))) = _
  rw [← htel, hs1, hs2, ← int_catalan_eq_choose_sub]

/-- Ballot-triangle Vandermonde identity for even-indexed Catalan numbers. -/
theorem sum_ballotEven_mul (a b : ℕ) :
    ∑ k ∈ Finset.range (min a b + 1), ballotEven a k * ballotEven b k = (catalan (a + b) : ℤ) :=
  calc ∑ k ∈ Finset.range (min a b + 1), ballotEven a k * ballotEven b k
      = ∑ k ∈ Finset.range (a + b + 1), ballotEven a k * ballotEven b k :=
        sum_range_eq_of_ge (n := a + b + 1) _ (by omega) fun k hk ↦
          lt_or_ge a k |>.elim (fun ha ↦ by rw [ballotEven_of_lt ha, zero_mul])
            fun hb ↦ by rw [ballotEven_of_lt (by omega : b < k), mul_zero]
    _ = ∑ k ∈ Finset.range (a + b + 1),
          (extChoose (2 * a) (a + k) - extChoose (2 * a) (a + k + 1)) *
          (extChoose (2 * b) (b + k) - extChoose (2 * b) (b + k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [ballotEven_eq_sub a k, ballotEven_eq_sub b k]
    _ = (catalan (a + b) : ℤ) := by
        simpa using sum_ballot_vandermonde (Or.inl rfl) a b

/-- Ballot-triangle Vandermonde identity for odd-indexed Catalan numbers. -/
theorem sum_ballotOdd_mul (a b : ℕ) :
    ∑ k ∈ Finset.range (min a b + 1), ballotOdd a k * ballotOdd b k =
      (catalan (a + b + 1) : ℤ) :=
  calc ∑ k ∈ Finset.range (min a b + 1), ballotOdd a k * ballotOdd b k
      = ∑ k ∈ Finset.range (a + b + 1), ballotOdd a k * ballotOdd b k :=
        sum_range_eq_of_ge (n := a + b + 1) _ (by omega) fun k hk ↦
          lt_or_ge a k |>.elim (fun ha ↦ by rw [ballotOdd_of_lt ha, zero_mul])
            fun hb ↦ by rw [ballotOdd_of_lt (by omega : b < k), mul_zero]
    _ = ∑ k ∈ Finset.range (a + b + 1),
          (extChoose (2 * a + 1) (a + 1 + (k : ℤ)) -
            extChoose (2 * a + 1) (a + 1 + (k : ℤ) + 1)) *
          (extChoose (2 * b + 1) (b + 1 + (k : ℤ)) -
            extChoose (2 * b + 1) (b + 1 + (k : ℤ) + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ballotOdd_eq_sub a k, ballotOdd_eq_sub b k,
            show (a : ℤ) + 2 + k = a + 1 + k + 1 by ring,
            show (b : ℤ) + 2 + k = b + 1 + k + 1 by ring]
    _ = (catalan (a + b + 1) : ℤ) := sum_ballot_vandermonde (Or.inr rfl) a b

private theorem det_gram_unit_lower {m : ℕ} (L : Matrix (Fin m) (Fin m) ℤ)
    (h1 : ∀ i, L i i = 1) (h0 : ∀ i j, i < j → L i j = 0) : (L * Lᵀ).det = 1 := by
  have hL : L.det = 1 :=
    (Matrix.det_of_isLowerTriangular L fun a k hak ↦ h0 a k hak).trans
      (Finset.prod_eq_one fun i _ ↦ h1 i)
  rw [Matrix.det_mul, Matrix.det_transpose, hL, mul_one]

private theorem det_sign_conj (m : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) :
    (Matrix.of fun a b : Fin m ↦ (-1 : ℤ) ^ a.1 * ((-1 : ℤ) ^ b.1 * M a b)).det = M.det := by
  have h1 := Matrix.det_mul_column (fun a : Fin m ↦ (-1 : ℤ) ^ a.1)
    (Matrix.of fun a b : Fin m ↦ (-1 : ℤ) ^ b.1 * M a b)
  have h2 := Matrix.det_mul_row (fun b : Fin m ↦ (-1 : ℤ) ^ b.1) M
  change (Matrix.of fun a b : Fin m ↦
    (-1 : ℤ) ^ a.1 * (Matrix.of fun a b : Fin m ↦ (-1 : ℤ) ^ b.1 * M a b) a b).det = M.det
  rw [h1, h2, ← mul_assoc, ← sq]
  have hsq : (∏ i : Fin m, (-1 : ℤ) ^ i.1) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsq, one_mul]

/-- Determinant of the pure Catalan Hankel matrix `(catalan (a + b))_{a, b < m}` equals `1`. -/
theorem det_catalanHankel_even (m : ℕ) :
    (Matrix.of fun a b : Fin m ↦ (catalan (a.1 + b.1) : ℤ)).det = 1 := by
  let L : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a k ↦ ballotEven a.1 k.1
  have hmul : (Matrix.of fun a b : Fin m ↦ (catalan (a.1 + b.1) : ℤ)) = L * Lᵀ := by
    ext a b; have hb : b.1 < m := b.isLt
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, L]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ballotEven a.1 k * ballotEven b.1 k) m,
      ← sum_ballotEven_mul a.1 b.1]
    exact sum_range_eq_of_ge (fun k ↦ ballotEven a.1 k * ballotEven b.1 k)
      (Nat.add_one_le_iff.mpr (lt_of_le_of_lt (min_le_right a.1 b.1) hb)) fun k hk ↦
      lt_or_ge a.1 k |>.elim (fun ha' ↦ by rw [ballotEven_of_lt ha', zero_mul])
        fun hb' ↦ by rw [ballotEven_of_lt (by omega : b.1 < k), mul_zero]
  rw [hmul]
  exact det_gram_unit_lower L (fun i ↦ ballotEven_self i.1) fun a k hak ↦ ballotEven_of_lt hak

/-- Determinant of the shifted Catalan Hankel matrix `(catalan (a + b + 1))_{a, b < m}` equals `1`.
-/
theorem det_catalanHankel_odd (m : ℕ) :
    (Matrix.of fun a b : Fin m ↦ (catalan (a.1 + b.1 + 1) : ℤ)).det = 1 := by
  let L : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun a k ↦ ballotOdd a.1 k.1
  have hmul : (Matrix.of fun a b : Fin m ↦ (catalan (a.1 + b.1 + 1) : ℤ)) = L * Lᵀ := by
    ext a b; have hb : b.1 < m := b.isLt
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, L]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ballotOdd a.1 k * ballotOdd b.1 k) m,
      ← sum_ballotOdd_mul a.1 b.1]
    exact sum_range_eq_of_ge (fun k ↦ ballotOdd a.1 k * ballotOdd b.1 k)
      (Nat.add_one_le_iff.mpr (lt_of_le_of_lt (min_le_right a.1 b.1) hb)) fun k hk ↦
      lt_or_ge a.1 k |>.elim (fun ha' ↦ by rw [ballotOdd_of_lt ha', zero_mul])
        fun hb' ↦ by rw [ballotOdd_of_lt (by omega : b.1 < k), mul_zero]
  rw [hmul]
  exact det_gram_unit_lower L (fun i ↦ ballotOdd_self i.1) fun a k hak ↦ ballotOdd_of_lt hak

private def evenOddEquiv (n : ℕ) : Fin ((n + 1) / 2) ⊕ Fin (n / 2) ≃ Fin n where
  toFun | Sum.inl a => ⟨2 * a.1, by omega⟩ | Sum.inr b => ⟨2 * b.1 + 1, by omega⟩
  invFun i := if h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by rcases x with a | b <;> simp [Fin.ext_iff]; omega
  right_inv i := by by_cases h : i.1 % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

/-- Exact value `(-1) ^ (n / 2)` for the `n`-th principal minor of `catalanHankel`. -/
theorem det_principalSubmatrix_catalanHankel_eq_neg_one_pow (n : ℕ) :
    (principalSubmatrix catalanHankel n).det = (-1 : ℤ) ^ (n / 2) := by
  let M₁ : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℤ :=
    Matrix.of fun a b ↦ (catalan (a.1 + b.1) : ℤ)
  let M₂ : Matrix (Fin (n / 2)) (Fin (n / 2)) ℤ :=
    Matrix.of fun a b ↦ (catalan (a.1 + b.1 + 1) : ℤ)
  let E : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℤ :=
    Matrix.of fun a b ↦ (-1 : ℤ) ^ a.1 * ((-1 : ℤ) ^ b.1 * M₁ a b)
  let O : Matrix (Fin (n / 2)) (Fin (n / 2)) ℤ :=
    Matrix.of fun a b ↦ (-1 : ℤ) * ((-1 : ℤ) ^ a.1 * ((-1 : ℤ) ^ b.1 * M₂ a b))
  have hsub : (principalSubmatrix catalanHankel n).submatrix (evenOddEquiv n) (evenOddEquiv n) =
      Matrix.fromBlocks E 0 0 O := by
    ext (a | a) (b | b)
    · simp only [Matrix.submatrix_apply, principalSubmatrix_apply, catalanHankel_apply,
        evenOddEquiv, Equiv.coe_fn_mk, ← mul_add, catalanSignedSeq_two_mul,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply, E, M₁, pow_add, mul_assoc]
    · simp only [Matrix.submatrix_apply, principalSubmatrix_apply, catalanHankel_apply,
        evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [show 2 * a.1 + (2 * b.1 + 1) = 2 * (a.1 + b.1) + 1 by omega,
        catalanSignedSeq_two_mul_add_one]
    · simp only [Matrix.submatrix_apply, principalSubmatrix_apply, catalanHankel_apply,
        evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [show 2 * a.1 + 1 + 2 * b.1 = 2 * (a.1 + b.1) + 1 by omega,
        catalanSignedSeq_two_mul_add_one]
    · simp only [Matrix.submatrix_apply, principalSubmatrix_apply, catalanHankel_apply,
        evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, O, M₂]
      rw [show 2 * a.1 + 1 + (2 * b.1 + 1) = 2 * (a.1 + b.1 + 1) by omega,
        catalanSignedSeq_two_mul, pow_add]; ring
  have hE : E.det = 1 := (det_sign_conj ((n + 1) / 2) M₁).trans (det_catalanHankel_even _)
  have hO : O.det = (-1 : ℤ) ^ (n / 2) := by
    have hO_eq : O = (-1 : ℤ) • Matrix.of fun a b : Fin (n / 2) ↦
        (-1 : ℤ) ^ a.1 * ((-1 : ℤ) ^ b.1 * M₂ a b) := by ext a b; simp [O]
    rw [hO_eq, Matrix.det_smul, Fintype.card_fin, det_sign_conj (n / 2) M₂,
      det_catalanHankel_odd, mul_one]
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, hE, hO, one_mul] at hdet
  exact hdet

/-- Every principal minor of `catalanHankel` equals `1` or `-1`. -/
theorem det_principalSubmatrix_catalanHankel (n : ℕ) :
    (principalSubmatrix catalanHankel n).det = 1 ∨
      (principalSubmatrix catalanHankel n).det = -1 := by
  rw [det_principalSubmatrix_catalanHankel_eq_neg_one_pow]; exact neg_one_pow_eq_or ℤ (n / 2)

end PureCatalanMinors

/-! ### 3. Anti-diagonal identity, block reduction, and principal minors of `H₂` -/

section ModTwoCatalanMinors

/-- Anti-diagonal identity matrix `J_m` of size `m × m` over `ℤ`, with `(i, j)`-entry `1` when
`i + j + 1 = m` and `0` otherwise. -/
def antiDiagId (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0

/-- Definitional formula for `antiDiagId`. -/
theorem antiDiagId_def (m : ℕ) :
    antiDiagId m = Matrix.of fun i j ↦ if i.1 + j.1 + 1 = m then 1 else 0 := rfl

/-- Entry evaluation of `antiDiagId`. -/
@[simp, grind =] theorem antiDiagId_apply (m : ℕ) (i j : Fin m) :
    antiDiagId m i j = if i.1 + j.1 + 1 = m then 1 else 0 := rfl

private theorem antiDiagId_mul_apply {q : ℕ} (M : Matrix (Fin q) (Fin q) ℤ) (u v : Fin q) :
    (M * antiDiagId q) u v = M u ⟨q - 1 - v.1, by omega⟩ := by
  have hv : v.1 < q := v.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨q - 1 - v.1, by omega⟩]
  · simp [antiDiagId_apply, ite_eq_left (by omega : (q - 1 - v.1) + v.1 + 1 = q)]
  · intro w _ hw; have hne : w.1 + v.1 + 1 ≠ q := fun h ↦ by apply hw; ext; dsimp; omega
    simp [antiDiagId_apply, ite_eq_right hne]
  · exact fun hw ↦ False.elim (hw (Finset.mem_univ _))

private theorem mul_antiDiagId_apply {q : ℕ} (M : Matrix (Fin q) (Fin q) ℤ) (u v : Fin q) :
    (antiDiagId q * M) u v = M ⟨q - 1 - u.1, by omega⟩ v := by
  have hu : u.1 < q := u.isLt
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨q - 1 - u.1, by omega⟩]
  · simp [antiDiagId_apply, ite_eq_left (by omega : u.1 + (q - 1 - u.1) + 1 = q)]
  · intro w _ hw; have hne : u.1 + w.1 + 1 ≠ q := fun h ↦ by apply hw; ext; dsimp; omega
    simp [antiDiagId_apply, ite_eq_right hne]
  · exact fun hw ↦ False.elim (hw (Finset.mem_univ _))

/-- Squaring `antiDiagId m` gives the identity matrix. -/
@[simp] theorem antiDiagId_mul_antiDiagId (m : ℕ) : antiDiagId m * antiDiagId m = 1 := by
  ext i j; have hi : i.1 < m := i.isLt
  rw [antiDiagId_mul_apply, antiDiagId_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · change i.1 + (m - 1 - j.1) + 1 = m at h1; exfalso; apply h2; ext; omega
  · change ¬ i.1 + (m - 1 - j.1) + 1 = m at h1
    have h2' : i.1 = j.1 := congrArg Fin.val h2; omega
  · rfl

/-- Determinant of `antiDiagId m` is `1` or `-1`. -/
theorem det_antiDiagId (m : ℕ) : (antiDiagId m).det = 1 ∨ (antiDiagId m).det = -1 := by
  have hsub : (antiDiagId m).submatrix Fin.revPerm id = 1 := by
    ext i j; have hi : i.1 < m := i.isLt
    simp only [Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev, antiDiagId_apply,
      Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · change m - (i.1 + 1) + j.1 + 1 = m at h1; exfalso; apply h2; ext; omega
    · change ¬ m - (i.1 + 1) + j.1 + 1 = m at h1
      have h2' : i.1 = j.1 := congrArg Fin.val h2; omega
    · rfl
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_permute, Matrix.det_one] at hdet
  rcases Int.units_eq_one_or Fin.revPerm.sign with h | h
  · rw [h] at hdet; change (1 : ℤ) * (antiDiagId m).det = 1 at hdet
    rw [one_mul] at hdet; exact Or.inl hdet
  · rw [h] at hdet; change (-1 : ℤ) * (antiDiagId m).det = 1 at hdet; exact Or.inr (by omega)

private theorem catalanHankelModTwo_eq_zero_between {k s : ℕ}
    (h1 : 2 ^ k - 2 < s) (h2 : s < 2 ^ (k + 1) - 2) :
    catalanSignedModTwoSeq s = 0 := by
  rw [show catalanSignedModTwoSeq s = catalanHankelModTwo s 0 by simp]
  refine catalanHankelModTwo_apply_eq_zero_of_not fun ⟨r, hr1, hr2⟩ ↦ ?_
  rw [add_zero] at hr2
  rcases le_or_gt r k with hrk | hrk
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hrk; omega
  · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hrk; omega

/-- Principal minors of `catalanHankelModTwo` of order `2 ^ k - 1` equal `1` or `-1`. -/
theorem catalanHankelModTwo_two_pow_sub_one (k : ℕ) :
    (principalSubmatrix catalanHankelModTwo (2 ^ k - 1)).det = 1 ∨
      (principalSubmatrix catalanHankelModTwo (2 ^ k - 1)).det = -1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Or.inl (Matrix.det_eq_one_of_card_eq_zero rfl)
  · set m := 2 ^ k - 1
    let B := (principalSubmatrix catalanHankelModTwo m).submatrix Fin.revPerm id
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hB_tri : B.IsLowerTriangular := by
      intro i j hij; have hi : i.1 < m := i.isLt; have hj : j.1 < m := j.isLt
      have hij' : i.1 < j.1 := hij
      simp only [B, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        principalSubmatrix_apply, catalanHankelModTwo_apply]
      have h1 : 2 ^ k - 2 < m - (i.1 + 1) + j.1 := by omega
      have h2 : m - (i.1 + 1) + j.1 < 2 ^ (k + 1) - 2 := by rw [pow_succ']; omega
      exact catalanHankelModTwo_eq_zero_between h1 h2
    have hB_diag : ∀ i : Fin m, B i i = 1 := by
      intro i; have hi : i.1 < m := i.isLt
      simp only [B, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Fin.val_rev,
        principalSubmatrix_apply]
      exact (catalanHankelModTwo_apply_eq_one_iff _ _).mpr ⟨k, hk, by omega⟩
    have hB_det : B.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular B hB_tri]
      exact Finset.prod_eq_one fun i _ ↦ hB_diag i
    have hperm := Matrix.det_permute Fin.revPerm (principalSubmatrix catalanHankelModTwo m)
    change B.det = (Fin.revPerm.sign : ℤ) * (principalSubmatrix catalanHankelModTwo m).det at hperm
    rw [hB_det] at hperm
    rcases Int.units_eq_one_or Fin.revPerm.sign with h | h
    · rw [h, Units.val_one, one_mul] at hperm; exact Or.inl hperm.symm
    · rw [h, Units.val_neg, Units.val_one, neg_mul, one_mul] at hperm; exact Or.inr (by omega)

private def upperTriInvAux {R : Type*} [Ring R] :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, _ => 1
  | _ + 1, U =>
    let U' := U.reindex finSumFinEquiv.symm finSumFinEquiv.symm
    let V₁₁ := upperTriInvAux (Matrix.toBlocks₁₁ U')
    (Matrix.fromBlocks V₁₁ (-V₁₁ * Matrix.toBlocks₁₂ U') 0 1).reindex
      finSumFinEquiv finSumFinEquiv

private theorem reindex_mul {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (e : α ≃ β) (A B : Matrix α α R) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm _).symm

private theorem reindex_one {α β R : Type*} [DecidableEq α] [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) : (1 : Matrix α α R).reindex e e = 1 := by
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem upperTriInvAux_spec {R : Type*} [Ring R] :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) R),
      (∀ i, U i i = 1) → (∀ i j, j < i → U i j = 0) →
      let V := upperTriInvAux U
      (∀ i, V i i = 1) ∧ (∀ i j, j < i → V i j = 0) ∧ U * V = 1 ∧ V * U = 1
  | 0, U, _, _ => by
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩ <;> ext i <;> exact Fin.elim0 i
  | n + 1, U, hdiag, hzero => by
    let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
    let U' := U.reindex e.symm e.symm
    have hU' : U' = Matrix.fromBlocks (Matrix.toBlocks₁₁ U') (Matrix.toBlocks₁₂ U') 0 1 := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · exact hzero _ _ (by simp [e, Fin.lt_def])
      · simp only [U', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j, ite_true]
        exact hdiag _
    obtain ⟨hV_diag, hV_zero, hUV, hVU⟩ := upperTriInvAux_spec (Matrix.toBlocks₁₁ U')
      (fun i ↦ hdiag (Fin.castAdd 1 i))
      (fun i j hij ↦ hzero (Fin.castAdd 1 i) (Fin.castAdd 1 j) hij)
    set V₁₁ := upperTriInvAux (Matrix.toBlocks₁₁ U')
    let V' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R :=
      Matrix.fromBlocks V₁₁ (-V₁₁ * Matrix.toBlocks₁₂ U') 0 1
    have hV_eq : upperTriInvAux U = V'.reindex e e := rfl
    have hU_eq : U = U'.reindex e e := by ext i j; simp [U']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; obtain ⟨x | x, rfl⟩ := e.surjective i
      · rw [hV_eq]; dsimp only [V', Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hV_diag x
      · rw [hV_eq]; simp [V', e]
    · intro i j hij
      obtain ⟨x | x, rfl⟩ := e.surjective i <;> obtain ⟨y | y, rfl⟩ := e.surjective j
      · rw [hV_eq]; dsimp only [V', Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
        exact hV_zero x y hij
      · have hx : x.1 < n := x.isLt; have hlt : n + y.1 < x.1 := hij; omega
      · rw [hV_eq]; simp [V', e]
      · exfalso; rw [Fin.eq_zero x, Fin.eq_zero y] at hij; exact lt_irrefl _ hij
    · have hmul' : U' * V' = 1 := by
        rw [hU']; simp only [V', Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
          Matrix.zero_mul, add_zero, zero_add]
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hUV, Matrix.one_mul,
          neg_add_cancel, Matrix.fromBlocks_one]
      rw [hV_eq, hU_eq, ← reindex_mul, hmul', reindex_one]
    · have hmul' : V' * U' = 1 := by
        rw [hU']; simp only [V', Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
          Matrix.zero_mul, add_zero, zero_add]
        rw [Matrix.neg_mul, hVU, add_neg_cancel, Matrix.fromBlocks_one]
      rw [hV_eq, hU_eq, ← reindex_mul, hmul', reindex_one]

/-- Hofer's explicit block reduction of `H₂^{(2 ^ k - 1 + l)}` (`1 ≤ k`, `1 ≤ l < 2 ^ k`) to
`diag(H₂^{(2 ^ k - l)}, J_{2l - 1})` via unit-determinant matrices `E_L` and `E_R`. -/
theorem catalanHankelModTwo_block_reduction {k l n : ℕ}
    (hk : 1 ≤ k) (hl1 : 1 ≤ l) (hl2 : l < 2 ^ k) (hn : n = 2 ^ k - 1 + l) :
    ∃ E_L E_R : Matrix (Fin n) (Fin n) ℤ,
      E_L.det = 1 ∧ E_R.det = 1 ∧
      E_L * principalSubmatrix catalanHankelModTwo n * E_R =
        (Matrix.fromBlocks (principalSubmatrix catalanHankelModTwo (2 ^ k - l)) 0 0
          (antiDiagId (2 * l - 1))).reindex
          (finSumFinEquiv.trans (finCongr (by omega)))
          (finSumFinEquiv.trans (finCongr (by omega))) := by
  set p := 2 ^ k - l; set q := 2 * l - 1
  have hpq : p + q = n := by omega
  let e : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hpq)
  let M' := (principalSubmatrix catalanHankelModTwo n).reindex e.symm e.symm
  let A := Matrix.toBlocks₁₁ M'; let B := Matrix.toBlocks₁₂ M'; let D := Matrix.toBlocks₂₂ M'
  have hA_eq : A = principalSubmatrix catalanHankelModTwo p := by
    ext i j; dsimp only [A, M', Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]; simp [e]
  have hsymm : Matrix.toBlocks₂₁ M' = Bᵀ := by
    ext u i; dsimp only [B, M', Matrix.toBlocks₂₁, Matrix.toBlocks₁₂, Matrix.transpose_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]; simp [e, add_comm]
  have hM'_eq : M' = Matrix.fromBlocks A B Bᵀ D := by
    rw [← hsymm]; exact (Matrix.fromBlocks_toBlocks M').symm
  let J := antiDiagId q; let U := D * J
  have hU_diag : ∀ u, U u u = 1 := by
    intro u; have hu : u.1 < q := u.isLt; dsimp only [U, J]; rw [antiDiagId_mul_apply]
    dsimp only [D, M', Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    simp only [e, Equiv.symm_trans, Equiv.trans_apply, finCongr_symm, Equiv.symm_symm,
      finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      principalSubmatrix_apply]
    exact (catalanHankelModTwo_apply_eq_one_iff _ _).mpr ⟨k + 1, by omega, by rw [pow_succ']; omega⟩
  have hU_zero : ∀ u v, v < u → U u v = 0 := by
    intro u v hvu; have hu : u.1 < q := u.isLt; have hv : v.1 < q := v.isLt
    have hvu' : v.1 < u.1 := hvu
    dsimp only [U, J]; rw [antiDiagId_mul_apply]
    dsimp only [D, M', Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    simp only [e, Equiv.symm_trans, Equiv.trans_apply, finCongr_symm, Equiv.symm_symm,
      finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      principalSubmatrix_apply, catalanHankelModTwo_apply]
    exact catalanHankelModTwo_eq_zero_between (k := k + 1) (by rw [pow_succ']; omega)
      (by rw [pow_succ' 2 (k + 1), pow_succ']; omega)
  obtain ⟨hV_diag, hV_zero, hUV, hVU⟩ := upperTriInvAux_spec U hU_diag hU_zero
  set V := upperTriInvAux U
  have hDJV : D * (J * V) = 1 := by rw [← Matrix.mul_assoc, hUV]
  have hJVD : (J * V) * D = 1 := by
    calc (J * V) * D = (J * V) * (D * (J * J)) := by rw [antiDiagId_mul_antiDiagId, Matrix.mul_one]
      _ = J * (V * U) * J := by simp only [U, Matrix.mul_assoc]
      _ = 1 := by rw [hVU, Matrix.mul_one, antiDiagId_mul_antiDiagId]
  have hB_supp : ∀ (i : Fin p) (v : Fin q), l - 1 ≤ v.1 → B i v = 0 := by
    intro i v hv; have hi : i.1 < p := i.isLt; have hvlt : v.1 < q := v.isLt
    dsimp only [B, M', Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    simp only [e, Equiv.symm_trans, Equiv.trans_apply, finCongr_symm, Equiv.symm_symm,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd, principalSubmatrix_apply, catalanHankelModTwo_apply]
    exact catalanHankelModTwo_eq_zero_between (k := k) (by omega) (by rw [pow_succ']; omega)
  have hJV_zero : ∀ u v : Fin q, u.1 + v.1 + 1 < q → (J * V) u v = 0 := by
    intro u v huv; have hu : u.1 < q := u.isLt; rw [mul_antiDiagId_apply]
    exact hV_zero ⟨q - 1 - u.1, by omega⟩ v (by simp [Fin.lt_def]; omega)
  have hBJVB : B * (J * V) * Bᵀ = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : l - 1 ≤ v.1
    · rw [hB_supp j v hv, mul_zero]
    · have hsum0 : (∑ u : Fin q, B i u * ∑ w : Fin q, J u w * V w v) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          rw [← Matrix.mul_apply]
          by_cases hu : l - 1 ≤ u.1
          · rw [hB_supp i u hu, zero_mul]
          · rw [hJV_zero u v (by omega), mul_zero]
      rw [hsum0, zero_mul]
  let E_L' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ := Matrix.fromBlocks 1 (-B * (J * V)) 0 V
  let E_R' : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ := Matrix.fromBlocks 1 0 (-(J * V) * Bᵀ) 1
  refine ⟨E_L'.reindex e e, E_R'.reindex e e, ?_, ?_, ?_⟩
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_of_isUpperTriangular hV_zero]
    exact Finset.prod_eq_one fun u _ ↦ hV_diag u
  · rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
      mul_one]
  · have hM_eq : principalSubmatrix catalanHankelModTwo n = M'.reindex e e := by ext i j; simp [M']
    have hprod' : E_L' * M' * E_R' = Matrix.fromBlocks A 0 0 J := by
      rw [hM'_eq]; simp only [E_L', E_R', Matrix.fromBlocks_multiply, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add]
      have h12 : B + -B * (J * V) * D = 0 := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc B (J * V) D, hJVD, Matrix.mul_one,
          add_neg_cancel]
      have h21 : V * Bᵀ + V * D * (-(J * V) * Bᵀ) = 0 := by
        rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc V D ((J * V) * Bᵀ),
          ← Matrix.mul_assoc D (J * V) Bᵀ, hDJV, Matrix.one_mul, add_neg_cancel]
      have hVD : V * D = J :=
        calc V * D = V * (D * (J * J)) := by rw [antiDiagId_mul_antiDiagId, Matrix.mul_one]
          _ = (V * U) * J := by simp only [U, Matrix.mul_assoc]
          _ = J := by rw [hVU, Matrix.one_mul]
      rw [h12, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.neg_mul, hBJVB, neg_zero,
        add_zero, h21, hVD]
    rw [hM_eq, ← reindex_mul, ← reindex_mul, hprod', hA_eq]

/-- Every principal minor of `catalanHankelModTwo` equals `1` or `-1`. -/
theorem det_principalSubmatrix_catalanHankelModTwo (n : ℕ) :
    (principalSubmatrix catalanHankelModTwo n).det = 1 ∨
      (principalSubmatrix catalanHankelModTwo n).det = -1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl Matrix.det_isEmpty
    · set k := Nat.log 2 n
      have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn.ne'
      have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · rw [show n = 2 ^ 1 - 1 by rw [hk0] at hle hlt; omega]
        exact catalanHankelModTwo_two_pow_sub_one 1
      · by_cases htop : n = 2 ^ (k + 1) - 1
        · rw [htop]; exact catalanHankelModTwo_two_pow_sub_one (k + 1)
        · set l := n - (2 ^ k - 1); have hl1 : 1 ≤ l := by omega
          have hl2 : l < 2 ^ k := by rw [pow_succ'] at hlt; omega
          have hn_eq : n = 2 ^ k - 1 + l := by omega
          obtain ⟨E_L, E_R, hEL, hER, hred⟩ :=
            catalanHankelModTwo_block_reduction hk1 hl1 hl2 hn_eq
          have hdet := congrArg Matrix.det hred
          rw [Matrix.det_mul, Matrix.det_mul, hEL, hER, one_mul, mul_one,
            Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁] at hdet
          have hsub_lt : 2 ^ k - l < n := by omega
          rcases ih (2 ^ k - l) hsub_lt with hA | hA <;>
            rcases det_antiDiagId (2 * l - 1) with hJ | hJ <;>
            rw [hdet, hA, hJ] <;> norm_num

end ModTwoCatalanMinors

/-! ### 4. Unique LDU decomposition for finite and infinite integer matrices -/

section LDUDecomposition

/-- A square matrix over a linearly ordered index type is unit lower triangular if all diagonal
entries equal `1` and all entries strictly above the diagonal vanish. -/
def IsUnitLowerTriangular {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (L : Matrix ι ι R) : Prop := (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0

/-- Definitional formula for `IsUnitLowerTriangular`. -/
theorem isUnitLowerTriangular_def {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (L : Matrix ι ι R) :
    IsUnitLowerTriangular L = ((∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0) := rfl

/-- Characterization of `IsUnitLowerTriangular`. -/
@[simp, grind =]
theorem isUnitLowerTriangular_iff {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (L : Matrix ι ι R) :
    IsUnitLowerTriangular L ↔ (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0 := Iff.rfl

/-- A square matrix over a linearly ordered index type is unit upper triangular if all diagonal
entries equal `1` and all entries strictly below the diagonal vanish. -/
def IsUnitUpperTriangular {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (U : Matrix ι ι R) : Prop := (∀ i, U i i = 1) ∧ ∀ i j, j < i → U i j = 0

/-- Definitional formula for `IsUnitUpperTriangular`. -/
theorem isUnitUpperTriangular_def {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (U : Matrix ι ι R) :
    IsUnitUpperTriangular U = ((∀ i, U i i = 1) ∧ ∀ i j, j < i → U i j = 0) := rfl

/-- Characterization of `IsUnitUpperTriangular`. -/
@[simp, grind =]
theorem isUnitUpperTriangular_iff {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (U : Matrix ι ι R) :
    IsUnitUpperTriangular U ↔ (∀ i, U i i = 1) ∧ ∀ i j, j < i → U i j = 0 := Iff.rfl

/-- A square matrix is diagonal if all off-diagonal entries vanish. -/
def IsDiagonal {ι R : Type*} [Zero R] (D : Matrix ι ι R) : Prop := ∀ i j, i ≠ j → D i j = 0

/-- Definitional formula for `IsDiagonal`. -/
theorem isDiagonal_def {ι R : Type*} [Zero R] (D : Matrix ι ι R) :
    IsDiagonal D = ∀ i j, i ≠ j → D i j = 0 := rfl

/-- Characterization of `IsDiagonal`. -/
@[simp, grind =]
theorem isDiagonal_iff {ι R : Type*} [Zero R] (D : Matrix ι ι R) :
    IsDiagonal D ↔ ∀ i j, i ≠ j → D i j = 0 := Iff.rfl

private theorem isUnitLowerTriangular_transpose_iff {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (U : Matrix ι ι R) : IsUnitLowerTriangular Uᵀ ↔ IsUnitUpperTriangular U := by
  simp only [isUnitLowerTriangular_iff, isUnitUpperTriangular_iff, Matrix.transpose_apply]
  exact and_congr_right fun _ ↦ forall_comm

private theorem isUnitUpperTriangular_transpose_iff {ι R : Type*} [LinearOrder ι] [Zero R] [One R]
    (L : Matrix ι ι R) : IsUnitUpperTriangular Lᵀ ↔ IsUnitLowerTriangular L := by
  simp only [isUnitLowerTriangular_iff, isUnitUpperTriangular_iff, Matrix.transpose_apply]
  exact and_congr_right fun _ ↦ forall_comm

private theorem exists_inv_of_isUnitUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnitUpperTriangular U) : ∃ V : Matrix (Fin n) (Fin n) ℤ, U * V = 1 ∧ V * U = 1 :=
  ⟨upperTriInvAux U, (upperTriInvAux_spec U hU.1 hU.2).2.2⟩

private theorem exists_inv_of_isUnitLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ)
    (hL : IsUnitLowerTriangular L) :
    ∃ V : Matrix (Fin n) (Fin n) ℤ, L * V = 1 ∧ V * L = 1 := by
  obtain ⟨V, h1, h2⟩ :=
    exists_inv_of_isUnitUpperTriangular Lᵀ ((isUnitUpperTriangular_transpose_iff L).mpr hL)
  refine ⟨Vᵀ, ?_, ?_⟩
  · rw [← Matrix.transpose_transpose L, ← Matrix.transpose_mul, h2, Matrix.transpose_one]
  · rw [← Matrix.transpose_transpose L, ← Matrix.transpose_mul, h1, Matrix.transpose_one]

private theorem sq_eq_one_of_isDiagonal {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ)
    (hD : IsDiagonal D) (hpm : ∀ i, D i i = 1 ∨ D i i = -1) : D * D = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i]
  · split_ifs with hij
    · subst hij; rcases hpm i with h | h <;> simp [h]
    · rw [hD i j hij, mul_zero]
  · intro k _ hki; rw [hD i k hki.symm, zero_mul]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

private theorem det_of_isUnitLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ)
    (hL : IsUnitLowerTriangular L) : L.det = 1 :=
  (Matrix.det_of_isLowerTriangular L hL.2).trans (Finset.prod_eq_one fun i _ ↦ hL.1 i)

private theorem det_of_isUnitUpperTriangular {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hU : IsUnitUpperTriangular U) : U.det = 1 :=
  (Matrix.det_of_isUpperTriangular hU.2).trans (Finset.prod_eq_one fun i _ ↦ hU.1 i)

private theorem mul_ld_cancel_left {n m : ℕ} {L D : Matrix (Fin n) (Fin n) ℤ}
    {X Y : Matrix (Fin n) (Fin m) ℤ} (hL : IsUnitLowerTriangular L)
    (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1) (h : L * D * X = L * D * Y) : X = Y := by
  obtain ⟨L_inv, _, hL_inv⟩ := exists_inv_of_isUnitLowerTriangular L hL
  have hD_sq := sq_eq_one_of_isDiagonal D hD.1 hD.2
  have hinv : (D * L_inv) * (L * D) = 1 := by
    rw [Matrix.mul_assoc D L_inv (L * D), ← Matrix.mul_assoc L_inv L D, hL_inv,
      Matrix.one_mul, hD_sq]
  calc X = (D * L_inv) * (L * D) * X := by rw [hinv, Matrix.one_mul]
    _ = (D * L_inv) * (L * D * X) := Matrix.mul_assoc _ _ _
    _ = (D * L_inv) * (L * D * Y) := by rw [h]
    _ = Y := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

private theorem mul_du_cancel_right {n m : ℕ} {D U : Matrix (Fin n) (Fin n) ℤ}
    {X Y : Matrix (Fin m) (Fin n) ℤ} (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1)
    (hU : IsUnitUpperTriangular U) (h : X * D * U = Y * D * U) : X = Y := by
  obtain ⟨U_inv, hU_inv, _⟩ := exists_inv_of_isUnitUpperTriangular U hU
  have hD_sq := sq_eq_one_of_isDiagonal D hD.1 hD.2
  have hinv : (D * U) * (U_inv * D) = 1 := by
    rw [Matrix.mul_assoc D U (U_inv * D), ← Matrix.mul_assoc U U_inv D, hU_inv,
      Matrix.one_mul, hD_sq]
  calc X = X * ((D * U) * (U_inv * D)) := by rw [hinv, Matrix.mul_one]
    _ = (X * D * U) * (U_inv * D) := by simp only [Matrix.mul_assoc]
    _ = (Y * D * U) * (U_inv * D) := by rw [h]
    _ = Y := by simp only [Matrix.mul_assoc, hinv, Matrix.mul_one]

private theorem det_of_isDiagonal {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ) (hD : IsDiagonal D) :
    D.det = ∏ i : Fin n, D i i := by
  have hD_eq : D = Matrix.diagonal (fun i ↦ D i i) := by
    ext i j; by_cases hij : i = j <;> simp [hij, hD i j]
  rw [hD_eq, Matrix.det_diagonal]; simp

private theorem reindex_symm_isUnitLowerTriangular {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hL : IsUnitLowerTriangular L) :
    IsUnitLowerTriangular (Matrix.toBlocks₁₁ (L.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) ∧
      L.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks (Matrix.toBlocks₁₁ (L.reindex finSumFinEquiv.symm finSumFinEquiv.symm))
          0 (Matrix.toBlocks₂₁ (L.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) 1 := by
  refine ⟨⟨fun i ↦ hL.1 (Fin.castAdd 1 i),
    fun i j hij ↦ hL.2 (Fin.castAdd 1 i) (Fin.castAdd 1 j) hij⟩, ?_⟩
  ext (i | i) (j | j)
  · rfl
  · rw [Fin.eq_zero j]; exact hL.2 (Fin.castAdd 1 i) (Fin.last n) (by simp [Fin.lt_def])
  · rfl
  · rw [Fin.eq_zero i, Fin.eq_zero j]; exact hL.1 (Fin.last n)

private theorem reindex_symm_isUnitUpperTriangular {n : ℕ}
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (hU : IsUnitUpperTriangular U) :
    IsUnitUpperTriangular (Matrix.toBlocks₁₁ (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) ∧
      U.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks (Matrix.toBlocks₁₁ (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm))
          (Matrix.toBlocks₁₂ (U.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) 0 1 := by
  refine ⟨⟨fun i ↦ hU.1 (Fin.castAdd 1 i),
    fun i j hij ↦ hU.2 (Fin.castAdd 1 i) (Fin.castAdd 1 j) hij⟩, ?_⟩
  ext (i | i) (j | j)
  · rfl
  · rfl
  · rw [Fin.eq_zero i]; exact hU.2 (Fin.last n) (Fin.castAdd 1 j) (by simp [Fin.lt_def])
  · rw [Fin.eq_zero i, Fin.eq_zero j]; exact hU.1 (Fin.last n)

private theorem reindex_symm_isDiagonal {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hD : IsDiagonal D) :
    IsDiagonal (Matrix.toBlocks₁₁ (D.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) ∧
      D.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks (Matrix.toBlocks₁₁ (D.reindex finSumFinEquiv.symm finSumFinEquiv.symm))
          0 0 (Matrix.toBlocks₂₂ (D.reindex finSumFinEquiv.symm finSumFinEquiv.symm)) := by
  refine ⟨fun i j hij ↦ hD (Fin.castAdd 1 i) (Fin.castAdd 1 j) (fun h ↦ hij (by simpa using h)),
    ?_⟩
  ext (i | i) (j | j)
  · rfl
  · rw [Fin.eq_zero j]; exact hD (Fin.castAdd 1 i) (Fin.last n) (by simp [Fin.ext_iff]; omega)
  · rw [Fin.eq_zero i]; exact hD (Fin.last n) (Fin.castAdd 1 j) (by simp [Fin.ext_iff]; omega)
  · rfl

private theorem reindex_fromBlocks_isUnitLowerTriangular {n : ℕ}
    {L₁₁ : Matrix (Fin n) (Fin n) ℤ} {L₂₁ : Matrix (Fin 1) (Fin n) ℤ}
    (hL₁₁ : IsUnitLowerTriangular L₁₁) : IsUnitLowerTriangular
      ((Matrix.fromBlocks L₁₁ 0 L₂₁ 1).reindex finSumFinEquiv finSumFinEquiv) := by
  let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨x | x, rfl⟩ := e.surjective i
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hL₁₁.1 x
    · simp [e]
  · obtain ⟨x | x, rfl⟩ := e.surjective i <;> obtain ⟨y | y, rfl⟩ := e.surjective j
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hL₁₁.2 x y hij
    · simp [e]
    · have hy : y.1 < n := y.isLt; have hlt : n + x.1 < y.1 := hij; omega
    · exfalso; rw [Fin.eq_zero x, Fin.eq_zero y] at hij; exact lt_irrefl _ hij

private theorem reindex_fromBlocks_isUnitUpperTriangular {n : ℕ}
    {U₁₁ : Matrix (Fin n) (Fin n) ℤ} {U₁₂ : Matrix (Fin n) (Fin 1) ℤ}
    (hU₁₁ : IsUnitUpperTriangular U₁₁) : IsUnitUpperTriangular
      ((Matrix.fromBlocks U₁₁ U₁₂ 0 1).reindex finSumFinEquiv finSumFinEquiv) := by
  let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨x | x, rfl⟩ := e.surjective i
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hU₁₁.1 x
    · simp [e]
  · obtain ⟨x | x, rfl⟩ := e.surjective i <;> obtain ⟨y | y, rfl⟩ := e.surjective j
    · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hU₁₁.2 x y hij
    · have hx : x.1 < n := x.isLt; have hlt : n + y.1 < x.1 := hij; omega
    · simp [e]
    · exfalso; rw [Fin.eq_zero x, Fin.eq_zero y] at hij; exact lt_irrefl _ hij

private theorem reindex_fromBlocks_isDiagonal {n : ℕ}
    {D₁₁ : Matrix (Fin n) (Fin n) ℤ} {D₂₂ : Matrix (Fin 1) (Fin 1) ℤ}
    (hD₁₁ : IsDiagonal D₁₁) : IsDiagonal
      ((Matrix.fromBlocks D₁₁ 0 0 D₂₂).reindex finSumFinEquiv finSumFinEquiv) := by
  let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
  intro i j hij
  obtain ⟨x | x, rfl⟩ := e.surjective i <;> obtain ⟨y | y, rfl⟩ := e.surjective j
  · dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]
    exact hD₁₁ x y (fun h ↦ hij (congrArg e (congrArg Sum.inl h)))
  · simp [e]
  · simp [e]
  · exact False.elim (hij (congrArg e (by rw [Fin.eq_zero x, Fin.eq_zero y])))

private theorem eq_of_reindex_symm_eq {α β R : Type*} (e : α ≃ β) {A B : Matrix β β R}
    (h : A.reindex e.symm e.symm = B.reindex e.symm e.symm) : A = B := by
  ext i j; simpa using congrFun (congrFun h (e.symm i)) (e.symm j)

private theorem ldu_fin_unique :
    ∀ {n : ℕ} (L₁ D₁ U₁ L₂ D₂ U₂ : Matrix (Fin n) (Fin n) ℤ),
      IsUnitLowerTriangular L₁ → (IsDiagonal D₁ ∧ ∀ i, D₁ i i = 1 ∨ D₁ i i = -1) →
      IsUnitUpperTriangular U₁ →
      IsUnitLowerTriangular L₂ → (IsDiagonal D₂ ∧ ∀ i, D₂ i i = 1 ∨ D₂ i i = -1) →
      IsUnitUpperTriangular U₂ → L₁ * D₁ * U₁ = L₂ * D₂ * U₂ → L₁ = L₂ ∧ D₁ = D₂ ∧ U₁ = U₂
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> ext i <;> exact Fin.elim0 i
  | n + 1, L₁, D₁, U₁, L₂, D₂, U₂, hL₁, hD₁, hU₁, hL₂, hD₂, hU₂, heq => by
    let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
    let L₁' := L₁.reindex e.symm e.symm; let D₁' := D₁.reindex e.symm e.symm
    let U₁' := U₁.reindex e.symm e.symm; let L₂' := L₂.reindex e.symm e.symm
    let D₂' := D₂.reindex e.symm e.symm; let U₂' := U₂.reindex e.symm e.symm
    obtain ⟨hL₁11, hL₁_fb⟩ := reindex_symm_isUnitLowerTriangular L₁ hL₁
    obtain ⟨hD₁11, hD₁_fb⟩ := reindex_symm_isDiagonal D₁ hD₁.1
    obtain ⟨hU₁11, hU₁_fb⟩ := reindex_symm_isUnitUpperTriangular U₁ hU₁
    obtain ⟨hL₂11, hL₂_fb⟩ := reindex_symm_isUnitLowerTriangular L₂ hL₂
    obtain ⟨hD₂11, hD₂_fb⟩ := reindex_symm_isDiagonal D₂ hD₂.1
    obtain ⟨hU₂11, hU₂_fb⟩ := reindex_symm_isUnitUpperTriangular U₂ hU₂
    have hD₁11_pm : ∀ i, Matrix.toBlocks₁₁ D₁' i i = 1 ∨ Matrix.toBlocks₁₁ D₁' i i = -1 :=
      fun i ↦ hD₁.2 (Fin.castAdd 1 i)
    have hD₂11_pm : ∀ i, Matrix.toBlocks₁₁ D₂' i i = 1 ∨ Matrix.toBlocks₁₁ D₂' i i = -1 :=
      fun i ↦ hD₂.2 (Fin.castAdd 1 i)
    have heq' : L₁' * D₁' * U₁' = L₂' * D₂' * U₂' := by
      rw [← reindex_mul, ← reindex_mul, heq, reindex_mul, reindex_mul]
    dsimp only [L₁', D₁', U₁', L₂', D₂', U₂', e] at heq'
    rw [hL₁_fb, hD₁_fb, hU₁_fb, hL₂_fb, hD₂_fb, hU₂_fb] at heq'
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add] at heq'
    obtain ⟨hL11, hD11, hU11⟩ := ldu_fin_unique _ _ _ _ _ _ hL₁11 ⟨hD₁11, hD₁11_pm⟩ hU₁11
      hL₂11 ⟨hD₂11, hD₂11_pm⟩ hU₂11 (congrArg Matrix.toBlocks₁₁ heq')
    have h12 : Matrix.toBlocks₁₁ L₁' * Matrix.toBlocks₁₁ D₁' * Matrix.toBlocks₁₂ U₁' =
        Matrix.toBlocks₁₁ L₂' * Matrix.toBlocks₁₁ D₂' * Matrix.toBlocks₁₂ U₂' :=
      congrArg Matrix.toBlocks₁₂ heq'
    rw [← hL11, ← hD11] at h12
    have hU12 := mul_ld_cancel_left hL₁11 ⟨hD₁11, hD₁11_pm⟩ h12
    have h21 : Matrix.toBlocks₂₁ L₁' * Matrix.toBlocks₁₁ D₁' * Matrix.toBlocks₁₁ U₁' =
        Matrix.toBlocks₂₁ L₂' * Matrix.toBlocks₁₁ D₂' * Matrix.toBlocks₁₁ U₂' :=
      congrArg Matrix.toBlocks₂₁ heq'
    rw [← hD11, ← hU11] at h21
    have hL21 := mul_du_cancel_right ⟨hD₁11, hD₁11_pm⟩ hU₁11 h21
    have h22 : Matrix.toBlocks₂₁ L₁' * Matrix.toBlocks₁₁ D₁' * Matrix.toBlocks₁₂ U₁' +
          Matrix.toBlocks₂₂ D₁' = Matrix.toBlocks₂₁ L₂' * Matrix.toBlocks₁₁ D₂' *
          Matrix.toBlocks₁₂ U₂' + Matrix.toBlocks₂₂ D₂' := congrArg Matrix.toBlocks₂₂ heq'
    rw [← hL21, ← hD11, ← hU12] at h22
    have hD22 := add_left_cancel h22
    refine ⟨eq_of_reindex_symm_eq e ?_, eq_of_reindex_symm_eq e ?_, eq_of_reindex_symm_eq e ?_⟩
    · dsimp only [e]; rw [hL₁_fb, hL₂_fb, hL11, hL21]
    · dsimp only [e]; rw [hD₁_fb, hD₂_fb, hD11, hD22]
    · dsimp only [e]; rw [hU₁_fb, hU₂_fb, hU11, hU12]

private theorem ldu_fin_exists :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ),
      (∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
        (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 ∨
        (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = -1) →
      ∃ L D U : Matrix (Fin n) (Fin n) ℤ, IsUnitLowerTriangular L ∧
        (IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1) ∧ IsUnitUpperTriangular U ∧ A = L * D * U
  | 0, _, _ => by
    refine ⟨1, 1, 1, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, ?_⟩
    ext i; exact Fin.elim0 i
  | n + 1, A, hmin => by
    let e := (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
    let A' := A.reindex e.symm e.symm
    let A₁₁ := Matrix.toBlocks₁₁ A'; let A₁₂ := Matrix.toBlocks₁₂ A'
    let A₂₁ := Matrix.toBlocks₂₁ A'; let A₂₂ := Matrix.toBlocks₂₂ A'
    obtain ⟨L₁₁, D₁₁, U₁₁, hL₁₁, ⟨hD₁₁, hD₁₁_pm⟩, hU₁₁, hA₁₁⟩ :=
      ldu_fin_exists A₁₁ (fun m hm hm1 ↦ hmin m (by omega) hm1)
    obtain ⟨L_inv, hL_inv1, _⟩ := exists_inv_of_isUnitLowerTriangular L₁₁ hL₁₁
    obtain ⟨U_inv, _, hU_inv2⟩ := exists_inv_of_isUnitUpperTriangular U₁₁ hU₁₁
    have hD_sq := sq_eq_one_of_isDiagonal D₁₁ hD₁₁ hD₁₁_pm
    let U₁₂ := D₁₁ * L_inv * A₁₂; let L₂₁ := A₂₁ * U_inv * D₁₁
    let D₂₂ := A₂₂ - L₂₁ * D₁₁ * U₁₂
    let L := (Matrix.fromBlocks L₁₁ 0 L₂₁ 1).reindex e e
    let D := (Matrix.fromBlocks D₁₁ 0 0 D₂₂).reindex e e
    let U := (Matrix.fromBlocks U₁₁ U₁₂ 0 1).reindex e e
    have hL : IsUnitLowerTriangular L := reindex_fromBlocks_isUnitLowerTriangular hL₁₁
    have hU : IsUnitUpperTriangular U := reindex_fromBlocks_isUnitUpperTriangular hU₁₁
    have hD_diag : IsDiagonal D := reindex_fromBlocks_isDiagonal hD₁₁
    have hA_eq : A = L * D * U := by
      have hprod' : Matrix.fromBlocks L₁₁ 0 L₂₁ 1 * Matrix.fromBlocks D₁₁ 0 0 D₂₂ *
          Matrix.fromBlocks U₁₁ U₁₂ 0 1 = A' := by
        simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
          Matrix.one_mul, add_zero, zero_add]
        have h12 : L₁₁ * D₁₁ * U₁₂ = A₁₂ := by
          calc L₁₁ * D₁₁ * (D₁₁ * L_inv * A₁₂)
              = L₁₁ * (D₁₁ * D₁₁) * L_inv * A₁₂ := by simp only [Matrix.mul_assoc]
            _ = A₁₂ := by rw [hD_sq, Matrix.mul_one, hL_inv1, Matrix.one_mul]
        have h21 : L₂₁ * D₁₁ * U₁₁ = A₂₁ := by
          calc (A₂₁ * U_inv * D₁₁) * D₁₁ * U₁₁
              = A₂₁ * U_inv * (D₁₁ * D₁₁) * U₁₁ := by simp only [Matrix.mul_assoc]
            _ = A₂₁ := by rw [hD_sq, Matrix.mul_one, Matrix.mul_assoc, hU_inv2, Matrix.mul_one]
        have h22 : L₂₁ * D₁₁ * U₁₂ + D₂₂ = A₂₂ := by dsimp [D₂₂]; abel
        rw [← hA₁₁, h12, h21, h22]; exact Matrix.fromBlocks_toBlocks A'
      have hA_re : A = A'.reindex e e := by ext i j; simp [A']
      rw [hA_re, ← hprod', reindex_mul, reindex_mul]
    have hD_det : D.det = (∏ i : Fin n, D₁₁ i i) * D₂₂ 0 0 := by
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
        det_of_isDiagonal D₁₁ hD₁₁, Matrix.det_fin_one]
    have hA_det : A.det = 1 ∨ A.det = -1 := hmin (n + 1) le_rfl (by omega)
    have hdet_eq : A.det = (∏ i : Fin n, D₁₁ i i) * D₂₂ 0 0 := by
      rw [hA_eq, Matrix.det_mul, Matrix.det_mul, det_of_isUnitLowerTriangular L hL,
        det_of_isUnitUpperTriangular U hU, one_mul, mul_one, hD_det]
    have hprod_pm : (∏ i : Fin n, D₁₁ i i) = 1 ∨ (∏ i : Fin n, D₁₁ i i) = -1 := by
      have hsq : (∏ i : Fin n, D₁₁ i i) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        exact Finset.prod_eq_one fun i _ ↦ by rcases hD₁₁_pm i with h | h <;> simp [h]
      exact sq_eq_one_iff.mp hsq
    have hD22_pm : D₂₂ 0 0 = 1 ∨ D₂₂ 0 0 = -1 := by
      rcases hprod_pm with hp | hp <;> rcases hA_det with ha | ha <;> rw [hp, ha] at hdet_eq
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hD_pm : ∀ i, D i i = 1 ∨ D i i = -1 := by
      intro i; obtain ⟨x | x, rfl⟩ := e.surjective i
      · dsimp only [D, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [e.symm_apply_apply, Matrix.fromBlocks_apply₁₁]; exact hD₁₁_pm x
      · rw [Fin.eq_zero x]; simpa [D, e] using hD22_pm
    exact ⟨L, D, U, hL, ⟨hD_diag, hD_pm⟩, hU, hA_eq⟩

/-- Existence and uniqueness of the unit-triangular `LDU` decomposition for any finite integer
matrix whose leading principal minors of orders `1 ≤ m ≤ n` all lie in `{1, -1}`. -/
theorem existsUnique_ldu_of_unit_principalMinors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hmin : ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
      (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 ∨
      (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = -1) :
    ∃! ldu : Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ × Matrix (Fin n) (Fin n) ℤ,
      IsUnitLowerTriangular ldu.1 ∧
      (IsDiagonal ldu.2.1 ∧ ∀ i, ldu.2.1 i i = 1 ∨ ldu.2.1 i i = -1) ∧
      IsUnitUpperTriangular ldu.2.2 ∧ A = ldu.1 * ldu.2.1 * ldu.2.2 := by
  obtain ⟨L, D, U, hL, hD, hU, hA⟩ := ldu_fin_exists A hmin
  refine ⟨(L, D, U), ⟨hL, hD, hU, hA⟩, ?_⟩
  rintro ⟨L', D', U'⟩ ⟨hL', hD', hU', hA'⟩
  obtain ⟨rfl, rfl, rfl⟩ := ldu_fin_unique L' D' U' L D U hL' hD' hU' hL hD hU (hA'.symm.trans hA)
  rfl

/-- If a finite integer matrix `A` is symmetric (`Aᵀ = A`) and admits a unit-triangular `LDU`
decomposition `A = L * D * U`, then `U = Lᵀ`. -/
theorem eq_transpose_of_ldu_of_isSymm {n : ℕ} {A L D U : Matrix (Fin n) (Fin n) ℤ}
    (hsymm : Aᵀ = A) (hL : IsUnitLowerTriangular L)
    (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1)
    (hU : IsUnitUpperTriangular U) (hA : A = L * D * U) : U = Lᵀ := by
  have hD_tr : Dᵀ = D := by
    ext i j; by_cases hij : i = j
    · subst hij; rfl
    · simp [Matrix.transpose_apply, hD.1 i j hij, hD.1 j i (Ne.symm hij)]
  have hA_tr : Uᵀ * D * Lᵀ = L * D * U := by
    calc Uᵀ * D * Lᵀ = Uᵀ * Dᵀ * Lᵀ := by rw [hD_tr]
      _ = (L * D * U)ᵀ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ := by rw [← hA]
      _ = L * D * U := hsymm.trans hA
  obtain ⟨_, _, h⟩ := ldu_fin_unique Uᵀ D Lᵀ L D U ((isUnitLowerTriangular_transpose_iff U).mpr hU)
    hD ((isUnitUpperTriangular_transpose_iff L).mpr hL) hL hD hU hA_tr
  exact h.symm

/-- Three-factor infinite matrix product `(L * D * U)_{i, j}` on `(ℕ × ℕ)`-matrices, given by
`∑ᶠ k, L_{i, k} * ∑ᶠ m, D_{k, m} * U_{m, j}`. -/
noncomputable def rowColMul3 {R : Type*} [Ring R] (L D U : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ ∑ᶠ k : ℕ, L i k * ∑ᶠ m : ℕ, D k m * U m j

/-- Definitional formula for `rowColMul3`. -/
theorem rowColMul3_def {R : Type*} [Ring R] (L D U : Matrix ℕ ℕ R) :
    rowColMul3 L D U = Matrix.of fun i j ↦ ∑ᶠ k : ℕ, L i k * ∑ᶠ m : ℕ, D k m * U m j := rfl

/-- Entry evaluation of `rowColMul3`. -/
@[simp, grind =]
theorem rowColMul3_apply {R : Type*} [Ring R] (L D U : Matrix ℕ ℕ R) (i j : ℕ) :
    rowColMul3 L D U i j = ∑ᶠ k : ℕ, L i k * ∑ᶠ m : ℕ, D k m * U m j := rfl

/-- Finite-sum evaluation of `rowColMul3` when `L` is lower triangular, `D` is diagonal, and `U`
is upper triangular. -/
theorem rowColMul3_apply_of_triangular {R : Type*} [Ring R] {L D U : Matrix ℕ ℕ R}
    (hL : ∀ i j : ℕ, i < j → L i j = 0) (hD : ∀ i j : ℕ, i ≠ j → D i j = 0)
    (hU : ∀ i j : ℕ, j < i → U i j = 0) (i j : ℕ) :
    rowColMul3 L D U i j = ∑ k ∈ Finset.range (min i j + 1), L i k * D k k * U k j := by
  rw [rowColMul3_apply]
  have hinner : ∀ k, (∑ᶠ m : ℕ, D k m * U m j) = D k k * U k j := fun k ↦
    finsum_eq_single _ k fun m hm ↦ by rw [hD k m (Ne.symm hm), zero_mul]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (min i j + 1))]
  · exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  · intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle; rcases lt_or_ge i k with hik | hjk
    · exact hk (by rw [hL i k hik, zero_mul])
    · exact hk (by rw [hU k j (by omega), mul_zero, mul_zero])

/-- Principal submatrices commute with `rowColMul3` for lower-triangular `L`, diagonal `D`, and
upper-triangular `U`. -/
theorem principalSubmatrix_rowColMul3_of_triangular {R : Type*} [Ring R] {L D U : Matrix ℕ ℕ R}
    (hL : ∀ i j : ℕ, i < j → L i j = 0) (hD : ∀ i j : ℕ, i ≠ j → D i j = 0)
    (hU : ∀ i j : ℕ, j < i → U i j = 0) (n : ℕ) :
    principalSubmatrix (rowColMul3 L D U) n =
      principalSubmatrix L n * principalSubmatrix D n * principalSubmatrix U n := by
  ext i j; have hi : i.1 < n := i.isLt; have hj : j.1 < n := j.isLt
  rw [principalSubmatrix_apply, rowColMul3_apply_of_triangular hL hD hU i.1 j.1]
  simp only [Matrix.mul_apply, principalSubmatrix_apply]
  have hinner : ∀ k : Fin n,
      (∑ m : Fin n, L i.1 m.1 * D m.1 k.1) = L i.1 k.1 * D k.1 k.1 := fun k ↦
    Finset.sum_eq_single k (fun m _ hm ↦ by rw [hD m.1 k.1 (Fin.val_injective.ne hm), mul_zero])
      fun hk ↦ False.elim (hk (Finset.mem_univ k))
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ L i.1 k * D k k * U k j.1) n]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range] at hk; rcases lt_or_ge i.1 k with hik | hjk
  · rw [hL i.1 k hik, zero_mul, zero_mul]
  · rw [hU k j.1 (by omega), mul_zero]

private theorem principalSubmatrix_isUnitLowerTriangular {L : Matrix ℕ ℕ ℤ}
    (hL : IsUnitLowerTriangular L) (n : ℕ) : IsUnitLowerTriangular (principalSubmatrix L n) :=
  ⟨fun i ↦ by simpa using hL.1 i.1, fun i j hij ↦ by simpa using hL.2 i.1 j.1 hij⟩

private theorem principalSubmatrix_isDiagonal {D : Matrix ℕ ℕ ℤ}
    (hD : IsDiagonal D) (n : ℕ) : IsDiagonal (principalSubmatrix D n) :=
  fun i j hij ↦ by simpa using hD i.1 j.1 (Fin.val_injective.ne hij)

private theorem principalSubmatrix_isUnitUpperTriangular {U : Matrix ℕ ℕ ℤ}
    (hU : IsUnitUpperTriangular U) (n : ℕ) : IsUnitUpperTriangular (principalSubmatrix U n) :=
  ⟨fun i ↦ by simpa using hU.1 i.1, fun i j hij ↦ by simpa using hU.2 i.1 j.1 hij⟩

private theorem submatrix_castLE_mul_ldu {n m : ℕ} (hnm : n ≤ m)
    {L D U : Matrix (Fin m) (Fin m) ℤ}
    (hL : IsUnitLowerTriangular L) (hD : IsDiagonal D) :
    (L * D * U).submatrix (Fin.castLE hnm) (Fin.castLE hnm) =
      L.submatrix (Fin.castLE hnm) (Fin.castLE hnm) *
        D.submatrix (Fin.castLE hnm) (Fin.castLE hnm) *
        U.submatrix (Fin.castLE hnm) (Fin.castLE hnm) := by
  ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hinner1 : ∀ k : Fin m,
      (∑ x : Fin m, L (Fin.castLE hnm i) x * D x k) = L (Fin.castLE hnm i) k * D k k := fun k ↦
    Finset.sum_eq_single k (fun x _ hx ↦ by rw [hD x k hx, mul_zero])
      fun hk ↦ False.elim (hk (Finset.mem_univ k))
  have hinner2 : ∀ k : Fin n,
      (∑ x : Fin n, L (Fin.castLE hnm i) (Fin.castLE hnm x) *
        D (Fin.castLE hnm x) (Fin.castLE hnm k)) =
      L (Fin.castLE hnm i) (Fin.castLE hnm k) * D (Fin.castLE hnm k) (Fin.castLE hnm k) := fun k ↦
    Finset.sum_eq_single k (fun x _ hx ↦
      by rw [hD (Fin.castLE hnm x) (Fin.castLE hnm k) (fun h ↦ hx (by simpa using h)), mul_zero])
      fun hk ↦ False.elim (hk (Finset.mem_univ k))
  simp_rw [hinner1, hinner2]
  rw [← Finset.sum_image (f := fun y : Fin m ↦ L (Fin.castLE hnm i) y * D y y *
      U y (Fin.castLE hnm j)) (g := Fin.castLE hnm) (fun _ _ _ _ h ↦ by simpa using h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  have hnk : n ≤ k.1 := by
    by_contra hlt
    exact hk (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  rw [hL.2 (Fin.castLE hnm i) k (by simp [Fin.lt_def]; omega), zero_mul, zero_mul]

private theorem principalSubmatrix_of_compat (F : ∀ n, Matrix (Fin n) (Fin n) ℤ)
    (h_compat : ∀ {n m : ℕ} (h : n ≤ m),
      (F m).submatrix (Fin.castLE h) (Fin.castLE h) = F n) (n : ℕ) :
    principalSubmatrix (Matrix.of fun i j ↦ F (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩) n =
      F n := by
  ext i j; have hle : max i.1 j.1 + 1 ≤ n := by omega
  have hc := congrFun (congrFun (h_compat hle) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  simpa [principalSubmatrix_apply] using hc.symm

/-- Existence and uniqueness of the unit-triangular `LDU` decomposition for any infinite
`(ℕ × ℕ)`-matrix over `ℤ` whose principal minors of orders `n ≥ 1` all lie in `{1, -1}`. -/
theorem existsUnique_ldu_infinite_of_unit_principalMinors (A : Matrix ℕ ℕ ℤ)
    (hmin : ∀ n ≥ 1, (principalSubmatrix A n).det = 1 ∨ (principalSubmatrix A n).det = -1) :
    ∃! ldu : Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ, IsUnitLowerTriangular ldu.1 ∧
      (IsDiagonal ldu.2.1 ∧ ∀ i, ldu.2.1 i i = 1 ∨ ldu.2.1 i i = -1) ∧
      IsUnitUpperTriangular ldu.2.2 ∧ rowColMul3 ldu.1 ldu.2.1 ldu.2.2 = A := by
  classical
  have hfin : ∀ n : ℕ, ∃ L D U : Matrix (Fin n) (Fin n) ℤ,
      IsUnitLowerTriangular L ∧ (IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1) ∧
      IsUnitUpperTriangular U ∧ principalSubmatrix A n = L * D * U :=
    fun n ↦ ldu_fin_exists (principalSubmatrix A n) fun m _ hm1 ↦ hmin m hm1
  let L_fin := fun n ↦ (hfin n).choose
  let D_fin := fun n ↦ (hfin n).choose_spec.choose
  let U_fin := fun n ↦ (hfin n).choose_spec.choose_spec.choose
  have h_spec : ∀ n, IsUnitLowerTriangular (L_fin n) ∧
      (IsDiagonal (D_fin n) ∧ ∀ i, D_fin n i i = 1 ∨ D_fin n i i = -1) ∧
      IsUnitUpperTriangular (U_fin n) ∧ principalSubmatrix A n = L_fin n * D_fin n * U_fin n :=
    fun n ↦ (hfin n).choose_spec.choose_spec.choose_spec
  have h_compat : ∀ {n m : ℕ} (hnm : n ≤ m),
      (L_fin m).submatrix (Fin.castLE hnm) (Fin.castLE hnm) = L_fin n ∧
      (D_fin m).submatrix (Fin.castLE hnm) (Fin.castLE hnm) = D_fin n ∧
      (U_fin m).submatrix (Fin.castLE hnm) (Fin.castLE hnm) = U_fin n := by
    intro n m hnm; obtain ⟨hLm, hDm, hUm, hAm⟩ := h_spec m; obtain ⟨hLn, hDn, hUn, hAn⟩ := h_spec n
    refine ldu_fin_unique _ _ _ (L_fin n) (D_fin n) (U_fin n)
      ⟨fun i ↦ hLm.1 _, fun i j hij ↦ hLm.2 _ _ hij⟩
      ⟨fun i j hij ↦ hDm.1 _ _ (fun h ↦ hij (by simpa using h)), fun i ↦ hDm.2 _⟩
      ⟨fun i ↦ hUm.1 _, fun i j hij ↦ hUm.2 _ _ hij⟩ hLn hDn hUn ?_
    rw [← submatrix_castLE_mul_ldu hnm hLm hDm.1, ← hAm, ← hAn]; rfl
  let L : Matrix ℕ ℕ ℤ := Matrix.of fun i j ↦ L_fin (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
  let D : Matrix ℕ ℕ ℤ := Matrix.of fun i j ↦ D_fin (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
  let U : Matrix ℕ ℕ ℤ := Matrix.of fun i j ↦ U_fin (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
  have hsub_L := principalSubmatrix_of_compat L_fin fun h ↦ (h_compat h).1
  have hsub_D := principalSubmatrix_of_compat D_fin fun h ↦ (h_compat h).2.1
  have hsub_U := principalSubmatrix_of_compat U_fin fun h ↦ (h_compat h).2.2
  have hL : IsUnitLowerTriangular L := by
    refine ⟨fun i ↦ by simpa [L] using (h_spec (max i i + 1)).1.1 ⟨i, by omega⟩,
      fun i j hij ↦ by
        simpa [L] using (h_spec (max i j + 1)).1.2 ⟨i, by omega⟩ ⟨j, by omega⟩ (by simpa using hij)⟩
  have hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1 := by
    refine ⟨fun i j hij ↦ by
      simpa [D] using (h_spec (max i j + 1)).2.1.1 ⟨i, by omega⟩ ⟨j, by omega⟩
        (by simpa [Fin.ext_iff] using hij),
      fun i ↦ by simpa [D] using (h_spec (max i i + 1)).2.1.2 ⟨i, by omega⟩⟩
  have hU : IsUnitUpperTriangular U := by
    refine ⟨fun i ↦ by simpa [U] using (h_spec (max i i + 1)).2.2.1.1 ⟨i, by omega⟩,
      fun i j hij ↦ ?_⟩
    have h := (h_spec (max i j + 1)).2.2.1.2 ⟨i, by omega⟩ ⟨j, by omega⟩ (by simpa using hij)
    simpa [U] using h
  have hmul : rowColMul3 L D U = A := by
    ext i j; let n := max i j + 1
    have hpr := congrFun (congrFun
      (principalSubmatrix_rowColMul3_of_triangular hL.2 hD.1 hU.2 n) ⟨i, by omega⟩) ⟨j, by omega⟩
    rw [hsub_L, hsub_D, hsub_U, ← (h_spec n).2.2.2] at hpr; simpa using hpr
  refine ⟨(L, D, U), ⟨hL, hD, hU, hmul⟩, ?_⟩
  rintro ⟨L', D', U'⟩ ⟨hL', hD', hU', hmul'⟩
  have h_eq_fin : ∀ n, principalSubmatrix L' n = principalSubmatrix L n ∧
      principalSubmatrix D' n = principalSubmatrix D n ∧
      principalSubmatrix U' n = principalSubmatrix U n := fun n ↦
    ldu_fin_unique _ _ _ _ _ _ (principalSubmatrix_isUnitLowerTriangular hL' n)
      ⟨principalSubmatrix_isDiagonal hD'.1 n, fun i ↦ by simpa using hD'.2 i.1⟩
      (principalSubmatrix_isUnitUpperTriangular hU' n)
      (principalSubmatrix_isUnitLowerTriangular hL n)
      ⟨principalSubmatrix_isDiagonal hD.1 n, fun i ↦ by simpa using hD.2 i.1⟩
      (principalSubmatrix_isUnitUpperTriangular hU n) (by
        rw [← principalSubmatrix_rowColMul3_of_triangular hL'.2 hD'.1 hU'.2 n,
          ← principalSubmatrix_rowColMul3_of_triangular hL.2 hD.1 hU.2 n, hmul', hmul])
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext i j
  · simpa using congrFun (congrFun (h_eq_fin (max i j + 1)).1 ⟨i, by omega⟩) ⟨j, by omega⟩
  · simpa using congrFun (congrFun (h_eq_fin (max i j + 1)).2.1 ⟨i, by omega⟩) ⟨j, by omega⟩
  · simpa using congrFun (congrFun (h_eq_fin (max i j + 1)).2.2 ⟨i, by omega⟩) ⟨j, by omega⟩

/-- If an infinite `(ℕ × ℕ)`-matrix `A` over `ℤ` is symmetric (`Aᵀ = A`) and admits a
unit-triangular `LDU` decomposition `rowColMul3 L D U = A`, then `U = Lᵀ`. -/
theorem eq_transpose_of_ldu_infinite_of_isSymm {A L D U : Matrix ℕ ℕ ℤ}
    (hsymm : Aᵀ = A) (hL : IsUnitLowerTriangular L)
    (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1)
    (hU : IsUnitUpperTriangular U) (hA : rowColMul3 L D U = A) : U = Lᵀ := by
  ext i j; let n := max i j + 1
  have hpr : principalSubmatrix A n =
      principalSubmatrix L n * principalSubmatrix D n * principalSubmatrix U n := by
    rw [← hA, principalSubmatrix_rowColMul3_of_triangular hL.2 hD.1 hU.2 n]
  have hsymm_n : (principalSubmatrix A n)ᵀ = principalSubmatrix A n := by
    ext x y; simpa using congrFun (congrFun hsymm x.1) y.1
  have hu := eq_transpose_of_ldu_of_isSymm hsymm_n (principalSubmatrix_isUnitLowerTriangular hL n)
    ⟨principalSubmatrix_isDiagonal hD.1 n, fun x ↦ by simpa using hD.2 x.1⟩
    (principalSubmatrix_isUnitUpperTriangular hU n) hpr
  simpa using congrFun (congrFun hu ⟨i, by omega⟩) ⟨j, by omega⟩

/-- Existence and uniqueness of the unit-triangular `LDU` decomposition of `catalanHankel` (`H₁`).
-/
theorem catalanHankel_existsUnique_ldu :
    ∃! ldu : Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ, IsUnitLowerTriangular ldu.1 ∧
      (IsDiagonal ldu.2.1 ∧ ∀ i, ldu.2.1 i i = 1 ∨ ldu.2.1 i i = -1) ∧
      IsUnitUpperTriangular ldu.2.2 ∧ rowColMul3 ldu.1 ldu.2.1 ldu.2.2 = catalanHankel :=
  existsUnique_ldu_infinite_of_unit_principalMinors catalanHankel
    fun n _ ↦ det_principalSubmatrix_catalanHankel n

/-- Symmetry of the `LDU` decomposition of `catalanHankel`: `U = Lᵀ`. -/
theorem catalanHankel_ldu_isSymm {L D U : Matrix ℕ ℕ ℤ} (hL : IsUnitLowerTriangular L)
    (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1)
    (hU : IsUnitUpperTriangular U) (hA : rowColMul3 L D U = catalanHankel) : U = Lᵀ :=
  eq_transpose_of_ldu_infinite_of_isSymm catalanHankel_transpose hL hD hU hA

/-- Existence and uniqueness of the unit-triangular `LDU` decomposition of `catalanHankelModTwo`
(`H₂`). -/
theorem catalanHankelModTwo_existsUnique_ldu :
    ∃! ldu : Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ × Matrix ℕ ℕ ℤ, IsUnitLowerTriangular ldu.1 ∧
      (IsDiagonal ldu.2.1 ∧ ∀ i, ldu.2.1 i i = 1 ∨ ldu.2.1 i i = -1) ∧
      IsUnitUpperTriangular ldu.2.2 ∧ rowColMul3 ldu.1 ldu.2.1 ldu.2.2 = catalanHankelModTwo :=
  existsUnique_ldu_infinite_of_unit_principalMinors catalanHankelModTwo
    fun n _ ↦ det_principalSubmatrix_catalanHankelModTwo n

/-- Symmetry of the `LDU` decomposition of `catalanHankelModTwo`: `U = Lᵀ`. -/
theorem catalanHankelModTwo_ldu_isSymm {L D U : Matrix ℕ ℕ ℤ} (hL : IsUnitLowerTriangular L)
    (hD : IsDiagonal D ∧ ∀ i, D i i = 1 ∨ D i i = -1)
    (hU : IsUnitUpperTriangular U) (hA : rowColMul3 L D U = catalanHankelModTwo) : U = Lᵀ :=
  eq_transpose_of_ldu_infinite_of_isSymm catalanHankelModTwo_transpose hL hD hU hA

end LDUDecomposition

/-! ### 5. Apwenian sequences -/

section Apwenian

/-- A `{0, 1}`-valued integer sequence `(c_k)_{k ≥ 0}` is Apwenian if every leading principal
minor of its Hankel matrix `(c_{i + j})_{i, j ≥ 0}` of order `n ≥ 1` is odd. -/
def IsApwenianSeq (c : ℕ → ℤ) : Prop :=
  (∀ k, c k = 0 ∨ c k = 1) ∧
    ∀ n ≥ 1, (principalSubmatrix (Matrix.of fun i j ↦ c (i + j)) n).det % 2 = 1

/-- Definitional formula for `IsApwenianSeq`. -/
theorem isApwenianSeq_def (c : ℕ → ℤ) :
    IsApwenianSeq c = ((∀ k, c k = 0 ∨ c k = 1) ∧
      ∀ n ≥ 1, (principalSubmatrix (Matrix.of fun i j ↦ c (i + j)) n).det % 2 = 1) := rfl

/-- Characterization of `IsApwenianSeq`. -/
@[simp, grind =]
theorem isApwenianSeq_iff (c : ℕ → ℤ) :
    IsApwenianSeq c ↔ (∀ k, c k = 0 ∨ c k = 1) ∧
      ∀ n ≥ 1, (principalSubmatrix (Matrix.of fun i j ↦ c (i + j)) n).det % 2 = 1 := Iff.rfl

/-- The modulo-2 alternating Catalan sequence `catalanSignedModTwoSeq` is an Apwenian sequence. -/
theorem isApwenianSeq_catalanSignedModTwoSeq : IsApwenianSeq catalanSignedModTwoSeq := by
  refine ⟨fun k ↦ catalanHankelModTwo_apply_zero_or_one k 0, fun n _ ↦ ?_⟩
  change (principalSubmatrix catalanHankelModTwo n).det % 2 = 1
  rcases det_principalSubmatrix_catalanHankelModTwo n with h | h <;> rw [h] <;> omega

end Apwenian

end Papers.arxiv_2502_01343
