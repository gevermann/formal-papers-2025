module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hebert Pérez-Rosés, "Asymptotic Analysis of
   Central Binomiacci Numbers", arXiv:2503.17462 (v1), https://arxiv.org/abs/2503.17462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum

/-!
# The Binomiacci Sequence

This module defines the shifted Fibonacci sequence `fibSeq` (`1, 1, 2, 3, 5, 8, ...`) and the
bivariate Binomiacci sequence `binomiacci k n` (OEIS A074829) via the Pascal-like recurrence with
Fibonacci boundary conditions, and establishes its symmetry, positivity, exponential growth bound,
and dynamic-programming verification for the small values in the paper's tables.

## Main declarations

- `Papers.arxiv_2503_17462.fibSeq`: shifted Fibonacci numbers `Nat.fib (j + 1)` starting at
  `1, 1, 2, 3, ...`.
- `Papers.arxiv_2503_17462.binomiacci`: bivariate Binomiacci numbers `B_{k,n}` defined by
  `binomiacci 0 n = fibSeq n`, `binomiacci k 0 = fibSeq k`, and
  `binomiacci (k + 1) (n + 1) = binomiacci (k + 1) n + binomiacci k (n + 1)`.
- `Papers.arxiv_2503_17462.binomiacci_symm`: symmetry `binomiacci k n = binomiacci n k`.
- `Papers.arxiv_2503_17462.binomiacci_le_two_pow`,
  `Papers.arxiv_2503_17462.centralBinomiacci_le_four_pow`: exponential bounds `B_{k,n} ≤ 2^(k+n)`
  and `B_{n,n} ≤ 4^n`.
- `Papers.arxiv_2503_17462.binomiacci_diagonal_table_values`: exact verification of `B_{n,n}`
  for `0 ≤ n ≤ 15`.

## Source correspondence

Formalizes Section 1 (`\label{sec:intro}`, recurrence `\label{eq:recurrence1}`, Table 1
`\label{tab:binomiacci1}`, Table 2 `\label{tab:binomiacci2}`) and the exact diagonal values in
Table 3 of `arXiv:2503.17462v1`
(`Binomiacci1A.tex`).

## Formalization Notes

In Table 1, the entry at `(k, n) = (0, 8)` is printed as `44` instead
of `F_8 = 34`, propagating `+10` into column `n = 8`. All formal theorems are unaffected.
-/

public section

namespace Papers.arxiv_2503_17462

/-! ### Shifted Fibonacci sequence -/

/-- Shifted Fibonacci sequence `F_j = Nat.fib (j + 1)`, satisfying `F_0 = 1`, `F_1 = 1`, and
`F_{j+2} = F_j + F_{j+1}`. -/
def fibSeq (j : ℕ) : ℕ := Nat.fib (j + 1)

/-- Unfolding formula for `fibSeq`. -/
theorem fibSeq_def (j : ℕ) : fibSeq j = Nat.fib (j + 1) := by rw [fibSeq]

/-- Base value `F_0 = 1`. -/
@[simp, grind =]
theorem fibSeq_zero : fibSeq 0 = 1 := by rw [fibSeq, Nat.fib_one]

/-- Base value `F_1 = 1`. -/
@[simp, grind =]
theorem fibSeq_one : fibSeq 1 = 1 := by rw [fibSeq, Nat.fib_two]

/-- Recurrence `F_{j+2} = F_j + F_{j+1}` for the shifted Fibonacci sequence. -/
@[simp, grind =]
theorem fibSeq_add_two (j : ℕ) : fibSeq (j + 2) = fibSeq j + fibSeq (j + 1) := by
  rw [fibSeq_def, fibSeq_def, fibSeq_def]; exact Nat.fib_add_two

/-- Difference identity `F_{k+1} - F_k = F_{k-1}` written without subtraction for `k = j + 1`. -/
theorem fibSeq_add_two_eq_add (j : ℕ) : fibSeq (j + 2) = fibSeq (j + 1) + fibSeq j := by
  rw [fibSeq_add_two, add_comm]

/-- Every term of `fibSeq` is strictly positive. -/
theorem fibSeq_pos (j : ℕ) : 0 < fibSeq j := by
  rw [fibSeq_def]; exact Nat.fib_pos.mpr (Nat.succ_pos j)

/-- Upper bound `F_j ≤ 2 ^ j` for all `j : ℕ`. -/
theorem fibSeq_le_two_pow (j : ℕ) : fibSeq j ≤ 2 ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j ih0 ih1 =>
    rw [fibSeq_add_two]
    calc fibSeq j + fibSeq (j + 1) ≤ 2 ^ j + 2 ^ (j + 1) := Nat.add_le_add ih0 ih1
      _ ≤ 2 ^ (j + 1) + 2 ^ (j + 1) :=
          Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)) _
      _ = 2 ^ (j + 2) := by rw [← two_mul, mul_comm, ← pow_succ]

/-! ### The bivariate Binomiacci sequence -/

/-- Bivariate Binomiacci numbers `B_{k,n}` defined by `B_{0,n} = F_n`, `B_{k,0} = F_k`, and
`B_{k,n} = B_{k,n-1} + B_{k-1,n}` for `k, n ≥ 1`. -/
def binomiacci : ℕ → ℕ → ℕ
  | 0, n => fibSeq n
  | k + 1, 0 => fibSeq (k + 1)
  | k + 1, n + 1 => binomiacci (k + 1) n + binomiacci k (n + 1)

/-- First boundary condition `B_{0,n} = F_n`. -/
@[simp, grind =]
theorem binomiacci_zero_left (n : ℕ) : binomiacci 0 n = fibSeq n := by rw [binomiacci]

/-- Second boundary condition `B_{k,0} = F_k`. -/
@[simp, grind =]
theorem binomiacci_zero_right (k : ℕ) : binomiacci k 0 = fibSeq k := by
  cases k <;> rw [binomiacci]

/-- Pascal-like interior recurrence `B_{k+1, n+1} = B_{k+1, n} + B_{k, n+1}`. -/
@[simp, grind =]
theorem binomiacci_succ_succ (k n : ℕ) :
    binomiacci (k + 1) (n + 1) = binomiacci (k + 1) n + binomiacci k (n + 1) := by
  rw [binomiacci]

/-- Every Binomiacci number is strictly positive. -/
theorem binomiacci_pos (k n : ℕ) : 0 < binomiacci k n := by
  induction k generalizing n with
  | zero => rw [binomiacci_zero_left]; exact fibSeq_pos n
  | succ k ihk =>
    induction n with
    | zero => rw [binomiacci_zero_right]; exact fibSeq_pos (k + 1)
    | succ n ihn =>
      rw [binomiacci_succ_succ]
      exact Nat.add_pos_left ihn _

/-- Symmetry `B_{k,n} = B_{n,k}` of the Binomiacci table. -/
theorem binomiacci_symm (k n : ℕ) : binomiacci k n = binomiacci n k := by
  induction k generalizing n with
  | zero => rw [binomiacci_zero_left, binomiacci_zero_right]
  | succ k ihk =>
    induction n with
    | zero => rw [binomiacci_zero_right, binomiacci_zero_left]
    | succ n ihn =>
      rw [binomiacci_succ_succ, binomiacci_succ_succ, ihn, ihk, add_comm]

/-- Exponential upper bound `B_{k,n} ≤ 2 ^ (k + n)` for all `k, n : ℕ`. -/
theorem binomiacci_le_two_pow (k n : ℕ) : binomiacci k n ≤ 2 ^ (k + n) := by
  induction k generalizing n with
  | zero => simpa using fibSeq_le_two_pow n
  | succ k ihk =>
    induction n with
    | zero => simpa using fibSeq_le_two_pow (k + 1)
    | succ n ihn =>
      rw [binomiacci_succ_succ]
      have h1 : binomiacci (k + 1) n ≤ 2 ^ (k + 1 + n) := ihn
      have h2 : binomiacci k (n + 1) ≤ 2 ^ (k + (n + 1)) := ihk (n + 1)
      have hexp : k + 1 + n = k + (n + 1) := by omega
      have hsum : k + 1 + (n + 1) = (k + (n + 1)) + 1 := by omega
      rw [hexp] at h1
      rw [hsum, pow_succ, mul_two]
      exact Nat.add_le_add h1 h2

/-- Central Binomiacci upper bound `B_{n,n} ≤ 4 ^ n` for all `n : ℕ`. -/
theorem centralBinomiacci_le_four_pow (n : ℕ) : binomiacci n n ≤ 4 ^ n := by
  have h := binomiacci_le_two_pow n n
  have hpow : (2 : ℕ) ^ (n + n) = 4 ^ n := by
    rw [← two_mul, pow_mul]
    norm_num
  exact h.trans_eq hpow

/-! ### Dynamic-programming evaluator and small table values -/

private def dpNextRowAux : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | _, _, _, [] => []
  | _k, n, leftVal, upVal :: rest =>
    let cur := leftVal + upVal
    cur :: dpNextRowAux _k (n + 1) cur rest

private def dpRow : ℕ → ℕ → List ℕ
  | 0, len => List.ofFn (fun i : Fin len ↦ fibSeq i.1)
  | _ + 1, 0 => []
  | k + 1, len + 1 =>
    let prev := dpRow k (len + 1)
    fibSeq (k + 1) :: dpNextRowAux (k + 1) 1 (fibSeq (k + 1)) prev.tail

private lemma length_dpNextRowAux (_k n leftVal : ℕ) (prev : List ℕ) :
    (dpNextRowAux _k n leftVal prev).length = prev.length := by
  induction prev generalizing n leftVal with
  | nil => rfl
  | cons u us ih => simp [dpNextRowAux, ih]

private lemma length_dpRow (k len : ℕ) : (dpRow k len).length = len := by
  induction k generalizing len with
  | zero => simp [dpRow]
  | succ k ih =>
    cases len with
    | zero => rfl
    | succ len =>
      simp only [dpRow, List.length_cons, length_dpNextRowAux, List.length_tail, ih]
      omega

private lemma dpNextRowAux_getElem {k start leftVal : ℕ} {prev : List ℕ}
    (hleft : leftVal = binomiacci k start)
    (hprev : ∀ j (hj : j < prev.length), prev[j] = binomiacci (k - 1) (start + 1 + j))
    (hk : 1 ≤ k) {j : ℕ} (hj : j < (dpNextRowAux k (start + 1) leftVal prev).length) :
    (dpNextRowAux k (start + 1) leftVal prev)[j] = binomiacci k (start + 1 + j) := by
  induction prev generalizing start leftVal j with
  | nil => simp [dpNextRowAux] at hj
  | cons u us ih =>
    have hu0 := hprev 0 (by simp)
    simp only [List.getElem_cons_zero] at hu0
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    cases j with
    | zero =>
      simp only [dpNextRowAux, List.getElem_cons_zero]
      rw [hleft, hu0]
      simp
    | succ j =>
      simp only [dpNextRowAux, List.getElem_cons_succ]
      have hcur : leftVal + u = binomiacci (k' + 1) (start + 1) := by
        rw [hleft, hu0]; exact (binomiacci_succ_succ k' start).symm
      have hj' : j < (dpNextRowAux (k' + 1) (start + 1 + 1) (leftVal + u) us).length := by
        simpa [dpNextRowAux] using hj
      have hres := ih hcur (fun m hm ↦ by
        have hm' := hprev (m + 1) (by simpa using Nat.succ_lt_succ hm)
        simp only [List.getElem_cons_succ] at hm'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm') hj'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma dpRow_getElem (k len j : ℕ) (hj : j < (dpRow k len).length) :
    (dpRow k len)[j] = binomiacci k j := by
  induction k generalizing len j with
  | zero =>
    simp [dpRow, binomiacci_zero_left]
  | succ k ih =>
    cases len with
    | zero => simp [dpRow] at hj
    | succ len =>
      cases j with
      | zero =>
        simp [dpRow, binomiacci_zero_right]
      | succ j =>
        simp only [dpRow, List.getElem_cons_succ]
        have hj' :
            j < (dpNextRowAux (k + 1) 1 (fibSeq (k + 1)) (dpRow k (len + 1)).tail).length := by
          simpa [dpRow] using hj
        refine dpNextRowAux_getElem (k := k + 1) (start := 0)
          (binomiacci_zero_right (k + 1)).symm ?_ (Nat.succ_pos k) hj' |>.trans ?_
        · intro m hm
          have hm1 : m + 1 < (dpRow k (len + 1)).length := by
            rw [List.length_tail] at hm
            omega
          rw [List.getElem_tail]
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
            ih (len + 1) (m + 1) hm1
        · simp [Nat.add_comm]

private lemma binomiacci_eq_dpRow_getElem (k n : ℕ) :
    binomiacci k n = (dpRow k (n + 1))[n]'(by rw [length_dpRow]; omega) :=
  (dpRow_getElem k (n + 1) n (by rw [length_dpRow]; omega)).symm

/-- Exact values of the central Binomiacci numbers `B_{n,n}` for `0 ≤ n ≤ 15`, together with the
boundary value `B_{0,8} = F_8 = 34`. -/
theorem binomiacci_diagonal_table_values :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map (fun n ↦ binomiacci n n) =
      [1, 2, 8, 30, 114, 436, 1676, 6468, 25040, 97190, 378050, 1473254,
        5750390, 22476090, 87958306, 344593314] ∧
    binomiacci 0 8 = 34 := by
  have h1 : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map
      (fun n ↦ (dpRow n (n + 1))[n]'(by rw [length_dpRow]; omega)) =
      [1, 2, 8, 30, 114, 436, 1676, 6468, 25040, 97190, 378050, 1473254,
        5750390, 22476090, 87958306, 344593314] := by
    decide
  simp_rw [← binomiacci_eq_dpRow_getElem] at h1
  exact ⟨h1, by rw [binomiacci_zero_left, fibSeq_def]; decide⟩

end Papers.arxiv_2503_17462
