module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regula Krapf, "Arrow-chasing in Pascal's
   triangle -- Visual proofs for summation formulas involving binomial coefficients",
   arXiv:2508.16388 (v1), https://arxiv.org/abs/2508.16388v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_16388.WeightRules

/-!
# Arrow-Chasing Proofs of Row and Basic Column Identities in Pascal's Triangle

This module formalizes the summation identities in Sections 1 and 2 (together with the Fibonacci
identities in Section 4) of Regula Krapf, *Arrow-chasing in Pascal's triangle -- Visual proofs
for summation formulas involving binomial coefficients* (`arXiv:2508.16388v1`), faithfully
following the paper's arrow-chasing weight-rule arguments.

## Main declarations

* `Papers.arxiv_2508_16388.row_sum`: row sum identity `\sum_{k=0}^n \binom{n}{k} = 2^n`.
* `Papers.arxiv_2508_16388.even_row_sum` and `Papers.arxiv_2508_16388.odd_row_sum`: half-row
  sums over even- and odd-indexed entries of row `n ≥ 1` (plus `n = 0` counterexample
  `half_row_sum_zero_counterexample`).
* `Papers.arxiv_2508_16388.hockey_stick`: hockey stick identity
  `\sum_{k=m}^n \binom{k}{m} = \binom{n+1}{m+1}`.
* `Papers.arxiv_2508_16388.weighted_row_sum`: linearly weighted row sum
  `\sum_{k=0}^n k \binom{n}{k} = n \cdot 2^{n-1}`.
* `Papers.arxiv_2508_16388.weighted_even_row_sum`,
  `Papers.arxiv_2508_16388.weighted_odd_row_sum`,
  `Papers.arxiv_2508_16388.weighted_even_row_sum_real`, and
  `Papers.arxiv_2508_16388.weighted_odd_row_sum_real`: weighted half-row sums for `n ≥ 3` in
  `ℕ` and for all `n ≥ 2` in `ℝ` (with boundary counterexamples at `n = 0, 1` in `ℝ` and `n = 2`
  in `ℕ`).
* `Papers.arxiv_2508_16388.lagrange_identity`: Lagrange's identity
  `\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}` (and counterexamples for printed `k = 1`).
* `Papers.arxiv_2508_16388.chu_vandermonde`: Chu–Vandermonde convolution identity.
* `Papers.arxiv_2508_16388.alternating_row_sum`,
  `Papers.arxiv_2508_16388.alternating_weighted_row_sum`,
  `Papers.arxiv_2508_16388.alternating_weighted_row_sum_ne_one`, and
  `Papers.arxiv_2508_16388.alternating_binomial_row_sum`: alternating row sums weighted by `1`,
  `k` (with `n = 1` counterexample), and `\binom{k}{m}`.
* `Papers.arxiv_2508_16388.binomial_theorem` and
  `Papers.arxiv_2508_16388.binomial_theorem_commSemiring`: binomial theorem proved via the
  upward weight rule.
* `Papers.arxiv_2508_16388.fibonacci_weighted_row_sum` and
  `Papers.arxiv_2508_16388.fibonacci_quarterly_challenge`: Fibonacci-weighted row sum
  `\sum_{k=0}^n \binom{n}{k} F_k = F_{2n}` and the Section 4 *Fibonacci Quarterly* identity.

## Source correspondence

* Section 1 (`Arrow_Chasing_arxiv.tex` lines 89–180): Theorem 1 (`thm:row sum`), half-row sums
  (`fig:half row sum`), Theorem 2 (`thm:hockey stick`).
* Section 2 (`Arrow_Chasing_arxiv.tex` lines 182–531): Theorem 3 (`thm:weighted binomial sum`),
  Theorem 4 (`thm:weighted row sum 2`), Theorem 5 (`thm:Lagrange`), Theorem 6 (Chu–Vandermonde),
  Theorem 7 (`thm:alternating sum`), alternating weighted row sum (`fig:alternating weighted row
  sum`), Theorem 8 (`thm:Alternating binomial row sum`), Theorem 9 (`thm:binomial theorem`).
* Section 4 (`Arrow_Chasing_arxiv.tex` lines 773–781): Fibonacci row identity and *Fibonacci
  Quarterly* challenge identity.

## Formalization Notes

* Section 1 half-row sums (`Arrow_Chasing_arxiv.tex`, line 120) tacitly require `n ≥ 1`, as
  `half_row_sum_zero_counterexample` verifies at `n = 0`.
* Theorem 4 (`Arrow_Chasing_arxiv.tex`, line 240) prints `k ∈ ℕ` (a typo for `n ∈ ℕ`) and
  tacitly requires `n ≥ 2` over `ℝ` (refuted at `n = 0, 1` in `ℝ` and `n = 2` in `ℕ`).
* Theorem 5 (`Arrow_Chasing_arxiv.tex`, line 281) prints lower limit `k = 1` rather than `k = 0`
  (false for all `n` by `lagrange_printed_statement_false_all`); `lagrange_identity` formalizes
  the corrected `k = 0` identity matching line 287.
* Section 2 alternating weighted row sum (`Arrow_Chasing_arxiv.tex`, line 392) omits `n ≠ 1`
  (refuted at `n = 1` by `alternating_weighted_row_sum_one_counterexample`); its proof on line 393
  uses `n > 1` (`alternating_weighted_row_sum`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2508_16388

open Finset

section Helpers

private lemma weighted_row_sum_step_nat (a : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ range (n + 2), a k * Nat.choose (n + 1) k =
      ∑ k ∈ range (n + 1), rowWeightStep a k * Nat.choose n k := by
  simpa only [Nat.cast_id] using weighted_row_sum_step a n

private lemma weighted_row_sum_iterate_nat (a : ℕ → ℕ) (n r : ℕ) :
    ∑ k ∈ range (n + r + 1), a k * Nat.choose (n + r) k =
      ∑ k ∈ range (n + 1), (rowWeightStep^[r] a) k * Nat.choose n k := by
  simpa only [Nat.cast_id] using weighted_row_sum_iterate a n r

private lemma sum_range_even_filter (g : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (if Even j then g (j / 2) else 0) =
      ∑ k ∈ range (n / 2 + 1), g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdiv1 : (n + 1) / 2 = m := by omega
      have hdiv0 : n / 2 = m - 1 := by omega
      have hm_pos : 1 ≤ m := by omega
      have hev : Even (n + 1) := ⟨m, hm⟩
      simp only [hev, ↓reduceIte, hdiv1, hdiv0]
      have hidx : m - 1 + 1 = m := by omega
      rw [hidx, sum_range_succ]
    · have hdiv1 : (n + 1) / 2 = m := by omega
      have hdiv0 : n / 2 = m := by omega
      have hnot : ¬Even (n + 1) := Nat.not_even_iff_odd.mpr ⟨m, hm⟩
      simp only [hnot, ↓reduceIte, hdiv1, hdiv0, add_zero]

private lemma sum_range_odd_filter (g : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (if Odd j then g (j / 2) else 0) =
      ∑ k ∈ range ((n + 1) / 2), g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdiv1 : (n + 1 + 1) / 2 = m := by omega
      have hdiv0 : (n + 1) / 2 = m := by omega
      have hnot : ¬Odd (n + 1) := Nat.not_odd_iff_even.mpr ⟨m, hm⟩
      simp only [hnot, ↓reduceIte, hdiv1, hdiv0, add_zero]
    · have hdiv1 : (n + 1 + 1) / 2 = m + 1 := by omega
      have hdiv0 : (n + 1) / 2 = m := by omega
      have hodd : Odd (n + 1) := ⟨m, hm⟩
      simp only [hodd, ↓reduceIte, hdiv1, hdiv0, sum_range_succ]

end Helpers

section Section1

/-- The sum of all entries in the `n`-th row of Pascal's triangle equals `2 ^ n`, proved by
applying the additive weight rule with unit weights so each entry in row `n` receives weight `2`
from row `n + 1`. -/
theorem row_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), Nat.choose n k = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := weighted_row_sum_step_nat (fun _ ↦ 1) n
    simp only [one_mul, rowWeightStep_apply, Nat.reduceAdd] at hstep
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx, hstep, ← mul_sum, ih, pow_succ']

/-- Summing the even-indexed entries in row `n ≥ 1` of Pascal's triangle yields `2 ^ (n - 1)`,
proved via one upward step of the additive weight rule to row `n - 1`. -/
theorem even_row_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n / 2 + 1), Nat.choose n (2 * k) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrew :
      ∑ k ∈ range ((1 + m) / 2 + 1), Nat.choose (1 + m) (2 * k) =
        ∑ j ∈ range (m + 2), (if Even j then 1 else 0) * Nat.choose (m + 1) j := by
    rw [Nat.add_comm 1 m, ← sum_range_even_filter (fun k ↦ Nat.choose (m + 1) (2 * k)) (m + 1)]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hj : 2 * (j / 2) = j := by omega
      have hev : Even j := ⟨r, hr⟩
      simp only [hev, ↓reduceIte, one_mul, hj]
    · have hnot : ¬Even j := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
      simp only [hnot, ↓reduceIte, zero_mul]
  rw [hrew, weighted_row_sum_step_nat (fun j ↦ if Even j then 1 else 0) m]
  have hunit : ∀ k, rowWeightStep (fun j ↦ if Even j then 1 else 0) k = 1 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp [rowWeightStep_apply, hk, hk1]
    · have hk0 : ¬Even k := Nat.not_even_iff_odd.mpr hk
      have hk1 : Even (k + 1) := hk.add_one
      simp [rowWeightStep_apply, hk0, hk1]
  simp only [hunit, one_mul, Nat.add_comm 1 m, Nat.add_sub_cancel]
  exact row_sum m

/-- Summing the odd-indexed entries in row `n ≥ 1` of Pascal's triangle yields `2 ^ (n - 1)`,
proved via one upward step of the additive weight rule to row `n - 1`. -/
theorem odd_row_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range ((n + 1) / 2), Nat.choose n (2 * k + 1) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrew :
      ∑ k ∈ range (((1 + m) + 1) / 2), Nat.choose (1 + m) (2 * k + 1) =
        ∑ j ∈ range (m + 2), (if Odd j then 1 else 0) * Nat.choose (m + 1) j := by
    rw [Nat.add_comm 1 m,
      ← sum_range_odd_filter (fun k ↦ Nat.choose (m + 1) (2 * k + 1)) (m + 1)]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬Odd j := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      simp only [hnot, ↓reduceIte, zero_mul]
    · have hj : 2 * (j / 2) + 1 = j := by omega
      have hodd : Odd j := ⟨r, hr⟩
      simp only [hodd, ↓reduceIte, one_mul, hj]
  rw [hrew, weighted_row_sum_step_nat (fun j ↦ if Odd j then 1 else 0) m]
  have hunit : ∀ k, rowWeightStep (fun j ↦ if Odd j then 1 else 0) k = 1 := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · have hk0 : ¬Odd k := Nat.not_odd_iff_even.mpr hk
      have hk1 : Odd (k + 1) := hk.add_one
      simp [rowWeightStep_apply, hk0, hk1]
    · have hk1 : ¬Odd (k + 1) := Nat.not_odd_iff_even.mpr hk.add_one
      simp [rowWeightStep_apply, hk, hk1]
  simp only [hunit, one_mul, Nat.add_comm 1 m, Nat.add_sub_cancel]
  exact row_sum m

/-- Counterexample showing the Section 1 half-row equality (`Arrow_Chasing_arxiv.tex` line 120)
fails at `n = 0` (`1 ≠ 0`). -/
theorem half_row_sum_zero_counterexample :
    ∑ k ∈ range (0 / 2 + 1), Nat.choose 0 (2 * k) ≠
      ∑ k ∈ range ((0 + 1) / 2), Nat.choose 0 (2 * k + 1) := by
  decide

/-- Counterexample showing the Section 1 even half-row identity (`Arrow_Chasing_arxiv.tex`
line 120) fails over `ℝ` at `n = 0` (`1 ≠ 1 / 2`). -/
theorem half_row_sum_real_zero_counterexample :
    ∑ k ∈ range (0 / 2 + 1), (Nat.choose 0 (2 * k) : ℝ) ≠ (2 : ℝ) ^ ((0 : ℤ) - 1) := by
  intro h
  norm_num at h

/-- The hockey stick identity: summing column `m` from row `m` to row `n` yields
`\binom{n + 1}{m + 1}`, proved by successive applications of Pascal's rule along column `m`. -/
theorem hockey_stick {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Icc m n, Nat.choose k m = Nat.choose (n + 1) (m + 1) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, add_comm, ← pascal_rule]

end Section1

section Section2

/-- Linearly weighted row sum `\sum_{k=0}^n k \binom{n}{k} = n \cdot 2^{n-1}`, proved by moving
upward to row `n - 1` via `rowWeightStep` and pairing symmetric entries `k` and `n - 1 - k`. -/
theorem weighted_row_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), k * Nat.choose n k = n * 2 ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hidx : m + 1 + 1 = m + 2 := by omega
    rw [hidx, weighted_row_sum_step_nat (fun k ↦ k) m]
    have hdouble :
        2 * ∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) k * Nat.choose m k =
          2 * ((m + 1) * 2 ^ m) := by
      have hflip :
          ∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) (m - k) * Nat.choose m (m - k) =
            ∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) k * Nat.choose m k :=
        Finset.sum_flip (fun k ↦ rowWeightStep (fun j ↦ j) k * Nat.choose m k)
      calc
        2 * ∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) k * Nat.choose m k
          = (∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) k * Nat.choose m k) +
              ∑ k ∈ range (m + 1), rowWeightStep (fun j ↦ j) (m - k) * Nat.choose m (m - k) := by
                rw [two_mul, hflip]
        _ = ∑ k ∈ range (m + 1),
              (rowWeightStep (fun j ↦ j) k + rowWeightStep (fun j ↦ j) (m - k)) *
                Nat.choose m k := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun k hk ↦ ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
              rw [Nat.choose_symm hkm, ← add_mul]
        _ = ∑ k ∈ range (m + 1), (2 * (m + 1)) * Nat.choose m k := by
              refine sum_congr rfl fun k hk ↦ ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
              simp only [rowWeightStep_apply]
              congr 1
              omega
        _ = 2 * ((m + 1) * 2 ^ m) := by
              rw [← mul_sum, row_sum m, mul_assoc]
    have h2 : (2 : ℕ) ≠ 0 := by decide
    simpa only [Nat.add_sub_cancel] using mul_left_cancel₀ h2 hdouble

/-- Weighted sum of odd-indexed entries in row `n ≥ 3`:
`\sum_{k \ge 0} k \binom{n}{2k + 1} = (n - 2) \cdot 2^{n - 3}`, proved by two upward steps of the
additive weight rule to row `n - 2`. -/
theorem weighted_odd_row_sum {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ range ((n + 1) / 2), k * Nat.choose n (2 * k + 1) = (n - 2) * 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrew :
      ∑ k ∈ range (((3 + m) + 1) / 2), k * Nat.choose (3 + m) (2 * k + 1) =
        ∑ j ∈ range ((m + 1) + 2 + 1),
          (if Odd j then j / 2 else 0) * Nat.choose ((m + 1) + 2) j := by
    have hidx : 3 + m = (m + 1) + 2 := by omega
    rw [hidx,
      ← sum_range_odd_filter (fun k ↦ k * Nat.choose ((m + 1) + 2) (2 * k + 1)) ((m + 1) + 2)]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬Odd j := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      simp only [hnot, ↓reduceIte, zero_mul]
    · have hj : 2 * (j / 2) + 1 = j := by omega
      have hodd : Odd j := ⟨r, hr⟩
      simp only [hodd, ↓reduceIte, hj]
  rw [hrew, weighted_row_sum_iterate_nat (fun j ↦ if Odd j then j / 2 else 0) (m + 1) 2]
  have hw2 : ∀ k, (rowWeightStep^[2] (fun j ↦ if Odd j then j / 2 else 0)) k = k := by
    intro k
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      rowWeightStep_apply]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h0 : ¬Odd k := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      have h1 : Odd (k + 1) := ⟨r, by omega⟩
      have h2 : ¬Odd (k + 2) := Nat.not_odd_iff_even.mpr ⟨r + 1, by omega⟩
      simp only [h0, h1, h2, ↓reduceIte]
      omega
    · have h0 : Odd k := ⟨r, hr⟩
      have h1 : ¬Odd (k + 1) := Nat.not_odd_iff_even.mpr ⟨r + 1, by omega⟩
      have h2 : Odd (k + 2) := ⟨r + 1, by omega⟩
      simp only [h0, h1, h2, ↓reduceIte]
      omega
  simp only [hw2]
  rw [weighted_row_sum (m + 1)]
  congr 1
  · omega
  · congr 1
    omega

/-- Weighted sum of even-indexed entries in row `n ≥ 3`:
`\sum_{k \ge 0} k \binom{n}{2k} = n \cdot 2^{n - 3}`, proved by two upward steps of the additive
weight rule to row `n - 2` (yielding weights `k + 1` in row `n - 2`). -/
theorem weighted_even_row_sum {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ range (n / 2 + 1), k * Nat.choose n (2 * k) = n * 2 ^ (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrew :
      ∑ k ∈ range ((3 + m) / 2 + 1), k * Nat.choose (3 + m) (2 * k) =
        ∑ j ∈ range ((m + 1) + 2 + 1),
          (if Even j then j / 2 else 0) * Nat.choose ((m + 1) + 2) j := by
    have hidx : 3 + m = (m + 1) + 2 := by omega
    rw [hidx,
      ← sum_range_even_filter (fun k ↦ k * Nat.choose ((m + 1) + 2) (2 * k)) ((m + 1) + 2)]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hj : 2 * (j / 2) = j := by omega
      have hev : Even j := ⟨r, hr⟩
      simp only [hev, ↓reduceIte, hj]
    · have hnot : ¬Even j := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
      simp only [hnot, ↓reduceIte, zero_mul]
  rw [hrew, weighted_row_sum_iterate_nat (fun j ↦ if Even j then j / 2 else 0) (m + 1) 2]
  have hw2 : ∀ k, (rowWeightStep^[2] (fun j ↦ if Even j then j / 2 else 0)) k = k + 1 := by
    intro k
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      rowWeightStep_apply]
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h0 : Even k := ⟨r, hr⟩
      have h1 : ¬Even (k + 1) := Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
      have h2 : Even (k + 2) := ⟨r + 1, by omega⟩
      simp only [h0, h1, h2, ↓reduceIte]
      omega
    · have h0 : ¬Even k := Nat.not_even_iff_odd.mpr ⟨r, hr⟩
      have h1 : Even (k + 1) := ⟨r + 1, by omega⟩
      have h2 : ¬Even (k + 2) := Nat.not_even_iff_odd.mpr ⟨r + 1, by omega⟩
      simp only [h0, h1, h2, ↓reduceIte]
      omega
  simp only [hw2, add_mul, one_mul, sum_add_distrib]
  rw [weighted_row_sum (m + 1), row_sum (m + 1)]
  have hpow : 3 + m - 3 = m := by omega
  rw [hpow]
  simp only [Nat.add_sub_cancel]
  rw [pow_succ']
  ring

/-- Real-valued weighted sum of even-indexed entries in row `n ≥ 2` of Pascal's triangle:
`\sum_{k \ge 0} k \binom{n}{2k} = n \cdot 2^{n - 3}` (covering `n = 2` without truncated
natural-number subtraction). -/
theorem weighted_even_row_sum_real {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ range (n / 2 + 1), (k : ℝ) * (Nat.choose n (2 * k) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num [Finset.sum_range_succ]
  · have hnat :
        (∑ k ∈ range (n / 2 + 1), (k : ℝ) * (Nat.choose n (2 * k) : ℝ)) =
          ((∑ k ∈ range (n / 2 + 1), k * Nat.choose n (2 * k) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hnat, weighted_even_row_sum hn3]
    have hexp : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    push_cast
    ring

/-- Real-valued weighted sum of odd-indexed entries in row `n ≥ 2` of Pascal's triangle:
`\sum_{k \ge 0} k \binom{n}{2k + 1} = (n - 2) \cdot 2^{n - 3}` (covering `n = 2` without truncated
natural-number subtraction). -/
theorem weighted_odd_row_sum_real {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ range ((n + 1) / 2), (k : ℝ) * (Nat.choose n (2 * k + 1) : ℝ) =
      ((n : ℝ) - 2) * (2 : ℝ) ^ ((n : ℤ) - 3) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have hnat :
        (∑ k ∈ range ((n + 1) / 2), (k : ℝ) * (Nat.choose n (2 * k + 1) : ℝ)) =
          ((∑ k ∈ range ((n + 1) / 2), k * Nat.choose n (2 * k + 1) : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hnat, weighted_odd_row_sum hn3]
    have hexp : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hexp, zpow_natCast, Nat.cast_mul, hsub]
    push_cast
    ring

/-- Sharp domain extension of `weighted_even_row_sum_real` to all `n ≠ 1` (covering `n = 0` as
well as `n ≥ 2`). -/
theorem weighted_even_row_sum_real_ne_one {n : ℕ} (hn : n ≠ 1) :
    ∑ k ∈ range (n / 2 + 1), (k : ℝ) * (Nat.choose n (2 * k) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 3) := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hgt
  · obtain rfl : n = 0 := by omega
    norm_num
  · exact absurd rfl hn
  · exact weighted_even_row_sum_real hgt

/-- Counterexample showing the even-index half of Theorem 4 (`Arrow_Chasing_arxiv.tex` line 242)
fails at `n = 1` over `ℝ` (`0 ≠ 1 / 4`). -/
theorem weighted_even_row_sum_real_one_counterexample :
    ∑ k ∈ range (1 / 2 + 1), (k : ℝ) * (Nat.choose 1 (2 * k) : ℝ) ≠
      (1 : ℝ) * (2 : ℝ) ^ ((1 : ℤ) - 3) := by
  intro h
  norm_num at h

/-- Counterexample showing the odd-index half of Theorem 4 (`Arrow_Chasing_arxiv.tex` line 242)
fails at `n = 0` over `ℝ` (`0 ≠ -1 / 4`). -/
theorem weighted_odd_row_sum_real_zero_counterexample :
    ∑ k ∈ range ((0 + 1) / 2), (k : ℝ) * (Nat.choose 0 (2 * k + 1) : ℝ) ≠
      ((0 : ℝ) - 2) * (2 : ℝ) ^ ((0 : ℤ) - 3) := by
  intro h
  norm_num at h

/-- Counterexample showing the odd-index half of Theorem 4 (`Arrow_Chasing_arxiv.tex` line 242)
fails at `n = 1` over `ℝ` (`0 ≠ -1 / 4`). -/
theorem weighted_odd_row_sum_real_one_counterexample :
    ∑ k ∈ range ((1 + 1) / 2), (k : ℝ) * (Nat.choose 1 (2 * k + 1) : ℝ) ≠
      ((1 : ℝ) - 2) * (2 : ℝ) ^ ((1 : ℤ) - 3) := by
  intro h
  norm_num at h

/-- Counterexample showing the `ℕ`-typed Theorem 4 even sum with truncated subtraction `2 ^ (n - 3)`
fails at `n = 2` (`1 ≠ 2`). -/
theorem weighted_even_row_sum_nat_two_counterexample :
    ∑ k ∈ range (2 / 2 + 1), k * Nat.choose 2 (2 * k) ≠ 2 * 2 ^ (2 - 3) := by
  decide

/-- Chu–Vandermonde convolution identity `\sum_{k=0}^l \binom{n}{k} \binom{m}{l - k} =
\binom{m + n}{l}`, proved by starting at `\binom{m + n}{l}` with unit weight and moving upward
`m` rows via `rowWeightStep`. -/
theorem chu_vandermonde (l m n : ℕ) :
    ∑ k ∈ range (l + 1), Nat.choose n k * Nat.choose m (l - k) = Nat.choose (m + n) l := by
  have hstart :
      Nat.choose (m + n) l =
        ∑ k ∈ range (n + m + 1), (if k = l then 1 else 0) * Nat.choose (n + m) k := by
    by_cases hlm : l ≤ n + m
    · rw [Finset.sum_eq_single l]
      · simp [Nat.add_comm m n]
      · intro b _ hbl
        simp [hbl]
      · intro hl
        exfalso
        exact hl (mem_range.mpr (by omega))
    · have hzero : Nat.choose (m + n) l = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbl : b ≠ l := by
        have := mem_range.mp hb
        omega
      simp [hbl]
  rw [hstart, weighted_row_sum_iterate_nat (fun j ↦ if j = l then 1 else 0) n m]
  have hw : ∀ k, (rowWeightStep^[m] (fun j ↦ if j = l then 1 else 0)) k =
      if k ≤ l then Nat.choose m (l - k) else 0 := by
    intro k
    rw [rowWeightStep_iterate_eq_sum]
    simp only [Nat.cast_id]
    by_cases hkl : k ≤ l
    · simp only [hkl, ↓reduceIte]
      by_cases hlm : l - k ≤ m
      · rw [Finset.sum_eq_single (l - k)]
        · have hk : k + (l - k) = l := by omega
          simp [hk]
        · intro b _ hbl
          have hk : k + b ≠ l := by omega
          simp [hk]
        · intro hmem
          exfalso
          exact hmem (mem_range.mpr (by omega))
      · have hzero : Nat.choose m (l - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hbm := mem_range.mp hb
        have hk : k + b ≠ l := by omega
        simp [hk]
    · simp only [hkl, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hk : k + b ≠ l := by omega
      simp [hk]
  simp only [hw]
  by_cases hln : l ≤ n
  · have hsub : range (l + 1) ⊆ range (n + 1) := by
      intro k hk
      rw [mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hk)
      simp [hkl, Nat.mul_comm]
    · intro k _ hkl
      have hkl' : ¬k ≤ l := fun h ↦ hkl (mem_range.mpr (by omega))
      simp [hkl']
  · have hsub : range (n + 1) ⊆ range (l + 1) := by
      intro k hk
      rw [mem_range] at hk ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≤ l := by
        have := mem_range.mp hk
        omega
      simp [hkl, Nat.mul_comm]
    · intro k _ hkn
      have hkn' : n < k := by
        rw [mem_range, not_lt] at hkn
        exact hkn
      simp [Nat.choose_eq_zero_of_lt hkn']

/-- Lagrange's identity `\sum_{k=0}^n \binom{n}{k}^2 = \binom{2n}{n}`, obtained from the upward
inverted-Pascal weight propagation of `\binom{2n}{n}` to row `n`. -/
theorem lagrange_identity (n : ℕ) :
    ∑ k ∈ range (n + 1), Nat.choose n k ^ 2 = Nat.choose (2 * n) n := by
  have hcv := chu_vandermonde n n n
  rw [two_mul, ← hcv]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.choose_symm hkn, sq]

/-- Exact evaluation of the sum starting at `k = 1` in Theorem 5 (`thm:Lagrange`,
`Arrow_Chasing_arxiv.tex` line 281): `\sum_{k=1}^n \binom{n}{k}^2 = \binom{2n}{n} - 1`. -/
theorem lagrange_sum_from_one (n : ℕ) :
    ∑ k ∈ Icc 1 n, Nat.choose n k ^ 2 = Nat.choose (2 * n) n - 1 := by
  have h0 := lagrange_identity n
  rw [range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
    Ico_add_one_right_eq_Icc] at h0
  simp only [Nat.choose_zero_right, one_pow, Nat.zero_add] at h0
  omega

/-- Concrete counterexample showing that Theorem 5 (`thm:Lagrange`, `Arrow_Chasing_arxiv.tex`
line 281) fails as printed with lower index `k = 1` at `n = 1` (`1 ≠ 2`). -/
theorem lagrange_printed_lower_limit_counterexample :
    ∑ k ∈ Icc 1 1, Nat.choose 1 k ^ 2 ≠ Nat.choose (2 * 1) 1 := by
  decide

/-- Negation of the printed universal statement of Theorem 5 (`thm:Lagrange`,
`Arrow_Chasing_arxiv.tex` line 281) with lower summation limit `k = 1`. -/
theorem lagrange_printed_statement_false :
    ¬ ∀ n : ℕ, ∑ k ∈ Icc 1 n, Nat.choose n k ^ 2 = Nat.choose (2 * n) n := by
  intro h
  exact lagrange_printed_lower_limit_counterexample (h 1)

/-- Theorem 5 (`thm:Lagrange`, `Arrow_Chasing_arxiv.tex` line 281) with printed lower limit `k = 1`
fails for every `n : ℕ`. -/
theorem lagrange_printed_statement_false_all (n : ℕ) :
    ∑ k ∈ Icc 1 n, Nat.choose n k ^ 2 ≠ Nat.choose (2 * n) n := by
  rw [lagrange_sum_from_one]
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  omega

/-- Alternating row sum `\sum_{k=0}^n (-1)^k \binom{n}{k} = 0` for `n > 0`, proved by one upward
step of `rowWeightStep` collapsing all weights in row `n - 1` to `0`. -/
theorem alternating_row_sum {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, weighted_row_sum_step (fun k ↦ (-1 : ℤ) ^ k) m]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [rowWeightStep_apply, pow_succ]

/-- Alternating linearly weighted row sum `\sum_{k=0}^n (-1)^k k \binom{n}{k} = 0` for `n > 1`,
proved by one upward step of `rowWeightStep` reducing to `alternating_row_sum` in row `n - 1`. -/
theorem alternating_weighted_row_sum {n : ℕ} (hn : 1 < n) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (k : ℤ) * (Nat.choose n k : ℤ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hidx : 2 + m = (m + 1) + 1 := by omega
  rw [hidx, weighted_row_sum_step (fun k ↦ (-1 : ℤ) ^ k * (k : ℤ)) (m + 1)]
  have hw : ∀ k, rowWeightStep (fun j ↦ (-1 : ℤ) ^ j * (j : ℤ)) k = -((-1 : ℤ) ^ k) := by
    intro k
    simp only [rowWeightStep_apply, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  simp only [hw, neg_mul, sum_neg_distrib, neg_eq_zero]
  exact alternating_row_sum (by omega)

/-- Sharp domain extension of `alternating_weighted_row_sum` to all `n ≠ 1` (covering `n = 0`
as well as `n > 1`). -/
theorem alternating_weighted_row_sum_ne_one {n : ℕ} (hn : n ≠ 1) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (k : ℤ) * (Nat.choose n k : ℤ) = 0 := by
  rcases Nat.lt_trichotomy n 1 with h0 | rfl | hgt
  · obtain rfl : n = 0 := by omega
    simp
  · exact absurd rfl hn
  · exact alternating_weighted_row_sum hgt

/-- Concrete counterexample showing that the Section 2 alternating weighted row sum
(`Arrow_Chasing_arxiv.tex` line 392) fails at `n = 1` (`-1 ≠ 0`). -/
theorem alternating_weighted_row_sum_one_counterexample :
    ∑ k ∈ range (1 + 1), (-1 : ℤ) ^ k * (k : ℤ) * (Nat.choose 1 k : ℤ) ≠ 0 := by
  decide

/-- Negation of the unrestricted Section 2 alternating weighted row sum over all `n : ℕ`. -/
theorem alternating_weighted_row_sum_printed_false :
    ¬ ∀ n : ℕ, ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (k : ℤ) * (Nat.choose n k : ℤ) = 0 := by
  intro h
  exact alternating_weighted_row_sum_one_counterexample (h 1)

private lemma rowWeightStep_alt_choose (r k : ℕ) :
    rowWeightStep (fun j ↦ (-1 : ℤ) ^ j * (Nat.choose j (r + 1) : ℤ)) k =
      -((-1 : ℤ) ^ k * (Nat.choose k r : ℤ)) := by
  simp only [rowWeightStep_apply, pascal_rule, Nat.cast_add, pow_succ]
  ring

private lemma rowWeightStep_iterate_alt_choose (m k : ℕ) :
    (rowWeightStep^[m] (fun j ↦ (-1 : ℤ) ^ j * (Nat.choose j m : ℤ))) k =
      (-1 : ℤ) ^ m * (-1 : ℤ) ^ k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply,
      show rowWeightStep (fun j ↦ (-1 : ℤ) ^ j * (Nat.choose j (m + 1) : ℤ)) =
        fun j ↦ -((-1 : ℤ) ^ j * (Nat.choose j m : ℤ)) from
          funext (rowWeightStep_alt_choose m)]
    have hneg : ∀ r (f : ℕ → ℤ) x, (rowWeightStep^[r] (fun j ↦ -f j)) x =
        -((rowWeightStep^[r] f) x) := by
      intro r
      induction r with
      | zero => intro f x; simp
      | succ r ihr =>
        intro f x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        simp only [rowWeightStep_apply, ihr]
        ring
    rw [hneg, ih]
    simp only [pow_succ]
    ring

/-- Alternating binomial-weighted row sum `\sum_{k=m}^n (-1)^k \binom{n}{k} \binom{k}{m} = 0` for
`m < n`, proved by iterating the upward weight rule `m` times to reach row `n - m ≥ 1`. -/
theorem alternating_binomial_row_sum {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Icc m n, (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * (Nat.choose k m : ℤ) = 0 := by
  have hfull :
      ∑ k ∈ Icc m n, (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * (Nat.choose k m : ℤ) =
        ∑ k ∈ range (n + 1),
          ((-1 : ℤ) ^ k * (Nat.choose k m : ℤ)) * (Nat.choose n k : ℤ) := by
    have hsub : Icc m n ⊆ range (n + 1) := by
      intro k hk
      rw [mem_Icc] at hk
      exact mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine sum_congr rfl fun k _ ↦ by ring
    · intro k hk hnot
      rw [mem_range] at hk
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · omega
  rw [hfull]
  have hsplit : n = (n - m) + m := by omega
  conv_lhs =>
    rw [hsplit]
  rw [weighted_row_sum_iterate (fun j ↦ (-1 : ℤ) ^ j * (Nat.choose j m : ℤ)) (n - m) m]
  simp only [rowWeightStep_iterate_alt_choose, mul_assoc, ← mul_sum]
  rw [alternating_row_sum (by omega), mul_zero]

/-- The binomial theorem in any commutative semiring, proved by induction on `n` via one upward
step of `rowWeightStep` factoring out `a + b`. -/
theorem binomial_theorem_commSemiring {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ range (n + 1), (Nat.choose n k : R) * a ^ (n - k) * b ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm :
        ∑ k ∈ range (n + 2), (Nat.choose (n + 1) k : R) * a ^ (n + 1 - k) * b ^ k =
          ∑ k ∈ range (n + 2), (a ^ (n + 1 - k) * b ^ k) * (Nat.choose (n + 1) k : R) := by
      refine sum_congr rfl fun k _ ↦ by ring
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx, hcomm, weighted_row_sum_step (fun k ↦ a ^ (n + 1 - k) * b ^ k) n]
    have hw :
        ∑ k ∈ range (n + 1),
            rowWeightStep (fun j ↦ a ^ (n + 1 - j) * b ^ j) k * (Nat.choose n k : R) =
          (a + b) * ∑ k ∈ range (n + 1), (Nat.choose n k : R) * a ^ (n - k) * b ^ k := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1 : n + 1 - k = (n - k) + 1 := by omega
      have h2 : n + 1 - (k + 1) = n - k := by omega
      simp only [rowWeightStep_apply, h1, h2, pow_succ]
      ring
    rw [hw, ← ih, pow_succ']

/-- The binomial theorem for complex numbers `(a + b)^n = \sum_{k=0}^n \binom{n}{k} a^{n-k} b^k`,
proved via the upward additive weight rule. -/
theorem binomial_theorem (a b : ℂ) (n : ℕ) :
    (a + b) ^ n = ∑ k ∈ range (n + 1), (Nat.choose n k : ℂ) * a ^ (n - k) * b ^ k :=
  binomial_theorem_commSemiring a b n

end Section2

section Section4Fibonacci

private lemma fib_rowWeightStep (r : ℕ) :
    rowWeightStep (fun k ↦ Nat.fib (r + k)) = fun k ↦ Nat.fib ((r + 2) + k) := by
  ext k
  simp only [rowWeightStep_apply]
  have h1 : r + (k + 1) = (r + k) + 1 := by omega
  have h2 : (r + 2) + k = (r + k) + 2 := by omega
  rw [h1, h2, Nat.fib_add_two]

private lemma fib_rowWeightStep_iterate (n r : ℕ) :
    rowWeightStep^[n] (fun k ↦ Nat.fib (r + k)) = fun k ↦ Nat.fib ((r + 2 * n) + k) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, fib_rowWeightStep, ih (r + 2)]
    ext k
    congr 1
    omega

/-- Fibonacci-weighted row sum `\sum_{k=0}^n \binom{n}{k} F_k = F_{2n}`, proved by applying the
upward additive weight rule `n` times to shift `F_{r + k}` to `F_{r + 2 + k}`. -/
theorem fibonacci_weighted_row_sum (n : ℕ) :
    ∑ k ∈ range (n + 1), Nat.choose n k * Nat.fib k = Nat.fib (2 * n) := by
  have h0 :
      ∑ k ∈ range (n + 1), Nat.choose n k * Nat.fib k =
        ∑ k ∈ range (0 + n + 1), Nat.fib (0 + k) * Nat.choose (0 + n) k := by
    simp only [Nat.zero_add]
    refine sum_congr rfl fun k _ ↦ Nat.mul_comm _ _
  rw [h0, weighted_row_sum_iterate_nat (fun j ↦ Nat.fib (0 + j)) 0 n, fib_rowWeightStep_iterate]
  simp

/-- Section 4 *Fibonacci Quarterly* identity (`Arrow_Chasing_arxiv.tex` lines 778–780):
`\sum_{k=0}^n \binom{m}{k} (-1)^{n+k} F_{m - 2k} = \sum_{k=n}^{m-1} \binom{k}{n} F_{k - 2n - 1}`
for all `m, n ∈ ℕ` using integer-indexed Fibonacci numbers `Int.fib` and `Finset.Ico n m`. -/
theorem fibonacci_quarterly_challenge (m n : ℕ) :
    ∑ k ∈ range (n + 1),
        (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 2 * k) =
      ∑ k ∈ Ico n m, (Nat.choose k n : ℤ) * Int.fib ((k : ℤ) - 2 * n - 1) := by
  induction m with
  | zero =>
    have hlhs :
        ∑ k ∈ range (n + 1),
            (Nat.choose 0 k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib (-(2 * (k : ℤ))) = 0 := by
      rw [sum_range_succ']
      simp
    rw [Ico_eq_empty (by omega), sum_empty]
    simpa only [Nat.cast_zero, zero_sub] using hlhs
  | succ m ih =>
    have hsplit :
        ∑ k ∈ range (n + 1),
            (Nat.choose (m + 1) k : ℤ) * (-1 : ℤ) ^ (n + k) *
              Int.fib (((m + 1 : ℕ) : ℤ) - 2 * k) =
          (∑ k ∈ range (n + 1),
            (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) *
              Int.fib ((m : ℤ) + 1 - 2 * k)) -
            ∑ k ∈ range n,
              (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) *
                Int.fib ((m : ℤ) - 1 - 2 * k) := by
      rw [sum_range_succ', sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.add_zero, Nat.cast_zero,
        mul_zero, sub_zero, Nat.cast_add]
      have hterm :
          ∑ k ∈ range n,
              (Nat.choose (m + 1) (k + 1) : ℤ) * (-1 : ℤ) ^ (n + (k + 1)) *
                Int.fib ((m : ℤ) + 1 - 2 * ((k : ℤ) + 1)) =
            (∑ k ∈ range n,
              (Nat.choose m (k + 1) : ℤ) * (-1 : ℤ) ^ (n + (k + 1)) *
                Int.fib ((m : ℤ) + 1 - 2 * ((k : ℤ) + 1))) -
              ∑ k ∈ range n,
                (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) *
                  Int.fib ((m : ℤ) - 1 - 2 * k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [pascal_rule, Nat.cast_add, ← add_assoc, pow_succ]
        have hidx : (m : ℤ) + 1 - 2 * ((k : ℤ) + 1) = (m : ℤ) - 1 - 2 * k := by ring
        rw [hidx]
        ring
      rw [hterm]
      ring
    have hdiff :
        (∑ k ∈ range (n + 1),
            (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) + 1 - 2 * k)) -
          ∑ k ∈ range n,
            (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 1 - 2 * k) =
        (∑ k ∈ range (n + 1),
            (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 2 * k)) +
          (Nat.choose m n : ℤ) * Int.fib ((m : ℤ) - 2 * n - 1) := by
      rw [sum_range_succ (fun k ↦
        (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) + 1 - 2 * k))]
      rw [sum_range_succ (fun k ↦
        (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 2 * k))]
      have hbody :
          (∑ k ∈ range n,
              (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) + 1 - 2 * k)) -
            ∑ k ∈ range n,
              (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 1 - 2 * k) =
          ∑ k ∈ range n,
            (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 2 * k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        have hfib := Int.fib_add_two ((m : ℤ) - 1 - 2 * k)
        have h1 : (m : ℤ) - 1 - 2 * k + 2 = (m : ℤ) + 1 - 2 * k := by ring
        have h2 : (m : ℤ) - 1 - 2 * k + 1 = (m : ℤ) - 2 * k := by ring
        rw [h1, h2] at hfib
        rw [hfib]
        ring
      have hlast :
          (Nat.choose m n : ℤ) * (-1 : ℤ) ^ (n + n) * Int.fib ((m : ℤ) + 1 - 2 * n) =
            (Nat.choose m n : ℤ) * (-1 : ℤ) ^ (n + n) * Int.fib ((m : ℤ) - 2 * n) +
              (Nat.choose m n : ℤ) * Int.fib ((m : ℤ) - 2 * n - 1) := by
        have hsign : (-1 : ℤ) ^ (n + n) = 1 := by
          rw [← two_mul]
          exact Even.neg_one_pow (even_two_mul n)
        have hfib := Int.fib_add_two ((m : ℤ) - 2 * n - 1)
        have h1 : (m : ℤ) - 2 * n - 1 + 2 = (m : ℤ) + 1 - 2 * n := by ring
        have h2 : (m : ℤ) - 2 * n - 1 + 1 = (m : ℤ) - 2 * n := by ring
        rw [h1, h2] at hfib
        rw [hsign, hfib]
        ring
      linarith
    rw [hsplit, hdiff, ih]
    by_cases hnm : n ≤ m
    · rw [Finset.sum_Ico_succ_top hnm]
    · have hm_lt : m < n := by omega
      have hch : Nat.choose m n = 0 := Nat.choose_eq_zero_of_lt hm_lt
      have hemp1 : Ico n (m + 1) = ∅ := Ico_eq_empty (by omega)
      have hemp2 : Ico n m = ∅ := Ico_eq_empty (by omega)
      simp [hch, hemp1, hemp2]

/-- `Finset.Icc` form of `fibonacci_quarterly_challenge` for `1 ≤ m`:
`\sum_{k=0}^n \binom{m}{k} (-1)^{n+k} F_{m - 2k} = \sum_{k=n}^{m-1} \binom{k}{n} F_{k - 2n - 1}`. -/
theorem fibonacci_quarterly_challenge_Icc {m n : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ range (n + 1),
        (Nat.choose m k : ℤ) * (-1 : ℤ) ^ (n + k) * Int.fib ((m : ℤ) - 2 * k) =
      ∑ k ∈ Icc n (m - 1), (Nat.choose k n : ℤ) * Int.fib ((k : ℤ) - 2 * n - 1) := by
  have h := fibonacci_quarterly_challenge m n
  have hico : Ico n m = Icc n (m - 1) := by
    rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel hm]
  rwa [hico] at h

end Section4Fibonacci

end Papers.arxiv_2508_16388
