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
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arrow-Chasing Weight Rules in Pascal's Triangle

This module formalizes the foundational arrow-chasing operations on Pascal's triangle:
Pascal's additive and subtractive recurrences, the upward additive weight rule for weighted row
sums, the rightward subtractive weight rule for weighted column sums, and upward column
weight propagation.

## Main declarations

* `Papers.arxiv_2508_16388.pascal_rule` and `Papers.arxiv_2508_16388.pascal_subtractive_rule`:
  Pascal's additive and subtractive recurrences.
* `Papers.arxiv_2508_16388.rowWeightStep`: single upward step of the additive weight rule,
  mapping a weight sequence `a : ℕ → R` on row `n + 1` to `fun k ↦ a k + a (k + 1)` on row `n`.
* `Papers.arxiv_2508_16388.weighted_row_sum_step`: invariance of weighted row sums under one
  application of `rowWeightStep`.
* `Papers.arxiv_2508_16388.weighted_row_sum_iterate`: invariance of weighted row sums under `r`
  iterated applications of `rowWeightStep`.
* `Papers.arxiv_2508_16388.rowWeightStep_iterate_eq_sum`: closed form for `r` iterations of
  `rowWeightStep` as an inverted Pascal triangle of binomial weights.
* `Papers.arxiv_2508_16388.colSubtractiveStep`: single rightward step of the subtractive weight
  rule for finite column segments.
* `Papers.arxiv_2508_16388.weighted_col_sum_subtractive_step` and
  `Papers.arxiv_2508_16388.weighted_col_sum_subtractive_iterate`: invariance of finitely
  supported weighted column sums under `colSubtractiveStep` and its iterates.
* `Papers.arxiv_2508_16388.weighted_col_sum_telescoping`: upward column weight propagation
  expressing a telescoping column sum in terms of boundary values and the preceding column.

## Source correspondence

* Introduction (Pascal's rule and symmetry, `Arrow_Chasing_arxiv.tex` lines 51–56,
  `fig:Pascal rule`, `fig:Pascal triangle`).
* Section 2, Weight rule (`Arrow_Chasing_arxiv.tex` lines 192–208, `fig:weight rule`).
* Section 3, Subtractive Pascal's rule and subtractive weight rule
  (`Arrow_Chasing_arxiv.tex` lines 708–729, `fig:sub Pascal`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level notes.
-/

public section

namespace Papers.arxiv_2508_16388

open Finset

section Pascal

/-- Pascal's additive recurrence `\binom{n + 1}{k + 1} = \binom{n}{k} + \binom{n}{k + 1}`. -/
theorem pascal_rule (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
  Nat.choose_succ_succ' n k

/-- Pascal's subtractive recurrence in a ring:
`\binom{n}{k} = \binom{n + 1}{k + 1} - \binom{n}{k + 1}`. -/
theorem pascal_subtractive_rule {R : Type*} [Ring R] (n k : ℕ) :
    (Nat.choose n k : R) = (Nat.choose (n + 1) (k + 1) : R) - (Nat.choose n (k + 1) : R) := by
  have h : (Nat.choose (n + 1) (k + 1) : R) =
      (Nat.choose n k : R) + (Nat.choose n (k + 1) : R) :=
    (congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ' n k)).trans (Nat.cast_add _ _)
  exact eq_sub_of_add_eq h.symm

end Pascal

section RowWeightRule

/-- One upward step of the additive weight rule on rows of Pascal's triangle: each weight in row
`n` is the sum of the two adjacent weights directly below it in row `n + 1`. -/
def rowWeightStep {R : Type*} [Add R] (a : ℕ → R) (k : ℕ) : R :=
  a k + a (k + 1)

/-- Unfolding lemma for `rowWeightStep`. -/
theorem rowWeightStep_def {R : Type*} [Add R] (a : ℕ → R) (k : ℕ) :
    rowWeightStep a k = a k + a (k + 1) := by
  unfold rowWeightStep
  rfl

@[simp]
theorem rowWeightStep_apply {R : Type*} [Add R] (a : ℕ → R) (k : ℕ) :
    rowWeightStep a k = a k + a (k + 1) := by
  unfold rowWeightStep
  rfl

/-- Applying the additive weight rule `rowWeightStep` moves a weighted row sum in row `n + 1` to an
equal weighted row sum in row `n`. -/
theorem weighted_row_sum_step {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ range (n + 2), a k * (Nat.choose (n + 1) k : R) =
      ∑ k ∈ range (n + 1), rowWeightStep a k * (Nat.choose n k : R) := by
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit :
      ∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose (n + 1) (k + 1) : R) =
        ∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n k : R) +
          ∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n (k + 1) : R) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ', Nat.cast_add, mul_add]
  rw [hsplit]
  have hshift :
      (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n (k + 1) : R)) + a 0 =
        ∑ k ∈ range (n + 1), a k * (Nat.choose n k : R) := by
    have htop : a (n + 1) * (Nat.choose n (n + 1) : R) = 0 := by
      simp [Nat.choose_succ_self]
    have h1 :
        ∑ k ∈ range (n + 2), a k * (Nat.choose n k : R) =
          (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n (k + 1) : R)) + a 0 := by
      rw [sum_range_succ']
      simp [add_comm]
    have h2 :
        ∑ k ∈ range (n + 2), a k * (Nat.choose n k : R) =
          ∑ k ∈ range (n + 1), a k * (Nat.choose n k : R) := by
      rw [sum_range_succ, htop, add_zero]
    exact h1.symm.trans h2
  calc
    (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n k : R)) +
        (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n (k + 1) : R)) + a 0
      = (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n k : R)) +
          ((∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n (k + 1) : R)) + a 0) := add_assoc _ _ _
    _ = (∑ k ∈ range (n + 1), a (k + 1) * (Nat.choose n k : R)) +
          ∑ k ∈ range (n + 1), a k * (Nat.choose n k : R) := by rw [hshift]
    _ = ∑ k ∈ range (n + 1), (a k + a (k + 1)) * (Nat.choose n k : R) := by
          rw [add_comm, ← sum_add_distrib]
          refine sum_congr rfl fun k _ ↦ by rw [add_mul]

/-- Iterating the additive weight rule `r` times moves a weighted row sum in row `n + r` upward to
an equal weighted row sum in row `n`. -/
theorem weighted_row_sum_iterate {R : Type*} [Semiring R] (a : ℕ → R) (n r : ℕ) :
    ∑ k ∈ range (n + r + 1), a k * (Nat.choose (n + r) k : R) =
      ∑ k ∈ range (n + 1), (rowWeightStep^[r] a) k * (Nat.choose n k : R) := by
  induction r generalizing a with
  | zero => simp
  | succ r ih =>
    have hidx : n + (r + 1) = (n + r) + 1 := by omega
    rw [hidx, weighted_row_sum_step, ih (rowWeightStep a), ← Function.iterate_succ_apply]

/-- Iterating `rowWeightStep` `r` times produces an inverted Pascal triangle of weights:
`(rowWeightStep^[r] a) k = ∑ j ∈ range (r + 1), \binom{r}{j} a_{k + j}`. -/
theorem rowWeightStep_iterate_eq_sum {R : Type*} [Semiring R] (a : ℕ → R) (r k : ℕ) :
    (rowWeightStep^[r] a) k = ∑ j ∈ range (r + 1), (Nat.choose r j : R) * a (k + j) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', rowWeightStep_apply, ih k, ih (k + 1)]
    have h1 :
        ∑ j ∈ range (r + 2), (Nat.choose (r + 1) j : R) * a (k + j) =
          a k + ∑ j ∈ range (r + 1), (Nat.choose (r + 1) (j + 1) : R) * a (k + (j + 1)) := by
      rw [sum_range_succ']
      simp [add_comm]
    have h2 :
        ∑ j ∈ range (r + 1), (Nat.choose r j : R) * a (k + j) =
          a k + ∑ j ∈ range r, (Nat.choose r (j + 1) : R) * a (k + (j + 1)) := by
      rw [sum_range_succ']
      simp [add_comm]
    have h3 :
        ∑ j ∈ range (r + 1), (Nat.choose r j : R) * a (k + 1 + j) =
          (∑ j ∈ range r, (Nat.choose r j : R) * a (k + (j + 1))) + a (k + (r + 1)) := by
      rw [sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      congr 1
      · refine sum_congr rfl fun j _ ↦ ?_
        rw [show k + 1 + j = k + (j + 1) by omega]
      · rw [show k + 1 + r = k + (r + 1) by omega]
    have h4 :
        ∑ j ∈ range (r + 1), (Nat.choose (r + 1) (j + 1) : R) * a (k + (j + 1)) =
          (∑ j ∈ range r, (Nat.choose (r + 1) (j + 1) : R) * a (k + (j + 1))) +
            a (k + (r + 1)) := by
      rw [sum_range_succ]
      simp [Nat.choose_self]
    rw [h1, h2, h3, h4]
    have hcomb :
        (∑ j ∈ range r, (Nat.choose r (j + 1) : R) * a (k + (j + 1))) +
            ∑ j ∈ range r, (Nat.choose r j : R) * a (k + (j + 1)) =
          ∑ j ∈ range r, (Nat.choose (r + 1) (j + 1) : R) * a (k + (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, add_comm]
    calc
      (a k + ∑ j ∈ range r, (Nat.choose r (j + 1) : R) * a (k + (j + 1))) +
          ((∑ j ∈ range r, (Nat.choose r j : R) * a (k + (j + 1))) + a (k + (r + 1)))
        = a k + (((∑ j ∈ range r, (Nat.choose r (j + 1) : R) * a (k + (j + 1))) +
            ∑ j ∈ range r, (Nat.choose r j : R) * a (k + (j + 1))) + a (k + (r + 1))) := by
              simp only [add_assoc]
      _ = a k + ((∑ j ∈ range r, (Nat.choose (r + 1) (j + 1) : R) * a (k + (j + 1))) +
            a (k + (r + 1))) := by rw [hcomb]

end RowWeightRule

section ColumnWeightRules

/-- One rightward step of the subtractive weight rule on columns of Pascal's triangle:
at row `k`, the new weight in column `m + 1` is the weight at `(k - 1, m)` (or `0` when `k = 0`)
minus the weight at `(k, m)`. -/
def colSubtractiveStep {R : Type*} [Ring R] (a : ℕ → R) (k : ℕ) : R :=
  (if k = 0 then 0 else a (k - 1)) - a k

/-- Unfolding lemma for `colSubtractiveStep`. -/
theorem colSubtractiveStep_def {R : Type*} [Ring R] (a : ℕ → R) (k : ℕ) :
    colSubtractiveStep a k = (if k = 0 then 0 else a (k - 1)) - a k := by
  unfold colSubtractiveStep
  rfl

@[simp]
theorem colSubtractiveStep_zero {R : Type*} [Ring R] (a : ℕ → R) :
    colSubtractiveStep a 0 = -a 0 := by
  simp [colSubtractiveStep]

@[simp]
theorem colSubtractiveStep_succ {R : Type*} [Ring R] (a : ℕ → R) (k : ℕ) :
    colSubtractiveStep a (k + 1) = a k - a (k + 1) := by
  simp [colSubtractiveStep]

/-- For a weight sequence `a` vanishing at both endpoints `0` and `N`, one rightward step of the
subtractive weight rule preserves the weighted column sum from column `m` to column `m + 1`. -/
theorem weighted_col_sum_subtractive_step {R : Type*} [Ring R] (a : ℕ → R) (m N : ℕ)
    (ha0 : a 0 = 0) (haN : a N = 0) :
    ∑ k ∈ range (N + 1), a k * (Nat.choose k m : R) =
      ∑ k ∈ range (N + 1), colSubtractiveStep a k * (Nat.choose k (m + 1) : R) := by
  have hstep :
      ∑ k ∈ range (N + 1), colSubtractiveStep a k * (Nat.choose k (m + 1) : R) =
        ∑ k ∈ range N, (a k - a (k + 1)) * (Nat.choose (k + 1) (m + 1) : R) := by
    rw [sum_range_succ']
    simp [colSubtractiveStep_zero, ha0]
  rw [hstep]
  have halg :
      ∑ k ∈ range N, (a k - a (k + 1)) * (Nat.choose (k + 1) (m + 1) : R) =
        ∑ k ∈ range N, a (k + 1) * (Nat.choose (k + 1) m : R) := by
    have hsplit :
        ∑ k ∈ range N, (a k - a (k + 1)) * (Nat.choose (k + 1) (m + 1) : R) =
          (∑ k ∈ range N, a k * (Nat.choose (k + 1) (m + 1) : R)) -
            ∑ k ∈ range N, a (k + 1) * (Nat.choose (k + 1) (m + 1) : R) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ sub_mul _ _ _
    rw [hsplit]
    have hshift :
        ∑ k ∈ range N, a k * (Nat.choose (k + 1) (m + 1) : R) =
          ∑ k ∈ range N, a (k + 1) * (Nat.choose (k + 2) (m + 1) : R) := by
      cases N with
      | zero => simp
      | succ N =>
        rw [sum_range_succ', sum_range_succ]
        simp [ha0, haN]
    rw [hshift, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub, ← pascal_subtractive_rule]
  rw [halg, sum_range_succ']
  simp [ha0]

/-- Iterating `colSubtractiveStep` `l` times moves a finitely supported weighted column sum from
column `m` to column `m + l` whenever all intermediate iterates vanish at `0` and `N`. -/
theorem weighted_col_sum_subtractive_iterate {R : Type*} [Ring R] (a : ℕ → R) (m l N : ℕ)
    (h0 : ∀ j < l, (colSubtractiveStep^[j] a) 0 = 0)
    (hN : ∀ j < l, (colSubtractiveStep^[j] a) N = 0) :
    ∑ k ∈ range (N + 1), a k * (Nat.choose k m : R) =
      ∑ k ∈ range (N + 1), (colSubtractiveStep^[l] a) k * (Nat.choose k (m + l) : R) := by
  induction l generalizing a m with
  | zero => simp
  | succ l ih =>
    rw [weighted_col_sum_subtractive_step a m N (h0 0 (Nat.zero_lt_succ l))
      (hN 0 (Nat.zero_lt_succ l))]
    rw [ih (colSubtractiveStep a) (m + 1)
      (fun j hj ↦ by
        rw [← Function.iterate_succ_apply]
        exact h0 (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj ↦ by
        rw [← Function.iterate_succ_apply]
        exact hN (j + 1) (Nat.succ_lt_succ hj))]
    rw [← Function.iterate_succ_apply, show m + 1 + l = m + (l + 1) by omega]

/-- Upward column weight propagation: along column `m + 1`, differences `b k - b (k + 1)` telescope
against Pascal's rule into boundary terms plus a weighted sum in column `m`. -/
theorem weighted_col_sum_telescoping {R : Type*} [Ring R] (b : ℕ → R) (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Icc m n, (b k - b (k + 1)) * (Nat.choose k (m + 1) : R) =
      (∑ k ∈ Icc m n, b (k + 1) * (Nat.choose k m : R)) -
        b (n + 1) * (Nat.choose (n + 1) (m + 1) : R) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp [Nat.choose_succ_self, Nat.choose_self]
  | succ n hmn ih =>
    have hsplit_lhs :
        ∑ k ∈ Icc m (n + 1), (b k - b (k + 1)) * (Nat.choose k (m + 1) : R) =
          (b (n + 1) - b (n + 2)) * (Nat.choose (n + 1) (m + 1) : R) +
            ∑ k ∈ Icc m n, (b k - b (k + 1)) * (Nat.choose k (m + 1) : R) := by
      rw [Finset.sum_Icc_succ_top (by omega), add_comm]
    have hsplit_rhs :
        ∑ k ∈ Icc m (n + 1), b (k + 1) * (Nat.choose k m : R) =
          b (n + 2) * (Nat.choose (n + 1) m : R) +
            ∑ k ∈ Icc m n, b (k + 1) * (Nat.choose k m : R) := by
      rw [Finset.sum_Icc_succ_top (by omega), add_comm]
    rw [hsplit_lhs, hsplit_rhs, ih]
    have hpas :
        (Nat.choose (n + 2) (m + 1) : R) =
          (Nat.choose (n + 1) m : R) + (Nat.choose (n + 1) (m + 1) : R) :=
      (congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ' (n + 1) m)).trans (Nat.cast_add _ _)
    rw [hpas]
    simp only [sub_mul, mul_add]
    abel

end ColumnWeightRules

end Papers.arxiv_2508_16388
