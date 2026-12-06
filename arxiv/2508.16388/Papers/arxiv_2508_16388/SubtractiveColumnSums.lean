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
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_16388.WeightRules

/-!
# Subtractive Column Arrow-Chasing and the Knuth–Mateer Identity

This module formalizes the second half of Section 3 of Regula Krapf, *Arrow-chasing in Pascal's
triangle -- Visual proofs for summation formulas involving binomial coefficients*
(`arXiv:2508.16388v1`), covering the subtractive column weight-rule proof of Theorem 14 (`thm:hor`),
its dual row-sum proof, and the Knuth–Mateer shifted alternating column identity.

## Main declarations

* `Papers.arxiv_2508_16388.knuth_mateer_identity_general` and
  `Papers.arxiv_2508_16388.knuth_mateer_identity`: Knuth–Mateer shifted alternating column
  identity `\sum_{k=p}^{p+n} (-1)^{p+n-k} \binom{k}{m}\binom{n}{k-p} = \binom{p}{m-n}`.
* `Papers.arxiv_2508_16388.alternating_column_row_product` and
  `Papers.arxiv_2508_16388.alternating_column_row_product_row_proof`: alternating column-row
  product identity `\sum_{k=n}^{2n} (-1)^k \binom{k}{n}\binom{n}{k-n} = 1` proved both by the
  subtractive column weight rule and by the additive row weight rule.

## Source correspondence

* Section 3 (`Arrow_Chasing_arxiv.tex` lines 699–766): Theorem 14 (`thm:hor`) with both
  column-wise (`fig:hor` left) and row-wise (`fig:hor` right) arrow-chasing proofs, and the
  Knuth–Mateer identity (`Arrow_Chasing_arxiv.tex` line 758).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level notes.
-/

public section

namespace Papers.arxiv_2508_16388

open Finset

section Helpers

private lemma sum_Icc_succ_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → M) :
    ∑ k ∈ Icc a b, f k = f a + ∑ k ∈ Icc (a + 1) b, f k := by
  rw [← Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Ico_add_one_right_eq_Icc]

private lemma ite_and_eval {P Q : Prop} [Decidable P] [Decidable Q] {α : Type*} (x y : α)
    (hP : P) (hQ : Q) : (if P ∧ Q then x else y) = x :=
  ite_eq_left_of_eq_true _ _ (eq_true ⟨hP, hQ⟩)

private lemma ite_and_eval_neg {P Q : Prop} [Decidable P] [Decidable Q] {α : Type*} (x y : α)
    (h : ¬(P ∧ Q)) : (if P ∧ Q then x else y) = y :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

end Helpers

section SubtractiveAndKnuthMateer

private lemma colSubtractiveStep_iterate_single (p l k : ℕ) :
    (colSubtractiveStep^[l] (fun j ↦ if j = p + 1 then (1 : ℤ) else 0)) k =
      if p + 1 ≤ k ∧ k ≤ p + 1 + l then
        (-1 : ℤ) ^ (p + 1 + l - k) * (Nat.choose l (k - (p + 1)) : ℤ)
      else 0 := by
  induction l generalizing k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    by_cases hk : k = p + 1
    · subst hk
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_and_eval_neg _ _ (by omega)]
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    cases k with
    | zero =>
      rw [colSubtractiveStep_zero, ih 0, ite_and_eval_neg _ _ (by omega),
        ite_and_eval_neg _ _ (by omega)]
      ring
    | succ k =>
      rw [colSubtractiveStep_succ, ih k, ih (k + 1)]
      by_cases hmem : p + 1 ≤ k + 1 ∧ k + 1 ≤ p + 1 + (l + 1)
      · rw [ite_and_eval _ _ hmem.1 hmem.2]
        by_cases hleft : k + 1 = p + 1
        · have hk0 : k = p := by omega
          rw [hleft, hk0, ite_and_eval_neg _ _ (by omega),
            ite_and_eval _ _ (by omega) (by omega), Nat.sub_self, Nat.choose_zero_right,
            Nat.choose_zero_right]
          have h1 : p + 1 + (l + 1) - (p + 1) = l + 1 := by omega
          have h2 : p + 1 + l - (p + 1) = l := by omega
          rw [h1, h2, pow_succ]
          ring
        · by_cases hright : k + 1 = p + 1 + (l + 1)
          · have hk_eq : k = p + 1 + l := by omega
            rw [hright, hk_eq, ite_and_eval _ _ (by omega) (by omega),
              ite_and_eval_neg _ _ (by omega)]
            have h1 : p + 1 + (l + 1) - (p + 1 + (l + 1)) = 0 := by omega
            have h2 : p + 1 + l - (p + 1 + l) = 0 := by omega
            have h3 : p + 1 + (l + 1) - (p + 1) = l + 1 := by omega
            have h4 : p + 1 + l - (p + 1) = l := by omega
            rw [h1, h2, h3, h4, Nat.choose_self, Nat.choose_self]
            ring
          · rw [ite_and_eval _ _ (by omega) (by omega), ite_and_eval _ _ (by omega) (by omega)]
            have hk_bound : k + 1 ≤ p + 1 + l := by omega
            have hd : k + 1 - (p + 1) = (k - (p + 1)) + 1 := by omega
            have he1 : p + 1 + l - k = (p + 1 + l - (k + 1)) + 1 := by omega
            have he2 : p + 1 + (l + 1) - (k + 1) = (p + 1 + l - (k + 1)) + 1 := by omega
            rw [hd, pascal_rule, Nat.cast_add, mul_add, he1, he2, pow_succ]
            ring
      · rw [ite_and_eval_neg _ _ hmem, ite_and_eval_neg _ _ (by omega),
          ite_and_eval_neg _ _ (by omega), sub_self]

private lemma knuth_mateer_identity_le {m n p : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Icc p (p + n),
        (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) * (Nat.choose n (k - p) : ℤ) =
      (Nat.choose p (m - n) : ℤ) := by
  cases p with
  | zero =>
    simp only [Nat.zero_add]
    cases hmn : m - n with
    | zero =>
      have hm_eq : m = n := by omega
      subst hm_eq
      rw [Finset.sum_eq_single m]
      · simp
      · intro k hk hne
        rw [mem_Icc] at hk
        have hlt : k < m := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      · intro hnot
        exfalso
        exact hnot (mem_Icc.mpr ⟨Nat.zero_le m, le_rfl⟩)
    | succ d =>
      have hmn_gt : n < m := by omega
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [mem_Icc] at hk
      have hlt : k < m := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  | succ p =>
    let a : ℕ → ℤ := fun j ↦ if j = p + 1 then 1 else 0
    let N : ℕ := p + n + 2
    have ha0 : ∀ j < n, (colSubtractiveStep^[j] a) 0 = 0 := by
      intro j hj
      rw [colSubtractiveStep_iterate_single, ite_and_eval_neg _ _ (by omega)]
    have haN : ∀ j < n, (colSubtractiveStep^[j] a) N = 0 := by
      intro j hj
      rw [colSubtractiveStep_iterate_single, ite_and_eval_neg _ _ (by omega)]
    have hcol := weighted_col_sum_subtractive_iterate a (m - n) n N ha0 haN
    have hlhs :
        ∑ k ∈ range (N + 1), a k * (Nat.choose k (m - n) : ℤ) =
          (Nat.choose (p + 1) (m - n) : ℤ) := by
      rw [Finset.sum_eq_single (p + 1)]
      · simp [a]
      · intro b _ hne
        simp [a, hne]
      · intro hnot
        exfalso
        exact hnot (mem_range.mpr (by omega))
    have hidx : m - n + n = m := by omega
    have hrhs :
        ∑ k ∈ range (N + 1), (colSubtractiveStep^[n] a) k * (Nat.choose k (m - n + n) : ℤ) =
          ∑ k ∈ Icc (p + 1) (p + 1 + n),
            (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
              (Nat.choose n (k - (p + 1)) : ℤ) := by
      rw [hidx]
      have hsub : Icc (p + 1) (p + 1 + n) ⊆ range (N + 1) := by
        intro k hk
        rw [mem_Icc] at hk
        exact mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_Icc] at hk
        rw [colSubtractiveStep_iterate_single, ite_and_eval _ _ hk.1 hk.2]
        ring
      · intro k _ hnot
        rw [colSubtractiveStep_iterate_single]
        rw [mem_Icc] at hnot
        rw [ite_and_eval_neg _ _ hnot, zero_mul]
    rw [hlhs, hrhs] at hcol
    exact hcol.symm

private lemma knuth_mateer_step {m n p : ℕ} :
    ∑ k ∈ Icc p (p + (n + 1)),
        (-1 : ℤ) ^ (p + (n + 1) - k) * (Nat.choose k m : ℤ) *
          (Nat.choose (n + 1) (k - p) : ℤ) =
      (∑ k ∈ Icc (p + 1) (p + 1 + n),
        (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
          (Nat.choose n (k - (p + 1)) : ℤ)) -
        ∑ k ∈ Icc p (p + n),
          (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose n (k - p) : ℤ) := by
  have hsplit1 :
      ∑ k ∈ Icc p (p + (n + 1)),
          (-1 : ℤ) ^ (p + (n + 1) - k) * (Nat.choose k m : ℤ) *
            (Nat.choose (n + 1) (k - p) : ℤ) =
        (-1 : ℤ) ^ (n + 1) * (Nat.choose p m : ℤ) +
          ∑ k ∈ Icc (p + 1) (p + 1 + n),
            (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
              (Nat.choose (n + 1) (k - p) : ℤ) := by
    have hidx : p + (n + 1) = p + 1 + n := by omega
    rw [hidx, sum_Icc_succ_bot (by omega)]
    have h1 : p + 1 + n - p = n + 1 := by omega
    rw [h1, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit2 :
      ∑ k ∈ Icc (p + 1) (p + 1 + n),
          (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose (n + 1) (k - p) : ℤ) =
        (∑ k ∈ Icc (p + 1) (p + 1 + n),
          (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose n (k - (p + 1)) : ℤ)) +
          ∑ k ∈ Icc (p + 1) (p + 1 + n),
            (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
              (Nat.choose n (k - p) : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hkp : k - p = (k - (p + 1)) + 1 := by omega
    rw [hkp, pascal_rule, Nat.cast_add, mul_add]
  have hsplit3 :
      ∑ k ∈ Icc p (p + n),
          (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose n (k - p) : ℤ) =
        (-1 : ℤ) ^ n * (Nat.choose p m : ℤ) +
          ∑ k ∈ Icc (p + 1) (p + 1 + n),
            (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) *
              (Nat.choose n (k - p) : ℤ) := by
    rw [sum_Icc_succ_bot (by omega)]
    have htop : p + 1 + n = (p + n) + 1 := by omega
    rw [htop, Finset.sum_Icc_succ_top (by omega)]
    have hgt : n < p + n + 1 - p := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hneg_sum :
      ∑ k ∈ Icc (p + 1) (p + 1 + n),
          (-1 : ℤ) ^ (p + 1 + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose n (k - p) : ℤ) =
        -∑ k ∈ Icc (p + 1) (p + 1 + n),
          (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) *
            (Nat.choose n (k - p) : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    by_cases hktop : k = p + 1 + n
    · subst hktop
      have hgt : n < p + 1 + n - p := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
    · have h1 : p + 1 + n - k = (p + n - k) + 1 := by omega
      rw [h1, pow_succ]
      ring
  rw [hsplit1, hsplit2, hsplit3, hneg_sum, pow_succ]
  ring

private lemma knuth_mateer_identity_lt {m n p : ℕ} (hmn : m < n) :
    ∑ k ∈ Icc p (p + n),
        (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) * (Nat.choose n (k - p) : ℤ) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d generalizing p with
  | zero =>
    rw [knuth_mateer_step]
    have h1 := knuth_mateer_identity_le (m := m) (n := m) (p := p + 1) le_rfl
    have h2 := knuth_mateer_identity_le (m := m) (n := m) (p := p) le_rfl
    rw [h1, h2]
    simp
  | succ d ihd =>
    have hidx : m + 1 + (d + 1) = (m + 1 + d) + 1 := by omega
    rw [hidx, knuth_mateer_step, ihd (p := p + 1) (by omega), ihd (p := p) (by omega), sub_self]

/-- General Knuth–Mateer shifted alternating column identity for all `m, n, p ∈ ℕ`, using the
convention `\binom{p}{m - n} = 0` when `m < n`. -/
theorem knuth_mateer_identity_general (m n p : ℕ) :
    ∑ k ∈ Icc p (p + n),
        (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) * (Nat.choose n (k - p) : ℤ) =
      if n ≤ m then (Nat.choose p (m - n) : ℤ) else 0 := by
  by_cases hnm : n ≤ m
  · simp only [hnm, ↓reduceIte]
    exact knuth_mateer_identity_le hnm
  · simp only [hnm, ↓reduceIte]
    exact knuth_mateer_identity_lt (by omega)

/-- Knuth–Mateer shifted alternating column identity
`\sum_{k=p}^{p+n} (-1)^{p+n-k} \binom{k}{m}\binom{n}{k-p} = \binom{p}{m-n}` for `n ≤ m`,
proved by `n` rightward steps of the subtractive column weight rule starting from column `m - n`. -/
theorem knuth_mateer_identity {m n p : ℕ} (hnm : n ≤ m) :
    ∑ k ∈ Icc p (p + n),
        (-1 : ℤ) ^ (p + n - k) * (Nat.choose k m : ℤ) * (Nat.choose n (k - p) : ℤ) =
      (Nat.choose p (m - n) : ℤ) := by
  have h := knuth_mateer_identity_general m n p
  simpa only [hnm, ↓reduceIte] using h

/-- Alternating column-row binomial product identity
`\sum_{k=n}^{2n} (-1)^k \binom{k}{n}\binom{n}{k-n} = 1`, proved via the subtractive column
weight rule moving from column `0` to column `n`. -/
theorem alternating_column_row_product (n : ℕ) :
    ∑ k ∈ Icc n (2 * n), (-1 : ℤ) ^ k * (Nat.choose k n : ℤ) * (Nat.choose n (k - n) : ℤ) = 1 := by
  have hkm := knuth_mateer_identity (m := n) (n := n) (p := n) le_rfl
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one] at hkm
  have hparity : ∀ k ≤ 2 * n, (-1 : ℤ) ^ k = (-1 : ℤ) ^ (n + n - k) := by
    intro k hk
    have hsum : (n + n - k) + k = 2 * n := by omega
    have hmul : (-1 : ℤ) ^ (n + n - k) * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, hsum, Even.neg_one_pow (even_two_mul n)]
    have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
    calc
      (-1 : ℤ) ^ k = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ (n + n - k) * (-1 : ℤ) ^ k) := by
        rw [hmul, mul_one]
      _ = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ (n + n - k) := by ring
      _ = (-1 : ℤ) ^ (n + n - k) := by rw [hsq, one_mul]
  rw [two_mul]
  calc
    ∑ k ∈ Icc n (n + n), (-1 : ℤ) ^ k * (Nat.choose k n : ℤ) * (Nat.choose n (k - n) : ℤ)
      = ∑ k ∈ Icc n (n + n),
          (-1 : ℤ) ^ (n + n - k) * (Nat.choose k n : ℤ) * (Nat.choose n (k - n) : ℤ) := by
        refine sum_congr rfl fun k hk ↦ ?_
        rw [mem_Icc] at hk
        have hp : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (n + n - k) := hparity k (by omega)
        rw [hp]
    _ = 1 := hkm

/-- Alternative row-sum proof of `alternating_column_row_product`:
`\sum_{k=0}^n (-1)^k \binom{n}{k} \binom{2n - k}{n} = 1`, proved by equipping row `n` with
weights `(-1)^k \binom{2n - k}{n}` and applying the additive row weight rule `n` times upward
from row `n` to row `0`. -/
theorem alternating_column_row_product_row_proof (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * (Nat.choose (2 * n - k) n : ℤ) =
      1 := by
  let a : ℕ → ℤ := fun k ↦ (-1 : ℤ) ^ k * (Nat.choose (2 * n - k) n : ℤ)
  have hw : ∀ r ≤ n, ∀ k ≤ n - r,
      (rowWeightStep^[r] a) k = (-1 : ℤ) ^ k * (Nat.choose (2 * n - r - k) (n - r) : ℤ) := by
    intro r hr
    induction r with
    | zero =>
      intro k _
      simp [a]
    | succ r ih =>
      intro k hk
      rw [Function.iterate_succ_apply', rowWeightStep_apply, ih (by omega) k (by omega),
        ih (by omega) (k + 1) (by omega)]
      have hA : 2 * n - r - k = (2 * n - (r + 1) - k) + 1 := by omega
      have hA' : 2 * n - r - (k + 1) = 2 * n - (r + 1) - k := by omega
      have hB : n - r = (n - (r + 1)) + 1 := by omega
      rw [hA, hA', hB, pascal_rule, Nat.cast_add, pow_succ]
      ring
  have hrow := weighted_row_sum_iterate a 0 n
  simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, mul_one]
    at hrow
  have hrew :
      ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) * (Nat.choose (2 * n - k) n : ℤ) =
        ∑ k ∈ range (n + 1), a k * (Nat.choose n k : ℤ) := by
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [a]
    ring
  rw [hrew, hrow, hw n le_rfl 0 (by omega)]
  simp

end SubtractiveAndKnuthMateer

end Papers.arxiv_2508_16388
