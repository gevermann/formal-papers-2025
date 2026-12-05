module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana Manzhos, Tetiana Ianevych, Olga
   Melnyk, "Average Precision at Cutoff k under Random Rankings: Expectation and Variance",
   arXiv:2511.02571 (v1), https://arxiv.org/abs/2511.02571. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02571.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harmonic Double-Sum Identities

This module formalizes Lemma 4.5 (`lem1`) of Manzhos, Ianevych, and Melnyk (`arXiv:2511.02571v1`),
evaluating the three upper-triangular double sums of reciprocals over $1 \le i < l \le k$ in
terms of the harmonic numbers $H_k$ and second-order harmonic numbers $H_k^{(2)}$, together with
symmetric double-sum decompositions used in the variance derivations.

## Main declarations
- `sum_sum_Icc_of_symm`: decomposition of a symmetric double sum over $\{1, \dots, k\}^2$ into
  diagonal and twice the strict upper triangle.
- `sum_sq_Icc_eq_diag_add_two_sum_lt`: expansion of $(\sum_{i=1}^k a_i)^2$ into diagonal squares
  and twice the upper-triangular cross terms.
- `sum_Icc_Icc_inv_left`: Lemma 4.5(i), $\sum_{i=1}^{k-1}\sum_{l=i+1}^k \frac{1}{i} = k(H_k - 1)$.
- `sum_Icc_Icc_inv_right`: Lemma 4.5(ii), $\sum_{i=1}^{k-1}\sum_{l=i+1}^k \frac{1}{l} = k - H_k$.
- `sum_Icc_Icc_inv_mul`: Lemma 4.5(iii),
  $\sum_{i=1}^{k-1}\sum_{l=i+1}^k \frac{1}{i \cdot l} = \frac{1}{2}(H_k^2 - H_k^{(2)})$.

## Source correspondence
- `sum_Icc_Icc_inv_left`, `sum_Icc_Icc_inv_right`, `sum_Icc_Icc_inv_mul`:
  `ManzhosIanevychMelnyk.tex` Section 4, Lemma 4.5 (`lem1`).
-/

namespace Papers.arxiv_2511_02571

open Finset

public section

/-- Decomposition of a symmetric double sum over `Finset.Icc 1 k` into the diagonal plus twice
the strict upper triangle `1 ≤ i < l ≤ k`. -/
theorem sum_sum_Icc_of_symm (k : ℕ) (c : ℕ → ℕ → ℝ) (hc : ∀ i l, c i l = c l i) :
    (∑ i ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc 1 k, c i l) =
      (∑ i ∈ Finset.Icc 1 k, c i i) +
        2 * ∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, c i l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit1, Finset.sum_insert hnotmem]
    simp_rw [Finset.sum_insert hnotmem]
    rw [Finset.sum_add_distrib, ih]
    have hrow :
        (∑ x ∈ Finset.Icc 1 k, c (k + 1) x) = ∑ i ∈ Finset.Icc 1 k, c i (k + 1) :=
      Finset.sum_congr rfl fun i _ ↦ hc (k + 1) i
    rw [hrow]
    have htri :
        (∑ i ∈ Finset.Icc 1 k, ∑ l ∈ Finset.Icc (i + 1) (k + 1), c i l) =
          (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, c i l) +
            ∑ i ∈ Finset.Icc 1 k, c i (k + 1) := by
      have hterm : ∀ i ∈ Finset.Icc 1 k,
          (∑ l ∈ Finset.Icc (i + 1) (k + 1), c i l) =
            (∑ l ∈ Finset.Icc (i + 1) k, c i l) + c i (k + 1) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hins : Finset.Icc (i + 1) (k + 1) = insert (k + 1) (Finset.Icc (i + 1) k) := by
          ext l
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnm : k + 1 ∉ Finset.Icc (i + 1) k := by simp
        rw [hins, Finset.sum_insert hnm, add_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      cases k with
      | zero => simp
      | succ m =>
        have hsplitk : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnmk : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplitk, Finset.sum_insert hnmk]
        simp
    simp only [Nat.add_sub_cancel]
    rw [htri]
    ring

/-- Expansion of $(\sum_{i=1}^k a_i)^2$ into diagonal squares plus twice the upper-triangular
products. -/
theorem sum_sq_Icc_eq_diag_add_two_sum_lt (k : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 k, a i) ^ 2 =
      (∑ i ∈ Finset.Icc 1 k, a i ^ 2) +
        2 * ∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, a i * a l := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sum_sum_Icc_of_symm k (fun i l ↦ a i * a l) (fun i l ↦ mul_comm _ _)]
  simp only [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq (a i)).symm

/-- Lemma 4.5(i) (`lem1`): for any $k \ge 1$,
$\sum_{i=1}^{k-1} \sum_{l=i+1}^k \frac{1}{i} = k (H_k - 1)$. -/
theorem sum_Icc_Icc_inv_left {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ _l ∈ Finset.Icc (i + 1) k, (1 / (i : ℝ))) =
      (k : ℝ) * ((harmonic k : ℝ) - 1) := by
  have hinner : ∀ i ∈ Finset.Icc 1 (k - 1),
      (∑ _l ∈ Finset.Icc (i + 1) k, (1 / (i : ℝ))) = (k : ℝ) * (1 / (i : ℝ)) - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub, Nat.cast_sub (by omega : i ≤ k)]
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsplit : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
  have hsum_hk : (∑ i ∈ Finset.Icc 1 (k - 1), (1 / (i : ℝ))) = (harmonic k : ℝ) - 1 / (k : ℝ) := by
    rw [harmonic_cast_real, hsplit, Finset.sum_insert hnotmem]
    ring
  rw [hsum_hk, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : k - 1 + 1 - 1 = k - 1 := by omega
  rw [hcard, Nat.cast_sub hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Lemma 4.5(ii) (`lem1`): for any $k \ge 1$,
$\sum_{i=1}^{k-1} \sum_{l=i+1}^k \frac{1}{l} = k - H_k$. -/
theorem sum_Icc_Icc_inv_right {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, (1 / (l : ℝ))) =
      (k : ℝ) - (harmonic k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit1 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem1 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    have hterm : ∀ i ∈ Finset.Icc 1 (m - 1),
        (∑ l ∈ Finset.Icc (i + 1) (m + 1), (1 / (l : ℝ))) =
          (∑ l ∈ Finset.Icc (i + 1) m, (1 / (l : ℝ))) + 1 / ((m + 1 : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hins : Finset.Icc (i + 1) (m + 1) = insert (m + 1) (Finset.Icc (i + 1) m) := by
        ext l
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnm : m + 1 ∉ Finset.Icc (i + 1) m := by simp
      rw [hins, Finset.sum_insert hnm, add_comm]
    simp only [Nat.add_sub_cancel]
    rw [hsplit1, Finset.sum_insert hnotmem1, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ih]
    have hlast :
        (∑ l ∈ Finset.Icc (m + 1) (m + 1), (1 / (l : ℝ))) = 1 / ((m + 1 : ℕ) : ℝ) := by
      simp
    rw [hlast, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : m - 1 + 1 - 1 = m - 1 := by omega
    rw [hcard, Nat.cast_sub hm]
    have hhk : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      rw [one_div]
    rw [hhk]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Lemma 4.5(iii) (`lem1`): for any $k \ge 1$ (and in fact all $k \in \mathbb{N}$),
$\sum_{i=1}^{k-1} \sum_{l=i+1}^k \frac{1}{i \cdot l} =
\frac{1}{2}\left(H_k^2 - H_k^{(2)}\right)$. -/
theorem sum_Icc_Icc_inv_mul (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 (k - 1),
        ∑ l ∈ Finset.Icc (i + 1) k, (1 / ((i : ℝ) * (l : ℝ)))) =
      (1 / 2 : ℝ) * ((harmonic k : ℝ) ^ 2 - (harmonicSecond k : ℝ)) := by
  have hsq := sum_sq_Icc_eq_diag_add_two_sum_lt k (fun i : ℕ ↦ (1 / (i : ℝ)))
  rw [← harmonic_cast_real] at hsq
  have hdiag : (∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ^ 2) = (harmonicSecond k : ℝ) := by
    rw [harmonicSecond_cast_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod :
      (∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, (1 / (i : ℝ)) * (1 / (l : ℝ))) =
        ∑ i ∈ Finset.Icc 1 (k - 1), ∑ l ∈ Finset.Icc (i + 1) k, (1 / ((i : ℝ) * (l : ℝ))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hdiag, hprod] at hsq
  linarith

end

end Papers.arxiv_2511_02571
