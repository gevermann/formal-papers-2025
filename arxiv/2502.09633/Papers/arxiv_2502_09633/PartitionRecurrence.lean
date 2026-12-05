module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09633.PartitionMatrix

/-!
# Diagonal Closed Form, Three-Term Column Recurrence, Positivity, and Row Monotonicity

This module formalizes the structural recurrences, uniform row-sign law, strict row-wise
monotonicity, and subtotal domination in Thomas L. Curtright's preprint *Bernoulli Partitions*
(`arXiv:2502.09633`, lines 281–296 and 325–350):

* the exact diagonal formula $\mathbf{M}_{n, n}^{-1} = (-1)^{n + 1} \frac{(n!)^2}{(2n + 1)!}$
  and $b_n(n) = \frac{(n!)^2}{(2n + 1)!}$ for all $n \ge 1$;
* the exact three-term rational recurrence across columns of $\mathbf{M}^{-1}$ for all $m \ge 2$
  and $n \ge 3$:
  $$(2n + 1) \mathbf{M}_{m, n}^{-1} = (2n - 3) \mathbf{M}_{m, n - 1}^{-1} +
  \frac{m(2m - 1)}{2(2n - 1)} \mathbf{M}_{m - 1, n - 2}^{-1};$$
* the exact partial-sum identity for $m \ge 3$ and $3 \le n \le m$,
  $$(2n + 1)(2n - 1) b_m(n) = \frac{m(2m - 1)}{2} \sum_{j = n - 1}^{m - 1} b_{m - 1}(j),$$
  positivity $0 < b_m(n)$ (`bernoulliPartition_pos`), the uniform row-sign law
  $b_m(n) = (-1)^{m+1} \mathbf{M}_{m, n}^{-1}$ (`signedPartition_eq_bernoulliPartition`), Equation
  `(4)` $|B_{2m}| = \sum_{n=2}^m b_m(n)$ (`abs_bernoulli_eq_sum_bernoulliPartition`), the universal
  ratio $b_m(3) = \frac{3}{7} b_m(2)$ for $m \ge 3$ (`bernoulliPartition_col_three_eq`), strict
  row decay $2 b_m(n + 1) < b_m(n)$ (`two_mul_bernoulliPartition_succ_lt`), and subtotal domination
  $\sum_{j=n+1}^m b_m(j) < b_m(n)$ (`bernoulliPartition_subtotal_lt`).

## Main declarations

* `Papers.arxiv_2502_09633.partitionMatrixEntry_diag`,
  `Papers.arxiv_2502_09633.partitionMatrixInvEntry_diag`,
  `Papers.arxiv_2502_09633.bernoulliPartition_diag`: diagonal closed forms for $\mathbf{M}$,
  $\mathbf{M}^{-1}$, and $b_n(n)$.
* `Papers.arxiv_2502_09633.partitionMatrixInvEntry_recurrence`: exact three-term recurrence for
  $\mathbf{M}_{m, n}^{-1}$ ($m \ge 2, n \ge 3$).
* `Papers.arxiv_2502_09633.signedPartition`, `Papers.arxiv_2502_09633.signedPartition_def`,
  `Papers.arxiv_2502_09633.signedPartition_eq_bernoulliPartition`,
  `Papers.arxiv_2502_09633.abs_bernoulli_eq_sum_bernoulliPartition`: uniform row-sign law and
  Equation `(4)` ($|B_{2m}| = \sum_{n=2}^m b_m(n)$ for all $m \ge 2$).
* `Papers.arxiv_2502_09633.bernoulliPartition_pos`,
  `Papers.arxiv_2502_09633.bernoulliPartition_col_three_eq`,
  `Papers.arxiv_2502_09633.two_mul_bernoulliPartition_succ_lt`,
  `Papers.arxiv_2502_09633.bernoulliPartition_strictAntiOn_row`,
  `Papers.arxiv_2502_09633.bernoulliPartition_subtotal_lt`: positivity, $3/7$ ratio, strict
  monotonicity, and subtotal domination.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 281–296 and 325–350):
  - Column-3-to-column-2 ratio $3/7$, subtotal domination, and strict row monotonicity (lines
    282–285, 344–350): `bernoulliPartition_col_three_eq`, `bernoulliPartition_subtotal_lt`,
    `bernoulliPartition_strictAntiOn_row`.
  - Uniform row-sign law (lines 293–296) and Equation `(4)` finite partition of $|B_{2m}|$ (lines
    340–343): `signedPartition_eq_bernoulliPartition`, `abs_bernoulli_eq_sum_bernoulliPartition`.
  - Diagonal closed form (line 326): `partitionMatrixInvEntry_diag`, `bernoulliPartition_diag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09633

open Finset
open scoped Nat BigOperators

/-! ### Diagonal closed form and three-term column recurrence -/

/-- Diagonal entry $\mathbf{M}_{n, n} = (-1)^{n + 1} \frac{(2n + 1)!}{(n!)^2}$ for $n \ge 1$. -/
theorem partitionMatrixEntry_diag {n : ℕ} (hn : 1 ≤ n) :
    partitionMatrixEntry n n =
      (-1 : ℚ) ^ (n + 1) * (((2 * n + 1)! : ℕ) : ℚ) / ((n ! : ℕ) : ℚ) ^ 2 := by
  rw [partitionMatrixEntry_def, ite_eq_right (by omega)]
  have h1 : (2 * n - 1).choose n * n ! * (n - 1)! = (2 * n - 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 1)
    rwa [show 2 * n - 1 - n = n - 1 by omega] at h
  have h2 : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
    rw [show 2 * n + 1 = (2 * n) + 1 by omega, Nat.choose_succ_self_right]
  have hmul1 : ((2 * n - 1).choose n : ℚ) * ((n ! : ℕ) : ℚ) * (((n - 1)! : ℕ) : ℚ) =
      (((2 * n - 1)! : ℕ) : ℚ) := by
    exact_mod_cast h1
  have hfac_n : ((n ! : ℕ) : ℚ) = (n : ℚ) * (((n - 1)! : ℕ) : ℚ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast; ring
  have hfac_2n1 : (((2 * n + 1)! : ℕ) : ℚ) =
      (2 * (n : ℚ) + 1) * (2 * (n : ℚ)) * (((2 * n - 1)! : ℕ) : ℚ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * k + 1), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    push_cast; ring
  rw [h2, hfac_2n1]
  have hden_eq : ((n ! : ℕ) : ℚ) ^ 2 = ((n ! : ℕ) : ℚ) * (n : ℚ) * (((n - 1)! : ℕ) : ℚ) := by
    rw [sq]; nth_rw 2 [hfac_n]; ring
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hn1 : (((n - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
  have hnf : ((n ! : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hden_eq, ← hmul1]
  field_simp [hn0, hn1, hnf]
  push_cast; ring

/-- Exact diagonal entry $\mathbf{M}_{n, n}^{-1} = (-1)^{n + 1} \frac{(n!)^2}{(2n + 1)!}$ for
every $n \ge 1$. -/
theorem partitionMatrixInvEntry_diag {n : ℕ} (hn : 1 ≤ n) :
    partitionMatrixInvEntry n n =
      (-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ) := by
  have hmul := partitionMatrix_mul_inv_eq_ite hn hn
  simp only [↓reduceIte, max_self] at hmul
  have hsingle :
      (∑ j ∈ Finset.Icc 1 n, partitionMatrixEntry n j * partitionMatrixInvEntry j n) =
        partitionMatrixEntry n n * partitionMatrixInvEntry n n := by
    refine Finset.sum_eq_single n ?_ (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot)
    intro j hj hjn
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [partitionMatrixInvEntry_eq_zero_of_lt (by omega : j < n), mul_zero]
  rw [hsingle, partitionMatrixEntry_diag hn] at hmul
  have h2n1 : (((2 * n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
  have hn_fac : ((n ! : ℕ) : ℚ) ≠ 0 := by positivity
  have hsgn : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsq : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul' : partitionMatrixInvEntry n n *
      ((-1 : ℚ) ^ (n + 1) * (((2 * n + 1)! : ℕ) : ℚ) / ((n ! : ℕ) : ℚ) ^ 2) = 1 := by
    linear_combination hmul
  calc partitionMatrixInvEntry n n
      = partitionMatrixInvEntry n n *
          (((-1 : ℚ) ^ (n + 1) * (((2 * n + 1)! : ℕ) : ℚ) / ((n ! : ℕ) : ℚ) ^ 2) *
            ((-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ))) := by
          have hid :
              (((-1 : ℚ) ^ (n + 1) * (((2 * n + 1)! : ℕ) : ℚ) / ((n ! : ℕ) : ℚ) ^ 2) *
                ((-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ))) = 1 := by
            field_simp [h2n1, hn_fac, hsgn]
            rw [sq, hsq]
          rw [hid, mul_one]
    _ = (partitionMatrixInvEntry n n *
          ((-1 : ℚ) ^ (n + 1) * (((2 * n + 1)! : ℕ) : ℚ) / ((n ! : ℕ) : ℚ) ^ 2)) *
          ((-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ)) := by ring
    _ = (-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ) := by
          rw [hmul', one_mul]

/-- Exact diagonal partition entry $b_n(n) = \frac{(n!)^2}{(2n + 1)!}$ for every $n \ge 1$. -/
theorem bernoulliPartition_diag {n : ℕ} (hn : 1 ≤ n) :
    bernoulliPartition n n = ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ) := by
  rw [bernoulliPartition_def, partitionMatrixInvEntry_diag hn]
  have hnn : (0 : ℚ) ≤ ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ) := by positivity
  rw [show (-1 : ℚ) ^ (n + 1) * ((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ) =
      (-1 : ℚ) ^ (n + 1) * (((n ! : ℕ) : ℚ) ^ 2 / (((2 * n + 1)! : ℕ) : ℚ)) by ring,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn]

private lemma descFactorial_two_mul_sub_five_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 2 * k + 2 ≤ n) :
    ((2 * n - 5 - 2 * k).descFactorial (n - 2) : ℚ) =
      ((n : ℚ) - 2 - 2 * (k : ℚ)) * ((2 * n - 5 - 2 * k).descFactorial (n - 3) : ℚ) := by
  by_cases hlt : 2 * n - 5 - 2 * k < n - 3
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero]
  · obtain ⟨r, hr⟩ : ∃ r, 2 * n - 5 - 2 * k = (n - 3) + r :=
      ⟨2 * n - 5 - 2 * k - (n - 3), by omega⟩
    have hr_cast : (r : ℚ) = (n : ℚ) - 2 - 2 * (k : ℚ) := by
      have hcast : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hsub : ((2 * n - 5 - 2 * k : ℕ) : ℚ) = 2 * (n : ℚ) - 5 - 2 * (k : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      have hr' : ((2 * n - 5 - 2 * k : ℕ) : ℚ) = ((n - 3 : ℕ) : ℚ) + (r : ℚ) := by
        exact_mod_cast hr
      linarith
    rw [show n - 2 = (n - 3) + 1 by omega, Nat.descFactorial_succ,
      show 2 * n - 5 - 2 * k - (n - 3) = r by omega, Nat.cast_mul, hr_cast, mul_comm]

private lemma descFactorial_two_mul_sub_three_eq (n k : ℕ) (hn : 4 ≤ n) (hk : 2 * k + 2 ≤ n) :
    ((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℚ) =
      (2 * (n : ℚ) - 3 - 2 * (k : ℚ)) * (2 * (n : ℚ) - 4 - 2 * (k : ℚ)) *
        ((2 * n - 5 - 2 * k).descFactorial (n - 3) : ℚ) := by
  have h1 : 2 * n - 3 - 2 * k = (2 * n - 4 - 2 * k) + 1 := by omega
  have h2 : 2 * n - 4 - 2 * k = (2 * n - 5 - 2 * k) + 1 := by omega
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hn2 : n - 2 = (n - 3) + 1 := by omega
  have hc1 : ((2 * n - 4 - 2 * k + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 3 - 2 * (k : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hc2 : ((2 * n - 5 - 2 * k + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 4 - 2 * (k : ℚ) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hn1, h1, Nat.succ_descFactorial_succ, Nat.cast_mul, hc1,
    hn2, h2, Nat.succ_descFactorial_succ, Nat.cast_mul, hc2, mul_assoc]

/-- Exact three-term column recurrence for $\mathbf{M}^{-1}$: for every $m \ge 2$ and $n \ge 3$,
$$(2n + 1)\mathbf{M}_{m, n}^{-1} = (2n - 3)\mathbf{M}_{m, n - 1}^{-1} +
\frac{m(2m - 1)}{2(2n - 1)} \mathbf{M}_{m - 1, n - 2}^{-1}.$$ -/
theorem partitionMatrixInvEntry_recurrence {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (2 * (n : ℚ) + 1) * partitionMatrixInvEntry m n =
      (2 * (n : ℚ) - 3) * partitionMatrixInvEntry m (n - 1) +
        ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1))) *
          partitionMatrixInvEntry (m - 1) (n - 2) := by
  by_cases hmn_gt : m + 1 < n
  · rw [partitionMatrixInvEntry_eq_zero_of_lt (by omega : m < n),
      partitionMatrixInvEntry_eq_zero_of_lt (by omega : m < n - 1),
      partitionMatrixInvEntry_eq_zero_of_lt (by omega : m - 1 < n - 2)]
    ring
  · by_cases hmn_succ : m + 1 = n
    · subst hmn_succ
      rw [partitionMatrixInvEntry_eq_zero_of_lt (by omega : m < m + 1), mul_zero,
        Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega,
        partitionMatrixInvEntry_diag (by omega : 1 ≤ m),
        partitionMatrixInvEntry_diag (by omega : 1 ≤ m - 1)]
      have hm_fac : ((m ! : ℕ) : ℚ) = (m : ℚ) * (((m - 1)! : ℕ) : ℚ) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; ring
      have h2m1_fac : (((2 * m + 1)! : ℕ) : ℚ) =
          (2 * (m : ℚ) + 1) * (2 * (m : ℚ)) * (((2 * m - 1)! : ℕ) : ℚ) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ (2 * k + 1), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        push_cast; ring
      have h2m1_sub : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      rw [h2m1_sub, show (m - 1) + 1 = m by omega, hm_fac, h2m1_fac, pow_succ (-1 : ℚ) m]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      have hm1_fac : (((m - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2m1_ne : (((2 * m - 1)! : ℕ) : ℚ) ≠ 0 := by positivity
      have h2m_add : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      have h2m_add' : 2 * ((m : ℚ) + 1) - 1 ≠ 0 := by linarith [hm0]
      field_simp [hm0, hm1_fac, h2m1_ne, h2m_add, h2m_add']
      ring
    · have hnm : n ≤ m := by omega
      rcases eq_or_ne n 3 with rfl | hn4
      · rw [show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega,
          partitionMatrixInvEntry_col_one_eq_zero (by omega : 2 ≤ m - 1), mul_zero, add_zero,
          partitionMatrixInvEntry_def, ite_eq_right (by omega : ¬ (m = 0 ∨ 3 = 0 ∨ m < 3)),
          ite_eq_right (by omega : (3 : ℕ) ≠ 1),
          partitionMatrixInvEntry_def, ite_eq_right (by omega : ¬ (m = 0 ∨ 2 = 0 ∨ m < 2)),
          ite_eq_right (by omega : (2 : ℕ) ≠ 1)]
        norm_num
        ring
      · have hn4' : 4 ≤ n := by omega
        rw [partitionMatrixInvEntry_def,
          ite_eq_right (by omega : ¬ (m = 0 ∨ n = 0 ∨ m < n)),
          ite_eq_right (by omega : n ≠ 1),
          partitionMatrixInvEntry_def,
          ite_eq_right (by omega : ¬ (m = 0 ∨ (n - 1) = 0 ∨ m < n - 1)),
          ite_eq_right (by omega : n - 1 ≠ 1),
          partitionMatrixInvEntry_def,
          ite_eq_right (by omega : ¬ ((m - 1) = 0 ∨ (n - 2) = 0 ∨ m - 1 < n - 2)),
          ite_eq_right (by omega : n - 2 ≠ 1)]
        let A : ℕ → ℚ := fun k ↦
          (((2 * n - 5 - 2 * k).descFactorial (n - 3) : ℕ) : ℚ) / (((2 * k + 1)! : ℕ) : ℚ) *
            (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
              _root_.bernoulli (2 * m - 2 * k - 2)
        have hsum_main :
            (∑ k ∈ Finset.range (n / 2),
                (((2 * n - 3 - 2 * k).descFactorial (n - 1) : ℕ) : ℚ) /
                  (((2 * k + 1)! : ℕ) : ℚ) *
                  (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
                    _root_.bernoulli (2 * m - 2 * k - 2)) =
              2 * (2 * (n : ℚ) - 3) *
                (∑ k ∈ Finset.range (n / 2), ((n : ℚ) - 2 - 2 * (k : ℚ)) * A k) +
              ∑ k ∈ Finset.range (n / 2), (2 * (k : ℚ) * (2 * (k : ℚ) + 1)) * A k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k < n / 2 := Finset.mem_range.mp hk
          rw [descFactorial_two_mul_sub_three_eq n k hn4' (by omega)]
          have hpoly : (2 * (n : ℚ) - 3 - 2 * (k : ℚ)) * (2 * (n : ℚ) - 4 - 2 * (k : ℚ)) =
              2 * (2 * (n : ℚ) - 3) * ((n : ℚ) - 2 - 2 * (k : ℚ)) +
                2 * (k : ℚ) * (2 * (k : ℚ) + 1) := by ring
          dsimp only [A]
          rw [hpoly]
          ring
        have hsum_prev_col :
            (∑ k ∈ Finset.range ((n - 1) / 2),
                (((2 * (n - 1) - 3 - 2 * k).descFactorial ((n - 1) - 1) : ℕ) : ℚ) /
                  (((2 * k + 1)! : ℕ) : ℚ) *
                  (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
                    _root_.bernoulli (2 * m - 2 * k - 2)) =
              ∑ k ∈ Finset.range (n / 2), ((n : ℚ) - 2 - 2 * (k : ℚ)) * A k := by
          have hterm_eq : ∀ k, 2 * k + 2 ≤ n →
              (((2 * (n - 1) - 3 - 2 * k).descFactorial ((n - 1) - 1) : ℕ) : ℚ) /
                (((2 * k + 1)! : ℕ) : ℚ) *
                (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2 * k - 2)! : ℕ) : ℚ) *
                  _root_.bernoulli (2 * m - 2 * k - 2) =
                ((n : ℚ) - 2 - 2 * (k : ℚ)) * A k := by
            intro k hk
            rw [show 2 * (n - 1) - 3 - 2 * k = 2 * n - 5 - 2 * k by omega,
              show (n - 1) - 1 = n - 2 by omega,
              descFactorial_two_mul_sub_five_succ n k hn4' hk]
            dsimp only [A]; ring
          rcases Nat.even_or_odd n with ⟨K, rfl⟩ | ⟨K, rfl⟩
          · have hK2 : 2 ≤ K := by omega
            have hr1 : (K + K - 1) / 2 = K - 1 := by omega
            have hr2 : (K + K) / 2 = (K - 1) + 1 := by omega
            rw [hr1, hr2, Finset.sum_range_succ]
            have hvanish : ((↑(K + K) : ℚ) - 2 - 2 * (↑(K - 1) : ℚ)) * A (K - 1) = 0 := by
              have hz : (↑(K + K) : ℚ) - 2 - 2 * (↑(K - 1) : ℚ) = 0 := by
                rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring
              rw [hz, zero_mul]
            rw [hvanish, add_zero]
            exact Finset.sum_congr rfl fun k hk ↦
              hterm_eq k (by have := Finset.mem_range.mp hk; omega)
          · have hr1 : (2 * K + 1 - 1) / 2 = K := by omega
            have hr2 : (2 * K + 1) / 2 = K := by omega
            rw [hr1, hr2]
            exact Finset.sum_congr rfl fun k hk ↦
              hterm_eq k (by have := Finset.mem_range.mp hk; omega)
        have hsum_prev_diag :
            (∑ k ∈ Finset.range (n / 2), (2 * (k : ℚ) * (2 * (k : ℚ) + 1)) * A k) =
              2 * (m : ℚ) * (2 * (m : ℚ) - 1) *
                ∑ j ∈ Finset.range ((n - 2) / 2),
                  (((2 * (n - 2) - 3 - 2 * j).descFactorial ((n - 2) - 1) : ℕ) : ℚ) /
                    (((2 * j + 1)! : ℕ) : ℚ) *
                    (((2 * (m - 1))! : ℕ) : ℚ) / (((2 * (m - 1) - 2 * j - 2)! : ℕ) : ℚ) *
                      _root_.bernoulli (2 * (m - 1) - 2 * j - 2) := by
          have hr_div : n / 2 = (n - 2) / 2 + 1 := by omega
          rw [hr_div, Finset.sum_range_succ']
          simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have heq1 : 2 * n - 5 - 2 * (j + 1) = 2 * (n - 2) - 3 - 2 * j := by omega
          have heq2 : n - 3 = (n - 2) - 1 := by omega
          have heq3 : 2 * m - 2 * (j + 1) - 2 = 2 * (m - 1) - 2 * j - 2 := by omega
          have hfac_j : (((2 * (j + 1) + 1)! : ℕ) : ℚ) =
              (2 * ((j + 1 : ℕ) : ℚ) + 1) * (2 * ((j + 1 : ℕ) : ℚ)) *
                (((2 * j + 1)! : ℕ) : ℚ) := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ (2 * j + 1)]
            push_cast; ring
          have hfac_m : (((2 * m)! : ℕ) : ℚ) =
              2 * (m : ℚ) * (2 * (m : ℚ) - 1) * (((2 * (m - 1))! : ℕ) : ℚ) := by
            obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ (2 * r), show r + 1 - 1 = r by omega]
            push_cast; ring
          have hj_ne1 : (2 * ((j + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have hj_ne2 : (2 * ((j + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
          have h2j1_ne : (((2 * j + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
          have h2m_ne : (((2 * (m - 1) - 2 * j - 2)! : ℕ) : ℚ) ≠ 0 := by positivity
          dsimp only [A]
          rw [heq1, heq2, heq3, hfac_j, hfac_m]
          field_simp [hj_ne1, hj_ne2, h2j1_ne, h2m_ne]
        have hfac_n2 : (((n - 2)! : ℕ) : ℚ) = ((n : ℚ) - 2) * (((n - 3)! : ℕ) : ℚ) := by
          obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
          rw [show r + 3 - 2 = r + 1 by omega, show r + 3 - 3 = r by omega, Nat.factorial_succ]
          push_cast; ring
        have hfac_2n3 : (((2 * n - 3)! : ℕ) : ℚ) =
            (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 4) * (((2 * n - 5)! : ℕ) : ℚ) := by
          obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
          rw [show 2 * (r + 3) - 3 = (2 * r + 2) + 1 by omega,
            show 2 * (r + 3) - 5 = 2 * r + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ (2 * r + 1)]
          push_cast; ring
        have hc_n1_sq : 4 * ((n - 1 : ℕ) : ℚ) ^ 2 - 1 =
            (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) := by
          rw [Nat.cast_sub (by omega)]; norm_num; ring
        have hc_n2_sq : 4 * ((n - 2 : ℕ) : ℚ) ^ 2 - 1 =
            (2 * (n : ℚ) - 3) * (2 * (n : ℚ) - 5) := by
          rw [Nat.cast_sub (by omega)]; norm_num; ring
        have hc_n_sq : 4 * (n : ℚ) ^ 2 - 1 = (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) := by ring
        have hc_n2_fac : (((n - 1 - 2)! : ℕ) : ℚ) = (((n - 3)! : ℕ) : ℚ) := by
          rw [show n - 1 - 2 = n - 3 by omega]
        have hc_2n5_fac : (((2 * (n - 1) - 3)! : ℕ) : ℚ) = (((2 * n - 5)! : ℕ) : ℚ) := by
          rw [show 2 * (n - 1) - 3 = 2 * n - 5 by omega]
        have hc_n4_fac : (((n - 2 - 2)! : ℕ) : ℚ) = (((n - 4)! : ℕ) : ℚ) := by
          rw [show n - 2 - 2 = n - 4 by omega]
        have hc_n3_fac : (((n - 3)! : ℕ) : ℚ) = ((n : ℚ) - 3) * (((n - 4)! : ℕ) : ℚ) := by
          obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
          rw [show r + 4 - 3 = r + 1 by omega, show r + 4 - 4 = r by omega, Nat.factorial_succ]
          push_cast; ring
        have hc_2n7_fac : (((2 * (n - 2) - 3)! : ℕ) : ℚ) = (((2 * n - 7)! : ℕ) : ℚ) := by
          rw [show 2 * (n - 2) - 3 = 2 * n - 7 by omega]
        have hc_2n5_step : (((2 * n - 5)! : ℕ) : ℚ) =
            (2 * (n : ℚ) - 5) * (2 * (n : ℚ) - 6) * (((2 * n - 7)! : ℕ) : ℚ) := by
          obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
          rw [show 2 * (r + 4) - 5 = (2 * r + 2) + 1 by omega,
            show 2 * (r + 4) - 7 = 2 * r + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ (2 * r + 1)]
          push_cast; ring
        rw [hsum_main, hsum_prev_col, hsum_prev_diag]
        set S1 := ∑ k ∈ Finset.range (n / 2), ((n : ℚ) - 2 - 2 * (k : ℚ)) * A k
        set S2 := ∑ j ∈ Finset.range ((n - 2) / 2),
          (((2 * (n - 2) - 3 - 2 * j).descFactorial ((n - 2) - 1) : ℕ) : ℚ) /
            (((2 * j + 1)! : ℕ) : ℚ) *
            (((2 * (m - 1))! : ℕ) : ℚ) / (((2 * (m - 1) - 2 * j - 2)! : ℕ) : ℚ) *
              _root_.bernoulli (2 * (m - 1) - 2 * j - 2)
        have hn_ge4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn4'
        have hnz0 : (2 * (n : ℚ) + 1) ≠ 0 := by linarith
        have hnz4 : (2 * (n : ℚ) - 1) ≠ 0 := by linarith
        have hnz5 : (2 * (n : ℚ) - 3) ≠ 0 := by linarith
        have hnz6 : (2 * (n : ℚ) - 5) ≠ 0 := by linarith
        have hnz7 : ((n : ℚ) - 2) ≠ 0 := by linarith
        have hnz8 : ((n : ℚ) - 3) ≠ 0 := by linarith
        have hnz11 : (2 * (n : ℚ) - 4) ≠ 0 := by linarith
        have hnz12 : (2 * (n : ℚ) - 6) ≠ 0 := by linarith
        have hnz9 : (((2 * n - 7)! : ℕ) : ℚ) ≠ 0 := by positivity
        have hnz10 : (((n - 4)! : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hc_n_sq, hc_n1_sq, hc_n2_sq, hc_n2_fac, hc_2n5_fac, hc_n4_fac, hc_2n7_fac,
          hfac_n2, hc_n3_fac, hfac_2n3, hc_2n5_step]
        field_simp [hnz0, hnz4, hnz5, hnz6, hnz7, hnz8, hnz9, hnz10, hnz11, hnz12]
        ring

/-! ### Unsigned partitions $b_m(n)$, row-sign law, Equation `(4)`, and subtotal domination -/

/-- Signed inverse matrix entry $(-1)^{m+1} \mathbf{M}_{m, n}^{-1}$. -/
def signedPartition (m n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m n

/-- Definitional expansion of `signedPartition`. -/
theorem signedPartition_def (m n : ℕ) :
    signedPartition m n = (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m n := rfl

private lemma signedPartition_eq_zero_of_lt {m n : ℕ} (h : m < n) :
    signedPartition m n = 0 := by
  rw [signedPartition_def, partitionMatrixInvEntry_eq_zero_of_lt h, mul_zero]

private lemma signedPartition_recurrence {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (2 * (n : ℚ) + 1) * signedPartition m n =
      (2 * (n : ℚ) - 3) * signedPartition m (n - 1) -
        ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1))) *
          signedPartition (m - 1) (n - 2) := by
  have hrec := partitionMatrixInvEntry_recurrence hm hn
  have hmul := congr_arg ((-1 : ℚ) ^ (m + 1) * ·) hrec
  have hsgn : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ ((m - 1) + 1)) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ (-1 : ℚ) (k + 1)]
    ring
  rw [mul_add, mul_left_comm ((-1 : ℚ) ^ (m + 1)) (2 * (n : ℚ) + 1),
    mul_left_comm ((-1 : ℚ) ^ (m + 1)) (2 * (n : ℚ) - 3),
    mul_left_comm ((-1 : ℚ) ^ (m + 1)) ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * (n : ℚ) - 1)))]
    at hmul
  dsimp only [signedPartition] at hmul ⊢
  nth_rw 3 [hsgn] at hmul
  linear_combination hmul

private lemma signedPartition_col_two_eq {m : ℕ} (hm : 2 ≤ m) :
    signedPartition m 2 =
      ((m : ℚ) * (2 * (m : ℚ) - 1) / 30) * |_root_.bernoulli (2 * m - 2)| := by
  rw [signedPartition_def, partitionMatrixInvEntry_def,
    ite_eq_right (by omega : ¬ (m = 0 ∨ 2 = 0 ∨ m < 2)), ite_eq_right (by omega : (2 : ℕ) ≠ 1)]
  simp only [Nat.reduceDiv, Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.sub_zero,
    Nat.reduceSub, Nat.descFactorial_self, Nat.cast_one, Nat.factorial_zero]
  obtain ⟨K, hK⟩ : ∃ K, 2 * m - 2 = 2 * K := ⟨m - 1, by omega⟩
  have hK1 : 1 ≤ K := by omega
  have hB : -((-1 : ℚ) ^ (m + 1) * _root_.bernoulli (2 * m - 2)) =
      |_root_.bernoulli (2 * m - 2)| := by
    have hbr := bernoulli_two_mul_eq_neg_one_pow_mul_abs hK1
    have hbr_q : (_root_.bernoulli (2 * K) : ℝ) =
        ((-1 : ℚ) ^ (K + 1) * |_root_.bernoulli (2 * K)| : ℚ) := by
      push_cast; exact hbr
    have hbr_q' : _root_.bernoulli (2 * K) =
        (-1 : ℚ) ^ (K + 1) * |_root_.bernoulli (2 * K)| := Rat.cast_injective hbr_q
    have hsgn : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (K + 1) = -1 := by
      rw [← pow_add, show m + 1 + (K + 1) = 2 * (K + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hK, hbr_q', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]
    calc -((-1 : ℚ) ^ (m + 1) * ((-1 : ℚ) ^ (K + 1) * |_root_.bernoulli (2 * K)|))
        = -(((-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (K + 1)) * |_root_.bernoulli (2 * K)|) := by ring
      _ = |_root_.bernoulli (2 * K)| := by rw [hsgn]; ring
  have hfac_m : (((2 * m)! : ℕ) : ℚ) =
      2 * (m : ℚ) * (2 * (m : ℚ) - 1) * (((2 * m - 2)! : ℕ) : ℚ) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    rw [show 2 * (r + 1) - 2 = 2 * r by omega,
      show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ (2 * r)]
    push_cast; ring
  have hfac_sub : (((2 * m - 2)! : ℕ) : ℚ) ≠ 0 := by positivity
  calc (-1 : ℚ) ^ (m + 1) *
        (-1 / (4 * (4 * (2 : ℚ) ^ 2 - 1) * 1) *
          (1 / 1 * (((2 * m)! : ℕ) : ℚ) / (((2 * m - 2)! : ℕ) : ℚ) *
            _root_.bernoulli (2 * m - 2)))
      = ((((2 * m)! : ℕ) : ℚ) / (60 * (((2 * m - 2)! : ℕ) : ℚ))) *
          (-((-1 : ℚ) ^ (m + 1) * _root_.bernoulli (2 * m - 2))) := by ring
    _ = ((m : ℚ) * (2 * (m : ℚ) - 1) / 30) * |_root_.bernoulli (2 * m - 2)| := by
          rw [hB, hfac_m]
          field_simp [hfac_sub]
          ring

private lemma signedPartition_tail_sum_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m n =
      ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) *
        ∑ j ∈ Finset.Icc (n - 1) (m - 1), signedPartition (m - 1) j := by
  by_cases hlt : m < n
  · rw [signedPartition_eq_zero_of_lt hlt, mul_zero,
      Finset.Icc_eq_empty (by omega : ¬ (n - 1 ≤ m - 1)), Finset.sum_empty, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, m + 1 - n = k := ⟨m + 1 - n, rfl⟩
    induction k generalizing n with
    | zero => omega
    | succ r ih =>
      have hnm : n ≤ m := by omega
      have hrec := signedPartition_recurrence (by omega : 2 ≤ m) (by omega : 3 ≤ n + 1)
      rw [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega] at hrec
      have hn_ge3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have h2n1_ne : (2 * (n : ℚ) + 1) ≠ 0 := by linarith
      have h2n1_cast : (2 * ((n + 1 : ℕ) : ℚ) - 1) = 2 * (n : ℚ) + 1 := by
        push_cast; ring
      have hrec_mul :
          (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m n =
            (2 * ((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n + 1 : ℕ) : ℚ) - 1) *
              signedPartition m (n + 1) +
            ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) * signedPartition (m - 1) (n - 1) := by
        have hmul := congr_arg ((2 * (n : ℚ) + 1) * ·) hrec
        have hrhs :
            (2 * (n : ℚ) + 1) *
              ((2 * ((n + 1 : ℕ) : ℚ) - 3) * signedPartition m n -
                ((m : ℚ) * (2 * (m : ℚ) - 1) / (2 * (2 * ((n + 1 : ℕ) : ℚ) - 1))) *
                  signedPartition (m - 1) (n - 1)) =
            (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m n -
              ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) * signedPartition (m - 1) (n - 1) := by
          rw [h2n1_cast]
          push_cast
          field_simp [h2n1_ne]
          ring
        rw [hrhs] at hmul
        have hlhs :
            (2 * (n : ℚ) + 1) * ((2 * ((n + 1 : ℕ) : ℚ) + 1) * signedPartition m (n + 1)) =
              (2 * ((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n + 1 : ℕ) : ℚ) - 1) *
                signedPartition m (n + 1) := by
          push_cast; ring
        rw [hlhs] at hmul
        linarith
      rcases eq_or_ne r 0 with rfl | hr0
      · have heq : m = n := by omega
        subst heq
        rw [signedPartition_eq_zero_of_lt (by omega : m < m + 1), mul_zero, zero_add] at hrec_mul
        have hIcc : Finset.Icc (m - 1) (m - 1) = {m - 1} := Finset.Icc_self (m - 1)
        rw [hrec_mul, hIcc, Finset.sum_singleton]
      · have ih' := ih (n := n + 1) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at ih'
        have hIcc : Finset.Icc (n - 1) (m - 1) = insert (n - 1) (Finset.Icc n (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hrec_mul, ih', hIcc,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, add_comm]

/-- Strict positivity of $|B_{2K}|$ for every $K \ge 1$. -/
theorem abs_bernoulli_even_pos {K : ℕ} (hK : 1 ≤ K) :
    0 < |_root_.bernoulli (2 * K)| := by
  rw [abs_pos]
  intro hz
  have habs0 : |(_root_.bernoulli (2 * K) : ℝ)| = 0 := by simp [hz]
  rw [abs_bernoulli_two_mul_eq_tsum_zeta hK] at habs0
  have hsum : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * K)) :=
    Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * K)
  have hge1 : (1 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * K) := by
    have hle := hsum.le_tsum 1 (fun k _ ↦ by positivity)
    simpa using hle
  have hpref : (0 : ℝ) < 2 * ((2 * K)! : ℝ) / (2 * Real.pi) ^ (2 * K) := by positivity
  have hpos : (0 : ℝ) < 2 * ((2 * K)! : ℝ) / (2 * Real.pi) ^ (2 * K) *
      ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * K) := by nlinarith
  linarith

private theorem signedPartition_pos_and_monotone :
    ∀ m : ℕ, 2 ≤ m →
      (∀ n, 2 ≤ n → n ≤ m → 0 < signedPartition m n) ∧
      (∀ n, 2 ≤ n → n < m → 2 * signedPartition m (n + 1) < signedPartition m n) ∧
      (∀ n, 2 ≤ n → n ≤ m →
        ∑ j ∈ Finset.Icc (n + 1) m, signedPartition m j < signedPartition m n) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hsub_of_dec :
        (∀ n, 2 ≤ n → n ≤ m → 0 < signedPartition m n) →
        (∀ n, 2 ≤ n → n < m → 2 * signedPartition m (n + 1) < signedPartition m n) →
        (∀ n, 2 ≤ n → n ≤ m →
          ∑ j ∈ Finset.Icc (n + 1) m, signedPartition m j < signedPartition m n) := by
      intro hpos hdec n hn hnm
      have hle2 : ∀ k, 2 ≤ k → k ≤ m →
          ∑ j ∈ Finset.Icc k m, signedPartition m j < 2 * signedPartition m k := by
        intro k hk
        obtain ⟨r, hr⟩ : ∃ r, m - k = r := ⟨m - k, rfl⟩
        induction r generalizing k with
        | zero =>
          intro hkm
          have hkeq : k = m := by omega
          subst hkeq
          rw [Finset.Icc_self, Finset.sum_singleton]
          linarith [hpos k hk hkm]
        | succ s ihk =>
          intro hkm
          have hlt : k < m := by omega
          have hIcc : Finset.Icc k m = insert k (Finset.Icc (k + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have ih' := ihk (k + 1) (by omega) (by omega) (by omega)
          have hd' := hdec k hk hlt
          linarith
      rcases eq_or_ne n m with hnm_eq | hlt
      · rw [hnm_eq, Finset.Icc_eq_empty (by omega : ¬ (m + 1 ≤ m)), Finset.sum_empty]
        exact hpos m hm le_rfl
      · have hlt' : n < m := by omega
        linarith [hle2 (n + 1) (by omega) hlt', hdec n hn hlt']
    rcases eq_or_ne m 2 with rfl | hm3
    · refine ⟨fun n hn hnm ↦ ?_, fun n hn hnm ↦ by omega, ?_⟩
      · have hn2 : n = 2 := by omega
        subst hn2
        rw [signedPartition_col_two_eq (by omega)]
        exact mul_pos (by norm_num) (abs_bernoulli_even_pos (K := 1) (by omega))
      · exact hsub_of_dec (fun n hn hnm ↦ by
          have hn2 : n = 2 := by omega
          subst hn2
          rw [signedPartition_col_two_eq (by omega)]
          exact mul_pos (by norm_num) (abs_bernoulli_even_pos (K := 1) (by omega)))
          (fun n hn hnm ↦ by omega)
    · have hm3' : 3 ≤ m := by omega
      obtain ⟨ih_pos, _, ih_sub⟩ := ih (m - 1) (by omega) (by omega)
      have hcol2_pos : 0 < signedPartition m 2 := by
        rw [signedPartition_col_two_eq hm, show 2 * m - 2 = 2 * (m - 1) by omega]
        have hm_ge3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3'
        have hm_pos : (0 : ℚ) < (m : ℚ) * (2 * (m : ℚ) - 1) / 30 :=
          div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
        exact mul_pos hm_pos (abs_bernoulli_even_pos (by omega))
      have hcol3_eq : 7 * signedPartition m 3 = 3 * signedPartition m 2 := by
        have hrec := signedPartition_recurrence hm (by omega : 3 ≤ 3)
        rw [show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega,
          signedPartition_def (m - 1) 1,
          partitionMatrixInvEntry_col_one_eq_zero (by omega : 2 ≤ m - 1),
          mul_zero, mul_zero, sub_zero] at hrec
        norm_num at hrec ⊢
        linarith
      have hpos : ∀ n, 2 ≤ n → n ≤ m → 0 < signedPartition m n := by
        intro n hn hnm
        rcases eq_or_ne n 2 with rfl | hn3
        · exact hcol2_pos
        · have hn3' : 3 ≤ n := by omega
          have htail := signedPartition_tail_sum_eq hm3' hn3'
          have hsum_pos : 0 < ∑ j ∈ Finset.Icc (n - 1) (m - 1), signedPartition (m - 1) j :=
            Finset.sum_pos
              (fun j hj ↦ ih_pos j (by have := (Finset.mem_Icc.mp hj).1; omega)
                (Finset.mem_Icc.mp hj).2)
              ⟨n - 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          have hm_ge3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3'
          have hm_pos : (0 : ℚ) < (m : ℚ) * (2 * (m : ℚ) - 1) / 2 :=
            div_pos (mul_pos (by linarith) (by linarith)) two_pos
          have hn_ge3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3'
          have hn_pos : (0 : ℚ) < (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) :=
            mul_pos (by linarith) (by linarith)
          have hmul_pos : 0 < ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) *
              ∑ j ∈ Finset.Icc (n - 1) (m - 1), signedPartition (m - 1) j :=
            mul_pos hm_pos hsum_pos
          rw [← htail] at hmul_pos
          exact pos_of_mul_pos_right hmul_pos hn_pos.le
      have hdec : ∀ n, 2 ≤ n → n < m → 2 * signedPartition m (n + 1) < signedPartition m n := by
        intro n hn hnm
        rcases eq_or_ne n 2 with rfl | hn3
        · linarith
        · have hn3' : 3 ≤ n := by omega
          have ht1 := signedPartition_tail_sum_eq hm3' hn3'
          have ht2 := signedPartition_tail_sum_eq hm3' (by omega : 3 ≤ n + 1)
          rw [Nat.add_sub_cancel] at ht2
          have hIcc : Finset.Icc (n - 1) (m - 1) =
              insert (n - 1) (Finset.Icc n (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hsum_split :
              (∑ j ∈ Finset.Icc (n - 1) (m - 1), signedPartition (m - 1) j) =
                signedPartition (m - 1) (n - 1) +
                  ∑ j ∈ Finset.Icc n (m - 1), signedPartition (m - 1) j := by
            rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hsub_ih := ih_sub (n - 1) (by omega) (by omega)
          rw [show n - 1 + 1 = n by omega] at hsub_ih
          set S := ∑ j ∈ Finset.Icc n (m - 1), signedPartition (m - 1) j
          have hS_pos : 0 < S := Finset.sum_pos
            (fun j hj ↦ ih_pos j (by have := (Finset.mem_Icc.mp hj).1; omega)
              (Finset.mem_Icc.mp hj).2)
            ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
          have hm_ge3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3'
          have hm_pos : (0 : ℚ) < (m : ℚ) * (2 * (m : ℚ) - 1) / 2 :=
            div_pos (mul_pos (by linarith) (by linarith)) two_pos
          have hn_ge3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn3'
          have h2n1_pos : (0 : ℚ) < 2 * (n : ℚ) + 1 := by linarith
          have h2n1_sub : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
          have hlt_S :
              (2 * ((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n + 1 : ℕ) : ℚ) - 1) *
                  signedPartition m (n + 1) <
                ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m n) / 2 := by
            rw [ht2, ht1, hsum_split]
            have hlt1 : S < (signedPartition (m - 1) (n - 1) + S) / 2 := by linarith
            calc ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) * S
                < ((m : ℚ) * (2 * (m : ℚ) - 1) / 2) *
                    ((signedPartition (m - 1) (n - 1) + S) / 2) :=
                  (mul_lt_mul_iff_of_pos_left hm_pos).mpr hlt1
              _ = (((m : ℚ) * (2 * (m : ℚ) - 1) / 2) *
                    (signedPartition (m - 1) (n - 1) + S)) / 2 := by ring
          have hcmp :
              (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m (n + 1) <
                (2 * ((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n + 1 : ℕ) : ℚ) - 1) *
                  signedPartition m (n + 1) := by
            have hb_pos := hpos (n + 1) (by omega) hnm
            have hid :
                (2 * ((n + 1 : ℕ) : ℚ) + 1) * (2 * ((n + 1 : ℕ) : ℚ) - 1) *
                    signedPartition m (n + 1) =
                  (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m (n + 1) +
                    (8 * (n : ℚ) + 4) * signedPartition m (n + 1) := by
              push_cast; ring
            have hdiff_pos : 0 < (8 * (n : ℚ) + 4) * signedPartition m (n + 1) := by positivity
            linarith
          have hfinal :
              (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * (2 * signedPartition m (n + 1)) <
                (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m n := by
            have hid1 :
                (2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * (2 * signedPartition m (n + 1)) =
                  2 * ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) - 1) * signedPartition m (n + 1)) := by
              ring
            linarith
          exact lt_of_mul_lt_mul_left hfinal (mul_nonneg h2n1_pos.le h2n1_sub.le)
      exact ⟨hpos, hdec, hsub_of_dec hpos hdec⟩

/-- Row-wise sign identity: for all $m, n \in \mathbb{N}$,
$$b_m(n) = (-1)^{m + 1} \mathbf{M}_{m, n}^{-1}.$$ -/
theorem signedPartition_eq_bernoulliPartition (m n : ℕ) :
    bernoulliPartition m n = (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m n := by
  by_cases h1 : m = 0 ∨ n = 0 ∨ m < n
  · rcases h1 with rfl | rfl | hlt
    · rw [bernoulliPartition_def, partitionMatrixInvEntry_def, ite_eq_left (Or.inl rfl)]
      simp
    · rw [bernoulliPartition_def, partitionMatrixInvEntry_def,
        ite_eq_left (Or.inr (Or.inl rfl))]
      simp
    · rw [bernoulliPartition_eq_zero_of_lt hlt, partitionMatrixInvEntry_eq_zero_of_lt hlt,
        mul_zero]
  · push Not at h1
    rcases h1 with ⟨hm0, hn0, hnm⟩
    rcases eq_or_ne m 1 with rfl | hm2
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [bernoulliPartition_def, partitionMatrixInvEntry_one_one]
      norm_num
    · have hm2' : 2 ≤ m := by omega
      rcases eq_or_ne n 1 with rfl | hn2
      · rw [bernoulliPartition_col_one_eq_zero hm2', partitionMatrixInvEntry_col_one_eq_zero hm2',
          mul_zero]
      · have hn2' : 2 ≤ n := by omega
        have hnn : 0 ≤ (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m n :=
          ((signedPartition_pos_and_monotone m hm2').1 n hn2' hnm).le
        rw [bernoulliPartition_def, ← abs_of_nonneg hnn, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul]

/-- Strict positivity of every unsigned Bernoulli partition entry $b_m(n) > 0$ for
$2 \le n \le m$. -/
theorem bernoulliPartition_pos {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    0 < bernoulliPartition m n := by
  rw [signedPartition_eq_bernoulliPartition]
  exact (signedPartition_pos_and_monotone m (by omega)).1 n hn hnm

/-- Exact finite partition of $|B_{2m}|$ across all $m \ge 2$:
$$|B_{2m}| = \sum_{n = 2}^m b_m(n).$$ -/
theorem abs_bernoulli_eq_sum_bernoulliPartition {m : ℕ} (hm : 2 ≤ m) :
    |_root_.bernoulli (2 * m)| = ∑ n ∈ Finset.Icc 2 m, bernoulliPartition m n := by
  have hraw := partitionMatrixInv_mul_one_eq_bernoulli_ge_two hm
  have hmul := congr_arg ((-1 : ℚ) ^ (m + 1) * ·) hraw
  rw [Finset.mul_sum] at hmul
  have hrhs :
      (∑ x ∈ Finset.Icc 2 m, (-1 : ℚ) ^ (m + 1) * partitionMatrixInvEntry m x) =
        ∑ n ∈ Finset.Icc 2 m, bernoulliPartition m n :=
    Finset.sum_congr rfl fun n _ ↦ (signedPartition_eq_bernoulliPartition m n).symm
  have hlhs : (-1 : ℚ) ^ (m + 1) * _root_.bernoulli (2 * m) = |_root_.bernoulli (2 * m)| := by
    have hbr := bernoulli_two_mul_eq_neg_one_pow_mul_abs (by omega : 1 ≤ m)
    have hbr_q : (_root_.bernoulli (2 * m) : ℝ) =
        ((-1 : ℚ) ^ (m + 1) * |_root_.bernoulli (2 * m)| : ℚ) := by
      push_cast; exact hbr
    have hbr_q' : _root_.bernoulli (2 * m) =
        (-1 : ℚ) ^ (m + 1) * |_root_.bernoulli (2 * m)| := Rat.cast_injective hbr_q
    have hsq : (-1 : ℚ) ^ (m + 1) * (-1 : ℚ) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hbr_q', abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs, ← mul_assoc, hsq,
      one_mul]
  rw [hlhs, hrhs] at hmul
  exact hmul.symm

/-- Exact ratio $b_m(3) = \frac{3}{7} b_m(2)$ between columns $3$ and $2$ across all rows
$m \ge 3$. -/
theorem bernoulliPartition_col_three_eq {m : ℕ} (hm : 3 ≤ m) :
    bernoulliPartition m 3 = (3 / 7 : ℚ) * bernoulliPartition m 2 := by
  have hrec := partitionMatrixInvEntry_recurrence (by omega : 2 ≤ m) (by omega : 3 ≤ 3)
  rw [show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega,
    partitionMatrixInvEntry_col_one_eq_zero (by omega : 2 ≤ m - 1), mul_zero, add_zero] at hrec
  have h73 : (7 : ℚ) * partitionMatrixInvEntry m 3 = 3 * partitionMatrixInvEntry m 2 := by
    norm_num at hrec; exact hrec
  have hmul := congr_arg ((-1 : ℚ) ^ (m + 1) * ·) h73
  have hl : (-1 : ℚ) ^ (m + 1) * (7 * partitionMatrixInvEntry m 3) =
      7 * bernoulliPartition m 3 := by
    rw [signedPartition_eq_bernoulliPartition m 3]; ring
  have hr : (-1 : ℚ) ^ (m + 1) * (3 * partitionMatrixInvEntry m 2) =
      3 * bernoulliPartition m 2 := by
    rw [signedPartition_eq_bernoulliPartition m 2]; ring
  rw [hl, hr] at hmul
  linarith

/-- Adjacent row entries decay by more than a factor of $2$: $2 b_m(n + 1) < b_m(n)$ for all
$2 \le n < m$. -/
theorem two_mul_bernoulliPartition_succ_lt {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    2 * bernoulliPartition m (n + 1) < bernoulliPartition m n := by
  rw [signedPartition_eq_bernoulliPartition m (n + 1), signedPartition_eq_bernoulliPartition m n]
  exact (signedPartition_pos_and_monotone m (by omega)).2.1 n hn hnm

/-- Strict monotonic decrease along every row $m$: for $2 \le n_1 < n_2 \le m$,
$b_m(n_2) < b_m(n_1)$. -/
theorem bernoulliPartition_strictAntiOn_row (m : ℕ) :
    StrictAntiOn (bernoulliPartition m) (Finset.Icc 2 m) := by
  intro a ha b hb hab
  rcases Finset.mem_Icc.mp ha with ⟨ha2, _⟩
  rcases Finset.mem_Icc.mp hb with ⟨_, hbm⟩
  obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
  have hgen : ∀ r x, 2 ≤ x → x + r < m →
      bernoulliPartition m (x + r + 1) < bernoulliPartition m x := by
    intro r
    induction r with
    | zero =>
      intro x hx hxm
      have h1 := two_mul_bernoulliPartition_succ_lt (m := m) hx (by omega)
      have h2 := bernoulliPartition_pos (m := m) (by omega : 2 ≤ x + 1) (by omega)
      linarith
    | succ s ih =>
      intro x hx hxm
      have h1 : bernoulliPartition m (x + 1) < bernoulliPartition m x := by
        have ht := two_mul_bernoulliPartition_succ_lt (m := m) hx (by omega)
        have hp := bernoulliPartition_pos (m := m) (by omega : 2 ≤ x + 1) (by omega)
        linarith
      have h2 := ih (x + 1) (by omega) (by omega)
      rw [show x + (s + 1) + 1 = x + 1 + s + 1 by omega]
      exact lt_trans h2 h1
  have hb_eq : b = a + k + 1 := by omega
  rw [hb_eq]
  exact hgen k a ha2 (by omega)

/-- Subtotal domination: for every $2 \le n \le m$, the entry $b_m(n)$ strictly exceeds the sum of
all subsequent entries $b_m(n + 1) + \dots + b_m(m)$ in row $m$. -/
theorem bernoulliPartition_subtotal_lt {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    ∑ j ∈ Finset.Icc (n + 1) m, bernoulliPartition m j < bernoulliPartition m n := by
  have hs := (signedPartition_pos_and_monotone m (by omega)).2.2 n hn hnm
  have hsum : (∑ j ∈ Finset.Icc (n + 1) m, signedPartition m j) =
      ∑ j ∈ Finset.Icc (n + 1) m, bernoulliPartition m j :=
    Finset.sum_congr rfl fun j _ ↦ (signedPartition_eq_bernoulliPartition m j).symm
  rw [hsum, signedPartition_def, ← signedPartition_eq_bernoulliPartition m n] at hs
  exact hs

end Papers.arxiv_2502_09633
