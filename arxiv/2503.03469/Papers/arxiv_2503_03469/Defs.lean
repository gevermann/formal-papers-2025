module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka, Petr
   C. Němec, "One inequality inspired by Erdős", arXiv:2503.03469,
   https://arxiv.org/abs/2503.03469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.03469/README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Core Sequences, Level Sets, and Interval Endpoints (`arXiv:2503.03469`)

This module defines the four arithmetic sequences $z(n), m(n), r(n), x(n)$ studied by Batíková,
Kepka, and Němec (`arXiv:2503.03469`), together with their Galois characterizations, monotonicity,
fiber cardinalities, benchmark table values, and maximal constant-regime interval endpoints $b(a)$
and $k_{i+1}$.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.03469».z`, `Papers.«arxiv-2503.03469».m`, `Papers.«arxiv-2503.03469».r`,
  `Papers.«arxiv-2503.03469».x`: the sequences $z(n) = \lfloor (2n - 1)/3 \rfloor$,
  $m(n) = \lfloor \sqrt{2n} \rfloor$, $r(n) = \lceil \log_2 n \rceil$, and
  $x(n) = z(n) - (r(n) + 1) m(n)$.
- `Papers.«arxiv-2503.03469».le_z_iff`, `Papers.«arxiv-2503.03469».z_eq_iff`,
  `Papers.«arxiv-2503.03469».le_m_iff`, `Papers.«arxiv-2503.03469».m_eq_iff`,
  `Papers.«arxiv-2503.03469».r_le_iff`, `Papers.«arxiv-2503.03469».r_eq_iff`,
  `Papers.«arxiv-2503.03469».z_mono`, `Papers.«arxiv-2503.03469».m_mono`,
  `Papers.«arxiv-2503.03469».r_mono`: Galois adjunctions, level-set equivalences, and
  monotonicity.
- Fiber cardinalities on positive integers: `Papers.«arxiv-2503.03469».encard_z_eq_even`,
  `Papers.«arxiv-2503.03469».encard_z_eq_odd`, `Papers.«arxiv-2503.03469».encard_m_eq_zero`,
  `Papers.«arxiv-2503.03469».encard_m_eq_odd`, `Papers.«arxiv-2503.03469».encard_m_eq_even`,
  `Papers.«arxiv-2503.03469».encard_r_eq` (and `Set.ncard` companions).
- `Papers.«arxiv-2503.03469».exercise1_table`: exact values of $x(n)$ at the 21 benchmark inputs
  $n \in \{1, \dots, 13, 20, 50, 100, 200, 300, 400, 500, 1000\}$.
- `Papers.«arxiv-2503.03469».b`, `Papers.«arxiv-2503.03469».kSeq`: right endpoints $b(a)$ of
  constant-$(r, m)$ regimes and the recursive sequence $k_{i+1}$ ($k_1 = 1$).

## Source correspondence

- `main.tex` (`arXiv:2503.03469`):
  - Definitions (a)--(d): `z`, `m`, `r`, `x`.
  - Exercise 1: `exercise1_table`.
  - Monotonicity and level-set observation (lines 66--67): `z_mono`, `m_mono`, `r_mono`,
    `z_eq_natCast_iff`, `m_eq_iff`, `r_eq_iff`, and fiber cardinality theorems.
  - Lemma 2 and Theorem 1(vi) proof definitions: `b`, `kSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2503_03469

/-! ### 1. Core Definitions -/

/-- For a natural number `n`, `z n` is the largest integer `k` such that `3 * k < 2 * n`. -/
def z (n : ℕ) : ℤ :=
  (2 * (n : ℤ) - 1) / 3

/-- Definitional equation for `z`. -/
theorem z_def (n : ℕ) : z n = (2 * (n : ℤ) - 1) / 3 :=
  rfl

/-- For a natural number `n`, `m n` is the largest non-negative integer `k` such that
`k ^ 2 ≤ 2 * n`. -/
def m (n : ℕ) : ℕ :=
  Nat.sqrt (2 * n)

/-- Definitional equation for `m`. -/
theorem m_def (n : ℕ) : m n = Nat.sqrt (2 * n) :=
  rfl

/-- For a natural number `n`, `r n` is the least non-negative integer `k` such that
`n ≤ 2 ^ k`. -/
def r (n : ℕ) : ℕ :=
  Nat.clog 2 n

/-- Definitional equation for `r`. -/
theorem r_def (n : ℕ) : r n = Nat.clog 2 n :=
  rfl

/-- For a natural number `n`, `x n = z n - (r n + 1) * m n`. -/
def x (n : ℕ) : ℤ :=
  z n - ((r n : ℤ) + 1) * (m n : ℤ)

/-- Definitional equation for `x`. -/
@[simp, grind =]
theorem x_def (n : ℕ) : x n = z n - ((r n : ℤ) + 1) * (m n : ℤ) :=
  rfl

/-- Right endpoint `b a = min (((m a + 1) ^ 2 - 1) / 2) (2 ^ r a)` of the maximal interval
starting at `a` on which `r` and `m` remain constant. -/
def b (a : ℕ) : ℕ :=
  min (((m a + 1) ^ 2 - 1) / 2) (2 ^ r a)

/-- Definitional equation for `b`. -/
theorem b_def (a : ℕ) : b a = min (((m a + 1) ^ 2 - 1) / 2) (2 ^ r a) :=
  rfl

/-- Recursive left endpoints `kSeq i` (representing `k_{i + 1}` with `kSeq 0 = 1` and
`kSeq (i + 1) = b (kSeq i) + 1`) partitioning the positive integers into maximal intervals on
which `r` and `m` are constant. -/
def kSeq : ℕ → ℕ
  | 0 => 1
  | i + 1 => b (kSeq i) + 1

/-- Base case `kSeq 0 = 1`. -/
@[simp, grind =]
theorem kSeq_zero : kSeq 0 = 1 :=
  rfl

/-- Recursive step `kSeq (i + 1) = b (kSeq i) + 1`. -/
@[simp, grind =]
theorem kSeq_succ (i : ℕ) : kSeq (i + 1) = b (kSeq i) + 1 :=
  rfl

/-! ### 2. Galois Adjunctions, Level Sets, and Monotonicity -/

/-- Galois characterization of `z`: `k ≤ z n ↔ 3 * k < 2 * n`. -/
theorem le_z_iff {n : ℕ} {k : ℤ} : k ≤ z n ↔ 3 * k < 2 * (n : ℤ) := by
  rw [z_def, Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 3)]
  omega

/-- Defining strict inequality `3 * z n < 2 * n`. -/
theorem mul_three_z_lt (n : ℕ) : 3 * z n < 2 * (n : ℤ) :=
  le_z_iff.mp le_rfl

/-- Strict upper-bound equivalence `z n < k ↔ 2 * n ≤ 3 * k`. -/
theorem z_lt_iff {n : ℕ} {k : ℤ} : z n < k ↔ 2 * (n : ℤ) ≤ 3 * k := by
  rw [← not_le, le_z_iff, not_lt]

/-- Two-sided level-set equivalence `z n = k ↔ 3 * k < 2 * n ∧ 2 * n ≤ 3 * k + 3`. -/
theorem z_eq_iff {n : ℕ} {k : ℤ} :
    z n = k ↔ 3 * k < 2 * (n : ℤ) ∧ 2 * (n : ℤ) ≤ 3 * k + 3 := by
  rw [le_antisymm_iff, le_z_iff, ← Int.lt_add_one_iff, z_lt_iff]
  omega

/-- Natural-number level-set equivalence for `z`. -/
theorem z_eq_natCast_iff {n k : ℕ} :
    z n = (k : ℤ) ↔ 3 * k < 2 * n ∧ 2 * n ≤ 3 * k + 3 := by
  rw [z_eq_iff]
  omega

/-- Positivity of `n` implies non-negativity of `z n`. -/
theorem z_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ z n :=
  le_z_iff.mpr (by omega)

/-- The sequence `z` is non-decreasing. -/
theorem z_mono : Monotone z := by
  intro a c hac
  exact le_z_iff.mpr (by have ha := mul_three_z_lt a; omega)

/-- Galois characterization of `m` on `ℕ`: `k ≤ m n ↔ k ^ 2 ≤ 2 * n`. -/
theorem le_m_iff {n k : ℕ} : k ≤ m n ↔ k ^ 2 ≤ 2 * n := by
  rw [m_def, Nat.le_sqrt']

/-- Integer Galois upper bound for `m`: every integer `k` with `k ^ 2 ≤ 2 * n` satisfies
`k ≤ m n`. -/
theorem int_le_m_of_sq_le {n : ℕ} {k : ℤ} (hk : k ^ 2 ≤ 2 * (n : ℤ)) : k ≤ (m n : ℤ) := by
  have hnat : k.natAbs ^ 2 ≤ 2 * n := by
    zify
    have hsq : |k| ^ 2 = k ^ 2 := by
      rcases le_total 0 k with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_sq]
    rw [hsq]
    exact hk
  exact le_trans Int.le_natAbs (Int.ofNat_le.mpr (le_m_iff.mpr hnat))

/-- Defining square inequality `(m n) ^ 2 ≤ 2 * n`. -/
theorem m_sq_le (n : ℕ) : m n ^ 2 ≤ 2 * n :=
  le_m_iff.mp le_rfl

/-- Strict upper square bound `2 * n < (m n + 1) ^ 2`. -/
theorem lt_succ_m_sq (n : ℕ) : 2 * n < (m n + 1) ^ 2 := by
  rw [m_def]
  exact Nat.lt_succ_sqrt' (2 * n)

/-- Strict upper-bound equivalence `m n < k ↔ 2 * n < k ^ 2`. -/
theorem m_lt_iff {n k : ℕ} : m n < k ↔ 2 * n < k ^ 2 := by
  rw [← not_le, le_m_iff, not_le]

/-- Two-sided level-set equivalence `m n = k ↔ k ^ 2 ≤ 2 * n ∧ 2 * n < (k + 1) ^ 2`. -/
theorem m_eq_iff {n k : ℕ} : m n = k ↔ k ^ 2 ≤ 2 * n ∧ 2 * n < (k + 1) ^ 2 := by
  rw [le_antisymm_iff, le_m_iff, ← Nat.lt_succ_iff, m_lt_iff, and_comm]

/-- Positivity of `n` implies positivity of `m n`. -/
theorem m_pos {n : ℕ} (hn : 0 < n) : 0 < m n :=
  Nat.pos_of_ne_zero fun h => by
    have hlt := lt_succ_m_sq n
    rw [h] at hlt
    omega

/-- The sequence `m` is non-decreasing. -/
theorem m_mono : Monotone m := by
  intro a c hac
  exact le_m_iff.mpr (le_trans (m_sq_le a) (Nat.mul_le_mul_left 2 hac))

/-- Galois characterization of `r`: `r n ≤ k ↔ n ≤ 2 ^ k`. -/
theorem r_le_iff {n k : ℕ} : r n ≤ k ↔ n ≤ 2 ^ k := by
  rw [r_def]
  exact Nat.clog_le_iff_le_pow (by decide)

/-- Strict lower-bound equivalence `k < r n ↔ 2 ^ k < n`. -/
theorem lt_r_iff {n k : ℕ} : k < r n ↔ 2 ^ k < n := by
  rw [← not_le, r_le_iff, not_le]

/-- Defining dyadic upper bound `n ≤ 2 ^ r n`. -/
theorem le_two_pow_r (n : ℕ) : n ≤ 2 ^ r n :=
  r_le_iff.mp le_rfl

/-- Strict dyadic lower bound `2 ^ (r n - 1) < n` for `1 < n`. -/
theorem two_pow_pred_r_lt {n : ℕ} (hn : 1 < n) : 2 ^ (r n - 1) < n := by
  rw [← lt_r_iff]
  have hr : 0 < r n := lt_r_iff.mpr (by simpa only [pow_zero] using hn)
  omega

/-- Characterization of `r n = 0`: `r n = 0 ↔ n ≤ 1`. -/
theorem r_eq_zero_iff {n : ℕ} : r n = 0 ↔ n ≤ 1 := by
  rw [← Nat.le_zero, r_le_iff, pow_zero]

/-- Positivity of `r n` for `2 ≤ n`. -/
theorem r_pos {n : ℕ} (hn : 2 ≤ n) : 0 < r n := by
  rw [lt_r_iff, pow_zero]
  exact hn

/-- Successor level-set equivalence `r n = k + 1 ↔ 2 ^ k < n ∧ n ≤ 2 ^ (k + 1)`. -/
theorem r_eq_succ_iff {n k : ℕ} : r n = k + 1 ↔ 2 ^ k < n ∧ n ≤ 2 ^ (k + 1) := by
  rw [le_antisymm_iff, r_le_iff, Nat.add_one_le_iff, lt_r_iff, and_comm]

/-- Positive-level equivalence `r n = k ↔ 2 ≤ n ∧ 2 ^ (k - 1) < n ∧ n ≤ 2 ^ k` for `1 ≤ k`. -/
theorem r_eq_iff {n k : ℕ} (hk : 1 ≤ k) :
    r n = k ↔ 2 ≤ n ∧ 2 ^ (k - 1) < n ∧ n ≤ 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, r_eq_succ_iff]
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  omega

/-- Exact value `r (2 ^ s) = s`. -/
@[simp]
theorem r_two_pow (s : ℕ) : r (2 ^ s) = s := by
  rw [r_def]
  exact Nat.clog_pow 2 s (by decide)

/-- The sequence `r` is non-decreasing. -/
theorem r_mono : Monotone r := by
  intro a c hac
  exact r_le_iff.mpr (le_trans hac (le_two_pow_r c))

/-! ### 3. Arithmetic Evaluation Helpers -/

/-- Evaluates `x n` directly from two-sided bounds on `z n`, `r n`, and `m n`. -/
theorem x_eq_of_vals {n rv mv : ℕ} {zv : ℤ}
    (hz1 : 3 * zv < 2 * (n : ℤ)) (hz2 : 2 * (n : ℤ) ≤ 3 * zv + 3)
    (hr : r n = rv)
    (hm1 : mv ^ 2 ≤ 2 * n) (hm2 : 2 * n < (mv + 1) ^ 2) :
    x n = zv - ((rv : ℤ) + 1) * (mv : ℤ) := by
  rw [x_def, z_eq_iff.mpr ⟨hz1, hz2⟩, hr, m_eq_iff.mpr ⟨hm1, hm2⟩]

/-- Evaluates `b a` directly from two-sided bounds on `m a` and `r a`. -/
theorem b_eq_of_vals {a mv rv : ℕ}
    (hm1 : mv ^ 2 ≤ 2 * a) (hm2 : 2 * a < (mv + 1) ^ 2)
    (hr : r a = rv) :
    b a = min (((mv + 1) ^ 2 - 1) / 2) (2 ^ rv) := by
  rw [b_def, m_eq_iff.mpr ⟨hm1, hm2⟩, hr]

/-! ### 4. Exact Fiber Sets and Cardinalities on Positive Integers -/

/-- For even `k = 2 * j`, the unique positive integer `n` with `z n = 2 * j` is `3 * j + 1`. -/
theorem setOf_pos_z_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j : ℕ) : ℤ)} = {3 * j + 1} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, z_eq_natCast_iff]
  omega

/-- For even `k = 2 * j`, there is `1` positive integer `n` with `z n = 2 * j` (`Set.encard`). -/
theorem encard_z_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j : ℕ) : ℤ)}.encard = 1 := by
  rw [setOf_pos_z_eq_even, Set.encard_singleton]

/-- For even `k = 2 * j`, there is `1` positive integer `n` with `z n = 2 * j` (`Set.ncard`). -/
theorem ncard_z_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j : ℕ) : ℤ)}.ncard = 1 := by
  rw [setOf_pos_z_eq_even, Set.ncard_singleton]

/-- For odd `k = 2 * j + 1`, the positive integers `n` with `z n = 2 * j + 1` are
`3 * j + 2` and `3 * j + 3`. -/
theorem setOf_pos_z_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j + 1 : ℕ) : ℤ)} = {3 * j + 2, 3 * j + 3} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, z_eq_natCast_iff]
  omega

/-- For odd `k = 2 * j + 1`, there are `2` positive integers `n` with `z n = 2 * j + 1`
(`Set.encard`). -/
theorem encard_z_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j + 1 : ℕ) : ℤ)}.encard = 2 := by
  rw [setOf_pos_z_eq_odd, Set.encard_pair (by omega)]

/-- For odd `k = 2 * j + 1`, there are `2` positive integers `n` with `z n = 2 * j + 1`
(`Set.ncard`). -/
theorem ncard_z_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ z n = ((2 * j + 1 : ℕ) : ℤ)}.ncard = 2 := by
  rw [setOf_pos_z_eq_odd, Set.ncard_pair (by omega)]

/-- No positive integer `n` satisfies `m n = 0`. -/
theorem setOf_pos_m_eq_zero : {n : ℕ | 0 < n ∧ m n = 0} = ∅ := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn
  exact Nat.ne_of_gt (m_pos hn)

/-- There are `0` positive integers `n` with `m n = 0` (`Set.encard`). -/
theorem encard_m_eq_zero : {n : ℕ | 0 < n ∧ m n = 0}.encard = 0 := by
  rw [setOf_pos_m_eq_zero, Set.encard_empty]

/-- There are `0` positive integers `n` with `m n = 0` (`Set.ncard`). -/
theorem ncard_m_eq_zero : {n : ℕ | 0 < n ∧ m n = 0}.ncard = 0 := by
  rw [setOf_pos_m_eq_zero, Set.ncard_empty]

/-- For odd `k = 2 * j + 1`, the positive integers `n` with `m n = k` form the closed
interval `[2 * j ^ 2 + 2 * j + 1, 2 * j ^ 2 + 4 * j + 1]`. -/
theorem setOf_pos_m_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * j + 1} =
      ↑(Finset.Icc (2 * j ^ 2 + 2 * j + 1) (2 * j ^ 2 + 4 * j + 1)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, m_eq_iff]
  have h1 : (2 * j + 1) ^ 2 = 2 * (2 * j ^ 2 + 2 * j) + 1 := by ring
  have h2 : (2 * j + 1 + 1) ^ 2 = 2 * (2 * j ^ 2 + 4 * j + 2) := by ring
  rw [h1, h2]
  omega

/-- For odd `k = 2 * j + 1`, there are `2 * j + 1` positive integers `n` with `m n = 2 * j + 1`
(`Set.encard`). -/
theorem encard_m_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * j + 1}.encard = ((2 * j + 1 : ℕ) : ℕ∞) := by
  rw [setOf_pos_m_eq_odd, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  congr 1
  omega

/-- For odd `k = 2 * j + 1`, there are `2 * j + 1` positive integers `n` with `m n = 2 * j + 1`
(`Set.ncard`). -/
theorem ncard_m_eq_odd (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * j + 1}.ncard = 2 * j + 1 := by
  rw [setOf_pos_m_eq_odd, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- For positive even `k = 2 * (j + 1)`, the positive integers `n` with `m n = k` form the
closed interval `[2 * (j + 1) ^ 2, 2 * (j + 1) ^ 2 + 2 * (j + 1)]`. -/
theorem setOf_pos_m_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * (j + 1)} =
      ↑(Finset.Icc (2 * (j + 1) ^ 2) (2 * (j + 1) ^ 2 + 2 * (j + 1))) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, m_eq_iff]
  have h0 : 0 < (j + 1) ^ 2 := sq_pos_of_pos (Nat.succ_pos j)
  have h1 : (2 * (j + 1)) ^ 2 = 2 * (2 * (j + 1) ^ 2) := by ring
  have h2 : (2 * (j + 1) + 1) ^ 2 = 2 * (2 * (j + 1) ^ 2 + 2 * (j + 1)) + 1 := by ring
  rw [h1, h2]
  omega

/-- For positive even `k = 2 * (j + 1)`, there are `2 * (j + 1) + 1` positive integers `n` with
`m n = 2 * (j + 1)` (`Set.encard`). -/
theorem encard_m_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * (j + 1)}.encard = ((2 * (j + 1) + 1 : ℕ) : ℕ∞) := by
  rw [setOf_pos_m_eq_even, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  congr 1
  omega

/-- For positive even `k = 2 * (j + 1)`, there are `2 * (j + 1) + 1` positive integers `n` with
`m n = 2 * (j + 1)` (`Set.ncard`). -/
theorem ncard_m_eq_even (j : ℕ) :
    {n : ℕ | 0 < n ∧ m n = 2 * (j + 1)}.ncard = 2 * (j + 1) + 1 := by
  rw [setOf_pos_m_eq_even, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- For `1 ≤ k`, the positive integers `n` with `r n = k` form the closed interval
`[2 ^ (k - 1) + 1, 2 ^ k]`. -/
theorem setOf_pos_r_eq {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | 0 < n ∧ r n = k} = ↑(Finset.Icc (2 ^ (k - 1) + 1) (2 ^ k)) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, r_eq_iff hk]
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
  omega

/-- For `1 ≤ k`, there are `2 ^ (k - 1)` positive integers `n` with `r n = k` (`Set.encard`). -/
theorem encard_r_eq {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | 0 < n ∧ r n = k}.encard = ((2 ^ (k - 1) : ℕ) : ℕ∞) := by
  rw [setOf_pos_r_eq hk, Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  congr 1
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  omega

/-- For `1 ≤ k`, there are `2 ^ (k - 1)` positive integers `n` with `r n = k` (`Set.ncard`). -/
theorem ncard_r_eq {k : ℕ} (hk : 1 ≤ k) :
    {n : ℕ | 0 < n ∧ r n = k}.ncard = 2 ^ (k - 1) := by
  rw [setOf_pos_r_eq hk, Set.ncard_coe_finset, Nat.card_Icc]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  omega

/-! ### 5. Benchmark Table Values -/

/-- Evaluates `x n` when `r n = 0` (`n ≤ 1`). -/
theorem x_eq_of_r_zero {n mv : ℕ} {zv : ℤ}
    (hz1 : 3 * zv < 2 * (n : ℤ)) (hz2 : 2 * (n : ℤ) ≤ 3 * zv + 3)
    (hr : n ≤ 1) (hm1 : mv ^ 2 ≤ 2 * n) (hm2 : 2 * n < (mv + 1) ^ 2) :
    x n = zv - (mv : ℤ) := by
  have hx := x_eq_of_vals hz1 hz2 (r_eq_zero_iff.mpr hr) hm1 hm2
  omega

/-- Evaluates `x n` when `r n = k + 1` (`2 ^ k < n ≤ 2 ^ (k + 1)`). -/
theorem x_eq_of_r_succ {n k mv : ℕ} {zv : ℤ}
    (hz1 : 3 * zv < 2 * (n : ℤ)) (hz2 : 2 * (n : ℤ) ≤ 3 * zv + 3)
    (hr1 : 2 ^ k < n) (hr2 : n ≤ 2 ^ (k + 1))
    (hm1 : mv ^ 2 ≤ 2 * n) (hm2 : 2 * n < (mv + 1) ^ 2) :
    x n = zv - ((k : ℤ) + 2) * (mv : ℤ) := by
  rw [x_eq_of_vals hz1 hz2 (r_eq_succ_iff.mpr ⟨hr1, hr2⟩) hm1 hm2]
  push_cast
  ring

/-- Evaluates `b a` when `r a = 0` (`a ≤ 1`). -/
theorem b_eq_of_r_zero {a mv : ℕ}
    (hm1 : mv ^ 2 ≤ 2 * a) (hm2 : 2 * a < (mv + 1) ^ 2) (hr : a ≤ 1) :
    b a = min (((mv + 1) ^ 2 - 1) / 2) 1 := by
  simpa only [pow_zero] using b_eq_of_vals hm1 hm2 (r_eq_zero_iff.mpr hr)

/-- Evaluates `b a` when `r a = k + 1` (`2 ^ k < a ≤ 2 ^ (k + 1)`). -/
theorem b_eq_of_r_succ {a k mv : ℕ}
    (hm1 : mv ^ 2 ≤ 2 * a) (hm2 : 2 * a < (mv + 1) ^ 2)
    (hr1 : 2 ^ k < a) (hr2 : a ≤ 2 ^ (k + 1)) :
    b a = min (((mv + 1) ^ 2 - 1) / 2) (2 ^ (k + 1)) :=
  b_eq_of_vals hm1 hm2 (r_eq_succ_iff.mpr ⟨hr1, hr2⟩)

/-- Exact values of `x n` on the 21 benchmark inputs from the introductory table. -/
theorem exercise1_table :
    x 1 = -1 ∧ x 2 = -3 ∧ x 3 = -5 ∧ x 4 = -4 ∧ x 5 = -9 ∧ x 6 = -9 ∧ x 7 = -8 ∧
    x 8 = -11 ∧ x 9 = -15 ∧ x 10 = -14 ∧ x 11 = -13 ∧ x 12 = -13 ∧ x 13 = -17 ∧
    x 20 = -23 ∧ x 50 = -37 ∧ x 100 = -46 ∧ x 200 = -47 ∧ x 300 = -41 ∧
    x 400 = -14 ∧ x 500 = 23 ∧ x 1000 = 182 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact x_eq_of_r_zero (zv := 0) (mv := 1) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact x_eq_of_r_succ (k := 0) (zv := 1) (mv := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 1) (zv := 1) (mv := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 1) (zv := 2) (mv := 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 2) (zv := 3) (mv := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 2) (zv := 3) (mv := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 2) (zv := 4) (mv := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 2) (zv := 5) (mv := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 3) (zv := 5) (mv := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 3) (zv := 6) (mv := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 3) (zv := 7) (mv := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 3) (zv := 7) (mv := 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 3) (zv := 8) (mv := 5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 4) (zv := 13) (mv := 6) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 5) (zv := 33) (mv := 10) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 6) (zv := 66) (mv := 14) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 7) (zv := 133) (mv := 20) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 8) (zv := 199) (mv := 24) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 8) (zv := 266) (mv := 28) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 8) (zv := 333) (mv := 31) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact x_eq_of_r_succ (k := 9) (zv := 666) (mv := 44) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

end Papers.arxiv_2503_03469
