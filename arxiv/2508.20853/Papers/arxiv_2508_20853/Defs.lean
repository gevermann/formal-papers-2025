module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Definitions and Basic Properties for Sets of Remainders (`arXiv:2508.20853`)

Core definitions, `@[simp]`/`@[grind =]` APIs, and elementary structural lemmas for the
formalization of Omkar Baraskar and Ingrid Vukusic, *Bounds for sets of remainders*
(`arXiv:2508.20853v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Remainder sets and counts**:
  - `Papers.arxiv_2508_20853.mod_eq_self_of_lt`,
    `Papers.arxiv_2508_20853.image_mod_Icc_half_add_one`: remainders $n \bmod k$ for $k > n$
    and $\lfloor n/2 \rfloor + 1 \le k \le n$.
  - `Papers.arxiv_2508_20853.remainderSet`, `Papers.arxiv_2508_20853.remainderSet_def`,
    `Papers.arxiv_2508_20853.mem_remainderSet_iff`,
    `Papers.arxiv_2508_20853.remainderSet_zero`,
    `Papers.arxiv_2508_20853.remainderSet_one`,
    `Papers.arxiv_2508_20853.zero_mem_remainderSet_iff`,
    `Papers.arxiv_2508_20853.remainderSet_nonempty_iff`,
    `Papers.arxiv_2508_20853.lt_half_of_mem_remainderSet`,
    `Papers.arxiv_2508_20853.remainderSet_subset_Ico_half`: the remainder set
    $S(n) = \{n \bmod k : 1 \le k \le \lfloor n/2 \rfloor\}$.
  - `Papers.arxiv_2508_20853.remainderCount`, `Papers.arxiv_2508_20853.remainderCount_def`,
    `Papers.arxiv_2508_20853.card_remainderSet`,
    `Papers.arxiv_2508_20853.remainderCount_zero`,
    `Papers.arxiv_2508_20853.remainderCount_one`,
    `Papers.arxiv_2508_20853.remainderCount_pos_iff`,
    `Papers.arxiv_2508_20853.card_remainderSet_erase_zero`,
    `Papers.arxiv_2508_20853.card_remainderSet_erase_zero_add_one`,
    `Papers.arxiv_2508_20853.remainderCount_le_half`,
    `Papers.arxiv_2508_20853.remainderSet_eighteen`,
    `Papers.arxiv_2508_20853.remainderCount_eighteen_ne_three`,
    `Papers.arxiv_2508_20853.remainderCount_table_values`,
    `Papers.arxiv_2508_20853.remainderCount_one_hundred_thirty_one`,
    `Papers.arxiv_2508_20853.remainderCount_one_hundred_thirty_two`: cardinality $s(n) = |S(n)|$
    and verified benchmark values.
- **Divisor characterization and $n/3$ bound**:
  - `Papers.arxiv_2508_20853.mem_remainderSet_iff_exists_properDivisor`,
    `Papers.arxiv_2508_20853.three_mul_add_two_le_of_mem_remainderSet`,
    `Papers.arxiv_2508_20853.remainderSet_subset_Icc_sub_two_div_three`,
    `Papers.arxiv_2508_20853.intCast_mem_Icc_floor_of_mem_remainderSet`,
    `Papers.arxiv_2508_20853.image_intCast_remainderSet_subset_Icc_floor`.
- **Asymptotic density constant**:
  - `Papers.arxiv_2508_20853.eulerSieveFactor`,
    `Papers.arxiv_2508_20853.eulerSieveFactor_def`,
    `Papers.arxiv_2508_20853.eulerSieveFactor_pos`,
    `Papers.arxiv_2508_20853.eulerSieveFactor_nonneg`,
    `Papers.arxiv_2508_20853.eulerSieveFactor_le_one`,
    `Papers.arxiv_2508_20853.remainderDensityConst`,
    `Papers.arxiv_2508_20853.remainderDensityConst_def`,
    `Papers.arxiv_2508_20853.summable_remainderDensityTerm`,
    `Papers.arxiv_2508_20853.remainderDensityConst_pos`,
    `Papers.arxiv_2508_20853.remainderDensityConst_lt_one`,
    `Papers.arxiv_2508_20853.summable_remainderDensityTail`,
    `Papers.arxiv_2508_20853.remainderDensityConst_eq_sum_primesBelow_add_tsum`.
- **Non-transferred remainders**:
  - `Papers.arxiv_2508_20853.nonTransferredSet`,
    `Papers.arxiv_2508_20853.nonTransferredSet_def`,
    `Papers.arxiv_2508_20853.mem_nonTransferredSet_iff`,
    `Papers.arxiv_2508_20853.nonTransferredSet_subset_remainderSet`,
    `Papers.arxiv_2508_20853.nonTransferredSet_zero`,
    `Papers.arxiv_2508_20853.nonTransferredSet_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 1 (`lines 127–167`):
  `mod_eq_self_of_lt`, `image_mod_Icc_half_add_one`, `remainderSet`, `remainderSet_subset_Ico_half`,
  `remainderCount`, `remainderCount_table_values`.
- Section 2 (`lines 191–290`):
  `remainderDensityConst`, `remainderCount_one_hundred_thirty_one`,
  `remainderCount_one_hundred_thirty_two`, `mem_remainderSet_iff_exists_properDivisor`,
  `three_mul_add_two_le_of_mem_remainderSet`, `remainderSet_subset_Icc_sub_two_div_three`,
  `intCast_mem_Icc_floor_of_mem_remainderSet`, `image_intCast_remainderSet_subset_Icc_floor`.
- Section 4 (`lines 575–579`): `nonTransferredSet`.

## Formalization Notes

In `main.tex` (`arXiv:2508.20853v1`), Table 1 (`\label{tab:s}`,
line 153) states `s(18) = 3`. For `n = 18`, the remainders `18 % k` for `1 ≤ k ≤ 9` are
`0, 0, 0, 2, 3, 0, 4, 2, 0`, so `S(18) = {0, 2, 3, 4}` (`remainderSet_eighteen`) and
`s(18) = 4` (`remainderCount_eighteen_ne_three`, `remainderCount_table_values`).
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Remainder sets and counts -/

/-- When `n < k`, the remainder `n % k` equals `n`. -/
theorem mod_eq_self_of_lt {n k : ℕ} (hk : n < k) : n % k = n :=
  Nat.mod_eq_of_lt hk

/-- Remainders `n % k` for `n / 2 + 1 ≤ k ≤ n` fill `{0, ..., (n + 1) / 2 - 1}`. -/
theorem image_mod_Icc_half_add_one (n : ℕ) :
    (Finset.Icc (n / 2 + 1) n).image (fun k ↦ n % k) = Finset.Ico 0 ((n + 1) / 2) := by
  ext r
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico, Nat.zero_le, true_and]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    have hmod : n % k = n - k := by
      rw [Nat.mod_eq_sub_mod hk2, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  · intro hr
    refine ⟨n - r, ⟨by omega, Nat.sub_le n r⟩, ?_⟩
    have hle : n - r ≤ n := Nat.sub_le n r
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The set of distinct remainders `n % k` as `k` ranges over `1 ≤ k ≤ n / 2`. -/
def remainderSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).image (fun k ↦ n % k)

/-- Definitional unfolding lemma for `remainderSet`. -/
theorem remainderSet_def (n : ℕ) :
    remainderSet n = (Finset.Icc 1 (n / 2)).image (fun k ↦ n % k) := by
  rfl

/-- Membership characterization for `remainderSet n`. -/
@[simp, grind =]
theorem mem_remainderSet_iff {n r : ℕ} :
    r ∈ remainderSet n ↔ ∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧ n % k = r := by
  simp [remainderSet, and_assoc]

/-- The remainder set of `0` is empty. -/
@[simp]
theorem remainderSet_zero : remainderSet 0 = ∅ := by
  ext r
  simp [remainderSet]

/-- The remainder set of `1` is empty. -/
@[simp]
theorem remainderSet_one : remainderSet 1 = ∅ := by
  ext r
  simp [remainderSet]

/-- Zero belongs to `remainderSet n` if and only if `2 ≤ n`. -/
@[simp high]
theorem zero_mem_remainderSet_iff {n : ℕ} : 0 ∈ remainderSet n ↔ 2 ≤ n := by
  rw [mem_remainderSet_iff]
  constructor
  · rintro ⟨k, hk1, hk2, -⟩
    omega
  · intro hn
    exact ⟨1, le_rfl, by omega, Nat.mod_one n⟩

/-- `remainderSet n` is nonempty if and only if `2 ≤ n`. -/
theorem remainderSet_nonempty_iff {n : ℕ} : (remainderSet n).Nonempty ↔ 2 ≤ n := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨k, hk1, hk2, -⟩ := mem_remainderSet_iff.mp hr
    omega
  · intro hn
    exact ⟨0, zero_mem_remainderSet_iff.mpr hn⟩

/-- Every element of `remainderSet n` is strictly less than `n / 2`. -/
theorem lt_half_of_mem_remainderSet {n r : ℕ} (hr : r ∈ remainderSet n) : r < n / 2 := by
  obtain ⟨k, hk1, hk2, rfl⟩ := mem_remainderSet_iff.mp hr
  exact lt_of_lt_of_le (Nat.mod_lt n (by omega)) hk2

/-- `remainderSet n` is contained in the half-open interval `Finset.Ico 0 (n / 2)`. -/
theorem remainderSet_subset_Ico_half (n : ℕ) : remainderSet n ⊆ Finset.Ico 0 (n / 2) := by
  intro r hr
  exact Finset.mem_Ico.mpr ⟨Nat.zero_le r, lt_half_of_mem_remainderSet hr⟩

/-- The cardinality `s(n)` of `remainderSet n`. -/
def remainderCount (n : ℕ) : ℕ :=
  (remainderSet n).card

/-- Definitional unfolding lemma for `remainderCount`. -/
theorem remainderCount_def (n : ℕ) : remainderCount n = (remainderSet n).card := by
  rfl

/-- Simplification lemma rewriting `(remainderSet n).card` to `remainderCount n`. -/
@[simp]
theorem card_remainderSet (n : ℕ) : (remainderSet n).card = remainderCount n := by
  rfl

/-- The remainder count at `0` is `0`. -/
@[simp]
theorem remainderCount_zero : remainderCount 0 = 0 := by
  simp [remainderCount]

/-- The remainder count at `1` is `0`. -/
@[simp]
theorem remainderCount_one : remainderCount 1 = 0 := by
  simp [remainderCount]

/-- `remainderCount n` is positive if and only if `2 ≤ n`. -/
theorem remainderCount_pos_iff {n : ℕ} : 0 < remainderCount n ↔ 2 ≤ n := by
  rw [remainderCount_def, Finset.card_pos, remainderSet_nonempty_iff]

/-- Removing `0` from `remainderSet n` decreases the cardinality by `1` when `2 ≤ n`. -/
theorem card_remainderSet_erase_zero {n : ℕ} (hn : 2 ≤ n) :
    ((remainderSet n).erase 0).card = remainderCount n - 1 := by
  rw [Finset.card_erase_of_mem (zero_mem_remainderSet_iff.mpr hn), card_remainderSet]

/-- Adding `1` to the cardinality of `(remainderSet n).erase 0` recovers `remainderCount n`
when `2 ≤ n`. -/
theorem card_remainderSet_erase_zero_add_one {n : ℕ} (hn : 2 ≤ n) :
    ((remainderSet n).erase 0).card + 1 = remainderCount n := by
  rw [Finset.card_erase_add_one (zero_mem_remainderSet_iff.mpr hn), card_remainderSet]

/-- The remainder count satisfies `remainderCount n ≤ n / 2`. -/
theorem remainderCount_le_half (n : ℕ) : remainderCount n ≤ n / 2 := by
  calc
    remainderCount n = (remainderSet n).card := remainderCount_def n
    _ ≤ (Finset.Ico 0 (n / 2)).card := Finset.card_le_card (remainderSet_subset_Ico_half n)
    _ = n / 2 := by simp

/-- Explicit computation of `remainderSet 18 = {0, 2, 3, 4}`. -/
theorem remainderSet_eighteen : remainderSet 18 = {0, 2, 3, 4} := by
  ext r
  simp only [mem_remainderSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    have hdec :
        ∀ m ∈ Finset.Icc 1 9, 18 % m = 0 ∨ 18 % m = 2 ∨ 18 % m = 3 ∨ 18 % m = 4 := by
      decide
    exact hdec k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample to the Table 1 entry `s(18) = 3`: in fact `s(18) = 4`. -/
theorem remainderCount_eighteen_ne_three : remainderCount 18 ≠ 3 := by
  have h18 : remainderCount 18 = 4 := by decide
  omega

/-- Verified values of `remainderCount n` for `1 ≤ n ≤ 18` (with `s(18) = 4`). -/
theorem remainderCount_table_values :
    remainderCount 1 = 0 ∧ remainderCount 2 = 1 ∧ remainderCount 3 = 1 ∧
    remainderCount 4 = 1 ∧ remainderCount 5 = 2 ∧ remainderCount 6 = 1 ∧
    remainderCount 7 = 2 ∧ remainderCount 8 = 2 ∧ remainderCount 9 = 2 ∧
    remainderCount 10 = 3 ∧ remainderCount 11 = 4 ∧ remainderCount 12 = 2 ∧
    remainderCount 13 = 3 ∧ remainderCount 14 = 3 ∧ remainderCount 15 = 3 ∧
    remainderCount 16 = 4 ∧ remainderCount 17 = 5 ∧ remainderCount 18 = 4 := by
  have h1 : remainderCount 1 = 0 := remainderCount_one
  have h2 : remainderCount 2 = 1 := by decide
  have h3 : remainderCount 3 = 1 := by decide
  have h4 : remainderCount 4 = 1 := by decide
  have h5 : remainderCount 5 = 2 := by decide
  have h6 : remainderCount 6 = 1 := by decide
  have h7 : remainderCount 7 = 2 := by decide
  have h8 : remainderCount 8 = 2 := by decide
  have h9 : remainderCount 9 = 2 := by decide
  have h10 : remainderCount 10 = 3 := by decide
  have h11 : remainderCount 11 = 4 := by decide
  have h12 : remainderCount 12 = 2 := by decide
  have h13 : remainderCount 13 = 3 := by decide
  have h14 : remainderCount 14 = 3 := by decide
  have h15 : remainderCount 15 = 3 := by decide
  have h16 : remainderCount 16 = 4 := by decide
  have h17 : remainderCount 17 = 5 := by decide
  have h18 : remainderCount 18 = 4 := by decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

private lemma remainderCount_eq_of_finset (n : ℕ) (S : Finset ℕ)
    (h1 : ∀ k ∈ Finset.Icc 1 (n / 2), n % k ∈ S)
    (h2 : ∀ r ∈ S, ∃ k ∈ Finset.Icc 1 (n / 2), n % k = r) :
    remainderCount n = S.card := by
  have heq : remainderSet n = S := by
    ext r
    simp only [mem_remainderSet_iff]
    constructor
    · rintro ⟨k, hk1, hk2, rfl⟩
      exact h1 k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    · intro hr
      obtain ⟨k, hk, hkr⟩ := h2 r hr
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      exact ⟨k, hk1, hk2, hkr⟩
  rw [remainderCount_def, heq]

/-- Exact remainder count at `n = 131`. -/
theorem remainderCount_one_hundred_thirty_one : remainderCount 131 = 33 := by
  let S : Finset ℕ :=
    {0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 26,
      27, 29, 31, 32, 33, 35, 37, 39, 41, 43}
  have h1 : ∀ k ∈ Finset.Icc 1 (131 / 2), 131 % k ∈ S := by decide
  have h2 : ∀ r ∈ S, ∃ k ∈ Finset.Icc 1 (131 / 2), 131 % k = r := by decide
  have hcard : S.card = 33 := by decide
  exact (remainderCount_eq_of_finset 131 S h1 h2).trans hcard

/-- Exact remainder count at `n = 132`. -/
theorem remainderCount_one_hundred_thirty_two : remainderCount 132 = 30 := by
  let S : Finset ℕ :=
    {0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 26, 27, 28,
      30, 32, 34, 36, 38, 40, 42}
  have h1 : ∀ k ∈ Finset.Icc 1 (132 / 2), 132 % k ∈ S := by decide
  have h2 : ∀ r ∈ S, ∃ k ∈ Finset.Icc 1 (132 / 2), 132 % k = r := by decide
  have hcard : S.card = 30 := by decide
  exact (remainderCount_eq_of_finset 132 S h1 h2).trans hcard

/-! ### Divisor characterization and upper bound `n / 3` -/

/-- For `r < n / 2`, `r ∈ remainderSet n` if and only if `n - r` has a proper divisor
`k ≥ r + 1`. -/
theorem mem_remainderSet_iff_exists_properDivisor {n r : ℕ} (hr : r < n / 2) :
    r ∈ remainderSet n ↔ ∃ k ∈ (n - r).properDivisors, r + 1 ≤ k := by
  rw [mem_remainderSet_iff]
  constructor
  · rintro ⟨k, hk1, hk2, rfl⟩
    have hrk : n % k < k := Nat.mod_lt n (by omega)
    have hdiv : k ∣ n - n % k := by
      refine ⟨n / k, ?_⟩
      have hdivmod := Nat.div_add_mod n k
      omega
    have hq : 2 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hlt : k < n - n % k := by
      have hmul : k * (n / k) = n - n % k := by
        have hdivmod := Nat.div_add_mod n k
        omega
      nlinarith
    exact ⟨k, Nat.mem_properDivisors.mpr ⟨hdiv, hlt⟩, Nat.succ_le_of_lt hrk⟩
  · rintro ⟨k, hkmem, hkr⟩
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hkmem
    obtain ⟨q, hq⟩ := hdvd
    have hrn : r < n := lt_of_lt_of_le hr (Nat.div_le_self n 2)
    have hkpos : 1 ≤ k := le_trans (Nat.le_add_left 1 r) hkr
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp at hq; omega
      · omega
    have hmod : n % k = r := by
      have hn : n = k * q + r := by omega
      rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hk2 : k ≤ n / 2 := by
      have h2k : k * 2 ≤ k * q := Nat.mul_le_mul_left k hq2
      omega
    exact ⟨k, hkpos, hk2, hmod⟩

/-- Every `r ∈ remainderSet n` satisfies `3 * r + 2 ≤ n`. -/
theorem three_mul_add_two_le_of_mem_remainderSet {n r : ℕ} (hr : r ∈ remainderSet n) :
    3 * r + 2 ≤ n := by
  have hr_lt : r < n / 2 := lt_half_of_mem_remainderSet hr
  obtain ⟨k, hkmem, hkr⟩ := (mem_remainderSet_iff_exists_properDivisor hr_lt).mp hr
  obtain ⟨⟨q, hq⟩, hlt⟩ := Nat.mem_properDivisors.mp hkmem
  have hq2 : 2 ≤ q := by
    rcases q with _ | _ | q
    · simp at hq; omega
    · simp at hq; omega
    · omega
  have hrn : r ≤ n := le_trans hr_lt.le (Nat.div_le_self n 2)
  have hmul : (r + 1) * 2 ≤ k * q := Nat.mul_le_mul hkr hq2
  omega

/-- For all `n`, `remainderSet n` is a subset of `Finset.Icc 0 ((n - 2) / 3)`. -/
theorem remainderSet_subset_Icc_sub_two_div_three (n : ℕ) :
    remainderSet n ⊆ Finset.Icc 0 ((n - 2) / 3) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    intro r hr
    have h3 : 3 * r + 2 ≤ 2 + m := three_mul_add_two_le_of_mem_remainderSet hr
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le r, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  · have hn0 : n = 0 ∨ n = 1 := by omega
    rcases hn0 with rfl | rfl <;> simp

/-- Integer cast of any `r ∈ remainderSet n` lies in `Finset.Icc (0 : ℤ) ⌊((n : ℝ) - 2) / 3⌋`. -/
theorem intCast_mem_Icc_floor_of_mem_remainderSet {n r : ℕ} (hr : r ∈ remainderSet n) :
    (r : ℤ) ∈ Finset.Icc (0 : ℤ) ⌊((n : ℝ) - 2) / 3⌋ := by
  have h3 : 3 * r + 2 ≤ n := three_mul_add_two_le_of_mem_remainderSet hr
  refine Finset.mem_Icc.mpr ⟨Int.natCast_nonneg r, Int.le_floor.mpr ?_⟩
  have hreal : (3 : ℝ) * ((r : ℤ) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h3
  linarith

/-- Image of `remainderSet n` in `ℤ` is contained in `Finset.Icc (0 : ℤ) ⌊((n : ℝ) - 2) / 3⌋`. -/
theorem image_intCast_remainderSet_subset_Icc_floor (n : ℕ) :
    (remainderSet n).image Nat.cast ⊆ Finset.Icc (0 : ℤ) ⌊((n : ℝ) - 2) / 3⌋ := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
  exact intCast_mem_Icc_floor_of_mem_remainderSet hr

/-! ### Euler sieve factor and asymptotic density constant -/

/-- The Euler sieve factor `∏_{q < p, q prime} (1 - 1 / q)`. -/
noncomputable def eulerSieveFactor (p : ℕ) : ℝ :=
  ∏ q ∈ Nat.primesBelow p, (1 - 1 / (q : ℝ))

/-- Definitional unfolding lemma for `eulerSieveFactor`. -/
theorem eulerSieveFactor_def (p : ℕ) :
    eulerSieveFactor p = ∏ q ∈ Nat.primesBelow p, (1 - 1 / (q : ℝ)) := by
  rfl

/-- Every `eulerSieveFactor p` is strictly positive. -/
theorem eulerSieveFactor_pos (p : ℕ) : 0 < eulerSieveFactor p := by
  rw [eulerSieveFactor_def]
  refine Finset.prod_pos fun q hq ↦ ?_
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesBelow hq
  have hinv : 1 / (q : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Every `eulerSieveFactor p` is nonnegative. -/
theorem eulerSieveFactor_nonneg (p : ℕ) : 0 ≤ eulerSieveFactor p :=
  (eulerSieveFactor_pos p).le

/-- Every `eulerSieveFactor p` is at most `1`. -/
theorem eulerSieveFactor_le_one (p : ℕ) : eulerSieveFactor p ≤ 1 := by
  rw [eulerSieveFactor_def]
  refine Finset.prod_le_one₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.two_le_of_mem_primesBelow hq
    have hinv : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  · have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hq).pos
    linarith [div_nonneg zero_le_one hqpos.le]

/-- The asymptotic density constant
`c = ∑' p : Nat.Primes, 1 / (p * (p + 1)) * ∏_{q < p} (1 - 1/q)`. -/
noncomputable def remainderDensityConst : ℝ :=
  ∑' p : Nat.Primes, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)

/-- Definitional unfolding lemma for `remainderDensityConst`. -/
theorem remainderDensityConst_def :
    remainderDensityConst =
      ∑' p : Nat.Primes, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ) := by
  rfl

private lemma remainderDensityTerm_nonneg (p : Nat.Primes) :
    0 ≤ 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ) := by
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
  exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg hp (by linarith)))
    (eulerSieveFactor_nonneg (p : ℕ))

private lemma sum_Ico_recip_mul_succ_le_half (M : ℕ) :
    ∑ k ∈ Finset.Ico 2 M, (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1 / 2 := by
  rcases le_or_gt M 2 with hM | hM
  · have hEmpty : Finset.Ico 2 M = ∅ := Finset.Ico_eq_empty_of_le hM
    rw [hEmpty, Finset.sum_empty]
    norm_num
  · have hcongr :
        ∑ k ∈ Finset.Ico 2 M, (1 / ((k : ℝ) * ((k : ℝ) + 1))) =
          ∑ k ∈ Finset.Ico 2 M, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (k : ℝ) ≠ 0 := by positivity
      have hk1pos : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hcongr]
    have htele :
        ∑ k ∈ Finset.Ico 2 M, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
          1 / (2 : ℝ) - 1 / (M : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub' (fun i : ℕ ↦ 1 / ((2 + i : ℕ) : ℝ)) (M - 2)
      have hcongr2 :
          ∑ x ∈ Finset.range (M - 2), (1 / ((2 + x : ℕ) : ℝ) - 1 / ((2 + x : ℕ) + 1 : ℝ)) =
            ∑ i ∈ Finset.range (M - 2),
              (1 / ((2 + i : ℕ) : ℝ) - 1 / ((2 + (i + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      rw [hcongr2, hsub]
      have hM2 : 2 + (M - 2) = M := Nat.add_sub_of_le hM.le
      rw [hM2]
      norm_num
    rw [htele]
    have hMnonneg : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

private lemma sum_remainderDensityTerm_le_half (u : Finset Nat.Primes) :
    ∑ p ∈ u, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ) ≤ 1 / 2 := by
  let coeFn : Nat.Primes → ℕ := fun p ↦ (p : ℕ)
  let M : ℕ := (u.image coeFn).sup id + 1
  calc
    ∑ p ∈ u, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
      ≤ ∑ p ∈ u, 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hp : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by positivity
        simpa using mul_le_mul_of_nonneg_left (eulerSieveFactor_le_one (p : ℕ)) hp
    _ = ∑ k ∈ u.image coeFn, 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [Finset.sum_image]
        intro p _ q _ hpq
        exact Nat.Primes.coe_nat_injective hpq
    _ ≤ ∑ k ∈ Finset.Ico 2 M, 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        refine Finset.mem_Ico.mpr ⟨p.prop.two_le, ?_⟩
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image_of_mem coeFn hp))
    _ ≤ 1 / 2 := sum_Ico_recip_mul_succ_le_half M

/-- The prime series defining `remainderDensityConst` is summable. -/
theorem summable_remainderDensityTerm :
    Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)) :=
  summable_of_sum_le remainderDensityTerm_nonneg sum_remainderDensityTerm_le_half

/-- The asymptotic density constant `remainderDensityConst` is strictly positive. -/
theorem remainderDensityConst_pos : 0 < remainderDensityConst := by
  rw [remainderDensityConst_def]
  refine summable_remainderDensityTerm.tsum_pos remainderDensityTerm_nonneg ⟨2, Nat.prime_two⟩ ?_
  have hsieve : 0 < eulerSieveFactor 2 := eulerSieveFactor_pos 2
  have hfrac : (0 : ℝ) < 1 / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) := by norm_num
  exact mul_pos hfrac hsieve

/-- The asymptotic density constant `remainderDensityConst` is strictly less than `1`. -/
theorem remainderDensityConst_lt_one : remainderDensityConst < 1 := by
  rw [remainderDensityConst_def]
  have hle :
      ∑' p : Nat.Primes, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ) ≤ 1 / 2 :=
    Real.tsum_le_of_sum_le remainderDensityTerm_nonneg sum_remainderDensityTerm_le_half
  linarith

/-- For any cutoff `m`, the prime tail of `remainderDensityConst` for `m ≤ p` is summable. -/
theorem summable_remainderDensityTail (m : ℕ) :
    Summable (fun p : Nat.Primes ↦
      if m ≤ (p : ℕ) then 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ) else 0) := by
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) summable_remainderDensityTerm
  · split_ifs
    · exact remainderDensityTerm_nonneg p
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact remainderDensityTerm_nonneg p

/-- Splits `remainderDensityConst` into the finite sum over `primesBelow m` plus the tail
series over primes `p ≥ m`. -/
theorem remainderDensityConst_eq_sum_primesBelow_add_tsum (m : ℕ) :
    remainderDensityConst =
      (∑ p ∈ Nat.primesBelow m, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor p) +
        ∑' p : Nat.Primes,
          if m ≤ (p : ℕ) then
            1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
          else 0 := by
  let f : Nat.Primes → ℝ := fun p ↦ 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
  let head : Nat.Primes → ℝ := fun p ↦ if (p : ℕ) < m then f p else 0
  let tail : Nat.Primes → ℝ := fun p ↦ if m ≤ (p : ℕ) then f p else 0
  let S : Finset Nat.Primes := (Nat.primesBelow m).subtype Nat.Prime
  have hsplit : ∀ p : Nat.Primes, f p = head p + tail p := by
    intro p
    dsimp [head, tail]
    by_cases hpm : (p : ℕ) < m
    · simp [hpm, Nat.not_le_of_lt hpm]
    · have hm : m ≤ (p : ℕ) := Nat.le_of_not_lt hpm
      simp [hpm, hm]
  have hhead_zero : ∀ p ∉ S, head p = 0 := by
    intro p hp
    have hpm : ¬ (p : ℕ) < m := by
      intro hlt
      apply hp
      exact Finset.mem_subtype.mpr (Nat.mem_primesBelow.mpr ⟨hlt, p.prop⟩)
    simp [head, hpm]
  have hhead_sum : Summable head := summable_of_ne_finset_zero hhead_zero
  have hhead_tsum : ∑' p : Nat.Primes, head p = ∑ p ∈ S, head p := tsum_eq_sum hhead_zero
  have hS_eq :
      ∑ p ∈ S, head p =
        ∑ p ∈ Nat.primesBelow m, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor p := by
    have h1 : ∑ p ∈ S, head p = ∑ p ∈ S, f p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : (p : ℕ) < m := (Nat.mem_primesBelow.mp (Finset.mem_subtype.mp hp)).1
      simp [head, hlt]
    rw [h1]
    have hmap : S.map (Function.Embedding.subtype Nat.Prime) = Nat.primesBelow m :=
      Finset.subtype_map_of_mem fun _ hq ↦ Nat.prime_of_mem_primesBelow hq
    rw [← hmap, Finset.sum_map]
    rfl
  calc
    remainderDensityConst = ∑' p : Nat.Primes, f p := remainderDensityConst_def
    _ = ∑' p : Nat.Primes, (head p + tail p) := by simp_rw [hsplit]
    _ = (∑' p : Nat.Primes, head p) + ∑' p : Nat.Primes, tail p :=
        hhead_sum.tsum_add (summable_remainderDensityTail m)
    _ = (∑ p ∈ Nat.primesBelow m, 1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor p) +
          ∑' p : Nat.Primes, tail p := by rw [hhead_tsum, hS_eq]

/-! ### Non-transferred remainders -/

/-- The set `T(n, n + 1)` of remainders `r ∈ remainderSet n` such that
`r + 1 ∉ remainderSet (n + 1)`. -/
def nonTransferredSet (n : ℕ) : Finset ℕ :=
  (remainderSet n).filter (fun r ↦ r + 1 ∉ remainderSet (n + 1))

/-- Definitional unfolding lemma for `nonTransferredSet`. -/
theorem nonTransferredSet_def (n : ℕ) :
    nonTransferredSet n = (remainderSet n).filter (fun r ↦ r + 1 ∉ remainderSet (n + 1)) := by
  rfl

/-- Membership characterization for `nonTransferredSet n`. -/
@[simp, grind =]
theorem mem_nonTransferredSet_iff {n r : ℕ} :
    r ∈ nonTransferredSet n ↔ r ∈ remainderSet n ∧ r + 1 ∉ remainderSet (n + 1) := by
  simp [nonTransferredSet]

/-- `nonTransferredSet n` is a subset of `remainderSet n`. -/
theorem nonTransferredSet_subset_remainderSet (n : ℕ) :
    nonTransferredSet n ⊆ remainderSet n := by
  intro r hr
  exact (mem_nonTransferredSet_iff.mp hr).1

/-- The non-transferred set at `0` is empty. -/
@[simp]
theorem nonTransferredSet_zero : nonTransferredSet 0 = ∅ := by
  ext r
  simp

/-- The non-transferred set at `1` is empty. -/
@[simp]
theorem nonTransferredSet_one : nonTransferredSet 1 = ∅ := by
  ext r
  simp

end Papers.arxiv_2508_20853
