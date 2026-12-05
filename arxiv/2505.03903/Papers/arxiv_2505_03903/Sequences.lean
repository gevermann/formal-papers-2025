module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Felix Christian Clemen, Jonathan
   A. Noel, "Maximizing Alternating Paths via Entropy", arXiv:2505.03903,
   https://arxiv.org/abs/2505.03903v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequences for the Alternating Path Forest Construction

This file defines the sequences `x`, `y`, and `z` (both in `ℚ` and `ℕ`) used to construct the
edge-coloured forest for odd alternating paths, proves their non-negativity and integrality, and
establishes the uniform vertex-covering and edge-covering identities.

## Main declarations

- `Papers.arxiv_2505_03903.seqXQ`, `seqYQ`, `seqZQ`: Rational-valued sequences `x_j, y_j, z_j`
  indexed by `j : ℤ`, symmetric and zero outside `[0, 2k + 1]` (or `[0, 2k]`).
- `Papers.arxiv_2505_03903.seqQ_nonneg_int`: Proof that every entry of `seqXQ`, `seqYQ`, and
  `seqZQ` is a non-negative integer for `k ≥ 1`.
- `Papers.arxiv_2505_03903.seqX`, `seqY`, `seqZ`: Natural-number-valued sequences together with
  cast compatibility, symmetry, and boundary vanishing lemmas.
- `Papers.arxiv_2505_03903.cVertex0`, `cVertex1`, `cEdge0`, `cEdge1`: Vertex and edge coverage
  expressions and proofs that each equals `k * (k + 1) ^ 2 * (2 * k + 1)` on the intended range.

## Source correspondence

In `SemiInducibility.tex` (`arXiv:2505.03903v1`, `arXiv:2505.03903`):
- `defn:sequences`: `seqXQ`, `seqYQ`, `seqZQ`, `seqQ_nonneg_int`, `seqX`, `seqY`, `seqZ`.
- `lem:vertexCovered`, `lem:edgeCovered`: `vertexCovered_even`, `vertexCovered_odd`,
  `edgeCovered_even`, `edgeCovered_odd` (proved under standard Lean axioms).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_03903

private def seqXHalfQ (k n : ℕ) : ℚ :=
  if k = 1 then
    if n = 0 then 0 else 4
  else if k = 2 then
    if n = 0 then 0 else if n = 1 then 16 else 10
  else if k = 3 then
    if n = 0 then 0 else if n = 1 then 48 else if n = 2 then 40 else 28
  else if k % 2 = 1 then
    if k % 4 = 1 ∧ n = k - 1 then (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 + 1) / 4
    else if k % 4 = 1 ∧ n = k then (4 * (k : ℚ) ^ 3 + 7 * (k : ℚ) ^ 2 + 4 * (k : ℚ) + 1) / 4
    else if k % 4 = 3 ∧ n = k - 3 then (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 + 2 * (k : ℚ) + 3) / 4
    else if k % 4 = 3 ∧ n = k - 2 then (4 * (k : ℚ) ^ 3 + 7 * (k : ℚ) ^ 2 + 6 * (k : ℚ) + 3) / 4
    else if k % 4 = 3 ∧ n = k - 1 then (2 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - 1) / 2
    else if k % 4 = 3 ∧ n = k then (2 * (k : ℚ) ^ 3 + (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / 2
    else if n % 4 = 0 then
      if n = 0 then 0 else ((k : ℚ) + 1) * ((k : ℚ) ^ 2 - ((n / 4 : ℕ) : ℚ))
    else if n % 4 = 1 then ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + (k : ℚ) - ((n / 4 : ℕ) : ℚ))
    else if n % 4 = 2 then ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + ((n / 4 : ℕ) : ℚ))
    else ((k : ℚ) + 1) * ((k : ℚ) ^ 2 - (k : ℚ) + ((n / 4 : ℕ) : ℚ))
  else
    if k % 4 = 0 ∧ n = k then (k : ℚ) ^ 2 * ((k : ℚ) + 5 / 4)
    else if k % 4 = 2 ∧ n = k - 2 then (4 * (k : ℚ) ^ 2 + 5 * (k : ℚ) - 2) * (k : ℚ) / 4
    else if k % 4 = 2 ∧ n = k - 1 then (2 * (k : ℚ) ^ 2 + 3 * (k : ℚ) + 2) * (k : ℚ) / 2
    else if k % 4 = 2 ∧ n = k then (k : ℚ) ^ 2 * (2 * (k : ℚ) + 1) / 2
    else if n % 4 = 0 then
      if n = 0 then 0 else (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) + ((n / 4 : ℕ) : ℚ))
    else if n % 4 = 1 then (k : ℚ) * (((k : ℚ) + 1) ^ 2 - ((n / 4 : ℕ) : ℚ))
    else if n % 4 = 2 then (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) - ((n / 4 : ℕ) : ℚ))
    else (k : ℚ) * ((k : ℚ) ^ 2 + ((n / 4 : ℕ) : ℚ))

private def seqYHalfQ (k n : ℕ) : ℚ :=
  if k = 1 then
    2
  else if k = 2 then
    if n = 0 then 14 else if n = 1 then 1 else 0
  else if k = 3 then
    if n = 0 then 36 else if n = 1 then 4 else if n = 2 then 2 else 0
  else if k % 2 = 1 then
    if k % 4 = 1 ∧ n = k - 1 then ((k : ℚ) - 1) / 4
    else if k % 4 = 1 ∧ n = k then ((k : ℚ) + 1) ^ 2 / 2
    else if k % 4 = 3 ∧ n = k - 3 then ((k : ℚ) - 3) / 4
    else if k % 4 = 3 ∧ n = k - 2 then ((k : ℚ) + 1) ^ 2 / 4
    else if k % 4 = 3 ∧ n = k - 1 then ((k : ℚ) + 1) / 2
    else if k % 4 = 3 ∧ n = k then 0
    else if n % 4 = 0 then
      if n = 0 then (k : ℚ) ^ 2 * ((k : ℚ) + 1) else ((n / 4 : ℕ) : ℚ)
    else if n % 4 = 1 then 0
    else if n % 4 = 2 then (k : ℚ) - ((n / 4 : ℕ) : ℚ)
    else 0
  else
    if k % 4 = 0 ∧ n = k then ((k : ℚ) + 2) * (k : ℚ) / 2
    else if k % 4 = 2 ∧ n = k - 2 then ((k : ℚ) + 2) * (k : ℚ) / 4
    else if k % 4 = 2 ∧ n = k - 1 then (k : ℚ) / 2
    else if k % 4 = 2 ∧ n = k then 0
    else if n % 4 = 0 then
      if n = 0 then (k : ℚ) ^ 2 * ((k : ℚ) + 1) else 0
    else if n % 4 = 1 then ((n / 4 : ℕ) : ℚ)
    else if n % 4 = 2 then 0
    else (k : ℚ) - ((n / 4 : ℕ) : ℚ)

private def seqZHalfQ (k n : ℕ) : ℚ :=
  if k = 1 then
    0
  else if k = 2 then
    if n = 0 then 0 else if n = 1 then 0 else 5
  else if k = 3 then
    if n = 0 then 0 else if n = 1 then 0 else if n = 2 then 0 else 14
  else if k % 2 = 1 then
    if k % 4 = 1 ∧ n = k - 1 then ((k : ℚ) - 1) * (2 * (k : ℚ) + 1) / 4
    else if k % 4 = 1 ∧ n = k then 0
    else if k % 4 = 3 ∧ n = k - 3 then (2 * (k : ℚ) + 1) * (((k : ℚ) - 3) / 4)
    else if k % 4 = 3 ∧ n = k - 2 then 0
    else if k % 4 = 3 ∧ n = k - 1 then 0
    else if k % 4 = 3 ∧ n = k then (2 * (k : ℚ) ^ 2 + 3 * (k : ℚ) + 1) / 2
    else if n % 4 = 0 then (2 * (k : ℚ) + 1) * ((n / 4 : ℕ) : ℚ)
    else if n % 4 = 1 then 0
    else if n % 4 = 2 then 0
    else (2 * (k : ℚ) + 1) * ((k : ℚ) - ((n / 4 : ℕ) : ℚ))
  else
    if k % 4 = 0 ∧ n = k then 0
    else if k % 4 = 2 ∧ n = k - 2 then 0
    else if k % 4 = 2 ∧ n = k - 1 then 0
    else if k % 4 = 2 ∧ n = k then (2 * (k : ℚ) + 1) * (k : ℚ) / 2
    else if n % 4 = 0 then 0
    else if n % 4 = 1 then 0
    else if n % 4 = 2 then (2 * (k : ℚ) + 1) * ((n / 4 : ℕ) : ℚ)
    else (2 * (k : ℚ) + 1) * ((k : ℚ) - ((n / 4 : ℕ) : ℚ))

/-- Rational-valued sequence `x_j` extended by `0` outside `0 ≤ j ≤ 2k + 1`. -/
def seqXQ (k : ℕ) (j : ℤ) : ℚ :=
  if 1 ≤ k ∧ 0 ≤ j ∧ j ≤ 2 * (k : ℤ) + 1 then
    seqXHalfQ k (if j ≤ k then j.toNat else 2 * k + 1 - j.toNat)
  else 0

/-- Rational-valued sequence `y_j` extended by `0` outside `0 ≤ j ≤ 2k`. -/
def seqYQ (k : ℕ) (j : ℤ) : ℚ :=
  if 1 ≤ k ∧ 0 ≤ j ∧ j ≤ 2 * (k : ℤ) then
    seqYHalfQ k (if j ≤ k then j.toNat else 2 * k - j.toNat)
  else 0

/-- Rational-valued sequence `z_j` extended by `0` outside `0 ≤ j ≤ 2k + 1`. -/
def seqZQ (k : ℕ) (j : ℤ) : ℚ :=
  if 1 ≤ k ∧ 0 ≤ j ∧ j ≤ 2 * (k : ℤ) + 1 then
    seqZHalfQ k (if j ≤ k then j.toNat else 2 * k + 1 - j.toNat)
  else 0

/-- Symmetry `seqXQ k (2k + 1 - j) = seqXQ k j` for all `k : ℕ` and `j : ℤ`. -/
theorem seqXQ_symm (k : ℕ) (j : ℤ) : seqXQ k (2 * (k : ℤ) + 1 - j) = seqXQ k j := by
  simp only [seqXQ]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- Symmetry `seqYQ k (2k - j) = seqYQ k j` for all `k : ℕ` and `j : ℤ`. -/
theorem seqYQ_symm (k : ℕ) (j : ℤ) : seqYQ k (2 * (k : ℤ) - j) = seqYQ k j := by
  simp only [seqYQ]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- Symmetry `seqZQ k (2k + 1 - j) = seqZQ k j` for all `k : ℕ` and `j : ℤ`. -/
theorem seqZQ_symm (k : ℕ) (j : ℤ) : seqZQ k (2 * (k : ℤ) + 1 - j) = seqZQ k j := by
  simp only [seqZQ]
  split_ifs <;> first | rfl | (congr 1; omega)

/-- `seqXQ k j = 0` for negative `j`. -/
theorem seqXQ_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqXQ k j = 0 := by
  simp only [seqXQ]; split_ifs <;> first | rfl | omega

/-- `seqYQ k j = 0` for negative `j`. -/
theorem seqYQ_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqYQ k j = 0 := by
  simp only [seqYQ]; split_ifs <;> first | rfl | omega

/-- `seqZQ k j = 0` for negative `j`. -/
theorem seqZQ_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqZQ k j = 0 := by
  simp only [seqZQ]; split_ifs <;> first | rfl | omega

/-- `seqXQ k j = 0` for `j > 2k + 1`. -/
theorem seqXQ_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) + 1 < j) : seqXQ k j = 0 := by
  simp only [seqXQ]; split_ifs <;> first | rfl | omega

/-- `seqYQ k j = 0` for `j > 2k`. -/
theorem seqYQ_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) < j) : seqYQ k j = 0 := by
  simp only [seqYQ]; split_ifs <;> first | rfl | omega

/-- `seqZQ k j = 0` for `j > 2k + 1`. -/
theorem seqZQ_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) + 1 < j) : seqZQ k j = 0 := by
  simp only [seqZQ]; split_ifs <;> first | rfl | omega

private theorem seqXHalfQ_zero (k : ℕ) : seqXHalfQ k 0 = 0 := by
  by_cases h1 : k = 1; · subst h1; norm_num [seqXHalfQ]
  by_cases h2 : k = 2; · subst h2; norm_num [seqXHalfQ]
  by_cases h3 : k = 3; · subst h3; norm_num [seqXHalfQ]
  by_cases hk0 : k = 0; · subst hk0; norm_num [seqXHalfQ]
  have hk4 : 4 ≤ k := by omega
  unfold seqXHalfQ
  by_cases hodd : k % 2 = 1
  · simp [h1, h2, h3, hodd, show (0 : ℕ) ≠ k - 1 by omega, show (0 : ℕ) ≠ k by omega,
      show (0 : ℕ) ≠ k - 3 by omega, show (0 : ℕ) ≠ k - 2 by omega]
  · simp [h1, h2, h3, hodd, show (0 : ℕ) ≠ k by omega, show (0 : ℕ) ≠ k - 2 by omega,
      show (0 : ℕ) ≠ k - 1 by omega]

private theorem seqZHalfQ_zero (k : ℕ) : seqZHalfQ k 0 = 0 := by
  by_cases h1 : k = 1; · subst h1; norm_num [seqZHalfQ]
  by_cases h2 : k = 2; · subst h2; norm_num [seqZHalfQ]
  by_cases h3 : k = 3; · subst h3; norm_num [seqZHalfQ]
  by_cases hk0 : k = 0; · subst hk0; norm_num [seqZHalfQ]
  have hk4 : 4 ≤ k := by omega
  unfold seqZHalfQ
  by_cases hodd : k % 2 = 1
  · simp [h1, h2, h3, hodd, show (0 : ℕ) ≠ k - 1 by omega, show (0 : ℕ) ≠ k by omega,
      show (0 : ℕ) ≠ k - 3 by omega, show (0 : ℕ) ≠ k - 2 by omega]
  · simp [h1, h2, h3, hodd, show (0 : ℕ) ≠ k by omega, show (0 : ℕ) ≠ k - 2 by omega,
      show (0 : ℕ) ≠ k - 1 by omega]

private theorem seqZHalfQ_one (k : ℕ) : seqZHalfQ k 1 = 0 := by
  by_cases h1 : k = 1; · subst h1; norm_num [seqZHalfQ]
  by_cases h2 : k = 2; · subst h2; norm_num [seqZHalfQ]
  by_cases h3 : k = 3; · subst h3; norm_num [seqZHalfQ]
  by_cases hk0 : k = 0; · subst hk0; norm_num [seqZHalfQ]
  have hk4 : 4 ≤ k := by omega
  unfold seqZHalfQ
  by_cases hodd : k % 2 = 1
  · simp [h1, h2, h3, hodd, show (1 : ℕ) ≠ k - 1 by omega, show (1 : ℕ) ≠ k by omega,
      show (1 : ℕ) ≠ k - 3 by omega, show (1 : ℕ) ≠ k - 2 by omega]
  · simp [h1, h2, h3, hodd, show (1 : ℕ) ≠ k by omega, show (1 : ℕ) ≠ k - 2 by omega,
      show (1 : ℕ) ≠ k - 1 by omega]

private theorem seqXHalfQ_odd_4i {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) (hi : 1 ≤ i)
    (hik : 4 * i ≤ k) : seqXHalfQ k (4 * i) = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 - (i : ℚ)) := by
  by_cases ha : k % 4 = 1 ∧ 4 * i = k - 1
  · have hv : seqXHalfQ k (4 * i) = (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 + 1) / 4 := by
      unfold seqXHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, ha]
    rw [hv, show k = 4 * i + 1 by omega]; push_cast; ring
  · by_cases hb : k % 4 = 3 ∧ 4 * i = k - 3
    · have hv : seqXHalfQ k (4 * i) = (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 + 2 * k + 3) / 4 := by
        unfold seqXHalfQ
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, hb]
      rw [hv, show k = 4 * i + 3 by omega]; push_cast; ring
    · unfold seqXHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
        show (4 * i) % 4 = 0 by omega, show (4 * i) / 4 = i by omega, show 4 * i ≠ 0 by omega,
        ha, hb, show 4 * i ≠ k by omega, show 4 * i ≠ k - 2 by omega,
        show ¬(k % 4 = 3 ∧ 4 * i = k - 1) by omega]

private theorem seqXHalfQ_odd_4i1 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 1 ≤ k) :
    seqXHalfQ k (4 * i + 1) = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + (k : ℚ) - (i : ℚ)) := by
  by_cases ha : k % 4 = 1 ∧ 4 * i + 1 = k
  · have hv : seqXHalfQ k (4 * i + 1) = (4 * (k : ℚ) ^ 3 + 7 * k ^ 2 + 4 * k + 1) / 4 := by
      unfold seqXHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, ha.1, ha.2,
        show k ≠ k - 1 by omega]
    rw [hv, show k = 4 * i + 1 by omega]; push_cast; ring
  · by_cases hb : k % 4 = 3 ∧ 4 * i + 1 = k - 2
    · have hv : seqXHalfQ k (4 * i + 1) = (4 * (k : ℚ) ^ 3 + 7 * k ^ 2 + 6 * k + 3) / 4 := by
        unfold seqXHalfQ
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, hb.1, hb.2,
          show k - 2 ≠ k - 3 by omega]
      rw [hv, show k = 4 * i + 3 by omega]; push_cast; ring
    · unfold seqXHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
        show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega, ha, hb,
        show 4 * i + 1 ≠ k - 1 by omega, show 4 * i + 1 ≠ k - 3 by omega,
        show ¬(k % 4 = 3 ∧ 4 * i + 1 = k) by omega]

private theorem seqXHalfQ_odd_4i2 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 2 ≤ k - 2) :
    seqXHalfQ k (4 * i + 2) = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + (i : ℚ)) := by
  unfold seqXHalfQ
  simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
    show 4 * i + 2 ≠ k - 1 by omega, show 4 * i + 2 ≠ k by omega,
    show ¬(k % 4 = 3 ∧ 4 * i + 2 = k - 3) by omega, show 4 * i + 2 ≠ k - 2 by omega]

private theorem seqXHalfQ_odd_4i3 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 3 ≤ k - 2) :
    seqXHalfQ k (4 * i + 3) = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 - (k : ℚ) + (i : ℚ)) := by
  unfold seqXHalfQ
  simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i + 3 ≠ k - 1 by omega, show 4 * i + 3 ≠ k by omega,
    show 4 * i + 3 ≠ k - 3 by omega, show ¬(k % 4 = 3 ∧ 4 * i + 3 = k - 2) by omega]

private theorem seqXHalfQ_odd3_km1 {k : ℕ} (hk : 7 ≤ k) (hmod : k % 4 = 3) :
    seqXHalfQ k (k - 1) = (2 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - 1) / 2 := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k - 1 ≠ k by omega, show k - 1 ≠ k - 3 by omega,
    show k - 1 ≠ k - 2 by omega]

private theorem seqXHalfQ_odd3_k {k : ℕ} (hk : 7 ≤ k) (hmod : k % 4 = 3) :
    seqXHalfQ k k = (2 * (k : ℚ) ^ 3 + (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1) / 2 := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k ≠ k - 3 by omega, show k ≠ k - 2 by omega,
    show k ≠ k - 1 by omega]

private theorem seqXHalfQ_even_4i {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) (hi : 1 ≤ i)
    (hik : 4 * i ≤ k) : seqXHalfQ k (4 * i) = (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) + (i : ℚ)) := by
  by_cases ha : k % 4 = 0 ∧ 4 * i = k
  · have hv : seqXHalfQ k (4 * i) = (k : ℚ) ^ 2 * ((k : ℚ) + 5 / 4) := by
      unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k % 2 ≠ 1 by omega, ha]
    rw [hv, show k = 4 * i by omega]; push_cast; ring
  · by_cases hb : k % 4 = 2 ∧ 4 * i = k - 2
    · have hv : seqXHalfQ k (4 * i) = (4 * (k : ℚ) ^ 2 + 5 * (k : ℚ) - 2) * (k : ℚ) / 4 := by
        unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
          show k % 2 ≠ 1 by omega, hb]
      rw [hv, show k = 4 * i + 2 by omega]; push_cast; ring
    · unfold seqXHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k % 2 ≠ 1 by omega, show (4 * i) % 4 = 0 by omega, show (4 * i) / 4 = i by omega,
        show 4 * i ≠ 0 by omega, ha, hb, show 4 * i ≠ k - 1 by omega,
        show ¬(k % 4 = 2 ∧ 4 * i = k) by omega]

private theorem seqXHalfQ_even_4i1 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0)
    (hik : 4 * i + 1 ≤ k - 2) :
    seqXHalfQ k (4 * i + 1) = (k : ℚ) * (((k : ℚ) + 1) ^ 2 - (i : ℚ)) := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega,
    show 4 * i + 1 ≠ k by omega, show 4 * i + 1 ≠ k - 2 by omega, show 4 * i + 1 ≠ k - 1 by omega]

private theorem seqXHalfQ_even_4i2 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0)
    (hik : 4 * i + 2 ≤ k - 2) :
    seqXHalfQ k (4 * i + 2) = (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) - (i : ℚ)) := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
    show 4 * i + 2 ≠ k by omega, show ¬(k % 4 = 2 ∧ 4 * i + 2 = k - 2) by omega,
    show 4 * i + 2 ≠ k - 1 by omega]

private theorem seqXHalfQ_even_4i3 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqXHalfQ k (4 * i + 3) = (k : ℚ) * ((k : ℚ) ^ 2 + (i : ℚ)) := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i + 3 ≠ k by omega, show 4 * i + 3 ≠ k - 2 by omega,
    show ¬(k % 4 = 2 ∧ 4 * i + 3 = k - 1) by omega]

private theorem seqXHalfQ_even2_km1 {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    seqXHalfQ k (k - 1) = (2 * (k : ℚ) ^ 2 + 3 * (k : ℚ) + 2) * (k : ℚ) / 2 := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod, show k - 1 ≠ k - 2 by omega]

private theorem seqXHalfQ_even2_k {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    seqXHalfQ k k = (k : ℚ) ^ 2 * (2 * (k : ℚ) + 1) / 2 := by
  unfold seqXHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod, show k ≠ k - 2 by omega, show k ≠ k - 1 by omega]

private theorem seqYHalfQ_odd_zero {k : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    seqYHalfQ k 0 = (k : ℚ) ^ 2 * ((k : ℚ) + 1) := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show 0 ≠ k - 1 by omega, show 0 ≠ k by omega, show 0 ≠ k - 3 by omega, show 0 ≠ k - 2 by omega]

private theorem seqYHalfQ_odd_4i {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) (hi : 1 ≤ i)
    (hik : 4 * i ≤ k) : seqYHalfQ k (4 * i) = (i : ℚ) := by
  by_cases ha : k % 4 = 1 ∧ 4 * i = k - 1
  · have hv : seqYHalfQ k (4 * i) = ((k : ℚ) - 1) / 4 := by
      unfold seqYHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, ha]
    rw [hv, show k = 4 * i + 1 by omega]; push_cast; ring
  · by_cases hb : k % 4 = 3 ∧ 4 * i = k - 3
    · have hv : seqYHalfQ k (4 * i) = ((k : ℚ) - 3) / 4 := by
        unfold seqYHalfQ
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, hb]
      rw [hv, show k = 4 * i + 3 by omega]; push_cast; ring
    · unfold seqYHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
        show (4 * i) % 4 = 0 by omega, show (4 * i) / 4 = i by omega, show 4 * i ≠ 0 by omega,
        ha, hb, show 4 * i ≠ k by omega, show 4 * i ≠ k - 2 by omega,
        show ¬(k % 4 = 3 ∧ 4 * i = k - 1) by omega]

private theorem seqYHalfQ_odd_4i1 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 1 ≤ k - 3) : seqYHalfQ k (4 * i + 1) = 0 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 1) % 4 = 1 by omega, show 4 * i + 1 ≠ k - 1 by omega,
    show 4 * i + 1 ≠ k by omega, show 4 * i + 1 ≠ k - 3 by omega, show 4 * i + 1 ≠ k - 2 by omega]

private theorem seqYHalfQ_odd_4i2 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 2 ≤ k - 2) : seqYHalfQ k (4 * i + 2) = (k : ℚ) - (i : ℚ) := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
    show 4 * i + 2 ≠ k - 1 by omega, show 4 * i + 2 ≠ k by omega,
    show ¬(k % 4 = 3 ∧ 4 * i + 2 = k - 3) by omega, show 4 * i + 2 ≠ k - 2 by omega]

private theorem seqYHalfQ_odd_4i3 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    seqYHalfQ k (4 * i + 3) = 0 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 3) % 4 = 3 by omega, show 4 * i + 3 ≠ k - 1 by omega,
    show ¬(k % 4 = 1 ∧ 4 * i + 3 = k) by omega, show 4 * i + 3 ≠ k - 3 by omega,
    show ¬(k % 4 = 3 ∧ 4 * i + 3 = k - 2) by omega]

private theorem seqYHalfQ_odd1_k {k : ℕ} (hk : 5 ≤ k) (hmod : k % 4 = 1) :
    seqYHalfQ k k = ((k : ℚ) + 1) ^ 2 / 2 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k ≠ k - 1 by omega]

private theorem seqYHalfQ_odd3_km2 {k : ℕ} (hk : 7 ≤ k) (hmod : k % 4 = 3) :
    seqYHalfQ k (k - 2) = ((k : ℚ) + 1) ^ 2 / 4 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k - 2 ≠ k - 3 by omega]

private theorem seqYHalfQ_odd3_km1 {k : ℕ} (hk : 7 ≤ k) (hmod : k % 4 = 3) :
    seqYHalfQ k (k - 1) = ((k : ℚ) + 1) / 2 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k - 1 ≠ k - 3 by omega, show k - 1 ≠ k - 2 by omega]

private theorem seqYHalfQ_even_zero {k : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqYHalfQ k 0 = (k : ℚ) ^ 2 * ((k : ℚ) + 1) := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show 0 ≠ k by omega, show 0 ≠ k - 2 by omega, show 0 ≠ k - 1 by omega]

private theorem seqYHalfQ_even_4i {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) (hi : 1 ≤ i)
    (hik : 4 * i ≤ k - 3) : seqYHalfQ k (4 * i) = 0 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i) % 4 = 0 by omega, show 4 * i ≠ 0 by omega,
    show 4 * i ≠ k by omega, show 4 * i ≠ k - 2 by omega, show 4 * i ≠ k - 1 by omega]

private theorem seqYHalfQ_even_4i1 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0)
    (hik : 4 * i + 1 ≤ k - 2) : seqYHalfQ k (4 * i + 1) = (i : ℚ) := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 1) / 4 = i by omega,
    show 4 * i + 1 ≠ k by omega, show 4 * i + 1 ≠ k - 2 by omega, show 4 * i + 1 ≠ k - 1 by omega]

private theorem seqYHalfQ_even_4i2 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqYHalfQ k (4 * i + 2) = 0 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 2) % 4 = 2 by omega,
    show ¬(k % 4 = 0 ∧ 4 * i + 2 = k) by omega, show ¬(k % 4 = 2 ∧ 4 * i + 2 = k - 2) by omega,
    show 4 * i + 2 ≠ k - 1 by omega]

private theorem seqYHalfQ_even_4i3 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqYHalfQ k (4 * i + 3) = (k : ℚ) - (i : ℚ) := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i + 3 ≠ k by omega, show 4 * i + 3 ≠ k - 2 by omega,
    show ¬(k % 4 = 2 ∧ 4 * i + 3 = k - 1) by omega]

private theorem seqYHalfQ_even0_k {k : ℕ} (hmod : k % 4 = 0) :
    seqYHalfQ k k = ((k : ℚ) + 2) * (k : ℚ) / 2 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod]

private theorem seqYHalfQ_even2_km2 {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    seqYHalfQ k (k - 2) = ((k : ℚ) + 2) * (k : ℚ) / 4 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod]

private theorem seqYHalfQ_even2_km1 {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    seqYHalfQ k (k - 1) = (k : ℚ) / 2 := by
  unfold seqYHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod, show k - 1 ≠ k - 2 by omega]

private theorem seqZHalfQ_odd_4i {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) (hik : 4 * i ≤ k) :
    seqZHalfQ k (4 * i) = (2 * (k : ℚ) + 1) * (i : ℚ) := by
  by_cases ha : k % 4 = 1 ∧ 4 * i = k - 1
  · have hv : seqZHalfQ k (4 * i) = ((k : ℚ) - 1) * (2 * (k : ℚ) + 1) / 4 := by
      unfold seqZHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, ha]
    rw [hv, show k = 4 * i + 1 by omega]; push_cast; ring
  · by_cases hb : k % 4 = 3 ∧ 4 * i = k - 3
    · have hv : seqZHalfQ k (4 * i) = (2 * (k : ℚ) + 1) * (((k : ℚ) - 3) / 4) := by
        unfold seqZHalfQ
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd, hb]
      rw [hv, show k = 4 * i + 3 by omega]; push_cast; ring
    · unfold seqZHalfQ
      simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
        show (4 * i) % 4 = 0 by omega, show (4 * i) / 4 = i by omega, ha, hb,
        show 4 * i ≠ k by omega, show 4 * i ≠ k - 2 by omega,
        show ¬(k % 4 = 3 ∧ 4 * i = k - 1) by omega]

private theorem seqZHalfQ_odd_4i1 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    seqZHalfQ k (4 * i + 1) = 0 := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 1) % 4 = 1 by omega, show 4 * i + 1 ≠ k - 1 by omega,
    show 4 * i + 1 ≠ k - 3 by omega, show ¬(k % 4 = 3 ∧ 4 * i + 1 = k) by omega]

private theorem seqZHalfQ_odd_4i2 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    seqZHalfQ k (4 * i + 2) = 0 := by
  by_cases hc : k % 4 = 3 ∧ 4 * i + 2 = k - 1
  · unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
      hodd, hc.1, hc.2, show k - 1 ≠ k - 3 by omega, show k - 1 ≠ k - 2 by omega]
  · unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
      show (4 * i + 2) % 4 = 2 by omega, show ¬(k % 4 = 1 ∧ 4 * i + 2 = k - 1) by omega,
      show 4 * i + 2 ≠ k by omega, show ¬(k % 4 = 3 ∧ 4 * i + 2 = k - 3) by omega,
      show 4 * i + 2 ≠ k - 2 by omega, hc]

private theorem seqZHalfQ_odd_4i3 {k i : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1)
    (hik : 4 * i + 3 ≤ k - 2) :
    seqZHalfQ k (4 * i + 3) = (2 * (k : ℚ) + 1) * ((k : ℚ) - (i : ℚ)) := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega, hodd,
    show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i + 3 ≠ k - 1 by omega, show 4 * i + 3 ≠ k by omega,
    show 4 * i + 3 ≠ k - 3 by omega, show ¬(k % 4 = 3 ∧ 4 * i + 3 = k - 2) by omega]

private theorem seqZHalfQ_odd3_k {k : ℕ} (hk : 7 ≤ k) (hmod : k % 4 = 3) :
    seqZHalfQ k k = (2 * (k : ℚ) ^ 2 + 3 * (k : ℚ) + 1) / 2 := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 = 1 by omega, hmod, show k ≠ k - 3 by omega, show k ≠ k - 2 by omega,
    show k ≠ k - 1 by omega]

private theorem seqZHalfQ_even_4i {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqZHalfQ k (4 * i) = 0 := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i) % 4 = 0 by omega, show 4 * i ≠ k - 1 by omega,
    show ¬(k % 4 = 2 ∧ 4 * i = k) by omega]

private theorem seqZHalfQ_even_4i1 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqZHalfQ k (4 * i + 1) = 0 := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 1) % 4 = 1 by omega, show 4 * i + 1 ≠ k by omega,
    show 4 * i + 1 ≠ k - 2 by omega]

private theorem seqZHalfQ_even_4i2 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0)
    (hik : 4 * i + 2 ≤ k - 2) : seqZHalfQ k (4 * i + 2) = (2 * (k : ℚ) + 1) * (i : ℚ) := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 2) / 4 = i by omega,
    show 4 * i + 2 ≠ k by omega, show ¬(k % 4 = 2 ∧ 4 * i + 2 = k - 2) by omega,
    show 4 * i + 2 ≠ k - 1 by omega]

private theorem seqZHalfQ_even_4i3 {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0) :
    seqZHalfQ k (4 * i + 3) = (2 * (k : ℚ) + 1) * ((k : ℚ) - (i : ℚ)) := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 3) / 4 = i by omega,
    show 4 * i + 3 ≠ k by omega, show 4 * i + 3 ≠ k - 2 by omega,
    show ¬(k % 4 = 2 ∧ 4 * i + 3 = k - 1) by omega]

private theorem seqZHalfQ_even2_k {k : ℕ} (hk : 6 ≤ k) (hmod : k % 4 = 2) :
    seqZHalfQ k k = (2 * (k : ℚ) + 1) * (k : ℚ) / 2 := by
  unfold seqZHalfQ; simp [show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
    show k % 2 ≠ 1 by omega, hmod, show k ≠ k - 2 by omega, show k ≠ k - 1 by omega]

private theorem seqXHalfQ_nonneg_int (k n : ℕ) (hk : 1 ≤ k) (hn : n ≤ k) :
    ∃ m : ℕ, seqXHalfQ k n = m := by
  by_cases h1 : k = 1
  · subst h1; rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
      [exact ⟨0, by norm_num [seqXHalfQ]⟩; exact ⟨4, by norm_num [seqXHalfQ]⟩]
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      [exact ⟨0, by norm_num [seqXHalfQ]⟩; exact ⟨16, by norm_num [seqXHalfQ]⟩;
       exact ⟨10, by norm_num [seqXHalfQ]⟩]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      [exact ⟨0, by norm_num [seqXHalfQ]⟩; exact ⟨48, by norm_num [seqXHalfQ]⟩;
       exact ⟨40, by norm_num [seqXHalfQ]⟩; exact ⟨28, by norm_num [seqXHalfQ]⟩]
  have h4 : 4 ≤ k := by omega
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
  set i := n / 4
  by_cases hodd : k % 2 = 1
  · have h5 : 5 ≤ k := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, by rw [seqXHalfQ_zero]; rfl⟩
      · rw [← (by omega : 4 * i = n), seqXHalfQ_odd_4i h5 hodd (by omega) (by omega)]
        refine ⟨(k + 1) * (k ^ 2 - i), ?_⟩
        push_cast [Nat.cast_sub (by omega : i ≤ k ^ 2)]; ring
    · rw [← (by omega : 4 * i + 1 = n), seqXHalfQ_odd_4i1 h5 hodd (by omega)]
      refine ⟨(k + 1) * (k ^ 2 + k - i), ?_⟩
      push_cast [Nat.cast_sub (by omega : i ≤ k ^ 2 + k)]; ring
    · by_cases hkm1 : k % 4 = 3 ∧ n = k - 1
      · set t := (k - 7) / 4
        rw [hkm1.2, seqXHalfQ_odd3_km1 (by omega) hkm1.1]
        refine ⟨(4 * t + 7) ^ 3 + 24 * t ^ 2 + 84 * t + 73, ?_⟩
        rw [show k = 4 * t + 7 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 2 = n), seqXHalfQ_odd_4i2 h5 hodd (by omega)]
        exact ⟨(k + 1) * (k ^ 2 + i), by push_cast; ring⟩
    · by_cases hnk : k % 4 = 3 ∧ n = k
      · set t := (k - 7) / 4
        rw [hnk.2, seqXHalfQ_odd3_k (by omega) hnk.1]
        refine ⟨(4 * t + 7) ^ 3 + 8 * t ^ 2 + 24 * t + 17, ?_⟩
        rw [show k = 4 * t + 7 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 3 = n), seqXHalfQ_odd_4i3 h5 hodd (by omega)]
        refine ⟨(k + 1) * (k ^ 2 - k + i), ?_⟩; push_cast [Nat.cast_sub hk2]; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, by rw [seqXHalfQ_zero]; rfl⟩
      · rw [← (by omega : 4 * i = n), seqXHalfQ_even_4i h4 hev (by omega) (by omega)]
        exact ⟨k * (k ^ 2 + k + i), by push_cast; ring⟩
    · by_cases hkm1 : k % 4 = 2 ∧ n = k - 1
      · set t := (k - 6) / 4
        rw [hkm1.2, seqXHalfQ_even2_km1 (by omega) hkm1.1]
        refine ⟨((4 * t + 6) ^ 2 + 6 * t + 10) * (4 * t + 6), ?_⟩
        rw [show k = 4 * t + 6 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 1 = n), seqXHalfQ_even_4i1 h4 hev (by omega)]
        have hi : i ≤ (k + 1) ^ 2 := by
          have : k ≤ (k + 1) ^ 2 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (k + 1))
          omega
        refine ⟨k * ((k + 1) ^ 2 - i), ?_⟩; push_cast [Nat.cast_sub hi]; ring
    · by_cases hnk : k % 4 = 2 ∧ n = k
      · set t := (k - 6) / 4
        rw [hnk.2, seqXHalfQ_even2_k (by omega) hnk.1]
        refine ⟨(4 * t + 6) * (2 * t + 3) * (8 * t + 13), ?_⟩
        rw [show k = 4 * t + 6 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 2 = n), seqXHalfQ_even_4i2 h4 hev (by omega)]
        refine ⟨k * (k ^ 2 + k - i), ?_⟩
        push_cast [Nat.cast_sub (by omega : i ≤ k ^ 2 + k)]; ring
    · rw [← (by omega : 4 * i + 3 = n), seqXHalfQ_even_4i3 h4 hev]
      exact ⟨k * (k ^ 2 + i), by push_cast; ring⟩

private theorem seqYHalfQ_nonneg_int (k n : ℕ) (hk : 1 ≤ k) (hn : n ≤ k) :
    ∃ m : ℕ, seqYHalfQ k n = m := by
  by_cases h1 : k = 1
  · subst h1; exact ⟨2, by norm_num [seqYHalfQ]⟩
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      [exact ⟨14, by norm_num [seqYHalfQ]⟩; exact ⟨1, by norm_num [seqYHalfQ]⟩;
       exact ⟨0, by norm_num [seqYHalfQ]⟩]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      [exact ⟨36, by norm_num [seqYHalfQ]⟩; exact ⟨4, by norm_num [seqYHalfQ]⟩;
       exact ⟨2, by norm_num [seqYHalfQ]⟩; exact ⟨0, by norm_num [seqYHalfQ]⟩]
  have h4 : 4 ≤ k := by omega
  set i := n / 4
  by_cases hodd : k % 2 = 1
  · have h5 : 5 ≤ k := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · by_cases hn0 : n = 0
      · subst hn0; rw [seqYHalfQ_odd_zero h5 hodd]; exact ⟨k ^ 2 * (k + 1), by push_cast; ring⟩
      · rw [← (by omega : 4 * i = n), seqYHalfQ_odd_4i h5 hodd (by omega) (by omega)]
        exact ⟨i, rfl⟩
    · by_cases hn1k : k % 4 = 1 ∧ n = k
      · set t := (k - 5) / 4
        rw [hn1k.2, seqYHalfQ_odd1_k h5 hn1k.1]
        refine ⟨2 * (2 * t + 3) ^ 2, ?_⟩; rw [show k = 4 * t + 5 by omega]; push_cast; ring
      · by_cases hn3k : k % 4 = 3 ∧ n = k - 2
        · set t := (k - 7) / 4
          rw [hn3k.2, seqYHalfQ_odd3_km2 (by omega) hn3k.1]
          refine ⟨(2 * t + 4) ^ 2, ?_⟩; rw [show k = 4 * t + 7 by omega]; push_cast; ring
        · rw [← (by omega : 4 * i + 1 = n), seqYHalfQ_odd_4i1 h5 hodd (by omega)]; exact ⟨0, rfl⟩
    · by_cases hn3k : k % 4 = 3 ∧ n = k - 1
      · set t := (k - 7) / 4
        rw [hn3k.2, seqYHalfQ_odd3_km1 (by omega) hn3k.1]
        refine ⟨2 * t + 4, ?_⟩; rw [show k = 4 * t + 7 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 2 = n), seqYHalfQ_odd_4i2 h5 hodd (by omega)]
        refine ⟨k - i, ?_⟩; push_cast [Nat.cast_sub (by omega : i ≤ k)]; ring
    · rw [← (by omega : 4 * i + 3 = n), seqYHalfQ_odd_4i3 h5 hodd]; exact ⟨0, rfl⟩
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · by_cases hn0 : n = 0
      · subst hn0; rw [seqYHalfQ_even_zero h4 hev]; exact ⟨k ^ 2 * (k + 1), by push_cast; ring⟩
      · by_cases hnk : k % 4 = 0 ∧ n = k
        · set t := k / 4
          rw [hnk.2, seqYHalfQ_even0_k hnk.1]
          refine ⟨(4 * t + 2) * (2 * t), ?_⟩; rw [show k = 4 * t by omega]; push_cast; ring
        · by_cases hn2k : k % 4 = 2 ∧ n = k - 2
          · set t := (k - 6) / 4
            rw [hn2k.2, seqYHalfQ_even2_km2 (by omega) hn2k.1]
            refine ⟨(2 * t + 4) * (2 * t + 3), ?_⟩
            rw [show k = 4 * t + 6 by omega]; push_cast; ring
          · rw [← (by omega : 4 * i = n), seqYHalfQ_even_4i h4 hev (by omega) (by omega)]
            exact ⟨0, rfl⟩
    · by_cases hn2k : k % 4 = 2 ∧ n = k - 1
      · set t := (k - 6) / 4
        rw [hn2k.2, seqYHalfQ_even2_km1 (by omega) hn2k.1]
        refine ⟨2 * t + 3, ?_⟩; rw [show k = 4 * t + 6 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 1 = n), seqYHalfQ_even_4i1 h4 hev (by omega)]; exact ⟨i, rfl⟩
    · rw [← (by omega : 4 * i + 2 = n), seqYHalfQ_even_4i2 h4 hev]; exact ⟨0, rfl⟩
    · rw [← (by omega : 4 * i + 3 = n), seqYHalfQ_even_4i3 h4 hev]
      refine ⟨k - i, ?_⟩; push_cast [Nat.cast_sub (by omega : i ≤ k)]; ring

private theorem seqZHalfQ_nonneg_int (k n : ℕ) (hk : 1 ≤ k) (hn : n ≤ k) :
    ∃ m : ℕ, seqZHalfQ k n = m := by
  by_cases h1 : k = 1
  · subst h1; exact ⟨0, by norm_num [seqZHalfQ]⟩
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      [exact ⟨0, by norm_num [seqZHalfQ]⟩; exact ⟨0, by norm_num [seqZHalfQ]⟩;
       exact ⟨5, by norm_num [seqZHalfQ]⟩]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;>
      [exact ⟨0, by norm_num [seqZHalfQ]⟩; exact ⟨0, by norm_num [seqZHalfQ]⟩;
       exact ⟨0, by norm_num [seqZHalfQ]⟩; exact ⟨14, by norm_num [seqZHalfQ]⟩]
  have h4 : 4 ≤ k := by omega
  set i := n / 4
  by_cases hodd : k % 2 = 1
  · have h5 : 5 ≤ k := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · rw [← (by omega : 4 * i = n), seqZHalfQ_odd_4i h5 hodd (by omega)]
      exact ⟨(2 * k + 1) * i, by push_cast; ring⟩
    · rw [← (by omega : 4 * i + 1 = n), seqZHalfQ_odd_4i1 h5 hodd]; exact ⟨0, rfl⟩
    · rw [← (by omega : 4 * i + 2 = n), seqZHalfQ_odd_4i2 h5 hodd]; exact ⟨0, rfl⟩
    · by_cases hnk : k % 4 = 3 ∧ n = k
      · set t := (k - 7) / 4
        rw [hnk.2, seqZHalfQ_odd3_k (by omega) hnk.1]
        refine ⟨(4 * t + 7) ^ 2 + 6 * t + 11, ?_⟩
        rw [show k = 4 * t + 7 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 3 = n), seqZHalfQ_odd_4i3 h5 hodd (by omega)]
        refine ⟨(2 * k + 1) * (k - i), ?_⟩
        push_cast [Nat.cast_sub (by omega : i ≤ k)]; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr
    · rw [← (by omega : 4 * i = n), seqZHalfQ_even_4i h4 hev]; exact ⟨0, rfl⟩
    · rw [← (by omega : 4 * i + 1 = n), seqZHalfQ_even_4i1 h4 hev]; exact ⟨0, rfl⟩
    · by_cases hnk : k % 4 = 2 ∧ n = k
      · set t := (k - 6) / 4
        rw [hnk.2, seqZHalfQ_even2_k (by omega) hnk.1]
        refine ⟨(8 * t + 13) * (2 * t + 3), ?_⟩
        rw [show k = 4 * t + 6 by omega]; push_cast; ring
      · rw [← (by omega : 4 * i + 2 = n), seqZHalfQ_even_4i2 h4 hev (by omega)]
        exact ⟨(2 * k + 1) * i, by push_cast; ring⟩
    · rw [← (by omega : 4 * i + 3 = n), seqZHalfQ_even_4i3 h4 hev]
      refine ⟨(2 * k + 1) * (k - i), ?_⟩
      push_cast [Nat.cast_sub (by omega : i ≤ k)]; ring

/-- For all `k ≥ 1` and `j : ℤ`, the rational entries `seqXQ k j`, `seqYQ k j`, and `seqZQ k j`
are non-negative integers. -/
theorem seqQ_nonneg_int (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    (∃ n : ℕ, seqXQ k j = n) ∧ (∃ n : ℕ, seqYQ k j = n) ∧ (∃ n : ℕ, seqZQ k j = n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [seqXQ]
    split_ifs with h hle
    · exact seqXHalfQ_nonneg_int k j.toNat hk (by omega)
    · exact seqXHalfQ_nonneg_int k (2 * k + 1 - j.toNat) hk (by omega)
    · exact ⟨0, rfl⟩
  · simp only [seqYQ]
    split_ifs with h hle
    · exact seqYHalfQ_nonneg_int k j.toNat hk (by omega)
    · exact seqYHalfQ_nonneg_int k (2 * k - j.toNat) hk (by omega)
    · exact ⟨0, rfl⟩
  · simp only [seqZQ]
    split_ifs with h hle
    · exact seqZHalfQ_nonneg_int k j.toNat hk (by omega)
    · exact seqZHalfQ_nonneg_int k (2 * k + 1 - j.toNat) hk (by omega)
    · exact ⟨0, rfl⟩

/-- Natural-number-valued sequence `x_j`. -/
@[expose] def seqX (k : ℕ) (j : ℤ) : ℕ := (seqXQ k j).num.toNat

/-- Natural-number-valued sequence `y_j`. -/
@[expose] def seqY (k : ℕ) (j : ℤ) : ℕ := (seqYQ k j).num.toNat

/-- Natural-number-valued sequence `z_j`. -/
@[expose] def seqZ (k : ℕ) (j : ℤ) : ℕ := (seqZQ k j).num.toNat

/-- Definitional equation for `seqX`. -/
theorem seqX_def (k : ℕ) (j : ℤ) : seqX k j = (seqXQ k j).num.toNat := rfl

/-- Definitional equation for `seqY`. -/
theorem seqY_def (k : ℕ) (j : ℤ) : seqY k j = (seqYQ k j).num.toNat := rfl

/-- Definitional equation for `seqZ`. -/
theorem seqZ_def (k : ℕ) (j : ℤ) : seqZ k j = (seqZQ k j).num.toNat := rfl

/-- For `k ≥ 1`, casting `seqX k j` to `ℚ` yields `seqXQ k j`. -/
theorem seqX_cast_eq (k : ℕ) (hk : 1 ≤ k) (j : ℤ) : (seqX k j : ℚ) = seqXQ k j := by
  obtain ⟨n, hn⟩ := (seqQ_nonneg_int k hk j).1
  simp only [seqX, hn, Rat.num_natCast, Int.toNat_natCast]

/-- For `k ≥ 1`, casting `seqY k j` to `ℚ` yields `seqYQ k j`. -/
theorem seqY_cast_eq (k : ℕ) (hk : 1 ≤ k) (j : ℤ) : (seqY k j : ℚ) = seqYQ k j := by
  obtain ⟨n, hn⟩ := (seqQ_nonneg_int k hk j).2.1
  simp only [seqY, hn, Rat.num_natCast, Int.toNat_natCast]

/-- For `k ≥ 1`, casting `seqZ k j` to `ℚ` yields `seqZQ k j`. -/
theorem seqZ_cast_eq (k : ℕ) (hk : 1 ≤ k) (j : ℤ) : (seqZ k j : ℚ) = seqZQ k j := by
  obtain ⟨n, hn⟩ := (seqQ_nonneg_int k hk j).2.2
  simp only [seqZ, hn, Rat.num_natCast, Int.toNat_natCast]

/-- Symmetry `seqX k (2k + 1 - j) = seqX k j`. -/
theorem seqX_symm (k : ℕ) (j : ℤ) : seqX k (2 * (k : ℤ) + 1 - j) = seqX k j := by
  simp only [seqX, seqXQ_symm]

/-- Symmetry `seqY k (2k - j) = seqY k j`. -/
theorem seqY_symm (k : ℕ) (j : ℤ) : seqY k (2 * (k : ℤ) - j) = seqY k j := by
  simp only [seqY, seqYQ_symm]

/-- Symmetry `seqZ k (2k + 1 - j) = seqZ k j`. -/
theorem seqZ_symm (k : ℕ) (j : ℤ) : seqZ k (2 * (k : ℤ) + 1 - j) = seqZ k j := by
  simp only [seqZ, seqZQ_symm]

/-- `seqXQ k 0 = 0` for all `k`. -/
theorem seqXQ_zero (k : ℕ) : seqXQ k 0 = 0 := by
  simp only [seqXQ]
  split_ifs with h1 h2
  · exact seqXHalfQ_zero k
  · omega
  · rfl

/-- `seqXQ k (2k + 1) = 0` for all `k`. -/
theorem seqXQ_last (k : ℕ) : seqXQ k (2 * (k : ℤ) + 1) = 0 := by
  have := seqXQ_symm k 0
  rw [sub_zero] at this
  rw [this, seqXQ_zero]

/-- `seqZQ k 0 = 0` for all `k`. -/
theorem seqZQ_zero (k : ℕ) : seqZQ k 0 = 0 := by
  simp only [seqZQ]
  split_ifs with h1 h2
  · exact seqZHalfQ_zero k
  · omega
  · rfl

/-- `seqZQ k 1 = 0` for all `k`. -/
theorem seqZQ_one (k : ℕ) : seqZQ k 1 = 0 := by
  simp only [seqZQ]
  split_ifs with h1 h2
  · exact seqZHalfQ_one k
  · omega
  · rfl

/-- `seqZQ k (2k) = 0` for all `k`. -/
theorem seqZQ_penult (k : ℕ) : seqZQ k (2 * (k : ℤ)) = 0 := by
  have := seqZQ_symm k 1
  have h2k : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by omega
  rw [h2k] at this
  rw [this, seqZQ_one]

/-- `seqZQ k (2k + 1) = 0` for all `k`. -/
theorem seqZQ_last (k : ℕ) : seqZQ k (2 * (k : ℤ) + 1) = 0 := by
  have := seqZQ_symm k 0
  rw [sub_zero] at this
  rw [this, seqZQ_zero]

/-- `seqX k 0 = 0`. -/
theorem seqX_zero (k : ℕ) : seqX k 0 = 0 := by simp [seqX, seqXQ_zero]

/-- `seqX k (2k + 1) = 0`. -/
theorem seqX_last (k : ℕ) : seqX k (2 * (k : ℤ) + 1) = 0 := by simp [seqX, seqXQ_last]

/-- `seqZ k 0 = 0`. -/
theorem seqZ_zero (k : ℕ) : seqZ k 0 = 0 := by simp [seqZ, seqZQ_zero]

/-- `seqZ k 1 = 0`. -/
theorem seqZ_one (k : ℕ) : seqZ k 1 = 0 := by simp [seqZ, seqZQ_one]

/-- `seqZ k (2k) = 0`. -/
theorem seqZ_penult (k : ℕ) : seqZ k (2 * (k : ℤ)) = 0 := by simp [seqZ, seqZQ_penult]

/-- `seqZ k (2k + 1) = 0`. -/
theorem seqZ_last (k : ℕ) : seqZ k (2 * (k : ℤ) + 1) = 0 := by simp [seqZ, seqZQ_last]

/-- `seqX k j = 0` for `j < 0`. -/
theorem seqX_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqX k j = 0 := by
  simp [seqX, seqXQ_of_neg k j hj]

/-- `seqY k j = 0` for `j < 0`. -/
theorem seqY_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqY k j = 0 := by
  simp [seqY, seqYQ_of_neg k j hj]

/-- `seqZ k j = 0` for `j < 0`. -/
theorem seqZ_of_neg (k : ℕ) (j : ℤ) (hj : j < 0) : seqZ k j = 0 := by
  simp [seqZ, seqZQ_of_neg k j hj]

/-- `seqX k j = 0` for `j > 2k + 1`. -/
theorem seqX_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) + 1 < j) : seqX k j = 0 := by
  simp [seqX, seqXQ_of_gt k j hj]

/-- `seqY k j = 0` for `j > 2k`. -/
theorem seqY_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) < j) : seqY k j = 0 := by
  simp [seqY, seqYQ_of_gt k j hj]

/-- `seqZ k j = 0` for `j > 2k + 1`. -/
theorem seqZ_of_gt (k : ℕ) (j : ℤ) (hj : 2 * (k : ℤ) + 1 < j) : seqZ k j = 0 := by
  simp [seqZ, seqZQ_of_gt k j hj]

private theorem seqXQ_nat_le {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) :
    seqXQ k (n : ℤ) = seqXHalfQ k n := by
  simp only [seqXQ]; split_ifs <;> first | rfl | omega

private theorem seqYQ_nat_le {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) :
    seqYQ k (n : ℤ) = seqYHalfQ k n := by
  simp only [seqYQ]; split_ifs <;> first | rfl | omega

private theorem seqZQ_nat_le {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) :
    seqZQ k (n : ℤ) = seqZHalfQ k n := by
  simp only [seqZQ]; split_ifs <;> first | rfl | omega

private theorem seqXQ_refl {k : ℕ} (a b : ℤ) (h : a + b = 2 * (k : ℤ) + 1) :
    seqXQ k a = seqXQ k b := by
  rw [show a = 2 * (k : ℤ) + 1 - b by omega, seqXQ_symm]

private theorem seqYQ_refl {k : ℕ} (a b : ℤ) (h : a + b = 2 * (k : ℤ)) :
    seqYQ k a = seqYQ k b := by
  rw [show a = 2 * (k : ℤ) - b by omega, seqYQ_symm]

private theorem seqZQ_refl {k : ℕ} (a b : ℤ) (h : a + b = 2 * (k : ℤ) + 1) :
    seqZQ k a = seqZQ k b := by
  rw [show a = 2 * (k : ℤ) + 1 - b by omega, seqZQ_symm]

private theorem seqXQ_succ {k : ℕ} (hk : 1 ≤ k) : seqXQ k ((k : ℤ) + 1) = seqXHalfQ k k := by
  rw [seqXQ_refl ((k : ℤ) + 1) (k : ℤ) (by omega), seqXQ_nat_le hk le_rfl]

private theorem seqZQ_succ {k : ℕ} (hk : 1 ≤ k) : seqZQ k ((k : ℤ) + 1) = seqZHalfQ k k := by
  rw [seqZQ_refl ((k : ℤ) + 1) (k : ℤ) (by omega), seqZQ_nat_le hk le_rfl]

private theorem seqZQ_add_two {k : ℕ} (hk : 1 ≤ k) :
    seqZQ k ((k : ℤ) + 2) = seqZHalfQ k (k - 1) := by
  rw [seqZQ_refl ((k : ℤ) + 2) ((k - 1 : ℕ) : ℤ) (by omega), seqZQ_nat_le hk (Nat.sub_le k 1)]

private theorem seqZQ_even_4i1_le_succ {k i : ℕ} (hk : 4 ≤ k) (hev : k % 2 = 0)
    (hi : 4 * i + 1 ≤ k + 1) : seqZQ k ((4 * i + 1 : ℕ) : ℤ) = 0 := by
  by_cases hik : 4 * i + 1 ≤ k
  · rw [seqZQ_nat_le (by omega) hik, seqZHalfQ_even_4i1 hk hev]
  · have heq : ((4 * i + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have h4k : k = 4 * i := by omega
    rw [heq, seqZQ_succ (by omega)]
    conv_lhs => arg 2; rw [h4k]
    exact seqZHalfQ_even_4i hk hev

/-- Vertex-covering weighted sum `c(v_{2j})` in `ℕ`. -/
@[expose] def cVertex0 (k j : ℕ) : ℕ :=
  k * seqX k (2 * (j : ℤ) - 1) + (k + 1) * seqX k (2 * (j : ℤ) + 1) +
  (k + 1) * seqY k (2 * (j : ℤ) - 1) + (k + 1) * seqY k (2 * (j : ℤ)) +
  (k + 1) * seqZ k (2 * (j : ℤ) - 2) + k * seqZ k (2 * (j : ℤ) - 1) +
  k * seqZ k (2 * (j : ℤ)) + (k + 1) * seqZ k (2 * (j : ℤ) + 1)

/-- Vertex-covering weighted sum `c(v_{2j+1})` in `ℕ`. -/
@[expose] def cVertex1 (k j : ℕ) : ℕ :=
  (k + 1) * seqX k (2 * (j : ℤ)) + k * seqX k (2 * (j : ℤ) + 2) +
  (k + 1) * seqY k (2 * (j : ℤ)) + (k + 1) * seqY k (2 * (j : ℤ) + 1) +
  (k + 1) * seqZ k (2 * (j : ℤ)) + k * seqZ k (2 * (j : ℤ) + 1) +
  k * seqZ k (2 * (j : ℤ) + 2) + (k + 1) * seqZ k (2 * (j : ℤ) + 3)

/-- Edge-covering weighted sum `c(v_{2j}, v_{2j+1})` in `ℕ`. -/
@[expose] def cEdge0 (k j : ℕ) : ℕ :=
  (k + 1) * seqX k (2 * (j : ℤ)) + (k + 1) * seqX k (2 * (j : ℤ) + 1) +
  (k + 1) * seqY k (2 * (j : ℤ)) + (k + 1) * seqZ k (2 * (j : ℤ)) +
  (k + 1) * seqZ k (2 * (j : ℤ) + 1)

/-- Edge-covering weighted sum `c(v_{2j+1}, v_{2j+2})` in `ℕ`. -/
@[expose] def cEdge1 (k j : ℕ) : ℕ :=
  k * seqX k (2 * (j : ℤ) + 1) + k * seqX k (2 * (j : ℤ) + 2) +
  (k + 1) * seqY k (2 * (j : ℤ) + 1) + (k + 1) * seqZ k (2 * (j : ℤ)) +
  2 * k * seqZ k (2 * (j : ℤ) + 1) + 2 * k * seqZ k (2 * (j : ℤ) + 2) +
  (k + 1) * seqZ k (2 * (j : ℤ) + 3)

/-- Definitional equation for `cVertex0`. -/
theorem cVertex0_def (k j : ℕ) :
    cVertex0 k j =
      k * seqX k (2 * (j : ℤ) - 1) + (k + 1) * seqX k (2 * (j : ℤ) + 1) +
      (k + 1) * seqY k (2 * (j : ℤ) - 1) + (k + 1) * seqY k (2 * (j : ℤ)) +
      (k + 1) * seqZ k (2 * (j : ℤ) - 2) + k * seqZ k (2 * (j : ℤ) - 1) +
      k * seqZ k (2 * (j : ℤ)) + (k + 1) * seqZ k (2 * (j : ℤ) + 1) := rfl

/-- Definitional equation for `cVertex1`. -/
theorem cVertex1_def (k j : ℕ) :
    cVertex1 k j =
      (k + 1) * seqX k (2 * (j : ℤ)) + k * seqX k (2 * (j : ℤ) + 2) +
      (k + 1) * seqY k (2 * (j : ℤ)) + (k + 1) * seqY k (2 * (j : ℤ) + 1) +
      (k + 1) * seqZ k (2 * (j : ℤ)) + k * seqZ k (2 * (j : ℤ) + 1) +
      k * seqZ k (2 * (j : ℤ) + 2) + (k + 1) * seqZ k (2 * (j : ℤ) + 3) := rfl

/-- Definitional equation for `cEdge0`. -/
theorem cEdge0_def (k j : ℕ) :
    cEdge0 k j =
      (k + 1) * seqX k (2 * (j : ℤ)) + (k + 1) * seqX k (2 * (j : ℤ) + 1) +
      (k + 1) * seqY k (2 * (j : ℤ)) + (k + 1) * seqZ k (2 * (j : ℤ)) +
      (k + 1) * seqZ k (2 * (j : ℤ) + 1) := rfl

/-- Definitional equation for `cEdge1`. -/
theorem cEdge1_def (k j : ℕ) :
    cEdge1 k j =
      k * seqX k (2 * (j : ℤ) + 1) + k * seqX k (2 * (j : ℤ) + 2) +
      (k + 1) * seqY k (2 * (j : ℤ) + 1) + (k + 1) * seqZ k (2 * (j : ℤ)) +
      2 * k * seqZ k (2 * (j : ℤ) + 1) + 2 * k * seqZ k (2 * (j : ℤ) + 2) +
      (k + 1) * seqZ k (2 * (j : ℤ) + 3) := rfl

private def cVertex0Q (k j : ℕ) : ℚ :=
  (k : ℚ) * seqXQ k (2 * (j : ℤ) - 1) + ((k : ℚ) + 1) * seqXQ k (2 * (j : ℤ) + 1) +
  ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ) - 1) + ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ)) +
  ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ) - 2) + (k : ℚ) * seqZQ k (2 * (j : ℤ) - 1) +
  (k : ℚ) * seqZQ k (2 * (j : ℤ)) + ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ) + 1)

private def cVertex1Q (k j : ℕ) : ℚ :=
  ((k : ℚ) + 1) * seqXQ k (2 * (j : ℤ)) + (k : ℚ) * seqXQ k (2 * (j : ℤ) + 2) +
  ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ)) + ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ) + 1) +
  ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ)) + (k : ℚ) * seqZQ k (2 * (j : ℤ) + 1) +
  (k : ℚ) * seqZQ k (2 * (j : ℤ) + 2) + ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ) + 3)

private def cEdge0Q (k j : ℕ) : ℚ :=
  ((k : ℚ) + 1) * seqXQ k (2 * (j : ℤ)) + ((k : ℚ) + 1) * seqXQ k (2 * (j : ℤ) + 1) +
  ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ)) + ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ)) +
  ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ) + 1)

private def cEdge1Q (k j : ℕ) : ℚ :=
  (k : ℚ) * seqXQ k (2 * (j : ℤ) + 1) + (k : ℚ) * seqXQ k (2 * (j : ℤ) + 2) +
  ((k : ℚ) + 1) * seqYQ k (2 * (j : ℤ) + 1) + ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ)) +
  2 * (k : ℚ) * seqZQ k (2 * (j : ℤ) + 1) + 2 * (k : ℚ) * seqZQ k (2 * (j : ℤ) + 2) +
  ((k : ℚ) + 1) * seqZQ k (2 * (j : ℤ) + 3)

private theorem cVertex0_cast_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (cVertex0 k j : ℚ) = cVertex0Q k j := by
  simp only [cVertex0, cVertex0Q, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    seqX_cast_eq k hk, seqY_cast_eq k hk, seqZ_cast_eq k hk]

private theorem cVertex1_cast_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (cVertex1 k j : ℚ) = cVertex1Q k j := by
  simp only [cVertex1, cVertex1Q, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    seqX_cast_eq k hk, seqY_cast_eq k hk, seqZ_cast_eq k hk]

private theorem cEdge0_cast_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (cEdge0 k j : ℚ) = cEdge0Q k j := by
  simp only [cEdge0, cEdge0Q, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    seqX_cast_eq k hk, seqY_cast_eq k hk, seqZ_cast_eq k hk]

private theorem cEdge1_cast_eq {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (cEdge1 k j : ℚ) = cEdge1Q k j := by
  simp only [cEdge1, cEdge1Q, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    seqX_cast_eq k hk, seqY_cast_eq k hk, seqZ_cast_eq k hk]

private theorem cVertex0Q_symm {k j : ℕ} (hj : j ≤ k) : cVertex0Q k j = cVertex1Q k (k - j) := by
  simp only [cVertex0Q, cVertex1Q]
  set m : ℤ := ((k - j : ℕ) : ℤ)
  rw [seqXQ_refl (2 * m) (2 * (j : ℤ) + 1) (by omega),
    seqXQ_refl (2 * m + 2) (2 * (j : ℤ) - 1) (by omega),
    seqYQ_refl (2 * m) (2 * (j : ℤ)) (by omega),
    seqYQ_refl (2 * m + 1) (2 * (j : ℤ) - 1) (by omega),
    seqZQ_refl (2 * m) (2 * (j : ℤ) + 1) (by omega),
    seqZQ_refl (2 * m + 1) (2 * (j : ℤ)) (by omega),
    seqZQ_refl (2 * m + 2) (2 * (j : ℤ) - 1) (by omega),
    seqZQ_refl (2 * m + 3) (2 * (j : ℤ) - 2) (by omega)]; ring

private theorem cEdge0Q_symm {k j : ℕ} (hj : j ≤ k) : cEdge0Q k (k - j) = cEdge0Q k j := by
  simp only [cEdge0Q]
  set m : ℤ := ((k - j : ℕ) : ℤ)
  rw [seqXQ_refl (2 * m) (2 * (j : ℤ) + 1) (by omega),
    seqXQ_refl (2 * m + 1) (2 * (j : ℤ)) (by omega),
    seqYQ_refl (2 * m) (2 * (j : ℤ)) (by omega),
    seqZQ_refl (2 * m) (2 * (j : ℤ) + 1) (by omega),
    seqZQ_refl (2 * m + 1) (2 * (j : ℤ)) (by omega)]; ring

private theorem cEdge1Q_symm {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k - 1) :
    cEdge1Q k (k - 1 - j) = cEdge1Q k j := by
  simp only [cEdge1Q]
  set m : ℤ := ((k - 1 - j : ℕ) : ℤ)
  rw [seqXQ_refl (2 * m + 1) (2 * (j : ℤ) + 2) (by omega),
    seqXQ_refl (2 * m + 2) (2 * (j : ℤ) + 1) (by omega),
    seqYQ_refl (2 * m + 1) (2 * (j : ℤ) + 1) (by omega),
    seqZQ_refl (2 * m) (2 * (j : ℤ) + 3) (by omega),
    seqZQ_refl (2 * m + 1) (2 * (j : ℤ) + 2) (by omega),
    seqZQ_refl (2 * m + 2) (2 * (j : ℤ) + 1) (by omega),
    seqZQ_refl (2 * m + 3) (2 * (j : ℤ)) (by omega)]; ring

private theorem cVertex0Q_half {k j : ℕ} (hk : 4 ≤ k) (hj : 2 * j ≤ k) :
    cVertex0Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  simp only [cVertex0Q]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (2 * ((0 : ℕ) : ℤ) + 1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      show (2 * ((0 : ℕ) : ℤ) - 1 : ℤ) = -1 by ring, show (2 * ((0 : ℕ) : ℤ) - 2 : ℤ) = -2 by ring,
      show (2 * ((0 : ℕ) : ℤ) : ℤ) = ((0 : ℕ) : ℤ) by rfl, seqXQ_of_neg k (-1) (by omega),
      seqYQ_of_neg k (-1) (by omega), seqZQ_of_neg k (-2) (by omega),
      seqZQ_of_neg k (-1) (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
      show ((0 : ℕ) : ℤ) = 0 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, seqZQ_zero, seqZQ_one]
    by_cases hodd : k % 2 = 1
    · have hk5 : 5 ≤ k := by omega
      rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, seqXHalfQ_odd_4i1 hk5 hodd (by omega),
        seqYHalfQ_odd_zero hk5 hodd]; push_cast; ring
    · have hev : k % 2 = 0 := by omega
      rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, seqXHalfQ_even_4i1 hk hev (by omega),
        seqYHalfQ_even_zero hk hev]; push_cast; ring
  by_cases hodd : k % 2 = 1
  · have hk5 : 5 ≤ k := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2; have hi1 : 1 ≤ i := by omega
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 1 = ((4 * (i - 1) + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 2 = ((4 * (i - 1) + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqXHalfQ_odd_4i3 hk5 hodd (by omega), seqXHalfQ_odd_4i1 hk5 hodd (by omega),
        seqYHalfQ_odd_4i3 hk5 hodd, seqYHalfQ_odd_4i hk5 hodd hi1 (by omega),
        seqZHalfQ_odd_4i2 hk5 hodd, seqZHalfQ_odd_4i3 hk5 hodd (by omega),
        seqZHalfQ_odd_4i hk5 hodd (by omega), seqZHalfQ_odd_4i1 hk5 hodd,
        show ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 by push_cast [Nat.cast_sub hi1]; ring]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 2 = ((4 * i : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega)]
      by_cases hkm1 : k % 4 = 3 ∧ 4 * i + 2 = k - 1
      · have hk7 : 7 ≤ k := by omega
        rw [seqXHalfQ_odd_4i1 hk5 hodd (by omega), seqZHalfQ_odd_4i hk5 hodd (by omega),
          seqZHalfQ_odd_4i1 hk5 hodd, seqZHalfQ_odd_4i2 hk5 hodd,
          show 4 * i + 1 = k - 2 by omega, show 4 * i + 2 = k - 1 by omega,
          show 4 * i + 3 = k by omega, seqXHalfQ_odd3_k hk7 hkm1.1,
          seqYHalfQ_odd3_km2 hk7 hkm1.1, seqYHalfQ_odd3_km1 hk7 hkm1.1,
          seqZHalfQ_odd3_k hk7 hkm1.1, show k = 4 * i + 3 by omega]; push_cast; ring
      · rw [seqXHalfQ_odd_4i1 hk5 hodd (by omega), seqXHalfQ_odd_4i3 hk5 hodd (by omega),
          seqYHalfQ_odd_4i1 hk5 hodd (by omega), seqYHalfQ_odd_4i2 hk5 hodd (by omega),
          seqZHalfQ_odd_4i hk5 hodd (by omega), seqZHalfQ_odd_4i1 hk5 hodd,
          seqZHalfQ_odd_4i2 hk5 hodd, seqZHalfQ_odd_4i3 hk5 hodd (by omega)]; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2; have hi1 : 1 ≤ i := by omega
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 1 = ((4 * (i - 1) + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 2 = ((4 * (i - 1) + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_even_4i1_le_succ hk hev (by omega), seqXHalfQ_even_4i3 hk hev,
        seqYHalfQ_even_4i3 hk hev, seqZHalfQ_even_4i2 hk hev (by omega), seqZHalfQ_even_4i3 hk hev,
        seqZHalfQ_even_4i hk hev,
        show ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 by push_cast [Nat.cast_sub hi1]; ring]
      by_cases hk0 : k % 4 = 0 ∧ 4 * i = k
      · have hxk : seqXHalfQ k k = (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) + (i : ℚ)) := by
          conv_lhs => arg 2; rw [← hk0.2]
          exact seqXHalfQ_even_4i hk hev hi1 (by omega)
        have hyk : seqYHalfQ k (4 * i) = ((k : ℚ) + 2) * (k : ℚ) / 2 := by
          rw [hk0.2]; exact seqYHalfQ_even0_k hk0.1
        rw [show ((4 * i + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqXQ_succ hk1, hxk, hyk,
          show k = 4 * i by omega]; push_cast; ring
      · by_cases hk2 : k % 4 = 2 ∧ 4 * i = k - 2
        · have hk6 : 6 ≤ k := by omega
          rw [seqXQ_nat_le hk1 (by omega), show 4 * i + 1 = k - 1 by omega,
            show 4 * i = k - 2 by omega, seqXHalfQ_even2_km1 hk6 hk2.1,
            seqYHalfQ_even2_km2 hk6 hk2.1, show k = 4 * i + 2 by omega]; push_cast; ring
        · rw [seqXQ_nat_le hk1 (by omega), seqXHalfQ_even_4i1 hk hev (by omega),
            seqYHalfQ_even_4i hk hev hi1 (by omega)]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) - 2 = ((4 * i : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZHalfQ_even_4i hk hev, seqZHalfQ_even_4i1 hk hev]
      by_cases hk2 : k % 4 = 2 ∧ 4 * i + 2 = k
      · have hk6 : 6 ≤ k := by omega
        rw [show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqXQ_succ hk1, seqZQ_succ hk1,
          seqYHalfQ_even_4i2 hk hev, show 4 * i + 1 = k - 1 by omega, show 4 * i + 2 = k by omega,
          seqXHalfQ_even2_km1 hk6 hk2.1, seqXHalfQ_even2_k hk6 hk2.1,
          seqYHalfQ_even2_km1 hk6 hk2.1, seqZHalfQ_even2_k hk6 hk2.1]; ring
      · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
          seqXHalfQ_even_4i1 hk hev (by omega), seqXHalfQ_even_4i3 hk hev,
          seqYHalfQ_even_4i1 hk hev (by omega), seqYHalfQ_even_4i2 hk hev,
          seqZHalfQ_even_4i2 hk hev (by omega), seqZHalfQ_even_4i3 hk hev]; ring

private theorem cVertex1Q_half {k j : ℕ} (hk : 4 ≤ k) (hj : 2 * j + 1 ≤ k) :
    cVertex1Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  simp only [cVertex1Q]
  by_cases hodd : k % 2 = 1
  · have hk5 : 5 ≤ k := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * i + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZHalfQ_odd_4i hk5 hodd (by omega), seqZHalfQ_odd_4i1 hk5 hodd]
      by_cases hi0 : i = 0
      · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
          seqXHalfQ_odd_4i2 hk5 hodd (by omega), seqYHalfQ_odd_4i1 hk5 hodd (by omega),
          seqZHalfQ_odd_4i2 hk5 hodd, seqZHalfQ_odd_4i3 hk5 hodd (by omega), hi0,
          show 4 * 0 = 0 by rfl, seqXHalfQ_zero, seqYHalfQ_odd_zero hk5 hodd]; push_cast; ring
      · have hi1 : 1 ≤ i := by omega
        rw [seqXHalfQ_odd_4i hk5 hodd hi1 (by omega), seqYHalfQ_odd_4i hk5 hodd hi1 (by omega)]
        by_cases hk1m : k % 4 = 1 ∧ 4 * i + 1 = k
        · rw [show ((4 * i + 2 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
            show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
            seqXQ_succ hk1, seqZQ_succ hk1, seqZQ_add_two hk1,
            show k - 1 = 4 * i by omega, seqZHalfQ_odd_4i hk5 hodd (by omega)]
          have hxk : seqXHalfQ k k = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + (k : ℚ) - (i : ℚ)) := by
            conv_lhs => arg 2; rw [← hk1m.2]
            exact seqXHalfQ_odd_4i1 hk5 hodd (by omega)
          have hzk : seqZHalfQ k k = 0 := by
            conv_lhs => arg 2; rw [← hk1m.2]
            exact seqZHalfQ_odd_4i1 hk5 hodd
          rw [hxk, hzk, show 4 * i + 1 = k by omega, seqYHalfQ_odd1_k hk5 hk1m.1,
            show k = 4 * i + 1 by omega]; push_cast; ring
        · by_cases hk3 : k % 4 = 3 ∧ 4 * i + 1 = k - 2
          · have hk7 : 7 ≤ k := by omega
            rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
              seqZQ_nat_le hk1 (by omega), seqZHalfQ_odd_4i2 hk5 hodd,
              show 4 * i + 2 = k - 1 by omega, show 4 * i + 1 = k - 2 by omega,
              show 4 * i + 3 = k by omega, seqXHalfQ_odd3_km1 hk7 hk3.1,
              seqYHalfQ_odd3_km2 hk7 hk3.1, seqZHalfQ_odd3_k hk7 hk3.1,
              show k = 4 * i + 3 by omega]; push_cast; ring
          · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
              seqZQ_nat_le hk1 (by omega), seqXHalfQ_odd_4i2 hk5 hodd (by omega),
              seqYHalfQ_odd_4i1 hk5 hodd (by omega), seqZHalfQ_odd_4i2 hk5 hodd,
              seqZHalfQ_odd_4i3 hk5 hodd (by omega)]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * (i + 1) + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * (i + 1) : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqYHalfQ_odd_4i3 hk5 hodd, seqZHalfQ_odd_4i2 hk5 hodd]
      by_cases hk3 : k % 4 = 3 ∧ 4 * i + 3 = k
      · have hk7 : 7 ≤ k := by omega
        rw [show ((4 * (i + 1) : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
          show ((4 * (i + 1) + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
          seqXQ_succ hk1, seqZQ_succ hk1, seqZQ_add_two hk1,
          show 4 * i + 2 = k - 1 by omega, show 4 * i + 3 = k by omega,
          seqXHalfQ_odd3_km1 hk7 hk3.1, seqXHalfQ_odd3_k hk7 hk3.1, seqYHalfQ_odd3_km1 hk7 hk3.1,
          seqZHalfQ_odd3_k hk7 hk3.1, show k - 1 = 4 * i + 2 by omega,
          seqZHalfQ_odd_4i2 hk5 hodd]; ring
      · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
          seqXHalfQ_odd_4i2 hk5 hodd (by omega), seqXHalfQ_odd_4i hk5 hodd (by omega) (by omega),
          seqYHalfQ_odd_4i2 hk5 hodd (by omega), seqZHalfQ_odd_4i3 hk5 hodd (by omega),
          seqZHalfQ_odd_4i hk5 hodd (by omega), seqZHalfQ_odd_4i1 hk5 hodd]; push_cast; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * i + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZHalfQ_even_4i hk hev, seqZHalfQ_even_4i1 hk hev]
      by_cases hi0 : i = 0
      · rw [seqZQ_nat_le hk1 (by omega), seqXHalfQ_even_4i2 hk hev (by omega),
          seqYHalfQ_even_4i1 hk hev (by omega), seqZHalfQ_even_4i2 hk hev (by omega),
          seqZHalfQ_even_4i3 hk hev, hi0, show 4 * 0 = 0 by rfl, seqXHalfQ_zero,
          seqYHalfQ_even_zero hk hev]; push_cast; ring
      · have hi1 : 1 ≤ i := by omega
        by_cases hk2 : k % 4 = 2 ∧ 4 * i + 1 = k - 1
        · have hk6 : 6 ≤ k := by omega
          rw [show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqZQ_succ hk1,
            seqXHalfQ_even_4i hk hev hi1 (by omega), show 4 * i + 2 = k by omega,
            show 4 * i + 1 = k - 1 by omega, show 4 * i = k - 2 by omega,
            seqXHalfQ_even2_k hk6 hk2.1, seqYHalfQ_even2_km2 hk6 hk2.1,
            seqYHalfQ_even2_km1 hk6 hk2.1, seqZHalfQ_even2_k hk6 hk2.1,
            show k = 4 * i + 2 by omega]; push_cast; ring
        · rw [seqZQ_nat_le hk1 (by omega), seqXHalfQ_even_4i hk hev hi1 (by omega),
            seqXHalfQ_even_4i2 hk hev (by omega), seqYHalfQ_even_4i hk hev hi1 (by omega),
            seqYHalfQ_even_4i1 hk hev (by omega), seqZHalfQ_even_4i2 hk hev (by omega),
            seqZHalfQ_even_4i3 hk hev]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * (i + 1) + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * (i + 1) : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_even_4i1_le_succ hk hev (by omega),
        seqXHalfQ_even_4i2 hk hev (by omega), seqXHalfQ_even_4i hk hev (by omega) (by omega),
        seqYHalfQ_even_4i2 hk hev, seqYHalfQ_even_4i3 hk hev, seqZHalfQ_even_4i2 hk hev (by omega),
        seqZHalfQ_even_4i3 hk hev, seqZHalfQ_even_4i hk hev]; push_cast; ring

private theorem cVertex0Q_covered {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    cVertex0Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  by_cases h1 : k = 1
  · subst h1; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      norm_num [cVertex0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      norm_num [cVertex0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [cVertex0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  have hk4 : 4 ≤ k := by omega
  by_cases hhalf : 2 * j ≤ k
  · exact cVertex0Q_half hk4 hhalf
  · rw [cVertex0Q_symm hj]; exact cVertex1Q_half hk4 (by omega)

private theorem cVertex1Q_covered {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    cVertex1Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  have h := cVertex0Q_symm (by omega : k - j ≤ k)
  rw [show k - (k - j) = j by omega] at h; rw [← h]; exact cVertex0Q_covered hk (by omega)

/-- Uniform vertex-covering identity at even-indexed vertices `v_{2j}` (`0 ≤ j ≤ k`). -/
theorem vertexCovered_even (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    cVertex0 k j = k * (k + 1) ^ 2 * (2 * k + 1) := by
  exact_mod_cast (cVertex0_cast_eq hk j).trans (cVertex0Q_covered hk hj)

/-- Uniform vertex-covering identity at odd-indexed vertices `v_{2j+1}` (`0 ≤ j ≤ k`). -/
theorem vertexCovered_odd (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    cVertex1 k j = k * (k + 1) ^ 2 * (2 * k + 1) := by
  exact_mod_cast (cVertex1_cast_eq hk j).trans (cVertex1Q_covered hk hj)

private theorem cEdge0Q_half {k j : ℕ} (hk : 4 ≤ k) (hj : 2 * j ≤ k) :
    cEdge0Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  simp only [cEdge0Q]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (2 * ((0 : ℕ) : ℤ) + 1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      show (2 * ((0 : ℕ) : ℤ) : ℤ) = ((0 : ℕ) : ℤ) by rfl, seqXQ_nat_le hk1 (by omega),
      seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
      show ((0 : ℕ) : ℤ) = 0 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl,
      seqZQ_zero, seqZQ_one, seqXHalfQ_zero]
    by_cases hodd : k % 2 = 1
    · have hk5 : 5 ≤ k := by omega
      rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, seqXHalfQ_odd_4i1 hk5 hodd (by omega),
        seqYHalfQ_odd_zero hk5 hodd]; push_cast; ring
    · have hev : k % 2 = 0 := by omega
      rw [show (1 : ℕ) = 4 * 0 + 1 by rfl, seqXHalfQ_even_4i1 hk hev (by omega),
        seqYHalfQ_even_zero hk hev]; push_cast; ring
  by_cases hodd : k % 2 = 1
  · have hk5 : 5 ≤ k := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2; have hi1 : 1 ≤ i := by omega
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqXHalfQ_odd_4i hk5 hodd hi1 (by omega), seqXHalfQ_odd_4i1 hk5 hodd (by omega),
        seqYHalfQ_odd_4i hk5 hodd hi1 (by omega), seqZHalfQ_odd_4i hk5 hodd (by omega),
        seqZHalfQ_odd_4i1 hk5 hodd]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)),
        seqXQ_nat_le hk1 (by omega), seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZHalfQ_odd_4i2 hk5 hodd]
      by_cases hkm1 : k % 4 = 3 ∧ 4 * i + 2 = k - 1
      · have hk7 : 7 ≤ k := by omega
        rw [show 4 * i + 2 = k - 1 by omega, show 4 * i + 3 = k by omega,
          seqXHalfQ_odd3_km1 hk7 hkm1.1, seqXHalfQ_odd3_k hk7 hkm1.1,
          seqYHalfQ_odd3_km1 hk7 hkm1.1, seqZHalfQ_odd3_k hk7 hkm1.1]; ring
      · rw [seqXHalfQ_odd_4i2 hk5 hodd (by omega), seqXHalfQ_odd_4i3 hk5 hodd (by omega),
          seqYHalfQ_odd_4i2 hk5 hodd (by omega), seqZHalfQ_odd_4i3 hk5 hodd (by omega)]; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2; have hi1 : 1 ≤ i := by omega
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZHalfQ_even_4i hk hev,
        seqZQ_even_4i1_le_succ hk hev (by omega)]
      by_cases hk0 : k % 4 = 0 ∧ 4 * i = k
      · have hxk : seqXHalfQ k k = (k : ℚ) * ((k : ℚ) ^ 2 + (k : ℚ) + (i : ℚ)) := by
          conv_lhs => arg 2; rw [← hk0.2]
          exact seqXHalfQ_even_4i hk hev hi1 (by omega)
        have hyk : seqYHalfQ k (4 * i) = ((k : ℚ) + 2) * (k : ℚ) / 2 := by
          rw [hk0.2]; exact seqYHalfQ_even0_k hk0.1
        rw [show ((4 * i + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqXQ_succ hk1,
          seqXHalfQ_even_4i hk hev hi1 (by omega), hxk, hyk, show k = 4 * i by omega]
        push_cast; ring
      · by_cases hk2 : k % 4 = 2 ∧ 4 * i = k - 2
        · have hk6 : 6 ≤ k := by omega
          rw [seqXQ_nat_le hk1 (by omega), seqXHalfQ_even_4i hk hev hi1 (by omega),
            show 4 * i + 1 = k - 1 by omega, show 4 * i = k - 2 by omega,
            seqXHalfQ_even2_km1 hk6 hk2.1, seqYHalfQ_even2_km2 hk6 hk2.1,
            show k = 4 * i + 2 by omega]; push_cast; ring
        · rw [seqXQ_nat_le hk1 (by omega), seqXHalfQ_even_4i hk hev hi1 (by omega),
            seqXHalfQ_even_4i1 hk hev (by omega), seqYHalfQ_even_4i hk hev hi1 (by omega)]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqYHalfQ_even_4i2 hk hev]
      by_cases hk2 : k % 4 = 2 ∧ 4 * i + 2 = k
      · have hk6 : 6 ≤ k := by omega
        rw [show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqXQ_succ hk1, seqZQ_succ hk1,
          show 4 * i + 2 = k by omega, seqXHalfQ_even2_k hk6 hk2.1, seqZHalfQ_even2_k hk6 hk2.1]
        ring
      · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
          seqXHalfQ_even_4i2 hk hev (by omega), seqXHalfQ_even_4i3 hk hev,
          seqZHalfQ_even_4i2 hk hev (by omega), seqZHalfQ_even_4i3 hk hev]; ring

private theorem cEdge1Q_half {k j : ℕ} (hk : 4 ≤ k) (hj : 2 * j + 1 ≤ k) :
    cEdge1Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  have hk1 : 1 ≤ k := by omega
  simp only [cEdge1Q]
  by_cases hodd : k % 2 = 1
  · have hk5 : 5 ≤ k := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * i + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqXHalfQ_odd_4i1 hk5 hodd (by omega), seqZHalfQ_odd_4i hk5 hodd (by omega),
        seqZHalfQ_odd_4i1 hk5 hodd]
      by_cases hk1m : k % 4 = 1 ∧ 4 * i + 1 = k
      · rw [show ((4 * i + 2 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
          show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, seqXQ_succ hk1, seqZQ_succ hk1,
          seqZQ_add_two hk1, show k - 1 = 4 * i by omega, seqZHalfQ_odd_4i hk5 hodd (by omega)]
        have hxk : seqXHalfQ k k = ((k : ℚ) + 1) * ((k : ℚ) ^ 2 + (k : ℚ) - (i : ℚ)) := by
          conv_lhs => arg 2; rw [← hk1m.2]
          exact seqXHalfQ_odd_4i1 hk5 hodd (by omega)
        have hzk : seqZHalfQ k k = 0 := by
          conv_lhs => arg 2; rw [← hk1m.2]
          exact seqZHalfQ_odd_4i1 hk5 hodd
        rw [hxk, hzk, show 4 * i + 1 = k by omega, seqYHalfQ_odd1_k hk5 hk1m.1,
          show k = 4 * i + 1 by omega]; push_cast; ring
      · by_cases hk3 : k % 4 = 3 ∧ 4 * i + 1 = k - 2
        · have hk7 : 7 ≤ k := by omega
          rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
            seqZHalfQ_odd_4i2 hk5 hodd, show 4 * i + 2 = k - 1 by omega,
            show 4 * i + 1 = k - 2 by omega, show 4 * i + 3 = k by omega,
            seqXHalfQ_odd3_km1 hk7 hk3.1, seqYHalfQ_odd3_km2 hk7 hk3.1,
            seqZHalfQ_odd3_k hk7 hk3.1, show k = 4 * i + 3 by omega]; push_cast; ring
        · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
            seqXHalfQ_odd_4i2 hk5 hodd (by omega), seqYHalfQ_odd_4i1 hk5 hodd (by omega),
            seqZHalfQ_odd_4i2 hk5 hodd, seqZHalfQ_odd_4i3 hk5 hodd (by omega)]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * (i + 1) + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * (i + 1) : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqYHalfQ_odd_4i3 hk5 hodd, seqZHalfQ_odd_4i2 hk5 hodd]
      by_cases hk3 : k % 4 = 3 ∧ 4 * i + 3 = k
      · have hk7 : 7 ≤ k := by omega
        rw [show ((4 * (i + 1) : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
          show ((4 * (i + 1) + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by omega, seqXQ_succ hk1, seqZQ_succ hk1,
          seqZQ_add_two hk1, show 4 * i + 3 = k by omega, seqXHalfQ_odd3_k hk7 hk3.1,
          seqZHalfQ_odd3_k hk7 hk3.1, show k - 1 = 4 * i + 2 by omega, seqZHalfQ_odd_4i2 hk5 hodd]
        ring
      · rw [seqXQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
          seqXHalfQ_odd_4i3 hk5 hodd (by omega), seqXHalfQ_odd_4i hk5 hodd (by omega) (by omega),
          seqZHalfQ_odd_4i3 hk5 hodd (by omega), seqZHalfQ_odd_4i hk5 hodd (by omega),
          seqZHalfQ_odd_4i1 hk5 hodd]; push_cast; ring
  · have hev : k % 2 = 0 := by omega
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hj2 | hj2
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * i + 2 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega), seqZHalfQ_even_4i hk hev,
        seqZHalfQ_even_4i1 hk hev]
      by_cases hk2 : k % 4 = 2 ∧ 4 * i + 1 = k - 1
      · have hk6 : 6 ≤ k := by omega
        rw [show ((4 * i + 3 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, seqZQ_succ hk1,
          show 4 * i + 2 = k by omega, show 4 * i + 1 = k - 1 by omega,
          seqXHalfQ_even2_km1 hk6 hk2.1, seqXHalfQ_even2_k hk6 hk2.1,
          seqYHalfQ_even2_km1 hk6 hk2.1, seqZHalfQ_even2_k hk6 hk2.1]; ring
      · rw [seqZQ_nat_le hk1 (by omega), seqXHalfQ_even_4i1 hk hev (by omega),
          seqXHalfQ_even_4i2 hk hev (by omega), seqYHalfQ_even_4i1 hk hev (by omega),
          seqZHalfQ_even_4i2 hk hev (by omega), seqZHalfQ_even_4i3 hk hev]; ring
    · set i := j / 2
      rw [(by omega : 2 * (j : ℤ) + 3 = ((4 * (i + 1) + 1 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 2 = ((4 * (i + 1) : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) + 1 = ((4 * i + 3 : ℕ) : ℤ)),
        (by omega : 2 * (j : ℤ) = ((4 * i + 2 : ℕ) : ℤ)), seqXQ_nat_le hk1 (by omega),
        seqXQ_nat_le hk1 (by omega), seqYQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_nat_le hk1 (by omega), seqZQ_nat_le hk1 (by omega),
        seqZQ_even_4i1_le_succ hk hev (by omega), seqXHalfQ_even_4i3 hk hev,
        seqXHalfQ_even_4i hk hev (by omega) (by omega), seqYHalfQ_even_4i3 hk hev,
        seqZHalfQ_even_4i2 hk hev (by omega), seqZHalfQ_even_4i3 hk hev, seqZHalfQ_even_4i hk hev]
      push_cast; ring

private theorem cEdge0Q_covered {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    cEdge0Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  by_cases h1 : k = 1
  · subst h1; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      norm_num [cEdge0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      norm_num [cEdge0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [cEdge0Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  have hk4 : 4 ≤ k := by omega
  by_cases hhalf : 2 * j ≤ k
  · exact cEdge0Q_half hk4 hhalf
  · rw [← cEdge0Q_symm hj]; exact cEdge0Q_half hk4 (by omega)

private theorem cEdge1Q_covered {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k - 1) :
    cEdge1Q k j = (k : ℚ) * ((k : ℚ) + 1) ^ 2 * (2 * (k : ℚ) + 1) := by
  by_cases h1 : k = 1
  · subst h1; obtain rfl : j = 0 := by omega
    norm_num [cEdge1Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h2 : k = 2
  · subst h2; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      norm_num [cEdge1Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  by_cases h3 : k = 3
  · subst h3; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      norm_num [cEdge1Q, seqXQ, seqYQ, seqZQ, seqXHalfQ, seqYHalfQ, seqZHalfQ]
  have hk4 : 4 ≤ k := by omega
  by_cases hhalf : 2 * j + 1 ≤ k
  · exact cEdge1Q_half hk4 hhalf
  · rw [← cEdge1Q_symm hk hj]; exact cEdge1Q_half hk4 (by omega)

/-- Uniform edge-covering identity on even-to-odd edges `v_{2j} v_{2j+1}` (`0 ≤ j ≤ k`). -/
theorem edgeCovered_even (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k) :
    cEdge0 k j = k * (k + 1) ^ 2 * (2 * k + 1) := by
  exact_mod_cast (cEdge0_cast_eq hk j).trans (cEdge0Q_covered hk hj)

/-- Uniform edge-covering identity on odd-to-even edges `v_{2j+1} v_{2j+2}` (`0 ≤ j ≤ k - 1`). -/
theorem edgeCovered_odd (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k - 1) :
    cEdge1 k j = k * (k + 1) ^ 2 * (2 * k + 1) := by
  exact_mod_cast (cEdge1_cast_eq hk j).trans (cEdge1Q_covered hk hj)

end Papers.arxiv_2505_03903
