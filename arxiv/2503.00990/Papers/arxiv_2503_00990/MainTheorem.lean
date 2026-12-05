module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.LowerBound
public import Papers.arxiv_2503_00990.UpperBound
public import Mathlib.Data.Rat.Defs

/-!
# Main Theorems: Recurrence and Closed Formula for `M_q(n)`

This module completes the formalization of Fengxing Zhu, *Maximum Percolation Time on the q-ary
Hypercube* (`arXiv:2503.00990`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), combining the lower and upper bounds from `LowerBound` and `UpperBound`:

1. **Dimension-`2` base case and `max`-recurrences**: `M_q(2) = 3` for `3 ≤ q`, and for `3 ≤ n`
   the `max`-recurrences `M_3(n) = max (M_3(n - 2) + n + 1) (M_3(n - 3) + 2n - 1)` and
   `M_q(n) = max (M_q(n - 2) + n + 1) (M_q(n - 3) + 2n)` (`4 ≤ q`).
2. **Claim 3 (`recurrence_three_of_max`, `recurrence_ge_four_of_max`)**: eliminating the `n - 2`
   branch from the `max`-recurrence for any `f : ℕ → ℕ` with `f 0 = 0`, `f 1 = 1`, `f 2 = 3`.
3. **Theorem 2 (`maxNeighborPercolationTime_uniformHammingGraph_recurrence`)**: the step-`3`
   recurrences `M_3(n) - M_3(n - 3) = 2n - 1` and `M_q(n) - M_q(n - 3) = 2n` (`4 ≤ q`) in both
   `ℕ` and `ℤ`.
4. **Theorem 1 (`maxNeighborPercolationTime_uniformHammingGraph_eq` and `_eq_rat`)**: the exact
   closed-form expressions for `M_q(n)` modulo `3` in both `ℕ` (with exact divisibility) and `ℚ`.
5. **Explicit corollaries and non-degenerate witnesses**: pairwise-disjointness and rational forms
   of `lemma:The only subsets`, plus intended-domain witnesses for `IsInternallySpanned`,
   `lemma:summary`, and small-dimension values of Theorem 1.

## Source correspondence

Corresponds to `main.tex` (Section 1, Theorem 1, lines 181--205;
Section 3, Theorem 2, lines 640--645; Claim 3 and proof of Theorem 1, lines 911--957).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2503_00990

public section

open SimpleGraph

section BaseAndMaxRecurrence

/-- Exact maximum `2`-neighbor percolation time in dimension `2` for `3 ≤ q`: `M_q(2) = 3`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_two {q : ℕ} (hq : 3 ≤ q) :
    (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 = 3 :=
  le_antisymm (maxNeighborPercolationTime_uniformHammingGraph_two_le hq)
    (le_maxNeighborPercolationTime_uniformHammingGraph_two hq)

/-- Exact `max`-recurrence for `q = 3` and `3 ≤ n`:
`M_3(n) = max (M_3(n - 2) + n + 1) (M_3(n - 3) + 2 * n - 1)`. -/
theorem maxNeighborPercolationTime_max_recurrence_three {n : ℕ} (hn : 3 ≤ n) :
    (uniformHammingGraph n 3).maxNeighborPercolationTime 2 =
      max ((uniformHammingGraph (n - 2) 3).maxNeighborPercolationTime 2 + n + 1)
        ((uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 * n - 1) :=
  le_antisymm (maxNeighborPercolationTime_upper_three hn)
    (max_le (maxNeighborPercolationTime_caseOne_lower (by omega) (by decide))
      (maxNeighborPercolationTime_caseTwo_lower_three hn (by decide)))

/-- Exact `max`-recurrence for `4 ≤ q` and `3 ≤ n`:
`M_q(n) = max (M_q(n - 2) + n + 1) (M_q(n - 3) + 2 * n)`. -/
theorem maxNeighborPercolationTime_max_recurrence_ge_four {n q : ℕ} (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (uniformHammingGraph n q).maxNeighborPercolationTime 2 =
      max ((uniformHammingGraph (n - 2) q).maxNeighborPercolationTime 2 + n + 1)
        ((uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n) :=
  le_antisymm (maxNeighborPercolationTime_upper_ge_four hn (by omega))
    (max_le (maxNeighborPercolationTime_caseOne_lower (by omega) (by omega))
      (maxNeighborPercolationTime_caseTwo_lower_ge_four hn hq))

end BaseAndMaxRecurrence

section Claim3AndTheorem2

/-- Claim 3 (`q = 3` case): any `f : ℕ → ℕ` with `f 0 = 0`, `f 1 = 1`, `f 2 = 3` satisfying
`f n = max (f (n - 2) + n + 1) (f (n - 3) + 2 * n - 1)` for all `3 ≤ n` satisfies
`f n = f (n - 3) + 2 * n - 1` for all `3 ≤ n`. -/
theorem recurrence_three_of_max (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf2 : f 2 = 3)
    (hmax : ∀ n, 3 ≤ n → f n = max (f (n - 2) + n + 1) (f (n - 3) + 2 * n - 1)) :
    ∀ n, 3 ≤ n → f n = f (n - 3) + 2 * n - 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · have h3 := hmax 3 (by decide)
      norm_num [hf0, hf1] at h3 ⊢
      exact h3
    · have h4 := hmax 4 (by decide)
      norm_num [hf1, hf2] at h4 ⊢
      exact h4
    · have h3 := hmax 3 (by decide)
      have h5 := hmax 5 (by decide)
      norm_num [hf0, hf1, hf2] at h3 h5 ⊢
      omega
    · have hm := hmax n (by omega)
      have h_prev := hmax (n - 3) (by omega)
      have h_ih := ih (n - 2) (by omega) (by omega)
      have hge1 : f (n - 5) + (n - 3) + 1 ≤ f (n - 3) := by
        rw [h_prev]; exact le_max_left _ _
      have hle : f (n - 2) + n + 1 ≤ f (n - 3) + 2 * n - 1 := by
        have hsub : n - 2 - 3 = n - 5 := by omega
        rw [hsub] at h_ih
        omega
      rw [hm, max_eq_right hle]

/-- Claim 3 (`q ≥ 4` case): any `f : ℕ → ℕ` with `f 0 = 0`, `f 1 = 1`, `f 2 = 3` satisfying
`f n = max (f (n - 2) + n + 1) (f (n - 3) + 2 * n)` for all `3 ≤ n` satisfies
`f n = f (n - 3) + 2 * n` for all `3 ≤ n`. -/
theorem recurrence_ge_four_of_max (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hf2 : f 2 = 3)
    (hmax : ∀ n, 3 ≤ n → f n = max (f (n - 2) + n + 1) (f (n - 3) + 2 * n)) :
    ∀ n, 3 ≤ n → f n = f (n - 3) + 2 * n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · have h3 := hmax 3 (by decide)
      norm_num [hf0, hf1] at h3 ⊢
      exact h3
    · have h4 := hmax 4 (by decide)
      norm_num [hf1, hf2] at h4 ⊢
      exact h4
    · have h3 := hmax 3 (by decide)
      have h5 := hmax 5 (by decide)
      norm_num [hf0, hf1, hf2] at h3 h5 ⊢
      omega
    · have hm := hmax n (by omega)
      have h_prev := hmax (n - 3) (by omega)
      have h_ih := ih (n - 2) (by omega) (by omega)
      have hge1 : f (n - 5) + (n - 3) + 1 ≤ f (n - 3) := by
        rw [h_prev]; exact le_max_left _ _
      have hle : f (n - 2) + n + 1 ≤ f (n - 3) + 2 * n := by
        have hsub : n - 2 - 3 = n - 5 := by omega
        rw [hsub] at h_ih
        omega
      rw [hm, max_eq_right hle]

/-- Step-`3` recurrence for `q = 3` and `3 ≤ n` in `ℕ`:
`M_3(n) = M_3(n - 3) + 2 * n - 1`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_three_step {n : ℕ} (hn : 3 ≤ n) :
    (uniformHammingGraph n 3).maxNeighborPercolationTime 2 =
      (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 * n - 1 :=
  recurrence_three_of_max
    (fun m ↦ (uniformHammingGraph m 3).maxNeighborPercolationTime 2)
    (maxNeighborPercolationTime_uniformHammingGraph_zero 3)
    (maxNeighborPercolationTime_uniformHammingGraph_one (by decide))
    (maxNeighborPercolationTime_uniformHammingGraph_two (by decide))
    (fun _ hm ↦ maxNeighborPercolationTime_max_recurrence_three hm) n hn

/-- Integer difference form of the step-`3` recurrence for `q = 3` and `3 ≤ n`:
`(M_3(n) : ℤ) - M_3(n - 3) = 2 * n - 1`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_three_sub {n : ℕ} (hn : 3 ≤ n) :
    ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℤ) -
        (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 =
      2 * n - 1 := by
  have h := maxNeighborPercolationTime_uniformHammingGraph_three_step hn
  omega

/-- Step-`3` recurrence for `4 ≤ q` and `3 ≤ n` in `ℕ`:
`M_q(n) = M_q(n - 3) + 2 * n`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_ge_four_step {n q : ℕ}
    (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (uniformHammingGraph n q).maxNeighborPercolationTime 2 =
      (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n :=
  recurrence_ge_four_of_max
    (fun m ↦ (uniformHammingGraph m q).maxNeighborPercolationTime 2)
    (maxNeighborPercolationTime_uniformHammingGraph_zero q)
    (maxNeighborPercolationTime_uniformHammingGraph_one (by omega))
    (maxNeighborPercolationTime_uniformHammingGraph_two (by omega))
    (fun _ hm ↦ maxNeighborPercolationTime_max_recurrence_ge_four hm hq) n hn

/-- Integer difference form of the step-`3` recurrence for `4 ≤ q` and `3 ≤ n`:
`(M_q(n) : ℤ) - M_q(n - 3) = 2 * n`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_ge_four_sub {n q : ℕ}
    (hn : 3 ≤ n) (hq : 4 ≤ q) :
    ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℤ) -
        (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 =
      2 * n := by
  have h := maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq
  omega

/-- Theorem 2 (`ℕ` step form): for `3 ≤ q`, `M_q(0) = 0`, `M_q(1) = 1`, `M_q(2) = 3`, and for
all `3 ≤ n`, `M_3(n) = M_3(n - 3) + 2 * n - 1` while `M_q(n) = M_q(n - 3) + 2 * n` (`4 ≤ q`). -/
theorem maxNeighborPercolationTime_uniformHammingGraph_recurrence :
    (∀ q, 3 ≤ q →
      (uniformHammingGraph 0 q).maxNeighborPercolationTime 2 = 0 ∧
      (uniformHammingGraph 1 q).maxNeighborPercolationTime 2 = 1 ∧
      (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 = 3) ∧
    (∀ n, 3 ≤ n →
      (uniformHammingGraph n 3).maxNeighborPercolationTime 2 =
        (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 + 2 * n - 1) ∧
    (∀ q, 4 ≤ q → ∀ n, 3 ≤ n →
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 =
        (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 + 2 * n) :=
  ⟨fun q hq ↦
      ⟨maxNeighborPercolationTime_uniformHammingGraph_zero q,
       maxNeighborPercolationTime_uniformHammingGraph_one hq,
       maxNeighborPercolationTime_uniformHammingGraph_two hq⟩,
   fun _ hn ↦ maxNeighborPercolationTime_uniformHammingGraph_three_step hn,
   fun _ hq _ hn ↦ maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq⟩

/-- Theorem 2 (`ℤ` difference form): for `3 ≤ q`, `M_q(0) = 0`, `M_q(1) = 1`, `M_q(2) = 3`, and
for all `3 ≤ n`, `(M_3(n) : ℤ) - M_3(n - 3) = 2 * n - 1` while
`(M_q(n) : ℤ) - M_q(n - 3) = 2 * n` (`4 ≤ q`). -/
theorem maxNeighborPercolationTime_uniformHammingGraph_recurrence_sub :
    (∀ q, 3 ≤ q →
      (uniformHammingGraph 0 q).maxNeighborPercolationTime 2 = 0 ∧
      (uniformHammingGraph 1 q).maxNeighborPercolationTime 2 = 1 ∧
      (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 = 3) ∧
    (∀ n, 3 ≤ n →
      ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℤ) -
          (uniformHammingGraph (n - 3) 3).maxNeighborPercolationTime 2 =
        2 * n - 1) ∧
    (∀ q, 4 ≤ q → ∀ n, 3 ≤ n →
      ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℤ) -
          (uniformHammingGraph (n - 3) q).maxNeighborPercolationTime 2 =
        2 * n) :=
  ⟨fun q hq ↦
      ⟨maxNeighborPercolationTime_uniformHammingGraph_zero q,
       maxNeighborPercolationTime_uniformHammingGraph_one hq,
       maxNeighborPercolationTime_uniformHammingGraph_two hq⟩,
   fun _ hn ↦ maxNeighborPercolationTime_uniformHammingGraph_three_sub hn,
   fun _ hq _ hn ↦ maxNeighborPercolationTime_uniformHammingGraph_ge_four_sub hn hq⟩

end Claim3AndTheorem2

section Theorem1

private lemma three_mul_maxNeighborPercolationTime_three {n : ℕ} (hn : 3 ≤ n) :
    3 * (uniformHammingGraph n 3).maxNeighborPercolationTime 2 =
      if n % 3 = 2 then n ^ 2 + 2 * n + 1 else n ^ 2 + 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · have h := maxNeighborPercolationTime_uniformHammingGraph_three_step hn
      rw [maxNeighborPercolationTime_uniformHammingGraph_zero] at h
      rw [h]; decide
    · have h := maxNeighborPercolationTime_uniformHammingGraph_three_step hn
      rw [maxNeighborPercolationTime_uniformHammingGraph_one (by decide)] at h
      rw [h]; decide
    · have h := maxNeighborPercolationTime_uniformHammingGraph_three_step hn
      rw [maxNeighborPercolationTime_uniformHammingGraph_two (by decide)] at h
      rw [h]; decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hstep := maxNeighborPercolationTime_uniformHammingGraph_three_step hn
      rw [show k + 3 - 3 = k by omega] at hstep
      have hih := ih k (by omega) (by omega)
      rw [Nat.add_mod_right k 3]
      by_cases hmod : k % 3 = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h] at hih ⊢
        have hring : k ^ 2 + 2 * k + 1 + 6 * k + 15 = (k + 3) ^ 2 + 2 * (k + 3) + 1 := by ring
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod] at hih ⊢
        have hring : k ^ 2 + 2 * k + 6 * k + 15 = (k + 3) ^ 2 + 2 * (k + 3) := by ring
        omega

private lemma three_mul_maxNeighborPercolationTime_ge_four {n q : ℕ}
    (hn : 3 ≤ n) (hq : 4 ≤ q) :
    3 * (uniformHammingGraph n q).maxNeighborPercolationTime 2 =
      if n % 3 = 0 then n ^ 2 + 3 * n else n ^ 2 + 3 * n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · have h := maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq
      rw [maxNeighborPercolationTime_uniformHammingGraph_zero] at h
      rw [h]; decide
    · have h := maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq
      rw [maxNeighborPercolationTime_uniformHammingGraph_one (by omega)] at h
      rw [h]; decide
    · have h := maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq
      rw [maxNeighborPercolationTime_uniformHammingGraph_two (by omega)] at h
      rw [h]; decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hstep := maxNeighborPercolationTime_uniformHammingGraph_ge_four_step hn hq
      rw [show k + 3 - 3 = k by omega] at hstep
      have hih := ih k (by omega) (by omega)
      rw [Nat.add_mod_right k 3]
      by_cases hmod : k % 3 = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h] at hih ⊢
        have hring : k ^ 2 + 3 * k + 6 * k + 18 = (k + 3) ^ 2 + 3 * (k + 3) := by ring
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod] at hih ⊢
        have hk_ge : 1 ≤ k ^ 2 + 3 * k :=
          le_trans (by omega) (Nat.le_add_left (3 * k) (k ^ 2))
        have hring : k ^ 2 + 3 * k + 6 * k + 18 = (k + 3) ^ 2 + 3 * (k + 3) := by ring
        omega

/-- Theorem 1 (`q = 3` case in `ℕ`): exact closed-form values and divisibility by `3` for
`M_3(n)` when `3 ≤ n`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_three_eq {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 = 0 →
      (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n) / 3 ∧
        3 ∣ n ^ 2 + 2 * n) ∧
    (n % 3 = 1 →
      (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n) / 3 ∧
        3 ∣ n ^ 2 + 2 * n) ∧
    (n % 3 = 2 →
      (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n + 1) / 3 ∧
        3 ∣ n ^ 2 + 2 * n + 1) := by
  have hmul := three_mul_maxNeighborPercolationTime_three hn
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [ite_eq_right_iff.mpr (by omega)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩
  · rw [ite_eq_right_iff.mpr (by omega)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩

/-- Theorem 1 (`q ≥ 4` case in `ℕ`): exact closed-form values and divisibility by `3` for
`M_q(n)` when `3 ≤ n` and `4 ≤ q`. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_ge_four_eq {n q : ℕ}
    (hn : 3 ≤ n) (hq : 4 ≤ q) :
    (n % 3 = 0 →
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n) / 3 ∧
        3 ∣ n ^ 2 + 3 * n) ∧
    (n % 3 = 1 →
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n - 1) / 3 ∧
        3 ∣ n ^ 2 + 3 * n - 1) ∧
    (n % 3 = 2 →
      (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n - 1) / 3 ∧
        3 ∣ n ^ 2 + 3 * n - 1) := by
  have hmul := three_mul_maxNeighborPercolationTime_ge_four hn hq
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩
  · rw [ite_eq_right_iff.mpr (by omega)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩
  · rw [ite_eq_right_iff.mpr (by omega)] at hmul
    exact ⟨by omega, ⟨_, hmul.symm⟩⟩

/-- Theorem 1 (full `ℕ` statement): base cases for `n = 0, 1, 2` (`3 ≤ q`) and exact closed-form
expressions modulo `3` for all `3 ≤ n` (`q = 3` and `4 ≤ q`). -/
theorem maxNeighborPercolationTime_uniformHammingGraph_eq :
    (∀ q, 3 ≤ q →
      (uniformHammingGraph 0 q).maxNeighborPercolationTime 2 = 0 ∧
      (uniformHammingGraph 1 q).maxNeighborPercolationTime 2 = 1 ∧
      (uniformHammingGraph 2 q).maxNeighborPercolationTime 2 = 3) ∧
    (∀ n, 3 ≤ n →
      (n % 3 = 0 →
        (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n) / 3) ∧
      (n % 3 = 1 →
        (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n) / 3) ∧
      (n % 3 = 2 →
        (uniformHammingGraph n 3).maxNeighborPercolationTime 2 = (n ^ 2 + 2 * n + 1) / 3)) ∧
    (∀ q, 4 ≤ q → ∀ n, 3 ≤ n →
      (n % 3 = 0 →
        (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n) / 3) ∧
      (n % 3 = 1 →
        (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n - 1) / 3) ∧
      (n % 3 = 2 →
        (uniformHammingGraph n q).maxNeighborPercolationTime 2 = (n ^ 2 + 3 * n - 1) / 3)) := by
  refine ⟨maxNeighborPercolationTime_uniformHammingGraph_recurrence.1, fun n hn ↦ ?_,
    fun q hq n hn ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := maxNeighborPercolationTime_uniformHammingGraph_three_eq hn
    exact ⟨fun hm ↦ (h0 hm).1, fun hm ↦ (h1 hm).1, fun hm ↦ (h2 hm).1⟩
  · obtain ⟨h0, h1, h2⟩ := maxNeighborPercolationTime_uniformHammingGraph_ge_four_eq hn hq
    exact ⟨fun hm ↦ (h0 hm).1, fun hm ↦ (h1 hm).1, fun hm ↦ (h2 hm).1⟩

/-- Theorem 1 (`ℚ` fractional statement): exact rational formulas matching Theorem 1 for `q = 3`
and `4 ≤ q` alongside the dimension `0, 1, 2` base cases. -/
theorem maxNeighborPercolationTime_uniformHammingGraph_eq_rat :
    (∀ q, 3 ≤ q →
      ((uniformHammingGraph 0 q).maxNeighborPercolationTime 2 : ℚ) = 0 ∧
      ((uniformHammingGraph 1 q).maxNeighborPercolationTime 2 : ℚ) = 1 ∧
      ((uniformHammingGraph 2 q).maxNeighborPercolationTime 2 : ℚ) = 3) ∧
    (∀ n, 3 ≤ n →
      (n % 3 = 0 →
        ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + 2 * (n : ℚ) / 3) ∧
      (n % 3 = 1 →
        ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + 2 * (n : ℚ) / 3) ∧
      (n % 3 = 2 →
        ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + 2 * (n : ℚ) / 3 + 1 / 3)) ∧
    (∀ q, 4 ≤ q → ∀ n, 3 ≤ n →
      (n % 3 = 0 →
        ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + (n : ℚ)) ∧
      (n % 3 = 1 →
        ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + (n : ℚ) - 1 / 3) ∧
      (n % 3 = 2 →
        ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 / 3 + (n : ℚ) - 1 / 3)) := by
  refine ⟨fun q hq ↦ ?_, fun n hn ↦ ?_, fun q hq n hn ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := maxNeighborPercolationTime_uniformHammingGraph_recurrence.1 q hq
    simp [h0, h1, h2]
  · have hmul := three_mul_maxNeighborPercolationTime_three hn
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [ite_eq_right_iff.mpr (by omega)] at hmul
      have hq : (3 : ℚ) * ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 + 2 * (n : ℚ) := by exact_mod_cast hmul
      linarith
    · rw [ite_eq_right_iff.mpr (by omega)] at hmul
      have hq : (3 : ℚ) * ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 + 2 * (n : ℚ) := by exact_mod_cast hmul
      linarith
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at hmul
      have hq : (3 : ℚ) * ((uniformHammingGraph n 3).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 + 2 * (n : ℚ) + 1 := by exact_mod_cast hmul
      linarith
  · have hmul := three_mul_maxNeighborPercolationTime_ge_four hn hq
    have hge1 : 1 ≤ n ^ 2 + 3 * n := le_trans (by omega) (Nat.le_add_left (3 * n) (n ^ 2))
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)] at hmul
      have hq' : (3 : ℚ) * ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) =
          (n : ℚ) ^ 2 + 3 * (n : ℚ) := by exact_mod_cast hmul
      linarith
    · rw [ite_eq_right_iff.mpr (by omega)] at hmul
      have hmul' : 3 * (uniformHammingGraph n q).maxNeighborPercolationTime 2 + 1 =
          n ^ 2 + 3 * n := by omega
      have hq' : (3 : ℚ) * ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) + 1 =
          (n : ℚ) ^ 2 + 3 * (n : ℚ) := by exact_mod_cast hmul'
      linarith
    · rw [ite_eq_right_iff.mpr (by omega)] at hmul
      have hmul' : 3 * (uniformHammingGraph n q).maxNeighborPercolationTime 2 + 1 =
          n ^ 2 + 3 * n := by omega
      have hq' : (3 : ℚ) * ((uniformHammingGraph n q).maxNeighborPercolationTime 2 : ℚ) + 1 =
          (n : ℚ) ^ 2 + 3 * (n : ℚ) := by exact_mod_cast hmul'
      linarith

end Theorem1

section WitnessesAndCorollaries

/-- Explicit pairwise-disjointness form of `lemma:The only subsets` (i) (`main.tex:319`):
a subset `S` of `Q_{n, q}` is `2`-neighbor closed iff it is a union of pairwise disjoint subcubes
at pairwise subcube distance at least `3`. -/
theorem isNeighborClosed_two_iff_exists_pairwise_disjoint_dist_ge_three {n q : ℕ}
    {S : Finset (Fin n → Fin q)} :
    (uniformHammingGraph n q).IsNeighborClosed 2 S ↔
      ∃ C : Finset (HammingSubcube (Fin n) (Fin q)),
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
          Disjoint c₁.vertFinset c₂.vertFinset ∧ 3 ≤ c₁.subcubeDist c₂) ∧
          S = C.biUnion HammingSubcube.vertFinset := by
  rw [isNeighborClosed_two_iff_exists_pairwise_dist_ge_three]
  constructor
  · rintro ⟨C, hdist, rfl⟩
    refine ⟨C, fun c₁ hc₁ c₂ hc₂ hne ↦ ⟨?_, hdist c₁ hc₁ c₂ hc₂ hne⟩, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hle := HammingSubcube.subcubeDist_le_hammingDist
      (HammingSubcube.mem_vertFinset_iff.mp hx₁) (HammingSubcube.mem_vertFinset_iff.mp hx₂)
    rw [hammingDist_self] at hle
    have := hdist c₁ hc₁ c₂ hc₂ hne
    omega
  · rintro ⟨C, hC, rfl⟩
    exact ⟨C, fun c₁ hc₁ c₂ hc₂ hne ↦ (hC c₁ hc₁ c₂ hc₂ hne).2, rfl⟩

/-- Rational form of `lemma:The only subsets` (ii) (`main.tex:321`): if `⟨S⟩ = Q_l` in `Q_{n, q}`
(`q ≥ 2`), then `(l : ℚ) / 2 + 1 ≤ |S|`. -/
theorem half_dim_add_one_le_card_of_closure_eq_subcube_rat {n q : ℕ} (hq : 2 ≤ q)
    {S : Finset (Fin n → Fin q)} {c : HammingSubcube (Fin n) (Fin q)}
    (hc : (uniformHammingGraph n q).neighborBootstrapClosure 2 S = c.vertFinset) :
    (c.dim : ℚ) / 2 + 1 ≤ S.card := by
  have hnat := dim_add_two_le_two_mul_card_of_closure_eq_subcube hq hc
  have hq' : (c.dim : ℚ) + 2 ≤ 2 * (S.card : ℚ) := by exact_mod_cast hnat
  linarith

/-- Non-degenerate intended-domain witness for `IsInternallySpanned`: in `Q_{3, 3}`, the proper
`2`-dimensional subcube `c = [*][*][0]` (`c ≠ ⊤`, `|c| = 9`) is internally spanned by the
`2`-element seed `A = {![0, 0, 0], ![1, 1, 0]}`, while `⊤` is not internally spanned by `A`. -/
theorem isInternallySpanned_nontrivial_witness :
    let c : HammingSubcube (Fin 3) (Fin 3) := ⟨![none, none, some 0]⟩
    let A : Finset (Fin 3 → Fin 3) := {![0, 0, 0], ![1, 1, 0]}
    c ≠ ⊤ ∧ c.dim = 2 ∧ A.card = 2 ∧ A.card < c.vertFinset.card ∧
      IsInternallySpanned A c ∧ ¬ IsInternallySpanned A ⊤ := by
  intro c A
  have hc_dim : c.dim = 2 := by
    rw [HammingSubcube.dim_eq_card_freeFinset,
      show c.freeFinset = {0, 1} by
        ext i; fin_cases i <;> simp [c, HammingSubcube.mem_freeFinset_iff]]
    decide
  have hc_ne_top : c ≠ ⊤ := fun h ↦ by
    rw [h, HammingSubcube.dim_top, Fintype.card_fin] at hc_dim
    omega
  have hc_card : c.vertFinset.card = 9 := by
    rw [HammingSubcube.card_vertFinset, Fintype.card_fin, hc_dim]
    decide
  have hA_card : A.card = 2 := by decide
  have hA_eq : A = (HammingSubcube.vertex (![0, 0, 0] : Fin 3 → Fin 3)).vertFinset ∪
      (HammingSubcube.vertex (![1, 1, 0] : Fin 3 → Fin 3)).vertFinset := by
    ext x
    simp [A, HammingSubcube.mem_vertFinset_iff, HammingSubcube.verts_vertex]
  have hsup : HammingSubcube.vertex (![0, 0, 0] : Fin 3 → Fin 3) ⊔
      HammingSubcube.vertex (![1, 1, 0] : Fin 3 → Fin 3) = c := by
    ext i
    rw [HammingSubcube.sup_apply]
    fin_cases i <;> simp [c]
  have hdist : (HammingSubcube.vertex (![0, 0, 0] : Fin 3 → Fin 3)).subcubeDist
      (HammingSubcube.vertex (![1, 1, 0] : Fin 3 → Fin 3)) = 2 := by
    rw [HammingSubcube.subcubeDist_def, Fin.sum_univ_three]
    simp [HammingSubcube.vertex_apply, HammingSubcube.coordDist_some_some]
  have hA_sub : A ⊆ c.vertFinset := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_verts_iff]
    rcases hx with rfl | rfl <;> intro i a ha <;> fin_cases i <;>
      dsimp [c] at ha <;> cases ha <;> rfl
  have hsp : IsInternallySpanned A c := by
    rw [isInternallySpanned_iff, Finset.inter_eq_left.mpr hA_sub, hA_eq,
      neighborBootstrapClosure_union_subcube_eq_sup (by omega), hsup]
  have hnot_top : ¬ IsInternallySpanned A ⊤ := by
    rw [isInternallySpanned_top_iff]
    intro hperc
    have hperc_c : (uniformHammingGraph 3 3).IsNeighborPercolating 2 c.vertFinset :=
      hperc.mono hA_sub
    rw [uniformHammingGraph_eq_hammingGraph] at hperc_c
    exact HammingSubcube.not_isNeighborPercolating_vertFinset (by decide : 2 ≤ 2) hc_ne_top hperc_c
  exact ⟨hc_ne_top, hc_dim, hA_card, by omega, hsp, hnot_top⟩

/-- Non-degenerate witness of `lemma:summary` (`neighborBootstrapTime_union_subcube_eq`) in
`Q_{3, 3}`: `c₁ = [*][0][0]` (`dim = 1`) and `c₂ = [0][*][1]` (`dim = 1`, `d = 1`, `p = 0`)
span `Q_{3, 3}` in exact time `3`. -/
theorem neighborBootstrapTime_union_subcube_witness :
    let c₁ : HammingSubcube (Fin 3) (Fin 3) := ⟨![none, some 0, some 0]⟩
    let c₂ : HammingSubcube (Fin 3) (Fin 3) := ⟨![some 0, none, some 1]⟩
    c₁.dim = 1 ∧ c₂.dim = 1 ∧ c₁ ⊔ c₂ = ⊤ ∧ c₁.subcubeDist c₂ = 1 ∧
      (uniformHammingGraph 3 3).neighborBootstrapTime 2 (c₁.vertFinset ∪ c₂.vertFinset) = 3 := by
  intro c₁ c₂
  have hdim₁ : c₁.dim = 1 := by
    rw [HammingSubcube.dim_eq_card_freeFinset,
      show c₁.freeFinset = {0} by
        ext i; fin_cases i <;> simp [c₁, HammingSubcube.mem_freeFinset_iff]]
    decide
  have hdim₂ : c₂.dim = 1 := by
    rw [HammingSubcube.dim_eq_card_freeFinset,
      show c₂.freeFinset = {1} by
        ext i; fin_cases i <;> simp [c₂, HammingSubcube.mem_freeFinset_iff]]
    decide
  have hsup : c₁ ⊔ c₂ = ⊤ := by
    ext i
    rw [HammingSubcube.sup_apply, HammingSubcube.top_apply]
    fin_cases i <;> simp [c₁, c₂]
  have hd : c₁.subcubeDist c₂ = 1 := by
    rw [HammingSubcube.subcubeDist_def, Fin.sum_univ_three]
    simp [c₁, c₂, HammingSubcube.coordDist_none_left, HammingSubcube.coordDist_none_right,
      HammingSubcube.coordDist_some_some]
  have hp : (Finset.univ.filter fun i : Fin 3 ↦ c₁ i = none ∧ c₂ i = none).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> simp [c₁, c₂]
  have htime := neighborBootstrapTime_union_subcube_eq_of_dist_one (by decide : 3 ≤ 3)
    (by rw [hsup, HammingSubcube.dim_top, Fintype.card_fin, hdim₁]; omega)
    (by rw [hsup, HammingSubcube.dim_top, Fintype.card_fin, hdim₂]; omega) hd
  rw [hsup, HammingSubcube.dim_top, Fintype.card_fin, hp] at htime
  exact ⟨hdim₁, hdim₂, hsup, hd, htime⟩

/-- Concrete small-dimension evaluations of Theorem 1 for `q = 3` and `q = 4`:
`M_3(3) = 5`, `M_3(4) = 8`, `M_3(5) = 12`, `M_4(3) = 6`, `M_4(4) = 9`, `M_4(5) = 13`. -/
theorem maxNeighborPercolationTime_small_values_witness :
    (uniformHammingGraph 3 3).maxNeighborPercolationTime 2 = 5 ∧
    (uniformHammingGraph 4 3).maxNeighborPercolationTime 2 = 8 ∧
    (uniformHammingGraph 5 3).maxNeighborPercolationTime 2 = 12 ∧
    (uniformHammingGraph 3 4).maxNeighborPercolationTime 2 = 6 ∧
    (uniformHammingGraph 4 4).maxNeighborPercolationTime 2 = 9 ∧
    (uniformHammingGraph 5 4).maxNeighborPercolationTime 2 = 13 := by
  have h33 := (maxNeighborPercolationTime_uniformHammingGraph_three_eq (n := 3) (by decide)).1 rfl
  have h43 := (maxNeighborPercolationTime_uniformHammingGraph_three_eq (n := 4) (by decide)).2.1 rfl
  have h53 := (maxNeighborPercolationTime_uniformHammingGraph_three_eq (n := 5) (by decide)).2.2 rfl
  have h34 := (maxNeighborPercolationTime_uniformHammingGraph_ge_four_eq
    (n := 3) (q := 4) (by decide) (by decide)).1 rfl
  have h44 := (maxNeighborPercolationTime_uniformHammingGraph_ge_four_eq
    (n := 4) (q := 4) (by decide) (by decide)).2.1 rfl
  have h54 := (maxNeighborPercolationTime_uniformHammingGraph_ge_four_eq
    (n := 5) (q := 4) (by decide) (by decide)).2.2 rfl
  exact ⟨h33.1, h43.1, h53.1, h34.1, h44.1, h54.1⟩

end WitnessesAndCorollaries

end

end Papers.arxiv_2503_00990
