module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Papers.arxiv_2511_18351.LatticePaths
public import Papers.arxiv_2511_18351.GeneratingSeries
public import Papers.arxiv_2511_18351.TransitionMatrix
public import Papers.arxiv_2511_18351.ClosedFormulasA1NeZero
public import Papers.arxiv_2511_18351.ClosedFormulasStirling

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Discrepancy Counterexamples Under Standing Nonvanishing Hypotheses

Standalone counterexamples witnessing all eight compiled-source formula discrepancies in Aubert and
Randrianirina, *Explicit Formulas and Combinatorial Interpretation of Triangular Arrays*
(`arXiv:2511.18351`). Each counterexample explicitly verifies all standing hypotheses of the paper
(`a n k ≠ 0` and `b n k ≠ 0` for all `n, k : ℕ`, together with `IsTriangularRec`) alongside the
negation of the literal printed formula.

## Main declarations

- `erratum_lambdaMR_rec_counterexample`: counterexample for `lambdaMR 1 2` showing no triangular
  array with `T 0 0 = 1` and `T 1 0 = 2` satisfies the un-shifted right-hand `n` recurrence.
- `erratum_equamezo2_standing_counterexample`: counterexample for `rWhitneySecond 1 1` at `n = 1`,
  `x = 2` showing the `n - k` upper product limit fails (`2 ≠ 1`).
- `erratum_lambdaMR_closed_standing_counterexample`: counterexample for `lambdaMR 1 2` at `n = 1`,
  `k = 0` showing the unshifted `1 ≤ l ≤ n` product gives `3` instead of `2`.
- `erratum_capLambdaMRS_closed_standing_counterexample`: counterexample for `capLambdaMRS 1 1 1`
  (and `rWhitneyLah 1 1`, `rLah 1`) at `n = 0`, `k = 0` showing the `j ≤ l ≤ n + j` lower bound
  gives `2` instead of `1`.
- `erratum_tnk2_standing_counterexample`: counterexample for `gkpArray 1 0 1 0 2 1` at `n = 2`,
  `k = 1` showing the printed `a₀ ^ (j - k)` factor gives `9` instead of `15`.
- `compiled_errata_counterexamples_all`: combined summary theorem uniting the five counterexamples
  above with `erratum_a2_b2_zero_counterexample`, `erratum_rWhitneySecond_counterexample`, and
  `erratum_b_one_ode_counterexample` from `GeneratingSeries.lean`.

## Source correspondence

Source file:
`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`:

1. Section 2, `Application \ref{appli1}` item `\ref{br1}`, Eq. `\eqref{equav3}` (line 462):
   `erratum_lambdaMR_rec_counterexample`.
2. Section 2, Corollary on `a₂ = b₂ = 0` (line 657): `erratum_a2_b2_zero_counterexample`.
3. Section 2, Example 2 on `r`-Whitney numbers of the second kind (line 668):
   `erratum_rWhitneySecond_counterexample`.
4. Section 3, Applications item 1, Eq. `\eqref{equamezo2}` (line 720):
   `erratum_equamezo2_standing_counterexample`.
5. Section 4.1, `Application` item 2 (line 825):
   `erratum_lambdaMR_closed_standing_counterexample`.
6. Section 4.1, `Application` item 3 (lines 829, 833, 838):
   `erratum_capLambdaMRS_closed_standing_counterexample`.
7. Section 4.1, unit-step column generating-series equation (line 863):
   `erratum_b_one_ode_counterexample`.
8. Section 4.3, Eq. `\eqref{tnk2}` (line 976): `erratum_tnk2_standing_counterexample`.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset

/-! ### 1. Individual Standing-Assumption Counterexamples -/

/-- Counterexample showing that for `m = 1, r = 2` (satisfying `a n k ≠ 0`, `b n k ≠ 0`, and
`IsTriangularRec`), no array `T : ℕ → ℕ → ℤ` with `T 0 0 = 1` and `T 1 0 = 2` (as forced by
`lambdaMR 1 2`) can satisfy the un-shifted recurrence with `T n k` on the right-hand side. -/
theorem erratum_lambdaMR_rec_counterexample :
    (∀ n k, gkpCoeff (1 : ℤ) 1 (-1 + 2) n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℤ) 1 (-1 + 2)) (fun _ _ ↦ 1) (lambdaMR (1 : ℤ) 2) ∧
      lambdaMR (1 : ℤ) 2 0 0 = 1 ∧
      lambdaMR (1 : ℤ) 2 1 0 = 2 ∧
      ¬ (∃ T : ℕ → ℕ → ℤ, T 0 0 = 1 ∧ T 1 0 = 2 ∧
        ∀ n ≥ 1, ∀ k,
          T n k = (if k = 0 then 0 else T n (k - 1)) +
            (1 * ((n - 1 : ℕ) : ℤ) + (k : ℤ) + 2) * T n k) := by
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
  · have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, one_mul]
    omega
  · rw [lambdaMR_def]
    exact gkpUnitArray_isTriangularRec 1 1 (-1 + 2)
  · simp [lambdaMR_apply, gkpUnitArray_apply]
  · simp [lambdaMR_apply, gkpUnitArray_apply, gkpCoeff_apply]
  · rintro ⟨T, _, h10, hrec⟩
    have h1 := hrec 1 le_rfl 0
    simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at h1
    omega

/-- Counterexample showing that for `m = 1, r = 1` (satisfying `a n k ≠ 0`, `b n k ≠ 0`, and
`IsTriangularRec`), taking upper product bound `n - k` in the `r`-Whitney second-kind transition
identity fails at `n = 1, x = 2` (`2 ≠ 1`). -/
theorem erratum_equamezo2_standing_counterexample :
    (∀ n k, gkpCoeff (0 : ℤ) 1 1 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (0 : ℤ) 1 1) (fun _ _ ↦ 1) (rWhitneySecond (1 : ℤ) 1) ∧
      (2 : ℤ) ^ 1 ≠
        ∑ k ∈ Finset.range 2,
          rWhitneySecond (1 : ℤ) 1 1 k *
            ∏ i ∈ Finset.range (1 - k + 1), ((2 : ℤ) - 1 - (i : ℤ) * 1) := by
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_, ?_⟩
  · have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, zero_mul, zero_add, one_mul]
    omega
  · rw [rWhitneySecond_def]
    exact gkpUnitArray_isTriangularRec 0 1 1
  · simp [rWhitneySecond_apply, gkpUnitArray_apply, gkpCoeff_apply, Finset.sum_range_succ,
      Finset.prod_range_succ]

/-- Counterexample showing that for `m = 1, r = 2` over `ℚ` (satisfying `a n k ≠ 0`, `b n k ≠ 0`,
and `IsTriangularRec`), the unshifted `1 ≤ l ≤ n` product formula for `lambdaMR` evaluates to `3`
at `n = 1, k = 0`, whereas `lambdaMR 1 2 1 0 = 2`. -/
theorem erratum_lambdaMR_closed_standing_counterexample :
    (∀ n k, gkpCoeff (1 : ℚ) 1 (-1 + 2) n k ≠ 0 ∧ (1 : ℚ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℚ) 1 (-1 + 2)) (fun _ _ ↦ 1) (lambdaMR (1 : ℚ) 2) ∧
      lambdaMR (1 : ℚ) 2 1 0 = 2 ∧
      ((0 : ℕ).factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc (1 : ℕ) 1, (2 + (j : ℚ) + 1 * (l : ℚ)) = 3 ∧
      lambdaMR (1 : ℚ) 2 1 0 ≠
        ((0 : ℕ).factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range 1,
            (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
              ∏ l ∈ Finset.Icc (1 : ℕ) 1, (2 + (j : ℚ) + 1 * (l : ℚ)) := by
  have hval : lambdaMR (1 : ℚ) 2 1 0 = 2 := by
    simp [lambdaMR_apply, gkpUnitArray_apply, gkpCoeff_apply]
  have hrhs :
      ((0 : ℕ).factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc (1 : ℕ) 1, (2 + (j : ℚ) + 1 * (l : ℚ)) = 3 := by
    norm_num [Finset.sum_range_succ]
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_, hval, hrhs, ?_⟩
  · have hpos : (0 : ℚ) < (n : ℚ) + (k : ℚ) + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k)) one_pos
    have heq : gkpCoeff (1 : ℚ) 1 (-1 + 2) n k = (n : ℚ) + (k : ℚ) + 1 := by
      simp only [gkpCoeff_apply, one_mul]
      ring
    exact heq ▸ hpos.ne'
  · rw [lambdaMR_def]
    exact gkpUnitArray_isTriangularRec 1 1 (-1 + 2)
  · rw [hval, hrhs]
    norm_num

/-- Counterexample showing that for `m = 1, r = 1, s = 1` over `ℚ` (satisfying `a n k ≠ 0`,
`b n k ≠ 0`, and `IsTriangularRec`), the product indexed by `j ≤ l ≤ n + j` evaluates to `2` at
`n = 0, k = 0`, whereas `rLah 1 0 0 = capLambdaMRS 1 1 1 0 0 = 1`. -/
theorem erratum_capLambdaMRS_closed_standing_counterexample :
    (∀ n k, gkpCoeff (1 : ℚ) 1 (1 + 1) n k ≠ 0 ∧ (1 : ℚ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℚ) 1 (1 + 1)) (fun _ _ ↦ 1) (capLambdaMRS (1 : ℚ) 1 1) ∧
      rLah (1 : ℚ) 0 0 = 1 ∧
      ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ)) = 2 ∧
      rLah (1 : ℚ) 0 0 ≠
        ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
          ∑ j ∈ Finset.range 1,
            (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
              ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ)) := by
  have hval : rLah (1 : ℚ) 0 0 = 1 := by
    simp [rLah_apply, capLambdaMRS_apply, gkpUnitArray_apply]
  have hrhs :
      ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ)) = 2 := by
    norm_num [Finset.sum_range_succ]
  refine ⟨fun n k ↦ ⟨?_, one_ne_zero⟩, ?_, hval, hrhs, ?_⟩
  · have hpos : (0 : ℚ) < (n : ℚ) + (k : ℚ) + 2 :=
      add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg k))
        (by norm_num)
    have heq : gkpCoeff (1 : ℚ) 1 (1 + 1) n k = (n : ℚ) + (k : ℚ) + 2 := by
      simp only [gkpCoeff_apply, one_mul]
      ring
    exact heq ▸ hpos.ne'
  · rw [capLambdaMRS_def]
    exact gkpUnitArray_isTriangularRec 1 1 (1 + 1)
  · rw [hval, hrhs]
    norm_num

/-- Counterexample showing that for `a₂ = 1, a₀ = 1, b₁ = 2, b₀ = 1` over `ℤ` (satisfying
`a n k ≠ 0`, `b n k ≠ 0`, and `IsTriangularRec`), using `a₀ ^ (j - k)` instead of
`(a₀ + a₂) ^ (j - k)` yields `9` at `n = 2, k = 1`, whereas `gkpArray 1 0 1 0 2 1 2 1 = 15`. -/
theorem erratum_tnk2_standing_counterexample :
    (∀ n k, gkpCoeff (1 : ℤ) 0 1 n k ≠ 0 ∧ gkpCoeff (0 : ℤ) 2 1 n k ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℤ) 0 1) (gkpCoeff (0 : ℤ) 2 1)
        (gkpArray (1 : ℤ) 0 1 0 2 1) ∧
      gkpArray (1 : ℤ) 0 1 0 2 1 2 1 = 15 ∧
      degenerateDescFactorial (-(2 : ℤ)) ((1 : ℤ) + 2) 1 *
        ∑ j ∈ Finset.Icc 1 2,
          (1 : ℤ) ^ (2 - j) * (Nat.stirlingFirst 2 j : ℤ) * (j.choose 1 : ℤ) *
            (1 : ℤ) ^ (j - 1) = 9 ∧
      gkpArray (1 : ℤ) 0 1 0 2 1 2 1 ≠
        degenerateDescFactorial (-(2 : ℤ)) ((1 : ℤ) + 2) 1 *
          ∑ j ∈ Finset.Icc 1 2,
            (1 : ℤ) ^ (2 - j) * (Nat.stirlingFirst 2 j : ℤ) * (j.choose 1 : ℤ) *
              (1 : ℤ) ^ (j - 1) := by
  have hval : gkpArray (1 : ℤ) 0 1 0 2 1 2 1 = 15 := by
    simp [gkpArray_apply, gkpCoeff_apply]
  have hrhs :
      degenerateDescFactorial (-(2 : ℤ)) ((1 : ℤ) + 2) 1 *
        ∑ j ∈ Finset.Icc 1 2,
          (1 : ℤ) ^ (2 - j) * (Nat.stirlingFirst 2 j : ℤ) * (j.choose 1 : ℤ) *
            (1 : ℤ) ^ (j - 1) = 9 := by
    simp [degenerateDescFactorial_def, Finset.sum_Icc_succ_top, Nat.stirlingFirst]
  refine ⟨fun n k ↦ ⟨?_, ?_⟩, gkpArray_isTriangularRec (1 : ℤ) 0 1 0 2 1, hval, hrhs, ?_⟩
  · have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp only [gkpCoeff_apply, one_mul, zero_mul, add_zero]
    omega
  · have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [gkpCoeff_apply, zero_mul, zero_add]
    omega
  · rw [hval, hrhs]
    decide

/-! ### 2. Combined Summary of All Eight Compiled-TeX Formula Counterexamples -/

/-- Combined summary theorem witnessing all eight compiled-source formula discrepancies under
standing nonvanishing (`a n k ≠ 0`, `b n k ≠ 0`) and `IsTriangularRec` hypotheses. -/
theorem compiled_errata_counterexamples_all :
    ((∀ n k, gkpCoeff (1 : ℤ) 1 (-1 + 2) n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℤ) 1 (-1 + 2)) (fun _ _ ↦ 1) (lambdaMR (1 : ℤ) 2) ∧
      lambdaMR (1 : ℤ) 2 0 0 = 1 ∧
      lambdaMR (1 : ℤ) 2 1 0 = 2 ∧
      ¬ (∃ T : ℕ → ℕ → ℤ, T 0 0 = 1 ∧ T 1 0 = 2 ∧
        ∀ n ≥ 1, ∀ k,
          T n k = (if k = 0 then 0 else T n (k - 1)) +
            (1 * ((n - 1 : ℕ) : ℤ) + (k : ℤ) + 2) * T n k)) ∧
    ((∀ n k, gkpCoeff (0 : ℤ) 1 1 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (0 : ℤ) 1 1) (fun _ _ ↦ 1) (rWhitneySecond (1 : ℤ) 1) ∧
      (2 : ℤ) ^ 1 ≠
        ∑ k ∈ Finset.range 2,
          rWhitneySecond (1 : ℤ) 1 1 k *
            ∏ i ∈ Finset.range (1 - k + 1), ((2 : ℤ) - 1 - (i : ℤ) * 1)) ∧
    ((∀ n k, gkpCoeff (1 : ℚ) 1 (-1 + 2) n k ≠ 0 ∧ (1 : ℚ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℚ) 1 (-1 + 2)) (fun _ _ ↦ 1) (lambdaMR (1 : ℚ) 2) ∧
      lambdaMR (1 : ℚ) 2 1 0 = 2 ∧
      ((0 : ℕ).factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc (1 : ℕ) 1, (2 + (j : ℚ) + 1 * (l : ℚ)) = 3 ∧
      lambdaMR (1 : ℚ) 2 1 0 ≠
        ((0 : ℕ).factorial : ℚ)⁻¹ *
          ∑ j ∈ Finset.range 1,
            (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
              ∏ l ∈ Finset.Icc (1 : ℕ) 1, (2 + (j : ℚ) + 1 * (l : ℚ))) ∧
    ((∀ n k, gkpCoeff (1 : ℚ) 1 (1 + 1) n k ≠ 0 ∧ (1 : ℚ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℚ) 1 (1 + 1)) (fun _ _ ↦ 1) (capLambdaMRS (1 : ℚ) 1 1) ∧
      rLah (1 : ℚ) 0 0 = 1 ∧
      ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
        ∑ j ∈ Finset.range 1,
          (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
            ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ)) = 2 ∧
      rLah (1 : ℚ) 0 0 ≠
        ((1 : ℚ) ^ 0 * ((0 : ℕ).factorial : ℚ))⁻¹ *
          ∑ j ∈ Finset.range 1,
            (-1 : ℚ) ^ (0 - j) * ((0).choose j : ℚ) *
              ∏ l ∈ Finset.Icc j (0 + j), (1 + 1 + 1 * (l : ℚ))) ∧
    ((∀ n k, gkpCoeff (1 : ℤ) 0 1 n k ≠ 0 ∧ gkpCoeff (0 : ℤ) 2 1 n k ≠ 0) ∧
      IsTriangularRec (gkpCoeff (1 : ℤ) 0 1) (gkpCoeff (0 : ℤ) 2 1)
        (gkpArray (1 : ℤ) 0 1 0 2 1) ∧
      gkpArray (1 : ℤ) 0 1 0 2 1 2 1 = 15 ∧
      degenerateDescFactorial (-(2 : ℤ)) ((1 : ℤ) + 2) 1 *
        ∑ j ∈ Finset.Icc 1 2,
          (1 : ℤ) ^ (2 - j) * (Nat.stirlingFirst 2 j : ℤ) * (j.choose 1 : ℤ) *
            (1 : ℤ) ^ (j - 1) = 9 ∧
      gkpArray (1 : ℤ) 0 1 0 2 1 2 1 ≠
        degenerateDescFactorial (-(2 : ℤ)) ((1 : ℤ) + 2) 1 *
          ∑ j ∈ Finset.Icc 1 2,
            (1 : ℤ) ^ (2 - j) * (Nat.stirlingFirst 2 j : ℤ) * (j.choose 1 : ℤ) *
              (1 : ℤ) ^ (j - 1)) ∧
    ((∀ n k, gkpCoeff (0 : ℤ) 1 1 n k ≠ 0) ∧
      IsTriangularRec (gkpCoeff (0 : ℤ) 1 1) (gkpCoeff (0 : ℤ) 1 1)
        (gkpArray (0 : ℤ) 1 1 0 1 1) ∧
      PowerSeries.coeff 3 (colGenSeries (gkpArray (0 : ℤ) 1 1 0 1 1) 2) ≠
        PowerSeries.coeff 3
          (invOneSubCmulX (1 : ℤ) *
            ∏ _ ∈ Finset.Icc 1 2,
              (PowerSeries.C ((1 : ℤ) * 2 + 1) * PowerSeries.X *
                invOneSubCmulX ((1 : ℤ) * 2 + 1)))) ∧
    ((∀ n k, gkpCoeff (0 : ℤ) 2 3 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (0 : ℤ) 2 3) (fun _ _ ↦ 1) (rWhitneySecond (2 : ℤ) 3) ∧
      PowerSeries.coeff 3 (colGenSeries (rWhitneySecond (2 : ℤ) 3) 2) ≠
        PowerSeries.coeff 3
          ((PowerSeries.X * invOneSubCmulX ((2 : ℤ) * 2 + 3)) ^ 3)) ∧
    ((∀ n k, gkpCoeff (2 : ℤ) 1 1 n k ≠ 0 ∧ (1 : ℤ) ≠ 0) ∧
      IsTriangularRec (gkpCoeff (2 : ℤ) 1 1) (fun _ _ ↦ 1) (gkpUnitArray (2 : ℤ) 1 1) ∧
      (1 - PowerSeries.C ((1 : ℤ) + 1 * 1 + 1)) *
          colGenSeries (gkpUnitArray (2 : ℤ) 1 1) 1 ≠
        PowerSeries.X * colGenSeries (gkpUnitArray (2 : ℤ) 1 1) 0 +
          PowerSeries.C 2 * PowerSeries.X ^ 2 *
            PowerSeries.derivative (colGenSeries (gkpUnitArray (2 : ℤ) 1 1) 1)) := by
  refine ⟨erratum_lambdaMR_rec_counterexample, erratum_equamezo2_standing_counterexample,
    erratum_lambdaMR_closed_standing_counterexample,
    erratum_capLambdaMRS_closed_standing_counterexample,
    erratum_tnk2_standing_counterexample, ?_, ?_, ?_⟩
  · refine ⟨erratum_a2_b2_zero_counterexample.1, gkpArray_isTriangularRec (0 : ℤ) 1 1 0 1 1,
      erratum_a2_b2_zero_counterexample.2⟩
  · refine ⟨erratum_rWhitneySecond_counterexample.1, ?_,
      erratum_rWhitneySecond_counterexample.2⟩
    rw [rWhitneySecond_def]
    exact gkpUnitArray_isTriangularRec 0 2 3
  · refine ⟨erratum_b_one_ode_counterexample.1, gkpUnitArray_isTriangularRec (2 : ℤ) 1 1,
      erratum_b_one_ode_counterexample.2⟩

end Papers.arxiv_2511_18351
