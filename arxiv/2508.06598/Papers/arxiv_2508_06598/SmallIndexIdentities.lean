module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On pairs
   of triangular numbers whose product is a perfect square and pairs of intervals of successive
   integers with equal sums of squares", arXiv:2508.06598v4, https://arxiv.org/abs/2508.06598.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06598.IntervalReduction

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial and Interval Identities for Small Indices (`1 ≤ i ≤ 8`)

This module formalizes Section 6 (`i ≤ 8`) and Section 8.4.4 (`1 ≤ i ≤ 5` interval identities)
of Vladimir Gurvich and Mariya Naumova, *On pairs of triangular numbers whose product is a perfect
square and pairs of intervals of successive integers with equal sums of squares*
(`arXiv:2508.06598v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.polyA_one` .. `polyA_eight`, `polyB_one` .. `polyB_eight`,
  `polyC_one` .. `polyC_eight`, `polyJ_one` .. `polyJ_eight`, `polyJ_six_unfactored`: closed-form
  polynomial identities in `ℚ[X]` for `A_i, B_i, C_i, j_i` (`1 ≤ i ≤ 8`).
- `Papers.arxiv_2508_06598.i3_ansatz_eq_iff_coeff_system`,
  `Papers.arxiv_2508_06598.i3_coeff_system_cubic_derivation_rat`,
  `Papers.arxiv_2508_06598.i3_coeff_system_pos_int_unique`: coefficient-equating equivalence and
  cubic derivation `(a₀ - 2)^2 (a₀ - 4) = 0` uniquely determining `(a₀, a₁, b₀, b₁, b₂) =
  (4, 8, 1, 8, 8)` for `i = 3`.
- `Papers.arxiv_2508_06598.pi1_quadraticNumber_eq_sq` .. `pi8_quadraticNumber_eq_sq`: explicit
  perfect-square factorizations of `Π_i(k) = Π(k, j_i(k))` for `1 ≤ i ≤ 8` and all `k : ℕ`, linked
  to `(polyJ i).eval (k : ℚ)`.
- `Papers.arxiv_2508_06598.equalIntervalSumSq_j1_iff` .. `equalIntervalSumSq_j5_iff`: exact
  integer root classifications `n = n'_i(k) ∨ n = n''_i(k)` for `1 ≤ i ≤ 5`.
- `Papers.arxiv_2508_06598.i1_pos_root_sum_Icc`, `i1_neg_root_sum_Icc`,
  `i1_examples_one_to_four`: consecutive-square sum identities for `i = 1` and worked numerical
  specializations for `k = 1, 2, 3, 4`.
- `Papers.arxiv_2508_06598.polyJ2_paper_display_counterexample`,
  `i3_cubic_conclusion_paper_counterexample`, `i3_cubic_conclusion_repaired`,
  `polyJ3_step_paper_counterexample`, `pi7_paper_formula_counterexample`,
  `polyJ7_step_paper_counterexample`, `polyK8_step_paper_counterexample`,
  `i1_example_k4_paper_counterexample`: source-note counterexamples and exact repaired identities.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 6 (lines 1429–1667)
  and Section 8.4.4 (lines 2231–2345).

## Source notes

- `main.tex:1498, 1651`: the displayed formula and square root of `Π_7` omit the leading factor
  `8` (failing at `k = 1`, `j_7(1) = 332927`: `pi7_paper_formula_counterexample`); repaired in
  `pi7_quadraticNumber_eq_sq`.
- `main.tex:1553`: the concluding `i = 3` identity displays `8 k(k + 1)(2k + 1)^2 + 1` instead of
  `16 k(k + 1)(2k + 1)^2 + 1` (`i3_cubic_conclusion_paper_counterexample`,
  `i3_cubic_conclusion_repaired`).
- `main.tex:1567, 2262`: the intermediate display for `j_2(k)` prints `3(4k)` instead of `6(4k)`
  (`polyJ2_paper_display_counterexample`) alongside the exact polynomial identity `polyJ_two`.
- `main.tex:1584, 2287`: the step display `k_3 = 16k(k+1)(2k+1)^2 = 8 √Π_1` omits the factor
  `(2k + 1)` (`polyJ3_step_paper_counterexample`) alongside its repaired identity.
- `main.tex:1641`: the display for `k_7 - k` omits the leading factor `k`
  (`polyJ7_step_paper_counterexample`) alongside `polyJ_seven`.
- `main.tex:1658`: the display for `k_8` omits `- k` on the left-hand side
  (`polyK8_step_paper_counterexample`) alongside `polyJ_eight` and `add_polyJ_eight`.
- `main.tex:2254`: for `i = 1, k = 4`, the common sum `680^2 + ⋯ + 684^2 = 761^2 + ⋯ + 764^2` is
  `2,325,630` rather than `2,325,690` (`i1_example_k4_paper_counterexample`,
  `i1_examples_one_to_four`).
-/

public section

namespace Papers.arxiv_2508_06598

open Polynomial
open scoped BigOperators Nat Polynomial

/-! ### Closed-form evaluation helpers for small factorials and double factorials -/

private lemma nat_fact_zero : 0! = 1 := by decide
private lemma nat_fact_one : 1! = 1 := by decide
private lemma nat_fact_two : 2! = 2 := by decide
private lemma nat_fact_three : 3! = 6 := by decide
private lemma nat_fact_four : 4! = 24 := by decide
private lemma nat_fact_five : 5! = 120 := by decide
private lemma nat_fact_six : 6! = 720 := by decide
private lemma nat_fact_seven : 7! = 5040 := by decide
private lemma nat_fact_eight : 8! = 40320 := by decide
private lemma nat_fact_nine : 9! = 362880 := by decide
private lemma nat_fact_ten : 10! = 3628800 := by decide
private lemma nat_fact_eleven : 11! = 39916800 := by decide
private lemma nat_fact_twelve : 12! = 479001600 := by decide
private lemma nat_fact_thirteen : 13! = 6227020800 := by decide
private lemma nat_fact_fourteen : 14! = 87178291200 := by decide
private lemma nat_fact_fifteen : 15! = 1307674368000 := by decide
private lemma nat_fact_sixteen : 16! = 20922789888000 := by decide
private lemma nat_fact_seventeen : 17! = 355687428096000 := by decide
private lemma nat_fact_eighteen : 18! = 6402373705728000 := by decide

private lemma nat_dfact_one : 1‼ = 1 := by decide
private lemma nat_dfact_two : 2‼ = 2 := by decide
private lemma nat_dfact_three : 3‼ = 3 := by decide
private lemma nat_dfact_four : 4‼ = 8 := by decide
private lemma nat_dfact_five : 5‼ = 15 := by decide
private lemma nat_dfact_six : 6‼ = 48 := by decide
private lemma nat_dfact_seven : 7‼ = 105 := by decide
private lemma nat_dfact_nine : 9‼ = 945 := by decide
private lemma nat_dfact_eleven : 11‼ = 10395 := by decide

/-! ### Explicit polynomials `A_i, B_i, C_i, j_i` for `1 ≤ i ≤ 8` -/

/-- Explicit polynomial `A_1(X) = 2` in `ℚ[X]` (`i = 1`, `ℓ = 0`). -/
theorem polyA_one : polyA 1 = 2 := by
  apply Polynomial.funext; intro x
  rw [show polyA 1 = oddPolyA 0 from polyA_two_mul_add_one 0, eval_oddPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_ofNat]
  rw [oddCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one]

/-- Explicit polynomial `B_1(X) = 2 X + 1` in `ℚ[X]` (`i = 1`, `ℓ = 0`). -/
theorem polyB_one : polyB 1 = 2 * X + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 1 = oddPolyB 0 from polyB_two_mul_add_one 0, eval_oddPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffB_zero, oddCoeffB_of_pos_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one]
  ring

/-- Explicit polynomial `C_1(X) = (2 X + 1)^2` in `ℚ[X]` (`i = 1`, `ℓ = 0`). -/
theorem polyC_one : polyC 1 = (2 * X + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 1 = oddPolyC 0 from polyC_two_mul_add_one 0, eval_oddPolyC,
    show 2 * 0 + 3 = 3 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffC_zero, oddCoeffC_gt_le (by decide) (by decide),
    oddCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four]
  ring

/-- Explicit polynomial `j_1(X) = X (4 X + 3)` in `ℚ[X]`. -/
theorem polyJ_one : polyJ 1 = X * (4 * X + 3) := by
  rw [polyJ_def, polyC_one]; ring

/-- Shifted polynomial identities `X + j_1(X) = 4 X (X + 1)` and `X + j_1(X) + 1 = (2 X + 1)^2`. -/
theorem add_polyJ_one :
    X + polyJ 1 = 4 * X * (X + 1) ∧ X + polyJ 1 + 1 = (2 * X + 1) ^ 2 := by
  rw [polyJ_one]; constructor <;> ring

/-- Explicit polynomial `A_2(X) = 4 X + 3` in `ℚ[X]` (`i = 2`, `ℓ = 1`). -/
theorem polyA_two : polyA 2 = 4 * X + 3 := by
  apply Polynomial.funext; intro x
  rw [show polyA 2 = evenPolyA 1 from polyA_two_mul 1, eval_evenPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_X, eval_ofNat]
  rw [evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three]
  ring

/-- Explicit polynomial `B_2(X) = 4 X + 1` in `ℚ[X]` (`i = 2`, `ℓ = 1`). -/
theorem polyB_two : polyB 2 = 4 * X + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 2 = evenPolyB 1 from polyB_two_mul 1, eval_evenPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two]
  ring

/-- Explicit polynomial `C_2(X) = (X + 1) (4 X + 1)^2` in `ℚ[X]` (`i = 2`, `ℓ = 1`). -/
theorem polyC_two : polyC 2 = (X + 1) * (4 * X + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 2 = evenPolyC 1 from polyC_two_mul 1, eval_evenPolyC,
    show 2 * 1 + 2 = 4 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffC_zero, evenCoeffC_odd_le (by decide) (by decide : Odd 1),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_four, nat_fact_five, nat_fact_six,
    nat_dfact_one, nat_dfact_three]
  ring

/-- Explicit polynomial `j_2(X) = 8 X (X + 1) (2 X + 1)` in `ℚ[X]`. -/
theorem polyJ_two : polyJ 2 = 8 * X * (X + 1) * (2 * X + 1) := by
  rw [polyJ_def, polyC_two]; ring

/-- Shifted polynomial identities `X + j_2(X) = X (4 X + 3)^2` and
`X + j_2(X) + 1 = (X + 1) (4 X + 1)^2`. -/
theorem add_polyJ_two :
    X + polyJ 2 = X * (4 * X + 3) ^ 2 ∧ X + polyJ 2 + 1 = (X + 1) * (4 * X + 1) ^ 2 := by
  rw [polyJ_two]; constructor <;> ring

/-- Counterexample at `k = 1` to the intermediate expansion `k ((4k)^2 + 3(4k) + 8)` printed for
`j_2(k)` (`48 ≠ 36`), together with the repaired expansion `x ((4x)^2 + 6(4x) + 8)`. -/
theorem polyJ2_paper_display_counterexample :
    (polyJ 2).eval 1 ≠ 1 * ((4 * 1) ^ 2 + 3 * (4 * 1) + 8) ∧
      ∀ x : ℚ, (polyJ 2).eval x = x * ((4 * x) ^ 2 + 6 * (4 * x) + 8) := by
  rw [polyJ_two]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    norm_num
  · simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
    ring

/-- Explicit polynomial `A_3(X) = 4 (2 X + 1)` in `ℚ[X]` (`i = 3`, `ℓ = 1`). -/
theorem polyA_three : polyA 3 = 4 * (2 * X + 1) := by
  apply Polynomial.funext; intro x
  rw [show polyA 3 = oddPolyA 1 from polyA_two_mul_add_one 1, eval_oddPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffA_of_le (by decide), oddCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three]
  ring

/-- Explicit polynomial `B_3(X) = 8 X^2 + 8 X + 1` in `ℚ[X]` (`i = 3`, `ℓ = 1`). -/
theorem polyB_three : polyB 3 = 8 * X ^ 2 + 8 * X + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 3 = oddPolyB 1 from polyB_two_mul_add_one 1, eval_oddPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffB_zero, oddCoeffB_of_pos_le (by decide) (by decide),
    oddCoeffB_of_pos_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three]
  ring

/-- Explicit polynomial `C_3(X) = (8 X^2 + 8 X + 1)^2` in `ℚ[X]` (`i = 3`, `ℓ = 1`). -/
theorem polyC_three : polyC 3 = (8 * X ^ 2 + 8 * X + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 3 = oddPolyC 1 from polyC_two_mul_add_one 1, eval_oddPolyC,
    show 2 * 1 + 3 = 5 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffC_zero, oddCoeffC_odd_le (by decide) (by decide : Odd 1),
    oddCoeffC_gt_le (by decide) (by decide), oddCoeffC_gt_le (by decide) (by decide),
    oddCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_four, nat_fact_five, nat_fact_six,
    nat_fact_seven, nat_fact_eight, nat_dfact_three]
  ring

/-- Explicit polynomial `j_3(X) = X (4 X + 3) (16 X^2 + 20 X + 5)` in `ℚ[X]`. -/
theorem polyJ_three : polyJ 3 = X * (4 * X + 3) * (16 * X ^ 2 + 20 * X + 5) := by
  rw [polyJ_def, polyC_three]; ring

/-- Shifted polynomial identities `X + j_3(X) = 16 X (X + 1) (2 X + 1)^2` and
`X + j_3(X) + 1 = (8 X^2 + 8 X + 1)^2`. -/
theorem add_polyJ_three :
    X + polyJ 3 = 16 * X * (X + 1) * (2 * X + 1) ^ 2 ∧
      X + polyJ 3 + 1 = (8 * X ^ 2 + 8 * X + 1) ^ 2 := by
  rw [polyJ_three]; constructor <;> ring

/-- Explicit polynomial `A_4(X) = (4 X)^2 + 5 (4 X) + 5` in `ℚ[X]` (`i = 4`, `ℓ = 2`). -/
theorem polyA_four : polyA 4 = (4 * X) ^ 2 + 5 * (4 * X) + 5 := by
  apply Polynomial.funext; intro x
  rw [show polyA 4 = evenPolyA 2 from polyA_two_mul 2, eval_evenPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  rw [evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five]
  ring

/-- Explicit polynomial `B_4(X) = (4 X)^2 + 3 (4 X) + 1` in `ℚ[X]` (`i = 4`, `ℓ = 2`). -/
theorem polyB_four : polyB 4 = (4 * X) ^ 2 + 3 * (4 * X) + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 4 = evenPolyB 2 from polyB_two_mul 2, eval_evenPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four]
  ring

/-- Explicit polynomial `C_4(X) = (X + 1) ((4 X)^2 + 3 (4 X) + 1)^2` in `ℚ[X]` (`i = 4`). -/
theorem polyC_four : polyC 4 = (X + 1) * ((4 * X) ^ 2 + 3 * (4 * X) + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 4 = evenPolyC 2 from polyC_two_mul 2, eval_evenPolyC,
    show 2 * 2 + 2 = 6 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffC_zero, evenCoeffC_odd_le (by decide) (by decide : Odd 1),
    evenCoeffC_even_le (by decide) (by decide) (by decide : Even 2),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide),
    evenCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_six, nat_fact_seven, nat_fact_eight, nat_fact_nine, nat_fact_ten,
    nat_dfact_three, nat_dfact_five]
  ring

/-- Explicit polynomial `j_4(X) = 8 X (X + 1) (2 X + 1) (16 X^2 + 16 X + 3)` in `ℚ[X]`. -/
theorem polyJ_four : polyJ 4 = 8 * X * (X + 1) * (2 * X + 1) * (16 * X ^ 2 + 16 * X + 3) := by
  rw [polyJ_def, polyC_four]; ring

/-- Shifted polynomial identities for `j_4(X)`. -/
theorem add_polyJ_four :
    X + polyJ 4 = X * ((4 * X) ^ 2 + 5 * (4 * X) + 5) ^ 2 ∧
      X + polyJ 4 + 1 = (X + 1) * ((4 * X) ^ 2 + 3 * (4 * X) + 1) ^ 2 := by
  rw [polyJ_four]; constructor <;> ring

/-- Explicit polynomial `A_5(X) = 2 (4 X + 1) (4 X + 3)` in `ℚ[X]` (`i = 5`, `ℓ = 2`). -/
theorem polyA_five : polyA 5 = 2 * (4 * X + 1) * (4 * X + 3) := by
  apply Polynomial.funext; intro x
  rw [show polyA 5 = oddPolyA 2 from polyA_two_mul_add_one 2, eval_oddPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffA_of_le (by decide), oddCoeffA_of_le (by decide), oddCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five]
  ring

/-- Explicit polynomial `B_5(X) = (2 X + 1) (16 X^2 + 16 X + 1)` in `ℚ[X]` (`i = 5`, `ℓ = 2`). -/
theorem polyB_five : polyB 5 = (2 * X + 1) * (16 * X ^ 2 + 16 * X + 1) := by
  apply Polynomial.funext; intro x
  rw [show polyB 5 = oddPolyB 2 from polyB_two_mul_add_one 2, eval_oddPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffB_zero, oddCoeffB_of_pos_le (by decide) (by decide),
    oddCoeffB_of_pos_le (by decide) (by decide), oddCoeffB_of_pos_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five]
  ring

/-- Explicit polynomial `C_5(X) = (2 X + 1)^2 (16 X^2 + 16 X + 1)^2` in `ℚ[X]` (`i = 5`). -/
theorem polyC_five : polyC 5 = (2 * X + 1) ^ 2 * (16 * X ^ 2 + 16 * X + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 5 = oddPolyC 2 from polyC_two_mul_add_one 2, eval_oddPolyC,
    show 2 * 2 + 3 = 7 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffC_zero, oddCoeffC_odd_le (by decide) (by decide : Odd 1),
    oddCoeffC_even_le (by decide) (by decide) (by decide : Even 2),
    oddCoeffC_gt_le (by decide) (by decide), oddCoeffC_gt_le (by decide) (by decide),
    oddCoeffC_gt_le (by decide) (by decide), oddCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_six, nat_fact_eight, nat_fact_nine, nat_fact_ten, nat_fact_eleven, nat_fact_twelve,
    nat_dfact_three, nat_dfact_five, nat_dfact_seven]
  ring

/-- Explicit polynomial `j_5(X) = X (16 X^2 + 20 X + 5) (64 X^3 + 112 X^2 + 56 X + 7)` in `ℚ[X]`. -/
theorem polyJ_five :
    polyJ 5 = X * (16 * X ^ 2 + 20 * X + 5) * (64 * X ^ 3 + 112 * X ^ 2 + 56 * X + 7) := by
  rw [polyJ_def, polyC_five]; ring

/-- Shifted polynomial identities for `j_5(X)`. -/
theorem add_polyJ_five :
    X + polyJ 5 = 4 * X * (X + 1) * (4 * X + 1) ^ 2 * (4 * X + 3) ^ 2 ∧
      X + polyJ 5 + 1 = (2 * X + 1) ^ 2 * (16 * X ^ 2 + 16 * X + 1) ^ 2 := by
  rw [polyJ_five]; constructor <;> ring

/-- Explicit polynomial `A_6(X) = (4 X)^3 + 7 (4 X)^2 + 14 (4 X) + 7` in `ℚ[X]` (`i = 6`). -/
theorem polyA_six : polyA 6 = (4 * X) ^ 3 + 7 * (4 * X) ^ 2 + 14 * (4 * X) + 7 := by
  apply Polynomial.funext; intro x
  rw [show polyA 6 = evenPolyA 3 from polyA_two_mul 3, eval_evenPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  rw [evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide),
    evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_seven]
  ring

/-- Explicit polynomial `B_6(X) = (4 X)^3 + 5 (4 X)^2 + 6 (4 X) + 1` in `ℚ[X]` (`i = 6`). -/
theorem polyB_six : polyB 6 = (4 * X) ^ 3 + 5 * (4 * X) ^ 2 + 6 * (4 * X) + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 6 = evenPolyB 3 from polyB_two_mul 3, eval_evenPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide),
    evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six]
  ring

/-- Explicit polynomial `C_6(X) = (X + 1) ((4 X)^3 + 5 (4 X)^2 + 6 (4 X) + 1)^2` in `ℚ[X]`. -/
theorem polyC_six :
    polyC 6 = (X + 1) * ((4 * X) ^ 3 + 5 * (4 * X) ^ 2 + 6 * (4 * X) + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 6 = evenPolyC 3 from polyC_two_mul 3, eval_evenPolyC,
    show 2 * 3 + 2 = 8 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffC_zero, evenCoeffC_odd_le (by decide) (by decide : Odd 1),
    evenCoeffC_even_le (by decide) (by decide) (by decide : Even 2),
    evenCoeffC_odd_le (by decide) (by decide : Odd 3),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_six, nat_fact_eight, nat_fact_ten, nat_fact_eleven, nat_fact_twelve,
    nat_fact_thirteen, nat_fact_fourteen, nat_dfact_three, nat_dfact_five, nat_dfact_seven,
    nat_dfact_nine]
  ring

/-- Factored explicit polynomial `j_6(X)` in `ℚ[X]`. -/
theorem polyJ_six :
    polyJ 6 = 16 * X * (X + 1) * (2 * X + 1) * (4 * X + 1) * (4 * X + 3) *
      (8 * X ^ 2 + 8 * X + 1) := by
  rw [polyJ_def, polyC_six]; ring

/-- Unfactored expression `j_6(X) = X (((4 X)^3 + 7 (4 X)^2 + 14 (4 X) + 7)^2 - 1)` in `ℚ[X]`. -/
theorem polyJ_six_unfactored :
    polyJ 6 = X * (((4 * X) ^ 3 + 7 * (4 * X) ^ 2 + 14 * (4 * X) + 7) ^ 2 - 1) := by
  rw [polyJ_def, polyC_six]; ring

/-- Shifted polynomial identities for `j_6(X)`. -/
theorem add_polyJ_six :
    X + polyJ 6 = X * ((4 * X) ^ 3 + 7 * (4 * X) ^ 2 + 14 * (4 * X) + 7) ^ 2 ∧
      X + polyJ 6 + 1 = (X + 1) * ((4 * X) ^ 3 + 5 * (4 * X) ^ 2 + 6 * (4 * X) + 1) ^ 2 := by
  rw [polyJ_six_unfactored]; constructor <;> ring

/-- Explicit polynomial `A_7(X) = 8 (16 X^3 + 24 X^2 + 10 X + 1)` in `ℚ[X]` (`i = 7`, `ℓ = 3`). -/
theorem polyA_seven : polyA 7 = 8 * (16 * X ^ 3 + 24 * X ^ 2 + 10 * X + 1) := by
  apply Polynomial.funext; intro x
  rw [show polyA 7 = oddPolyA 3 from polyA_two_mul_add_one 3, eval_oddPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffA_of_le (by decide), oddCoeffA_of_le (by decide),
    oddCoeffA_of_le (by decide), oddCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_seven]
  ring

/-- Factored form `A_7(X) = 8 (2 X + 1) (8 X^2 + 8 X + 1)` in `ℚ[X]`. -/
theorem polyA_seven_factored : polyA 7 = 8 * (2 * X + 1) * (8 * X ^ 2 + 8 * X + 1) := by
  rw [polyA_seven]; ring

/-- Explicit polynomial `B_7(X) = 128 X^4 + 256 X^3 + 160 X^2 + 32 X + 1` in `ℚ[X]`. -/
theorem polyB_seven : polyB 7 = 128 * X ^ 4 + 256 * X ^ 3 + 160 * X ^ 2 + 32 * X + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 7 = oddPolyB 3 from polyB_two_mul_add_one 3, eval_oddPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffB_zero, oddCoeffB_of_pos_le (by decide) (by decide),
    oddCoeffB_of_pos_le (by decide) (by decide), oddCoeffB_of_pos_le (by decide) (by decide),
    oddCoeffB_of_pos_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_seven]
  ring

/-- Explicit polynomial `C_7(X) = (128 X^4 + 256 X^3 + 160 X^2 + 32 X + 1)^2` in `ℚ[X]`. -/
theorem polyC_seven :
    polyC 7 = (128 * X ^ 4 + 256 * X ^ 3 + 160 * X ^ 2 + 32 * X + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 7 = oddPolyC 3 from polyC_two_mul_add_one 3, eval_oddPolyC,
    show 2 * 3 + 3 = 9 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_pow, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  rw [oddCoeffC_zero, oddCoeffC_odd_le (by decide) (by decide : Odd 1),
    oddCoeffC_even_le (by decide) (by decide) (by decide : Even 2),
    oddCoeffC_odd_le (by decide) (by decide : Odd 3),
    oddCoeffC_gt_le (by decide) (by decide), oddCoeffC_gt_le (by decide) (by decide),
    oddCoeffC_gt_le (by decide) (by decide), oddCoeffC_gt_le (by decide) (by decide),
    oddCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_eight, nat_fact_ten, nat_fact_eleven, nat_fact_twelve,
    nat_fact_thirteen, nat_fact_fourteen, nat_fact_fifteen, nat_fact_sixteen,
    nat_dfact_five, nat_dfact_seven, nat_dfact_nine]
  ring

/-- Explicit polynomial `j_7(X) = X (64 (X + 1) (16 X^3 + 24 X^2 + 10 X + 1)^2 - 1)` in `ℚ[X]`. -/
theorem polyJ_seven :
    polyJ 7 = X * (64 * (X + 1) * (16 * X ^ 3 + 24 * X ^ 2 + 10 * X + 1) ^ 2 - 1) := by
  rw [polyJ_def, polyC_seven]; ring

/-- Shifted polynomial identities for `j_7(X)`. -/
theorem add_polyJ_seven :
    X + polyJ 7 = 64 * X * (X + 1) * (2 * X + 1) ^ 2 * (8 * X ^ 2 + 8 * X + 1) ^ 2 ∧
      X + polyJ 7 + 1 = (128 * X ^ 4 + 256 * X ^ 3 + 160 * X ^ 2 + 32 * X + 1) ^ 2 := by
  rw [polyJ_seven]; constructor <;> ring

/-- Counterexample at `k = 2` refuting the Section 6 display (`main.tex:1641`) omitting the leading
factor `k` from `k_7 - k`, paired with the exact evaluation `j_7(x)`. -/
theorem polyJ7_step_paper_counterexample :
    (polyJ 7).eval 2 ≠ 64 * (2 + 1) * (16 * 2 ^ 3 + 24 * 2 ^ 2 + 10 * 2 + 1) ^ 2 - 1 ∧
      ∀ x : ℚ,
        (polyJ 7).eval x = x * (64 * (x + 1) * (16 * x ^ 3 + 24 * x ^ 2 + 10 * x + 1) ^ 2 - 1) := by
  rw [polyJ_seven]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
    norm_num
  · simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]

/-- Explicit polynomial `A_8(X) = (4 X)^4 + 9 (4 X)^3 + 27 (4 X)^2 + 30 (4 X) + 9` in `ℚ[X]`. -/
theorem polyA_eight :
    polyA 8 = (4 * X) ^ 4 + 9 * (4 * X) ^ 3 + 27 * (4 * X) ^ 2 + 30 * (4 * X) + 9 := by
  apply Polynomial.funext; intro x
  rw [show polyA 8 = evenPolyA 4 from polyA_two_mul 4, eval_evenPolyA]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  rw [evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide),
    evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide), evenCoeffA_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_seven, nat_fact_eight, nat_fact_nine]
  ring

/-- Explicit polynomial `B_8(X) = (4 X)^4 + 7 (4 X)^3 + 15 (4 X)^2 + 10 (4 X) + 1` in `ℚ[X]`. -/
theorem polyB_eight :
    polyB 8 = (4 * X) ^ 4 + 7 * (4 * X) ^ 3 + 15 * (4 * X) ^ 2 + 10 * (4 * X) + 1 := by
  apply Polynomial.funext; intro x
  rw [show polyB 8 = evenPolyB 4 from polyB_two_mul 4, eval_evenPolyB]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide),
    evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide), evenCoeffB_of_le (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_seven, nat_fact_eight]
  ring

/-- Explicit polynomial `C_8(X) = (X + 1) B_8(X)^2` in `ℚ[X]`. -/
theorem polyC_eight :
    polyC 8 =
      (X + 1) * ((4 * X) ^ 4 + 7 * (4 * X) ^ 3 + 15 * (4 * X) ^ 2 + 10 * (4 * X) + 1) ^ 2 := by
  apply Polynomial.funext; intro x
  rw [show polyC 8 = evenPolyC 4 from polyC_two_mul 4, eval_evenPolyC,
    show 2 * 4 + 2 = 10 by rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  rw [evenCoeffC_zero, evenCoeffC_odd_le (by decide) (by decide : Odd 1),
    evenCoeffC_even_le (by decide) (by decide) (by decide : Even 2),
    evenCoeffC_odd_le (by decide) (by decide : Odd 3),
    evenCoeffC_even_le (by decide) (by decide) (by decide : Even 4),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide),
    evenCoeffC_gt_le (by decide) (by decide), evenCoeffC_gt_le (by decide) (by decide),
    evenCoeffC_gt_le (by decide) (by decide)]
  norm_num [nat_fact_zero, nat_fact_one, nat_fact_two, nat_fact_three, nat_fact_four,
    nat_fact_five, nat_fact_six, nat_fact_eight, nat_fact_ten, nat_fact_twelve, nat_fact_thirteen,
    nat_fact_fourteen, nat_fact_fifteen, nat_fact_sixteen, nat_fact_seventeen, nat_fact_eighteen,
    nat_dfact_five, nat_dfact_seven, nat_dfact_nine, nat_dfact_eleven]
  ring

/-- Explicit polynomial `j_8(X) = X (((4 X)^4 + 9 (4 X)^3 + 27 (4 X)^2 + 30 (4 X) + 9)^2 - 1)`. -/
theorem polyJ_eight :
    polyJ 8 =
      X * (((4 * X) ^ 4 + 9 * (4 * X) ^ 3 + 27 * (4 * X) ^ 2 + 30 * (4 * X) + 9) ^ 2 - 1) := by
  rw [polyJ_def, polyC_eight]; ring

/-- Shifted polynomial identities for `j_8(X)`. -/
theorem add_polyJ_eight :
    X + polyJ 8 =
        X * ((4 * X) ^ 4 + 9 * (4 * X) ^ 3 + 27 * (4 * X) ^ 2 + 30 * (4 * X) + 9) ^ 2 ∧
      X + polyJ 8 + 1 =
        (X + 1) * ((4 * X) ^ 4 + 7 * (4 * X) ^ 3 + 15 * (4 * X) ^ 2 + 10 * (4 * X) + 1) ^ 2 := by
  rw [polyJ_eight]; constructor <;> ring

/-- Counterexample at `k = 1` refuting the Section 6 display (`main.tex:1658`) printing `k_8` on
the left-hand side of the `k_8 - k` formula, paired with the exact identity for `x + j_8(x)`. -/
theorem polyK8_step_paper_counterexample :
    1 + (polyJ 8).eval 1 ≠
        1 * (((4 * 1) ^ 4 + 9 * (4 * 1) ^ 3 + 27 * (4 * 1) ^ 2 + 30 * (4 * 1) + 9) ^ 2 - 1) ∧
      ∀ x : ℚ,
        x + (polyJ 8).eval x =
          x * ((4 * x) ^ 4 + 9 * (4 * x) ^ 3 + 27 * (4 * x) ^ 2 + 30 * (4 * x) + 9) ^ 2 := by
  rw [polyJ_eight]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
    norm_num
  · simp only [eval_mul, eval_sub, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
    ring

/-! ### Coefficient-equating system and cubic derivation for `i = 3` -/

/-- Over any commutative ring `R`, the `i = 3` polynomial identity
`X (X + 1) (a₁ X + a₀)^2 + 1 = (b₂ X^2 + b₁ X + b₀)^2` is equivalent to the five-equation
coefficient system for `X^0, X^1, X^2, X^3, X^4`. -/
theorem i3_ansatz_eq_iff_coeff_system {R : Type*} [CommRing R] (a₀ a₁ b₀ b₁ b₂ : R) :
    X * (X + 1) * (C a₁ * X + C a₀) ^ 2 + 1 = (C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2 ↔
      b₀ ^ 2 = 1 ∧
        a₀ ^ 2 = 2 * b₁ * b₀ ∧
        2 * a₁ * a₀ + a₀ ^ 2 = 2 * b₂ * b₀ + b₁ ^ 2 ∧
        2 * a₁ * a₀ + a₁ ^ 2 = 2 * b₂ * b₁ ∧
        a₁ ^ 2 = b₂ ^ 2 := by
  have hL : X * (X + 1) * (C a₁ * X + C a₀) ^ 2 + 1 =
      C (a₁ ^ 2) * X ^ 4 + C (2 * a₁ * a₀ + a₁ ^ 2) * X ^ 3 +
        C (2 * a₁ * a₀ + a₀ ^ 2) * X ^ 2 + C (a₀ ^ 2) * X + C 1 := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  have hR : (C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2 =
      C (b₂ ^ 2) * X ^ 4 + C (2 * b₂ * b₁) * X ^ 3 +
        C (2 * b₂ * b₀ + b₁ ^ 2) * X ^ 2 + C (2 * b₁ * b₀) * X + C (b₀ ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hL, hR]
  constructor
  · intro h
    have hc0 := congrArg (fun p ↦ p.coeff 0) h
    have hc1 := congrArg (fun p ↦ p.coeff 1) h
    have hc2 := congrArg (fun p ↦ p.coeff 2) h
    have hc3 := congrArg (fun p ↦ p.coeff 3) h
    have hc4 := congrArg (fun p ↦ p.coeff 4) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      mul_ite, mul_one, mul_zero] at hc0 hc1 hc2 hc3 hc4
    norm_num at hc0 hc1 hc2 hc3 hc4
    exact ⟨hc0.symm, hc1, hc2, hc3, hc4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rw [← h0, ← h1, ← h2, ← h3, ← h4]

/-- Factorization `a₀^3 - 8 a₀^2 + 20 a₀ - 16 = (a₀ - 2)^2 (a₀ - 4)` and root classification over
`ℚ`, together with the degenerate `a₀ = 2` specialization `(2, 0, 1, 2, 0)` (`i = 1`). -/
theorem i3_cubic_factorization_and_roots (a₀ : ℚ) :
    a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16 = (a₀ - 2) ^ 2 * (a₀ - 4) ∧
      (a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16 = 0 ↔ a₀ = 2 ∨ a₀ = 4) ∧
      X * (X + 1) * (C (0 : ℚ) * X + C 2) ^ 2 + 1 = (2 * X + 1) ^ 2 := by
  have hfac : a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16 = (a₀ - 2) ^ 2 * (a₀ - 4) := by ring
  refine ⟨hfac, ?_, by simp only [map_zero, map_ofNat]; ring⟩
  rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]

/-- Over `ℚ`, imposing `b₀ = 1`, `b₂ = a₁`, and `a₁ ≠ 0` on the `i = 3` coefficient system yields
`b₁ = a₀^2 / 2`, `2 a₁ (a₀ - 1) = a₀^4 / 4 - a₀^2`, `a₁ = a₀^2 - 2 a₀`, the cubic equation
`a₀^3 - 8 a₀^2 + 20 a₀ - 16 = 0`, and uniquely forces `(a₀, a₁, b₁, b₂) = (4, 8, 8, 8)`. -/
theorem i3_coeff_system_cubic_derivation_rat {a₀ a₁ b₀ b₁ b₂ : ℚ}
    (h1 : a₀ ^ 2 = 2 * b₁ * b₀)
    (h2 : 2 * a₁ * a₀ + a₀ ^ 2 = 2 * b₂ * b₀ + b₁ ^ 2)
    (h3 : 2 * a₁ * a₀ + a₁ ^ 2 = 2 * b₂ * b₁)
    (hb₀ : b₀ = 1) (hb₂ : b₂ = a₁) (ha₁ : a₁ ≠ 0) :
    b₁ = a₀ ^ 2 / 2 ∧
      2 * a₁ * (a₀ - 1) = a₀ ^ 4 / 4 - a₀ ^ 2 ∧
      a₁ = a₀ ^ 2 - 2 * a₀ ∧
      a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16 = 0 ∧
      a₀ = 4 ∧ a₁ = 8 ∧ b₁ = 8 ∧ b₂ = 8 := by
  have hb₁ : b₁ = a₀ ^ 2 / 2 := by rw [hb₀] at h1; linarith
  have hrel2 : 2 * a₁ * (a₀ - 1) = a₀ ^ 4 / 4 - a₀ ^ 2 := by
    rw [hb₀, hb₂, hb₁] at h2; linarith
  have ha₁_mul : a₁ * (a₁ - (a₀ ^ 2 - 2 * a₀)) = 0 := by
    rw [hb₂, hb₁] at h3
    calc
      a₁ * (a₁ - (a₀ ^ 2 - 2 * a₀)) = (2 * a₁ * a₀ + a₁ ^ 2) - 2 * a₁ * (a₀ ^ 2 / 2) := by ring
      _ = 0 := sub_eq_zero.mpr h3
  have ha₁_eq : a₁ = a₀ ^ 2 - 2 * a₀ := by
    rcases mul_eq_zero.mp ha₁_mul with h0 | hsub
    · exact absurd h0 ha₁
    · linarith
  have ha₀_ne : a₀ ≠ 0 := by
    rintro rfl; apply ha₁; linarith
  have hquartic : a₀ * (a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16) = 0 := by
    rw [ha₁_eq] at hrel2; linarith
  have hcubic : a₀ ^ 3 - 8 * a₀ ^ 2 + 20 * a₀ - 16 = 0 :=
    (mul_eq_zero.mp hquartic).resolve_left ha₀_ne
  have hroots := (i3_cubic_factorization_and_roots a₀).2.1.mp hcubic
  have ha₀_four : a₀ = 4 := by
    rcases hroots with rfl | h4
    · exfalso; apply ha₁; linarith
    · exact h4
  refine ⟨hb₁, hrel2, ha₁_eq, hcubic, ha₀_four, ?_, ?_, ?_⟩
  · rw [ha₁_eq, ha₀_four]; norm_num
  · rw [hb₁, ha₀_four]; norm_num
  · rw [hb₂, ha₁_eq, ha₀_four]; norm_num

/-- Among positive integers `a₀, a₁, b₀, b₁, b₂ : ℤ`, the negative branch `b₂ = -a₁` is impossible
and `(4, 8, 1, 8, 8)` is the unique solution of the `i = 3` polynomial equation. -/
theorem i3_coeff_system_pos_int_unique (a₀ a₁ b₀ b₁ b₂ : ℤ) :
    ((0 < a₁ ∧ 0 < b₂ → b₂ ≠ -a₁) ∧
      ((0 < a₀ ∧ 0 < a₁ ∧ 0 < b₀ ∧ 0 < b₁ ∧ 0 < b₂ ∧
          X * (X + 1) * (C a₁ * X + C a₀) ^ 2 + 1 = (C b₂ * X ^ 2 + C b₁ * X + C b₀) ^ 2) ↔
        (a₀ = 4 ∧ a₁ = 8 ∧ b₀ = 1 ∧ b₁ = 8 ∧ b₂ = 8))) := by
  refine ⟨fun ⟨ha₁, hb₂⟩ hneg ↦ by omega, ?_⟩
  rw [i3_ansatz_eq_iff_coeff_system]
  constructor
  · rintro ⟨ha₀, ha₁, hb₀, hb₁, hb₂, h0, h1, h2, h3, h4⟩
    have hb₀1 : b₀ = 1 := by
      have : (b₀ - 1) * (b₀ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hm | hp <;> omega
    have hb₂_eq : b₂ = a₁ := by
      have : (b₂ - a₁) * (b₂ + a₁) = 0 := by linarith
      rcases mul_eq_zero.mp this with hm | hp <;> omega
    have h1q : (a₀ : ℚ) ^ 2 = 2 * (b₁ : ℚ) * (b₀ : ℚ) := by exact_mod_cast h1
    have h2q : 2 * (a₁ : ℚ) * a₀ + (a₀ : ℚ) ^ 2 = 2 * b₂ * b₀ + (b₁ : ℚ) ^ 2 := by
      exact_mod_cast h2
    have h3q : 2 * (a₁ : ℚ) * a₀ + (a₁ : ℚ) ^ 2 = 2 * b₂ * b₁ := by exact_mod_cast h3
    have ha₁q : (a₁ : ℚ) ≠ 0 := by exact_mod_cast ha₁.ne'
    obtain ⟨_, _, _, _, ha₀4, ha₁8, hb₁8, hb₂8⟩ :=
      i3_coeff_system_cubic_derivation_rat h1q h2q h3q
        (by exact_mod_cast hb₀1) (by exact_mod_cast hb₂_eq) ha₁q
    exact ⟨by exact_mod_cast ha₀4, by exact_mod_cast ha₁8, hb₀1,
      by exact_mod_cast hb₁8, by exact_mod_cast hb₂8⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    norm_num

/-- Counterexample at `k = 1` to the coefficient typo `8 k (k + 1) (2k + 1)^2 + 1 =
(8k^2 + 8k + 1)^2` (`145 ≠ 289`) in the `i = 3` summary line, paired with the repaired identity
`16 k (k + 1) (2k + 1)^2 + 1 = (8k^2 + 8k + 1)^2`. -/
theorem i3_cubic_conclusion_paper_counterexample :
    8 * 1 * (1 + 1) * (2 * 1 + 1) ^ 2 + 1 ≠ (8 * 1 ^ 2 + 8 * 1 + 1) ^ 2 := by
  decide

/-- Repaired concluding identity `16 k (k + 1) (2k + 1)^2 + 1 = (8k^2 + 8k + 1)^2` for `i = 3`. -/
theorem i3_cubic_conclusion_repaired (k : ℕ) :
    16 * k * (k + 1) * (2 * k + 1) ^ 2 + 1 = (8 * k ^ 2 + 8 * k + 1) ^ 2 := by
  ring

/-! ### Explicit perfect-square `quadraticNumber` identities `Π_1 … Π_8` -/

/-- Evaluation of `polyJ 1` on `ℕ`. -/
theorem eval_polyJ_one_natCast (k : ℕ) :
    (polyJ 1).eval (k : ℚ) = ((k * (4 * k + 3) : ℕ) : ℚ) := by
  rw [polyJ_one]
  simp only [eval_mul, eval_add, eval_X, eval_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]

/-- Perfect-square identity `Π_1(k) = Π(k, k(4k + 3)) = [2 k (k + 1) (2k + 1)]^2` (`i = 1`). -/
theorem pi1_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k (k * (4 * k + 3)) = (2 * k * (k + 1) * (2 * k + 1)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Evaluation of `polyJ 2` on `ℕ`. -/
theorem eval_polyJ_two_natCast (k : ℕ) :
    (polyJ 2).eval (k : ℚ) = ((8 * k * (k + 1) * (2 * k + 1) : ℕ) : ℚ) := by
  rw [polyJ_two]
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  push_cast; ring

/-- Perfect-square identity `Π_2(k) = [k (k + 1) (4k + 1) (4k + 3)]^2` (`i = 2`). -/
theorem pi2_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k (8 * k * (k + 1) * (2 * k + 1)) =
      (k * (k + 1) * (4 * k + 1) * (4 * k + 3)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Evaluation of `polyJ 3` on `ℕ`. -/
theorem eval_polyJ_three_natCast (k : ℕ) :
    (polyJ 3).eval (k : ℚ) =
      ((k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5) : ℕ) : ℚ) := by
  rw [polyJ_three]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat]
  push_cast; ring

/-- Perfect-square identity `Π_3(k) = [4 k (k + 1) (2k + 1) (8k^2 + 8k + 1)]^2` (`i = 3`). -/
theorem pi3_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k (k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5)) =
      (4 * k * (k + 1) * (2 * k + 1) * (8 * k ^ 2 + 8 * k + 1)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Counterexample at `k = 1` (`j_3(1) = 287`) to `k + j_3(k) = 8 √Π_1(k)` (`288 ≠ 96`), together
with the repaired relation `k + j_3(k) = 8 (2k + 1) √Π_1(k)`. -/
theorem polyJ3_step_paper_counterexample :
    (polyJ 3).eval 1 = 287 ∧
      (1 + 287 : ℕ) ≠ 8 * (2 * 1 * (1 + 1) * (2 * 1 + 1)) ∧
      ∀ k : ℕ, k + k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5) =
        8 * (2 * k + 1) * (2 * k * (k + 1) * (2 * k + 1)) := by
  refine ⟨?_, by decide, fun k ↦ by ring⟩
  have h := eval_polyJ_three_natCast 1
  norm_num at h
  exact h

/-- Evaluation of `polyJ 4` on `ℕ`. -/
theorem eval_polyJ_four_natCast (k : ℕ) :
    (polyJ 4).eval (k : ℚ) =
      ((8 * k * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 3) : ℕ) : ℚ) := by
  rw [polyJ_four]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  push_cast; ring

/-- Perfect-square identity `Π_4(k) = [k (k + 1) ((4k)^2 + 3(4k) + 1) ((4k)^2 + 5(4k) + 5)]^2`. -/
theorem pi4_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k (8 * k * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 3)) =
      (k * (k + 1) * ((4 * k) ^ 2 + 3 * (4 * k) + 1) *
        ((4 * k) ^ 2 + 5 * (4 * k) + 5)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Evaluation of `polyJ 5` on `ℕ`. -/
theorem eval_polyJ_five_natCast (k : ℕ) :
    (polyJ 5).eval (k : ℚ) =
      ((k * (16 * k ^ 2 + 20 * k + 5) * (64 * k ^ 3 + 112 * k ^ 2 + 56 * k + 7) : ℕ) : ℚ) := by
  rw [polyJ_five]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_ofNat]
  push_cast; ring

/-- Perfect-square identity `Π_5(k) = [2 k (k + 1) (2k + 1) (4k + 1) (4k + 3) (16k^2 + 16k + 1)]^2`.
-/
theorem pi5_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k
        (k * (16 * k ^ 2 + 20 * k + 5) * (64 * k ^ 3 + 112 * k ^ 2 + 56 * k + 7)) =
      (2 * k * (k + 1) * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) *
        (16 * k ^ 2 + 16 * k + 1)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Evaluation of `polyJ 6` on `ℕ`. -/
theorem eval_polyJ_six_natCast (k : ℕ) :
    (polyJ 6).eval (k : ℚ) =
      ((16 * k * (k + 1) * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) *
        (8 * k ^ 2 + 8 * k + 1) : ℕ) : ℚ) := by
  rw [polyJ_six]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  push_cast; ring

/-- Perfect-square identity `Π_6(k)` (`i = 6`). -/
theorem pi6_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k
        (16 * k * (k + 1) * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) * (8 * k ^ 2 + 8 * k + 1)) =
      (k * (k + 1) * ((4 * k) ^ 3 + 5 * (4 * k) ^ 2 + 6 * (4 * k) + 1) *
        ((4 * k) ^ 3 + 7 * (4 * k) ^ 2 + 14 * (4 * k) + 7)) ^ 2 := by
  rw [quadraticNumber_def]; ring

/-- Evaluation of `polyJ 7` on `ℕ` (well-defined without `ℕ`-subtraction truncation since
`1 ≤ 64 (k + 1) (16k^3 + 24k^2 + 10k + 1)^2` for all `k : ℕ`). -/
theorem eval_polyJ_seven_natCast (k : ℕ) :
    (polyJ 7).eval (k : ℚ) =
      ((k * (64 * (k + 1) * (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 - 1) : ℕ) : ℚ) := by
  have hge : 1 ≤ 64 * (k + 1) * (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 := by
    have h1 : 1 ≤ k + 1 := Nat.succ_pos k
    have h2 : 1 ≤ (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 := by
      have : 1 ≤ 16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1 := by omega
      nlinarith
    nlinarith
  rw [polyJ_seven]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [Nat.cast_mul, Nat.cast_sub hge]
  push_cast; ring

/-- Counterexample at `k = 1` (`j_7(1) = 332927`) showing that the printed formula for `Π_7`
omitting the factor `8` inside `[8 k (k + 1) ⋯]^2` fails (`quadraticNumber 1 332927 ≠
(1 * 2 * 3 * 17 * 577)^2`, off by a factor of `64`). -/
theorem pi7_paper_formula_counterexample :
    (polyJ 7).eval 1 = 332927 ∧
      quadraticNumber 1 332927 ≠ (1 * 2 * 3 * 17 * 577) ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := eval_polyJ_seven_natCast 1
    norm_num at h
    exact h
  · rw [quadraticNumber_def]; decide

/-- Repaired perfect-square identity `Π_7(k) = [8 k (k + 1) (2k + 1) (8k^2 + 8k + 1)
(128k^4 + 256k^3 + 160k^2 + 32k + 1)]^2` (`i = 7`). -/
theorem pi7_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k (k * (64 * (k + 1) * (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 - 1)) =
      (8 * k * (k + 1) * (2 * k + 1) * (8 * k ^ 2 + 8 * k + 1) *
        (128 * k ^ 4 + 256 * k ^ 3 + 160 * k ^ 2 + 32 * k + 1)) ^ 2 := by
  have hge : 1 ≤ 64 * (k + 1) * (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 := by
    have : 1 ≤ 16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1 := by omega
    nlinarith
  have hq : ((quadraticNumber k
      (k * (64 * (k + 1) * (16 * k ^ 3 + 24 * k ^ 2 + 10 * k + 1) ^ 2 - 1)) : ℕ) : ℤ) =
      (((8 * k * (k + 1) * (2 * k + 1) * (8 * k ^ 2 + 8 * k + 1) *
        (128 * k ^ 4 + 256 * k ^ 3 + 160 * k ^ 2 + 32 * k + 1)) ^ 2 : ℕ) : ℤ) := by
    rw [quadraticNumber_def]
    push_cast [Nat.cast_sub hge]
    ring
  exact_mod_cast hq

/-- Evaluation of `polyJ 8` on `ℕ` (well-defined without `ℕ`-subtraction truncation). -/
theorem eval_polyJ_eight_natCast (k : ℕ) :
    (polyJ 8).eval (k : ℚ) =
      ((k * (((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9) ^ 2 -
        1) : ℕ) : ℚ) := by
  have hge : 1 ≤ ((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9) ^ 2 := by
    have : 9 ≤ (4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9 := by omega
    nlinarith
  rw [polyJ_eight]
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [Nat.cast_mul, Nat.cast_sub hge]
  push_cast; ring

/-- Perfect-square identity `Π_8(k)` (`i = 8`). -/
theorem pi8_quadraticNumber_eq_sq (k : ℕ) :
    quadraticNumber k
        (k * (((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9) ^ 2 - 1)) =
      (k * (k + 1) * ((4 * k) ^ 4 + 7 * (4 * k) ^ 3 + 15 * (4 * k) ^ 2 + 10 * (4 * k) + 1) *
        ((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9)) ^ 2 := by
  have hge : 1 ≤ ((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9) ^ 2 := by
    have : 9 ≤ (4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9 := by omega
    nlinarith
  have hq : ((quadraticNumber k
      (k * (((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9) ^ 2 -
        1)) : ℕ) : ℤ) =
      (((k * (k + 1) * ((4 * k) ^ 4 + 7 * (4 * k) ^ 3 + 15 * (4 * k) ^ 2 + 10 * (4 * k) + 1) *
        ((4 * k) ^ 4 + 9 * (4 * k) ^ 3 + 27 * (4 * k) ^ 2 + 30 * (4 * k) + 9)) ^ 2 : ℕ) : ℤ) := by
    rw [quadraticNumber_def]
    push_cast [Nat.cast_sub hge]
    ring
  exact_mod_cast hq

/-! ### Integer root classifications (`1 ≤ i ≤ 5`) and `i = 1` interval-sum identities -/

/-- Exact integer roots `n' = 2k(k + 1)(4k + 1)` and `n'' = -2k(k + 1)` of `EqualIntervalSumSq`
for `i = 1` (`j_1(k) = k(4k + 3)`, `m = 0`). -/
theorem equalIntervalSumSq_j1_iff (k : ℕ) (n : ℤ) :
    EqualIntervalSumSq ((k * (4 * k + 3) : ℕ) : ℤ) 0 (k : ℤ) n ↔
      n = 2 * (k : ℤ) * (k + 1) * (4 * k + 1) ∨ n = -2 * (k : ℤ) * (k + 1) := by
  rw [equalIntervalSumSq_mZero_iff_of_sq (pi1_quadraticNumber_eq_sq k) n]
  push_cast
  have h1 : (k : ℤ) * (k + k * (4 * k + 3)) + 2 * k * (k + 1) * (2 * k + 1) =
      2 * (k : ℤ) * (k + 1) * (4 * k + 1) := by ring
  have h2 : (k : ℤ) * (k + k * (4 * k + 3)) - 2 * k * (k + 1) * (2 * k + 1) =
      -2 * (k : ℤ) * (k + 1) := by ring
  rw [h1, h2]

/-- Exact integer roots `n' = k(4k + 3)(8k^2 + 8k + 1)` and `n'' = -k(2k + 1)(4k + 3)` for `i = 2`.
-/
theorem equalIntervalSumSq_j2_iff (k : ℕ) (n : ℤ) :
    EqualIntervalSumSq ((8 * k * (k + 1) * (2 * k + 1) : ℕ) : ℤ) 0 (k : ℤ) n ↔
      n = (k : ℤ) * (4 * k + 3) * (8 * k ^ 2 + 8 * k + 1) ∨
        n = -(k : ℤ) * (2 * k + 1) * (4 * k + 3) := by
  rw [equalIntervalSumSq_mZero_iff_of_sq (pi2_quadraticNumber_eq_sq k) n]
  push_cast
  have h1 : (k : ℤ) * (k + 8 * k * (k + 1) * (2 * k + 1)) +
      k * (k + 1) * (4 * k + 1) * (4 * k + 3) =
      (k : ℤ) * (4 * k + 3) * (8 * k ^ 2 + 8 * k + 1) := by ring
  have h2 : (k : ℤ) * (k + 8 * k * (k + 1) * (2 * k + 1)) -
      k * (k + 1) * (4 * k + 1) * (4 * k + 3) =
      -(k : ℤ) * (2 * k + 1) * (4 * k + 3) := by ring
  rw [h1, h2]

/-- Exact integer roots `n' = 4k(k + 1)(2k + 1)(16k^2 + 12k + 1)` and
`n'' = -4k(k + 1)(2k + 1)(4k + 1)` for `i = 3`. -/
theorem equalIntervalSumSq_j3_iff (k : ℕ) (n : ℤ) :
    EqualIntervalSumSq ((k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5) : ℕ) : ℤ) 0 (k : ℤ) n ↔
      n = 4 * (k : ℤ) * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 12 * k + 1) ∨
        n = -4 * (k : ℤ) * (k + 1) * (2 * k + 1) * (4 * k + 1) := by
  rw [equalIntervalSumSq_mZero_iff_of_sq (pi3_quadraticNumber_eq_sq k) n]
  push_cast
  have h1 : (k : ℤ) * (k + k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5)) +
      4 * k * (k + 1) * (2 * k + 1) * (8 * k ^ 2 + 8 * k + 1) =
      4 * (k : ℤ) * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 12 * k + 1) := by ring
  have h2 : (k : ℤ) * (k + k * (4 * k + 3) * (16 * k ^ 2 + 20 * k + 5)) -
      4 * k * (k + 1) * (2 * k + 1) * (8 * k ^ 2 + 8 * k + 1) =
      -4 * (k : ℤ) * (k + 1) * (2 * k + 1) * (4 * k + 1) := by ring
  rw [h1, h2]

/-- Exact integer roots `n' = k(2k + 1)(16k^2 + 16k + 1)(16k^2 + 20k + 5)` and
`n'' = -k(8k^2 + 8k + 1)(16k^2 + 20k + 5)` for `i = 4`. -/
theorem equalIntervalSumSq_j4_iff (k : ℕ) (n : ℤ) :
    EqualIntervalSumSq
        ((8 * k * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 3) : ℕ) : ℤ) 0 (k : ℤ) n ↔
      n = (k : ℤ) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 1) * (16 * k ^ 2 + 20 * k + 5) ∨
        n = -(k : ℤ) * (8 * k ^ 2 + 8 * k + 1) * (16 * k ^ 2 + 20 * k + 5) := by
  rw [equalIntervalSumSq_mZero_iff_of_sq (pi4_quadraticNumber_eq_sq k) n]
  push_cast
  have h1 : (k : ℤ) * (k + 8 * k * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 3)) +
      k * (k + 1) * ((4 * k) ^ 2 + 3 * (4 * k) + 1) * ((4 * k) ^ 2 + 5 * (4 * k) + 5) =
      (k : ℤ) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 1) * (16 * k ^ 2 + 20 * k + 5) := by ring
  have h2 : (k : ℤ) * (k + 8 * k * (k + 1) * (2 * k + 1) * (16 * k ^ 2 + 16 * k + 3)) -
      k * (k + 1) * ((4 * k) ^ 2 + 3 * (4 * k) + 1) * ((4 * k) ^ 2 + 5 * (4 * k) + 5) =
      -(k : ℤ) * (8 * k ^ 2 + 8 * k + 1) * (16 * k ^ 2 + 20 * k + 5) := by ring
  rw [h1, h2]

/-- Exact integer roots `n' = 2k(k + 1)(4k + 1)(4k + 3)(64k^3 + 80k^2 + 24k + 1)` and
`n'' = -2k(k + 1)(4k + 1)(4k + 3)(16k^2 + 12k + 1)` for `i = 5`. -/
theorem equalIntervalSumSq_j5_iff (k : ℕ) (n : ℤ) :
    EqualIntervalSumSq
        ((k * (16 * k ^ 2 + 20 * k + 5) * (64 * k ^ 3 + 112 * k ^ 2 + 56 * k + 7) : ℕ) : ℤ)
        0 (k : ℤ) n ↔
      n = 2 * (k : ℤ) * (k + 1) * (4 * k + 1) * (4 * k + 3) *
          (64 * k ^ 3 + 80 * k ^ 2 + 24 * k + 1) ∨
        n = -2 * (k : ℤ) * (k + 1) * (4 * k + 1) * (4 * k + 3) *
          (16 * k ^ 2 + 12 * k + 1) := by
  rw [equalIntervalSumSq_mZero_iff_of_sq (pi5_quadraticNumber_eq_sq k) n]
  push_cast
  have h1 : (k : ℤ) * (k + k * (16 * k ^ 2 + 20 * k + 5) *
        (64 * k ^ 3 + 112 * k ^ 2 + 56 * k + 7)) +
      2 * k * (k + 1) * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) * (16 * k ^ 2 + 16 * k + 1) =
      2 * (k : ℤ) * (k + 1) * (4 * k + 1) * (4 * k + 3) *
        (64 * k ^ 3 + 80 * k ^ 2 + 24 * k + 1) := by ring
  have h2 : (k : ℤ) * (k + k * (16 * k ^ 2 + 20 * k + 5) *
        (64 * k ^ 3 + 112 * k ^ 2 + 56 * k + 7)) -
      2 * k * (k + 1) * (2 * k + 1) * (4 * k + 1) * (4 * k + 3) * (16 * k ^ 2 + 16 * k + 1) =
      -2 * (k : ℤ) * (k + 1) * (4 * k + 1) * (4 * k + 3) * (16 * k ^ 2 + 12 * k + 1) := by ring
  rw [h1, h2]

private lemma intervalSumSq_add_zero_add (a k : ℤ) :
    intervalSumSq a (a + k) = ∑ t ∈ Finset.Icc (0 : ℤ) k, (a + t) ^ 2 := by
  rw [intervalSumSq_def]
  refine Finset.sum_bij (fun x _ ↦ x - a) ?_ ?_ ?_ (fun x _ ↦ by ring)
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x₁ _ x₂ _ h; omega
  · intro y hy; refine ⟨a + y, ?_, by ring⟩; simp only [Finset.mem_Icc] at hy ⊢; omega

/-- First consecutive-square sum identity for `i = 1` (`n' = 2k(k + 1)(4k + 1)`):
`∑_{t = 0}^k (2k(k + 1)(4k + 1) + t)^2 = ∑_{t = 1}^k (2k(k + 1)(4k + 3) + t)^2` (`0 ≤ k`). -/
theorem i1_pos_root_sum_Icc {k : ℤ} (hk : 0 ≤ k) :
    intervalSumSq (2 * k * (k + 1) * (4 * k + 1)) (2 * k * (k + 1) * (4 * k + 1) + k) =
        intervalSumSq (2 * k * (k + 1) * (4 * k + 3) + 1) (2 * k * (k + 1) * (4 * k + 3) + k) ∧
      ∑ t ∈ Finset.Icc (0 : ℤ) k, (2 * k * (k + 1) * (4 * k + 1) + t) ^ 2 =
        ∑ t ∈ Finset.Icc (1 : ℤ) k, (2 * k * (k + 1) * (4 * k + 3) + t) ^ 2 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hsol : EqualIntervalSumSq ((m * (4 * m + 3) : ℕ) : ℤ) 0 (m : ℤ)
      (2 * (m : ℤ) * (m + 1) * (4 * m + 1)) :=
    (equalIntervalSumSq_j1_iff m _).mpr (Or.inl rfl)
  rw [equalIntervalSumSq_def] at hsol
  have hint :
      intervalSumSq (2 * (m : ℤ) * (m + 1) * (4 * m + 1))
          (2 * (m : ℤ) * (m + 1) * (4 * m + 1) + m) =
        intervalSumSq (2 * (m : ℤ) * (m + 1) * (4 * m + 3) + 1)
          (2 * (m : ℤ) * (m + 1) * (4 * m + 3) + m) := by
    push_cast at hsol
    convert hsol using 2 <;> ring
  refine ⟨hint, ?_⟩
  rw [← intervalSumSq_add_zero_add, ← intervalSumSq_add_one_add]
  exact hint

/-- Second consecutive-square sum identity for `i = 1` (`n'' = -2k(k + 1)`):
`∑_{t = 0}^k (-2k(k + 1) + t)^2 = ∑_{t = 1}^k (2k(k + 1) + t)^2` (`0 ≤ k`). -/
theorem i1_neg_root_sum_Icc {k : ℤ} (hk : 0 ≤ k) :
    intervalSumSq (-2 * k * (k + 1)) (-2 * k * (k + 1) + k) =
        intervalSumSq (2 * k * (k + 1) + 1) (2 * k * (k + 1) + k) ∧
      ∑ t ∈ Finset.Icc (0 : ℤ) k, (-2 * k * (k + 1) + t) ^ 2 =
        ∑ t ∈ Finset.Icc (1 : ℤ) k, (2 * k * (k + 1) + t) ^ 2 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hsol : EqualIntervalSumSq ((m * (4 * m + 3) : ℕ) : ℤ) 0 (m : ℤ)
      (-2 * (m : ℤ) * (m + 1)) :=
    (equalIntervalSumSq_j1_iff m _).mpr (Or.inr rfl)
  rw [equalIntervalSumSq_def] at hsol
  have hint :
      intervalSumSq (-2 * (m : ℤ) * (m + 1)) (-2 * (m : ℤ) * (m + 1) + m) =
        intervalSumSq (2 * (m : ℤ) * (m + 1) + 1) (2 * (m : ℤ) * (m + 1) + m) := by
    push_cast at hsol
    convert hsol using 2 <;> ring
  refine ⟨hint, ?_⟩
  rw [← intervalSumSq_add_zero_add, ← intervalSumSq_add_one_add]
  exact hint

/-- Worked numerical specializations of the two `i = 1` consecutive-square identities for
`k = 1, 2, 3, 4`, attaining `(841, 25)`, `(35645, 365)`, `(393134, 2030)`, and `(2325630, 7230)`.
-/
theorem i1_examples_one_to_four :
    (intervalSumSq 20 21 = 841 ∧ intervalSumSq 29 29 = 841 ∧
        intervalSumSq (-4) (-3) = 25 ∧ intervalSumSq 5 5 = 25) ∧
      (intervalSumSq 108 110 = 35645 ∧ intervalSumSq 133 134 = 35645 ∧
        intervalSumSq (-12) (-10) = 365 ∧ intervalSumSq 13 14 = 365) ∧
      (intervalSumSq 312 315 = 393134 ∧ intervalSumSq 361 363 = 393134 ∧
        intervalSumSq (-24) (-21) = 2030 ∧ intervalSumSq 25 27 = 2030) ∧
      (intervalSumSq 680 684 = 2325630 ∧ intervalSumSq 761 764 = 2325630 ∧
        intervalSumSq (-40) (-36) = 7230 ∧ intervalSumSq 41 44 = 7230) := by
  simp only [intervalSumSq_def]
  decide

/-- Counterexample documenting the arithmetic transcription slip `2,325,690` (for `2,325,630`) in
the positive-root `k = 4` example `680^2 + ⋯ + 684^2 = 761^2 + ⋯ + 764^2`. -/
theorem i1_example_k4_paper_counterexample :
    intervalSumSq 680 684 ≠ 2325690 ∧ intervalSumSq 761 764 ≠ 2325690 := by
  simp only [intervalSumSq_def]
  decide

end Papers.arxiv_2508_06598
