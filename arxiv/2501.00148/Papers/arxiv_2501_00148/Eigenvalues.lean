module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natig Atakishiyev, "On the eigenvectors of
   the 5D discrete Fourier transform number operator in Newtonian basis", arXiv:2501.00148 (v1),
   https://arxiv.org/abs/2501.00148v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00148.Intertwining
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Golden-Ratio Identities and Eigenvalues of the 5D Discrete Number Operator
  (`arXiv:2501.00148v1`)

This module derives the golden-ratio algebraic identities for $s_1, s_2, c_1, c_2$ and defines the
five eigenvalues $\lambda_0, \lambda_1, \lambda_2, \lambda_3, \lambda_4$ of the $5 \times 5$
discrete number operator $\mathcal{N}_5 = A_5^{\intercal} A_5$ (Section 3 of `arXiv:2501.00148v1`),
proving their positivity, product/ratio relations, and strict pairwise distinctness
$0 = \lambda_0 < \lambda_3 < \lambda_4 < \lambda_2 < \lambda_1$.

## Main declarations

* `Papers.arxiv_2501_00148.eigval`: the five distinct non-negative eigenvalues
  $\lambda_0, \lambda_1, \lambda_2, \lambda_3, \lambda_4$ of $\mathcal{N}_5$.
* `Papers.arxiv_2501_00148.eigval_pos`: $\lambda_k > 0$ for $k \ne 0$.
* `Papers.arxiv_2501_00148.eigval_injective`: the eigenvalues $\lambda_0, \dots, \lambda_4$ are
  pairwise distinct.

## Source correspondence

* Section 3 (`\label{lambda1}`--`\label{lambda4}`): `eigval`, `eigval_pos`,
  `eigval_two_mul_eigval_three`, `eigval_three_eq_s_two_div_c_one_sq`, `eigval_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00148

/-! ### Golden-ratio trigonometric reduction lemmas -/

/-- Golden-ratio quadratic identity $c_1^2 = 1 - c_1$. -/
theorem c_one_sq : c 1 ^ 2 = 1 - c 1 := by
  linear_combination (c 1) * c_one_add_c_two - c_one_mul_c_two

/-- Golden-ratio quadratic identity $c_2^2 = 1 - c_2$. -/
theorem c_two_sq : c 2 ^ 2 = 1 - c 2 := by
  linear_combination (c 2) * c_one_add_c_two - c_one_mul_c_two

/-- Difference identity $c_1 - c_2 = \sqrt{5}$. -/
theorem c_one_sub_c_two : c 1 - c 2 = Real.sqrt 5 := by
  have hsq : (c 1 - c 2) ^ 2 = 5 := by
    linear_combination (c 1 + c 2 - 1) * c_one_add_c_two - 4 * c_one_mul_c_two
  have hpos : 0 ≤ c 1 - c 2 := by linarith [c_one_pos, c_two_neg]
  rw [← Real.sqrt_sq hpos, hsq]

/-- Upper bound $c_1 < 1$. -/
theorem c_one_lt_one : c 1 < 1 := by
  have hsq : 0 < c 1 ^ 2 := sq_pos_of_pos c_one_pos
  linarith [c_one_sq]

/-- Lower bound $-2 < c_2$. -/
theorem neg_two_lt_c_two : -2 < c 2 := by
  linarith [c_one_add_c_two, c_one_lt_one]

/-- Upper bound $s_1 < 2$. -/
theorem s_one_lt_two : s 1 < 2 := by
  have hsq : s 1 ^ 2 < 4 := by linarith [s_one_sq, neg_two_lt_c_two]
  nlinarith [s_one_pos]

/-- Lower bound $1 < s_1$. -/
theorem one_lt_s_one : 1 < s 1 := by
  have hsq : 1 < s 1 ^ 2 := by linarith [s_one_sq, c_two_neg]
  nlinarith [s_one_pos]

/-- Upper bound $s_2 < 2$. -/
theorem s_two_lt_two : s 2 < 2 := by
  have hsq : s 2 ^ 2 < 4 := by linarith [s_two_sq, c_one_pos]
  nlinarith [s_two_pos]

/-- Product-difference identity $s_1 s_2 = c_1 - c_2$. -/
theorem s_one_mul_s_two_eq_c_sub : s 1 * s 2 = c 1 - c 2 := by
  rw [s_one_mul_s_two, c_one_sub_c_two]

/-- Product identity $s_1 c_2 = -(s_1 + s_2)$. -/
theorem s_one_mul_c_two : s 1 * c 2 = -(s 1 + s 2) := by
  linear_combination s 1 * c_one_add_c_two + s_two_eq_s_one_mul_c_one

/-- Product identity $s_2 c_1 = s_1 - s_2$. -/
theorem s_two_mul_c_one : s 2 * c 1 = s 1 - s 2 := by
  calc
    s 2 * c 1 = (s 1 * c 1) * c 1 := by rw [s_two_eq_s_one_mul_c_one]
    _ = s 1 * c 1 ^ 2 := by ring
    _ = s 1 * (1 - c 1) := by rw [c_one_sq]
    _ = s 1 - s 1 * c 1 := by ring
    _ = s 1 - s 2 := by rw [← s_two_eq_s_one_mul_c_one]

/-- Product identity $s_2 c_2 = -s_1$. -/
theorem s_two_mul_c_two : s 2 * c 2 = -s 1 := by
  calc
    s 2 * c 2 = (s 1 * c 1) * c 2 := by rw [s_two_eq_s_one_mul_c_one]
    _ = s 1 * (c 1 * c 2) := by ring
    _ = -s 1 := by rw [c_one_mul_c_two]; ring

/-! ### Eigenvalues $\lambda_0, \lambda_1, \lambda_2, \lambda_3, \lambda_4$ of $\mathcal{N}_5$ -/

/-- Eigenvalues $\lambda_0, \dots, \lambda_4$ of the $5\mathrm{D}$ discrete number operator
$\mathcal{N}_5 = A_5^{\intercal} A_5$ (`\label{lambda1}`--`\label{lambda4}`). -/
noncomputable def eigval : Fin 5 → ℝ
  | 0 => 0
  | 1 => (c 1 * (s 2 - 1) + 7) / 2
  | 2 => s 1 * (s 1 - c 2) / 2
  | 3 => s 1 * (s 1 + c 2) / 2
  | 4 => (7 - c 1 * (1 + s 2)) / 2

@[simp] lemma eigval_zero : eigval 0 = 0 := rfl
@[simp] lemma eigval_one : eigval 1 = (c 1 * (s 2 - 1) + 7) / 2 := rfl
@[simp] lemma eigval_two : eigval 2 = s 1 * (s 1 - c 2) / 2 := rfl
@[simp] lemma eigval_three : eigval 3 = s 1 * (s 1 + c 2) / 2 := rfl
@[simp] lemma eigval_four : eigval 4 = (7 - c 1 * (1 + s 2)) / 2 := rfl

lemma eigval_two_eq : eigval 2 = (2 - c 2 + s 1 + s 2) / 2 := by
  rw [eigval_two]
  linear_combination (1 / 2 : ℝ) * s_one_sq - (1 / 2 : ℝ) * s_one_mul_c_two

lemma eigval_three_eq : eigval 3 = (2 - c 2 - s 1 - s 2) / 2 := by
  rw [eigval_three]
  linear_combination (1 / 2 : ℝ) * s_one_sq + (1 / 2 : ℝ) * s_one_mul_c_two

/-- Strict positivity $0 < \lambda_1$. -/
theorem eigval_one_pos : 0 < eigval 1 := by
  rw [eigval_one]
  have h1 : 0 < c 1 * (s 2 - 1) := mul_pos c_one_pos (sub_pos.mpr one_lt_s_two)
  linarith

/-- Strict positivity $0 < \lambda_2$. -/
theorem eigval_two_pos : 0 < eigval 2 := by
  rw [eigval_two]
  have h1 : 0 < s 1 - c 2 := by linarith [s_one_pos, c_two_neg]
  exact div_pos (mul_pos s_one_pos h1) two_pos

/-- Strict positivity $0 < \lambda_3$. -/
theorem eigval_three_pos : 0 < eigval 3 := by
  rw [eigval_three_eq]
  have h1c1 : 1 + c 1 < s 1 := by
    have hsq : (1 + c 1) ^ 2 < s 1 ^ 2 := by
      have : (1 + c 1) ^ 2 = 2 + c 1 := by linear_combination c_one_sq
      linarith [s_one_sq, c_one_add_c_two]
    nlinarith [s_one_pos, c_one_pos]
  have hsum : s 1 + s 2 < 2 - c 2 := by
    have : s 1 + s 2 = s 1 * (1 + c 1) := by linear_combination s_two_eq_s_one_mul_c_one
    nlinarith [s_one_pos, s_one_sq]
  linarith

/-- Strict positivity $0 < \lambda_4$. -/
theorem eigval_four_pos : 0 < eigval 4 := by
  rw [eigval_four]
  have hprod : c 1 * (1 + s 2) < 1 * 3 := by
    nlinarith [c_one_pos, c_one_lt_one, s_two_pos, s_two_lt_two]
  linarith

/-- Strict positivity $0 < \lambda_k$ for all nonzero $k \in \{1, 2, 3, 4\}$
(`\label{lambda1}`--`\label{lambda4}`). -/
theorem eigval_pos {k : Fin 5} (hk : k ≠ 0) : 0 < eigval k := by
  fin_cases k
  · exact absurd rfl hk
  · exact eigval_one_pos
  · exact eigval_two_pos
  · exact eigval_three_pos
  · exact eigval_four_pos

/-- Product identity $\lambda_2 \lambda_3 = s_1^2 / 4$. -/
theorem eigval_two_mul_eigval_three : eigval 2 * eigval 3 = s 1 ^ 2 / 4 := by
  rw [eigval_two, eigval_three]
  calc
    (s 1 * (s 1 - c 2) / 2) * (s 1 * (s 1 + c 2) / 2)
        = s 1 ^ 2 * (s 1 ^ 2 - c 2 ^ 2) / 4 := by ring
    _ = s 1 ^ 2 * ((2 - c 2) - (1 - c 2)) / 4 := by rw [s_one_sq, c_two_sq]
    _ = s 1 ^ 2 / 4 := by ring

/-- Relation $2 c_1^2 \lambda_3 = s_2 (s_2 - 1)$. -/
theorem eigval_three_eq_s_two_div_c_one_sq :
    2 * c 1 ^ 2 * eigval 3 = s 2 * (s 2 - 1) := by
  rw [eigval_three]
  calc
    2 * c 1 ^ 2 * (s 1 * (s 1 + c 2) / 2)
        = (s 1 * c 1) * (s 1 * c 1 + c 1 * c 2) := by ring
    _ = s 2 * (s 2 - 1) := by rw [← s_two_eq_s_one_mul_c_one, c_one_mul_c_two]; ring

/-- The five eigenvalues $\lambda_0, \lambda_1, \lambda_2, \lambda_3, \lambda_4$ of $\mathcal{N}_5$
are pairwise distinct (`\label{lambda1}`--`\label{lambda4}`). -/
theorem eigval_injective : Function.Injective eigval := by
  intro i j hij
  have h03 : eigval 0 < eigval 3 := by rw [eigval_zero]; exact eigval_three_pos
  have hc1_half : (1 / 2 : ℝ) < c 1 := by nlinarith [c_one_sq, c_one_pos]
  have hc1_seven_tenths : c 1 < 7 / 10 := by nlinarith [c_one_sq, c_one_pos]
  have hs2_five_fourths : s 2 < 5 / 4 := by
    have hsq : s 2 ^ 2 < (5 / 4) ^ 2 := by linarith [s_two_sq, hc1_half]
    nlinarith [s_two_pos]
  have hs1_nine_fifths : (9 / 5 : ℝ) < s 1 := by
    have hsq : (9 / 5 : ℝ) ^ 2 < s 1 ^ 2 := by linarith [s_one_sq, c_one_add_c_two, hc1_half]
    nlinarith [s_one_pos]
  have hc1s2_add : c 1 * (1 + s 2) = c 1 + (s 1 - s 2) := by linear_combination s_two_mul_c_one
  have hc1s2_sub : c 1 * (s 2 - 1) = (s 1 - s 2) - c 1 := by linear_combination s_two_mul_c_one
  have h34 : eigval 3 < eigval 4 := by
    rw [eigval_three_eq, eigval_four, hc1s2_add]
    linarith [c_one_add_c_two, hc1_seven_tenths, one_lt_s_two]
  have h42 : eigval 4 < eigval 2 := by
    rw [eigval_four, eigval_two_eq, hc1s2_add]
    linarith [c_one_add_c_two, hc1_half, hs1_nine_fifths]
  have h21 : eigval 2 < eigval 1 := by
    rw [eigval_two_eq, eigval_one, hc1s2_sub]
    linarith [c_one_add_c_two, hc1_seven_tenths, hs2_five_fourths]
  have h04 : eigval 0 < eigval 4 := lt_trans h03 h34
  have h02 : eigval 0 < eigval 2 := lt_trans h04 h42
  have h01 : eigval 0 < eigval 1 := lt_trans h02 h21
  have h32 : eigval 3 < eigval 2 := lt_trans h34 h42
  have h31 : eigval 3 < eigval 1 := lt_trans h32 h21
  have h41 : eigval 4 < eigval 1 := lt_trans h42 h21
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij (by
        first
        | exact h03.ne | exact h04.ne | exact h02.ne | exact h01.ne
        | exact h03.ne' | exact h04.ne' | exact h02.ne' | exact h01.ne'
        | exact h34.ne | exact h32.ne | exact h31.ne
        | exact h34.ne' | exact h32.ne' | exact h31.ne'
        | exact h42.ne | exact h41.ne
        | exact h42.ne' | exact h41.ne'
        | exact h21.ne | exact h21.ne')

end Papers.arxiv_2501_00148
