module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Deora, Pinakpani Pal, "Efficient
   algorithm for linear diophantine equations in two variables", arXiv:2507.23216,
   https://arxiv.org/abs/2507.23216. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2507_23216.Algorithms

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theoretical Bit-Cost Comparison Between DEA-R and DEA-OPTD (Appendix 6.1)

This module formalizes the theoretical running-time comparison in Section 3.4 and Appendix 6.1
(`main.tex:394-473`) of Mayank Deora and Pinakpani Pal, *"Efficient algorithm for linear
diophantine equations in two variables"* (`arXiv:2507.23216`), together with concrete
non-degenerate witnesses and formalization-note witnesses:

* Strict positivity, strict monotonicity of the Euclidean remainder sequence, and strict
  non-vanishing / sign alternation of the `DEA-R` return values `deaRVal a b c m` for `a > b > 0`
  and `IsFirstSpecialIndex a b c i` with `2 ≤ i`.
* The Appendix 6.1 bit-cost model (`addCost`, `mulCost`, `deaOptdStepCost`, `deaRStepCost`) using
  base-2 logarithms (`Real.logb 2`).
* The complete algebraic equivalence chain from the starting bit-cost inequality
  (`main.tex:404-405`) through the exponential form (`main.tex:418-427`), Equation `cond15`
  (`main.tex:434-437`), and the squared form `cond16` / `cond17` (`main.tex:440-450`).
* Inequality `ineq17` (`main.tex:456-458`), the sign characterizations of the two factors
  `appendixAlpha` and `appendixBeta` (`main.tex:461-468`), and the sufficient conditions
  (`main.tex:464-471`) implying strict inequality in `cond17` and strictly lower per-step bit cost
  for `DEA-OPTD` over `DEA-R`.
* Concrete non-degenerate joint-hypothesis witnesses for both solvable sign regimes and unsolvable
  inputs, plus witnesses illustrating the Section 3.2 standing minimality condition in Lemma 1 and
  the minor cross-term duplication typo at `main.tex:463`.

## Main definitions

* `Papers.arxiv_2507_23216.addCost`, `Papers.arxiv_2507_23216.mulCost`
* `Papers.arxiv_2507_23216.deaOptdStepCost`, `Papers.arxiv_2507_23216.deaRStepCost`
* `Papers.arxiv_2507_23216.appendixAlpha`, `Papers.arxiv_2507_23216.appendixBeta`

## Main results

* `Papers.arxiv_2507_23216.deaRVal_mul_succ_neg`, `Papers.arxiv_2507_23216.deaRVal_ne_zero`
* `Papers.arxiv_2507_23216.stepCost_le_iff_exp`,
  `Papers.arxiv_2507_23216.stepCost_le_iff_cond15`,
  `Papers.arxiv_2507_23216.stepCost_le_iff_cond17`
* `Papers.arxiv_2507_23216.appendix_ineq17`
* `Papers.arxiv_2507_23216.appendixCrossTerm_pos_iff`
* `Papers.arxiv_2507_23216.cond17_of_alpha_sq_add_cross_nonneg`,
  `Papers.arxiv_2507_23216.cond17_of_opposite_signs`
-/

public section

namespace Papers.arxiv_2507_23216

/-! ### Positivity, monotonicity, and strict sign alternation for `a > b > 0` -/

/-- When `a > b > 0` and `a_{i+1} ≠ 0`, every active term `a_m` (`m ≤ i + 1`) is strictly
positive. -/
theorem euclidSeq_pos_of_le {a b : ℤ} (hb : 0 < b) (hab : b < a) {i m : ℕ}
    (hi : euclidSeq a b (i + 1) ≠ 0) (hm : m ≤ i + 1) : 0 < euclidSeq a b m := by
  induction m with
  | zero => simpa using lt_trans hb hab
  | succ m ih =>
    match m with
    | 0 => simpa using hb
    | k + 1 =>
      have hk_pos : 0 < euclidSeq a b (k + 1) := ih (by omega)
      have hk_ne : euclidSeq a b (k + 1) ≠ 0 := ne_of_gt hk_pos
      have hk2_ne : euclidSeq a b (k + 2) ≠ 0 := euclidSeq_ne_zero_of_le hi (by omega)
      rw [euclidSeq_add_two_of_ne_zero hk_ne] at hk2_ne ⊢
      have hnn : 0 ≤ (euclidSeq a b k).fmod (euclidSeq a b (k + 1)) :=
        Int.fmod_nonneg_of_pos _ hk_pos
      omega

/-- When `a > b > 0` and `a_{i+1} ≠ 0`, the Euclidean remainder sequence is strictly decreasing
up to index `i + 1`: `a_{m+1} < a_m` for every `m ≤ i`. -/
theorem euclidSeq_strictAnti_step {a b : ℤ} (hb : 0 < b) (hab : b < a) {i m : ℕ}
    (hi : euclidSeq a b (i + 1) ≠ 0) (hm : m ≤ i) :
    euclidSeq a b (m + 1) < euclidSeq a b m := by
  match m with
  | 0 => simpa using hab
  | k + 1 =>
    have hk_pos : 0 < euclidSeq a b (k + 1) := euclidSeq_pos_of_le hb hab hi (by omega)
    rw [euclidSeq_add_two_of_ne_zero (ne_of_gt hk_pos)]
    exact Int.fmod_lt_of_pos _ hk_pos

/-- When `a > b > 0` and `a_{i+1} ≠ 0`, every active quotient `q_m` (`m ≤ i`) is at least `1`. -/
theorem one_le_euclidQuot_of_le {a b : ℤ} (hb : 0 < b) (hab : b < a) {i m : ℕ}
    (hi : euclidSeq a b (i + 1) ≠ 0) (hm : m ≤ i) : 1 ≤ euclidQuot a b m := by
  have hm1_pos : 0 < euclidSeq a b (m + 1) := euclidSeq_pos_of_le hb hab hi (by omega)
  have hm_lt : euclidSeq a b (m + 1) < euclidSeq a b m := euclidSeq_strictAnti_step hb hab hi hm
  have hdiv := euclidSeq_division (ne_of_gt hm1_pos)
  have hr_lt : euclidSeq a b (m + 2) < euclidSeq a b (m + 1) := by
    rw [euclidSeq_add_two_of_ne_zero (ne_of_gt hm1_pos)]
    exact Int.fmod_lt_of_pos _ hm1_pos
  nlinarith

/-- For `j + 1 < i` and `a > b > 0`, the quotient satisfies `1 ≤ q_j < a_j` (Appendix 6.1,
`main.tex:452`: `y / a_j < 1`). -/
theorem euclidQuot_lt_euclidSeq {a b : ℤ} (hb : 0 < b) (hab : b < a) {i j : ℕ}
    (hi : euclidSeq a b (i + 1) ≠ 0) (hj : j + 1 < i) :
    euclidQuot a b j < euclidSeq a b j := by
  have hq : 1 ≤ euclidQuot a b j := one_le_euclidQuot_of_le hb hab hi (by omega)
  have ha2_pos : 0 < euclidSeq a b (j + 2) := euclidSeq_pos_of_le hb hab hi (by omega)
  have ha2_lt : euclidSeq a b (j + 2) < euclidSeq a b (j + 1) :=
    euclidSeq_strictAnti_step hb hab hi (by omega)
  have ha1_ge2 : 2 ≤ euclidSeq a b (j + 1) := by omega
  have hdiv := euclidSeq_division (by omega : euclidSeq a b (j + 1) ≠ 0)
  nlinarith

/-- At a first special index `i ≥ 2`, the stopping value `f(a_i, a_{i+1}) = Q_i` is nonzero. -/
theorem deaRVal_at_stop_ne_zero {a b c : ℤ} {i : ℕ} (hi : IsFirstSpecialIndex a b c i)
    (hi2 : 2 ≤ i) : deaRVal a b c i ≠ 0 := by
  intro h0
  have hstop := deaRVal_at_stop_mul hi
  rw [h0, zero_mul, add_zero] at hstop
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hk1_ne : euclidSeq a b (k + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (by omega)
  have hdiv := euclidSeq_division hk1_ne
  have hmem : InSpecialSet a b k c := by
    rw [inSpecialSet_iff_dvd]
    refine ⟨-euclidQuot a b k, ?_⟩
    linarith
  exact hi.not_mem_lt (by omega : k < k + 2) hmem

private theorem deaRVal_pred_stop_mul_neg {a b c : ℤ} (hb : 0 < b) (hab : b < a) {k : ℕ}
    (hk : 1 ≤ k) (hi : IsFirstSpecialIndex a b c (k + 1)) :
    deaRVal a b c k * deaRVal a b c (k + 1) < 0 := by
  have hQne : deaRVal a b c (k + 1) ≠ 0 := deaRVal_at_stop_ne_zero hi (by omega)
  have hpred : deaRVal a b c k = 1 - deaRVal a b c (k + 1) * euclidQuot a b k :=
    deaRVal_pred_stop hi
  have hq : 1 ≤ euclidQuot a b k := one_le_euclidQuot_of_le hb hab hi.ne_zero (by omega)
  rw [hpred]
  rcases lt_or_gt_of_ne hQne with hQneg | hQpos
  · have hprod : deaRVal a b c (k + 1) * euclidQuot a b k ≤ -1 := by nlinarith
    have hpos1 : 0 < 1 - deaRVal a b c (k + 1) * euclidQuot a b k := by linarith
    exact mul_neg_of_pos_of_neg hpos1 hQneg
  · have hnot1 : ¬ (deaRVal a b c (k + 1) = 1 ∧ euclidQuot a b k = 1) := by
      rintro ⟨hQ1, hq1⟩
      have hstop := deaRVal_at_stop_mul hi
      have hk1_ne : euclidSeq a b (k + 1) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (by omega)
      have hdiv := euclidSeq_division hk1_ne
      rw [hQ1, one_mul] at hstop
      rw [hq1, one_mul] at hdiv
      have hck : c = euclidSeq a b k := by linarith
      have hmem : InSpecialSet a b k c := by
        rw [inSpecialSet_iff_dvd, hck, sub_self]
        exact dvd_zero _
      exact hi.not_mem_lt (Nat.lt_succ_self k) hmem
    have hmul_ge2 : 2 ≤ deaRVal a b c (k + 1) * euclidQuot a b k := by
      by_contra hlt
      have hQ1 : deaRVal a b c (k + 1) = 1 := by nlinarith
      have hq1 : euclidQuot a b k = 1 := by nlinarith
      exact hnot1 ⟨hQ1, hq1⟩
    nlinarith

/-- Strict sign alternation of `DEA-R` return values: for `a > b > 0` and first special index
`i ≥ 2`, consecutive return values `f(a_m, a_{m+1})` and `f(a_{m+1}, a_{m+2})` have strictly
opposite signs for every `m < i`. -/
theorem deaRVal_mul_succ_neg {a b c : ℤ} (hb : 0 < b) (hab : b < a) {i : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hi2 : 2 ≤ i) {m : ℕ} (hm : m < i) :
    deaRVal a b c m * deaRVal a b c (m + 1) < 0 := by
  obtain ⟨d, hd⟩ : ∃ d, m + 1 + d = i := ⟨i - 1 - m, by omega⟩
  induction d generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨m, by omega⟩
    have hmk : m = k := by omega
    subst hmk
    exact deaRVal_pred_stop_mul_neg hb hab (by omega) hi
  | succ d ih =>
    have hnext : deaRVal a b c (m + 1) * deaRVal a b c (m + 2) < 0 :=
      ih (by omega) (by omega)
    have hrec : deaRVal a b c m =
        deaRVal a b c (m + 2) - deaRVal a b c (m + 1) * euclidQuot a b m :=
      deaR_second_order_recurrence hi (by omega)
    have hq : 1 ≤ euclidQuot a b m := one_le_euclidQuot_of_le hb hab hi.ne_zero (by omega)
    have hm1_ne : deaRVal a b c (m + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hnext
      omega
    have hsq_pos : 0 < deaRVal a b c (m + 1) * deaRVal a b c (m + 1) := by
      rcases lt_or_gt_of_ne hm1_ne with hneg | hpos <;> nlinarith
    rw [hrec]
    nlinarith

/-- Non-vanishing of every `DEA-R` return value `f(a_m, a_{m+1})` (`m ≤ i`) whenever `a > b > 0`
and the first special index satisfies `i ≥ 2`. -/
theorem deaRVal_ne_zero {a b c : ℤ} (hb : 0 < b) (hab : b < a) {i : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hi2 : 2 ≤ i) {m : ℕ} (hm : m ≤ i) :
    deaRVal a b c m ≠ 0 := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact deaRVal_at_stop_ne_zero hi hi2
  · have hneg := deaRVal_mul_succ_neg hb hab hi hi2 hlt
    intro h0
    rw [h0, zero_mul] at hneg
    omega

/-- Non-vanishing of the `DEA-R` numerator `c - f(a_{j+1}, a_{j+2}) * a_j` for every `j < i` when
`a > b > 0` and `i ≥ 2`. -/
theorem sub_deaRVal_mul_ne_zero {a b c : ℤ} (hb : 0 < b) (hab : b < a) {i : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hi2 : 2 ≤ i) {j : ℕ} (hj : j < i) :
    c - deaRVal a b c (j + 1) * euclidSeq a b j ≠ 0 := by
  rw [← deaRVal_step_mul hi hj]
  exact mul_ne_zero (euclidSeq_ne_zero_of_le hi.ne_zero (le_of_lt hj))
    (deaRVal_ne_zero hb hab hi hi2 (le_of_lt hj))

/-! ### Appendix 6.1: Bit-cost model and algebraic equivalence chain -/

/-- Addition/subtraction bit-cost model of Appendix 6.1 (`main.tex:402-406`): for integers `u, v`,
the cost of adding or subtracting `u` and `v` is modeled as `log₂ |u| + log₂ |v|`. -/
noncomputable def addCost (u v : ℤ) : ℝ :=
  Real.logb 2 |(u : ℝ)| + Real.logb 2 |(v : ℝ)|

/-- Multiplication/division bit-cost model of Appendix 6.1 (`main.tex:402-406`): for integers
`u, v`, the cost of multiplying or dividing `u` and `v` is modeled as `log₂ |u| * log₂ |v|`. -/
noncomputable def mulCost (u v : ℤ) : ℝ :=
  Real.logb 2 |(u : ℝ)| * Real.logb 2 |(v : ℝ)|

/-- Per-step bit cost of line 9 of `DEA-OPTD` at step `j` (left-hand side of `main.tex:404-405`),
where `u = f(a_{j+2}, a_{j+3})` and `x = f(a_{j+1}, a_{j+2})`. -/
noncomputable def deaOptdStepCost (a_j a_j1 u x : ℤ) : ℝ :=
  addCost u (a_j.fdiv a_j1 * x) + mulCost a_j a_j1 + mulCost (a_j.fdiv a_j1) x

/-- Per-step bit cost of line 9 of `DEA-R` at step `j` (right-hand side of `main.tex:404-405`),
where `x = f(a_{j+1}, a_{j+2})`. -/
noncomputable def deaRStepCost (a_j a_j1 c x : ℤ) : ℝ :=
  addCost c (x * a_j) + mulCost (c - x * a_j) a_j1 + mulCost x a_j

/-- First summand `(c * a_{j+2} - c * a_j) / (a_j * a_{j+2})` inside equations `cond15`–`cond17`
(`main.tex:436, 448, 461`). -/
noncomputable def appendixAlpha (a_j a_j2 c : ℤ) : ℝ :=
  ((c : ℝ) * (a_j2 : ℝ) - (c : ℝ) * (a_j : ℝ)) / ((a_j : ℝ) * (a_j2 : ℝ))

/-- Second summand `(u * a_{j+1}) / a_{j+2}` inside equations `cond15`–`cond17`
(`main.tex:436, 448, 462`). -/
noncomputable def appendixBeta (a_j1 a_j2 u : ℤ) : ℝ :=
  ((u : ℝ) * (a_j1 : ℝ)) / (a_j2 : ℝ)

private theorem stepCost_sub_eq_logb_sub {a_j a_j1 c u x : ℤ}
    (ha_j : a_j ≠ 0) (hy : a_j.fdiv a_j1 ≠ 0) (hu : u ≠ 0) (hx : x ≠ 0) (hc : c ≠ 0)
    (hdiff : c - x * a_j ≠ 0) :
    deaOptdStepCost a_j a_j1 u x - deaRStepCost a_j a_j1 c x =
      Real.logb 2 (|(u : ℝ)| *
          (|(a_j.fdiv a_j1 : ℝ)| / |(a_j : ℝ)|) ^ (1 + Real.logb 2 |(x : ℝ)|)) -
        Real.logb 2 (|(c : ℝ)| *
          |(c : ℝ) / (a_j : ℝ) - (x : ℝ)| ^ Real.logb 2 |(a_j1 : ℝ)|) := by
  have ha_j_r : (a_j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_j
  have hy_r : (a_j.fdiv a_j1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hu_r : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hx_r : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hc_r : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hdiff_r : (c : ℝ) - (x : ℝ) * (a_j : ℝ) ≠ 0 := by
    exact_mod_cast hdiff
  have ha_j_abs : 0 < |(a_j : ℝ)| := abs_pos.mpr ha_j_r
  have hy_abs : 0 < |(a_j.fdiv a_j1 : ℝ)| := abs_pos.mpr hy_r
  have hu_abs : 0 < |(u : ℝ)| := abs_pos.mpr hu_r
  have hx_abs : 0 < |(x : ℝ)| := abs_pos.mpr hx_r
  have hc_abs : 0 < |(c : ℝ)| := abs_pos.mpr hc_r
  have hratio_pos : 0 < |(a_j.fdiv a_j1 : ℝ)| / |(a_j : ℝ)| := div_pos hy_abs ha_j_abs
  have hsub_eq : (c : ℝ) / (a_j : ℝ) - (x : ℝ) = ((c : ℝ) - (x : ℝ) * (a_j : ℝ)) / (a_j : ℝ) := by
    field_simp
  have hsub_abs : 0 < |(c : ℝ) / (a_j : ℝ) - (x : ℝ)| := by
    rw [hsub_eq, abs_div]
    exact div_pos (abs_pos.mpr hdiff_r) ha_j_abs
  have hlhs_log :
      Real.logb 2 (|(u : ℝ)| *
          (|(a_j.fdiv a_j1 : ℝ)| / |(a_j : ℝ)|) ^ (1 + Real.logb 2 |(x : ℝ)|)) =
        Real.logb 2 |(u : ℝ)| +
          (1 + Real.logb 2 |(x : ℝ)|) *
            (Real.logb 2 |(a_j.fdiv a_j1 : ℝ)| - Real.logb 2 |(a_j : ℝ)|) := by
    rw [Real.logb_mul (ne_of_gt hu_abs) (ne_of_gt (Real.rpow_pos_of_pos hratio_pos _)),
      Real.logb_rpow_eq_mul_logb_of_pos hratio_pos,
      Real.logb_div (ne_of_gt hy_abs) (ne_of_gt ha_j_abs)]
  have hrhs_log :
      Real.logb 2 (|(c : ℝ)| *
          |(c : ℝ) / (a_j : ℝ) - (x : ℝ)| ^ Real.logb 2 |(a_j1 : ℝ)|) =
        Real.logb 2 |(c : ℝ)| +
          Real.logb 2 |(a_j1 : ℝ)| *
            (Real.logb 2 |((c - x * a_j : ℤ) : ℝ)| - Real.logb 2 |(a_j : ℝ)|) := by
    rw [Real.logb_mul (ne_of_gt hc_abs) (ne_of_gt (Real.rpow_pos_of_pos hsub_abs _)),
      Real.logb_rpow_eq_mul_logb_of_pos hsub_abs, hsub_eq, abs_div,
      Real.logb_div (ne_of_gt (abs_pos.mpr hdiff_r)) (ne_of_gt ha_j_abs)]
    push_cast
    rfl
  rw [hlhs_log, hrhs_log]
  simp only [deaOptdStepCost, deaRStepCost, addCost, mulCost]
  have hmul1 : Real.logb 2 |((a_j.fdiv a_j1 * x : ℤ) : ℝ)| =
      Real.logb 2 |(a_j.fdiv a_j1 : ℝ)| + Real.logb 2 |(x : ℝ)| := by
    push_cast
    rw [abs_mul, Real.logb_mul (ne_of_gt hy_abs) (ne_of_gt hx_abs)]
  have hmul2 : Real.logb 2 |((x * a_j : ℤ) : ℝ)| =
      Real.logb 2 |(x : ℝ)| + Real.logb 2 |(a_j : ℝ)| := by
    push_cast
    rw [abs_mul, Real.logb_mul (ne_of_gt hx_abs) (ne_of_gt ha_j_abs)]
  rw [hmul1, hmul2]
  ring

/-- Substitution identity of Appendix 6.1 (`main.tex:429-437`):
`c / a_j - f(a_{j+1}, a_{j+2}) = α + β` for `j + 1 < i`. -/
theorem appendix_sub_eq_alpha_add_beta {a b c : ℤ} {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i)
    (ha_j : euclidSeq a b j ≠ 0) :
    (c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ) =
      appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c +
        appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2)) := by
  have ha2_ne : euclidSeq a b (j + 2) ≠ 0 := euclidSeq_ne_zero_of_le hi.ne_zero (by omega)
  have ha_j_r : (euclidSeq a b j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha_j
  have ha2_r : (euclidSeq a b (j + 2) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha2_ne
  have hstep := deaRVal_step_mul hi hj
  have hstep_r : (euclidSeq a b (j + 2) : ℝ) * (deaRVal a b c (j + 1) : ℝ) =
      (c : ℝ) - (deaRVal a b c (j + 2) : ℝ) * (euclidSeq a b (j + 1) : ℝ) := by
    exact_mod_cast hstep
  simp only [appendixAlpha, appendixBeta]
  field_simp [ha_j_r, ha2_r]
  linear_combination -(euclidSeq a b j : ℝ) * hstep_r

private theorem stepCost_logb_bridge {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0)
    {i j : ℕ} (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    let lhs := |(deaRVal a b c (j + 2) : ℝ)| *
        ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
          (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|)
    let rhs := |(c : ℝ)| *
        |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
          Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|
    0 < lhs ∧ 0 < rhs ∧
      deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
          (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) -
        deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) =
        Real.logb 2 lhs - Real.logb 2 rhs := by
  have hi2 : 2 ≤ i := by omega
  have ha_j_pos : 0 < euclidSeq a b j := euclidSeq_pos_of_le hb hab hi.ne_zero (by omega)
  have hq_pos : 0 < euclidQuot a b j := by
    have := one_le_euclidQuot_of_le hb hab hi.ne_zero (m := j) (by omega)
    omega
  have hu_ne : deaRVal a b c (j + 2) ≠ 0 := deaRVal_ne_zero hb hab hi hi2 (by omega)
  have hx_ne : deaRVal a b c (j + 1) ≠ 0 := deaRVal_ne_zero hb hab hi hi2 (by omega)
  have hdiff_ne : c - deaRVal a b c (j + 1) * euclidSeq a b j ≠ 0 :=
    sub_deaRVal_mul_ne_zero hb hab hi hi2 (by omega)
  have hq_eq : (euclidSeq a b j).fdiv (euclidSeq a b (j + 1)) = euclidQuot a b j :=
    (euclidQuot_eq_fdiv a b j).symm
  have hsub := stepCost_sub_eq_logb_sub (a_j := euclidSeq a b j) (a_j1 := euclidSeq a b (j + 1))
    (ne_of_gt ha_j_pos) (by rw [hq_eq]; exact ne_of_gt hq_pos) hu_ne hx_ne hc hdiff_ne
  rw [hq_eq] at hsub
  have ha_j_abs : |(euclidSeq a b j : ℝ)| = (euclidSeq a b j : ℝ) :=
    abs_of_pos (Int.cast_pos.mpr ha_j_pos)
  have hq_abs : |(euclidQuot a b j : ℝ)| = (euclidQuot a b j : ℝ) :=
    abs_of_pos (Int.cast_pos.mpr hq_pos)
  rw [ha_j_abs, hq_abs] at hsub
  have hLHS_pos : 0 < |(deaRVal a b c (j + 2) : ℝ)| *
      ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
        (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) := by
    apply mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hu_ne))
    exact Real.rpow_pos_of_pos
      (div_pos (Int.cast_pos.mpr hq_pos) (Int.cast_pos.mpr ha_j_pos)) _
  have hdiff_r : (c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ) ≠ 0 := by
    have ha_j_r : (euclidSeq a b j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt ha_j_pos)
    intro h0
    apply hdiff_ne
    have h1 : (c : ℝ) - (deaRVal a b c (j + 1) : ℝ) * (euclidSeq a b j : ℝ) = 0 := by
      have := congrArg (· * (euclidSeq a b j : ℝ)) h0
      field_simp [ha_j_r] at this
      linarith
    exact_mod_cast h1
  have hRHS_pos : 0 < |(c : ℝ)| *
      |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
        Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
    apply mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hc))
    exact Real.rpow_pos_of_pos (abs_pos.mpr hdiff_r) _
  exact ⟨hLHS_pos, hRHS_pos, hsub⟩

/-- First algebraic equivalence of Appendix 6.1 (`main.tex:404-427`): for `a > b > 0`, `c ≠ 0`,
`IsFirstSpecialIndex a b c i`, and `j + 1 < i`, the per-step bit-cost inequality
`deaOptdStepCost ≤ deaRStepCost` is equivalent to the exponentiated inequality
`|u| * (y / a_j)^{1 + log₂ |x|} ≤ |c| * |c / a_j - x|^{log₂ |a_{j+1}|}`. -/
theorem stepCost_le_iff_exp {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) ≤
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
      |(deaRVal a b c (j + 2) : ℝ)| *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) ≤
        |(c : ℝ)| *
          |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
            Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
  obtain ⟨hLHS_pos, hRHS_pos, hsub⟩ := stepCost_logb_bridge hb hab hc hi hj
  have hiff :
      deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
          (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) ≤
        deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
        Real.logb 2 (|(deaRVal a b c (j + 2) : ℝ)| *
            ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
              (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|)) ≤
          Real.logb 2 (|(c : ℝ)| *
            |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
              Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|) := by
    constructor <;> intro h <;> linarith
  rw [hiff, Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hLHS_pos hRHS_pos]

/-- Strict inequality variant of `stepCost_le_iff_exp`. -/
theorem stepCost_lt_iff_exp {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) <
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
      |(deaRVal a b c (j + 2) : ℝ)| *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
        |(c : ℝ)| *
          |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
            Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
  obtain ⟨hLHS_pos, hRHS_pos, hsub⟩ := stepCost_logb_bridge hb hab hc hi hj
  have hiff :
      deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
          (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) <
        deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
        Real.logb 2 (|(deaRVal a b c (j + 2) : ℝ)| *
            ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
              (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|)) <
          Real.logb 2 (|(c : ℝ)| *
            |(c : ℝ) / (euclidSeq a b j : ℝ) - (deaRVal a b c (j + 1) : ℝ)| ^
              Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|) := by
    constructor <;> intro h <;> linarith
  rw [hiff, Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hLHS_pos hRHS_pos]

/-- Equivalence with Equation `\label{cond15}` (`main.tex:434-437`). -/
theorem stepCost_le_iff_cond15 {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) ≤
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
      |(deaRVal a b c (j + 2) : ℝ)| *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) ≤
        |(c : ℝ)| *
          |appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c +
            appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
              (deaRVal a b c (j + 2))| ^
            Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
  have ha_j_ne : euclidSeq a b j ≠ 0 :=
    ne_of_gt (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  rw [stepCost_le_iff_exp hb hab hc hi hj, appendix_sub_eq_alpha_add_beta hi hj ha_j_ne]

private theorem sq_rpow_eq {r e : ℝ} (hr : 0 ≤ r) : (r ^ e) ^ 2 = (r ^ 2) ^ e := by
  rw [← Real.rpow_natCast (r ^ e) 2, ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr, ← Real.rpow_mul hr, mul_comm]

private theorem sq_rpow_double_exp {r e : ℝ} (hr : 0 ≤ r) :
    (r ^ e) ^ 2 = r ^ (2 * e) := by
  rw [← Real.rpow_natCast (r ^ e) 2, ← Real.rpow_mul hr, mul_comm]
  norm_num

/-- Equivalence with the squared inequality `\label{cond17}` (`main.tex:445-450`):
`deaOptdStepCost ≤ deaRStepCost` if and only if
`u^2 * (y / a_j)^{2 + 2 log₂ |x|} ≤ c^2 * (α^2 + β^2 + 2 α β)^{log₂ |a_{j+1}|}`. -/
theorem stepCost_le_iff_cond17 {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) ≤
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
      (deaRVal a b c (j + 2) : ℝ) ^ 2 *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) ≤
        (c : ℝ) ^ 2 *
          (appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
            appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
              (deaRVal a b c (j + 2)) ^ 2 +
            2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
              appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
                (deaRVal a b c (j + 2))) ^
            Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
  rw [stepCost_le_iff_cond15 hb hab hc hi hj]
  set α := appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c
  set β := appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2))
  set r := (euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)
  set e := 1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|
  set L := Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|
  have ha_j_pos : 0 < (euclidSeq a b j : ℝ) :=
    Int.cast_pos.mpr (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  have hq_pos : 0 < (euclidQuot a b j : ℝ) := by
    have := one_le_euclidQuot_of_le hb hab hi.ne_zero (m := j) (by omega)
    exact Int.cast_pos.mpr (by omega)
  have hr_nn : 0 ≤ r := le_of_lt (div_pos hq_pos ha_j_pos)
  have hLHS_nn : 0 ≤ |(deaRVal a b c (j + 2) : ℝ)| * r ^ e :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr_nn _)
  have hRHS_nn : 0 ≤ |(c : ℝ)| * |α + β| ^ L :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsq_iff :
      |(deaRVal a b c (j + 2) : ℝ)| * r ^ e ≤ |(c : ℝ)| * |α + β| ^ L ↔
        (|(deaRVal a b c (j + 2) : ℝ)| * r ^ e) ^ 2 ≤ (|(c : ℝ)| * |α + β| ^ L) ^ 2 :=
    (sq_le_sq₀ hLHS_nn hRHS_nn).symm
  rw [hsq_iff, mul_pow, mul_pow, sq_abs, sq_abs, sq_rpow_double_exp hr_nn,
    sq_rpow_eq (abs_nonneg (α + β)), sq_abs]
  have hexp : 2 * e = 2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)| := by ring
  have hpoly : (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β := by ring
  rw [hexp, hpoly]

/-- Strict inequality variant of `stepCost_le_iff_cond17`. -/
theorem stepCost_lt_iff_cond17 {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) <
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) ↔
      (deaRVal a b c (j + 2) : ℝ) ^ 2 *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
        (c : ℝ) ^ 2 *
          (appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
            appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
              (deaRVal a b c (j + 2)) ^ 2 +
            2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
              appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
                (deaRVal a b c (j + 2))) ^
            Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| := by
  have ha_j_ne : euclidSeq a b j ≠ 0 :=
    ne_of_gt (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  rw [stepCost_lt_iff_exp hb hab hc hi hj, appendix_sub_eq_alpha_add_beta hi hj ha_j_ne]
  set α := appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c
  set β := appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2))
  set r := (euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)
  set e := 1 + Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|
  set L := Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|
  have ha_j_pos : 0 < (euclidSeq a b j : ℝ) :=
    Int.cast_pos.mpr (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  have hq_pos : 0 < (euclidQuot a b j : ℝ) := by
    have := one_le_euclidQuot_of_le hb hab hi.ne_zero (m := j) (by omega)
    exact Int.cast_pos.mpr (by omega)
  have hr_nn : 0 ≤ r := le_of_lt (div_pos hq_pos ha_j_pos)
  have hLHS_nn : 0 ≤ |(deaRVal a b c (j + 2) : ℝ)| * r ^ e :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr_nn _)
  have hRHS_nn : 0 ≤ |(c : ℝ)| * |α + β| ^ L :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hsq_iff :
      |(deaRVal a b c (j + 2) : ℝ)| * r ^ e < |(c : ℝ)| * |α + β| ^ L ↔
        (|(deaRVal a b c (j + 2) : ℝ)| * r ^ e) ^ 2 < (|(c : ℝ)| * |α + β| ^ L) ^ 2 :=
    (sq_lt_sq₀ hLHS_nn hRHS_nn).symm
  rw [hsq_iff, mul_pow, mul_pow, sq_abs, sq_abs, sq_rpow_double_exp hr_nn,
    sq_rpow_eq (abs_nonneg (α + β)), sq_abs]
  have hexp : 2 * e = 2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)| := by ring
  have hpoly : (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * α * β := by ring
  rw [hexp, hpoly]

/-! ### Inequality `ineq17`, sign characterizations, and sufficient conditions -/

/-- Inequality `\label{ineq17}` (`main.tex:452-458`): for `a > b > 0`, first special index `i`,
and `j + 1 < i`,
`f(a_{j+2}, a_{j+3})^2 * (y / a_j)^{2 + 2 log₂ |x|} < (f(a_{j+2}, a_{j+3}) * a_{j+1} / a_{j+2})^2`.
-/
theorem appendix_ineq17 {a b c : ℤ} (hb : 0 < b) (hab : b < a) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i) :
    (deaRVal a b c (j + 2) : ℝ) ^ 2 *
        ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
          (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
      (appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
        (deaRVal a b c (j + 2))) ^ 2 := by
  have hi2 : 2 ≤ i := by omega
  have ha_j_pos : 0 < (euclidSeq a b j : ℝ) :=
    Int.cast_pos.mpr (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  have ha2_pos : 0 < (euclidSeq a b (j + 2) : ℝ) :=
    Int.cast_pos.mpr (euclidSeq_pos_of_le hb hab hi.ne_zero (by omega))
  have ha2_lt_a1 : (euclidSeq a b (j + 2) : ℝ) < (euclidSeq a b (j + 1) : ℝ) :=
    Int.cast_lt.mpr (euclidSeq_strictAnti_step hb hab hi.ne_zero (by omega))
  have hq_pos : 0 < (euclidQuot a b j : ℝ) := by
    have := one_le_euclidQuot_of_le hb hab hi.ne_zero (m := j) (by omega)
    exact Int.cast_pos.mpr (by omega)
  have hq_lt : (euclidQuot a b j : ℝ) < (euclidSeq a b j : ℝ) :=
    Int.cast_lt.mpr (euclidQuot_lt_euclidSeq hb hab hi.ne_zero hj)
  have hr_nn : 0 ≤ (euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ) :=
    le_of_lt (div_pos hq_pos ha_j_pos)
  have hr_lt1 : (euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ) < 1 :=
    (div_lt_one ha_j_pos).mpr hq_lt
  have hx_ne : deaRVal a b c (j + 1) ≠ 0 := deaRVal_ne_zero hb hab hi hi2 (by omega)
  have hx_ge1 : (1 : ℝ) ≤ |(deaRVal a b c (j + 1) : ℝ)| := by
    have h1 : 1 ≤ |deaRVal a b c (j + 1)| := Int.one_le_abs hx_ne
    exact_mod_cast h1
  have hlogx_nn : 0 ≤ Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)| :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx_ge1
  have hexp_pos : 0 < 2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)| := by linarith
  have hrpow_lt1 :
      ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
        (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) < 1 :=
    Real.rpow_lt_one hr_nn hr_lt1 hexp_pos
  have hu_ne : deaRVal a b c (j + 2) ≠ 0 := deaRVal_ne_zero hb hab hi hi2 (by omega)
  have hu_sq_pos : 0 < (deaRVal a b c (j + 2) : ℝ) ^ 2 :=
    sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hu_ne)
  have h1 : (deaRVal a b c (j + 2) : ℝ) ^ 2 *
      ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
        (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
      (deaRVal a b c (j + 2) : ℝ) ^ 2 := by
    nlinarith
  have hratio_gt1 : 1 < (euclidSeq a b (j + 1) : ℝ) / (euclidSeq a b (j + 2) : ℝ) :=
    (one_lt_div ha2_pos).mpr ha2_lt_a1
  have hratio_sq_gt1 : 1 < ((euclidSeq a b (j + 1) : ℝ) / (euclidSeq a b (j + 2) : ℝ)) ^ 2 := by
    nlinarith
  have hbeta_sq :
      (appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
        (deaRVal a b c (j + 2))) ^ 2 =
      (deaRVal a b c (j + 2) : ℝ) ^ 2 *
        ((euclidSeq a b (j + 1) : ℝ) / (euclidSeq a b (j + 2) : ℝ)) ^ 2 := by
    simp only [appendixBeta]
    ring
  rw [hbeta_sq]
  nlinarith

/-- Sign characterization of `appendixAlpha` (`main.tex:461`): since `a_{j+2} < a_j` and both are
positive, `(c * a_{j+2} - c * a_j) / (a_j * a_{j+2}) < 0 ↔ c > 0`. -/
theorem appendixAlpha_neg_iff {a_j a_j2 c : ℤ} (ha2_pos : 0 < a_j2) (h_lt : a_j2 < a_j) :
    appendixAlpha a_j a_j2 c < 0 ↔ 0 < c := by
  have ha_j_r : (0 : ℝ) < (a_j : ℝ) := Int.cast_pos.mpr (lt_trans ha2_pos h_lt)
  have ha2_r : (0 : ℝ) < (a_j2 : ℝ) := Int.cast_pos.mpr ha2_pos
  have hdiff_neg : (a_j2 : ℝ) - (a_j : ℝ) < 0 := by
    have : (a_j2 : ℝ) < (a_j : ℝ) := Int.cast_lt.mpr h_lt
    linarith
  have hden_pos : 0 < (a_j : ℝ) * (a_j2 : ℝ) := mul_pos ha_j_r ha2_r
  simp only [appendixAlpha]
  rw [div_lt_iff₀ hden_pos, zero_mul]
  have hfact : (c : ℝ) * (a_j2 : ℝ) - (c : ℝ) * (a_j : ℝ) = (c : ℝ) * ((a_j2 : ℝ) - (a_j : ℝ)) := by
    ring
  rw [hfact]
  constructor
  · intro hneg
    have hc_pos : (0 : ℝ) < (c : ℝ) := by nlinarith
    exact Int.cast_pos.mp hc_pos
  · intro hc
    have hc_r : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
    nlinarith

/-- Sign characterization of `appendixBeta` (`main.tex:461-462`): since `a_{j+1}, a_{j+2} > 0`,
`(u * a_{j+1}) / a_{j+2} < 0 ↔ u < 0`. -/
theorem appendixBeta_neg_iff {a_j1 a_j2 u : ℤ} (ha1_pos : 0 < a_j1) (ha2_pos : 0 < a_j2) :
    appendixBeta a_j1 a_j2 u < 0 ↔ u < 0 := by
  have ha1_r : (0 : ℝ) < (a_j1 : ℝ) := Int.cast_pos.mpr ha1_pos
  have ha2_r : (0 : ℝ) < (a_j2 : ℝ) := Int.cast_pos.mpr ha2_pos
  simp only [appendixBeta]
  rw [div_lt_iff₀ ha2_r, zero_mul]
  constructor
  · intro hneg
    have hu_neg : (u : ℝ) < 0 := by nlinarith
    exact Int.cast_lt_zero.mp hu_neg
  · intro hu
    have hu_r : (u : ℝ) < 0 := Int.cast_lt_zero.mpr hu
    nlinarith

/-- Cross-term positivity characterization (`main.tex:463-468`, using the intended cross-term
`2 * α * β` from `cond17` and `main.tex:471`): `2 * α * β > 0` if and only if either
`(c > 0 ∧ u < 0)` or `(c < 0 ∧ u > 0)`. -/
theorem appendixCrossTerm_pos_iff {a_j a_j1 a_j2 c u : ℤ} (ha1_pos : 0 < a_j1)
    (ha2_pos : 0 < a_j2) (h_lt : a_j2 < a_j) :
    0 < 2 * appendixAlpha a_j a_j2 c * appendixBeta a_j1 a_j2 u ↔
      (0 < c ∧ u < 0) ∨ (c < 0 ∧ 0 < u) := by
  have ha_j_r : (0 : ℝ) < (a_j : ℝ) := Int.cast_pos.mpr (lt_trans ha2_pos h_lt)
  have ha1_r : (0 : ℝ) < (a_j1 : ℝ) := Int.cast_pos.mpr ha1_pos
  have ha2_r : (0 : ℝ) < (a_j2 : ℝ) := Int.cast_pos.mpr ha2_pos
  have hdiff_neg : (a_j2 : ℝ) - (a_j : ℝ) < 0 := by
    have : (a_j2 : ℝ) < (a_j : ℝ) := Int.cast_lt.mpr h_lt
    linarith
  have hprod_eq :
      2 * appendixAlpha a_j a_j2 c * appendixBeta a_j1 a_j2 u =
        (2 * (a_j1 : ℝ) * ((a_j : ℝ) - (a_j2 : ℝ)) / ((a_j : ℝ) * (a_j2 : ℝ) ^ 2)) *
          (-((c : ℝ) * (u : ℝ))) := by
    simp only [appendixAlpha, appendixBeta]
    field_simp [ne_of_gt ha_j_r, ne_of_gt ha2_r]
    ring
  have hcoeff_pos :
      0 < 2 * (a_j1 : ℝ) * ((a_j : ℝ) - (a_j2 : ℝ)) / ((a_j : ℝ) * (a_j2 : ℝ) ^ 2) := by
    apply div_pos
    · exact mul_pos (mul_pos (by norm_num) ha1_r) (by linarith)
    · exact mul_pos ha_j_r (sq_pos_of_pos ha2_r)
  rw [hprod_eq, mul_pos_iff_of_pos_left hcoeff_pos]
  constructor
  · intro hneg
    have hcu : c * u < 0 := by
      have hcu_r : (c : ℝ) * (u : ℝ) < 0 := by linarith
      exact_mod_cast hcu_r
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · right
      exact ⟨hc_neg, by nlinarith⟩
    · simp at hcu
    · left
      exact ⟨hc_pos, by nlinarith⟩
  · rintro (⟨hc, hu⟩ | ⟨hc, hu⟩)
    · have hc_r : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
      have hu_r : (u : ℝ) < 0 := Int.cast_lt_zero.mpr hu
      nlinarith
    · have hc_r : (c : ℝ) < 0 := Int.cast_lt_zero.mpr hc
      have hu_r : (0 : ℝ) < (u : ℝ) := Int.cast_pos.mpr hu
      nlinarith

/-- Sufficient condition (`main.tex:471`) for inequality `\label{cond17}` and strict per-step
bit-cost advantage of `DEA-OPTD` over `DEA-R`: whenever `0 ≤ α^2 + 2 * α * β`, inequality `cond17`
holds strictly and `deaOptdStepCost < deaRStepCost`. -/
theorem cond17_of_alpha_sq_add_cross_nonneg {a b c : ℤ} (hb : 0 < b) (hab : b < a) (hc : c ≠ 0)
    {i j : ℕ} (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i)
    (hcond :
      0 ≤ appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
        2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
          appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
            (deaRVal a b c (j + 2))) :
    (deaRVal a b c (j + 2) : ℝ) ^ 2 *
        ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
          (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
      (c : ℝ) ^ 2 *
        (appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
          appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
            (deaRVal a b c (j + 2)) ^ 2 +
          2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
            appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
              (deaRVal a b c (j + 2))) ^
          Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| ∧
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) <
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) := by
  have hi2 : 2 ≤ i := by omega
  set α := appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c
  set β := appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2))
  set L := Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)|
  have ha2_pos : 0 < euclidSeq a b (j + 2) := euclidSeq_pos_of_le hb hab hi.ne_zero (by omega)
  have ha2_lt_a1 : euclidSeq a b (j + 2) < euclidSeq a b (j + 1) :=
    euclidSeq_strictAnti_step hb hab hi.ne_zero (by omega)
  have ha1_ge2 : (2 : ℝ) ≤ |(euclidSeq a b (j + 1) : ℝ)| := by
    have h2 : (2 : ℤ) ≤ euclidSeq a b (j + 1) := by omega
    have h2r : (2 : ℝ) ≤ (euclidSeq a b (j + 1) : ℝ) := Int.cast_le.mpr h2
    rw [abs_of_pos (by linarith)]
    exact h2r
  have hL_ge1 : 1 ≤ L := by
    have h22 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
    rw [← h22]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) ha1_ge2
  have hu_ne : deaRVal a b c (j + 2) ≠ 0 := deaRVal_ne_zero hb hab hi hi2 (by omega)
  have hu_sq_ge1 : (1 : ℝ) ≤ (deaRVal a b c (j + 2) : ℝ) ^ 2 := by
    have h1 : 1 ≤ |deaRVal a b c (j + 2)| := Int.one_le_abs hu_ne
    have h1r : (1 : ℝ) ≤ |(deaRVal a b c (j + 2) : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (deaRVal a b c (j + 2) : ℝ)]
  have hratio_gt1 : 1 < (euclidSeq a b (j + 1) : ℝ) / (euclidSeq a b (j + 2) : ℝ) :=
    (one_lt_div (Int.cast_pos.mpr ha2_pos)).mpr (Int.cast_lt.mpr ha2_lt_a1)
  have hbeta_sq_gt1 : 1 < β ^ 2 := by
    have hbeta_sq : β ^ 2 = (deaRVal a b c (j + 2) : ℝ) ^ 2 *
        ((euclidSeq a b (j + 1) : ℝ) / (euclidSeq a b (j + 2) : ℝ)) ^ 2 := by
      simp only [β, appendixBeta]
      ring
    rw [hbeta_sq]
    nlinarith
  have hbase_ge : β ^ 2 ≤ α ^ 2 + β ^ 2 + 2 * α * β := by linarith
  have hrpow1 : β ^ 2 ≤ (β ^ 2) ^ L := by
    conv_lhs => rw [← Real.rpow_one (β ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hbeta_sq_gt1) hL_ge1
  have hrpow2 : (β ^ 2) ^ L ≤ (α ^ 2 + β ^ 2 + 2 * α * β) ^ L :=
    Real.rpow_le_rpow (by positivity) hbase_ge (by linarith)
  have hc_sq_ge1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
    have h1 : 1 ≤ |c| := Int.one_le_abs hc
    have h1r : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (c : ℝ)]
  have hineq17 := appendix_ineq17 hb hab hi hj
  have hcond17 :
      (deaRVal a b c (j + 2) : ℝ) ^ 2 *
          ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
            (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
        (c : ℝ) ^ 2 * (α ^ 2 + β ^ 2 + 2 * α * β) ^ L := by
    have hpow_nn : 0 ≤ (α ^ 2 + β ^ 2 + 2 * α * β) ^ L :=
      Real.rpow_nonneg (by linarith) _
    have hmul_ge : (α ^ 2 + β ^ 2 + 2 * α * β) ^ L ≤
        (c : ℝ) ^ 2 * (α ^ 2 + β ^ 2 + 2 * α * β) ^ L := by
      exact le_mul_of_one_le_left hpow_nn hc_sq_ge1
    exact lt_of_lt_of_le hineq17 (le_trans hrpow1 (le_trans hrpow2 hmul_ge))
  refine ⟨hcond17, (stepCost_lt_iff_cond17 hb hab hc hi hj).mpr hcond17⟩

/-- Main Appendix 6.1 sufficient condition (`main.tex:464-469`): whenever either
(1) `c > 0` and `f(a_{j+2}, a_{j+3}) < 0`, or (2) `c < 0` and `f(a_{j+2}, a_{j+3}) > 0`,
inequality `\label{cond17}` holds strictly and `DEA-OPTD` has strictly lower per-step bit cost
than `DEA-R`. -/
theorem cond17_of_opposite_signs {a b c : ℤ} (hb : 0 < b) (hab : b < a) {i j : ℕ}
    (hi : IsFirstSpecialIndex a b c i) (hj : j + 1 < i)
    (hsign : (0 < c ∧ deaRVal a b c (j + 2) < 0) ∨ (c < 0 ∧ 0 < deaRVal a b c (j + 2))) :
    (deaRVal a b c (j + 2) : ℝ) ^ 2 *
        ((euclidQuot a b j : ℝ) / (euclidSeq a b j : ℝ)) ^
          (2 + 2 * Real.logb 2 |(deaRVal a b c (j + 1) : ℝ)|) <
      (c : ℝ) ^ 2 *
        (appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
          appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
            (deaRVal a b c (j + 2)) ^ 2 +
          2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
            appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2))
              (deaRVal a b c (j + 2))) ^
          Real.logb 2 |(euclidSeq a b (j + 1) : ℝ)| ∧
    deaOptdStepCost (euclidSeq a b j) (euclidSeq a b (j + 1))
        (deaRVal a b c (j + 2)) (deaRVal a b c (j + 1)) <
      deaRStepCost (euclidSeq a b j) (euclidSeq a b (j + 1)) c (deaRVal a b c (j + 1)) := by
  have hc : c ≠ 0 := by rcases hsign with ⟨hc, _⟩ | ⟨hc, _⟩ <;> omega
  have ha1_pos : 0 < euclidSeq a b (j + 1) := euclidSeq_pos_of_le hb hab hi.ne_zero (by omega)
  have ha2_pos : 0 < euclidSeq a b (j + 2) := euclidSeq_pos_of_le hb hab hi.ne_zero (by omega)
  have ha2_lt_aj : euclidSeq a b (j + 2) < euclidSeq a b j :=
    lt_trans (euclidSeq_strictAnti_step hb hab hi.ne_zero (by omega))
      (euclidSeq_strictAnti_step hb hab hi.ne_zero (by omega))
  have hcross : 0 < 2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
      appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2)) :=
    (appendixCrossTerm_pos_iff ha1_pos ha2_pos ha2_lt_aj).mpr hsign
  have hcond : 0 ≤ appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 +
      2 * appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c *
        appendixBeta (euclidSeq a b (j + 1)) (euclidSeq a b (j + 2)) (deaRVal a b c (j + 2)) := by
    have hsq : 0 ≤ appendixAlpha (euclidSeq a b j) (euclidSeq a b (j + 2)) c ^ 2 := sq_nonneg _
    linarith
  exact cond17_of_alpha_sq_add_cross_nonneg hb hab hc hi hj hcond

/-! ### Non-degenerate joint-hypothesis witnesses and formalization-note witnesses -/

private theorem euclidSeq_21_13_vals :
    euclidSeq 21 13 0 = 21 ∧ euclidSeq 21 13 1 = 13 ∧
    euclidSeq 21 13 2 = 8 ∧ euclidSeq 21 13 3 = 5 ∧ euclidSeq 21 13 4 = 3 := by
  have h2 : euclidSeq 21 13 2 = 8 := by
    rw [euclidSeq_two_of_ne_zero (by decide)]; decide
  have h3 : euclidSeq 21 13 3 = 5 := by
    rw [euclidSeq_add_two_of_ne_zero (by rw [h2]; decide), euclidSeq_one, h2]; decide
  have h4 : euclidSeq 21 13 4 = 3 := by
    rw [euclidSeq_add_two_of_ne_zero (by rw [h3]; decide), h2, h3]; decide
  exact ⟨euclidSeq_zero 21 13, euclidSeq_one 21 13, h2, h3, h4⟩

/-- Joint non-degenerate witness for a solvable instance `(a, b, c) = (21, 13, 11)` with early
stopping at `i = 3` (`4` calls vs. `7` Euclidean calls), satisfying `DEA-R`, `DEA-OPTD`,
`DEA-OPTDI`, Lemma 1, and Appendix 6.1 Condition (1) (`c > 0`, `f(a_3, a_4) < 0`) simultaneously. -/
theorem witness_solvable_cond1 :
    IsFirstSpecialIndex 21 13 11 3 ∧
    deaR 21 13 11 = some (-4) ∧
    deaOptd 21 13 11 = some (3, -4) ∧
    deaOptdi 21 13 11 = some (3, -4) ∧
    IsDiophantineSol 21 13 11 3 (-4) ∧
    deaOptdCalls 21 13 11 = 4 ∧
    euclidCalls 21 13 = 7 ∧
    0 < (11 : ℤ) ∧
    deaRVal 21 13 11 2 < 0 := by
  rcases euclidSeq_21_13_vals with ⟨h0, h1, h2, h3, h4⟩
  have hfirst : IsFirstSpecialIndex 21 13 11 3 := by
    rw [isFirstSpecialIndex_iff]
    refine ⟨by rw [h4]; decide, ?_, ?_⟩
    · rw [inSpecialSet_iff_fmod_eq_zero, h3, h4]; decide
    · intro j hj
      rw [inSpecialSet_iff_fmod_eq_zero]
      interval_cases j
      · rw [h0, h1]; decide
      · rw [h1, h2]; decide
      · rw [h2, h3]; decide
  have hopt : deaOptd 21 13 11 = some (3, -4) := by
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (21 : ℤ).fmod 13 = 8 by decide, show (21 : ℤ).fdiv 13 = 1 by decide]
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (13 : ℤ).fmod 8 = 5 by decide, show (13 : ℤ).fdiv 8 = 1 by decide]
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (8 : ℤ).fmod 5 = 3 by decide, show (8 : ℤ).fdiv 5 = 1 by decide]
    rw [deaOptd_of_fmod_eq_zero (by decide) (by decide)]
    decide
  have hR : deaR 21 13 11 = some (-4) := by
    rw [← deaOptd_snd_eq_deaR, hopt]; rfl
  have hOptdi : deaOptdi 21 13 11 = some (3, -4) := by
    rw [deaOptdi_eq_deaOptd, hopt]
  have hcalls : deaOptdCalls 21 13 11 = 4 := by
    rw [deaOptdCalls_eq_deaRCalls, (deaR_early_stop hfirst).1]
  have heuclid : euclidCalls 21 13 = 7 := by
    rw [euclidCalls_of_ne_zero (by decide), show (21 : ℤ).fmod 13 = 8 by decide]
    rw [euclidCalls_of_ne_zero (by decide), show (13 : ℤ).fmod 8 = 5 by decide]
    rw [euclidCalls_of_ne_zero (by decide), show (8 : ℤ).fmod 5 = 3 by decide]
    rw [euclidCalls_of_ne_zero (by decide), show (5 : ℤ).fmod 3 = 2 by decide]
    rw [euclidCalls_of_ne_zero (by decide), show (3 : ℤ).fmod 2 = 1 by decide]
    rw [euclidCalls_of_ne_zero (by decide), show (2 : ℤ).fmod 1 = 0 by decide]
    rw [euclidCalls_zero]
  have hf2 : deaRVal 21 13 11 2 = -1 := by
    have hpred := deaRVal_pred_stop hfirst
    have hstop := deaRVal_at_stop hfirst
    have hq2 : euclidQuot 21 13 2 = 1 := by
      have hdiv := euclidSeq_division (a := 21) (b := 13) (n := 2) (by rw [h3]; decide)
      rw [h2, h3, h4] at hdiv
      omega
    rw [hstop, h3, h4, hq2, show (11 - 5 : ℤ).fdiv 3 = 2 by decide] at hpred
    omega
  refine ⟨hfirst, hR, hopt, hOptdi, deaOptd_correct hopt, hcalls, heuclid, by decide, ?_⟩
  omega

/-- Joint non-degenerate witness for Appendix 6.1 Condition (2) (`c < 0`, `f(a_3, a_4) > 0`) on
`(a, b, c) = (21, 13, -1)` with `i = 3`. -/
theorem witness_solvable_cond2 :
    IsFirstSpecialIndex 21 13 (-1) 3 ∧
    deaOptd 21 13 (-1) = some (-5, 8) ∧
    IsDiophantineSol 21 13 (-1) (-5) 8 ∧
    (-1 : ℤ) < 0 ∧
    0 < deaRVal 21 13 (-1) 2 := by
  rcases euclidSeq_21_13_vals with ⟨h0, h1, h2, h3, h4⟩
  have hfirst : IsFirstSpecialIndex 21 13 (-1) 3 := by
    rw [isFirstSpecialIndex_iff]
    refine ⟨by rw [h4]; decide, ?_, ?_⟩
    · rw [inSpecialSet_iff_fmod_eq_zero, h3, h4]; decide
    · intro j hj
      rw [inSpecialSet_iff_fmod_eq_zero]
      interval_cases j
      · rw [h0, h1]; decide
      · rw [h1, h2]; decide
      · rw [h2, h3]; decide
  have hopt : deaOptd 21 13 (-1) = some (-5, 8) := by
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (21 : ℤ).fmod 13 = 8 by decide, show (21 : ℤ).fdiv 13 = 1 by decide]
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (13 : ℤ).fmod 8 = 5 by decide, show (13 : ℤ).fdiv 8 = 1 by decide]
    rw [deaOptd_of_fmod_ne_zero (by decide) (by decide)]
    rw [show (8 : ℤ).fmod 5 = 3 by decide, show (8 : ℤ).fdiv 5 = 1 by decide]
    rw [deaOptd_of_fmod_eq_zero (by decide) (by decide)]
    decide
  have hf2 : deaRVal 21 13 (-1) 2 = 3 := by
    have hpred := deaRVal_pred_stop hfirst
    have hstop := deaRVal_at_stop hfirst
    have hq2 : euclidQuot 21 13 2 = 1 := by
      have hdiv := euclidSeq_division (a := 21) (b := 13) (n := 2) (by rw [h3]; decide)
      rw [h2, h3, h4] at hdiv
      omega
    rw [hstop, h3, h4, hq2, show (-1 - 5 : ℤ).fdiv 3 = -2 by decide] at hpred
    omega
  refine ⟨hfirst, hopt, deaOptd_correct hopt, by decide, ?_⟩
  omega

/-- Non-degenerate unsolvable witness `(a, b, c) = (15, 9, 10)` (`gcd(15, 9) = 3 ∤ 10`): all three
algorithms return `none`, `euclidTerminal 15 9 = 3`, and no integer solution exists. -/
theorem witness_unsolvable :
    deaR 15 9 10 = none ∧
    deaOptd 15 9 10 = none ∧
    deaOptdi 15 9 10 = none ∧
    euclidTerminal 15 9 = 3 ∧
    ¬ ∃ x y : ℤ, IsDiophantineSol 15 9 10 x y := by
  have hndvd : ¬ (Int.gcd 15 9 : ℤ) ∣ 10 := by decide
  have hR : deaR 15 9 10 = none := (deaR_none_iff (by decide)).mpr hndvd
  have hOpt : deaOptd 15 9 10 = none := by
    have hmap := deaOptd_snd_eq_deaR 15 9 10
    rw [hR] at hmap
    cases h : deaOptd 15 9 10 with
    | none => rfl
    | some p => simp [h] at hmap
  have hOptdi : deaOptdi 15 9 10 = none := by
    rw [deaOptdi_eq_deaOptd, hOpt]
  have hterm : euclidTerminal 15 9 = 3 := by
    rw [euclidTerminal_eq_gcd_of_pos (by decide)]
    decide
  exact ⟨hR, hOpt, hOptdi, hterm, (deaR_none_not_solvable (by decide) hR).1⟩

/-- Witness illustrating why the Section 3.2 standing minimality hypothesis (`main.tex:159`) is
essential in Lemma 1 (`main.tex:179-182`): for `(a, b, c) = (13, 8, 33)`, `c ∈ c_4` (0-indexed
`i = 3`) and also `c ∈ c_2` (0-indexed `1 < 3`), and the second-order recurrence fails at `j = 0`
(`f(13, 8) = -4 ≠ -19 = f(5, 3) - f(8, 5) * q_0`). -/
theorem witness_lemma1_requires_minimality :
    InSpecialSet 13 8 3 33 ∧
    InSpecialSet 13 8 1 33 ∧
    deaRVal 13 8 33 0 = -4 ∧
    deaRVal 13 8 33 1 = 5 ∧
    deaRVal 13 8 33 2 = -14 ∧
    deaRVal 13 8 33 0 ≠ deaRVal 13 8 33 2 - deaRVal 13 8 33 1 * euclidQuot 13 8 0 := by
  have h2 : euclidSeq 13 8 2 = 5 := by
    rw [euclidSeq_two_of_ne_zero (by decide)]; decide
  have h3 : euclidSeq 13 8 3 = 3 := by
    rw [euclidSeq_add_two_of_ne_zero (by rw [h2]; decide), euclidSeq_one, h2]; decide
  have h4 : euclidSeq 13 8 4 = 2 := by
    rw [euclidSeq_add_two_of_ne_zero (by rw [h3]; decide), h2, h3]; decide
  have hmem3 : InSpecialSet 13 8 3 33 := by
    rw [inSpecialSet_iff_fmod_eq_zero, h3, h4]; decide
  have hmem1 : InSpecialSet 13 8 1 33 := by
    rw [inSpecialSet_iff_fmod_eq_zero, euclidSeq_one, h2]; decide
  have hR1 : deaR 8 5 33 = some 5 := by
    rw [deaR_of_fmod_eq_zero (by decide) (by decide)]; decide
  have hR0 : deaR 13 8 33 = some (-4) := by
    rw [deaR_of_fmod_ne_zero (by decide) (by decide), show (13 : ℤ).fmod 8 = 5 by decide, hR1]
    decide
  have hR2 : deaR 5 3 33 = some (-14) := by
    rw [deaR_of_fmod_ne_zero (by decide) (by decide), show (5 : ℤ).fmod 3 = 2 by decide]
    rw [deaR_of_fmod_eq_zero (by decide) (by decide)]
    decide
  have hf0 : deaRVal 13 8 33 0 = -4 := deaRVal_eq_of_eq_some (by simpa using hR0)
  have hf1 : deaRVal 13 8 33 1 = 5 := deaRVal_eq_of_eq_some (by simpa [h2] using hR1)
  have hf2 : deaRVal 13 8 33 2 = -14 := deaRVal_eq_of_eq_some (by simpa [h2, h3] using hR2)
  have hq0 : euclidQuot 13 8 0 = 1 := by rw [euclidQuot_zero]; decide
  refine ⟨hmem3, hmem1, hf0, hf1, hf2, ?_⟩
  rw [hf0, hf1, hf2, hq0]
  decide

/-- Witness illustrating the typographical duplication at `main.tex:463`: on
`(a, b, c) = (21, 13, 11)` at `j = 1` (`a_2 = 13, a_3 = 8, a_4 = 5, f(a_4, a_5) = 2 > 0`), the
literal duplicated product `2 * α * α` is strictly positive while neither Condition (1)
(`c > 0 ∧ u < 0`) nor Condition (2) (`c < 0 ∧ u > 0`) holds. -/
theorem witness_line463_duplication_counterexample :
    0 < 2 * appendixAlpha (euclidSeq 21 13 1) (euclidSeq 21 13 3) 11 *
        appendixAlpha (euclidSeq 21 13 1) (euclidSeq 21 13 3) 11 ∧
    ¬ ((0 < (11 : ℤ) ∧ deaRVal 21 13 11 3 < 0) ∨ ((11 : ℤ) < 0 ∧ 0 < deaRVal 21 13 11 3)) := by
  rcases euclidSeq_21_13_vals with ⟨_, _, _, h3, h4⟩
  have hf3 : deaRVal 21 13 11 3 = 2 := by
    have hfirst := witness_solvable_cond1.1
    rw [deaRVal_at_stop hfirst, h3, h4]
    decide
  refine ⟨?_, ?_⟩
  · rw [euclidSeq_one, h3]
    simp only [appendixAlpha]
    norm_num
  · rw [hf3]
    omega

end Papers.arxiv_2507_23216
