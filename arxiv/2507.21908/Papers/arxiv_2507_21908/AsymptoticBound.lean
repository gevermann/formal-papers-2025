module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa A. Huggan, M. E. Messinger, Dylan
   Pearson, "A note on the strength of a hypercube", arXiv:2507.21908,
   https://arxiv.org/abs/2507.21908. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import Papers.arxiv_2507_21908.PriorBounds
public import Papers.arxiv_2507_21908.Recurrence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$n$ Bound Comparison and Asymptotic Strength Upper Bound

This module formalizes Section 2.3 (*A comparison of upper bounds*) and the headline upper bound
of Huggan, Messinger, and Pearson (`arXiv:2507.21908`):

1. **Exact comparison for $5 \le n \le 13$**: exact evaluations of `paperUpper n`
   (`40, 78, 152, 300, 591, 1173, 2323, 4623, 9181`) against the Ichishima et al. (2018) upper
   bound $2^n + 2^{n-2} + 1$ (`41, 81, 161, 321, 641, 1281, 2561, 5121, 10241`), proving strict
   improvement for every $5 \le n \le 13$.
2. **Wallis/Hirschhorn central binomial bounds**: starting from
   `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul` ($\binom{2k}{k} < 4^k / \sqrt{\pi k}$ for
   $k \ge 1$), proves $\binom{2k}{k} < 4^{k-1}$ for $k \ge 6$ via $\pi > 3$, as well as the
   sharper threshold bounds $\binom{2k}{k} < 4^k / 8$ for $k \ge 21$ and $\binom{2k}{k} < 4^{k-2}$
   for $k \ge 82$ via $\pi > 3.14$.
3. **Closed-form even expansion and asymptotic upper bound**: establishes the exact finite-sum
   expansions of `paperUpper (2 * m + 2)` for $m \ge 2$ and $m \ge 6$ (showing the constant `527`),
   deduces $\mathrm{str}(Q_n) \le \mathrm{str}_f(Q_n) < 2^n + 2^{n-3} + 15$ for all $n \ge 14$
   (hence $\mathrm{str}(Q_n) \le 2^n + 2^{n-3} + 28$), and quantifies the improvement of
   $2^{n-3} - 27$ over the bound $2^n + 2^{n-2} + 1$.

## Main declarations

- `Papers.arxiv_2507_21908.paperUpper_six` through `paperUpper_thirteen`,
  `Papers.arxiv_2507_21908.tableTwo_bounds`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_lt_ichishima_of_five_le_thirteen`.
- `Papers.arxiv_2507_21908.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`,
  `Papers.arxiv_2507_21908.two_mul_choose_lt_four_pow_sub_one`,
  `Papers.arxiv_2507_21908.two_mul_choose_lt_four_pow_div_eight`,
  `Papers.arxiv_2507_21908.two_mul_choose_lt_four_pow_sub_two`.
- `Papers.arxiv_2507_21908.two_mul_sub_one_choose_eq`,
  `Papers.arxiv_2507_21908.paperUpper_two_mul_add_two_eq`,
  `Papers.arxiv_2507_21908.paperUpper_two_mul_add_two_split_six`,
  `Papers.arxiv_2507_21908.paperUpper_two_mul_add_two_real_eq`,
  `Papers.arxiv_2507_21908.paperUpper_two_mul_add_two_real_split_six`.
- `Papers.arxiv_2507_21908.strength_hypercubeGraph_lt_two_pow_add_fifteen`,
  `Papers.arxiv_2507_21908.strength_hypercubeGraph_le_asymptotic`,
  `Papers.arxiv_2507_21908.ichishima_sub_asymptotic_eq`.

## Source correspondence

Corresponds to `Strength_MessingerHuggan.tex` (`arXiv:2507.21908`,
Section 1 abstract/intro bound and Section 2.3):
- `\label{smalln}` (Table 2): `paperUpper_six`–`paperUpper_thirteen`, `tableTwo_bounds`,
  `strength_hypercubeGraph_lt_ichishima_of_five_le_thirteen`.
- `\ref{ineq}`: `two_mul_choose_lt_four_pow_div_sqrt_pi_mul`
  (recalling `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`).
- `\label{ineq6}`: `two_mul_choose_lt_four_pow_sub_one`.
- `\label{eqnlist1}`, `\label{eqnlistH}`:
  `paperUpper_two_mul_add_two_eq`, `paperUpper_two_mul_add_two_split_six`,
  `paperUpper_two_mul_add_two_real_eq`, `paperUpper_two_mul_add_two_real_split_six`.
- `\label{cor:last}`: `strength_hypercubeGraph_lt_two_pow_add_fifteen`,
  `strength_hypercubeGraph_le_asymptotic`.
- Section 2.3 tradeoff bounds and improvement gap: `two_mul_choose_lt_four_pow_div_eight`,
  `two_mul_choose_lt_four_pow_sub_two`, `ichishima_sub_asymptotic_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_21908

open Finset SimpleGraph

/-! ### 1. Exact Upper Bound Comparison for $5 \le n \le 13$ -/

section SmallValuesTable

private lemma paperUpper_step_eval {m prev val : ℕ} (hm : 3 ≤ m)
    (hprev : paperUpper (m - 1) = prev)
    (heq : prev + 2 ^ (m - 1) + (m - 2).choose ((m - 1) / 2) = val) :
    paperUpper m = val := by
  rw [paperUpper_step hm, hprev, heq]

/-- Exact value of `paperUpper 6`. -/
@[simp]
theorem paperUpper_six : paperUpper 6 = 78 :=
  paperUpper_step_eval (by decide) paperUpper_five (by decide)

/-- Exact value of `paperUpper 7`. -/
@[simp]
theorem paperUpper_seven : paperUpper 7 = 152 :=
  paperUpper_step_eval (by decide) paperUpper_six (by decide)

/-- Exact value of `paperUpper 8`. -/
@[simp]
theorem paperUpper_eight : paperUpper 8 = 300 :=
  paperUpper_step_eval (by decide) paperUpper_seven (by decide)

/-- Exact value of `paperUpper 9`. -/
@[simp]
theorem paperUpper_nine : paperUpper 9 = 591 :=
  paperUpper_step_eval (by decide) paperUpper_eight (by decide)

/-- Exact value of `paperUpper 10`. -/
@[simp]
theorem paperUpper_ten : paperUpper 10 = 1173 :=
  paperUpper_step_eval (by decide) paperUpper_nine (by decide)

/-- Exact value of `paperUpper 11`. -/
@[simp]
theorem paperUpper_eleven : paperUpper 11 = 2323 :=
  paperUpper_step_eval (by decide) paperUpper_ten (by decide)

/-- Exact value of `paperUpper 12`. -/
@[simp]
theorem paperUpper_twelve : paperUpper 12 = 4623 :=
  paperUpper_step_eval (by decide) paperUpper_eleven (by decide)

/-- Exact value of `paperUpper 13`. -/
@[simp]
theorem paperUpper_thirteen : paperUpper 13 = 9181 :=
  paperUpper_step_eval (by decide) paperUpper_twelve (by decide)

/-- For every `5 ≤ n ≤ 13`, the recurrence ordering strength `paperUpper n` strictly improves upon
the bound `2 ^ n + 2 ^ (n - 2) + 1` (verifying every row of the small-`n` comparison table). -/
theorem tableTwo_bounds :
    (paperUpper 5 = 40 ∧ 2 ^ 5 + 2 ^ 3 + 1 = 41) ∧
    (paperUpper 6 = 78 ∧ 2 ^ 6 + 2 ^ 4 + 1 = 81) ∧
    (paperUpper 7 = 152 ∧ 2 ^ 7 + 2 ^ 5 + 1 = 161) ∧
    (paperUpper 8 = 300 ∧ 2 ^ 8 + 2 ^ 6 + 1 = 321) ∧
    (paperUpper 9 = 591 ∧ 2 ^ 9 + 2 ^ 7 + 1 = 641) ∧
    (paperUpper 10 = 1173 ∧ 2 ^ 10 + 2 ^ 8 + 1 = 1281) ∧
    (paperUpper 11 = 2323 ∧ 2 ^ 11 + 2 ^ 9 + 1 = 2561) ∧
    (paperUpper 12 = 4623 ∧ 2 ^ 12 + 2 ^ 10 + 1 = 5121) ∧
    (paperUpper 13 = 9181 ∧ 2 ^ 13 + 2 ^ 11 + 1 = 10241) := by
  refine ⟨⟨paperUpper_five, by decide⟩, ⟨paperUpper_six, by decide⟩,
    ⟨paperUpper_seven, by decide⟩, ⟨paperUpper_eight, by decide⟩, ⟨paperUpper_nine, by decide⟩,
    ⟨paperUpper_ten, by decide⟩, ⟨paperUpper_eleven, by decide⟩, ⟨paperUpper_twelve, by decide⟩,
    ⟨paperUpper_thirteen, by decide⟩⟩

/-- For every `5 ≤ n ≤ 13`, `(hypercubeGraph n).strength ≤ paperUpper n < 2 ^ n + 2 ^ (n - 2) + 1`.
-/
theorem strength_hypercubeGraph_lt_ichishima_of_five_le_thirteen {n : ℕ} (hn5 : 5 ≤ n)
    (hn13 : n ≤ 13) :
    (hypercubeGraph n).strength ≤ (hypercubeGraph n).orderingStrength (paperBijection n) ∧
      (hypercubeGraph n).orderingStrength (paperBijection n) < 2 ^ n + 2 ^ (n - 2) + 1 := by
  refine ⟨(hypercubeGraph n).strength_le_orderingStrength (isVertexOrdering_paperBijection n), ?_⟩
  rw [orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ n)]
  interval_cases n
  · simp [paperUpper_five]
  · simp [paperUpper_six]
  · simp [paperUpper_seven]
  · simp [paperUpper_eight]
  · simp [paperUpper_nine]
  · simp [paperUpper_ten]
  · simp [paperUpper_eleven]
  · simp [paperUpper_twelve]
  · simp [paperUpper_thirteen]

end SmallValuesTable

/-! ### 2. Central Binomial Threshold Bounds from Wallis's Inequality -/

section CentralBinomialBounds

/-- For every `k ≥ 1`, $\binom{2k}{k} < 4^k / \sqrt{\pi k}$ (Wallis/Hirschhorn inequality,
recalling `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`). -/
theorem two_mul_choose_lt_four_pow_div_sqrt_pi_mul {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).choose k : ℝ) < 4 ^ k / Real.sqrt (Real.pi * k) :=
  Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hk

/-- For every `k ≥ 6`, $\binom{2k}{k} < 4^{k - 1}$. -/
theorem two_mul_choose_lt_four_pow_sub_one {k : ℕ} (hk : 6 ≤ k) :
    (2 * k).choose k < 4 ^ (k - 1) := by
  have hwallis := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ k)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_real : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (4 : ℝ) ^ 2 < Real.pi * (k : ℝ) := by nlinarith
  have hsqrt : (4 : ℝ) < Real.sqrt (Real.pi * (k : ℝ)) :=
    Real.lt_sqrt_of_sq_lt hsq
  have hdiv : (4 : ℝ) ^ k / Real.sqrt (Real.pi * (k : ℝ)) < (4 : ℝ) ^ k / 4 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hsqrt
  have hpow : (4 : ℝ) ^ k / 4 = ((4 ^ (k - 1) : ℕ) : ℝ) := by
    push_cast
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hreal : ((2 * k).choose k : ℝ) < ((4 ^ (k - 1) : ℕ) : ℝ) := by
    linarith [hwallis, hdiv, hpow]
  exact_mod_cast hreal

/-- For every `k ≥ 21`, $\binom{2k}{k} < 4^k / 8 = \frac{1}{2} \cdot 4^{k - 1}$. -/
theorem two_mul_choose_lt_four_pow_div_eight {k : ℕ} (hk : 21 ≤ k) :
    ((2 * k).choose k : ℝ) < 4 ^ k / 8 ∧
      (4 : ℝ) ^ k / 8 = (1 / 2 : ℝ) * 4 ^ (k - 1) := by
  have hwallis := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ k)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hk_real : (21 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (8 : ℝ) ^ 2 < Real.pi * (k : ℝ) := by nlinarith
  have hsqrt : (8 : ℝ) < Real.sqrt (Real.pi * (k : ℝ)) :=
    Real.lt_sqrt_of_sq_lt hsq
  have hdiv : (4 : ℝ) ^ k / Real.sqrt (Real.pi * (k : ℝ)) < (4 : ℝ) ^ k / 8 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hsqrt
  have hpow : (4 : ℝ) ^ k / 8 = (1 / 2 : ℝ) * (4 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  exact ⟨hwallis.trans hdiv, hpow⟩

/-- For every `k ≥ 82`, $\binom{2k}{k} < 4^{k - 2}$ (equivalently $< 4^k / 16$ in $\mathbb{R}$). -/
theorem two_mul_choose_lt_four_pow_sub_two {k : ℕ} (hk : 82 ≤ k) :
    (2 * k).choose k < 4 ^ (k - 2) ∧ ((2 * k).choose k : ℝ) < 4 ^ k / 16 := by
  have hwallis := Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul (by omega : 1 ≤ k)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hk_real : (82 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsq : (16 : ℝ) ^ 2 < Real.pi * (k : ℝ) := by nlinarith
  have hsqrt : (16 : ℝ) < Real.sqrt (Real.pi * (k : ℝ)) :=
    Real.lt_sqrt_of_sq_lt hsq
  have hdiv : (4 : ℝ) ^ k / Real.sqrt (Real.pi * (k : ℝ)) < (4 : ℝ) ^ k / 16 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hsqrt
  have hreal : ((2 * k).choose k : ℝ) < 4 ^ k / 16 := hwallis.trans hdiv
  have hpow : (4 : ℝ) ^ k / 16 = ((4 ^ (k - 2) : ℕ) : ℝ) := by
    push_cast
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    norm_num
  refine ⟨by exact_mod_cast hreal.trans_eq hpow, hreal⟩

end CentralBinomialBounds

/-! ### 3. Even-Dimension Expansion and Asymptotic Upper Bound ($n \ge 14$) -/

section AsymptoticUpperBound

/-- For `k ≥ 1`, $2 \binom{2k - 1}{k} = \binom{2k}{k}$. -/
theorem two_mul_sub_one_choose_eq {k : ℕ} (hk : 1 ≤ k) :
    2 * (2 * k - 1).choose k = (2 * k).choose k := by
  have hpas : (2 * k).choose k = (2 * k - 1).choose (k - 1) + (2 * k - 1).choose k := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, show k = (k - 1) + 1 by omega,
      Nat.choose_succ_succ]
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  have hsymm : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
    have hs := (Nat.choose_symm (by omega : k - 1 ≤ 2 * k - 1)).symm
    rwa [show 2 * k - 1 - (k - 1) = k by omega] at hs
  omega

/-- Closed-form sum formula for `paperUpper (2 * m + 2)` when `m ≥ 2` (exact integer form of
$5 + 2^n + \frac{3}{2} \sum_{k=2}^{m} \binom{2k}{k}$). -/
theorem paperUpper_two_mul_add_two_eq {m : ℕ} (hm : 2 ≤ m) :
    2 * paperUpper (2 * m + 2) =
      2 * (5 + 2 ^ (2 * m + 2)) + 3 * ∑ k ∈ Finset.Ico 2 (m + 1), (2 * k).choose k := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show 2 * 2 + 2 = 6 by rfl, paperUpper_six]
    decide
  | succ k hk ih =>
    have hstep := paperUpper_two_step (m := 2 * (k + 1) + 2) (by omega)
    have hsub1 : 2 * (k + 1) + 2 - 2 = 2 * k + 2 := by omega
    have hsub2 : 2 * (k + 1) + 2 - 3 = 2 * k + 1 := by omega
    have hdiv1 : (2 * k + 2) / 2 = k + 1 := by omega
    have hdiv2 : (2 * (k + 1) + 2 - 1) / 2 = k + 1 := by omega
    rw [hsub1, hsub2, hdiv1, hdiv2] at hstep
    have hico : Finset.Ico 2 (k + 1 + 1) = insert (k + 1) (Finset.Ico 2 (k + 1)) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Ico 2 (k + 1) := by simp
    have hcho := two_mul_sub_one_choose_eq (k := k + 1) (by omega)
    have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by
      conv_lhs => rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]
      norm_num
      ring
    have htwo : 2 * (k + 1) = 2 * k + 2 := by ring
    have hpas_k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hpas_k, htwo] at hcho
    have hterm : (2 * (k + 1)).choose (k + 1) = (2 * k + 2).choose (k + 1) := by rw [htwo]
    rw [hico, Finset.sum_insert hnot, hterm]
    omega

/-- Real-valued closed-form sum formula for `paperUpper (2 * m + 2)` when `m ≥ 2`. -/
theorem paperUpper_two_mul_add_two_real_eq {m : ℕ} (hm : 2 ≤ m) :
    (paperUpper (2 * m + 2) : ℝ) =
      5 + 2 ^ (2 * m + 2) + (3 / 2 : ℝ) * ∑ k ∈ Finset.Ico 2 (m + 1), ((2 * k).choose k : ℝ) := by
  have hnat : ((2 * paperUpper (2 * m + 2) : ℕ) : ℝ) =
      ((2 * (5 + 2 ^ (2 * m + 2)) + 3 * ∑ k ∈ Finset.Ico 2 (m + 1), (2 * k).choose k : ℕ) : ℝ) := by
    exact_mod_cast paperUpper_two_mul_add_two_eq hm
  push_cast at hnat
  linarith

/-- Split expansion of `paperUpper (2 * m + 2)` at `k = 6` for `m ≥ 6` (`n ≥ 14`), isolating
the constant `527`. -/
theorem paperUpper_two_mul_add_two_split_six {m : ℕ} (hm : 6 ≤ m) :
    2 * paperUpper (2 * m + 2) =
      2 * (2 ^ (2 * m + 2) + 527) + 3 * ∑ k ∈ Finset.Ico 6 (m + 1), (2 * k).choose k := by
  have hbase := paperUpper_two_mul_add_two_eq (by omega : 2 ≤ m)
  have hsplit : ∑ k ∈ Finset.Ico 2 (m + 1), (2 * k).choose k =
      (∑ k ∈ Finset.Ico 2 6, (2 * k).choose k) + ∑ k ∈ Finset.Ico 6 (m + 1), (2 * k).choose k := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ 6) (by omega : 6 ≤ m + 1)]
  have hlow : ∑ k ∈ Finset.Ico 2 6, (2 * k).choose k = 348 := by decide
  omega

/-- Real-valued split expansion of `paperUpper (2 * m + 2)` at `k = 6` for `m ≥ 6`, yielding
$2^n + \frac{3}{2} \sum_{k=6}^{m} \binom{2k}{k} + 527$. -/
theorem paperUpper_two_mul_add_two_real_split_six {m : ℕ} (hm : 6 ≤ m) :
    (paperUpper (2 * m + 2) : ℝ) =
      2 ^ (2 * m + 2) +
        (3 / 2 : ℝ) * ∑ k ∈ Finset.Ico 6 (m + 1), ((2 * k).choose k : ℝ) + 527 := by
  have hnat : ((2 * paperUpper (2 * m + 2) : ℕ) : ℝ) =
      ((2 * (2 ^ (2 * m + 2) + 527) +
        3 * ∑ k ∈ Finset.Ico 6 (m + 1), (2 * k).choose k : ℕ) : ℝ) := by
    exact_mod_cast paperUpper_two_mul_add_two_split_six hm
  push_cast at hnat
  linarith

private lemma three_mul_sum_four_pow_sub_one {m : ℕ} (hm : 6 ≤ m) :
    3 * ∑ k ∈ Finset.Ico 6 (m + 1), 4 ^ (k - 1) = 4 ^ m - 4 ^ 5 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hico : Finset.Ico 6 7 = {6} := by decide
    rw [hico, Finset.sum_singleton]
    decide
  | succ k hk ih =>
    have hico : Finset.Ico 6 (k + 1 + 1) = insert (k + 1) (Finset.Ico 6 (k + 1)) := by
      ext r
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Ico 6 (k + 1) := by simp
    have hle : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [pow_succ]; ring
    rw [hico, Finset.sum_insert hnot, show k + 1 - 1 = k by omega, Nat.mul_add, ih, hpow]
    omega

private lemma paperUpper_lt_even_of_ge_fourteen {m : ℕ} (hm : 6 ≤ m) :
    paperUpper (2 * m + 2) < 2 ^ (2 * m + 2) + 2 ^ (2 * m - 1) + 15 := by
  have hsplit := paperUpper_two_mul_add_two_split_six hm
  have hne : (Finset.Ico 6 (m + 1)).Nonempty := ⟨6, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_lt :
      ∑ k ∈ Finset.Ico 6 (m + 1), (2 * k).choose k < ∑ k ∈ Finset.Ico 6 (m + 1), 4 ^ (k - 1) :=
    Finset.sum_lt_sum_of_nonempty hne fun k hk ↦
      two_mul_choose_lt_four_pow_sub_one (Finset.mem_Ico.mp hk).1
  have hgeom := three_mul_sum_four_pow_sub_one hm
  have hpow4 : 4 ^ m = 2 * 2 ^ (2 * m - 1) := by
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    ring
  have hfive : 4 ^ 5 = 1024 := by decide
  have hge5 : 1024 ≤ 2 * 2 ^ (2 * m - 1) := by
    rw [← hpow4]
    exact (by decide : 1024 = 4 ^ 5) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Sharp upper bound for all `n ≥ 14`:
$\mathrm{str}(Q_n) \le \mathrm{str}_f(Q_n) < 2^n + 2^{n - 3} + 15$. -/
theorem strength_hypercubeGraph_lt_two_pow_add_fifteen {n : ℕ} (hn : 14 ≤ n) :
    (hypercubeGraph n).strength ≤ (hypercubeGraph n).orderingStrength (paperBijection n) ∧
      (hypercubeGraph n).orderingStrength (paperBijection n) < 2 ^ n + 2 ^ (n - 3) + 15 := by
  refine ⟨(hypercubeGraph n).strength_le_orderingStrength (isVertexOrdering_paperBijection n), ?_⟩
  rw [orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper (by omega : 2 ≤ n)]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : n = 2 * (m - 1) + 2 := by omega
    have hle := paperUpper_lt_even_of_ge_fourteen (m := m - 1) (by omega)
    have hsub : 2 * (m - 1) - 1 = n - 3 := by omega
    rwa [← hm', hsub] at hle
  · have hev : n - 1 = 2 * (m - 1) + 2 := by omega
    have hprev := paperUpper_lt_even_of_ge_fourteen (m := m - 1) (by omega)
    have hsub : 2 * (m - 1) - 1 = n - 4 := by omega
    rw [← hev, hsub] at hprev
    have hstep := paperUpper_step (m := n) (by omega)
    have hcho := two_mul_sub_one_choose_eq (k := m) (by omega)
    have hbin : (2 * m).choose m < 4 ^ (m - 1) := two_mul_choose_lt_four_pow_sub_one (by omega)
    have h4pow : 4 ^ (m - 1) = 2 * 2 ^ (n - 4) := by
      have h4 : 4 ^ (m - 1) = 2 ^ (2 * (m - 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4]
      conv_lhs => rw [show 2 * (m - 1) = (n - 4) + 1 by omega, pow_succ]
      ring
    have hdiv : (n - 1) / 2 = m := by omega
    have hsub2 : n - 2 = 2 * m - 1 := by omega
    rw [hdiv, hsub2] at hstep
    have hpow_n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    have hpow_n3 : 2 ^ (n - 3) = 2 ^ (n - 4) + 2 ^ (n - 4) := by
      conv_lhs => rw [show n - 3 = (n - 4) + 1 by omega, pow_succ]
      ring
    omega

/-- Asymptotic upper bound on hypercube strength: for all `n ≥ 14`,
$\mathrm{str}(Q_n) \le 2^n + 2^{n - 3} + 28$. -/
theorem strength_hypercubeGraph_le_asymptotic {n : ℕ} (hn : 14 ≤ n) :
    (hypercubeGraph n).strength ≤ 2 ^ n + 2 ^ (n - 3) + 28 := by
  obtain ⟨h1, h2⟩ := strength_hypercubeGraph_lt_two_pow_add_fifteen hn
  omega

/-- Exact improvement margin over `2^n + 2^{n-2} + 1`: for all `n ≥ 14`,
$(2^n + 2^{n - 2} + 1) = (2^n + 2^{n - 3} + 28) + (2^{n - 3} - 27)$ with $2^{n - 3} > 27$. -/
theorem ichishima_sub_asymptotic_eq {n : ℕ} (hn : 14 ≤ n) :
    2 ^ n + 2 ^ (n - 2) + 1 = (2 ^ n + 2 ^ (n - 3) + 28) + (2 ^ (n - 3) - 27) ∧
      27 < 2 ^ (n - 3) := by
  have hge : 2 ^ 11 ≤ 2 ^ (n - 3) := Nat.pow_le_pow_right (by decide) (by omega)
  have h211 : (2 ^ 11 : ℕ) = 2048 := by decide
  have hpow : 2 ^ (n - 2) = 2 ^ (n - 3) + 2 ^ (n - 3) := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]
    ring
  omega

end AsymptoticUpperBound

end Papers.arxiv_2507_21908
