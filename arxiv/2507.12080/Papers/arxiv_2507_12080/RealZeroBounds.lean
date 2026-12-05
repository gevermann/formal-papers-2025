/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrityunjoy Charan, Jaban Meher, and Siddhi
   Pathak, "Variant of Ramanujan polynomials and a conjecture of Maji & Sarkar",
   arXiv:2507.12080 (v1), https://arxiv.org/abs/2507.12080. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2507_12080.PolynomialDefs
public import Papers.arxiv_2507_12080.RealZeros
public import Papers.arxiv_2507_12080.ZetaBounds

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Quantitative Zero-Location Bounds for Variant Ramanujan Polynomials

Formalizes Section 3 (`\label{real-zero-location-aux-thm}` and the remark on lines 726–727,
1090–1093), Theorem 1.2, the repaired `\ell = 1` upper bound, and
the Murty–Smyth–Wang `(2, 2.2)` enclosure and limit `\beta_{k,1} → 2` from
`On_Maji-Sarkar_conjecture.tex` (arXiv:2507.12080).

## Main declarations

* `Papers.arxiv_2507_12080.eval_pos_of_two_mul_zeta_two_pow_le`,
  `Papers.arxiv_2507_12080.isRoot_sq_lt_upper_of_two_le`,
  `Papers.arxiv_2507_12080.betaZero_lt_upper_of_two_le`,
  `Papers.arxiv_2507_12080.betaZero_gt_lower_of_odd`,
  `Papers.arxiv_2507_12080.betaZero_mem_Ioo_of_odd`: localization intervals for `\beta_{k,\ell}`.
* `Papers.arxiv_2507_12080.alphaZero_lt_upper_of_two_le`,
  `Papers.arxiv_2507_12080.alphaZero_gt_lower_of_odd`,
  `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_of_odd`: localization intervals for
  `\alpha_{k,\ell}`.
* `Papers.arxiv_2507_12080.isRoot_sq_lt_repaired_of_one`,
  `Papers.arxiv_2507_12080.alphaZero_lt_repaired_of_one`: repaired `\ell = 1` upper bound
  `\alpha_{k,1} < 4 (1 + 3 / (4k))`.
* `Papers.arxiv_2507_12080.isRoot_sq_lt_of_one`,
  `Papers.arxiv_2507_12080.betaZero_lt_of_one`,
  `Papers.arxiv_2507_12080.eval_two_monicEvenCounterpart_eq_of_one`,
  `Papers.arxiv_2507_12080.eval_two_monicEvenCounterpart_lt_zero_of_one`,
  `Papers.arxiv_2507_12080.two_lt_betaZero_of_one`,
  `Papers.arxiv_2507_12080.four_lt_alphaZero_of_one`,
  `Papers.arxiv_2507_12080.tendsto_betaZero_one`: Murty–Smyth–Wang `(2, 2.2)` enclosure and limit
  `\beta_{k,1} → 2`.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`:
  * `\label{real-zero-location-aux-thm}` (Theorem 3.1) and Remark (lines 726–727, 1090–1093):
    `Papers.arxiv_2507_12080.eval_pos_of_two_mul_zeta_two_pow_le`,
    `Papers.arxiv_2507_12080.isRoot_sq_lt_upper_of_two_le`,
    `Papers.arxiv_2507_12080.betaZero_lt_upper_of_two_le`,
    `Papers.arxiv_2507_12080.betaZero_gt_lower_of_odd`,
    `Papers.arxiv_2507_12080.betaZero_mem_Ioo_of_odd`.
  * `\label{main-thm-real-l-odd}` (Theorem 1.2) and Murty–Smyth–Wang bound (line 164):
    `Papers.arxiv_2507_12080.alphaZero_lt_upper_of_two_le`,
    `Papers.arxiv_2507_12080.alphaZero_gt_lower_of_odd`,
    `Papers.arxiv_2507_12080.alphaZero_mem_Ioo_of_odd`,
    `Papers.arxiv_2507_12080.isRoot_sq_lt_repaired_of_one`,
    `Papers.arxiv_2507_12080.alphaZero_lt_repaired_of_one`,
    `Papers.arxiv_2507_12080.isRoot_sq_lt_of_one`,
    `Papers.arxiv_2507_12080.betaZero_lt_of_one`,
    `Papers.arxiv_2507_12080.eval_two_monicEvenCounterpart_eq_of_one`,
    `Papers.arxiv_2507_12080.eval_two_monicEvenCounterpart_lt_zero_of_one`,
    `Papers.arxiv_2507_12080.two_lt_betaZero_of_one`,
    `Papers.arxiv_2507_12080.four_lt_alphaZero_of_one`,
    `Papers.arxiv_2507_12080.tendsto_betaZero_one`.

## Formalization Notes

* **Erratum #2** (`\label{main-thm-real-l-odd}` and `\label{real-zero-location-aux-thm}`,
  proof lines 714–718): the paper claims the `4^{-k}` upper bound `4 (1 + 3 / 4^k)` for all odd
  `\ell ≥ 1`. At `\ell = 1`, `(2 \zeta(2))^{(\ell-1)/j} = 1` is constant in `j`, so
  `1 + 3 d_1 4^{j-(k+1)} / j` peaks at `j = k` (giving `1 + 3 / (4k)`), not at `j = 1`. The
  `4 (1 + 3 / 4^k)` bound fails at `(k, \ell) = (7, 1)` and all `k ≥ 7`. We formalize the valid
  `2 ≤ \ell` (hence `3 ≤ \ell`, odd `\ell`) bound and the repaired `\ell = 1` bound
  `\beta^2 < 4 (1 + 3 / (4k))` (`Papers.arxiv_2507_12080.isRoot_sq_lt_repaired_of_one`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Filter Finset Polynomial
open scoped Topology

section ZeroLocationBounds

private lemma eval_monicEvenCounterpart_eq_sum_qCoeff' (k ℓ : ℕ) (x : ℝ) :
    (monicEvenCounterpart k ℓ).eval x =
      x ^ (2 * k + 2) + (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) -
        (2 : ℝ) ^ ℓ *
          ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ * x ^ (2 * j) := by
  rw [monicEvenCounterpart_eq_sum_zeta, eval_sub, eval_add, eval_pow, eval_X, eval_C,
    eval_mul, eval_C, eval_finsetSum]
  refine congrArg (_ - (2 : ℝ) ^ ℓ * ·) (sum_congr rfl fun j _ ↦ ?_)
  rw [eval_mul, eval_C, eval_pow, eval_X, qCoeff_def]

private lemma not_isRoot_of_eval_sqrt_pos' {k ℓ : ℕ} {β : ℝ}
    (hpos : 0 < (monicEvenCounterpart k ℓ).eval (Real.sqrt (β ^ 2)))
    (hβ : (monicEvenCounterpart k ℓ).IsRoot β) : False := by
  have hzero : (monicEvenCounterpart k ℓ).eval (Real.sqrt (β ^ 2)) = 0 := by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice β with h | h <;> rw [h]
    · exact hβ
    · rw [eval_neg_monicEvenCounterpart]; exact hβ
  linarith

private lemma eval_sqrt_div_pow_gt_sum_of_four_lt {k ℓ : ℕ} (hk : 1 ≤ k)
    {u : ℝ} (hu4 : 4 < u) :
    ∑ j ∈ Icc 1 k,
        (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j -
          (2 * qCoeff k j) ^ ℓ / u ^ j) <
      (monicEvenCounterpart k ℓ).eval (Real.sqrt u) / u ^ (k + 1) := by
  have hu0 : 0 < u := by linarith
  have hu_pow_pos : 0 < u ^ (k + 1) := pow_pos hu0 (k + 1)
  have hsqrt_pow : ∀ m : ℕ, (Real.sqrt u) ^ (2 * m) = u ^ m := fun m ↦ by
    rw [pow_mul, Real.sq_sqrt hu0.le]
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff' k ℓ (Real.sqrt u),
    show 2 * k + 2 = 2 * (k + 1) by ring, hsqrt_pow (k + 1)]
  have hdiv_eq :
      (u ^ (k + 1) + (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) -
          (2 : ℝ) ^ ℓ * ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) *
            (qCoeff k j) ^ ℓ * (Real.sqrt u) ^ (2 * j)) / u ^ (k + 1) =
        1 + (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) / u ^ (k + 1) -
          ∑ j ∈ Icc 1 k,
            (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (2 * qCoeff k j) ^ ℓ / u ^ (k + 1 - j) := by
    rw [sub_div, add_div, div_self hu_pow_pos.ne', mul_sum, sum_div]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Icc] at hj
    rw [hsqrt_pow j, show u ^ (k + 1) = u ^ j * u ^ (k + 1 - j) by
      rw [← pow_add, show j + (k + 1 - j) = k + 1 by omega], mul_pow]
    have huj : u ^ j ≠ 0 := pow_ne_zero j hu0.ne'
    have huk : u ^ (k + 1 - j) ≠ 0 := pow_ne_zero _ hu0.ne'
    field_simp
  rw [hdiv_eq]
  have hreidx :
      ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (2 * qCoeff k j) ^ ℓ / u ^ (k + 1 - j) ≤
        ∑ j ∈ Icc 1 k, (2 * qCoeff k j) ^ ℓ / u ^ j := by
    have hbij :
        ∑ j ∈ Icc 1 k,
            (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (2 * qCoeff k j) ^ ℓ / u ^ (k + 1 - j) =
          ∑ j ∈ Icc 1 k,
            (-1 : ℝ) ^ ((ℓ + 1) * (k + (k + 1 - j))) * (2 * qCoeff k j) ^ ℓ / u ^ j := by
      refine sum_bij (fun j _ ↦ k + 1 - j)
        (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨k + 1 - j, mem_Icc.mpr (by omega), by omega⟩)
        fun j hj ↦ by
          rw [mem_Icc] at hj
          rw [show k + 1 - (k + 1 - j) = j by omega, qCoeff_symm (by omega)]
    rw [hbij]
    refine sum_le_sum fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hneg1_le : (-1 : ℝ) ^ ((ℓ + 1) * (k + (k + 1 - j))) ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ ((ℓ + 1) * (k + (k + 1 - j))) with h1 | h1 <;> linarith
    have hq_nonneg : 0 ≤ (2 * qCoeff k j) ^ ℓ / u ^ j := by
      have hqpos := zero_lt_one.trans (one_lt_qCoeff hk hj.1 hj.2); positivity
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right hneg1_le hq_nonneg).trans_eq (one_mul _)
  have h1_eq : (1 : ℝ) =
      (∑ j ∈ Icc 1 k, 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j) +
        2 * ∑' m : ℕ,
          (riemannZeta ((2 * (m + k + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (m + k + 1) := by
    have hsplit := summable_riemannZeta_two_mul_div_four_pow.sum_add_tsum_nat_add k
    rw [tsum_riemannZeta_two_mul_div_four_pow] at hsplit
    have hsum_Icc :
        ∑ j ∈ range k, (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1) =
          ∑ j ∈ Icc 1 k, (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j :=
      sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by rw [mem_range] at hj; rw [mem_Icc]; omega) (fun _ _ _ _ heq ↦ by omega)
        (fun j hj ↦ by rw [mem_Icc] at hj; exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩)
        fun _ _ ↦ rfl
    rw [hsum_Icc] at hsplit
    have hmul : 2 * ∑ j ∈ Icc 1 k, (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j =
        ∑ j ∈ Icc 1 k, 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    linarith
  have htail_gt : 1 / u ^ (k + 1) <
      2 * ∑' m : ℕ, (riemannZeta ((2 * (m + k + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (m + k + 1) := by
    have hsumm : Summable fun m : ℕ ↦
        (riemannZeta ((2 * (m + k + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (m + k + 1) :=
      (summable_nat_add_iff k).mpr summable_riemannZeta_two_mul_div_four_pow
    have h0_le := hsumm.le_tsum 0 fun m _ ↦ by
      have hpos := Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 2 * (m + k + 1)); positivity
    have hz1 := one_lt_riemannZeta_nat_re (by omega : 2 ≤ 2 * (k + 1))
    simp only [zero_add] at h0_le
    have hinv_lt : 1 / u ^ (k + 1) < 1 / (4 : ℝ) ^ (k + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hu4 (by norm_num) (by omega))
    have h2_gt : 2 / (4 : ℝ) ^ (k + 1) <
        2 * ((riemannZeta ((2 * (k + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (k + 1)) := by
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have h1_lt_2 : 1 / (4 : ℝ) ^ (k + 1) < 2 / (4 : ℝ) ^ (k + 1) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hneg1_ge : -(1 / u ^ (k + 1)) ≤ (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) / u ^ (k + 1) := by
    have hge : (-1 : ℝ) ≤ (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) := by
      rcases neg_one_pow_eq_or ℝ ((ℓ + 1) * (k + 1)) with h1 | h1 <;> linarith
    rw [← neg_div]; exact div_le_div_of_nonneg_right hge hu_pow_pos.le
  rw [sum_sub_distrib]; linarith

private lemma zeta_term_nonneg_of_two_le {k ℓ j : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) {u : ℝ}
    (hu : (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
      (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) ≤ u) :
    (2 * qCoeff k j) ^ ℓ / u ^ j ≤ 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j := by
  have hz2_gt : 1 < (riemannZeta 2).re := one_lt_riemannZeta_nat_re le_rfl
  have hdl_pos : 0 < ((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4) := by
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 7 / 4) (by omega : ℓ ≠ 0)]
  have hc_gt1 : 1 < 1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k := by
    have : 0 < 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k := by positivity
    linarith
  have hz2j_pos := Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 2 * j)
  have hz2j_le : (riemannZeta ((2 * j : ℕ) : ℂ)).re ≤ (riemannZeta 2).re := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · norm_num
    · exact (riemannZeta_nat_re_lt_of_lt le_rfl (by omega)).le
  have hratio_gt : 1 < (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    (one_lt_div (Harmonic.riemannZeta_nat_re_pos (by omega))).mpr
      (riemannZeta_nat_re_lt_of_lt (by omega) (by omega))
  have hx_lt := riemannZeta_div_sub_one_lt hk hj1 hjk
  let x := (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
    (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re - 1
  have h14_le : (1 / 4 : ℝ) ^ (k + 1 - j) ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (by omega : 1 ≤ k + 1 - j)
  have hx_le : x ≤ 3 / 4 := by dsimp only [x]; linarith
  have hsec := one_add_pow_le_one_add_mul (b := 3 / 4) (x := x) (by norm_num)
    (by dsimp only [x]; linarith) hx_le (by omega : 1 ≤ ℓ)
  have hratio_pow :
      ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ ≤
        1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) ^ (k + 1 - j) := by
    have h1x : 1 + x = (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re := by dsimp only [x]; ring
    rw [h1x, show (1 + (3 / 4 : ℝ)) = 7 / 4 by norm_num] at hsec
    have hmul := mul_le_mul_of_nonneg_left hx_lt.le hdl_pos.le
    have hmul_eq : (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (3 * (1 / 4 : ℝ) ^ (k + 1 - j)) =
        3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) ^ (k + 1 - j) := by ring
    linarith
  have hbase_le : (2 * (riemannZeta 2).re) ^ (ℓ - 1) *
      (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) ≤ u / 4 := by
    have hmul_eq : (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) =
        4 * (2 * (riemannZeta 2).re) ^ (ℓ - 1) := by
      rw [show ℓ + 1 = (ℓ - 1) + 2 by omega, pow_add, mul_pow]; ring
    rw [hmul_eq] at hu; linarith
  have hkey : (2 * (riemannZeta 2).re) ^ (ℓ - 1) *
      (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) ^ (k + 1 - j)) ≤ (u / 4) ^ j := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [pow_one, show k + 1 - 1 = k by omega, one_div_pow, one_div, ← div_eq_mul_inv]
      exact hbase_le
    · have hd_le : 1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) ^ (k + 1 - j) ≤
          (7 / 4 : ℝ) ^ ℓ := by
        have hmul := mul_le_mul_of_nonneg_left h14_le hdl_pos.le
        linarith [show 1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) =
          (7 / 4 : ℝ) ^ ℓ by ring]
      have h74_lt := seven_fourths_pow_lt_two_mul_zeta_two_pow hℓ
      have hbase_ge : (2 * (riemannZeta 2).re) ^ (ℓ - 1) ≤ u / 4 :=
        le_trans (le_mul_of_one_le_right (by positivity) hc_gt1.le) hbase_le
      calc (2 * (riemannZeta 2).re) ^ (ℓ - 1) *
            (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) * (1 / 4 : ℝ) ^ (k + 1 - j))
          ≤ (2 * (riemannZeta 2).re) ^ (ℓ - 1) * (7 / 4 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_left hd_le (by positivity)
        _ ≤ (2 * (riemannZeta 2).re) ^ (ℓ - 1) * (2 * (riemannZeta 2).re) ^ (ℓ - 1) :=
            mul_le_mul_of_nonneg_left h74_lt.le (by positivity)
        _ = ((2 * (riemannZeta 2).re) ^ (ℓ - 1)) ^ 2 := by ring
        _ ≤ ((2 * (riemannZeta 2).re) ^ (ℓ - 1)) ^ j :=
            pow_le_pow_right₀ (one_le_pow₀ (by linarith [hz2_gt])) hj2
        _ ≤ (u / 4) ^ j := pow_le_pow_left₀ (by positivity) hbase_ge j
  have h2z_le : 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re ≤ 2 * (riemannZeta 2).re :=
    mul_le_mul_of_nonneg_left hz2j_le (by norm_num)
  have hcomb := (mul_le_mul (pow_le_pow_left₀ (by positivity) h2z_le (ℓ - 1))
    hratio_pow (by positivity) (by positivity)).trans hkey
  have hq_eq : (2 * qCoeff k j) ^ ℓ = (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) *
      ((2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) ^ (ℓ - 1) *
        ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
          (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) := by
    rw [qCoeff_def]
    have hpow_l : (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) ^ ℓ =
        (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) *
          (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
    rw [show 2 * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
        (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) =
      (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) *
        ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
          (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) by ring, mul_pow, hpow_l, mul_assoc]
  have h4_ge : 4 < u := by
    have h2l : (8 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ ℓ + 1)
      norm_num at this ⊢; exact this
    have hz1 : 1 ≤ (riemannZeta 2).re ^ (ℓ - 1) := one_le_pow₀ hz2_gt.le
    have h1 : 8 ≤ (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) := by nlinarith
    have h2 : 8 < (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
        (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by nlinarith
    linarith
  rw [hq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hcomb
    (by positivity : 0 ≤ 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re * (4 : ℝ) ^ j)
  have hu4_ne : (4 : ℝ) ^ j ≠ 0 := by positivity
  calc 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
        ((2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) ^ (ℓ - 1) *
          ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
            (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) * (4 : ℝ) ^ j
      = 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re * (4 : ℝ) ^ j *
          ((2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re) ^ (ℓ - 1) *
            ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
              (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ) := by ring
    _ ≤ 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re * (4 : ℝ) ^ j * (u / 4) ^ j := hm
    _ = 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re * u ^ j := by rw [div_pow]; field_simp

/-- Positivity criterion for `1 ≤ k` and `2 ≤ ℓ`: if
`u ≥ 2^{ℓ+1} ζ(2)^{ℓ-1} (1 + 3 d_ℓ / 4^k)` then `M_{k,ℓ}(√u) > 0`. -/
theorem eval_pos_of_two_mul_zeta_two_pow_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) {u : ℝ}
    (hu : (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
        (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) ≤ u) :
    0 < (monicEvenCounterpart k ℓ).eval (Real.sqrt u) := by
  have hz2_gt : 1 < (riemannZeta 2).re := one_lt_riemannZeta_nat_re le_rfl
  have hdl_pos : 0 < ((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4) := by
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 7 / 4) (by omega : ℓ ≠ 0)]
  have hc_gt1 : 1 < 1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k := by
    have : 0 < 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k := by positivity
    linarith
  have h2pow_ge : (8 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ ℓ + 1)
    norm_num at this ⊢; exact this
  have hz2pow_ge : 1 ≤ (riemannZeta 2).re ^ (ℓ - 1) := one_le_pow₀ hz2_gt.le
  have h1 : 8 ≤ (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) := by nlinarith
  have h2 : 8 < (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
      (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by nlinarith
  have hu4 : 4 < u := by linarith
  have hmain := eval_sqrt_div_pow_gt_sum_of_four_lt (ℓ := ℓ) hk hu4
  have hterms :
      0 ≤ ∑ j ∈ Icc 1 k,
        (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j -
          (2 * qCoeff k j) ^ ℓ / u ^ j) := by
    refine sum_nonneg fun j hj ↦ ?_
    rw [mem_Icc] at hj
    linarith [zeta_term_nonneg_of_two_le hk hℓ hj.1 hj.2 hu]
  exact (div_pos_iff_of_pos_right (pow_pos (by linarith) (k + 1))).mp
    (lt_of_le_of_lt hterms hmain)

/-- Squared upper bound for every real root `β` of `monicEvenCounterpart k ℓ` when `1 ≤ k` and
`2 ≤ ℓ` (without parity restriction on `ℓ`). -/
theorem isRoot_sq_lt_upper_of_two_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) {β : ℝ}
    (hβ : (monicEvenCounterpart k ℓ).IsRoot β) :
    β ^ 2 < (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
      (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by
  by_contra hle
  exact not_isRoot_of_eval_sqrt_pos' (eval_pos_of_two_mul_zeta_two_pow_le hk hℓ (not_lt.mp hle)) hβ

/-- Upper bound on `betaZero k ℓ` for all `1 ≤ k` and `2 ≤ ℓ` (both odd and even `ℓ`):
`betaZero k ℓ < (2 ζ(2)) ^ (ℓ / 2) * √((2 / ζ(2)) * (1 + 3 d_ℓ / 4^k))`. -/
theorem betaZero_lt_upper_of_two_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) :
    betaZero k ℓ <
      (2 * (riemannZeta 2).re) ^ ((ℓ : ℝ) / 2) *
        Real.sqrt ((2 / (riemannZeta 2).re) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) := by
  have hz2 : 0 < (riemannZeta 2).re := Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)
  have hdl_pos : 0 < ((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4) := by
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 7 / 4) (by omega : ℓ ≠ 0)]
  have hc_pos : 0 < 1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k := by positivity
  have hsq_lt := isRoot_sq_lt_upper_of_two_le hk hℓ
    (isRoot_betaZero_monicEvenCounterpart hk (by omega))
  have hrhs_sq :
      ((2 * (riemannZeta 2).re) ^ ((ℓ : ℝ) / 2) *
          Real.sqrt ((2 / (riemannZeta 2).re) *
            (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k))) ^ 2 =
        (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast, Real.sq_sqrt (by positivity), mul_pow]
    have hzpow : (riemannZeta 2).re ^ ℓ = (riemannZeta 2).re * (riemannZeta 2).re ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
    rw [hzpow, pow_succ]; field_simp [hz2.ne']
  rw [← hrhs_sq] at hsq_lt
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- Lower bound on `betaZero k ℓ` for `2 ≤ k` and odd `ℓ`:
`(2 * qCoeff k 1) ^ (ℓ / 2) < betaZero k ℓ`. -/
theorem betaZero_gt_lower_of_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : Odd ℓ) :
    (2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2) < betaZero k ℓ := by
  have hℓ1 : 1 ≤ ℓ := hℓ.pos
  have hk1 : 1 ≤ k := by omega
  have hq1_gt : 1 < qCoeff k 1 := one_lt_qCoeff hk1 le_rfl hk1
  have hpow_gt : 1 < (2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  rw [← eval_monicEvenCounterpart_lt_zero_iff_of_odd hk1 hℓ hpow_gt.le,
    eval_monicEvenCounterpart_eq_sum_qCoeff' k ℓ]
  have hrpow_sq : ((2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2)) ^ 2 = (2 * qCoeff k 1) ^ ℓ := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  have hrpow_even : ∀ m : ℕ, ((2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2)) ^ (2 * m) =
      (2 * qCoeff k 1) ^ (ℓ * m) := fun m ↦ by rw [pow_mul, hrpow_sq, ← pow_mul]
  have hsign1 : (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) = 1 :=
    ((hℓ.add_one).mul_right (k + 1)).neg_one_pow
  have hsum_eq :
      ∑ j ∈ Icc 1 k, (-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j) ^ ℓ *
          ((2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2)) ^ (2 * j) =
        ∑ j ∈ Icc 1 k, (qCoeff k j) ^ ℓ * (2 * qCoeff k 1) ^ (ℓ * j) :=
    sum_congr rfl fun j _ ↦ by
      rw [((hℓ.add_one).mul_right (k + j)).neg_one_pow, one_mul, hrpow_even j]
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, hrpow_even (k + 1), hsign1, hsum_eq]
  have hsplit : Icc 1 k = insert k (insert (k - 1) (Icc 1 (k - 2))) := by
    ext j; rw [mem_insert, mem_insert, mem_Icc, mem_Icc]; omega
  rw [hsplit, sum_insert (by rw [mem_insert, mem_Icc]; omega),
    sum_insert (by rw [mem_Icc]; omega)]
  have hqk : qCoeff k k = qCoeff k 1 := by
    simpa [Nat.add_sub_cancel] using qCoeff_symm (k := k) (j := 1) (by omega)
  have htop : (2 : ℝ) ^ ℓ * ((qCoeff k k) ^ ℓ * (2 * qCoeff k 1) ^ (ℓ * k)) =
      (2 * qCoeff k 1) ^ (ℓ * (k + 1)) := by
    rw [hqk, ← mul_assoc, ← mul_pow, ← pow_add, show ℓ + ℓ * k = ℓ * (k + 1) by ring]
  have hprev_gt : 1 < (2 : ℝ) ^ ℓ *
      ((qCoeff k (k - 1)) ^ ℓ * (2 * qCoeff k 1) ^ (ℓ * (k - 1))) := by
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ1
    have hq_prev : 1 < (qCoeff k (k - 1)) ^ ℓ :=
      one_lt_pow₀ (one_lt_qCoeff hk1 (by omega) (by omega)) (by omega : ℓ ≠ 0)
    have h2q_pow : 1 ≤ (2 * qCoeff k 1) ^ (ℓ * (k - 1)) := one_le_pow₀ (by linarith)
    have h2q_prod : 1 < (2 : ℝ) ^ ℓ * (qCoeff k (k - 1)) ^ ℓ := by nlinarith
    have hmul_pow : (2 : ℝ) ^ ℓ * (qCoeff k (k - 1)) ^ ℓ ≤
        (2 : ℝ) ^ ℓ * ((qCoeff k (k - 1)) ^ ℓ * (2 * qCoeff k 1) ^ (ℓ * (k - 1))) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h2q_pow
    linarith
  have htail_nonneg :
      0 ≤ ∑ j ∈ Icc 1 (k - 2), (qCoeff k j) ^ ℓ * (2 * qCoeff k 1) ^ (ℓ * j) := by
    refine sum_nonneg fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hqj := zero_le_one.trans (one_lt_qCoeff hk1 hj.1 (by omega)).le
    positivity
  have hmul_tail := mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ) htail_nonneg
  rw [mul_add, mul_add, htop, show ℓ * k + ℓ * 1 = ℓ * (k + 1) by ring]
  linarith

/-- Two-sided localization interval for `betaZero k ℓ` when `2 ≤ k` and odd `ℓ ≥ 3` (repaired
from `ℓ ≥ 1`): `betaZero k ℓ ∈ ((2 * qCoeff k 1) ^ (ℓ / 2), (2 * ζ(2)) ^ (ℓ / 2) *
√((2 / ζ(2)) * (1 + 3 d_ℓ / 4^k)))`. -/
theorem betaZero_mem_Ioo_of_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ3 : 3 ≤ ℓ) (hℓ : Odd ℓ) :
    betaZero k ℓ ∈
      Set.Ioo ((2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2))
        ((2 * (riemannZeta 2).re) ^ ((ℓ : ℝ) / 2) *
          Real.sqrt ((2 / (riemannZeta 2).re) *
            (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k))) :=
  ⟨betaZero_gt_lower_of_odd hk hℓ, betaZero_lt_upper_of_two_le (by omega) (by omega)⟩

/-- Upper bound on `alphaZero k ℓ` for all `1 ≤ k` and `2 ≤ ℓ` (both odd and even `ℓ`):
`alphaZero k ℓ < (2 * ζ(2)) ^ ℓ * ((2 / ζ(2)) * (1 + 3 d_ℓ / 4^k))`. -/
theorem alphaZero_lt_upper_of_two_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) :
    alphaZero k ℓ <
      (2 * (riemannZeta 2).re) ^ ℓ *
        ((2 / (riemannZeta 2).re) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) := by
  have hz2 : (riemannZeta 2).re ≠ 0 :=
    (Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)).ne'
  have hrhs_eq :
      (2 * (riemannZeta 2).re) ^ ℓ *
          ((2 / (riemannZeta 2).re) *
            (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) =
        (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k) := by
    rw [mul_pow, pow_succ]
    have hzpow : (riemannZeta 2).re ^ ℓ = (riemannZeta 2).re * (riemannZeta 2).re ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = 1 + (ℓ - 1) by omega, pow_add, pow_one]
    rw [hzpow]; field_simp
  rw [hrhs_eq, alphaZero_def]
  exact isRoot_sq_lt_upper_of_two_le hk hℓ (isRoot_betaZero_monicEvenCounterpart hk (by omega))

/-- Lower bound on `alphaZero k ℓ` for `2 ≤ k` and odd `ℓ`:
`(2 * ζ(2) * ζ(2k) / ζ(2k + 2)) ^ ℓ < alphaZero k ℓ`. -/
theorem alphaZero_gt_lower_of_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : Odd ℓ) :
    (2 * (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ <
      alphaZero k ℓ := by
  have hlow := betaZero_gt_lower_of_odd hk hℓ
  have hk1 : 1 ≤ k := by omega
  have hq_pos : 0 < 2 * qCoeff k 1 := by linarith [one_lt_qCoeff hk1 le_rfl hk1]
  have hsq := pow_lt_pow_left₀ hlow (by positivity) (by decide : 2 ≠ 0)
  have hlhs_sq : ((2 * qCoeff k 1) ^ ((ℓ : ℝ) / 2)) ^ 2 = (2 * qCoeff k 1) ^ ℓ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hq_pos.le, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  rw [hlhs_sq, qCoeff_one] at hsq
  have heq : 2 * ((riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) =
      2 * (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re := by ring
  rw [heq] at hsq
  simpa [alphaZero_def] using hsq

/-- Two-sided localization interval for `alphaZero k ℓ` when `2 ≤ k` and odd `ℓ ≥ 3` (repaired
from `ℓ ≥ 1`): `alphaZero k ℓ ∈ ((2 ζ(2) ζ(2k) / ζ(2k + 2)) ^ ℓ,
(2 ζ(2)) ^ ℓ * ((2 / ζ(2)) * (1 + 3 d_ℓ / 4^k)))`. -/
theorem alphaZero_mem_Ioo_of_odd {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ3 : 3 ≤ ℓ) (hℓ : Odd ℓ) :
    alphaZero k ℓ ∈
      Set.Ioo
        ((2 * (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
          (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ)
        ((2 * (riemannZeta 2).re) ^ ℓ *
          ((2 / (riemannZeta 2).re) *
            (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k))) :=
  ⟨alphaZero_gt_lower_of_odd hk hℓ, alphaZero_lt_upper_of_two_le (by omega) (by omega)⟩

private lemma add_one_le_four_pow (d : ℕ) : d + 1 ≤ 4 ^ d := by
  induction d with
  | zero => norm_num
  | succ d ih => rw [pow_succ']; omega

/-- Repaired `\ell = 1` upper bound: for every `1 ≤ k` and every real root `β` of
`monicEvenCounterpart k 1`, `β ^ 2 < 4 * (1 + 3 / (4 * k))`. -/
theorem isRoot_sq_lt_repaired_of_one {k : ℕ} (hk : 1 ≤ k) {β : ℝ}
    (hβ : (monicEvenCounterpart k 1).IsRoot β) :
    β ^ 2 < 4 * (1 + 3 / (4 * (k : ℝ))) := by
  by_contra hle
  rw [not_lt] at hle
  let u := β ^ 2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hu4 : 4 < u := by
    have : 0 < 3 / (4 * (k : ℝ)) := by positivity
    linarith
  have hmain := eval_sqrt_div_pow_gt_sum_of_four_lt (ℓ := 1) hk hu4
  have hterms :
      0 ≤ ∑ j ∈ Icc 1 k,
        (2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j -
          (2 * qCoeff k j) ^ 1 / u ^ j) := by
    refine sum_nonneg fun j hj ↦ ?_
    rw [mem_Icc] at hj
    have hz2j_pos := Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 2 * j)
    have hzden_pos := Harmonic.riemannZeta_nat_re_pos (by omega : 2 ≤ 2 * k + 2)
    have hx_lt := riemannZeta_div_sub_one_lt hk hj.1 hj.2
    have hnat_bound : k ≤ j * 4 ^ (k - j) := by
      have h1 := add_one_le_four_pow (k - j)
      have h2 : k ≤ j * (k - j + 1) := by
        calc k = (k - j) + j := by omega
          _ ≤ j * (k - j) + j := by nlinarith [hj.1]
          _ = j * (k - j + 1) := by ring
      exact h2.trans (Nat.mul_le_mul_left j h1)
    have hreal_bound : 3 * (1 / 4 : ℝ) ^ (k + 1 - j) ≤ (j : ℝ) * (3 / (4 * (k : ℝ))) := by
      have hk_le_real : (k : ℝ) ≤ (j : ℝ) * (4 : ℝ) ^ (k - j) := by exact_mod_cast hnat_bound
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', one_div_pow]
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (k - j) := by positivity
      rw [show 3 * ((1 / 4 : ℝ) * (1 / (4 : ℝ) ^ (k - j))) =
          3 / (4 * (4 : ℝ) ^ (k - j)) by ring,
        show (j : ℝ) * (3 / (4 * (k : ℝ))) = (3 * (j : ℝ)) / (4 * (k : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hbern : 1 + (j : ℝ) * (3 / (4 * (k : ℝ))) ≤ (u / 4) ^ j := by
      have hb := one_add_mul_le_pow (a := 3 / (4 * (k : ℝ)))
        (by linarith [show (0 : ℝ) ≤ 3 / (4 * (k : ℝ)) by positivity]) j
      exact hb.trans (pow_le_pow_left₀ (by positivity) (by linarith) j)
    have hratio_le : (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
        (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re ≤ (u / 4) ^ j := by linarith
    have hdiv_le : (2 * qCoeff k j) ^ 1 / u ^ j ≤
        2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re / (4 : ℝ) ^ j := by
      have hmul := mul_le_mul_of_nonneg_left hratio_le
        (by positivity : 0 ≤ 2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re)
      have hd := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ u ^ j)
      have hu_ne : u ^ j ≠ 0 := by positivity
      have h4_ne : (4 : ℝ) ^ j ≠ 0 := by positivity
      rw [pow_one, qCoeff_def, show 2 * ((riemannZeta ((2 * j : ℕ) : ℂ)).re *
          (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
          (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) / u ^ j =
        2 * (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          ((riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
            (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) / u ^ j by ring]
      refine hd.trans_eq ?_
      rw [div_pow]
      field_simp
    linarith
  have hpos_eval : 0 < (monicEvenCounterpart k 1).eval (Real.sqrt u) :=
    (div_pos_iff_of_pos_right (pow_pos (by linarith) (k + 1))).mp (lt_of_le_of_lt hterms hmain)
  exact not_isRoot_of_eval_sqrt_pos' hpos_eval hβ

/-- Repaired `\ell = 1` upper bound on `alphaZero k 1`: for every `1 ≤ k`,
`alphaZero k 1 < 4 * (1 + 3 / (4 * k))`. -/
theorem alphaZero_lt_repaired_of_one {k : ℕ} (hk : 1 ≤ k) :
    alphaZero k 1 < 4 * (1 + 3 / (4 * (k : ℝ))) := by
  rw [alphaZero_def]
  exact isRoot_sq_lt_repaired_of_one hk (isRoot_betaZero_monicEvenCounterpart hk le_rfl)

private lemma eval_sqrt_monicEvenCounterpart_one_one {u : ℝ} (hu : 484 / 100 ≤ u) :
    0 < (monicEvenCounterpart 1 1).eval (Real.sqrt u) := by
  have hu0 : 0 ≤ u := by linarith
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff']
  have hIcc : Icc 1 1 = {1} := by ext j; rw [mem_Icc, mem_singleton]; omega
  rw [hIcc, sum_singleton, qCoeff_one_one]
  rw [show 2 * 1 + 2 = 2 * 2 by ring, pow_mul, Real.sq_sqrt hu0]
  norm_num
  let t : ℝ := u - 484 / 100
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hid : u ^ 2 + 1 - 2 * ((5 / 2 : ℝ) * u) =
      t ^ 2 + (117 / 25 : ℝ) * t + 141 / 625 := by dsimp only [t]; ring
  linarith [show (0 : ℝ) < t ^ 2 + (117 / 25 : ℝ) * t + 141 / 625 by positivity]

private lemma eval_sqrt_monicEvenCounterpart_two_one {u : ℝ} (hu : 484 / 100 ≤ u) :
    0 < (monicEvenCounterpart 2 1).eval (Real.sqrt u) := by
  have hu0 : 0 ≤ u := by linarith
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff']
  have hIcc : Icc 1 2 = {1, 2} := by ext j; rw [mem_Icc, mem_insert, mem_singleton]; omega
  rw [hIcc, sum_pair (by decide)]
  have hq2 : qCoeff 2 2 = 7 / 4 := by
    simpa using (qCoeff_symm (k := 2) (j := 1) (by omega)).trans qCoeff_two_one
  rw [qCoeff_two_one, hq2, show 2 * 2 + 2 = 2 * 3 by ring, pow_mul, Real.sq_sqrt hu0]
  have hsq2 : (Real.sqrt u) ^ (2 * 2) = u ^ 2 := by rw [pow_mul, Real.sq_sqrt hu0]
  rw [hsq2]
  norm_num
  let t : ℝ := u - 484 / 100
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hid : u ^ 3 + 1 - 2 * ((7 / 4 : ℝ) * u + (7 / 4 : ℝ) * u ^ 2) =
      t ^ 3 + (551 / 50 : ℝ) * t ^ 2 + (41121 / 1250 : ℝ) * t + 241411 / 15625 := by
    dsimp only [t]; ring
  linarith [show (0 : ℝ) < t ^ 3 + (551 / 50 : ℝ) * t ^ 2 + (41121 / 1250 : ℝ) * t +
      241411 / 15625 by positivity]

private lemma qCoeff_three_one : qCoeff 3 1 = 5 / 3 := by
  rw [qCoeff_one]
  have hpos : (riemannZeta 8).re ≠ 0 := (Harmonic.riemannZeta_nat_re_pos (n := 8) (by omega)).ne'
  rw [show ((2 * 3 : ℕ) : ℂ) = 6 by norm_num, show ((2 * 3 + 2 : ℕ) : ℂ) = 8 by norm_num,
    Harmonic.riemannZeta_two_re_mul_six_re, mul_div_cancel_right₀ _ hpos]

private lemma qCoeff_three_two : qCoeff 3 2 = 7 / 6 := by
  rw [qCoeff_def]
  have hpos : (riemannZeta 8).re ≠ 0 := (Harmonic.riemannZeta_nat_re_pos (n := 8) (by omega)).ne'
  rw [show ((2 * 2 : ℕ) : ℂ) = 4 by norm_num, show ((2 * 3 + 2 : ℕ) : ℂ) = 8 by norm_num, ← sq,
    Harmonic.riemannZeta_four_re_sq, mul_div_cancel_right₀ _ hpos]

private lemma eval_sqrt_monicEvenCounterpart_three_one {u : ℝ} (hu : 484 / 100 ≤ u) :
    0 < (monicEvenCounterpart 3 1).eval (Real.sqrt u) := by
  have hu0 : 0 ≤ u := by linarith
  rw [eval_monicEvenCounterpart_eq_sum_qCoeff']
  have hIcc : Icc 1 3 = {1, 2, 3} := by
    ext j; rw [mem_Icc, mem_insert, mem_insert, mem_singleton]; omega
  rw [hIcc, sum_insert (by decide), sum_pair (by decide)]
  have hq3 : qCoeff 3 3 = 5 / 3 := by
    simpa using (qCoeff_symm (k := 3) (j := 1) (by omega)).trans qCoeff_three_one
  rw [qCoeff_three_one, qCoeff_three_two, hq3, show 2 * 3 + 2 = 2 * 4 by ring, pow_mul,
    Real.sq_sqrt hu0]
  have hsq2 : (Real.sqrt u) ^ (2 * 2) = u ^ 2 := by rw [pow_mul, Real.sq_sqrt hu0]
  have hsq3 : (Real.sqrt u) ^ (2 * 3) = u ^ 3 := by rw [pow_mul, Real.sq_sqrt hu0]
  rw [hsq2, hsq3]
  norm_num
  let t : ℝ := u - 484 / 100
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hid : u ^ 4 + 1 - 2 * ((5 / 3 : ℝ) * u + ((7 / 6 : ℝ) * u ^ 2 + (5 / 3 : ℝ) * u ^ 3)) =
      t ^ 4 + (1202 / 75 : ℝ) * t ^ 3 + (168413 / 1875 : ℝ) * t ^ 2 +
        (3020994 / 15625 : ℝ) * t + 39465881 / 390625 := by dsimp only [t]; ring
  linarith [show (0 : ℝ) < t ^ 4 + (1202 / 75 : ℝ) * t ^ 3 + (168413 / 1875 : ℝ) * t ^ 2 +
      (3020994 / 15625 : ℝ) * t + 39465881 / 390625 by positivity]

/-- Murty–Smyth–Wang squared upper bound: for every `1 ≤ k` and every real root `β` of
`monicEvenCounterpart k 1`, `β ^ 2 < (22 / 10) ^ 2 = 4.84`. -/
theorem isRoot_sq_lt_of_one {k : ℕ} (hk : 1 ≤ k) {β : ℝ}
    (hβ : (monicEvenCounterpart k 1).IsRoot β) :
    β ^ 2 < (22 / 10 : ℝ) ^ 2 := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  rcases hk_cases with rfl | rfl | rfl | hk4
  · by_contra hle
    exact not_isRoot_of_eval_sqrt_pos'
      (eval_sqrt_monicEvenCounterpart_one_one (by linarith [not_lt.mp hle])) hβ
  · by_contra hle
    exact not_isRoot_of_eval_sqrt_pos'
      (eval_sqrt_monicEvenCounterpart_two_one (by linarith [not_lt.mp hle])) hβ
  · by_contra hle
    exact not_isRoot_of_eval_sqrt_pos'
      (eval_sqrt_monicEvenCounterpart_three_one (by linarith [not_lt.mp hle])) hβ
  · have hrep := isRoot_sq_lt_repaired_of_one hk hβ
    have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hdiv : 3 / (4 * (k : ℝ)) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [show (19 / 4 : ℝ) < (22 / 10 : ℝ) ^ 2 by norm_num]

/-- Murty–Smyth–Wang upper bound: for every `1 ≤ k`, `betaZero k 1 < 22 / 10`. -/
theorem betaZero_lt_of_one {k : ℕ} (hk : 1 ≤ k) : betaZero k 1 < 22 / 10 :=
  lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    (isRoot_sq_lt_of_one hk (isRoot_betaZero_monicEvenCounterpart hk le_rfl))

private lemma bernoulli_powerSeries_sq_identity :
    let F : PowerSeries ℚ := bernoulliPowerSeries ℚ + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X
    PowerSeries.rescale (2 : ℚ) F * F =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
        PowerSeries.X * PowerSeries.derivative F := by
  intro F
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  let B : PowerSeries ℚ := bernoulliPowerSeries ℚ
  have hC2 : PowerSeries.C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
  have hFE : F * (E - 1) = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1) := by
    have hBE : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
    calc F * (E - 1)
        = B * (E - 1) + (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * (E - 1) := by
            dsimp only [F]; ring
      _ = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E - 1) +
            PowerSeries.C (1 / 2 : ℚ) * 2 * PowerSeries.X := by rw [hBE, hC2, one_mul, add_comm]
      _ = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1) := by ring
  have hd_eq := congrArg (PowerSeries.derivative (R := ℚ)) hFE
  have hd_lhs : PowerSeries.derivative (F * (E - 1)) =
      PowerSeries.derivative F * (E - 1) + F * E := by
    rw [Derivation.leibniz, Derivation.map_sub, PowerSeries.derivative_exp ℚ,
      Derivation.map_one_eq_zero, sub_zero]
    simp only [smul_eq_mul]; ring
  have hd_rhs : PowerSeries.derivative (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1)) =
      PowerSeries.C (1 / 2 : ℚ) * (E + 1) + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * E := by
    rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_X, Derivation.map_add, PowerSeries.derivative_exp ℚ,
      Derivation.map_one_eq_zero, add_zero]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]; ring
  have hderiv_rel : PowerSeries.derivative F * (E - 1) + F * E =
      PowerSeries.C (1 / 2 : ℚ) * (E + 1) + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * E := by
    rw [← hd_lhs, ← hd_rhs, hd_eq]
  have hFX_sq : (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
        PowerSeries.X * PowerSeries.derivative F) * (E - 1) ^ 2 =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * (E ^ 2 + 1) := by
    have h1 : PowerSeries.X * PowerSeries.derivative F * (E - 1) ^ 2 +
        PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * E * (E + 1) =
        PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1) * (E - 1) +
          PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * E * (E - 1) := by
      have hmul := congrArg (fun z ↦ PowerSeries.X * (E - 1) * z) hderiv_rel
      have hFE' : PowerSeries.X * E * (F * (E - 1)) =
          PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * E * (E + 1) := by rw [hFE]; ring
      calc PowerSeries.X * PowerSeries.derivative F * (E - 1) ^ 2 +
            PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * E * (E + 1)
          = PowerSeries.X * (E - 1) * (PowerSeries.derivative F * (E - 1) + F * E) := by
              rw [← hFE']; ring
        _ = _ := hmul.trans (by ring)
    have h2 : F * (E - 1) ^ 2 =
        PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1) * (E - 1) := by
      calc F * (E - 1) ^ 2 = (F * (E - 1)) * (E - 1) := by ring
        _ = _ := by rw [hFE]
    have hdiff : (F - PowerSeries.X * PowerSeries.derivative F) * (E - 1) ^ 2 =
        PowerSeries.X ^ 2 * E := by
      calc (F - PowerSeries.X * PowerSeries.derivative F) * (E - 1) ^ 2
          = F * (E - 1) ^ 2 - PowerSeries.X * PowerSeries.derivative F * (E - 1) ^ 2 := by ring
        _ = PowerSeries.C (1 / 2 : ℚ) * 2 * PowerSeries.X ^ 2 * E := by linear_combination -h1 + h2
        _ = PowerSeries.X ^ 2 * E := by rw [hC2, one_mul]
    have hC2' : PowerSeries.C (1 / 2 : ℚ) * (E - 1) ^ 2 + E =
        PowerSeries.C (1 / 2 : ℚ) * (E ^ 2 + 1) := by
      calc PowerSeries.C (1 / 2 : ℚ) * (E - 1) ^ 2 + E
          = PowerSeries.C (1 / 2 : ℚ) * (E ^ 2 + 1) -
              PowerSeries.C (1 / 2 : ℚ) * 2 * E + E := by ring
        _ = PowerSeries.C (1 / 2 : ℚ) * (E ^ 2 + 1) := by rw [hC2, one_mul]; ring
    calc (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
          PowerSeries.X * PowerSeries.derivative F) * (E - 1) ^ 2
        = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * (E - 1) ^ 2 +
            (F - PowerSeries.X * PowerSeries.derivative F) * (E - 1) ^ 2 := by ring
      _ = PowerSeries.X ^ 2 * (PowerSeries.C (1 / 2 : ℚ) * (E - 1) ^ 2 + E) := by rw [hdiff]; ring
      _ = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * (E ^ 2 + 1) := by rw [hC2']; ring
  let F2 : PowerSeries ℚ := PowerSeries.rescale (2 : ℚ) F
  have hF2E : F2 * (E ^ 2 - 1) = PowerSeries.X * (E ^ 2 + 1) := by
    have hres := congrArg (PowerSeries.rescale (2 : ℚ)) hFE
    have hresE : PowerSeries.rescale (2 : ℚ) E = E ^ 2 := by
      simpa using (PowerSeries.exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    have hresC : PowerSeries.rescale (2 : ℚ) (PowerSeries.C (1 / 2 : ℚ)) =
        PowerSeries.C (1 / 2 : ℚ) := by ext n; cases n <;> simp [PowerSeries.coeff_rescale]
    have hC2r : PowerSeries.C (2 : ℚ)⁻¹ * PowerSeries.C (2 : ℚ) = 1 := by
      rw [← map_mul]; norm_num
    have hresF : PowerSeries.rescale (2 : ℚ) B +
        PowerSeries.rescale (2 : ℚ) (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) = F2 := by
      dsimp only [F2, F]; rw [map_add]
    rw [map_mul, map_mul, map_mul, map_sub, map_add, map_one, hresF, hresE, hresC,
      PowerSeries.rescale_X (2 : ℚ), map_add, map_one, hresE] at hres
    simpa [← mul_assoc, hC2r] using hres
  have hmul_eq : (F2 * F) * ((E - 1) ^ 2 * (E + 1)) =
      (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
        PowerSeries.X * PowerSeries.derivative F) * ((E - 1) ^ 2 * (E + 1)) := by
    calc (F2 * F) * ((E - 1) ^ 2 * (E + 1))
        = (F2 * (E ^ 2 - 1)) * (F * (E - 1)) := by ring
      _ = (PowerSeries.X * (E ^ 2 + 1)) *
            (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * (E + 1)) := by rw [hF2E, hFE]
      _ = (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 * (E ^ 2 + 1)) * (E + 1) := by ring
      _ = _ := by rw [← hFX_sq]; ring
  have hEm1 : E - 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h0; simp [E, PowerSeries.coeff_exp] at hc
  have hEp1 : E + 1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 0) h0; simp [E] at hc
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hEm1) hEp1) hmul_eq

private lemma bernoulli_even_convolution_four (k : ℕ) :
    ∑ j ∈ range (k + 2),
        (bernoulli (2 * j) / ((2 * j).factorial : ℚ)) *
          (bernoulli (2 * k + 2 - 2 * j) / ((2 * k + 2 - 2 * j).factorial : ℚ)) *
          (4 : ℚ) ^ j =
      (if k = 0 then (1 / 2 : ℚ) else 0) -
        ((2 * k + 1 : ℕ) : ℚ) * (bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) := by
  let B : PowerSeries ℚ := bernoulliPowerSeries ℚ
  let F : PowerSeries ℚ := B + PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X
  let F2 : PowerSeries ℚ := PowerSeries.rescale (2 : ℚ) F
  have hPS_eq : F2 * F =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
        PowerSeries.X * PowerSeries.derivative F :=
    bernoulli_powerSeries_sq_identity
  have hCX : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 1 := by rw [pow_one]
  have hF_even : ∀ m : ℕ, PowerSeries.coeff (2 * m) F =
      bernoulli (2 * m) / ((2 * m).factorial : ℚ) := fun m ↦ by
    dsimp only [F, B, bernoulliPowerSeries]
    rcases m with _ | m
    · simp
    · rw [map_add, PowerSeries.coeff_mk, hCX, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_right (by omega), add_zero]; rfl
  have hF_odd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) F = 0 := fun m ↦ by
    dsimp only [F, B, bernoulliPowerSeries]
    rcases m with _ | m
    · rw [map_add, PowerSeries.coeff_mk, hCX, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
      simp; norm_num
    · rw [map_add, PowerSeries.coeff_mk, hCX, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_right (by omega), add_zero,
        bernoulli_eq_zero_of_odd ⟨m + 1, by ring⟩ (by omega), zero_div]; simp
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 2)) hPS_eq
  have hRHS_coeff :
      PowerSeries.coeff (2 * k + 2)
          (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2 + F -
            PowerSeries.X * PowerSeries.derivative F) =
        (if k = 0 then (1 / 2 : ℚ) else 0) -
          ((2 * k + 1 : ℕ) : ℚ) * (bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) := by
    have hX2 : PowerSeries.coeff (2 * k + 2) (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X ^ 2) =
        if k = 0 then (1 / 2 : ℚ) else 0 := by
      rw [PowerSeries.coeff_C_mul_X_pow]
      rcases eq_or_ne k 0 with rfl | hk0 <;> simp [*]
    have hXdF : PowerSeries.coeff (2 * k + 2) (PowerSeries.X * PowerSeries.derivative F) =
        ((2 * k + 2 : ℕ) : ℚ) * (bernoulli (2 * k + 2) / ((2 * k + 2).factorial : ℚ)) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, ← pow_one (PowerSeries.X : PowerSeries ℚ),
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_derivative]
      have hF_succ := hF_even (k + 1)
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at hF_succ
      rw [hF_succ]; push_cast; ring
    rw [map_sub, map_add, hX2, hXdF, show 2 * k + 2 = 2 * (k + 1) by omega, hF_even (k + 1)]
    push_cast; ring
  have hLHS_coeff :
      PowerSeries.coeff (2 * k + 2) (F2 * F) =
        ∑ j ∈ range (k + 2),
          (bernoulli (2 * j) / ((2 * j).factorial : ℚ)) *
            (bernoulli (2 * k + 2 - 2 * j) / ((2 * k + 2 - 2 * j).factorial : ℚ)) *
            (4 : ℚ) ^ j := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a F2 * PowerSeries.coeff b F)]
    have hfilter :
        (range (2 * k + 2 + 1)).filter Even = (range (k + 2)).image (2 * ·) := by
      ext a; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨ha, j, hj⟩; exact ⟨j, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, even_two_mul j⟩
    have hother :
        ∑ a ∈ (range (2 * k + 2 + 1)).filter (fun x ↦ ¬ Even x),
            PowerSeries.coeff a F2 * PowerSeries.coeff (2 * k + 2 - a) F = 0 := by
      refine sum_eq_zero fun a ha ↦ ?_
      rw [mem_filter] at ha
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ha.2
      dsimp only [F2]; rw [PowerSeries.coeff_rescale, hF_odd m, mul_zero, zero_mul]
    rw [← sum_filter_add_sum_filter_not (range (2 * k + 2 + 1)) Even, hother, add_zero,
      hfilter, sum_image (fun x _ y _ h ↦ by omega)]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [F2]
    rw [PowerSeries.coeff_rescale, hF_even j, show 2 * k + 2 - 2 * j = 2 * (k + 1 - j) by omega,
      hF_even (k + 1 - j), show (2 : ℚ) ^ (2 * j) = (4 : ℚ) ^ j by rw [pow_mul]; norm_num,
      show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega]
    ring
  rw [← hLHS_coeff, ← hRHS_coeff, hcoeff]

/-- Exact evaluation `M_{k,1}(2) = -(2k + 1)` for all `1 ≤ k`. -/
theorem eval_two_monicEvenCounterpart_eq_of_one {k : ℕ} (hk : 1 ≤ k) :
    (monicEvenCounterpart k 1).eval 2 = -(2 * (k : ℝ) + 1) := by
  have hconv := bernoulli_even_convolution_four k
  rw [ite_eq_right (by omega : k ≠ 0), zero_sub] at hconv
  have hconvR := congrArg ((↑) : ℚ → ℝ) hconv
  push_cast at hconvR
  have hR4 : (ramanujanVariantPoly k 1).eval 4 =
      (-1 : ℝ) ^ ((1 + 1) * (k + 1)) * (-(2 * (k : ℝ) + 1)) *
        ((bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2).factorial : ℝ)) := by
    rw [ramanujanVariantPoly_def, eval_finsetSum]
    have hsum_eq :
        ∑ j ∈ range (k + 2),
            (C ((-1 : ℝ) ^ ((1 + 1) * j) *
              (((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
                ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                  ((2 * k + 2 - 2 * j).factorial : ℝ))) ^ 1) * X ^ j).eval 4 =
          ∑ j ∈ range (k + 2),
            ((bernoulli (2 * j) : ℝ) / ((2 * j).factorial : ℝ)) *
              ((bernoulli (2 * k + 2 - 2 * j) : ℝ) /
                ((2 * k + 2 - 2 * j).factorial : ℝ)) * (4 : ℝ) ^ j := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, pow_one, show (1 + 1) * j = 2 * j by ring,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hsign : (-1 : ℝ) ^ ((1 + 1) * (k + 1)) = 1 := by
      rw [show (1 + 1) * (k + 1) = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hsum_eq, hconvR, hsign, one_mul]; ring
  rw [eval_monicEvenCounterpart, show (2 : ℝ) ^ 2 = 4 by norm_num, hR4,
    leadingCoeff_ramanujanVariantPoly, pow_one]
  have hlc_ne := leadingCoeff_ramanujanVariantPoly_ne_zero k 1
  rw [leadingCoeff_ramanujanVariantPoly, pow_one] at hlc_ne
  have hsign : (-1 : ℝ) ^ ((1 + 1) * (k + 1)) = 1 := by
    rw [show (1 + 1) * (k + 1) = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul] at hlc_ne ⊢
  have hb_ne : ((bernoulli (2 * k + 2) : ℝ)) ≠ 0 := fun h ↦ hlc_ne (by simp [h])
  have hf_ne : (((2 * k + 2).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hb_ne, hf_ne]

/-- For every `1 ≤ k`, `(monicEvenCounterpart k 1).eval 2 < 0`. -/
theorem eval_two_monicEvenCounterpart_lt_zero_of_one {k : ℕ} (hk : 1 ≤ k) :
    (monicEvenCounterpart k 1).eval 2 < 0 := by
  rw [eval_two_monicEvenCounterpart_eq_of_one hk]; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Murty–Smyth–Wang lower bound: for every `1 ≤ k`, `2 < betaZero k 1`. -/
theorem two_lt_betaZero_of_one {k : ℕ} (hk : 1 ≤ k) : 2 < betaZero k 1 := by
  rw [← eval_monicEvenCounterpart_lt_zero_iff_of_odd hk odd_one (by norm_num)]
  exact eval_two_monicEvenCounterpart_lt_zero_of_one hk

/-- Murty–Smyth–Wang lower bound: for every `1 ≤ k`, `4 < alphaZero k 1`. -/
theorem four_lt_alphaZero_of_one {k : ℕ} (hk : 1 ≤ k) : 4 < alphaZero k 1 := by
  rw [alphaZero_def]; have h := two_lt_betaZero_of_one hk; nlinarith

/-- Murty–Smyth–Wang limit: `\beta_{k,1} → 2` as `k → ∞`. -/
theorem tendsto_betaZero_one :
    Tendsto (fun k ↦ betaZero k 1) atTop (𝓝 2) := by
  have hsq_lim : Tendsto (fun k : ℕ ↦ 4 * (1 + 3 / (4 * (k : ℝ)))) atTop (𝓝 4) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 3 / (4 * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop (by norm_num)
        tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv)
  have hsq_beta : Tendsto (fun k : ℕ ↦ (betaZero k 1) ^ 2) atTop (𝓝 4) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_lim
      (eventually_atTop.mpr ⟨1, fun k hk ↦ by
        have h := two_lt_betaZero_of_one hk; nlinarith⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦
        (alphaZero_lt_repaired_of_one hk).le⟩)
  have hsqrt : Tendsto (fun k : ℕ ↦ Real.sqrt ((betaZero k 1) ^ 2)) atTop (𝓝 (Real.sqrt 4)) :=
    (Real.continuous_sqrt.tendsto 4).comp hsq_beta
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4] at hsqrt
  exact hsqrt.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦
    Real.sqrt_sq (betaZero_pos hk le_rfl).le⟩)

end ZeroLocationBounds

end Papers.arxiv_2507_12080
