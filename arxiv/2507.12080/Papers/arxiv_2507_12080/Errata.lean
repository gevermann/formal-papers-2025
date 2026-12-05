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

public import Papers.arxiv_2507_12080.RealZeros

import PaperLib.NumberTheory.Harmonic.OddZetaBound
import Papers.arxiv_2507_12080.RealZeroBounds

/-!
# Formal Disproofs of Source Discrepancies in Charan–Meher–Pathak (arXiv:2507.12080)

This module formalizes counterexamples (under standard Lean axioms) refuting three of the four
genuine mathematical
errata in `On_Maji-Sarkar_conjecture.tex` (with the fourth
erratum, the omitted discriminant root-product norm bars in Section 5, witnessed at `(3, 1)` in
`AlgebraicWitnesses` and repaired in `DiscriminantMahler`):

1. **Erratum #1 (`bounds-lemma`, part (c), line 283)**: the strict inequality
   `\frac{(2j+1)(2k+3-2j)}{(2j-1)(2k+1-2j)} < 25 / 9` for `k ≥ 3` and `2 ≤ j ≤ k - 1` fails at
   `(k, j) = (3, 2)`, where both sides equal `25 / 9`.
2. **Erratum #2 (`main-thm-real-l-odd`, lines 216–223; `real-zero-location-aux-thm`, lines
   606–618 and proof lines 714–724; concluding interval, lines 1090–1093)**: the upper bound
   `2^{\ell+1} \zeta(2)^{\ell-1} (1 + 3 d_\ell / 4^k)` on `\alpha_{k,\ell}` (and its square-root
   form for `\beta_{k,\ell}`) fails at `(k, \ell) = (7, 1)` and all `k ≥ 7`, because at
   `\ell = 1` we have `M_{7,1}(\sqrt{16387 / 4096}) < 0` and thus `16387 / 4096 < \alpha_{7,1}`.
3. **Erratum #3 (`l-even-real-zero-prop`, proof line 584)**: the intermediate lower bound
   `4 \zeta(4)^2 \frac{k - 3}{k + 1} \left(\left(\frac{15}{\pi^2}
   \frac{1 + 4^{-k}}{1 + \frac{2k-1}{2k-3} 4^{-k+1}}\right)^2 - 1\right) > \frac{3}{2}`
   for even `k ≥ 4` fails at `k = 4`, where the left-hand side is approximately `1.15205 < 1.5`.

## Main declarations

* `Papers.arxiv_2507_12080.erratum_bounds_lemma_part_c_false`: refutation of the strict `25 / 9`
  ratio bound at `(k, j) = (3, 2)`.
* `Papers.arxiv_2507_12080.eval_sqrt_monicEvenCounterpart_seven_one_lt_zero`: strict negativity of
  `M_{7,1}(\sqrt{16387 / 4096})`.
* `Papers.arxiv_2507_12080.erratum_alphaZero_seven_one_gt_claimed_upper`: explicit violation of
  the claimed `4 (1 + 3 / 4^k)` upper bound on `\alpha_{7,1}`.
* `Papers.arxiv_2507_12080.erratum_main_thm_real_l_odd_false`: refutation of the unsimplified
  `alphaZero` localization interval for odd `\ell ≥ 1` and `k ≥ 3`.
* `Papers.arxiv_2507_12080.erratum_real_zero_location_aux_thm_false`: refutation of the `betaZero`
  square-root localization interval for odd `\ell ≥ 1` and `k ≥ 2`.
* `Papers.arxiv_2507_12080.erratum_concluding_interval_false`: refutation of the simplified upper
  bound `2^{\ell+1} \zeta(2)^{\ell-1} (1 + 3 d_\ell / 4^k)` on `\alpha_{k,\ell}` for all
  `k ≥ 1` and `\ell ≥ 1`.
* `Papers.arxiv_2507_12080.erratum_prop33_intermediate_bound_false`: refutation of the `> 3 / 2`
  intermediate proof inequality at `k = 4`.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex`:
  * `\label{lem:max valu of frac{(2j+1)(2k+3-2j)}{(2j-1)(2k+1-2j)}}` (lines 280–284):
    `Papers.arxiv_2507_12080.erratum_bounds_lemma_part_c_false`
  * `\label{main-thm-real-l-odd}` (lines 216–223):
    `Papers.arxiv_2507_12080.erratum_main_thm_real_l_odd_false`
  * `\label{real-zero-location-aux-thm}` (lines 606–618, 714–724) and concluding interval
    (lines 1090–1093): `Papers.arxiv_2507_12080.eval_sqrt_monicEvenCounterpart_seven_one_lt_zero`,
    `Papers.arxiv_2507_12080.erratum_alphaZero_seven_one_gt_claimed_upper`,
    `Papers.arxiv_2507_12080.erratum_real_zero_location_aux_thm_false`,
    `Papers.arxiv_2507_12080.erratum_concluding_interval_false`
  * `\label{l-even-real-zero-prop}` (proof line 584):
    `Papers.arxiv_2507_12080.erratum_prop33_intermediate_bound_false`

## Formalization Notes

All declarations in this module formally witness and refute three of the four source
discrepancies listed
above (with the fourth witnessed in `AlgebraicWitnesses` and repaired in `DiscriminantMahler`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Finset Polynomial

section ErratumOne

/-- Counterexample `(k, j) = (3, 2)` refuting the strict upper bound `25 / 9` on
`((2j + 1)(2k + 3 - 2j)) / ((2j - 1)(2k + 1 - 2j))` for all `k ≥ 3` and `2 ≤ j ≤ k - 1`. -/
theorem erratum_bounds_lemma_part_c_false :
    ¬ (∀ k j : ℕ, 3 ≤ k → 2 ≤ j → j ≤ k - 1 →
      ((2 * (j : ℝ) + 1) * (2 * k + 3 - 2 * j)) /
        ((2 * j - 1) * (2 * k + 1 - 2 * j)) < 25 / 9) := by
  intro h
  have h32 := h 3 2 (by decide) (by decide) (by decide)
  norm_num at h32

end ErratumOne

section ErratumTwo

private lemma qCoeff_seven_one_gt : (329 / 200 : ℝ) < qCoeff 7 1 := by
  rw [qCoeff_one]
  have hz2 : (1644934 : ℝ) / 10 ^ 6 < (riemannZeta 2).re := riemannZeta_two_re_gt_rat
  have hz14 : 1 + (1 / 2 : ℝ) ^ 14 < (riemannZeta ((2 * 7 : ℕ) : ℂ)).re :=
    one_add_two_inv_pow_lt_riemannZeta_re (n := 14) (by omega)
  have hz16_pos : 0 < (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (n := 16) (by omega)
  have hz16_lt : (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re <
      1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16 := by
    simpa using riemannZeta_re_lt_one_add_mul_two_inv_pow (n := 16) (by omega)
  have hnum : (1644934 / 10 ^ 6 : ℝ) * (1 + (1 / 2 : ℝ) ^ 14) <
      (riemannZeta 2).re * (riemannZeta ((2 * 7 : ℕ) : ℂ)).re :=
    mul_lt_mul'' hz2 hz14 (by norm_num) (by norm_num)
  have hden : (329 / 200 : ℝ) * (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re <
      (329 / 200 : ℝ) * (1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16) :=
    mul_lt_mul_of_pos_left hz16_lt (by norm_num)
  have hgap : (329 / 200 : ℝ) * (1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16) <
      (1644934 / 10 ^ 6 : ℝ) * (1 + (1 / 2 : ℝ) ^ 14) := by norm_num
  rw [lt_div_iff₀ hz16_pos]
  linarith

private lemma qCoeff_seven_two_gt : (433 / 400 : ℝ) < qCoeff 7 2 := by
  rw [qCoeff_def]
  have hz4 : (108232323371113819151 : ℝ) / 10 ^ 20 < (riemannZeta ((2 * 2 : ℕ) : ℂ)).re := by
    simpa using Harmonic.riemannZeta_four_re_gt_d20
  have hz4_simple : (1082323 : ℝ) / 10 ^ 6 < (riemannZeta ((2 * 2 : ℕ) : ℂ)).re := by linarith
  have hz12 : 1 + (1 / 2 : ℝ) ^ 12 < (riemannZeta ((2 * 7 + 2 - 2 * 2 : ℕ) : ℂ)).re :=
    one_add_two_inv_pow_lt_riemannZeta_re (n := 12) (by omega)
  have hz16_pos : 0 < (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (n := 16) (by omega)
  have hz16_lt : (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re <
      1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16 := by
    simpa using riemannZeta_re_lt_one_add_mul_two_inv_pow (n := 16) (by omega)
  have hnum : (1082323 / 10 ^ 6 : ℝ) * (1 + (1 / 2 : ℝ) ^ 12) <
      (riemannZeta ((2 * 2 : ℕ) : ℂ)).re *
        (riemannZeta ((2 * 7 + 2 - 2 * 2 : ℕ) : ℂ)).re :=
    mul_lt_mul'' hz4_simple hz12 (by norm_num) (by norm_num)
  have hden : (433 / 400 : ℝ) * (riemannZeta ((2 * 7 + 2 : ℕ) : ℂ)).re <
      (433 / 400 : ℝ) * (1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16) :=
    mul_lt_mul_of_pos_left hz16_lt (by norm_num)
  have hgap : (433 / 400 : ℝ) * (1 + (((16 : ℝ) + 1) / ((16 : ℝ) - 1)) * (1 / 2 : ℝ) ^ 16) <
      (1082323 / 10 ^ 6 : ℝ) * (1 + (1 / 2 : ℝ) ^ 12) := by norm_num
  rw [lt_div_iff₀ hz16_pos]
  linarith

private lemma eval_monicEvenCounterpart_seven_one_eq (x : ℝ) :
    (monicEvenCounterpart 7 1).eval x =
      x ^ 16 + 1 - 2 * ∑ j ∈ Icc 1 7, qCoeff 7 j * x ^ (2 * j) := by
  rw [monicEvenCounterpart_eq_sum_zeta 7 1, eval_sub, eval_add, eval_pow, eval_X, eval_C,
    eval_mul, eval_C, eval_finsetSum]
  have hsign1 : (-1 : ℝ) ^ ((1 + 1) * (7 + 1)) = 1 := by norm_num
  rw [show 2 * 7 + 2 = 16 by norm_num, hsign1, pow_one]
  congr 1
  refine congrArg (2 * ·) (sum_congr rfl fun j _ ↦ ?_)
  have hsignj : (-1 : ℝ) ^ ((1 + 1) * (7 + j)) = 1 := by
    rw [show (1 + 1) * (7 + j) = 2 * (7 + j) by ring, pow_mul, neg_one_sq, one_pow]
  rw [eval_mul, eval_C, eval_pow, eval_X, pow_one, hsignj, one_mul, qCoeff_def]

/-- Strict negativity of `monicEvenCounterpart 7 1` at `Real.sqrt (16387 / 4096)`, witnessing that
`4 * (1 + 3 / 4 ^ 7) = 16387 / 4096` fails to force positivity of `M_{7,1}(√u)`. -/
theorem eval_sqrt_monicEvenCounterpart_seven_one_lt_zero :
    (monicEvenCounterpart 7 1).eval (Real.sqrt (16387 / 4096)) < 0 := by
  let u : ℝ := 16387 / 4096
  have hu0 : 0 ≤ u := by dsimp only [u]; norm_num
  have heval_u : (monicEvenCounterpart 7 1).eval (Real.sqrt u) =
      u ^ 8 + 1 - 2 * ∑ j ∈ Icc 1 7, qCoeff 7 j * u ^ j := by
    rw [eval_monicEvenCounterpart_seven_one_eq]
    have hpow8 : (Real.sqrt u) ^ 16 = u ^ 8 := by
      rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, Real.sq_sqrt hu0]
    have hsum : ∑ j ∈ Icc 1 7, qCoeff 7 j * (Real.sqrt u) ^ (2 * j) =
        ∑ j ∈ Icc 1 7, qCoeff 7 j * u ^ j :=
      sum_congr rfl fun j _ ↦ by rw [pow_mul, Real.sq_sqrt hu0]
    rw [hpow8, hsum]
  have heval_2 : (monicEvenCounterpart 7 1).eval 2 =
      (4 : ℝ) ^ 8 + 1 - 2 * ∑ j ∈ Icc 1 7, qCoeff 7 j * (4 : ℝ) ^ j := by
    rw [eval_monicEvenCounterpart_seven_one_eq]
    have hpow8 : (2 : ℝ) ^ 16 = (4 : ℝ) ^ 8 := by norm_num
    have hsum : ∑ j ∈ Icc 1 7, qCoeff 7 j * (2 : ℝ) ^ (2 * j) =
        ∑ j ∈ Icc 1 7, qCoeff 7 j * (4 : ℝ) ^ j :=
      sum_congr rfl fun j _ ↦ by rw [pow_mul]; norm_num
    rw [hpow8, hsum]
  have hM2 : (monicEvenCounterpart 7 1).eval 2 = -15 := by
    have h := eval_two_monicEvenCounterpart_eq_of_one (k := 7) (by omega)
    norm_num at h
    exact h
  have hdiff : (monicEvenCounterpart 7 1).eval (Real.sqrt u) =
      -15 + (u ^ 8 - (4 : ℝ) ^ 8) -
        2 * ∑ j ∈ Icc 1 7, qCoeff 7 j * (u ^ j - (4 : ℝ) ^ j) := by
    have hsub_sum :
        ∑ j ∈ Icc 1 7, qCoeff 7 j * u ^ j - ∑ j ∈ Icc 1 7, qCoeff 7 j * (4 : ℝ) ^ j =
          ∑ j ∈ Icc 1 7, qCoeff 7 j * (u ^ j - (4 : ℝ) ^ j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ by ring
    linarith
  have hq1 : (329 / 200 : ℝ) < qCoeff 7 1 := qCoeff_seven_one_gt
  have hq7 : (329 / 200 : ℝ) < qCoeff 7 7 := by
    have hs := qCoeff_symm (k := 7) (j := 1) (by omega)
    norm_num at hs
    rwa [hs]
  have hq2 : (433 / 400 : ℝ) < qCoeff 7 2 := qCoeff_seven_two_gt
  have hq6 : (433 / 400 : ℝ) < qCoeff 7 6 := by
    have hs := qCoeff_symm (k := 7) (j := 2) (by omega)
    norm_num at hs
    rwa [hs]
  have hq3 : (1 : ℝ) < qCoeff 7 3 := one_lt_qCoeff (k := 7) (by omega) (by omega) (by omega)
  have hq4 : (1 : ℝ) < qCoeff 7 4 := one_lt_qCoeff (k := 7) (by omega) (by omega) (by omega)
  have hq5 : (1 : ℝ) < qCoeff 7 5 := one_lt_qCoeff (k := 7) (by omega) (by omega) (by omega)
  have hpow_pos : ∀ j ∈ Icc 1 7, 0 < u ^ j - (4 : ℝ) ^ j := fun j hj ↦ by
    rw [mem_Icc] at hj
    have hu4 : (4 : ℝ) < u := by dsimp only [u]; norm_num
    have hlt := pow_lt_pow_left₀ hu4 (by norm_num) (by omega : j ≠ 0)
    linarith
  have hIcc_eq : Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := by
    ext j; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  have hsum_gt :
      (329 / 200 : ℝ) * (u ^ 1 - 4 ^ 1) + (433 / 400 : ℝ) * (u ^ 2 - 4 ^ 2) +
        (1 : ℝ) * (u ^ 3 - 4 ^ 3) + (1 : ℝ) * (u ^ 4 - 4 ^ 4) +
        (1 : ℝ) * (u ^ 5 - 4 ^ 5) + (433 / 400 : ℝ) * (u ^ 6 - 4 ^ 6) +
        (329 / 200 : ℝ) * (u ^ 7 - 4 ^ 7) <
      ∑ j ∈ Icc 1 7, qCoeff 7 j * (u ^ j - (4 : ℝ) ^ j) := by
    rw [hIcc_eq]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true]
    have hp1 := hpow_pos 1 (by decide)
    have hp2 := hpow_pos 2 (by decide)
    have hp3 := hpow_pos 3 (by decide)
    have hp4 := hpow_pos 4 (by decide)
    have hp5 := hpow_pos 5 (by decide)
    have hp6 := hpow_pos 6 (by decide)
    have hp7 := hpow_pos 7 (by decide)
    nlinarith
  have hnum_lt :
      -15 + (u ^ 8 - (4 : ℝ) ^ 8) -
        2 * ((329 / 200 : ℝ) * (u ^ 1 - 4 ^ 1) + (433 / 400 : ℝ) * (u ^ 2 - 4 ^ 2) +
          (1 : ℝ) * (u ^ 3 - 4 ^ 3) + (1 : ℝ) * (u ^ 4 - 4 ^ 4) +
          (1 : ℝ) * (u ^ 5 - 4 ^ 5) + (433 / 400 : ℝ) * (u ^ 6 - 4 ^ 6) +
          (329 / 200 : ℝ) * (u ^ 7 - 4 ^ 7)) < 0 := by
    dsimp only [u]
    norm_num
  calc (monicEvenCounterpart 7 1).eval (Real.sqrt u)
      = -15 + (u ^ 8 - (4 : ℝ) ^ 8) -
          2 * ∑ j ∈ Icc 1 7, qCoeff 7 j * (u ^ j - (4 : ℝ) ^ j) := hdiff
    _ < -15 + (u ^ 8 - (4 : ℝ) ^ 8) -
          2 * ((329 / 200 : ℝ) * (u ^ 1 - 4 ^ 1) + (433 / 400 : ℝ) * (u ^ 2 - 4 ^ 2) +
            (1 : ℝ) * (u ^ 3 - 4 ^ 3) + (1 : ℝ) * (u ^ 4 - 4 ^ 4) +
            (1 : ℝ) * (u ^ 5 - 4 ^ 5) + (433 / 400 : ℝ) * (u ^ 6 - 4 ^ 6) +
            (329 / 200 : ℝ) * (u ^ 7 - 4 ^ 7)) := by
        gcongr
    _ < 0 := hnum_lt

private lemma claimed_upper_seven_one_eq :
    (2 * (riemannZeta 2).re) ^ 1 *
        ((2 / (riemannZeta 2).re) * (1 + 3 * (((7 / 4 : ℝ) ^ 1 - 1) / (3 / 4)) / (4 : ℝ) ^ 7)) =
      16387 / 4096 := by
  have hz2 : (riemannZeta 2).re ≠ 0 :=
    (Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)).ne'
  field_simp
  norm_num

private lemma claimed_sqrt_upper_seven_one_eq :
    (2 * (riemannZeta 2).re) ^ ((1 : ℝ) / 2) *
        Real.sqrt ((2 / (riemannZeta 2).re) *
          (1 + 3 * (((7 / 4 : ℝ) ^ 1 - 1) / (3 / 4)) / (4 : ℝ) ^ 7)) =
      Real.sqrt (16387 / 4096) := by
  have hz2 : 0 < (riemannZeta 2).re := Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)
  rw [← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * (riemannZeta 2).re)]
  congr 1
  field_simp [hz2.ne']
  norm_num

private lemma erratum_betaZero_seven_one_gt_claimed_upper :
    Real.sqrt (16387 / 4096) < betaZero 7 1 := by
  have hge1 : 1 ≤ Real.sqrt (16387 / 4096) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [← eval_monicEvenCounterpart_lt_zero_iff_of_odd (k := 7) (ℓ := 1) (by omega) odd_one hge1]
  exact eval_sqrt_monicEvenCounterpart_seven_one_lt_zero

/-- At `(k, ℓ) = (7, 1)`, `alphaZero 7 1` strictly exceeds the upper endpoint
`(2 * ζ(2)) ^ 1 * ((2 / ζ(2)) * (1 + 3 * d_1 / 4 ^ 7)) = 16387 / 4096`. -/
theorem erratum_alphaZero_seven_one_gt_claimed_upper :
    (2 * (riemannZeta 2).re) ^ 1 *
        ((2 / (riemannZeta 2).re) * (1 + 3 * (((7 / 4 : ℝ) ^ 1 - 1) / (3 / 4)) / (4 : ℝ) ^ 7)) <
      alphaZero 7 1 := by
  rw [claimed_upper_seven_one_eq, alphaZero_def]
  have hsq : Real.sqrt (16387 / 4096) ^ 2 = 16387 / 4096 := Real.sq_sqrt (by norm_num)
  have hlt := pow_lt_pow_left₀ erratum_betaZero_seven_one_gt_claimed_upper
    (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
  linarith

/-- Refutation of the `4 ^ (-k)` localization interval for `alphaZero k ℓ` across all `k ≥ 3`
and odd `ℓ ≥ 1` (fails at `(k, ℓ) = (7, 1)`). -/
theorem erratum_main_thm_real_l_odd_false :
    ¬ (∀ k ℓ : ℕ, 3 ≤ k → 1 ≤ ℓ → Odd ℓ →
      alphaZero k ℓ ∈
        Set.Ioo
          ((2 * (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
            (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ℓ)
          ((2 * (riemannZeta 2).re) ^ ℓ *
            ((2 / (riemannZeta 2).re) *
              (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)))) := by
  intro h
  have h71 := h 7 1 (by decide) (by decide) odd_one
  have hgt := erratum_alphaZero_seven_one_gt_claimed_upper
  linarith [h71.2]

/-- Refutation of the `4 ^ (-k)` square-root localization interval for `betaZero k ℓ` across all
`k ≥ 2` and odd `ℓ ≥ 1` (fails at `(k, ℓ) = (7, 1)`). -/
theorem erratum_real_zero_location_aux_thm_false :
    ¬ (∀ k ℓ : ℕ, 2 ≤ k → 1 ≤ ℓ → Odd ℓ →
      betaZero k ℓ ∈
        Set.Ioo
          ((2 * (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
            (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re) ^ ((ℓ : ℝ) / 2))
          ((2 * (riemannZeta 2).re) ^ ((ℓ : ℝ) / 2) *
            Real.sqrt ((2 / (riemannZeta 2).re) *
              (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)))) := by
  intro h
  have h71 := h 7 1 (by decide) (by decide) odd_one
  have hgt := erratum_betaZero_seven_one_gt_claimed_upper
  rw [← claimed_sqrt_upper_seven_one_eq] at hgt
  norm_num at h71 hgt
  linarith [h71.2]

/-- Refutation of the simplified upper bound
`2 ^ (ℓ + 1) * ζ(2) ^ (ℓ - 1) * (1 + 3 * d_ℓ / 4 ^ k)` on `alphaZero k ℓ` across all `k ≥ 1`
and `ℓ ≥ 1` (fails at `(k, ℓ) = (7, 1)`). -/
theorem erratum_concluding_interval_false :
    ¬ (∀ k ℓ : ℕ, 1 ≤ k → 1 ≤ ℓ →
      alphaZero k ℓ <
        (2 : ℝ) ^ (ℓ + 1) * (riemannZeta 2).re ^ (ℓ - 1) *
          (1 + 3 * (((7 / 4 : ℝ) ^ ℓ - 1) / (3 / 4)) / (4 : ℝ) ^ k)) := by
  intro h
  have h71 := h 7 1 (by decide) (by decide)
  have hgt := erratum_alphaZero_seven_one_gt_claimed_upper
  rw [claimed_upper_seven_one_eq] at hgt
  norm_num at h71
  linarith

end ErratumTwo

section ErratumThree

/-- Counterexample `k = 4` refuting the intermediate proof inequality
`4 * ζ(4)^2 * ((k - 3) / (k + 1)) * (((15 / π^2) * ((1 + 4^{-k}) / (1 + ((2k - 1) / (2k - 3))
* 4^{-k+1})))^2 - 1) > 3 / 2`
for all even `k ≥ 4`, where the left-hand side is approximately `1.15205`. -/
theorem erratum_prop33_intermediate_bound_false :
    ¬ (∀ k : ℕ, 4 ≤ k → Even k →
      (3 / 2 : ℝ) <
        4 * (riemannZeta 4).re ^ 2 * (((k : ℝ) - 3) / ((k : ℝ) + 1)) *
          (((15 / Real.pi ^ 2) *
            ((1 + (4 : ℝ) ^ (-(k : ℤ))) /
              (1 + ((2 * (k : ℝ) - 1) / (2 * (k : ℝ) - 3)) *
                (4 : ℝ) ^ (-(k : ℤ) + 1)))) ^ 2 - 1)) := by
  intro h
  have h4 := h 4 (by decide) (by decide)
  push_cast at h4
  have hz4_pos : 0 ≤ (riemannZeta 4).re :=
    (Harmonic.riemannZeta_nat_re_pos (n := 4) (by omega)).le
  have hz4_lt : (riemannZeta 4).re < 10824 / 10000 := by
    linarith [Harmonic.riemannZeta_four_re_lt_d20]
  have hz4_sq_lt : (riemannZeta 4).re ^ 2 < (10824 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hz4_lt hz4_pos (by decide : 2 ≠ 0)
  have hpi_gt : (314159 / 100000 : ℝ) < Real.pi := by
    linarith [Harmonic.pi_gt_d20_rat]
  have hpi_sq_gt : (314159 / 100000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_gt (by norm_num) (by decide : 2 ≠ 0)
  have h15_lt : 15 / Real.pi ^ 2 < 15 / (314159 / 100000 : ℝ) ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpi_sq_gt
  have hfrac_eval :
      ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
        (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
          (4 : ℝ) ^ (-(4 : ℤ) + 1))) = 1285 / 1308 := by norm_num
  have hbase_lt :
      (15 / Real.pi ^ 2) *
          ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
            (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
              (4 : ℝ) ^ (-(4 : ℤ) + 1))) <
        (15 / (314159 / 100000 : ℝ) ^ 2) * (1285 / 1308) := by
    rw [hfrac_eval]
    exact mul_lt_mul_of_pos_right h15_lt (by norm_num)
  have hbase_nonneg :
      0 ≤ (15 / Real.pi ^ 2) *
        ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
          (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
            (4 : ℝ) ^ (-(4 : ℤ) + 1))) := by
    rw [hfrac_eval]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hsq_lt :
      ((15 / Real.pi ^ 2) *
          ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
            (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
              (4 : ℝ) ^ (-(4 : ℤ) + 1)))) ^ 2 - 1 <
        ((15 / (314159 / 100000 : ℝ) ^ 2) * (1285 / 1308)) ^ 2 - 1 := by
    linarith [pow_lt_pow_left₀ hbase_lt hbase_nonneg (by decide : 2 ≠ 0)]
  have h15_pos : 0 ≤ ((15 / Real.pi ^ 2) *
      ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
        (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
          (4 : ℝ) ^ (-(4 : ℤ) + 1)))) ^ 2 - 1 := by
    rw [hfrac_eval]
    have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Harmonic.pi_lt_d20_rat]
    have hpi_sq_lt : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by decide : 2 ≠ 0)
    have h15_gt : 15 / (31416 / 10000 : ℝ) ^ 2 < 15 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos Real.pi_pos 2) hpi_sq_lt
    have hmul_gt : (15 / (31416 / 10000 : ℝ) ^ 2) * (1285 / 1308) <
        (15 / Real.pi ^ 2) * (1285 / 1308) :=
      mul_lt_mul_of_pos_right h15_gt (by norm_num)
    have hnum1 : (1 : ℝ) < (15 / (31416 / 10000 : ℝ) ^ 2) * (1285 / 1308) := by norm_num
    nlinarith
  have hk_eval : ((4 : ℝ) - 3) / ((4 : ℝ) + 1) = 1 / 5 := by norm_num
  have hprod_lt :
      4 * (riemannZeta 4).re ^ 2 * (((4 : ℝ) - 3) / ((4 : ℝ) + 1)) *
          (((15 / Real.pi ^ 2) *
            ((1 + (4 : ℝ) ^ (-(4 : ℤ))) /
              (1 + ((2 * (4 : ℝ) - 1) / (2 * (4 : ℝ) - 3)) *
                (4 : ℝ) ^ (-(4 : ℤ) + 1)))) ^ 2 - 1) <
        4 * (10824 / 10000 : ℝ) ^ 2 * (1 / 5) *
          (((15 / (314159 / 100000 : ℝ) ^ 2) * (1285 / 1308)) ^ 2 - 1) := by
    rw [hk_eval]
    have h4z : 4 * (riemannZeta 4).re ^ 2 * (1 / 5 : ℝ) ≤
        4 * (10824 / 10000 : ℝ) ^ 2 * (1 / 5 : ℝ) := by linarith
    exact mul_lt_mul' h4z hsq_lt h15_pos (by positivity)
  have hnum_lt :
      4 * (10824 / 10000 : ℝ) ^ 2 * (1 / 5 : ℝ) *
        (((15 / (314159 / 100000 : ℝ) ^ 2) * (1285 / 1308)) ^ 2 - 1) < 3 / 2 := by
    norm_num
  linarith

end ErratumThree

end Papers.arxiv_2507_12080
