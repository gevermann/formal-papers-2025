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

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.OddZetaBound

/-!
# Zeta Bounds and Preliminary Estimates for Variant Ramanujan Polynomials

This module formalizes the zeta-value estimates, monotonicity properties, convexity bounds, and
numerical inequalities for the normalized coefficients
$q_{k,j} = \frac{\zeta(2j)\,\zeta(2k + 2 - 2j)}{\zeta(2k + 2)}$ of the variant Ramanujan
polynomials $R_{k,\ell}(x)$ and $M_{k,\ell}(z)$ studied by Charan, Meher, and Pathak in
`On_Maji-Sarkar_conjecture.tex` (arXiv:2507.12080).

## Main declarations

- `Papers.arxiv_2507_12080.qCoeff`, `Papers.arxiv_2507_12080.qCoeff_def`,
  `Papers.arxiv_2507_12080.qCoeff_symm`, `Papers.arxiv_2507_12080.qCoeff_one`,
  `Papers.arxiv_2507_12080.qCoeff_one_one`, `Papers.arxiv_2507_12080.qCoeff_two_one`: normalized
  zeta-product coefficients $q_{k,j}$ with symmetry and explicit small-$k$ values
- `Papers.arxiv_2507_12080.one_lt_riemannZeta_nat_re`,
  `Papers.arxiv_2507_12080.riemannZeta_nat_re_lt_of_lt`,
  `Papers.arxiv_2507_12080.one_lt_qCoeff`,
  `Papers.arxiv_2507_12080.riemannZeta_two_re_lt_qCoeff_one`: strict positivity, strict
  antitonicity of $\mathrm{Re}\,\zeta(n)$ for $n \ge 2$, and lower bounds $q_{k,j} > 1$ and
  $q_{k,1} > \mathrm{Re}\,\zeta(2)$
- `Papers.arxiv_2507_12080.one_add_two_inv_pow_lt_riemannZeta_re`,
  `Papers.arxiv_2507_12080.riemannZeta_re_lt_one_add_mul_two_inv_pow`,
  `Papers.arxiv_2507_12080.riemannZeta_div_sub_one_lt`,
  `Papers.arxiv_2507_12080.oddRatioProd_le`,
  `Papers.arxiv_2507_12080.oddRatioProd_lt_of_four_le`,
  `Papers.arxiv_2507_12080.summable_riemannZeta_two_mul_div_four_pow`,
  `Papers.arxiv_2507_12080.hasSum_riemannZeta_two_mul_div_four_pow`,
  `Papers.arxiv_2507_12080.tsum_riemannZeta_two_mul_div_four_pow`: two-sided power bounds for
  $\mathrm{Re}\,\zeta(n)$, ratio estimates, repaired odd-product bounds, and
  $\sum_{j=1}^\infty \mathrm{Re}\,\zeta(2j) / 4^j = 1 / 2$
- `Papers.arxiv_2507_12080.strictAntiOn_qCoeff`, `Papers.arxiv_2507_12080.qCoeff_lt_of_lt`,
  `Papers.arxiv_2507_12080.qCoeff_le_qCoeff_one`: strict decrease of $j \mapsto q_{k,j}$ on
  $[1, \lfloor (k + 1) / 2 \rfloor]$ and dominance by $q_{k,1}$
- `Papers.arxiv_2507_12080.one_add_pow_le_one_add_mul`, `Papers.arxiv_2507_12080.epsCoeff`,
  `Papers.arxiv_2507_12080.epsCoeff_def`, `Papers.arxiv_2507_12080.epsCoeff_symm`,
  `Papers.arxiv_2507_12080.epsCoeff_nonneg`, `Papers.arxiv_2507_12080.epsCoeff_le_epsCoeff_two`,
  `Papers.arxiv_2507_12080.epsCoeff_two_le`, `Papers.arxiv_2507_12080.one_add_epsCoeff_pow_le`,
  `Papers.arxiv_2507_12080.qCoeff_lt_one_add_epsCoeff`: secant bound for $(1 + x)^\ell$ and
  $\varepsilon_{k,j}$ majorants
- `Papers.arxiv_2507_12080.one_add_four_mul_tsum_eq_log_three`,
  `Papers.arxiv_2507_12080.log_three_lt`,
  `Papers.arxiv_2507_12080.sum_epsCoeff_lt`,
  `Papers.arxiv_2507_12080.riemannZeta_two_re_gt_rat`,
  `Papers.arxiv_2507_12080.seven_fourths_pow_lt_two_mul_zeta_two_pow`,
  `Papers.arxiv_2507_12080.unitCircle_margin_gt`: $\log 3$ series evaluation, numerical bounds,
  and unit-circle approximation margin inequality

## Source correspondence

- `On_Maji-Sarkar_conjecture.tex`, Section 2 (lines 250–264):
  `Papers.arxiv_2507_12080.qCoeff`, `Papers.arxiv_2507_12080.qCoeff_def`,
  `Papers.arxiv_2507_12080.qCoeff_symm`, `Papers.arxiv_2507_12080.qCoeff_one`,
  `Papers.arxiv_2507_12080.qCoeff_one_one`, `Papers.arxiv_2507_12080.qCoeff_two_one`
- `On_Maji-Sarkar_conjecture.tex`, Lemma:
  `Papers.arxiv_2507_12080.one_add_two_inv_pow_lt_riemannZeta_re`,
  `Papers.arxiv_2507_12080.riemannZeta_re_lt_one_add_mul_two_inv_pow` (part (a)),
  `Papers.arxiv_2507_12080.riemannZeta_div_sub_one_lt` (part (b)),
  `Papers.arxiv_2507_12080.oddRatioProd_le`,
  `Papers.arxiv_2507_12080.oddRatioProd_lt_of_four_le` (repaired part (c)),
  `Papers.arxiv_2507_12080.summable_riemannZeta_two_mul_div_four_pow`,
  `Papers.arxiv_2507_12080.hasSum_riemannZeta_two_mul_div_four_pow`,
  `Papers.arxiv_2507_12080.tsum_riemannZeta_two_mul_div_four_pow` (part (d))
- `On_Maji-Sarkar_conjecture.tex`, Lemma: `Papers.arxiv_2507_12080.strictAntiOn_qCoeff`,
  `Papers.arxiv_2507_12080.qCoeff_lt_of_lt`, `Papers.arxiv_2507_12080.qCoeff_le_qCoeff_one`
- `On_Maji-Sarkar_conjecture.tex`, Lemma:
  `Papers.arxiv_2507_12080.one_add_pow_le_one_add_mul`
- `On_Maji-Sarkar_conjecture.tex`, Lemma: `Papers.arxiv_2507_12080.epsCoeff`,
  `Papers.arxiv_2507_12080.epsCoeff_def`, `Papers.arxiv_2507_12080.epsCoeff_symm`,
  `Papers.arxiv_2507_12080.epsCoeff_nonneg`, `Papers.arxiv_2507_12080.epsCoeff_le_epsCoeff_two`,
  `Papers.arxiv_2507_12080.epsCoeff_two_le`, `Papers.arxiv_2507_12080.one_add_epsCoeff_pow_le`,
  `Papers.arxiv_2507_12080.qCoeff_lt_one_add_epsCoeff`
- `On_Maji-Sarkar_conjecture.tex`, Section 4 (lines 843–848,
  987–993):
  `Papers.arxiv_2507_12080.one_add_four_mul_tsum_eq_log_three`,
  `Papers.arxiv_2507_12080.log_three_lt`,
  `Papers.arxiv_2507_12080.sum_epsCoeff_lt`,
  `Papers.arxiv_2507_12080.riemannZeta_two_re_gt_rat`,
  `Papers.arxiv_2507_12080.seven_fourths_pow_lt_two_mul_zeta_two_pow`,
  `Papers.arxiv_2507_12080.unitCircle_margin_gt`

## Formalization Notes

- **Erratum #1** (`On_Maji-Sarkar_conjecture.tex`, Lemma 2.1(c),
  `\label{lem:max valu of frac{(2j+1)(2k+3-2j)}{(2j-1)(2k+1-2j)}}`): the paper states the strict
  inequality $\frac{(2j+1)(2k+3-2j)}{(2j-1)(2k+1-2j)} < 25/9$ for all $k \ge 3$ and
  $2 \le j \le k - 1$, which fails at $(k, j) = (3, 2)$ where both sides equal $25/9$. We
  formalize the sharp non-strict bound `Papers.arxiv_2507_12080.oddRatioProd_le` ($\le 25/9$) for
  all $k \ge 3$, and the strict bound `Papers.arxiv_2507_12080.oddRatioProd_lt_of_four_le`
  ($< 25/9$) for all $k \ge 4$.
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Filter Finset
open scoped Topology

/-! ### Normalized Coefficients `qCoeff` and Basic Zeta Bounds -/

section BasicZetaAndQCoeff

/-- Normalized zeta-product coefficient
$q_{k,j} = \frac{\mathrm{Re}\,\zeta(2j)\,\mathrm{Re}\,\zeta(2k+2-2j)}{\mathrm{Re}\,\zeta(2k+2)}$. -/
noncomputable def qCoeff (k j : ℕ) : ℝ :=
  (riemannZeta ((2 * j : ℕ) : ℂ)).re *
    (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
    (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re

/-- Definitional unfolding of `Papers.arxiv_2507_12080.qCoeff`. -/
lemma qCoeff_def (k j : ℕ) :
    qCoeff k j = (riemannZeta ((2 * j : ℕ) : ℂ)).re *
      (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re := rfl

/-- Reflection symmetry $q_{k, k + 1 - j} = q_{k, j}$ for $j \le k + 1$. -/
theorem qCoeff_symm {k j : ℕ} (hj : j ≤ k + 1) : qCoeff k (k + 1 - j) = qCoeff k j := by
  simp only [qCoeff_def]
  rw [show 2 * k + 2 - 2 * (k + 1 - j) = 2 * j by omega,
    show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega, mul_comm]

/-- Specialization of `Papers.arxiv_2507_12080.qCoeff` at $j = 1$. -/
theorem qCoeff_one (k : ℕ) :
    qCoeff k 1 = (riemannZeta 2).re * (riemannZeta ((2 * k : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re := by
  simp only [qCoeff_def]
  have h1 : ((2 * 1 : ℕ) : ℂ) = 2 := by norm_num
  have h2 : 2 * k + 2 - 2 * 1 = 2 * k := by omega
  rw [h1, h2]

/-- Exact evaluation $q_{1,1} = 5 / 2$. -/
theorem qCoeff_one_one : qCoeff 1 1 = 5 / 2 := by
  rw [qCoeff_one]
  have h2 : ((2 * 1 : ℕ) : ℂ) = 2 := by norm_num
  have h4 : ((2 * 1 + 2 : ℕ) : ℂ) = 4 := by norm_num
  have hpos : (riemannZeta 4).re ≠ 0 := (Harmonic.riemannZeta_nat_re_pos (n := 4) (by omega)).ne'
  rw [h2, h4, ← sq, Harmonic.riemannZeta_two_re_sq, mul_div_cancel_right₀ _ hpos]

/-- Exact evaluation $q_{2,1} = 7 / 4$. -/
theorem qCoeff_two_one : qCoeff 2 1 = 7 / 4 := by
  rw [qCoeff_one]
  have h4 : ((2 * 2 : ℕ) : ℂ) = 4 := by norm_num
  have h6 : ((2 * 2 + 2 : ℕ) : ℂ) = 6 := by norm_num
  have hpos : (riemannZeta 6).re ≠ 0 := (Harmonic.riemannZeta_nat_re_pos (n := 6) (by omega)).ne'
  rw [h4, h6, Harmonic.riemannZeta_two_re_mul_four_re, mul_div_cancel_right₀ _ hpos]

private lemma pow_add_mul_pow_lt_add_one_pow {n : ℕ} (hn : 2 ≤ n) {k : ℝ} (hk : 0 < k) :
    k ^ n + (n : ℝ) * k ^ (n - 1) < (k + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    nlinarith
  | succ m hm ih =>
    have hmul : (k ^ m + (m : ℝ) * k ^ (m - 1)) * (k + 1) < (k + 1) ^ m * (k + 1) :=
      mul_lt_mul_of_pos_right ih (by positivity)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hpos : 0 < ((r + 2 : ℕ) : ℝ) * k ^ (r + 1) := by positivity
    have hid : (k ^ (r + 2) + ((r + 2 : ℕ) : ℝ) * k ^ (r + 2 - 1)) * (k + 1) =
        k ^ (r + 2 + 1) + ((r + 2 + 1 : ℕ) : ℝ) * k ^ (r + 2) +
          ((r + 2 : ℕ) : ℝ) * k ^ (r + 1) := by
      have hsub : r + 2 - 1 = r + 1 := by omega
      rw [hsub]
      push_cast
      ring
    have hsub2 : r + 2 + 1 - 1 = r + 2 := by omega
    rw [hid, ← pow_succ] at hmul
    rw [hsub2]
    linarith

/-- Lower bound $1 + 2^{-n} < \mathrm{Re}\,\zeta(n)$ for every integer $n \ge 2$. -/
theorem one_add_two_inv_pow_lt_riemannZeta_re {n : ℕ} (hn : 2 ≤ n) :
    1 + (1 / 2 : ℝ) ^ n < (riemannZeta (n : ℂ)).re := by
  have hsplit := (Harmonic.summable_one_div_nat_add_one_pow hn).sum_add_tsum_nat_add 3
  rw [Harmonic.tsum_one_div_nat_add_one_pow hn] at hsplit
  have htail : 0 ≤ ∑' k : ℕ, 1 / (((k + 3 : ℕ) : ℝ) + 1) ^ n := tsum_nonneg fun _ ↦ by positivity
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hsplit
  have hterm0 : (1 : ℝ) / (0 + 1) ^ n = 1 := by norm_num
  have hterm1 : (1 : ℝ) / (1 + 1) ^ n = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; norm_num
  have hterm2 : (0 : ℝ) < 1 / ((2 : ℝ) + 1) ^ n := by positivity
  linarith

/-- Upper bound $\mathrm{Re}\,\zeta(n) < 1 + \frac{n + 1}{n - 1} 2^{-n}$ for every integer
$n \ge 2$. -/
theorem riemannZeta_re_lt_one_add_mul_two_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    (riemannZeta (n : ℂ)).re < 1 + (((n : ℝ) + 1) / ((n : ℝ) - 1)) * (1 / 2 : ℝ) ^ n := by
  let b : ℕ → ℝ := fun k ↦ 1 / (((n : ℝ) - 1) * (k : ℝ) ^ (n - 1))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (n - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : n - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun k : ℕ ↦ ((n : ℝ) - 1) * (k : ℝ) ^ (n - 1)) atTop atTop :=
      hpow.const_mul_atTop hn1_pos
    exact (tendsto_inv_atTop_zero.comp hmul).congr fun _ ↦ (one_div _).symm
  have hstep : ∀ k : ℕ, 2 ≤ k → 1 / ((k : ℝ) + 1) ^ n < b k - b (k + 1) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiff : b k - b (k + 1) =
        (((k : ℝ) + 1) ^ (n - 1) - (k : ℝ) ^ (n - 1)) /
          (((n : ℝ) - 1) * (k : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1)) := by
      dsimp only [b]
      push_cast
      have h1 : ((n : ℝ) - 1) * (k : ℝ) ^ (n - 1) ≠ 0 := by positivity
      have h2 : ((n : ℝ) - 1) * ((k : ℝ) + 1) ^ (n - 1) ≠ 0 := by positivity
      field_simp
    rw [hdiff, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow_lt := pow_add_mul_pow_lt_add_one_pow hn hk_pos
    have hpow_split : ((k : ℝ) + 1) ^ n = ((k : ℝ) + 1) ^ (n - 1) * ((k : ℝ) + 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    have hlhs : 1 * (((n : ℝ) - 1) * (k : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1)) =
        ((k : ℝ) + 1) ^ (n - 1) * (((n : ℝ) - 1) * (k : ℝ) ^ (n - 1)) := by ring
    have hrhs : (((k : ℝ) + 1) ^ (n - 1) - (k : ℝ) ^ (n - 1)) * ((k : ℝ) + 1) ^ n =
        ((k : ℝ) + 1) ^ (n - 1) * (((k : ℝ) + 1) ^ n - ((k : ℝ) + 1) * (k : ℝ) ^ (n - 1)) := by
      rw [hpow_split]; ring
    rw [hlhs, hrhs]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hk_pow : (k : ℝ) * (k : ℝ) ^ (n - 1) = (k : ℝ) ^ n := by
      conv_rhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      ring
    linarith
  have htail := Harmonic.tsum_nat_add_le_of_tendsto_zero_of_le_sub
    (Harmonic.summable_one_div_nat_add_one_pow hn) hb_lim (N := 3)
    (fun k hk ↦ (hstep k (by omega)).le)
  have hsplit := (Harmonic.summable_one_div_nat_add_one_pow hn).sum_add_tsum_nat_add 3
  rw [Harmonic.tsum_one_div_nat_add_one_pow hn] at hsplit
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hsplit
  have hterm0 : (1 : ℝ) / (0 + 1) ^ n = 1 := by norm_num
  have hterm1 : (1 : ℝ) / (1 + 1) ^ n = (1 / 2 : ℝ) ^ n := by rw [one_div_pow]; norm_num
  have h2 := hstep 2 (by omega)
  have hb2 : b 2 = (2 / ((n : ℝ) - 1)) * (1 / 2 : ℝ) ^ n := by
    dsimp only [b]
    rw [Nat.cast_ofNat, one_div_pow]
    have hpow2 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
      ring
    rw [hpow2]
    have hne1 : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    have hne2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp
  have hrhs_eq : 1 + (1 / 2 : ℝ) ^ n + b 2 =
      1 + (((n : ℝ) + 1) / ((n : ℝ) - 1)) * (1 / 2 : ℝ) ^ n := by
    rw [hb2]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
    field_simp
    ring
  linarith

/-- Strict lower bound $1 < \mathrm{Re}\,\zeta(n)$ for every integer $n \ge 2$. -/
theorem one_lt_riemannZeta_nat_re {n : ℕ} (hn : 2 ≤ n) : 1 < (riemannZeta (n : ℂ)).re :=
  lt_trans (lt_add_of_pos_right 1 (by positivity)) (one_add_two_inv_pow_lt_riemannZeta_re hn)

/-- Strict antitonicity of $n \mapsto \mathrm{Re}\,\zeta(n)$ on $\{n \in \mathbb{N} \mid 2 \le n\}$.
-/
theorem riemannZeta_nat_re_lt_of_lt {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (riemannZeta (n : ℂ)).re < (riemannZeta (m : ℂ)).re := by
  have hn : 2 ≤ n := by omega
  rw [← Harmonic.tsum_one_div_nat_add_one_pow hn, ← Harmonic.tsum_one_div_nat_add_one_pow hm]
  refine (Harmonic.summable_one_div_nat_add_one_pow hn).tsum_lt_tsum (i := 1) (fun k ↦ ?_) ?_
    (Harmonic.summable_one_div_nat_add_one_pow hm)
  · refine one_div_le_one_div_of_le (by positivity) ?_
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hmn.le
  · refine one_div_lt_one_div_of_lt (by positivity) ?_
    simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 1 + 1) hmn

/-- Strict lower bound $1 < q_{k,j}$ for $k \ge 1$ and $1 \le j \le k$. -/
theorem one_lt_qCoeff {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    1 < qCoeff k j := by
  rw [qCoeff_def]
  have hz_den : 0 < (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  have hz_left : 1 < (riemannZeta ((2 * j : ℕ) : ℂ)).re :=
    one_lt_riemannZeta_nat_re (by omega)
  have hz_right : (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re <
      (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
    riemannZeta_nat_re_lt_of_lt (by omega) (by omega)
  rw [one_lt_div hz_den]
  calc (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re
      < (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re := hz_right
    _ = 1 * (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re := (one_mul _).symm
    _ < (riemannZeta ((2 * j : ℕ) : ℂ)).re *
          (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
        mul_lt_mul_of_pos_right hz_left (Harmonic.riemannZeta_nat_re_pos (by omega))

/-- Strict lower bound $\mathrm{Re}\,\zeta(2) < q_{k,1}$ for every integer $k \ge 1$. -/
theorem riemannZeta_two_re_lt_qCoeff_one {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta 2).re < qCoeff k 1 := by
  rw [qCoeff_one]
  have hz2 : 0 < (riemannZeta 2).re := Harmonic.riemannZeta_nat_re_pos (n := 2) (by omega)
  have hz_den : 0 < (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  have hz_lt : (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re <
      (riemannZeta ((2 * k : ℕ) : ℂ)).re :=
    riemannZeta_nat_re_lt_of_lt (by omega) (by omega)
  rw [lt_div_iff₀ hz_den]
  exact mul_lt_mul_of_pos_left hz_lt hz2

end BasicZetaAndQCoeff

/-! ### Preliminary Zeta Ratio, Odd Product, and Geometric-Zeta Series Lemmas -/

section PreliminaryBounds

/-- Quotient bound $\frac{\mathrm{Re}\,\zeta(2k + 2 - 2j)}{\mathrm{Re}\,\zeta(2k + 2)} - 1 <
3 \cdot 4^{j - (k + 1)}$ for $k \ge 1$ and $1 \le j \le k$. -/
theorem riemannZeta_div_sub_one_lt {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re - 1 < 3 * (1 / 4 : ℝ) ^ (k + 1 - j) := by
  have hm : 2 ≤ 2 * k + 2 - 2 * j := by omega
  have hupper : 2 * k + 2 - 2 * j ≤ 2 * k := by omega
  have hnum_pos : 0 < (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos hm
  have hden_gt : 1 < (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    one_lt_riemannZeta_nat_re (by omega)
  have hdiv_lt : (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re <
      (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
    div_lt_self hnum_pos hden_gt
  have hub := riemannZeta_re_lt_one_add_mul_two_inv_pow hm
  have hcast : (((2 * k + 2 - 2 * j : ℕ) : ℝ) + 1) /
      (((2 * k + 2 - 2 * j : ℕ) : ℝ) - 1) ≤ 3 := by
    have hge : (2 : ℝ) ≤ ((2 * k + 2 - 2 * j : ℕ) : ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpow : (1 / 2 : ℝ) ^ (2 * k + 2 - 2 * j) = (1 / 4 : ℝ) ^ (k + 1 - j) := by
    have hexp : 2 * k + 2 - 2 * j = 2 * (k + 1 - j) := by omega
    rw [hexp, pow_mul]
    norm_num
  have hmul_le : ((((2 * k + 2 - 2 * j : ℕ) : ℝ) + 1) /
      (((2 * k + 2 - 2 * j : ℕ) : ℝ) - 1)) * (1 / 2 : ℝ) ^ (2 * k + 2 - 2 * j) ≤
      3 * (1 / 4 : ℝ) ^ (k + 1 - j) := by
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  linarith

private lemma oddRatioProd_identity (k j : ℕ) :
    25 * ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) -
        9 * ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) =
      30 * ((2 * (j : ℝ) - 1) - 3) + 30 * ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 3) +
        16 * ((2 * (j : ℝ) - 1) - 3) * ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 3) := by
  ring

/-- Sharp odd-ratio product bound
$\frac{(2j + 1)(2k + 3 - 2j)}{(2j - 1)(2k + 1 - 2j)} \le \frac{25}{9}$ for $k \ge 3$ and
$2 \le j \le k - 1$. Equality holds at $(k, j) = (3, 2)$. -/
theorem oddRatioProd_le {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
    ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
      ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) ≤ 25 / 9 := by
  have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hjk_real : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have : j + 1 ≤ k := by omega
    have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have ha : 0 ≤ (2 * (j : ℝ) - 1) - 3 := by linarith
  have hb : 0 ≤ (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 3 := by linarith
  have hden : 0 < (2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) := by
    refine mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ hden (by norm_num)]
  have hid := oddRatioProd_identity k j
  nlinarith

/-- Strict odd-ratio product bound
$\frac{(2j + 1)(2k + 3 - 2j)}{(2j - 1)(2k + 1 - 2j)} < \frac{25}{9}$ for $k \ge 4$ and
$2 \le j \le k - 1$. -/
theorem oddRatioProd_lt_of_four_le {k j : ℕ} (hk : 4 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
    ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
      ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) < 25 / 9 := by
  have hk_real : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hjk_real : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have : j + 1 ≤ k := by omega
    have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  have ha : 0 ≤ (2 * (j : ℝ) - 1) - 3 := by linarith
  have hb : 0 ≤ (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 3 := by linarith
  have hden : 0 < (2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) := by
    refine mul_pos (by linarith) (by linarith)
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hid := oddRatioProd_identity k j
  have hsum : 2 ≤ ((2 * (j : ℝ) - 1) - 3) + ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 3) := by linarith
  nlinarith

private noncomputable def zetaFourKernel (j n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ (2 * (j + 1)) / (4 : ℝ) ^ (j + 1)

private lemma zetaFourKernel_nonneg (j n : ℕ) : 0 ≤ zetaFourKernel j n := by
  dsimp only [zetaFourKernel]; positivity

private lemma hasSum_zetaFourKernel_col (j : ℕ) :
    HasSum (fun n : ℕ ↦ zetaFourKernel j n)
      ((riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1)) := by
  have hbase := Harmonic.hasSum_one_div_nat_add_one_pow (n := 2 * (j + 1)) (by omega)
  exact hbase.div_const ((4 : ℝ) ^ (j + 1))

private lemma hasSum_zetaFourKernel_row (n : ℕ) :
    HasSum (fun j : ℕ ↦ zetaFourKernel j n)
      ((1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3))) := by
  let r : ℝ := 1 / (4 * ((n : ℝ) + 1) ^ 2)
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by positivity)]
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have heq : (fun j : ℕ ↦ r * r ^ j) = fun j : ℕ ↦ zetaFourKernel j n := by
    ext j
    dsimp only [r, zetaFourKernel]
    rw [← pow_succ', one_div_pow, mul_pow, ← pow_mul, mul_comm 2 (j + 1),
      mul_comm ((4 : ℝ) ^ (j + 1)), ← div_div]
  have hval : r * (1 - r)⁻¹ =
      (1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) := by
    have h1m : 1 - r = ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) / (4 * ((n : ℝ) + 1) ^ 2) := by
      dsimp only [r]
      have h1 : 4 * ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rw [h1m, inv_div]
    dsimp only [r]
    have h1 : 4 * ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have h2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp; ring
  rwa [heq, hval] at hgeom

private lemma hasSum_telescoping_odd_diff :
    HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3))) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦ by
    have hle : 1 / (2 * (n : ℝ) + 3) ≤ 1 / (2 * (n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith]
  have hpart (N : ℕ) :
      (∑ n ∈ range N, (1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3))) =
        (1 / 2 : ℝ) * (1 - 1 / (2 * (N : ℝ) + 1)) := by
    rw [← mul_sum]
    congr 1
    let g : ℕ → ℝ := fun k ↦ 1 / (2 * (k : ℝ) + 1)
    have htel := Finset.sum_range_sub' g N
    have heq : (∑ n ∈ range N, (g n - g (n + 1))) =
        ∑ n ∈ range N, (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) := by
      refine sum_congr rfl fun n _ ↦ ?_
      dsimp only [g]; push_cast; ring_nf
    rw [← heq, htel]
    dsimp only [g]
    norm_num
  simp_rw [hpart]
  have hlin : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      tendsto_const_nhds
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hlin).congr fun _ ↦ (one_div _).symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul (1 / 2 : ℝ)

private lemma summable_zetaFourKernel_prod :
    Summable (fun p : ℕ × ℕ ↦ zetaFourKernel p.1 p.2) := by
  have hswap : Summable (fun p : ℕ × ℕ ↦ zetaFourKernel p.2 p.1) := by
    rw [summable_prod_of_nonneg fun p ↦ zetaFourKernel_nonneg p.2 p.1]
    refine ⟨fun n ↦ (hasSum_zetaFourKernel_row n).summable, ?_⟩
    have hcongr : (fun n : ℕ ↦ ∑' j : ℕ, zetaFourKernel j n) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) :=
      funext fun n ↦ (hasSum_zetaFourKernel_row n).tsum_eq
    rw [hcongr]
    exact hasSum_telescoping_odd_diff.summable
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap

/-- The even-zeta series $\sum_{j=0}^\infty \mathrm{Re}\,\zeta(2(j + 1)) / 4^{j + 1}$ is
summable. -/
theorem summable_riemannZeta_two_mul_div_four_pow :
    Summable (fun j : ℕ ↦ (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1)) := by
  have houter := ((summable_prod_of_nonneg fun p : ℕ × ℕ ↦ zetaFourKernel_nonneg p.1 p.2).mp
    summable_zetaFourKernel_prod).2
  refine houter.congr fun j ↦ (hasSum_zetaFourKernel_col j).tsum_eq

/-- The even-zeta series $\sum_{j=0}^\infty \mathrm{Re}\,\zeta(2(j + 1)) / 4^{j + 1}$ has sum
$1 / 2$. -/
theorem hasSum_riemannZeta_two_mul_div_four_pow :
    HasSum (fun j : ℕ ↦ (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1))
      (1 / 2) := by
  have hcomm := summable_zetaFourKernel_prod.tsum_comm'
    (fun j ↦ (hasSum_zetaFourKernel_col j).summable)
    (fun n ↦ (hasSum_zetaFourKernel_row n).summable)
  have hlhs : (∑' j : ℕ, ∑' n : ℕ, zetaFourKernel j n) =
      ∑' j : ℕ, (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1) :=
    tsum_congr fun j ↦ (hasSum_zetaFourKernel_col j).tsum_eq
  have hrhs : (∑' n : ℕ, ∑' j : ℕ, zetaFourKernel j n) = 1 / 2 := by
    rw [tsum_congr fun n ↦ (hasSum_zetaFourKernel_row n).tsum_eq]
    exact hasSum_telescoping_odd_diff.tsum_eq
  have heq : (∑' j : ℕ, (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1)) = 1 / 2 :=
    calc (∑' j : ℕ, (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1))
        = ∑' j : ℕ, ∑' n : ℕ, zetaFourKernel j n := hlhs.symm
      _ = ∑' n : ℕ, ∑' j : ℕ, zetaFourKernel j n := hcomm.symm
      _ = 1 / 2 := hrhs
  exact heq ▸ summable_riemannZeta_two_mul_div_four_pow.hasSum

/-- Evaluation $\sum_{j=0}^\infty \mathrm{Re}\,\zeta(2(j + 1)) / 4^{j + 1} = 1 / 2$. -/
theorem tsum_riemannZeta_two_mul_div_four_pow :
    (∑' j : ℕ, (riemannZeta ((2 * (j + 1) : ℕ) : ℂ)).re / (4 : ℝ) ^ (j + 1)) = 1 / 2 :=
  hasSum_riemannZeta_two_mul_div_four_pow.tsum_eq

end PreliminaryBounds

/-! ### Monotonicity of `qCoeff` -/

section QCoeffMonotonicity

private lemma zeta_prod_cross_lt {a b δ : ℕ} (ha : 2 ≤ a) (hab : a < b) (hδ : 1 ≤ δ) :
    (riemannZeta ((a + δ : ℕ) : ℂ)).re * (riemannZeta (b : ℂ)).re <
      (riemannZeta (a : ℂ)).re * (riemannZeta ((b + δ : ℕ) : ℂ)).re := by
  have hb : 2 ≤ b := by omega
  let f1 : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ a
  let f2 : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ (b + δ)
  let g1 : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ (a + δ)
  let g2 : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ b
  have hf1 : Summable f1 := Harmonic.summable_one_div_nat_add_one_pow ha
  have hf2 : Summable f2 := Harmonic.summable_one_div_nat_add_one_pow (by omega)
  have hg1 : Summable g1 := Harmonic.summable_one_div_nat_add_one_pow (by omega)
  have hg2 : Summable g2 := Harmonic.summable_one_div_nat_add_one_pow hb
  have summable_prod_mul : ∀ {u v : ℕ → ℝ}, (∀ m, 0 ≤ u m) → (∀ n, 0 ≤ v n) →
      Summable u → Summable v → Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) := by
    intro u v hu hv hsu hsv
    rw [summable_prod_of_nonneg fun p ↦ mul_nonneg (hu p.1) (hv p.2)]
    refine ⟨fun m ↦ hsv.mul_left (u m), ?_⟩
    simpa only [tsum_mul_left] using hsu.mul_right (∑' n, v n)
  have hfprod : Summable (fun p : ℕ × ℕ ↦ f1 p.1 * f2 p.2) :=
    summable_prod_mul (fun _ ↦ by positivity) (fun _ ↦ by positivity) hf1 hf2
  have hgprod : Summable (fun p : ℕ × ℕ ↦ g1 p.1 * g2 p.2) :=
    summable_prod_mul (fun _ ↦ by positivity) (fun _ ↦ by positivity) hg1 hg2
  have hfprod' : Summable (fun p : ℕ × ℕ ↦ f1 p.2 * f2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hfprod
  have hgprod' : Summable (fun p : ℕ × ℕ ↦ g1 p.2 * g2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hgprod
  let H : ℕ × ℕ → ℝ := fun p ↦
    f1 p.1 * f2 p.2 + f1 p.2 * f2 p.1 - g1 p.1 * g2 p.2 - g1 p.2 * g2 p.1
  have hH_sum : Summable H := ((hfprod.add hfprod').sub hgprod).sub hgprod'
  have hH_factor (p : ℕ × ℕ) :
      H p = (1 / ((p.1 : ℝ) + 1) ^ a * (1 / ((p.2 : ℝ) + 1) ^ a)) *
        ((1 / ((p.1 : ℝ) + 1) ^ (b - a) - 1 / ((p.2 : ℝ) + 1) ^ (b - a)) *
          (1 / ((p.1 : ℝ) + 1) ^ δ - 1 / ((p.2 : ℝ) + 1) ^ δ)) := by
    dsimp only [H, f1, f2, g1, g2]
    have hid1 : ((p.1 : ℝ) + 1) ^ b = ((p.1 : ℝ) + 1) ^ a * ((p.1 : ℝ) + 1) ^ (b - a) := by
      rw [← pow_add, show a + (b - a) = b by omega]
    have hid2 : ((p.2 : ℝ) + 1) ^ b = ((p.2 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ (b - a) := by
      rw [← pow_add, show a + (b - a) = b by omega]
    rw [pow_add, pow_add, pow_add, pow_add, hid1, hid2]
    have hx : ((p.1 : ℝ) + 1) ^ a ≠ 0 := by positivity
    have hy : ((p.2 : ℝ) + 1) ^ a ≠ 0 := by positivity
    have hxd : ((p.1 : ℝ) + 1) ^ δ ≠ 0 := by positivity
    have hyd : ((p.2 : ℝ) + 1) ^ δ ≠ 0 := by positivity
    have hxba : ((p.1 : ℝ) + 1) ^ (b - a) ≠ 0 := by positivity
    have hyba : ((p.2 : ℝ) + 1) ^ (b - a) ≠ 0 := by positivity
    field_simp
    ring
  have hH_nonneg (p : ℕ × ℕ) : 0 ≤ H p := by
    rw [hH_factor p]
    refine mul_nonneg (by positivity) ?_
    rcases le_total (p.1 : ℝ) (p.2 : ℝ) with h12 | h21
    · have hle : (p.1 : ℝ) + 1 ≤ (p.2 : ℝ) + 1 := by linarith
      have h1 : 1 / ((p.2 : ℝ) + 1) ^ (b - a) ≤ 1 / ((p.1 : ℝ) + 1) ^ (b - a) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
      have h2 : 1 / ((p.2 : ℝ) + 1) ^ δ ≤ 1 / ((p.1 : ℝ) + 1) ^ δ :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
      exact mul_nonneg (by linarith) (by linarith)
    · have hle : (p.2 : ℝ) + 1 ≤ (p.1 : ℝ) + 1 := by linarith
      have h1 : 1 / ((p.1 : ℝ) + 1) ^ (b - a) ≤ 1 / ((p.2 : ℝ) + 1) ^ (b - a) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
      have h2 : 1 / ((p.1 : ℝ) + 1) ^ δ ≤ 1 / ((p.2 : ℝ) + 1) ^ δ :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle _)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hH_pos : 0 < H (0, 1) := by
    rw [hH_factor (0, 1)]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_one]
    have hba1 : 1 ≤ b - a := by omega
    have h1 : 1 / ((1 : ℝ) + 1) ^ (b - a) < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 1 + 1) (by omega)
    have h2 : 1 / ((1 : ℝ) + 1) ^ δ < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 1 + 1) (by omega)
    exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have htsum_pos : 0 < ∑' p : ℕ × ℕ, H p :=
    lt_of_lt_of_le hH_pos (hH_sum.le_tsum (0, 1) fun p _ ↦ hH_nonneg p)
  have htsum_eq : (∑' p : ℕ × ℕ, H p) =
      2 * ((riemannZeta (a : ℂ)).re * (riemannZeta ((b + δ : ℕ) : ℂ)).re -
        (riemannZeta ((a + δ : ℕ) : ℂ)).re * (riemannZeta (b : ℂ)).re) := by
    have hsum1 : (∑' p : ℕ × ℕ, H p) =
        ((∑' p : ℕ × ℕ, f1 p.1 * f2 p.2) + ∑' p : ℕ × ℕ, f1 p.2 * f2 p.1) -
          (∑' p : ℕ × ℕ, g1 p.1 * g2 p.2) - ∑' p : ℕ × ℕ, g1 p.2 * g2 p.1 := by
      dsimp only [H]
      rw [Summable.tsum_sub ((hfprod.add hfprod').sub hgprod) hgprod',
        Summable.tsum_sub (hfprod.add hfprod') hgprod,
        Summable.tsum_add hfprod hfprod']
    have hf_swap : (∑' p : ℕ × ℕ, f1 p.2 * f2 p.1) = ∑' p : ℕ × ℕ, f1 p.1 * f2 p.2 :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦ f1 p.1 * f2 p.2)
    have hg_swap : (∑' p : ℕ × ℕ, g1 p.2 * g2 p.1) = ∑' p : ℕ × ℕ, g1 p.1 * g2 p.2 :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦ g1 p.1 * g2 p.2)
    have hf_mul : (∑' p : ℕ × ℕ, f1 p.1 * f2 p.2) =
        (riemannZeta (a : ℂ)).re * (riemannZeta ((b + δ : ℕ) : ℂ)).re := by
      rw [← hf1.tsum_mul_tsum hf2 hfprod,
        Harmonic.tsum_one_div_nat_add_one_pow ha,
        Harmonic.tsum_one_div_nat_add_one_pow (by omega)]
    have hg_mul : (∑' p : ℕ × ℕ, g1 p.1 * g2 p.2) =
        (riemannZeta ((a + δ : ℕ) : ℂ)).re * (riemannZeta (b : ℂ)).re := by
      rw [← hg1.tsum_mul_tsum hg2 hgprod,
        Harmonic.tsum_one_div_nat_add_one_pow (by omega),
        Harmonic.tsum_one_div_nat_add_one_pow hb]
    rw [hsum1, hf_swap, hg_swap, hf_mul, hg_mul]
    ring
  linarith

/-- Strict antitonicity of $j \mapsto q_{k,j}$ on $[1, \lfloor (k + 1) / 2 \rfloor]$ for
$k \ge 2$. -/
theorem strictAntiOn_qCoeff {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (qCoeff k) (Set.Icc 1 ((k + 1) / 2)) := by
  intro i hi j hj hij
  rw [Set.mem_Icc] at hi hj
  simp only [qCoeff_def]
  have hden : 0 < (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  refine div_lt_div_of_pos_right ?_ hden
  have h2j_le : 2 * j ≤ k + 1 := by omega
  have hcross := zeta_prod_cross_lt (a := 2 * i) (b := 2 * k + 2 - 2 * j) (δ := 2 * (j - i))
    (by omega) (by omega) (by omega)
  have haδ : 2 * i + 2 * (j - i) = 2 * j := by omega
  have hbδ : 2 * k + 2 - 2 * j + 2 * (j - i) = 2 * k + 2 - 2 * i := by omega
  rwa [haδ, hbδ] at hcross

/-- Strict monotonicity comparison $q_{k,j} < q_{k,i}$ for
$1 \le i < j \le \lfloor (k + 1) / 2 \rfloor$. -/
theorem qCoeff_lt_of_lt {k i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ (k + 1) / 2) :
    qCoeff k j < qCoeff k i :=
  strictAntiOn_qCoeff (by omega) ⟨hi, by omega⟩ ⟨by omega, hj⟩ hij

/-- Maximality of $q_{k,1}$: for $k \ge 1$ and $1 \le j \le k$, $q_{k,j} \le q_{k,1}$. -/
theorem qCoeff_le_qCoeff_one {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    qCoeff k j ≤ qCoeff k 1 := by
  by_cases hk1 : k = 1
  · subst hk1
    have hj_eq : j = 1 := by omega
    rw [hj_eq]
  · have hk2 : 2 ≤ k := by omega
    rcases le_or_gt j ((k + 1) / 2) with hle | hgt
    · rcases eq_or_lt_of_le hj1 with rfl | h1j
      · exact le_rfl
      · exact (qCoeff_lt_of_lt (by omega) h1j hle).le
    · rw [← qCoeff_symm (by omega : j ≤ k + 1)]
      have hsymm_le : k + 1 - j ≤ (k + 1) / 2 := by omega
      have hsymm_ge : 1 ≤ k + 1 - j := by omega
      rcases eq_or_lt_of_le hsymm_ge with h1 | h1lt
      · rw [← h1]
      · exact (qCoeff_lt_of_lt (by omega) h1lt hsymm_le).le

end QCoeffMonotonicity

/-! ### Power Convexity and `epsCoeff` Bounds -/

section PowerConvexityAndEpsCoeff

/-- Secant upper bound $(1 + x)^\ell \le 1 + \frac{(1 + b)^\ell - 1}{b} x$ for $0 \le x \le b$,
$b > 0$, and $\ell \ge 1$. -/
theorem one_add_pow_le_one_add_mul {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x ≤ b)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 + x) ^ ℓ ≤ 1 + ((1 + b) ^ ℓ - 1) / b * x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hx_geom : (1 + x) ^ (m + 1) - 1 = x * ∑ i ∈ range (m + 1), (1 + x) ^ i := by
    have hg := geom_sum_mul (1 + x) (m + 1)
    linarith
  have hb_geom : (1 + b) ^ (m + 1) - 1 = b * ∑ i ∈ range (m + 1), (1 + b) ^ i := by
    have hg := geom_sum_mul (1 + b) (m + 1)
    linarith
  have hdiv_eq : ((1 + b) ^ (m + 1) - 1) / b = ∑ i ∈ range (m + 1), (1 + b) ^ i := by
    rw [hb_geom, mul_div_cancel_left₀ _ hb.ne']
  have hsum_le : ∑ i ∈ range (m + 1), (1 + x) ^ i ≤ ∑ i ∈ range (m + 1), (1 + b) ^ i :=
    sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by linarith) (by linarith) i
  have hmul : x * ∑ i ∈ range (m + 1), (1 + x) ^ i ≤ x * (((1 + b) ^ (m + 1) - 1) / b) := by
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_left hsum_le hx0
  linarith

/-- Error majorant $\varepsilon_{k,j}$ in the upper estimate $q_{k,j} < 1 + \varepsilon_{k,j}$:
$\varepsilon_{k,j} = \frac{2j + 1}{2j - 1} 4^{-j} +
\frac{2k + 3 - 2j}{2k + 1 - 2j} 4^{-(k + 1 - j)} +
\frac{(2j + 1)(2k + 3 - 2j)}{(2j - 1)(2k + 1 - 2j)} 4^{-(k + 1)}$. -/
noncomputable def epsCoeff (k j : ℕ) : ℝ :=
  ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j +
    ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
      (1 / 4 : ℝ) ^ (k + 1 - j) +
    (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
      ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2507_12080.epsCoeff`. -/
lemma epsCoeff_def (k j : ℕ) :
    epsCoeff k j =
      ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j +
        ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
          (1 / 4 : ℝ) ^ (k + 1 - j) +
        (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
          ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1) := rfl

/-- Reflection symmetry $\varepsilon_{k, k + 1 - j} = \varepsilon_{k, j}$ for $j \le k + 1$. -/
theorem epsCoeff_symm {k j : ℕ} (hj : j ≤ k + 1) :
    epsCoeff k (k + 1 - j) = epsCoeff k j := by
  simp only [epsCoeff_def]
  have hj_real : (j : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hj
  have hcast : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
  have hexp : k + 1 - (k + 1 - j) = j := by omega
  rw [hcast, hexp]
  have h1 : 2 * ((k : ℝ) + 1 - (j : ℝ)) + 1 = 2 * (k : ℝ) + 3 - 2 * (j : ℝ) := by ring
  have h2 : 2 * ((k : ℝ) + 1 - (j : ℝ)) - 1 = 2 * (k : ℝ) + 1 - 2 * (j : ℝ) := by ring
  have h3 : 2 * (k : ℝ) + 3 - 2 * ((k : ℝ) + 1 - (j : ℝ)) = 2 * (j : ℝ) + 1 := by ring
  have h4 : 2 * (k : ℝ) + 1 - 2 * ((k : ℝ) + 1 - (j : ℝ)) = 2 * (j : ℝ) - 1 := by ring
  rw [h1, h2, h3, h4, mul_comm (2 * (k : ℝ) + 3 - 2 * (j : ℝ)),
    mul_comm (2 * (k : ℝ) + 1 - 2 * (j : ℝ))]
  ring

/-- Nonnegativity $0 \le \varepsilon_{k,j}$ for $1 \le j \le k$. -/
theorem epsCoeff_nonneg {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) : 0 ≤ epsCoeff k j := by
  rw [epsCoeff_def]
  have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk_real : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have ha : 0 < 2 * (j : ℝ) - 1 := by linarith
  have hb : 0 < 2 * (k : ℝ) + 1 - 2 * (j : ℝ) := by linarith
  have hc : 0 < 2 * (k : ℝ) + 3 - 2 * (j : ℝ) := by linarith
  positivity

/-- Maximum bound $\varepsilon_{k,j} \le \varepsilon_{k,2}$ for $k \ge 3$ and
$2 \le j \le k - 1$. -/
theorem epsCoeff_le_epsCoeff_two {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
    epsCoeff k j ≤ epsCoeff k 2 := by
  by_cases hj_two : j = 2
  · rw [hj_two]
  · by_cases hj_last : j = k - 1
    · rw [hj_last, ← epsCoeff_symm (by omega : k - 1 ≤ k + 1)]
      have hsub : k + 1 - (k - 1) = 2 := by omega
      rw [hsub]
    · have hj3 : 3 ≤ j := by omega
      have hkj3 : 3 ≤ k + 1 - j := by omega
      have hk5 : 5 ≤ k := by omega
      have h_low : 5 / 48 < epsCoeff k 2 := by
        rw [epsCoeff_def]
        have hk_real : (5 : ℝ) ≤ k := by exact_mod_cast hk5
        have hterm1 : ((2 * ((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ) - 1)) * (1 / 4 : ℝ) ^ 2 =
            5 / 48 := by norm_num
        have hnum2 : 0 < 2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ) := by norm_num; linarith
        have hden2 : 0 < 2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ) := by norm_num; linarith
        have hpos2 : 0 < ((2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ)) /
            (2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ))) * (1 / 4 : ℝ) ^ (k + 1 - 2) := by
          positivity
        have hpos3 : 0 < (((2 * ((2 : ℕ) : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ))) /
            ((2 * ((2 : ℕ) : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ)))) *
            (1 / 4 : ℝ) ^ (k + 1) := by
          have hden1 : 0 < 2 * ((2 : ℕ) : ℝ) - 1 := by norm_num
          positivity
        linarith
      have hj_real : (3 : ℝ) ≤ j := by exact_mod_cast hj3
      have hkj_real : (3 : ℝ) ≤ ((k + 1 - j : ℕ) : ℝ) := by exact_mod_cast hkj3
      have hkj_cast : (k : ℝ) + 1 - (j : ℝ) = ((k + 1 - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hratio1 : (2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1) ≤ 7 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hratio2 : (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) ≤ 7 / 5 := by
        have h1 : 2 * (k : ℝ) + 3 - 2 * (j : ℝ) = 2 * ((k : ℝ) + 1 - (j : ℝ)) + 1 := by ring
        have h2 : 2 * (k : ℝ) + 1 - 2 * (j : ℝ) = 2 * ((k : ℝ) + 1 - (j : ℝ)) - 1 := by ring
        rw [h1, h2, hkj_cast, div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hpow1 : (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hj3
      have hpow2 : (1 / 4 : ℝ) ^ (k + 1 - j) ≤ (1 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hkj3
      have hpow3 : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have ht1 : ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j ≤
          (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ 3 :=
        mul_le_mul hratio1 hpow1 (by positivity) (by norm_num)
      have ht2 : ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
          (1 / 4 : ℝ) ^ (k + 1 - j) ≤ (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ 3 :=
        mul_le_mul hratio2 hpow2 (by positivity) (by norm_num)
      have ht3 : (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
          ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1) ≤
          (25 / 9 : ℝ) * (1 / 4 : ℝ) ^ 6 :=
        mul_le_mul (oddRatioProd_le hk hj2 hjk) hpow3 (by positivity) (by norm_num)
      have h_num : (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ 3 + (7 / 5 : ℝ) * (1 / 4 : ℝ) ^ 3 +
          (25 / 9 : ℝ) * (1 / 4 : ℝ) ^ 6 < 5 / 48 := by norm_num
      rw [epsCoeff_def]
      linarith

/-- Numerical bound $\varepsilon_{k,2} \le 306 / 1000$ for every integer $k \ge 3$. -/
theorem epsCoeff_two_le {k : ℕ} (hk : 3 ≤ k) : epsCoeff k 2 ≤ 306 / 1000 := by
  rw [epsCoeff_def]
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hterm1 : ((2 * ((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ) - 1)) * (1 / 4 : ℝ) ^ 2 =
      5 / 48 := by norm_num
  have hratio2 : (2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ)) /
      (2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ)) ≤ 5 / 3 := by
    norm_num
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpow2 : (1 / 4 : ℝ) ^ (k + 1 - 2) ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hterm2 : ((2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ)) /
      (2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ))) * (1 / 4 : ℝ) ^ (k + 1 - 2) ≤
      (5 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 :=
    mul_le_mul hratio2 hpow2 (by positivity) (by norm_num)
  have hpow3 : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have hterm3 : (((2 * ((2 : ℕ) : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * ((2 : ℕ) : ℝ))) /
      ((2 * ((2 : ℕ) : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * ((2 : ℕ) : ℝ)))) *
      (1 / 4 : ℝ) ^ (k + 1) ≤ (25 / 9 : ℝ) * (1 / 4 : ℝ) ^ 4 :=
    mul_le_mul (oddRatioProd_le hk (j := 2) (by omega) (by omega)) hpow3
      (by positivity) (by norm_num)
  have hnum : (5 / 48 : ℝ) + (5 / 3 : ℝ) * (1 / 4 : ℝ) ^ 2 +
      (25 / 9 : ℝ) * (1 / 4 : ℝ) ^ 4 ≤ 306 / 1000 := by norm_num
  linarith

/-- Linearized power upper bound
$(1 + \varepsilon_{k,j})^\ell \le 1 + \frac{1.306^\ell - 1}{0.306} \varepsilon_{k,j}$ for
$k \ge 3$, $2 \le j \le k - 1$, and $\ell \ge 1$. -/
theorem one_add_epsCoeff_pow_le {k j ℓ : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1)
    (hℓ : 1 ≤ ℓ) :
    (1 + epsCoeff k j) ^ ℓ ≤
      1 + (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * epsCoeff k j := by
  have hbase := one_add_pow_le_one_add_mul (b := 306 / 1000) (x := epsCoeff k j) (by norm_num)
    (epsCoeff_nonneg (by omega) (by omega))
    ((epsCoeff_le_epsCoeff_two hk hj2 hjk).trans (epsCoeff_two_le hk)) hℓ
  norm_num at hbase ⊢
  exact hbase

/-- Strict majorant $q_{k,j} < 1 + \varepsilon_{k,j}$ for $k \ge 1$ and $1 \le j \le k$. -/
theorem qCoeff_lt_one_add_epsCoeff {k j : ℕ} (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    qCoeff k j < 1 + epsCoeff k j := by
  rw [qCoeff_def, epsCoeff_def]
  have hden : 1 < (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re :=
    one_lt_riemannZeta_nat_re (by omega)
  have hz1_pos : 0 < (riemannZeta ((2 * j : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  have hz2_pos : 0 < (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
    Harmonic.riemannZeta_nat_re_pos (by omega)
  have hdiv_lt : (riemannZeta ((2 * j : ℕ) : ℂ)).re *
      (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re /
      (riemannZeta ((2 * k + 2 : ℕ) : ℂ)).re <
      (riemannZeta ((2 * j : ℕ) : ℂ)).re *
        (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re :=
    div_lt_self (mul_pos hz1_pos hz2_pos) hden
  have hA := riemannZeta_re_lt_one_add_mul_two_inv_pow (n := 2 * j) (by omega)
  have hB := riemannZeta_re_lt_one_add_mul_two_inv_pow (n := 2 * k + 2 - 2 * j) (by omega)
  have hcast1 : (((2 * j : ℕ) : ℝ) + 1) / (((2 * j : ℕ) : ℝ) - 1) =
      (2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1) := by push_cast; ring
  have hcast2 : (((2 * k + 2 - 2 * j : ℕ) : ℝ) + 1) /
      (((2 * k + 2 - 2 * j : ℕ) : ℝ) - 1) =
      (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) := by
    have hsub : 2 * j ≤ 2 * k + 2 := by omega
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  have hpow1 : (1 / 2 : ℝ) ^ (2 * j) = (1 / 4 : ℝ) ^ j := by
    rw [pow_mul]; norm_num
  have hpow2 : (1 / 2 : ℝ) ^ (2 * k + 2 - 2 * j) = (1 / 4 : ℝ) ^ (k + 1 - j) := by
    have hexp : 2 * k + 2 - 2 * j = 2 * (k + 1 - j) := by omega
    rw [hexp, pow_mul]; norm_num
  rw [hcast1, hpow1] at hA
  rw [hcast2, hpow2] at hB
  have hA_pos : 0 < 1 + ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j := by
    have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hden1 : 0 < 2 * (j : ℝ) - 1 := by linarith
    positivity
  have hmul : (riemannZeta ((2 * j : ℕ) : ℂ)).re *
      (riemannZeta ((2 * k + 2 - 2 * j : ℕ) : ℂ)).re <
      (1 + ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j) *
        (1 + ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
          (1 / 4 : ℝ) ^ (k + 1 - j)) :=
    mul_lt_mul' hA.le hB hz2_pos.le hA_pos
  have hexp_sum : (1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k + 1 - j) = (1 / 4 : ℝ) ^ (k + 1) := by
    rw [← pow_add, show j + (k + 1 - j) = k + 1 by omega]
  have hid : (1 + ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j) *
      (1 + ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
        (1 / 4 : ℝ) ^ (k + 1 - j)) =
      1 + (((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j +
        ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
          (1 / 4 : ℝ) ^ (k + 1 - j) +
        (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
          ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) *
          (1 / 4 : ℝ) ^ (k + 1)) := by
    calc (1 + ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j) *
          (1 + ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
            (1 / 4 : ℝ) ^ (k + 1 - j))
        = 1 + ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j +
            ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
              (1 / 4 : ℝ) ^ (k + 1 - j) +
            (((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) *
              ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) *
              ((1 / 4 : ℝ) ^ j * (1 / 4 : ℝ) ^ (k + 1 - j)) := by ring
      _ = _ := by rw [hexp_sum, div_mul_div_comm]; ring
  linarith

end PowerConvexityAndEpsCoeff

/-! ### $\log 3$ Series, Error Sum Bound, and Unit-Circle Margin Inequalities -/

section NumericalAndUnitCircleBounds

private noncomputable def logThreeTailTerm (j : ℕ) : ℝ :=
  (1 / (2 * ((j + 2 : ℕ) : ℝ) - 1)) * (1 / 4 : ℝ) ^ (j + 2)

private lemma hasSum_logThreeTailTerm :
    HasSum logThreeTailTerm ((Real.log 3 - 1) / 4) := by
  have hbase := Real.hasSum_log_sub_log_of_abs_lt_one (x := (1 / 2 : ℝ)) (by norm_num)
  have hlog : Real.log (1 + 1 / 2 : ℝ) - Real.log (1 - 1 / 2 : ℝ) = Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hterm : (fun k : ℕ ↦ (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * k + 1)) =
      fun k : ℕ ↦ (1 / (2 * (k : ℝ) + 1)) * (1 / 4 : ℝ) ^ k := by
    ext k
    rw [pow_succ, pow_mul]
    norm_num
    ring
  rw [hlog, hterm] at hbase
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ (1 / (2 * (k : ℝ) + 1)) * (1 / 4 : ℝ) ^ k)
    1).mpr hbase
  have hhead : ∑ i ∈ range 1, (1 / (2 * (i : ℝ) + 1)) * (1 / 4 : ℝ) ^ i = 1 := by norm_num
  have heq : (fun j : ℕ ↦ (1 / (2 * (((j + 1 : ℕ) : ℝ)) + 1)) * (1 / 4 : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ 4 * logThreeTailTerm j := by
    ext j
    dsimp only [logThreeTailTerm]
    have hden : 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * ((j + 2 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    rw [hden, show j + 2 = (j + 1) + 1 by omega, pow_succ]
    ring
  rw [hhead, heq] at hshift
  have hdiv := hshift.div_const 4
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hdiv

/-- Exact series representation
$1 + 4 \sum_{j=0}^\infty \frac{1}{2(j + 2) - 1} 4^{-(j + 2)} = \log 3$. -/
theorem one_add_four_mul_tsum_eq_log_three :
    1 + 4 * ∑' j : ℕ, (1 / (2 * ((j + 2 : ℕ) : ℝ) - 1)) * (1 / 4 : ℝ) ^ (j + 2) =
      Real.log 3 := by
  have hts : (∑' j : ℕ, logThreeTailTerm j) = (Real.log 3 - 1) / 4 :=
    hasSum_logThreeTailTerm.tsum_eq
  change 1 + 4 * ∑' j : ℕ, logThreeTailTerm j = Real.log 3
  rw [hts]
  ring

private lemma log_three_lt_tight : Real.log 3 < 109865 / 100000 := by
  have hsum := hasSum_logThreeTailTerm.summable
  have hsplit := (hsum.sum_add_tsum_nat_add 5).symm
  rw [hasSum_logThreeTailTerm.tsum_eq] at hsplit
  have htail_le :
      ∑' j : ℕ, logThreeTailTerm (j + 5) ≤ (1 / 13 : ℝ) * ((1 / 4 : ℝ) ^ 7 * (4 / 3)) := by
    have hgeom : HasSum (fun j : ℕ ↦ (1 / 13 : ℝ) * (1 / 4 : ℝ) ^ (j + 7))
        ((1 / 13 : ℝ) * ((1 / 4 : ℝ) ^ 7 * (4 / 3))) := by
      have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left ((1 / 13 : ℝ) * (1 / 4 : ℝ) ^ 7)
      have heq : (fun j : ℕ ↦ (1 / 13 : ℝ) * (1 / 4 : ℝ) ^ 7 * (1 / 4 : ℝ) ^ j) =
          fun j : ℕ ↦ (1 / 13 : ℝ) * (1 / 4 : ℝ) ^ (j + 7) := by
        ext j; rw [mul_assoc, ← pow_add, add_comm 7 j]
      have hval : (1 / 13 : ℝ) * (1 / 4 : ℝ) ^ 7 * (1 - 1 / 4 : ℝ)⁻¹ =
          (1 / 13 : ℝ) * ((1 / 4 : ℝ) ^ 7 * (4 / 3)) := by norm_num
      rwa [heq, hval] at hg
    refine ((summable_nat_add_iff 5).mpr hsum).tsum_le_tsum (fun j ↦ ?_) hgeom.summable |>.trans_eq
      hgeom.tsum_eq
    dsimp only [logThreeTailTerm]
    have hexp : j + 5 + 2 = j + 7 := by omega
    rw [hexp]
    refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) ?_) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpart_lt : 1 + 4 * ((∑ j ∈ range 5, logThreeTailTerm j) +
      (1 / 13 : ℝ) * ((1 / 4 : ℝ) ^ 7 * (4 / 3))) < 109865 / 100000 := by
    dsimp only [logThreeTailTerm]
    norm_num [sum_range_succ]
  linarith

/-- Certified rational upper bound $\log 3 < 10987 / 10000$. -/
theorem log_three_lt : Real.log 3 < 10987 / 10000 :=
  lt_trans log_three_lt_tight (by norm_num)

private lemma nat_sub_two_mul_four_pow_le {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) - 2) * (1 / 4 : ℝ) ^ (k + 1) ≤ 1 / 256 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm_real : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep : ((m + 1 : ℕ) : ℝ) - 2 ≤ 4 * ((m : ℝ) - 2) := by push_cast; linarith
    calc (((m + 1 : ℕ) : ℝ) - 2) * (1 / 4 : ℝ) ^ (m + 1 + 1)
        = ((((m + 1 : ℕ) : ℝ) - 2) / 4) * (1 / 4 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
      _ ≤ ((m : ℝ) - 2) * (1 / 4 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / 256 := ih

/-- Upper bound $\sum_{j=2}^{k-1} \varepsilon_{k,j} < 2762 / 10000$ for every integer $k \ge 3$. -/
theorem sum_epsCoeff_lt {k : ℕ} (hk : 3 ≤ k) :
    ∑ j ∈ Finset.Ico 2 k, epsCoeff k j < 2762 / 10000 := by
  have hdecomp : ∑ j ∈ Ico 2 k, epsCoeff k j =
      (∑ j ∈ Ico 2 k, ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j) +
      (∑ j ∈ Ico 2 k, ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
        (1 / 4 : ℝ) ^ (k + 1 - j)) +
      (∑ j ∈ Ico 2 k, (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
        ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1)) := by
    simp only [epsCoeff_def, sum_add_distrib]
  have hsymm_sum :
      (∑ j ∈ Ico 2 k, ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) *
        (1 / 4 : ℝ) ^ (k + 1 - j)) =
      ∑ j ∈ Ico 2 k, ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j := by
    refine sum_bij (fun j _ ↦ k + 1 - j)
      (fun j hj ↦ by rw [mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ by rw [mem_Ico] at hj; exact ⟨k + 1 - j, mem_Ico.mpr (by omega), by omega⟩)
      fun j hj ↦ ?_
    rw [mem_Ico] at hj
    have hcast : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    congr 1
    ring_nf
  have hsplit1 :
      (∑ j ∈ Ico 2 k, ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j) =
      (∑ j ∈ Ico 2 k, (1 / 4 : ℝ) ^ j) +
      2 * ∑ j ∈ Ico 2 k, (1 / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_Ico] at hj
    have hj_real : (2 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hden : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hgeom_sum : ∑ j ∈ Ico 2 k, (1 / 4 : ℝ) ^ j =
      ∑ m ∈ range (k - 2), (1 / 4 : ℝ) ^ (m + 2) := by
    refine sum_bij (fun j _ ↦ j - 2)
      (fun j hj ↦ by rw [mem_Ico] at hj; rw [mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
      (fun m hm ↦ by rw [mem_range] at hm; exact ⟨m + 2, mem_Ico.mpr (by omega), by omega⟩)
      fun j hj ↦ by rw [mem_Ico] at hj; congr 1; omega
  have hgeom_has : HasSum (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 2)) (1 / 12) := by
    have hg := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((1 / 4 : ℝ) ^ 2)
    have heq : (fun m : ℕ ↦ (1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ m) =
        fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 2) := by
      ext m; rw [← pow_add, add_comm 2 m]
    have hval : (1 / 4 : ℝ) ^ 2 * (1 - 1 / 4 : ℝ)⁻¹ = 1 / 12 := by norm_num
    rwa [heq, hval] at hg
  have hgeom_lt : ∑ j ∈ Ico 2 k, (1 / 4 : ℝ) ^ j < 1 / 12 := by
    rw [hgeom_sum, ← hgeom_has.tsum_eq, ← hgeom_has.summable.sum_add_tsum_nat_add (k - 2)]
    have htail_pos : 0 < ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + (k - 2) + 2) := by
      have hsub := ((summable_nat_add_iff (k - 2)).mpr hgeom_has.summable)
      have h0 : (0 : ℝ) < (1 / 4 : ℝ) ^ (0 + (k - 2) + 2) := by positivity
      exact lt_of_lt_of_le h0 (hsub.le_tsum 0 fun _ _ ↦ by positivity)
    linarith
  have hlog_sum : ∑ j ∈ Ico 2 k, (1 / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j =
      ∑ m ∈ range (k - 2), logThreeTailTerm m := by
    refine sum_bij (fun j _ ↦ j - 2)
      (fun j hj ↦ by rw [mem_Ico] at hj; rw [mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_Ico] at hj₁ hj₂; omega)
      (fun m hm ↦ by rw [mem_range] at hm; exact ⟨m + 2, mem_Ico.mpr (by omega), by omega⟩)
      fun j hj ↦ by
        rw [mem_Ico] at hj
        dsimp only [logThreeTailTerm]
        have heq : j - 2 + 2 = j := by omega
        rw [heq]
  have hlog_le : 4 * ∑ j ∈ Ico 2 k, (1 / (2 * (j : ℝ) - 1)) * (1 / 4 : ℝ) ^ j ≤ Real.log 3 - 1 := by
    rw [hlog_sum]
    have hsum_le : ∑ m ∈ range (k - 2), logThreeTailTerm m ≤ ∑' m : ℕ, logThreeTailTerm m :=
      hasSum_logThreeTailTerm.summable.sum_le_tsum (range (k - 2)) fun m _ ↦ by
        dsimp only [logThreeTailTerm]
        have hpos : (0 : ℝ) < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
        positivity
    rw [hasSum_logThreeTailTerm.tsum_eq] at hsum_le
    linarith
  have hsum3_le :
      ∑ j ∈ Ico 2 k, (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
        ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1) ≤
      25 / 2304 := by
    have hterm_le : ∑ j ∈ Ico 2 k, (((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) /
        ((2 * (j : ℝ) - 1) * (2 * (k : ℝ) + 1 - 2 * (j : ℝ)))) * (1 / 4 : ℝ) ^ (k + 1) ≤
        ∑ _j ∈ Ico 2 k, (25 / 9 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
      refine sum_le_sum fun j hj ↦ ?_
      rw [mem_Ico] at hj
      exact mul_le_mul_of_nonneg_right (oddRatioProd_le hk hj.1 (by omega)) (by positivity)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
      at hterm_le
    have hbound := mul_le_mul_of_nonneg_left (nat_sub_two_mul_four_pow_le hk)
      (by norm_num : (0 : ℝ) ≤ 25 / 9)
    linarith
  have hlog3 := log_three_lt_tight
  linarith

/-- Certified rational lower bound $1.644934 < \mathrm{Re}\,\zeta(2)$. -/
theorem riemannZeta_two_re_gt_rat : (1644934 : ℝ) / 10 ^ 6 < (riemannZeta 2).re :=
  lt_trans (by norm_num) Harmonic.riemannZeta_two_re_gt_d20

/-- Exponential dominance $(7 / 4)^\ell < (2\,\mathrm{Re}\,\zeta(2))^{\ell - 1}$ for every
integer $\ell \ge 2$. -/
theorem seven_fourths_pow_lt_two_mul_zeta_two_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (7 / 4 : ℝ) ^ ℓ < (2 * (riemannZeta 2).re) ^ (ℓ - 1) := by
  have hz2 := riemannZeta_two_re_gt_rat
  have hbase : (7 / 4 : ℝ) ^ 2 < 2 * (riemannZeta 2).re := by norm_num at hz2 ⊢; linarith
  have hmono : (7 / 4 : ℝ) ^ (ℓ - 2) ≤ (2 * (riemannZeta 2).re) ^ (ℓ - 2) :=
    pow_le_pow_left₀ (by norm_num) (by linarith) (ℓ - 2)
  have hsplit1 : (7 / 4 : ℝ) ^ ℓ = (7 / 4 : ℝ) ^ 2 * (7 / 4 : ℝ) ^ (ℓ - 2) := by
    rw [← pow_add, show 2 + (ℓ - 2) = ℓ by omega]
  have hsplit2 : (2 * (riemannZeta 2).re) ^ (ℓ - 1) =
      (2 * (riemannZeta 2).re) * (2 * (riemannZeta 2).re) ^ (ℓ - 2) := by
    conv_lhs => rw [show ℓ - 1 = 1 + (ℓ - 2) by omega, pow_add, pow_one]
  rw [hsplit1, hsplit2]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hbase (by positivity))
    (mul_le_mul_of_nonneg_left hmono (by linarith))

/-- Unit-circle approximation margin inequality:
$2^\ell \frac{1.306^\ell - 1}{0.306} \cdot 0.2762 < 2 (2 q_{k,1})^\ell - 2^\ell - 2$ for every
$k \ge 3$ and $\ell \ge 1$. -/
theorem unitCircle_margin_gt {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) :
    (2 : ℝ) ^ ℓ * (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000) <
      2 * (2 * qCoeff k 1) ^ ℓ - (2 : ℝ) ^ ℓ - 2 := by
  have hlhs_eq :
      (2 : ℝ) ^ ℓ * (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000) =
      (2762 / 3060 : ℝ) * ((2612 / 1000 : ℝ) ^ ℓ - (2 : ℝ) ^ ℓ) := by
    have hpow : (2 : ℝ) ^ ℓ * (1306 / 1000 : ℝ) ^ ℓ = (2612 / 1000 : ℝ) ^ ℓ := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ ℓ * (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000)
        = (2762 / 3060 : ℝ) * ((2 : ℝ) ^ ℓ * (1306 / 1000 : ℝ) ^ ℓ - (2 : ℝ) ^ ℓ) := by ring
      _ = _ := by rw [hpow]
  have hdiff_pos : (0 : ℝ) < (2612 / 1000 : ℝ) ^ ℓ - (2 : ℝ) ^ ℓ := by
    have hpow := pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < 2612 / 1000) (by norm_num)
      (by omega : ℓ ≠ 0)
    linarith
  have hlhs_lt : (2762 / 3060 : ℝ) * ((2612 / 1000 : ℝ) ^ ℓ - (2 : ℝ) ^ ℓ) <
      (2612 / 1000 : ℝ) ^ ℓ - (2 : ℝ) ^ ℓ := by
    nlinarith
  have hq1 : (1644934 : ℝ) / 10 ^ 6 < qCoeff k 1 :=
    lt_trans riemannZeta_two_re_gt_rat (riemannZeta_two_re_lt_qCoeff_one (by omega))
  have h2q1 : (328 / 100 : ℝ) < 2 * qCoeff k 1 := by linarith
  have hpow_a : (2612 / 1000 : ℝ) ^ ℓ < (2 * qCoeff k 1) ^ ℓ :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega : ℓ ≠ 0)
  have hpow_b : (2 : ℝ) < (2 * qCoeff k 1) ^ ℓ := by
    have h2_le : (2 : ℝ) ≤ (2 * qCoeff k 1) ^ 1 := by rw [pow_one]; linarith
    have hpow_mono : (2 * qCoeff k 1) ^ 1 ≤ (2 * qCoeff k 1) ^ ℓ :=
      pow_le_pow_right₀ (by linarith) hℓ
    linarith
  linarith

end NumericalAndUnitCircleBounds

end Papers.arxiv_2507_12080
