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

public import Papers.arxiv_2507_12080.PolynomialDefs
public import Papers.arxiv_2507_12080.ZetaBounds

/-!
# Trigonometric Approximation Polynomial and Unit-Circle Remainder Bound

This module formalizes the trigonometric approximation polynomial `A_{k,\ell}`, the remainder
polynomial `\Delta_{k,\ell} = M_{k,\ell} - A_{k,\ell}`, the unit-circle remainder bound
(Proposition 4.1), and the associated real-valued unit-circle functions `F_{k,\ell}` and
`f_{k,\ell}` with their uniform approximation bound.

## Main declarations

* `Papers.arxiv_2507_12080.trigApproxPoly`: the approximation polynomial `A_{k,\ell}` over `ℝ[X]`.
* `Papers.arxiv_2507_12080.diffPoly`: the difference polynomial
  `\Delta_{k,\ell} = M_{k,\ell} - A_{k,\ell}`.
* `Papers.arxiv_2507_12080.norm_aeval_diffPoly_lt`: strict unit-circle norm bound on
  `\Delta_{k,\ell}(z)` for `k \ge 3` and `\ell \ge 1` (Proposition 4.1).
* `Papers.arxiv_2507_12080.circleEvalF`, `Papers.arxiv_2507_12080.circleApproxF`: the
  real-valued unit-circle functions `F_{k,\ell}(\theta)` and `f_{k,\ell}(\theta)` with
  continuity, `2\pi`-periodicity, vanishing equivalence, and uniform approximation bound.

## Source correspondence

* `On_Maji-Sarkar_conjecture.tex` (`arXiv:2507.12080v1`):
  * Section 4 (lines 738–750, `A_{k,\ell}`): `Papers.arxiv_2507_12080.trigApproxPoly`,
    `Papers.arxiv_2507_12080.trigApproxPoly_def`,
    `Papers.arxiv_2507_12080.pow_mul_aeval_inv_trigApproxPoly`
  * `\label{eq:def of Delta}` (lines 752–762, `\Delta_{k,\ell}`):
    `Papers.arxiv_2507_12080.diffPoly`, `Papers.arxiv_2507_12080.diffPoly_def`,
    `Papers.arxiv_2507_12080.monicEvenCounterpart_sub_trigApproxPoly`,
    `Papers.arxiv_2507_12080.diffPoly_eq_sum`
  * Proposition `\label{delta-upper-bound-prop}` (lines 765–850):
    `Papers.arxiv_2507_12080.norm_aeval_diffPoly_lt`
  * Section 4 (lines 853–873, `F_{k,\ell}`, `f_{k,\ell}`, and `\eqref{eqn-diff-F-f-bound}`):
    `Papers.arxiv_2507_12080.circleEvalF`, `Papers.arxiv_2507_12080.circleEvalF_def`,
    `Papers.arxiv_2507_12080.circleEvalF_im_eq_zero`,
    `Papers.arxiv_2507_12080.ofReal_circleEvalF`,
    `Papers.arxiv_2507_12080.continuous_circleEvalF`,
    `Papers.arxiv_2507_12080.circleEvalF_eq_zero_iff`,
    `Papers.arxiv_2507_12080.circleEvalF_add_two_pi`,
    `Papers.arxiv_2507_12080.circleApproxF`, `Papers.arxiv_2507_12080.circleApproxF_def`,
    `Papers.arxiv_2507_12080.circleApproxF_im_eq_zero`,
    `Papers.arxiv_2507_12080.ofReal_circleApproxF`,
    `Papers.arxiv_2507_12080.continuous_circleApproxF`,
    `Papers.arxiv_2507_12080.abs_circleEvalF_sub_circleApproxF_lt`
-/

@[expose] public section

namespace Papers.arxiv_2507_12080

open Polynomial Finset
open scoped BigOperators

section ApproximationPoly

/-- The trigonometric approximation polynomial `A_{k,\ell}(z)` over `ℝ[X]`, matching the
leading, constant, `z^{2k}`, and `z^2` terms of `M_{k,\ell}(z)` and replacing `q_{k,j}^\ell` by
`1` for `2 \le j \le k - 1`. -/
noncomputable def trigApproxPoly (k ℓ : ℕ) : ℝ[X] :=
  X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
    C ((2 * qCoeff k 1) ^ ℓ) * (X ^ (2 * k) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * X ^ 2) -
    C ((2 : ℝ) ^ ℓ) *
      ∑ j ∈ Finset.Ico 2 k, C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) * X ^ (2 * j)

/-- Definitional expansion of `Papers.arxiv_2507_12080.trigApproxPoly`. -/
theorem trigApproxPoly_def (k ℓ : ℕ) :
    trigApproxPoly k ℓ =
      X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        C ((2 * qCoeff k 1) ^ ℓ) * (X ^ (2 * k) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * X ^ 2) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Ico 2 k, C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) * X ^ (2 * j) :=
  rfl

/-- The difference polynomial `\Delta_{k,\ell}(z) = M_{k,\ell}(z) - A_{k,\ell}(z)`. -/
noncomputable def diffPoly (k ℓ : ℕ) : ℝ[X] :=
  monicEvenCounterpart k ℓ - trigApproxPoly k ℓ

/-- Definitional expansion of `Papers.arxiv_2507_12080.diffPoly`. -/
theorem diffPoly_def (k ℓ : ℕ) :
    diffPoly k ℓ = monicEvenCounterpart k ℓ - trigApproxPoly k ℓ :=
  rfl

private lemma monicEvenCounterpart_eq_sum_qCoeff (k ℓ : ℕ) :
    monicEvenCounterpart k ℓ =
      X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Icc 1 k,
            C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * qCoeff k j ^ ℓ) * X ^ (2 * j) := by
  simpa only [← qCoeff_def] using monicEvenCounterpart_eq_sum_zeta k ℓ

/-- Expansion of `monicEvenCounterpart k ℓ - trigApproxPoly k ℓ` as a sum over `2 \le j < k` for
`2 \le k`. -/
theorem monicEvenCounterpart_sub_trigApproxPoly {k ℓ : ℕ} (hk : 2 ≤ k) :
    monicEvenCounterpart k ℓ - trigApproxPoly k ℓ =
      -C ((2 : ℝ) ^ ℓ) *
        ∑ j ∈ Finset.Ico 2 k,
          C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j ^ ℓ - 1)) * X ^ (2 * j) := by
  rw [monicEvenCounterpart_eq_sum_qCoeff, trigApproxPoly_def]
  set f : ℕ → ℝ[X] := fun j ↦
    C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * qCoeff k j ^ ℓ) * X ^ (2 * j)
  have hIcc : ∑ j ∈ Finset.Icc 1 k, f j = f 1 + (∑ j ∈ Finset.Ico 2 k, f j + f k) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), show (1 : ℕ) + 1 = 2 from rfl,
      Finset.sum_Ico_succ_top hk]
  have hf1 : C ((2 : ℝ) ^ ℓ) * f 1 =
      C ((2 * qCoeff k 1) ^ ℓ) * (C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * X ^ 2) := by
    simp only [f, mul_one, ← mul_assoc, ← C_mul, mul_pow]
    congr 2; ring
  have hfk : C ((2 : ℝ) ^ ℓ) * f k = C ((2 * qCoeff k 1) ^ ℓ) * X ^ (2 * k) := by
    have hqsym : qCoeff k k = qCoeff k 1 := by
      simpa [show k + 1 - 1 = k by omega] using qCoeff_symm (k := k) (j := 1) (by omega)
    have hsign : (-1 : ℝ) ^ ((ℓ + 1) * (k + k)) = 1 := by
      rw [show (ℓ + 1) * (k + k) = 2 * ((ℓ + 1) * k) by ring, pow_mul, neg_one_sq, one_pow]
    simp only [f, hqsym, hsign, one_mul, ← mul_assoc, ← C_mul, mul_pow]
  rw [hIcc, mul_add (C ((2 : ℝ) ^ ℓ)), mul_add (C ((2 : ℝ) ^ ℓ)), hf1, hfk]
  have hsum :
      C ((2 : ℝ) ^ ℓ) * ∑ j ∈ Finset.Ico 2 k, C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) * X ^ (2 * j) -
        C ((2 : ℝ) ^ ℓ) * ∑ j ∈ Finset.Ico 2 k, f j =
      -C ((2 : ℝ) ^ ℓ) *
        ∑ j ∈ Finset.Ico 2 k,
          C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j ^ ℓ - 1)) * X ^ (2 * j) := by
    rw [← mul_sub, neg_mul, ← mul_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, C_mul, mul_sub, C_sub, mul_one]; ring
  calc X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
        (C ((2 * qCoeff k 1) ^ ℓ) * (C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * X ^ 2) +
          (C ((2 : ℝ) ^ ℓ) * ∑ j ∈ Finset.Ico 2 k, f j +
            C ((2 * qCoeff k 1) ^ ℓ) * X ^ (2 * k))) -
        (X ^ (2 * k + 2) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) -
          C ((2 * qCoeff k 1) ^ ℓ) * (X ^ (2 * k) + C ((-1 : ℝ) ^ ((ℓ + 1) * (k + 1))) * X ^ 2) -
          C ((2 : ℝ) ^ ℓ) * ∑ j ∈ Finset.Ico 2 k, C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) * X ^ (2 * j))
      = C ((2 : ℝ) ^ ℓ) *
          ∑ j ∈ Finset.Ico 2 k, C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j))) * X ^ (2 * j) -
        C ((2 : ℝ) ^ ℓ) * ∑ j ∈ Finset.Ico 2 k, f j := by ring
    _ = _ := hsum

/-- Sum expansion of `diffPoly k ℓ` over `2 \le j < k` for `2 \le k`. -/
theorem diffPoly_eq_sum {k ℓ : ℕ} (hk : 2 ≤ k) :
    diffPoly k ℓ =
      -C ((2 : ℝ) ^ ℓ) *
        ∑ j ∈ Finset.Ico 2 k,
          C ((-1 : ℝ) ^ ((ℓ + 1) * (k + j)) * (qCoeff k j ^ ℓ - 1)) * X ^ (2 * j) := by
  rw [diffPoly_def, monicEvenCounterpart_sub_trigApproxPoly hk]

/-- Functional equation for `trigApproxPoly k ℓ` at nonzero `z : ℂ`:
`z ^ (2 * k + 2) * aeval z⁻¹ (trigApproxPoly k ℓ)` equals
`(-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * aeval z (trigApproxPoly k ℓ)`. -/
theorem pow_mul_aeval_inv_trigApproxPoly (k ℓ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (2 * k + 2) * aeval z⁻¹ (trigApproxPoly k ℓ) =
      (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * aeval z (trigApproxPoly k ℓ) := by
  rw [trigApproxPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_sum, aeval_X, aeval_C,
    Complex.coe_algebraMap, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  set s : ℂ := (-1 : ℂ) ^ ((ℓ + 1) * (k + 1))
  have hs : s * s = 1 := by
    simp only [s, ← pow_add]
    rw [show (ℓ + 1) * (k + 1) + (ℓ + 1) * (k + 1) = 2 * ((ℓ + 1) * (k + 1)) by ring, pow_mul]
    norm_num
  have h1 : z ^ (2 * k + 2) * (z⁻¹ ^ (2 * k + 2) + s) = s * (z ^ (2 * k + 2) + s) := by
    rw [mul_add, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_add, hs]; ring
  have h2 : z ^ (2 * k + 2) * (z⁻¹ ^ (2 * k) + s * z⁻¹ ^ 2) =
      s * (z ^ (2 * k) + s * z ^ 2) := by
    have ha : z ^ (2 * k + 2) * z⁻¹ ^ (2 * k) = z ^ 2 := by
      rw [show 2 * k + 2 = 2 + 2 * k by ring, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hz, one_pow, mul_one]
    have hb : z ^ (2 * k + 2) * (s * z⁻¹ ^ 2) = s * z ^ (2 * k) := by
      calc z ^ (2 * k + 2) * (s * z⁻¹ ^ 2)
          = s * (z ^ (2 * k) * (z * z⁻¹) ^ 2) := by rw [pow_add]; ring
        _ = s * z ^ (2 * k) := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
    calc z ^ (2 * k + 2) * (z⁻¹ ^ (2 * k) + s * z⁻¹ ^ 2)
        = z ^ 2 + s * z ^ (2 * k) := by rw [mul_add, ha, hb]
      _ = (s * s) * z ^ 2 + s * z ^ (2 * k) := by rw [hs, one_mul]
      _ = s * (z ^ (2 * k) + s * z ^ 2) := by ring
  have h3 :
      z ^ (2 * k + 2) * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z⁻¹ ^ (2 * j) =
      s * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z ^ (2 * j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ k + 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact ⟨k + 1 - j, Finset.mem_Ico.mpr (by omega), by omega⟩)
      fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hpow : z ^ (2 * k + 2) * z⁻¹ ^ (2 * j) = z ^ (2 * (k + 1 - j)) := by
      have hexp : 2 * k + 2 = 2 * (k + 1 - j) + 2 * j := by omega
      rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    have hsign : (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) =
        s * (-1 : ℂ) ^ ((ℓ + 1) * (k + (k + 1 - j))) := by
      simp only [s, ← pow_add]
      have hdiff : (ℓ + 1) * (k + 1) + (ℓ + 1) * (k + (k + 1 - j)) =
          (ℓ + 1) * (k + j) + 2 * ((ℓ + 1) * (k + 1 - j)) := by
        zify [show j ≤ k + 1 by omega]; ring
      rw [hdiff, pow_add, pow_mul]; norm_num
    calc z ^ (2 * k + 2) * ((-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z⁻¹ ^ (2 * j))
        = (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * (z ^ (2 * k + 2) * z⁻¹ ^ (2 * j)) := by ring
      _ = s * ((-1 : ℂ) ^ ((ℓ + 1) * (k + (k + 1 - j))) * z ^ (2 * (k + 1 - j))) := by
          rw [hpow, hsign]; ring
  calc z ^ (2 * k + 2) *
        (z⁻¹ ^ (2 * k + 2) + s - ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (z⁻¹ ^ (2 * k) + s * z⁻¹ ^ 2) -
          (2 : ℂ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z⁻¹ ^ (2 * j))
      = z ^ (2 * k + 2) * (z⁻¹ ^ (2 * k + 2) + s) -
          ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (z ^ (2 * k + 2) * (z⁻¹ ^ (2 * k) + s * z⁻¹ ^ 2)) -
          (2 : ℂ) ^ ℓ * (z ^ (2 * k + 2) *
            ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z⁻¹ ^ (2 * j)) := by ring
    _ = s * (z ^ (2 * k + 2) + s - ((2 * (qCoeff k 1 : ℂ)) ^ ℓ : ℂ) * (z ^ (2 * k) + s * z ^ 2) -
          (2 : ℂ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k, (-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * z ^ (2 * j)) := by
        rw [h1, h2, h3]; ring

end ApproximationPoly

section PropositionFourOne

/-- Strict upper bound on `‖aeval z (diffPoly k ℓ)‖` on the unit circle `‖z‖ = 1` for
`k \ge 3` and `\ell \ge 1`:
`‖aeval z (diffPoly k ℓ)‖ < 2^\ell ((1.306^\ell - 1) / 0.306) \cdot 0.2762`. -/
theorem norm_aeval_diffPoly_lt {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (diffPoly k ℓ)‖ <
      (2 : ℝ) ^ ℓ * (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000) := by
  rw [diffPoly_eq_sum (by omega)]
  simp only [map_mul, map_neg, map_sum, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_sub]
  rw [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat]
  have hnorm_le :
      ‖∑ j ∈ Finset.Ico 2 k,
          ((-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * ((qCoeff k j : ℂ) ^ ℓ - 1)) * z ^ (2 * j)‖ ≤
        ∑ j ∈ Finset.Ico 2 k, (qCoeff k j ^ ℓ - 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have hq1 := one_lt_qCoeff (k := k) (j := j) (by omega) (by omega) (by omega)
    have hqℓ : 0 ≤ qCoeff k j ^ ℓ - 1 := sub_nonneg.mpr (one_le_pow₀ hq1.le)
    have hcoe : ((qCoeff k j : ℂ) ^ ℓ - 1) = ((qCoeff k j ^ ℓ - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, one_pow, mul_one, norm_neg, norm_one,
      one_pow, one_mul, hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hqℓ]
  have hne : (Finset.Ico 2 k).Nonempty := ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsum_lt1 :
      ∑ j ∈ Finset.Ico 2 k, (qCoeff k j ^ ℓ - 1) <
        ∑ j ∈ Finset.Ico 2 k, ((1 + epsCoeff k j) ^ ℓ - 1) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hq0 : 0 ≤ qCoeff k j :=
      (one_lt_qCoeff (k := k) (j := j) (by omega) (by omega) (by omega)).le.trans' zero_le_one
    have hlt := qCoeff_lt_one_add_epsCoeff (k := k) (j := j) (by omega) (by omega) (by omega)
    linarith [pow_lt_pow_left₀ hlt hq0 (by omega : ℓ ≠ 0)]
  have hsum_le2 :
      ∑ j ∈ Finset.Ico 2 k, ((1 + epsCoeff k j) ^ ℓ - 1) ≤
        (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * ∑ j ∈ Finset.Ico 2 k, epsCoeff k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    linarith [one_add_epsCoeff_pow_le hk hj.1 (by omega) hℓ]
  have hc_pos : 0 < ((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000) :=
    div_pos (by linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 1306 / 1000) (by omega : ℓ ≠ 0)])
      (by norm_num)
  have hsum_lt3 := mul_lt_mul_of_pos_left (sum_epsCoeff_lt hk) hc_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  calc (2 : ℝ) ^ ℓ *
        ‖∑ j ∈ Finset.Ico 2 k,
            ((-1 : ℂ) ^ ((ℓ + 1) * (k + j)) * ((qCoeff k j : ℂ) ^ ℓ - 1)) * z ^ (2 * j)‖
      ≤ (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k, (qCoeff k j ^ ℓ - 1) :=
        mul_le_mul_of_nonneg_left hnorm_le h2_pos.le
    _ < (2 : ℝ) ^ ℓ * ∑ j ∈ Finset.Ico 2 k, ((1 + epsCoeff k j) ^ ℓ - 1) :=
        mul_lt_mul_of_pos_left hsum_lt1 h2_pos
    _ ≤ (2 : ℝ) ^ ℓ * ((((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) *
          ∑ j ∈ Finset.Ico 2 k, epsCoeff k j) :=
        mul_le_mul_of_nonneg_left hsum_le2 h2_pos.le
    _ < (2 : ℝ) ^ ℓ * ((((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000)) :=
        mul_lt_mul_of_pos_left hsum_lt3 h2_pos
    _ = _ := by ring

end PropositionFourOne

section UnitCircleFunctions

/-- The real-valued unit-circle evaluation `F_{k,\ell}(\theta)` associated with
`monicEvenCounterpart k ℓ`. -/
noncomputable def circleEvalF (k ℓ : ℕ) (θ : ℝ) : ℝ :=
  ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
      Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
      aeval (Complex.exp (Complex.I * θ)) (monicEvenCounterpart k ℓ)).re

/-- Definitional expansion of `Papers.arxiv_2507_12080.circleEvalF`. -/
theorem circleEvalF_def (k ℓ : ℕ) (θ : ℝ) :
    circleEvalF k ℓ θ =
      ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
          Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
          aeval (Complex.exp (Complex.I * θ)) (monicEvenCounterpart k ℓ)).re :=
  rfl

/-- The real-valued unit-circle approximation `f_{k,\ell}(\theta)` associated with
`trigApproxPoly k ℓ`. -/
noncomputable def circleApproxF (k ℓ : ℕ) (θ : ℝ) : ℝ :=
  ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
      Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
      aeval (Complex.exp (Complex.I * θ)) (trigApproxPoly k ℓ)).re

/-- Definitional expansion of `Papers.arxiv_2507_12080.circleApproxF`. -/
theorem circleApproxF_def (k ℓ : ℕ) (θ : ℝ) :
    circleApproxF k ℓ θ =
      ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
          Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
          aeval (Complex.exp (Complex.I * θ)) (trigApproxPoly k ℓ)).re :=
  rfl

private lemma im_eq_zero_of_pow_mul_aeval_inv {k ℓ : ℕ} (p : ℝ[X])
    (hrev : ∀ {z : ℂ}, z ≠ 0 →
      z ^ (2 * k + 2) * aeval z⁻¹ p = (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * aeval z p)
    (θ : ℝ) :
    ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) p).im = 0 := by
  set α : ℂ := if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)
  set z : ℂ := Complex.exp (Complex.I * θ)
  set w : ℂ := α * Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) * aeval z p
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hconj_z : starRingEnd ℂ z = z⁻¹ := by
    rw [show z = Complex.exp (Complex.I * θ) from rfl, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1; simp [Complex.conj_I]
  have hconj_exp :
      starRingEnd ℂ (Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ)) =
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) * z ^ (2 * k + 2) := by
    rw [← Complex.exp_conj]
    have h1 : starRingEnd ℂ (-Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ)) =
        Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ) := by simp [Complex.conj_I]
    have h2 : z ^ (2 * k + 2) = Complex.exp (((2 * k + 2 : ℕ) : ℂ) * (Complex.I * θ)) := by
      simpa only [z] using (Complex.exp_nat_mul (Complex.I * θ) (2 * k + 2)).symm
    rw [h1, h2, ← Complex.exp_add]; congr 1; push_cast; ring
  have hconj_pref : starRingEnd ℂ α * (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) = α := by
    by_cases hke : Even k ∧ Even ℓ
    · have hodd : Odd ((ℓ + 1) * (k + 1)) := (hke.2.add_one).mul (hke.1.add_one)
      simp only [α, ite_eq_left hke, map_neg, Complex.conj_I, neg_neg, hodd.neg_one_pow]
      ring
    · have heven : Even ((ℓ + 1) * (k + 1)) := by
        rcases Nat.even_or_odd k with hk | hk <;> rcases Nat.even_or_odd ℓ with hℓ | hℓ
        · exact absurd ⟨hk, hℓ⟩ hke
        · exact (hℓ.add_one).mul_right _
        · exact (hk.add_one).mul_left _
        · exact (hk.add_one).mul_left _
      simp only [α, ite_eq_right hke, map_one, heven.neg_one_pow, mul_one]
  have hconj_w : starRingEnd ℂ w = w := by
    dsimp only [w]
    rw [map_mul, map_mul, ← aeval_conj, hconj_z, hconj_exp, mul_assoc (starRingEnd ℂ α),
      mul_assoc (Complex.exp _), hrev hz, ← mul_assoc, ← mul_assoc,
      mul_right_comm (starRingEnd ℂ α), hconj_pref]
  have him : -w.im = w.im := by simpa [Complex.conj_im] using congrArg Complex.im hconj_w
  linarith

/-- The complex unit-circle expression defining `circleEvalF k ℓ θ` has zero imaginary part. -/
theorem circleEvalF_im_eq_zero (k ℓ : ℕ) (θ : ℝ) :
    ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) (monicEvenCounterpart k ℓ)).im = 0 :=
  im_eq_zero_of_pow_mul_aeval_inv (monicEvenCounterpart k ℓ)
    (fun hz ↦ pow_mul_aeval_inv_monicEvenCounterpart hz) θ

/-- Coercing `circleEvalF k ℓ θ` to `ℂ` recovers the exact un-projected unit-circle expression. -/
theorem ofReal_circleEvalF (k ℓ : ℕ) (θ : ℝ) :
    (circleEvalF k ℓ θ : ℂ) =
      (if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) (monicEvenCounterpart k ℓ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, circleEvalF_def]
  · rw [Complex.ofReal_im, circleEvalF_im_eq_zero]

/-- The complex unit-circle expression defining `circleApproxF k ℓ θ` has zero imaginary part. -/
theorem circleApproxF_im_eq_zero (k ℓ : ℕ) (θ : ℝ) :
    ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) (trigApproxPoly k ℓ)).im = 0 :=
  im_eq_zero_of_pow_mul_aeval_inv (trigApproxPoly k ℓ)
    (fun hz ↦ pow_mul_aeval_inv_trigApproxPoly k ℓ hz) θ

/-- Coercing `circleApproxF k ℓ θ` to `ℂ` recovers the exact un-projected unit-circle expression. -/
theorem ofReal_circleApproxF (k ℓ : ℕ) (θ : ℝ) :
    (circleApproxF k ℓ θ : ℂ) =
      (if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) (trigApproxPoly k ℓ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, circleApproxF_def]
  · rw [Complex.ofReal_im, circleApproxF_im_eq_zero]

private lemma continuous_circleEval_aux (p : ℝ[X]) (k ℓ : ℕ) :
    Continuous (fun θ : ℝ ↦
      ((if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) p).re) := by
  have haeval : Continuous (fun z : ℂ ↦ aeval z p) := by
    simpa only [aeval_def, eval₂_eq_eval_map] using (p.map (algebraMap ℝ ℂ)).continuous
  refine Complex.continuous_re.comp ?_
  refine Continuous.mul (Continuous.mul continuous_const ?_) (haeval.comp ?_)
  · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Continuity of `circleEvalF k ℓ : ℝ → ℝ`. -/
theorem continuous_circleEvalF (k ℓ : ℕ) : Continuous (circleEvalF k ℓ) :=
  continuous_circleEval_aux (monicEvenCounterpart k ℓ) k ℓ

/-- Continuity of `circleApproxF k ℓ : ℝ → ℝ`. -/
theorem continuous_circleApproxF (k ℓ : ℕ) : Continuous (circleApproxF k ℓ) :=
  continuous_circleEval_aux (trigApproxPoly k ℓ) k ℓ

/-- `circleEvalF k ℓ θ` vanishes if and only if `exp (I * θ)` is a root of
`monicEvenCounterpart k ℓ`. -/
theorem circleEvalF_eq_zero_iff (k ℓ : ℕ) (θ : ℝ) :
    circleEvalF k ℓ θ = 0 ↔ aeval (Complex.exp (Complex.I * θ)) (monicEvenCounterpart k ℓ) = 0 := by
  rw [← Complex.ofReal_eq_zero, ofReal_circleEvalF]
  by_cases hke : Even k ∧ Even ℓ <;>
    simp [hke, Complex.I_ne_zero, Complex.exp_ne_zero]

/-- Periodicity `circleEvalF k ℓ (θ + 2 * π) = circleEvalF k ℓ θ`. -/
theorem circleEvalF_add_two_pi (k ℓ : ℕ) (θ : ℝ) :
    circleEvalF k ℓ (θ + 2 * Real.pi) = circleEvalF k ℓ θ := by
  simp only [circleEvalF_def]
  have hexp1 : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hexp2 : Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) := by
    push_cast
    rw [mul_add, Complex.exp_add,
      show -Complex.I * ((k + 1 : ℂ)) * (2 * (Real.pi : ℂ)) =
        ((-(k + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp1, hexp2]

/-- Uniform approximation bound
`|F_{k,\ell}(\theta) - f_{k,\ell}(\theta)| < 2^\ell c_\ell \cdot 0.2762` for `k \ge 3`,
`\ell \ge 1`, and `\theta \in \mathbb{R}`. -/
theorem abs_circleEvalF_sub_circleApproxF_lt {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) (θ : ℝ) :
    |circleEvalF k ℓ θ - circleApproxF k ℓ θ| <
      (2 : ℝ) ^ ℓ * (((1306 / 1000 : ℝ) ^ ℓ - 1) / (306 / 1000)) * (2762 / 10000) := by
  have hdiff : ((circleEvalF k ℓ θ - circleApproxF k ℓ θ : ℝ) : ℂ) =
      (if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)) *
        Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ) *
        aeval (Complex.exp (Complex.I * θ)) (diffPoly k ℓ) := by
    rw [Complex.ofReal_sub, ofReal_circleEvalF, ofReal_circleApproxF, diffPoly_def, map_sub]; ring
  have hnorm_pref : ‖if Even k ∧ Even ℓ then -Complex.I else (1 : ℂ)‖ = 1 := by split_ifs <;> simp
  have hnorm_exp1 : ‖Complex.exp (-Complex.I * ((k + 1 : ℕ) : ℂ) * θ)‖ = 1 := by
    rw [show -Complex.I * ((k + 1 : ℕ) : ℂ) * (θ : ℂ) =
        (((-((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_exp2 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have habs : |circleEvalF k ℓ θ - circleApproxF k ℓ θ| =
      ‖aeval (Complex.exp (Complex.I * θ)) (diffPoly k ℓ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_mul, hnorm_pref, hnorm_exp1,
      one_mul, one_mul]
  rw [habs]
  exact norm_aeval_diffPoly_lt hk hℓ hnorm_exp2

end UnitCircleFunctions

end Papers.arxiv_2507_12080
