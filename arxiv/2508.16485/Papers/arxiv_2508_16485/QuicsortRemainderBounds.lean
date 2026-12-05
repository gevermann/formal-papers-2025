module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.QuicsortIntegralBounds

/-!
# First- and Second-Order QUICSORT Remainder Bounds

This module proves the first- and second-order strong `L_2` and weak expectation bounds for the
QUICSORT position and momentum remainders `quicsortRemX1`, `quicsortRemV1`, `quicsortRemX2`, and
`quicsortRemV2` (`thm:QUICSORT_remainder_bounds`, `eq:QUICSORT_remainder_strong_bounds_1`–`2`,
`eq:QUICSORT_remainder_weak_bounds_1`–`2` in Appendix C of `arXiv:2508.16485v1`), both for
general stationary `(X, V)` inputs and along `SolvesULD` trajectories, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».lpNorm_quicsortRemX1_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortRemV1_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortRemX2_le`,
  `Papers.«arxiv-2508.16485».lpNorm_quicsortRemV2_le`: general `L_2` remainder bounds.
* `Papers.«arxiv-2508.16485».quicsort_remainder_strong_bounds_one`,
  `Papers.«arxiv-2508.16485».quicsort_remainder_weak_bounds_one`,
  `Papers.«arxiv-2508.16485».quicsort_remainder_strong_bounds_two`,
  `Papers.«arxiv-2508.16485».quicsort_remainder_weak_bounds_two`, and their `SolvesULD.*`
  specializations: orders 1–2 of `thm:QUICSORT_remainder_bounds`.

## Source correspondence

* `thm:QUICSORT_remainder_bounds` (`eq:QUICSORT_remainder_strong_bounds_1`–`2` and
  `eq:QUICSORT_remainder_weak_bounds_1`–`2`, lines 1648–1775) in `arXiv:2508.16485v1`.

## Formalization notes

* Line 1762 (`C_V^{(2)}`): writes `σ u^{3/2} M_2 / 60` in place of `/ 120`, making line 1765 round
  the true coefficient `8 / 9 < 1` as if `> 1`; the exact bound matches `quicsortRemCV2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### `phiFn` Scalar Helpers and `L_2` Stage Helpers for Orders 1 and 2 -/

section Helpers

private lemma abs_phiFn_two_1_div_sub_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h| ≤ (1 / 6 : ℝ) * γ * h ^ 2 := by
  have hb := abs_phiFn_two_sub_quad_le hγ hh.le zero_le_one
  have hid : phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h =
      (phiFn γ h 2 1 - (1 / 2 : ℝ) * 1 ^ 2 * h ^ 2) / h := by field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

private lemma abs_phiFn_two_1_div_sub_quad_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2)| ≤
      (1 / 24 : ℝ) * γ ^ 2 * h ^ 3 := by
  have hb := abs_phiFn_two_sub_cubic_le hγ hh.le zero_le_one
  have hid : phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2) =
      (phiFn γ h 2 1 - ((1 / 2 : ℝ) * 1 ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ * 1 ^ 3 * h ^ 3)) / h := by
    field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

private lemma abs_phiFn_one_1_div_sub_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h)| ≤ (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 := by
  have hb := abs_phiFn_one_sub_quad_le hγ hh.le zero_le_one
  have hid : phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h) =
      (phiFn γ h 1 1 - (1 * h - (1 / 2 : ℝ) * γ * 1 ^ 2 * h ^ 2)) / h := by field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

private lemma abs_phiFn_one_1_div_sub_quad_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)| ≤
      (1 / 24 : ℝ) * γ ^ 3 * h ^ 3 := by
  have hb := abs_phiFn_one_sub_cubic_le hγ hh.le zero_le_one
  have hid : phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2) =
      (phiFn γ h 1 1 - (1 * h - (1 / 2 : ℝ) * γ * 1 ^ 2 * h ^ 2 +
        (1 / 6 : ℝ) * γ ^ 2 * 1 ^ 3 * h ^ 3)) / h := by field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

private lemma abs_phiFn_one_lambda_sum_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus| ≤ h := by
  have hp := phiFn_nonneg hγ hh lambdaPlus_pos.le 1
  have hm := phiFn_nonneg hγ hh lambdaMinus_pos.le 1
  have bp := abs_phiFn_one_le hγ hh lambdaPlus_pos.le
  have bm := abs_phiFn_one_le hγ hh lambdaMinus_pos.le
  rw [abs_of_nonneg (add_nonneg hp hm)]
  rw [abs_of_nonneg hp] at bp; rw [abs_of_nonneg hm] at bm
  have hsum : lambdaPlus * h + lambdaMinus * h = h := by
    linear_combination h * lambdaPlus_add_lambdaMinus
  linarith

private lemma abs_phiFn_one_lambda_sum_sub_quad_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2)| ≤ (1 / 6 : ℝ) * γ * h ^ 3 := by
  have hp := abs_phiFn_one_sub_linear_le hγ hh lambdaPlus_pos.le
  have hm := abs_phiFn_one_sub_linear_le hγ hh lambdaMinus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2) =
      -(1 / 2 : ℝ) * h * ((phiFn γ h 1 lambdaPlus - lambdaPlus * h) +
        (phiFn γ h 1 lambdaMinus - lambdaMinus * h)) := by
    linear_combination -(1 / 2 : ℝ) * h ^ 2 * lambdaPlus_add_lambdaMinus
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hsq : (1 / 2 : ℝ) * γ * lambdaPlus ^ 2 * h ^ 2 +
      (1 / 2 : ℝ) * γ * lambdaMinus ^ 2 * h ^ 2 = (1 / 3 : ℝ) * γ * h ^ 2 := by
    linear_combination (1 / 2 : ℝ) * γ * h ^ 2 * lambdaPlus_sq_add_lambdaMinus_sq
  have hsum : |(phiFn γ h 1 lambdaPlus - lambdaPlus * h) +
      (phiFn γ h 1 lambdaMinus - lambdaMinus * h)| ≤ (1 / 3 : ℝ) * γ * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith
  calc -(-(1 / 2 : ℝ)) * h * |(phiFn γ h 1 lambdaPlus - lambdaPlus * h) +
        (phiFn γ h 1 lambdaMinus - lambdaMinus * h)|
      ≤ (1 / 2 : ℝ) * h * ((1 / 3 : ℝ) * γ * h ^ 2) := by
          gcongr; norm_num
    _ = (1 / 6 : ℝ) * γ * h ^ 3 := by ring

private lemma abs_phiFn_zero_lambda_sum_sub_one_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)| ≤
      (1 / 2 : ℝ) * γ * h ^ 2 := by
  have hp := abs_phiFn_zero_sub_one_le hγ hh lambdaPlus_pos.le
  have hm := abs_phiFn_zero_sub_one_le hγ hh lambdaMinus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h) =
      -(1 / 2 : ℝ) * h * ((phiFn γ h 0 lambdaPlus - 1) + (phiFn γ h 0 lambdaMinus - 1)) := by
    ring
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hlin : lambdaPlus * γ * h + lambdaMinus * γ * h = γ * h := by
    linear_combination γ * h * lambdaPlus_add_lambdaMinus
  have hsum : |(phiFn γ h 0 lambdaPlus - 1) + (phiFn γ h 0 lambdaMinus - 1)| ≤ γ * h := by
    refine (abs_add_le _ _).trans ?_
    linarith
  calc -(-(1 / 2 : ℝ)) * h * |(phiFn γ h 0 lambdaPlus - 1) + (phiFn γ h 0 lambdaMinus - 1)|
      ≤ (1 / 2 : ℝ) * h * (γ * h) := by gcongr; norm_num
    _ = (1 / 2 : ℝ) * γ * h ^ 2 := by ring

private lemma abs_phiFn_zero_lambda_sum_sub_lin_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
        (-h + (1 / 2 : ℝ) * γ * h ^ 2)| ≤ (1 / 6 : ℝ) * γ ^ 2 * h ^ 3 := by
  have hp := abs_phiFn_zero_sub_linear_le hγ hh lambdaPlus_pos.le
  have hm := abs_phiFn_zero_sub_linear_le hγ hh lambdaMinus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
        (-h + (1 / 2 : ℝ) * γ * h ^ 2) =
      -(1 / 2 : ℝ) * h * ((phiFn γ h 0 lambdaPlus - (1 - lambdaPlus * γ * h)) +
        (phiFn γ h 0 lambdaMinus - (1 - lambdaMinus * γ * h))) := by
    linear_combination (1 / 2 : ℝ) * γ * h ^ 2 * lambdaPlus_add_lambdaMinus
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hsq : (1 / 2 : ℝ) * (lambdaPlus * γ * h) ^ 2 +
      (1 / 2 : ℝ) * (lambdaMinus * γ * h) ^ 2 = (1 / 3 : ℝ) * γ ^ 2 * h ^ 2 := by
    linear_combination (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 * lambdaPlus_sq_add_lambdaMinus_sq
  have hsum : |(phiFn γ h 0 lambdaPlus - (1 - lambdaPlus * γ * h)) +
        (phiFn γ h 0 lambdaMinus - (1 - lambdaMinus * γ * h))| ≤ (1 / 3 : ℝ) * γ ^ 2 * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    linarith
  calc -(-(1 / 2 : ℝ)) * h * _
      ≤ (1 / 2 : ℝ) * h * ((1 / 3 : ℝ) * γ ^ 2 * h ^ 2) := by gcongr; norm_num
    _ = (1 / 6 : ℝ) * γ ^ 2 * h ^ 3 := by ring

private lemma abs_remV2_hess1_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)| ≤
      (1 / 2 : ℝ) * γ * h ^ 3 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 1 b - b * h| ≤ ((1 / 2 : ℝ) * b ^ 2 + a * b) * γ * h ^ 2 := by
    intro a b ha hb
    have h0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have h1 := abs_phiFn_one_sub_linear_le hγ hh hb
    have ha0 := abs_phiFn_zero_le hγ hh ha
    have hid : phiFn γ h 0 a * phiFn γ h 1 b - b * h =
        phiFn γ h 0 a * (phiFn γ h 1 b - b * h) + (phiFn γ h 0 a - 1) * (b * h) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hb hh)]
    have p1 := mul_le_mul ha0 h1 (abs_nonneg _) zero_le_one
    have p2 := mul_le_mul_of_nonneg_right h0 (mul_nonneg hb hh)
    linarith [show 1 * ((1 / 2 : ℝ) * γ * b ^ 2 * h ^ 2) + (a * γ * h) * (b * h) =
      ((1 / 2 : ℝ) * b ^ 2 + a * b) * γ * h ^ 2 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2) =
      -(1 / 2 : ℝ) * h * ((phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus - lambdaMinus * h) +
        (phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus - lambdaPlus * h)) := by
    linear_combination -(1 / 2 : ℝ) * h ^ 2 * lambdaPlus_add_lambdaMinus
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hc_eq : ((1 / 2 : ℝ) * lambdaMinus ^ 2 + lambdaPlus * lambdaMinus) +
      ((1 / 2 : ℝ) * lambdaPlus ^ 2 + lambdaMinus * lambdaPlus) = 2 / 3 := by
    linear_combination (1 / 2 : ℝ) * lambdaPlus_sq_add_lambdaMinus_sq +
      2 * lambdaPlus_mul_lambdaMinus
  have hc : ((1 / 2 : ℝ) * lambdaMinus ^ 2 + lambdaPlus * lambdaMinus) +
      ((1 / 2 : ℝ) * lambdaPlus ^ 2 + lambdaMinus * lambdaPlus) ≤ 1 := by linarith
  have htri := (abs_add_le _ _).trans (add_le_add p1 p2)
  have heq : ((1 / 2 : ℝ) * lambdaMinus ^ 2 + lambdaPlus * lambdaMinus) * γ * h ^ 2 +
      ((1 / 2 : ℝ) * lambdaPlus ^ 2 + lambdaMinus * lambdaPlus) * γ * h ^ 2 =
      (((1 / 2 : ℝ) * lambdaMinus ^ 2 + lambdaPlus * lambdaMinus) +
        ((1 / 2 : ℝ) * lambdaPlus ^ 2 + lambdaMinus * lambdaPlus)) * γ * h ^ 2 := by ring
  rw [heq] at htri
  have hnn : 0 ≤ γ * h ^ 2 := by positivity
  calc -(-(1 / 2 : ℝ)) * h * _
      ≤ (1 / 2 : ℝ) * h * (1 * (γ * h ^ 2)) := by
          gcongr
          · norm_num
          · rw [mul_assoc] at htri
            exact htri.trans (mul_le_mul_of_nonneg_right hc hnn)
    _ = (1 / 2 : ℝ) * γ * h ^ 3 := by ring

private lemma abs_remV2_hess2_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2)| ≤
      (1 / 12 : ℝ) * γ * h ^ 3 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2| ≤
      ((1 / 6 : ℝ) * b ^ 3 + (1 / 2 : ℝ) * a * b ^ 2) * γ * h ^ 3 := by
    intro a b ha hb
    have h0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have h2 := abs_phiFn_two_sub_quad_le hγ hh hb
    have ha0 := abs_phiFn_zero_le hγ hh ha
    have hid : phiFn γ h 0 a * phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2 =
        phiFn γ h 0 a * (phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
        (phiFn γ h 0 a - 1) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)]
    have p1 := mul_le_mul ha0 h2 (abs_nonneg _) zero_le_one
    have p2 := mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)
    linarith [show 1 * ((1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3) +
        (a * γ * h) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) =
      ((1 / 6 : ℝ) * b ^ 3 + (1 / 2 : ℝ) * a * b ^ 2) * γ * h ^ 3 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2) =
      -(1 / 2 : ℝ) * ((phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus -
          (1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2) +
        (phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus -
          (1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2)) := by
    linear_combination -(1 / 4 : ℝ) * h ^ 2 * lambdaPlus_sq_add_lambdaMinus_sq
  rw [hid, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have hc : ((1 / 6 : ℝ) * lambdaMinus ^ 3 + (1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2) +
      ((1 / 6 : ℝ) * lambdaPlus ^ 3 + (1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2) = 1 / 6 := by
    linear_combination (1 / 6 : ℝ) * lambdaPlus_cube_add_lambdaMinus_cube +
      (1 / 2 : ℝ) * lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus +
      (1 / 2 : ℝ) * lambdaPlus_mul_lambdaMinus
  have htri := (abs_add_le _ _).trans (add_le_add p1 p2)
  have heq : ((1 / 6 : ℝ) * lambdaMinus ^ 3 + (1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2) *
        γ * h ^ 3 + ((1 / 6 : ℝ) * lambdaPlus ^ 3 + (1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2) *
        γ * h ^ 3 = (1 / 6 : ℝ) * γ * h ^ 3 := by
    linear_combination γ * h ^ 3 * hc
  rw [heq] at htri
  calc -(-(1 / 2 : ℝ)) * _
      ≤ (1 / 2 : ℝ) * ((1 / 6 : ℝ) * γ * h ^ 3) := by gcongr; norm_num
    _ = (1 / 12 : ℝ) * γ * h ^ 3 := by ring

private lemma lpNorm_mono_mul_norm_local {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {P : Measure Ω} {p : ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C) {g : Ω → F} {h : Ω → E}
    (hg_meas : AEStronglyMeasurable g P) (hh_mem : MemLp h p P)
    (hbd : ∀ ω, ‖g ω‖ ≤ C * ‖h ω‖) :
    MemLp g p P ∧ lpNorm g p P ≤ C * lpNorm h p P := by
  let Cnn : ℝ≥0 := C.toNNReal
  have hC_eq : (Cnn : ℝ) = C := Real.coe_toNNReal C hC
  have hsm : eLpNorm (fun ω ↦ (Cnn : ℝ) • h ω) p P = (Cnn : ℝ≥0∞) * eLpNorm h p P := by
    have h0 := eLpNorm_const_smul (Cnn : ℝ) h p P
    change eLpNorm (fun ω ↦ (Cnn : ℝ) • h ω) p P = _ at h0
    simpa [ENNReal.ofReal_coe_nnreal] using h0
  have he : eLpNorm g p P ≤ (Cnn : ℝ≥0∞) * eLpNorm h p P := by
    rw [← hsm]
    refine eLpNorm_mono_ae hg_meas (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Cnn), hC_eq]
    exact hbd ω
  have hfin : (Cnn : ℝ≥0∞) * eLpNorm h p P < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hh_mem
  refine ⟨he.trans_lt hfin, ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hC_eq] at htr
  simpa only [lpNorm] using htr

private lemma lpNorm_hessian_apply_le_a3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) {X Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hZ : MemLp Z 2 P) {B : ℝ} (hB : lpNorm Z 2 P ≤ B) :
    MemLp (fun ω ↦ hessian f (X ω) (Z ω)) 2 P ∧
      lpNorm (fun ω ↦ hessian f (X ω) (Z ω)) 2 P ≤ M₁ * B := by
  have hm : AEStronglyMeasurable (fun ω ↦ hessian f (X ω) (Z ω)) P :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ha3.lipschitzWith_hessian.continuous.comp_aestronglyMeasurable hX).prodMk
        hZ.aestronglyMeasurable)
  have b := lpNorm_mono_mul_norm_local ha2.nonneg hm hZ fun ω ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le _) (norm_nonneg _))
  exact ⟨b.1, b.2.trans (mul_le_mul_of_nonneg_left hB ha2.nonneg)⟩

private lemma lpNorm_sigma_bmW_sub_twelve_bmK_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (γ u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    MemLp (fun ω ↦ uldSigma γ u • (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ uldSigma γ u • (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))
        2 P ≤ (3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d := by
  have hWK := (lpNorm_bmW_sub_twelve_bmK_le hW t₀ hlt hh1).1
  have hsm := lpNorm_memLp_smul (uldSigma γ u) hWK.1 hWK.2
  rw [abs_of_nonneg uldSigma_nonneg] at hsm
  exact ⟨hsm.1, hsm.2.trans_eq (by ring)⟩

private lemma lpNorm_quicsortV1_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsStandardBrownianVec W P) {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    MemLp (fun ω ↦ V ω + uldSigma γ u • (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))
        2 P ∧
      lpNorm (fun ω ↦ V ω + uldSigma γ u • (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))
        2 P ≤ (Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d := by
  simpa only [quicsortV1_def] using (lpNorm_quicsortV1_le hγ hu hW hV2 hV4 hV6 t₀ hlt hh1).1

private lemma lpNorm_quicsortI1_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsStandardBrownianVec W P) {X V : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1)
    {k : ℕ} (hk : k = 0 ∨ k = 1) :
    let h := t₁ - t₀
    let T := fun ω ↦ ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h k lambdaPlus • quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
        phiFn γ h k lambdaMinus • quicsortI1 f (X ω) (quicsortLPlus γ u h (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) +
        phiFn γ h k lambdaMinus • quicsortITilde1 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω))
          (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)))
    MemLp T 2 P ∧
      lpNorm T 2 P ≤ h ^ (k + 2) * Real.sqrt d *
        (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
  intro h T
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hIM := lpNorm_quicsortI1_le ha2 lambdaMinus_pos.le lambdaMinus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hIP := lpNorm_quicsortI1_le ha2 lambdaPlus_pos.le lambdaPlus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hIT := lpNorm_quicsortITilde1_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hIM' : MemLp (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI1 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        lambdaMinus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
    simpa only [← quicsortLMinus_def] using hIM
  have hIP' : MemLp (fun ω ↦ quicsortI1 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI1 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        lambdaPlus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
    simpa only [← quicsortLPlus_def] using hIP
  have hIT' : MemLp (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
    simpa only [← quicsortLPlus_def] using hIT
  have s1 := lpNorm_memLp_smul (phiFn γ h k lambdaPlus) hIM'.1 hIM'.2
  have s2 := lpNorm_memLp_smul (phiFn γ h k lambdaMinus) hIP'.1 hIP'.2
  have s3 := lpNorm_memLp_smul (phiFn γ h k lambdaMinus) hIT'.1 hIT'.2
  have h12 := lpNorm_memLp_add one_le_two s1.1 s2.1 s1.2 s2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 s3.1 h12.2 s3.2
  have hs := lpNorm_memLp_smul ((1 / 2 : ℝ) * u * h) h123.1 h123.2
  refine ⟨hs.1, hs.2.trans ?_⟩
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)]
  rcases hk with rfl | rfl
  · have b0p : |phiFn γ h 0 lambdaPlus| ≤ 1 := abs_phiFn_zero_le hγ hh0.le lambdaPlus_pos.le
    have b0m : |phiFn γ h 0 lambdaMinus| ≤ 1 := abs_phiFn_zero_le hγ hh0.le lambdaMinus_pos.le
    have hnn1 : 0 ≤ lambdaMinus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) *
        Real.sqrt d := by have := lambdaMinus_pos; positivity
    have hnn2 : 0 ≤ lambdaPlus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) *
        Real.sqrt d := by have := lambdaPlus_pos; positivity
    have hnn3 : 0 ≤ (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
        (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
      have := lambdaMinus_pos; positivity
    have t1 : |phiFn γ h 0 lambdaPlus| * (lambdaMinus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
        1 * (lambdaMinus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b0p hnn1
    have t2 : |phiFn γ h 0 lambdaMinus| * (lambdaPlus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
        1 * (lambdaPlus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b0m hnn2
    have t3 : |phiFn γ h 0 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
          (Real.sqrt M₁ + lambdaMinus * M₁ * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) *
          Real.sqrt d) ≤
        1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b0m hnn3
    have hsum12 : 1 * (lambdaMinus * h * M₁ *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) +
          1 * (lambdaPlus * h * M₁ *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) =
        h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
      linear_combination (h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) *
        lambdaPlus_add_lambdaMinus
    have hh1' : h ≤ 1 := hh1
    have hlm0 : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
    have hlm_nn : 0 ≤ lambdaMinus := lambdaMinus_pos.le
    have hh2_le : h ^ 3 ≤ h ^ 2 := by
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hh1' (sq_nonneg h)
        _ = h ^ 2 := one_mul _
    have hh3_le : h ^ 4 ≤ h ^ 2 := by
      calc h ^ 4 = h ^ 2 * h ^ 2 := by ring
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right (sq_le_one_iff₀ hh0.le |>.mpr hh1')
            (sq_nonneg h)
        _ = h ^ 2 := one_mul _
    have h_inner : (1 / 2 : ℝ) * u * h *
          (h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d +
          1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) =
        h ^ (0 + 2) * Real.sqrt d * ((1 / 2 : ℝ) * (u * Real.sqrt u * M₁) +
          (2 / 3 : ℝ) * (uldSigma γ u * u * M₁)) +
        h ^ 3 * Real.sqrt d * ((1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) +
        h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
          lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) := by ring
    have hle_terms : (1 / 2 : ℝ) * u * h *
          (h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d +
          1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) ≤
        h ^ (0 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
      rw [h_inner]
      have pA : 0 ≤ u * Real.sqrt u * M₁ := by positivity
      have pB : 0 ≤ uldSigma γ u * u * M₁ := by positivity
      have pC : 0 ≤ u ^ 2 * M₁ * Real.sqrt M₁ := by positivity
      have pD : 0 ≤ u ^ 2 * Real.sqrt u * M₁ ^ 2 := by positivity
      have pE : 0 ≤ uldSigma γ u * u ^ 2 * M₁ ^ 2 := by positivity
      have q0 : h ^ (0 + 2) * Real.sqrt d * ((1 / 2 : ℝ) * (u * Real.sqrt u * M₁) +
            (2 / 3 : ℝ) * (uldSigma γ u * u * M₁)) ≤
          h ^ (0 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁) :=
        mul_le_mul_of_nonneg_left (by linarith only [pA, pB]) (by positivity)
      have q1 : h ^ 3 * Real.sqrt d * ((1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) ≤
          h ^ (0 + 2) * Real.sqrt d * (u ^ 2 * M₁ * Real.sqrt M₁) := by
        calc h ^ 3 * Real.sqrt d * ((1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁))
            ≤ h ^ 2 * Real.sqrt d * (1 * (u ^ 2 * M₁ * Real.sqrt M₁)) := by
              gcongr; norm_num
          _ = h ^ (0 + 2) * Real.sqrt d * (u ^ 2 * M₁ * Real.sqrt M₁) := by ring
      have q2 : h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
            lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) ≤
          h ^ (0 + 2) * Real.sqrt d * (u ^ 2 * Real.sqrt u * M₁ ^ 2 +
            uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
        have hlm1 : lambdaMinus * (1 / 6 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
        have hlm2 : lambdaMinus * (2 / 9 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
        calc h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
                lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2))
            ≤ h ^ 2 * Real.sqrt d * (1 * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
                1 * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) := by
              gcongr
          _ = h ^ (0 + 2) * Real.sqrt d * (u ^ 2 * Real.sqrt u * M₁ ^ 2 +
                uldSigma γ u * u ^ 2 * M₁ ^ 2) := by ring
      exact (add_le_add (add_le_add q0 q1) q2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)).trans (by rw [hsum12]; exact hle_terms)
  · have b1p : |phiFn γ h 1 lambdaPlus| ≤ lambdaPlus * h :=
      abs_phiFn_one_le hγ hh0.le lambdaPlus_pos.le
    have b1m : |phiFn γ h 1 lambdaMinus| ≤ lambdaMinus * h :=
      abs_phiFn_one_le hγ hh0.le lambdaMinus_pos.le
    have hnn1 : 0 ≤ lambdaMinus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) *
        Real.sqrt d := by have := lambdaMinus_pos; positivity
    have hnn2 : 0 ≤ lambdaPlus * h * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) *
        Real.sqrt d := by have := lambdaPlus_pos; positivity
    have hnn3 : 0 ≤ (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
        (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
      have := lambdaMinus_pos; positivity
    have t1 : |phiFn γ h 1 lambdaPlus| * (lambdaMinus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
        (lambdaPlus * h) * (lambdaMinus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b1p hnn1
    have t2 : |phiFn γ h 1 lambdaMinus| * (lambdaPlus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
        (lambdaMinus * h) * (lambdaPlus * h * M₁ *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b1m hnn2
    have t3 : |phiFn γ h 1 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
          (Real.sqrt M₁ + lambdaMinus * M₁ * h * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) *
          Real.sqrt d) ≤
        (lambdaMinus * h) * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) :=
      mul_le_mul_of_nonneg_right b1m hnn3
    have hsum12 : (lambdaPlus * h) * (lambdaMinus * h * M₁ *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) +
          (lambdaMinus * h) * (lambdaPlus * h * M₁ *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d) =
        (1 / 3 : ℝ) * h ^ 2 * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d := by
      linear_combination (2 * h ^ 2 * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) *
        Real.sqrt d) * lambdaPlus_mul_lambdaMinus
    have hh1' : h ≤ 1 := hh1
    have hlm0 : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
    have hlm_nn : 0 ≤ lambdaMinus := lambdaMinus_pos.le
    have hlm_sq : lambdaMinus ^ 2 ≤ 1 := sq_le_one_iff₀ hlm_nn |>.mpr hlm0
    have hh4_le : h ^ 4 ≤ h ^ 3 := by
      calc h ^ 4 = h * h ^ 3 := by ring
        _ ≤ 1 * h ^ 3 := mul_le_mul_of_nonneg_right hh1' (pow_nonneg hh0.le 3)
        _ = h ^ 3 := one_mul _
    have hh5_le : h ^ 5 ≤ h ^ 3 := by
      calc h ^ 5 = h ^ 2 * h ^ 3 := by ring
        _ ≤ 1 * h ^ 3 := mul_le_mul_of_nonneg_right (sq_le_one_iff₀ hh0.le |>.mpr hh1')
            (pow_nonneg hh0.le 3)
        _ = h ^ 3 := one_mul _
    have h_inner : (1 / 2 : ℝ) * u * h *
          ((1 / 3 : ℝ) * h ^ 2 * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d +
          (lambdaMinus * h) * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) =
        h ^ (1 + 2) * Real.sqrt d * ((1 / 6 : ℝ) * (u * Real.sqrt u * M₁) +
          (2 / 9 : ℝ) * (uldSigma γ u * u * M₁)) +
        h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) +
        h ^ 5 * Real.sqrt d * (lambdaMinus ^ 2 * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
          lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) := by ring
    have hle_terms : (1 / 2 : ℝ) * u * h *
          ((1 / 3 : ℝ) * h ^ 2 * M₁ * (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u) * Real.sqrt d +
          (lambdaMinus * h) * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) ≤
        h ^ (1 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
      rw [h_inner]
      have pA : 0 ≤ u * Real.sqrt u * M₁ := by positivity
      have pB : 0 ≤ uldSigma γ u * u * M₁ := by positivity
      have pC : 0 ≤ u ^ 2 * M₁ * Real.sqrt M₁ := by positivity
      have pD : 0 ≤ u ^ 2 * Real.sqrt u * M₁ ^ 2 := by positivity
      have pE : 0 ≤ uldSigma γ u * u ^ 2 * M₁ ^ 2 := by positivity
      have q0 : h ^ (1 + 2) * Real.sqrt d * ((1 / 6 : ℝ) * (u * Real.sqrt u * M₁) +
            (2 / 9 : ℝ) * (uldSigma γ u * u * M₁)) ≤
          h ^ (1 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁) :=
        mul_le_mul_of_nonneg_left (by linarith only [pA, pB]) (by positivity)
      have q1 : h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) ≤
          h ^ (1 + 2) * Real.sqrt d * (u ^ 2 * M₁ * Real.sqrt M₁) := by
        have hlm1 : lambdaMinus * (1 / 6 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
        calc h ^ 4 * Real.sqrt d * (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁))
            ≤ h ^ 3 * Real.sqrt d * (1 * (u ^ 2 * M₁ * Real.sqrt M₁)) := by gcongr
          _ = h ^ (1 + 2) * Real.sqrt d * (u ^ 2 * M₁ * Real.sqrt M₁) := by ring
      have q2 : h ^ 5 * Real.sqrt d * (lambdaMinus ^ 2 * (1 / 6 : ℝ) *
              (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
            lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) ≤
          h ^ (1 + 2) * Real.sqrt d * (u ^ 2 * Real.sqrt u * M₁ ^ 2 +
            uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
        have hlm1 : lambdaMinus ^ 2 * (1 / 6 : ℝ) ≤ 1 := by
          linarith only [hlm_sq, sq_nonneg lambdaMinus]
        have hlm2 : lambdaMinus ^ 2 * (2 / 9 : ℝ) ≤ 1 := by
          linarith only [hlm_sq, sq_nonneg lambdaMinus]
        calc h ^ 5 * Real.sqrt d * (lambdaMinus ^ 2 * (1 / 6 : ℝ) *
                (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
              lambdaMinus ^ 2 * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2))
            ≤ h ^ 3 * Real.sqrt d * (1 * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
                1 * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) := by gcongr
          _ = h ^ (1 + 2) * Real.sqrt d * (u ^ 2 * Real.sqrt u * M₁ ^ 2 +
                uldSigma γ u * u ^ 2 * M₁ ^ 2) := by ring
      exact (add_le_add (add_le_add q0 q1) q2).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3)
      (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)).trans (by rw [hsum12]; exact hle_terms)

private lemma stationary_uld_lp_hypotheses {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    let X := uldPos f γ u W x₀ v₀ t₀
    let V := uldVel f γ u W x₀ v₀ t₀
    AEStronglyMeasurable X P ∧
      (MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d)) ∧
      (MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d)) ∧
      (MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d)) ∧
      (MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
        lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d)) ∧
      (MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
        lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d)) :=
  ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).2.1.aestronglyMeasurable,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).1,
      global_lp_bounds_v_two ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 2) (by omega)).1,
      global_lp_bounds_v_four ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 3) (by omega)).1,
      global_lp_bounds_v_six ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 1) le_rfl).2.2,
      global_lp_bounds_nabla_f_two ha1 ha2 hγ hu hW hz₀ hind ht₀⟩,
    ⟨(uld_pos_grad_memLp ha1 ha2 hγ hu hW hz₀ hind ht₀ (p := 2) (by omega)).2.2,
      global_lp_bounds_nabla_f_four ha1 ha2 hγ hu hW hz₀ hind ht₀⟩⟩

end Helpers

/-! ### General Stationary `L_2` QUICSORT Remainder Bounds (Orders 1 and 2) -/

section GeneralBounds

private noncomputable def quicsortRemO1Expr {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (γ u h c1 c2 c3 : ℝ) (k : ℕ) (X V W H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  c1 • (V + uldSigma γ u • (H + (6 : ℝ) • K)) +
    c2 • (uldSigma γ u • (W - (12 : ℝ) • K)) +
    c3 • gradient f X -
    ((1 / 2 : ℝ) * u * h) •
      (phiFn γ h k lambdaPlus • quicsortI1 f X (quicsortLMinus γ u h V W H K) +
        phiFn γ h k lambdaMinus • quicsortI1 f X (quicsortLPlus γ u h V W H K) +
        phiFn γ h k lambdaMinus • quicsortITilde1 f X (quicsortLPlus γ u h V W H K)
          (quicsortP f γ u h X V W H K))

private lemma lpNorm_quicsortRem_o1_comb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1)
    (c1 c2 c3 : ℝ) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    MemLp (fun ω ↦ quicsortRemO1Expr f γ u (t₁ - t₀) c1 c2 c3 k (X ω) (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemO1Expr f γ u (t₁ - t₀) c1 c2 c3 k (X ω) (V ω)
          (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
        |c1| * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) +
          |c2| * ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) +
          |c3| * (Real.sqrt M₁ * Real.sqrt d) +
          (t₁ - t₀) ^ (k + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
            u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
            uldSigma γ u * u ^ 2 * M₁ ^ 2) := by
  have hV1 := lpNorm_quicsortV1_two hγ.le hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hWK := lpNorm_sigma_bmW_sub_twelve_bmK_two γ u hW t₀ hlt hh1
  have htail := lpNorm_quicsortI1_tail ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1 hk
  have hg2' : lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt M₁ * Real.sqrt d := by
    simpa only [Real.sqrt_mul ha2.nonneg d] using hg2.2
  have t1 := lpNorm_memLp_smul c1 hV1.1 hV1.2
  have t2 := lpNorm_memLp_smul c2 hWK.1 hWK.2
  have t3 := lpNorm_memLp_smul c3 hg2.1 hg2'
  have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
  have hcomb := lpNorm_memLp_sub one_le_two h123.1 htail.1 h123.2 htail.2
  simpa only [quicsortRemO1Expr] using ⟨hcomb.1, hcomb.2.trans_eq (by ring)⟩

/-- General stationary `L_2` bound for the first-order QUICSORT position remainder `R_X^{(1)}`. -/
theorem lpNorm_quicsortRemX1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RX1 := fun ω ↦ quicsortRemX1 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RX1 2 P ∧ lpNorm RX1 2 P ≤ quicsortRemCX1 γ u M₁ * Real.sqrt d * h ^ 2 := by
  intro h RX1
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hc := lpNorm_quicsortRem_o1_comb ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
    (phiFn γ h 1 1 - h) (phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h)
    (-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus)))
    (k := 1) (Or.inr rfl)
  have hc2 : lpNorm (fun ω ↦ quicsortRemO1Expr f γ u h (phiFn γ h 1 1 - h)
        (phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h)
        (-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus))) 1
        (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
      |phiFn γ h 1 1 - h| * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) +
        |phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h| * ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) +
        |-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus))| *
          (Real.sqrt M₁ * Real.sqrt d) +
        h ^ (1 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := hc.2
  have hRX1_eq : RX1 = fun ω ↦ quicsortRemO1Expr f γ u h (phiFn γ h 1 1 - h)
      (phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h)
      (-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus))) 1
      (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) := by
    funext ω; dsimp only [RX1]; rw [quicsortRemX1_def, quicsortRemO1Expr]; module
  rw [hRX1_eq]
  refine ⟨hc.1, hc2.trans ?_⟩
  have c1 := abs_phiFn_one_sub_linear_le hγ hh0.le zero_le_one
  rw [one_mul, one_pow, mul_one] at c1
  have c2 := abs_phiFn_two_1_div_sub_le hγ hh0
  have c3 : |-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus))| ≤
      (1 / 2 : ℝ) * u * h ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)]
    exact (mul_le_mul_of_nonneg_left (abs_phiFn_one_lambda_sum_le hγ hh0.le)
      (by positivity)).trans_eq (by ring)
  have h1_bd : |phiFn γ h 1 1 - h| * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
      ((1 / 2 : ℝ) * γ * Real.sqrt u + (7 / 24 : ℝ) * γ * uldSigma γ u) * Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c1 (by positivity)).trans_eq (by ring)
  have h2_bd : |phiFn γ h 2 1 / h - (1 / 2 : ℝ) * h| * ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) ≤
      (1 / 4 : ℝ) * γ * uldSigma γ u * Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c2 (by positivity)).trans_eq (by ring)
  have h3_bd : |-((1 / 2 : ℝ) * u * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus))| *
        (Real.sqrt M₁ * Real.sqrt d) ≤
      (1 / 2 : ℝ) * u * Real.sqrt M₁ * Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c3 (by positivity)).trans_eq (by ring)
  have hh1' : h ≤ 1 := hh1
  have hh3 : h ^ (1 + 2) ≤ h ^ 2 := by
    calc h ^ (1 + 2) = h * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hh1' (sq_nonneg h)
      _ = h ^ 2 := one_mul _
  have h4_bd : h ^ (1 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) ≤
      h ^ 2 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh3 (Real.sqrt_nonneg d)) (by positivity)
  rw [quicsortRemCX1_def]
  have hsum := add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd) h4_bd
  refine hsum.trans ?_
  have hr : ((1 / 2 : ℝ) * γ * Real.sqrt u + (7 / 24 : ℝ) * γ * uldSigma γ u) *
        Real.sqrt d * h ^ 2 +
      (1 / 4 : ℝ) * γ * uldSigma γ u * Real.sqrt d * h ^ 2 +
      (1 / 2 : ℝ) * u * Real.sqrt M₁ * Real.sqrt d * h ^ 2 +
      h ^ 2 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) =
      ((1 / 2 : ℝ) * (γ * Real.sqrt u) + (13 / 24 : ℝ) * (γ * uldSigma γ u) +
        (1 / 2 : ℝ) * (u * Real.sqrt M₁) + (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2)) * Real.sqrt d * h ^ 2 := by ring
  rw [hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg d))
    (sq_nonneg h)
  have pA : 0 ≤ γ * Real.sqrt u := by positivity
  have pB : 0 ≤ γ * uldSigma γ u := by positivity
  have pC : 0 ≤ u * Real.sqrt M₁ := by positivity
  linarith only [pA, pB, pC]

/-- General stationary `L_2` bound for the first-order QUICSORT momentum remainder `R_V^{(1)}`. -/
theorem lpNorm_quicsortRemV1_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RV1 := fun ω ↦ quicsortRemV1 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RV1 2 P ∧ lpNorm RV1 2 P ≤ quicsortRemCV1 γ u M₁ * Real.sqrt d * h ^ 2 := by
  intro h RV1
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hc := lpNorm_quicsortRem_o1_comb ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
    (phiFn γ h 0 1 - (1 - γ * h)) (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h))
    ((-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) * u)
    (k := 0) (Or.inl rfl)
  have hc2 : lpNorm (fun ω ↦ quicsortRemO1Expr f γ u h (phiFn γ h 0 1 - (1 - γ * h))
        (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h))
        ((-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) * u) 0
        (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
      |phiFn γ h 0 1 - (1 - γ * h)| * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) +
        |phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h)| *
          ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) +
        |(-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) * u| *
          (Real.sqrt M₁ * Real.sqrt d) +
        h ^ (0 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := hc.2
  have hRV1_eq : RV1 = fun ω ↦ quicsortRemO1Expr f γ u h (phiFn γ h 0 1 - (1 - γ * h))
      (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h))
      ((-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) * u) 0
      (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) := by
    funext ω; dsimp only [RV1]; rw [quicsortRemV1_def, quicsortRemO1Expr]; module
  rw [hRV1_eq]
  refine ⟨hc.1, hc2.trans ?_⟩
  have c1 := abs_phiFn_zero_sub_linear_le hγ hh0.le zero_le_one
  rw [one_mul] at c1
  have c2 := abs_phiFn_one_1_div_sub_le hγ hh0
  have c3 : |(-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) * u| ≤
      (1 / 2 : ℝ) * γ * u * h ^ 2 := by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_right (abs_phiFn_zero_lambda_sum_sub_one_le hγ hh0.le)
      hu.le).trans_eq (by ring)
  have h1_bd : |phiFn γ h 0 1 - (1 - γ * h)| *
        ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
      ((1 / 2 : ℝ) * γ ^ 2 * Real.sqrt u + (7 / 24 : ℝ) * γ ^ 2 * uldSigma γ u) *
        Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c1 (by positivity)).trans_eq (by ring)
  have h2_bd : |phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h)| *
        ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) ≤
      (1 / 4 : ℝ) * γ ^ 2 * uldSigma γ u * Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c2 (by positivity)).trans_eq (by ring)
  have h3_bd : |(-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) - (-h)) *
        u| * (Real.sqrt M₁ * Real.sqrt d) ≤
      (1 / 2 : ℝ) * γ * u * Real.sqrt M₁ * Real.sqrt d * h ^ 2 :=
    (mul_le_mul_of_nonneg_right c3 (by positivity)).trans_eq (by ring)
  rw [quicsortRemCV1_def]
  have hp : h ^ (0 + 2) = h ^ 2 := by ring
  rw [hp]
  have hsum := add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    (le_refl (h ^ 2 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
      u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2)))
  refine hsum.trans ?_
  have hr : ((1 / 2 : ℝ) * γ ^ 2 * Real.sqrt u + (7 / 24 : ℝ) * γ ^ 2 * uldSigma γ u) *
        Real.sqrt d * h ^ 2 +
      (1 / 4 : ℝ) * γ ^ 2 * uldSigma γ u * Real.sqrt d * h ^ 2 +
      (1 / 2 : ℝ) * γ * u * Real.sqrt M₁ * Real.sqrt d * h ^ 2 +
      h ^ 2 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) =
      ((1 / 2 : ℝ) * (γ ^ 2 * Real.sqrt u) + (13 / 24 : ℝ) * (γ ^ 2 * uldSigma γ u) +
        (1 / 2 : ℝ) * (γ * u * Real.sqrt M₁) + (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2)) * Real.sqrt d * h ^ 2 := by ring
  rw [hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg d))
    (sq_nonneg h)
  have pA : 0 ≤ γ ^ 2 * Real.sqrt u := by positivity
  have pB : 0 ≤ γ ^ 2 * uldSigma γ u := by positivity
  have pC : 0 ≤ γ * u * Real.sqrt M₁ := by positivity
  linarith only [pA, pB, pC]

/-- General stationary `L_2` bound for the second-order QUICSORT position remainder `R_X^{(2)}`. -/
theorem lpNorm_quicsortRemX2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RX2 := fun ω ↦ quicsortRemX2 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RX2 2 P ∧ lpNorm RX2 2 P ≤ quicsortRemCX2 γ u M₁ * Real.sqrt d * h ^ 3 := by
  intro h RX2
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hc := lpNorm_quicsortRem_o1_comb ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
    (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2))
    (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2))
    ((-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
      (-(1 / 2 : ℝ) * h ^ 2)) * u) (k := 1) (Or.inr rfl)
  have hc2 : lpNorm (fun ω ↦ quicsortRemO1Expr f γ u h
        (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2))
        (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2))
        ((-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
          (-(1 / 2 : ℝ) * h ^ 2)) * u) 1
        (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)) 2 P ≤
      |phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2)| *
          ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) +
        |phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2)| *
          ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) +
        |(-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
          (-(1 / 2 : ℝ) * h ^ 2)) * u| * (Real.sqrt M₁ * Real.sqrt d) +
        h ^ (1 + 2) * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) := hc.2
  have hRX2_eq : RX2 = fun ω ↦ quicsortRemO1Expr f γ u h
      (phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2))
      (phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2))
      ((-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2)) * u) 1
      (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω) := by
    funext ω; dsimp only [RX2]; rw [quicsortRemX2_def, quicsortRemO1Expr]; module
  rw [hRX2_eq]
  refine ⟨hc.1, hc2.trans ?_⟩
  have c1 := abs_phiFn_one_sub_quad_le hγ hh0.le zero_le_one
  rw [one_mul, one_pow, mul_one] at c1
  have c2 := abs_phiFn_two_1_div_sub_quad_le hγ hh0
  have c3 : |(-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2)) * u| ≤ (1 / 6 : ℝ) * γ * u * h ^ 3 := by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_right (abs_phiFn_one_lambda_sum_sub_quad_le hγ hh0.le)
      hu.le).trans_eq (by ring)
  have h1_bd : |phiFn γ h 1 1 - (h - (1 / 2 : ℝ) * γ * h ^ 2)| *
        ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
      ((1 / 6 : ℝ) * γ ^ 2 * Real.sqrt u + (7 / 72 : ℝ) * γ ^ 2 * uldSigma γ u) *
        Real.sqrt d * h ^ 3 :=
    (mul_le_mul_of_nonneg_right c1 (by positivity)).trans_eq (by ring)
  have h2_bd : |phiFn γ h 2 1 / h - ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2)| *
        ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) ≤
      (1 / 16 : ℝ) * γ ^ 2 * uldSigma γ u * Real.sqrt d * h ^ 3 :=
    (mul_le_mul_of_nonneg_right c2 (by positivity)).trans_eq (by ring)
  have h3_bd : |(-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2)) * u| * (Real.sqrt M₁ * Real.sqrt d) ≤
      (1 / 6 : ℝ) * γ * u * Real.sqrt M₁ * Real.sqrt d * h ^ 3 :=
    (mul_le_mul_of_nonneg_right c3 (by positivity)).trans_eq (by ring)
  rw [quicsortRemCX2_def]
  have hp : h ^ (1 + 2) = h ^ 3 := by ring
  rw [hp]
  have hsum := add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    (le_refl (h ^ 3 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
      u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
      uldSigma γ u * u ^ 2 * M₁ ^ 2)))
  refine hsum.trans ?_
  have hr : ((1 / 6 : ℝ) * γ ^ 2 * Real.sqrt u + (7 / 72 : ℝ) * γ ^ 2 * uldSigma γ u) *
        Real.sqrt d * h ^ 3 +
      (1 / 16 : ℝ) * γ ^ 2 * uldSigma γ u * Real.sqrt d * h ^ 3 +
      (1 / 6 : ℝ) * γ * u * Real.sqrt M₁ * Real.sqrt d * h ^ 3 +
      h ^ 3 * Real.sqrt d * (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) =
      ((1 / 6 : ℝ) * (γ ^ 2 * Real.sqrt u) + (23 / 144 : ℝ) * (γ ^ 2 * uldSigma γ u) +
        (1 / 6 : ℝ) * (γ * u * Real.sqrt M₁) + (u * Real.sqrt u * M₁ + uldSigma γ u * u * M₁ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2)) * Real.sqrt d * h ^ 3 := by ring
  rw [hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg d))
    (pow_nonneg hh0.le 3)
  have pA : 0 ≤ γ ^ 2 * Real.sqrt u := by positivity
  have pB : 0 ≤ γ ^ 2 * uldSigma γ u := by positivity
  have pC : 0 ≤ γ * u * Real.sqrt M₁ := by positivity
  linarith only [pA, pB, pC]

/-- General stationary `L_2` bound for the second-order QUICSORT momentum remainder `R_V^{(2)}`. -/
theorem lpNorm_quicsortRemV2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {M₁ M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X V : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hV2 : MemLp V 2 P ∧ lpNorm V 2 P ≤ Real.sqrt (u * d))
    (hV4 : MemLp V 4 P ∧ lpNorm V 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (u * d))
    (hV6 : MemLp V 6 P ∧ lpNorm V 6 P ≤ (15 : ℝ) ^ (1 / 6 : ℝ) * Real.sqrt (u * d))
    (hg2 : MemLp (fun ω ↦ gradient f (X ω)) 2 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 2 P ≤ Real.sqrt (M₁ * d))
    (hg4 : MemLp (fun ω ↦ gradient f (X ω)) 4 P ∧
      lpNorm (fun ω ↦ gradient f (X ω)) 4 P ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (M₁ * d))
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    let h := t₁ - t₀
    let RV2 := fun ω ↦ quicsortRemV2 f γ u h (X ω) (V ω)
      (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω)
    MemLp RV2 2 P ∧ lpNorm RV2 2 P ≤ quicsortRemCV2 γ u M₁ M₂ * d * h ^ 3 := by
  intro h RV2
  have hh0 : 0 < h := sub_pos.mpr hlt
  have hσ : 0 ≤ uldSigma γ u := uldSigma_nonneg
  have hM1 : 0 ≤ M₁ := ha2.nonneg
  have hM2 : 0 ≤ M₂ := ha3.nonneg
  have hV1 := lpNorm_quicsortV1_two hγ.le hu hW hV2 hV4 hV6 t₀ hlt hh1
  have hWK0 := (lpNorm_bmW_sub_twelve_bmK_le hW t₀ hlt hh1).1
  have hWK := lpNorm_sigma_bmW_sub_twelve_bmK_two γ u hW t₀ hlt hh1
  have hu_g := lpNorm_memLp_smul u hg2.1 hg2.2
  rw [abs_of_pos hu, Real.sqrt_mul hM1 d] at hu_g
  have hHV1 := lpNorm_hessian_apply_le_a3 ha2 ha3 hX hV1.1 hV1.2
  have hu_HV1 := lpNorm_memLp_smul u hHV1.1 hHV1.2
  rw [abs_of_pos hu] at hu_HV1
  have hHWK0 := lpNorm_hessian_apply_le_a3 ha2 ha3 hX hWK0.1 hWK0.2
  have hsu_HWK0 := lpNorm_memLp_smul (uldSigma γ u * u) hHWK0.1 hHWK0.2
  rw [abs_of_nonneg (mul_nonneg hσ hu.le)] at hsu_HWK0
  have hI2M := lpNorm_quicsortI2_le ha3 lambdaMinus_pos.le lambdaMinus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hI2P := lpNorm_quicsortI2_le ha3 lambdaPlus_pos.le lambdaPlus_lt_one.le hγ hu hW hX
    hV2 hV4 hV6 t₀ hlt hh1
  have hIT1 := lpNorm_quicsortITilde1_le ha2 hγ hu hW hX hV2 hV4 hV6 hg2 hg4 t₀ hlt hh1
  have hI2M' : MemLp (fun ω ↦ quicsortI2 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI2 f (X ω) (quicsortLMinus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
    simpa only [← quicsortLMinus_def] using hI2M
  have hI2P' : MemLp (fun ω ↦ quicsortI2 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortI2 f (X ω) (quicsortLPlus γ u h (V ω)
        (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
    simpa only [← quicsortLPlus_def] using hI2P
  have hIT1' : MemLp (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ∧
      lpNorm (fun ω ↦ quicsortITilde1 f (X ω)
        (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))
        (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
          (bmK W (t₀ : ℝ) t₁ ω))) 2 P ≤
        (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
    simpa only [← quicsortLPlus_def] using hIT1
  have s1 := lpNorm_memLp_smul (phiFn γ h 0 lambdaPlus) hI2M'.1 hI2M'.2
  have s2 := lpNorm_memLp_smul (phiFn γ h 0 lambdaMinus) hI2P'.1 hI2P'.2
  have s3 := lpNorm_memLp_smul (phiFn γ h 0 lambdaMinus) hIT1'.1 hIT1'.2
  have s12 := lpNorm_memLp_add one_le_two s1.1 s2.1 s1.2 s2.2
  have s123 := lpNorm_memLp_add one_le_two s12.1 s3.1 s12.2 s3.2
  have t6 := lpNorm_memLp_smul ((1 / 2 : ℝ) * u * h) s123.1 s123.2
  have t1 := lpNorm_memLp_smul (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2))
    hV1.1 hV1.2
  have t2 := lpNorm_memLp_smul
    (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)) hWK.1 hWK.2
  have t3 := lpNorm_memLp_smul
    (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
      (-h + (1 / 2 : ℝ) * γ * h ^ 2)) hu_g.1 hu_g.2
  have t4 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * h *
      (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
      phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)) hu_HV1.1 hu_HV1.2
  have t5 := lpNorm_memLp_smul (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
    phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2))
    hsu_HWK0.1 hsu_HWK0.2
  have h12 := lpNorm_memLp_add one_le_two t1.1 t2.1 t1.2 t2.2
  have h123 := lpNorm_memLp_add one_le_two h12.1 t3.1 h12.2 t3.2
  have h1234 := lpNorm_memLp_add one_le_two h123.1 t4.1 h123.2 t4.2
  have h12345 := lpNorm_memLp_add one_le_two h1234.1 t5.1 h1234.2 t5.2
  have hcomb := lpNorm_memLp_sub one_le_two h12345.1 t6.1 h12345.2 t6.2
  have hRV2_eq : RV2 = fun ω ↦
      (phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2)) •
        (V ω + uldSigma γ u • (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
      (phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)) •
        (uldSigma γ u • (bmW W (t₀ : ℝ) t₁ ω - (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) +
      (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
        (-h + (1 / 2 : ℝ) * γ * h ^ 2)) • (u • gradient f (X ω)) +
      (-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)) •
        (u • hessian f (X ω) (V ω + uldSigma γ u •
          (bmH W (t₀ : ℝ) t₁ ω + (6 : ℝ) • bmK W (t₀ : ℝ) t₁ ω))) +
      (-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2)) •
        ((uldSigma γ u * u) • hessian f (X ω) (bmW W (t₀ : ℝ) t₁ ω -
          (12 : ℝ) • bmK W (t₀ : ℝ) t₁ ω)) -
      ((1 / 2 : ℝ) * u * h) • (phiFn γ h 0 lambdaPlus • quicsortI2 f (X ω)
          (quicsortLMinus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) + phiFn γ h 0 lambdaMinus • quicsortI2 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) + phiFn γ h 0 lambdaMinus • quicsortITilde1 f (X ω)
          (quicsortLPlus γ u h (V ω) (bmW W (t₀ : ℝ) t₁ ω) (bmH W (t₀ : ℝ) t₁ ω)
            (bmK W (t₀ : ℝ) t₁ ω)) (quicsortP f γ u h (X ω) (V ω) (bmW W (t₀ : ℝ) t₁ ω)
            (bmH W (t₀ : ℝ) t₁ ω) (bmK W (t₀ : ℝ) t₁ ω))) := by
    funext ω; dsimp only [RV2]; exact quicsortRemV2_def ..
  rw [hRV2_eq]
  refine ⟨hcomb.1, hcomb.2.trans ?_⟩
  have c1 := abs_phiFn_zero_sub_quad_le hγ hh0.le zero_le_one
  rw [one_mul, show (γ * h) ^ 2 / 2 = (1 / 2 : ℝ) * γ ^ 2 * h ^ 2 by ring,
    show (1 / 6 : ℝ) * (γ * h) ^ 3 = (1 / 6 : ℝ) * γ ^ 3 * h ^ 3 by ring] at c1
  have c2 := abs_phiFn_one_1_div_sub_quad_le hγ hh0
  have c3 := abs_phiFn_zero_lambda_sum_sub_lin_le hγ hh0.le
  have c4 := abs_remV2_hess1_le hγ hh0.le
  have c5 := abs_remV2_hess2_le hγ hh0.le
  have b0p := abs_phiFn_zero_le hγ hh0.le lambdaPlus_pos.le
  have b0m := abs_phiFn_zero_le hγ hh0.le lambdaMinus_pos.le
  have hsd := sqrt_nat_le_cast d
  have h1_bd : |phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2)| *
        ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d) ≤
      ((1 / 6 : ℝ) * γ ^ 3 * Real.sqrt u + (7 / 72 : ℝ) * γ ^ 3 * uldSigma γ u) *
        d * h ^ 3 := by
    calc |phiFn γ h 0 1 - (1 - γ * h + (1 / 2 : ℝ) * γ ^ 2 * h ^ 2)| *
          ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d)
        ≤ ((1 / 6 : ℝ) * γ ^ 3 * h ^ 3) *
            ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * (d : ℝ)) := by gcongr
      _ = ((1 / 6 : ℝ) * γ ^ 3 * Real.sqrt u + (7 / 72 : ℝ) * γ ^ 3 * uldSigma γ u) * d * h ^ 3 :=
          by ring
  have h2_bd : |phiFn γ h 1 1 / h - (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2)| *
        ((3 / 2 : ℝ) * uldSigma γ u * Real.sqrt d) ≤
      (1 / 16 : ℝ) * γ ^ 3 * uldSigma γ u * d * h ^ 3 := by
    calc _ ≤ ((1 / 24 : ℝ) * γ ^ 3 * h ^ 3) * ((3 / 2 : ℝ) * uldSigma γ u * (d : ℝ)) := by gcongr
      _ = _ := by ring
  have h3_bd : |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
          (-h + (1 / 2 : ℝ) * γ * h ^ 2)| * (u * (Real.sqrt M₁ * Real.sqrt d)) ≤
      (1 / 6 : ℝ) * γ ^ 2 * u * Real.sqrt M₁ * d * h ^ 3 := by
    calc _ ≤ ((1 / 6 : ℝ) * γ ^ 2 * h ^ 3) * (u * (Real.sqrt M₁ * (d : ℝ))) := by gcongr
      _ = _ := by ring
  have h4_bd : |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) - (-(1 / 2 : ℝ) * h ^ 2)| *
        (u * (M₁ * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * Real.sqrt d))) ≤
      ((1 / 2 : ℝ) * γ * u * Real.sqrt u * M₁ + (7 / 24 : ℝ) * γ * uldSigma γ u * u * M₁) *
        d * h ^ 3 := by
    calc _ ≤ ((1 / 2 : ℝ) * γ * h ^ 3) *
            (u * (M₁ * ((Real.sqrt u + (7 / 12 : ℝ) * uldSigma γ u) * (d : ℝ)))) := by gcongr
      _ = _ := by ring
  have h5_bd : |-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 6 : ℝ) * h ^ 2)| *
        (uldSigma γ u * u * (M₁ * ((3 / 2 : ℝ) * Real.sqrt d))) ≤
      (1 / 8 : ℝ) * γ * uldSigma γ u * u * M₁ * d * h ^ 3 := by
    calc _ ≤ ((1 / 12 : ℝ) * γ * h ^ 3) * (uldSigma γ u * u * (M₁ * ((3 / 2 : ℝ) * (d : ℝ)))) :=
          by gcongr
      _ = _ := by ring
  have h6_bd : |(1 / 2 : ℝ) * u * h| *
        (|phiFn γ h 0 lambdaPlus| * ((1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          |phiFn γ h 0 lambdaMinus| * ((1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          |phiFn γ h 0 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
            (Real.sqrt M₁ + lambdaMinus * M₁ * h *
              (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d)) ≤
      (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 3 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u * h)]
    have hnnA : 0 ≤ (1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by positivity
    have hnnB : 0 ≤ (1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by positivity
    have hnnC : 0 ≤ (1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
        (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d := by
      have := lambdaMinus_pos; positivity
    have s1b := mul_le_mul_of_nonneg_right b0p hnnA
    have s2b := mul_le_mul_of_nonneg_right b0m hnnB
    have s3b : |phiFn γ h 0 lambdaMinus| * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ *
          (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) ≤
        1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
          (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * (d : ℝ)) := by
      calc _ ≤ 1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
              (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * Real.sqrt d) :=
            mul_le_mul_of_nonneg_right b0m hnnC
        _ ≤ _ := by
          gcongr; exact (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (by have := lambdaMinus_pos; positivity))
    have hsum12 : 1 * ((1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) +
          1 * ((1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) =
        (1 / 3 : ℝ) * h ^ 2 * M₂ *
          ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d := by
      linear_combination ((1 / 2 : ℝ) * h ^ 2 * M₂ *
        ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d) *
          lambdaPlus_sq_add_lambdaMinus_sq
    have h_split : (1 / 2 : ℝ) * u * h * ((1 / 3 : ℝ) * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d +
          1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * (d : ℝ))) =
        ((8 / 27 : ℝ) * (u ^ 2 * M₂) + (8 / 9 : ℝ) * (uldSigma γ u * u * Real.sqrt u * M₂) +
          (2 / 3 : ℝ) * (uldSigma γ u ^ 2 * u * M₂) +
          (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) * d * h ^ 3 +
        (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
          lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 4 := by
      have hru : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
      linear_combination ((1 / 6 : ℝ) * u * M₂ * (16 / 9 : ℝ) * d * h ^ 3) * hru
    have hh1' : h ≤ 1 := hh1
    have hlm0 : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
    have hlm_nn : 0 ≤ lambdaMinus := lambdaMinus_pos.le
    have h_bd_terms : (1 / 2 : ℝ) * u * h * ((1 / 3 : ℝ) * h ^ 2 * M₂ *
            ((4 / 3 : ℝ) * Real.sqrt u + 2 * uldSigma γ u) ^ 2 * d +
          1 * ((1 / 3 : ℝ) * u * h ^ 2 * M₁ * (Real.sqrt M₁ + lambdaMinus * M₁ * h *
            (Real.sqrt u + (4 / 3 : ℝ) * uldSigma γ u)) * (d : ℝ))) ≤
        (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 3 := by
      rw [h_split]
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have p1 : 0 ≤ u ^ 2 * M₂ := by positivity
      have p2 : 0 ≤ uldSigma γ u * u * Real.sqrt u * M₂ := by positivity
      have p3 : 0 ≤ uldSigma γ u ^ 2 * u * M₂ := by positivity
      have p4 : 0 ≤ u ^ 2 * M₁ * Real.sqrt M₁ := by positivity
      have p5 : 0 ≤ u ^ 2 * Real.sqrt u * M₁ ^ 2 := by positivity
      have p6 : 0 ≤ uldSigma γ u * u ^ 2 * M₁ ^ 2 := by positivity
      have hh4 : h ^ 4 ≤ h ^ 3 := by
        calc h ^ 4 = h * h ^ 3 := by ring
          _ ≤ 1 * h ^ 3 := mul_le_mul_of_nonneg_right hh1' (pow_nonneg hh0.le 3)
          _ = h ^ 3 := one_mul _
      have hlm1 : lambdaMinus * (1 / 6 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
      have hlm2 : lambdaMinus * (2 / 9 : ℝ) ≤ 1 := by linarith only [hlm0, hlm_nn]
      have q14 : ((8 / 27 : ℝ) * (u ^ 2 * M₂) +
            (8 / 9 : ℝ) * (uldSigma γ u * u * Real.sqrt u * M₂) +
            (2 / 3 : ℝ) * (uldSigma γ u ^ 2 * u * M₂) +
            (1 / 6 : ℝ) * (u ^ 2 * M₁ * Real.sqrt M₁)) * d * h ^ 3 ≤
          (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
            u ^ 2 * M₁ * Real.sqrt M₁) * d * h ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [p1, p2, p3, p4]) hd0)
          (pow_nonneg hh0.le 3)
      have q5 : (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
            lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 4 ≤
          (u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 3 := by
        calc (lambdaMinus * (1 / 6 : ℝ) * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
                lambdaMinus * (2 / 9 : ℝ) * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 4
            ≤ (1 * (u ^ 2 * Real.sqrt u * M₁ ^ 2) +
                1 * (uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 3 := by gcongr
          _ = (u ^ 2 * Real.sqrt u * M₁ ^ 2 + uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 3 := by ring
      exact (add_le_add q14 q5).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1b s2b) s3b)
      (by positivity)).trans (by rw [hsum12]; exact h_bd_terms)
  rw [quicsortRemCV2_def]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
    h4_bd) h5_bd) h6_bd
  refine hsum.trans ?_
  have hr : ((1 / 6 : ℝ) * γ ^ 3 * Real.sqrt u + (7 / 72 : ℝ) * γ ^ 3 * uldSigma γ u) * d *
        h ^ 3 + (1 / 16 : ℝ) * γ ^ 3 * uldSigma γ u * d * h ^ 3 +
      (1 / 6 : ℝ) * γ ^ 2 * u * Real.sqrt M₁ * d * h ^ 3 +
      ((1 / 2 : ℝ) * γ * u * Real.sqrt u * M₁ + (7 / 24 : ℝ) * γ * uldSigma γ u * u * M₁) * d *
        h ^ 3 + (1 / 8 : ℝ) * γ * uldSigma γ u * u * M₁ * d * h ^ 3 +
      (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
        u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
        uldSigma γ u * u ^ 2 * M₁ ^ 2) * d * h ^ 3 =
      ((1 / 6 : ℝ) * (γ ^ 3 * Real.sqrt u) + (23 / 144 : ℝ) * (γ ^ 3 * uldSigma γ u) +
        (1 / 6 : ℝ) * (γ ^ 2 * u * Real.sqrt M₁) + (1 / 2 : ℝ) * (γ * u * Real.sqrt u * M₁) +
        (5 / 12 : ℝ) * (γ * uldSigma γ u * u * M₁) +
        (u ^ 2 * M₂ + uldSigma γ u * u * Real.sqrt u * M₂ + uldSigma γ u ^ 2 * u * M₂ +
          u ^ 2 * M₁ * Real.sqrt M₁ + u ^ 2 * Real.sqrt u * M₁ ^ 2 +
          uldSigma γ u * u ^ 2 * M₁ ^ 2)) * d * h ^ 3 := by ring
  rw [hr]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d))
    (pow_nonneg hh0.le 3)
  have pA : 0 ≤ γ ^ 3 * Real.sqrt u := by positivity
  have pB : 0 ≤ γ ^ 3 * uldSigma γ u := by positivity
  have pC : 0 ≤ γ ^ 2 * u * Real.sqrt M₁ := by positivity
  have pD : 0 ≤ γ * u * Real.sqrt u * M₁ := by positivity
  have pE : 0 ≤ γ * uldSigma γ u * u * M₁ := by positivity
  linarith only [pA, pB, pC, pD, pE]

end GeneralBounds

/-! ### Stationary ULD and `SolvesULD` Specializations (Orders 1 and 2) -/

section QuicsortRemainderOrdersOneTwo

/-- First-order QUICSORT remainder strong `L_2` bounds (`eq:QUICSORT_remainder_strong_bounds_1`). -/
theorem quicsort_remainder_strong_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    (MemLp (fun ω ↦ quicsortRemX1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) ∧
    (MemLp (fun ω ↦ quicsortRemV1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) := by
  have hs := stationary_uld_lp_hypotheses ha1 ha2 hγ.le hu hW hz₀ hind ht₀
  let t₀' : ℝ≥0 := ⟨t₀, ht₀⟩
  exact ⟨lpNorm_quicsortRemX1_le ha2 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1,
    lpNorm_quicsortRemV1_le ha2 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1⟩

/-- First-order QUICSORT remainder weak bounds (`eq:QUICSORT_remainder_weak_bounds_1`). -/
theorem quicsort_remainder_weak_bounds_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    ‖∫ ω, quicsortRemX1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 ∧
    ‖∫ ω, quicsortRemV1 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := quicsort_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt hh1
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

/-- Second-order QUICSORT remainder strong `L_2` bounds
(`eq:QUICSORT_remainder_strong_bounds_2`). -/
theorem quicsort_remainder_strong_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    (MemLp (fun ω ↦ quicsortRemX2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3) ∧
    (MemLp (fun ω ↦ quicsortRemV2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
          (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3) := by
  have hs := stationary_uld_lp_hypotheses ha1 ha2 hγ.le hu hW hz₀ hind ht₀
  let t₀' : ℝ≥0 := ⟨t₀, ht₀⟩
  exact ⟨lpNorm_quicsortRemX2_le ha2 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1,
    lpNorm_quicsortRemV2_le ha2 ha3 hγ hu hW hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      hs.2.2.2.2.1 hs.2.2.2.2.2 t₀' hlt hh1⟩

/-- Second-order QUICSORT remainder weak bounds (`eq:QUICSORT_remainder_weak_bounds_2`). -/
theorem quicsort_remainder_weak_bounds_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) :
    ‖∫ ω, quicsortRemX2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3 ∧
    ‖∫ ω, quicsortRemV2 f γ u (t₁ - t₀) (uldPos f γ u W x₀ v₀ t₀ ω)
        (uldVel f γ u W x₀ v₀ t₀ ω) (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := quicsort_remainder_strong_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt hh1
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

/-- `SolvesULD` form of `eq:QUICSORT_remainder_strong_bounds_1`. -/
theorem SolvesULD.quicsort_remainder_strong_bounds_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ quicsortRemX1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) ∧
    (MemLp (fun ω ↦ quicsortRemV1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2) := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have hmem : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have hx : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 hmem
  have hv : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 hmem
  rw [hx, hv]
  exact Papers.arxiv_2508_16485.quicsort_remainder_strong_bounds_one
    ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt hh1

/-- `SolvesULD` form of `eq:QUICSORT_remainder_weak_bounds_1`. -/
theorem SolvesULD.quicsort_remainder_weak_bounds_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, quicsortRemX1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 ∧
    ‖∫ ω, quicsortRemV1 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV1 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := hsol.quicsort_remainder_strong_bounds_one ha1 ha2 hγ hu hW hz₀ hind ht₀ hlt
    hh1 ht₁
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

/-- `SolvesULD` form of `eq:QUICSORT_remainder_strong_bounds_2`. -/
theorem SolvesULD.quicsort_remainder_strong_bounds_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    (MemLp (fun ω ↦ quicsortRemX2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemX2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3) ∧
    (MemLp (fun ω ↦ quicsortRemV2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ∧
      lpNorm (fun ω ↦ quicsortRemV2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
          (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω)) 2 P ≤
        quicsortRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3) := by
  have hsol_flow := solvesULD_uldPos_uldVel T ha2 γ u hW.continuous_path x₀ v₀
  have hmem : t₀ ∈ Icc 0 T := ⟨ht₀, hlt.le.trans ht₁⟩
  have hx : x t₀ = uldPos f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).1 hmem
  have hv : v t₀ = uldVel f γ u W x₀ v₀ t₀ :=
    funext fun ω ↦ (eqOn_of_solvesULD ha2 γ u hsol hsol_flow ω).2 hmem
  rw [hx, hv]
  exact Papers.arxiv_2508_16485.quicsort_remainder_strong_bounds_two
    ha1 ha2 ha3 hγ hu hW hz₀ hind ht₀ hlt hh1

/-- `SolvesULD` form of `eq:QUICSORT_remainder_weak_bounds_2`. -/
theorem SolvesULD.quicsort_remainder_weak_bounds_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f) (ha3 : HasPotentialA3 M₂ f)
    {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {x v : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesULD T f γ u W x₀ v₀ x v)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hind : IndepFun (fun ω ↦ (x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hh1 : t₁ - t₀ ≤ 1) (ht₁ : t₁ ≤ T) :
    ‖∫ ω, quicsortRemX2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCX2 γ u M₁ * Real.sqrt d * (t₁ - t₀) ^ 3 ∧
    ‖∫ ω, quicsortRemV2 f γ u (t₁ - t₀) (x t₀ ω) (v t₀ ω)
        (bmW W t₀ t₁ ω) (bmH W t₀ t₁ ω) (bmK W t₀ t₁ ω) ∂P‖ ≤
      quicsortRemCV2 γ u M₁ M₂ * d * (t₁ - t₀) ^ 3 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨hx, hv⟩ := hsol.quicsort_remainder_strong_bounds_two ha1 ha2 ha3 hγ hu hW hz₀ hind
    ht₀ hlt hh1 ht₁
  exact ⟨(norm_integral_le_lpNorm_two hx.1).trans hx.2,
    (norm_integral_le_lpNorm_two hv.1).trans hv.2⟩

end QuicsortRemainderOrdersOneTwo

end Papers.arxiv_2508_16485

end
