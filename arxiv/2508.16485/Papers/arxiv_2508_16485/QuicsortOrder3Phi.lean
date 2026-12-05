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

public import Papers.arxiv_2508_16485.QuicsortRemainderBounds

/-!
# Order-3 `phiFn` Taylor Remainder Estimates for QUICSORT

This module proves the scalar `phiFn` coefficient remainder bounds needed for the third-order
strong `L_2` QUICSORT position and momentum remainder bounds (`thm:QUICSORT_remainder_bounds`
in Appendix C of `arXiv:2508.16485v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».lambdaPlus_pow4_add_lambdaMinus_pow4`: `λ₊^4 + λ₋^4 = 7 / 18`.
* `Papers.«arxiv-2508.16485».abs_phiFn_two_1_div_sub_cubic_le`,
  `Papers.«arxiv-2508.16485».abs_phiFn_one_1_div_sub_cubic_le`,
  `Papers.«arxiv-2508.16485».abs_phiFn_one_lambda_sum_sub_cubic_le`,
  `Papers.«arxiv-2508.16485».abs_phiFn_zero_lambda_sum_sub_quad_le`,
  `Papers.«arxiv-2508.16485».abs_remX3_hess1_le`,
  `Papers.«arxiv-2508.16485».abs_remX3_hess2_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_hess1_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_hess2_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_hessgrad_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_td_vv_sub_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_td_hk_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_td_vwk_sub_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_td_hkwk_le`,
  `Papers.«arxiv-2508.16485».abs_remV3_td_wkwk_le`: order-3 `phiFn` coefficient estimates.

## Source correspondence

* Appendix C (`thm:QUICSORT_remainder_bounds`, lines 1734–1804) of `arXiv:2508.16485v1`.

## Formalization notes

None (uses exact `phiFn` expansions matching the repaired `quicsortRemV3` coefficients).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open Real

/-! ### `phiFn` Scalar Helpers for Order 3 -/

section PhiHelpers

/-- Fourth power sum `λ₊ ^ 4 + λ₋ ^ 4 = 7 / 18` of the QUICSORT quadrature weights. -/
theorem lambdaPlus_pow4_add_lambdaMinus_pow4 :
    lambdaPlus ^ 4 + lambdaMinus ^ 4 = (7 / 18 : ℝ) := by
  have hsq : lambdaPlus ^ 2 + lambdaMinus ^ 2 = (2 / 3 : ℝ) := lambdaPlus_sq_add_lambdaMinus_sq
  have hmul : lambdaPlus * lambdaMinus = (1 / 6 : ℝ) := lambdaPlus_mul_lambdaMinus
  linear_combination (lambdaPlus ^ 2 + lambdaMinus ^ 2 + 2 / 3) * hsq -
    2 * (lambdaPlus * lambdaMinus + 1 / 6) * hmul

/-- Order-3 estimate for `φ₂(1) / h - (h / 2 - γ h² / 6 + γ² h³ / 24)`. -/
theorem abs_phiFn_two_1_div_sub_cubic_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 2 1 / h -
        ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 + (1 / 24 : ℝ) * γ ^ 2 * h ^ 3)| ≤
      (1 / 120 : ℝ) * γ ^ 3 * h ^ 4 := by
  have hb := abs_phiFn_two_sub_quartic_le hγ hh.le zero_le_one
  have hid : phiFn γ h 2 1 / h -
        ((1 / 2 : ℝ) * h - (1 / 6 : ℝ) * γ * h ^ 2 + (1 / 24 : ℝ) * γ ^ 2 * h ^ 3) =
      (phiFn γ h 2 1 - ((1 / 2 : ℝ) * 1 ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ * 1 ^ 3 * h ^ 3 +
        (1 / 24 : ℝ) * γ ^ 2 * 1 ^ 4 * h ^ 4)) / h := by
    field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

/-- Order-3 estimate for `φ₁(1) / h - (1 - γ h / 2 + γ² h² / 6 - γ³ h³ / 24)`. -/
theorem abs_phiFn_one_1_div_sub_cubic_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |phiFn γ h 1 1 / h -
        (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
          (1 / 24 : ℝ) * γ ^ 3 * h ^ 3)| ≤
      (1 / 120 : ℝ) * γ ^ 4 * h ^ 4 := by
  have hb := abs_phiFn_one_sub_quartic_le hγ hh.le zero_le_one
  have hid : phiFn γ h 1 1 / h -
        (1 - (1 / 2 : ℝ) * γ * h + (1 / 6 : ℝ) * γ ^ 2 * h ^ 2 -
          (1 / 24 : ℝ) * γ ^ 3 * h ^ 3) =
      (phiFn γ h 1 1 - (1 * h - (1 / 2 : ℝ) * γ * 1 ^ 2 * h ^ 2 +
        (1 / 6 : ℝ) * γ ^ 2 * 1 ^ 3 * h ^ 3 - (1 / 24 : ℝ) * γ ^ 3 * 1 ^ 4 * h ^ 4)) / h := by
    field_simp
  rw [hid, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  exact hb.trans_eq (by ring)

/-- Order-3 estimate for `-(h / 2) (φ₁(λ₊) + φ₁(λ₋)) - (-h² / 2 + γ h³ / 6)`. -/
theorem abs_phiFn_one_lambda_sum_sub_cubic_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3)| ≤
      (1 / 24 : ℝ) * γ ^ 2 * h ^ 4 := by
  have hp := abs_phiFn_one_sub_quad_le hγ hh lambdaPlus_pos.le
  have hm := abs_phiFn_one_sub_quad_le hγ hh lambdaMinus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 1 lambdaPlus + phiFn γ h 1 lambdaMinus) -
        (-(1 / 2 : ℝ) * h ^ 2 + (1 / 6 : ℝ) * γ * h ^ 3) =
      -(1 / 2 : ℝ) * h *
        ((phiFn γ h 1 lambdaPlus - (lambdaPlus * h - (1 / 2 : ℝ) * γ * lambdaPlus ^ 2 * h ^ 2)) +
          (phiFn γ h 1 lambdaMinus -
            (lambdaMinus * h - (1 / 2 : ℝ) * γ * lambdaMinus ^ 2 * h ^ 2))) := by
    linear_combination -(1 / 2 : ℝ) * h ^ 2 * lambdaPlus_add_lambdaMinus +
      (1 / 4 : ℝ) * γ * h ^ 3 * lambdaPlus_sq_add_lambdaMinus_sq
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hcb : (1 / 6 : ℝ) * γ ^ 2 * lambdaPlus ^ 3 * h ^ 3 +
      (1 / 6 : ℝ) * γ ^ 2 * lambdaMinus ^ 3 * h ^ 3 = (1 / 12 : ℝ) * γ ^ 2 * h ^ 3 := by
    linear_combination (1 / 6 : ℝ) * γ ^ 2 * h ^ 3 * lambdaPlus_cube_add_lambdaMinus_cube
  have hsum : |(phiFn γ h 1 lambdaPlus -
        (lambdaPlus * h - (1 / 2 : ℝ) * γ * lambdaPlus ^ 2 * h ^ 2)) +
      (phiFn γ h 1 lambdaMinus -
        (lambdaMinus * h - (1 / 2 : ℝ) * γ * lambdaMinus ^ 2 * h ^ 2))| ≤
      (1 / 12 : ℝ) * γ ^ 2 * h ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    linarith [hp, hm, hcb]
  calc -(-(1 / 2 : ℝ)) * h * _
      ≤ (1 / 2 : ℝ) * h * ((1 / 12 : ℝ) * γ ^ 2 * h ^ 3) := by
          gcongr; norm_num
    _ = (1 / 24 : ℝ) * γ ^ 2 * h ^ 4 := by ring

/-- Order-3 estimate for `-(h / 2) (φ₀(λ₊) + φ₀(λ₋)) - (-h + γ h² / 2 - γ² h³ / 6)`. -/
theorem abs_phiFn_zero_lambda_sum_sub_quad_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
        (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3)| ≤
      (1 / 24 : ℝ) * γ ^ 3 * h ^ 4 := by
  have hp := abs_phiFn_zero_sub_quad_le hγ hh lambdaPlus_pos.le
  have hm := abs_phiFn_zero_sub_quad_le hγ hh lambdaMinus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus + phiFn γ h 0 lambdaMinus) -
        (-h + (1 / 2 : ℝ) * γ * h ^ 2 - (1 / 6 : ℝ) * γ ^ 2 * h ^ 3) =
      -(1 / 2 : ℝ) * h *
        ((phiFn γ h 0 lambdaPlus - (1 - lambdaPlus * γ * h + (lambdaPlus * γ * h) ^ 2 / 2)) +
          (phiFn γ h 0 lambdaMinus -
            (1 - lambdaMinus * γ * h + (lambdaMinus * γ * h) ^ 2 / 2))) := by
    linear_combination (1 / 2 : ℝ) * γ * h ^ 2 * lambdaPlus_add_lambdaMinus -
      (1 / 4 : ℝ) * γ ^ 2 * h ^ 3 * lambdaPlus_sq_add_lambdaMinus_sq
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have hcb : (1 / 6 : ℝ) * (lambdaPlus * γ * h) ^ 3 + (1 / 6 : ℝ) * (lambdaMinus * γ * h) ^ 3 =
      (1 / 12 : ℝ) * γ ^ 3 * h ^ 3 := by
    linear_combination (1 / 6 : ℝ) * γ ^ 3 * h ^ 3 * lambdaPlus_cube_add_lambdaMinus_cube
  have hsum : |(phiFn γ h 0 lambdaPlus - (1 - lambdaPlus * γ * h + (lambdaPlus * γ * h) ^ 2 / 2)) +
        (phiFn γ h 0 lambdaMinus -
          (1 - lambdaMinus * γ * h + (lambdaMinus * γ * h) ^ 2 / 2))| ≤
      (1 / 12 : ℝ) * γ ^ 3 * h ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    linarith [hp, hm, hcb]
  calc -(-(1 / 2 : ℝ)) * h * _
      ≤ (1 / 2 : ℝ) * h * ((1 / 12 : ℝ) * γ ^ 3 * h ^ 3) := by
          gcongr; norm_num
    _ = (1 / 24 : ℝ) * γ ^ 3 * h ^ 4 := by ring

/-- Order-3 position remainder coefficient estimate for `-h φ₁(λ₊) φ₁(λ₋) - (-h³ / 6)`. -/
theorem abs_remX3_hess1_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3)| ≤
      (1 / 12 : ℝ) * γ * h ^ 4 := by
  have bp := abs_phiFn_one_le hγ hh lambdaPlus_pos.le
  have dp := abs_phiFn_one_sub_linear_le hγ hh lambdaPlus_pos.le
  have dm := abs_phiFn_one_sub_linear_le hγ hh lambdaMinus_pos.le
  have hid : -h * phiFn γ h 1 lambdaPlus * phiFn γ h 1 lambdaMinus - (-(1 / 6 : ℝ) * h ^ 3) =
      -h * (phiFn γ h 1 lambdaPlus * (phiFn γ h 1 lambdaMinus - lambdaMinus * h) +
        (phiFn γ h 1 lambdaPlus - lambdaPlus * h) * (lambdaMinus * h)) := by
    linear_combination -h ^ 3 * lambdaPlus_mul_lambdaMinus
  rw [hid, abs_mul, abs_neg, abs_of_nonneg hh]
  have h1 := mul_le_mul bp dm (abs_nonneg _) (mul_nonneg lambdaPlus_pos.le hh)
  have h2 := mul_le_mul_of_nonneg_right dp (mul_nonneg lambdaMinus_pos.le hh)
  have hsum_eq : (lambdaPlus * h) * ((1 / 2 : ℝ) * γ * lambdaMinus ^ 2 * h ^ 2) +
      ((1 / 2 : ℝ) * γ * lambdaPlus ^ 2 * h ^ 2) * (lambdaMinus * h) =
      (1 / 12 : ℝ) * γ * h ^ 3 := by
    linear_combination (1 / 2 : ℝ) * γ * h ^ 3 *
      (lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus + lambdaPlus_mul_lambdaMinus)
  have htri : |phiFn γ h 1 lambdaPlus * (phiFn γ h 1 lambdaMinus - lambdaMinus * h) +
        (phiFn γ h 1 lambdaPlus - lambdaPlus * h) * (lambdaMinus * h)| ≤
      (1 / 12 : ℝ) * γ * h ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg lambdaMinus_pos.le hh)]
    linarith [h1, h2, hsum_eq]
  exact (mul_le_mul_of_nonneg_left htri hh).trans_eq (by ring)

/-- Order-3 position remainder coefficient estimate for
`-(1 / 2) (φ₁(λ₊) φ₂(λ₋) + φ₁(λ₋) φ₂(λ₊)) - (-h³ / 24)`. -/
theorem abs_remX3_hess2_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3)| ≤
      (7 / 432 : ℝ) * γ * h ^ 4 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 1 a * phiFn γ h 2 b - (1 / 2 : ℝ) * a * b ^ 2 * h ^ 3| ≤
        ((1 / 6 : ℝ) * a * b ^ 3 + (1 / 4 : ℝ) * a ^ 2 * b ^ 2) * γ * h ^ 4 := by
    intro a b ha hb
    have ha1 := abs_phiFn_one_le hγ hh ha
    have d1 := abs_phiFn_one_sub_linear_le hγ hh ha
    have d2 := abs_phiFn_two_sub_quad_le hγ hh hb
    have hid : phiFn γ h 1 a * phiFn γ h 2 b - (1 / 2 : ℝ) * a * b ^ 2 * h ^ 3 =
        phiFn γ h 1 a * (phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
          (phiFn γ h 1 a - a * h) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)]
    have p1 := mul_le_mul ha1 d2 (abs_nonneg _) (mul_nonneg ha hh)
    have p2 := mul_le_mul_of_nonneg_right d1 (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)
    linarith [show (a * h) * ((1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3) +
        ((1 / 2 : ℝ) * γ * a ^ 2 * h ^ 2) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) =
      ((1 / 6 : ℝ) * a * b ^ 3 + (1 / 4 : ℝ) * a ^ 2 * b ^ 2) * γ * h ^ 4 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) * (phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus) - (-(1 / 24 : ℝ) * h ^ 3) =
      -(1 / 2 : ℝ) *
        ((phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus -
            (1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2 * h ^ 3) +
          (phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus -
            (1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2 * h ^ 3)) := by
    linear_combination -(1 / 4 : ℝ) * h ^ 3 *
      (lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus + lambdaPlus_mul_lambdaMinus)
  have hc : ((1 / 6 : ℝ) * lambdaPlus * lambdaMinus ^ 3 +
        (1 / 4 : ℝ) * lambdaPlus ^ 2 * lambdaMinus ^ 2) +
      ((1 / 6 : ℝ) * lambdaMinus * lambdaPlus ^ 3 +
        (1 / 4 : ℝ) * lambdaMinus ^ 2 * lambdaPlus ^ 2) = 7 / 216 := by
    have h1 := lambdaPlus_sq_add_lambdaMinus_sq
    have h2 := lambdaPlus_mul_lambdaMinus
    linear_combination (1 / 6 : ℝ) * (lambdaPlus * lambdaMinus * h1 +
      (2 / 3 : ℝ) * h2) + (1 / 2 : ℝ) * (lambdaPlus * lambdaMinus + 1 / 6) * h2
  rw [hid, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have htri := (abs_add_le _ _).trans (add_le_add p1 p2)
  have htri' : |(phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaMinus -
          (1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2 * h ^ 3) +
        (phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaPlus -
          (1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2 * h ^ 3)| ≤
      (7 / 216 : ℝ) * γ * h ^ 4 := by
    refine htri.trans_eq ?_
    linear_combination γ * h ^ 4 * hc
  calc -(-(1 / 2 : ℝ)) * _
      ≤ (1 / 2 : ℝ) * ((7 / 216 : ℝ) * γ * h ^ 4) := by gcongr; norm_num
    _ = (7 / 432 : ℝ) * γ * h ^ 4 := by ring

/-- Order-3 momentum remainder coefficient estimate for
`-(h / 2) (φ₀(λ₊) φ₁(λ₋) + φ₀(λ₋) φ₁(λ₊)) - (-h² / 2 + γ h³ / 3)`. -/
theorem abs_remV3_hess1_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
        (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3)| ≤
      (1 / 8 : ℝ) * γ ^ 2 * h ^ 4 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 1 b - (b * h - (a * b + (1 / 2 : ℝ) * b ^ 2) * γ * h ^ 2)| ≤
        ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 2 : ℝ) * a ^ 2 * b + (1 / 6 : ℝ) * b ^ 3) *
          γ ^ 2 * h ^ 3 := by
    intro a b ha hb
    have h0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have h0l := abs_phiFn_zero_sub_linear_le hγ hh ha
    have h1 := abs_phiFn_one_sub_linear_le hγ hh hb
    have h1q := abs_phiFn_one_sub_quad_le hγ hh hb
    have hid : phiFn γ h 0 a * phiFn γ h 1 b -
          (b * h - (a * b + (1 / 2 : ℝ) * b ^ 2) * γ * h ^ 2) =
        (phiFn γ h 0 a - 1) * (phiFn γ h 1 b - b * h) +
          (phiFn γ h 0 a - (1 - a * γ * h)) * (b * h) +
          (phiFn γ h 1 b - (b * h - (1 / 2 : ℝ) * γ * b ^ 2 * h ^ 2)) := by ring
    rw [hid]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hb hh)]
    have p1 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul_of_nonneg_right h0l (mul_nonneg hb hh)
    linarith [h1q, show (a * γ * h) * ((1 / 2 : ℝ) * γ * b ^ 2 * h ^ 2) +
        ((1 / 2 : ℝ) * (a * γ * h) ^ 2) * (b * h) + (1 / 6 : ℝ) * γ ^ 2 * b ^ 3 * h ^ 3 =
      ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 2 : ℝ) * a ^ 2 * b + (1 / 6 : ℝ) * b ^ 3) *
        γ ^ 2 * h ^ 3 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus) -
        (-(1 / 2 : ℝ) * h ^ 2 + (1 / 3 : ℝ) * γ * h ^ 3) =
      -(1 / 2 : ℝ) * h *
        ((phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus -
            (lambdaMinus * h - (lambdaPlus * lambdaMinus + (1 / 2 : ℝ) * lambdaMinus ^ 2) *
              γ * h ^ 2)) +
          (phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus -
            (lambdaPlus * h - (lambdaMinus * lambdaPlus + (1 / 2 : ℝ) * lambdaPlus ^ 2) *
              γ * h ^ 2))) := by
    linear_combination -(1 / 2 : ℝ) * h ^ 2 * lambdaPlus_add_lambdaMinus +
      (1 / 2 : ℝ) * γ * h ^ 3 *
        (2 * lambdaPlus_mul_lambdaMinus + (1 / 2 : ℝ) * lambdaPlus_sq_add_lambdaMinus_sq)
  have hc : ((1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2 +
        (1 / 2 : ℝ) * lambdaPlus ^ 2 * lambdaMinus + (1 / 6 : ℝ) * lambdaMinus ^ 3) +
      ((1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2 +
        (1 / 2 : ℝ) * lambdaMinus ^ 2 * lambdaPlus + (1 / 6 : ℝ) * lambdaPlus ^ 3) = 1 / 4 := by
    linear_combination lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus +
      lambdaPlus_mul_lambdaMinus + (1 / 6 : ℝ) * lambdaPlus_cube_add_lambdaMinus_cube
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hh]
  have htri : |(_ + _)| ≤ (1 / 4 : ℝ) * γ ^ 2 * h ^ 3 :=
    ((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq (by linear_combination γ ^ 2 * h ^ 3 * hc)
  calc -(-(1 / 2 : ℝ)) * h * _
      ≤ (1 / 2 : ℝ) * h * ((1 / 4 : ℝ) * γ ^ 2 * h ^ 3) := by gcongr; norm_num
    _ = (1 / 8 : ℝ) * γ ^ 2 * h ^ 4 := by ring

/-- Order-3 momentum remainder coefficient estimate for
`-(1 / 2) (φ₀(λ₊) φ₂(λ₋) + φ₀(λ₋) φ₂(λ₊)) - (-h² / 6 + γ h³ / 12)`. -/
theorem abs_remV3_hess2_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
        (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3)| ≤
      (7 / 288 : ℝ) * γ ^ 2 * h ^ 4 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 2 b -
          ((1 / 2 : ℝ) * b ^ 2 * h ^ 2 -
            ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 6 : ℝ) * b ^ 3) * γ * h ^ 3)| ≤
        ((1 / 6 : ℝ) * a * b ^ 3 + (1 / 4 : ℝ) * a ^ 2 * b ^ 2 + (1 / 24 : ℝ) * b ^ 4) *
          γ ^ 2 * h ^ 4 := by
    intro a b ha hb
    have h0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have h0l := abs_phiFn_zero_sub_linear_le hγ hh ha
    have h2 := abs_phiFn_two_sub_quad_le hγ hh hb
    have h2c := abs_phiFn_two_sub_cubic_le hγ hh hb
    have hid : phiFn γ h 0 a * phiFn γ h 2 b -
          ((1 / 2 : ℝ) * b ^ 2 * h ^ 2 -
            ((1 / 2 : ℝ) * a * b ^ 2 + (1 / 6 : ℝ) * b ^ 3) * γ * h ^ 3) =
        (phiFn γ h 0 a - 1) * (phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
          (phiFn γ h 0 a - (1 - a * γ * h)) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
          (phiFn γ h 2 b - ((1 / 2 : ℝ) * b ^ 2 * h ^ 2 - (1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3)) := by
      ring
    rw [hid]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)]
    have p1 := mul_le_mul h0 h2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul_of_nonneg_right h0l (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)
    linarith [h2c, show (a * γ * h) * ((1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3) +
        ((1 / 2 : ℝ) * (a * γ * h) ^ 2) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
        (1 / 24 : ℝ) * γ ^ 2 * b ^ 4 * h ^ 4 =
      ((1 / 6 : ℝ) * a * b ^ 3 + (1 / 4 : ℝ) * a ^ 2 * b ^ 2 + (1 / 24 : ℝ) * b ^ 4) *
        γ ^ 2 * h ^ 4 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) * (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus) -
        (-(1 / 6 : ℝ) * h ^ 2 + (1 / 12 : ℝ) * γ * h ^ 3) =
      -(1 / 2 : ℝ) *
        ((phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus -
            ((1 / 2 : ℝ) * lambdaMinus ^ 2 * h ^ 2 -
              ((1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 2 + (1 / 6 : ℝ) * lambdaMinus ^ 3) *
                γ * h ^ 3)) +
          (phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus -
            ((1 / 2 : ℝ) * lambdaPlus ^ 2 * h ^ 2 -
              ((1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 2 + (1 / 6 : ℝ) * lambdaPlus ^ 3) *
                γ * h ^ 3))) := by
    linear_combination -(1 / 4 : ℝ) * h ^ 2 * lambdaPlus_sq_add_lambdaMinus_sq +
      (1 / 2 : ℝ) * γ * h ^ 3 *
        ((1 / 2 : ℝ) * (lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus +
            lambdaPlus_mul_lambdaMinus) + (1 / 6 : ℝ) * lambdaPlus_cube_add_lambdaMinus_cube)
  have hc : ((1 / 6 : ℝ) * lambdaPlus * lambdaMinus ^ 3 +
        (1 / 4 : ℝ) * lambdaPlus ^ 2 * lambdaMinus ^ 2 + (1 / 24 : ℝ) * lambdaMinus ^ 4) +
      ((1 / 6 : ℝ) * lambdaMinus * lambdaPlus ^ 3 +
        (1 / 4 : ℝ) * lambdaMinus ^ 2 * lambdaPlus ^ 2 + (1 / 24 : ℝ) * lambdaPlus ^ 4) =
      7 / 144 := by
    have h1 := lambdaPlus_sq_add_lambdaMinus_sq
    have h2 := lambdaPlus_mul_lambdaMinus
    linear_combination (1 / 6 : ℝ) * (lambdaPlus * lambdaMinus * h1 + (2 / 3 : ℝ) * h2) +
      (1 / 2 : ℝ) * (lambdaPlus * lambdaMinus + 1 / 6) * h2 +
      (1 / 24 : ℝ) * lambdaPlus_pow4_add_lambdaMinus_pow4
  rw [hid, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have htri : |(_ + _)| ≤ (7 / 144 : ℝ) * γ ^ 2 * h ^ 4 :=
    ((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq (by linear_combination γ ^ 2 * h ^ 4 * hc)
  calc -(-(1 / 2 : ℝ)) * _
      ≤ (1 / 2 : ℝ) * ((7 / 144 : ℝ) * γ ^ 2 * h ^ 4) := by gcongr; norm_num
    _ = (7 / 288 : ℝ) * γ ^ 2 * h ^ 4 := by ring

/-- Order-3 momentum remainder coefficient estimate for
`(h² / 2) φ₀(λ₋) φ₁(1 / 3) - h³ / 6`. -/
theorem abs_remV3_hessgrad_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |(1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
        (1 / 6 : ℝ) * h ^ 3| ≤
      (1 / 4 : ℝ) * γ * h ^ 4 := by
  have b0 := abs_phiFn_zero_le hγ hh lambdaMinus_pos.le
  have d0 := abs_phiFn_zero_sub_one_le hγ hh lambdaMinus_pos.le
  have d1 := abs_phiFn_one_sub_linear_le hγ hh (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hid : (1 / 2 : ℝ) * h ^ 2 * phiFn γ h 0 lambdaMinus * phiFn γ h 1 (1 / 3 : ℝ) -
        (1 / 6 : ℝ) * h ^ 3 =
      (1 / 2 : ℝ) * h ^ 2 *
        (phiFn γ h 0 lambdaMinus * (phiFn γ h 1 (1 / 3 : ℝ) - (1 / 3 : ℝ) * h) +
          (phiFn γ h 0 lambdaMinus - 1) * ((1 / 3 : ℝ) * h)) := by ring
  rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * h ^ 2)]
  have p1 := mul_le_mul b0 d1 (abs_nonneg _) zero_le_one
  have p2 := mul_le_mul_of_nonneg_right d0 (by positivity : 0 ≤ (1 / 3 : ℝ) * h)
  have hlm : lambdaMinus ≤ 1 := lambdaMinus_lt_one.le
  have htri : |phiFn γ h 0 lambdaMinus * (phiFn γ h 1 (1 / 3 : ℝ) - (1 / 3 : ℝ) * h) +
        (phiFn γ h 0 lambdaMinus - 1) * ((1 / 3 : ℝ) * h)| ≤
      (1 / 2 : ℝ) * γ * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 3 : ℝ) * h)]
    have hcoeff : lambdaMinus * (1 / 3 : ℝ) ≤ 1 / 3 :=
      mul_le_of_le_one_left (by norm_num) hlm
    nlinarith [mul_nonneg hγ.le (sq_nonneg h)]
  exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)

/-- Order-3 third-derivative coefficient estimate for
`-(h / 4) (φ₀(λ₊) φ₁(λ₋)² + φ₀(λ₋) φ₁(λ₊)²) - (-h³ / 6)`. -/
theorem abs_remV3_td_vv_sub_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 4 : ℝ) * h *
          (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) -
        (-(1 / 6 : ℝ) * h ^ 3)| ≤
      (1 / 6 : ℝ) * γ * h ^ 4 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 1 b ^ 2 - b ^ 2 * h ^ 2| ≤
        (b ^ 3 + a * b ^ 2) * γ * h ^ 3 := by
    intro a b ha hb
    have h0 := abs_phiFn_zero_le hγ hh ha
    have d0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have b1 := abs_phiFn_one_le hγ hh hb
    have d1 := abs_phiFn_one_sub_linear_le hγ hh hb
    have hsq : |phiFn γ h 1 b ^ 2 - b ^ 2 * h ^ 2| ≤ γ * b ^ 3 * h ^ 3 := by
      rw [show phiFn γ h 1 b ^ 2 - b ^ 2 * h ^ 2 =
          (phiFn γ h 1 b - b * h) * (phiFn γ h 1 b + b * h) by ring, abs_mul]
      have had : |phiFn γ h 1 b + b * h| ≤ 2 * b * h := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg hb hh)]
        linarith
      exact (mul_le_mul d1 had (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hid : phiFn γ h 0 a * phiFn γ h 1 b ^ 2 - b ^ 2 * h ^ 2 =
        phiFn γ h 0 a * (phiFn γ h 1 b ^ 2 - b ^ 2 * h ^ 2) +
          (phiFn γ h 0 a - 1) * (b ^ 2 * h ^ 2) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b ^ 2 * h ^ 2)]
    have p1 := mul_le_mul h0 hsq (abs_nonneg _) zero_le_one
    have p2 := mul_le_mul_of_nonneg_right d0 (by positivity : 0 ≤ b ^ 2 * h ^ 2)
    linarith [show 1 * (γ * b ^ 3 * h ^ 3) + (a * γ * h) * (b ^ 2 * h ^ 2) =
      (b ^ 3 + a * b ^ 2) * γ * h ^ 3 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 4 : ℝ) * h * (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2) - (-(1 / 6 : ℝ) * h ^ 3) =
      -(1 / 4 : ℝ) * h *
        ((phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 - lambdaMinus ^ 2 * h ^ 2) +
          (phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2 - lambdaPlus ^ 2 * h ^ 2)) := by
    linear_combination -(1 / 4 : ℝ) * h ^ 3 * lambdaPlus_sq_add_lambdaMinus_sq
  have hc : (lambdaMinus ^ 3 + lambdaPlus * lambdaMinus ^ 2) +
      (lambdaPlus ^ 3 + lambdaMinus * lambdaPlus ^ 2) = 2 / 3 := by
    linear_combination lambdaPlus_cube_add_lambdaMinus_cube +
      lambdaPlus * lambdaMinus * lambdaPlus_add_lambdaMinus + lambdaPlus_mul_lambdaMinus
  rw [hid, abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0), abs_of_nonneg hh]
  have htri : |(_ + _)| ≤ (2 / 3 : ℝ) * γ * h ^ 3 :=
    ((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq (by linear_combination γ * h ^ 3 * hc)
  calc -(-(1 / 4 : ℝ)) * h * _
      ≤ (1 / 4 : ℝ) * h * ((2 / 3 : ℝ) * γ * h ^ 3) := by gcongr; norm_num
    _ = (1 / 6 : ℝ) * γ * h ^ 4 := by ring

/-- Order-3 third-derivative coefficient bound
`|(h / 4) (φ₀(λ₊) φ₁(λ₋)² + φ₀(λ₋) φ₁(λ₊)²)| ≤ h³ / 6`. -/
theorem abs_remV3_td_hk_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 4 : ℝ) * h *
        (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2)| ≤
      (1 / 6 : ℝ) * h ^ 3 := by
  have b0p := abs_phiFn_zero_le hγ hh lambdaPlus_pos.le
  have b0m := abs_phiFn_zero_le hγ hh lambdaMinus_pos.le
  have b1p := abs_phiFn_one_le hγ hh lambdaPlus_pos.le
  have b1m := abs_phiFn_one_le hγ hh lambdaMinus_pos.le
  rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0), abs_of_nonneg hh]
  have hp1 : |phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2| ≤ lambdaMinus ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_pow]
    have hsq : |phiFn γ h 1 lambdaMinus| ^ 2 ≤ (lambdaMinus * h) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) b1m 2
    exact (mul_le_mul b0p hsq (sq_nonneg _) zero_le_one).trans_eq (by ring)
  have hp2 : |phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2| ≤ lambdaPlus ^ 2 * h ^ 2 := by
    rw [abs_mul, abs_pow]
    have hsq : |phiFn γ h 1 lambdaPlus| ^ 2 ≤ (lambdaPlus * h) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) b1p 2
    exact (mul_le_mul b0m hsq (sq_nonneg _) zero_le_one).trans_eq (by ring)
  have hsum : |phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus ^ 2| ≤ (2 / 3 : ℝ) * h ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    have heq : lambdaMinus ^ 2 * h ^ 2 + lambdaPlus ^ 2 * h ^ 2 = (2 / 3 : ℝ) * h ^ 2 := by
      linear_combination h ^ 2 * lambdaPlus_sq_add_lambdaMinus_sq
    linarith
  calc -(-(1 / 4 : ℝ)) * h * _
      ≤ (1 / 4 : ℝ) * h * ((2 / 3 : ℝ) * h ^ 2) := by gcongr; norm_num
    _ = (1 / 6 : ℝ) * h ^ 3 := by ring

/-- Order-3 third-derivative coefficient estimate for
`-(1 / 2) (φ₀(λ₊) φ₁(λ₋) φ₂(λ₋) + φ₀(λ₋) φ₁(λ₊) φ₂(λ₊)) - (-h³ / 8)`. -/
theorem abs_remV3_td_vwk_sub_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) *
          (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
            phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
        (-(1 / 8 : ℝ) * h ^ 3)| ≤
      (47 / 432 : ℝ) * γ * h ^ 4 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 1 b * phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 3 * h ^ 3| ≤
        ((5 / 12 : ℝ) * b ^ 4 + (1 / 2 : ℝ) * a * b ^ 3) * γ * h ^ 4 := by
    intro a b ha hb
    have b0 := abs_phiFn_zero_le hγ hh ha
    have d0 := abs_phiFn_zero_sub_one_le hγ hh ha
    have b1 := abs_phiFn_one_le hγ hh hb
    have d1 := abs_phiFn_one_sub_linear_le hγ hh hb
    have d2 := abs_phiFn_two_sub_quad_le hγ hh hb
    have hid : phiFn γ h 0 a * phiFn γ h 1 b * phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 3 * h ^ 3 =
        (phiFn γ h 0 a * phiFn γ h 1 b) * (phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
          phiFn γ h 0 a * (phiFn γ h 1 b - b * h) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
          (phiFn γ h 0 a - 1) * ((1 / 2 : ℝ) * b ^ 3 * h ^ 3) := by ring
    rw [hid]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    have p1 : |(phiFn γ h 0 a * phiFn γ h 1 b) *
          (phiFn γ h 2 b - (1 / 2 : ℝ) * b ^ 2 * h ^ 2)| ≤
        (b * h) * ((1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul ((mul_le_mul b0 b1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) d2
        (abs_nonneg _) (mul_nonneg hb hh)
    have p2 : |phiFn γ h 0 a * (phiFn γ h 1 b - b * h) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2)| ≤
        ((1 / 2 : ℝ) * γ * b ^ 2 * h ^ 2) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 2 * h ^ 2)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul b0 d1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (by positivity)
    have p3 : |(phiFn γ h 0 a - 1) * ((1 / 2 : ℝ) * b ^ 3 * h ^ 3)| ≤
        (a * γ * h) * ((1 / 2 : ℝ) * b ^ 3 * h ^ 3) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * b ^ 3 * h ^ 3)]
      exact mul_le_mul_of_nonneg_right d0 (by positivity)
    linarith [p1, p2, p3, show (b * h) * ((1 / 6 : ℝ) * γ * b ^ 3 * h ^ 3) +
        ((1 / 2 : ℝ) * γ * b ^ 2 * h ^ 2) * ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) +
        (a * γ * h) * ((1 / 2 : ℝ) * b ^ 3 * h ^ 3) =
      ((5 / 12 : ℝ) * b ^ 4 + (1 / 2 : ℝ) * a * b ^ 3) * γ * h ^ 4 by ring]
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  have hid : -(1 / 2 : ℝ) *
        (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus) -
        (-(1 / 8 : ℝ) * h ^ 3) =
      -(1 / 2 : ℝ) *
        ((phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus -
            (1 / 2 : ℝ) * lambdaMinus ^ 3 * h ^ 3) +
          (phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus -
            (1 / 2 : ℝ) * lambdaPlus ^ 3 * h ^ 3)) := by
    linear_combination -(1 / 4 : ℝ) * h ^ 3 * lambdaPlus_cube_add_lambdaMinus_cube
  have hc : ((5 / 12 : ℝ) * lambdaMinus ^ 4 + (1 / 2 : ℝ) * lambdaPlus * lambdaMinus ^ 3) +
      ((5 / 12 : ℝ) * lambdaPlus ^ 4 + (1 / 2 : ℝ) * lambdaMinus * lambdaPlus ^ 3) =
      47 / 216 := by
    have h1 := lambdaPlus_sq_add_lambdaMinus_sq
    have h2 := lambdaPlus_mul_lambdaMinus
    linear_combination (5 / 12 : ℝ) * lambdaPlus_pow4_add_lambdaMinus_pow4 +
      (1 / 2 : ℝ) * (lambdaPlus * lambdaMinus * h1 + (2 / 3 : ℝ) * h2)
  rw [hid, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have htri : |(_ + _)| ≤ (47 / 216 : ℝ) * γ * h ^ 4 :=
    ((abs_add_le _ _).trans (add_le_add p1 p2)).trans_eq (by linear_combination γ * h ^ 4 * hc)
  calc -(-(1 / 2 : ℝ)) * _
      ≤ (1 / 2 : ℝ) * ((47 / 216 : ℝ) * γ * h ^ 4) := by gcongr; norm_num
    _ = (47 / 432 : ℝ) * γ * h ^ 4 := by ring

/-- Order-3 third-derivative coefficient bound
`|(1 / 2) (φ₀(λ₊) φ₁(λ₋) φ₂(λ₋) + φ₀(λ₋) φ₁(λ₊) φ₂(λ₊))| ≤ h³ / 8`. -/
theorem abs_remV3_td_hkwk_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 ≤ h) :
    |-(1 / 2 : ℝ) *
        (phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
          phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus)| ≤
      (1 / 8 : ℝ) * h ^ 3 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 1 b * phiFn γ h 2 b| ≤ (1 / 2 : ℝ) * b ^ 3 * h ^ 3 := by
    intro a b ha hb
    have b0 := abs_phiFn_zero_le hγ hh ha
    have b1 := abs_phiFn_one_le hγ hh hb
    have b2 := abs_phiFn_two_le hγ hh hb
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul b0 b1 (abs_nonneg _) zero_le_one) b2
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  rw [abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
  have hsum : |phiFn γ h 0 lambdaPlus * phiFn γ h 1 lambdaMinus * phiFn γ h 2 lambdaMinus +
        phiFn γ h 0 lambdaMinus * phiFn γ h 1 lambdaPlus * phiFn γ h 2 lambdaPlus| ≤
      (1 / 4 : ℝ) * h ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    have heq : (1 / 2 : ℝ) * lambdaMinus ^ 3 * h ^ 3 + (1 / 2 : ℝ) * lambdaPlus ^ 3 * h ^ 3 =
        (1 / 4 : ℝ) * h ^ 3 := by
      linear_combination (1 / 2 : ℝ) * h ^ 3 * lambdaPlus_cube_add_lambdaMinus_cube
    linarith
  calc -(-(1 / 2 : ℝ)) * _
      ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * h ^ 3) := by gcongr; norm_num
    _ = (1 / 8 : ℝ) * h ^ 3 := by ring

/-- Order-3 third-derivative coefficient bound
`|(1 / (4 h)) (φ₀(λ₊) φ₂(λ₋)² + φ₀(λ₋) φ₂(λ₊)²)| ≤ (7 / 288) h³`. -/
theorem abs_remV3_td_wkwk_le {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h) :
    |-(1 / 4 : ℝ) * (1 / h) *
        (phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2)| ≤
      (7 / 288 : ℝ) * h ^ 3 := by
  have pair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |phiFn γ h 0 a * phiFn γ h 2 b ^ 2| ≤ (1 / 4 : ℝ) * b ^ 4 * h ^ 4 := by
    intro a b ha hb
    have b0 := abs_phiFn_zero_le hγ hh.le ha
    have b2 := abs_phiFn_two_le hγ hh.le hb
    rw [abs_mul, abs_pow]
    have hsq : |phiFn γ h 2 b| ^ 2 ≤ ((1 / 2 : ℝ) * b ^ 2 * h ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) b2 2
    exact (mul_le_mul b0 hsq (sq_nonneg _) zero_le_one).trans_eq (by ring)
  have p1 := pair lambdaPlus lambdaMinus lambdaPlus_pos.le lambdaMinus_pos.le
  have p2 := pair lambdaMinus lambdaPlus lambdaMinus_pos.le lambdaPlus_pos.le
  rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0),
    abs_of_pos (one_div_pos.mpr hh)]
  have hsum : |phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
        phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2| ≤
      (7 / 72 : ℝ) * h ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    have heq : (1 / 4 : ℝ) * lambdaMinus ^ 4 * h ^ 4 + (1 / 4 : ℝ) * lambdaPlus ^ 4 * h ^ 4 =
        (7 / 72 : ℝ) * h ^ 4 := by
      linear_combination (1 / 4 : ℝ) * h ^ 4 * lambdaPlus_pow4_add_lambdaMinus_pow4
    linarith
  have hbound : -(-(1 / 4 : ℝ)) * (1 / h) *
        |phiFn γ h 0 lambdaPlus * phiFn γ h 2 lambdaMinus ^ 2 +
          phiFn γ h 0 lambdaMinus * phiFn γ h 2 lambdaPlus ^ 2| ≤
      (1 / 4 : ℝ) * (1 / h) * ((7 / 72 : ℝ) * h ^ 4) :=
    mul_le_mul_of_nonneg_left hsum (by positivity) |>.trans_eq (by ring)
  exact hbound.trans_eq (by have hne := hh.ne'; field_simp; ring)

end PhiHelpers

end Papers.arxiv_2508_16485

end
