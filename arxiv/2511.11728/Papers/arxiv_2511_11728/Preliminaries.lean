module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Goto, Genki Shibukawa,
   "Monotonicity of solutions to second order linear difference equations with constant
   coefficients", arXiv:2511.11728 (v1), https://arxiv.org/abs/2511.11728. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11728.Setup
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Preliminaries on Characteristic Roots, Solution Formulas, and Asymptotics

Formalizes Section 2 of Goto and Shibukawa (`arXiv:2511.11728v1`,
`GS_monotone.tex`).

## Main declarations

* Characteristic root modulus inequalities: `abs_alphaPlus_sub_abs_alphaMinus_of_pos_pos`,
  `abs_alphaPlus_sub_abs_alphaMinus_of_neg_pos`, `abs_alphaPlus_sub_abs_alphaMinus_of_neg`,
  `abs_alphaPlus_sub_abs_alphaMinus`, `pos_and_disc_pos_iff_abs_alphaPlus_gt`,
  `neg_and_disc_pos_iff_abs_alphaPlus_lt`, `domRootR_eq_alphaPlus_of_pos`,
  `subRootR_eq_alphaMinus_of_pos`, `domRootR_eq_alphaMinus_of_neg`,
  `subRootR_eq_alphaPlus_of_neg`, `domRootR_eq_subRootR_iff`,
  `abs_subRootR_lt_abs_domRootR_of_disc_pos`.
* Closed-form solution expressions: `seq_eq_completeHomog2_of_vieta`, `seq_eq_completeHomog2`,
  `seq_eq_completeHomog2_neg_one`, `seq_eq_binet_aux`, `seq_eq_binet`, `seq_eq_binet_dom_sub`,
  `seq_eq_parabolic_aux`, `seq_eq_parabolic`, `seq_eq_geom_of_vieta_eigenmode`,
  `seq_eq_geom_of_eigenmode`.
* Nonvanishing of solutions: `seq_ne_zero_subsingleton`, `eventually_seq_ne_zero`.
* Elliptic representation and ratio convergence criterion: `seq_elliptic_formula`,
  `tendsto_ratio_of_disc_nonneg`, `not_tendsto_ratio_of_disc_neg`,
  `tendsto_ratio_iff_disc_nonneg`.

## Source correspondence

* `GS_monotone.tex` (`arXiv:2511.11728v1`, Section 2):
  `\label{thm:charact roots ineq}`, `\label{eq:limit exa}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_11728

/-! ### Characteristic root modulus inequalities -/

/-- Difference of absolute values of characteristic roots when `0 < a` and `0 < b`. -/
theorem abs_alphaPlus_sub_abs_alphaMinus_of_pos_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    |alphaPlus a b| - |alphaMinus a b| = Real.sqrt (a ^ 2 - 4 * b) := by
  let _ := hΔ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (a ^ 2 - 4 * b) < a := by rw [Real.sqrt_lt' ha]; linarith
  have hplus : 0 < alphaPlus a b := by rw [alphaPlus_def]; linarith
  have hminus : 0 < alphaMinus a b := by rw [alphaMinus_def]; linarith
  rw [abs_of_pos hplus, abs_of_pos hminus, alphaPlus_sub_alphaMinus]

/-- Difference of absolute values of characteristic roots when `a < 0` and `0 < b`. -/
theorem abs_alphaPlus_sub_abs_alphaMinus_of_neg_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    |alphaPlus a b| - |alphaMinus a b| = -Real.sqrt (a ^ 2 - 4 * b) := by
  let _ := hΔ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt (a ^ 2 - 4 * b) < -a := by
    rw [Real.sqrt_lt' (neg_pos.mpr ha)]; nlinarith
  have hplus : alphaPlus a b < 0 := by rw [alphaPlus_def]; linarith
  have hminus : alphaMinus a b < 0 := by rw [alphaMinus_def]; linarith
  rw [abs_of_neg hplus, abs_of_neg hminus]
  linarith [alphaPlus_sub_alphaMinus a b]

/-- Difference of absolute values of characteristic roots when `b < 0`. -/
theorem abs_alphaPlus_sub_abs_alphaMinus_of_neg {a b : ℝ} (hb : b < 0) :
    |alphaPlus a b| - |alphaMinus a b| = a := by
  have hΔ : 0 ≤ a ^ 2 - 4 * b := by nlinarith [sq_nonneg a]
  have hsq : Real.sqrt (a ^ 2 - 4 * b) ^ 2 = a ^ 2 - 4 * b := Real.sq_sqrt hΔ
  have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_nonneg _
  have ha_lt : a < Real.sqrt (a ^ 2 - 4 * b) := by nlinarith
  have hna_lt : -a < Real.sqrt (a ^ 2 - 4 * b) := by nlinarith
  have hplus : 0 < alphaPlus a b := by rw [alphaPlus_def]; linarith
  have hminus : alphaMinus a b < 0 := by rw [alphaMinus_def]; linarith
  rw [abs_of_pos hplus, abs_of_neg hminus]
  linarith [alphaPlus_add_alphaMinus a b]

/-- Three-case formula for `|alphaPlus a b| - |alphaMinus a b|` when `a * b ≠ 0` and
`0 ≤ a ^ 2 - 4 * b`. -/
theorem abs_alphaPlus_sub_abs_alphaMinus {a b : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    |alphaPlus a b| - |alphaMinus a b| =
      if 0 < a ∧ 0 < b then Real.sqrt (a ^ 2 - 4 * b)
      else if a < 0 ∧ 0 < b then -Real.sqrt (a ^ 2 - 4 * b)
      else a := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab) with ha | ha <;>
    rcases lt_or_gt_of_ne (right_ne_zero_of_mul hab) with hb | hb
  · simp [not_lt_of_gt ha, not_lt_of_gt hb, abs_alphaPlus_sub_abs_alphaMinus_of_neg hb]
  · simp [not_lt_of_gt ha, ha, hb, abs_alphaPlus_sub_abs_alphaMinus_of_neg_pos ha hb hΔ]
  · simp [ha, not_lt_of_gt hb, abs_alphaPlus_sub_abs_alphaMinus_of_neg hb]
  · simp [ha, hb, abs_alphaPlus_sub_abs_alphaMinus_of_pos_pos ha hb hΔ]

private lemma disc_pos_of_abs_ne {a b : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hne_abs : |alphaPlus a b| ≠ |alphaMinus a b|) : 0 < a ^ 2 - 4 * b := by
  have hne : alphaPlus a b ≠ alphaMinus a b :=
    mt (abs_alphaPlus_eq_abs_alphaMinus_iff hab hΔ).mpr hne_abs
  refine lt_of_le_of_ne hΔ fun h0 ↦ hne ?_
  rw [← sub_eq_zero, alphaPlus_sub_alphaMinus, ← h0, Real.sqrt_zero]

/-- Positive-trace strict dominance equivalence
`0 < a ∧ 0 < a ^ 2 - 4 * b ↔ |α₊| = α₊ ∧ |α₋| < |α₊|`. -/
theorem pos_and_disc_pos_iff_abs_alphaPlus_gt {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    0 < a ∧ 0 < a ^ 2 - 4 * b ↔
      |alphaPlus a b| = alphaPlus a b ∧ |alphaMinus a b| < |alphaPlus a b| := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  constructor
  · rintro ⟨ha_pos, hΔ_pos⟩
    have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hΔ_pos
    have hplus_pos : 0 < alphaPlus a b := by rw [alphaPlus_def]; linarith
    refine ⟨abs_of_pos hplus_pos, ?_⟩
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · linarith [abs_alphaPlus_sub_abs_alphaMinus_of_neg (a := a) hb_neg]
    · linarith [abs_alphaPlus_sub_abs_alphaMinus_of_pos_pos ha_pos hb_pos hΔ]
  · rintro ⟨_, hlt⟩
    refine ⟨?_, disc_pos_of_abs_ne hab hΔ (ne_of_gt hlt)⟩
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · exfalso
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
      · linarith [abs_alphaPlus_sub_abs_alphaMinus_of_neg (a := a) hb_neg]
      · have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_nonneg _
        linarith [abs_alphaPlus_sub_abs_alphaMinus_of_neg_pos ha_neg hb_pos hΔ]
    · exact ha_pos

/-- Negative-trace strict dominance equivalence `a < 0 ∧ 0 < a ^ 2 - 4 * b ↔ |α₊| < |α₋|`. -/
theorem neg_and_disc_pos_iff_abs_alphaPlus_lt {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    a < 0 ∧ 0 < a ^ 2 - 4 * b ↔ |alphaPlus a b| < |alphaMinus a b| := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  constructor
  · rintro ⟨ha_neg, hΔ_pos⟩
    have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - 4 * b) := Real.sqrt_pos.mpr hΔ_pos
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · linarith [abs_alphaPlus_sub_abs_alphaMinus_of_neg (a := a) hb_neg]
    · linarith [abs_alphaPlus_sub_abs_alphaMinus_of_neg_pos ha_neg hb_pos hΔ]
  · intro hlt
    have hΔ_pos := disc_pos_of_abs_ne hab hΔ (ne_of_lt hlt)
    refine ⟨?_, hΔ_pos⟩
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · exact ha_neg
    · exfalso
      have hgt := ((pos_and_disc_pos_iff_abs_alphaPlus_gt hab hΔ).mp ⟨ha_pos, hΔ_pos⟩).2
      linarith

/-- When `0 < a` and `0 ≤ a ^ 2 - 4 * b`, the dominant real root is `alphaPlus a b`. -/
theorem domRootR_eq_alphaPlus_of_pos {a b : ℝ} (ha : 0 < a) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRootR a b = alphaPlus a b := by
  rw [domRootR_def, ite_eq_left_iff]
  intro hnot; exfalso; apply hnot
  rcases hΔ.eq_or_lt with h0 | hΔ_pos
  · have heq : alphaPlus a b = alphaMinus a b := by
      rw [← sub_eq_zero, alphaPlus_sub_alphaMinus, ← h0, Real.sqrt_zero]
    rw [heq]
  · by_cases hb : b = 0
    · subst hb
      have hsqrt : Real.sqrt (a ^ 2 - 4 * 0) = a := by simpa using Real.sqrt_sq ha.le
      rw [show alphaPlus a 0 = a by rw [alphaPlus_def, hsqrt]; ring,
        show alphaMinus a 0 = 0 by rw [alphaMinus_def, hsqrt]; ring, abs_zero]
      exact abs_nonneg _
    · exact ((pos_and_disc_pos_iff_abs_alphaPlus_gt (mul_ne_zero ha.ne' hb) hΔ).mp
        ⟨ha, hΔ_pos⟩).2.le

/-- When `0 < a` and `0 ≤ a ^ 2 - 4 * b`, the subdominant real root is `alphaMinus a b`. -/
theorem subRootR_eq_alphaMinus_of_pos {a b : ℝ} (ha : 0 < a) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    subRootR a b = alphaMinus a b := by
  have hsum1 := domRootR_add_subRootR a b
  rw [domRootR_eq_alphaPlus_of_pos ha hΔ] at hsum1
  linarith [alphaPlus_add_alphaMinus a b]

/-- When `a < 0` and `0 ≤ a ^ 2 - 4 * b`, the dominant real root is `alphaMinus a b`. -/
theorem domRootR_eq_alphaMinus_of_neg {a b : ℝ} (ha : a < 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRootR a b = alphaMinus a b := by
  rcases hΔ.eq_or_lt with h0 | hΔ_pos
  · have heq : alphaPlus a b = alphaMinus a b := by
      rw [← sub_eq_zero, alphaPlus_sub_alphaMinus, ← h0, Real.sqrt_zero]
    rw [domRootR_def, heq, ite_self]
  · rw [domRootR_def, ite_eq_right_iff]
    intro hle; exfalso
    by_cases hb : b = 0
    · subst hb
      have hsqrt : Real.sqrt (a ^ 2 - 4 * 0) = -a := by
        simpa using (Real.sqrt_sq_eq_abs a).trans (abs_of_neg ha)
      rw [show alphaPlus a 0 = 0 by rw [alphaPlus_def, hsqrt]; ring,
        show alphaMinus a 0 = a by rw [alphaMinus_def, hsqrt]; ring,
        abs_zero, abs_of_neg ha] at hle
      linarith
    · have hlt :=
        (neg_and_disc_pos_iff_abs_alphaPlus_lt (mul_ne_zero ha.ne hb) hΔ).mp ⟨ha, hΔ_pos⟩
      linarith

/-- When `a < 0` and `0 ≤ a ^ 2 - 4 * b`, the subdominant real root is `alphaPlus a b`. -/
theorem subRootR_eq_alphaPlus_of_neg {a b : ℝ} (ha : a < 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    subRootR a b = alphaPlus a b := by
  have hsum1 := domRootR_add_subRootR a b
  rw [domRootR_eq_alphaMinus_of_neg ha hΔ] at hsum1
  linarith [alphaPlus_add_alphaMinus a b]

/-- Characterization of equal dominant and subdominant real roots:
`domRootR a b = subRootR a b ↔ a ^ 2 - 4 * b = 0`. -/
theorem domRootR_eq_subRootR_iff {a b : ℝ} (hab : a * b ≠ 0) (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRootR a b = subRootR a b ↔ a ^ 2 - 4 * b = 0 := by
  let _ := hab
  have hroots : domRootR a b = subRootR a b ↔ alphaPlus a b = alphaMinus a b := by
    rw [domRootR_def, subRootR_def]
    split_ifs <;> simp [eq_comm]
  rw [hroots, ← sub_eq_zero, alphaPlus_sub_alphaMinus, Real.sqrt_eq_zero hΔ]

/-- Strict modulus separation `|subRootR a b| < |domRootR a b|` when `a * b ≠ 0` and
`0 < a ^ 2 - 4 * b`. -/
theorem abs_subRootR_lt_abs_domRootR_of_disc_pos {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 < a ^ 2 - 4 * b) :
    |subRootR a b| < |domRootR a b| := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab) with ha_neg | ha_pos
  · rw [domRootR_eq_alphaMinus_of_neg ha_neg hΔ.le, subRootR_eq_alphaPlus_of_neg ha_neg hΔ.le]
    exact (neg_and_disc_pos_iff_abs_alphaPlus_lt hab hΔ.le).mp ⟨ha_neg, hΔ⟩
  · rw [domRootR_eq_alphaPlus_of_pos ha_pos hΔ.le, subRootR_eq_alphaMinus_of_pos ha_pos hΔ.le]
    exact ((pos_and_disc_pos_iff_abs_alphaPlus_gt hab hΔ.le).mp ⟨ha_pos, hΔ⟩).2

/-! ### Closed-form solution expressions -/

private lemma completeHomog2_natCast_add_two (ρ₁ ρ₂ : ℝ) (k : ℕ) :
    completeHomog2 ρ₁ ρ₂ ((k + 2 : ℕ) : ℤ) =
      (ρ₁ + ρ₂) * completeHomog2 ρ₁ ρ₂ ((k + 1 : ℕ) : ℤ) -
        (ρ₁ * ρ₂) * completeHomog2 ρ₁ ρ₂ (k : ℤ) := by
  rw [completeHomog2_eq_lucasU, completeHomog2_eq_lucasU, completeHomog2_eq_lucasU,
    LinearRecurrence.lucasU_add_two]

private lemma completeHomog2_sub_one_add_two (ρ₁ ρ₂ : ℝ) (k : ℕ) :
    completeHomog2 ρ₁ ρ₂ (((k + 2 : ℕ) : ℤ) - 1) =
      (ρ₁ + ρ₂) * completeHomog2 ρ₁ ρ₂ (((k + 1 : ℕ) : ℤ) - 1) -
        (ρ₁ * ρ₂) * completeHomog2 ρ₁ ρ₂ ((k : ℤ) - 1) := by
  cases k with
  | zero => norm_num [completeHomog2_one, completeHomog2_zero, completeHomog2_neg_one]
  | succ m =>
    have h2 : (((m + 1 + 2 : ℕ) : ℤ) - 1) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have h1 : (((m + 1 + 1 : ℕ) : ℤ) - 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have h0 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    rw [h2, h1, h0]
    exact completeHomog2_natCast_add_two ρ₁ ρ₂ m

/-- Homogeneous symmetric polynomial representation of `seq a b c₀ c₁ n` for any Vieta pair
`ρ₁ + ρ₂ = a`, `ρ₁ * ρ₂ = b`. -/
theorem seq_eq_completeHomog2_of_vieta {a b : ℝ} (c₀ c₁ : ℝ) {ρ₁ ρ₂ : ℝ}
    (hsum : ρ₁ + ρ₂ = a) (hmul : ρ₁ * ρ₂ = b) (n : ℕ) :
    seq a b c₀ c₁ n =
      c₀ * completeHomog2 ρ₁ ρ₂ n + (c₁ - a * c₀) * completeHomog2 ρ₁ ρ₂ (n - 1 : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [seq_zero, completeHomog2_zero, completeHomog2_neg_one]
  | one => norm_num [seq_one, completeHomog2_one, completeHomog2_zero, hsum]; ring
  | more k ih0 ih1 =>
    rw [seq_add_two_eq, ih1, ih0, completeHomog2_natCast_add_two, completeHomog2_sub_one_add_two,
      hsum, hmul]
    ring

/-- Homogeneous symmetric polynomial representation of `seq a b c₀ c₁ n` in terms of
`alphaPlus a b` and `alphaMinus a b`. -/
theorem seq_eq_completeHomog2 {a b : ℝ} (c₀ c₁ : ℝ) (hΔ : 0 ≤ a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ n =
      c₀ * completeHomog2 (alphaPlus a b) (alphaMinus a b) n +
        (c₁ - a * c₀) * completeHomog2 (alphaPlus a b) (alphaMinus a b) (n - 1 : ℤ) :=
  seq_eq_completeHomog2_of_vieta c₀ c₁ (alphaPlus_add_alphaMinus a b)
    (alphaPlus_mul_alphaMinus hΔ) n

/-- Homogeneous symmetric polynomial representation using `c_{-1}` where `c₁ = a * c₀ - b * cm1`.
-/
theorem seq_eq_completeHomog2_neg_one {a b cm1 c₀ c₁ : ℝ} (hb : b ≠ 0)
    (hc₁ : c₁ = a * c₀ - b * cm1) (hΔ : 0 ≤ a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ n =
      c₀ * completeHomog2 (alphaPlus a b) (alphaMinus a b) n -
        b * cm1 * completeHomog2 (alphaPlus a b) (alphaMinus a b) (n - 1 : ℤ) := by
  let _ := hb
  rw [seq_eq_completeHomog2 c₀ c₁ hΔ n, hc₁]
  ring

/-- Canonical Binet formula for `seq a b c₀ c₁ n` in terms of `alphaPlus a b` and
`alphaMinus a b` when `0 < a ^ 2 - 4 * b`. -/
theorem seq_eq_binet {a b : ℝ} (c₀ c₁ : ℝ) (hΔ : 0 < a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ n =
      ((c₁ - c₀ * alphaMinus a b) * alphaPlus a b ^ n -
        (c₁ - c₀ * alphaPlus a b) * alphaMinus a b ^ n) /
          Real.sqrt (a ^ 2 - 4 * b) := by
  have hΔ' : 0 < a ^ 2 + 4 * (-b) := by linarith
  have hhyp := LinearRecurrence.horadam_real_hyperbolic c₀ c₁ hΔ' n
  have hrootp : LinearRecurrence.horadamRootPlus a (-b) = alphaPlus a b := by
    rw [LinearRecurrence.horadamRootPlus_def, alphaPlus_def]; ring_nf
  have hrootm : LinearRecurrence.horadamRootMinus a (-b) = alphaMinus a b := by
    rw [LinearRecurrence.horadamRootMinus_def, alphaMinus_def]; ring_nf
  rw [seq_def, hhyp, hrootp, hrootm, alphaPlus_sub_alphaMinus]

/-- Intermediate Binet formula for `seq a b c₀ c₁ n` before substituting `a = α₊ + α₋`. -/
theorem seq_eq_binet_aux {a b : ℝ} (c₀ c₁ : ℝ) (hΔ : 0 < a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ n =
      ((c₀ * alphaPlus a b + c₁ - a * c₀) * alphaPlus a b ^ n -
        (c₀ * alphaMinus a b + c₁ - a * c₀) * alphaMinus a b ^ n) /
          Real.sqrt (a ^ 2 - 4 * b) := by
  rw [seq_eq_binet c₀ c₁ hΔ n]
  congr 1
  have ha_sum : a = alphaPlus a b + alphaMinus a b := (alphaPlus_add_alphaMinus a b).symm
  calc
    (c₁ - c₀ * alphaMinus a b) * alphaPlus a b ^ n -
        (c₁ - c₀ * alphaPlus a b) * alphaMinus a b ^ n =
      (c₀ * alphaPlus a b + c₁ - (alphaPlus a b + alphaMinus a b) * c₀) * alphaPlus a b ^ n -
        (c₀ * alphaMinus a b + c₁ - (alphaPlus a b + alphaMinus a b) * c₀) *
          alphaMinus a b ^ n := by ring
    _ = (c₀ * alphaPlus a b + c₁ - a * c₀) * alphaPlus a b ^ n -
          (c₀ * alphaMinus a b + c₁ - a * c₀) * alphaMinus a b ^ n := by rw [← ha_sum]

/-- Binet formula for `seq a b c₀ c₁ n` expressed in terms of the modulus-ordered real roots
`domRootR a b` and `subRootR a b` when `0 < a ^ 2 - 4 * b`. -/
theorem seq_eq_binet_dom_sub {a b : ℝ} (c₀ c₁ : ℝ) (hΔ : 0 < a ^ 2 - 4 * b) (n : ℕ) :
    seq a b c₀ c₁ n =
      ((c₁ - c₀ * subRootR a b) * domRootR a b ^ n -
        (c₁ - c₀ * domRootR a b) * subRootR a b ^ n) /
          (domRootR a b - subRootR a b) := by
  have hne : domRootR a b ≠ subRootR a b := by
    rw [domRootR_def, subRootR_def]
    have hp_ne_m : alphaPlus a b ≠ alphaMinus a b := by
      rw [ne_eq, ← sub_eq_zero, alphaPlus_sub_alphaMinus]
      exact (Real.sqrt_pos.mpr hΔ).ne'
    split_ifs <;> [exact hp_ne_m; exact hp_ne_m.symm]
  have hhor := LinearRecurrence.horadam_eq_div_of_ne c₀ c₁ hne n
  rw [domRootR_add_subRootR, domRootR_mul_subRootR hΔ.le] at hhor
  rwa [seq_def]

private lemma domRootR_eq_half_of_disc_zero {a b : ℝ} (hΔ : a ^ 2 - 4 * b = 0) :
    domRootR a b = a / 2 := by
  have hp : alphaPlus a b = a / 2 := by rw [alphaPlus_def, hΔ, Real.sqrt_zero]; ring
  have hm : alphaMinus a b = a / 2 := by rw [alphaMinus_def, hΔ, Real.sqrt_zero]; ring
  rw [domRootR_def, hp, hm, ite_self]

/-- Parabolic closed-form expression (intermediate form) when `a ^ 2 - 4 * b = 0` and `a ≠ 0`. -/
theorem seq_eq_parabolic_aux {a b : ℝ} (c₀ c₁ : ℝ) (ha : a ≠ 0) (hΔ : a ^ 2 - 4 * b = 0) (n : ℕ) :
    seq a b c₀ c₁ n =
      c₀ * (n + 1 : ℝ) * domRootR a b ^ n + (c₁ - a * c₀) * (n : ℝ) * domRootR a b ^ (n - 1) := by
  let _ := ha
  rw [domRootR_eq_half_of_disc_zero hΔ]
  cases n with
  | zero => simp [seq_zero]
  | succ k =>
    have hΔ' : a ^ 2 + 4 * (-b) = 0 := by linarith
    rw [seq_def, LinearRecurrence.horadam_real_parabolic_succ c₀ c₁ hΔ' k, Nat.add_sub_cancel]
    push_cast; rw [pow_succ]; ring

/-- Parabolic closed-form expression
`seq a b c₀ c₁ n = c₀ * (1 - n) * α ^ n + c₁ * n * α ^ (n - 1)`
when `a ^ 2 - 4 * b = 0` and `a ≠ 0`. -/
theorem seq_eq_parabolic {a b : ℝ} (c₀ c₁ : ℝ) (ha : a ≠ 0) (hΔ : a ^ 2 - 4 * b = 0) (n : ℕ) :
    seq a b c₀ c₁ n =
      c₀ * (1 - (n : ℝ)) * domRootR a b ^ n + c₁ * (n : ℝ) * domRootR a b ^ (n - 1) := by
  rw [seq_eq_parabolic_aux c₀ c₁ ha hΔ n]
  cases n with
  | zero => simp
  | succ k =>
    rw [domRootR_eq_half_of_disc_zero hΔ, Nat.add_sub_cancel]
    push_cast; rw [pow_succ]; ring

/-- Pure geometric solution formula when `c₁ = c₀ * ρ₁` for a Vieta root `ρ₁`. -/
theorem seq_eq_geom_of_vieta_eigenmode {a b c₀ c₁ ρ₁ ρ₂ : ℝ}
    (hsum : ρ₁ + ρ₂ = a) (hmul : ρ₁ * ρ₂ = b) (heig : c₁ = c₀ * ρ₁) (n : ℕ) :
    seq a b c₀ c₁ n = c₀ * ρ₁ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq_zero]
  | one => simp [seq_one, heig]
  | more k ih0 ih1 => rw [seq_add_two_eq, ih0, ih1, ← hsum, ← hmul]; ring

/-- Pure geometric solution formula when `c₁ = c₀ * ρ` with `ρ ∈ {alphaPlus a b, alphaMinus a b}`.
-/
theorem seq_eq_geom_of_eigenmode {a b c₀ c₁ ρ : ℝ} (hΔ : 0 ≤ a ^ 2 - 4 * b)
    (hρ : ρ = alphaPlus a b ∨ ρ = alphaMinus a b) (heig : c₁ = c₀ * ρ) (n : ℕ) :
    seq a b c₀ c₁ n = c₀ * ρ ^ n := by
  rcases hρ with rfl | rfl
  · exact seq_eq_geom_of_vieta_eigenmode (alphaPlus_add_alphaMinus a b)
      (alphaPlus_mul_alphaMinus hΔ) heig n
  · exact seq_eq_geom_of_vieta_eigenmode ((add_comm _ _).trans (alphaPlus_add_alphaMinus a b))
      ((mul_comm _ _).trans (alphaPlus_mul_alphaMinus hΔ)) heig n

/-! ### Nonvanishing of solutions -/

private lemma pow_mul_eq_pow_mul_imp_le {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (habs : |x| ≠ |y|)
    {m n : ℕ} (h : x ^ m * y ^ n = x ^ n * y ^ m) (hle : m ≤ n) : m = n := by
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  · exfalso
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have habs_pow : |x| ^ m * |y| ^ (m + (d + 1)) = |x| ^ (m + (d + 1)) * |y| ^ m := by
      simpa only [abs_mul, abs_pow, Nat.add_assoc] using congr_arg abs h
    have hcancel : |x| ^ m * |y| ^ m ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (abs_ne_zero.mpr hx)) (pow_ne_zero m (abs_ne_zero.mpr hy))
    have hpow_eq : |y| ^ (d + 1) = |x| ^ (d + 1) := by
      apply mul_left_cancel₀ hcancel
      calc
        |x| ^ m * |y| ^ m * |y| ^ (d + 1) = |x| ^ m * |y| ^ (m + (d + 1)) := by rw [pow_add]; ring
        _ = |x| ^ (m + (d + 1)) * |y| ^ m := habs_pow
        _ = |x| ^ m * |y| ^ m * |x| ^ (d + 1) := by rw [pow_add]; ring
    exact habs
      ((pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (Nat.succ_ne_zero d)).mp hpow_eq).symm

/-- When `a * b ≠ 0`, `c₀ * c₁ ≠ 0`, and `0 ≤ a ^ 2 - 4 * b`, `seq a b c₀ c₁ n = 0` holds for at
most one `n : ℕ`. -/
theorem seq_ne_zero_subsingleton {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    {n : ℕ | seq a b c₀ c₁ n = 0}.Subsingleton := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hc
  intro m hm n hn
  change seq a b c₀ c₁ m = 0 at hm
  change seq a b c₀ c₁ n = 0 at hn
  rcases hΔ.eq_or_lt with h0 | hΔ_pos
  · replace h0 := h0.symm
    set α := domRootR a b
    have hα : α ≠ 0 := by
      rw [show α = a / 2 from domRootR_eq_half_of_disc_zero h0]
      exact div_ne_zero ha two_ne_zero
    have hstep (k : ℕ) (hk : seq a b c₀ c₁ k = 0) : (c₀ * α - c₁) * (k : ℝ) = c₀ * α := by
      cases k with
      | zero => rw [seq_zero] at hk; exact absurd hk hc₀
      | succ k' =>
        rw [seq_eq_parabolic c₀ c₁ ha h0 (k' + 1), Nat.add_sub_cancel] at hk
        have hfac :
            c₀ * (1 - ((k' + 1 : ℕ) : ℝ)) * α ^ (k' + 1) +
              c₁ * ((k' + 1 : ℕ) : ℝ) * α ^ k' =
            α ^ k' * (c₀ * α - (c₀ * α - c₁) * ((k' + 1 : ℕ) : ℝ)) := by rw [pow_succ]; ring
        rw [hfac, mul_eq_zero, or_iff_right (pow_ne_zero k' hα)] at hk
        linarith
    have hslope : c₀ * α - c₁ ≠ 0 := fun hsl ↦ by
      have h1 := hstep m hm
      rw [hsl, zero_mul] at h1
      exact mul_ne_zero hc₀ hα h1.symm
    exact Nat.cast_injective (mul_left_cancel₀ hslope ((hstep m hm).trans (hstep n hn).symm))
  · set ap := alphaPlus a b
    set am := alphaMinus a b
    have hne_roots : ap ≠ am := by
      rw [ne_eq, ← sub_eq_zero, show ap - am = Real.sqrt (a ^ 2 - 4 * b) from
        alphaPlus_sub_alphaMinus a b]
      exact (Real.sqrt_pos.mpr hΔ_pos).ne'
    have hne_abs : |ap| ≠ |am| := mt (abs_alphaPlus_eq_abs_alphaMinus_iff hab hΔ).mp hne_roots
    have hcoeff : c₁ - c₀ * am ≠ 0 := fun h0_c ↦ by
      have hgeom := seq_eq_geom_of_eigenmode hΔ (Or.inr rfl) (sub_eq_zero.mp h0_c) m
      rw [hgeom] at hm
      exact mul_ne_zero hc₀ (pow_ne_zero m (alphaMinus_ne_zero hab)) hm
    have heq_pow (k : ℕ) (hk : seq a b c₀ c₁ k = 0) :
        (c₁ - c₀ * am) * ap ^ k = (c₁ - c₀ * ap) * am ^ k := by
      rw [seq_eq_binet c₀ c₁ hΔ_pos k, div_eq_zero_iff,
        or_iff_left (Real.sqrt_pos.mpr hΔ_pos).ne'] at hk
      exact sub_eq_zero.mp hk
    have hcross : ap ^ m * am ^ n = ap ^ n * am ^ m := by
      apply mul_left_cancel₀ hcoeff
      calc
        (c₁ - c₀ * am) * (ap ^ m * am ^ n) = ((c₁ - c₀ * am) * ap ^ m) * am ^ n := by ring
        _ = ((c₁ - c₀ * ap) * am ^ m) * am ^ n := by rw [heq_pow m hm]
        _ = ((c₁ - c₀ * ap) * am ^ n) * am ^ m := by ring
        _ = ((c₁ - c₀ * am) * ap ^ n) * am ^ m := by rw [← heq_pow n hn]
        _ = (c₁ - c₀ * am) * (ap ^ n * am ^ m) := by ring
    rcases le_total m n with hle | hle
    · exact pow_mul_eq_pow_mul_imp_le (alphaPlus_ne_zero hab) (alphaMinus_ne_zero hab)
        hne_abs hcross hle
    · exact (pow_mul_eq_pow_mul_imp_le (alphaPlus_ne_zero hab) (alphaMinus_ne_zero hab)
        hne_abs hcross.symm hle).symm

/-- Eventually `seq a b c₀ c₁ n ≠ 0` when `a * b ≠ 0`, `c₀ * c₁ ≠ 0`, and `0 ≤ a ^ 2 - 4 * b`. -/
theorem eventually_seq_ne_zero {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    ∀ᶠ n in Filter.atTop, seq a b c₀ c₁ n ≠ 0 := by
  by_cases hex : ∃ n₀ : ℕ, seq a b c₀ c₁ n₀ = 0
  · obtain ⟨n₀, hn₀⟩ := hex
    refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn h0 ↦ ?_⟩
    have heq := seq_ne_zero_subsingleton hab hc hΔ hn₀ h0
    omega
  · push Not at hex
    exact Filter.Eventually.of_forall hex

/-! ### Elliptic representation and ratio convergence criterion -/

/-- Elliptic trigonometric representation of `seq a b c₀ c₁ (n + 1)` when `a ^ 2 - 4 * b < 0`. -/
theorem seq_elliptic_formula {a b : ℝ} (c₀ c₁ : ℝ) (hΔ : a ^ 2 - 4 * b < 0) (n : ℕ) :
    seq a b c₀ c₁ (n + 1) =
      LinearRecurrence.horadamEllipticModulus (-b) ^ n *
        (c₁ * (Real.sin ((n + 1 : ℕ) * LinearRecurrence.horadamEllipticAngle a (-b)) /
            Real.sin (LinearRecurrence.horadamEllipticAngle a (-b))) -
          c₀ * LinearRecurrence.horadamEllipticModulus (-b) *
            (Real.sin (n * LinearRecurrence.horadamEllipticAngle a (-b)) /
              Real.sin (LinearRecurrence.horadamEllipticAngle a (-b)))) := by
  have hΔ' : a ^ 2 + 4 * (-b) < 0 := by linarith
  rw [seq_def]
  exact LinearRecurrence.horadam_real_elliptic_succ c₀ c₁ hΔ' n

private lemma domRootR_ne_zero_of_disc_nonneg {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    domRootR a b ≠ 0 := by
  let _ := hΔ
  rw [domRootR_def]
  split_ifs
  · exact alphaPlus_ne_zero hab
  · exact alphaMinus_ne_zero hab

private lemma subRootR_ne_zero_of_disc_nonneg {a b : ℝ} (hab : a * b ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    subRootR a b ≠ 0 := by
  let _ := hΔ
  rw [subRootR_def]
  split_ifs
  · exact alphaMinus_ne_zero hab
  · exact alphaPlus_ne_zero hab

private lemma subRootR_mem_roots (a b : ℝ) :
    subRootR a b = alphaPlus a b ∨ subRootR a b = alphaMinus a b := by
  rw [subRootR_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Convergence of consecutive ratios `seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n` when
`a * b ≠ 0`, `c₀ * c₁ ≠ 0`, and `0 ≤ a ^ 2 - 4 * b`. -/
theorem tendsto_ratio_of_disc_nonneg {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0)
    (hΔ : 0 ≤ a ^ 2 - 4 * b) :
    Filter.Tendsto (fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) Filter.atTop
      (nhds (if c₁ - c₀ * subRootR a b ≠ 0 then domRootR a b else subRootR a b)) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hc
  by_cases heig : c₁ - c₀ * subRootR a b = 0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd heig h]
    have hc₁_eq : c₁ = c₀ * subRootR a b := sub_eq_zero.mp heig
    have hβ0 : subRootR a b ≠ 0 := subRootR_ne_zero_of_disc_nonneg hab hΔ
    have hconst : (fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) = fun _ ↦ subRootR a b := by
      ext n
      rw [seq_eq_geom_of_eigenmode hΔ (subRootR_mem_roots a b) hc₁_eq (n + 1),
        seq_eq_geom_of_eigenmode hΔ (subRootR_mem_roots a b) hc₁_eq n, pow_succ]
      have hden : c₀ * subRootR a b ^ n ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero n hβ0)
      field_simp [hden]
    rw [hconst]
    exact tendsto_const_nhds
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heig h]
    rcases hΔ.eq_or_lt with h0 | hΔ_pos
    · replace h0 := h0.symm
      set α := domRootR a b
      have hα0 : α ≠ 0 := by
        rw [show α = a / 2 from domRootR_eq_half_of_disc_zero h0]
        exact div_ne_zero ha two_ne_zero
      have hslope : c₁ - c₀ * α ≠ 0 := by
        rwa [show α = subRootR a b from (domRootR_eq_subRootR_iff hab hΔ).mpr h0]
      have h1div : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hc0α_div :
          Filter.Tendsto (fun m : ℕ ↦ (c₀ * α) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero, div_eq_mul_inv, one_mul] using h1div.const_mul (c₀ * α)
      have hnum :
          Filter.Tendsto
            (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * (c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1))
            Filter.atTop (nhds (c₁ - c₀ * α)) := by
        simpa only [add_zero, one_mul] using
          ((tendsto_const_nhds (x := (1 : ℝ)).add h1div).mul_const (c₁ - c₀ * α)).add hc0α_div
      have hden :
          Filter.Tendsto (fun m : ℕ ↦ (c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1))
            Filter.atTop (nhds (c₁ - c₀ * α)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := c₁ - c₀ * α)).add hc0α_div
      have hquot :
          Filter.Tendsto
            (fun m : ℕ ↦
              α * (((1 + 1 / ((m : ℝ) + 1)) * (c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1)) /
                ((c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1))))
            Filter.atTop (nhds α) := by
        simpa only [Pi.div_def, div_self hslope, mul_one] using (hnum.div hden hslope).const_mul α
      have hshift :
          Filter.Tendsto (fun m : ℕ ↦ seq a b c₀ c₁ (m + 2) / seq a b c₀ c₁ (m + 1))
            Filter.atTop (nhds α) := by
        refine hquot.congr' ?_
        filter_upwards [hden.eventually (isOpen_ne.mem_nhds hslope)] with m hm
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hpar1 :
            seq a b c₀ c₁ (m + 1) =
              α ^ m * (((m : ℝ) + 1) * ((c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1))) := by
          rw [seq_eq_parabolic c₀ c₁ ha h0 (m + 1), Nat.add_sub_cancel]
          push_cast; rw [pow_succ]; field_simp [hm1]; ring
        have hpar2 :
            seq a b c₀ c₁ (m + 2) =
              α ^ (m + 1) *
                (((m : ℝ) + 1) *
                  ((1 + 1 / ((m : ℝ) + 1)) * (c₁ - c₀ * α) + (c₀ * α) / ((m : ℝ) + 1))) := by
          rw [seq_eq_parabolic c₀ c₁ ha h0 (m + 2), show m + 2 - 1 = m + 1 from rfl]
          push_cast; rw [pow_succ (a := α) (n := m + 1)]; field_simp [hm1]; ring
        rw [hpar2, hpar1, pow_succ]
        have hpow : α ^ m ≠ 0 := pow_ne_zero m hα0
        field_simp [hpow, hm1, hm]
      exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift
    · set α := domRootR a b
      set β := subRootR a b
      have hα0 : α ≠ 0 := domRootR_ne_zero_of_disc_nonneg hab hΔ
      have hlt : |β| < |α| := abs_subRootR_lt_abs_domRootR_of_disc_pos hab hΔ_pos
      have hdiff : α - β ≠ 0 := fun hd ↦ lt_irrefl _ (sub_eq_zero.mp hd ▸ hlt)
      set q := β / α
      have hq_pow : Filter.Tendsto (fun n : ℕ ↦ q ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
          rw [abs_div, div_lt_one (abs_pos.mpr hα0)]; exact hlt)
      have hq_pow_succ : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1)) Filter.atTop (nhds 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr hq_pow
      set A := c₁ - c₀ * β
      set B := c₁ - c₀ * α
      have hA : A ≠ 0 := heig
      have hnum : Filter.Tendsto (fun n : ℕ ↦ α * (A - B * q ^ (n + 1))) Filter.atTop
          (nhds (α * A)) := by
        simpa only [mul_zero, sub_zero] using
          (tendsto_const_nhds (x := A).sub (hq_pow_succ.const_mul B)).const_mul α
      have hden : Filter.Tendsto (fun n : ℕ ↦ A - B * q ^ n) Filter.atTop (nhds A) := by
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds (x := A).sub (hq_pow.const_mul B)
      have hquot :
          Filter.Tendsto (fun n : ℕ ↦ (α * (A - B * q ^ (n + 1))) / (A - B * q ^ n))
            Filter.atTop (nhds α) := by
        simpa only [Pi.div_def, mul_div_cancel_right₀ α hA] using hnum.div hden hA
      refine hquot.congr' ?_
      filter_upwards [hden.eventually (isOpen_ne.mem_nhds hA)] with n hn
      have hβ_eq : β = α * q := by rw [show q = β / α from rfl]; field_simp [hα0]
      have hbin_n : seq a b c₀ c₁ n = (α ^ n * (A - B * q ^ n)) / (α - β) := by
        rw [seq_eq_binet_dom_sub c₀ c₁ hΔ_pos n]
        change ((c₁ - c₀ * β) * α ^ n - (c₁ - c₀ * α) * β ^ n) / (α - β) = _
        rw [hβ_eq, mul_pow]; congr 1; dsimp [A, B]; rw [← hβ_eq]; ring
      have hbin_succ :
          seq a b c₀ c₁ (n + 1) = (α ^ n * (α * (A - B * q ^ (n + 1)))) / (α - β) := by
        rw [seq_eq_binet_dom_sub c₀ c₁ hΔ_pos (n + 1)]
        change ((c₁ - c₀ * β) * α ^ (n + 1) - (c₁ - c₀ * α) * β ^ (n + 1)) / (α - β) = _
        rw [hβ_eq, mul_pow, pow_succ]; congr 1; dsimp [A, B]; rw [← hβ_eq]; ring
      rw [hbin_succ, hbin_n]
      have hpow : α ^ n ≠ 0 := pow_ne_zero n hα0
      field_simp [hpow, hdiff, hn]

private lemma not_seq_eq_zero_and_succ_eq_zero {a b c₀ c₁ : ℝ} (hb : b ≠ 0) (hc₀ : c₀ ≠ 0)
    (n : ℕ) :
    ¬ (seq a b c₀ c₁ n = 0 ∧ seq a b c₀ c₁ (n + 1) = 0) := by
  induction n with
  | zero => rintro ⟨h0, _⟩; rw [seq_zero] at h0; exact hc₀ h0
  | succ k ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    have hrec := seq_add_two_eq a b c₀ c₁ k
    rw [h2, h1, mul_zero, zero_sub, eq_comm, neg_eq_zero, mul_eq_zero] at hrec
    exact hrec.resolve_left hb

/-- Non-convergence of consecutive ratios `seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n` when
`a * b ≠ 0`, `c₀ * c₁ ≠ 0`, and `a ^ 2 - 4 * b < 0`. -/
theorem not_tendsto_ratio_of_disc_neg {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0)
    (hΔ : a ^ 2 - 4 * b < 0) (L : ℝ) :
    ¬ Filter.Tendsto (fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) Filter.atTop (nhds L) := by
  intro hL
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hc₀ : c₀ ≠ 0 := left_ne_zero_of_mul hc
  set r : ℕ → ℝ := fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n
  have hL_succ : Filter.Tendsto (fun n ↦ r (n + 1)) Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
  have hev_ne : ∀ᶠ n in Filter.atTop, seq a b c₀ c₁ n ≠ 0 := by
    by_contra hnot
    have hε : 0 < |a| / 2 := half_pos (abs_pos.mpr ha)
    have hball {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds L)) :
        ∀ᶠ n in Filter.atTop, |f n - L| < |a| / 2 :=
      (Metric.tendsto_nhds.mp hf (|a| / 2) hε).mono fun n hn ↦ by simpa [Real.dist_eq] using hn
    have hfreq : ∃ᶠ n in Filter.atTop, seq a b c₀ c₁ n = 0 := by
      simpa [Filter.Frequently] using hnot
    obtain ⟨n, hseq0, hn1, hn2⟩ := (hfreq.and_eventually ((hball hL).and (hball hL_succ))).exists
    have hseq1 : seq a b c₀ c₁ (n + 1) ≠ 0 := fun h ↦
      not_seq_eq_zero_and_succ_eq_zero hb hc₀ n ⟨hseq0, h⟩
    have hrn : r n = 0 := by simp [r, hseq0]
    have hrn1 : r (n + 1) = a := by
      dsimp [r]
      rw [seq_add_two_eq, hseq0, mul_zero, sub_zero, mul_div_cancel_right₀ a hseq1]
    rw [hrn] at hn1
    rw [hrn1] at hn2
    have htri : |a| ≤ |a - L| + |0 - L| := by
      calc
        |a| = |(a - L) - (0 - L)| := by ring_nf
        _ ≤ |a - L| + |0 - L| := abs_sub _ _
    linarith
  have hev_succ_ne : ∀ᶠ n in Filter.atTop, seq a b c₀ c₁ (n + 1) ≠ 0 := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_ne
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
  have hev_quad : ∀ᶠ n in Filter.atTop, r (n + 1) * r n = a * r n - b := by
    filter_upwards [hev_ne, hev_succ_ne] with n hn0 hn1
    dsimp [r]
    rw [seq_add_two_eq]
    field_simp [hn0, hn1]
  have hquad : L * L = a * L - b :=
    tendsto_nhds_unique ((hL_succ.mul hL).congr' hev_quad) ((hL.const_mul a).sub_const b)
  have hsq : 0 ≤ (2 * L - a) ^ 2 := sq_nonneg _
  nlinarith

/-- Equivalence characterizing ratio convergence: `seq (n + 1) / seq n` converges if and only
if `0 ≤ a ^ 2 - 4 * b`. -/
theorem tendsto_ratio_iff_disc_nonneg {a b c₀ c₁ : ℝ} (hab : a * b ≠ 0) (hc : c₀ * c₁ ≠ 0) :
    (∃ L : ℝ, Filter.Tendsto (fun n ↦ seq a b c₀ c₁ (n + 1) / seq a b c₀ c₁ n) Filter.atTop
      (nhds L)) ↔ 0 ≤ a ^ 2 - 4 * b := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra! hΔ
    exact not_tendsto_ratio_of_disc_neg hab hc hΔ L hL
  · intro hΔ
    exact ⟨_, tendsto_ratio_of_disc_nonneg hab hc hΔ⟩

end Papers.arxiv_2511_11728
