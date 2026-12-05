module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.SecondOrderGreen

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sign Classification of `\overline{G}_m`

This module formalizes Theorem 5.5 of `arXiv:2501.11652v2`: the complete
five-part characterization of positivity, negativity, boundary zero sets `P` and `-P`, and
sign change of `\overline{G}_m` in terms of `m * T`.

## Main declarations

- `Papers.arxiv_2501_11652.reflGreenZeroSetPos`, `reflGreenZeroSetNeg`: the boundary zero sets
  `P = {(-T, -T), (0, 0), (T, T), (T, -T)}` and `-P = {(-T, -T), (0, 0), (T, T), (-T, T)}`.
- `Papers.arxiv_2501_11652.reflGreen_pos_of_mem_Ioo_zero_pi_div_four`: strict positivity and
  positive lower bound when `m * T ∈ (0, π / 4)`.
- `Papers.arxiv_2501_11652.reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero`: strict negativity
  and negative upper bound when `m * T ∈ (-π / 4, 0)`.
- `Papers.arxiv_2501_11652.reflGreen_nonneg_of_eq_pi_div_four`,
  `reflGreen_eq_zero_iff_of_eq_pi_div_four`: nonnegativity and exact zero set `P` at
  `m * T = π / 4`.
- `Papers.arxiv_2501_11652.reflGreen_nonpos_of_eq_neg_pi_div_four`,
  `reflGreen_leftCont_eq_zero_iff_of_eq_neg_pi_div_four`, `positividadg_part4_counterexample`:
  nonpositivity, repaired zero set `-P` at `m * T = -π / 4`, and counterexample documenting the
  erratum in item 4 of `\label{positividadg}`.
- `Papers.arxiv_2501_11652.reflGreen_changes_sign_of_not_mem_Icc`,
  `reflGreen_changes_sign_on_square_of_not_mem_Icc`: sign change for `m * T ∉ [-π / 4, π / 4]`.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`),
Section 5.1, Theorem 5.5 (`\label{positividadg}`, compiled lines 1202–1214).

## Formalization Notes

In item 4 of `\label{positividadg}` (`m * T = -π / 4`, line 1208), the zero set is printed as `P`
instead of `-P = {(-T, -T), (0, 0), (T, T), (-T, T)}`. Formalized with `reflGreenZeroSetNeg` and
documented by `positividadg_part4_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

/-- Zero set `P = {(-T, -T), (0, 0), (T, T), (T, -T)}` for `m * T = π / 4`. -/
def reflGreenZeroSetPos (T : ℝ) : Set (ℝ × ℝ) :=
  {(-T, -T), (0, 0), (T, T), (T, -T)}

/-- Repaired zero set `-P = {(-T, -T), (0, 0), (T, T), (-T, T)}` for `m * T = -π / 4`. -/
def reflGreenZeroSetNeg (T : ℝ) : Set (ℝ × ℝ) :=
  {(-T, -T), (0, 0), (T, T), (-T, T)}

/-- Definitional unfolding of `reflGreenZeroSetPos`. -/
theorem reflGreenZeroSetPos_def (T : ℝ) :
    reflGreenZeroSetPos T = {(-T, -T), (0, 0), (T, T), (T, -T)} := rfl

/-- Definitional unfolding of `reflGreenZeroSetNeg`. -/
theorem reflGreenZeroSetNeg_def (T : ℝ) :
    reflGreenZeroSetNeg T = {(-T, -T), (0, 0), (T, T), (-T, T)} := rfl

private lemma cos_sub_sin_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx : x < Real.pi / 4) :
    0 < Real.cos x - Real.sin x := by
  have hsin := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx
  have hcos := Real.strictAntiOn_cos ⟨hx0.le, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx
  rw [Real.sin_pi_div_four] at hsin; rw [Real.cos_pi_div_four] at hcos; linarith

private lemma cos_ge_cos_mT {T m t s : ℝ} (hm0 : 0 < m) (hmT : m * T ≤ Real.pi / 4)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    Real.cos (m * T) ≤ Real.cos (m * (T - |t + s|)) := by
  have habs_le : |t + s| ≤ 2 * T :=
    (abs_add_le t s).trans (by linarith [abs_le.mpr ht, abs_le.mpr hs])
  rw [← Real.cos_abs (m * (T - |t + s|))]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos hm0]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (t + s)]⟩) hm0.le

private lemma cos_eq_cos_mT_iff {T m t s : ℝ} (hT : 0 < T) (hm0 : 0 < m)
    (hmT : m * T ≤ Real.pi / 4) (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    Real.cos (m * (T - |t + s|)) = Real.cos (m * T) ↔
      s = -t ∨ (t = T ∧ s = T) ∨ (t = -T ∧ s = -T) := by
  have habs_le : |t + s| ≤ 2 * T :=
    (abs_add_le t s).trans (by linarith [abs_le.mpr ht, abs_le.mpr hs])
  have harg_le : |m * (T - |t + s|)| ≤ m * T := by
    rw [abs_mul, abs_of_pos hm0]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith, by linarith [abs_nonneg (t + s)]⟩) hm0.le
  rw [← Real.cos_abs (m * (T - |t + s|))]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have heq_arg : |m * (T - |t + s|)| = m * T :=
      Real.injOn_cos ⟨abs_nonneg _, harg_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ heq
    rw [abs_mul, abs_of_pos hm0] at heq_arg
    rcases eq_or_eq_neg_of_abs_eq (mul_left_cancel₀ hm0.ne' heq_arg) with h1 | h2
    · left; have h0 := abs_eq_zero.mp (by linarith : |t + s| = 0); linarith
    · right
      rcases eq_or_eq_neg_of_abs_eq (by linarith : |t + s| = 2 * T) with hp | hn
      · left; exact ⟨by linarith [ht.2, hs.2], by linarith [ht.2, hs.2]⟩
      · right; exact ⟨by linarith [ht.1, hs.1], by linarith [ht.1, hs.1]⟩
  · rintro (rfl | ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩)
    · simp [abs_of_pos hT, abs_of_pos hm0]
    · rw [ht1, hs1]
      have h2T : |T + T| = 2 * T := by rw [show T + T = 2 * T by ring, abs_of_pos (by positivity)]
      rw [h2T, show T - 2 * T = -T by ring, mul_neg, abs_neg, abs_of_pos (by positivity)]
    · rw [ht1, hs1]
      have h2T : |-T + -T| = 2 * T := by
        rw [show -T + -T = -(2 * T) by ring, abs_neg, abs_of_pos (by positivity)]
      rw [h2T, show T - 2 * T = -T by ring, mul_neg, abs_neg, abs_of_pos (by positivity)]

/-- Lower bound for `reflGreenLower` when `0 < m * T ≤ π / 4`. -/
theorem reflGreenLower_ge_of_mem_Ioc {T m t s : ℝ} (hT : 0 < T)
    (hmT0 : 0 < m * T) (hmT : m * T ≤ Real.pi / 4)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) ≤ reflGreenLower T m t s := by
  have hm0 : 0 < m := pos_of_mul_pos_left hmT0 hT.le
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hmT0 (by linarith [Real.pi_pos])
  rw [reflGreenLower_def]; apply div_le_div_of_nonneg_right _ (by positivity)
  have hcos := cos_ge_cos_mT hm0 hmT ht hs
  have hsin : -Real.sin (m * T) ≤ Real.sin (m * (T + s - t)) := by
    have h1 : -T ≤ T + s - t := by linarith [ht.2, hs.1]
    have h2 : T + s - t ≤ 3 * T := by linarith [ht.1, hs.2]
    by_cases hy2 : m * (T + s - t) ≤ Real.pi / 2
    · rw [← Real.sin_neg]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hy2 (by nlinarith)
    · push Not at hy2
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ m * (T + s - t))
        (by nlinarith [Real.pi_pos])
      linarith [hsin_pos]
  linarith

/-- Lower bound for `reflGreenUpper` on its domain `t ≤ s` when `0 < m * T ≤ π / 4`. -/
theorem reflGreenUpper_ge_of_mem_Ioc {T m t s : ℝ} (hT : 0 < T)
    (hmT0 : 0 < m * T) (hmT : m * T ≤ Real.pi / 4)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) (hts : t ≤ s) :
    (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) ≤ reflGreenUpper T m t s := by
  have hm0 : 0 < m := pos_of_mul_pos_left hmT0 hT.le
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hmT0 (by linarith [Real.pi_pos])
  rw [reflGreenUpper_def]; apply div_le_div_of_nonneg_right _ (by positivity)
  have hcos := cos_ge_cos_mT hm0 hmT ht hs
  have h1 : -T ≤ T - s + t := by linarith [ht.1, hs.2]
  have h2 : T - s + t ≤ T := by linarith
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by nlinarith [Real.pi_pos] : -(Real.pi / 2) ≤ m * (T - s + t))
    (by linarith [Real.pi_pos]) (by nlinarith : m * (T - s + t) ≤ m * T)
  linarith

/-- Positive lower bound and strict positivity of `reflGreen` when `0 < m * T < π / 4`. -/
theorem reflGreen_pos_of_mem_Ioo_zero_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT0 : 0 < m * T) (hmT : m * T < Real.pi / 4) :
    0 < (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) ∧
      ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
        (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) ≤ reflGreen T m t s ∧
        0 < reflGreen T m t s := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hmT0 (by linarith [Real.pi_pos])
  have hc_pos : 0 < (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) :=
    div_pos (cos_sub_sin_pos_of_mem_Ioo hmT0 hmT) (by positivity)
  refine ⟨hc_pos, fun t ht s hs ↦ ?_⟩
  have hge : (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) ≤
      reflGreen T m t s := by
    rw [reflGreen_def]; split_ifs with hst
    · exact reflGreenLower_ge_of_mem_Ioc hT hmT0 hmT.le ht hs
    · exact reflGreenUpper_ge_of_mem_Ioc hT hmT0 hmT.le ht hs (not_lt.mp hst)
  exact ⟨hge, hc_pos.trans_le hge⟩

/-- Upper bound and strict negativity of `reflGreen`, `reflGreenLower` (`s ≤ t`), and
`reflGreenUpper` when `-π / 4 < m * T < 0`. -/
theorem reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero {T m : ℝ} (hT : 0 < T)
    (hmT : -(Real.pi / 4) < m * T) (hmT0 : m * T < 0) :
    (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) < 0 ∧
      ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T,
        reflGreen T m t s ≤ (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) ∧
        reflGreen T m t s < 0 ∧ reflGreenUpper T m t s < 0 ∧
        (s ≤ t → reflGreenLower T m t s < 0) := by
  have hm'0 : 0 < (-m) * T := by linarith
  have hm' : (-m) * T < Real.pi / 4 := by linarith
  have hbound : (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) =
      -((Real.cos ((-m) * T) - Real.sin ((-m) * T)) / (2 * Real.sin ((-m) * T))) := by
    rw [neg_mul, Real.cos_neg, Real.sin_neg]; ring
  have hneg : (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) < 0 := by
    rw [hbound]; linarith [(reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT hm'0 hm').1]
  refine ⟨hneg, fun t ht s hs ↦ ?_⟩
  have hnt : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hns : -s ∈ Icc (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hU_le : reflGreenUpper T m t s ≤
      (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) := by
    rw [reflGreenUpper_neg_param, hbound]
    exact neg_le_neg (reflGreenLower_ge_of_mem_Ioc hT hm'0 hm'.le hnt hns)
  have hL_le : s ≤ t → reflGreenLower T m t s ≤
      (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) := fun hst ↦ by
    rw [reflGreenLower_neg_param, hbound]
    exact neg_le_neg (reflGreenUpper_ge_of_mem_Ioc hT hm'0 hm'.le hnt hns (by linarith))
  have hG_le : reflGreen T m t s ≤
      (Real.cos (m * T) + Real.sin (m * T)) / (2 * Real.sin (m * T)) := by
    rw [reflGreen_def]; split_ifs with hst
    · exact hL_le hst.le
    · exact hU_le
  exact ⟨hG_le, hG_le.trans_lt hneg, hU_le.trans_lt hneg, fun hst ↦ (hL_le hst).trans_lt hneg⟩

/-- Nonnegativity of `reflGreen` on `[-T, T] × [-T, T]` when `m * T = π / 4`. -/
theorem reflGreen_nonneg_of_eq_pi_div_four {T m : ℝ} (hT : 0 < T) (hmT : m * T = Real.pi / 4)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    0 ≤ reflGreen T m t s := by
  have hmT0 : 0 < m * T := by linarith [Real.pi_pos]
  have h0 : (Real.cos (m * T) - Real.sin (m * T)) / (2 * Real.sin (m * T)) = 0 := by
    rw [hmT, Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
  rw [← h0, reflGreen_def]; split_ifs with hst
  · exact reflGreenLower_ge_of_mem_Ioc hT hmT0 hmT.le ht hs
  · exact reflGreenUpper_ge_of_mem_Ioc hT hmT0 hmT.le ht hs (not_lt.mp hst)

private lemma reflGreenLower_eq_zero_iff_of_eq_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = Real.pi / 4) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hst : s ≤ t) : reflGreenLower T m t s = 0 ↔ t = T ∧ s = -T := by
  have hm0 : 0 < m := pos_of_mul_pos_left (by linarith [Real.pi_pos]) hT.le
  have hsin_pos : 0 < Real.sin (m * T) := by rw [hmT, Real.sin_pi_div_four]; positivity
  rw [reflGreenLower_def, div_eq_zero_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, hsin_pos.ne', or_self, or_false]
  have hcos := hmT ▸ cos_ge_cos_mT hm0 hmT.le ht hs
  have h1 : -T ≤ T + s - t := by linarith [ht.2, hs.1]
  have h2 : T + s - t ≤ T := by linarith
  have harg_ge : -(Real.pi / 4) ≤ m * (T + s - t) := by nlinarith
  have harg_le : m * (T + s - t) ≤ Real.pi / 4 := by nlinarith
  have hsin : -Real.sin (Real.pi / 4) ≤ Real.sin (m * (T + s - t)) := by
    rw [← Real.sin_neg]; exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg_ge
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨fun heq ↦ ?_, fun ⟨ht1, hs1⟩ ↦ ?_⟩
  · have hsin_eq : Real.sin (m * (T + s - t)) = Real.sin (-(Real.pi / 4)) := by
      rw [Real.sin_neg]; linarith
    have harg_eq := Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsin_eq
    have h2' := mul_left_cancel₀ hm0.ne' (by linarith : m * (T + s - t) = m * (-T))
    exact ⟨by linarith [ht.2, hs.1], by linarith [ht.2, hs.1]⟩
  · rw [ht1, hs1, show |T + -T| = 0 by simp, show m * (T - 0) = Real.pi / 4 by simpa using hmT,
      show m * (T + -T - T) = -(Real.pi / 4) by linarith, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private lemma reflGreenUpper_eq_zero_iff_of_eq_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = Real.pi / 4) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hts : t ≤ s) :
    reflGreenUpper T m t s = 0 ↔ (t = -T ∧ s = -T) ∨ (t = 0 ∧ s = 0) ∨ (t = T ∧ s = T) := by
  have hm0 : 0 < m := pos_of_mul_pos_left (by linarith [Real.pi_pos]) hT.le
  have hsin_pos : 0 < Real.sin (m * T) := by rw [hmT, Real.sin_pi_div_four]; positivity
  rw [reflGreenUpper_def, div_eq_zero_iff]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, hsin_pos.ne', or_self, or_false]
  have hcos := hmT ▸ cos_ge_cos_mT hm0 hmT.le ht hs
  have h1 : -T ≤ T - s + t := by linarith [ht.1, hs.2]
  have h2 : T - s + t ≤ T := by linarith
  have harg_ge : -(Real.pi / 4) ≤ m * (T - s + t) := by nlinarith
  have harg_le : m * (T - s + t) ≤ Real.pi / 4 := by nlinarith
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg_le
  have hcs : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hcos_eq : Real.cos (m * (T - |t + s|)) = Real.cos (m * T) := by rw [hmT]; linarith
    have hsin_eq : Real.sin (m * (T - s + t)) = Real.sin (Real.pi / 4) := by linarith
    have harg_eq := Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsin_eq
    have hst_eq : s = t := by
      have h2' := mul_left_cancel₀ hm0.ne' (by linarith : m * (T - s + t) = m * T)
      linarith
    rcases (cos_eq_cos_mT_iff hT hm0 hmT.le ht hs).mp hcos_eq with h1' | h2' | h3'
    · right; left; exact ⟨by linarith, by linarith⟩
    · right; right; exact h2'
    · left; exact h3'
  · rintro (⟨ht1, hs1⟩ | ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩) <;> rw [ht1, hs1]
    · rw [show |-T + -T| = 2 * T by
          rw [show -T + -T = -(2 * T) by ring, abs_neg, abs_of_pos (by positivity)],
        show m * (T - 2 * T) = -(m * T) by ring,
        show m * (T - -T + -T) = m * T by ring, hmT, Real.cos_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    · simp [hmT, Real.cos_pi_div_four, Real.sin_pi_div_four]
    · rw [show |T + T| = 2 * T by rw [show T + T = 2 * T by ring, abs_of_pos (by positivity)],
        show m * (T - 2 * T) = -(m * T) by ring,
        show m * (T - T + T) = m * T by ring, hmT, Real.cos_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- Exact zero-set characterization of `reflGreen` when `m * T = π / 4`: for
`t, s ∈ [-T, T]`, `reflGreen T m t s = 0 ↔ (t, s) ∈ reflGreenZeroSetPos T`. -/
theorem reflGreen_eq_zero_iff_of_eq_pi_div_four {T m : ℝ} (hT : 0 < T) (hmT : m * T = Real.pi / 4)
    {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    reflGreen T m t s = 0 ↔ (t, s) ∈ reflGreenZeroSetPos T := by
  rw [reflGreenZeroSetPos_def]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  rw [reflGreen_def]; split_ifs with hst
  · rw [reflGreenLower_eq_zero_iff_of_eq_pi_div_four hT hmT ht hs hst.le]
    refine ⟨fun h ↦ Or.inr (Or.inr (Or.inr h)), ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact absurd hst (lt_irrefl _)
    · exact absurd hst (lt_irrefl _)
    · exact absurd hst (lt_irrefl _)
    · exact h
  · rw [reflGreenUpper_eq_zero_iff_of_eq_pi_div_four hT hmT ht hs (not_lt.mp hst)]
    refine ⟨?_, ?_⟩
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | ⟨ht1, hs1⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · rw [ht1, hs1] at hst; exact absurd (by linarith : -T < T) hst

/-- Nonpositivity of `reflGreenLower` (`s ≤ t`) when `m * T = -π / 4`. -/
theorem reflGreenLower_nonpos_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hst : s ≤ t) : reflGreenLower T m t s ≤ 0 := by
  have hm'T : (-m) * T = Real.pi / 4 := by linarith
  have hge := reflGreenUpper_ge_of_mem_Ioc hT (by linarith [Real.pi_pos]) hm'T.le
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (by linarith : -t ≤ -s)
  have h0 : (Real.cos ((-m) * T) - Real.sin ((-m) * T)) / (2 * Real.sin ((-m) * T)) = 0 := by
    rw [hm'T, Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
  rw [reflGreenLower_neg_param]; linarith

/-- Nonpositivity of `reflGreenUpper` on `[-T, T] × [-T, T]` when `m * T = -π / 4`. -/
theorem reflGreenUpper_nonpos_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    reflGreenUpper T m t s ≤ 0 := by
  have hm'T : (-m) * T = Real.pi / 4 := by linarith
  have hge := reflGreenLower_ge_of_mem_Ioc (t := -t) (s := -s) hT (by linarith [Real.pi_pos])
    hm'T.le ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h0 : (Real.cos ((-m) * T) - Real.sin ((-m) * T)) / (2 * Real.sin ((-m) * T)) = 0 := by
    rw [hm'T, Real.cos_pi_div_four, Real.sin_pi_div_four]; simp
  rw [reflGreenUpper_neg_param]; linarith

/-- Nonpositivity of `reflGreen` on `[-T, T] × [-T, T]` when `m * T = -π / 4`. -/
theorem reflGreen_nonpos_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    reflGreen T m t s ≤ 0 := by
  rw [reflGreen_def]; split_ifs with hst
  · exact reflGreenLower_nonpos_of_eq_neg_pi_div_four hT hmT ht hs hst.le
  · exact reflGreenUpper_nonpos_of_eq_neg_pi_div_four hT hmT ht hs

/-- Off-diagonal zero characterization at `m * T = -π / 4`: for `s ≠ t` in `[-T, T]`,
`reflGreen T m t s = 0 ↔ (t, s) = (-T, T)`. -/
theorem reflGreen_eq_zero_iff_off_diag_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T)
    (hne : s ≠ t) : reflGreen T m t s = 0 ↔ (t, s) = (-T, T) := by
  rw [reflGreen_neg_param hne, neg_eq_zero,
    reflGreen_eq_zero_iff_of_eq_pi_div_four hT (by linarith : (-m) * T = Real.pi / 4)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
    reflGreenZeroSetPos_def]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | exact absurd (by linarith : s = t) hne | exact ⟨by linarith, by linarith⟩

/-- Diagonal left-limit zero characterization at `m * T = -π / 4`: for `t ∈ [-T, T]`,
`reflGreenLower T m t t = 0 ↔ t ∈ ({-T, 0, T} : Set ℝ)`. -/
theorem reflGreenLower_diag_eq_zero_iff_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    reflGreenLower T m t t = 0 ↔ t ∈ ({-T, 0, T} : Set ℝ) := by
  rw [reflGreenLower_neg_param, neg_eq_zero,
    reflGreenUpper_eq_zero_iff_of_eq_pi_div_four hT (by linarith : (-m) * T = Real.pi / 4)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ le_rfl]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl | rfl) <;> simp [Or.inl, Or.inr]

/-- Diagonal right-limit bound at `m * T = -π / 4`: `reflGreenUpper T m t t ≤ -1`. -/
theorem reflGreenUpper_diag_le_neg_one_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    reflGreenUpper T m t t ≤ -1 := by
  have hsin_ne : Real.sin (m * T) ≠ 0 := by
    rw [hmT, Real.sin_neg, Real.sin_pi_div_four]; exact neg_ne_zero.mpr (by positivity)
  linarith [reflGreenLower_sub_reflGreenUpper_diag hsin_ne t,
    reflGreenLower_nonpos_of_eq_neg_pi_div_four hT hmT ht ht le_rfl]

/-- Combined zero-set characterization at `m * T = -π / 4` using the left-continuous
representative on the diagonal: its zeros in `[-T, T] × [-T, T]` are precisely
`reflGreenZeroSetNeg T = {(-T, -T), (0, 0), (T, T), (-T, T)}`. -/
theorem reflGreen_leftCont_eq_zero_iff_of_eq_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T = -(Real.pi / 4)) {t s : ℝ} (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    (if s ≤ t then reflGreenLower T m t s else reflGreenUpper T m t s) = 0 ↔
      (t, s) ∈ reflGreenZeroSetNeg T := by
  rw [reflGreenZeroSetNeg_def]
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left le_rfl, reflGreenLower_diag_eq_zero_iff_of_eq_neg_pi_div_four hT hmT ht]
    simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h1, h2⟩) <;> first | simp | linarith
  · have hif : (if s ≤ t then reflGreenLower T m t s else reflGreenUpper T m t s) =
        reflGreen T m t s := by
      rw [reflGreen_def]; rcases lt_or_gt_of_ne hst with h1 | h2
      · rw [ite_eq_left h1.le, ite_eq_left h1]
      · rw [ite_eq_right (not_le.mpr h2), ite_eq_right (not_lt.mpr h2.le)]
    rw [hif, reflGreen_eq_zero_iff_off_diag_of_eq_neg_pi_div_four hT hmT ht hs hst]
    simp only [Prod.mk.injEq]
    refine ⟨fun h ↦ Or.inr (Or.inr (Or.inr h)), ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h)
    · exact absurd rfl hst
    · exact absurd rfl hst
    · exact absurd rfl hst
    · exact h

/-- Counterexample at `T = 1, m = -π / 4` showing `(1, -1) ∈ P` yet
`reflGreen 1 (-π / 4) 1 (-1) = -1 ≠ 0`, while `(-1, 1) ∉ P` yet
`reflGreen 1 (-π / 4) (-1) 1 = 0`. -/
theorem positividadg_part4_counterexample :
    reflGreen 1 (-(Real.pi / 4)) 1 (-1) = -1 ∧
    ((1 : ℝ), (-1 : ℝ)) ∈ reflGreenZeroSetPos 1 ∧
    reflGreen 1 (-(Real.pi / 4)) (-1) 1 = 0 ∧
    ((-1 : ℝ), (1 : ℝ)) ∉ reflGreenZeroSetPos 1 := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, by rw [reflGreenZeroSetPos_def]; simp, ?_, by
      rw [reflGreenZeroSetPos_def]; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
      norm_num⟩
  · rw [reflGreen_of_lt (by norm_num : (-1 : ℝ) < 1), reflGreenLower_def,
      show |(1 : ℝ) + -1| = 0 by norm_num,
      show -(Real.pi / 4) * (1 - 0) = -(Real.pi / 4) by ring,
      show -(Real.pi / 4) * (1 + -1 - 1) = Real.pi / 4 by ring,
      show -(Real.pi / 4) * 1 = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    field_simp [hsqrt_ne]; ring
  · rw [reflGreen_of_le (by norm_num : (-1 : ℝ) ≤ 1), reflGreenUpper_def,
      show |(-1 : ℝ) + 1| = 0 by norm_num,
      show -(Real.pi / 4) * (1 - 0) = -(Real.pi / 4) by ring,
      show -(Real.pi / 4) * (1 - 1 + -1) = Real.pi / 4 by ring,
      Real.cos_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

/-- Sign change of `s ↦ reflGreen T m 0 s` on `(0, T)` when `m * T > π / 4` and
`sin (m * T) ≠ 0`. -/
theorem reflGreen_zero_changes_sign_of_gt_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : Real.pi / 4 < m * T) (hsin : Real.sin (m * T) ≠ 0) :
    (∃ s₁ ∈ Ioo 0 T, 0 < reflGreen T m 0 s₁) ∧
      (∃ s₂ ∈ Ioo 0 T, reflGreen T m 0 s₂ < 0) := by
  have hm0 : 0 < m := pos_of_mul_pos_left (by linarith [Real.pi_pos]) hT.le
  let u₁ : ℝ := Real.pi / 8
  let u₂ : ℝ := min (Real.pi / 2) ((Real.pi / 4 + m * T) / 2)
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; linarith [Real.pi_pos]
  have hu₂_gt : Real.pi / 4 < u₂ := lt_min (by linarith [Real.pi_pos]) (by linarith)
  have hu₂_le : u₂ ≤ Real.pi / 2 := min_le_left _ _
  have hu₂_lt : u₂ < m * T := by
    by_cases h : Real.pi / 2 < m * T
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (by linarith)
  let s₁ : ℝ := T - u₁ / m
  let s₂ : ℝ := T - u₂ / m
  have hs₁ : s₁ ∈ Ioo 0 T := ⟨by
      dsimp [s₁, u₁]; rw [sub_pos, div_lt_iff₀ hm0, mul_comm]; linarith [Real.pi_pos],
    by dsimp [s₁]; linarith [div_pos hu₁_pos hm0]⟩
  have hs₂ : s₂ ∈ Ioo 0 T := ⟨by dsimp [s₂]; rw [sub_pos, div_lt_iff₀ hm0, mul_comm]; linarith,
    by dsimp [s₂]; linarith [div_pos (by linarith [Real.pi_pos] : 0 < u₂) hm0]⟩
  have hval : ∀ s ∈ Ioo 0 T, reflGreen T m 0 s =
      (Real.cos (m * (T - s)) - Real.sin (m * (T - s))) / (2 * Real.sin (m * T)) := fun s hs ↦ by
    rw [reflGreen_of_le hs.1.le, reflGreenUpper_def, zero_add, abs_of_pos hs.1, add_zero]
  have harg₁ : m * (T - s₁) = u₁ := by dsimp [s₁]; field_simp [hm0.ne']; ring
  have harg₂ : m * (T - s₂) = u₂ := by dsimp [s₂]; field_simp [hm0.ne']; ring
  have hnum₁ : 0 < Real.cos u₁ - Real.sin u₁ :=
    cos_sub_sin_pos_of_mem_Ioo hu₁_pos (by dsimp [u₁]; linarith [Real.pi_pos])
  have hnum₂ : Real.cos u₂ - Real.sin u₂ < 0 := by
    have hsin2 := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hu₂_le⟩ hu₂_gt
    have hcos2 := Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu₂_gt
    rw [Real.sin_pi_div_four] at hsin2; rw [Real.cos_pi_div_four] at hcos2; linarith
  rcases lt_or_gt_of_ne hsin with hsin_neg | hsin_pos
  · exact ⟨⟨s₂, hs₂, by rw [hval s₂ hs₂, harg₂]; exact div_pos_of_neg_of_neg hnum₂ (by linarith)⟩,
      ⟨s₁, hs₁, by rw [hval s₁ hs₁, harg₁]; exact div_neg_of_pos_of_neg hnum₁ (by linarith)⟩⟩
  · exact ⟨⟨s₁, hs₁, by rw [hval s₁ hs₁, harg₁]; exact div_pos hnum₁ (by linarith)⟩,
      ⟨s₂, hs₂, by rw [hval s₂ hs₂, harg₂]; exact div_neg_of_neg_of_pos hnum₂ (by linarith)⟩⟩

/-- Sign change of `s ↦ reflGreen T m 0 s` on `(-T, 0)` when `m * T < -π / 4` and
`sin (m * T) ≠ 0`. -/
theorem reflGreen_zero_changes_sign_of_lt_neg_pi_div_four {T m : ℝ} (hT : 0 < T)
    (hmT : m * T < -(Real.pi / 4)) (hsin : Real.sin (m * T) ≠ 0) :
    (∃ s₁ ∈ Ioo (-T) 0, 0 < reflGreen T m 0 s₁) ∧
      (∃ s₂ ∈ Ioo (-T) 0, reflGreen T m 0 s₂ < 0) := by
  have hm'T : Real.pi / 4 < (-m) * T := by linarith
  have hsin' : Real.sin ((-m) * T) ≠ 0 := by rwa [neg_mul, Real.sin_neg, neg_ne_zero]
  obtain ⟨⟨s₁, hs₁, hpos⟩, ⟨s₂, hs₂, hneg⟩⟩ :=
    reflGreen_zero_changes_sign_of_gt_pi_div_four hT hm'T hsin'
  refine ⟨⟨-s₂, ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩, ?_⟩,
    ⟨-s₁, ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩, ?_⟩⟩
  · rw [reflGreen_neg_param (show -s₂ ≠ 0 by linarith [hs₂.1])]
    simpa only [neg_zero, neg_neg, neg_pos] using hneg
  · rw [reflGreen_neg_param (show -s₁ ≠ 0 by linarith [hs₁.1])]
    simpa only [neg_zero, neg_neg, neg_lt_zero] using hpos

/-- Sign change of `reflGreen` when `m * T ∉ [-π / 4, π / 4]` and `∀ k : ℤ, m ≠ k * π / T`:
`s ↦ reflGreen T m 0 s` takes both strictly positive and strictly negative values on `(-T, T)`. -/
theorem reflGreen_changes_sign_of_not_mem_Icc {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmT : m * T ∉ Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    (∃ s₁ ∈ Ioo (-T) T, 0 < reflGreen T m 0 s₁) ∧
      (∃ s₂ ∈ Ioo (-T) T, reflGreen T m 0 s₂ < 0) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [mem_Icc, not_and_or, not_le, not_le] at hmT
  rcases hmT with hlt | hgt
  · obtain ⟨⟨s₁, hs₁, hpos⟩, ⟨s₂, hs₂, hneg⟩⟩ :=
      reflGreen_zero_changes_sign_of_lt_neg_pi_div_four hT hlt hsin
    exact ⟨⟨s₁, ⟨hs₁.1, hs₁.2.trans hT⟩, hpos⟩, ⟨s₂, ⟨hs₂.1, hs₂.2.trans hT⟩, hneg⟩⟩
  · obtain ⟨⟨s₁, hs₁, hpos⟩, ⟨s₂, hs₂, hneg⟩⟩ :=
      reflGreen_zero_changes_sign_of_gt_pi_div_four hT hgt hsin
    exact ⟨⟨s₁, ⟨(neg_lt_zero.mpr hT).trans hs₁.1, hs₁.2⟩, hpos⟩,
      ⟨s₂, ⟨(neg_lt_zero.mpr hT).trans hs₂.1, hs₂.2⟩, hneg⟩⟩

/-- Sign change of `reflGreen` on `[-T, T] × [-T, T]` when `m * T ∉ [-π / 4, π / 4]` and
`∀ k : ℤ, m ≠ k * π / T`. -/
theorem reflGreen_changes_sign_on_square_of_not_mem_Icc {T m : ℝ} (hT : 0 < T)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmT : m * T ∉ Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    (∃ p ∈ Icc (-T) T ×ˢ Icc (-T) T, 0 < reflGreen T m p.1 p.2) ∧
      (∃ q ∈ Icc (-T) T ×ˢ Icc (-T) T, reflGreen T m q.1 q.2 < 0) := by
  obtain ⟨⟨s₁, hs₁, hpos⟩, ⟨s₂, hs₂, hneg⟩⟩ :=
    reflGreen_changes_sign_of_not_mem_Icc hT hm hmT
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  exact ⟨⟨(0, s₁), ⟨h0, Ioo_subset_Icc_self hs₁⟩, hpos⟩,
    ⟨(0, s₂), ⟨h0, Ioo_subset_Icc_self hs₂⟩, hneg⟩⟩

end Papers.arxiv_2501_11652
