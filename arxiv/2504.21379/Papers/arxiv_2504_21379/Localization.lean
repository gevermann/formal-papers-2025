module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.Concentration
public import Papers.arxiv_2504_21379.ContrastGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Interval Localization Rate (Step 1.2) for NPID

Purely algebraic signal-drop and empirical-peeling contrast difference estimates on any interval
`[s, e)` isolating a single change-point `r j`, establishing the optimal `|b* - r j| < m₀`
localization rate without requiring bounded aspect ratio `r_j^* ∈ [α, 1 - α]`.

## Main declarations

* `Papers.arxiv_2504_21379.sqrt_mul_rho_self_sub_rho_right`,
  `Papers.arxiv_2504_21379.sqrt_mul_rho_self_sub_rho_left`
* `Papers.arxiv_2504_21379.aggregation_lt_at_rj_of_ge_m0`
* `Papers.arxiv_2504_21379.abs_intervalArgmax_sub_lt_of_singleCp`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379`):
  * Appendix B (`\label{App_B}`, Proof of Theorem 1, Step 1.2, `\eqref{main_Result_consistency}`,
    `\eqref{consistency_distance}`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Papers.arxiv_2504_21379

/-! ### 1. Exact Signal-Drop and Noise-Coefficient Bounds -/

section RealContrastAlgebra

/-- Exact rationalized signal-drop lower bound on the right side of `r j`: for `0 < nL`,
`0 < m < nR`, `l = nL + nR`,
`m * √nL * √l / (2 * (nL + m) * √nR) ≤ √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL + m) / l))`.
-/
theorem sqrt_mul_rho_self_sub_rho_right {nL nR m : ℝ} (hnL : 0 < nL) (hm : 0 < m)
    (hmR : m < nR) :
    let l := nL + nR
    m * √nL * √l / (2 * (nL + m) * √nR) ≤
      √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL + m) / l)) := by
  intro l
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hmR' : 0 < nR - m := sub_pos.mpr hmR
  have hr0 : 0 ≤ nL / l := div_nonneg hnL.le hl.le
  have hr1 : nL / l ≤ 1 := (div_le_one hl).mpr (by dsimp [l]; linarith)
  have hnot : ¬ ((nL + m) / l ≤ nL / l) := by
    rw [not_le]
    exact div_lt_div_of_pos_right (by linarith) hl
  rw [rho_self hr0 hr1, rho_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have h1r : 1 - nL / l = nR / l := by dsimp [l]; field_simp [hl.ne']; ring
  have h1b : 1 - (nL + m) / l = (nR - m) / l := by dsimp [l]; field_simp [hl.ne']; ring
  rw [h1r, h1b]
  set A : ℝ := √nR
  set B : ℝ := √(nL * (nR - m) / (nL + m))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hnR
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hB_le_A : B ≤ A := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hnLm]
    nlinarith
  have hdiff_sq : A ^ 2 - B ^ 2 = m * l / (nL + m) := by
    dsimp only [A, B, l]
    rw [Real.sq_sqrt hnR.le, Real.sq_sqrt (by positivity)]
    field_simp [hnLm.ne']
    ring
  have hsum_le : A + B ≤ 2 * √nR := by change A + B ≤ 2 * A; linarith
  have hAB : m * l / (2 * (nL + m) * √nR) ≤ A - B := by
    have hmul : (m * l / (nL + m)) = (A - B) * (A + B) := by linarith [hdiff_sq]
    rw [div_le_iff₀ (by positivity)]
    calc m * l = ((A - B) * (A + B)) * (nL + m) := by
          rw [← hmul]; field_simp [hnLm.ne']
      _ ≤ ((A - B) * (2 * √nR)) * (nL + m) := by
          gcongr
      _ = (A - B) * (2 * (nL + m) * √nR) := by ring
  have hfac := mul_le_mul_of_nonneg_left hAB (div_nonneg (Real.sqrt_nonneg nL) (Real.sqrt_nonneg l))
  have hlhs : (√nL / √l) * (m * l / (2 * (nL + m) * √nR)) =
      m * √nL * √l / (2 * (nL + m) * √nR) := by
    have hsq : √l * √l = l := Real.mul_self_sqrt hl.le
    calc (√nL / √l) * (m * l / (2 * (nL + m) * √nR))
        = (√nL / √l) * (m * (√l * √l) / (2 * (nL + m) * √nR)) := by rw [hsq]
      _ = m * √nL * √l / (2 * (nL + m) * √nR) := by
          field_simp [(Real.sqrt_pos.mpr hl).ne', hnLm.ne', (Real.sqrt_pos.mpr hnR).ne']
  have hrhs : (√nL / √l) * (A - B) =
      √l * (√(nL / l * (nR / l)) - (nL / l) * √((nR - m) / l) / √((nL + m) / l)) := by
    have h1 : √l * √(nL / l * (nR / l)) = (√nL / √l) * A := by
      rw [Real.sqrt_mul (div_nonneg hnL.le hl.le), Real.sqrt_div hnL.le, Real.sqrt_div hnR.le]
      change √l * (√nL / √l * (√nR / √l)) = √nL / √l * √nR
      field_simp [(Real.sqrt_pos.mpr hl).ne']
    have h2 : √l * ((nL / l) * √((nR - m) / l) / √((nL + m) / l)) = (√nL / √l) * B := by
      dsimp only [B]
      rw [Real.sqrt_div hmR'.le, Real.sqrt_div hnLm.le,
        Real.sqrt_div (mul_nonneg hnL.le hmR'.le), Real.sqrt_mul hnL.le]
      have hnL_sq : √nL * √nL = nL := Real.mul_self_sqrt hnL.le
      have hl_sq : √l * √l = l := Real.mul_self_sqrt hl.le
      calc √l * ((nL / l) * (√(nR - m) / √l) / (√(nL + m) / √l))
          = (nL * √l * √(nR - m)) / (l * √(nL + m)) := by
            field_simp [(Real.sqrt_pos.mpr hl).ne', (Real.sqrt_pos.mpr hnLm).ne']
        _ = (√nL * √nL * √l * √(nR - m)) / ((√l * √l) * √(nL + m)) := by
            rw [hnL_sq, hl_sq]
        _ = (√nL / √l) * (√nL * √(nR - m) / √(nL + m)) := by
            field_simp [(Real.sqrt_pos.mpr hl).ne', (Real.sqrt_pos.mpr hnLm).ne']
    calc (√nL / √l) * (A - B)
        = (√nL / √l) * A - (√nL / √l) * B := mul_sub _ _ _
      _ = √l * √(nL / l * (nR / l)) -
            √l * ((nL / l) * √((nR - m) / l) / √((nL + m) / l)) := by rw [← h1, ← h2]
      _ = √l * (√(nL / l * (nR / l)) -
            (nL / l) * √((nR - m) / l) / √((nL + m) / l)) := (mul_sub _ _ _).symm
  linarith

/-- Symmetric rationalized signal-drop lower bound on the left side of `r j`: for `0 < nR`,
`0 < m < nL`, `l = nL + nR`,
`m * √nR * √l / (2 * (nR + m) * √nL) ≤ √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL - m) / l))`.
-/
theorem sqrt_mul_rho_self_sub_rho_left {nL nR m : ℝ} (hnR : 0 < nR) (hm : 0 < m)
    (hmL : m < nL) :
    let l := nL + nR
    m * √nR * √l / (2 * (nR + m) * √nL) ≤
      √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL - m) / l)) := by
  intro l
  have hnL : 0 < nL := hm.trans hmL
  have hl : 0 < l := add_pos hnL hnR
  have hr0 : 0 ≤ nL / l := div_nonneg hnL.le hl.le
  have hr1 : nL / l ≤ 1 := (div_le_one hl).mpr (by dsimp [l]; linarith)
  have h1r : 1 - nL / l = nR / l := by dsimp [l]; field_simp [hl.ne']; ring
  have h1b : 1 - (nL - m) / l = (nR + m) / l := by dsimp [l]; field_simp [hl.ne']; ring
  have hself : rho (nL / l) (nL / l) = rho (nR / l) (nR / l) := by
    rw [← rho_one_sub hr0 hr1, h1r]
  have hb : rho (nL / l) ((nL - m) / l) = rho (nR / l) ((nR + m) / l) := by
    rw [← rho_one_sub hr0 hr1, h1r, h1b]
  rw [hself, hb]
  simpa only [add_comm nR nL] using sqrt_mul_rho_self_sub_rho_right hnR hm hmL

private lemma abs_cL_mul_sqrt_le {nL nR m : ℝ} (hnL : 0 < nL) (hm : 0 < m) (hmR : m < nR) :
    let l := nL + nR
    |√((nR - m) / ((nL + m) * l)) - √(nR / (nL * l))| * √nL ≤
      m * √l / ((nL + m) * √nR) := by
  intro l
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hmR' : 0 < nR - m := sub_pos.mpr hmR
  have hcmp : (nR - m) / ((nL + m) * l) ≤ nR / (nL * l) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (nR - m) * (nL * l) = ((nR - m) * nL) * l := by ring
      _ ≤ (nR * (nL + m)) * l := mul_le_mul_of_nonneg_right (by nlinarith) hl.le
      _ = nR * ((nL + m) * l) := by ring
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hcmp)), neg_sub, sub_mul]
  have h1 : √(nR / (nL * l)) * √nL = √(nR / l) := by
    rw [Real.sqrt_div hnR.le, Real.sqrt_mul hnL.le, Real.sqrt_div hnR.le]
    field_simp [(Real.sqrt_pos.mpr hnL).ne']
  have h2 : √((nR - m) / ((nL + m) * l)) * √nL = √(nL * (nR - m) / ((nL + m) * l)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [h1, h2]
  set A : ℝ := √(nR / l)
  set B : ℝ := √(nL * (nR - m) / ((nL + m) * l))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hnR hl)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hdiff : A ^ 2 - B ^ 2 = m / (nL + m) := by
    dsimp only [A, B, l]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hl.ne', hnLm.ne']
    ring
  have hB_le_A : B ≤ A := Real.sqrt_le_sqrt (by
    rw [div_le_div_iff₀ (by positivity) hl]
    calc nL * (nR - m) * l = (nL * (nR - m)) * l := by ring
      _ ≤ (nR * (nL + m)) * l := mul_le_mul_of_nonneg_right (by nlinarith) hl.le
      _ = nR * ((nL + m) * l) := by ring)
  rw [le_div_iff₀ (by positivity)]
  have hmul : (A - B) * A ≤ (A - B) * (A + B) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) (sub_nonneg.mpr hB_le_A)
  have hprod : (A - B) * (A + B) = m / (nL + m) := by linarith [hdiff]
  have hbound : (A - B) * √nR / √l ≤ m / (nL + m) := by
    have hA_eq : A = √nR / √l := Real.sqrt_div hnR.le l
    calc (A - B) * √nR / √l = (A - B) * A := by rw [hA_eq]; ring
      _ ≤ (A - B) * (A + B) := hmul
      _ = m / (nL + m) := hprod
  have hbound2 := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ (nL + m) * √l)
  calc (A - B) * ((nL + m) * √nR)
      = ((A - B) * √nR / √l) * ((nL + m) * √l) := by
          field_simp [(Real.sqrt_pos.mpr hl).ne']
    _ ≤ (m / (nL + m)) * ((nL + m) * √l) := hbound2
    _ = m * √l := by field_simp [hnLm.ne']

private lemma abs_cR'_mul_sqrt_le {nL nR m : ℝ} (hnL : 0 < nL) (hm : 0 < m) (hmR : m < nR) :
    let l := nL + nR
    |√(nL / (nR * l)) - √((nL + m) / ((nR - m) * l))| * √(nR - m) ≤
      m * √l / (nR * √(nL + m)) := by
  intro l
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hmR' : 0 < nR - m := sub_pos.mpr hmR
  have hcmp : nL / (nR * l) ≤ (nL + m) / ((nR - m) * l) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc nL * ((nR - m) * l) = (nL * (nR - m)) * l := by ring
      _ ≤ ((nL + m) * nR) * l := mul_le_mul_of_nonneg_right (by nlinarith) hl.le
      _ = (nL + m) * (nR * l) := by ring
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt hcmp)), neg_sub, sub_mul]
  have h1 : √((nL + m) / ((nR - m) * l)) * √(nR - m) = √((nL + m) / l) := by
    rw [Real.sqrt_div hnLm.le, Real.sqrt_mul hmR'.le, Real.sqrt_div hnLm.le]
    field_simp [(Real.sqrt_pos.mpr hmR').ne']
  have h2 : √(nL / (nR * l)) * √(nR - m) = √(nL * (nR - m) / (nR * l)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; ring
  rw [h1, h2]
  set A : ℝ := √((nL + m) / l)
  set B : ℝ := √(nL * (nR - m) / (nR * l))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (div_pos hnLm hl)
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hdiff : A ^ 2 - B ^ 2 = m / nR := by
    dsimp only [A, B, l]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hl.ne', hnR.ne']
    ring
  have hB_le_A : B ≤ A := Real.sqrt_le_sqrt (by
    rw [div_le_div_iff₀ (by positivity) hl]
    calc nL * (nR - m) * l = (nL * (nR - m)) * l := by ring
      _ ≤ ((nL + m) * nR) * l := mul_le_mul_of_nonneg_right (by nlinarith) hl.le
      _ = (nL + m) * (nR * l) := by ring)
  rw [le_div_iff₀ (by positivity)]
  have hmul : (A - B) * A ≤ (A - B) * (A + B) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB_nn) (sub_nonneg.mpr hB_le_A)
  have hprod : (A - B) * (A + B) = m / nR := by linarith [hdiff]
  have hbound : (A - B) * √(nL + m) / √l ≤ m / nR := by
    have hA_eq : A = √(nL + m) / √l := Real.sqrt_div hnLm.le l
    calc (A - B) * √(nL + m) / √l = (A - B) * A := by rw [hA_eq]; ring
      _ ≤ (A - B) * (A + B) := hmul
      _ = m / nR := hprod
  have hbound2 := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ nR * √l)
  calc (A - B) * (nR * √(nL + m))
      = ((A - B) * √(nL + m) / √l) * (nR * √l) := by
          field_simp [(Real.sqrt_pos.mpr hl).ne']
    _ ≤ (m / nR) * (nR * √l) := hbound2
    _ = m * √l := by field_simp [hnR.ne']

private lemma cm_mul_sqrt_le_two {nL nR m : ℝ} (hnL : 0 < nL) (hm : 0 < m) (hmR : m < nR) :
    let l := nL + nR
    (√((nR - m) / ((nL + m) * l)) + √(nL / (nR * l))) * √m ≤ 2 := by
  intro l
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hmR' : 0 < nR - m := sub_pos.mpr hmR
  rw [add_mul]
  have h1 : √((nR - m) / ((nL + m) * l)) * √m ≤ 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_one.mpr ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [hl.le, hnLm.le]
  have h2 : √(nL / (nR * l)) * √m ≤ 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_one.mpr ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [hnL.le, hnR.le]
  linarith

private lemma cm_le_three_mul_of_le {nL nR m : ℝ} (hnL : 0 < nL) (hm : 0 < m) (hmL : m ≤ nL)
    (hmR : m < nR) :
    let l := nL + nR
    √((nR - m) / ((nL + m) * l)) + √(nL / (nR * l)) ≤
      3 * √nL * √l / ((nL + m) * √nR) := by
  intro l
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hmR' : 0 < nR - m := sub_pos.mpr hmR
  have h1 : √((nR - m) / ((nL + m) * l)) ≤ 2 * √nL * √l / ((nL + m) * √nR) := by
    rw [le_div_iff₀ (by positivity)]
    have hprod : √((nR - m) / ((nL + m) * l)) * ((nL + m) * √nR) =
        √(nR - m) * √nR * √(nL + m) / √l := by
      rw [Real.sqrt_div hmR'.le, Real.sqrt_mul hnLm.le]
      field_simp [(Real.sqrt_pos.mpr hnLm).ne', (Real.sqrt_pos.mpr hl).ne']
      rw [Real.sq_sqrt hnLm.le]
    have hnum1 : √(nR - m) * √nR ≤ l := by
      rw [← Real.sqrt_mul hmR'.le]
      exact Real.sqrt_le_iff.mpr ⟨hl.le, by dsimp [l]; nlinarith⟩
    have hnum2 : √(nL + m) ≤ 2 * √nL := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ)), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc √((nR - m) / ((nL + m) * l)) * ((nL + m) * √nR)
        = √(nR - m) * √nR * √(nL + m) / √l := hprod
      _ ≤ l * (2 * √nL) / √l := by gcongr
      _ = 2 * √nL * √l := by
          have hsq : √l * √l = l := Real.mul_self_sqrt hl.le
          calc l * (2 * √nL) / √l = (√l * √l) * (2 * √nL) / √l := by rw [hsq]
            _ = 2 * √nL * √l := by field_simp [(Real.sqrt_pos.mpr hl).ne']
  have h2 : √(nL / (nR * l)) ≤ √nL * √l / ((nL + m) * √nR) := by
    rw [Real.sqrt_div hnL.le, Real.sqrt_mul hnR.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √l * √l = l := Real.mul_self_sqrt hl.le
    calc √nL * ((nL + m) * √nR)
        ≤ √nL * (l * √nR) := by gcongr; dsimp [l]; linarith
      _ = √nL * ((√l * √l) * √nR) := by rw [hsq]
      _ = √nL * √l * (√nR * √l) := by ring
  calc √((nR - m) / ((nL + m) * l)) + √(nL / (nR * l))
      ≤ 2 * √nL * √l / ((nL + m) * √nR) + √nL * √l / ((nL + m) * √nR) := add_le_add h1 h2
    _ = 3 * √nL * √l / ((nL + m) * √nR) := by ring

private lemma step_rate_algebraic {nL nR m tau v eta : ℝ}
    (hnL : 0 < nL) (hm : 0 < m) (hmR : m < nR) (_htau : 0 ≤ tau)
    (hv : 0 < v) (hdet : 32 * tau < √(nL * nR / (nL + nR)) * v)
    (hpeel : m ≤ nL → eta ≤ v / 32) :
    let l := nL + nR
    let sig := (m * √nL * √l / (2 * (nL + m) * √nR)) * v / 2
    let eL := (m * √l / ((nL + m) * √nR)) * tau
    let eR := (m * √l / (nR * √(nL + m))) * tau
    let em := if m ≤ nL then
        (3 * √nL * √l / ((nL + m) * √nR)) * (m * eta)
      else 2 * tau
    eL + eR + em < sig := by
  intro l sig eL eR em
  have hnR : 0 < nR := hm.trans hmR
  have hl : 0 < l := add_pos hnL hnR
  have hnLm : 0 < nL + m := add_pos hnL hm
  have hsig_pos : 0 < sig := by dsimp only [sig]; positivity
  have hsqrt_le_nL : √(nL * nR / l) ≤ √nL := Real.sqrt_le_sqrt (by
    rw [div_le_iff₀ hl]
    dsimp [l]; nlinarith)
  have heL : eL < sig / 8 := by
    have hdet' : 32 * tau < √nL * v :=
      hdet.trans_le (mul_le_mul_of_nonneg_right hsqrt_le_nL hv.le)
    have hsig_eq : sig / 8 = (m * √l / ((nL + m) * √nR)) * (√nL * v / 32) := by
      dsimp only [sig]
      field_simp [(Real.sqrt_pos.mpr hnR).ne', hnLm.ne']
      ring
    dsimp only [eL]
    rw [hsig_eq]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have heR : eR < sig / 8 := by
    have hsqrt_rel : √(nL * nR / l) ≤ √(nL * nR) / √(nL + m) := by
      rw [Real.sqrt_div (mul_nonneg hnL.le hnR.le)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hnLm)
        (Real.sqrt_le_sqrt (by dsimp [l]; linarith))
    have hdet' : 32 * tau < (√(nL * nR) / √(nL + m)) * v :=
      hdet.trans_le (mul_le_mul_of_nonneg_right hsqrt_rel hv.le)
    have hsig_eq : sig / 8 = (m * √l / (nR * √(nL + m))) * ((√(nL * nR) / √(nL + m)) * v / 32) := by
      dsimp only [sig]
      rw [Real.sqrt_mul hnL.le]
      field_simp [(Real.sqrt_pos.mpr hnR).ne', (Real.sqrt_pos.mpr hnLm).ne']
      rw [Real.sq_sqrt hnR.le, Real.sq_sqrt hnLm.le]
      ring
    dsimp only [eR]
    rw [hsig_eq]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hem : em < 5 * sig / 8 := by
    dsimp only [em]
    split_ifs with hle
    · have heta := hpeel hle
      have hem_le : (3 * √nL * √l / ((nL + m) * √nR)) * (m * eta) ≤
          (3 * √nL * √l / ((nL + m) * √nR)) * (m * (v / 32)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heta hm.le) (by positivity)
      have h38 : (3 * √nL * √l / ((nL + m) * √nR)) * (m * (v / 32)) = 3 * sig / 8 := by
        dsimp only [sig]
        field_simp [(Real.sqrt_pos.mpr hnR).ne', hnLm.ne']
        ring
      linarith
    · have hlt : nL < m := lt_of_not_ge hle
      have hm_div : (1 : ℝ) / 2 < m / (nL + m) := by
        rw [div_lt_div_iff₀ (by norm_num) hnLm]
        linarith
      have hl_div : √(nR / l) ≤ √(l / nR) := Real.sqrt_le_sqrt (by
        rw [div_le_div_iff₀ hl hnR]
        dsimp [l]; nlinarith)
      have hsig_low : √(nL * nR / l) * v / 8 < sig := by
        have h1 : √(nL * nR / l) = √nL * √(nR / l) := by
          rw [mul_div_assoc, Real.sqrt_mul hnL.le]
        have h2 : sig = (m / (nL + m)) * (√nL * √(l / nR) * v / 4) := by
          dsimp only [sig]
          rw [Real.sqrt_div hl.le]
          field_simp [(Real.sqrt_pos.mpr hnR).ne', hnLm.ne']
          ring
        rw [h1, h2]
        have hpos_rhs : 0 < √nL * √(l / nR) * v / 4 := by positivity
        calc √nL * √(nR / l) * v / 8
            ≤ √nL * √(l / nR) * v / 8 := by gcongr
          _ = (1 / 2) * (√nL * √(l / nR) * v / 4) := by ring
          _ < (m / (nL + m)) * (√nL * √(l / nR) * v / 4) :=
              mul_lt_mul_of_pos_right hm_div hpos_rhs
      linarith
  linarith

end RealContrastAlgebra

/-! ### 2. Single-Change-Point Interval Localization (`|b* - r_j| < m₀`) -/

section SingleCpLocalization

private lemma block_error_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) {k a b : ℕ} (ω : Ω)
    (hk1 : 1 ≤ k) (hk2 : k ≤ N + 1) (ha : r (k - 1) + 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r k)
    (hgood : ∀ s e, 1 ≤ s → s ≤ e → e ≤ T → blockErrorSup P X s e ω ≤ 4 * √(Real.log T))
    (u : ℝ) :
    |∑ t ∈ Finset.Icc a b, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist k) u)| ≤
      √((b - a + 1 : ℕ) : ℝ) * (4 * √(Real.log T)) := by
  have ha1 : 1 ≤ a := by omega
  have hbT : b ≤ T := by
    have hmono := hLaw.1.mono hk2 le_rfl
    rw [hLaw.1.2.1] at hmono
    omega
  have heq : ∑ t ∈ Finset.Icc a b, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist k) u) =
      ∑ t ∈ Finset.Icc a b, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Icc] at ht
    rw [hLaw.2.2.2.2.2 k hk1 hk2 t (ha.trans ht.1) (ht.2.trans hb)]
  rw [heq]
  exact (blockSum_sub_cdf_le_sqrt_mul_blockErrorSup P X hab ω u).trans
    (mul_le_mul_of_nonneg_left (hgood a b ha1 hab hbT) (Real.sqrt_nonneg _))

private lemma error_diff_norm_le_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s b e m₀ : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e) (hbr : r j < b) (hbe : b < e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω)
    (hgood : GoodEmpiricalEvent P X T ω)
    (hm₀ : m₀ ≤ b - r j) {eta : ℝ} (hnot : ¬ rightPeelBad P X r segDist j m₀ eta ω) :
    let nL : ℝ := ((r j - s + 1 : ℕ) : ℝ)
    let nR : ℝ := ((e - r j : ℕ) : ℝ)
    let m : ℝ := ((b - r j : ℕ) : ℝ)
    let l := nL + nR
    let tau := 4 * √(Real.log T)
    L ((aggVec (fun t ↦ X t ω) T s b e - popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) -
        (aggVec (fun t ↦ X t ω) T s (r j) e -
          popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e)) ≤
      (m * √l / ((nL + m) * √nR)) * tau + (m * √l / (nR * √(nL + m))) * tau +
        (if m ≤ nL then (3 * √nL * √l / ((nL + m) * √nR)) * (m * eta) else 2 * tau) := by
  intro nL nR m l tau
  have hrs : r (j - 1) + 1 ≤ s := hscp.1
  have hsrj : s ≤ r j := hscp.2.1
  have hrje : r j < e := hscp.2.2.1
  have herj1 : e ≤ r (j + 1) := hscp.2.2.2
  have hsb : s ≤ b := hsrj.trans hbr.le
  have h1 : 1 ≤ r j - s + 1 := by omega
  have h2 : 1 ≤ b - r j := by omega
  have h3 : b - r j < e - r j := by omega
  have hnL_pos : 0 < nL := Nat.cast_pos.mpr h1
  have hm_pos : 0 < m := Nat.cast_pos.mpr h2
  have hmR_lt : m < nR := Nat.cast_lt.mpr h3
  have hη_nn : 0 ≤ eta := by
    by_contra hlt
    push Not at hlt
    have h0 : (0 : ℝ) ≤ |∑ t ∈ Finset.Icc (r j + 1) (r j + (b - r j)),
        ((if X t ω ≤ 0 then (1 : ℝ) else 0) - cdf (segDist (j + 1)) 0)| := abs_nonneg _
    have hpe := abs_sum_le_of_not_rightPeelBad hnot hm₀ (by omega)
      (by rw [segSpacing_def, Nat.add_sub_cancel]; omega) 0
    have : (m : ℝ) * eta < 0 := mul_neg_of_pos_of_neg hm_pos hlt
    linarith
  have hbound_tot : 0 ≤ (m * √l / ((nL + m) * √nR)) * tau + (m * √l / (nR * √(nL + m))) * tau +
      (if m ≤ nL then (3 * √nL * √l / ((nL + m) * √nR)) * (m * eta) else 2 * tau) := by
    have htau : 0 ≤ tau := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    split_ifs <;> positivity
  refine L.le_of_forall_abs_le hbound_tot fun i ↦ ?_
  simp only [Pi.sub_apply, aggVec_apply, popAggVec_apply]
  set u := X (i.val + 1) ω
  rw [nonparamCusum_sub_popCusum_eq_sub P X ω u, nonparamCusum_sub_popCusum_eq_sub P X ω u]
  let g : ℕ → ℝ := fun t ↦ (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u
  have hsplitL : Finset.Icc s b = Finset.Icc s (r j) ∪ Finset.Icc (r j + 1) b := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjL : Disjoint (Finset.Icc s (r j)) (Finset.Icc (r j + 1) b) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hsplitR : Finset.Icc (r j + 1) e = Finset.Icc (r j + 1) b ∪ Finset.Icc (b + 1) e := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjR : Disjoint (Finset.Icc (r j + 1) b) (Finset.Icc (b + 1) e) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hsumL : ∑ t ∈ Finset.Icc s b, g t = (∑ t ∈ Finset.Icc s (r j), g t) +
      ∑ t ∈ Finset.Icc (r j + 1) b, g t := by rw [hsplitL, Finset.sum_union hdisjL]
  have hsumR : ∑ t ∈ Finset.Icc (r j + 1) e, g t = (∑ t ∈ Finset.Icc (r j + 1) b, g t) +
      ∑ t ∈ Finset.Icc (b + 1) e, g t := by rw [hsplitR, Finset.sum_union hdisjR]
  have hc_nL : ((r j - s + 1 : ℕ) : ℝ) = nL := rfl
  have hc_nR : ((e - r j : ℕ) : ℝ) = nR := rfl
  have hc_l : ((e - s + 1 : ℕ) : ℝ) = l := by
    dsimp only [l, nL, nR]
    exact_mod_cast (show e - s + 1 = (r j - s + 1) + (e - r j) by omega)
  have hc_bL : ((b - s + 1 : ℕ) : ℝ) = nL + m := by
    dsimp only [nL, m]
    exact_mod_cast (show b - s + 1 = (r j - s + 1) + (b - r j) by omega)
  have hc_bR : ((e - b : ℕ) : ℝ) = nR - m := by
    have : ((e - b : ℕ) : ℝ) + m = nR := by
      dsimp only [m, nR]
      exact_mod_cast (show e - b + (b - r j) = e - r j by omega)
    linarith
  change |(_ * ∑ t ∈ Finset.Icc s b, g t - _ * ∑ t ∈ Finset.Icc (b + 1) e, g t) -
      (_ * ∑ t ∈ Finset.Icc s (r j), g t - _ * ∑ t ∈ Finset.Icc (r j + 1) e, g t)| ≤ _
  rw [hsumL, hsumR, hc_nL, hc_nR, hc_l, hc_bL, hc_bR]
  let cL := √((nR - m) / ((nL + m) * l)) - √(nR / (nL * l))
  let cR := √(nL / (nR * l)) - √((nL + m) / ((nR - m) * l))
  let cm := √((nR - m) / ((nL + m) * l)) + √(nL / (nR * l))
  have halg : (√((nR - m) / ((nL + m) * l)) *
        ((∑ t ∈ Finset.Icc s (r j), g t) + ∑ t ∈ Finset.Icc (r j + 1) b, g t) -
        √((nL + m) / ((nR - m) * l)) * ∑ t ∈ Finset.Icc (b + 1) e, g t) -
      (√(nR / (nL * l)) * ∑ t ∈ Finset.Icc s (r j), g t -
        √(nL / (nR * l)) *
          ((∑ t ∈ Finset.Icc (r j + 1) b, g t) + ∑ t ∈ Finset.Icc (b + 1) e, g t)) =
      cL * ∑ t ∈ Finset.Icc s (r j), g t + cR * ∑ t ∈ Finset.Icc (b + 1) e, g t +
        cm * ∑ t ∈ Finset.Icc (r j + 1) b, g t := by
    dsimp only [cL, cR, cm]; ring
  rw [halg]
  have hGL : |∑ t ∈ Finset.Icc s (r j), g t| ≤ √nL * tau := by
    have heq : ∑ t ∈ Finset.Icc s (r j), g t =
        ∑ t ∈ Finset.Icc s (r j), ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 j hj1 (by omega) t (hrs.trans ht.1) ht.2]
    rw [heq]
    exact block_error_Icc hLaw ω hj1 (by omega) hrs hsrj le_rfl
      (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
  have hGR : |∑ t ∈ Finset.Icc (b + 1) e, g t| ≤ √(nR - m) * tau := by
    have heq : ∑ t ∈ Finset.Icc (b + 1) e, g t =
        ∑ t ∈ Finset.Icc (b + 1) e,
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 (j + 1) (by omega) (by omega) t
          (by rw [Nat.add_sub_cancel]; omega) (ht.2.trans herj1)]
    have hcard : ((e - (b + 1) + 1 : ℕ) : ℝ) = ((e - b : ℕ) : ℝ) := by
      exact_mod_cast (show e - (b + 1) + 1 = e - b by omega)
    rw [heq, ← hc_bR, ← hcard]
    exact block_error_Icc hLaw ω (k := j + 1) (a := b + 1) (b := e) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; omega) (by omega) herj1
      (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
  have hcL_bound : |cL| * |∑ t ∈ Finset.Icc s (r j), g t| ≤ (m * √l / ((nL + m) * √nR)) * tau := by
    calc |cL| * |∑ t ∈ Finset.Icc s (r j), g t|
        ≤ |cL| * (√nL * tau) := mul_le_mul_of_nonneg_left hGL (abs_nonneg _)
      _ = (|cL| * √nL) * tau := by ring
      _ ≤ (m * √l / ((nL + m) * √nR)) * tau :=
          mul_le_mul_of_nonneg_right (abs_cL_mul_sqrt_le hnL_pos hm_pos hmR_lt)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcR_bound : |cR| * |∑ t ∈ Finset.Icc (b + 1) e, g t| ≤
      (m * √l / (nR * √(nL + m))) * tau := by
    calc |cR| * |∑ t ∈ Finset.Icc (b + 1) e, g t|
        ≤ |cR| * (√(nR - m) * tau) := mul_le_mul_of_nonneg_left hGR (abs_nonneg _)
      _ = (|cR| * √(nR - m)) * tau := by ring
      _ ≤ (m * √l / (nR * √(nL + m))) * tau :=
          mul_le_mul_of_nonneg_right (abs_cR'_mul_sqrt_le hnL_pos hm_pos hmR_lt)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcm_bound : |cm| * |∑ t ∈ Finset.Icc (r j + 1) b, g t| ≤
      (if m ≤ nL then (3 * √nL * √l / ((nL + m) * √nR)) * (m * eta) else 2 * tau) := by
    have hcm_nn : 0 ≤ cm := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hcm_nn]
    have heq : ∑ t ∈ Finset.Icc (r j + 1) b, g t =
        ∑ t ∈ Finset.Icc (r j + 1) b,
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 (j + 1) (by omega) (by omega) t
          (by rw [Nat.add_sub_cancel]; exact ht.1) (ht.2.trans (hbe.le.trans herj1))]
    split_ifs with hle
    · have hm_int : r j + (b - r j) = b := by omega
      have hpe := abs_sum_le_of_not_rightPeelBad hnot hm₀ h2
        (by rw [segSpacing_def, Nat.add_sub_cancel]; omega) u
      rw [hm_int] at hpe
      rw [heq]
      exact mul_le_mul (cm_le_three_mul_of_le hnL_pos hm_pos hle hmR_lt) hpe (abs_nonneg _)
        (by positivity)
    · have hblk := block_error_Icc hLaw ω (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]) (by omega) (hbe.le.trans herj1)
        (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
      have hm_card : ((b - (r j + 1) + 1 : ℕ) : ℝ) = m := by
        dsimp only [m]; exact_mod_cast (show b - (r j + 1) + 1 = b - r j by omega)
      rw [hm_card] at hblk
      rw [heq]
      calc cm * |∑ t ∈ Finset.Icc (r j + 1) b,
            ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u)|
          ≤ cm * (√m * tau) := mul_le_mul_of_nonneg_left hblk hcm_nn
        _ = (cm * √m) * tau := by ring
        _ ≤ 2 * tau := mul_le_mul_of_nonneg_right (cm_mul_sqrt_le_two hnL_pos hm_pos hmR_lt)
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  calc |cL * ∑ t ∈ Finset.Icc s (r j), g t + cR * ∑ t ∈ Finset.Icc (b + 1) e, g t +
          cm * ∑ t ∈ Finset.Icc (r j + 1) b, g t|
      ≤ |cL * ∑ t ∈ Finset.Icc s (r j), g t + cR * ∑ t ∈ Finset.Icc (b + 1) e, g t| +
          |cm * ∑ t ∈ Finset.Icc (r j + 1) b, g t| := abs_add_le _ _
    _ ≤ |cL * ∑ t ∈ Finset.Icc s (r j), g t| + |cR * ∑ t ∈ Finset.Icc (b + 1) e, g t| +
          |cm * ∑ t ∈ Finset.Icc (r j + 1) b, g t| := by
        linarith [abs_add_le (cL * ∑ t ∈ Finset.Icc s (r j), g t)
          (cR * ∑ t ∈ Finset.Icc (b + 1) e, g t)]
    _ = |cL| * |∑ t ∈ Finset.Icc s (r j), g t| + |cR| * |∑ t ∈ Finset.Icc (b + 1) e, g t| +
          |cm| * |∑ t ∈ Finset.Icc (r j + 1) b, g t| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (add_le_add hcL_bound hcR_bound) hcm_bound

private lemma error_diff_norm_le_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s b e m₀ : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e) (hsb : s ≤ b) (hbr : b < r j)
    (L : MeanDominantNorm (Fin T)) (ω : Ω)
    (hgood : GoodEmpiricalEvent P X T ω)
    (hm₀ : m₀ ≤ r j - b) {eta : ℝ} (hnot : ¬ leftPeelBad P X r segDist j m₀ eta ω) :
    let nL : ℝ := ((r j - s + 1 : ℕ) : ℝ)
    let nR : ℝ := ((e - r j : ℕ) : ℝ)
    let m : ℝ := ((r j - b : ℕ) : ℝ)
    let l := nL + nR
    let tau := 4 * √(Real.log T)
    L ((aggVec (fun t ↦ X t ω) T s b e - popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) -
        (aggVec (fun t ↦ X t ω) T s (r j) e -
          popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e)) ≤
      (m * √l / ((nR + m) * √nL)) * tau + (m * √l / (nL * √(nR + m))) * tau +
        (if m ≤ nR then (3 * √nR * √l / ((nR + m) * √nL)) * (m * eta) else 2 * tau) := by
  intro nL nR m l tau
  have hrs : r (j - 1) + 1 ≤ s := hscp.1
  have hsrj : s ≤ r j := hscp.2.1
  have hrje : r j < e := hscp.2.2.1
  have herj1 : e ≤ r (j + 1) := hscp.2.2.2
  have hbe : b < e := hbr.trans hrje
  have h1 : 1 ≤ e - r j := by omega
  have h2 : 1 ≤ r j - b := by omega
  have h3 : r j - b < r j - s + 1 := by omega
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr h1
  have hm_pos : 0 < m := Nat.cast_pos.mpr h2
  have hmL_lt : m < nL := Nat.cast_lt.mpr h3
  have hη_nn : 0 ≤ eta := by
    by_contra hlt
    push Not at hlt
    have h0 : (0 : ℝ) ≤ |∑ t ∈ Finset.Icc (r j - (r j - b) + 1) (r j),
        ((if X t ω ≤ 0 then (1 : ℝ) else 0) - cdf (segDist j) 0)| := abs_nonneg _
    have hpe := abs_sum_le_of_not_leftPeelBad hnot hm₀ (by omega)
      (by rw [segSpacing_def]; omega) 0
    have : (m : ℝ) * eta < 0 := mul_neg_of_pos_of_neg hm_pos hlt
    linarith
  have hbound_tot : 0 ≤ (m * √l / ((nR + m) * √nL)) * tau + (m * √l / (nL * √(nR + m))) * tau +
      (if m ≤ nR then (3 * √nR * √l / ((nR + m) * √nL)) * (m * eta) else 2 * tau) := by
    have htau : 0 ≤ tau := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    split_ifs <;> positivity
  refine L.le_of_forall_abs_le hbound_tot fun i ↦ ?_
  simp only [Pi.sub_apply, aggVec_apply, popAggVec_apply]
  set u := X (i.val + 1) ω
  rw [nonparamCusum_sub_popCusum_eq_sub P X ω u, nonparamCusum_sub_popCusum_eq_sub P X ω u]
  let g : ℕ → ℝ := fun t ↦ (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u
  have hsplitL : Finset.Icc s (r j) = Finset.Icc s b ∪ Finset.Icc (b + 1) (r j) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjL : Disjoint (Finset.Icc s b) (Finset.Icc (b + 1) (r j)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hsplitR : Finset.Icc (b + 1) e = Finset.Icc (b + 1) (r j) ∪ Finset.Icc (r j + 1) e := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjR : Disjoint (Finset.Icc (b + 1) (r j)) (Finset.Icc (r j + 1) e) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hsumL : ∑ t ∈ Finset.Icc s (r j), g t = (∑ t ∈ Finset.Icc s b, g t) +
      ∑ t ∈ Finset.Icc (b + 1) (r j), g t := by rw [hsplitL, Finset.sum_union hdisjL]
  have hsumR : ∑ t ∈ Finset.Icc (b + 1) e, g t = (∑ t ∈ Finset.Icc (b + 1) (r j), g t) +
      ∑ t ∈ Finset.Icc (r j + 1) e, g t := by rw [hsplitR, Finset.sum_union hdisjR]
  have hc_nL : ((r j - s + 1 : ℕ) : ℝ) = nL := rfl
  have hc_nR : ((e - r j : ℕ) : ℝ) = nR := rfl
  have hc_l : ((e - s + 1 : ℕ) : ℝ) = l := by
    dsimp only [l, nL, nR]
    exact_mod_cast (show e - s + 1 = (r j - s + 1) + (e - r j) by omega)
  have hc_bR : ((e - b : ℕ) : ℝ) = nR + m := by
    dsimp only [nR, m]
    exact_mod_cast (show e - b = (e - r j) + (r j - b) by omega)
  have hc_bL : ((b - s + 1 : ℕ) : ℝ) = nL - m := by
    have : ((b - s + 1 : ℕ) : ℝ) + m = nL := by
      dsimp only [m, nL]
      exact_mod_cast (show b - s + 1 + (r j - b) = r j - s + 1 by omega)
    linarith
  change |(_ * ∑ t ∈ Finset.Icc s b, g t - _ * ∑ t ∈ Finset.Icc (b + 1) e, g t) -
      (_ * ∑ t ∈ Finset.Icc s (r j), g t - _ * ∑ t ∈ Finset.Icc (r j + 1) e, g t)| ≤ _
  rw [hsumL, hsumR, hc_nL, hc_nR, hc_l, hc_bL, hc_bR]
  let cR := -(√((nL - m) / ((nR + m) * l)) - √(nL / (nR * l)))
  let cL := -(√(nR / (nL * l)) - √((nR + m) / ((nL - m) * l)))
  let cm := -(√((nL - m) / ((nR + m) * l)) + √(nR / (nL * l)))
  have halg : (√((nR + m) / ((nL - m) * l)) * ∑ t ∈ Finset.Icc s b, g t -
        √((nL - m) / ((nR + m) * l)) *
          ((∑ t ∈ Finset.Icc (b + 1) (r j), g t) + ∑ t ∈ Finset.Icc (r j + 1) e, g t)) -
      (√(nR / (nL * l)) *
          ((∑ t ∈ Finset.Icc s b, g t) + ∑ t ∈ Finset.Icc (b + 1) (r j), g t) -
        √(nL / (nR * l)) * ∑ t ∈ Finset.Icc (r j + 1) e, g t) =
      cR * ∑ t ∈ Finset.Icc (r j + 1) e, g t + cL * ∑ t ∈ Finset.Icc s b, g t +
        cm * ∑ t ∈ Finset.Icc (b + 1) (r j), g t := by
    dsimp only [cR, cL, cm]; ring
  rw [halg]
  have hGR : |∑ t ∈ Finset.Icc (r j + 1) e, g t| ≤ √nR * tau := by
    have heq : ∑ t ∈ Finset.Icc (r j + 1) e, g t =
        ∑ t ∈ Finset.Icc (r j + 1) e,
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist (j + 1)) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 (j + 1) (by omega) (by omega) t
          (by rw [Nat.add_sub_cancel]; exact ht.1) (ht.2.trans herj1)]
    rw [heq]
    have hcard : ((e - (r j + 1) + 1 : ℕ) : ℝ) = nR := by
      dsimp only [nR]
      exact_mod_cast (show e - (r j + 1) + 1 = e - r j by omega)
    rw [← hcard]
    exact block_error_Icc hLaw ω (k := j + 1) (a := r j + 1) (b := e) (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]) (by omega) herj1
      (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
  have hGL : |∑ t ∈ Finset.Icc s b, g t| ≤ √(nL - m) * tau := by
    have heq : ∑ t ∈ Finset.Icc s b, g t =
        ∑ t ∈ Finset.Icc s b, ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 j hj1 (by omega) t (hrs.trans ht.1) (ht.2.trans hbr.le)]
    rw [heq, ← hc_bL]
    exact block_error_Icc hLaw ω (k := j) (a := s) (b := b) hj1 (by omega) hrs hsb hbr.le
      (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
  have hcR_bound : |cR| * |∑ t ∈ Finset.Icc (r j + 1) e, g t| ≤
      (m * √l / ((nR + m) * √nL)) * tau := by
    have h1 : |cR| = |√((nL - m) / ((nR + m) * (nR + nL))) - √(nL / (nR * (nR + nL)))| := by
      dsimp only [cR, l]; rw [abs_neg, add_comm nL nR]
    calc |cR| * |∑ t ∈ Finset.Icc (r j + 1) e, g t|
        ≤ |cR| * (√nR * tau) := mul_le_mul_of_nonneg_left hGR (abs_nonneg _)
      _ = (|cR| * √nR) * tau := by ring
      _ ≤ (m * √l / ((nR + m) * √nL)) * tau := by
          rw [h1]
          have hc := abs_cL_mul_sqrt_le hnR_pos hm_pos hmL_lt
          dsimp only at hc
          dsimp only [l]
          rw [add_comm nL nR]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcL_bound : |cL| * |∑ t ∈ Finset.Icc s b, g t| ≤
      (m * √l / (nL * √(nR + m))) * tau := by
    have h1 : |cL| = |√(nR / (nL * (nR + nL))) - √((nR + m) / ((nL - m) * (nR + nL)))| := by
      dsimp only [cL, l]; rw [abs_neg, add_comm nL nR]
    calc |cL| * |∑ t ∈ Finset.Icc s b, g t|
        ≤ |cL| * (√(nL - m) * tau) := mul_le_mul_of_nonneg_left hGL (abs_nonneg _)
      _ = (|cL| * √(nL - m)) * tau := by ring
      _ ≤ (m * √l / (nL * √(nR + m))) * tau := by
          rw [h1]
          have hc := abs_cR'_mul_sqrt_le hnR_pos hm_pos hmL_lt
          dsimp only at hc
          dsimp only [l]
          rw [add_comm nL nR]
          exact mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcm_bound : |cm| * |∑ t ∈ Finset.Icc (b + 1) (r j), g t| ≤
      (if m ≤ nR then (3 * √nR * √l / ((nR + m) * √nL)) * (m * eta) else 2 * tau) := by
    have hcm_abs : |cm| = √((nL - m) / ((nR + m) * l)) + √(nR / (nL * l)) := by
      dsimp only [cm]; rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [hcm_abs]
    have heq : ∑ t ∈ Finset.Icc (b + 1) (r j), g t =
        ∑ t ∈ Finset.Icc (b + 1) (r j),
          ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Icc] at ht
      rw [show g t = (if X t ω ≤ u then (1 : ℝ) else 0) - cdf (P.map (X t)) u from rfl,
        hLaw.2.2.2.2.2 j hj1 (by omega) t (hrs.trans (by omega)) ht.2]
    split_ifs with hle
    · have hm_int : r j - (r j - b) + 1 = b + 1 := by omega
      have hpe := abs_sum_le_of_not_leftPeelBad hnot hm₀ h2
        (by rw [segSpacing_def]; omega) u
      rw [hm_int] at hpe
      rw [heq]
      have h3m := cm_le_three_mul_of_le hnR_pos hm_pos hle hmL_lt
      dsimp only at h3m
      dsimp only [l]
      rw [add_comm nL nR]
      exact mul_le_mul h3m hpe (abs_nonneg _) (by positivity)
    · have hblk := block_error_Icc hLaw ω (k := j) (a := b + 1) (b := r j) hj1 (by omega)
        (by omega) (by omega) le_rfl
        (fun s' e' hs' hse' he' ↦ goodEmpiricalEvent_blockErrorSup hgood hs' hse' he') u
      have hm_card : ((r j - (b + 1) + 1 : ℕ) : ℝ) = m := by
        dsimp only [m]; exact_mod_cast (show r j - (b + 1) + 1 = r j - b by omega)
      rw [hm_card] at hblk
      rw [heq]
      have h2m := cm_mul_sqrt_le_two hnR_pos hm_pos hmL_lt
      dsimp only at h2m
      dsimp only [l]
      rw [add_comm nL nR]
      calc (√((nL - m) / ((nR + m) * (nR + nL))) + √(nR / (nL * (nR + nL)))) *
            |∑ t ∈ Finset.Icc (b + 1) (r j),
              ((if X t ω ≤ u then (1 : ℝ) else 0) - cdf (segDist j) u)|
          ≤ (√((nL - m) / ((nR + m) * (nR + nL))) + √(nR / (nL * (nR + nL)))) * (√m * tau) :=
            mul_le_mul_of_nonneg_left hblk (by positivity)
        _ = (√((nL - m) / ((nR + m) * (nR + nL))) + √(nR / (nL * (nR + nL)))) * √m * tau := by
            ring
        _ ≤ 2 * tau := mul_le_mul_of_nonneg_right h2m
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  calc |cR * ∑ t ∈ Finset.Icc (r j + 1) e, g t + cL * ∑ t ∈ Finset.Icc s b, g t +
          cm * ∑ t ∈ Finset.Icc (b + 1) (r j), g t|
      ≤ |cR * ∑ t ∈ Finset.Icc (r j + 1) e, g t + cL * ∑ t ∈ Finset.Icc s b, g t| +
          |cm * ∑ t ∈ Finset.Icc (b + 1) (r j), g t| := abs_add_le _ _
    _ ≤ |cR * ∑ t ∈ Finset.Icc (r j + 1) e, g t| + |cL * ∑ t ∈ Finset.Icc s b, g t| +
          |cm * ∑ t ∈ Finset.Icc (b + 1) (r j), g t| := by
        linarith [abs_add_le (cR * ∑ t ∈ Finset.Icc (r j + 1) e, g t)
          (cL * ∑ t ∈ Finset.Icc s b, g t)]
    _ = |cR| * |∑ t ∈ Finset.Icc (r j + 1) e, g t| + |cL| * |∑ t ∈ Finset.Icc s b, g t| +
          |cm| * |∑ t ∈ Finset.Icc (b + 1) (r j), g t| := by simp only [abs_mul]
    _ ≤ _ := add_le_add (add_le_add hcR_bound hcL_bound) hcm_bound

private lemma L_aggVec_sub_at_rj_le_of_rho_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s b e : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e) (hsb : s ≤ b) (hbe : b < e)
    (L : MeanDominantNorm (Fin T)) (ω : Ω)
    (hErj : L (aggVec (fun t ↦ X t ω) T s (r j) e -
        popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e) ≤
      4 * √(Real.log T))
    (hFpos : 128 * √(Real.log T) <
      L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e)) :
    let l : ℝ := ((e - s + 1 : ℕ) : ℝ)
    let rStar : ℝ := ((r j - s + 1 : ℕ) : ℝ) / l
    let bStar : ℝ := ((b - s + 1 : ℕ) : ℝ) / l
    let v : ℝ := L (fun i ↦ segJump segDist j (X (i.val + 1) ω))
    aggregation (fun t ↦ X t ω) T s e L b - aggregation (fun t ↦ X t ω) T s e L (r j) ≤
      -(√l * (rho rStar rStar - rho rStar bStar) * v / 2) +
        L ((aggVec (fun t ↦ X t ω) T s b e -
            popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e) -
          (aggVec (fun t ↦ X t ω) T s (r j) e -
            popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e)) := by
  intro l rStar bStar v
  have hl : 0 < l := Nat.cast_pos.mpr (by have := hscp.2.1; have := hscp.2.2.1; omega)
  have hr0 : 0 ≤ rStar := div_nonneg (Nat.cast_nonneg _) hl.le
  have hr1 : rStar ≤ 1 := (div_le_one hl).mpr (Nat.cast_le.mpr (by have := hscp.2.2.1; omega))
  have hrho_pos : 0 < rho rStar rStar := by
    rw [rho_self hr0 hr1]
    refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
    · exact div_pos (Nat.cast_pos.mpr (by have := hscp.2.1; omega)) hl
    · rw [sub_pos, div_lt_one hl]
      exact Nat.cast_lt.mpr (by have := hscp.2.2.1; omega)
  have hrho_nn : 0 ≤ rho rStar bStar := rho_nonneg hr0 hr1 bStar
  have hrho_le : rho rStar bStar ≤ rho rStar rStar := rho_le_self hr0 hr1 bStar
  set theta := rho rStar bStar / rho rStar rStar
  have htheta0 : 0 ≤ theta := div_nonneg hrho_nn hrho_pos.le
  have htheta1 : theta ≤ 1 := (div_le_one hrho_pos).mpr hrho_le
  set Bb := aggVec (fun t ↦ X t ω) T s b e
  set Br := aggVec (fun t ↦ X t ω) T s (r j) e
  set Fb := popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s b e
  set Fr := popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e
  have hF_scale : Fb = theta • Fr := by
    ext i
    simp only [Fb, Fr, popAggVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [popCusum_single_cp hLaw hj1 hjN hscp hsb hbe,
      popCusum_single_cp hLaw hj1 hjN hscp hscp.2.1 hscp.2.2.1]
    change -(√l * rho rStar bStar) * segJump segDist j (X (i.val + 1) ω) =
      theta * (-(√l * rho rStar rStar) * segJump segDist j (X (i.val + 1) ω))
    dsimp only [theta]
    field_simp [hrho_pos.ne']
  have hB_id : Bb = theta • Br + ((Bb - Fb) - (Br - Fr)) + (1 - theta) • (Br - Fr) := by
    rw [hF_scale]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hLBb : L Bb ≤ theta * L Br + L ((Bb - Fb) - (Br - Fr)) + (1 - theta) * L (Br - Fr) := by
    have h1 : L Bb ≤ L (theta • Br + ((Bb - Fb) - (Br - Fr))) + L ((1 - theta) • (Br - Fr)) := by
      conv_lhs => rw [hB_id]
      exact L.add_le _ _
    have h2 : L (theta • Br + ((Bb - Fb) - (Br - Fr))) ≤
        L (theta • Br) + L ((Bb - Fb) - (Br - Fr)) := L.add_le _ _
    rw [L.smul (1 - theta) (Br - Fr), abs_of_nonneg (sub_nonneg.mpr htheta1)] at h1
    rw [L.smul theta Br, abs_of_nonneg htheta0] at h2
    linarith
  have hLBr : L Fr - L (Br - Fr) ≤ L Br := by
    have hrev := L.abs_sub_le Fr Br
    rw [show Fr - Br = -(Br - Fr) by abel, L.map_neg] at hrev
    linarith [(abs_le.mp hrev).2]
  have hLFr_eq : L Fr = √l * rho rStar rStar * v :=
    L_popAggVec_single_cp hLaw hj1 hjN hscp hscp.2.1 hscp.2.2.1 L ω
  have hdrop : L Fr - 2 * L (Br - Fr) ≥ L Fr / 2 := by
    have hlog : 0 ≤ √(Real.log T) := Real.sqrt_nonneg _
    have hErj' : 2 * L (Br - Fr) ≤ 8 * √(Real.log T) := by linarith
    have hLFr' : 128 * √(Real.log T) < L Fr := hFpos
    linarith
  have htheta_eq : (1 - theta) * L Fr = √l * (rho rStar rStar - rho rStar bStar) * v := by
    dsimp only [theta]
    rw [hLFr_eq]
    field_simp [hrho_pos.ne']
  rw [aggregation_def, aggregation_def]
  change L Bb - L Br ≤ -(√l * (rho rStar rStar - rho rStar bStar) * v / 2) +
    L ((Bb - Fb) - (Br - Fr))
  have h1 : L Bb - L Br ≤ -(1 - theta) * L Br + L ((Bb - Fb) - (Br - Fr)) +
      (1 - theta) * L (Br - Fr) := by linarith
  have h2 : -(1 - theta) * L Br ≤ -(1 - theta) * (L Fr - L (Br - Fr)) := by
    nlinarith [sub_nonneg.mpr htheta1, hLBr]
  have h3 : -(1 - theta) * (L Fr - 2 * L (Br - Fr)) ≤ -(1 - theta) * (L Fr / 2) := by
    nlinarith [sub_nonneg.mpr htheta1, hdrop]
  linarith [htheta_eq]

/-- Strictly suboptimal contrast away from `r j` (`Step 1.2`):
On any single-CP interval `[s, e)` where `GoodEmpiricalEvent`, detection above `132 √(log T)`,
signal bound `C_tilde j / gamma j ≤ v`, and non-bad peeling at `(m₀, C_tilde j / (32 * gamma j))`
hold with `1 ≤ m₀`, every `b ∈ [s, e)` with `m₀ ≤ |b - r j|` has
`aggregation b < aggregation (r j)`. -/
theorem aggregation_lt_at_rj_of_ge_m0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s e m₀ : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e) (hm₀_pos : 1 ≤ m₀)
    (L : MeanDominantNorm (Fin T)) (ω : Ω)
    (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma : ℝ} (hCpos : 0 < C_tilde) (hgpos : 0 < gamma)
    (hvsig : C_tilde / gamma ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)))
    (hdet : 132 * √(Real.log T) <
      aggregation (fun t ↦ X t ω) T s e L (intervalArgmax (fun t ↦ X t ω) T s e L))
    (hnotL : ¬ leftPeelBad P X r segDist j m₀ (C_tilde / (32 * gamma)) ω)
    (hnotR : ¬ rightPeelBad P X r segDist j m₀ (C_tilde / (32 * gamma)) ω)
    {b : ℕ} (hsb : s ≤ b) (hbe : b < e) (hm₀ : m₀ ≤ b - r j ∨ m₀ ≤ r j - b) :
    aggregation (fun t ↦ X t ω) T s e L b < aggregation (fun t ↦ X t ω) T s e L (r j) := by
  have h1 : 1 ≤ s := by have := hscp.1; omega
  have heT : e ≤ T := by
    have := hLaw.1.mono (by omega : j + 1 ≤ N + 1) (le_rfl)
    rw [hLaw.1.2.1] at this
    exact hscp.2.2.2.trans this
  have hse : s < e := hscp.2.1.trans_lt hscp.2.2.1
  set v := L (fun i ↦ segJump segDist j (X (i.val + 1) ω))
  have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hCpos hgpos) hvsig
  have heta_le : C_tilde / (32 * gamma) ≤ v / 32 := by
    rw [show C_tilde / (32 * gamma) = (C_tilde / gamma) / 32 by ring]
    exact div_le_div_of_nonneg_right hvsig (by norm_num)
  have htau_nn : 0 ≤ 4 * √(Real.log T) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  set nL : ℝ := ((r j - s + 1 : ℕ) : ℝ)
  set nR : ℝ := ((e - r j : ℕ) : ℝ)
  set l : ℝ := nL + nR
  have hnL_pos : 0 < nL := Nat.cast_pos.mpr (by have := hscp.2.1; omega)
  have hnR_pos : 0 < nR := Nat.cast_pos.mpr (by have := hscp.2.2.1; omega)
  have hl_eq : ((e - s + 1 : ℕ) : ℝ) = l := by
    dsimp only [l, nL, nR]
    exact_mod_cast (show e - s + 1 = (r j - s + 1) + (e - r j) by
      have := hscp.2.1; have := hscp.2.2.1; omega)
  have hF_rj : L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e) =
      √(nL * nR / l) * v := by
    rw [L_popAggVec_single_cp_at_rj hLaw hj1 hjN hscp L ω, hl_eq]
  have hF_gt : 128 * √(Real.log T) < √(nL * nR / l) * v := by
    set bStar := intervalArgmax (fun t ↦ X t ω) T s e L
    have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hse
    have hdiff := abs_L_aggVec_sub_L_popAggVec_le_cusumErrorSup P X hbStar.1 hbStar.2 L ω
    have herr := goodEmpiricalEvent_cusumErrorSup hgood h1 hbStar.1 hbStar.2 heT
    have hpop_le : L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s bStar e) ≤
        √(nL * nR / l) * v := by
      rw [L_popAggVec_single_cp hLaw hj1 hjN hscp hbStar.1 hbStar.2 L ω, ← hF_rj,
        L_popAggVec_single_cp hLaw hj1 hjN hscp hscp.2.1 hscp.2.2.1 L ω]
      have hl' : 0 < ((e - s + 1 : ℕ) : ℝ) := by rw [hl_eq]; positivity
      have hr0 : 0 ≤ ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hl'.le
      have hr1 : ((r j - s + 1 : ℕ) : ℝ) / ((e - s + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hl').mpr (Nat.cast_le.mpr (by have := hscp.2.2.1; omega))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rho_le_self hr0 hr1 _) (Real.sqrt_nonneg _)) hv_pos.le
    rw [aggregation_def] at hdet
    change 132 * √(Real.log T) < L (aggVec (fun t ↦ X t ω) T s bStar e) at hdet
    linarith [(abs_le.mp (hdiff.trans herr)).2]
  have hFpos : 128 * √(Real.log T) <
      L (popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e) :=
    hF_rj ▸ hF_gt
  have hErj : L (aggVec (fun t ↦ X t ω) T s (r j) e -
      popAggVec (fun t ↦ X t ω) (fun t ↦ P.map (X t)) T s (r j) e) ≤ 4 * √(Real.log T) :=
    (L_aggVec_sub_popAggVec_le_cusumErrorSup P X hscp.2.1 hscp.2.2.1 L ω).trans
      (goodEmpiricalEvent_cusumErrorSup hgood h1 hscp.2.1 hscp.2.2.1 heT)
  have hmain := L_aggVec_sub_at_rj_le_of_rho_diff hLaw hj1 hjN hscp hsb hbe L ω hErj hFpos
  dsimp only at hmain
  rw [hl_eq] at hmain
  have hdet_tau : 32 * (4 * √(Real.log T)) < √(nL * nR / l) * v := by linarith
  rcases hm₀ with hmR_ge | hmL_ge
  · have hbr : r j < b := by omega
    have hm_pos : 0 < ((b - r j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmR_lt : ((b - r j : ℕ) : ℝ) < nR := Nat.cast_lt.mpr (by omega)
    have hb_ratio : ((b - s + 1 : ℕ) : ℝ) / l = (nL + ((b - r j : ℕ) : ℝ)) / l := by
      congr 1; dsimp only [nL]; exact_mod_cast (show b - s + 1 = (r j - s + 1) + (b - r j) by
        have := hscp.2.1; omega)
    rw [hb_ratio] at hmain
    have hrho := sqrt_mul_rho_self_sub_rho_right hnL_pos hm_pos hmR_lt
    have hsig : (((b - r j : ℕ) : ℝ) * √nL * √l /
          (2 * (nL + ((b - r j : ℕ) : ℝ)) * √nR)) * v / 2 ≤
        √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL + ((b - r j : ℕ) : ℝ)) / l)) * v / 2 :=
      by gcongr
    have herr := error_diff_norm_le_right hLaw hj1 hjN hscp hbr hbe L ω hgood hmR_ge hnotR
    have halg := step_rate_algebraic hnL_pos hm_pos hmR_lt htau_nn hv_pos hdet_tau
      (fun _ ↦ heta_le)
    linarith
  · have hbr : b < r j := by omega
    have hm_pos : 0 < ((r j - b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmL_lt : ((r j - b : ℕ) : ℝ) < nL := Nat.cast_lt.mpr (by have := hscp.2.1; omega)
    have hb_ratio : ((b - s + 1 : ℕ) : ℝ) / l = (nL - ((r j - b : ℕ) : ℝ)) / l := by
      congr 1
      have : ((b - s + 1 : ℕ) : ℝ) + ((r j - b : ℕ) : ℝ) = nL := by
        dsimp only [nL]; exact_mod_cast (show b - s + 1 + (r j - b) = r j - s + 1 by omega)
      linarith
    rw [hb_ratio] at hmain
    have hrho := sqrt_mul_rho_self_sub_rho_left hnR_pos hm_pos hmL_lt
    have hsig : (((r j - b : ℕ) : ℝ) * √nR * √l /
          (2 * (nR + ((r j - b : ℕ) : ℝ)) * √nL)) * v / 2 ≤
        √l * (rho (nL / l) (nL / l) - rho (nL / l) ((nL - ((r j - b : ℕ) : ℝ)) / l)) * v / 2 :=
      by gcongr
    have herr := error_diff_norm_le_left hLaw hj1 hjN hscp hsb hbr L ω hgood hmL_ge hnotL
    have hdet_swap : 32 * (4 * √(Real.log T)) < √(nR * nL / (nR + nL)) * v := by
      simpa only [mul_comm nR nL, add_comm nR nL] using hdet_tau
    have halg := step_rate_algebraic hnR_pos hm_pos hmL_lt htau_nn hv_pos hdet_swap
      (fun _ ↦ heta_le)
    dsimp only at halg
    rw [add_comm nR nL] at halg
    linarith

/-- Optimal single-interval localization (`Step 1.2`): on any single-CP interval `[s, e)`
where `GoodEmpiricalEvent`, detection above `132 √(log T)`, signal lower bound, and non-bad
left/right peeling at `(m₀, C_tilde / (32 * gamma))` hold (`1 ≤ m₀`), the interval argmax
`b* = intervalArgmax (fun t ↦ X t ω) T s e L` satisfies `b* - r j < m₀` and `r j - b* < m₀`. -/
theorem abs_intervalArgmax_sub_lt_of_singleCp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {T N j s e m₀ : ℕ} {r : ℕ → ℕ} {segDist : ℕ → Measure ℝ}
    (hLaw : IsPiecewiseLaw P X T N r segDist) (hj1 : 1 ≤ j) (hjN : j ≤ N)
    (hscp : IsSingleCpInterval r j s e) (hm₀_pos : 1 ≤ m₀)
    (L : MeanDominantNorm (Fin T)) (ω : Ω)
    (hgood : GoodEmpiricalEvent P X T ω)
    {C_tilde gamma : ℝ} (hCpos : 0 < C_tilde) (hgpos : 0 < gamma)
    (hvsig : C_tilde / gamma ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)))
    (hdet : 132 * √(Real.log T) <
      aggregation (fun t ↦ X t ω) T s e L (intervalArgmax (fun t ↦ X t ω) T s e L))
    (hnotL : ¬ leftPeelBad P X r segDist j m₀ (C_tilde / (32 * gamma)) ω)
    (hnotR : ¬ rightPeelBad P X r segDist j m₀ (C_tilde / (32 * gamma)) ω) :
    intervalArgmax (fun t ↦ X t ω) T s e L - r j < m₀ ∧
      r j - intervalArgmax (fun t ↦ X t ω) T s e L < m₀ := by
  have hse : s < e := hscp.2.1.trans_lt hscp.2.2.1
  set bStar := intervalArgmax (fun t ↦ X t ω) T s e L
  have hbStar := intervalArgmax_mem (X := fun t ↦ X t ω) (T := T) (L := L) hse
  have hmax : aggregation (fun t ↦ X t ω) T s e L (r j) ≤
      aggregation (fun t ↦ X t ω) T s e L bStar :=
    le_aggregation_intervalArgmax hse hscp.2.1 hscp.2.2.1
  constructor <;> by_contra hge <;> push Not at hge
  · exact absurd (aggregation_lt_at_rj_of_ge_m0 hLaw hj1 hjN hscp hm₀_pos L ω hgood hCpos hgpos
      hvsig hdet hnotL hnotR hbStar.1 hbStar.2 (Or.inl hge)) (not_lt.mpr hmax)
  · exact absurd (aggregation_lt_at_rj_of_ge_m0 hLaw hj1 hjN hscp hm₀_pos L ω hgood hCpos hgpos
      hvsig hdet hnotL hnotR hbStar.1 hbStar.2 (Or.inr hge)) (not_lt.mpr hmax)

end SingleCpLocalization

end Papers.arxiv_2504_21379

end
